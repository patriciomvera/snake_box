import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128653061865496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 811043) (lf 129206375243915) (lf 1126029114627145898)) (node (node (lf 87420906365063) (lf 16912769148) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 132506252353741) (lf 991319)) (node (node (lf 47830836387863) (lf 14630469718) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 50033349713947) (lf 3359007)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 123710025212113) (lf 3391851))) (node (node (node (lf 13355835527) (lf 10469810204) (lf 13355835527) (lf 13355835527)) (lf 11745435815) (lf 15906480331) (lf 8855504637150434525356)) (node (node (lf 7600842271574581174406) (lf 105565599039546) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62126769446957) (lf 133604958691475) (lf 16980599019)) (node (node (lf 10330573015638421438472) (lf 133055537627226) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 2039961) (lf 9224362949183415074970) (lf 3506491)) (node (lf 999887088878010510) (lf 106115489988768) (lf 827491) (lf 3252619))) (node (node (node (lf 900812294652559497) (lf 123155906297886) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749927) (lf 122609573945487) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 12885606464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 16443482325) (lf 139105067180253)) (node (node (lf 87421711769747) (lf 16644874360) (lf 87421711769747) (lf 87421711769747)) (lf 103916399583387) (lf 123709890978005) (lf 3162443)) (node (lf 35736342732817) (lf 127007486189767) (lf 127008761233574) (lf 86871082516496))) (node (node (node (lf 86321394720907) (lf 13825064995) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 53331750412305) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 16308986035) (lf 48934106505241) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 138555109113976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3318163)) (node (lf 106113677893785) (lf 14564335817) (lf 9150666052578913616040) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 1859747) (lf 129207314768011) (lf 139104396091627)) (node (node (lf 113810124972175) (lf 13825851470) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 123709085524113) (lf 1684412238985478230)) (node (node (lf 10268893331) (lf 15435874390) (lf 10268893331) (lf 10268893331)) (lf 1466519) (lf 1558295504352788506) (lf 3490079)) (node (lf 1288047087694561294) (lf 9298023808194401632412) (lf 123710025113761) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 14027432077) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072136) (lf 119859250413626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783085) (lf 133055538421906) (lf 16846315739)) (node (node (lf 7969714099905612644488) (lf 15369764960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953395353) (lf 53332555817037) (lf 3408193)) (node (lf 18144022470673) (lf 811075) (lf 1876195) (lf 3449251))) (node (node (node (lf 5033287691) (lf 128653464518686) (lf 5033287691) (lf 5033287691)) (lf 1908905) (lf 122609439662223) (lf 138005018599603)) (node (node (lf 1204243) (lf 15369502784) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 5973401671) (lf 139104664395965)) (node (node (lf 102814874558611) (lf 131956831289446) (lf 102814874558611) (lf 102814874558611)) (lf 1126003273486450858) (lf 139103053766869) (lf 3457359)) (node (lf 53328528744465) (lf 113263121064070) (lf 66528037642281) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 14630469667) (lf 112710479126669) (lf 112710479126669)) (lf 8633913991695816810658) (lf 62128917192777) (lf 139104664576213)) (node (node (lf 10182981059645553156114) (lf 16912449603) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 53332287234073) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 15101321423) (lf 3473761)) (node (lf 123708011454621) (lf 14564270217) (lf 1630362445917470762) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 11678220316) (lf 1105927) (lf 1105927)) (lf 1482915) (lf 6241755211) (lf 139104127639725)) (node (node (lf 113811198697611) (lf 1425509) (lf 113811198697611) (lf 113811198697611)) (lf 97318524477583) (lf 8265082710607389065360) (lf 8121032793)) (node (node (lf 10671546515) (lf 16643981398) (lf 10671546515) (lf 10671546515)) (lf 1581237) (lf 121510733439179) (lf 3260709)) (node (lf 122606352326807) (lf 175926223011888) (lf 1013431976446263456) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (lf 15503515783) (lf 1504246261309063238) (lf 132507057856721)) (node (node (lf 88520417992841) (lf 126456320278586) (lf 88520417992841) (lf 88520417992841)) (lf 97318524493969) (lf 6241820693) (lf 16846119099)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 51133398294557) (lf 3522881)) (node (lf 35736342749209) (lf 1745097) (lf 1892455) (lf 3375485))) (node (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (lf 10994520700901422022666) (lf 999913480378695822) (lf 1126034063570387122)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 5839052823) (lf 1139548161054572732)) (node (node (lf 102815008776339) (lf 131957099724906) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 139103053766813) (lf 3424599)) (node (lf 88521357631633) (lf 5973352521) (lf 132506789404841) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 1876131) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 132505178595533) (lf 139104933028021)) (node (node (lf 99516339658901) (lf 13825253454) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 136904298930377) (lf 3457297)) (node (lf 121506572230797) (lf 139100906021037) (lf 14966972575) (lf 3162467)) (node (lf 123708011454609) (lf 50033081294923) (lf 130307900334251) (lf 10201096216)))) (node (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 7315628109) (lf 132507057627309)) (node (node (lf 113811198828687) (lf 16107552880) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688270) (lf 50033618231379) (lf 16712114393)) (node (node (lf 48929945346069) (lf 15369715802) (lf 48929945346069) (lf 48929945346069)) (lf 1581209) (lf 122610245066907) (lf 3277107)) (node (lf 122606218076303) (lf 1441187618913386528) (lf 133606435250403) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 10603749406) (lf 110512261243017) (lf 110512261243017)) (lf 7046832169) (lf 114912858300615) (lf 132506990739632)) (node (node (lf 114909770817673) (lf 136351925076026) (lf 114909770817673) (lf 114909770817673)) (lf 132503030849681) (lf 16443416787) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 16108003440) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272302936090) (lf 68725987057749) (lf 3227973)) (node (lf 53330676293663) (lf 1876181) (lf 127558852821190) (lf 3539325))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 62127843434573) (lf 68727597867123)) (node (node (lf 14161191059) (lf 704579) (lf 14161191059) (lf 14161191059)) (lf 16308936883) (lf 48934106603545) (lf 2048222)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 123709890863261) (lf 3473755)) (node (lf 123705863954585) (lf 14027399367) (lf 136905372803241) (lf 128652524994576))) (node (node (node (lf 9961593089371192508422) (lf 16241680498) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12684992683) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 954862087519248530) (lf 131955220676686) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 1008925627771322520) (lf 3522841)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1585320401323098144) (lf 3342691)) (node (lf 8265006124671624741008) (lf 99740291233316286277107722) (lf 1126029664987136202) (lf 123155503644696))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 1368227) (lf 129207314800843) (lf 1941613)) (node (node (lf 96216999387271) (lf 12483674170) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 123709085556881) (lf 942183)) (node (node (lf 47830836371475) (lf 15033172054) (lf 47830836371475) (lf 47830836371475)) (lf 16443220149) (lf 1558296054712647754) (lf 3408159)) (node (lf 1302559) (lf 7084401006900703232156) (lf 123710025212065) (lf 3457387))) (node (node (node (lf 11208417415) (lf 15369207836) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 13758980237) (lf 9298226494919463764140)) (node (node (lf 7600842271574514024582) (lf 12482797626) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 35737416572945) (lf 133605361344659) (lf 16980599003)) (node (node (lf 10268893333) (lf 136354072559706) (lf 10268893333) (lf 10268893333)) (lf 12953493657) (lf 9224371956382669815962) (lf 3522875)) (node (lf 999886538786652302) (lf 581699) (lf 860261) (lf 3277175))) (node (node (node (lf 1138699) (lf 10604027934) (lf 1138699) (lf 1138699)) (lf 1450153) (lf 122609439695047) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 119859653066816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 14832803989) (lf 139105067180221)) (node (node (lf 87421711769739) (lf 16912449637) (lf 87421711769739) (lf 87421711769739)) (lf 102816351084699) (lf 123709890977997) (lf 3195211)) (node (lf 53328528777233) (lf 113812943986823) (lf 1908841) (lf 10939924496))) (node (node (node (lf 95117487743115) (lf 13825761358) (lf 95117487743115) (lf 95117487743115)) (lf 129204361715851) (lf 62127843434513) (lf 139104933028083)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 16308920467) (lf 66526426882073) (lf 3326211)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 8265136760400524181660) (lf 3375457)) (node (lf 123705863938201) (lf 15638077641) (lf 1925227) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 10773348927599370633250) (lf 981897982156300426) (lf 132507057873101)) (node (node (lf 113811198713999) (lf 1425494) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 132505178546321) (lf 2039929)) (node (node (lf 87421443301511) (lf 15704342614) (lf 87421443301511) (lf 87421443301511)) (lf 1368215) (lf 122610379350227) (lf 3522847)) (node (lf 1288046537603203086) (lf 9298010295745849426076) (lf 1013431976714764496) (lf 3285391))) (node (node (node (lf 1122313) (lf 133051376877596) (lf 1122313) (lf 1122313)) (lf 11745419399) (lf 15906611405) (lf 1657386792527921200)) (node (node (lf 79724190736521) (lf 123157785346106) (lf 79724190736521) (lf 79724190736521)) (lf 97318524526737) (lf 1744981) (lf 16846315707)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 16711688361) (lf 68725987057755) (lf 3440961)) (node (lf 35736342749213) (lf 696393) (lf 1908965) (lf 3539321))) (node (node (node (lf 5033385995) (lf 131951999451166) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 999913480378728646) (lf 133605898215603)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 5973401623) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 133056342933606) (lf 120407060603027) (lf 120407060603027)) (lf 1126003273486450842) (lf 121510733455517) (lf 3490127)) (node (lf 53330676293657) (lf 126457260597382) (lf 108807751456828358694338600) (lf 9664225296))) (node (node (node (lf 112711552966797) (lf 14631067738) (lf 112711552966797) (lf 112711552966797)) (lf 8633859947400709554314) (lf 62127843385361) (lf 139104664576181)) (node (node (lf 86321931657363) (lf 13825130574) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 66526963769369) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 15101321375) (lf 3490145)) (node (lf 106113677861009) (lf 15638012041) (lf 1630362445917274154) (lf 11678187544)))) (node (node (node (node (lf 1006706695) (lf 102265050841116) (lf 1006706695) (lf 1006706695)) (lf 1417385) (lf 7315497035) (lf 130307900154029)) (node (node (lf 96217938911367) (lf 1876142) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 8855378520966094717072) (lf 1693419988130267224)) (node (node (lf 10671546503) (lf 16912449622) (lf 10671546503) (lf 10671546503)) (lf 1482905) (lf 138003542139091) (lf 3309861)) (node (lf 122606352326799) (lf 175926223011872) (lf 1013430876934635680) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 11678236702) (lf 110511187370119) (lf 110511187370119)) (lf 8486285992611741450374) (lf 1504246261309063182) (lf 132507057856689)) (node (node (lf 114908697059465) (lf 128655343566906) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849705) (lf 7852433429) (lf 9298289549712696230074)) (node (node (lf 32437673615379) (lf 136354475212896) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487979) (lf 68725718605901) (lf 3547567)) (node (lf 53328528793625) (lf 1876169) (lf 7047274567) (lf 3391869))) (node (node (node (lf 13624254603) (lf 1425443) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 999912930287337614) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 12617969311018801217558) (lf 1139548160517701820)) (node (node (lf 120407194820755) (lf 136355146301546) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 139103322218709) (lf 3539287)) (node (lf 106113677910173) (lf 7047094345) (lf 136904835915977) (lf 123154966773776))) (node (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 117108525703317) (lf 15369617486) (lf 117108525703317) (lf 117108525703317)) (lf 1482931) (lf 123709622395033) (lf 3178773)) (node (lf 121506572181645) (lf 139100906021021) (lf 1008928926708908190) (lf 3195235)) (node (lf 7084274890716363292816) (lf 58829979639883) (lf 130307900137643) (lf 113259898847256)))) (node (node (node (node (lf 13355786375) (lf 10469687324) (lf 13355786375) (lf 13355786375)) (lf 1876141) (lf 7315496973) (lf 139104127393965)) (node (node (lf 6420178585566483398790) (lf 16241770610) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96768768655502) (lf 63228026216531) (lf 16712016089)) (node (node (lf 48930482233367) (lf 126458467762266) (lf 48930482233367) (lf 48930482233367)) (lf 2040001) (lf 9224371956933029675210) (lf 3326259)) (node (lf 720663361889681550) (lf 12953559217) (lf 1053968771944571042) (lf 3309941))) (node (node (node (lf 756688309946753158) (lf 113260301500446) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879653543) (lf 114912858300559) (lf 132506990543024)) (node (node (lf 114910844690577) (lf 138550948364346) (lf 114910844690577) (lf 114910844690577)) (lf 106114751766673) (lf 14295916693) (lf 1711436585662906428)) (node (node (lf 50031738707987) (lf 16241279077) (lf 50031738707987) (lf 50031738707987)) (lf 1414162721943142426) (lf 68725987057741) (lf 3260741)) (node (lf 18143888220177) (lf 125358554317000) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 53331750412361) (lf 68727329415221)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 102816485367955) (lf 53332287348809) (lf 3162371)) (node (node (lf 120409073868939) (lf 138554572243056) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860085) (lf 139103322218653) (lf 3490139)) (node (lf 123705863954577) (lf 14564270279) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 87420906365067) (lf 16643981347) (lf 87420906365067) (lf 87420906365067)) (lf 11611234445) (lf 132506252353743) (lf 9298276040562678857908)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 1548469) (lf 1117012018828214424) (lf 3244315)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1585320401323032608) (lf 3211625)) (node (lf 8265006124671490523280) (lf 129206509478091) (lf 1126029664987136170) (lf 10201374744))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 1400995) (lf 120410416439435) (lf 68727060930667)) (node (node (lf 113809185431687) (lf 12886327360) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 132505178579089) (lf 942167)) (node (node (lf 47830836371463) (lf 827478) (lf 47830836371463) (lf 47830836371463)) (lf 16443154581) (lf 1558296054712647706) (lf 3440927)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 123710025179345) (lf 3506539))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 119860996235410) (lf 16980598971)) (node (node (lf 10805780617) (lf 138553095848026) (lf 10805780617) (lf 10805780617)) (lf 16711688373) (lf 1810525) (lf 3350935)) (node (lf 1318945) (lf 614467) (lf 893029) (lf 3342711))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 113813078204559) (lf 138005152948451)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 16443416725) (lf 139104664527069)) (node (node (lf 102815008792731) (lf 16913309820) (lf 102815008792731) (lf 102815008792731)) (lf 138001260044443) (lf 139103322218715) (lf 3359055)) (node (lf 53330676293661) (lf 127007083520135) (lf 62129454243913) (lf 11678122000))) (node (node (node (lf 95118293049483) (lf 704547) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 62128917192781) (lf 136905641320661)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 53332287332377) (lf 3350935)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 9298154428528259072156) (lf 3408225)) (node (lf 106113677893777) (lf 14027399305) (lf 59930564976683) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 1384611) (lf 1053955576194228362) (lf 132507057873069)) (node (node (lf 96217938911371) (lf 14631157850) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 132506252353681) (lf 8121131113)) (node (node (lf 10671562903) (lf 16107044950) (lf 10671562903) (lf 10671562903)) (lf 12013854871) (lf 122610379350219) (lf 3178789)) (node (lf 88521357615247) (lf 9298023808193998979228) (lf 1013431976714764448) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 15503581351) (lf 15906480269) (lf 1657386792527724592)) (node (node (lf 97316511015053) (lf 12483076154) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849709) (lf 5973385299) (lf 16846250203)) (node (node (lf 32437673631771) (lf 128657893703776) (lf 32437673631771) (lf 32437673631771)) (lf 16711491737) (lf 53332555816989) (lf 3473729)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 1941733) (lf 3187075))) (node (node (node (lf 9597722763) (lf 133051511095326) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 936862535504150670) (lf 1126034063570518226)) (node (node (lf 3422740499) (lf 128655746220096) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497320592) (lf 5839151175) (lf 1139548161054703836)) (node (node (lf 102814874558603) (lf 136354877866086) (lf 102814874558603) (lf 102814874558603)) (lf 1126003273486385306) (lf 139103053766861) (lf 3539279)) (node (lf 53330676293649) (lf 1646665) (lf 136905372803303) (lf 113259361976336))) (node (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913990596238000266) (lf 62128917192721) (lf 134706483601589)) (node (node (lf 99516339626131) (lf 119860592590926) (lf 99516339626131) (lf 99516339626131)) (lf 4094074901) (lf 136904298930389) (lf 3383707)) (node (lf 86322065875085) (lf 139100906021045) (lf 14967070927) (lf 3514795)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 102264782405656)))) (node (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (lf 1482921) (lf 6241787981) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 15436464230) (lf 113810124955783) (lf 113810124955783)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 136905641238745)) (node (node (lf 711652314142883974) (lf 123159932829786) (lf 711652314142883974) (lf 711652314142883974)) (lf 2039989) (lf 121510733439131) (lf 3326245)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 1859683) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1504246261309030414) (lf 132506789224625)) (node (node (lf 114909770817679) (lf 131953878499386) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783057) (lf 14564368595) (lf 2072701)) (node (node (lf 32437673615371) (lf 138553498501216) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001642) (lf 51133398229021) (lf 3178821)) (node (lf 35736342749201) (lf 1745101) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 10403045515) (lf 1425571) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 1712209) (lf 1126033512673722546)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 11289920812058490978322) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 102815008776331) (lf 138554169589866) (lf 102815008776331) (lf 102815008776331)) (lf 35738222026797) (lf 123709890928797) (lf 3359067)) (node (lf 123705863954589) (lf 5436416009) (lf 136904835915945) (lf 15369109520))) (node (node (node (lf 43432789794827) (lf 16107462768) (lf 43432789794827) (lf 43432789794827)) (lf 7315234829) (lf 123709085573321) (lf 9298276040563618513076)) (node (node (lf 117110136348821) (lf 126457662455886) (lf 117110136348821) (lf 117110136348821)) (lf 12685058227) (lf 136904298930329) (lf 3375385)) (node (lf 121508719730829) (lf 106115557138589) (lf 1843297) (lf 3260771)) (node (lf 8264866511433774596240) (lf 50033081278475) (lf 138004481728683) (lf 10201251864)))) (node (node (node (node (lf 10134610055) (lf 119857237147676) (lf 10134610055) (lf 10134610055)) (lf 1876149) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 7600770206283894702214) (lf 16644423800) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96218677297294) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 10330573015638421454868) (lf 128657491050586) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1384601) (lf 9224371956933029675162) (lf 3359035)) (node (lf 999887088878043286) (lf 12953559201) (lf 1089997568963535010) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 10603905054) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384615) (lf 122609573945543) (lf 132506722107568)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 14832836821) (lf 1711436585126035516)) (node (node (lf 50031738707979) (lf 16242221170) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648939) (lf 68725987057693) (lf 3293509)) (node (lf 35736342732825) (lf 1630279) (lf 1044962122311188646) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (lf 129204227498123) (lf 44535523123217) (lf 68727597867093)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 66526963769431) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 136355683172466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723570860061) (lf 139103053717661) (lf 3539291)) (node (lf 123708011454623) (lf 15638012103) (lf 8855486620552901755048) (lf 133050571571216))) (node (node (node (lf 96216999387275) (lf 16644333688) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 123709085573265) (lf 991347)) (node (node (lf 17044108140563) (lf 136353267253326) (lf 17044108140563) (lf 17044108140563)) (lf 1482901) (lf 1794139) (lf 3375389)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1585320401054597152) (lf 3342697)) (node (lf 352291) (lf 113813212455051) (lf 1062978719843958954) (lf 15369175064))))) (node (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 129206509461643) (lf 110016824881924623227781164)) (node (node (lf 96217938927759) (lf 1425475) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 132506252353737) (lf 843863)) (node (node (lf 87421443301523) (lf 1876054) (lf 87421443301523) (lf 87421443301523)) (lf 1466535) (lf 1558296054712582170) (lf 3473695)) (node (lf 1288047087694594062) (lf 9298023808194401697948) (lf 123710025179297) (lf 3539307))) (node (node (node (lf 13356032135) (lf 128653330300956) (lf 13356032135) (lf 13356032135)) (lf 15503532199) (lf 15906513101) (lf 1974385)) (node (node (lf 26940249612303) (lf 12482953274) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446929) (lf 133055135768722) (lf 16846315755)) (node (node (lf 14563877001) (lf 15033213024) (lf 14563877001) (lf 14563877001)) (lf 16711590041) (lf 53332555817045) (lf 3375425)) (node (lf 18144022470681) (lf 680003) (lf 958565) (lf 3424633))) (node (node (node (lf 2885804043) (lf 126454441230366) (lf 2885804043) (lf 2885804043)) (lf 1384585) (lf 122609439694991) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 12885729344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 5973401683) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 128658296356966) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 123709890977949) (lf 3408207)) (node (lf 35736342700049) (lf 127007486173319) (lf 66528037642313) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 1335382) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 62127843418129) (lf 136905641320629)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 8929061900174174208146) (lf 66526963769417) (lf 3482023)) (node (lf 1286173) (lf 106115557187741) (lf 15101321435) (lf 3440993)) (node (lf 123705863938193) (lf 15638143177) (lf 1630362445917470794) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 1417379) (lf 1053962173263995018) (lf 139104127639757)) (node (node (lf 113810124955787) (lf 15033811040) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510351) (lf 8855446076609906966728) (lf 8121131097)) (node (node (lf 10268893319) (lf 16241279062) (lf 10268893319) (lf 10268893319)) (lf 11946737814) (lf 122610379350171) (lf 3195173)) (node (lf 88521357582479) (lf 1581121) (lf 1013431976714698912) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427527) (lf 1695823) (lf 1657386792259289136)) (node (node (lf 114908697059469) (lf 15369453626) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783081) (lf 7852433491) (lf 16846250171)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 1116998272785121432) (lf 68725718605909) (lf 3506497)) (node (lf 18144022437905) (lf 1679561) (lf 2007269) (lf 3219847))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 999913480378728590) (lf 1126034063570518194)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497287824) (lf 5839151127) (lf 1139548161054703804)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 1126002723126591642) (lf 121510733389981) (lf 3359063)) (node (lf 88521357631641) (lf 5973286983) (lf 132506789404873) (lf 9664380944))) (node (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 123709085573325) (lf 139104933028053)) (node (node (lf 117108525670547) (lf 123159127523406) (lf 117108525670547) (lf 117108525670547)) (lf 7852236853) (lf 123709622493337) (lf 3211535)) (node (lf 121506572230805) (lf 103916399599773) (lf 14967070879) (lf 3539297)) (node (lf 123708011454617) (lf 1663051) (lf 130307900334283) (lf 105563317338136)))) (node (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 1876137) (lf 7315529805) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 15704899690) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688294) (lf 1728595) (lf 16712114409)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 1581225) (lf 122610245066955) (lf 3326251)) (node (lf 122606218076311) (lf 175926222913568) (lf 106994141352965631956762658) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 3288670217) (lf 1504245711217672206) (lf 132506990739664)) (node (node (lf 114910844559501) (lf 133053390143546) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 14832804051) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001626) (lf 68725718605853) (lf 3195205)) (node (lf 53328528793617) (lf 1876173) (lf 128108608643239) (lf 3473789))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 53331750412365) (lf 2007157)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 53332287348821) (lf 2056415)) (node (node (lf 120409073901723) (lf 133057014022256) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 139103322218701) (lf 3391835)) (node (lf 88521357598865) (lf 7047159881) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 43432789794823) (lf 16241279011) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 954862087250813074) (lf 128656685744206) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 1117015867454554312) (lf 3424537)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1585320401323098192) (lf 3309923)) (node (lf 8265006124671624773784) (lf 58829174300683) (lf 138004481532075) (lf 119856968712216)))) (node (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 1026919682631073954) (lf 14832738507) (lf 9298240007368016167084)) (node (node (lf 7600842271574581174410) (lf 16912859260) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1450033) (lf 133605361361107) (lf 16980599027)) (node (node (lf 10330573015638421454856) (lf 131956025983066) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 2039977) (lf 9224371956933029609626) (lf 3391803)) (node (lf 999887088878043278) (lf 12953460897) (lf 1089999767986790562) (lf 3211639))) (node (node (node (lf 900812294652502150) (lf 119857371365406) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 114912858267791) (lf 1085497268139327664)) (node (node (lf 7674566190327676371080) (lf 113262583201856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 16443449557) (lf 139105067245789)) (node (node (lf 85232590957988797898440714) (lf 16643981413) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399648923) (lf 105181121531399715324264476) (lf 3342661)) (node (lf 53328528777241) (lf 56630687948871) (lf 127558852591782) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 53332287348761) (lf 3195139)) (node (node (lf 8043618172539944263826) (lf 138554706460786) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723839311925) (lf 139103053652125) (lf 3244381)) (node (lf 88521223381137) (lf 13490512009) (lf 9150634525732254580904) (lf 136349106503696))) (node (node (node (lf 113809185431691) (lf 16912449571) (lf 113809185431691) (lf 113809185431691)) (lf 12685025453) (lf 132505178595473) (lf 991335)) (node (node (lf 17044108140551) (lf 138552290541646) (lf 17044108140551) (lf 17044108140551)) (lf 2007221) (lf 51133398278219) (lf 3391773)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 123710025212121) (lf 3359083)) (node (lf 417827) (lf 129207314784459) (lf 1126029664986939562) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f144b1c2a71109 0x259e22f843092cb 0x113a4b4c3e10775 0x24424b5c45307b2) (w 0x1eec380496d8d0e 0x6144b8c72712df 0x25d63dd872692e7 0x200a4bbc9710729)) (q (w 0x25e64ac892f09d6 0x6e44bdc1390309 0x25f6491884f1172 0xe5c398c6eb0e61) (w 0xe5c374872e92ff 0x4ac1a547098e12 0x1e9e3d487a69303 0x15f24c1c5990b71))) (q (q (w 0x25bc3b149858372 0x1c724c4c189130f 0x11b43eb471d8f76 0x11b43e0498b9292) (w 0x1d84389498d9096 0x263e1d6820b0e7a 0x1e324c8c23d061d 0x11e41dd49938f76)) (q (w 0x1bac385447388e6 0x1c2e130829c88f3 0xd324cac24d0699 0xd5c41449978256) (w 0xe4c1ab881c9333 0x19fc34089089337 0x26744b6894c933b 0x268609c8186933f)))) (q (q (q (w 0x1a0444549a38372 0x1f4a4d3c89d134b 0x3a4d4c1b9036a 0x6824d5c20705ca) (w 0xd641c849ad83b6 0x26c617f867a935f 0x197e32f835b0d71 0x17fa4d9c019007d)) (q (w 0x26024dac29900b2 0x9f436749b786a2 0x1c7439349b984f2 0xd641c983351377) (w 0x182431b49bd8372 0x270611685ba937f 0x198c32849c38b9a 0x271e4b88188938b))) (q (q (w 0x13cc2c849c9872a 0x1ecc3da87649397 0x273e23d8590939b 0x3a4e8c099033d) (w 0x275604689d390ce 0x1daa4ebc6ed0f61 0x276e39789d98eda 0x277e1ca89dd8af6)) (q (w 0x16423a4c7930e91 0x1db43a549e1890e 0x1c064eb87008e97 0x1ca24f1c9870af5) (w 0x1d524f2c7b30f6a 0x27a63b189e78f76 0x1c7a374c6e90e41 0x1c86381871f8f6a))))) (q (q (q (q (w 0x3a374c6e90eb5 0x279c3d8486b90d6 0x27b6440800e93d7 0x3a42ec85d001d) (w 0x2164007486f90de 0x154c23a83ba90b3 0x27be2c685910aae 0xeec2ab846f0b1d)) (q (w 0x15a44f784f309de 0x155c2a983ba93e3 0x27d6116829693e7 0x27de437808f11dd) (w 0x57e0b0800902bd 0x3a0b0c46f0775 0xcda438c3bb10e2 0x16bc36649f985a6))) (q (q (w 0x1ea43a849fb8b5a 0x1d3e3dd874e8ea3 0x27f6489868112c1 0xdec4ffc2a90741) (w 0x280e116830e9403 0x1d8a2a6c54d0775 0x1ed43d94a058e9e 0x240c3408932940f)) (q (w 0x282e04c82989413 0x219e4838867043d 0x1b3a506c7350759 0x87a507c5ad0b5e) (w 0x1b62440c9451102 0x1a0445c4a118ad6 0x1a044274a13914e 0x1b9438a4a15907a)))) (q (q (q (w 0x15414e46e58416 0x384183800f0e2b 0x285e129834d0692 0x67250cc08d033d) (w 0x28760a88a1b820e 0xd2250fc5af0c9d 0xe52510c34b00b6 0x23c42e4a2393b6)) (q (w 0x80c103830e944b 0x28a61308296944f 0x17fa512ca25117d 0x68a515c6af04c2) (w 0x2342516c0990ae2 0x2342517c8d30cfa 0x193a518c8c10d0a 0x1ac41a54a338cc6))) (q (q (w 0x275e4eb8744946b 0x1b6251bc5990bf5 0x15a436c4a398d46 0x28f6116829a9477) (w 0x1d8c51fc7bb0e89 0x1d5a521c4351483 0x166432a4a458f6a 0x253c2e6895a948f)) (q (w 0x292e24d85049493 0x1c1a526c6630d39 0x294621a8a4f8e92 0x294e48685cd1211) (w 0x26a52ac2bd0741 0x26e228844b00b2 0x295e4a08681120d 0xa7252cc22d0b7d)))))) (q (q (q (q (q (w 0xf2c02f8a5b845a 0x29760488451089e 0x297e1ac8357105d 0x29864158357116d) (w 0x227a531c25f0539 0xa5a532c81106c2 0x11ec156863b04fa 0x29a6384818894cf)) (q (w 0x1b5c12f87150699 0x29ae42a800e8e2b 0x3e2513ca27001d 0x5be06a84c302de) (w 0x3e2431c863001d 0x97c14c42f785ee 0x95c30985fc94db 0x186431b4a6f87f6))) (q (q (w 0x8ce101823294e3 0x18ec31c83e30bbd 0x1a1c341890e8bbf 0xf841f3863c94e7) (w 0x29de373879094eb 0x29e644584dd1139 0x207c49a85371229 0x9e414385fe94f7)) (q (w 0x16b4213862494fb 0xec41da849494ff 0x1eee3dd877e9503 0x1142541c27705a1) (w 0x10742074a85878e 0x14402b80bc950f 0x2a2e4c9877e9513 0xe4c3bfc9750efd)))) (q (q (q (w 0x148c20f840c951b 0x90c1644a8f8a3a 0x2a464f283928593 0x188a1c5c2fb0715) (w 0xbec1a54a938b5a 0x1c9c1c94a9585e6 0xe4c4dd8336952f 0x2a6e3d686da9533)) (q (w 0x2a7610580010e1a 0x1b6e36e86db0001 0x1e3a36ec3d90795 0x94228478f940e) (w 0x114c36e844e953f 0x2a8613b826c8dbb 0xce2551c29b1115 0x11dc1dd49bb9376))) (q (q (w 0x1bae3758722954b 0x167610485a90b39 0x1802391c0950341 0x114a553c05b00ba) (w 0xf8c2484aa98806 0x1802555c6390c76 0x17ea556c05700b2 0x264c3a24aaf8c12)) (q (w 0x1cb24c9c62f0e8b 0x1b32373c7910dce 0x15242a647918c12 0x2ac625f86768a9b) (w 0x1b32559c7930f05 0xa6255ac6d30606 0xa6255bc27904fe 0x16c14e4ab98476))))) (q (q (q (q (w 0x1e063da87809577 0x1b4a55ec5cf0c6d 0x1eb43a04abf8982 0x2b0623d858a8e83) (w 0x2b0e04a809914d5 0x1af2562c9651131 0x18143164ac78c0a 0x8ce11e82329593)) (q (w 0x2052565c5430775 0x12f41dd4acd86ba 0x2b4604c844e959f 0x289645f80951449) (w 0xe0a569c21905a1 0x13c41dd4ad584fe 0x2b66109832e95af 0x2b6e34e82ff0cf1))) (q (q (w 0x1b6256ec5411595 0x84c1664adf8d62 0x9242ee42cd859e 0x90c16842cf8d3a) (w 0x2b8e131829c95c3 0x114a0b0c47502c1 0x1fa40074ae58132 0x2b9e17d83a08fd3)) (q (w 0x1bb637687b10d79 0xeb40008a9b0e69 0x836106800e9537 0x2b6a574c4870775) (w 0x67a575c69d0b5e 0x16543274aed80f6 0x2bc6170830e95df 0x2bce2c884250b19)))) (q (q (q (w 0x13ee1d783b509f6 0x163257ac2e1069d 0xcda57bc58f07c2 0x4c440d4af98dd6) (w 0x76c0cf4afb9202 0x16a42cd4afd80f6 0x2bfe1ed83c88b37 0x15f2511ca230af1)) (q (w 0x1db43ca4b0188da 0x96c11e821e9607 0xd2c1a7830f05f6 0x13043264b0585c2) (w 0x15ac0ec8a1c960f 0x2c26124869c943b 0x614585c9870af1 0x148c20f851c961b))) (q (q (w 0x2c460808184961f 0x2c4e35582e10ca9 0x61a58ac7b50e05 0xd640da83370e42) (w 0xf8c1ec85be962f 0x2c6e39083389633 0x1b3258ec12d1622 0xa1c10f4b1f850e)) (q (w 0x2c8658486cd05f6 0x124a591c3610725 0xec42c5858d03ce 0x10ac3114b25876a) (w 0x140c37687548c47 0xb0e16186388ddb 0xfa593c6050bcd 0x6e123801b07be))))))) (q (q (q (q (q (q (w 0x1d5a594c5cd0c79 0x141c4bd8757962a 0x126454d4b158272 0x13bc1dd449d893a) (w 0x13b456b4b2b89e6 0x2ba62408ae895af 0x2cb61f9812f0a0d 0x18f431b82830c45)) (q (w 0x1e0c3c987588c47 0xbe418183488f07 0x2cc64c3857c965f 0x1cc2308b33830e) (w 0x2cde0968184966b 0x16d634e85b50ca5 0x1b3259cc6ab0db1 0x5c01f4b3b8d3e))) (q (q (w 0xa7259ec0c70186 0x7c04d4ab99572 0x154227409b88a2 0x27a42bc4b3f80ba) (w 0x25941cb4b418a0a 0x2d160eb81a09687 0x193a3b5cb030ed5 0x184433d4b0385c2)) (q (w 0x16ec1838654968f 0xf241d883dd094a 0x17825a4c5990d4e 0x19b4332821f0c1a) (w 0x2d2c183864e9697 0x2d3612086a70776 0x195417c8b47043d 0xec42e984a50c9a)))) (q (q (q (w 0x16e42e08241169a 0x1664353889310aa 0x101c20484011692 0x166435386010bf6) (w 0x290421844018012 0x2cc40c24b478afa 0x2d2622f86289663 0x89c5a6c5d10b75)) (q (w 0x19a410f8625169f 0x1004326825d0cda 0x1a9c44988550b32 0x116c2be4b51876a) (w 0x2254343888a96a7 0x22725a8cb5116ab 0x99a5abc6650cfe 0x195430089ab04fa))) (q (q (w 0x2d5c3284b598d4e 0x2d642cc889505c6 0x21545a8800f0d4e 0x2d66171800e96af) (w 0x1a9c2f7865510aa 0x20425a8cb5116ae 0x1cfc1d64b5786e6 0x18941148b4c8e7f)) (q (w 0x9c2dd4229843e 0x8a41098b4b0b72 0x1664326866d0cd2 0x2d445aa83b50d4e) (w 0x1b62114c89310aa 0x279435e4b4b8d4e 0xd640e5839313cb 0x15ea5a8c883169b))))) (q (q (q (q (w 0x7b42c84b5b88aa 0x2d7e4c3818496bb 0x2d863b787311645 0x112a5b1c4550c51) (w 0x22525b2c44f0042 0xd7419b4b678d0e 0x18a43b5857696d3 0x2db6012845296d7)) (q (w 0x1af25b7c47b16c9 0x220a3d9c7b50f66 0x2dc61a8835d0692 0x69414f80c30f89) (w 0xf2a053c071014e 0x20ca5b9c44b16ca 0x89c2dd4b7583b2 0x19ec5bcc5d516ef))) (q (q (w 0x193432a82f9043e 0x183c3098b550b32 0x224c42a82290776 0x27a42bd42298d4e) (w 0x2df619087ea96f7 0x1cd25bfc34d1105 0x1cd61d687710f5a 0xc3a3b8cb750fd5)) (q (w 0x18023d6c5c1004a 0x1084309800904ce 0x2c125bac3bb094a 0x12945ba80df01c6) (w 0x1faa582c5990d4e 0xc84170888516a2 0x2c1425c864f0636 0x224c42a84fd0a56)))) (q (q (q (w 0x166411486030d4e 0xb643274b5196aa 0x87c5c0c66716eb 0x127c1dd861316f2) (w 0x8a4353889310aa 0x1b425c1cb550b32 0xeec25a84b71642 0x2c86353860f0cc6)) (q (w 0x2e1620580030791 0x9f418386010b82 0xed425c86250c9e 0x16643538569160a) (w 0x8a45908b8316aa 0x2df2582c8551126 0x2d444474b7d89be 0x2234590889f160a))) (q (q (w 0x224c42a8b4b1706 0x1ce41d64b058452 0x18a43c786b68e73 0x16ec01383c88f1f) (w 0x170c5a8c5b91643 0x2e1e1e385c09707 0x1a72582cb05134d 0x12e44d38b898b9a)) (q (w 0x2c1430583bb096a 0x8a65aa82291126 0x2212582c6631675 0xfec5b94b8b8636) (w 0x2e3e1dd8161171b 0x19425c8c1e70f89 0x13e25c9c66705b2 0x4e42834b958642)))))) (q (q (q (q (q (w 0x118c5c88592972f 0x1cf41d64b9188aa 0x2e662ca864c8e7b 0x193432a82f90cf5) (w 0x2e76520857a9737 0x11840db80730866 0x4bc5ab8882973f 0x290c2be4b578272)) (q (w 0x1d6e3b6875a9487 0x1d523b6c15b0a45 0x152459d475592ea 0x25d65b085788a93) (w 0x17ec2fc805f0815 0x2e862a98b3a96c3 0x1b3444f4ba38cd2 0x2cea5d2c5250a56))) (q (q (w 0x9e41334ba793e6 0x159c36c433d867a 0x2b062b48ac09753 0x16643268665134d) (w 0x2d625d5cb550d4e 0x1a5c2dc85bb004e 0xcf432686d31736 0x215451b865500be)) (q (w 0x224c5d583bb083e 0x1a9c11485990bf2 0x173431b433d96aa 0x2d66039818690ab) (w 0x61a5d6c3bd0869 0x1f12528c07314a2 0x8fc4d94baf80e6 0xbde06b82f6847f)))) (q (q (q (w 0xb9a2cdc2090b35 0x16bc33b42e7840e 0x19e62d786788cef 0x99a2cfc2090b3d) (w 0x8141344267840a 0x9b6102826c84d3 0x19d2135c20504d5 0x16bc4d846758b5e)) (q (w 0x19ee2d7867a9363 0x1772310c5ad0c41 0x16ac2f045dd8b56 0x18962d686248bc3) (w 0x187a30ec5ad0c39 0x15c4568461f8b5a 0x2b161c78ac49367 0x2ac2561c08f1585))) (q (q (w 0x8145504ab18b5e 0x2b462b88ae49543 0xfe251bc6a7146d 0x168c2e543f9874a) (w 0x172e2d386608b47 0x181a0ffc1ff05a9 0x7f412842d58b4a 0x806100859683fb)) (q (w 0x2b8a128c56b15f9 0x15a45b74597811a 0x181e2b489ee8b4b 0x1272330c5551649) (w 0x83c50b449d874e 0x1b8e371800093df 0x236fc6df0001 0x1c3410540018dc2))))) (q (q (q (q (w 0x1c36387820a8dc3 0x82a387c7110415 0x1cdc1d6420b8e26 0xeb639d83ac8e23) (w 0x1a22389c7a30d11 0x1e9434447378f3e 0x1bfe3da86fe8d13 0x1bc237bc7a90ded)) (q (w 0x1ccc37c46f18f26 0x1cce3d787728df3 0x1b7a39dc7af0e85 0x1ebc38646df8f5e) (w 0x1c463d787108e1b 0x1ce2000c7a10001 0x1e2c3ba47398f42 0x1c3e3c5870e8e87))) (q (q (w 0x1cf21d6c78b0759 0x1c9438b473d8ec2 0x1c6e392871a8e2f 0x3a371c7250dc5) (w 0x84400742038406 0x826104800e8423 0x3a102c205001d 0x83c0074207840e)) (q (w 0x1c9642f800e841f 0x3a3b0c831001d 0x21e4007477390e6 0x1e2e43a800e8eeb) (w 0x3a3c9c80f001d 0x1f0c007479f90fa 0x1e003821e801f 0x87a005c00b043d)))) (q (q (q (w 0xea4100400d801a 0x16a42cf42018b42 0x167e0018a5c843f 0x2cd22d0c1a71639) (w 0x39425247a1836e 0x1b4c13c800c8f47 0x90434b89b105fe 0x3941e4864f0b82)) (q (w 0xed420f84a5000a 0x15a42b38b510816 0x28dc2fc805f1696 0x8a419e8b550b32) (w 0x2da23d2c8930d4e 0x1a7c36c47a98262 0x2c00382068f5f 0x1f0e09c8b108f6b))) (q (q (w 0x78c0ea87eb1066 0xd5c1c9480f834a 0x217e215863a9063 0x9aa439c05b04d5) (w 0x21d61a7834b04f2 0x18b243cc00901c6 0x2c4243ec3950dce 0x1fac0978b2d0eae)) (q (w 0x297625b8b06942f 0x2b8e32784b90ca9 0x14942ac8b2d1021 0x15ac41985691112) (w 0x61a572c567111a 0x2c1e21b8afd949e 0x11442258059081d 0x2c9656b89a6963b)))))))) (q (q (q (q (q (q (q (w 0x18dc31e82831525 0x1b441438620966b 0xd2a5b7cba116d3 0x1440bc4bb1828a) (w 0x11f44b2862c9767 0x40c3714bb588aa 0x1272081c189020a 0x27ac2834105820a)) (q (w 0xd7429b81310d7a 0x20445928660893b 0x220c44c8605093a 0x1aa4446888907e6) (w 0x1b64355869f113e 0x1e9444b88930776 0x14dc0808b148cc3 0x7bc40888330fd6))) (q (q (w 0x2ede0d281e903ba 0x269c5dcc6651711 0x2ef61bc83a09777 0x2d543308b251775) (w 0x2ed2330c8930776 0xb4c2da844b0636 0x1bac53b87a9134e 0x181435e87b90f6e)) (q (w 0x225c1f7835d1132 0x12dc26085251776 0x16d62aa8811113e 0x2edc14f83951109) (w 0x11ec2c8863b034a 0x18143ae88990e62 0x16d424e85070c06 0x20441ae81311116)))) (q (q (q (w 0x227c44b85250aaa 0x1c0638086bc8b6b 0xd7429b81311622 0x7bc40888330fd6) (w 0x1ede0d281e903ba 0x2ed41ac86e70729 0x2ed623e888512ca 0x18145da87b71115)) (q (w 0x163456081a51132 0x227c44b85b50b16 0x17242e3898e8b6b 0x198459285b48b93) (w 0x224c1dd8b550f4a 0x223435588830d3e 0x2c9a2dac6d90d52 0x20442ca8b2d0f06))) (q (q (w 0xfcc292855514ba 0x2b8c18385c08cc3 0x10c459383bd0b2a 0x18a43c68a3f0f76) (w 0x269c332869d0b86 0x1e0e44b88990c0a 0x6940f68537142d 0x2e442c987c51022)) (q (w 0x19843c1845508c6 0x224c1dd8b551132 0x15ac419888b0dae 0x22342b4888907e6) (w 0x1e9444b85b50ace 0x1e0e5d784328cc3 0x19823dbc5371659 0x224c1dd8b551776))))) (q (q (q (q (w 0x179c24b8b988cc3 0x2eec5b74a178a12 0x198444f89f30cd2 0x1b5c44983bb16aa) (w 0x224c59287a50b6a 0x198653b862c8b6b 0xe5204dc09b0b7d 0x2e444084b9993ca)) (q (w 0x9341708b70975f 0x1ec444185eb0d7a 0x1d644f3849d1566 0x1564572881116e3) (w 0x15a444483f30a4a 0x14dc5b88b2c95cb 0x16545c14b7187e6 0x1e043c68b270c52))) (q (q (w 0x2e0e3028747147e 0x1f1424181e70b25 0x2e445c1843300e6 0x18145728b711022) (w 0x15ac41985b516aa 0x1b642b4888907e6 0x1292572c7a5112e 0x17344d34b9181be)) (q (w 0x12044498623176b 0x180c5da86369777 0xa0c1644bb596e2 0x269c2e68b290c6e) (w 0x2ed440881e903ce 0x22642408bbb0b26 0x15ac444883315ca 0x16d45aa86d90ad2)))) (q (q (q (w 0xb2635a87a5112e 0x5f4069830101ed 0x1de2180c19d02f2 0x163a3bcc2010dc6) (w 0x2b962ac848303ce 0x2eee1a8812b02f9 0xe525dfc31b134d 0xd4403480c3053e)) (q (w 0x1c4039834b0f8a 0x11e458881890256 0x2f060d881010e62 0x16545a886950c9d) (w 0xb845e08787164e 0x2a5a34ac8891116 0xd644bd8bc192de 0x6c434a88831787))) (q (q (w 0x1fac0808bbf110a 0x2dc440889a709ea 0x222c444883307e6 0x15a42b585850b0e) (w 0x2d5444c86050db2 0xb243d288970b6a 0x340038a6a8d2b 0x125c3284b718016)) (q (w 0x1e1c23c8188977f 0x4042f381af00e6 0x1fac30185950f8a 0x13d431b8b51058e) (w 0x222c4d385cd1652 0xb242b4888907e6 0x15ac41985b50902 0x225c5aa86950db2)))))) (q (q (q (q (q (w 0x2eec5884bc58f4a 0x1e1c3988479072a 0x10b42ca81b10bce 0x2d4414f87eb0c06) (w 0x173459484f50c6e 0x20445e28885134e 0x222441983f3176a 0x15ac2c3857f1116)) (q (w 0x1a5424086d90ad2 0x225c2da8b550592 0x2bf421942c98f4a 0x58a57ec0730d2b) (w 0x118c34a4bb5800a 0x1eec50b469580e6 0x1b1c1c9872713ce 0x61a50bc60306a2))) (q (q (w 0x1e0a5ddc96f00e2 0x2c423c1c4550906 0xb4c5774bc5825e 0x1c7c3c083370bce) (w 0x20440d38b110e06 0xd441b4837d1106 0x22140d88a1686fb 0x164c27a87eb06fa)) (q (w 0x15a444483f31116 0x109c30187a5112e 0x20cc33186d116ae 0x269c58286d90ad6) (w 0xb2444f85b50aae 0xe7450b888486fb 0x1b445ab837d034a 0xfcc4d38663160a)))) (q (q (q (w 0x15a42b588891066 0xb2444f85570db2 0xb262da87a5112e 0xdf609c81af0d29) (w 0x50c06d811314d5 0x20cc03883010342 0x13d45c187830866 0x1b5c4d383b515e6)) (q (w 0x10a4212845516aa 0x22241f9849d1022 0x1814355888308de 0x227c2da84811132) (w 0x1e9444b82c90d3e 0x20cc1be87ea8603 0x204418081d503c6 0x222430283f3093a))) (q (q (w 0x120423787c51132 0x227c3d288970906 0xb2434f86ab1106 0x179438043018b6a) (w 0xd740d385a1030e 0x188e2e686228e03 0xc6c44289630729 0x20cc04487c50376)) (q (w 0x222422780710e02 0x1ee4398813107e6 0x1e0e1ae86050d7a 0x188c44c8605093a) (w 0x15643f5888b1022 0x163c27a8525083e 0x227c44b889315e6 0x1e0c0c3877092c7))))) (q (q (q (q (w 0x181435e87b908f2 0x204444c813106ba 0x224c29285590c46 0x222c4b181a5113e) (w 0xfcc444844f00e2 0xe4a3b8c3ef112e 0x7a44428a1786b2 0x134c27f87011022)) (q (w 0x1c144b787510e4e 0x20cc09c8101030e 0x1fac038888b034a 0x180c14f8b9889ff) (w 0x1c062e686370c7a 0x14dc38087831131 0x754442881106b2 0x13d43f584ff03ba))) (q (q (w 0xef43b8858b09aa 0x2224445844f0896 0x227c44b83ef07e6 0x2262225c963034a) (w 0x14dc24e87010c0a 0x2f0440744ff86b2 0x22141ac84ff1022 0x694225888b176e)) (q (w 0x220c4d3830112c6 0x1b5c34f86ab113e 0x2d543d288970592 0x8c453542c98b6a) (w 0x112e35486d88603 0xb2444684ff8ace 0xd640a788828593 0x16d659183931022)))) (q (q (q (w 0x10c23a8c4ed1771 0x18141f986b713ae 0x18141f986ec8ee3 0x1e0e342888a8ddb) (w 0x203e16487a59136 0xe624b1c7570a09 0x11421ccc7b90e62 0x275e02c80030796)) (q (w 0x1aec3d486430a09 0x2bce5e0818495df 0x2e0e31487450861 0x18045ccc27d0c49) (w 0x80a5e0c5f9176f 0x18245b04bc7803e 0x2f2e04081a09793 0x2c425e6c4550b1d))) (q (q (w 0x281c35c4bcf835e 0x2f4e302862897a3 0x1b4430882fb16e1 0x224c3378b090d9a) (w 0x19bc5b486cc97ab 0x2f062018bc096d3 0x2bbe29b813115dd 0x2f5e1cb86e70c5d)) (q (w 0x2f6609785370a09 0x3da5edc3030da5 0x2f760c0817d01aa 0x1faa5efc18b1065) (w 0x6e40d988850632 0x2f8e20f85f897c3 0x224c5b84be596c2 0x288e0e28a2296e3))))))) (q (q (q (q (q (q (w 0x9fc5b88377110a 0x18ec40885d1053e 0x10942af83510c6e 0x2cee30a8b3b0d9e) (w 0xeea5f3c3f30a05 0x140a2afc55d0abe 0x166424b85f907de 0xafc5b84be9867a)) (q (w 0x2fb60e5839297d7 0x16e25f7c6050d6d 0x1abc36c4bf18b9e 0xb1e16383a097e7) (w 0x2fd61ee83d90c6d 0x2fde31d83e30c71 0x2e6e35385991735 0x11400a80cf0ef1))) (q (q (w 0x10cc28385030bce 0x279c3dd8431002b 0xfcc2bb8763147e 0x33e4ca8882808b) (w 0x193a3bcc5990bf1 0x104421849958cd6 0x127c19e4bf9882a 0xe825fdc8930776)) (q (w 0xffc2fc4bfd83ca 0x1241fc4bff8c16 0x179a1fcc4350862 0x2fea20cc4190822) (w 0x1ab436c4bfb87fe 0x1aec4e685789803 0xe4c4ed85789807 0x224c5d58b9a980b)))) (q (q (q (w 0x1c41f784329757 0x9f41d78624980f 0x16643bc86010452 0x8c41e285c09813) (w 0x302e2cc82e314d6 0x30362e083dd0b75 0x303e32886c90695 0x288a608c14f0695)) (q (w 0xc0c33d4a2386ae 0x1de420f8b609827 0x278c0c24c158b32 0x30660a6834c982f) (w 0x129260dcae90b1d 0x21e260ec40b0012 0x260c44a487981ca 0x10d41f983bf112e))) (q (q (w 0xf643e280730866 0x307e22a848907c6 0x2cd2610c25b0699 0x1672611c3af0b9e) (w 0x18244df8b610b9e 0x307c1644c258d42 0x293e5278432983f 0xeea4b1c9630309)) (q (w 0x2e622a5c54f0a96 0x2e662fc86010856 0x1dbc613c7310725 0x1c0422a857b1853) (w 0xfe43a08a0c8e03 0x15ec4e686bc8e83 0xb9a4e6c53d06ba 0x8c4173c30f05e6))))) (q (q (q (q (w 0x2fac2484c2b8226 0x2fae31c86370486 0x2ffa616c60b0bf1 0x175c1dd4bff8d5a) (w 0x30c62e985b8985f 0x30ce2dc83db16a1 0x2e2461ac4c115b5 0x10944b44c378b9a)) (q (w 0x175c56d4969897a 0x182c31b4c398762 0x30f61218b709877 0xe5c5b882bd1109) (w 0x30fe5fb829f0486 0xe52620c14b0a39 0xdc43694c4386b2 0xdb43684c458c22))) (q (q (w 0xf8c56d4c478ce2 0xb7c1874c498762 0x313618f8b709897 0x313e1b582d70695) (w 0x1b62628c3810da5 0xec44074c538d42 0x177410a867898ab 0x26fe57489be8cf3)) (q (w 0x2dc25a1cb431109 0x2eba62bc37f0702 0x30ea5d7c5250a6e 0x1d942bb4c3b95d2) (w 0x2fa444c8a4508be 0x2d5411486a70b9a 0xf9c26a852b18b3 0x1a1c3bc889498b7)))) (q (q (q (w 0x316c44683ff1116 0xcf411484b50776 0x316e353889307ce 0x31765aa85991865) (w 0x10bc3d289a718b6 0x18bc053857a98b7 0x1d2453b87650866 0x1d645228423083a)) (q (w 0x2fa422f83ef16c2 0x174c44c8c090452 0x1a9c21785990b9a 0x170c44f852b09fa) (w 0x29e3d289a716aa 0xd22548ca910d75 0xd6444182e104b6 0x1fac0e58a9106a2))) (q (q (w 0xc7c190888516e2 0x195c33386a70636 0x14ac0538c5f8d3a 0x227c62d87a5134e) (w 0x174c5fd8c08814f 0x222c34388950b9a 0x9743004bfb8d4e 0x1954251851714d6)) (q (w 0x1b6418a830716e2 0x2de42dd82310d4e 0x222c34388950b32 0x269c053888d17f6) (w 0x3162053c7a5111e 0x1a9c1f38229174a 0x198c2178c5d09aa 0x8a460a8b0497f7)))))) (q (q (q (q (q (w 0x1a745aa86a70ba6 0x223c21784fd17f6 0x15345824bfb8cc6 0x2d5262cc8930452) (w 0x316e1ed83e71306 0x1a745aac5d316a9 0x223462c8c5b18bb 0x1e94053866317f6)) (q (w 0x18145b540a7934e 0xafc31f4bfb88be 0x1814022463f8c32 0x1c02022c52b08be) (w 0x1fac0e58c5986b2 0x220c18d8321110a 0x31864d387a50d56 0x279c1708bbf0a05))) (q (q (w 0x15e41ac87631106 0x22143f581cb0e02 0x269c3d2831b0642 0xf846114c638a56) (w 0x318434c8c6298cb 0x11444c852b07e6 0x214c320889709aa 0x22544d387a5110e)) (q (w 0x29c44f888b0d0e 0x315c4084045911e 0x315e292852d0da2 0x31861c989db0af9) (w 0x279c4b384cd0a05 0x117c2bb8763147e 0x175444c8c5718c7 0x319e34388950b9a)))) (q (q (q (w 0x185c3988c3f17d5 0x15e444c876f1676 0x1a1c44a842f18c6 0x72c18f831516e2) (w 0xc843f5831b110a 0xfcc26a869f18ce 0x269c3d28663112e 0x223c05380451116)) (q (w 0x2fae14386d09677 0x2dc459d8525174a 0x198c34f8315063e 0x223c4d387a5008a) (w 0x2cd431f87c4808b 0x2e0a59dc45508c2 0x117c3028c630992 0xfcc2e185cd1132))) (q (q (w 0x2e0e34388950a56 0x141c35582e11301 0xd441ac89e71106 0x72c2bc8a910ec6) (w 0xc6c3f5888509be 0x1e9434e86570642 0x222c5c1852b134e 0x225c1f989a7113e)) (q (w 0x222c5be8c669303 0x2604331869f0d3a 0x269c3d283f3008a 0x1160538897111e) (w 0xeae2e583ab0b45 0x166c3cc877b0b62 0x9cc326870f0e1a 0x1af411c865705de))))) (q (q (q (q (w 0x29dc503862d0d6e 0x2fec2bb87690eca 0x2606320845f0c0a 0x1f14162863f16e1) (w 0x13e41e685a28c7f 0xbbc38683210ef6 0x1adc35e823904e6 0x1d9453b8a070c5a)) (q (w 0x26042bb84b50ed2 0x1a2c22f860517f6 0xb8460845a389aa 0xd441ac8a651106) (w 0x1fac44281cb0e02 0x1aa44d383210636 0x168c44c889f0f4a 0x1e9435488531122))) (q (q (w 0x222c3438895113e 0x29c44b8045111a 0x2dfa2d1c9a7111e 0x31c1ab81f7031a) (w 0xfa44088ac50182 0x15444b486170512 0xd4436886cf0a9a 0x1cc41cb8393053e)) (q (w 0x72c4dc85790ede 0xc7c3f5888516e2 0x198c18a83210636 0x223c4d388930b46) (w 0x1e94022888d0d52 0x1cd4100418d89aa 0x72c1ac8c6083ef 0xb843f588851106)))) (q (q (q (w 0x1e9432883210636 0x13543548699134e 0x1e941f4c045111a 0x168e447845f134e) (w 0x17a41ac83f703f9 0x1cc43dd8393164e 0x1ddc3b787630402 0x1cfc39e857d0e2e)) (q (w 0x2dc41e681cb04de 0xc7c3f584f9110a 0x224418a83210636 0x14e426a8641110e) (w 0x63444586870a76 0x223c22f89a70f4a 0x12d405388970c0a 0x72c2be41fd8b46))) (q (q (w 0x1e941f4888e84df 0x18fc31e43e9934e 0xfa422a8461166a 0x22642e686a91726) (w 0x222c343889503fa 0x29c022888d113e 0xfa64d387a5111e 0x31941f484b51729)) (q (w 0x1a1c44a81fd1132 0x29c4d3889f1116 0xa1c18a8c4c83fb 0x7f43318b050da2) (w 0x1aa44d3818d0a4a 0x6363d28045111a 0x9ba0fec4250775 0xc6c3f5888509be))))))))) (q (q (q (q (q (q (q (q (w 0x1e544ec826f8642 0x117c2e186050c52 0x22544d385cd1132 0xfde170834a87d3) (w 0xd441ac85a39106 0x72c39883930b6a 0x9bc3f588850ede 0x1aa44d383210636)) (q (w 0x222c22f826f8f4a 0x2cec5b845b5913e 0x226418f831504de 0x222c34383e90b6a) (w 0x9be44b89a7113e 0x2dc42a68beb1609 0x1a1c44a83150ba6 0x198c34e8b091116))) (q (q (w 0x2234354818d04de 0x1e9444980a7008a 0x1942022c88f134e 0x2f2053c66705ba) (w 0x183461e418d80ce 0x1b3a137c6370c7a 0x185458243e98c2e 0xdf43e245b58776)) (q (w 0x78c0f388330fd6 0x225c2b283f303aa 0x1a9c2c8858b1106 0xb241d786d70d56) (w 0x1e8c327437d89fa 0x2d54164463f8c9a 0x1c364d387a5008a 0x16e43c785b31129)))) (q (q (q (w 0x225c1ec86050ee2 0x3154353864506fa 0x1c3434e8657113e 0x1143d282c909e2) (w 0x17cc2004717934e 0x30241e28b610816 0x1a1c44a89830b32 0x189c1d7842f1116)) (q (w 0x10063d280450592 0x28fc4f387bb0029 0x1e3c35b85b30f62 0x225c30283f30ee2) (w 0x214c44387170802 0x1a7432b889f0c82 0x1e9416484f10e1a 0x5644689a7008a))) (q (q (w 0x1c5e4428a651521 0x11400a84ff0f49 0x14c14180c0802b 0xf7c5b0840b00b2) (w 0xebc4c185991812 0x2c9c24c81f68183 0x1ec44f387bb0a06 0x225c30283f30d6e)) (q (w 0x225418f8b710182 0x10bc44388910d0e 0x189c44f83cd0c82 0x223434e86670cae) (w 0x3154446837d1116 0x11416484f10e1a 0x116422a89a70f4a 0x30600a84630f8a))))) (q (q (q (q (w 0x6940f381f10e2d 0x1f1406085670b22 0x227c00a845508c6 0x13c4386869d0cae) (w 0x269c3d280450592 0x6940f48b42802b 0x199c1378b348183 0x7de57485d70d3a)) (q (w 0x315444980151132 0x1e9416484f1075e 0x30200ac9a7008a 0x3062c5858d0912) (w 0x1e9438686a70801 0x1cb44b2866084df 0x1634060848903d2 0x40453440c18b16))) (q (q (w 0x1fac442896500e6 0x79c0f181e90f8a 0x1a1c100437d834a 0x307c3a387810bce) (w 0x222c419837d0b26 0x18141f980c10ad6 0x19045d7826f112e 0x204429289a709e2)) (q (w 0x14bc39e87770a6e 0xb241e688871122 0x223429987a5008a 0x7da00ac015113e) (w 0x13c41d78c551126 0x13fc00a40c18592 0x1143d280c11132 0x198c62e4015934e)))) (q (q (q (w 0x11416484f1002a 0x2bba00ac9a70f4a 0x7440cf404586ba 0x20cc40880c18112) (w 0x7de09581390262 0x2f52137c27d04cd 0x19bc1dd437d896e 0x10065b483ba87bf)) (q (w 0x18b2299c0dd0695 0x15c22746618ed6 0x1c5e1fd8c2c8e1b 0x1b9239ac6590d75) (w 0x2fa2150c2a1054a 0x2d2c3d242298452 0xcf46058654854b 0x101c4468503092e))) (q (q (w 0x166460483ef0806 0x1dc63538687112a 0xcf43bdc4a10775 0x224c1e383c114d6) (w 0x1e5614f862a8f1f 0x1b943be879d0755 0x18a4316823904e6 0xd645c543ab85de)) (q (w 0x1b643bec6ab1106 0x1d9450386bd113a 0x1e8e44f88970c0a 0x113c038808917bd) (w 0x141428384cf07de 0x1ee43d8847913ce 0x220c0fb877d0d7a 0x2224354888d0d56)))))) (q (q (q (q (q (w 0x1e6c2e541f7802a 0x7dc44e477d8e7a 0x222c44c88970c0a 0x115423687c50db2) (w 0x227c15287a30aee 0x1ebc44c87a5111e 0x107c56741f78f4a 0x7de4d281f6854b)) (q (w 0x1df23cdcb7d1115 0x1adc1d582ef08ca 0x1dc444b86050d7a 0x222442988871122) (w 0x227c44c8641002a 0x1da453b876313ce 0xc02177c765140e 0x174c19e83bb0942))) (q (q (w 0x101c3c789830b82 0x224c2cc8c0907f6 0x7dc3cd889c8603 0x1994326433d911e) (w 0x8ce1198af08ee3 0x223c0fb868b14f1 0x31645c541f7867a 0x72c5c5433d911e)) (q (w 0xcf4190888f0fd6 0x2ce44418687112a 0x7dc3d2889f1116 0xcf6380888483ef) (w 0x2cd23c7c4711549 0x11de1dd84770bae 0x11dc5b8847114e1 0x2ee418f831518be)))) (q (q (q (w 0x224c34388950b9a 0xebc5c64471913e 0x7de0fb889c88ef 0x18f23cdc97f0edd) (w 0x1ebc0fb47a38486 0xed427b41f78f4a 0x6401e47c5875e 0x7de4d281f692cb)) (q (w 0xd3a4bfc1d30741 0x1d5c0c5498185ca 0x541808888934b 0xc0644586d716ce) (w 0x4ac09c80cf0bd1 0x12bc31f8b410b2a 0xeac23482ef0956 0x1af435b83510cae))) (q (q (w 0x1a1c3dd8a77140e 0x15e43b187690eca 0x223444588531122 0x227c44c86050c82) (w 0x1a2c180889716fa 0x15c4419888b0dae 0x269c00a88890ada 0x316c1148894819f)) (q (w 0x54444868708e2 0x8a62bc876313ce 0x8a4177c4d508e1 0x17b2114c0151112) (w 0x2c4c1a78595049a 0x220c095850105c2 0x125c267897b030a 0x1d8c3dd876f08f2))))) (q (q (q (q (w 0xd441b3833c8603 0x204444182e10696 0x2d045ec812b0272 0x279c34388950602) (w 0x225c44f85790ec6 0x22343d280cf0452 0x222c2b888330ada 0x7dc36b80151112)) (q (w 0x222444582ef111e 0x7dc3d280cf002a 0x223c5f089a7111e 0x22240fb85711066) (w 0x174c34e40cf802a 0x18fc25a837c8453 0x198c44a85990c9a 0x1e9444589a70d0e))) (q (q (w 0x1b5c00a88890ada 0x168a177c1f7019e 0x2d040958b570272 0x193a180c5790602) (w 0x2df453c433d85a6 0x1b5c17788970602 0x22342b888331116 0x1e9400a88890ada)) (q (w 0x2f8444781f7019e 0x22240fb85711066 0x15f2067c88f002a 0x8c45c341f789ba) (w 0xc0611885be85df 0xdf635484a31881 0xeae11883c70b7d 0x22242b6844b0f49)))) (q (q (q (w 0x227c295888d002a 0x2dc2238c0cf111e 0xf04618450185fe 0x20462b686d88b47) (w 0x1e92429c4270775 0xc7c62b48838f5e 0x1e9434f89a70cc6 0x223444780cf08e2)) (q (w 0x15b43d78470819f 0x1e9400a8889019e 0x11c63b5862e819f 0x11423b5c46d1602) (w 0x1aa440847a58786 0x16445728b249023 0x222462a81610ad2 0x33c0f38893002a))) (q (q (w 0x299627889a69123 0x33c3c1889b0592 0x31540b085690b16 0x224c00a8889019e) (w 0x29c6088819c94d7 0x5842b48b250b21 0x224c00a888918aa 0x29ae0678a6b0ab2)) (q (w 0x22541e085d30135 0x7544458687134e 0x5842b4880f14d6 0x5444480cf18aa) (w 0xce204dc8911126 0x29942c546e98dd2 0x31540b085690aca 0x26c44980151112))))))) (q (q (q (q (q (q (w 0x1e0c44d82c9075e 0x1e0c44d844b019e 0x33c00a88890ad2 0x22242b488828137) (w 0x5604d80cf002a 0x16442c784f113e5 0x33e33586d08137 0x1b3a164c46f15ad)) (q (w 0x198458047838506 0x36c08a466188da 0x220e08681a0901f 0x1412444c0890341) (w 0x37c10148918262 0x8bc2cd48938046 0x15f244ac2610536 0x97c1a649a78f36))) (q (q (w 0x25d629e897494cb 0x812535c261069d 0x27746214a7980b6 0x8c1024aa58a56) (w 0x2b3e2cc8600958b 0xa62577c35d0d79 0x27946214b25849a 0x2d0e132834e9677)) (q (w 0x3012373c6e71591 0x4d43714b5589d6 0xd7c1c94b578266 0xd644dd8c4286bf) (w 0x15642aa83ba9377 0xb525b4c58b16cf 0x14b451142d5882e 0x288e1a98392882f)))) (q (q (q (w 0x2d025b8c36b0699 0x12d43264b7d8a5a 0x20c14d4b7f897e 0x2e1e15c82989707) (w 0x1abc5c5c2610699 0x2e562cc8b7e971b 0x2e962db86350535 0x114a5d7c2ad0531)) (q (w 0x12d42524bd58122 0x2f8617a86d097bf 0xa72565c4bd1595 0x146a550c29b1542) (w 0x1b4a28dc51f01c6 0x30ec56b4be98d4a 0xae414d4bfb89da 0x302e11285ba9813))) (q (q (w 0x514608c1d5033d 0x12d45c84c1f8ad6 0x15e44f485029723 0x17ec210840a985b) (w 0x29042194c318c02 0x30ee23e858e9483 0xd2a5dec2bb1779 0x5240bd4c3d85ca)) (q (w 0x3106045829a987f 0x602076c0ed187d 0x2eda06ac17d01aa 0x193a5dbc7790b32) (w 0xa5a61fc2dd0cce 0x3841a44c4d844a 0xa140364c55869a 0x61a62bc17902f6))))) (q (q (q (q (w 0x70c4054c5b825e 0x317e354865498bb 0xb3a61acc350d39 0x177a33ccadb0cf2) (w 0x1db2630c213055a 0x1074248476d8d62 0x9fc17a838c98c7 0x37606e820698cf)) (q (w 0x148c28f84b703f9 0x2a1e543845083fb 0x16c5504ad195a2 0x1b9c6214c69853a) (w 0x28d44534c6b854e 0xa7251ac35106b2 0x18e2636c2050406 0xadc0fd4c6f84fa))) (q (q (w 0x31ce0e587f698e3 0x31d61ab81c10729 0x9be300826f0bf1 0x7f263bc3e70b7d) (w 0x7f6229844f07b2 0x125263cc4d50d39 0x2e40204c7b884a 0x7c01085c08173)) (q (w 0x44c08889d298fb 0x129c25b851e98ff 0x17342dd476d8eda 0x2a1604a8a849903) (w 0x103a641c61b0da5 0x2e8431f4c85883e 0xf2a5d0c6630d3e 0x1a8451d4c8787ba)))) (q (q (q (w 0x322e2eb86369913 0x323630883710d9d 0x10862fd84210c01 0x52647c4630c5d) (w 0x29042be4c9184c2 0xd8440f4a4188be 0x20dc0db87c89927 0x4b440c4c95918a)) (q (w 0x20a264bc8a51076 0x326645a884b025a 0x17ea64dc53d0af1 0x117c2194c9d8c1a) (w 0x2c0038774993f 0xaa40034ca1927a 0xaa43da4ca3855e 0x9e41364ca5855e))) (q (q (w 0x1c42c4ca7852e 0x68242cc8af0016 0x32ae0858ca98126 0x1c1028203052d) (w 0x1545e34cad8016 0x21625e3c299052e 0x15c43914859801a 0x32be12f82048e47)) (q (w 0x32b2658cc55178d 0x32c41a64cad801a 0x1d82659c2531963 0x32d642280070016) (w 0x32d265bc7450865 0x2b1a65ac845001a 0xd840e085370732 0x32e6006885c8733)))))) (q (q (q (q (q (w 0x2324129825f000e 0x1c0058cb89977 0xab45e34cb99192 0x8ac087830e997b) (w 0x193c57189b0997f 0x330e049885c9983 0x18e431e84271525 0x2340498210998b)) (q (w 0x330e0468cc2998f 0xa6c12a80930409 0xd2a664c2ad052e 0xa2665c34f04f2) (w 0x30341e44ccd878e 0x33462cc85c0999f 0x334e46583bf1181 0xd2266ac5990b75))) (q (q (w 0x8f414b4cd785f6 0x2f2a66dc24319b3 0x12dc2524cdd83ae 0x2afe55f867699bf) (w 0x2a82670c0e1061d 0x17ea671c29d04ae 0x339635082570c22 0x339e1298ab70699)) (q (w 0x19d266bc2f319ad 0x11b447c4675957e 0x14b44174abf88c2 0x5444374ce98a56) (w 0x682675c8ab02aa 0x18f2676c56b03b2 0x182431c4cef95d2 0x33ce1f9843099e3)))) (q (q (q (w 0x60267ac3f30865 0x33de2ac858f0852 0x24c043808d001d 0x33ee3578c3099f3) (w 0x249261ec6ab1879 0x33a6674881d0a7a 0xa7267ec6630d9d 0x18821a2c6d9068a)) (q (w 0x98467d4cff8856 0x2b0e5618c6c99f7 0x2d425dfc657177d 0x16a4680c3b30b56) (w 0xebc1d885649a07 0x29ee6748a7a8acb 0x17a22b2c56515ed 0x38c3284d058b2a))) (q (q (w 0x212261ecc3d0d56 0x33fc3684d078c0a 0x9846624cff8d9e 0x337a685c2971a13) (w 0x159c2524d0d8a2a 0x13ac0e486609a1f 0x31f4117829a8cc3 0x88e1118b829a23)) (q (w 0x344e041807d0ec1 0x1abc355821f0b75 0x120c24483ba9a2b 0xf8c318848e9a2f) (w 0x8c14d448f884e 0x9f465a4631803a 0xacc1568cb49a33 0x27cc2a685629a37))))) (q (q (q (q (w 0x3476260855f084a 0x9f436b86d31372 0x1a9c2ce4d1f84f2 0x3272690c5ff0bfa) (w 0xed42484d2384ae 0x347e68f82969a4b 0x349e13e8283052d 0x15ea694c3211429)) (q (w 0x15c1364d2b88be 0x84c66d8d2d8536 0x4a2697c243047a 0x2ba46114d31806e) (w 0x2f6c3c84c238762 0x347436947918c12 0x173431c4bdb8d9e 0x1e8e2ec87a29a3b))) (q (q (w 0x20f268dcd1b1065 0x34d64268d338d0a 0x20f269bc31f1969 0x1b4269cc8470d0e) (w 0xfcc41f4d3b85f6 0x34fe1f985069a7b 0x1b426a0c48b0775 0xf9c2f04d4386fe)) (q (w 0x20fa6a2c69b0492 0xf6c4c14d478a56 0x89c65a43e787ce 0x1664353864d0cce) (w 0x16ec11288329a93 0x199c6a5ccb50baa 0xb646a54d4d8b32 0x16643538d4d0c9e)))) (q (q (q (w 0x1d841fd877a9a9b 0x353413e825d0ef2 0xf041e386a7108a 0xeec25087608ef7) (w 0x1dec3008421080e 0xf1c2cc86a7108a 0x17542dd477b8782 0x184c6a48cb51a9b)) (q (w 0x199c1dd83fb0ef2 0x21143bd864d0cca 0x1dee1e085990d4e 0xa6a6a4c2631065) (w 0x28526a7c5bb048a 0x14252477b8ef6 0xeec1ff8d518792 0x128c20487609aa7))) (q (q (w 0x9f46a54c1d983a 0xf1460e87790c02 0x1dec2cc86a7075e 0x352e50a86670cca) (w 0x10843bc85d51a31 0x352c1dd8d5316a2 0x1dec2cc86a7108a 0x346650a86670cca)) (q (w 0x16ec01382e30ec1 0x1a9c32a8a150d2e 0x2dd268ccd190b32 0x102a5bac6a70b32) (w 0x9bc6a98517076a 0x1a9c3268ce30db2 0x2dd465a82e10b32 0x31f40138b510baa)))))))) (q (q (q (q (q (q (q (w 0x193c0728761078a 0x1a9c4228d190c9a 0xf1650a877b0b32 0xa0c55682991065) (w 0x1a9c1e2825d0bf6 0xb645bc8cb50b32 0x30725bac599142a 0xc3bd86010842)) (q (w 0x2dd45718655078a 0xf146a485990d4e 0x1dee29286d2878b 0xf142e0822d1065) (w 0x174c1dd43c58b32 0x2dd602e81649067 0x15a423e808b089d 0xe1c10c8388983b))) (q (q (w 0xf2c20f8b1c870f 0x1b521c4c6d716e6 0x28ca58ec55f0702 0x138c3f64a338d3e) (w 0xf8c2f04d199172 0x137427187f89a93 0x201c26f89329a97 0x13ac3fa4d539a96)) (q (w 0x33845384d559206 0x18d414c4ce18222 0x124a6abc3e30bba 0x162c6acc3b1076a) (w 0x244256dcc3515b6 0x25526adcd531aaa 0x137c4754d5d87e6 0x137c4004d5f8fe6)))) (q (q (q (w 0x137c4984d61925a 0x166c32a4d63900a 0x359e02b82969acb 0xa1c14b822d0bbd) (w 0x26d26b4c21304f2 0x359c14d49b584c6 0x13c216806c9acf 0x35ae0bd81810da6)) (q (w 0x27861d78b2b13c1 0x35b619583251969 0x211c6b7c3c51099 0xa6a6b8c67f0cfa) (w 0x11426b9c2450482 0x25aa643cc871aae 0x33f26abc3af081e 0x2345364cfd8d3e))) (q (q (w 0x68c36b834c94db 0x32b26bac15504be 0x35de2d4859b044a 0xee42d584f90d39) (w 0x37227cc3b30b5e 0x3761a5834d04be 0x26a43e081cd1081 0xd5c0e289de9353)) (q (w 0x1de6353877893bf 0x2e52623c6a5188d 0x26a464a4b958d4e 0x2a162b88a849353) (w 0x152264acd4b1aa9 0x1a8462245498cd2 0x3062b880c0988b 0x3b24c0c6ab1301))))) (q (q (q (q (w 0x343da40ed86d6 0x30fe3558c3e8f6b 0x33726a5c56d1801 0x95c5d74cdd8216) (w 0x1e4635087909aab 0x2f1261cc3b31871 0x1ab45e04bc5834e 0x30ae0028c2a9783)) (q (w 0x2eda2d3c5a70ef9 0x86c58e477d8d4e 0x2e3e2b48b8e963b 0x303a5dbc6a71829) (w 0x15c45684c0f8d4a 0x7f62b681fc95a3 0x2825b7c69f16dd 0x30f204fc09f0006))) (q (q (w 0x86c63040a185ca 0x30961d78c24982b 0x2b425aac1cb16a9 0xa9c1cc4ad18132) (w 0x30f655c8c868733 0x193a42cc8af10b1 0xb9a630cae30cf6 0xd845484c878456)) (q (w 0x35ee01181a09af3 0x2c864c185991641 0x2ed26bec4270921 0x11843f04bb58006) (w 0x118440c4d7f91fe 0x9f41364d818f7e 0x32b26c1c2971ace 0x361e18b8d858622)))) (q (q (q (w 0x102a6c4c3f30939 0x16b45b04d8b883a 0x363e2d48d8d876e 0x36462d585ad0c71) (w 0xa1c13c89f51829 0x8b411085de982b 0x1d945038ac69b27 0x365e0a08a709b2b)) (q (w 0x4446ccc2e3061d 0x83a6ceccc31b37 0xb641718cb904aa 0x368630285e89b3f) (w 0x2b465688d570795 0x20526d1c05f0db9 0x16c5e34da5837e 0x17d62fa821e9b4f))) (q (q (w 0x36a62dd8c0d0bc1 0x36ae0468143033d 0x99a6d6c56f0895 0x36be2fd85f900be) (w 0x31b2262c4c501ed 0x23ba6d8c1110226 0x26b26d9c7d308c6 0x2443b049ad810e)) (q (w 0x156c3684db5812e 0x17ec21086249b6f 0x36ee0068c6c9b73 0xaa41578ca30016) (w 0x2c006879e9947 0x17026dec941000e 0x101c36e4ccf999e 0x2de41684dbf8006)))))) (q (q (q (q (q (w 0x370e34289029b83 0x26ca6e2c3f30a11 0x371e2dd8ccf0c6a 0x26526e4c3f30bd9) (w 0x10b459a49958d3e 0x19b43294b358c6e 0x372e29588d48cdb 0xa5a6e6c0db02b9)) (q (w 0xfcc5274dcf84ae 0x37461f5803e949f 0x7d623f847b03e9 0x32b26e9c42d00dd) (w 0x18e21b1c36506c6 0x1aac1a44dd58be2 0x37661708cc09baf 0xfa630b867507d1))) (q (q (w 0x8226edc27d0691 0x16a4003800b001a 0x377e12683489bbb 0x80a6f0c2d70f69) (w 0x118c47d4de3801a 0x19644ab4de58fba 0x15b4291465992b6 0x36566ca8d2a9bcf)) (q (w 0xd3c1a6836f1bc1 0x37ae041829c9bd3 0xd1a6ebc2e11bad 0xa8439f4ded8292) (w 0x37c635286ce9bdf 0x37c26f9c0550ec1 0xd441a44df58cea 0x37e602a8a5a9bef)))) (q (q (q (w 0x37ee17d83711969 0x5726fec5150949 0xf0c2264dff8ab6 0xd3c02a8ab68787) (w 0x380e115829c9c03 0x359a700ce010691 0x746f94e0584fe 0x36e414185fa9be7)) (q (w 0x38261228da89c0f 0x1aea705c227199d 0x21225dfc505177e 0x383e4268e0d878a) (w 0xa6c550805f1b8d 0x8b4667809914b6 0x37726e3c21f1856 0x3772708ccd719b6))) (q (q (w 0xd2a709c315063e 0x1fa270ac6a506da 0x1fa270bc1110226 0x1c3fe800b001a) (w 0x13440c44e198ffa 0x1aac43c86509c37 0x2c7c35186d09c3b 0x16cc6474b1f8d46)) (q (w 0x4e43838a5114ee 0x387e03984631342 0x812710c25318a9 0x3182711c00d000e) (w 0x1c4314e259bba 0x218e479800d0016 0x2684713c12d1039 0x1a845574e29830e))))) (q (q (q (q (w 0x23bc1f98914955f 0x389e09c8e269c57 0x32b258ac3f31629 0xaf42804e2d9b22) (w 0xb0c31c86d5056e 0x34003886e8587 0x6fc3de45018016 0x13c0364e2f8386)) (q (w 0x52718c18102f6 0x361c00a4e33856e 0x4e44054d878b5a 0x4bc4094e358262) (w 0x20d408088a69c6f 0x38cc6c34e398fda 0x18e2161c2c30c2e 0x1f4a361c39b0d86))) (q (q (w 0x3a6c3c1af0366 0x24a42804e3b8016 0x3400387728a03 0x18e249bc9370016) (w 0x1b0c16186c11c66 0x1b060068ca08587 0xa5a361c25b1bad 0x10b43124ca184fe)) (q (w 0x172c38d879c9c7b 0xf2175c2eb03fe 0x1a7201ec3e50166 0x251a059c5af0b56) (w 0x10d421983bf07e6 0x1e764f289ae8e37 0x2caa165c2430595 0x2796483881b0ab2)))) (q (q (q (w 0x38fe3ff81b1108d 0xa5a720c2b50741 0xb843284e43860e 0x391e0438b869c8b) (w 0x272a15dc2bb0741 0x86456c41d983b2 0x1ba637485069397 0x4e456cc6811201)) (q (w 0x3ec4fc830e9c93 0x8f44b7871d030a 0xd4c511832f0e4e 0xe3c08b81b105d2) (w 0xf5407481209c97 0x1b8c36d873f0de6 0x61c19c857d008e 0x25bc38e86f713b2))) (q (q (w 0x1cbc29685290a4e 0xe4c5aa87270e56 0x3a607f80fd0362 0xcbc1e98235131d) (w 0x1b4432b82ff0d26 0x15f429285290a4e 0x1cbc3d389d90af2 0xe3c34586d70e56)) (q (w 0x18f42e3890c846b 0x16fc105843d0e7a 0x26742e18239047a 0x195c17f8693065e) (w 0x149429485270da2 0x23641c7868b0dae 0x82e14f8865120a 0x1b8437782a300f1))))))) (q (q (q (q (q (q (w 0x3fc02486db0dbe 0x6140c38b9701fa 0x1dbc3b1847913ce 0x2a8a024c1b10af2) (w 0xcbc0c3823d00e2 0x1b443d582ff08f2 0xa7c02485250416 0xd544898235072e)) (q (w 0x1a2c36b835106b2 0x10bc0d88117071e 0x126432890511b2 0x1241c980e912e5) (w 0x241443289031202 0x45c64a81b111b2 0x392472581830ae6 0x206a024c6810d16))) (q (q (w 0xd641ab89131b6e 0x8b469340798dae 0xa2414180c281d3 0x240c6ad89a68417) (w 0x157c6218912846b 0x277c3b7881b0e62 0x8e648385250af6 0x274a151cc7f0339)) (q (w 0x171e65583d38286 0x222a1e9c3d3033d 0xac443346df856a 0x14e439f46e18556) (w 0x195c19e46ef8a76 0x139e2738b52867b 0x1bce4e0822d1c11 0xd2a3d5c087183d)))) (q (q (q (w 0xf5c2be498f85b6 0x38024d3c4690c52 0x19742e449df84be 0x1ae432f862b049e) (w 0x281c53b85e90832 0x1c9c394872d0f76 0x18141ac89af0f3a 0x10660a489d2849f)) (q (w 0x286a2e4cc0d0775 0x3ec0c2465d8282 0x19f42cc890e8cbf 0x15f250dc911133e) (w 0x29dc4ec862f0d22 0x2a82348c72d0e5e 0x21c0cf4aa38b3e 0x36de131829896a7))) (q (q (w 0xa62700c52b0af5 0x31f46674e098122 0x392e37186ee9c93 0x20f2726c53d1035) (w 0x2a82727c9010272 0x8ac14d4e51812e 0x2bb60a18aec9ca7 0x30125b2c40316c9)) (q (w 0x113a548ca910d1e 0x4d436d4c05880a 0x16641128d4c9cab 0x395e096881a9a9b) (w 0x331668e827d1989 0x219a72cc48d0c75 0x164272dc2b3055a 0x345a72ec56908fa))))) (q (q (q (q (w 0x2cac2c8858d0aaa 0x1f3c40d8e5f95ca 0x6e40da81ab1206 0x6c43fa8907034a) (w 0x4ac6088afa9cc3 0x398e1538c8e9823 0x7043fa865d1035 0x2343e789d3038e)) (q (w 0x19760d280870126 0x66a732c05b13a5 0x1292733c1070282 0x3992734c65515c6) (w 0x399606d82990c62 0x179635e85e50a0d 0x7043fa85c71035 0x6840cf80db038e))) (q (q (w 0x2b222e3c65d034a 0x14ac53b8903179a 0x26bc3ce872d0a4a 0x169a3cec60506b2) (w 0x2ba2256c4ad07a2 0x29145df4e6b8ea2 0xde44334bbf940e 0xce40388b249cdb)) (q (w 0xca44334b25830e 0x78419183a106f2 0x39c6038829a9cdf 0x2c92696cd2d1899) (w 0xe2a739c4790dd6 0xaa4433438b956e 0xc8e7378323055e 0x62a1bac3751cd9)))) (q (q (q (w 0x3802390c3390e42 0x15ac4814e0188da 0x39be04387ce9cdb 0x2caa73acd170b21) (w 0xae4732446f88de 0x171c0cf81a10f9e 0x15c45a54e778cba 0xad45fe4e799216)) (q (w 0xdfc1c0886697fb 0x25bc38e8b249cf7 0x1b4c5fb855e9cfb 0x11242e0455f8c2e) (w 0x180c3bd4e7f8536 0x29dc4ec862d0af6 0x37ba3bdc72d0e5e 0x1d5c5964def88ca))) (q (q (w 0x3a0e574863a9d03 0x28ea742cbf70a99 0x142c3284e878d3e 0x2adc5dd87269d13) (w 0x17bc2f3890a9777 0x17be301859507de 0x1a7c73d80cf10cd 0x193c2f786cc819f)) (q (w 0x14b444845ef8d3e 0x3a3630b88669d17 0x1dba747c12d066d 0x175c6774af995f2) (w 0x3a4e02c89d29d23 0x6740cf810713a9 0x306c276858c93ab 0x73473685c69d2b)))))) (q (q (q (q (q (w 0x399c65583d28b8f 0x3996732819e87a7 0x2754046814113a5 0xf4e0e78cab07a6) (w 0x345a4eace650341 0x39962c6858f09de 0x1b42736c2790705 0x113a74bc69f0cc6)) (q (w 0x34ba63dc96b18f6 0x18ea678c24919e2 0x1a543e74b5b96b6 0x3a366788e8c9d33) (w 0x2e2274dc57111d5 0x1ae44c2865709aa 0x347431e860308aa 0x3a76484890d14a6))) (q (q (w 0x18ec53a842b0775 0x2b3e3538ace94eb 0x273a099c1331ca9 0x2b5c2c849cf8ad2) (w 0x39562aa855902c2 0x163c2c8855915ad 0x2af658c8abc9d3f 0xfbc2018c9f11d5)) (q (w 0xed452e8400993f 0x1b42750c69f0762 0x19a42e44ea38cd2 0x12f453a45c98b32) (w 0x3a5c2ad881a94eb 0x3da752c35106ae 0x109c06a86d50ce2 0x13d42768cf70852)))) (q (q (q (w 0x75474f858d15ae 0xd441ab881b0ab6 0x2efa67bc56b120e 0x26ea753c52b0272) (w 0x4cc14f8ea9849a 0x31f40088d1114b6 0x229c43288d9199e 0x1dc5ab4eab845a)) (q (w 0x1482756c1850312 0x296c00885251d26 0xcdc126812b16ae 0xb4c171864b137a) (w 0x3aac75680fb061e 0x23ac27386ef141a 0x240435486d90ada 0x8b4295853b0a72))) (q (q (w 0x1c744ec899f1522 0xe4c393872f12de 0x219448288d90372 0x244445383591206) (w 0x69432e888289cf 0x14ac5aa8a910fea 0xd644818dad1202 0x139c41e8911114e)) (q (w 0x21c155829a9107 0xc3c17987cf10ce 0x267c548822d0b8e 0x2d543fa810d063a) (w 0x220c2b789010a56 0xd6448184e7107a 0x244c4458911114e 0x220e33e891089cf))))) (q (q (q (q (w 0x243a4dec67d121d 0x139e27388839106 0x7f2749c599199d 0x2ab63008aad00b6) (w 0x27e609c89f91d4d 0x281c2f2c5e50671 0x1c9c394871d13ce 0x14ac09c83931d4f)) (q (w 0x2d2c354890b1202 0x229c48983590db2 0x27e2755c9030372 0x27e639387290e3a) (w 0x1af41af84130959 0x14142bc857b0d76 0x1d743b787b9172e 0x27e4621829f1ce6))) (q (q (w 0x15b4480852b0272 0xd6446c8eab0dae 0x139c34588a71226 0x104e48181b90c82) (w 0x3a9c4fc86a71215 0x2e5a256c1390a56 0x39cc485875d07e6 0xa7c45381391696)) (q (w 0xd6429584ad1886 0x240c0dc88a71226 0x31e2256c41311d6 0x2d242be86570b86) (w 0x281c53b89d90d72 0x117c394872d0e5e 0x12b4225890093f3 0x1f3c15c863a895b)))) (q (q (q (w 0x243422a84610c06 0x281c695857b0d7a 0x2d2639789d90e52 0xa642ff8455180d) (w 0xab430682570c76 0xc5418f8866980f 0xacc18a886698f3 0x219c17485a69d57)) (q (w 0x18f430185d90d72 0x236422a845b0c76 0x301c63c42e98d16 0x3abe3938a3f180f) (w 0x16ce2e285b30e81 0xa642ff8071193d 0x171412b8c788b8b 0xeb438945c58dae))) (q (q (w 0xa7c31783d70b66 0x27e42be86030b8a 0x178c757890d08be 0x1904345890511b2) (w 0x1c9c51f84fd0dae 0x1cbc4ec872d14ee 0x16ce5a485390a76 0x1fd22e2c2ad1d55)) (q (w 0x2d5c0be80ff03be 0x1f3c03382871d5a 0x1184174863b0dde 0x241446c845508b6) (w 0x14e429d852510ca 0xba6095853d1036 0x1bbc75680ff16ad 0xc843fa445b89d2)))))))))) (q (q (w 0xba42be845b0e83 0x241446c85c5164a 0x1c744b7864110ca 0x27643948a070e4e) (w 0xba64538b490e5e 0xba4486860513f1 0xd641c985b31216 0x6e427388a71226)) (w 0x12b420988eb1206 0x5d3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,174),(13,13355909257),(30,941344690694856838),(34,940939013525403965817992208413),(36,554664543257619266161661435929),(60,604182749476713477929618087995),(77,76473745596118427655340192),(79,927837191354318991),(80,1099011912359174291),(83,9224493566766748229813),(89,16711983320),(92,7711639835105849180297),(96,932332544577454225),(103,76473524199131605439324246),(106,8117414157133615882380),(110,75564800543955386132258950),(116,130307631472813),(118,8117409665079062012051),(129,8296213655892576140887563882840074),(130,16617195862012035563948715911994859530),(153,117570471193471488694116358),(175,981886983952629915),(176,1026944424327389391),(183,121508115734677),(198,53199119357155448965939336),(236,8302034746649273950361),(250,72845492303137862524829848),(251,12987052816778589241376),(254,75566276427614066379538574),(255,1378164161628233746),(256,194621209362531),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(261,8744693534779314937998),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,16242262243),(273,792729753027223687),(276,1121530463137759433),(281,8966153550553152667782),(282,614085964939644587544234295328),(284,4482907727742357641761445990760480),(287,109962371203209),(295,170161290326082713192072152560028587786274),(296,1013397337668722827),(307,837765199746654346),(308,1053944579064430763),(309,1053937981860438154),(310,1053944578930204810),(311,75566534713553545852207242),(336,123616834470152191827386402),(337,8191075032088930500694),(338,1026942225639629000),(349,869298093786661009),(353,1139548710609158337),(355,1085473625686147217),(356,9187505493132019638479),(357,1080969475564880044),(358,1080969475564880016),(359,75264635363109006095352008),(362,13429788193594314203180),(371,1089973375546343570),(372,5111768926687240051737570595840031),(373,4427745561524495081490),(375,127008761307271),(379,116560246309013),(384,127558852591751),(401,869290945887281238),(414,1126033512672960563),(418,8191196638075767971982),(431,1441220604597805088),(433,68915893012529460567990440),(442,869298643206905942),(446,8966117539901095518355),(451,1135012671898730652),(452,5091464235976343905000251899576454),(453,9298010295745513750670),(460,37783101309053012338253841),(469,127558852665479),(470,14794739153262386675778),(481,7674777890850203615367),(482,1094503917570736158),(489,8191142586083542507606),(495,9335174032309725266120),(499,1094503917571219657),(500,626473226892803397595906343085),(507,1126033510123397274),(508,827043686533867342118183862342),(512,5132068675008003069529822743593160),(521,5111768926686797329879801566601247),(523,29319808829428677921341469),(524,6899789433930282745942),(528,1126029114627170474),(549,16309272795),(567,8412728726838752960665),(568,1589832797848731696),(569,1026937277300465809),(571,8671005664617535496397),(572,3547423),(583,1067481219825541326),(590,4612172457219889520669),(598,5111768926687350732202012853149727),(610,1103480874954039442),(627,9298276029014987161665),(636,136904567423128),(637,9150598492535645274264),(639,16309297371),(640,1008905284121591904),(653,9224371956933029609619),(665,9224218816399394660499),(676,1139544312226996437),(677,1026942225773822109),(678,1139536064883155144),(687,626473226634485901031325933725),(690,76170628670473784838586524),(715,1058442130840871051),(717,15705358563),(718,16242229475),(719,8191291231262410662027),(720,26296350451642499535708185),(721,1121523315976560841),(722,1085491219147604103),(723,297140974714950986839901093940),(730,626472924476876542457211945160),(738,1121528810246103126),(739,6457076545422457315345),(740,626471715551029907880077263014),(741,13724918087124272185396),(750,1080992019110232232),(751,74962293209726508034556072),(752,1117024664621220008),(754,63145348290970494991996903881989120026),(759,896345062003811547961881935958),(762,138004951490731),(771,9335079445721628926112),(782,1135039063399416012),(783,1135039063399415980),(784,1080994218401956012),(785,623997044324487282064988283088),(786,1135039063399170220),(792,96768768532615),(799,9224471048769685373140),(812,9298249016208954138736),(814,67101840065188679144448033),(815,1288112508703596570),(816,36574175493945280184918033),(822,8966135550450710519986),(826,75567014414489848808702132),(827,1117027414004367540),(828,5111783787408652626005325860470984),(829,1135043461982617780),(836,1837534626316075094),(840,97020761645099918557577248),(842,34155069322960886986653713),(864,8929251051358054056050),(865,1094503914685292717),(877,14351864145614343323654),(878,8486502186836680622214),(879,106114751537238),(880,810745251450986582),(881,15089733908562725388294),(882,15089887040847405711394),(883,11843372707404541722672),(884,27808651491857247890653210),(885,3547451),(886,309519165923766794971811274812),(887,123315045737123898500644930),(888,3481873),(889,9150666051479267582127),(891,3449113),(892,3547417),(895,3416349),(896,5050916748228279694518374927663136),(900,157784281055264),(901,1058448728514674830),(902,8191291231262544846987),(903,14794739135668052885538),(904,14499591248083033849922),(905,1801505829297111126),(906,8228094636420488282251),(907,9224457533572756660429),(909,827014676888993628745944915982),(910,3383611),(911,3416379),(912,18136064199188363872485390),(913,932333094467453063),(914,80273610948675),(920,3547457),(921,3219811),(922,14020088512500852293692),(923,1765477032278147158),(924,14647165200672710262850),(925,3219787),(926,14942313105852063088706),(927,15052993570294320398402),(928,16710811672),(929,3285347),(930,3023183),(932,3481935),(933,3514703),(935,3383639),(936,9187573055923462873301),(938,2842945),(939,2842911),(941,3514715),(944,711649014735487006),(949,34155991763778151360233489),(950,5071201630995395302386007379427467),(952,9224493566767822184658),(953,1035908187906162790),(954,1089951383434608754),(956,1094504467595583690),(957,6511279955996864819152294406127648),(958,76171292834334579537576138),(959,2974017),(960,3416427),(961,9335178535356912246957),(965,1080944184179867760),(967,1085492868750647503),(968,1139543212648267957),(969,702641815480746012),(970,1657421977235587176),(973,194068164771872),(974,36889322378087165664110766105249144880),(975,1116972981198831736),(976,3579064710499651502097),(977,136905372598441),(978,8191291231262477500551),(979,3449209),(980,11585118278274758623261),(981,8301877102517555536017),(982,1040455770683261063),(983,16980533470),(985,1878069771338743868),(986,1026919683100868776),(987,104576695564619044209549341),(989,3383659),(993,86441553801713006451875865),(994,136354476007629),(1012,684627416971264024),(1031,711653963477475462),(1032,16309248207),(1048,1441187618846146589),(1049,9187528014429429596364),(1065,1067478470241165512),(1066,1121528814205984976),(1068,837768498281513018),(1070,864771402066083904),(1071,1085489020191482032),(1073,927840490828922958),(1075,98967590600790),(1077,981864992377716826),(1079,1008886590141939808),(1080,7822338331537795268742),(1081,1053937981860438171),(1082,75566497644411818020651146),(1084,9224425995178608017555),(1086,34156139261156903793066016),(1088,1135006073687965820),(1089,16644980822),(1092,8191286701821508370577),(1096,12765561280206010277917),(1097,116009685147786),(1098,68613440138143526198296711),(1179,1035926881885814886),(1201,27808651527870649867649046),(1202,900812295659192457),(1203,12322934001327489499206),(1204,125359158403281),(1205,999912930287362190),(1206,16643981415),(1207,3383583),(1208,2629919),(1209,1445673074652561430),(1210,4612122915974116802589),(1211,1292568831210160160),(1212,9150666047626010296409),(1213,10551947470165694996502),(1214,5801383230797183359292692140400662),(1215,869298093987979421),(1216,1094477525197996179),(1217,1094503917638443206),(1218,12986944725439260139551),(1219,2892063),(1220,1589788262728384526),(1221,8855473062466563088465),(1222,8855148803293056737310),(1223,9224218816401206624403),(1224,11946762390),(1225,1508768004556062768),(1226,1139544311555596466),(1227,1126003273486385179),(1228,8855139778499468304443),(1229,96722109052197495596605472),(1230,1884281),(1231,2031846),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,1562766114872803342),(1235,111234162421339913628229664),(1236,1008911880251637793),(1237,1094477525801844870),(1238,8302034728504513446033),(1239,1441220604597854256),(1240,138555110105300),(1241,936862535503962271),(1242,9224435015571264102539),(1243,1126002723125698587),(1244,1139548161054187691),(1245,37781330205425513064038426),(1246,16241336406),(1247,76473450479742294387597524),(1248,127558852821167),(1249,1121528813870399663),(1250,9335178538109382574258),(1251,1445673074652528654),(1252,19647258394216945615552526),(1253,136352328163480),(1254,37782916796570231252451357),(1255,1085491219751624864),(1256,8191286710067912761498),(1257,80273610948694),(1258,67101877030743771349893206),(1259,69521425919072440157798539),(1260,3514721),(1261,2892097),(1262,1445708812874547232),(1263,9224214307853374431371),(1264,72846193360510994770821273),(1265,1292586425543950368),(1266,8302030247994227081244),(1267,3383643),(1268,2892123),(1269,3121499),(1270,1134987379708313724),(1271,9224218816400804126854),(1272,9335079445721024561305),(1273,1139536065151606984),(1274,127005405601962),(1275,67705712620638843091812430),(1277,139105000005852),(1278,16913465468),(1279,869298093920985248),(1280,1139516820342284448),(1281,127005539819670),(1282,2892119),(1283,3416445),(1284,16644833376),(1285,932341891634380959),(1286,14315123807345938333762),(1287,139105000005820),(1288,16779059359),(1289,16644522042),(1290,16644292638),(1291,1441220604597854240),(1292,8191142586633432547467),(1293,136355214286934),(1294,1013412731167121555),(1295,1126033512875180210),(1296,1126003273486450827),(1297,1441187618846318624),(1298,7084265876919165763648),(1299,82473171107974),(1300,1058448728581857446),(1301,1062978718233223343),(1302,932341340804694166),(1303,136355683762240),(1304,16241918016),(1305,1139547611231699122),(1306,66195256358414255779225661),(1307,1094504467595583658),(1308,16980361435),(1309,16779059407),(1310,127005405601934),(1311,3383631),(1312,34155733468823776722681870),(1313,29319698112943135964528654),(1314,3416411),(1315,9224466540772346970290),(1316,9298280537558256320614),(1317,12765664863547799822362),(1318,1139547611231748312),(1319,10588913033502559690766),(1320,24181431293125797785845777),(1321,1121524407836917846),(1322,1085473625686253728),(1323,2031845),(1324,127558852591791),(1325,127005338452110),(1326,1126033512673812693),(1327,1134992872366907451),(1328,8929061886975671803965),(1329,842269348726947979),(1330,9224218816400803971211),(1331,8892344067255361183910),(1332,2398292919958622093326),(1333,9224430485583491883162),(1334,842269899086880907),(1335,8670987641972487217325),(1336,999887088878043283),(1337,1982567),(1338,8892357585753643548848),(1339,3481969),(1340,94018647244934),(1341,1135030266030686301),(1342,1126029113016426669),(1343,1135039063399211180),(1344,1080987070167130256),(1345,8855301943827295961232),(1346,1040445877024710791),(1347,579423041812259353445935464586),(1348,6494024117452704669832),(1349,3023211),(1350,199565723009056),(1351,619040749994478365764264083594),(1352,37783396411922745173442592),(1353,1135037413930401964),(1354,137451504312474),(1355,226503757889568),(1356,2398346977998832664602),(1357,2028448957264014187361744988487686),(1358,2028404384168011861222355525255174),(1359,8191291231259122057351),(1360,8633913992245169733770),(1361,4746633555503714060875136652066958),(1362,309514329630138468605683433504),(1363,1126029114626760843),(1364,8670969634171181908110),(1365,72846488503903778604712080),(1366,619041052447325728451333800075),(1367,1139543212648317098),(1368,1117027414004408500),(1369,3481963),(1370,1139548160517701813),(1371,103915594293390),(1372,96218677321870),(1373,788221204657979531),(1374,1085497268072161446),(1375,1080977166776803345),(1376,1085491220020134095),(1377,7637740263871517638790),(1378,770207355635908746),(1379,14020088508102268911676),(1380,13577366650333239574576),(1381,8412728729038447386824),(1382,7084252354570109820987),(1383,1094503917571096746),(1384,38884584380628900704251967597477707910),(1385,8855301946026721869968),(1386,7084401006900703273116),(1387,1121521666642092236),(1388,14630723674),(1389,343046002986612182106297226791240108458128),(1390,1026944424931451080),(1391,14899962043),(1392,1080969475564863632),(1393,1126033512673747122),(1394,1013431975707648145),(1395,106115020226720),(1396,1085492869623087313),(1397,9298280542513307254996),(1398,8191075032089131884683),(1399,14020088505352482938909),(1400,133603213492374),(1401,2398346963154150572054),(1402,1126033510056149146),(1403,1013431976714641568),(1404,1589803657770450970),(1405,981870486445580315),(1406,24181431311140196295327761),(1407,119310837670022),(1408,12987016787981636993041),(1409,1126034063570518203),(1410,1139547611231781084),(1411,23879015370781403396653070),(1412,136905573990569),(1413,1292586425544015904),(1414,29319845722898681519357974),(1415,9224371956382669840538),(1416,10551929440923711389721),(1417,133605831098555),(1418,264946977058585753522872246294),(1419,309504657042854804172140847118),(1420,127007620407462),(1421,1292566082363932698),(1422,9335151509361906786461),(1423,1139544860909068461),(1424,8966176093294126809288),(1425,1441220604597633053),(1426,6369384770448288444354576615989274),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,1026944424662892697),(1430,104576031414278396255133725),(1431,1126034609567867050),(1432,29319698112917294823981078),(1433,29319698112917294823981070),(1434,9298244509318241714317),(1435,10551803340134145040406),(1436,16309272763),(1437,309517654212968340240143351840),(1438,515043509127709532471063355532),(1439,999913480378343563),(1440,29319845736440270149648410),(1441,9224430485583491711115),(1442,8191070525190499868814),(1443,29319698112943136233275424),(1444,6511086799568447034869193739042848),(1445,16309379294),(1446,37782916796576828725092377),(1447,132506655146153),(1448,1044962122311254216),(1449,8191142586633432547473),(1450,4464548965583463874585),(1451,123615100291544634567647238),(1452,10551893412126692425745),(1453,106394364519677170971017248),(1454,8302034751047790174353),(1455,1589788262728417302),(1456,75566571647587286204924108),(1457,1657439569421631592),(1458,8670969634171249090695),(1459,1026944424931295389),(1460,68917073752784910748811421),(1461,34156139369260889183813712),(1462,8191286724910715617415),(1463,5132053817914142915542930924675276),(1464,9224214309502306197658),(1465,8486502187386772472008),(1466,8043694749126906568850),(1467,127558852821161),(1468,136904701657257),(1469,1562802403186180128),(1470,29319808829438021958082586),(1471,1126033512673779925),(1472,1126036812349587637),(1473,792729752825897095),(1474,8043708269824413597895),(1475,1085463728873414798),(1476,1121530463808970968),(1477,9224430486133851676826),(1478,1058449279075868826),(1479,71032878431577794735104200),(1480,119861331779735),(1481,1126036812349456565),(1482,1094503917571219669),(1483,12765561280205473407007),(1484,76171551088751611135893706),(1485,623996742166823858302160109778),(1486,1508759207657734176),(1487,3579082724901046706193),(1488,76473745663678469648425178),(1489,1139544312227045589),(1490,72846377854976078946623630),(1491,76473561196237732687126728),(1492,16779059419),(1493,76171477315286115515252910),(1494,1504311682318065678),(1495,1085463729074946190),(1496,9224218816401005338781),(1497,66497229585940075653529739),(1498,981886983818403975),(1499,73450951463264434129682638),(1500,9187573055923462799573),(1501,97023270681558898174058522),(1502,869289846577012881),(1503,8458383848191200402402953375744026),(1504,76171182131347190535807180),(1505,37782289463144990367801366),(1506,10551947485558790660121),(1507,792729753094414482),(1508,626473226634517447122257297612),(1509,8191075032088662122631),(1510,1013431976714305617),(1511,10551929440373620023313),(1512,1878069771875745852),(1513,13577366650333239771216),(1514,8191286724913870004363),(1515,4169432579004432777248),(1516,12765709898993713274909),(1517,76473782525637020488368316),(1518,544757697290793403921059741836),(1519,119861331779730),(1520,9335178535359059763379),(1521,9224435015574619922637),(1522,75566571647587286406349006),(1523,12765628834750780817487),(1524,1139540462862303419),(1525,9335178535360200933549),(1526,1441205211435073561),(1527,14020088509751939129436),(1528,1085494518957547718),(1529,15772401851),(1530,132506990485703),(1531,132506990485680),(1532,1504253408134668358),(1533,75264524660127665212891353),(1534,869298093920854161),(1535,1085496717980950733),(1536,15772401883),(1537,37783211944482009621430304),(1538,8191340771408537043083),(1539,827019513293923983377948131407),(1540,1085463728604979342),(1541,1044962122311000233),(1542,127008761258150),(1543,76473524203656097062863002),(1544,557140121104906302173015924763),(1545,1135043461982617789),(1546,9150670531985795309741),(1547,29319845686869884500394006),(1548,9224218816400468451467),(1549,72846193360510996046315680),(1550,1013423729169260689),(1551,1013412731167154318),(1552,9224430486133851660442),(1553,76171219020334487710736585),(1554,626470808782878213465190285513),(1555,238048629981216),(1556,194068164870176),(1557,1089998115900219527),(1558,29319845736440270149992480),(1559,9187564044325960188108),(1560,75566534713562343287373962),(1561,1044962122311344334),(1562,76171514204269013838307544),(1563,623997044361412295409798979800),(1564,9298280542513911234761),(1565,8302034753246746378385),(1566,576949579732901759349121204358),(1567,1121529913046163637),(1568,932341891634348177),(1569,11806479192865622065184),(1570,1139539913106481325),(1571,1139547609687875765),(1572,76171514204266814009647305),(1573,102815478497427),(1574,1040428282691272873),(1575,1126002723327811738),(1576,9335178530961013186717),(1577,16980467934),(1578,1126003273486385299),(1579,544755278406032920444406988938),(1580,5050916748228279694518374927654944),(1581,10551947455322220896270),(1582,5829873742162616893457),(1583,1094498968963530930),(1584,76171551124784806201032882),(1585,8265082710607321956496),(1586,9298244509318174679241),(1587,9298023808193931911324),(1588,8633913992245169840270),(1589,309519165923712737481087778833),(1590,788210208669253766),(1591,1085495065357689003),(1592,596754805312387332284288794768),(1593,8043465016613079097377),(1594,11806208973588706598929),(1595,1040450824424702118),(1596,16711516246),(1597,594278926894230729243063615630),(1598,127008760782983),(1599,87421308977238),(1600,1121528813870399654),(1601,9335178522163913654445),(1602,1053963823470960778),(1603,8929061897423448850567),(1604,139103993340111),(1605,1121528814205796553),(1606,9335178535360066445485),(1607,13577312602188029493265),(1608,15772115115),(1609,8264843975289668640829),(1610,123155503849561),(1611,7600896314770914394139),(1612,8855274911783164182555),(1613,12987070831177165439005),(1614,9224457533572756381866),(1615,827014978715124580234686021646),(1616,851276548451680422),(1617,8412584591307564245134),(1618,68915892971992665942253714),(1619,70729134154481968390389898),(1620,8191142586633432514695),(1621,8191142586633432539271),(1622,8412526042313250930856),(1623,842269349062525062),(1624,9224218816400871252138),(1625,9224218816400871252141),(1626,810742502202261534),(1627,1661872248267030542),(1628,864790096045736000),(1629,58035339234529919429312576),(1630,8892118868581959295122),(1631,97868280176775),(1632,9298285049412207788210),(1633,7084337941660231131200),(1634,623997044324487282614945054891),(1635,815247750492995727),(1636,8892118868581690892434),(1637,1126002723126616218),(1638,69823103782471361639809159),(1639,1040455772562309254),(1640,1094503917571063974),(1641,1035933472713662528),(1642,1094503917638443174),(1643,137451504312490),(1644,96768768688297),(1645,11745444009),(1646,999886538719502471),(1647,121510666330258),(1648,999890387480076435),(1649,6862977020473640075402),(1650,1139539913509036205),(1651,9224214306203972616334),(1652,1135026963334570077),(1653,8264857502583775559738),(1654,1013397337601654926),(1655,8892375604000980631728),(1656,9335137971073623384233),(1657,12322906976431257542726),(1658,12322906976431257542670),(1659,626472923812424382558495023163),(1660,788217355763310608),(1661,71032730812578761746538634),(1662,1139547611231781052),(1663,76473782561672416254722220),(1664,127008962789582),(1665,15504023758),(1666,1630427866926506026),(1667,8633787863964255625246),(1668,623994626140594960057253593259),(1669,623994626140594960057253593254),(1670,121510196109458),(1671,1013432525933666450),(1672,1040455770549117063),(1673,6457072074813548388382),(1674,1130531065322496166),(1675,1026944424327389329),(1676,9150422813659485626426),(1677,1085466478122352670),(1678,1121528814205984944),(1679,5132014197787112834019089901265062),(1680,1062978720112394410),(1681,9224457533572756398253),(1682,8265100726655300206736),(1683,130303873360038),(1684,10604453918),(1685,12987016787981905813536),(1686,579425760714622238660811366566),(1687,128655344132265),(1688,65289410570967669760229521),(1689,10604142622),(1690,16241639454),(1691,1121495274805772318),(1692,15436333086),(1693,1139548161054572725),(1694,8043492043707663343646),(1695,12765628834750780792858),(1696,8892357580805304320145),(1697,9335178535359059763357),(1698,16108036313),(1699,8043492053604476100638),(1700,1117024664621293736),(1701,15772377295),(1702,9187573052624927580329),(1703,8523413671788208767118),(1704,8043735295270669844679),(1705,1117015863091470423),(1706,1085496714558021774),(1707,70730351783723065471516810),(1708,1080981022584717456),(1709,136354475475033),(1710,9298212923638247186507),(1711,927825092632322126),(1712,8634085116382599127127),(1713,8929233021562488823895),(1714,9224466540222524047538),(1715,96768768655499),(1716,74962293173675167537553581),(1717,5132068666241372136679530912972944),(1718,1121502421631352862),(1719,1058472916629209118),(1720,129203220455454),(1721,128104850071694),(1722,56826413392388494615232651),(1723,70730536080009972552138919),(1724,4612208486566060097565),(1725,8191106557836413485191),(1726,8744765612167649624208),(1727,9298086833846011830353),(1728,7600761199081552486428),(1729,8744810635517526139046),(1730,8412584589108406747304),(1731,1008885483583037465),(1732,37782916841612276182507549),(1733,981899631557959818),(1734,9224430508676457644238),(1735,1126029114828603598),(1736,16175112368),(1737,74962293209725405033259175),(1738,309519165923789313519502458912),(1739,999887088878067859),(1740,133601804075155),(1741,133601804148883),(1742,73449327879534231757643840),(1743,601696894136758918143689146432),(1744,13356005721448725102634),(1745,69521425914549045226987654),(1746,7084252339176946802713),(1747,792729752087707787),(1748,9150666051479267508390),(1749,8191142586633432572043),(1750,16309248159),(1751,75566571647587284057178284),(1752,788217356098846858),(1753,8265069165717538734161),(1754,7637740263321761865758),(1755,1058442681200525451),(1756,76171551088751611135492266),(1757,564555066033151200969620537478),(1758,1116991675178483832),(1759,8671005664617467854987),(1760,616566683636709935784840757392),(1761,15033327712),(1762,12765628834200420999194),(1763,73148904471297911954989215),(1764,13355924648408021327914),(1765,9298023757610624966720),(1766,8043492070650799120522),(1767,1058442681200779430),(1768,1049431082355728518),(1769,1067447680156934282),(1770,8892389116999019921579),(1771,133603280773290),(1772,9298285049412207788219),(1773,9224439493333106442413),(1774,124806650757288),(1775,1126003273486450731),(1776,1026923531391565992),(1777,68915413320611904489603206),(1778,8929151952371149840465),(1779,9224358440635784052890),(1780,75566276283478535056892058),(1781,788223404419457159),(1782,6936818042713054355603),(1783,153824247165813226898073070772647151149090),(1784,1139544861982556347),(1785,5829869268257387700254),(1786,626473226892803394847127330996),(1787,1126002723126591549),(1788,1040427732599791755),(1789,9334903784442218922014),(1790,995412080042664082),(1791,626465670110198494160244326538),(1792,106390084321065885076029457),(1793,96218677100679),(1794,851276548451647627),(1795,76171551088751611135533226),(1796,932341891634380939),(1797,1040455772562333830),(1798,1094501713648107550),(1799,1040418382992457758),(1800,9224394456786271568042),(1801,16711966892),(1802,1139513522210095258),(1803,716155913770188824),(1804,810742502202212376),(1805,10551929462364255281166),(1806,73753441168057331587858579),(1807,2292167328366708793777896890294289),(1808,9224218816400804126867),(1809,8412526040113959207050),(1810,623997346814237107109959663784),(1811,981870484633411611),(1812,86446239585456102966550542),(1813,8265123242997524987979),(1814,8892141388229699272872),(1815,684626314707345437),(1816,544755279439118145865691332752),(1817,16174817457),(1818,711654509138894875),(1819,6862891406993494630427),(1820,837756402310529047),(1821,564555065922452710034360025104),(1822,1135039063398908045),(1823,8486213926217247629345),(1824,869298093920878737),(1825,98418103279786),(1826,1126034063570387131),(1827,1085463728873529489),(1828,1040455772562309263),(1829,20771215915288153484462596383238602758),(1830,702630267856855126),(1831,981871585957208091),(1832,70729798237268071574225031),(1833,96768768458887),(1834,616563056637872164559224307869),(1835,702608824829468699),(1836,1085497267669303441),(1837,1085466478122491990),(1838,1013428677307007121),(1839,68917073752754121000296593),(1840,999846400638591007),(1841,13577312602188029632529),(1842,68917073752787106550456465),(1843,5903674262249740066958),(1844,9224466535823671967890),(1845,75264598474125008059506897),(1846,7084401006900703223964),(1847,788217355561517072),(1848,96768768655375),(1849,1072109273213833035960054702106),(1850,68917073752784911016919185),(1851,596754200775622993576242716705),(1852,1094488519575683158),(1853,1139514620849135702),(1854,1022591671642417824964089733146),(1855,69823805015482679726301350),(1856,86744375574962615928217629),(1857,8892393618399490113712),(1858,76473450484243694521901232),(1859,139104530211023),(1860,75566866831519613510705330),(1861,12765583798204147130397),(1862,626470506403628659943610376278),(1863,11584825526706189361181),(1864,75264524628598618456662192),(1865,8966176092742692946054),(1866,75264524628598619127906464),(1867,1139547611231649980),(1868,356560886641789438177816338458),(1869,122606217510990),(1870,4237620746669234460662955649243027908868931615),(1871,75264044999740253589995677),(1872,626472924476872042156656443605),(1873,9335178534809304211644),(1874,626472924476804406787445334075),(1875,794795288101094706618315530266),(1876,51686190767310239200182298),(1879,794833072272504096230570901583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ca22dc2570bfd 0x20f420984ad05d2 0x9dc14185fe85d3 0x12b606882ea8827) (w 0x18ec31e8619185d 0x18662428d408b67 0xba444549f98b66 0x27643018b5a85d3)) (q (w 0x1fd4156872f169a 0x240c1908c790726 0x139c453891306b2 0xba46d689010a56) (w 0x2d6e44589131206 0xb1616282bf10cd 0x2d6c3a0c1cb0e81 0x39e25adc4e71206))) (q (q (w 0x2d2450388eb158e 0x229c1ac83930e52 0x24042958b5b121a 0x244c48182e91b5a) (w 0x139c48187411116 0x17162e284e685d3 0x281c4ec86831d39 0xd6448187290e5e)) (q (w 0xd642e283930c4e 0x243c27388a71226 0x24225a4c88b05d2 0x30be1168b5b8d06) (w 0x2fdc690809918c5 0x391c14c8d1d0c76 0x171463c82570c1a 0x371c5ad45c589ce)))) (q (q (q (w 0x20f42e282e9121e 0x327a2e2c88b1692 0x352c2ff88eb00e6 0x1f3c70089010d5a) (w 0x95c48182ab0506 0x2d2461782969693 0x1c9c3978a3f13b2 0xd6463c839304ae)) (q (w 0x243c27388a71226 0x1714486888b05d2 0x2d6e07d897a9693 0x30be038824d14b5) (w 0x30a64fc56f1801 0x21c0e882ab00ce 0x15ec3e7881b08aa 0x281c4ec8e01008a))) (q (q (w 0x1ca4397871d13ce 0xd6463c83930e4e 0xba448784e7114e 0x350648989030a56) (w 0x24026a5ca731211 0x2d2441e8c9f1a82 0x2d262e2890d1116 0x196c2e182a10c55)) (q (w 0x1ae44d389c10e7e 0x2764484853b0a72 0x29cc5a68a0714ee 0x1fd4394872d0e5e) (w 0x241446c83210726 0x243c453835910ca 0x269e2e189c08cb7 0x222c273865b1205))))) (q (q (q (q (w 0x242c30282e9043e 0x171448689131692 0x230427387411182 0x30bc19c42e99206) (w 0x1b3a273c1391342 0x196e33585c585f6 0xa5a3a0c2b319e1 0x2d2615682571b26)) (q (w 0x219c2e2c2ff0b89 0x241c35086091692 0x1fd428580489693 0xbec18986510da2) (w 0x1a7c45382ff05e6 0x2fdc6c98d1e8093 0x219c30b82ad0c76 0x241c34f86d90092))) (q (q (w 0x24444de87411222 0x9b414b4c9f907a 0x327c4864cf19ace 0x243c2f789b2993f) (w 0x118433e852511d6 0x1eec4ec857908aa 0x1c9c3978d5b046a 0x1f3c17f82f30626)) (q (w 0xa7c15c8e5b072e 0x166a11ac9111206 0x196c4ca8d83045a 0x2f6a2f7c69f05e6) (w 0x3a3460a863b17ee 0x241c34f85ef10ce 0x8d44de87411692 0xba44608c9f1222)))) (q (q (q (w 0x2c7c4804235921a 0x27642bd85250a5a 0x206c1ab83930e5e 0x2fdc34b8455163a) (w 0x396c74686390c76 0x17be453831518f2 0x8d232dc69f14e5 0x2304481890d0bde)) (q (w 0x11b43bd423585d2 0x219c155827f0f9e 0xa7c1cb82430092 0x26f435086d91206) (w 0x23ac22f86908bdf 0x1b642f7883d0ae2 0x240c14f83970d42 0x244402489bc8bdf))) (q (q (w 0x1d0650d89c08093 0x95c02488670492 0x17bc4cf822d052e 0x26ce35086d91222) (w 0xa6c0498a1b199d 0x20f42b8899f045a 0x17bc35086d91366 0x12443345ef9222)) (q (w 0x1f3c2b882ab107a 0x11b434f86d911d6 0x19f4348890f08be 0x2444481829f072e) (w 0x1a4608489d28093 0x1b3c323830f197e 0x87c4e582790d3e 0xa5c6c18da904da)))))) (q (q (q (q (q (w 0x124697822d1ace 0x23042f78d2f133e 0x222c11a862705d2 0x26d4223840a8093) (w 0x9fc55b850d083e 0x95c2ff8cfd160a 0x1dea2f7c6a10c22 0x9fc475839708be)) (q (w 0x296c14b8447053e 0x17fc2f7859d045a 0x31e430882570bf6 0x26ce48186a10db2) (w 0xa0c13f8cfd14e5 0x28cc4dc8e429693 0x31e45a48a730cc6 0x196e484859b0cb6))) (q (q (w 0x87c53b89a70c5d 0x1f3c67e872d08da 0x1b84141827f072e 0x11b411c4b49853e) (w 0x1b5404587cf054e 0x303463e8697199e 0x9e467e821f1382 0x2d2414d82971b06)) (q (w 0xc5463c865b045a 0x8d402489b3114e 0xba446089031116 0x8d61248b768093) (w 0x8e62cc82d91329 0x18f2174c60f0b91 0xa6a2e4c5cf0916 0x274c189822b0dc2)))) (q (q (q (w 0x21c733819b0286 0x1fd43e7888b021a 0x72c0e6883d1036 0x1240d281b9038a) (w 0x2c92024c8c11206 0x20f4480865b8272 0x33024cac56b0ace 0x2d3c691886705b2)) (q (w 0x26524d9c5990d4e 0x243c5a589b30de6 0x2444453867d1436 0x1bce393871d12de) (w 0x265623d80991545 0x229c6088ea914b5 0xc3a4d9c0491182 0x24c63f8ccf0c92))) (q (q (w 0x20f44ca89b3011a 0x1b64354890109ce 0x25bc11683590092 0x230450b87270e3a) (w 0x139c4804995914e 0x229c2b58567107a 0x272c1e98afa9367 0x934136883d0672)) (q (w 0x240414b8d670cb6 0x1b644ca86a9053e 0x243c11689071846 0x26cc48886f30cfa) (w 0x285c393896f0e3a 0x244c4608359133e 0x18a232dc049114e 0x1a3441e81d5179a))))) (q (q (q (q (w 0x14dc35c84e71036 0x2b1c30289010a4a 0x196c36c890d0d52 0x242c33e890f1366) (w 0x1c745038a770de6 0x1c9c394872d12de 0xd64024899f142e 0x244446088a71226)) (q (w 0x159c727465b9116 0x3abc62146f38ad6 0x1d346034995914e 0xd644ca829f1ce6) (w 0x229c37988c11226 0x196c3538a3b11d6 0x1245a5856b107a 0x1f3c3708e7c932b))) (q (q (w 0x310c70f8727062a 0x2a5a50dc8a706b2 0x229c1ac829f1cfa 0x24240748a369547) (w 0x26ec50d824d18f2 0x24044ca890d1546 0x159c37988eb107a 0x1a9c5a58a3b0ad6)) (q (w 0x230445389130092 0x165c4e949958cb6 0x20f40ea8d971856 0x240402284e71036) (w 0x281c4d986d90d5a 0x1ca44b7871d13ce 0x24241168a170e4e 0x1244ca890f14e6)))) (q (q (q (w 0x2304453891306b2 0x139e0f38e9e808b 0x2432022c0451115 0xc5435c8e5b0c0a) (w 0x25ec19b80cd05d6 0x1c7473e8a070a5e 0x1c9c3948ea712de 0x229c09c868b06b2)) (q (w 0x244c1ac80cd8726 0x242c32d88c1114e 0xa8a4cac641008a 0x2bec60881d5011a) (w 0x2b22151c8a70256 0x120c48687cf054e 0x163422a8ad70902 0x14dc40d81d51d3e))) (q (q (w 0x1cb47538a770a4a 0xa8c1c98359120e 0x1b643598995107a 0x229c48983590092) (w 0x114485865b1182 0x139a359c88b1202 0xa9c31487cf08aa 0x170c52986050c56)) (q (w 0x29dc34189091382 0x244c02489070e5a 0x243c485865b1182 0x114359844b043e) (w 0x244c096881b142e 0x139e44588c1114e 0x61c19c8c2f1211 0x229c4b7871d0d06))))))) (q (q (q (q (q (q (w 0x18a43938a168c53 0x244c1ac84e7132b 0x112c48788c1114e 0xa6a273c6b31116) (w 0x294c04c86050f2a 0x30ac4e08ccf0b86 0x1a0c53b8909045a 0x242c32d89130e5a)) (q (w 0x285c022821f121e 0x222c22584e7107a 0x1acc46088a71226 0xd6432080cc89cf) (w 0x243a066c90b114e 0x229c1ac80cd132a 0x1bcc41e89011116 0x124273856b0ace))) (q (q (w 0x196c46088a71226 0x1ebc4de4045808a 0xb9a066c911008a 0x1c407d8aa10012) (w 0x296a273c9a112f6 0xce4667824d0132 0x20f467b82a31856 0x1a0c484822d09ce)) (q (w 0x23043d7890f043e 0x314c453871d12de 0x12402280cd1202 0xa8e0228a391116) (w 0x1b52273cc530089 0xe5c14f8d830d2e 0x29cc484822d1382 0xd441ab881b0ab6)))) (q (q (q (w 0x229c02488c10726 0x139c02287af043e 0x222c06682a30e4e 0xc3c17986e0819b) (w 0x222c4cf822d0536 0x2d6403880fb0f9e 0x23ac4b789a112f6 0x230454b88a71202)) (q (w 0x229c379856b107a 0x33402485670ad2 0x26f469780ce8547 0x139e48886090c2e) (w 0x360c1f982b11d31 0x241c06782e91216 0x242407489bd045a 0x23ac273890d0cfe))) (q (q (w 0x15ac41e89111202 0x1e42b385690de6 0xd5c40d855b0da6 0x11402488c1114e) (w 0x33436b82a306a2 0x17bc63c40799116 0x31e412b8ca0819f 0x16420542a38da6)) (q (w 0x219c12b85ff14b6 0xa8c2ab831f062a 0x1b5c0678d4b045a 0x8a2067c5670ad2) (w 0x2c145d3859b0afe 0x159c48386631742 0x243c3148a968453 0x11446080cf0452))))) (q (q (q (q (w 0x3342b5883d0de6 0x33e03c88a70092 0x31e2114c61718f1 0x33c03c80450c22) (w 0x241c750863e8547 0x3a463c44e78cc6 0x166c2738a728bdf 0x8a415185ef1212)) (q (w 0x159c36b8045019e 0x33e03c8049019a 0x1b4c63c80e91a95 0xd5c752881b0ab6) (w 0x230445380cf06a2 0x12406686d7008a 0x1632022c88b00f2 0x7b4732407995ae))) (q (q (w 0x20f40d28e76819b 0x2304022888b1cc2 0x49e09380c6819f 0x2cac034888b0572) (w 0x6ac40d81a5120e 0x1f3c24681b10fea 0x23042b5883d036a 0x267a114c049008a)) (q (w 0xc4c1628e910b92 0x164c2aa85590776 0x1f3c3fa848d0452 0x6ac0da81b11036) (w 0x241c067856b107a 0x230402281a50092 0x50c0de881a819f 0x67c0668c7f0fea)))) (q (q (q (w 0x171c32e87cf0342 0x398441e81a5120e 0x11402488c11116 0x20f42e3888a8453) (w 0x2d2c39a890e8547 0x1e74394890b140e 0x33c48681a5135e 0x11446088a706b2)) (q (w 0x3a7a162c9010a4a 0x1f3c40d85551a2e 0xc843fa81c7037a 0x762273c1a5120e) (w 0x7043fa87cf1a2e 0x150c40d83bb037a 0x20f448385470a82 0x19744ea45419cc2))) (q (q (w 0x1504162829f1116 0x20f411484e71222 0x69402488c11cc2 0x1b82162c913008a) (w 0x2cac03481270626 0x267a093c9070b26 0x139e18e8d490e82 0x139c4d786e71215)) (q (w 0x694453812708aa 0x206c067890d1226 0x1fd40da87cf0356 0xb142b5883d0362) (w 0x222c46080450092 0x20f40d887f50642 0x11402482c50ad6 0xc2c09444e79182)))))) (q (q (q (q (q (w 0x9e4041803d052e 0x219c0338181156e 0x345c079831d0626 0xa7c44581270b0a) (w 0x206c0d2890709ce 0x1fd40da87cf0356 0xb142b5883d0362 0xf646080450092)) (q (w 0x16642ca824f1215 0x19f4487899f0c7e 0x241446c89110cf6 0x229c190891310ca) (w 0x33c48685670dae 0x1fd401e85550626 0x20f40d5881b0362 0x230402482c50ad6))) (q (q (w 0xc7443340cf808a 0xa7c0638067049f 0xeec01b8313019e 0xf42c085550ab2) (w 0x6c440d87cf0fea 0x15ac41e81ab036a 0x1244608907058a 0x60201ec045034a)) (q (w 0xc4c73d886700ce 0x241c68b80f3063a 0x33c093888a819f 0x6c440d87cf0fea) (w 0x15ac41e81ab036a 0x69402488c10452 0x762067c03d008a 0x1fd43e7856b0912)))) (q (q (q (w 0x6ac0de81c1107a 0x33c2ad89f31036 0x1244608907007a 0xaec433403d808a) (w 0xf4188831706ea 0x1a04342895c808b 0x258429589228093 0x49e12f8c18819f)) (q (w 0xc3a0ecc6810fbd 0x34003800b0406 0x118447e42299bc2 0xb162bc857b09ba) (w 0xd2c1a782790719 0x4fa1c6c6d706eb 0xd32000c0010df6 0x139e143813f84fa))) (q (q (w 0x522a0c68111a5 0x25c14d454384a6 0x17261168cce8b8f 0x522f7c29b0029) (w 0xa5c00a4629978e 0x197614e80148cb7 0x2d042bc84cf16bd 0x131c26589628d67)) (q (w 0x14ac35d46b38d66 0x184e30985fe8dcf 0x603a80770001 0x207203ac2611bd5) (w 0x3472379c80b0ade 0x5237dc28704fe 0x96c309473594b6 0x1d0604b829c8c27))))) (q (q (q (q (w 0xb142bc84dd0fbd 0x20b46c081f6858b 0x25846bf81f68f2b 0xb1616287950a7a) (w 0x2afc3e6845f0fb5 0x1e7634289208f2b 0x2c324cac68512bd 0x1b5c51049b3825e)) (q (w 0x26f615582989377 0x88414d49d584a6 0xa6a510c2b11437 0x388a51cc2210486) (w 0x16b46f84a538016 0x198c31f4aa38b5e 0x34005815c957f 0x26ec1b8800a95f7))) (q (q (w 0xdc41b68500961b 0xc741898228964b 0x1b5c1b88dda9683 0x26ce29689b29693) (w 0x9f458f850f0699 0xd2a58fc6d706e2 0x143e36b86d30a1e 0x1b5c3318e891609)) (q (w 0x2dde49e86c096bf 0x2e8636b83711841 0x37d436b8371027d 0x2a8c1a587b505c2) (w 0x4fe10983710dae 0x11c622f84711a55 0x2e9e3f0852b0fa1 0x2142273c6d709cd)))) (q (q (q (w 0x1540ae4bc79a8e 0x20a4097891e979b 0x1ed4529834e97b7 0x30467408c5a980f) (w 0x1b5c5298afb069d 0x1b5c74286d2982b 0x308623c8c5a9833 0x3472359c1390d65)) (q (w 0xfcc3ec4c2f9afa 0xd245a48a52993f 0x9641a64ca18dae 0x2141188ccc99ef) (w 0x313a666c031021e 0x53420c4c4f8dae 0x347e033817c8833 0x3506001800502b9))) (q (q (w 0x1b5c273825b0bf5 0x2c6f08e1489cf 0x30563da8c149a8f 0xdbc1a6827b02ed) (w 0xdbc67b4d4b8dae 0x3471d4cf78dae 0x1b5c4e24d7d800e 0xdb41b88c069b03)) (q (w 0x9f468e4d938dae 0x376e17c87b49b8f 0x37ae001800502c9 0x347a6fac06902f1) (w 0xdc0634d1f8702 0x3c41bf817a9c2b 0x388e29586b29c3f 0x38ee308838119f9)))))))) (q (q (q (q (q (q (q (w 0x20fa705c5991c15 0x23b2721c56d0ae2 0x393e721883b0ade 0x1efa618c6d71861) (w 0x220a732c1c5039a 0x4243b040498092 0x166c11882089107 0xdbc1b58cb49ce7)) (q (w 0x23dc30288f89cef 0x39ee1b588669cf3 0x2c003800d0f25 0xe041bf88588f27) (w 0x2424342894a9cfb 0x19fc4234a7394e6 0x343c54e81909e 0x5e2744c00b000e))) (q (q (w 0x36ba746c385050a 0x36be36b85fb04f2 0x347474cccfd14e5 0xd243238df09d3b) (w 0x17b42f3824d0c06 0x37c636b8595043e 0x3a861f785250a41 0x2052752c50d0da5)) (q (w 0x185442a4ea7835a 0x3aae2968b2c9d53 0x914756c27714a5 0x3ac61bd83e89d5f) (w 0x3aac0d68c210eb9 0xfcc09786949843 0x1ed40068e688d2b 0x14b44f18c5a9d57)))) (q (q (q (w 0x6b40db87be9d67 0x2a8c650850e9d6b 0x32863da8e688a1f 0x3ade2b786d71d55) (w 0x1b5c17a83030c9d 0x22ec4d0885085eb 0x3ade6ee8eb68607 0x389636b87b51c49)) (q (w 0x317675a8c5d0f81 0x1b5c6188d8d14a5 0x191c1a74d8d9bba 0x6a440f4eb59b72) (w 0x3aee34088fc9d73 0xaea72bce57114d 0x26ec0ae42bb86ca 0x6cc3f74ebd8696))) (q (q (w 0x72c3f24ebf8372 0x37746504ec18372 0x1c4354ca1801a 0x201a761c00d0016) (w 0x1f8a762c6810202 0x202a763c1b3035a 0x3b1e76387e5037e 0x3b0a744c9391d11)) (q (w 0x7243e74ec39232 0x1f546be4ec98fea 0x1f8c0e487be9afb 0x9f43bc4e2f9c5e) (w 0x13ac4b04ecb959e 0x15d46ad4ecd9012 0x393672689129d9f 0x325e3f98c971621))))) (q (q (q (q (w 0x244a1e1c40f0785 0x5a2768c80909be 0x7d431d41198232 0x3b4e340886683eb) (w 0x6de0db81c90fc9 0x6dc3e081b30f79 0x3aee75d88ea836f 0x3b5648086871235)) (q (w 0x244c76bc687129d 0x3b6e26f87fe9db3 0x206a56ccad91245 0x1b0276ec82d0d02) (w 0x19f45bb46c19c4a 0x243434089589c4b 0x3b860958b109dbf 0x3da771c145189d))) (q (q (w 0x130e0bb817d0986 0x3b96340831f11a5 0x3ac2773c7b51465 0x745784eb18432) (w 0x1160f280449dd3 0x2492181c3031249 0x2ef2775c8bb0272 0x19fc45c4bbd83ca)) (q (w 0x38946de4eed9162 0x19f433f894a9ddf 0x2576341895c9297 0x3bc647d84610fb9) (w 0x2532779c67d12ad 0x25624aec94b12ba 0x1a0c4a44ef39de6 0x1c6f14ef592ae)))) (q (q (q (w 0x1e0c67f4de38016 0x204c09788a88f07 0x3be62368ac89def 0x3bee59b897b1039) (w 0x3bf611382450b75 0x1e4a77fc2050c01 0x1a1c48547939046 0x1a044854f01928e)) (q (w 0x200c26f890c9e07 0x3c1e563891e9e0b 0x24326b0cd611215 0x206a784c9490d0e) (w 0x229a785c8250d0e 0x206a786c7ed09be 0x14f4787c7e309be 0x1874213820a8a7b))) (q (q (w 0x44c5e5420b8c3e 0x1b643248c7c8c3f 0x3c4633f89529797 0xfa789c15314e1) (w 0xfe05e80c307ca 0x83a1f2c37914a9 0x92c6e84a558222 0x37461448dd28497)) (q (w 0x36d26e9c2891c79 0x1aac7224db58132 0x37ce0ca8df29c7b 0x33da70bc10d1c2d) (w 0xdcc73e4cf7829a 0x116022803c9c8b 0x2aa2611c3b31845 0x1aac5814aa98ada)))))) (q (q (q (q (q (w 0x29e35580a69607 0x184a733c1cf1ccd 0xc6c75846138d5e 0x2bb60e88aec9cfb) (w 0x4fa6bac08d1ae9 0x36442ef413f8432 0x2dbe2a98b6e8bbf 0x3762624c3b31891)) (q (w 0x8641f44dd98d56 0xb961728e1c87d3 0xba270ec3b11d21 0x77c72f42e98b5e) (w 0x1a560d486949cbf 0x395252ac11314a9 0x86c2d94e558ad2 0x27e610d89f88b67))) (q (q (w 0x37c22afc21b0abd 0x15c456845e38bc6 0x1664353864c95a3 0x37ce06d8df29be3) (w 0x27824d6c56b1359 0x19a45b749e18766 0x31261f08c4896df 0x27e253acd9114e9)) (q (w 0x6b44d949f9857e 0x25d60e289749367 0x157a748c1ad1d65 0xec4692455f8702) (w 0x44c08882049a4b 0x3ace13e8a529d63 0x18ea5bec13116f9 0x3c0c4a94f158c2e)))) (q (q (q (w 0x3c5e1de83ec9e07 0x36f20ecc1d90f9d 0x18144964ed39da6 0x3c6e2a2863e9e33) (w 0x168259bc101166d 0x44c39145a186ba 0x346668c88a68e47 0x20fc3e881af0fed)) (q (w 0x212c0d388289e3b 0x16342778c1a9e3f 0xefe1df891a89df 0x333a60dc2871b71) (w 0x1c005800d0406 0x2002791cddd1e43 0x246a792c90b09c6 0x27ea412c8250262))) (q (q (w 0x1a7c2d783b91e36 0x28a61108a288773 0x36a278dc2df040d 0x13744554f27845a) (w 0x19fc49b4f29914e 0x3cb65038aee9e57 0x3772777c3171ddd 0xaa41578f270622)) (q (w 0x1f4c75c8840855f 0x2446df4c5d98ba 0xadc5738e2c9b7f 0x52716c317002a) (w 0x86c15e83a11ad2 0x14ac2bc42bd9c5a 0x3cbe5048d5b1d73 0xd7479781e91db9))))) (q (q (q (q (w 0x4e44b787210ec6 0x284c56c8a1512f6 0xc3c07d8a5513fa 0xc6418b8f270c92) (w 0x359c038824d04da 0x8b4354829b052e 0x6941cf899f0db2 0x12459c80151696)) (q (w 0xde61bc89fe873f 0x8b41d08d67194d 0xe7c4cf82af855e 0x12459c80151696) (w 0x3ac46cc8cc8873f 0x18c45e5830e8e43 0x27fe15b822d0536 0x28545048139182d))) (q (q (w 0x5fc2928a1315b2 0xc3c07780fb01b6 0xb8c53381f50f1e 0x1c844ff8205013a) (w 0x9ec1d081a5016a 0x18ec136845504f2 0x360c14b8d670536 0x5415b822d1b22)) (q (w 0x2d2c4cf844b1672 0x2d618c8049073e 0x2572077cf1f1005 0x19fc4a441f59672) (w 0x1c861bc8014873f 0x20aa4ffc35d1d1d 0x32b25e5c805034e 0x3ca445c4ca7862e)))) (q (q (q (w 0x2d43d7895c9b23 0xe7e1cf89589b33 0x14b469589e91a7d 0x389c41f4e8f8262) (w 0xc5c7934f1f9c6a 0x314c00a87af043e 0xf22794c0b51b32 0xa6c78a8021087e)) (q (w 0x8b41888cad0b82 0x16ac2e78015056e 0x1ebc1618317043e 0x36646298f290db2) (w 0x94c52940b5816a 0x38044c389a08587 0x38061108d669b33 0x36e26dbc07d1b6d))) (q (q (w 0x9ec01f4db9840a 0x3b0441b4f158532 0x7243e44f299d7e 0x330c0e68cf88393) (w 0x3cc60e587e89e5f 0x3cce45081cb0fd9 0x68279ac1d114e1 0x3cde0d2810d1e5e)) (q (w 0x146a5a2c0871689 0x232a79cc4030d5a 0xdc46a34f3b8cfe 0x7ea79ec6a5069a) (w 0x9646a34f3f810e 0xb7c10242599e7a 0x220a6a3c34d0696 0x7243f74883821a))))))) (q (q (q (q (q (q (w 0x1d84441819c8393 0x6fc3f748838fd2 0x50c0d08815021a 0x20da79ec055034a) (w 0x4343f14ea79d4e 0x77c0bb4f418286 0x7140dc880a9e87 0x6e441d4ea79d4e)) (q (w 0x6e44234f45917e 0x28647a3c67f1196 0x72c4414f49834a 0x6947a4885d0372) (w 0x220c5388f469107 0x220e0d28015016a 0x23344618dc5117d 0x21740dc876094e3))) (q (q (w 0x217479b8f308ec3 0x3cde1a883929e63 0x20b257ac6ab15e9 0x4445164f498aa2) (w 0xb8c2518c5e9e97 0x3d36225895c98bf 0x3d3e0a881550f3d 0x2e1a386c05f0e19)) (q (w 0x97c00a4f5180fa 0x3d5633f891a9ea7 0x253c29583591521 0x1ebc776867f1196) (w 0x7d64ae81f5016a 0x3182548c2b31c01 0x8141088207155e 0x3362557c6a70412)))) (q (q (q (w 0x7d47aa4cd98566 0x29965328d4683eb 0x2f82365c6cb1d09 0x3d340fa42f985f2) (w 0x2f860fc8e3083eb 0x351e02e80550db9 0x380607080e30ca9 0x1ef221dc43b0815)) (q (w 0x20ea742c1cd0396 0x3d02776c8491a7e 0x3cf40d081c50396 0xeea79ec1a500aa) (w 0x220c0fa4f4d896a 0x20540e187c89107 0x6840438e659cca 0x3cf479880db0282))) (q (q (w 0x2d44418f47034a 0x23220fac01503ea 0xe4a441c8450372 0x7540b14f318e5e) (w 0x3d1e1158e509e7b 0x4a27aac1b10fe5 0x90c1614f5785ee 0xd3a161c29b053a)) (q (w 0x2da40f94f5984be 0x19b616c866c9eb7 0x1db27aec0f702fd 0xcba3b6c00902b6) (w 0x80c103830f021a 0x18da7afc211041a 0x22a27b0c5ab0b5a 0x27fc4524f6398d6))))) (q (q (q (q (w 0x1db24ffc83b1032 0xa9c5eb476d880a 0x3d9e14f82969ecb 0x37de1268df70d71) (w 0x1ef27b4c46318d5 0x71c3df4f6b8382 0x3dac3f14f6d837a 0x1f6c0e388029ed7)) (q (w 0x8241078db89edf 0x3dc6140806e9b73 0x3dce25b84c10ca5 0x3dd60a881550f15) (w 0x3e27bbc15504a1 0x17e27bcc12905fa 0xa6400a4f7b884e 0x3dae7b68f6a9efb))) (q (q (w 0x22d27b6cc6d0029 0x1f1c45d88130732 0x24721ccc8a91166 0x286400a4f079e0e) (w 0x3e066c1863a9eff 0x36227c1caa10029 0x233445f88d50c0a 0x362646788151186)) (q (w 0x1efa7c2cd670029 0x527c3c1b50356 0x4e42824f899a5e 0x3e3603987e09f17) (w 0x3e3e4bd87571f15 0x1cc2318cb71591 0x79c45087c7054e 0xab400a4cb783d2)))) (q (q (q (w 0x21027c9c5b31f23 0x6de0db87f91b0e 0x527a2cf4511dd 0x1d6c7984f958572) (w 0x3dfe0a18f7e9e63 0x527cbc9e71a7d 0x6ac40e4f99810e 0x69c41b4f9b907e)) (q (w 0x1f8a7cec8150fde 0xd743744f9f8362 0x31cc46146e98262 0x27a64f4857698e7) (w 0x3e861d783b10ac1 0x1f4a7d1c6671711 0x3a1674287f9038e 0x3e027d2c7571a7d))) (q (q (w 0x3e9e00a82b9045a 0x278e23089e316b1 0x1aea42fc42510bd 0x234a19ec337067a) (w 0x8b400a4f3b9e76 0xb3e05982ce9f53 0x27ae56389eb1a7d 0x3e7a563cd071095)) (q (w 0x3c644974d078356 0x3e7e04980149e33 0x247a5f3cbe71091 0x2c9a7d5c8ed08be) (w 0x3c444a34fad87e6 0x2d762448b5c9e23 0x210254bc357152d 0x3a9c462881f0356)))))) (q (q (q (q (q (w 0x2f9e7c58be69d4f 0x527d7c22d1811 0x117c4254fb194b2 0x7244624fb39076) (w 0x4e44d241c99d0a 0x1b1432849a597ce 0x69472081b697cf 0x3ede71a83369f6b)) (q (w 0x202a4ccc999119d 0x3e7468387e5037a 0x20645ec883a9a0f 0xb7412987b49f3b) (w 0x188a7dcc34d0696 0x8bc5c146239ec2 0x3e967d281869707 0xfdc02d81490409))) (q (q (w 0x5241044fbb9bae 0x3efe57687e89f7b 0x23fc47b8e790bd1 0x3ef60a68fbc91ef) (w 0x21444248fad1095 0x3c6678c89349f83 0x32c27e1ccf70015 0x3f161c9829f06a2)) (q (w 0x527e3c1b516b1 0x23327e4c00319c6 0x16427e5c8151822 0x29a27e6c48903b6) (w 0x3f460398fcf854e 0x3f4e40581c10f81 0x213a7e2cfc5072d 0x178a7eac9330372)))) (q (q (q (w 0x21222f1c7630f76 0x3cfc0d14d3d9a7a 0x37747734f3f833a 0xfdc02d8dd69dcf) (w 0x3e1e7c38fd29faf 0x8b418782d31531 0x1b5c66b82289533 0x74701422999b6)) (q (w 0x1c5670287149c07 0x1c4702c2c30029 0x3f660388f7c9fa7 0x16d634f89fb0b69) (w 0x1ba27edc5a915d1 0x199c75546e98a6e 0x90c6504fdd8c7e 0x175c141869d0cce))) (q (q (w 0x175e0598e1d1916 0x32124dac9b50029 0xe261c48b730006 0x3216010801707d9) (w 0x3f6c4f98ad70bad 0x155c2a2863f0b52 0x175e34f86630aa6 0x204a1f2c1e907c9)) (q (w 0x22a445288b31822 0x1fcc2d088a49823 0x168647f88191076 0x1c6e1f9871b1215) (w 0x322e0c2897b1c6d 0x62257dcafb180d 0x26444d4c0780e6 0x38de1b086ba9c3b))))) (q (q (q (q (w 0x5e27efc2530515 0xab444d4fe180c2 0x2d4410f860d1a3a 0x30dc17f8b771582) (w 0x24f45c4831f1872 0x270444d4c378b9a 0x30dc5fd8c39843e 0x3aa25fdc5cd127a)) (q (w 0x185c42a44818902 0xc7c3378b7715d2 0xc542408ad71712 0x285a240c93d17f6) (w 0x2fee4d0866f92e2 0x2342240c48114e5 0xc6c2e181a91eca 0x1f742aa8c351056))) (q (q (w 0x11f40b0858d0c0e 0x255c49e84550592 0x2342303c5690902 0x1c9c5918c358636) (w 0x2f2c4908bc512de 0x13d44158acb100a 0x164474f895f09e2 0x24f4303809b0b1e)) (q (w 0x2b7c45b46078ad2 0x2b2e5e28b371242 0x29844af86a51475 0x20125e5c82b06c2) (w 0x1c9c4b783211596 0x243c30381a50ad2 0x2f2c1c9882b109a 0x181c0d2831b11a2)))) (q (q (q (w 0x3702565c84d121e 0x29a261bc2770bea 0x3aa652d8dc180e2 0x2d9c6a2843f0b15) (w 0x168c4e085c10536 0x8b475485f5186e 0xa9c2b4893d1476 0x120446887dd12ae)) (q (w 0x79c40281011136 0x69456581e903c6 0x21344878a730c0e 0x333c12b821e8beb) (w 0x181e1558b83052e 0x8b4303831f16ed 0x3f4408088049597 0xc5456587dd0642))) (q (q (w 0x21342408957121e 0x17d600a85f511f6 0x17d40d883211009 0x17d65398c35109a) (w 0x29456d8c531871 0x17d42b58481127a 0x187c1e44adb94e6 0x30e62b581db1f9a)) (q (w 0x17d461c8adb0fb9 0x2b6c52c889a95b7 0x26b444d4adb94e6 0x71c4024c398bea) (w 0x1f74153832117ae 0x170c61c8c351bca 0x2b6e240895715b6 0x30e656d84811a89))))))))) (q (q (q (q (q (q (q (q (w 0x30aa6a2c22d1135 0x296436c8aff1a2a 0x15ac61c8d45002a 0x2b6e2fa8a7315b6) (w 0x2bfe02d8a5b1135 0x1dd4539825100f6 0x1ee2fa81130222 0x2346b38a8314b5)) (q (w 0x1ec00a822d063e 0x1dd45398481071e 0x17d456d81130222 0x1ec0d04251986a) (w 0x9442b581db0112 0x2bfc3ba407b8bea 0x6840cf81130222 0x38742fa8a730ad6))) (q (q (w 0x1702044c5f504a2 0x8c41e38bf3043e 0x22da56dcc2b1507 0x5409581511532) (w 0x6942b581110346 0x2240ea8bcb1c3a 0x29cc128831b11a2 0x30dc52d40898bea)) (q (w 0x1dd444d822d1ace 0x38742b58adb0112 0x94451d831b00f6 0x1ee24085f514e6) (w 0x4b463a8971030d 0x1ee03d80488113 0x3f7a128ca750b21 0x122240c36f00ce)))) (q (q (q (w 0x22c56545f5986a 0x2c0253aca73062a 0x29d43ee82a70f36 0x2ddc4878d6319c6) (w 0x20140e5831f062a 0x17d403d89310642 0x185c74e479b860e 0x1e6c4ab4acb855a)) (q (w 0xc7c18a8b771596 0xa5c6e389568f37 0x29a43ee829f054e 0x338c426807114ea) (w 0xc3c07d8a7314aa 0x72c18f831516ee 0x1ec4988321100a 0x8b45394a558bea))) (q (q (w 0x1e6c52aca551597 0x2b6e56582968f37 0x2ddc3cd827f04f2 0xe5a3cdc31f062a) (w 0x20c3ee4aff8ef6 0x2bfc14f82a70532 0x255c3a088fb08be 0x38841838cbd0eea)) (q (w 0xdc43528349069a 0xc545bb879b04a6 0xc8440281cb063e 0x1e6e2fa807b1262) (w 0xc1b886a513dd 0x2bfe18f831516ee 0x7e474884c31055 0x1c403e804d1de2))))) (q (q (q (q (w 0x17d41c7807b1262 0x21340048321062a 0x255c778877a9603 0xa7c15682ab072e) (w 0x72c18f831516ee 0x1ec4988321100a 0x95456d477b8bea 0x1dec18f831516ee)) (q (w 0x296c539477b8f36 0x9543bd809112af 0xc7c18a8b770f36 0x1540468b008ef7) (w 0x1a8c49089570122 0x2ddc3cd82550ef6 0x61a351c31f062a 0x234426877b825a))) (q (q (w 0x1c9c4b78ab700e2 0xd441c08bed1056 0x1e6c57f88b70d46 0x72c18f831516ee) (w 0x1ec4988321100a 0x9544ab46a38bea 0x1e6e18f831516ee 0xe4c41583510985)) (q (w 0x24c440281cb1646 0x392a490c5f500f6 0x15ec07e80ff09d2 0x25bc4ec8c070afa) (w 0x213449087270e5e 0x1f740fc88fb1de2 0x24402a804d011a 0x24021879b00fa)))) (q (q (q (w 0xe3c43b88e51276 0xc8440281cb062a 0x257c2fa807b1262 0x3f437140438d46) (w 0x62402584e90dde 0x10cc2be857b030e 0x20c47d8ef1109a 0x24ec00880970126)) (q (w 0x24c40e5887711ca 0x25bc03885f500f6 0x1cbc4ec8727147e 0x624080890e8097) (w 0xc8440281cb109a 0x1c42fa807b1262 0x243a07fc72712de 0x3d2c778857d1ac6))) (q (q (w 0xc8440281cb01fe 0x27642fa807b1262 0x15ea274c7750e5e 0x5040a98ef114f6) (w 0x29d407f84e90132 0x1cbc4ec804b0eea 0x24c419088050396 0x1a8c4af85f500f6)) (q (w 0xb7c6f6404b8086 0x1dd400f829681ff 0x22dc1a8825301fe 0x285c1c9829f1056) (w 0x2ddc02583971646 0x20140e5831f062a 0x17d403d89310642 0x255c02186a312be)))))) (q (q (q (q (q (w 0xcd41698a548097 0xd6450b87270e3a 0x12c1268253116e 0x2ddc351895f0086) (w 0x20140e5831f062a 0x17d403d89310642 0x12e0a78de88087 0x452021c0430091)) (q (w 0x130a03dc0030012 0x32c54d40ff862a 0x10c44d44b18962 0x21541418b2889d3) (w 0x1a8e3068d1c8beb 0x3f408e80cb0309 0x3f605b81808197 0x2d0a371c08d175d))) (q (q (w 0x369a3bac1550d5e 0x2cac2c9479b8012 0x107421d47dd83da 0x104c13f8ea48877) (w 0x14ac28148058c22 0x226e115870a90ef 0x81a45bc2ff0585 0x1fba472c7410122)) (q (w 0x2914284490f835e 0x24c618389de9243 0x114a38ac6d70e2a 0x303c1ba493b950e) (w 0x29aa4abc6ab014e 0x2ae4005495f8d5e 0x170252ac25f19ce 0xd140d14a6b845a)))) (q (q (q (w 0x29d623d85f4868b 0x15ca24ac0bb0929 0x1eb2543c15102b2 0xacc00a47ad8462) (w 0x34ea2edc5db19de 0x171254dc6d70ce2 0xa1406345c58dae 0x176c1dd4ab984fe)) (q (w 0x254a56dc6690bb7 0x1d5c2844aff87e6 0x2c0604c80148eaf 0x36ea20fc41f0815) (w 0x35545a1c00b000e 0xab46378bae9797 0x2c2413c8a52981f 0x2446d14c3585f6))) (q (q (w 0x9a6134826d0006 0x2a82516ca2d0029 0x5261bc015004e 0x1a7c3264c398122) (w 0x17041de843698df 0x76c68b858e997b 0x2afe34f8abe99cf 0x174c68ac9c10029)) (q (w 0x355638580149a8b 0x526b1cae90c6d 0x185c6284a2b9456 0x4e43ab89a09b47) (w 0x36ee7c8863a9b4f 0x52602c08f1809 0x322c4544dc7956e 0x10745b04c8b9df6))))) (q (q (q (q (w 0xab46594de58bf2 0x392e1308fc49c3b 0x16e65a883d90b71 0x18fa748c5691d75) (w 0x1b5c5db85530d8a 0x1b162cc85670ad2 0x31145d0805d083d 0x38f25dbc6d70826)) (q (w 0x5247344e9d9362 0x18b6153862c9d4b 0x353e6d48e491a9d 0x15a4475868511f5) (w 0x3bc615480149d53 0x3a4277dc537177d 0x3a5c47f4f4b8636 0x3f161c98a1706a2))) (q (q (w 0x2c447efc3210fe5 0x23fc2ad88189fc7 0xe4c50b8fc506ae 0x3f167f1896f0e4e) (w 0x3f7a4dec2571379 0x3d2c45f8fc50362 0x229409c8e9111d6 0x15a4476856b1076)) (q (w 0xa6a7a5cea90ace 0xccc5df4ca39946 0x4e438f89ff05a6 0x206429b883b114a) (w 0x23ac34388f48667 0x6c458849ff8ad2 0xdbc06a8bde9f8b 0x20647098e3d00d6)))) (q (q (q (w 0x23b43a98479178a 0x2f7a5e2c69911d6 0xef471e8a5905ca 0xb9626a88eb09a6) (w 0x2f1417284971c79 0x30cc3f98b210202 0x13d42788ad70d32 0x23cc2b385870afe)) (q (w 0x15ac2b4883b11d6 0x3aa474889ff1e96 0xe4c4db8fc485cb 0x6c436b873108f2) (w 0x1ee46fb88f6936f 0x2f1647f8e790f0e 0x23ac4db831b117d 0x191c5e2856b1076))) (q (q (w 0x195c2ca89ff0b32 0x3aa41728a4d0d3a 0x1b5c2b48f4b1d22 0x2f162b48e911fbe) (w 0x39a407184e710f1 0x218c17089c11626 0x1a743338bc5046a 0x15a436b8ea905ca)) (q (w 0x27fc7a58e910ace 0x218c1b88c8285cb 0x174c2ea89f30802 0x3a442b488f30dae) (w 0x3232200c2e51e96 0x6ac40c44e78dae 0x23d42cc8b0290f3 0x23ac343868509d2))))))) (q (q (q (q (q (q (w 0x3a4434b8f4b0ad2 0x100447f49ff85ca 0x23dc1b78dde8803 0x1e1c20086b51f3a) (w 0x165424b89b70eba 0x23d45818e3d05c2 0x1fcc343868509d2 0xc6c1908863117e)) (q (w 0x92434b89ff062a 0x20ec7488f4b05ca 0x15a436b88ed11d6 0x1412172c56b0ace) (w 0xd2c369812b0a4a 0x100636b83711692 0x142247bc6d71995 0x23541f981ab1e62))) (q (q (w 0xd944288955105e 0x26de1a8837106de 0x4ac2008d5d0a11 0x372444b440191ee) (w 0x10043ac8ab313ff 0x26dc1a4824d04a6 0x4ac172856b0dae 0x10062ca82e111ee)) (q (w 0xd24126825313fd 0xb8417286d706e2 0xe4a4dbc7591566 0xd9441788d50356) (w 0x9341a4835106de 0x26dc42889551b92 0x1d743ac87311566 0xb84172856b0dae)))) (q (q (q (w 0x133c0c249b78b2a 0xe4c393896f13ff 0xd9441788d50356 0x227a5e2c35106de) (w 0x1b5c5e2834904a6 0x214448988f70256 0x34fc44b489f8ad6 0x1b4c1a4852504a6)) (q (w 0x26dc44f83711692 0x4ac17286d70802 0x2232200c2e111ee 0x24941b8834904a6) (w 0x227e17085670dae 0x227c2008e011cd1 0x159c36b82e111ee 0xdc471080148803))) (q (q (w 0x244a4dbc6d7113f 0x26de4db8995932a 0x2c345a48dff0da5 0x1b5c4db899506e2) (w 0x100410d856b0ace 0x1e74480499591ee 0x26de1838c0c8f3b 0x87c10d8a7313e6)) (q (w 0x86435a8401132a 0x1c6c21944018426 0x1f8c0808c068e37 0x6940f881ef0f7e) (w 0x26561b38bfc83df 0x6ac0e08e6f1079 0x2f1635583f6961b 0x2ff63578e4b0029))))) (q (q (q (q (w 0x312641c4031bcd 0x263a646c0830062 0x49c64689d30832 0x92452941278572) (w 0x241c65881271c3a 0x20f2093c2b90c7a 0x49c36b8e6107a6 0x49e0d28e411182)) (q (w 0x2e1c5368a1d0409 0x6ac5868903107a 0x2304093881b038a 0x69415c8c8d1c82) (w 0x15ac1a0819e824f 0x2c34481883d170e 0x263e0d281c50356 0x2a4a586c32906c5))) (q (q (w 0x31c14b842d04c2 0xdcc43380350482 0x23044c7881b06d6 0x241c0938287161a) (w 0xae431e863b034a 0x263e18c803c824f 0x2a4e15c8b0d058d 0x399c14d8ac50335)) (q (w 0x514723808714da 0x7140dc881b107a 0x12344818a931182 0x694483898f024e) (w 0x1eac41e41278572 0x6f40d889031036 0x9246844a6d8396 0xd8c1b2836919b6)))) (q (q (q (w 0x241c53688c1058e 0x49c3fa82b9034a 0x38b418d8d68824f 0xae4093803d058e) (w 0x49e00a81a5120e 0x287466e8f7713a5 0xb1e481883d0ad6 0xd402b8b7110cd)) (q (w 0xd8e03080c70186 0x206c0d383190fe9 0x6fc4c787f4943b 0x2d24c7c0451036) (w 0x240c2b58a6d8636 0x11450e883d131e 0x69436f8ae6808b 0x15ac5a9888a8dbf))) (q (q (w 0x6fc48181a7107a 0x1fd41d083671036 0x1b7c43382c10652 0x263e0d280450576) (w 0x1bc4e980810179 0x13ec4c7815502a2 0x69c481883d0ad6 0x91c40d87f5037e)) (q (w 0xcac1d083670652 0xaec36f88670582 0x1fd2022c1a5008a 0x6f40e281ab058e) (w 0x69e02288c1007a 0x11401e87ab1115 0x4a2123c1a71036 0xaee06e81770156)))))) (q (q (q (q (q (w 0x69415d836b049d 0x69c40d8045007a 0x15fc6fa8b2a849f 0x1b5c12780a28577) (w 0x1fd44e980eb1a96 0x69c40d81a50362 0xf4460883d1cc2 0x15646fa424f808a)) (q (w 0x16043708e148583 0x5dc0bc836b16ce 0x37409442c7920e 0x5d65b38175006e) (w 0x3b443386e11435 0x352c36b82c702ea 0x241c15d824f007a 0x274c0758e610ad2))) (q (q (w 0x91c41e81b10fea 0x69c40d80451182 0xd8a076c88b034a 0x5e416385810596) (w 0x1fd436b8127034a 0x206c67b80610362 0x20f4730803d034e 0x5d602288c1048e)) (q (w 0x219c1b182b10595 0x5d407980f11a2e 0x69448380ed19ee 0x69c40d803d024e) (w 0x39840d887f50dae 0x1144608247107a 0x2fc041888a81db 0x3cc68b803102eb)))) (q (q (q (w 0x91c41e81b10fea 0x69c40d80451182 0x93e07681a5120e 0x93c03481730fb9) (w 0x206c48380f31a2e 0x20f40d887f5034e 0x5ce02288c1048e 0x8c00e82c31115)) (q (w 0x5cc15d8129152a 0x1b5c3fa80ed0062 0x91c41e8e610362 0x230401e81a5120e) (w 0x3b60d3881b008a 0xb0c05b836b0301 0x8c00e80150c62 0x69448385850252))) (q (q (w 0x6c43fa80311cc2 0x10644608145107a 0xf40d3881b01da 0xdbc1654173808a) (w 0x2fc06381810106 0x241c0b987dd00d2 0x1fd40188127034a 0x23040a2883d0362)) (q (w 0x69c40d80ed0832 0x2fa093c045007a 0x16040b88129003a 0x39840d2812713ca) (w 0x20f40d887f50062 0x3b420c88c1028a 0x11401e81a71036 0x5b468b8174824f))))) (q (q (q (q (w 0x1fd4018812701e6 0x10640a2883d0362 0xf40d2890701da 0x69c40d80451182) (w 0x3741b58a5481db 0x66c733810b13a6 0x5141e980870dae 0x6e43fa883d002a)) (q (w 0x206c07689030396 0x11401e88c1034e 0x52022c1a5120e 0x70c40d80ed8646) (w 0x3b243e781cd1182 0x1fd2085c0451206 0x6a40d7881b01da 0x1f3c536856b107a))) (q (q (w 0x13ba076c10b008a 0xa8a085c9e116ce 0x1f3c07688c1036a 0xfcc5cf4045808a) (w 0x49e1b78e7a81db 0x8420b6c5d10c79 0x32c20b8c0a701c6 0x5ce12983650552)) (q (w 0x38720bac0210791 0x2eb42df41a78df6 0x38c28c84a48387 0xbd41a5865515c6) (w 0x2d72123c6ab05ba 0x3344f9824f89e6 0xaee22f857c8547 0x1d02163c52d0a0d)))) (q (q (q (w 0x19c467f42cb845e 0xa9c77c42f58432 0x154c2e78cee8647 0xf640ba432993e6) (w 0x8940b6829b0b7a 0x78c08541758ba2 0x3ee468686508217 0x284355821505ba)) (q (w 0xd2c439834886c7 0x19547008dfc86cf 0x12921e9c6ab0696 0xf6625b851501c6) (w 0x32b2277c7430e31 0x230a27dc36f06d6 0x93469045599336 0xcf419c86030b32))) (q (q (w 0xcf6353835d15de 0x135e26b84db0e7d 0x2a72163c131058d 0x8dc009827305da) (w 0x47c1cb80cb023a 0xf6c15242738312 0x30c2176c44f08a2 0x49401d45bd8b32)) (q (w 0x114411e80b1002e 0xf042c883ed0b7e 0xee2b484f10ba6 0x20c2058c6d71cbd) (w 0x375c77a41258356 0xe7a338c22d07db 0x9841298a5305ea 0x8b411089390ce2)))))))) (q (q (q (q (q (q (q (w 0xdc474442f58d4a 0xbd611082f506da 0xe7e11082fb1d11 0x212c0d58bbb1645) (w 0x256c115812b1eea 0x20a41b288cf05ea 0x3bd236fc39f06de 0xe7c13c86df15ea)) (q (w 0x2f1477a439f845a 0x1e2a36fc39f045a 0x19c238cc149029a 0xfb2338c39f04a6) (w 0x19646bc43ed80b6 0x3bc46780a112b2 0xc4c18882ff062a 0x247c29b882912b6))) (q (q (w 0x3a241f6878b02b2 0x256c110822d0ce2 0x20a47ba839f05ea 0xbd611586df0e32) (w 0xa5c66d827f1d11 0x97c17a839f85f6 0x28fc65e8ef487db 0x87c48f872707e6)) (q (w 0x1abc358839712a2 0x1f6c53288cf036a 0x15414f8ca511f2 0xa5c038809100fa) (w 0xc5788939053a 0xb5c6ba884b0012 0xbd412f83ed061e 0x1b5c0b98ca687db)))) (q (q (q (w 0xb5c16f8ca5016a 0x3bca32cc31b1272 0x296a338c2f515e2 0x87c77a86df98fa) (w 0xc7c744825315e2 0xb7c3c582d70ce2 0x2d623a1c2f507da 0x212c0958bfd12e2)) (q (w 0xe7c5c587db1ede 0x1c2c35780750126 0x94c3a088f90e86 0x19c4190831f1d12) (w 0xb5c3c58659119e 0xfb61f682f505be 0x1966189831d1d11 0xbd617a83ed061d))) (q (q (w 0xb42139c2730725 0x97c6b3829d00fa 0xc5418f8e8887db 0x1546e646719dbe) (w 0x380c1a381950e32 0x24e435882c3073e 0x86417a83090616 0xd220cac67104a6)) (q (w 0x19c41298195073e 0x65617a830b0612 0x230a17ac6851219 0xbb472e439f9f36) (w 0x163c2b4847d0116 0x209a176c56908fa 0x52338c9550a6e 0x2e5c40942ed85da))))) (q (q (q (q (w 0x156238cc80b103a 0x20b22acc8a9073e 0x22d23a1c8d30356 0x23123d5c91f0272) (w 0x257c00a48739d7e 0x25c65fb854a9273 0x177a4c7cd83111d 0x31324cdc2130c2e)) (q (w 0x1b5c0b949d38566 0xea42f388e082e7 0x98c30049e1874a 0x13403749e5880e) (w 0x28762018aac9437 0x5fa299c0db0a65 0x77c6984a658976 0x2a760f18af69527))) (q (q (w 0x163a22cc4590e79 0x1a42556c55b03c6 0x3845e64691821e 0x10ee02c843a958b) (w 0x3f2573c3731761 0x14c20f40fd8176 0x1844622828b0bfe 0x25dc5ac4aef84b6)) (q (w 0xab43da4977854e 0x2c3616b8cd9052e 0x1fe442081b110e5 0x1a1427448739e52) (w 0x2b940f3807896bb 0x2b1c315407996ce 0x2262572c84b10a2 0x1a144604899832a)))) (q (q (q (w 0x2c3612f8b0c96e3 0x298a5c3c6af1939 0x3c144974a63811e 0x2e7e5e388409717) (w 0x24a25d6cc931189 0x36cc49748839106 0x18c01f49298f2a 0xc1c14e4bbb8006)) (q (w 0x2f1e00a825f0122 0x2cc7b085850921 0x2c321dbc3b3076e 0x97c7a883b71596) (w 0xede5e382e1002a 0x85c18d830707d9 0xc2412f87150452 0x13e2114c3b7002a))) (q (q (w 0x5cc00a43b78642 0xb5c1708eee87db 0x389216bc31b07da 0x16bc10d89411606) (w 0xc5c188831b0b52 0x294c1cd834887db 0xc4436b81731b0a 0xb5c1f68015062e)) (q (w 0x6440c48a1482e7 0x280c500819181f6 0x170c2dd86471da6 0x1e9c651869300e2) (w 0x1dbc3b3822d08f2 0xb5e32b8579133a 0x6947da8a011d6d 0x19d418c8d5b05ae)))))) (q (q (q (q (q (w 0x1b3c36985250b8a 0xb5e36b8a0f062e 0x2974326850b0c7d 0xddc769439b8dae) (w 0xb5e16b831706f6 0x3a246be86611c31 0xa7c15b82b50632 0x180c2d68311195a)) (q (w 0x267a15bc2d7062e 0xb5c15b837781d2 0x213c3e18922856f 0x3d2216bc5710ada) (w 0xb5c4278573166e 0x8b478843ed9222 0xa646518e8f04ae 0x25fc0c98923105a))) (q (q (w 0xb5c47e83ed1b5a 0x25642bc876f08f2 0xaa40b988b91282 0x14944038a01034a) (w 0x19d46ad82b71222 0xddc36982190d9e 0xfb618c837b0dae 0x157c42f8c190ac5)) (q (w 0x1b3c36984c107da 0x1b5c154837b06ee 0x36f21bbc2b71282 0xadc1bb83170622) (w 0x2cdc4c38c9a856f 0x6b448888071d9e 0xc64491856f109e 0xc5c1bc8dbc86ef)))) (q (q (q (w 0x26242be43ed8622 0x3b3c23080730202 0x7940f087df100e 0xddc41683ed034a) (w 0x15b442788fd1222 0xb5a1bbc9230ade 0x23f44888d5b1616 0x201c427813913c6)) (q (w 0x7940f081d30fbe 0xddc29583ed034a 0xadc4b081731172 0x12bc32182ea83a7) (w 0x14ac5be8c0301a2 0xc646ad40d186ba 0x326c0688af883c3 0x4c44b0835d03c2))) (q (q (w 0x3460b988b9105a 0x3440df8319100d 0x25841bb81d3105a 0x34615b81731172) (w 0x3b1c043838b1c81 0x6fe0d283191c5e 0x38b46ee8f271e55 0xc5c0df831106f2)) (q (w 0x3b4a0e9c015034a 0x79618881e1862e 0x330216bc1011225 0x8b418382570b36) (w 0x86436b8ca30532 0x229a175c2a90436 0x5cc00a80d10d02 0xa5c116899e86ef))))) (q (q (q (q (w 0xe2e15483a104f2 0xe2c0c982eb0091 0xbac4a5438b856e 0xadc0688ca3045a) (w 0x20f21f6c21b0432 0x1adc4a744918d02 0x1a3c31d860301d2 0x1d8c2bd857908aa)) (q (w 0x2684381896f140e 0x124633f82a90922 0x7ae4c581eb0ffd 0x3b34400824d1b41) (w 0xc6414b859512f2 0x7ac1168f271d96 0x15ec2bc83ef09d6 0x29143c08763172e))) (q (q (w 0xc5c4d0870312de 0x19f4021867f0552 0xe2c1f680710922 0x1a0441e82b701a2) (w 0x27f20f5c38b01a2 0x7ae15b81eb0a56 0x253c4d08bbf0e05 0x8b41838043108e)) (q (w 0x9e414b867d0cfe 0xe846748e3506a2 0xfb403881eb06f2 0x79415483770716) (w 0xadc36b84fd03a6 0x74e0b9801501a2 0xfbc76f89710a41 0x395c32585ed1b42)))) (q (q (q (w 0x61c18785950256 0x244c48581911c92 0x64c36b856d142a 0x934074821b15b2) (w 0x1eec116829704ae 0x15e43b7876308f2 0x9e41d08071034a 0xc6417582971d9e)) (q (w 0x1a04021899d045a 0x6fa021c2a90cfa 0x3420c8c1a506f2 0x10e0b982b70086) (w 0x4820dfc56d15b1 0x1dbc073802d0df2 0x4cc2be817f141a 0x14e43d084610256))) (q (q (w 0x23643fa81d90a76 0x284c4fe890510ca 0x23ac04e8011142a 0x1a047268bbd037e) (w 0xc641d08ecf0326 0x359c14b827904f6 0x86c10c822d1946 0x267429281910552)) (q (w 0xadc06881d30086 0x132421a402d82e6 0x2e2c22f8d5e8087 0xb618d802c81a3) (w 0x39e49586871205 0xb618d802d1411 0x3b2090c6871255 0xb40f040ed8a56))))))) (q (q (q (q (w 0xb600a831b0622 0x2f620c8c0b31ce9 0x279c4b7812f13fe 0x6fc1e28ac6837f) (w 0x1c9c3948a070d7a 0x358a0e9c53716ba 0x1734420860309da 0x74c38086bd1712)) (q (w 0x211c71b83610cae 0x281c4278837108a 0x1a1c3938729037e 0x22820e9c5370d02) (w 0x9341f78b030dd2 0x79651b87790b32 0x1fbc080802f023d 0x233c5c4832109aa))) (q (q (w 0x1c3c0f288cd0c0a 0x195c2e585a70f32 0x106c25982f10c06 0x5a435e86bb04ea) (w 0x216c469853702d6 0xbe09788c7117a 0x195c4668bef119d 0x3ab432885991a3a)) (q (w 0x38c700831f1d66 0x3f5c6a0815d02e2 0x1aac1708dd7178a 0xbc1a8835d1142) (w 0x6fc37a86fd0f62 0x234c46488371196 0x59c29b81d31646 0x1a04343868516ba)))) (w 0x3b4462402f89fa 0x1e3c57487c9117e 0xb4c8c90c32 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14955417426364607916704153666395979791),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,174),(13,13355909257),(22,15034212545),(23,58034269075629479643316253),(29,9187519003930297753801),(30,12886425686),(31,435805674616520401644369838214),(33,12322825909438941618190),(34,704545),(36,2031858),(37,75566276427603069115891869),(58,8670811983992216232071),(60,75264044999740253053100177),(61,86871620378763),(68,160950038533970314825782403086),(77,76473745596118427655340192),(79,927837191354318991),(80,1099011912359174291),(83,1121529911972421813),(88,9261292469422830854289),(89,16711983320),(90,16644817089),(92,7711639835105849180297),(96,932332544577454225),(101,86448526675461624815624211),(102,8412728729588269785233),(103,9298276025712023183453),(104,72543814246047864993816657),(106,8117414157133615882380),(110,75564800543955386132258950),(115,15436873824),(116,130307631472813),(118,37782879903088132489469969),(119,8855148809893817745441),(126,66498631664601462463430801),(127,616550964981306517872125821068),(129,8296213655892576140887563882840074),(130,16617195862012035563948715911994859530),(133,8892357587953001930905),(140,5760432135305116150217077826986007),(144,126458870366295),(146,1441187618846138397),(147,851283145185796182),(153,117570471193471488694116358),(159,9335169516612718272666),(175,981886983952629915),(176,1026944424327389391),(180,4888585664230167761005307035648031),(182,1085494517749383337),(183,121508115734677),(185,14966857915),(186,72846304045470238884880553),(198,53199119357155448965939336),(200,75263934305761714184126609),(202,131953946124400),(211,75567051289957547115929773),(219,1008893188151312417),(225,100953866267494516076961806),(228,1008911879848984609),(236,16644177936),(240,136352395329708),(247,5801326277998667512979586556354588),(250,9150621010529017077857),(251,12987052816778589241376),(254,75566276427614066379538574),(255,1378164161628233746),(256,194621209362531),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(261,76171182140358783877128334),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,16242262243),(273,792729753027223687),(276,1121518915312574603),(281,8966153550553152667782),(282,15503999145),(284,1139544312159985845),(287,109962371203209),(291,1094498969231777973),(293,128103306305670),(295,1013431975439179921),(296,72846082666535204345479328),(300,9335079424827686338699),(307,837765199746654346),(308,70730646949642642327437483),(309,1053937981860438154),(310,1053944578930204810),(311,75566534713553545852207242),(313,29233222134314316329596799642261265991261227237386),(336,123616834470152191827386402),(337,9335079445722031136913),(338,1026942225639629000),(343,614090803668842158225796489376),(349,12987016787981637378080),(350,136355616661664),(352,68009641239055374371422353),(353,8412557569709665730702),(354,7140032177226189398194071995605024),(355,12765583798203610259485),(356,9187505493132019638479),(357,1040445325121503367),(358,1080969475564880016),(359,9187577558973267247304),(362,13429788193594314203180),(363,1134975277898866711),(370,131956496654414),(371,1089973375546343570),(372,76473598089726430331855014),(374,1026944423991443601),(375,127008761307271),(378,16107069552),(379,116560246309013),(380,1139548159443640499),(384,127558852591751),(385,708177872841491411418101317646),(401,111225787599529899735916561),(404,76473450461725696653500592),(409,567632531328129256882359064697079935385643),(414,63144699078108941525088734178783240218),(418,67102282859116691494977678),(431,1441220604597805088),(433,604188189827517859368984289455),(435,75566497648920365718945964),(442,623997344747949569275357003930),(446,8966117539901095518355),(451,1135012671898730652),(452,5091464235976380812004695826096328),(454,623989184498667170528427737242),(460,5111761502069281994993905250607162),(461,1099011914909606109),(463,8043645194137707954209),(469,127558852665479),(470,14794739153262386675778),(475,16711983328),(476,1139544311757291745),(479,8486484108109022879815),(481,4746623651983399795855580090941575),(489,73450582465322117580153010),(492,14832787611),(495,9335174032309725266120),(498,1085491218207842461),(499,1094503917571219657),(500,76473782579687914745594029),(507,1126033510123397274),(508,827043686533867342118183862342),(512,626470204061668955872046833837),(521,1126029113016328365),(523,29319808829428677921341469),(524,842259452384034902),(527,995415378242396298),(528,1126029114627170474),(541,119860794843279),(549,16309272795),(556,1002765587665289297588608630850),(557,9224435015573008933037),(567,8412728726838752960665),(568,34155991763780352463994912),(569,1026937277300465809),(571,8671005664617535496397),(572,3547423),(576,71333523232276441975726225),(583,1067481219825541326),(586,72543814259587258091184289),(590,4612172457219889520669),(598,4427745561524495343667),(600,16617236399593237087901235419493253126),(609,465519862336850895076083253388),(610,1103480874954039442),(619,123314123386405015691821122),(627,9335151508813694591149),(628,1982578),(631,2908467),(637,68915745429563624255717533),(639,16309297371),(640,1008905284121591904),(647,626465065573366618506594238632),(653,9224371956933029609619),(665,1126003273486229651),(670,5756068766866727477337),(672,136352327458880),(673,12550774955),(676,1139544312226996437),(677,1026942225773822109),(678,1139536064883155144),(684,96722109214379864981995610),(687,9335178533706839466141),(690,76170628670473784838586524),(715,1058442130840871051),(717,15705358563),(718,16242229475),(719,8191291231262410662027),(720,5111677307637287009360625198022698),(721,1121523315976560841),(722,1085491219147604103),(723,297140974714950986839901093940),(729,9187564032779745624237),(730,76473745663681218024734920),(732,1044962122311278798),(734,601709892007997357696298074250),(738,139104060432565),(739,932341891634348167),(740,1040455772562382982),(747,9335174031211086225629),(749,8892357587952331227305),(750,1080992019110232232),(751,9150670557827942449320),(752,1117024664621220008),(753,874062140669395314921765167178),(754,63145348290970494991996903881989120026),(759,11812520078),(762,1121528813870252205),(771,73148535410284860999516305),(777,1058458625931436205),(780,1085492868750647441),(782,1135039063399416012),(783,999887088877969543),(784,1080994218401956012),(785,76171514199766513923891408),(786,1135039063399170220),(788,96768433021074),(790,13577312604387119996945),(792,96768768532615),(799,9224471048769685373140),(812,131952939311216),(813,11812552870),(814,11409866894),(815,1288112508703596570),(822,1094498968560877749),(823,1292601816894627872),(824,9298212941231439978587),(826,75567014414489848808702132),(827,1117027414004367540),(828,5111783787408652626005325860470984),(829,1135043461982617780),(836,1837534626316075094),(840,84122774093910),(842,34156102417216046910119953),(849,9187564045425672847533),(857,29319845736439718850330655),(864,623996741613367464854040150130),(865,1094503914685292717),(866,76473524266718039268647133),(869,76473450448211049077776560),(877,14351864145614343323654),(878,8486502186836680622214),(879,1040455770481967239),(880,810745251450986582),(881,8892118868581959327883),(882,15089887040847405711394),(883,14020088509750865256508),(885,3547451),(886,309519165923766794971811274812),(887,123315045737123898500644930),(888,3481873),(889,1004388484850630684),(891,3449113),(892,3547417),(893,1121528813870096557),(895,3416349),(900,157784281055264),(901,1058448728514674830),(902,999913480378474635),(904,14499591248083033849922),(905,1801505829297111126),(907,9224457533572756660429),(908,856720400505552597449374777372),(909,100953940049925979601756174),(910,3383611),(911,3416379),(912,106114483224733),(913,113810192195719),(914,80273610948675),(920,3547457),(921,3219811),(922,15503540366),(923,1765477032278147158),(924,14647165200672710262850),(925,3219787),(926,14942313105852063088706),(927,15052993570294320398402),(928,932341341542989959),(929,9150449837458353037343),(930,3023183),(932,3481935),(933,3514703),(935,3383639),(936,9187573055923462873301),(938,2842945),(939,1292583126337929242),(941,3514715),(944,58034269170230913495998497),(949,34155991763778151360233489),(950,75566792949965526534676619),(952,9224493566767822184658),(953,1035908187906162790),(954,1058448728715944075),(956,1094504467595583690),(957,10551803340134145040398),(958,76171292834334579537576138),(959,2974017),(960,3416427),(961,76473782561672416254722225),(965,1080944184179867760),(967,1085492868750647503),(968,1139543212648267957),(969,810742502202245148),(970,1080977169931051089),(973,96768768565387),(974,16242131034),(975,1116972981198831736),(976,3579064710499651502097),(977,136905372598441),(978,8191291231262477500551),(980,11585118278274758623261),(981,8855419042361449373723),(982,127008761069703),(983,16980533470),(985,1878069771338743868),(986,1026919683100868776),(987,104576695564619044209549341),(989,3383659),(994,136354476007629),(1006,68917073743773313178738833),(1012,684627416971264024),(1026,76473782521130672752828589),(1031,711653963477475462),(1032,16309248207),(1042,8486484144393913065499),(1048,1441187618846146589),(1049,9187528014429429596364),(1065,1067478470241165512),(1066,1121528814205984976),(1068,837768498281513018),(1070,864771402066083904),(1073,927840490828922958),(1075,98967590600790),(1077,981864992377716826),(1079,1008886590141939808),(1080,7822338331537795268742),(1081,1008911880251703329),(1082,75566497644411818020651146),(1083,12765709902292852555850),(1084,7600761162795520892959),(1086,34156139261156903793066016),(1088,1135006073687965820),(1089,1031447472856350753),(1092,8191286701821508370577),(1096,12765561280206010277917),(1097,116009685147786),(1098,68613440138143526198296711),(1100,16107659376),(1101,1058448728514478215),(1103,1139548157228982419),(1115,9039931519648803373198),(1138,62568515887658852229988495),(1147,1004405533187612826),(1159,7084234306634415071249),(1168,1878051077896093722),(1172,1080987069696835665),(1176,9224214306203972722827),(1179,1035926881885814886),(1180,129205167079578),(1181,70730351783723065270190218),(1195,5050921696969258661389631197773978),(1198,16644980966),(1199,1058448728716075162),(1201,27808651527870649867649046),(1202,900812295659192457),(1203,12322934001327489499206),(1204,125359158403281),(1205,999912930287362190),(1206,16643981415),(1207,3383583),(1209,1445673074652561430),(1210,563003285641371677),(1211,279798327561780294207553093649),(1213,10551947470165694996502),(1214,5801383230797183359292692140400662),(1216,1094477525197996179),(1217,1094503917638443206),(1218,12986944725439260139551),(1220,1589788262728384526),(1222,8855148803293056737310),(1223,71637488897301857596391520),(1224,11946762390),(1225,1508768004556062768),(1226,869297544165040273),(1227,1126003273486385179),(1228,8855301932278463569979),(1229,9335169526511208628397),(1230,1884281),(1231,2031846),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,38883123725234639562891388470669000718),(1235,127008761045097),(1236,1008911880251637793),(1237,1094477525801844870),(1238,1013406134097330321),(1239,1441220604597854256),(1240,138555110105300),(1241,3579078226246335963158),(1242,1126029664986726539),(1243,127008761258163),(1244,1139548161054187691),(1245,1004406083547447435),(1246,1058442131310518414),(1247,76473450479742294387597524),(1248,127558852821167),(1249,1121528813870399663),(1250,9335178538109382574258),(1251,1445673074652528654),(1252,19647258394216945615552526),(1253,136352328163480),(1254,37782916796570231252451357),(1255,1085491219751624864),(1256,8191286710067912761498),(1257,1085494515534741673),(1258,842269349196734606),(1259,69521425919072440157798539),(1260,3514721),(1261,2892097),(1262,1445708812874547232),(1263,9224214307853374431371),(1264,199027308986435),(1266,9224430507025914781835),(1267,3383643),(1268,1562802403186245712),(1269,309519165923766794971609792538),(1270,1134987379708313724),(1271,9224218816400804126854),(1272,9335079445721024561305),(1273,1139536065151606984),(1274,127005405601962),(1275,67705712620638843091812430),(1276,1121528812594897041),(1277,139105000005852),(1278,16913465468),(1281,127005539819670),(1282,2892119),(1283,3416445),(1284,16644833376),(1285,932341891634380959),(1286,14315123807345938333762),(1287,139105000005820),(1288,16779059359),(1289,16644522042),(1290,16644292638),(1291,1441220604597854240),(1292,8191142586633432547467),(1293,918828892453724301),(1294,75566534722573941461344395),(1295,1126033512875180210),(1296,96218610016398),(1297,1441187618846318624),(1298,7084265876919165763648),(1299,82473171107974),(1300,1058448728581857449),(1301,129758144315579),(1302,113810125045910),(1303,136355683762240),(1304,16241918016),(1305,1139547611231699122),(1306,66195256358414255779225661),(1307,1094504467595583658),(1308,11745435790),(1309,16779059407),(1310,127005405601934),(1311,3383631),(1312,34155733468823776722681870),(1313,29319698112943135964528654),(1314,3416411),(1315,9224466540772346970290),(1316,9298280537558256320614),(1317,12765664863547799822362),(1318,1139547611231748312),(1319,10588913033502559690766),(1320,24181431293125797785845777),(1321,1026919682631098536),(1322,619038935314301199030422716555),(1323,2031845),(1324,127558852591791),(1325,127005338452110),(1326,1126033512673812693),(1327,1134992872366907451),(1328,8929061886975671803965),(1329,7637794315864481456267),(1330,66498779342142890883367052),(1331,8892344067255361183910),(1332,2398292919958622093326),(1333,127008761233583),(1334,1818817),(1335,8670987641972487217325),(1336,856725237389638869256136818714),(1337,1982694),(1338,9187564043226247192749),(1339,3481969),(1340,94018647244934),(1341,1135030266030686301),(1342,1126029113016426669),(1343,1135039063399211180),(1344,1080987070167130256),(1345,8929264585249029316743),(1346,1040445877024710791),(1347,8265145761001031032979),(1348,6494024117452704669832),(1349,3023211),(1350,199565723009056),(1351,619040749994478365764264083594),(1352,132502896582795),(1353,65289410557456870878118033),(1354,137451504312474),(1355,1855518784564232221),(1356,571981194188769816107741872154),(1357,1139547609889472693),(1358,8302034753246343700633),(1359,8191291231259122057351),(1360,8633913992245169733770),(1361,139103590383803),(1362,309514329630138468605683433504),(1363,1126029114626760843),(1364,1058466322848465038),(1365,72846488503903778604712080),(1366,9335065933272942092441),(1367,74962367019223544285446278),(1368,1117027414004408500),(1369,3481963),(1370,1139548160517701813),(1371,103915594293390),(1372,7674696810111240904840),(1373,788221204657979531),(1374,1085497268072161446),(1375,9335174031210079535316),(1376,1085491220020134095),(1377,7637740263871517638790),(1378,8043586647342552670351),(1379,8855491084563197567006),(1380,13577366650333239574576),(1382,7084252354570109820987),(1383,1094503917571096746),(1384,4746653365566657063391271668760710),(1385,8855301946026721869968),(1386,7084401006900703273116),(1387,1121521666642092236),(1388,16644784218),(1389,626471715551056927828372717737),(1390,1026944424931451080),(1391,14899962043),(1392,1080969475564863632),(1393,1126033512673747122),(1394,911200040096166688525549699102),(1395,9335178504020159619229),(1396,1085492869623087313),(1397,9298280542513307254996),(1398,999886538987937931),(1399,5132068670775950918016595398099117),(1400,133603213492374),(1401,2398346963154150572054),(1402,133603213525146),(1403,1013431976714641568),(1405,5071166967464188801415526418202780),(1406,24181431311140196295327761),(1407,9150638968849547518027),(1408,13892837519),(1409,134156727894203),(1410,1139547611231781084),(1411,23879015370781403396653070),(1412,136905573990569),(1415,9224371956382669840538),(1416,10551929440923711389721),(1417,133605831098555),(1418,264946977058585753522872246294),(1419,309504657042854804172140847118),(1420,127007620407462),(1421,1292566082363932698),(1422,9335151509361906786461),(1423,76473561169208987493032109),(1424,8966176093294126809288),(1425,1441220604597633053),(1426,9335061411529963667552),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,1026944424662892697),(1430,104576031414278396255133725),(1431,1126034609567867050),(1432,29319698112917294823981078),(1433,29319698112917294823981070),(1434,9298244509318241714317),(1436,16309272763),(1437,309517654212968340240143351840),(1438,515043509127709532471063355532),(1439,999913480378343563),(1440,1026923530921648278),(1441,8412526041763293757582),(1442,8191142586083274047633),(1443,29319698112943136233275424),(1444,9335119977016817238189),(1445,16309379294),(1446,37782916796576828725092377),(1447,132506655146153),(1448,1044962122311254216),(1449,8191142586633432547473),(1450,4464548965583463874585),(1451,123615100291544634567647238),(1452,10551893412126692425745),(1453,10552217703737335218207),(1454,1982551),(1455,76473745663678469447049394),(1456,75566571647587286204924108),(1457,1657439569421631592),(1458,8670969634171249090695),(1459,1026944424931295389),(1460,68917073752784910748811421),(1461,34156139369260889183813712),(1462,8191286724910715617415),(1463,76473524289237686672859340),(1464,12885844032),(1465,8486502187386772472008),(1466,8043694749126906568850),(1467,1089970077414260850),(1468,136904701657257),(1469,1562802403186180128),(1471,1126033512673779925),(1472,1126036812349587637),(1473,1040428282691068039),(1474,8043708269824413597895),(1475,8892389113697800659114),(1476,1121530463808970968),(1477,1080987066072694873),(1478,1058449279075868826),(1479,71032878431577794735104200),(1480,119861331779735),(1481,1126036812349456565),(1482,1094503917571219669),(1484,76171551088751611135893706),(1485,623996742166823858302160109778),(1486,1508759207657734176),(1487,9298167939323516395550),(1488,9335110969817562456218),(1489,1139544312227045589),(1490,72846377854976078946623630),(1491,9298140877039728304144),(1492,16779059419),(1493,76171477315286115515252910),(1494,8265006121920630620221),(1495,1085463729074946190),(1496,9224218816401005338781),(1497,66497229585940075653529739),(1498,981886983818403975),(1499,626468692498534533418446102701),(1500,9187573055923462799573),(1501,435807186068978857755702050955),(1502,106114483200145),(1503,8458383848191200402402953375744026),(1504,76171182131347190535807180),(1505,37782289463144990367801366),(1506,133603280773274),(1508,626473226634517447122257297612),(1509,72846451628415734097707150),(1511,10551929440373620023313),(1512,1878069771875745852),(1513,13577366650333239771216),(1514,8191286724913870004363),(1515,4169432579004432777248),(1516,12765709898993713274909),(1517,8855419025868774957083),(1518,544757697290793403921059741836),(1519,119861331779730),(1520,304929558669131933395574768967812839014544),(1521,9224435015574619922637),(1522,75566571647587286406349006),(1523,76473782557167166487675058),(1524,1139540462862303419),(1525,9335178535360200933549),(1526,1441205211435073561),(1527,14020088509751939129436),(1528,1085494518957547718),(1529,15772401851),(1530,132506990485703),(1531,132506990485680),(1532,1504253408134668358),(1533,37782289463144990367801358),(1535,1085496717980950733),(1536,15772401883),(1538,8191340771408537182347),(1539,10551893412126692392977),(1540,1085463728604979342),(1541,1044962122311000233),(1542,127008761258150),(1543,1085495065290580110),(1544,38884340952089902338576044580126580750),(1545,1135043461982617789),(1546,4624941576783459198285937898668188),(1547,29319845686869884500394006),(1549,623997346519062210572633743530),(1550,1013423729169260689),(1551,1013412731167154318),(1552,32342344752912628957028366),(1553,9298244509318174744777),(1554,626470808782878213465190285513),(1555,238048629981216),(1556,194068164870176),(1557,1089998115900219527),(1558,29319845736440270149992480),(1559,5050916748231932654310808907808912),(1560,71032730835103358228185226),(1561,1044962122311344334),(1562,9187577552375257735339),(1563,8633972545086028857479),(1564,13892706443),(1565,8302034753246746378385),(1566,576949579732901759349121204358),(1567,1121529913046163637),(1568,932341891634348177),(1569,11806479192865622065184),(1571,1139547609687875765),(1572,1135044011537080521),(1573,102815478497427),(1574,1040428282691272873),(1575,1004405533388808346),(1576,9335178530961013186717),(1577,16980467934),(1578,1126003273486385299),(1579,544755278406032920444406988938),(1580,5050916748228279694518374927654944),(1581,10551947455322220896270),(1582,1008893188419747873),(1583,133605831172243),(1584,76171551124784806201032882),(1585,8265082710607321956496),(1586,9298244509318174679241),(1587,9298023808193931911324),(1588,8633913992245169840270),(1589,309519165923712737481087778833),(1590,788210208669253766),(1591,1139544862452629714),(1592,596754805312387332284288794768),(1593,8043645190835213647905),(1594,11806208973588706598929),(1595,1040450824424702118),(1596,16711516246),(1597,594278926894230729243063615630),(1598,127008760782983),(1599,87421308977238),(1600,1121528813870399654),(1601,9224430503177825673370),(1602,8560262142083443318919),(1603,8929061897423448850567),(1604,139103993340111),(1605,86446239720617418101612566),(1606,62870636662092568835793031),(1607,13577312602188029493265),(1608,15772115115),(1610,123155503849561),(1611,47524079486250547640523421628393324575),(1612,8855274911783164182555),(1613,12987070831177165439005),(1614,9224457533572756381866),(1615,8633724794875492786192),(1616,75566829870474720150126760),(1620,8191142586633432514695),(1621,8191142586633432539271),(1622,8412526042313250930856),(1623,842269349062525062),(1625,9224218816400871252141),(1626,810742502202261534),(1627,306285038045603313554438016910984563081247),(1628,864790096045736000),(1629,58035339234529919429312576),(1631,97868280176775),(1632,9298285049412207788210),(1633,7084337941660231131200),(1634,623997044324487282614945054891),(1635,815247750492995727),(1636,8892118868581690892434),(1638,1040445323644903559),(1639,1040455772562309254),(1640,1094503917571063974),(1641,1035933472713662528),(1642,1094503917638443174),(1643,137451504312490),(1644,132502896591017),(1645,11745444009),(1647,121510666330258),(1648,999890387480076435),(1649,6862977020473640075402),(1650,1139539913509036205),(1651,68917073752787110040166545),(1653,8264857502583775559738),(1654,1013397337601654926),(1655,8892375604000980631728),(1656,8633913992795529773222),(1657,12322906976431257542726),(1658,12322906976431257542670),(1660,788217355763310608),(1661,71032730812578761746538634),(1662,1139547611231781052),(1663,76473782561672416254722220),(1664,127008962789582),(1665,15504023758),(1666,1630427866926506026),(1667,864778000343957537),(1669,623994626140594960057253593254),(1671,1013432525933666450),(1672,1040455770549117063),(1673,6457072074813548388382),(1674,15571149026),(1675,1026944424327389329),(1676,1116994972370542650),(1677,1085466478122352670),(1678,1121528814205984944),(1679,76472675437228434505547921),(1680,1062978720112394410),(1681,9224457533572756398253),(1682,1008923428546789520),(1683,130303873360038),(1684,10604453918),(1685,12987016787981905813536),(1686,579425760714622238660811366566),(1687,128655344132265),(1689,10604142622),(1690,16241639454),(1691,1121495274805772318),(1692,15436333086),(1693,1139548161054572725),(1694,8634058098081557733406),(1695,12765628834750780792858),(1696,981871590655615111),(1697,9335178535359059763357),(1698,136904701657289),(1699,8486502186833526481030),(1700,1117024664621293736),(1702,9187573052624927580329),(1703,74962256293718161978941606),(1704,8043735295270669844679),(1705,1117015863091470423),(1706,129205166981262),(1707,70730351783723065471516810),(1708,1080981022584717456),(1709,136354475475033),(1710,9298212923638247186507),(1712,1053965468308422745),(1714,9224466540222524047538),(1715,96768768655499),(1717,5132068666241372136679530912972944),(1718,1121502421631352862),(1719,1058472916629209118),(1720,129203220455454),(1721,128104850071694),(1723,70730536080009972552138919),(1724,4612208486566060097565),(1725,8191106557836413485191),(1726,810742502202146832),(1727,9298086833846011830353),(1728,9335174031209878143154),(1729,8744810635517526139046),(1731,1008885483583037465),(1732,5111761502069282085085689812615227),(1733,981899631557959818),(1734,581899224122280501407271682186),(1735,1126029114828603598),(1736,1117015865373171770),(1737,76472970810329540158881946),(1738,309519165923789313519502458912),(1739,999887088878067859),(1740,2535581004225145997741678519263246),(1741,133601804148883),(1742,73449327879534231757643840),(1743,601696894136758918143689146432),(1744,13356005721448725102634),(1745,9335178533709792256157),(1746,7084252339176946802713),(1747,27506087995559712257204238),(1748,9150666051479267508390),(1749,8191142586633432572043),(1750,16309248159),(1751,71335294344913888814252206),(1752,788217356098846858),(1754,932341339932188702),(1755,1058442681200550027),(1756,76171551088751605766504582),(1757,132506990543021),(1758,1116991675178483832),(1759,8671005664617468125323),(1760,5276061565447137648662),(1761,15033327712),(1762,12765628834200420999194),(1763,12684992654),(1764,13355924648408021327914),(1765,9298023757610624966720),(1766,8043492070650799120522),(1767,1058442681200779430),(1768,130302598029450),(1769,138554573168781),(1770,8892389116999019921579),(1771,133603280773290),(1772,1135043461848514747),(1773,1103507265045233832),(1774,124806650757288),(1776,1026923531391565992),(1777,1026919682631073959),(1778,75566571647587286204948686),(1779,9224358440635784052890),(1780,75566276283478535056892058),(1781,981886983952621703),(1782,6936818042713054355603),(1783,153824247165813226898073070772647151149090),(1784,1099011915513651410),(1785,85222285762590),(1788,1040427732599791755),(1789,9334903784442218922014),(1792,1126033512673271955),(1793,96218677174407),(1794,1026923531458625678),(1795,76171551088751611135533226),(1796,932341891634380939),(1797,8966176092742692970630),(1798,1094501713648107550),(1799,1040418382992457758),(1800,9224394456786271568042),(1801,16711966892),(1803,87421308977176),(1804,810742502202212376),(1805,10551929462364255281166),(1807,76472675473257231524511897),(1808,9224218816400804126867),(1809,37782510941182860168790047),(1811,981870484633411611),(1812,86446239585456102966550542),(1813,8265123242997524987979),(1816,544755279439118145865691332752),(1817,16174817457),(1818,711654509138894875),(1820,837756402310529047),(1821,9335174031210683146397),(1822,134156727763131),(1823,8486213926217247629345),(1825,122609438769182),(1826,1139514620849135674),(1827,1085463728873529489),(1828,1040455772562309263),(1830,1134992874514653270),(1831,122601586933790),(1832,70729798237268071574225031),(1833,96768768458887),(1834,75264044999739703767072925),(1836,1085497267669303441),(1837,1085466478122491990),(1838,1013428677307007121),(1839,8412728729584041926801),(1841,13577312602188029632529),(1842,864776900026572833),(1844,9224466535823671967890),(1845,75264598474125008059506897),(1846,7084401006900703223964),(1848,96768768655375),(1849,1053967118582825098),(1851,6973711525362110013470),(1852,8855491110951476633678),(1854,9335178534260957520045),(1855,69823805015482679726301350),(1856,136354878177310),(1857,8892393618399490113712),(1858,1008889889078911009),(1859,139104530211023),(1860,1080962878159519856),(1861,12765583798204147130397),(1862,41875144472763757057525538908229812372),(1864,136354543165518),(1865,8966176092742692946054),(1866,75264524628598619127906464),(1867,1139547611231649980),(1868,1139547610761969852),(1869,122606217510990),(1870,9298276039462093471931),(1871,75264044999740253589995677),(1872,9224358440632226390091),(1873,9335178534809304211644),(1874,619043470225141935023693471899),(1875,1008911880251736097),(1877,619043470298964957158115213480),(1878,1026919682966642856),(1879,1049464069583937707),(1880,94018915721354),(1881,1067478468093370536),(1882,41875753076289833262949436743484784794),(1883,73450656261288018413158559),(1884,12987070831177367224352),(1885,16644685902),(1886,5071154588063832872629420101435538),(1887,864774697848676383),(1888,711652310518341665),(1889,981883686357368922),(1890,1116976276310319127),(1891,711654513232846881),(1893,1094503917571096749),(1896,1134990677303369817),(1897,136351522848936),(1898,15436824666),(1899,138553901154391),(1900,16913318012),(1901,8486186877131357364311),(1902,16644276252),(1903,16644964464),(1904,10552235715935009497113),(1905,1004405533388824733),(1906,105564458377280),(1907,76473745663674068514472104),(1908,1094477524929470599),(1909,9298140900131283918875),(1910,856725236946700783730016108570),(1912,12953460909),(1915,8043618171433854951451),(1917,8458383848191200402402401539301402),(1918,127008761061545),(1919,75566534713553543167557766),(1920,15705358442),(1921,16644915306),(1923,940906974040123966614305194044),(1924,16108011632),(1925,15436316700),(1926,837753100084912186),(1927,702645111263797276),(1929,999919524538212499),(1930,3570137421548684402711922130141318),(1931,8560262142083443261511),(1932,9298240005718076661856),(1933,102816350814342),(1934,8043492068451037167649),(1935,981871590654828571),(1936,69823878815969223959216296),(1937,8523422696030631985320),(1938,1053925883809448025),(1939,9150666051479267565736),(1942,15385147566806989758493),(1943,58034896418080613427060769),(1944,190769629986848),(1945,7084387477404552478753),(1946,8191070527389791576209),(1947,175934544551968),(1948,8670969634721743102099),(1949,136354878455872),(1950,557138910998504083376164716682),(1951,4543809454630313301892351223070870),(1952,5866762756404336099352),(1953,56825306493165181198278796),(1954,8265069192108837552161),(1955,8634008573885262413959),(1957,123710024925262),(1958,1026940026213728456),(1959,9150427321111833264248),(1961,12550758539),(1962,7600743148397011410975),(1963,534854176644378894203255701640),(1964,9224214307853374275723),(1965,310374907672507114416687362316239851683984),(1966,4462655056206179551408873255616652),(1967,9150449839109366169734),(1968,16175112400),(1969,36225235722844402671085378305479933969),(1970,4169432579004432646161),(1971,96218677297201),(1972,309519165923708233881460408337),(1973,702645114417717281),(1974,80273879416966),(1976,918831641232777354),(1977,1094498969097773234),(1980,534854175943384603354314457224),(1981,9224430507026049245386),(1982,11812552846),(1983,999887088878067851),(1984,72846414644858892733243558),(1985,1053944578527314058),(1986,11812520075),(1987,711654512695713825),(1988,15704998057),(1989,12765561280206010277919),(1990,9297807599670978142223),(1991,27808651527885493341773846),(1992,16174686381),(1993,1121528812595183789),(1994,16174686353),(1995,15237492540627860709402),(1996,10671497359),(1999,10671480967),(2000,1135030266232520905),(2001,9187573055923462799541),(2002,264946977058585738679398121486),(2003,8892384612848361750673),(2004,1892519),(2005,8855419053355559501905),(2006,109412398870107956041179215),(2007,1085494515534536846),(2008,15571148998),(2009,8855364983771751915550),(2011,94906506713487256108621874),(2013,9224466514930870493318),(2014,1022419930287661190),(2015,549693438037000790127145959448),(2016,7342856270845887489854323978526750),(2017,68916999808162835058630795),(2018,10551929459065653248025),(2019,10551893430268634284049),(2020,837764649587949703),(2021,38883813485617791311710777597212483598),(2022,8302034751047320461457),(2023,34154552624975088409780238),(2024,34155069282428490340286481),(2025,1026923531458625551),(2026,9150593953745940783137),(2027,1126033510123397259),(2028,11812552719),(2029,1085492319867273425),(2030,5071218968503138000183423285952680),(2032,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac71e86b31141 0x19945dc88c5096a 0x233c42a81690ea2 0x5fa0b4c6030c0a) (w 0x12ec25084b716ea 0x16643538df10c7e 0x614267850882d7 0x95c00a41718eb6)) (q (w 0x2de45c081bf9d56 0x23343538a370b32 0x13f45ae860302d2 0x20dc464868111a6) (w 0x6fa0b4c6871196 0x16645c08b791192 0x1a9c27e868111a6 0x6fe5ae86871196))) (q (q (w 0x5ac3328d450775 0x108414482870d86 0x3aac76581bf0bf6 0x1a9c2cc8b791702) (w 0x1a0446984fd16ba 0x5ae34388cb1192 0x1e1c3c2847902e1 0xc7c16841718bd6)) (q (w 0x30744b5859f08f6 0x5c41f988bf0ad2 0xa6c126825500be 0x234c4668a5b1542) (w 0x1a1c465822d0d02 0x80427781fe82e3 0xce419d8da106b6 0x2d9a0dfc6870d0a)))) (q (q (q (w 0x2b240bf84550076 0xa5c14f827f0502 0x29d446781bf049a 0x36c18f8315001a) (w 0x3241718a0301a6 0x2d7404b809110ba 0x8b4464868111a6 0x10da064c6871196)) (q (w 0x22fc53883f3099a 0x1e0453b87490192 0x1c0c383871f148a 0x22140b88071030e) (w 0xcc409c8e23118a 0x375a064c8cd09fa 0xc546508cbb06de 0x5c635588c9063e))) (q (q (w 0x5241268d051cd1 0xb8435583f71bae 0xdac65c41bf96ba 0x3b843f741d386ce) (w 0x6fc3c3832108f2 0xc7c0e9836f07ee 0x228435582e102e2 0x5a40b588cd0192)) (q (w 0x2d744698815106e 0x32601784fd0d02 0x2d741b785431bad 0x280c4ef8dcc82d3) (w 0x6fe4b7865e82d7 0x5a41ba816b0029 0x86435586b509fa 0x3a920b4cb5d05c2))))) (q (q (q (q (w 0xdbc36183f70b36 0x2d7417086ab1e16 0x5a601784fd02d2 0x17d20b5c2ab0029) (w 0x10d20e9c21b1cd6 0x25bc58841e588c6 0x2a5440387270256 0xc4c14f8397109e)) (q (w 0x8b414d8e130586 0x7ae35585a90b36 0x16bc4d8831f1fb9 0xb843558b0315c6) (w 0x3c2c1158fbc83ff 0x7ac2cc870b12be 0x7ae5ae82e10d02 0x3ec1c98973109d))) (q (q (w 0x5213acaf11c26 0x3ef20f5c07103d6 0x384c4a6882d0462 0x1ad40ff86810d0e) (w 0x18c413542b796ba 0x375c2cc8fbd053e 0x25344168a691fae 0x384c07d8351109e)) (q (w 0x4ac15b8af104ea 0x7ac35586810d0e 0x9d65ae86b503fe 0x3ec1c989c7109d) (w 0x294a15bcaf11c26 0xadc175c23d152a 0x9d45e28af506a2 0x5a40ff85a903d6)))) (q (q (q (w 0x13f43408b5d0d56 0x5a6064802f0d6a 0x62413980470bd1 0x1cc423c86f90f76) (w 0x3c342bc876f0ec6 0x22b445188570a56 0x1e345b140478fda 0x3eb465b87bb0b26)) (q (w 0x3d920f5c60507e6 0x7fe5b487c708aa 0x2d9c0f58f4b00f2 0x22d430280471156) (w 0x170c2e985cd0d36 0x280c00a41eb915e 0x1b6215bc64704eb 0xcee00a8a030c92))) (q (q (w 0x1f1c55c8deb0985 0x3f4400d83c905c6 0x161c2c285bf061e 0x1ac19d8f4b0ad2) (w 0xadc34e84f115ae 0x22bc30280471156 0xc8471c81eb0432 0x166445984fd1c26)) (q (w 0x1a0445c859516ba 0x22c40178813106a 0x6e06481690d0e 0x1cc423c86f904e5) (w 0x15ec60b876f026e 0x1154455852b1e1a 0x228c42b85f503a6 0x338a09bc7ed115a)))))) (q (q (q (q (q (w 0x11e40c4801500e2 0x2b247b38014856f 0x1c47e787c68677 0x11541e0844f00f2) (w 0x9341f7833b0b7e 0x17a45938f4b114a 0xadc3c387971f5a 0x6c023807b1156)) (q (w 0x7ac09b88b50c0a 0x20d406483211c72 0x16644598595115e 0x204c34088b91c26) (w 0x5a434388b1005e 0x11f474f401b96ba 0x11e21781e71e96 0x1a1c4588fa90035))) (q (q (w 0x173468a401b82d2 0x1b5c34b863e826f 0x1a0445c8b5d09fa 0x15e40388988856f) (w 0x216471c8f0d19c6 0xc54190822d0b3e 0x168c41a82b7002a 0x22c434088b916f2)) (q (w 0xade455852b0d0e 0x11a415b84ab0e79 0x3c345b5845508ca 0x22b445188ab0a56) (w 0x1a0445c8137116a 0xade2e186871162 0x1ddc15b804703fd 0x22cc30281eb0402)))) (q (q (q (w 0xc8434d8e391696 0x22d445788350d0a 0x22e42d18b5d026e 0x22c44e085c30d02) (w 0x345445840478d0e 0x9dc14e41378d0e 0x11c2e08e7f0892 0x175442c8015045a)) (q (w 0xc5434388b1026e 0x338a023c6811172 0x8b4667800318fa 0x11c0ffc01503d7) (w 0xc5409b85d510b2 0x22c440988b90036 0xbc340868702d2 0xc6c4cf401b8192))) (q (q (w 0x4de3378b10808f 0xc843ff41698272 0x11c465899f02d2 0x11e34388470d0e) (w 0x15c44e880db0341 0x1e945c742b78132 0x98c52d433b82c2 0x2642b88db11b7e)) (q (w 0xd9e0018d4686b7 0xdde02d8a5b1a8d 0xde6656822119e1 0x1a1c76a8047129d) (w 0x22c434388a68717 0x114c20e8450878b 0x1a7c331878287db 0x3e2c32186e687ef))))) (q (q (q (q (w 0x1c7c5228a07066e 0x14ac4d081390e06 0x1c0c19988fa866f 0xc642d08c970cfa) (w 0x1f3418d81a911fa 0x20ec47586d7091a 0x23b440c88ff0ad6 0x29b401685690ace)) (q (w 0x325c79687028667 0xa1c1d08319034a 0x14dc199863b0c06 0x22942b5883b11fe) (w 0x2064475856711da 0x29b4016856907ca 0x185c19486d28633 0xc6418d837b1336))) (q (q (w 0xb42b488f30dae 0xc5c431431994da 0xb42b483110632 0xb218cce3314da) (w 0xc66536831905ca 0xc6618c817314d9 0xcce013802515e1 0x3ba21bdc22b0029)) (q (w 0x3d5441d43e5803e 0xbac6ee8a1e8837 0xb843558af504f2 0x2142248c2fb047a) (w 0x61c41f880b1df6 0x12ae393872912de 0x23540c38efb0e05 0xe4c41b88151186)))) (q (q (q (w 0x14cc10244ab8956 0x2f12257c6ab1bae 0x1246170830f0922 0x18f2259cf530409) (w 0x2540d144eb8572 0x13be2ec863c812b 0x5227cc0830029 0x32cc00a4563812e)) (q (w 0x16862d68eb28b0f 0x1f22016c02d0169 0x3e1c40a88370352 0x172e2b78f128b5b) (w 0x31ba2ecc6ab1fad 0x11d401d45eb8cc6 0x190e2b889d08077 0x2b9a32fc6ad1905))) (q (q (w 0x96c5c346618d4a 0x1a4e1da8b6e8d1f 0x3cd235bc56d15bd 0x3d0470b46e78282) (w 0x1bd62b58fcc8dd3 0x1b8a37ec6d71009 0x15b460246e384aa 0xb060f382c08e03)) (q (w 0x252257c5d9095d 0x16a41dc40958ae2 0x1c3e2b6876c8773 0x12a38ac6ab1f75) (w 0x1bf45db404b8d62 0xbb60f682ec8dfb 0x2dca3b3c2131775 0x1a845e4476d93ae))))))) (q (q (q (q (q (q (w 0x1e662b58ce68f07 0xdda044c1ab0111 0x264568437780aa 0x1e9e0aa8a548f4b) (w 0xf4a0bac2b302e9 0x2cc33c43d39ee6 0x1f0e1098f148cf3 0x348431c85b70bf9)) (q (w 0xa5c3068baf00b2 0xa622fec2ad04ae 0x1a2c0fa463984c2 0x1c3e358870e83eb) (w 0x30d23e6c1b51fa1 0xc1bb48058166 0x1e9e04687a686ef 0x26923e1c2ab0f85))) (q (q (w 0x15a419d485b8306 0x217e15880148677 0x21961b8836d1bb9 0x1b42453c15b1eb1) (w 0xa7c73848c790ca 0x25ac429844e91e7 0xb42b380b490a7 0xb40ee8a1491f7)) (q (w 0x7a40f7881a83bb 0x284a0f7c1a518b6 0x267c2cc833d1626 0x125c1f78f030092) (w 0x4bc3db8bd90a0e 0x281c4fe8edd0a6e 0x7bc381871f148a 0xc6456c81d900e6)))) (q (q (q (w 0x7740f881e911f6 0x14c439e433d805a 0x9c416a45318a6a 0x1a1443342718bce) (w 0x10d41df890085ab 0x117429843bf8e36 0x4bc1f98fa515fa 0x160c1ce86d2886b)) (q (w 0x2d436b833d005a 0x23ec18b8ca0873b 0x1b5c016858313f6 0xcf41ce8611016a) (w 0x37221cec3110092 0x1e0433f820104e2 0x1c0c57e87770f12 0x7bc09783f3086a))) (q (q (w 0x1f3c482881b1216 0xc6434088d91202 0x7c40f481a511f6 0xb419e86b503ba) (w 0x7be3138641073a 0x1c0c58384cd1241 0x4bc62d83f304e3 0x20b4491891112a6)) (q (w 0x1a0434a890a886b 0x2b6476f81d91dba 0x6940f4843503e2 0xe7421a81ef08bb) (w 0x69401681e903ba 0x2dda0f7c31911f6 0x39f4188831705aa 0x1b5c1ce81ef08ba))))) (q (q (q (q (w 0xb447d8319016a 0x76205ac33d03ba 0x77418c80b500e6 0x32d2016c02d03e2) (w 0xc3a05acd7d00e6 0x378c00387b5022a 0x363c00541dd801a 0xb415e41ef9b1a)) (q (w 0xaf677883a083e3 0xc440f0802d06ca 0xabc2cc8f2683c3 0xb418b81e103e2) (w 0xb60248015133e 0x21420f0c6d703dd 0x1a1c3ff41ef9f1a 0xabe30289cc83e3))) (q (q (w 0x2454715813915f9 0xc6c01642d5885e 0xc463438772805b 0x22c216ac2d50fa5) (w 0x1fda18bc6870716 0x15ec26f8ed10a56 0x3ccc45543198afa 0x8f4323830e8637)) (q (w 0xbe43da433d846a 0x7842e88c0a873b 0x166479386d71a46 0x18ec6c585fe83c3) (w 0x183412b85fd055a 0x18ec75786368743 0x10d6210860b1bca 0x5940af804f0301)))) (q (q (q (w 0x1176746817a82bf 0xdc45f482831965 0x302c1228c4c8a63 0x214455288368a6b) (w 0x2292305c83f106a 0x19fe41d88ed0272 0x170234ac1391b89 0x2fac366471b9f52)) (q (w 0x1cf64fa80148e3f 0x108c2fc478984fe 0x61a3dbc6d7085a 0x59247dce291dee) (w 0x1540b24921954e 0x2a8412a829c9297 0x25541f98da692d7 0x23fc42889251176))) (q (q (w 0x24b416a88aa92e3 0x27216ac84111de 0x24924b9c0050012 0xa1c3da49799aba) (w 0x25fe5198e97160a 0x1e0a4c3cfd511a5 0x1b5c75e4989886a 0x3484211840a9317)) (q (w 0x19ea211c289009e 0x694390499b897e 0x3a5c1438b048e43 0x271e1d08014934b) (w 0x36da4e8ca3d0029 0xa9c3e049d78556 0x182c4efc8371096 0x88e15882228c17)))))) (q (q (q (q (q (w 0x384a4f1c2431451 0x91431b49ff8426 0x4ac2484a018c76 0x14ac47f4a1f81f6) (w 0x166c6bb8d2c9453 0x301c3e94a338426 0x2844c54a3d9b0e 0x28616e82ff05f6)) (q (w 0x297c40983611175 0x297e3358d4294ab 0x23b20afc15f02f5 0x239414e4a299452) (w 0x29b60e8861e91cb 0x1802538c3591675 0x164a2fcc5f90b42 0x11ec3864a7597ca))) (q (q (w 0x232c34388c0954b 0xf6016803c9597 0xecc193832d1dcd 0x23140e087d295a3) (w 0x33f20e0ce65103e 0x22d23e9c61114fa 0x2de42fc4ad788be 0xacc2774ae78b32)) (q (w 0x38c07089c489df 0xbe47a6865095f3 0x2b8c43842f98cd6 0x1ed40038ddd001a) (w 0x3eda17cc2f90016 0x375a438c80b06ae 0x1e2135c5d904d6 0xa9203cce9f0912)))) (q (q (q (w 0x307472e80cd049e 0x1cc41c842a58ad2 0x8bc14e4b0b8f72 0x2c366b8884e845f) (w 0x2cde04180310319 0x2c8a59dcdb50029 0x2d8e41b880b1a0e 0x12643bb845919e5)) (q (w 0x3eb42818201099a 0x2d8c2a3883f07e6 0x1cc451f89e70f76 0x195c5f787b90f62) (w 0x174c526869d10a2 0x210c41c83cd0642 0x383434385250c82 0xb844ab4459805a))) (q (q (w 0x27ac41a84970256 0x18141b0849d0dda 0x20fc428880b07e6 0x211456e89f316ce) (w 0x127601688370a4a 0x383424e84f108b1 0x3e1c1528d0688b3 0x202c0178015034a)) (q (w 0x27cc5b3883f10a2 0x116441d803b15ba 0x34e450a802d106e 0xa964258845107a) (w 0xa9418a81d31a6d 0x116669c8a151a6a 0x154c3088e13157d 0x151e3438044893b))))) (q (q (q (q (w 0x1bb61f186350bb9 0x87c53986971381 0xb3410c83b50cee 0x1a7c36a858d0176) (w 0x1b4c35086d70b16 0x1dde778827f0506 0x84c1f183df1a91 0x270453943df8436)) (q (w 0x1ddc1ef802d059a 0x1a7c350821f0daa 0x1b5c2c5858d0176 0x3e4413f82830da6) (w 0x154c10d8832859b 0x2d721efc2cd0aae 0x1b5613f828319fa 0x9fc14183df1d31))) (q (q (w 0x23ac01d8a7287bf 0xfbc2ff890b1a7e 0xe5c39389e70a0e 0x4ac01688c1008a) (w 0xf448089f3069a 0x9dc10d829f0daa 0x1afc2a28cfd0a4a 0xa0c13f83df0d3a)) (q (w 0x198c5ae42cd859a 0x174c273859a87bf 0x29343318abf15a2 0xac78b44e78f3a) (w 0x398c05481e50b86 0x118c53b86f10e92 0x139c56c402b854e 0x1cc15380891152)))) (q (q (q (w 0xfa436a85b28113 0xc742488d931682 0x6240c380fb0256 0x154c2ad86d711f6) (w 0x24042b5883f0b02 0xe5a054c5671232 0xfa6461839f053e 0x1c9c1f483291da9)) (q (w 0x22448f80a912de 0x20fc2bf855300e6 0x230c40e856911da 0x27cc2b5855b073e) (w 0x286a044c5671232 0x396406280c70c2e 0xe7c1cb88c28153 0x2d04190813e8653))) (q (q (w 0x6240c380fb0256 0x156209fc91911f6 0x1bc1078ab91c42 0x31c446804d191a) (w 0x1c9c194829f018a 0x155c36b813f12de 0xe7c41f85830b02 0x1f4401b856b0ab6)) (q (w 0x159c48c89f30112 0x3b0c1938ad8827f 0x31444682810562 0xdc09f8071017e) (w 0x24644f980890fa2 0x2262c185810ace 0x17fa09fc2fd0251 0xfbc426824d17ce)))))))) (q (q (q (q (q (q (q (w 0x126c776833905a6 0xd5c4388507092e 0x20d441b88910262 0x279c38e85251016) (w 0xf34082818a8653 0x3e2c71a83f507e2 0x2064409871913e6 0x15ac410880d1046)) (q (w 0x156c29285670ad2 0x41601e89e712de 0x230436286871195 0xe7c52588d0873f) (w 0x22fc0978b2d119a 0x14942b488151182 0x3b721cfc0890ab6 0x321e6c55b0642))) (q (q (w 0x4fc7bc82810486 0x1c407d80bf018a 0x4bc0d58c5b030a 0x2d741dc83cd07d3) (w 0x160c2c085530ab6 0xe7c4b780890afe 0xfa440d43f193ce 0x156c1cf83f1120e)) (q (w 0x15fc2c185810aa6 0xe7e4f3896f0112 0x15ac15285d71429 0x15ac1cf883d16ba) (w 0x9fc13b8dd6873f 0xfc61218afa87d3 0x34a21fac5331315 0x32cc44b44e78ad6)))) (q (q (q (w 0x6ac0928fa51822 0x234467e85408a0f 0x3b72299c8c10d0a 0x206c342882b19fa) (w 0x204a283c5330a0e 0x4ac0978e35069a 0x9ec17285ff0a0e 0x1bc6e880a91572)) (q (w 0x1b5c02680ad083e 0x14942b385690ad6 0x160c2c085570ab6 0x3ab41a6406f80e2) (w 0x38d44098a951b26 0x90c36b812b025e 0xd3456283488153 0x141e1848f56815b))) (q (q (w 0x1400482ab0145 0x28e09f8f790f26 0x2b420983ef0e31 0x209c1898ead0f26) (w 0x62c3818a451a7e 0xe441a880a301f6 0x149436b8819102a 0x2a4121829f00e2)) (q (w 0x2a60d583968147 0x32e4141827f0a65 0x90c05183130152 0x15a403780c7053e) (w 0x16042a9855b0ace 0x2242b5857f0b06 0xecc273839f0e4e 0x3dc4189800a80df))))) (q (q (q (q (w 0x2fc06282430502 0x16042ab855b00de 0x241a037c3b30b06 0x27cc1dc893d0d0a) (w 0xb42037c06f0147 0x2b610b821b1ec2 0x2a64b787270151 0xc840ec439198b6)) (q (w 0x16b414f839100e6 0x1bc2b580890ab6 0x1b14669439185ca 0x3f2c3428a5111a2) (w 0x1f24467807308c6 0x4bc17283911182 0x224037855b0b5a 0x3cea1c8c5250ad6))) (q (q (w 0x3f2c61286c50bae 0x15a43e488bf00e6 0x16b42c085250ace 0xe7e4f9855b0ad6) (w 0x4fc07d80a90309 0x5415982ad1686 0x160c0978391073e 0x15ac2d680890afe)) (q (w 0x1bc056829f0ab6 0x3ec09f40a98b02 0x41460383e907e2 0x159c36b896f16ba) (w 0x16b4044857f0b06 0x1604056881b0ad6 0x206403787bf00e6 0xe5a082c55b0ad2)))) (q (q (q (w 0x205408283918e4e 0x156c2b585ad0152 0x31d2054c06f053e 0x202c41a83290e4e) (w 0x1b5c1fa4105906e 0x37ec1f4c309073f 0x3ab462a43f18486 0x37ec1f8813f1ef2)) (q (w 0x20f43e081050486 0x1b5c14f80ad0152 0x156c2b385690ad6 0x15fc2c185810aa6) (w 0xd2a054c06f0112 0x4a409f82f702de 0x4161f480ad8dae 0x4146fd823d0bdd))) (q (q (w 0x20d41948a96820b 0x202c41b810502df 0x159c2b486d7107a 0x2242bf85830aa6) (w 0x156c2b5806f0b5a 0x359433a41058152 0x26e412b83211406 0xa6411e8de304fa)) (q (w 0x3e406c81230536 0x283c2a982fd0ab6 0x5414c8e6d0dae 0x17ba07cc55b05fa) (w 0x141c07c81290616 0x156c2bf85830aa6 0x2d443140f98152 0x316c0c280fb027e)))))) (q (q (q (q (q (w 0x15a44b783cd025e 0x94c14d823d0b5a 0x160c2bf80150532 0x41407c856b0ab6) (w 0x2d6044806f0152 0x2a8c0568dcd05d5 0xe4c65c40ad8dae 0x1c9c056835105f6)) (q (w 0x8f4129825f016a 0x3e400a829b0532 0x160c2a985670152 0x15ac03785ad0afe) (w 0x295c00540a98ab6 0x2b61898321063a 0xa7c2998a691a51 0x2b414b828304fe))) (q (q (w 0x7404e80570616 0x27c4b98f7901f6 0x1bc2d680a900e2 0x160c2a9855b0ad2) (w 0x20da037c56b0afe 0x1412054c80b02de 0x25bc4f38c8b099e 0x38d401e85250ace)) (q (w 0x3b72056c55b0ad6 0x156c05687271062 0xac4df88b4815b 0x2d6403987071822) (w 0x4bc71a88128057 0x2d741dc89f2816b 0x2b42a040f9807a 0x156c01e85ad0152)))) (q (q (q (w 0x2b636b856b0ad2 0x2294450802b0f8d 0x16b405480b5015a 0x3e41d983eb006e) (w 0x159c2b486d70642 0x16042a9855b0a4a 0x1bc044856b0afe 0x83c57d402b807a)) (q (w 0x227c57d40898422 0xecc01c80330112 0x156c037802b0146 0xc4c36b856b0ace) (w 0xdb46f0898a8113 0x27bc00a40a98432 0x1b5c57d83710066 0xecc2ad80390ace))) (q (q (w 0x1bc2b5802b0146 0x159c04480090152 0xecc2b5802b0ab6 0xb403780a30072) (w 0x389c05a88a88057 0xe65ae803c8067 0x17d41668aef0801 0x219c1b8804914e6)) (q (w 0x15a436b803916ba 0x1be2b3857f0b02 0x1be037831f0091 0x1162044c9e30029) (w 0x108c14540a38ad6 0x1b145d0825b0dfa 0xdc42b385690c22 0xdc417083d28153))))) (q (q (q (q (w 0x174c52640ad80de 0x15fc056859b065e 0x1b5c65080a913e6 0xee42b3802b005a) (w 0x185c6dd40a980de 0xee436b8ca10b02 0x254a056c56700de 0x2b647628a13162a)) (q (w 0x27ca05ac03d0d02 0x2afc2cd80f98ba6 0x2b417280b5149a 0x341c2bf85530a4a) (w 0x1bc1dc802b005a 0x159c2ad80a30152 0x26d420f40ad8ad6 0x2a40168a7d15aa))) (q (q (w 0xee465086110ab6 0x1bc2b486d70ace 0x33f44cf40a9815a 0x184453a85990152) (w 0x160c2c08569015a 0xee436b8ca10afe 0xb92054c56700de 0x14942ed8567016a)) (q (w 0xb468385570aa6 0x2a403783b90056 0xae2b5855b0146 0x2bc2051c6631611) (w 0x38f411384a501be 0x1b5c056c63f0b36 0x28c2b385530056 0x2d62bf806f0152)))) (q (q (q (w 0x9ac1cf8221061d 0xac05a86c905c2 0x84c2ad85670ad6 0x15fc03780a90146) (w 0xac362806e8057 0x15fc03780a3133e 0xc54024402b8152 0x37c13a406f8056)) (q (w 0x18fc2cd8651094a 0x159c01582d90cd6 0x1712054c6d70aa6 0x2a4362899f093a) (w 0xae037802b0ace 0x1a0441681251171 0xe4c1a88a611d2e 0x2c444b787270056))) (q (q (w 0x341c2b38033007a 0x1be01e86850ad6 0x3b9a054c6850079 0x3a5c4d280b585f6) (w 0x41634088d31dca 0x27ec03780a911a2 0x1be01e86d70056 0x3a5c4d2831f0169)) (q (w 0x27ec34088070247 0x1bc5ae803d0dae 0x267a037c03d0056 0x269413c8287146e) (w 0xe401582fb0706 0x2b5413c873c827f 0x5be03783130706 0x5bc2cd8abf133d))))))) (q (q (q (q (q (q (w 0xe42b3813f0d26 0x5be68b87dc827f 0x20c408242218b5a 0x1c9c76e82cd9426) (w 0x186c11088fb12de 0x15ac01e89fb0ace 0x19a474b86d300de 0x1b5c015813f0da2)) (q (w 0x27ec16642eb8072 0x3b7401e86d70056 0x3a5c47d896f0e4e 0xe4015813f0ace) (w 0x10b442f80c6859b 0x16b41108483006a 0xbac65082cd034a 0x1bc2b589fb0ace))) (q (q (w 0x1b44334866b0da6 0xe436b802b027e 0x7b415880c28443 0x3a5c213842d03b2) (w 0x1c4172801500e6 0xac09f86d30442 0xb3603780390dae 0x27ec166816f03b1)) (q (w 0x88417280731d2e 0xac09f86d10cd2 0x1be03780390dae 0x32842d082831fb1) (w 0x88403782cd8dae 0x4fc36986d10cd6 0x1b5c01589fb0ace 0x185456d406f8072)))) (q (q (q (w 0x84c1c186d30da2 0x1b5c01589fb042a 0x1f7209fc06f0072 0x19ac69d4221891a) (w 0xac4fd86171942 0x1bc01c85670dae 0x2b54741413f827e 0x4fc3698ab51746)) (q (w 0xac4fd803900de 0x48c50a406f8dae 0x27ec037813f9a6a 0x1be2b5802b0dae) (w 0xac36b89fb027d 0x1a1c01e413f8ad6 0xbde5748a0085d7 0x5ea037c02d00dd))) (q (q (w 0x3b0c1bf86d1060a 0x1c40f38a211a3e 0x301c0c480150fa2 0x4e401688c30362) (w 0x15a436b812b0cfe 0x1bc2b5802b0ace 0xdfc17f86d08653 0xd2c0168cb88697)) (q (w 0xece51080148697 0x31421e6c0710f92 0xb41e6834b059a 0xca47e2818b179e) (w 0xf44fd85670202 0x1bc36b803914be 0x2272166c13f0056 0x165429a432981d2))))) (q (q (q (q (w 0x9b41f985e7113a 0xcf4174807b12a6 0x267c1948ca1044e 0x3a5c3018ebb15b2) (w 0x297c4fd86d30da2 0x3cdc01e86810dae 0x1c0c4b787810e4e 0x15ac2b482cd0362)) (q (w 0x1bc0168105027e 0x1b5c4fd803d0072 0x3b9a09fc5670056 0x4fc403831f134a) (w 0x297c01e89fb0d02 0x1bc01c802b0dae 0x27ec0918b5c827f 0x284c01e86d70056))) (q (q (w 0xd40064123827e 0x36c144806d0252 0x57c0bd81810012 0x19dc55883b501e6) (w 0x35ac034816e827f 0x1b5c01589fb0302 0x1a6037812303c6 0x18a20b7c31d0245)) (q (w 0xa0c144817d01aa 0x4fc0b78ca10b42 0x1bc09181e30da6 0x1b442b5856713f6) (w 0x25da09fc6d70056 0x5bc650417b836a 0x1b5c01589fb0ace 0x2d74037813f0702)))) (q (q (q (w 0x19cc034413f807a 0x8641bf80f10da2 0x1bc091802b0dae 0xf474b8b5c80d3) (w 0x5be0158069027e 0xe0401c80a31dcd 0x1a409f84f502de 0xac4fd806f0246)) (q (w 0x39141a440698dae 0x27ec60a839d14a6 0xc7c037c3310dae 0x159c0158069188e) (w 0x4fe02481238ad6 0x5be68382210b59 0x2302110cb4f133d 0x3ec5794105820a))) (q (q (w 0x2b64170812f1322 0x5bc0828a151dba 0x4fc09186d713f6 0xdb4037837306a2) (w 0x1a41b485670056 0x185417b416f8ad6 0x1b5c4fd816f076a 0xac034836d00de)) (q (w 0x1c9a0b7c56b0ace 0xe4c19e812f037e 0x3b744cf8ad90356 0xccc1e441bf942a) (w 0x89c12485be859b 0x4fc09181be85d3 0xdb4037837306a2 0x1b342b580690ace)))))) (q (q (q (q (q (w 0x27ec082802b0dae 0xda4015813f0dae 0x1b1c05642f780d2 0x1b5c1da82f70c1e) (w 0xac1b6806f027e 0x2b62b580690ace 0xbde42581ab1051 0xdb403780890c41)) (q (w 0x15ac03485670056 0x1b32044c0ad02de 0x1bc36b8089037e 0x1a41b9802b06da) (w 0x159c091813f06a2 0x27ec1b481050ad6 0x4fc03486d70056 0xb841cf89908113))) (q (q (w 0x375c6488068815b 0x41609f808900d2 0x18c2091c4630c59 0x9ac05687150486) (w 0x1bc08282e11322 0x4fc04486d10cd6 0x1b5c01585670ad6 0x14c4034406f80d2)) (q (w 0x5403786d70056 0x1f92034cc530057 0x22fa037c84f09c6 0x9ec6eb40898836) (w 0xbfc69d40ad850a 0x267a09fc6d7020b 0x234c1ab812d1532 0x3ec41688b9005a)))) (q (q (q (w 0x20b445c812d030a 0xc843de416f802a 0x7643e48c27037a 0x14dc0988d3f0eba) (w 0x6fe01687c906c2 0xa1668e84271651 0x3a5c05180b30169 0x2d606d8a028147)) (q (w 0x24c557432985c6 0xa5c3cd829b04da 0x2aec6d8433d9992 0x3b4c16c8cc71406) (w 0x124664833d0566 0x267c194899f045a 0x1a9c700433d8092 0xcf400a434b8b32))) (q (q (w 0xda611a8da8867b 0x36a219ec99f067a 0x1e7c1188cd50492 0xd2c3538599154e) (w 0x521b6c99f0092 0x2b8c33687b51a46 0x8845ff83bb093e 0xccc19e892106da)) (q (w 0x1e7c1188c0d0b82 0x16643538aa70696 0x88652b8049133e 0xcf634f855d1d45) (w 0xc6a1a5cbff0869 0x1fba18dc397135e 0xdb63f187f9038a 0x12c21bfc1bd103d))))) (q (q (q (q (w 0x41c53c439d87aa 0x2d145a98e471956 0xf361498014873f 0x28a127c24f15b9) (w 0x2f8c3c140a3934a 0x212a1e9c6a10c12 0xfa646787db036a 0x23243e4810b121d)) (q (w 0x1ef43ea810a87d7 0xfae1f581b1036a 0xf9e5ca83e70775 0x2a1419080b90051) (w 0x10bc51281130e46 0x2e61e38231005a 0xf1c11885630051 0x18c414f876a8053))) (q (q (w 0x15a4462801509be 0xeac2e688cf0b86 0x1a0446983210fde 0xfc601686871196) (w 0x114c1f6844b081d 0x6bc014801d07e2 0x334419087ef0082 0x17542e983c70462)) (q (w 0x234c34388cb0756 0xa601687c90d02 0x33440428b391f05 0x20521f8c3c70462) (w 0x137c4d98aa102e2 0x15b446288c3002a 0x1fbc08083f10ad2 0x20dc0148085199a)))) (q (q (q (w 0x33442e985d50172 0x232c11883c70756 0x1a04518868711a6 0xa6016885d1182) (w 0xb40d2872310e5 0x5c609c85088173 0x2521f8ce510029 0xc4c75640958226)) (q (w 0x5404b889a87eb 0xbec1da8be08803 0x129425b84bb0142 0x32fc51d85710586) (w 0x2ce417086ab1c7a 0x1d041298097005a 0x8ac04b88b70456 0x21247e288008143))) (q (q (w 0x2a0c539441b9216 0xf8c1e144239672 0x26a21e1c003075e 0x10b601681a50e46) (w 0x37847c885c70029 0x15a41db831f061e 0x38121bdc37b0846 0xdec00e8023062a)) (q (w 0x8e2118569076e 0x1d0414d825305a1 0x5401680970456 0x87a011c31f0046) (w 0xeac17785ab0142 0x140118015133e 0x213a011c4010d6e 0x1782050c8070362))))))))) (q (q (q (q (q (q (q (q (w 0xeac4cf437b8786 0x1d45108c0906f6 0x21435b80150456 0x1a1c49b40758046) (w 0x384c18a82ef0dc2 0x54115829b13aa 0x8c0428075063e 0x338c1db80068047)) (q (w 0x25c11580030046 0x25c115829b0486 0x2ec05b817680eb 0x5418a8074816f) (w 0xc01183f080eb 0xdee1e3823119a2 0x1d0412b83151685 0x16ac2ea8231012e))) (q (q (w 0xbbc1bd821f0756 0xc5c01e437b802a 0x2146428f5a862f 0xe221d5c5690b22) (w 0xcec51d80031aae 0x1a6434b858b0756 0xb42d7866502c2 0xe26190856906f6)) (q (w 0xdec19d8c3708a1 0x158c0b080030ad2 0x103c3538a3a8677 0xed427682cf0b4a) (w 0xdec001833b0762 0x6c40b4433b8712 0x21141dc89191102 0x85c10d88af0ffa)))) (q (q (q (w 0xa4190833b043a 0xa601e8003000a 0x2db20b4c005190d 0x28ec0b48aa10bee) (w 0xc04b822b0e82 0x3bac588433b8ad2 0x521bdc80910a2 0x252014c0290676)) (q (w 0xc01487231e7a 0x1aa451d4029800a 0x8c014803d16ba 0x25600e8a9e8053) (w 0x3f2014c02900e9 0x11cc0798129097a 0x634033827f017e 0x1d418e800680eb))) (q (q (w 0x1c8c75388830626 0x69421680850062 0x3d1a018c10f005a 0x21600a80758006) (w 0x2d92018c0310171 0x37c24840b98ada 0xb845898e6901c6 0x147c1bb8014817f)) (q (w 0xcee5ea801481fb 0x197a1c4c9e50029 0xa5a1d5c0df01b6 0xede1158253055a) (w 0x232442281ab1045 0xee604580148357 0x341c75382ed0b59 0xac15141ab8356))))) (q (q (q (q (w 0xbb604680148547 0xda21e1c21515a5 0x306c2fd43c78462 0x163c237858c87e3) (w 0x212c63588368803 0x108e4ed8a16881f 0x3202216c7511fb5 0x1f8221acde31bba)) (q (w 0x285c1cb895b054e 0x1f440df87be88df 0x127676d892a837f 0x8401283451855) (w 0xd161168a6b199e 0x296a258c2f31d59 0x24c55044cf84be 0x90c25844e78412))) (q (q (w 0x15ac6cb44b1861e 0x15ac0cf450583aa 0x137c616450783aa 0x14c60ed8b528a3f) (w 0x12c2299c2d91cd1 0xa440e144b1851a 0x1d1464741c380e2 0x154e52d899e8a6b)) (q (w 0x163a2abc3731bad 0x3024638425184a2 0x1abc59745598536 0x17446ea455d84c2) (w 0x18020bac17513a6 0x158e36b8299088e 0x160e2fa85cd0b71 0x280a0bac2b302e9)))) (q (q (q (w 0x17c6ab45a585e6 0x33122e2c3cb0dba 0x8b462545c78b9a 0x176e1168d668baf) (w 0x38422fbc07317f5 0x156c54e45fb84fe 0x8b462083c88c03 0x32e2307cb8314b2)) (q (w 0xb44e982ad19ae 0xd2230ac22d052e 0x17ee11682970bf6 0x16fc21985c31325) (w 0xfbc3e4802108c6 0x9fc20982ab13de 0x1c446482431bc2 0x22fc14b829f0e16))) (q (q (w 0x233c11682df11ca 0xb413086af0c2a 0x380c553885c8867 0x280c4af85fb01b6) (w 0xb413086af0866 0x1856189807a8867 0x280c01684131972 0x16466d822d052e)) (q (w 0x1854501461b94b6 0x70a30ac02d1986 0x233c2318c8f0b86 0x1d2430a8cb9055a) (w 0x4e40c5870714ee 0x1f2430d86ad1186 0x20dc048807d117e 0x10cc4508cc310ba)))))) (q (q (q (q (q (w 0xa7c0388cdb01f6 0x280c52d822d052e 0x1a9c5ae418b805a 0x230c24d8da68387) (w 0x28dc0d783ab09d2 0xa0c1f787c9013a 0x2403884130556 0xc542a043ab906e)) (q (w 0x1fbc0e183ab1972 0x62c08881091182 0x8b452d829719b6 0x280c01684331142) (w 0x37c5238a308317 0x280c0c5826310ba 0x1a9c518418b805a 0x28c20c5c02d0316))) (q (q (w 0x280c0c5802519a2 0x28c20c5c22d005a 0x9246cf41c3805a 0x8b401682971a22) (w 0x32e41418a368757 0xb641d582451d5a 0xb44648cd50b32 0x22140e1818b045a)) (q (w 0x6bc603418b805a 0x10ce2a088c08757 0x9b410781091395 0x14d40f2449b805a) (w 0x231474388d48a6b 0x18bc315846d0c0a 0x317c461446d805a 0x23546d080c90b2a)))) (q (q (q (w 0x9342d0827919fa 0xb465c868111a6 0x230c3548de68c2b 0x235452c80c9088a) (w 0x9fc23683f70b86 0x32e430a8297053e 0x1a04469831f062a 0xca4466822d0c4e)) (q (w 0x1e0406f818b1182 0x6243838a770e06 0x3ec08487ef035e 0x24442e82e31406) (w 0x26441b81c3012e 0x2962236c02d110a 0xc7c21a85f5087e 0x233c2a083150b9a))) (q (q (w 0x221446488c108da 0xb46ce446d805a 0x186e34088c08c2b 0x30ba313c02d0865) (w 0x17d415681d31632 0x189c18a831f086a 0x70c442822d1192 0x18a601687c908da)) (q (w 0x18b66d08a8b17a5 0x9e431686cf11a9 0xde432486470b86 0x280c2ca8a591b06) (w 0x18c4688802107ca 0xa5c6b3824d10ba 0x2334442822d1192 0xb446781c30316))))) (q (q (q (q (w 0x386c5d489a88c5b 0x33d446186a91182 0x1e5c3c68479147e 0x20dc2e18c8f0a6a) (w 0x14d63e488cf08c6 0x2b2446a83f70865 0xef40f28a3f0f1a 0xb4413f853514b2)) (q (w 0x62c466829f0486 0x221411681c30c2a 0x22fc31488cf08c6 0x14d601687c908da) (w 0x217410c83e504d9 0x14d414b8d670c5a 0x70c30a89730316 0x233c2318885045a))) (q (q (w 0x1f2423688bf0c52 0x9dc570446d805a 0x8b4236829b14b6 0x186a29ac02d110a) (w 0xc54219461b805a 0x14d415984339972 0x11b414d8a5b04ee 0x11b60168885045a)) (q (w 0x14d601683151971 0x234c29a89ff1df9 0xa6c52d82770c36 0x2214116846d00e2) (w 0xac4219446d805a 0x11b401688850556 0xcbc3558a948867 0x341a29ac02d0936)))) (q (q (q (w 0x11e40c481a502ee 0x235430285e90f0e 0x9ec68e8cfd119e 0xc5470985a104f2) (w 0x1c412688cd0a6a 0x62c1948615106e 0x280c069810901f6 0x21741718ccf0b2a)) (q (w 0x22c14b8d670386 0x10cc5c1822d0536 0x3b94016888508da 0x341a069c02d1182) (w 0x6bc3e481a5031a 0x13a2219c8370fde 0x3e4526444b8896 0x133c00a40f98146))) (q (q (w 0x29dc346862a88db 0xe54585872d0d72 0x123c5d28b60899f 0x123c6ea8b50891f) (w 0x9b41b580dc891f 0x38640a0819b091e 0x1b5c5c182250fd2 0x63424285710ade)) (q (w 0x3024245823f1512 0x7c472382b9010e 0x1fd41c781a506da 0x37674287f91d82) (w 0x18f406280190495 0x69415c8c0901ba 0x1fe47608e85010e 0x504088819a81bb))))))) (q (q (q (q (q (q (w 0x30c00c80610fd2 0x6941b6829b018a 0x3b047428087071e 0x296c0f840198ff2) (w 0x3a1414680870fea 0x31600c87f91d82 0x643fe81970961 0x3a1404380c5053a)) (q (w 0x66a0c6c7f91d82 0x694001818d1c2e 0x1fe47608e85010e 0x92e66884e8831b) (w 0x9b60a181410409 0x3fc242c681100d 0x385c08882fb00a2 0xa740c6826d0336))) (q (q (w 0xaac1588e19018a 0x6941c7836d0032 0x3b0474280870fea 0x33fc2b040198ff2) (w 0x5f407a8305084a 0x1b5c2cb82fb016e 0x7c205bc0610ade 0xfc70c80b7045a)) (q (w 0xdb43f480611442 0x6406e87f5071e 0x3a1404381a50f86 0x4443fc8ec1032e) (w 0x1fa200cc7f91d82 0x640cd81430282 0x21c1c7836d034a 0x663fc8ec11d0a)))) (q (q (q (w 0x1ff414e84b10535 0x3b04742822b010e 0x6408980190ff2 0x140a00cc7f91d82) (w 0xfe3a38a45098e 0x3efa00cc0190fd5 0x694760861f1b2e 0x1fe41c7836d0032)) (q (w 0xb43f740199d0a 0xc9470c40b78032 0x23f2062c32b177a 0x3a7a06ec7df00e6) (w 0x13a207fc55515d2 0x2ce427441438d56 0xc162d78dda831b 0x13a2192c65509d1))) (q (q (w 0xfdc274436d8f5e 0xfde01587ae871f 0x13a2212c5990bb9 0x280c4a6448f938a) (w 0x12c607080db12da 0x267a2d7caf50091 0x2442a942cb8596 0x16bc25882cb0f3e)) (q (w 0x12c66fc899e8597 0xca619483e50f3d 0x12c44cf8a5b0092 0x16be13084b18b5e) (w 0x257230ac0931e9d 0xb7c08884911406 0x234049879f0c2a 0x186e2b78a8e8c2b))))) (q (q (q (q (w 0x201c16f88f71681 0xb7e4a080fb0202 0x25bc5e287271e6d 0x261c16f818916ba) (w 0x234c0ac85671222 0x1c430a884f005a 0x2a3c251804885bf 0x16bc004815905be)) (q (w 0x1f43cf42df8d62 0xf9410246298106 0x18ae02484b104be 0x25cc31542df85be) (w 0x13a2315c615014a 0xdac6f6462d9302 0xad46de874305b6 0x213c14782ab0562))) (q (q (w 0x4a2147c6290c2a 0x5f215ac0eb0212 0xdc05584fb16ce 0xb0459582b5006a) (w 0x1d0c050814901d6 0x1854427894111a6 0xb414781a50c52 0x30844ca882c806b)) (q (w 0x1c401a8933130e 0x185442785af12a6 0x1f7c16f892311fa 0x134448840358c56) (w 0x11e43a58189086e 0x16546e487870f0a 0x267c1268293199e 0x1f7c04180350962)))) (q (q (q (w 0xb7c49183f30c56 0x16bc4a9807111fa 0x14d201ac615109e 0x175c19482e90212) (w 0xb2c02485af133e 0xd404880970f3e 0xdc2248b38806f 0x10d201ac0350092)) (q (w 0x1d0a01bc5f51f46 0xc8450a80450d02 0x21e445f40ab9a0e 0xa4e31c8014851f) (w 0xad634380d31195 0xbc47542cb9182 0xb6e47f88ed1032 0x166c00a8faf0f9d))) (q (q (w 0x2fc0388073121a 0xf44858fa513d6 0x4bc01783610a6e 0xa6c18a8eac85bf) (w 0x5418f822d14b6 0x9c462d432980e2 0x244c343894f0652 0xb7c4a289fd12f2)) (q (w 0xac2b386d7025e 0x23ec50f8188825f 0x2c8c393896f030e 0x3b5456c89250652) (w 0xb6c165812f1232 0x2ac2b485670056 0x369c2668b06825f 0x6c1f98f1f0652)))))) (q (q (q (q (q (w 0x206c40e882f104e 0x4bc4118f0b1dba 0x159c2b480ab05b6 0xbc428412f8056) (w 0x9c6405883d107e 0xac2b380ab025e 0x159c0558270825f 0x2a541c642718056)) (q (w 0xcc16dc6d705c2 0x9c401585670256 0x2adc03884aa8067 0x9846eb8e1106a2) (w 0xcc097802b0156 0x1b5c2b380bf05c2 0xc8440782328067 0xc5c16d8d410066))) (q (q (w 0xac2b380ab133e 0x328416c87ac8067 0x7ac7498e491ae6 0x2fc00a822d1382) (w 0x1b5c2b385691b1e 0xce09780330b32 0x1b5c34785d11941 0x30ca119c599048e)) (q (w 0x27ec051897f0baa 0x9c636b86630736 0x219436782830b0d 0x1fba141c6d71bba) (w 0x72c16542db8032 0x6cc6b642df85b6 0x3b1c0db8721018a 0x15d416f40c58aea)))) (q (q (q (w 0x15ca0d9c321005a 0x1d1a0dbc0150116 0xb7e67a860517a2 0xe3615882ab1685) (w 0x12ae2c280b315d1 0x1c421d85f9077d 0xefe22a85670dae 0x1cf2258cd891141)) (q (w 0x14d62c2827f100a 0x252c6f587c30029 0x159c29a80d502fa 0xb3c19085890b02) (w 0x19c2c2848d0912 0x161e2b5802d0066 0xdbc71e84bb0301 0xb401980670b0e))) (q (q (w 0x1b5c3328b091942 0x16242c085670ad6 0x2cc68b85850166 0x271c6ac45878b0a) (w 0x2c2465085870ad2 0x161405986d70ace 0x18fc57484248b5f 0x1a7458483e30b5e)) (q (w 0x161405985670dae 0x15ac15e8032884b 0x1940be45af8b12 0x17fa02ecd8b00ba) (w 0x1745ee827b0512 0x159c2b486d70b5e 0x362a02ec5890b02 0x9fc53e8287136a))))) (q (q (q (q (w 0x15a42b386d700ba 0xdbc1b2803280bb 0xc8402e40658ad6 0x2407b405d8cca) (w 0x2f742148e3100da 0x15a44b98d5480db 0x29fa13dc23d0ad6 0xd0473485ff1fb6)) (q (w 0x1b5c6c58c57067e 0x160401585670ad2 0x33bc75a42878b12 0xac36b8265029a) (w 0x9ec07b8286829b 0xc840368385029a 0xcac019802b0b02 0x3284121856b0b12))) (q (q (w 0x161c02e86d70ace 0x2cc21286650d2e 0x109c51542658b0a 0xe140a68d8b04ca) (w 0xcac121803300da 0x199434b805d1942 0x159c2b486d7084a 0x16242c0856b0056)) (q (w 0x161c19085850166 0x1b5c18f8ca080bb 0x5362b385850166 0x166c2168d5917b9) (w 0x1b5c01980bf015a 0x16042b385690ad6 0x1742c383210b12 0x19415e814d00ca)))) (q (q (q (w 0x38fa056c589029a 0xc5c219814d8d0e 0xb8c25d845d1296 0x166c3768ae30c9a) (w 0x19943a880410d3a 0x15a436b83b11ab2 0x161c2c485850b02 0xf4015856700ba)) (q (w 0xb42b58033015a 0x1f32020c3210426 0x254446682658202 0x9ee42488010fb2) (w 0xa1e1d58073149d 0x1f241ac832905bd 0x1f1c3f087db0fae 0x5ea144c2e50056))) (q (q (w 0x1fbc0bdc3590272 0xaf63f688091006 0xa2415e8101050d 0xa26172803d0056) (w 0x1f0441a81c7081d 0xaf63f2883710a2 0x124c214853517b9 0x15a434e83e30bba)) (q (w 0xc842c485850b02 0x247a16fc4ab0426 0x249478e87d11ec6 0x1a1c144433f9186) (w 0xaf416f8657067e 0x10425582e504f6 0x11542b5802d0066 0x161c19085850166)))))))) (q (q (q (q (q (q (w 0xf4015856700ba 0x19940364041815a 0xcac5848033070a 0x161c05680411942) (w 0xac2b3856b0dae 0x161405985890b02 0x15a479140418642 0x1b6020803880bb)) (q (w 0x52056c56b03b9 0x90c5758d591a16 0x15a41098249047a 0x1b401580410b0a) (w 0xa5c498809c83bb 0x1b5c1db82ad175e 0xa2612985690ad6 0x8b452d821f1c91))) (q (q (w 0x124c33c841d0c26 0x15a412982891ab2 0x540158c490b0a 0x2cc03681dd015a) (w 0x1b602083210b0a 0x7766c5843b0ecd 0xb943a5873d077d 0x9e413f848d0426)) (q (w 0x28c402283928513 0xaf61a8872f16ba 0x87c15e82891b8d 0x5472987c28513) (w 0x94c01c42bd8b12 0xaf4057828b002a 0xa2424684830c3a 0x104015806d005a)))) (q (q (q (w 0xe6036816b0642 0x167400a825713e9 0xe40b581dd0bf2 0x159c2b486d70426) (w 0x1b402083210b12 0xe418f80ac8073 0xc5419085850166 0xa0413f8bdc8073)) (q (w 0x1ac03384928083 0x1b62fb87da80d7 0x1ef2056c0c91185 0x1f92057c7c10362) (w 0x2be05781c7036a 0x2852059cc6b12a5 0x2d62064c56b0072 0x4e456c416b8cde))) (q (q (w 0xb401e80ad02d6 0x2b40da8540815b 0xc3a056c02d007a 0x4a618e812912ca) (w 0x3244fe80ad03b1 0x159c015856b0072 0x284c2b480391d76 0xe474840ad8072)) (q (w 0x3ef45d98af482d7 0x4a408781090412 0x16042438ae901e6 0xb401985890b0a) (w 0x2fc2d482e10ad6 0x4a636b80ad0ace 0x4246098d0f1c79 0x7760158491178a))))) (q (q (q (q (w 0x7740a48d0f1d39 0x15ac01981291ab2 0x2b401c802b0ad2 0x4a601c8049005a) (w 0xfcc1438a1f15f9 0x6c2cc87f51216 0x267c02489fd017e 0x1b5c0ec802d0662)) (q (w 0x5ac31380af015a 0x159c01584550072 0x159c56c81290ad6 0xe42b58a150072) (w 0x4a605f803c815b 0x267c2dc82350bc1 0x122424680390ad2 0x1664024416b815a))) (q (q (w 0xe40b581dd933e 0xba46a48fb08503 0x1234244803d059a 0x87c2b48039015a) (w 0xa1e0b582810b36 0x1c54032836b1bb9 0xba46a485bf0462 0x15ac01682cd0066)) (q (w 0x122424680390ad2 0x5ac2cd821f015a 0xa26340895280cb 0x1d6c28484cd19e5) (w 0x284c3c281390e96 0x1941448fad07e6 0x123417280c90b2a 0xa0422a8039015a)))) (q (q (q (w 0xe456c828702d6 0x2b42468edf0ace 0xac01c89fd0072 0x1961ac83388073) (w 0xcda056c2ad1b9d 0x28dc27440c986b2 0x1a9c2cc8b8082d7 0xa1e35484e88503)) (q (w 0x13a2144c2d909d1 0x199c27442bd85ba 0xb6633584e8859b 0x13a216ec64f09d1) (w 0x194427442df8c9a 0xcae32984e885d3 0x13a219bc6a709d1 0x26ac27443398b32))) (q (q (w 0x87e320821e867f 0x13a21a0c64b09d1 0x191427443658c92 0xede34f84e88757) (w 0x13a21dfc66309d1 0x128427443e3893e 0x107632084a6881f 0x13a2212c6410951)) (q (w 0xb8427444298946 0x10b633284e885c3 0x28ba171c2e309d1 0x19042ce44338c82) (w 0x117658984e88877 0x13a2241cb0509d1 0x2e4c274448795e2 0x127e34984e88913)))))) (q (q (q (q (w 0x13a2250cb9b09d1 0x1d4427444a39772 0x12a64c184e8894f 0x13a2255cbab09d1) (w 0x2b8c274453594ba 0x15262a484e88b03 0x13a22c2c77909d1 0x2dfc27445878c7e)) (q (w 0x16665a584e88b13 0x13a22cecb9509d1 0x1904173437d86fa 0x16be3be84e885cf) (w 0x19d22eecc3f09d1 0x330427445f78c82 0x184e6ec84e88bff 0x13a230acc6109d1))) (q (q (w 0x36b4274461d9642 0x18ae58184e88c53 0x13a2317cdd709d1 0x38f4274463999fa) (w 0x29e05384e88c7f 0x13a2322c6c309d1 0x8e427446479d2e 0x19265c084e88473)) (q (w 0x13a2325ce6909d1 0x2b3c274464d977e 0x19466a684e88c9f 0x13a2329cb5f09d1) (w 0x190402446559b02 0x197e3208a728093 0x13a2331ce0b09d1 0x3adc27446659d96)))) (q (q (q (w 0x19a662f84e88ccf 0x1c3a335caaf09d1 0x3804274466d8c82 0x17662ec84e88ce7) (w 0x13a233ac71509d1 0x2bd427446779c76 0x19fe65084e88cf3 0x13a2346cabf09d1)) (q (w 0x17ac274468f9fba 0x1a4e52684e88bd7 0x181a2dac5b509d1 0x91c27446078c82) (w 0x16f62de84e8848f 0x13a234fccd509d1 0x2f14274436386c6 0x13fe27f84e88d4f))) (q (q (w 0x13a21cdc39b09d1 0x3bec27441d383a6 0x124624884e88d53 0x13a2257c4af09d1) (w 0xccc27443e587ca 0x1aae3b884e88667 0x13a2152c2a509d1 0x2be427446b7934a)) (w 0x1b0e3e984e88d7f 0x13a2362cee709d1 0x6c795ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14955417426364607916704153666395979791),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,174),(12,1008889883777048600),(13,58034269075629479643529248),(17,13893066887),(20,16711803015),(21,16980386015),(22,193),(23,58034269075629479643316253),(24,123159194951713),(25,8966131052347433140380),(26,1116995523670302840),(27,616567590700032066022876512424),(28,15101321425),(29,1121523315909451977),(30,1523798),(31,12359732910584870133834),(32,544757696995631995089851752600),(33,12322825909438941618190),(34,704545),(35,69519064361968456803246112),(36,2031731),(37,8412701688745696755869),(46,69823878811474970180681896),(50,11585118263981107396634),(52,16980467937),(53,72543260843752047087165581),(54,39879760850049265129612780078056603679),(55,9150296712869919252510),(58,1053956124741853319),(60,75264044999740250368745617),(61,86871620378763),(66,128656753508487),(68,7600923336368410181665),(74,999913480378310791),(77,76473745596118427655340192),(79,927837191354318991),(80,9150296712871999447073),(81,1139547611231650008),(83,1121511768487010418),(84,1523827),(85,105563720744993),(86,1085496714558021798),(87,711652313672458273),(88,9261292469422830854289),(89,41210814262700928316155214492149743633),(90,1040429382202777747),(91,123155503128600),(92,1058466322915647623),(95,1126033512673788091),(96,932332544577454225),(98,9187347830307059146785),(100,2535585955985303166299219354181646),(101,86448526675461624815624211),(102,8412728729588269785233),(103,9298276025712023183453),(104,72543814246047864993816657),(105,1892416),(106,8117414157133615882380),(110,9150512881256066441231),(115,15436873824),(116,130307631472813),(118,37782879903088132489469969),(119,8855148809893817745441),(124,76473745663675721003573464),(126,75566055071195378897993867),(127,616566985757479887895876862109),(129,8296213655892576140887563882840074),(130,139104999932085),(133,8892357587953001930905),(140,5760432135305116150217077826986007),(144,126458870366295),(145,13577312604387052888081),(146,1441187618846138397),(147,851283145185796182),(148,1126033512673787990),(151,73450877631247743024611484),(153,117570471193471488694116358),(155,309511306356264146463854116889),(159,139103187992757),(161,16845856882),(166,8486213926216240996385),(175,4462669911486872350414054800654482),(176,1026944424327389391),(180,1089973376150323335),(181,1062978720179241074),(182,1085494517749383337),(183,86447346525261846580297759),(184,12765556771658043711519),(185,14966857915),(186,8892389116447854813353),(189,309519165333412423522754748433),(197,15772475456),(198,14899699826),(200,75263934305761714184126609),(202,131953946124400),(211,75567051289957547115929773),(213,932350686586437665),(217,16710901793),(219,8265145767596154560655),(223,539789010548616072404778049552),(224,1008911880117420065),(225,1982528),(228,1008911879848984609),(233,9187564043226246914162),(236,16644177936),(238,16644923619),(240,41210997076767721574372266943186329768),(242,12322933991431280402446),(245,8523413688831779922093),(247,9297870661063897899023),(248,126454038454296),(250,1035949969079476321),(251,12987052816778589241376),(254,75566276427614066379538574),(255,1040455772562473133),(256,194621209362531),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(261,76171182140358783877128334),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,15705333875),(272,136355213697144),(273,96218610016391),(276,1121518915312574603),(279,1040427732599685255),(281,4929222291819280591866369320632507),(282,15503999145),(284,1139539913844629618),(287,109962371203209),(291,1017936123883069554),(293,1058472919313989746),(295,68917073752787660265693329),(296,8892344075503913009312),(300,9335079424827686338699),(306,34155364493402206418182161),(307,837765199746654346),(308,70730646949642642327437483),(309,8966171565502290575532),(310,770202957992124550),(311,75566534713553545852207242),(312,626472924476831505361627889844),(313,29233222134314316329596799642261265991261227237386),(314,15503605910),(317,4868357718849055656971801014755407),(320,1121529913650503861),(321,76473561124172989071786152),(322,1121528813870227632),(323,16846119026),(324,12148170866),(327,7600923335263932129311),(329,129205167063182),(336,123616834470152191827386402),(337,1139536065151049873),(338,8855450586803382140958),(343,309519165923789306921090285597),(346,12885614656),(347,932341340871843987),(349,12987016787981637378080),(350,102816485367922),(352,8301958157414907936913),(353,8412557569709665730702),(354,7140032177226189398194071995605024),(355,12765583798203610259485),(356,9187505493132019638479),(357,1572928),(358,136905640812658),(359,9187577558973267247304),(362,38884462676264130927647717288361721888),(363,1134975277898866711),(364,139104664068210),(365,1008911879848075288),(366,1126034062429274226),(367,1126034062429536370),(368,12550824050),(369,12013690994),(370,131956496654414),(371,837760800223543411),(372,1126034061355532402),(373,1523815),(374,10671480971),(375,127008761307271),(378,16107069552),(379,8855148809891133005857),(380,42041906570806653380146518273071349928),(384,127558852591751),(385,708177872841491411418101317646),(386,134702188298408),(392,1035908187906162775),(395,9298194960923160199200),(396,871585958027008451779867836448),(397,792349332072929272575654633520),(401,111225787599529899735916561),(402,1126024165750882418),(404,136904701673487),(405,1099002567986659442),(409,109413957427314),(411,16846250098),(412,129208120270962),(413,999912930287337611),(414,1139544310683238557),(415,842271545871089778),(416,124808731189362),(418,73148535500382694284845215),(421,619042866094318578474507935924),(429,1058459723630895255),(431,1441220604597805088),(433,604183656097291268139783676018),(434,138003944464498),(435,1035949973978701963),(436,1117024664487215270),(438,16980361330),(442,623997344747949569275357003930),(443,999912928475046027),(444,70730573000521916825854124),(445,5801393134317497642352485331558432),(446,8191345281052122964082),(447,8264843959344669401113),(451,1135012671898730652),(452,1126029114627186827),(453,76170813119867130424549408),(454,8412526042863006523534),(455,76473745650166568704155762),(456,226503757791264),(460,5111761502069281994993905250607162),(461,1099002568859426930),(462,136128400686889749762659555718424179056646),(463,72845971774368041208586385),(464,75566756115023624448368813),(469,138005152817266),(470,14794739153262386675778),(473,11342585998),(475,16980598898),(476,13892722831),(479,139104933027954),(481,1080969475833340048),(482,15436562490),(483,1117024664487215239),(486,11476983951),(489,76473450479738995382894798),(492,14832787611),(495,139104933027927),(497,120410819158130),(498,102813934870642),(499,8966176092744169758924),(500,8855301933380123099169),(501,596755109204125761569277878303),(502,999912930488664206),(504,76171551088751611135631530),(506,1026918033296523417),(507,16980533473),(508,827043686533867342118183862342),(512,68917073752787109704630425),(519,117112149532786),(521,1126029113016328365),(523,29319808829428677921341469),(524,842259452384034902),(525,86446829890324793183969306),(526,116562393710707),(527,995415378242396298),(528,1126029114627170474),(529,1589839392301080608),(530,119860928594035),(532,120410684416114),(534,136905641074802),(537,136352327688256),(538,75264524642111064458494120),(541,15436898419),(549,14899961970),(556,123709890478110),(557,9224435015573008933037),(558,124258908332146),(566,127006143529099),(567,96723363809126563359186976),(568,34155991763780352463994912),(569,1026937277300465809),(571,8671005664617535496397),(572,3547423),(576,71333523232276441975726225),(577,1139547610761887858),(578,136349643104280),(579,102815478497394),(580,1126036810134626418),(583,9335178538107167719538),(584,102814673191026),(586,72543814259587258091184289),(589,74962034730097053971595398),(590,8486511163792654278743),(591,9335133493865563725938),(592,623996741871657937073956601970),(593,9187564043225643262066),(595,9187564043226247241842),(596,1058473471284658290),(597,76171477279255118063452274),(598,4427745561524495343667),(599,846779544417386610),(600,5111761502069282085085691826634816),(601,102815814008966),(609,465519862336850895076083253388),(610,1103480874954039442),(615,309521583996838996413585424416),(619,123314123386405015691821122),(627,579424551788798115483334361226),(628,1982578),(629,1085495067505189009),(631,1121528812326477993),(636,9731956871),(637,68915745429563624255717533),(639,15101288562),(640,1008905284121591904),(642,123705729720467),(643,1013397337870123150),(647,626465065573366618506594238632),(653,9224371956933029609619),(655,240188176272914189469111025689),(664,8302034728504513478801),(665,9224466535823671992466),(666,1126024166489366642),(670,5756068766866727477337),(672,136352327458880),(673,12550774955),(675,843809),(676,1139540462795399282),(677,1026942225773822109),(678,1139536064883155144),(681,136351187288206),(683,1139544308938260637),(684,596754805238559823592804253838),(686,1103511113872875695),(687,9335178533706839466141),(689,71032730835097308901007530),(690,76170628670473784838586524),(704,1126024165952209010),(705,9187564043226314293421),(706,1062978720179503218),(707,9224471039423299616882),(708,1126024166220931186),(715,1058442130840871051),(716,15772401778),(717,15705358563),(718,1058472920589443186),(719,8191291231262410662027),(720,130304208887976),(721,1121523315976560841),(722,127005741146262),(723,297140974714950986839901093940),(726,864778000343892001),(727,76171182131349938308202610),(729,9187564032779745624237),(730,76473745654662473360932978),(732,1044962122311278798),(734,581901642158441228891761754226),(738,4746653366775988855512702708203654),(739,76171514199766513923522731),(740,1040455772562382982),(741,120407261962387),(747,1040434330005061779),(748,103366643507314),(749,127005405601931),(750,1121520564580032626),(751,9150670557827942449320),(752,1117024664621220008),(753,874062140669395314921765167178),(754,63145348290970494991996903881989120026),(757,1139547610090717298),(759,11812520078),(762,1121528813870252205),(763,75567014414486547052527731),(764,9224430507025579278504),(765,75566387144096308929093802),(766,1085496714558021771),(767,9298285049411066544242),(768,9335065933272472330393),(771,69823066929528256861446259),(773,343044507118220237439298888728319677956126),(775,8560329691678129905809),(777,1135043460707344498),(778,76171551124775457265172594),(780,1085492868750647441),(781,619040749883757366723183067274),(782,8671014676764458287218),(783,999887088877969543),(784,1080994218401956012),(785,76171514199766513923891408),(786,1135039063399170220),(787,2031680),(788,14698143858),(789,134155586723954),(790,842266599142613106),(791,103366643761266),(792,96768768532615),(796,1139547610761625714),(799,134154512982130),(801,932341340871843994),(802,1058449279075852402),(803,1139547609687883890),(804,1126036811208368242),(805,9224389970229275541618),(806,8458383828544200429253820173221914),(807,1058472919582457970),(808,9187537021625127215218),(809,76473745632146124961103986),(810,9335174020213889187954),(812,131952939311216),(813,11812552870),(814,11409866894),(815,1884275),(816,1139513522008613021),(817,8671010159418452000882),(818,1058472919582482546),(819,68916999776633239620542578),(820,124259511984242),(821,74962293205176722878677106),(822,986402130398109811),(823,1292601816894627872),(824,9298212941231439978587),(825,1126024162059640946),(826,846779544820039794),(827,9335174026808475754610),(828,102815746965618),(829,1135043461982617780),(831,75566276423095621332041842),(836,1837534626316075094),(838,9335174021863693779058),(839,5071218963969592353620170804363378),(840,84122774093910),(841,1139547610493419634),(842,104576031409769848825667615),(847,1058473471284396146),(849,9187564045425672847533),(851,103366643630194),(852,8458383828544200429253268336779290),(853,9224493557421100908658),(857,29319845736439718850330655),(859,1139547609687761010),(863,9335178538103476478066),(864,623996741613367464854040150130),(865,76473782584187663464898674),(866,76473745596093685287944306),(867,75567051262935950358380658),(869,76473450448211049077776560),(877,14351864145614343323654),(878,8486502186836680622214),(879,1040455770481967239),(881,1085463729074856075),(882,15089887040847405711394),(883,999886538987954321),(884,716157563036729368),(885,3547451),(887,123315045737123898500644930),(889,1004388484850630684),(890,1013428676904345745),(891,3449113),(892,3547417),(893,1121528813870096557),(895,3416349),(896,986402681496264843),(900,157784281055264),(901,1058448728514674830),(902,999913480378474635),(904,14499591248083033849922),(905,1801505829297111126),(907,9224457533572756660429),(909,15503999174),(910,3383611),(911,1139548161054572717),(914,80273610948675),(920,3547457),(921,3219811),(922,15503540366),(923,1765477032278147158),(924,14647165200672710262850),(925,3219787),(926,15503589546),(927,15052993570294320398402),(932,3481935),(933,3514703),(935,3383639),(938,2842945),(939,1292583126337929242),(944,58034269170230913495998497),(950,8486502187386772455563),(953,1035908187906162790),(954,1058448728715944075),(957,10551803340134145040398),(959,2974017),(960,3416427),(964,127006278000810),(965,1080944184179867760),(967,1085492868750647503),(968,1139543212648267957),(970,1080977169931051089),(972,8412728728488221335697),(975,1116972981198831736),(976,3579064710499651502097),(977,136905372598441),(978,579425459663898567308504809606),(979,75566276283484033084809355),(980,11585118278274758623261),(981,8855419042361449373723),(985,1878069771338743868),(986,1026919683100868776),(987,1058470172212961421),(989,3383659),(993,52896887902249042893193350),(994,136354476007629),(1006,68917073743773313178738833),(1012,684627416971264024),(1032,16309248207),(1042,8486484144393913065499),(1048,1441187618846146589),(1065,71637267527380069558861966),(1066,1121528814205984976),(1068,837768498281513018),(1069,4746311655727807407251948566659086),(1070,864771402066083904),(1075,98967590600790),(1077,981864992377716826),(1079,1008886590141939808),(1081,1008911880251703329),(1082,75566497644411818020651146),(1083,12765709902292852555850),(1086,34156139261156903793066016),(1088,1135006073687965820),(1092,8191286701821508370577),(1096,12765561280206010277917),(1097,116009685147786),(1098,68613440138143526198296711),(1100,16107659376),(1107,9224358427989453955211),(1123,76473782561665268489609384),(1138,7637758287067730985106),(1145,96218407903247),(1147,1004405533187612826),(1168,619041052373502705214246051986),(1172,1080987069696835665),(1179,1035926881885814886),(1180,129205167079578),(1181,70730351783723065270190218),(1201,27808651527870649867649046),(1203,12322934001327489499206),(1204,125359158403281),(1205,8633913992245639692430),(1207,3383583),(1208,41875428490876228158385511650449162254),(1209,927828394523099279),(1210,563003285641371677),(1212,9298212975317508284491),(1213,10551947470165694996502),(1214,5801383230797183359292692140400662),(1215,626472924476817994562544238760),(1218,12986944725439260139551),(1219,9150593972440189042721),(1220,5132068672589966935837129888612532),(1222,8855148803293056737310),(1223,71637488897301857596391520),(1224,11946762390),(1227,1126003273486385179),(1228,8855301932278463569979),(1229,1135043461982658740),(1230,1884281),(1231,2031846),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1235,127008761045097),(1236,1008911880251637793),(1238,1013406134097330321),(1240,138555110105300),(1241,3579078226246335963158),(1243,127008761258163),(1244,1139548161054187691),(1245,1004406083547447435),(1246,1058442131310518414),(1249,1121528813870399663),(1252,19647258394216945615552526),(1253,136352328163480),(1254,37782916796570231252451357),(1255,1085491219751624864),(1256,15503589518),(1259,1058442131310518411),(1260,3514721),(1262,1445708812874547232),(1263,8855301933380122583070),(1264,199027308986435),(1266,9224430507025914781835),(1267,3383643),(1268,1562802403186245712),(1269,309519165923766794971609792538),(1270,1134987379708313724),(1271,9224218816400804126854),(1272,9335079445721024561305),(1274,127005405601962),(1275,67705712620638843091812430),(1276,1121528812594897041),(1278,16913465468),(1281,127005539819670),(1282,2892119),(1283,3416445),(1284,16644833376),(1285,932341891634380959),(1286,14315123807345938333762),(1288,16779059359),(1289,16644522042),(1290,16644292638),(1291,1441220604597854240),(1292,8191142586633432547467),(1294,75566534722573941461344395),(1296,96218610016398),(1297,1441187618846318624),(1299,82473171107974),(1300,9298140911124588765262),(1302,113810125045910),(1305,70730536107033769406750889),(1306,66195256358414255779225661),(1308,11745435790),(1309,16779059407),(1310,708169407630230618701450911766),(1311,3383631),(1312,34155733468823776722681870),(1313,29319698112943135964528654),(1314,3416411),(1316,9298280537558256320614),(1321,1026919682631098536),(1322,1135009371148263485),(1324,127558852591791),(1325,127005338452110),(1327,9335178534809303949469),(1329,7637794315864481456267),(1330,66498779342142890883367052),(1331,8892344067255361183910),(1332,2398292919958622093326),(1333,127008761233583),(1334,999886538987937927),(1335,8670987641972487217325),(1336,37782916774043986778521632),(1339,3481969),(1341,1135030266030686301),(1342,1126029113016426669),(1344,1080987070167130256),(1347,8265145761001031032979),(1350,199565723009056),(1351,619040749994478365764264083594),(1352,132502896582795),(1353,65289410557456870878118033),(1354,137451504312474),(1356,571981194188769816107741872154),(1357,1139547609889472693),(1360,8633913992245169733770),(1362,8892344075503845859467),(1363,1126029114626760843),(1364,1058466322848465038),(1365,72846488503903778604712080),(1366,9335065933272942092441),(1369,3481963),(1371,103915594293390),(1372,7674696810111240904840),(1374,1085497268072161446),(1376,1085491220020134095),(1377,7637740263871517638790),(1379,8855491084563197567006),(1380,13577366650333239574576),(1381,15436611648),(1382,7084252354570109820987),(1386,7084401006900703273116),(1387,8855274878243026100282),(1388,16644784218),(1390,1026944424931451080),(1391,14899962043),(1392,1080969475564863632),(1394,911200040096166688525549699102),(1396,1085492869623087313),(1398,999886538987937931),(1401,2398346963154150572054),(1403,1013431976714641568),(1407,9150638968849547518027),(1408,13892837519),(1411,23879015370781403396653070),(1412,136905573990569),(1414,136355213721630),(1415,9224371956382669840538),(1416,10551929440923711389721),(1419,309504657042854804172140847118),(1420,127007620407462),(1421,1292566082363932698),(1422,9335151509361906786461),(1423,76473561169208987493032109),(1425,1441220604597633053),(1426,9335061411529963667552),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,1026944424662892697),(1432,29319698112917294823981078),(1433,29319698112917294823981070),(1434,9298244509318241714317),(1435,435807790716356108556700885127),(1437,113809252540446),(1438,515043509127709532471063355532),(1439,999913480378343563),(1440,1026923530921648278),(1441,8412526041763293757582),(1442,8191142586083274047633),(1443,29319698112943136233275424),(1444,9335119977016817238189),(1446,37782916796576828725092377),(1447,132506655146153),(1449,8191142586633432547473),(1450,4464548965583463874585),(1451,123615100291544634567647238),(1453,10552217703737335218207),(1456,75566571647587286204924108),(1459,1026944424931295389),(1460,68917073752784910748811421),(1464,12885844032),(1468,136904701657257),(1469,1562802403186180128),(1473,1040428282691068039),(1474,8043708269824413597895),(1476,1121530463808970968),(1477,1080987066072694873),(1478,1058449279075868826),(1480,119861331779735),(1484,76171551088751611135893706),(1486,1508759207657734176),(1487,9298167939323516395550),(1491,9298140877039728304144),(1494,8265006121920630620221),(1495,1085463729074946190),(1496,9224218816401005338781),(1498,981886983818403975),(1504,76171182131347190535807180),(1505,37782289463144990367801366),(1509,72846451628415734097707150),(1513,13577366650333239771216),(1515,4169432579004432777248),(1517,8855419025868774957083),(1519,119861331779730),(1524,1139540462862303419),(1526,1441205211435073561),(1527,14020088509751939129436),(1528,1085494518957547718),(1529,15772401851),(1530,132506990485703),(1531,132506990485680),(1532,1504253408134668358),(1533,37782289463144990367801358),(1535,1085496717980950733),(1536,15772401883),(1540,1085463728604979342),(1541,1044962122311000233),(1542,127008761258150),(1543,1085495065290580110),(1547,29319845686869884500394006),(1550,1013423729169260689),(1551,1013412731167154318),(1553,9298244509318174744777),(1555,238048629981216),(1556,194068164870176),(1558,29319845736440270149992480),(1560,71032730835103358228185226),(1564,13892706443),(1565,8302034753246746378385),(1566,576949579732901759349121204358),(1569,11806479192865622065184),(1574,1040428282691272873),(1575,1004405533388808346),(1576,9335178530961013186717),(1577,16980467934),(1579,544755278406032920444406988938),(1580,5050916748228279694518374927654944),(1582,1008893188419747873),(1585,8265082710607321956496),(1586,9298244509318174679241),(1587,9298023808193931911324),(1588,8633913992245169840270),(1589,309519165923712737481087778833),(1590,788210208669253766),(1593,8043645190835213647905),(1595,1040450824424702118),(1596,16711516246),(1597,594278926894230729243063615630),(1598,127008760782983),(1599,87421308977238),(1600,1121528813870399654),(1604,139103993340111),(1605,86446239720617418101612566),(1610,123155503849561),(1612,8855274911783164182555),(1613,12987070831177165439005),(1614,9224457533572756381866),(1615,8633724794875492786192),(1620,8191142586633432514695),(1621,8191142586633432539271),(1622,8412526042313250930856),(1623,842269349062525062),(1625,9224218816400871252141),(1626,810742502202261534),(1628,864790096045736000),(1631,97868280176775),(1636,8892118868581690892434),(1639,1040455772562309254),(1643,137451504312490),(1644,132502896591017),(1647,121510666330258),(1648,999890387480076435),(1649,6862977020473640075402),(1650,1139539913509036205),(1653,8264857502583775559738),(1654,1013397337601654926),(1655,8892375604000980631728),(1656,8633913992795529773222),(1657,12322906976431257542726),(1658,12322906976431257542670),(1660,788217355763310608),(1661,71032730812578761746538634),(1664,127008962789582),(1665,15504023758),(1667,864778000343957537),(1671,1013432525933666450),(1673,6457072074813548388382),(1674,15571149026),(1676,1116994972370542650),(1677,1085466478122352670),(1678,1121528814205984944),(1681,9224457533572756398253),(1682,1008923428546789520),(1683,130303873360038),(1684,10604453918),(1685,12987016787981905813536),(1687,128655344132265),(1689,10604142622),(1692,15436333086),(1694,8634058098081557733406),(1695,12765628834750780792858),(1703,74962256293718161978941606),(1704,8043735295270669844679),(1705,1117015863091470423),(1709,136354475475033),(1712,1053965468308422745),(1715,96768768655499),(1719,1058472916629209118),(1724,4612208486566060097565),(1725,8191106557836413485191),(1726,810742502202146832),(1727,9298086833846011830353),(1736,1117015865373171770),(1738,309519165923789313519502458912),(1739,999887088878067859),(1740,2535581004225145997741678519263246),(1741,133601804148883),(1745,9335178533709792256157),(1746,7084252339176946802713),(1747,27506087995559712257204238),(1748,9150666051479267508390),(1749,8191142586633432572043),(1751,71335294344913888814252206),(1752,788217356098846858),(1755,1058442681200550027),(1756,76171551088751605766504582),(1758,1116991675178483832),(1760,5276061565447137648662),(1761,15033327712),(1764,13355924648408021327914),(1765,9298023757610624966720),(1769,138554573168781),(1774,124806650757288),(1776,1026923531391565992),(1777,1026919682631073959),(1780,75566276283478535056892058),(1781,981886983952621703),(1783,153824247165813226898073070772647151149090),(1785,85222285762590),(1788,1040427732599791755),(1795,76171551088751611135533226),(1796,932341891634380939),(1799,1040418382992457758),(1800,9224394456786271568042),(1801,16711966892),(1804,810742502202212376),(1807,76472675473257231524511897),(1809,37782510941182860168790047),(1813,8265123242997524987979),(1820,837756402310529047),(1823,8486213926217247629345),(1825,122609438769182),(1828,1040455772562309263),(1830,1134992874514653270),(1831,122601586933790),(1834,75264044999739703767072925),(1837,1085466478122491990),(1839,8412728729584041926801),(1849,1053967118582825098),(1851,6973711525362110013470),(1852,8855491110951476633678),(1855,69823805015482679726301350),(1856,136354878177310),(1858,1008889889078911009),(1860,1080962878159519856),(1861,12765583798204147130397),(1865,8966176092742692946054),(1866,75264524628598619127906464),(1869,122606217510990),(1871,75264044999740253589995677),(1872,9224358440632226390091),(1875,1008911880251736097),(1878,1026919682966642856),(1880,94018915721354),(1884,12987070831177367224352),(1885,16644685902),(1887,864774697848676383),(1896,1134990677303369817),(1897,136351522848936),(1898,15436824666),(1899,138553901154391),(1900,16913318012),(1902,16644276252),(1903,16644964464),(1905,1004405533388824733),(1909,9298140900131283918875),(1919,75566534713553543167557766),(1920,15705358442),(1923,940906974040123966614305194044),(1924,16108011632),(1925,15436316700),(1926,837753100084912186),(1927,702645111263797276),(1932,9298240005718076661856),(1933,102816350814342),(1936,69823878815969223959216296),(1938,1053925883809448025),(1939,9150666051479267565736),(1943,58034896418080613427060769),(1944,190769629986848),(1948,8670969634721743102099),(1951,4543809454630313301892351223070870),(1953,56825306493165181198278796),(1954,8265069192108837552161),(1966,4462655056206179551408873255616652),(1967,9150449839109366169734),(1972,309519165923708233881460408337),(1973,702645114417717281),(1974,80273879416966),(1981,9224430507026049245386),(1982,11812552846),(1983,999887088878067851),(1984,72846414644858892733243558),(1985,1053944578527314058),(1986,11812520075),(1988,15704998057),(1991,27808651527885493341773846),(1992,16174686381),(1993,1121528812595183789),(1994,16174686353),(1995,15237492540627860709402),(1996,10671497359),(1999,10671480967),(2000,1135030266232520905),(2002,264946977058585738679398121486),(2003,8892384612848361750673),(2004,1892519),(2005,8855419053355559501905),(2006,109412398870107956041179215),(2008,15571148998),(2009,8855364983771751915550),(2014,1022419930287661190),(2016,7342856270845887489854323978526750),(2017,68916999808162835058630795),(2019,10551893430268634284049),(2020,837764649587949703),(2025,1026923531458625551),(2028,11812552719),(2032,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a2364ca5f09d1 0x78427446d392fe 0x9ae13584e883c3 0x13a217cc2f909d1) (w 0x155c274433d867a 0x14ce29984e88aaf 0x5a21f3c3e709d1 0x19041a241698c82)) (q (w 0x28e05184e8868b 0x13a205fc0bf09d1 0x19040e146d59b36 0x190674984e88387) (w 0x13a2370c81109d1 0xfdc27440f981f2 0xde01b84e887ef 0x13a2097c12f09d1))) (q (q (w 0xcc27442338466 0x9c613884e88067 0x13a2094c12909d1 0x93c06642818502) (w 0x37742d585ba849f 0xb1445544e98f6a 0x1cbc38e89d9066a 0x315c52a83930e4e)) (q (w 0xf2474283af1f42 0x25cc2b58193007a 0x22d20c9c449049a 0x370c36a42c59332) (w 0x179219ac0e7045a 0xd76098853706ba 0x179615882ab0015 0x280a07ac0f502fd)))) (q (q (q (w 0x2a41db46ed81f6 0x5940be46a58d4a 0x3a2c41640d581aa 0x11a46f741659266) (w 0x660e580188de3 0x1bf6341802d1195 0x1c3e65c80190a01 0x5238ac45f168d)) (q (w 0x21c14d4719935a 0x332390c2250562 0x2caa066c7dd0072 0x9fc1c247238582) (w 0x1d0624b82de870b 0xdcc556842717d1 0x9fc36544278056 0x185c10d86b70c72))) (q (q (w 0x1d0e5fa8bf08d97 0x1123a2c2551c11 0x1a044c347518d0a 0xafc03380c68eb7) (w 0x1d9e1ed8c76818f 0xdfa3b5c5711111 0x3694462437f8396 0x521bfc2db06fe)) (q (w 0x36419245978b2e 0x15243a183ba81b3 0x152619c8bff0c12 0x21ba304c2b91651) (w 0x1d0e04680931e5e 0xa5c7248257043d 0x17dc36747718536 0x8b43b88cac8bef))))) (q (q (q (q (w 0x3134130821e8eef 0x296a3bcc243046a 0x65c0cc8a030686 0x9fc2744343802a) (w 0xd3c1a6822d13ea 0xc4c00a87790dae 0x340452943438686 0xc4c1a182531bba)) (q (w 0xd0e2b880150ef2 0xd0c1a6c6850fe9 0x13ac4ad43438152 0x13a622a8d7f1492) (w 0x333a275c70b043d 0x24c04682910412 0x24c117408d8ae2 0x45e08b8342845f))) (q (q (w 0xc3a148cd030eed 0x27d46b382f31d62 0x17dc0c94343845a 0xb4c06b8a590706) (w 0x87c2f882490ef2 0xd0c65689911ebe 0x3ac404981991c92 0x27d46b3829b0ee2)) (q (w 0x340c2b786d7045a 0xb406981170ae2 0xc5414840d7802a 0x15c406b831f002a) (w 0x222c3bc829081af 0x35c2b8803d1dc6 0x87c72440d78d0a 0x45e14b829b04c2)))) (q (q (q (w 0x64e5c482ff0869 0xb0c63f85d70119 0x1b5c01e822d0f4e 0xf0c00a85711a06) (w 0x66634280d7005a 0xbec50189bb1d61 0xf472d8de119ae 0x66415982ad0d0a)) (q (w 0x15c468186d7002a 0x33c49940d781ae 0x3442fa81928333 0x3c82068c4d508aa) (w 0x340c18f83151c26 0x8b42b886070327 0x36c42d2429181ae 0xa44793821f04c6))) (q (q (w 0x181c604829d1686 0x340c11680870e42 0x21e00a80d70ae2 0x298c75885d7195d) (w 0x264116802314b6 0x333c5f9821e81af 0x8b404980d7010e 0x8b427583448127)) (q (w 0x5404380d70126 0x2b3446a40938152 0x190c00a40d794aa 0x16ac2d48d148523) (w 0x24dc34389068687 0x86c10b821d0686 0x86e2988014842f 0xa8a10ec07503e9)))))) (q (q (q (q (q (w 0x1d8443742a3842e 0x63433684248687 0x4540148a14868b 0xcea1c1cd2901be) (w 0x4e43ab44eb880a 0xc44348453192f6 0xa44cf4311821e 0x37c18880df022a)) (q (w 0x109412580848623 0x16a62e082090046 0x87c58c83e30775 0x15b4554809507da) (w 0x16a410b801d0b82 0x37c18885c10412 0xc4c2f240959126 0x166c2994311842e))) (q (q (w 0x1d146db85db14a6 0x1b5c51083111c12 0x85c03d80150122 0x19fc5e5896a8623) (w 0x2a44189830b0586 0x109425283111502 0x5404886d701be 0x85c04a856900f6)) (q (w 0xc342cd864a8623 0x244188844c87db 0xa72188c095002a 0x101c02f8a5b07da) (w 0x1b5c00a80910622 0xc4606f8425012a 0x16402f830b0539 0xc4419d8015012a)))) (q (q (q (w 0x15b42754059812a 0x7f202cc09500b2 0x145414384051872 0x15b414380fd042e) (w 0xd1401e8685080a 0x3f8204ac0df0ada 0x12cc33c40fd83be 0x61409580fd1916)) (q (w 0xc46236803c83bf 0x284c02d80fd02c9 0x541908a5b1246 0x188219dc07f0ad2) (w 0xe04366822108fe 0x3f4227833d076e 0x3e3c0b283ef019e 0x248c5098a090a62))) (q (q (w 0xed424b8321019a 0x85c03f84b90976 0x11f40f68592819b 0xc844c380cc819f) (w 0x1a04236802d0676 0x125c25d8bdf019e 0xec41e5807f0622 0x33666f8425094a)) (q (w 0x2ac07e805b0e69 0x3343ae847903be 0xf2c03f84bb005a 0x337c21284a50762) (w 0x7640da80d280ff 0x33e0168540819b 0xd5c76e81e302bd 0x25bc393839306a2))))) (q (q (q (q (w 0x5e40288a5a81fb 0x4ac038801503c6 0x57e0c281891916 0x33c0af80fd1425) (w 0xc841a2803d019a 0x129425d8cdf0ad2 0x33e2cf8014819b 0x9541318d2f05a1)) (q (w 0x112452d822d0536 0x2a04067802d002a 0x2a441fa40cf8762 0x24452d822d0536) (w 0x33e10b80cf002a 0x33c0c6844908d9 0xec41e5807f019a 0x3ec04a84a5084a))) (q (q (w 0x37c01281150706 0x834769407f80b2 0x1fc1908211041e 0x37c02c8025022a) (w 0x35c52a88a0804b 0x1fe4be88d280b3 0x25606f8ac30029 0x162c66f85131475)) (q (w 0x336012857101be 0x12d420e82871475 0x33606f80cd17be 0x37c01e834518fd) (w 0x9a2067c0250ae2 0x35e14d8745045a 0x1b7402f82cf0aa5 0x15c463684b50972)))) (q (q (q (w 0x954570829a81fb 0x31b407e8a5b045a 0x12dc2c6818f002a 0x11f40b0847b096a) (w 0xb408980cd08ea 0x85c012857101be 0x15c406b8a0a819b 0xa1c0fe40d78132)) (q (w 0x85c252841d080a 0xed424a859e81fb 0x67c06b80fd0762 0x31b41ad834506ee) (w 0x3342b880df0132 0x134a0afc0250226 0xb3a0b2c57d140a 0x2e4425283b10972))) (q (q (w 0x57c00a417981be 0x94089809482bf 0x7645c487d6812b 0x1e3c25a84b90d0e) (w 0x2e9a0c7c21708fe 0x1d8c2bc8a7b0182 0x2e246a984d30e9e 0xec425c81a50eda)) (q (w 0x12940cf83bd06da 0x2cfc2288b91084a 0x125c07d818f0e02 0x434066857101be) (w 0x254047815f019e 0xc544cf40c1804a 0x2e246ad418f94b2 0x63c1de83cb02ca))))))) (q (q (q (q (q (q (w 0x12e42cf84550c6a 0x2d0c07e83b1096a 0x2a441bb86e301ae 0x3ec0e6801506b6) (w 0x44c08680cd092e 0xd14047815f019e 0x37c0128571012a 0x147a07ec2170182)) (q (w 0x1094461836d1b96 0xb424b83ef080a 0x11541de8164831f 0x137c0c7844f08a6) (w 0x29407e81c90fde 0x3ec04a808f0182 0x3342b880df092e 0x33c012810d005a))) (q (q (w 0xa7c1ad80d6811f 0x1d4c3988397002a 0x12e45c48d5309a6 0x113c36e878f096a) (w 0x57c067849701f6 0xb4462842f13ee 0x23c4378345021a 0x942b880cd0226)) (q (w 0x223a04ac21701be 0x101425283b10b3e 0x23c43785710872 0x334012811301be) (w 0x25423f81c88183 0x15c41de80c1089e 0x27dc0af810d005a 0x9406f8113011e)))) (q (q (q (w 0x5204ac0cd085e 0x28245c4869d187a 0x1e3c02f84b50972 0x21bc04a845108a6) (w 0x44c0af808f13ee 0x942b880df085e 0x337a012c217019a 0x73c6d5408f8a22)) (q (w 0xcdc2cd832a812b 0x33614a80148183 0x33e38b82170695 0x27c206bc2170775) (w 0x85c2a640df842e 0x57e10b816081fb 0x2caa0b0c21715d1 0x85c2504165842e))) (q (q (w 0x3610b800c831f 0x1a005c2170015 0x85c4b44007842e 0x77e10b854a833f) (w 0x2da204dc2170135 0x85c16441ed842e 0x7f610b81fc841b 0x33ba108c2170f1d)) (q (w 0x85c6564221842e 0x9a610b8de884c7 0x3a7a14ac2171ca9 0x85c72f42c9842e) (w 0xc4610b8b40859f 0x1b02195c21714a5 0x85c333433b842e 0x96610b8258867b))))) (q (q (q (q (w 0x3f0a161c2170585 0x85c56e4345842e 0xdde10b8b668697 0x18621c1c2171fa5) (w 0x85c5a143bb842e 0xfb610b867e8797 0x1a3a1fac2170f31 0x85c3d3441d842e)) (q (w 0x12e10b804a884b 0x42a226c21709f5 0x85c058410b842e 0x114610b8eac8163) (w 0xd8a229c21708e5 0x85c50e4363842e 0xde610b837888db 0x214a239c2171bc5))) (q (q (w 0x85c3624475842e 0x11fe10b86d288fb 0xbe203cc21700f1 0x85c4c442f9842e) (w 0xf9e10b83e6892b 0x100221ac2170869 0x85c74a4401842e 0x3e610b80f88943)) (q (w 0x8ca127c217049d 0x85c02e4233842e 0xe3610b838c80bb 0xda194c2170651) (w 0x85c07f4037842e 0x12ce10b85e481ff 0x152225bc2170e45 0x85c06844b9842e)))) (q (q (q (w 0x85e078817681a3 0x1202067c337019d 0xf6c7d844818556 0xefc34e84bd01ae) (w 0xf6e32386390856 0x35c29a85b7131d 0xf6c2e685d3071e 0x191c31c842b076e)) (q (w 0x4741ce811e871f 0x277c1ca439d882a 0x3041744395906e 0xe9c1d281708183) (w 0xe9c1d2887682e3 0x1f2c03c88dc87b7 0x20e405581b50372 0x2e7220ac1a5117a))) (q (q (w 0x205c4b3845f038a 0x14942a2855111ba 0x205a215c3a50746 0x134e09581310a0e) (w 0x193c334846d0409 0x11b614383390806 0x1f2c3b586e90521 0x6940e281cb082a)) (q (w 0x1cc43c683930646 0xd6459387870f76 0xb445e83a9074a 0xdb447444eb91c6) (w 0x228c23688e109d6 0x235c2b68029031a 0x1a0447384ff11ba 0x11b646c868711be)))))) (q (q (q (q (q (w 0x23a4301842b0905 0x22f41d48b270bce 0x259c3a38781005a 0xe8c1d284ff11ba) (w 0xf8e1f186aa8857 0x1c941188c0d01ae 0x19242fc83ff0812 0x238419c866916f2)) (q (w 0x239c46f846d0856 0xa1c46c86810d0e 0x55c248440991c6 0x10ae306845a82af) (w 0x270a22dc68711bd 0x1024443845b0672 0x171c4fa445b91b2 0x237c0c986cb055a))) (q (q (w 0x15b4443845b0d0e 0x102620488d90896 0x239a22dc68111b1 0x2dea204c45b0812) (w 0x23740e483db0a56 0xdc0e989f908aa 0xc7c4748321086a 0x173418a84a30d26)) (q (w 0x11b620488db005a 0xedc3648da307d9 0x14ac29688e9102e 0x120e20488db0a4a) (w 0x1d8c2bb84dd11b1 0xe94241850313ce 0x120e20488db074e 0x11b426ec45b11cd)))) (q (q (q (w 0x93466c888688db 0x33cc3a387810bda 0x236c1d483a50746 0x1a0447344eb8812) (w 0x13fe118824a89f7 0x221a283ce110c25 0xc542fa843509de 0x14ac4f444dd89ba)) (q (w 0x129c0b044ef87b6 0x116c47384ef11ba 0x236c47484dd08aa 0x116e23684d50812) (w 0xedc26ec0390db1 0x10f436c44ef88b6 0x89c27585bf11ae 0x167424188e10ba2))) (q (q (w 0x115422d83b708da 0x2d1a241c4ef11ba 0xeec46b87cb039a 0xe8c47384830422) (w 0x135401688bd074a 0x13bc46e846d08aa 0x1adc7098588839b 0x67c1f081cd0b6a)) (q (w 0x67e22d83b708da 0x2ca42fa824308f9 0x10241f641cd862a 0xba45c882748777) (w 0x90c1dd828905b2 0x18f41db846d0812 0x116c0cf86370c2e 0x12f438f82f88777))))) (q (q (q (q (w 0xfdc27b87c5097e 0x7341dd85cf0ba2 0x11b422d83b7033e 0x137c19087f0833f) (w 0x237c34388d8839b 0x2d1a0cfc19f05f3 0x237422f801909be 0xb445e83a50746)) (q (w 0xeee3f8819f11c6 0x1e143a58329086d 0x237c19c88e1164e 0xea41d283a30d0e) (w 0xeea1f0c19f11c6 0xf8447483f70642 0x50c20480bf11b2 0xc7c29288c687c3))) (q (q (w 0xe941df81cd185a 0x2fc46c88db074e 0x20e40dc81430812 0xb445e88d70ae2) (w 0x67c1f082e511ba 0x6c47441cd831a 0x237441c81b9039a 0xf8446b82e50ae2)) (q (w 0xb445e88d9031a 0xcc40cf840911b6 0x338a0e6c8d909f6 0x17e44f283ed088a) (w 0xce43288a6b0c92 0x369a1f0c22d066e 0x1c42248839082a 0xe943928aa10daa)))) (q (q (q (w 0x102446d802d074e 0x105601481cd1146 0x24452d82550015 0x29ac5bc8315082a) (w 0x9547094415845a 0x1a1c46f809114b6 0x369c0da87ca888b 0x1b54038808b1072)) (q (w 0x105422287251542 0xe9c1d2822d07c2 0x102446d802d117a 0x237c01481cd1146) (w 0x239c44388d90d0e 0xf8646b88d90d02 0x2c9c301863911d1 0xea41d288e113c2))) (q (q (w 0x1921d4c19f11c6 0xfdc52d88e9049a 0x1bac09c802d117a 0x238c4b388dd0eba) (w 0x1d643a48887033e 0x228c20488db02e2 0xe941d183e1039a 0x4340cd406585f2)) (q (w 0x205c46c83bb039e 0x29142848e8b0256 0xe8c46e89670e8e 0x73445183a7074a) (w 0x238c1f0840911b6 0x66e0328839033e 0x228c20484d311b5 0x66c0328839039a)))))))) (q (q (q (q (q (q (q (w 0x1e41c383a885f3 0x1f2c0ed85990136 0x1a0422a846311ce 0x1d643a48ab30862) (w 0x15ac46c82f90a12 0xe8c03288390336 0x73401683a7074a 0x238c1f0840911b6)) (q (w 0x3dfc3924065833e 0x7540ce8d970226 0x4c440b812b0ad6 0x5c441c83a70a12) (w 0x1c421b8747148a 0xe941d183e100ca 0x734451840911b6 0xc7435b83ec8137))) (q (q (w 0x1a040e78e1f11ce 0x140c29288d90776 0x205c0b888390256 0xedc1d385090262) (w 0x26c46e83db11d2 0x102446d81cd1146 0x1c421b8747148a 0xe941d183e100ca)) (q (w 0x622032c8d90d0a 0x1cc423c839711e6 0x163c08584928137 0x2bdc15180df084e) (w 0x1662098c55b0056 0x3640bf41718056 0x1edc6d782e30ce6 0x102c20f85f3040a)))) (q (q (q (w 0xcdc05f826f1862 0x343c0478a6481b3 0x5fc0f184c4811f 0x174c33d419b82fa) (w 0xb7c0cd853506ee 0x17c64e83f1011e 0x14cc2fc847300a6 0xcc06c8009154e)) (q (w 0xcdc2b585690056 0x13fc25482410672 0x1664125822d005a 0x16041718202811f) (w 0x66e4db80d681b3 0x192c19c83370842 0x35c1e0840b0012 0xcdc19c84210c9e))) (q (q (w 0x5fc019419f811e 0xb450889210b32 0x103c25d862b1ba6 0x1aac21680f907e2) (w 0x10841f3816b094e 0xce419b819f0a6a 0x80c203861c839b 0x84c6d485e1004e)) (q (w 0x2e12120c3390c4a 0x5ac20782411582 0x23c21083e70c9e 0xcdc0cf85350762) (w 0x12aa151c1cd0672 0x327418285d11816 0xce416f819f0b02 0x9040e682a3066e))))) (q (q (q (q (w 0x23c210864f02d6 0xce419b819f0762 0x67c2c082e3039a 0x1a60348339066e) (w 0x67e1e083fb01ad 0xcdc2c386970c39 0x35440c741cd8672 0x2d841d7818f839a)) (q (w 0x23c19c8337033e 0x162a0cfc58502e2 0x14d45b085690872 0x16140cf83b50b12) (w 0x67e0478339066e 0x18cc119829b04dd 0x18740018c7d004e 0xec4047858b0792))) (q (q (w 0x5c41da85af1582 0x14d4034819f0be6 0x137419c83370b12 0x63c0474027866e) (w 0x99a0c7c02702e2 0xc1432580bf0012 0x8842c3823b051a 0xebc60683dd0b5e)) (q (w 0x5c40478339066e 0x1a40cf827d0be6 0xf3423a408f804e 0x17cc047818f0ad2) (w 0x7360138069033e 0x88610a85d50cf5 0x16ec110841d1b51 0x63c38b81cd0b0e)))) (q (q (q (w 0x9f4013808f01ae 0xce40348171033e 0xddc0194027866e 0x147d48cce80d3) (w 0x159c2b48535094a 0xb44db8068811f 0x1a62b5808f064a 0x1b9c5368aed10b9)) (q (w 0x5c618f8006811f 0x63e0b885070029 0x53c0a48fbd0c95 0xdbc0c782e10286) (w 0x50c317855706d6 0x67e3848186831f 0x1c2c14b8071053e 0x73611680d304c2))) (q (q (w 0x2f042018f7b0171 0x20604081a28173 0x20fa0d1cb1b0309 0x31cc0d889150ad6) (w 0x20da110c8c30fee 0x2bc3f787c9035e 0x5360a68aca835f 0x20c2119c98d0c15)) (q (w 0xce4739423b837a 0x1a9c05f84870292 0x52608781430bb2 0x337a120c7bb1b91) (w 0xa24174813f01c6 0x1e4209fc6d705b2 0xc540b8426787a6 0xdac1b783ec82e3)))))) (q (q (q (q (q (w 0x342137c6d70cea 0x15e418c8ac70ae2 0x1cbc50389d90d7a 0x1acc62c8a170e52) (w 0x14ac27e831f06b2 0xb42ba82cb0366 0x15e406883188367 0x641c9427d8aea)) (q (w 0x1dbc398857501a6 0x11542fa88b4851b 0x1224679871507da 0xfcc2818497099a) (w 0x284c2b8831f114a 0xd644598f0d0036 0x13f436b803d051a 0xb406980190a56))) (q (q (w 0x1d8c4f38a3f0aea 0xa8e2a18e12851b 0x19d413583e51129 0xa7c1518edd1396) (w 0xd441b0862f072e 0x13f436b80bf005a 0x1dbc398828d0726 0x9ae2ba80d30032)) (q (w 0x1c4c3fa84e50759 0x1942ba8c95120a 0xa340d9801a851b 0x15c41e885b10d6a) (w 0xdc5c5846501a2 0x356c26a831f08aa 0x64135857b0af2 0x14ac2ba802d01a6)))) (q (q (q (w 0xd44095864c8033 0x1b5c170864511ee 0x9ae24e89088367 0xe842158447175d) (w 0xba2146c2570dae 0x10ec17180d7085a 0x8ac10185df17ee 0xa341ff8517045a)) (q (w 0x10ac69180ad055a 0x1b5c30682130bfa 0x159c1908a088407 0x1d8c0fb816e851b) (w 0x5be3a68a3f08f2 0x10a0fbc6810079 0x4b423087a102de 0x213c41687df01ba))) (q (q (w 0x317401e856d1172 0x1a0414685670ade 0xc842b68ebb007a 0x1d34021857c825b) (w 0x5be26f857c8087 0x1252146c6090029 0x2c4497426784ce 0x233c42583e90372)) (q (w 0x100c7e388f88163 0xa644de84130fb6 0x1c9c4b7877b00e2 0x8f4239812504ae) (w 0xb4467830f05fe 0x19a42cd82e9002a 0x38406d812b050e 0x56445a884b01c6))))) (q (q (q (q (w 0xb446782f71052 0x2524341814b02a6 0x4962b3892e81b7 0x24bc3ed8567049d) (w 0x212c07781ad0352 0x38405a414b9052 0x27205ac01501b6 0x5452d89f50556)) (q (w 0x36e0048005049a 0x68c08083211005 0x3a244ad835901b6 0x10a417184890caa) (w 0x243476f8685063e 0x22d40c186d70ada 0x3ec2070c02d119e 0x35c0d1c3c10ba6))) (q (q (w 0x3b7c19c840d0982 0x2c3c291851d05d2 0xa1c21482e30cd2 0x38417a80b50012) (w 0x2a3c0d181de81c3 0x19a419c800906fa 0x3b7c21482871e12 0x3a8435d41a3816a)) (q (w 0x309c3c387b90bda 0x15b418f8e8901b6 0x25444ad83590346 0xce432b83bf059a) (w 0x233c1748edf0b2a 0x2d401682e30cd2 0x10a414388b51e12 0x3c240708c9905ea)))) (q (q (q (w 0x65443a40db8306 0xcfc21483250672 0x2400286b105ea 0x186a070cf09016a) (w 0x10a433483390dc2 0x3c2405a8009050e 0xbd407080db1096 0x6e409281a2816b)) (q (w 0x172c467884b0296 0xbd405a81a5005a 0x36e2798376816b 0x38647c8cf512a1) (w 0x1b52092c3b70d7d 0x7445a9414b845a 0x68e2b5821a832b 0x14ac0d4c9dd142d))) (q (q (w 0x77e0a58014835b 0x86e4868f090d0a 0x3b7a06dc0db0801 0x2432106c58f041a) (w 0x156c4ad8137826e 0xb446781b1041a 0x212c0c687ab116a 0x57a106c0b50436)) (q (w 0x57e2c8858d0aaa 0x1e476f420d841a 0x9c22a80e0847b 0x247c76f8f090592) (w 0x1cc7e387070e92 0x6343d5823d0fb6 0x212c05a820d11f2 0x200c01688cf0436))))))) (q (q (q (q (q (q (w 0x36e06d815e81c3 0x1f6c5fd807311f2 0x247c0c682cf116a 0x233c10d884b016a) (w 0x1ce4ad80e1005a 0xb0425b8a9301ad 0x2c417480e3081e 0x2c6075821b07d2)) (q (w 0xedc2ad83810da1 0xb8c01680b100e6 0x1ce07086590212 0x18041c0806b01a9) (w 0x4c455680df0ab6 0x1ae10d80b50012 0x26c44cd84c10b19 0x196403580730626))) (q (q (w 0x1ae070832101c2 0x1ce57981011219 0x35610d81371095 0x1eac06a836d12b5) (w 0x212c05a8899116a 0x78c40181a50436 0x1ae03581e9119e 0x26c44cd84c10b25)) (q (w 0x42418983210162 0x212c0d281b11006 0x1ac01580390436 0x2c601688cf05c6) (w 0x11c06ac32917f5 0x212c48f88b51dbe 0x233c015895b121a 0x1ac0588899005a)))) (q (q (q (w 0x11e17a821b016a 0x30ea035c1e301b5 0x13d476f40b18ad2 0xbc07c895a81b7) (w 0x2ac06d8edf1e12 0x20a410d80b5123e 0xb417a890d008e 0x37e171827481b7)) (q (w 0xcc0c682c500e5 0x200c077802d119e 0x212c0238bdb01b6 0x11e17a80b50436) (w 0x40a039c3b7091d 0x19439c40db80ca 0x38e0328a0c81c3 0x1c42075c0650e7d))) (q (q (w 0x19436d40ef80ca 0x40e03285a681f3 0x1bba098c06516ad 0x194099413780ca) (w 0x603280008267 0x135a0afc06504e5 0x19437841e980ca 0x196032839c841b)) (q (w 0x1e2a0c7c18f0cf1 0xcc401e423d8122 0x9ce20c803c849f 0x2a92093c1270079) (w 0x15ac01942878ad2 0xa661db86c88067 0x23a05fc143017d 0xcdc361408f805a))))) (q (q (q (q (w 0x85610a8a328547 0x1282020c2190081 0xb47af40ff81fe 0x93e1c5824e8583) (w 0x16b2133c6a104cd 0x1b82162c9a907d6 0x2440fe42c98152 0xb24358815b002a)) (q (w 0x3ce477f41fd880a 0x8240fe856d0d5a 0x1ab42b6851b03fa 0x1a1c27480148593) (w 0xf447f845f13fa 0x11e437c815e859b 0x2cc43b781350e62 0x404166898502bf))) (q (q (w 0x21fc4a188091da2 0x23540dc8331007a 0xaec4ad42cd805a 0x64c04d81a70ede) (w 0xb446a88ff045a 0x244c08086d71dae 0x3b4416688bb002a 0xb41908ebf1012)) (q (w 0x24d42b6856f10a2 0x2c1a0d3c9fd0ace 0x522166c9791dd6 0x166c3538675029e) (w 0x1854440825b04f2 0x63c1908313063a 0x50c0d880ab1012 0xb446a82e10306)))) (q (q (q (w 0x61c03882928293 0x97c7588a02830f 0xf94149425f8bf6 0xb843ba815113da) (w 0x61c42842798cf2 0xe4c393896f04f2 0x19e41a8827f0256 0xb446a825b0c8a)) (q (w 0x4ac16b8af2830f 0x94c1a4867906a2 0xc8418f88811012 0xb840a189fd062a) (w 0x96e00a802d11aa 0x5540a88e73017d 0x96c42884870922 0xc7c18a8881030e))) (q (q (w 0x5541ba418793fa 0x44c25789ed06de 0xb8401681430222 0x9e40ab818684f3) (w 0x27f418a831f1102 0x24d20abc25b10a2 0xdd44048c1f0396 0x2a547588057021a)) (q (w 0xb840a1834f0922 0x524428802d11aa 0x33b449a405782ae 0x7141f281131012) (w 0x54441789ed037a 0x214402b814502aa 0xb446a81570292 0x18c105828a80af)))))) (q (q (q (q (q (w 0x95437182ab13ae 0x50e266891280c7 0x54116808b1811 0x15c2468fa68293) (w 0x50c6d34157804e 0x1f840f781b5160e 0x2354013897902ae 0x3bac49288bb005a)) (q (w 0x50e47f885100ae 0x284c50a817b15b1 0x34c76f89fd03b2 0x159c01582e509f2) (w 0xab47c041578ad6 0x78c0ab80c7013e 0x15a401c856b065e 0xcc18782f3002e))) (q (q (w 0x1400e801f05ce 0x247a063c213005a 0x256c45a884b00da 0x1e1c398846e80db) (w 0x9943e841579b92 0x22ea0bdc7f7107e 0x1f020abc1570036 0x118c4b787c71342)) (q (w 0xa7c1cb8bd70e4e 0x5ec0ab824d052e 0x27c13d80d300da 0xddc2c981a503ce) (w 0x1a6c19085d305ca 0x16fc2e180c70b9a 0xe42b585950b36 0xf401585670ad2)))) (q (q (q (w 0xb9c019802100e2 0xb4002801d003e 0x79c55c84c280db 0x6bc18b409f80ce) (w 0xe42b5809f813e 0x267a063c02b0ace 0x1b42e080c70642 0x842b585671bd6)) (q (w 0xcc18782f3002e 0x1400e801f05ce 0x9c4cf406d805a 0xb9c0368567018f) (w 0x55e002801d003e 0x9c0ab8321013d 0x37ac01c802b00da 0xbcc00b856b0ace))) (q (q (w 0x7c1738033061e 0x5e0168005003a 0x92418f85bf133d 0xb9c179801707da) (w 0x7c010801d061e 0x162b386d7000a 0x159c02480271f05 0x267c11880050006)) (q (w 0x5a00fc321002f 0x147e44021862a 0x1a1c71f8316800b 0x8402e406d807a) (w 0xc7c0368231000a 0x5c2b585670056 0xb401e82b5003e 0x9fc4cb819e800b))))) (q (q (q (q (w 0xc540b884510706 0x34cc02480450ef2 0x45c14f86d70d0a 0x15ac00bc0150462) (w 0x7e06980050ad2 0x106c41d8d3d0bd9 0x1c9c4b787bb030a 0x2e442c981a5072e)) (q (w 0xbfc09582e906c6 0xb0c14f82fb189e 0xe42b586d70c62 0xf9417080d30ad2) (w 0x121c08780fb004e 0x159c05f85950462 0xcc002818f049a 0x7e00a802d003e))) (q (q (w 0x142cd865f017d 0x3022010c567003e 0x10ec1f2406d8106 0x8ac0108cfb0e16) (w 0x15a4002801f002a 0x2fcc002c0030ace 0x142cc801d02d2 0x7c38580a8803f)) (q (w 0x7e00285990456 0x3d0a010c6570e81 0x19204fc4b301e2 0xce42ff40658026) (w 0x43e6bd8ac281e3 0x2b5208bcddd0bf1 0x2c7436789f506e2 0x349c01686d71372)))) (q (q (q (w 0x114414d4157845a 0x169451c822d14b6 0x3ec0bdc01502d3 0xae43ef418780e2) (w 0x5b60b68262837b 0x5b415c82b31af9 0xaac15489a882db 0x7be67c8014838b)) (q (w 0x82e17f82f305d1 0x20520e2c1c50029 0x6ee7b587c90376 0xa6c14e824308a1) (w 0x52121c0150457 0x1d0c00a42498966 0x98e21680c084b7 0x10da050c0a111a5))) (q (q (w 0x3aa0f2c1e5193e 0x1dc09840eb8dca 0x1fd41ef8d5a84cb 0x386213cc7f91da2) (w 0x2c2436b8a9b0e3e 0x174c0ab801484f7 0x384c18a869d02af 0x3b4413d834d0736)) (q (w 0x13546ad82790ff2 0x9e4343826a84f3 0x168431742798fea 0xf64053427b862a) (w 0xe6c36b8283152a 0x8a61148f1a8507 0x6a062c0c505b5 0x1f94711828b805a))))))))) (q (q (q (q (q (q (q (q (w 0x9e43fc87f70fea 0xfbc01f89668527 0x316400c86c71716 0x1fbc264868704d6) (w 0x356c36b802d062a 0x1fe43fb852b0fea 0x15c43f9834d04f2 0x8c4135403f8526)) (q (w 0x55434384870fd2 0xfb447b8151032e 0x1fd436b831505c2 0xa4c6ad834d063e) (w 0x2dc3fc803f1e1a 0x2de06287f8807f 0x25bc0c482650309 0x6a409b83930e4e))) (q (q (w 0x132c135831f01a2 0x136c3f387fb0d0e 0x15b43f987f50ff2 0xfc2b780b70fca) (w 0xb43f783591ab6 0x305a062c7ed04f2 0x23dc095814f0a7a 0x9ac18f80d11c32)) (q (w 0x1fe43fa86870996 0x2dc3f2856d04f2 0x356c18a803f0ade 0xfe062834d05c2) (w 0x1b5c05385191529 0xf436b89ee814f 0xf41b880b7802a 0x197c04385730052)))) (q (q (q (w 0x137c6ad831510ce 0x612062ced1007e 0x1ca44b786ff0232 0x3c3c1b083930e4e) (w 0x8a447b812b04e6 0x21c2b98d330052 0x230401e8d5b0cbe 0x137c480852b005a)) (q (w 0xc5443380c5007e 0x31601f84df1ab6 0x197a068c15b04b1 0x15b401688c1002e) (w 0x56c10741198ade 0x6a611488f702b2 0xc7c43380c50232 0xfc26f803d062a))) (q (q (w 0x3163a88dc31ab6 0x1adc08cc3bf0505 0xf418f831510ce 0x1aa4394839284b3) (w 0xa41378f0f06c2 0x230402286d70ae6 0x219c47b812b005a 0xf4170831f062a)) (q (w 0x24046ad82591da2 0x2c8a132c03f09be 0x3c3c73981b30e52 0x65c0a28155090e) (w 0x2fc295826502a2 0xb446080451202 0xc7c18a886711ee 0x964768803d05c2))))) (q (q (q (q (w 0x5566ad803f09be 0x3c3c72686571af1 0x55428c814f0c7e 0x219c47b82591da2) (w 0xc54170831f1182 0x137c022803d005a 0x556062803f1ab6 0x14940518a171269)) (q (w 0x131c4b789630e4e 0x1354080897b0272 0x9aa12cc8ab122a 0x554481868702ae) (w 0xefc26a8693062a 0x14040abc0c51ab6 0x5546ad831f062a 0x29ec798889084cb))) (q (q (w 0x24d41ac8915103e 0x38ac3328d6084f3 0x7443e1429387de 0x3e44948011002a) (w 0x115403880e3006e 0x10dc5fc813d0276 0xa4c28185090862 0x285c3938a3f13ce)) (q (w 0x131c343826b04f2 0x1384493886d0992 0x23bc455891509b2 0x140412c88410ae2) (w 0x231418f84d5062a 0xfc0628903005a 0x55413289351ab6 0x2c945a486388023)))) (q (q (q (w 0x65c118848681f3 0x9ac00d813b99d6 0xcc448a89030d0e 0x3e449a88f7005a) (w 0x4417083150a02 0x5546ad80c5063e 0x3e608c80a28023 0x28c34985d301f9)) (q (w 0x4f6116896a8233 0x28f40388015137a 0x285c393896f0312 0x1a1c1358119034e) (w 0xb418a88c50a02 0x23bc0628d5b09aa 0x15bc42081010ada 0x22ac481803f0022))) (q (q (w 0x65e6ad831f02aa 0x4ac0a78bad15e5 0xb417088c511ee 0x7460d3856f1082) (w 0x210408080f90a02 0x554481803f0ade 0x440628197014e 0x356c18f84d51ab6)) (q (w 0x26f403184e68023 0x33e41168ab703d6 0x540528571066a 0x1a1c0ab826b007f) (w 0x1c3c0e481a51206 0x21cc6ad8315063e 0x18e0aa8011005a 0xdfc387814511ed)))))) (q (q (q (q (q (w 0xb418a82e110e6 0x3146ad831f00c6 0x8ec29f40118022 0x1c9c070875f142e) (w 0x25ec7c7896f0822 0x52031c1010a62 0x24344f5890b039a 0xd8429b803d0bea)) (q (w 0x29601688c11036 0x23dc09582730cbe 0x244c18f822910ce 0xc5448088eb107a) (w 0x15ac0158039007a 0x1402485670ad2 0x335a053c6850022 0x29a062c6d704c2))) (q (q (w 0x90479240a78ea2 0xd441c981dd0e4e 0x23040c78675049a 0xb400285950066) (w 0xf4480812911d6 0x29c2b485671222 0x14c2070c0110dae 0x267c263802715fe)) (q (w 0x15ac03780a71a32 0x159c491856911fa 0x15ac14541558022 0x138c491802b12c2) (w 0x4040aa83310ace 0x15ac07084e300de 0x9bc019406f8022 0xf401680e1800a)))) (q (q (q (w 0x3e3c00d41558ace 0x9c26484c7059a 0x5542b5802b0652 0xc5c0168567063e) (w 0x29c2b5802b0a4a 0x25420abc0110ace 0x1d2400d869503ca 0x1c0c38382cd148a)) (q (w 0x9c0c484c9098e 0xe426a8329006e 0xc7c0aa856b0056 0x79c18b802d0ace) (w 0x159c26a81570b26 0xcc2b5802b0072 0x55e0538011005a 0x229445f84c700c5))) (q (q (w 0x15a42ba815711e2 0x55408084d909c2 0x29c037831f005a 0x19bc0c440638022) (w 0x22a44618ed50652 0xac0168063124a 0x1bc18f81550202 0x18e00880a70ace)) (q (w 0x29dc0f381230f81 0x285c152872d0b26 0xdc013884b158e 0xcc2b4883b0072) (w 0x15ac428802d106e 0xc5c2b3831f0056 0x15ac41a802b0ace 0x29c03784d500c6))))) (q (q (q (q (w 0x3ef447b40638022 0xb8405f803307da 0x1b5c0168005062a 0x18c091c567063e) (w 0x18e053801100de 0x18c037c4850fe9 0x1fd42658156832f 0x15ac3f285670fee)) (q (w 0x442b480630fe6 0x440cb8123032e 0xb40504063814e 0x11427180110ad6) (w 0xca442d415780c6 0x131c34388cb004e 0x884450802d0ace 0x15a42b5802d0112))) (q (q (w 0x6942c98525008a 0x159c08d84d50072 0x6c40ab80a70022 0x6942c9845900c6) (w 0x15ac26a803900c6 0x29c0ab81230022 0x1214022411b8022 0x1fb20abc11b00c6)) (q (w 0x48c013832910b6 0x131c34384cb0ffe 0x164c2928045014e 0x135401c8063034a) (w 0x15ac3f285670fee 0x442b4811b0fe6 0x2e3400a401182ae 0x29e0af816e80c7)))) (q (q (q (w 0xcba08dc3730ce9 0x3ec2488991027e 0x244c08d881b1366 0x8c4ce81dd0032) (w 0xb40088573107a 0x240436b81291222 0x48e024803d05c2 0x2d542bc83510bc5)) (q (w 0xfcc330881b0a5a 0x77400c890b1226 0x23044888011133a 0x3a6c01e82e1005a) (w 0x1b5c09489010246 0x8dc07541238092 0x47c1cb835507aa 0x1bdc3938a2315e6))) (q (q (w 0x25bc59885290a4e 0x1fc09c86b30e0a 0x284c165893f10f6 0xb4008868115b2) (w 0x20b2075c1230202 0x6c4d980570236 0xcc4016868115b2 0x285408080eb0046)) (q (w 0x48c02480110ae6 0x184412e816a81d7 0x8e4320866308e6 0x37c3cf40038006) (w 0x99c2de8eb1078e 0x267c2b881dd0006 0x82c66f829881bf 0x52c4e58d2f1b7a))))))) (q (q (q (q (q (q (w 0x46e00a802d0dae 0x4fe16387550475 0xfcc09f811b1059 0x2b6434080df12a6) (w 0x284c2b88ebb133e 0x48c075802d0596 0x108c75c40df8092 0xb2c06f89610237)) (q (w 0x443408ad91426 0x5206fc123005a 0xb8436b899f04be 0x12407580df017e) (w 0x52c29981e081bf 0x5d419c85710dae 0x15c419c8d4f0ae2 0xf1c3cf40eb845a))) (q (q (w 0xce400184b90cd2 0x6f2001c99f0ada 0x272c0538cf108c2 0x234c43d893f045a) (w 0x1a1c4a688b9005a 0x48e48880110202 0x15b447e8003002a 0x29a001c56f109e)) (q (w 0x44001895908be 0x234c43d893f0092 0x4042b688fd005a 0x244406f856f109e) (w 0xa2407840039172 0x2d3c36b82030676 0x8b419c8d4f0672 0x256461482ba81e3)))) (q (q (q (w 0x253400a80f10246 0xc0d383590d0e 0x234c02480111172 0x213c2b688fd005a) (w 0xe48880df0ade 0xb0c54a85190415 0x5436b8035045a 0x24440018687129a)) (q (w 0x5b2001c0df0092 0x11842928edf020a 0x15f42bc82bb08aa 0x3ec4e5809b0ede) (w 0x4436b822d1406 0xb44608015005a 0x15b4475856f107a 0x62201ac03d05c2))) (q (q (w 0x89c393838312de 0x313c07d812717da 0x53c24886a7146a 0xd40d389751036) (w 0x37c2b7883d0022 0xf4170802d1182 0xc340899f0092 0x151c46540039412)) (q (w 0x282201ac02d01a6 0xe00180350396 0xc2b38049018d 0x15ac0a68044818f) (w 0xd445468dc881bf 0x63c33a8595049a 0x230433e8129025e 0x23ac485802d000a))))) (q (q (q (q (w 0x114488803d1202 0x15a42b585670dae 0x248c5e1801a81e3 0x40401589610ace) (w 0x2842b588d3109e 0xc06380f10ad6 0xef47d84105805a 0x3c434081048247)) (q (w 0xe0378003018e 0x6a2037c35115e5 0xa405b40c7802e 0xac00181830ae6) (w 0x3c6a05bc03d06e2 0x15b4068850f002e 0x60c18f8371016e 0x1a1463c8219007a))) (q (q (w 0x29200bc0030cbe 0x8a447b812b04e6 0x15cc4758039000a 0x244c01e81830006) (w 0x25d440d40a59202 0x8a447b827301a3 0x442b480291206 0x3c6489803d0006)) (q (w 0x5c07880c70149 0x1a145b8803d18f2 0x5e0c180030cbe 0x26cc014826f1035) (w 0xc7c0aa89030ae6 0x60c00180111202 0x5c408a40a5807a 0x14642148b1f0922)))) (q (q (q (w 0xc1df86550ca6 0xa063c03d05c2 0x53c068410598f2 0x31c02b810511ee) (w 0x4405285671206 0x29601e82e10306 0x60c2b980b701e1 0xc63c831f02aa)) (q (w 0x53c0688056816f 0x55448180b7018e 0x29407d8491063e 0xc008803d1182) (w 0xa052c0170306 0xa7c7ec40b7862a 0x1cc423c83970312 0x1ba063c6d71372))) (q (q (w 0x22ac19c838f0272 0x1dbc2bc89151256 0x1adc292839b018e 0x1be0018011077e) (w 0x110c06b80d90495 0x19942d183fb080e 0x31e01486d70672 0x17d44ad820d072d)) (q (w 0x1c9c22a85271446 0x22ec4b78b310d66 0x21fc4a1837b1dd6 0x60c00180110032) (w 0x19408f40d18202 0x1bdc2fa81891e0e 0x4d422a896f140e 0x29c39387290e56)))))) (q (q (q (q (q (w 0x24941ac8a1715e6 0x34443489171152 0xc06381010022 0x22ac5e1893480cb) (w 0x1bc18b8065122a 0xb2c2b980b707da 0x1a1c08081830dae 0xc00b831f014a)) (q (w 0x1be2b4819280cb 0x60c4b884cd0599 0x60c5fd801a814f 0x31c50b88a8818f) (w 0x4040c4896f0e4e 0xb9419480a701a6 0xc5c013806f03a6 0xc032802b0ad2))) (q (q (w 0x19605280170306 0x3e432a812517bd 0x6c2bc891480df 0x1d8c037805714f6) (w 0x23dc0958b1112de 0x2dc01483ed04de 0x60c00886d70ae6 0xcc4001831f014a)) (q (w 0x38400b806505c2 0x5c001831f00ca 0xc18a847c80cb 0x31e18f8002814f) (w 0xc1c2cd87670231 0x3f41cd80730546 0x29c35b850b0a1a 0x1ce00183bf018e)))) (q (q (q (w 0xc0c98315126d 0x1aac0cd40a78ada 0x19941ff8517064a 0x2068c6d70672) (w 0x62406588a510ae 0x1cc423c86f9142e 0x4040b78b310ede 0x20c104400192ea)) (q (w 0x8b40f5896b00fa 0x1e5422f8015016a 0x4c08f407d8ada 0x25bc37b813101b6) (w 0x1c9c3958137026a 0x285c2348b4d15e6 0x229447c8e7906b2 0x17d403e88f110c2))) (q (q (w 0x44068800108aa 0x29408080170006 0x4e0d3856d09fa 0x1f6038813d0029) (w 0xe4c393896f0312 0x4c45580d106b2 0x29408080170006 0x16ca009c1a70ace)) (q (w 0x166c000845507c6 0x5c36b8203055a 0x15b400a800309fa 0x442b3892b014a) (w 0x3c2422f80008107 0x4c49588f50106 0x13f400880c7014e 0x69c2b382cb0ada))))) (q (q (q (q (w 0x5c052868700e6 0xc7c053400180ca 0x3c2a009c6870006 0xccc64d86970602) (w 0x18fc4b782090ec6 0x53c0ad8b11064a 0x23dc09581590a32 0x4170801303a2)) (q (w 0x1942b38073034e 0x5c00180110dae 0x6a000c0a50202 0x166a009c1831c46) (w 0x34ca00bc5dd018a 0x19632f8001010e 0x3f04041c59503fd 0xd641c987270f76))) (q (q (w 0x20dc41e801b0662 0x32d40e988511076 0x20fc2b9802b016e 0x19418f80011ade) (w 0x1bc48940878006 0xb8419c88f70032 0x240409489030326 0xc18f86d7007a)) (q (w 0xe5c14f873c80df 0x14942bc876f0e62 0x2961df86b71372 0x2d600180110dae) (w 0x31619c80bf03fd 0x48c5a340c780ca 0x442e685f508aa 0x1f452040cb8006)))) (q (q (q (w 0x15c4bc80cb12b6 0x4405a80c70032 0x19418f80b7067a 0x15e04382cb0006) (w 0xa0c19c8789071d 0xefc35b82711372 0x1f6001831f0dae 0x1b5c28180210d75)) (q (w 0x28fc09184308043 0x31e1f98a170e4e 0x9ec1a482771a39 0x115406388ab05c2) (w 0x1b5c2e685f50df6 0x20c7d640c78006 0xd641c987270f76 0x4ec47b40839156))) (q (q (w 0x24bc041833105c2 0x24d4062892d018e 0x2dc19e805700fa 0xb2c0018065063e) (w 0x23ba02bc0870ad6 0xd640104083816a 0x279c50383ef114a 0x1d9419c86650366)) (q (w 0x23fc13e80190ec6 0x15c47780831452 0xc7c05b833d00de 0x15ac165800300ca) (w 0x2d448a4057810e 0x22a413d8d1c8107 0x1cc41cb8a17053e 0x1bec22a816f0ede)))))))) (q (q (q (q (q (w 0x1bc001831f0bea 0xb845d8406f922a 0xd841ac86f31152 0x1dbc398839306a2) (w 0x2494037891f0576 0x393c00886d70106 0x15c461856b122a 0xc7c04380b7067a)) (q (w 0x15e03280010006 0xa7c41a85c70095 0x1bcc3988397142e 0x11540b789750ede) (w 0x210427e80110bea 0xc18f883d0ace 0x1202025c56f10a2 0x54379883501d2))) (q (q (w 0xc8c1b083590f82 0x1da43988a770726 0x3ecc425816f0ede 0x29c03988510096) (w 0x210427e85b1063e 0x35bc41e8e0f0ace 0x15bc41b80030ade 0x12e032800100ae)) (q (w 0x34e202bc0b501a5 0x22c2037c04b0002 0x1cc478582cb1062 0xf43b786770d0e) (w 0xe6c14185790b36 0x441df86b70a4a 0x281c01040838006 0x1d941f9835913ce)))) (q (q (q (w 0x3ae447a88b10ec6 0x3c0476c86870a56 0x166c09480bf0b36 0x1a1c08d88b08043) (w 0x1d9429581b3007a 0x840088ed91d72 0x1b5c18a83ed0022 0xb2c76a8003063e)) (q (w 0xc541f6804b0106 0x194001831f0dae 0x12c037856b01ce 0x842b78d388043) (w 0x2142010c04b0002 0x4436b8019014a 0xfb46b788410006 0xc18f86d7016e))) (q (q (w 0x1942b68e430ad2 0x40108571106e 0x401085711a72 0xa010c7510003) (w 0x12e43985690326 0x2cf2032c1b101a5 0x164c27884ed0082 0x194152404180ce)) (q (w 0xe402585f50082 0x6944398d07035e 0xc010831f0002 0x15c4062819280cb) (w 0x69401f406f8006 0x21d201fc56b0392 0x2fc12f8145068a 0x1bc01f86d705c2))))) (q (q (q (w 0xc540c981cb00fa 0x15c4001831f01a6 0x194000856b06fe 0x15bc43940218042) (w 0x8600080210ace 0x11401a81cb0241 0x406f80010042 0xd34000c02d0042)) (q (w 0x12d418382e88043 0x8442df842d0946 0x1b5c70c85f5087a 0x2dc00185cd0002) (w 0xc010831f0ae6 0xfe02b8808806b 0xcf42c183390032 0x1fe401a8571016e))) (q (q (w 0xc7c00087f705b6 0x1fb200cc0030042 0x1adc29282830d66 0xb6c3fc87f5077e) (w 0x8418f80010fee 0x4c40440358006 0xb6c3fc87f5006a 0x2dc70c80010fee)) (q (w 0x4001831f0fca 0x20241ac87ec8027 0xce402b8393017e 0xc7c05b833d0fde) (w 0x1dbc39880030042 0x4c2b887f30576 0x1fe400c880305b6 0x1ac0110002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14966521881),(1,16644825240),(2,15101321351),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,14966521945),(9,8265145767598436368536),(10,174),(11,75264118777690105908158578),(12,72846304036472388297687192),(13,58034269075629479643529248),(15,129207717191815),(16,14966521971),(17,13893066887),(18,14161666199),(19,1058472921126355058),(20,16711803015),(21,16980386015),(22,193),(23,58034269075629479643316253),(24,123159194951713),(25,1013432524591038578),(26,71032915307050444535627928),(27,75264524642104469267742834),(28,15101321425),(29,1121523315909451977),(30,1523798),(31,4685788791992707214574572032753688),(32,41376785455722815981493806767835119761),(33,1069686582993754852333218693134),(34,704545),(35,131956496031856),(36,2031731),(37,69823694195387406358872097),(44,1135012671697158205),(46,8523409194577598709928),(49,129205234262170),(52,75566387139613603042926706),(53,1013431975841865881),(54,1085463728604979335),(57,1139533315969319026),(58,1053956124741853319),(60,9187491980680044454033),(61,86871620378763),(63,5801383230797404846343258486087702),(64,8191070525740255682695),(66,128656753508487),(68,7600923336368410181665),(70,69823694127835061282816143),(71,999886538987937856),(73,15503450227),(74,8191142586083542507659),(77,130872677081342680924151830),(79,3813531289156718643737033710862475),(80,9150449838560012861473),(81,1139547609688113266),(84,1523827),(85,105563720744993),(86,1085496714558021798),(87,711652313672458273),(88,1013430876330262673),(89,41210814262700928316155214492149743633),(91,14966759576),(92,623997346519053198425107062919),(95,124259445203058),(96,1099004767009914994),(100,2535585955985303166299219354181646),(102,96768433111182),(103,8892389113699008675954),(104,75264303281179433782059122),(105,1892416),(106,616563959642298003466169352223),(107,14228750536),(108,75566202613594179249422450),(110,9150512881256066441231),(113,1747451636638908488),(116,130307631472813),(117,614089292400851160443208851570),(118,37782879903088132489469969),(119,1769969634775760968),(122,66498779238556251163148428),(127,9187564039927510597789),(129,36272091640008665385730100),(133,1085491220153868441),(135,4503207492083601522874104759304330),(139,9224430493829963284648),(141,37782510941183410327478304),(144,126458870366295),(150,8228234247457905778832),(153,14351832620417824284678),(158,8634116660276319592590),(161,5111763977042924599603191908106354),(164,132506654990481),(165,1040427731861528690),(176,132506252378321),(178,123709622419609),(180,127005338288270),(185,14966857915),(188,9187559539076394279063),(189,15503376526),(195,15502336015),(197,15772475456),(198,14899699826),(199,102815746990194),(200,75263934305761714184126609),(201,136904701493420),(202,8191142586083542515857),(204,9298276029017134923869),(207,2398292919958622126094),(209,123705729695889),(211,138553432170620),(213,932350686586437665),(214,37782510941179012280967200),(215,864778000075456545),(219,8265145767596154560655),(221,7084252369418885275673),(223,539789010548616072404778049552),(224,1008911880117420065),(225,942144),(226,1008903634921177121),(228,1008911879848984609),(233,9187564043226246914162),(236,16644177936),(239,127004264521842),(244,15052993577442018517068),(245,8523413688831779922093),(246,8302034751047790559389),(247,87420973473808),(248,126454038454296),(250,1035949969079476321),(251,1523833),(254,14698537099),(255,1040455772562473133),(256,194621209362531),(258,94018043199622),(259,98416089710726),(260,124804368777350),(263,95117554827398),(264,132505379938511),(266,8634098645877877235881),(267,56826191963904516446953612),(269,131952066846832),(270,579425459811472525946568777825),(271,15705333875),(273,96218610016391),(277,98967791911054),(279,1040427732599824519),(281,41875550185329618828039415127968317470),(282,15503999145),(286,72543186917134474973069424),(287,109962371203209),(288,15237492543926395592746),(289,12080955534),(291,1017936123883069554),(292,98967925956747),(295,9298194960921280340000),(296,8892344075503913009312),(301,8265006123571307733025),(305,9187514493733734596722),(308,9224214303454858027162),(309,1035951069798907993),(310,770202957992124550),(311,67405658066197213686579314),(314,15503605910),(320,1121525515335147634),(322,1121528813870227632),(323,1085491219147350155),(326,1121528813870252177),(327,7600923335263932129311),(328,113810192195738),(330,9187491980133442781341),(336,123616834470152191827386402),(338,8855450586803382140958),(343,309519165923789306921090285597),(347,932341340871843987),(349,12987016787981637378080),(350,102816485367922),(352,1116980128561315974),(354,72845971850928134354640927),(356,8670960626971927199878),(359,1013431972486389905),(362,38884462676264130927647717288361721888),(365,1008911879848075288),(366,1126034062429274226),(368,12550824050),(369,12013690994),(372,1126034061355532402),(373,1523815),(374,10671480971),(375,127008761307271),(385,708177872841491411418101317646),(392,102815881175190),(395,9298194960923160199200),(397,792349332072929272575654633520),(405,98967590625448),(411,16846250098),(412,129208120270962),(414,8228058599376662290546),(416,124808731189362),(417,67706930159792552986853409),(421,123709890977992),(429,1058459723630895255),(430,940939013525403961419945697309),(431,1441220604597805088),(434,138003944464498),(435,1035949973978701963),(436,1117024664487215270),(438,16980361330),(443,123709890822301),(444,8633913994994620162220),(446,8191345281052122964082),(447,1008911880117485601),(450,9298023808194401697969),(452,1126029114627186827),(454,810745251450986638),(456,226503757791264),(458,792354167776081625900378226718),(460,5111761502069281994993905250607162),(463,72845971774368041208586385),(469,138005152817266),(473,11342585998),(475,16980598898),(476,13892722831),(479,139104933027954),(481,1080969475833340048),(482,15436562490),(485,810744151738220686),(502,9224353920541133176946),(506,1013430876665798801),(507,16980385906),(508,827043686533867342118183862342),(519,117112149532786),(523,29319808829428677921341469),(526,619045283613871370710948315250),(530,9224214308952885944459),(534,136905641074802),(537,136352327688256),(538,9187564043223227007144),(549,14899961970),(550,6973711529761297465501),(553,116562259992721),(556,123709890478110),(558,124258908332146),(567,96723363809126563359186976),(568,34155991763780352463994912),(569,98967590600871),(571,8671005664617535496397),(575,76473745587108476802629746),(579,102815478497394),(584,102814673191026),(589,74962034730097053971595398),(591,9335133493865563725938),(595,9187564043226247241842),(596,1058473471284658290),(598,4427745561524495343667),(600,5111761502069282085085691826634816),(601,810745251450986635),(615,309521583996838996413585424416),(627,579424551788798115483334361226),(642,123705729720467),(665,9224389970229476868210),(672,136352327458880),(673,12550774955),(684,596754805238559823592804253838),(686,1103511113872875695),(687,9335178533706839466141),(689,71032730835097308901007530),(690,76170628670473784838586524),(704,1126024165952209010),(715,129203757637771),(716,15772401778),(717,15705358563),(719,8191291231262410662027),(721,1121523315976560841),(732,1044962122311278798),(738,4746653366775988855512702708203654),(739,76171514199766513923522731),(740,1040455772562382982),(747,1040434330005061779),(757,1139547610090717298),(759,11812520078),(762,1121528813870252205),(765,75566387144096308929093802),(775,8560329691678129905809),(783,999887088877969543),(785,76171514199766513923891408),(787,2031680),(788,14698143858),(790,842266599142613106),(791,103366643761266),(800,8671010159418250674290),(801,932341340871843994),(804,1126036811208368242),(808,9187537021625127215218),(813,11812552870),(814,11409866894),(815,1884275),(818,1058472919582482546),(820,124259511984242),(821,74962293205176722878677106),(824,9298212941231439978587),(828,102815746965618),(829,1135043461982617780),(836,1837534626316075094),(838,9335174021863693779058),(847,1058473471284396146),(849,9187564045425672847533),(850,2072827),(851,103366643630194),(853,9224493557421100908658),(857,29319845736439718850330655),(859,1139547609687761010),(878,8486502186836680622214),(879,1040455770481967239),(883,999886538987954321),(886,127005539819543),(890,1013428676904345745),(891,3449113),(893,1121528813870096557),(894,15435980864),(902,999913480378474635),(903,67706930258886040453578785),(907,9224457533572756660429),(908,123705729663121),(909,15503999174),(910,3383611),(920,3547457),(921,3219811),(922,15503540366),(923,1765477032278147158),(925,3219787),(930,932341891634405515),(936,942113),(941,9150593972440188772385),(953,1035908187906162790),(959,2974017),(965,1080944184179867760),(976,3579064710499651502097),(977,136905372598441),(978,579425459663898567308504809606),(980,11585118278274758623261),(985,1878069771338743868),(989,3383659),(1012,684627416971264024),(1042,8486484144393913065499),(1066,1121528814205984976),(1068,837768498281513018),(1070,864771402066083904),(1077,981864992377716826),(1079,1008886590141939808),(1081,1008911880251703329),(1086,34156139261156903793066016),(1096,12765561280206010277917),(1107,9224358427989453955211),(1138,7637758287067730985106),(1172,1080987069696835665),(1180,129205167079578),(1181,70730351783723065270190218),(1205,8633913992245639692430),(1207,3383583),(1209,927828394523099279),(1210,563003285641371677),(1213,10551947470165694996502),(1218,12986944725439260139551),(1219,9150593972440189042721),(1231,2031846),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1235,127008761045097),(1236,1008911880251637793),(1246,1058442131310518414),(1252,19647258394216945615552526),(1254,37782916796570231252451357),(1255,1085491219751624864),(1256,15503589518),(1260,3514721),(1263,8855301933380122583070),(1267,3383643),(1270,1134987379708313724),(1274,127005405601962),(1278,16913465468),(1281,127005539819670),(1283,3416445),(1284,16644833376),(1289,16644522042),(1290,16644292638),(1291,1441220604597854240),(1292,8191142586633432547467),(1296,96218610016398),(1299,82473171107974),(1302,113810125045910),(1309,16779059407),(1311,3383631),(1313,29319698112943135964528654),(1325,127005338452110),(1331,8892344067255361183910),(1332,2398292919958622093326),(1333,127008761233583),(1334,999886538987937927),(1335,8670987641972487217325),(1336,37782916774043986778521632),(1339,3481969),(1341,1135030266030686301),(1342,1126029113016426669),(1344,1080987070167130256),(1347,8265145761001031032979),(1352,132502896582795),(1356,571981194188769816107741872154),(1360,8633913992245169733770),(1365,72846488503903778604712080),(1371,103915594293390),(1374,1085497268072161446),(1379,8855491084563197567006),(1380,13577366650333239574576),(1387,8855274878243026100282),(1388,16644784218),(1391,14899962043),(1394,911200040096166688525549699102),(1398,999886538987937931),(1408,13892837519),(1411,23879015370781403396653070),(1414,136355213721630),(1419,309504657042854804172140847118),(1428,1121528813870252208),(1432,29319698112917294823981078),(1433,29319698112917294823981070),(1434,9298244509318241714317),(1435,435807790716356108556700885127),(1437,113809252540446),(1442,8191142586083274047633),(1447,132506655146153),(1449,8191142586633432547473),(1453,10552217703737335218207),(1456,75566571647587286204924108),(1468,136904701657257),(1473,1040428282691068039),(1476,1121530463808970968),(1484,76171551088751611135893706),(1487,9298167939323516395550),(1498,981886983818403975),(1505,37782289463144990367801366),(1513,13577366650333239771216),(1519,119861331779730),(1527,14020088509751939129436),(1536,15772401883),(1540,1085463728604979342),(1541,1044962122311000233),(1542,127008761258150),(1543,1085495065290580110),(1547,29319845686869884500394006),(1550,1013423729169260689),(1553,9298244509318174744777),(1558,29319845736440270149992480),(1564,13892706443),(1569,11806479192865622065184),(1576,9335178530961013186717),(1577,16980467934),(1585,8265082710607321956496),(1586,9298244509318174679241),(1587,9298023808193931911324),(1588,8633913992245169840270),(1589,309519165923712737481087778833),(1597,594278926894230729243063615630),(1600,1121528813870399654),(1604,139103993340111),(1620,8191142586633432514695),(1621,8191142586633432539271),(1625,9224218816400871252141),(1631,97868280176775),(1636,8892118868581690892434),(1639,1040455772562309254),(1647,121510666330258),(1648,999890387480076435),(1650,1139539913509036205),(1656,8633913992795529773222),(1657,12322906976431257542726),(1667,864778000343957537),(1673,6457072074813548388382),(1674,15571149026),(1677,1085466478122352670),(1682,1008923428546789520),(1685,12987016787981905813536),(1687,128655344132265),(1689,10604142622),(1692,15436333086),(1695,12765628834750780792858),(1705,1117015863091470423),(1709,136354475475033),(1715,96768768655499),(1719,1058472916629209118),(1736,1117015865373171770),(1738,309519165923789313519502458912),(1739,999887088878067859),(1740,2535581004225145997741678519263246),(1749,8191142586633432572043),(1752,788217356098846858),(1756,76171551088751605766504582),(1760,5276061565447137648662),(1774,124806650757288),(1785,85222285762590),(1788,1040427732599791755),(1795,76171551088751611135533226),(1801,16711966892),(1820,837756402310529047),(1828,1040455772562309263),(1851,6973711525362110013470),(1855,69823805015482679726301350),(1856,136354878177310),(1875,1008911880251736097),(1884,12987070831177367224352),(1885,16644685902),(1897,136351522848936),(1898,15436824666),(1900,16913318012),(1902,16644276252),(1903,16644964464),(1909,9298140900131283918875),(1920,15705358442),(1924,16108011632),(1925,15436316700),(1932,9298240005718076661856),(1939,9150666051479267565736),(1944,190769629986848),(1951,4543809454630313301892351223070870),(1954,8265069192108837552161),(1966,4462655056206179551408873255616652),(1972,309519165923708233881460408337),(1973,702645114417717281),(1974,80273879416966),(1982,11812552846),(1984,72846414644858892733243558),(1985,1053944578527314058),(1986,11812520075),(1988,15704998057),(1992,16174686381),(1993,1121528812595183789),(1994,16174686353),(1995,15237492540627860709402),(1996,10671497359),(1999,10671480967),(2002,264946977058585738679398121486),(2004,1892519),(2005,8855419053355559501905),(2006,109412398870107956041179215),(2008,15571148998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1334616852b007d 0xd440083f319e6 0xaec19e8763147e 0x15c43f980b708be) (w 0x4400c88030026 0x1fdc16d87f90fea 0xc010831f0002 0x4e00087f503e2)) (q (w 0x285c3f6814f0d4d 0x25d43b787e30e62 0x17d437d8455130a 0xb6c3f787f90022) (w 0x64c000856f0fca 0xc01080130ada 0x5465987ec8033 0x2b241a88359053e))) (q (q (w 0x1da43988a770726 0x200c22f82bb0ede 0x200403988090032 0x4436b819301a2) (w 0xb6c3f787f90006 0x4c2b687f30042 0x43fa81f10002 0x35400d4011805a)) (q (w 0x20243fb87f50006 0x159c2b587e50056 0x4e00087ef0022 0x1eec32b87b117dd) (w 0x16542e98fad0d3a 0x15fc03483771006 0x12c02081d30a4a 0x200400981a5035e)))) (q (q (q (w 0x15ac01c86d7004e 0x1fcc01588090fee 0x8418f80330ad2 0xc00885670002) (w 0xb400087f503e2 0x124001c3210003 0x4e11a8f268023 0x666728e070ac5)) (q (w 0x8653e8447156d 0x6636b82570031 0xd62b480050b91 0xfe0038473199d) (w 0x2003c007199d 0x14b435940418626 0x282445c8923105a 0x4190803d0d02))) (q (q (w 0x15e19380008097 0x17d42e68441181d 0x1a618e800080cb 0x1be36b80e918a1) (w 0x664037831d1da5 0x282456c86b30a4a 0x400a80410d02 0x41908a13007a)) (q (w 0x1f6025899f00e7 0x1acc29286b7062d 0x1b5c18f83ed007a 0x1cc03e83c5062a) (w 0xf409080110096 0x1cc76a804b00e6 0x91473f404b8096 0x641f682251816))))) (q (q (q (q (w 0x6600886d70672 0x1b5c02b806507d9 0x114a032c011063e 0x1ce061859b01b2) (w 0x1f6025875b0079 0x15c00c813d07d9 0x15cc00a86d700ca 0xc7c02589a9036e)) (q (w 0x1ca00cc01100fa 0x2cdc03389bd0e8a 0xc541c683ed0536 0x6dc03e831f0032) (w 0x12c0d280ab1352 0x15cc00080150dae 0xb40018a150022 0x52c66483ec8033))) (q (q (w 0x1b5c116804100d2 0x12e00a80190022 0x139c6b3808d0455 0x3ac116814b06d2) (w 0x5402580410022 0x66001899f0032 0x17ec08480910409 0xb8401184870456)) (q (w 0x1b5c1168041017e 0x642b980110002 0x5443164023802a 0xfb4129822f041e) (w 0x1a436b84250022 0x8c00c80150082 0xba401283108047 0x91c15e859b0aba)))) (q (q (q (w 0x4400086d70432 0x18bc010859a8097 0x94c00886d7017e 0x12c00886d707da) (w 0x12e011899e8043 0x32fc33c81510411 0x4400080bf05c2 0x54010857280af)) (q (w 0x109402b40218032 0x5c1f682530042 0x4436b804b063e 0x5e0118019002a) (w 0x4419c81eb007d 0x6600b856d002a 0x83c24d82e31405 0xde46b389f50043))) (q (q (w 0x8b400882b900da 0x27d45c180208047 0x3c9c6ee82ab1ace 0x86008822d0046) (w 0x82011cddd007d 0x409680150032 0x41908041002e 0x88c3208cf0807f)) (q (w 0x4410982250562 0xfc00b856d002a 0xfe00b8001025a 0x22e44278b170fbd) (w 0x148409586810097 0x27465f82d30682 0x359c2a78c63034e 0x2aac31d8abd0abe)))))) (q (q (q (q (q (w 0x15bc00886d7055a 0x15b40f580d3007a 0x25ac03880e9002e 0x15e0008015045a) (w 0x5c00a855100dd 0x254c63587de80cb 0x69c34088b912b2 0x26a402b892900ca)) (q (w 0x15bc00a80d30042 0x5c2b68023007a 0xc01f80410032 0x4190899f00d2) (w 0x117428c86788033 0x8e0088209040a 0x8c0848a870921 0x1b5c17088a7197e))) (q (q (w 0x15b400080150022 0x13445214017802e 0x5c00c40238996 0xc7402e4017805a) (w 0x6602080170002 0x2b6450981390095 0x5c2b585670d02 0x19ec17482d3007a)) (q (w 0x5dc0be80f319be 0x13402a8d6704fe 0x25ac0388973013a 0x15a42b589fd0032) (w 0x9c000803303c6 0x4436b802b0ace 0x34c1168017000a 0x5c2b58a150082)))) (q (q (q (w 0x8415882148033 0xd402080190043 0x4400b8567004e 0xc5c0008321002a) (w 0x5c01585670ad6 0xc741374019805a 0x159c0088001000a 0xcc00c8005802e)) (q (w 0x640b98011002e 0x159c01380208033 0x10400b80350022 0x6406981b503b2) (w 0x267c00a80010642 0x5c01980050006 0x15ac50a80038022 0x188c1524005802e))) (q (q (w 0xac0088567004e 0x13d42c9856b0006 0x5c01c8001000a 0xc69c8019034a) (w 0x601680170ad6 0xe0388c0901b9 0x29ac1f983bd160d 0x2582002c21f12a6)) (q (w 0xc0028c530192 0x409c842f045a 0x24cc4c388b9002a 0x60c33e84331246) (w 0x46000836c800b 0x166200bc1391425 0xc7d240198002 0x7dc21789530332))))) (q (q (q (q (w 0x4400b822d0032 0x112001c015000a 0x2b640c180030eb6 0x2f0c07d8a988007) (w 0x34c0a1800586b2 0x10bc00881390306 0xc0248a13002a 0x156c6328376802f)) (q (w 0x2ac246858f0b22 0x9c00b81a5058a 0x400181830092 0x4e4002400395b2) (w 0x5e0008c52800b 0x24d4010c0050029 0x4024836c8057 0xd601088fe8067))) (q (q (w 0xcc00188a5117e 0x14cc33281168073 0xcdc19c8009080e 0xf042e784a8807f) (w 0x19ac171858101ae 0x2d3c1778717007e 0x81a01fc339066e 0xa7c5018d6705c6)) (q (w 0x1cc404d839701f6 0x364475c4041845a 0x3704550404b9156 0x47c0859f053e) (w 0x21641898e3908f6 0x1dbc0258c2314ce 0x8b403a8d2f0082 0x228400a88bb0306)))) (q (q (q (w 0x1240198039007e 0x34c00289fc8073 0x2b640198039002a 0x3d14085828e8067) (w 0xe600081830112 0xe40c181490589 0xe00080030066 0x1c44b78b5b02d1)) (q (w 0x4e41cb819f0e4e 0xe600086d88067 0x3b7a01fc2cf0141 0x7a434440418006) (w 0xe4c1a983910542 0x2cc44b785290e4e 0x4e42d8897b182e 0x1c40b4404b88be))) (q (q (w 0x3ec01e8023002a 0x23f4499845f0096 0x284c0fb893f10f6 0x8e020804915b2) (w 0x8c00283f713f9 0x1600a8a130092 0x8e03880fb02d1 0x62002c00515b1)) (q (w 0xa9c01940418092 0x14404f807a809b 0x5a414d8aa100b6 0x1343ef808b14b6) (w 0x20b41a88183045a 0x25bc393839306ae 0x61c4d1404d802a 0x284c499804d00fe))))))) (q (q (q (q (q (q (w 0x60c00180051dbe 0x28ea001c1f70082 0x1061ac8961076e 0x1c407d81691139) (w 0x1c9c4b789a112f6 0x284c0fb80410726 0x2b6400280490006 0x1604b823c8007)) (q (w 0x762001c00301a5 0x1143408a09007e 0x6d40dc81830156 0xbec10b403f8002) (w 0x12cc02d806100f6 0xa6c5508a5b02d2 0xfc0014041845a 0x540458040807f))) (q (q (w 0x1502020c1a51352 0xe0018045007e 0x15ea01fc0011801 0x52022c4570a76) (w 0x16c6fc404d8026 0x54009801f0412 0x296c02f8aa08027 0x13610f804c803f)) (q (w 0xa020c0411d4d 0xe00080490896 0x6ba02bc0010895 0x40d2806b0162) (w 0x54000821c80bb 0x196000810a80c3 0x1e82001c003133d 0x24d447f87e11dd6)))) (q (q (q (w 0x2de4306847280cf 0xcdc34f80cf16c2 0x1a62e682810672 0x1eca01bc7a3006d) (w 0x6043948a7b00b2 0x1ae17d82fd0636 0x7e403587a30869 0xa7c59a86230bea)) (q (w 0x1a442a86031652 0x1b62035c5cd0022 0xcb421a406d8756 0x1354033806b064e) (w 0x440c185f5006e 0x1b42dc40378006 0x2a401b85cd1712 0x22ca035c0010006))) (q (q (w 0x1f1c45488a501da 0xa14398829f1886 0x19c4c280d70ede 0xb5403584d518ca) (w 0x4401b84551a4a 0xc05480690306 0xdc1468002806f 0x1a615f819280cf)) (q (w 0x122c034860f0029 0xc2e6803700ce 0x435286d8806f 0x22ac015891480cf) (w 0x1a6010895a8057 0x8e59880231665 0xd2035cad71149 0x3eac035806908be))))) (q (q (q (q (w 0x11c44d38014806b 0xd7c45982a10672 0x80439887bb1f5a 0x15ec399876f0ec6) (w 0x14ac00d87370d12 0x215c45d88a5116a 0xc3458183115a 0x8c00a406b8b62)) (q (w 0x21fc025803d0996 0x4e401088ff1286 0xc345806b00d2 0xf5c5e983f88047) (w 0x12e39d80ef079e 0x1dc07181330309 0x1cdc02184db0996 0x15ec02285390096))) (q (q (w 0x28fc53b89d9130a 0x1cb4397873112de 0x247c1ac83930e4e 0x21a448b88ed124a) (w 0xac01a80231152 0x2a400885b10d16 0xc5a011c003006e 0x8c32f80110306)) (q (w 0x26f451083ca8047 0xd6175892a8057 0x8c01bc0a900ad 0x17ac00b859a8047) (w 0xadc0878c688087 0x5400086430132 0x5404c8558808b 0x1a600085908097)))) (q (q (q (w 0x163a035c0010b19 0x4227406d8002 0x1ce00081a080df 0x63203ac0010339) (w 0x423b40778002 0x1fe00081ec80fb 0x32aa041c00106f9 0x42b240878002)) (q (w 0x22e0008ce08113 0x365a046c0010db9 0x463d40918002 0x2660008aec812f) (w 0x7d204dc0010c3d 0x450c409f8002 0x296000870c8143 0x3cfa053c0010dcd))) (q (q (w 0x45a940b18002 0x2de000893a816b 0x64205fc00115bd 0x41b340c38002) (w 0x31e0008b44818b 0x29b203cc00100f1 0x41cf40c98002 0x33e0008daa8197)) (q (w 0x942068c0010b89 0x407f40d58002 0x256000809481b3 0x202047c001011d) (w 0x40ca40818002 0x60008ca881b7 0x246c4128d3f128d 0x209c3d4891c81bb)))))) (q (q (q (q (q (w 0x95400a40df92aa 0x38e537801481c3 0x52043c0870029 0x307400a40e79992) (w 0x3ae6d8801481d3 0x52076c7a50029 0x28400a40ef8ca2 0x3c654880148143)) (q (w 0x52058c0b10029 0xf2c00a40b5816a 0x3e6226801481e7 0x5207ec6df0029) (w 0x31c00a40ff86f2 0x4061ad8014818f 0x52082c8e50029 0x32c00a41099a26))) (q (q (w 0x42e27380148197 0x52067c0cf0029 0x2b400a410f8bae 0x25604a8014815b) (w 0x5208ac6ed0029 0x31a400a41178e8a 0x47e67880148233 0x5206dc0db0029)) (q (w 0x1400a40018002 0xae0158014800b 0x5200fc01f0029 0x41c03a40158066) (w 0x1d612d8f6c8067 0x704019c1410065 0x2e45cc82c8820f 0x1e205cc6ad0806)))) (q (q (q (w 0xa5402e412183ce 0x75c065405d834a 0x21c01987728197 0x32c1bf4033839e) (w 0x8c41a40878382 0x28b2065c02d1142 0x8cc420412382a6 0x3e443514125805a)) (q (w 0x17602e81aa824f 0x35a094c40f0d55 0x36e4094841d01c6 0xcdc07782ef0712) (w 0x2e619c85a30172 0x35e42883590729 0x69412d81070391 0x51c06d40e39f32))) (q (q (w 0x2c0408c8a2c81b7 0xce04a8032820f 0x35204ac1d501b1 0x210206ac48d1f2a) (w 0xb4001884f00c2 0xb40018b0c80c3 0x2c04080817a8253 0x1344cf8129025b)) (q (w 0xc50a4129933e 0x90a098c02d025f 0x29414880bb0786 0x1cd47c181190bde) (w 0x640988b011f52 0x4a6016899f0252 0x7f407581231ed9 0x197c00c41239602))))) (q (q (q (q (w 0x7f43348f6c8267 0x3fe08b80fe826b 0x27b44378d99001d 0xee4038800510d6) (w 0x15c18b40059872 0x3d72007c65f0022 0x3040fd842d0ac2 0x1974012810d061a)) (q (w 0xff451683850492 0x28407f805f00a6 0x2340768009018a 0x440918019062a) (w 0x197c0078b010052 0x1ea004c129005a 0x5ec7c180258642 0x22a203dcfa900a7))) (q (q (w 0x6e01688bb0036 0x447d480b900a5 0x14e09480a90012 0x6244b7872708dd) (w 0x14171827501f6 0x14c03883b9024a 0xf406980290036 0x4a4054801100ae)) (q (w 0xe140bf40058012 0xf0c04b81fb01ee 0x29402880bb1502 0x17bc7c1801f0522) (w 0xc840ef81190cba 0x4405c80051602 0x4a400480a91f52 0xc4c0154005805a)))) (q (q (q (w 0x264d488730772 0x38c015c10100e5 0x69401680098012 0x3140504053800a) (w 0x2da039c1a5008a 0x71408b8f7d01a2 0x1d4409a831501e6 0x166c4d483b90766)) (q (w 0xb4029899f00e6 0x22029c0050062 0xb40208009834a 0x25e08c82908083) (w 0x3ea4004804101c6 0xb400281a500a6 0x260018e80800b 0x1972015cb010055))) (q (q (w 0x31402f8a2d0616 0x2c04091808d01da 0x14e0998085001e 0x14c039805d0011) (w 0x26002802d0266 0x322409886850171 0x4b40048005007a 0xee42f7405f8012)) (q (w 0xd64267829f13be 0x1341fb8851158e 0xc42788351096 0x34c7d48005005a) (w 0x1a2026c05f0012 0xc8434d807f03e6 0x1c6c68a83b9087e 0x17c016821f00f6)))))))) (q (q (q (q (q (q (q (w 0x24002804d0076 0x1f84153801480d3 0x56069895b124a 0xb8c15381151391) (w 0xd6448f886b0fa2 0x5606980150042 0x1f9426a82f10239 0x3ec35c807f0206)) (q (w 0x11ac405852f0642 0x281c37b845508ce 0xbc1ac8a7104ea 0xb8c394872b18d6) (w 0x277c41f88510c0a 0x212c59d80d70f82 0xee461c80151092 0xfdc00d807b00e2))) (q (q (w 0xec01e806900ae 0x14016804d0d16 0x17c042800901a6 0x3a47c482d0802b) (w 0x3e0c2f7801f01c2 0x17c00a8b010cba 0x24002802d1f52 0xb402e812e802b)) (q (w 0x25a002c015000a 0x17c002801b9602 0x2400a81a51f52 0x2c7c880fe800b) (w 0x98a004c00501e2 0x1e8c006400b881e 0xb8c00582111f26 0x49c10f400b862a)))) (q (q (q (w 0xc5418f8c81086a 0x14c7d480050092 0x27642bc8a08801b 0xe5c07a872f0a4a) (w 0x84417d8d5b0096 0x144148810d053e 0x1bc1218f83050e 0x46408385ef003e)) (q (w 0x640988b010cba 0x14c0068fa901a6 0x10fc2fa400d800a 0x32047098fb10486) (w 0x3ea400685cd062a 0x2102006c00500a6 0x2ba00ac031013e 0x3544e7807d02ca))) (q (q (w 0x213c41b801508f6 0x1b200ac1a50056 0x18400fc47b08b2 0x694002801500e6) (w 0x560168003001a 0x102010c7510019 0xb400181a5003e 0x6c002800d002a)) (q (w 0x69400a80191f52 0xd0a00ac021001a 0x11402e80410016 0xa400c83150012) (w 0x340d28021002a 0x2ed2002c02d000a 0x2608980810192 0x7244378099103d))))) (q (q (q (q (w 0x2f7c66f80a28017 0x1aec24c84ac801b 0x247406f86711122 0x6e0c586fc802b) (w 0x2764695803f173d 0x21441ac83930e5e 0x8c41d884b1082 0x5c002802d0196)) (q (w 0x34ca00dc0190036 0xb400281c30046 0x8617588ca803f 0xae016802981a6) (w 0x1401680230051 0x4244e88d388053 0x14945cf829f0106 0x365443e880b0f82))) (q (q (w 0x2b1c1ac82af18d6 0x212422f801110a2 0x20dc41d884b1082 0x6c0168029106a) (w 0x31a00dc01f000a 0xbb4513401f821a 0x1d8a014c17b1f3e 0x2b6415d89530482)) (q (w 0x3922018cebb0d02 0x3ea40bd827506ca 0x1cd412680308077 0x333c6a982ed0b2a) (w 0xec089810d0582 0x3ea40ef803900ae 0x6c002899f0032 0x2c2018c0a9007a)))) (q (q (q (w 0xc7c23f85510a2a 0x39400683090642 0xc54021859b05ba 0x361db8017077e) (w 0x1f5a00bc0a90031 0x27346358f0b01b6 0x22c447a860508be 0x143438f011db2)) (q (w 0xc4006803d0056 0x5c016801b0152 0xd642958d94807f 0x3b6476a88b111ea) (w 0x5c01f86871e02 0x3401e802b000a 0xb400d80a90062 0x7fc3248006801b))) (q (q (w 0x1419c80ef066e 0x38470940079f52 0x333c08582ed0e6a 0x1c00bc0290226) (w 0xc40068fa903be 0x1e054801b000a 0x1c784400d9dbe 0x1cd407081928063)) (q (w 0xa4089878b05da 0x86c002800d0062 0xd4003c0070036 0x310c3bf85e8801b) (w 0x93400889351e32 0x24b42ca8735053e 0x190466782ed1f0a 0x3ea4014811310de)))))) (q (q (q (q (q (w 0xb446288ab03be 0x2a4003801b000a 0x197c02b4007801a 0x6e24f868c801b) (w 0xc00c859b049e 0x3417588471162 0xe32f8007005a 0xb04000c1130001)) (q (w 0xc60ea8505019e 0x6a01acf69037d 0x33200dc0190b36 0x16c04480bd047e) (w 0x68c0ed801f009e 0xbac3b9403f85da 0x75428280cf0002 0x141cc84b08083))) (q (q (w 0xd7476c4043805a 0x10c76a8f011e16 0x1ca438e89e7140e 0x58c0d183930e4e) (w 0x10400d84b100b2 0xb40028003001a 0x1c4cf865f0032 0xfe124803e8087)) (q (w 0x1a1c47a80351e11 0xfc01e8f011db2 0xf1401684b1062a 0xc02080050036) (w 0x197c006899f0032 0xd447a403f800e 0x3c0476c87190d0e 0x10c0888047007a)))) (q (q (q (w 0x6c25883c5007e 0xc002802d0082 0x267c32f8019001a 0x4c08c4003800e) (w 0x1c640d18f990222 0x360018fa9000e 0xb409086a500b1 0x2ca009c0070072)) (q (w 0x7644fe868108c6 0x4401e8ebb1426 0x34c00680490032 0x3b7c0988003000a) (w 0x20fc017880a801b 0x3ec03881890606 0x25bc01e803b00f6 0x48400983930e4e))) (q (q (w 0xe40698005005a 0xfdc00680570032 0x4e00380030152 0x1ec00e80250139) (w 0x2a400c80130076 0x3400180050072 0x1bd41a5806a8027 0xd2c1fa401b83b6)) (q (w 0x6e00d84ed09e2 0x147d481df002d 0x1c0548037004e 0xe009800d0006) (w 0x2d439a826d06fd 0x69404d80e3003e 0x29c04c82c0800f 0x267c0168006801b))))) (q (q (q (q (w 0x462003c0030262 0x3ea47cc80eb0b2e 0x1c009c7190346 0xa2003c99f0262) (w 0x7240488017821a 0xc0d2802d0382 0x76003899f0262 0xc404580171ed5)) (q (w 0x5e0d28fa901a6 0x4c44cf8007003a 0xc8468340078006 0xc840d7401d80f2) (w 0x7e0018007005a 0xb4012c32110e5 0x7c00e80070006 0xc00381a5005a))) (q (q (w 0x23c0e5800a803b 0xb6c1bf8167014e 0x2e0d2809b0642 0xb400583210391) (w 0x7e3a880028017 0x9e21686990185 0x1c640bc83090181 0x2c00d801f004e)) (q (w 0xc0d28007003a 0x1c00e800b0026 0x10400540138006 0x6e0018007003a) (w 0x4067820f0325 0x2c00285050036 0xc0d28007003a 0x3dac0dd87ee8037)))) (q (q (q (w 0x1c00983210036 0x8a001c003005a 0x3772003c005005a 0x3ea418f821f015a) (w 0x34a009cd15062a 0x4a003c00f000e 0x3c09880030b9a 0x1e8c18a84348027)) (q (w 0xc253816103a6 0x3c00380130262 0x442e3865a800f 0xc546b78fa91a36) (w 0xc00780070026 0x36401240078262 0x4c400381a50156 0x1fa2003c003005a))) (q (q (w 0x21740f78065038e 0x2440678f6d00ea 0x1c0008003005a 0xb40434001834a) (w 0x600080070006 0x32007c0a90021 0x6b2004c0070012 0x2b6450981d908c2)) (q (w 0x34c5048ebb13fa 0x267c0548011000a 0x3b72004c0370012 0x2b645098d5b082e) (w 0x47c504810d053e 0x3ea400c802901ce 0xc05481df01a6 0x267c01b8009000e))))))) (q (q (q (q (q (w 0x52004c0070062 0x279c503868106ba 0x2b645098edd0e3a 0x1c9c394803d13fa) (w 0x189c31480190726 0x2a4008800900b2 0x4004c02d000e 0x35400b899e8003)) (q (w 0x240038001034a 0x39c0c940018006 0x2a400281df1f52 0x2600180070002) (w 0x24ac019826b0235 0x244588ed51db2 0x2c008803d0d0e 0x2a400380370056))) (q (q (w 0x3cc406e400d8002 0xf434388f51162 0x29ec015800b000a 0xb4006800f00b2) (w 0x40548019006e 0x82004c009000e 0x14dc7cb400b805a 0x3c2c39388f5104a)) (q (w 0xe4c1758ed51e02 0x64016809500b2 0x241fb8ed9000a 0x2a4314800b078a) (w 0x1600380030002 0x140d280d51ed5 0xc8400480950016 0x1600080070006)))) (q (q (q (w 0xc7c00281d30869 0xc0548001062a 0xe35780018012 0x2002c3470001) (w 0xdbc00040078a86 0x2e03b80008013 0x2006c2690001 0x19e4000400f9cee)) (q (w 0x4e03180008023 0x200ac9390001 0x3e40004017817e 0x6e08780008033) (w 0xcaa000c18f0001 0x1e18f8007062a 0xb4200ec65f0015 0x2a00cc0190012))) (q (q (w 0x34633401f8092 0xb400180150026 0xc3c08283c88007 0x1c6c07e800d8036) (w 0x196c001821f181a 0x1c0088067063e 0x4e00e801f1f52 0x3c090870f1391)) (q (w 0x141a880090032 0xb400980fb0612 0xa7c038832101a6 0x90c003831f0cb6) (w 0x7400f8fa9062a 0x29a407d800c800b 0xe5c3968a7715ca 0x30342e180051a0e))))) (q (q (q (w 0x87c07e871b1a2a 0xb403380110006 0x1c4190831f01a6 0x90c003865b053e) (w 0x747d4801f062a 0x1c40cf8d328007 0x21cc09080ae800b 0x34c0168001000a)) (q (w 0x1c32d829f0642 0xc5412180030256 0x600e8fa9003e 0x37cc00d801702b9) (w 0x1540008d07033e 0x34c01680030256 0x196c14f80710642 0x7c18a8243000e))) (q (w 0x10d2000c01d1f52 0x1c32d80011f22 0x7c7d4831f062a 0x2c00e8093003a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h91 h92 h95 h97 h107 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3935,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z840 1) 18),Z1888,(R Z2752 u119 119)⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,(R u82 Z1114 82),Z2051,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z519,(R Z4114 u107 107),Z519,Z519⟩,(R u82 Z1331 82),Z2294,Z3460⟩,⟨Z723,Z1546,Z2463,Z3803⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z948 91),(R u98 Z1937 98),Z2802⟩,⟨⟨Z351,Z4050,Z351,Z351⟩,Z1197,Z2100,(R u127 Z3152 127)⟩,⟨⟨(R Z591 u28 28),Z4130,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u92 (R u91 Z1430 91) 92),Z2327,Z3595⟩,⟨(R Z775 u95 95),(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3854⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3972,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1000 82),Z1993,Z2912⟩,⟨⟨Z402,(R Z4068 u107 107),Z402,Z402⟩,Z1225,(R u98 Z2160 98),Z3211⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,Z1481,Z2356,Z3661⟩,⟨Z791,Z1778,(R (R Z2646 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨Z275,Z3993,Z275,Z275⟩,Z1064,Z2020,Z2989⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1274 91),Z2232,Z3321⟩,⟨⟨Z668,Z4167,Z668,Z668⟩,Z1516,Z2376,Z3756⟩,⟨Z815,(R u98 Z1836 98),Z2699,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z866 65) 82),Z1898,Z2781⟩,⟨⟨Z335,(R Z4022 u23 23),Z335,Z335⟩,(R u82 Z1121 82),Z2055,(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨(R u91 Z541 91),(R Z4118 u107 107),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u92 (R u91 Z1370 91) 92),(R (R Z2302 u47 47) u61 61),Z3465⟩,⟨(R (R Z749 u31 31) u47 47),Z1550,Z2470,Z3816⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,Z953,(R u98 Z1944 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z378,Z4055,Z378,Z378⟩,Z1210,(R (R Z2116 u97 97) u107 107),(R u127 Z3162 127)⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,(R u92 Z1437 92),Z2331,Z3615⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u92 (R u82 Z1011 82) 92),Z2002,Z2956⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,Z1229,(R u59 Z2178 59),Z3222⟩,⟨⟨Z650,Z4154,Z650,Z650⟩,(R Z1495 u95 95),Z2361,Z3684⟩,⟨Z795,(R (R Z1794 u97 97) u107 107),Z2665,Z3903⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,Z1071,Z2028,Z2997⟩,⟨⟨(R Z484 u2 2),Z4101,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2241,Z3337⟩,⟨Z694,Z1530,(R u127 Z2416 127),Z3761⟩,⟨Z819,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3943 u23 23),Z88,Z88⟩,(R u82 Z903 82),(R u34 Z1910 34),Z2788⟩,⟨⟨Z342,(R Z4026 u23 23),Z342,Z342⟩,Z1161,Z2059,(R u59 Z3079 59)⟩,⟨⟨(R u91 Z550 91),(R Z4122 u107 107),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 (R u91 Z1421 91) 92),Z2307,Z3493⟩,⟨Z757,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2486 u128 128),Z3829⟩⟩,⟨⟨⟨Z172,Z3962,Z172,Z172⟩,(R u91 Z963 91),(R (R Z1979 u47 47) u55 55),Z2897⟩,⟨⟨Z384,Z4059,Z384,Z384⟩,Z1214,(R u34 Z2135 34),(R u127 Z3166 127)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1447,Z2336,Z3619⟩,⟨Z783,(R u98 Z1736 98),Z2594,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1044 u23 23),(R Z2009 u119 119),(R Z2961 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,(R u59 Z2190 59),(R Z3226 u128 128)⟩,⟨⟨Z656,Z4158,Z656,Z656⟩,Z1500,Z2365,Z3719⟩,⟨Z805,(R u34 Z1810 34),Z2680,Z3908⟩⟩,⟨⟨⟨Z300,Z4004,Z300,Z300⟩,(R u18 Z1083 18),Z2040,Z3004⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R u18 Z1308 18),Z2266,Z3395⟩,⟨Z706,Z1535,(R u127 Z2428 127),Z3765⟩,⟨Z823,Z1854,Z2733,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),(R u34 Z1922 34),Z2795⟩,⟨⟨Z346,(R Z4030 u23 23),Z346,Z346⟩,(R (R Z1179 u95 95) u119 119),Z2065,(R u92 Z3113 92)⟩,⟨⟨Z569,Z4126,Z569,Z569⟩,(R u92 (R u91 Z1426 91) 92),Z2315,Z3559⟩,⟨Z765,(R (R Z1632 u28 28) u64 64),Z2525,Z3847⟩⟩,⟨⟨⟨Z187,Z3967,Z187,Z187⟩,(R u18 Z983 18),Z1985,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z397,Z4063,Z397,Z397⟩,Z1218,(R u98 Z2151 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,Z4146,Z634,Z634⟩,(R (R Z1471 u31 31) u61 61),Z2341,Z3635⟩,⟨Z787,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z2014,Z2966⟩,⟨⟨(R u65 Z441 65),(R Z4081 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1265 91),Z2227,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z663,Z4163,Z663,Z663⟩,Z1504,Z2370,Z3738⟩,⟨Z810,(R u98 Z1826 98),Z2691,Z3913⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4012,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1107 82),Z2044,Z3016⟩,⟨⟨(R Z510 u66 66),Z4110,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),(R Z2271 u107 107),Z3439⟩,⟨Z719,Z1540,(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z828,Z1877,(R Z2747 u119 119),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z859 65) 82),Z1892,Z2753⟩,⟨⟨Z332,(R Z4018 u23 23),Z332,Z332⟩,(R u82 Z1115 82),Z2052,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z525,(R Z4115 u107 107),Z525,Z525⟩,(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3462⟩,⟨Z724,Z1547,Z2465,Z3806⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,Z949,(R u98 Z1938 98),Z2804⟩,⟨⟨Z352,Z4051,Z352,Z352⟩,Z1199,Z2109,(R u127 Z3153 127)⟩,⟨⟨(R u92 Z594 92),Z4131,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1432 92),Z2328,Z3596⟩,⟨(R Z776 u95 95),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3855⟩⟩,⟨⟨⟨Z194,Z3973,Z194,Z194⟩,(R u92 (R u82 Z1007 82) 92),Z1995,Z2922⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,Z1226,(R u98 Z2161 98),Z3212⟩,⟨⟨Z646,Z4151,Z646,Z646⟩,Z1490,Z2357,Z3663⟩,⟨Z792,Z1779,Z2647,Z3899⟩⟩,⟨⟨⟨Z276,Z3994,Z276,Z276⟩,Z1065,Z2021,Z2992⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1277 91),Z2233,Z3327⟩,⟨Z669,Z1527,Z2377,Z3758⟩,⟨Z816,(R u98 Z1837 98),Z2700,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),Z2782⟩,⟨⟨Z336,(R (R Z4023 u23 23) u107 107),Z336,Z336⟩,Z1126,Z2056,Z3071⟩,⟨⟨Z543,(R Z4119 u107 107),Z543,Z543⟩,(R u92 (R u91 Z1375 91) 92),Z2303,Z3467⟩,⟨(R (R Z750 u31 31) u47 47),Z1551,(R Z2482 u128 128),Z3823⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u91 Z960 91),(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,Z1211,Z2117,(R u127 Z3163 127)⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R u92 Z1438 92),Z2332,Z3616⟩,⟨Z780,(R u34 Z1720 34),(R u98 (R u82 Z2583 82) 98),Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3977,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R Z2005 u119 119),Z2958⟩,⟨⟨(R u1 Z411 1),Z4073,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1230,(R u59 Z2180 59),Z3223⟩,⟨⟨Z651,Z4155,Z651,Z651⟩,(R Z1496 u95 95),Z2362,Z3686⟩,⟨Z796,(R (R Z1796 u97 97) u107 107),Z2671,Z3904⟩⟩,⟨⟨⟨Z293,Z3998,Z293,Z293⟩,Z1072,Z2030,Z2998⟩,⟨⟨Z486,(R Z4103 u107 107),Z486,Z486⟩,(R u18 Z1297 18),Z2242,Z3339⟩,⟨Z695,Z1532,(R u127 Z2418 127),Z3762⟩,⟨Z820,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3945,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z906 82),(R u34 Z1911 34),Z2789⟩,⟨⟨Z343,(R Z4027 u23 23),Z343,Z343⟩,Z1167,Z2060,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u91 Z555 91),(R Z4123 u107 107),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 (R u91 Z1423 91) 92),Z2308,Z3495⟩,⟨Z759,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2487 u128 128),Z3830⟩⟩,⟨⟨⟨Z176,(R Z3963 u23 23),Z176,Z176⟩,Z966,(R (R Z1982 u47 47) u55 55),Z2898⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,Z1215,(R u34 Z2137 34),Z3175⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,Z1452,Z2337,Z3620⟩,⟨Z784,(R u98 Z1737 98),(R u59 Z2602 59),Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3981 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R Z2010 u119 119),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2192 u47 47),(R Z3227 u128 128)⟩,⟨⟨Z657,Z4160,Z657,Z657⟩,Z1501,Z2367,Z3724⟩,⟨Z806,(R u34 Z1811 34),Z2681,Z3909⟩⟩,⟨⟨⟨Z309,Z4006,Z309,Z309⟩,(R u18 Z1087 18),Z2041,Z3010⟩,⟨⟨Z498,Z4107,Z498,Z498⟩,(R u92 (R u82 Z1316 82) 92),Z2267,Z3412⟩,⟨Z715,Z1536,(R Z2430 u107 107),Z3767⟩,⟨Z824,Z1866,Z2736,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z3950 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z912 82),(R u34 Z1924 34),Z2799⟩,⟨⟨Z347,(R Z4031 u23 23),Z347,Z347⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u92 Z3117 92)⟩,⟨⟨Z572,Z4127,Z572,Z572⟩,(R u92 (R u91 Z1427 91) 92),Z2323,Z3561⟩,⟨(R Z771 u95 95),(R u92 Z1643 92),(R Z2537 u97 97),Z3848⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3969,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z997 82),Z1988,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z399,Z4064,Z399,Z399⟩,Z1222,(R u98 Z2152 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z637,Z4147,Z637,Z637⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3637⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3987,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z2016,Z2972⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1267,Z2228,Z3317⟩,⟨⟨Z664,Z4164,Z664,Z664⟩,Z1507,Z2371,Z3739⟩,⟨Z812,(R u98 Z1827 98),Z2692,Z3914⟩⟩,⟨⟨⟨Z328,Z4013,Z328,Z328⟩,(R u82 Z1108 82),Z2045,Z3017⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R u92 (R u82 Z1325 82) 92),(R Z2273 u107 107),Z3445⟩,⟨Z720,Z1541,(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨Z829,Z1881,(R Z2748 u119 119),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z862 65) 82),Z1893,Z2755⟩,⟨⟨Z333,(R Z4019 u23 23),Z333,Z333⟩,(R u82 Z1119 82),Z2053,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z530,(R Z4116 u107 107),Z530,Z530⟩,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3463⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,Z2466,Z3808⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,(R u98 Z1942 98),Z2805⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1200,(R (R Z2112 u97 97) u107 107),(R u127 Z3154 127)⟩,⟨⟨(R u92 Z608 92),Z4132,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1433 92),Z2329,Z3613⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3857⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),Z1997,Z2943⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,Z1227,(R u98 Z2163 98),Z3220⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,Z1493,Z2358,Z3680⟩,⟨Z793,Z1782,Z2653,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z281,(R Z3995 u107 107),Z281,Z281⟩,Z1069,Z2025,Z2994⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,Z2236,Z3328⟩,⟨Z670,Z1528,Z2380,Z3759⟩,⟨Z817,(R u98 Z1838 98),Z2710,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z901 82),(R Z1901 u97 97),Z2783⟩,⟨⟨Z340,(R Z4024 u23 23),Z340,Z340⟩,Z1156,Z2057,(R u59 Z3073 59)⟩,⟨⟨(R u91 Z544 91),(R Z4120 u107 107),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1381 91),Z2304,Z3488⟩,⟨Z752,Z1552,(R Z2484 u128 128),Z3826⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u91 Z961 91),(R u98 Z1950 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z382,Z4057,Z382,Z382⟩,Z1212,(R u34 Z2119 34),(R u127 Z3164 127)⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R u92 Z1440 92),Z2333,Z3617⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R Z2007 u119 119),(R Z2959 u123 123)⟩,⟨⟨(R u1 Z420 1),Z4074,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1232,(R u59 Z2184 59),(R Z3224 u128 128)⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R Z1497 u95 95),Z2363,Z3688⟩,⟨Z797,Z1799,Z2678,Z3906⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3999,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1074,Z2031,Z3001⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R u18 Z1305 18),Z2261,Z3341⟩,⟨Z702,Z1533,(R u127 Z2422 127),Z3763⟩,⟨Z821,Z1850,(R (R Z2726 u55 55) u61 61),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3946,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z907 82),(R u34 Z1916 34),Z2793⟩,⟨⟨Z344,(R Z4028 u23 23),Z344,Z344⟩,(R Z1176 u95 95),Z2063,Z3111⟩,⟨⟨(R Z560 u107 107),Z4124,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u92 (R u91 Z1424 91) 92),Z2309,Z3496⟩,⟨Z761,(R (R Z1630 u31 31) u64 64),Z2488,Z3831⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z970,(R (R Z1983 u47 47) u55 55),Z2904⟩,⟨⟨Z388,Z4061,Z388,Z388⟩,Z1216,(R u98 Z2145 98),Z3177⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,(R (R Z1469 u31 31) u61 61),Z2338,Z3632⟩,⟨Z785,(R u98 Z1739 98),Z2623,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3982 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,Z2011,(R Z2964 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1259 u27 27),Z2223,(R Z3229 u128 128)⟩,⟨⟨Z658,Z4161,Z658,Z658⟩,Z1502,Z2368,Z3733⟩,⟨Z807,(R u34 Z1812 34),Z2682,Z3911⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,(R u18 Z1095 18),Z2042,Z3013⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,(R u82 Z1319 82),Z2268,Z3432⟩,⟨Z717,Z1538,Z2435,Z3771⟩,⟨Z825,Z1867,Z2744,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z914 82),(R u98 Z1932 98),Z2800⟩,⟨⟨Z348,(R Z4032 u23 23),Z348,Z348⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z588 u28 28),Z4128,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 (R u91 Z1428 91) 92),Z2325,Z3589⟩,⟨(R Z773 u95 95),(R u92 Z1644 92),(R Z2538 u97 97),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3970 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u92 (R u82 Z998 82) 92),Z1989,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,Z1223,(R u98 Z2154 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z638,Z4148,Z638,Z638⟩,Z1478,Z2345,Z3639⟩,⟨Z789,Z1746,(R Z2643 u119 119),Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1059,Z2018,Z2977⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,Z2229,Z3318⟩,⟨⟨Z666,Z4165,Z666,Z666⟩,Z1510,Z2374,Z3741⟩,⟨Z813,(R u98 Z1828 98),Z2696,Z3915⟩⟩,⟨⟨⟨Z329,Z4014,Z329,Z329⟩,(R u82 Z1109 82),Z2046,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,(R u92 (R u82 Z1328 82) 92),Z2276,Z3451⟩,⟨Z721,Z1542,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R Z2749 u119 119),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z864 65) 82),Z1894,Z2779⟩,⟨⟨Z334,(R Z4020 u23 23),Z334,Z334⟩,(R u82 Z1120 82),Z2054,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z539,(R Z4117 u107 107),Z539,Z539⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2300 u47 47) u61 61),Z3464⟩,⟨(R (R Z748 u31 31) u47 47),Z1549,Z2468,Z3809⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z952 91),(R u98 Z1943 98),Z2859⟩,⟨⟨Z361,(R Z4054 u107 107),Z361,Z361⟩,Z1202,(R (R Z2114 u97 97) u107 107),(R u127 Z3161 127)⟩,⟨⟨(R u92 Z611 92),Z4133,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1436 92),Z2330,Z3614⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3975,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u92 (R u82 Z1010 82) 92),Z1999,Z2947⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,Z1228,(R u59 Z2173 59),Z3221⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,(R Z1494 u95 95),Z2359,Z3682⟩,⟨Z794,Z1791,Z2664,Z3902⟩⟩,⟨⟨⟨Z287,(R Z3996 u107 107),Z287,Z287⟩,Z1070,Z2027,Z2995⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,Z1286,Z2240,Z3335⟩,⟨Z671,Z1529,(R u127 Z2411 127),Z3760⟩,⟨Z818,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z902 82),(R Z1903 u97 97),Z2787⟩,⟨⟨Z341,(R Z4025 u23 23),Z341,Z341⟩,Z1158,Z2058,(R u59 Z3074 59)⟩,⟨⟨(R u91 Z546 91),(R Z4121 u107 107),(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2306,Z3489⟩,⟨Z755,Z1606,(R Z2485 u128 128),Z3827⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,Z962,Z1958,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z383,Z4058,Z383,Z383⟩,Z1213,(R u34 Z2125 34),(R u127 Z3165 127)⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R u92 Z1446 92),Z2335,Z3618⟩,⟨Z782,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,(R Z2008 u119 119),(R Z2960 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1233,(R u59 Z2186 59),(R Z3225 u128 128)⟩,⟨⟨Z654,Z4157,Z654,Z654⟩,(R Z1499 u95 95),Z2364,Z3716⟩,⟨Z804,(R u34 Z1801 34),Z2679,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4000,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,Z2039,Z3003⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,(R u18 Z1306 18),Z2262,Z3384⟩,⟨Z704,Z1534,(R u127 Z2424 127),Z3764⟩,⟨Z822,Z1852,Z2732,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z909 82),(R u34 Z1917 34),Z2794⟩,⟨⟨Z345,(R Z4029 u23 23),Z345,Z345⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u92 Z3112 92)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,(R u92 (R u91 Z1425 91) 92),Z2313,Z3525⟩,⟨Z763,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2512,Z3832⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,(R u18 Z982 18),(R (R Z1984 u47 47) u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,Z1217,(R u98 Z2148 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,(R (R Z1470 u31 31) u61 61),Z2339,Z3633⟩,⟨Z786,(R u98 Z1740 98),Z2624,Z3877⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3985,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1053,Z2013,Z2965⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 Z1262 91),Z2224,(R u127 Z3255 127)⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,Z1503,Z2369,Z3735⟩,⟨Z808,(R u34 Z1813 34),Z2690,Z3912⟩⟩,⟨⟨⟨Z318,Z4011,Z318,Z318⟩,(R u82 Z1103 82),Z2043,Z3015⟩,⟨⟨(R Z509 u66 66),Z4109,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),(R Z2270 u107 107),Z3434⟩,⟨Z718,Z1539,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨Z826,Z1868,Z2746,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z2801⟩,⟨⟨Z350,(R Z4033 u23 23),Z350,Z350⟩,Z1182,Z2096,(R u127 Z3151 127)⟩,⟨⟨(R Z590 u28 28),Z4129,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u92 (R u91 Z1429 91) 92),Z2326,Z3591⟩,⟨(R Z774 u95 95),(R u92 Z1649 92),(R Z2539 u97 97),Z3852⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3971,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),Z1991,(R Z2911 u128 128)⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,Z1224,(R u98 Z2157 98),Z3209⟩,⟨⟨Z643,Z4149,Z643,Z643⟩,Z1479,Z2355,Z3641⟩,⟨Z790,Z1763,(R (R Z2645 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z2019,Z2978⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1273 91),Z2230,Z3319⟩,⟨⟨Z667,Z4166,Z667,Z667⟩,Z1513,Z2375,Z3745⟩,⟨Z814,(R u98 Z1829 98),Z2697,Z3916⟩⟩,⟨⟨⟨Z330,Z4015,Z330,Z330⟩,(R u82 Z1113 82),Z2047,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z517,Z4113,Z517,Z517⟩,(R u92 (R u82 Z1329 82) 92),Z2281,Z3452⟩,⟨Z722,Z1545,Z2462,Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R Z2750 u119 119),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
