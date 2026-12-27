import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2386730 : Store4 := (node (node (node (node (node (lf 155655) (lf 1515699) (lf 9298167940976811278492) (lf 3162451)) (node (lf 10035389090457605750796) (lf 12027736542807803314182) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 10478164998020038606868) (lf 113813078204559) (lf 139104933028083) (lf 524323)) (node (lf 32438747488267) (lf 1728711) (lf 3375389) (lf 15033172035))) (node (node (lf 4764917767) (lf 1116994424494424216) (lf 1089999767986790562) (lf 3162467)) (node (lf 12013756563) (lf 1646791) (lf 139104396091627) (lf 119856968712216)) (node (lf 352291) (lf 62128917192777) (lf 205616728391782) (lf 16107462768)) (node (lf 12684992683) (lf 16711753881) (lf 3211559) (lf 136353267253326))) (node (node (lf 5033287691) (lf 35738221977629) (lf 6912794663) (lf 3375473)) (node (lf 10268893331) (lf 113813212455051) (lf 1657386792527921200) (lf 10469531676)) (node (lf 1876137) (lf 132505178546321) (lf 139104664395965) (lf 15704342574)) (node (lf 35737416622097) (lf 1810525) (lf 3391803) (lf 133055940280416))) (node (node (lf 112711552868493) (lf 680003) (lf 62129453998121) (lf 3219847)) (node (lf 50029859676187) (lf 7315496973) (lf 7718330451) (lf 548894)) (node (lf 2751782921) (lf 16309182611) (lf 3482023) (lf 16643981370)) (node (lf 1089970077883973778) (lf 139103322218715) (lf 3293509) (lf 133056342933606)))) (node (node (node (lf 1204359) (lf 12013854871) (lf 193520556802128) (lf 3391835)) (node (lf 7674638247921714299016) (lf 15503843527) (lf 129758144315562) (lf 128652524994576)) (node (lf 8117414155484147122316) (lf 114363102445710) (lf 139104664576181) (lf 13825761358)) (node (lf 90068884478223274941366282) (lf 1843413) (lf 3408159) (lf 16107044931))) (node (node (lf 13355835527) (lf 1414163272303001626) (lf 893029) (lf 3342691)) (node (lf 29139004497941) (lf 15638077641) (lf 139104127639725) (lf 126454038577176)) (node (lf 1400995) (lf 132505178595533) (lf 8121032761) (lf 16644333688)) (node (lf 15906349229) (lf 50033349713947) (lf 3244331) (lf 15369715802))) (node (node (lf 13624254603) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3506545)) (node (lf 1237139) (lf 129207314800843) (lf 132507057660081) (lf 15369207836)) (node (lf 1026919682631073954) (lf 1728595) (lf 139104597278908) (lf 16912449582)) (node (lf 62126769446953) (lf 53332555816989) (lf 3277117) (lf 15436914790))) (node (node (lf 43432789811215) (lf 11953940565911115726914) (lf 132506789404841) (lf 3506557)) (node (lf 32437673615371) (lf 13758980237) (lf 134706483716307) (lf 827422)) (node (lf 3825541129) (lf 6241820755) (lf 3178761) (lf 14630469696)) (node (lf 7852171315) (lf 121510733389981) (lf 3342663) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 35737953542169) (lf 1843421) (lf 3318163)) (node (lf 3422740499) (lf 1035941177416278150) (lf 62129722712141) (lf 138548129792016)) (node (lf 10537345169) (lf 62127843434573) (lf 139104664330421) (lf 15033720928)) (node (lf 1417261) (lf 2040033) (lf 3522847) (lf 119860592590926))) (node (node (lf 13745036271623) (lf 35738222026805) (lf 1941733) (lf 3391851)) (node (lf 99516071190675) (lf 58829979639883) (lf 132507057627309) (lf 136349643374616)) (node (lf 368681) (lf 114912858284177) (lf 16712016057) (lf 524334)) (node (lf 1360113478899417102) (lf 1558295504352788506) (lf 3457327) (lf 133055537627226))) (node (node (lf 11476885643) (lf 35738222010417) (lf 127558852591782) (lf 3162487)) (node (lf 31337759285257) (lf 981897982156300426) (lf 132506990543024) (lf 133051376877596)) (node (lf 10847144904496058220550) (lf 12470512450370236071954) (lf 3162371) (lf 14630469690)) (node (lf 97318323159184) (lf 68725718605853) (lf 3440961) (lf 16241279077))) (node (node (lf 25840603750407) (lf 1745101) (lf 136905372803273) (lf 85771570872336)) (node (lf 50031738707979) (lf 14832738445) (lf 134156727894194) (lf 16107044894)) (node (lf 15637749927) (lf 14832804051) (lf 3522833) (lf 15435874368)) (node (lf 4094074901) (lf 139103322218701) (lf 3244363) (lf 136355548954736)))) (node (node (node (lf 1543626759) (lf 66524816023577) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 5570453523) (lf 4899528713) (lf 68727060930605) (lf 10200924184)) (node (lf 10470228112) (lf 53331750412305) (lf 9298276040562678857908) (lf 15436374118)) (node (lf 4094042157) (lf 2039961) (lf 3260709) (lf 126457662455886))) (node (node (lf 1138699) (lf 33539064504349) (lf 7047274567) (lf 3244397)) (node (lf 1237015) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 10940022812)) (node (lf 1417379) (lf 132506252353741) (lf 1711436585663037500) (lf 15033172014)) (node (lf 35737416622125) (lf 990912328639266970) (lf 3309875) (lf 15369764960))) (node (node (lf 9887797121271134789642) (lf 175926222979120) (lf 62129454243913) (lf 3342711)) (node (lf 1261038683667202056) (lf 6241755211) (lf 7852679267) (lf 1335326)) (node (lf 1035920284480454790) (lf 133605361361107) (lf 3260675) (lf 15435874362)) (node (lf 11289920812058490978322) (lf 53332555702301) (lf 3547567) (lf 16912449637))) (node (node (lf 113809185431687) (lf 1630279) (lf 1925227) (lf 9664151568)) (node (lf 85772310036618) (lf 1504246261309063238) (lf 68727597867123) (lf 376867)) (node (lf 15637749897) (lf 2007253) (lf 3424537) (lf 16643981376)) (node (lf 16443187381) (lf 139103053652125) (lf 3408207) (lf 138555109113976))))) (node (node (node (node (lf 155659) (lf 1515687) (lf 9298154428528259072156) (lf 3277139)) (node (lf 10035389090457605750792) (lf 13893181639) (lf 130307900334283) (lf 123154966773776)) (node (lf 10478164998020038606860) (lf 114363102478534) (lf 136905641320661) (lf 1335360)) (node (lf 58827831894059) (lf 1728663) (lf 3391773) (lf 1876035))) (node (node (lf 13355786375) (lf 33539064487963) (lf 1876069) (lf 3195235)) (node (lf 14161240211) (lf 15638012103) (lf 132507057873101) (lf 123155503644696)) (node (lf 417827) (lf 53331750363153) (lf 2039929) (lf 16241279011)) (node (lf 15906218155) (lf 1117015867118911640) (lf 3309863) (lf 138552290541646))) (node (node (lf 2885902347) (lf 68723839311925) (lf 128108608643271) (lf 3408241)) (node (lf 10268893331) (lf 129207314784459) (lf 1657386792527724592) (lf 113260167282716)) (node (lf 1482925) (lf 132506252353681) (lf 139104127525053) (lf 16107044910)) (node (lf 62126769446959) (lf 53332555817045) (lf 3473723) (lf 136354475212896))) (node (node (lf 1171471) (lf 811075) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 50031738724379) (lf 14027432139) (lf 7718330419) (lf 13825064990)) (node (lf 7046766631) (lf 133605361344659) (lf 3514795) (lf 16912449594)) (node (lf 1482805) (lf 139103053766869) (lf 3342661) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 1368215) (lf 23623114844) (lf 3473755)) (node (lf 1204243) (lf 13893165191) (lf 129207784521898) (lf 131951059927056)) (node (lf 157232243359766) (lf 113813011087502) (lf 134706483601589) (lf 14630469667)) (node (lf 90068884532266470469812234) (lf 2040021) (lf 3440927) (lf 16241279043))) (node (node (lf 11208417415) (lf 1414163272302936090) (lf 958565) (lf 3178857)) (node (lf 46731190542357) (lf 1908937) (lf 130307900154029) (lf 128653061865496)) (node (lf 1466531) (lf 114912858316945) (lf 1693419988130267192) (lf 16912449571)) (node (lf 15906218125) (lf 1558296054712647754) (lf 3309867) (lf 126458467762266))) (node (node (lf 10403045515) (lf 139100905971869) (lf 127558852821190) (lf 3539313)) (node (lf 1237127) (lf 120410416439435) (lf 132506789224625) (lf 126454307012636)) (node (lf 1368103) (lf 63228026200147) (lf 139104060407996) (lf 524346)) (node (lf 62126769446929) (lf 68725718605909) (lf 3350935) (lf 15705350250))) (node (node (lf 43433863553039) (lf 1679561) (lf 136904835915977) (lf 3539325)) (node (lf 50029859659787) (lf 14832771277) (lf 134706483716275) (lf 1875998)) (node (lf 7046897705) (lf 7852433491) (lf 3178765) (lf 15033172032)) (node (lf 4094107701) (lf 139103053766813) (lf 3375433) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 66524816023605) (lf 15101305041) (lf 3375457)) (node (lf 5570224147) (lf 1646665) (lf 62129722712109) (lf 10200793112)) (node (lf 15100780697) (lf 53331750412361) (lf 9298276040563618513076) (lf 1335397)) (node (lf 3288703019) (lf 1843353) (lf 3178789) (lf 123159127523406))) (node (node (lf 40133852209159) (lf 35738222026797) (lf 2007269) (lf 3457387)) (node (lf 99516339626131) (lf 50033081278475) (lf 139104127393965) (lf 138548666662936)) (node (lf 434217) (lf 132506252353743) (lf 136905574121656) (lf 548910)) (node (lf 1360113478899384334) (lf 121510733373595) (lf 3506479) (lf 136354072559706))) (node (node (lf 13624369291) (lf 1441187618913452080) (lf 127008761233574) (lf 3211639)) (node (lf 1261021641035644936) (lf 1053955576194228362) (lf 132506722107568) (lf 136349911810076)) (node (lf 11342766215) (lf 14698586323) (lf 3187075) (lf 15033172026)) (node (lf 1466419) (lf 68725987057749) (lf 3473729) (lf 16242221170))) (node (node (lf 43432789794823) (lf 1876173) (lf 136905372803241) (lf 9663922192)) (node (lf 85232590957988797898440714) (lf 15906480269) (lf 134156727763122) (lf 16241279006)) (node (lf 12416589993) (lf 16443416787) (lf 3277077) (lf 15704342592)) (node (lf 12685058227) (lf 123709890863261) (lf 3293515) (lf 138554572243056)))) (node (node (node (lf 2617368583) (lf 11511308765289616048152) (lf 133606435250403) (lf 3490145)) (node (lf 14161191059) (lf 7047094345) (lf 110016382146554406048989228) (lf 10201022488)) (node (lf 15033663640) (lf 62127843434513) (lf 991347) (lf 15704342563)) (node (lf 7315267629) (lf 16711950549) (lf 3309861) (lf 128656685744206))) (node (node (lf 1812045835) (lf 68723570860085) (lf 7047274535) (lf 3260781)) (node (lf 17044108140563) (lf 99740291233316286277107722) (lf 1974385) (lf 10469359644)) (node (lf 1482915) (lf 123709085556881) (lf 1711436585662906428) (lf 827438)) (node (lf 62125695688749) (lf 120960977617050) (lf 3326259) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 1441187618913452080) (lf 62129454243881) (lf 3424633)) (node (lf 1515673) (lf 6241787981) (lf 7852679251) (lf 376862)) (node (lf 1384489) (lf 133604958691475) (lf 3293443) (lf 15704342586)) (node (lf 12148170899) (lf 68725987057693) (lf 3178821) (lf 16913309820))) (node (node (lf 79174434898054) (lf 56630151028807) (lf 1630362445917470794) (lf 9664200720)) (node (lf 119857237680274) (lf 1504246261309063182) (lf 68727329415221) (lf 1335342)) (node (lf 1400875) (lf 1745045) (lf 3522841) (lf 16912449600)) (node (lf 16443220149) (lf 9298167940976811344076) (lf 3457359) (lf 16443220149))))) (node (node (node (node (lf 9518817198302440800262) (lf 1466535) (lf 9298167940976408625308) (lf 3342675)) (node (lf 11879456911) (lf 127007486189767) (lf 129758144512202) (lf 15369109520)) (node (lf 12684861595) (lf 936862535504150670) (lf 136905641320629) (lf 1335363)) (node (lf 58827831861259) (lf 1630359) (lf 3522845) (lf 15435874371))) (node (node (lf 10134610055) (lf 33539064422427) (lf 827491) (lf 3260771)) (node (lf 14161436819) (lf 13490512009) (lf 132507057873069) (lf 10201374744)) (node (lf 811043) (lf 62128917192721) (lf 8121131113) (lf 16241680498)) (node (lf 12685025453) (lf 1794139) (lf 3162411) (lf 123159932829786))) (node (node (lf 5033385995) (lf 68723839311917) (lf 128108608643239) (lf 3457393)) (node (lf 10268893319) (lf 120410282221707) (lf 1657386792259289136) (lf 119857237147676)) (node (lf 1876141) (lf 8265082710607389065360) (lf 139104597410012) (lf 16241279022)) (node (lf 62125695688721) (lf 53332555817037) (lf 3506491) (lf 138553498501216))) (node (node (lf 43431850270727) (lf 630857) (lf 136905372803303) (lf 3391869)) (node (lf 32437673615379) (lf 14832738507) (lf 7718199347) (lf 14630469662)) (node (lf 3825606697) (lf 1089990970819895442) (lf 3547567) (lf 548928)) (node (lf 3825639475) (lf 121510733455517) (lf 3162439) (lf 138553901154406)))) (node (node (node (lf 1204363) (lf 101167016493206) (lf 193520556802128) (lf 3490139)) (node (lf 5570207763) (lf 127007486173319) (lf 1941613) (lf 133050571571216)) (node (lf 157232243359758) (lf 1712209) (lf 139104933028053) (lf 14631067738)) (node (lf 129204227498123) (lf 1745049) (lf 3473695) (lf 16643981379))) (node (node (lf 13355901063) (lf 1414162721943142426) (lf 1876195) (lf 3342697)) (node (lf 10182981059645553156114) (lf 15638012041) (lf 139104396091597) (lf 131951596797976)) (node (lf 1859747) (lf 123709085573321) (lf 16712114409) (lf 16912769148)) (node (lf 26941189349391) (lf 1558296054712647706) (lf 3359023) (lf 128657491050586))) (node (node (lf 11476787339) (lf 139100905906333) (lf 127558852821158) (lf 3309941)) (node (lf 1253401) (lf 129206509461643) (lf 132506990739664) (lf 128653330300956)) (node (lf 56628003282983) (lf 50033483997203) (lf 1139544861982818492) (lf 548922)) (node (lf 132503030833297) (lf 51133398294557) (lf 3375425) (lf 16107044965))) (node (node (lf 25840603750411) (lf 1745097) (lf 136904835915945) (lf 3383707)) (node (lf 50031738740763) (lf 15906513101) (lf 133605898215603) (lf 15435874334)) (node (lf 11879653543) (lf 6241820693) (lf 3457297) (lf 827456)) (node (lf 3825639445) (lf 139103322218709) (lf 3424585) (lf 138554169589866)))) (node (node (node (lf 1543577607) (lf 35737953443865) (lf 1843409) (lf 3408225)) (node (lf 3422773267) (lf 5436416071) (lf 68726792478765) (lf 10200834072)) (node (lf 15100780689) (lf 62127843434569) (lf 9150688575524852891828) (lf 1876131)) (node (lf 4094009387) (lf 2040009) (lf 3195173) (lf 13825253454))) (node (node (lf 9740205152083120300038) (lf 35738222026781) (lf 1892455) (lf 3506539)) (node (lf 954862087250813074) (lf 58829174300683) (lf 8855504637150434525356) (lf 10469228572)) (node (lf 10773348927599370633250) (lf 123709085573265) (lf 2072701) (lf 13825065006)) (node (lf 1360112928808026126) (lf 120410684874907) (lf 3522863) (lf 138553095848026))) (node (node (lf 13624500363) (lf 175926223011896) (lf 1908841) (lf 3252619)) (node (lf 1261038683667218452) (lf 1053962173263995018) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 15503532199) (lf 16309199059) (lf 3195139) (lf 827450)) (node (lf 63225878454323) (lf 53332555767837) (lf 3506497) (lf 16643981413))) (node (node (lf 43433863667727) (lf 1876181) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 120407060603027) (lf 8707854109071898132620) (lf 133605831098546) (lf 16643981342)) (node (lf 15637815465) (lf 14295916693) (lf 3277079) (lf 16107044928)) (node (lf 16443154611) (lf 139103322218653) (lf 3342667) (lf 136355683172466)))) (node (node (node (lf 4764852231) (lf 16711622837) (lf 1053968771944571042) (lf 3514795)) (node (lf 10403111059) (lf 12101532530700077023240) (lf 110016824868412175078228012) (lf 10201071640)) (node (lf 15033630864) (lf 62128917192781) (lf 991335) (lf 15704809578)) (node (lf 7315365933) (lf 16711852185) (lf 3326245) (lf 131955220676686))) (node (node (lf 1812062219) (lf 68723570860077) (lf 6913024071) (lf 3342701)) (node (lf 17044108140551) (lf 120410416455883) (lf 62129722695761) (lf 10469457948)) (node (lf 1417385) (lf 132505178579089) (lf 1711436585126035516) (lf 1876014)) (node (lf 35737416622121) (lf 120960977551514) (lf 3211577) (lf 128657893703776))) (node (node (lf 112709673787531) (lf 581699) (lf 66528037642313) (lf 3449251)) (node (lf 1269787) (lf 7315529805) (lf 7852679219) (lf 475166)) (node (lf 3288670247) (lf 16309248211) (lf 3326211) (lf 16107044922)) (node (lf 16308936883) (lf 123709890978005) (lf 3195205) (lf 128658296356966))) (node (node (lf 113259295359110) (lf 43435608825863) (lf 1630362445917470762) (lf 9664225296)) (node (lf 119857237680266) (lf 1504246261309030414) (lf 68727597867061) (lf 475171)) (node (lf 32438747504683) (lf 16443482325) (lf 3244315) (lf 13825065027)) (node (lf 16443154581) (lf 8265136760400524181660) (lf 3490127) (lf 16443154581))))) (node (node (node (node (lf 1138823) (lf 1466519) (lf 1843297) (lf 3359067)) (node (lf 14027202705) (lf 15503794375) (lf 129758144512170) (lf 126453501706256)) (node (lf 12684861581) (lf 114363102478478) (lf 139104664576213) (lf 13825064995)) (node (lf 90067113590792198824411146) (lf 14094483606) (lf 3359007) (lf 15704342595))) (node (node (lf 11208351879) (lf 1414163272303001642) (lf 860261) (lf 3309923)) (node (lf 7748434236364146507923) (lf 1712329) (lf 139104127639757) (lf 15369175064)) (node (lf 1368227) (lf 123709085573325) (lf 8121131065) (lf 16643981347)) (node (lf 15906250925) (lf 51133398278171) (lf 3195179) (lf 14630559834))) (node (node (lf 11476770955) (lf 68723839311901) (lf 128108608413863) (lf 3482023)) (node (lf 1253527) (lf 129206375243915) (lf 132507057856721) (lf 123155772080156)) (node (lf 1876149) (lf 8855446076609772716176) (lf 139104597409980) (lf 16643981358)) (node (lf 62126769446957) (lf 68725987057755) (lf 3522875) (lf 15435874405))) (node (node (lf 25840603766799) (lf 696393) (lf 132506789404873) (lf 3416479)) (node (lf 50029859659795) (lf 15906480331) (lf 63228563054643) (lf 15033171998)) (node (lf 7046832169) (lf 1744981) (lf 3383707) (lf 13825065024)) (node (lf 4094074931) (lf 139103053766861) (lf 3211591) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 1515577) (lf 23623114832) (lf 3539291)) (node (lf 1812127763) (lf 15503777927) (lf 68727060930667) (lf 136349106503696)) (node (lf 157232243326990) (lf 53331750412365) (lf 139104933028021) (lf 15033172003)) (node (lf 94569476931722) (lf 1843401) (lf 3490079) (lf 16912449603))) (node (node (lf 13356032135) (lf 1548349) (lf 1908965) (lf 3359083)) (node (lf 86321931657363) (lf 1663051) (lf 139104396091565) (lf 133051108442136)) (node (lf 434211) (lf 132505178595529) (lf 16712114361) (lf 475182)) (node (lf 1360113478899417126) (lf 1558296054712582170) (lf 3408175) (lf 131956025983066))) (node (node (lf 13624270987) (lf 103915929829532) (lf 1044962122311188646) (lf 3342709)) (node (lf 31337759301641) (lf 129207314768011) (lf 132506990739632) (lf 131951865233436)) (node (lf 56628003266567) (lf 63228026183699) (lf 1139544861982818492) (lf 13825065018)) (node (lf 132503030800529) (lf 51133398229021) (lf 3408193) (lf 16108003440))) (node (node (lf 43432789794827) (lf 1876169) (lf 128108608430249) (lf 83572547584016)) (node (lf 50031738707987) (lf 15906611405) (lf 134156727894226) (lf 15704342558)) (node (lf 11342766217) (lf 1745107) (lf 3490065) (lf 1876032)) (node (lf 7852204085) (lf 123709890928797) (lf 3162443) (lf 133057014022256)))) (node (node (node (lf 4764803079) (lf 66524816023593) (lf 1859683) (lf 3440993)) (node (lf 5570256915) (lf 7047028807) (lf 68727060930637) (lf 10939990040)) (node (lf 15100747921) (lf 62128917192783) (lf 9298262528114529304756) (lf 15435874339)) (node (lf 7315234859) (lf 1646745) (lf 3227941) (lf 15369617486))) (node (node (lf 900812294652502150) (lf 68723839311931) (lf 7047274595) (lf 3539307)) (node (lf 954862087519273109) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 10469269532)) (node (lf 1384611) (lf 132505178595473) (lf 1711436585663037532) (lf 14630469678)) (node (lf 1450033) (lf 120960977617098) (lf 3162419) (lf 15033213024))) (node (node (lf 7453250302387237781643) (lf 175926223011888) (lf 66528037642343) (lf 3309943)) (node (lf 1261038683667218440) (lf 1679437) (lf 1990771) (lf 286750)) (node (lf 15503515783) (lf 14295916691) (lf 3227907) (lf 1876026)) (node (lf 63225878437907) (lf 68725987057741) (lf 3522881) (lf 16644874360))) (node (node (lf 113809185431691) (lf 125358554317000) (lf 9150666052578913616040) (lf 9664053264)) (node (lf 120407060603019) (lf 1695823) (lf 2007157) (lf 16912449566)) (node (lf 15637881001) (lf 1810645) (lf 3375385) (lf 16241279040)) (node (lf 12685090997) (lf 139103053717661) (lf 3359055) (lf 138554706460786)))) (node (node (node (lf 2617434119) (lf 16711622825) (lf 1089997568963535010) (lf 3539297)) (node (lf 12013723795) (lf 14027399367) (lf 110016824881924623227781164) (lf 113259898847256)) (node (lf 319523) (lf 53331750395921) (lf 942183) (lf 16107044899)) (node (lf 11879686315) (lf 16711950537) (lf 3162407) (lf 133054732320846))) (node (node (lf 2885804043) (lf 68723570860061) (lf 6913024039) (lf 3285391)) (node (lf 1252013892092182534) (lf 129206509478091) (lf 1657386792527921232) (lf 10469507100)) (node (lf 1482921) (lf 132506252353737) (lf 139104664527069) (lf 15435874350)) (node (lf 62125695688745) (lf 120410617757850) (lf 3359035) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 614467) (lf 66528037642281) (lf 3187075)) (node (lf 32437673631771) (lf 7315628109) (lf 64329148424243) (lf 524318)) (node (lf 3825541159) (lf 14698569875) (lf 3350935) (lf 16241279034)) (node (lf 16308920467) (lf 123709890977997) (lf 3227973) (lf 131956831289446))) (node (node (lf 1187857) (lf 56630151012359) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 119857170497674) (lf 1504245711217672206) (lf 112434528969722038816768052) (lf 1335354)) (node (lf 58827831877675) (lf 16443416725) (lf 3277083) (lf 14630469699)) (node (lf 9002857885867424759956) (lf 9298167940976811344028) (lf 3539279) (lf 9002857885867424759956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc23fdc4290939 0x19ea3fec1c50396 0x1ffe3fe86770386 0x1f7a400c31705f1) (w 0x20163f888038a3a 0xc1a403c2a704ed 0x6c2404c30b053e 0x19b42c3480b80ce)) (q (w 0x1732407c5cd101b 0x203c12b48118cda 0x2056076810a9027 0x205e3d986f50ec2) (w 0x1f0a40cc51d0d51 0x1ea40dc7bb0a3a 0xcac183481d809a 0x175e2b285d6903f))) (q (q (w 0x158c2ea482184b2 0x196a411c58f04b2 0x20962e8865b8cba 0x112a413c0ed0ea5) (w 0xe5c13b48298836 0x20b633685ac9057 0x20be3d580ed0eb1 0x43c418c80d0c25)) (q (w 0x147437a4833881e 0x20de418840e906b 0x184c2dfc66d0b7d 0x1f7c19286869073) (w 0x1bc419286729077 0x1784308859a907b 0x42a41fc269026a 0x210e0768841906e)))) (q (q (q (w 0x16b2422c51d0f75 0xb241db45ad9022 0x21260b88476908f 0x201a425c35d076d) (w 0x2136184880785c6 0x1902427c51d0fb9 0xcc413b48518cda 0xb0413b48538656)) (q (w 0x16462b2859090ab 0x165c42bc6550c71 0x177a42cc135093a 0x1276134849d10ae) (w 0x12122b7c61d0add 0x20b4320485789d2 0x21760e1825890b7 0x217e2d886470b19))) (q (q (w 0x1b12430c2350d9d 0x1d82431c255046a 0x103a432c7590a3a 0x14743b84867864a) (w 0x21ae076810c90d3 0x1f7a426c84d0615 0x60c0d8486d82aa 0x21c636d86dd10df)) (q (w 0x16da439c3350611 0x4d40ec85930cbe 0x7e60fc85188b6f 0xa7c148832904ed) (w 0x21de42f810c90eb 0x21e60d081a30a8d 0x133243dc5bf0b99 0x16c40d9487d8942))))) (q (q (q (q (w 0x43c2c6887f8ac2 0x220e28084f29103 0x221612b880f021d 0x221e33286670c29) (w 0x159c3314889881a 0x223630e861a9117 0x2246206888f8baa 0x191c2fd489384ae)) (q (w 0x17f630e85fc8bf7 0x6cc17e88958b66 0x161e4458586912f 0x173a445c8310819) (w 0x95a44cc6650cce 0x226e30d85630baa 0x227607a80f70025 0x184c44fc66d0c0d))) (q (q (w 0x228e2b185c49143 0x1624452c6670b81 0x228e451860c914f 0x227637f889d0ea1) (w 0x198a386c70d0025 0x1cb400948a9913e 0x1c0e38180129157 0x4a388c7110025)) (q (w 0xcb413b46ff8dfe 0x22be1448302915b 0x9da456c3df1159 0xef2458c3f107da) (w 0x20aa459c3e7057a 0x15842d8482b871a 0x21fe43f85d28b63 0x10c4219824f0a8d)))) (q (q (q (w 0x3ea45ac145028e 0x9da07dc0fd001a 0x1c5400940fd864e 0x74c114471584ee) (w 0x10c42198544916f 0x22ee17685449173 0x9da2dac5650b69 0x199c33248bd87ce)) (q (w 0x158e2b1858e917f 0x163e36f88930dcd 0x4d42de86610b29 0x230e2ed82689183) (w 0x231621884330a8d 0x1cb63ed872d0291 0x157e09a855f0b39 0x1676216843309e1))) (q (q (w 0x231e0d9882d0c25 0xbf2464c4ad0999 0x232e30985670bee 0x121a466c50109e1) (w 0x21fc12b48cf8836 0x234e33685f691a3 0x199c30448d58c26 0x1f9423287f291af)) (q (w 0x236e144830891b3 0xbf446ec5fb0b19 0x238625684d091bf 0xc24181804f00f5) (w 0x239616583b691c7 0x239e11b82350da9 0x23a63ac82350d95 0x23ae36882350ebd)))))) (q (q (q (q (q (w 0x23b635d82470e91 0x86a477c823021d 0x4a460c7d51182 0x1c2400948f18df6) (w 0x10b421984ee8e13 0x566093815891e7 0x23d60b6817109a5 0x134426782a908e9)) (q (w 0x1bb406f86ca91ef 0x10cc29948f98eb2 0xaac26948fb885e 0xb8c1a348fd854e) (w 0x23fe184830b054e 0x1082480c5610c89 0x1e92481c0530912 0x241636387c507a2))) (q (q (w 0x241e0d081a90911 0x242621882ed0971 0xc22485c66d0c5d 0x60c115490d851a) (w 0x70412c490f847e 0x244e43f82589223 0x18ba48ac85b0981 0x214623e84c110a2)) (q (w 0x18ba48bc48d099d 0x12da317c2551022 0x173412a49198862 0x247632f85509237) (w 0x247e09a80050b26 0x6d2490c1b709a1 0x173412b49238306 0x6c42d68256924b)))) (q (q (q (w 0x154c2a88004924f 0x154e45f86428aa3 0x95a016c02d0611 0x199c2d7492990f6) (w 0x8aa2e0c5c11257 0x24b612a887b90f6 0x24be3b081830e8d 0x171a498c32f04ed)) (q (w 0x10b420f45658aca 0x16fc331441f825a 0x144029848a8b8f 0x24d6164830a9267) (w 0x24de026804f0915 0x174a49cc4a1090d 0x9642b0c6450ac2 0x12842a2493b8986))) (q (q (w 0xf8e1f188bc927b 0x24540d848bd876e 0x18be317847a927f 0x170c4a0c6470c65) (w 0x152c0fd85449287 0x250e4a1822a928b 0x152a4a3c6670c61 0x119c2664949891a)) (q (w 0x216e42d81b09297 0x152a318c92b0c61 0x197c300492b86fa 0x197c2f746018bb6) (w 0x9a415b85db0bdf 0x22b61ee88ac929b 0x15224a7c2c9077d 0x70434549518a1a))))) (q (q (q (q (w 0x25560e189538e86 0x14f24a9c7ff12a5 0xe2413b4957891e 0x256e1c3828312b3) (w 0x130a4aec35d077d 0x24540d9495f891e 0x2586144830a922b 0x1afa4b1c3df04ed)) (q (w 0xbc1c34965847e 0xddc13b402b8056 0x25a617582a712cf 0x11d24b5c2830605) (w 0x25b626684d102ea 0x9da4b7c37904ed 0x93a4b8c389071e 0xa2c1c34973834a))) (q (q (w 0x25de1cf827692eb 0x8824bcc2a104ed 0x60c3a54221827a 0x25f6026801292f7) (w 0x3f21eec3dd12c5 0x216c26140fd865a 0x1a5e34b801290b7 0x159e2b386630a79)) (q (w 0x9a4002891d0bb5 0x4de09b80128bb7 0x14ca19fc33f04ed 0xde42a2491d88aa) (w 0x1076216841c92c7 0x10024bfc89b0815 0x19221ffc3ff04e2 0xb0c1de44018c3a)))) (q (q (q (w 0xdf4277498187ce 0x26161ac83bb1307 0xe1a4c3c2c90605 0x20c420549898542) (w 0xf044c6c10b1317 0xd744ae83b701ba 0xefc17283ba931f 0x264e05080f89323)) (q (w 0x16224cac23f0455 0x229c08649978cce 0x266e20d84ee9333 0xb4a4cec8a70455) (w 0x267e1dd83b700a6 0x12da4d0c24704a9 0x159c30344b785de 0x235420445678756))) (q (q (w 0x269618b89a385f6 0xda4d3c48f08f5 0x134a01bc023054a 0x265c30442a588ca) (w 0xe6e1cd89768c13 0xeba19fc339067d 0x12da4bbc2b101c2 0x12de26984cd034e)) (q (w 0x18ce31986470c15 0x23f426784b104ed 0x26a641b810c932f 0x42a4d5c0690632) (w 0xd4c16849ad81be 0xa241c349af84ee 0x26ce1e383ae9363 0x26d6184802711c5))))))) (q (q (q (q (q (q (w 0x26de029804b060d 0xeb44dcc8a10815 0x26f625384849377 0x100430d49bf857e) (w 0x117c0e484c08803 0x27061ae873688bf 0x270e20788d505f1 0x1cfa4e2c317097d)) (q (w 0x27263a389c78a3a 0x272e0aa84690899 0x1d0a4e6c313081d 0x5b40ac49cf862e) (w 0x274e28e874693a3 0x199c4eac6150815 0x276629b89d78cca 0x100425f49db878e))) (q (q (w 0x178c13449dd8816 0x277e1e0840a8bc7 0x27224f0c0c70d31 0x226429e49e38716) (w 0x279e11b872e93cb 0x175c4d049e98e62 0xc0a4f6c61f13d7 0xa418149ef861a)) (q (w 0x9418549f1860e 0x102a4f9c9750516 0x8fc11449ed93da 0x27de1bc84ee93eb) (w 0x278e4f189f98836 0x27cc183897d0915 0x27ee18b840892fb 0x77c37d897d0e6a)))) (q (q (q (w 0x14dc33286670c2a 0x1d2427784f509ee 0x1034418810c8ccb 0x1b6c33b80ed064a) (w 0x27c4031801300ee 0x20c639786fb060e 0xe1c05c88430db5 0x24744ee497d8e5e)) (q (w 0x274c39a8317043e 0x7740a488310e7e 0x1cf437d84eb03be 0x276248ec3c70e86) (w 0x199448e84f309ee 0x12ac17682e7091a 0x1d241e384a30e86 0x1cf44f18277094e))) (q (q (w 0x247618b84c28ccb 0x274a4ecc04d031d 0x1ce44fec73f0722 0xedc39b46658cca) (w 0x9dc17782e70cca 0x1132332c73d13c6 0x14644ffc46d02aa 0x13bc27a81f50292)) (q (w 0x129c25586650836 0x1cf437d89e304ee 0x20c61b088308ccb 0xeb44f1c8a10819) (w 0x280639786db01da 0x2802501c8890a79 0xf1c4188735062e 0xd2425382ed0e92))))) (q (q (q (q (w 0x9da418c7430cca 0x1cf44188a0186aa 0x186420648318cca 0x103a502c6450c8e) (w 0x12fc32286470c32 0x1ce2503c30d0c8b 0x128c50048319062 0x20c6332873d1062)) (q (w 0x199439e82e71401 0xe4433289c11062 0x280639f89d31063 0x1cbc36d80ed1375) (w 0x282e1b782769413 0x13c2506c3910e71 0x9a2507c50503ba 0x184c20545df8bbe))) (q (q (w 0x284e4dc83aa9423 0x154e25f85530a6d 0x2126225884908a5 0x14e250ac455097d) (w 0xe043324a178a4e 0x280439e841b1092 0x128c50548319062 0x1996332873d1062)) (q (w 0x8b4418c0ed0db5 0x187439785c51403 0x1cd418b84090c36 0x121c242817b057e) (w 0x14040e98749078e 0x1d0c33284ef09ea 0x16dc04c83ac9433 0x8f411d822302b6)))) (q (q (q (w 0x13dc282853b0292 0x181c50081d309e6 0x187433685c50cd2 0xf1c204861b0c26) (w 0x1cf439d86fb0df2 0x14042a2422389ae 0x19a411187488cd3 0x1cbc183830d05d6)) (q (w 0x12240bd818d009a 0x4f40ac4223857e 0x13cc297820d031e 0x286e00981df0192) (w 0x27cc24486fb0446 0x25f2111c665057e 0x14bc106497d8522 0xabc2444a1d89e6))) (q (q (w 0x28044008a1f82f6 0x187433685c50bee 0xf1c204861b0c26 0x241c12745f7862e) (w 0x19a42a383f905ca 0x13ac0ee85f70e92 0x9e43978a1d03a6 0x25f401580cb070e)) (q (w 0x88c39a83170cca 0x1d0c39e82771432 0x26dc50d84888447 0x1cba2fbc6fb13e6) (w 0x1714244817b132a 0xc5c204861b0c3a 0x1aec3a485f70e6a 0xf041f482eb07c6)))))) (q (q (q (q (q (w 0x264416180dd076e 0x9dc33282230e6e 0x88e50687430e7a 0x1cbc2fbc0ed0459) (w 0xb0c1ef83b68c37 0xc6c08a86768cdb 0x14140ee84f292fb 0x280607683ae932b)) (q (w 0x28661c380c70745 0xeda2f0c5e104d1 0x7d428c4a1b8586 0x95250ec4ef09ea) (w 0x158412b4a218432 0x1cfc11189d29447 0x13440cf89d88447 0xafc1948489060e))) (q (q (w 0x6dc19e84d093b3 0x3b44d5897f0cee 0x1b6c398872f046e 0x88c4ec8735078e) (w 0x1bec39e866504ee 0x5224e4c9c9141a 0x7cc48384cd08e6 0x13cc2a382e505d6)) (q (w 0x1d244e985010cd2 0x1cfc33286fb1392 0x2726111873d04ee 0x276618c80691345) (w 0x1342506c0ed0e5d 0x144175818f033e 0x122437d8991076e 0x18041344a258586)))) (q (q (q (w 0x272451287368c03 0x199439e82770446 0x232e465840e8447 0x88a4e4c61d0c19) (w 0xf0420642238716 0x9544088606944b 0x74c0bd861a8c0f 0x20e4114461b8db6)) (q (w 0x20e607688118816 0x121c242805505a1 0x1cc410c89e0944f 0x141c1f6854493c3) (w 0xf1c2a2874887db 0x88c4e94a298782 0x22c42a242238e7e 0x28ae0d0818e93a7))) (q (q (w 0xb942a583911439 0x28ac39e89f704ee 0x233c20d848500aa 0x27de37d86650446) (w 0x187430688311365 0x183630d872f0b8a 0x1d2230dc9f90445 0x171c29d460d8c1a)) (q (w 0x1cdc2a5860c8c3b 0x186c13b82c305ca 0xabc39e89f70e72 0x13d424280551456) (w 0x199411188cf0836 0x119426642238df6 0x186e034810c8c1b 0x1bee03488df0219))))) (q (q (q (q (w 0x78220ec12d0839 0x10cc28a41e18256 0x145e21985168a2b 0x63a210c12d0841) (w 0x10cc289418f8252 0x7e621981f88a27 0x12d228cc4330a31 0x10bc23b44b58862)) (q (w 0x12e621884b888ef 0x28aa23ac42f08e9 0x4840c448df8256 0xa0612e82808313) (w 0xae215dc25f0575 0x97c15b42b984be 0x62e090818a856f 0x13fa231c42708c5))) (q (q (w 0x48c0ec44ff8856 0x127e214849e83b3 0xd4224dc4290935 0x4840c3435184c2) (w 0x54608f8150830f 0x16da20cc1250831 0x1c9c46045b78246 0x240e09689029183)) (q (w 0x122adc55b0009 0x1554002455d8aba 0x155e2ab80048aab 0x4d2002c5590009) (w 0x165409a45598b26 0x16562cb81348b27 0x4d22cbc5990269 0x177413441358b36)))) (q (q (q (w 0x16662f6829c84d3 0x148214ec5eb0539 0x195c290459b8ca6 0x17ae32c85208bbb) (w 0x160a290c6510a41 0x19742bc45838cce 0x166632e85988af3 0x15c22b6c6470ad9)) (q (w 0x17642bd45718bb2 0x16162ec85848af7 0x17922ecc65f0c41 0x197c2cf45e58cbe) (w 0x169632f85a48b3f 0x188a290c65f0a41 0x19842d345ed8cc2 0x155633085548b4f))) (q (q (w 0x9a22c9c6610b25 0x19542ab42698cc2 0x165632a85948aaf 0x18922efc6550bbd) (w 0x18fc31d46218c7e 0x1631f80048c47 0x17ca2cbc63f0b2d 0x18442ad45f38c22)) (q (w 0x178630885e08ab7 0x15722ddc5cb0b75 0x49c009455d8b96 0x4ee09d8012824f) (w 0x4a096c12d0025 0x4ac00941298252 0x4e609c80128257 0x4a2e5c7050025)))))))) (q (q (q (q (q (q (q (w 0x1b6400946118e26 0x18ee38c80128c4b 0x4a31fc7250025 0x1ae400946478e42) (w 0x194e39480128ca3 0x4a32ac71d0025 0x2c0a440138cea 0x3e00781488017)) (q (w 0x1062008c0110291 0x10820a4c42504c6 0x1444814419885a 0x195e0ab84528843) (w 0xa3c32b4659851a 0xe0432b81288cbb 0x88c467805506c2 0x27f4332841b090a))) (q (q (w 0x294147812a8caf 0x4f423a84d28cbf 0x27d223ac919034e 0x2c095466181c6) (w 0x8d412a4667801e 0x1ae607186ba8ceb 0x11fa36cc2ef09a1 0x18240864705844a)) (q (w 0x7642ad85b88e27 0x1c76256896c8e33 0x13d2390c3711305 0x432392c4f106e6) (w 0x240e17f872991ba 0xb524c1c10d0db5 0xc2418189f5809e 0x256639e895893ef)))) (q (q (q (w 0x133426981a71231 0x28ae40a86da93f3 0x18241d84a2d8e5e 0x15240d484b4945f) (w 0x28ce3ff84c29463 0xeba51ac2450abd 0xf44071853d1152 0x8dc5114a37847e)) (q (w 0x28e61e889769447 0x24ea51dc9010985 0x19dc3ff82190636 0x1cc408981150d32) (w 0x27841a489b09277 0x175c44f89a1075a 0x38429e866b0cc6 0x14d435d88ed07a2))) (q (q (w 0x114251ec7470e62 0x13041448455136a 0x86412c85d31202 0x44c08a86990ffe) (w 0x1d1c39886db147a 0x28fe4f28256947b 0x18a2520c41709e9 0x1cba521c1490aba)) (q (w 0x28ca522c2b1146e 0x1d0424788d30c82 0x1a436d4a338cae 0x45433b8a3305f6) (w 0xac452286bb12fa 0x195c3a08743091e 0x14f42c3810c92fb 0xc9c1c88a3c8b0f))))) (q (q (q (q (w 0x25644fe897d0e6a 0x195c3a08743091e 0xac4457873492fb 0x6dc12b4a33855e) (w 0x26664cc822a947b 0x29161a8855d0c09 0x6405d81850796 0x43411583af0762)) (q (w 0x20342df889f0216 0x3b411b82550b9a 0x135c37c87330e5e 0x1b6c10c83391466) (w 0xe4c3a386990e62 0x27f432b87410722 0x23c21e5c95912fa 0x25f600780110016))) (q (q (w 0x74c523c34909e5 0x1ca639482fa9493 0x19dc36d8a0d00d2 0xcec19387350562) (w 0x256432b8741061a 0xda422e85da8677 0x14ac03780190176 0x43408583af0762)) (q (w 0x1744406889f0cb6 0x8bc50682550b9a 0x1cf44e9854b09ee 0xb5c37c87330e76) (w 0x25641e5874907e2 0xd2452043698432 0xec423d8a4183a6 0x16fc44f890b0452)))) (q (q (q (w 0x1cbc11a82550b9a 0x2034031810c9497 0x95414485cd0612 0xda41178a0d0e6a) (w 0x1cc410c8a330a96 0x1d1c32b874113fa 0xfc419d83930d32 0xda61e5874912b2)) (q (w 0x24ec35d80e11495 0x123417388af0e6a 0x1cc410c8a3306d2 0x1a643a3874113fa) (w 0x1d0c4ac833b0726 0x14aa1b4c6db0cae 0x8bc22a8255104a 0x274c2a584cd09ee))) (q (q (w 0x1cc410c8369095a 0x1d1c19d83930d32 0xf2c3a483f10e7a 0x12da19dc39112b2) (w 0x6dc51f436988ca 0x119426684d3091a 0x20964a3847a8797 0x1cdc1ef82e31095)) (q (w 0x74251fc9590676 0x13442a58469034a 0x1aea525c4ad099a 0x269c49d863713d6) (w 0x23c249dc731091e 0xe1c4f5c0c90196 0x24ec3a184cd0886 0x1cf43a48a1d082e)))))) (q (q (q (q (q (w 0xbe249dc7470e82 0xe1c23d8279097a 0x42c27a80b9082e 0x12f606e86db1326) (w 0x115425e84cd0e85 0x234c485865b0a56 0x9542e685d1101a 0x152c27b822f020a)) (q (w 0xb9c39a893b13a6 0x86415782c5057a 0xd7434c8991076e 0x1d0439e87310726) (w 0xf7c13889fd0cae 0x1d1c4ac833b0e6e 0xe1a19dc391147e 0x9e417c44bd851e))) (q (q (w 0x195e24685368ba3 0x1d1449dc51b0e8d 0x209641285f892b3 0x159e24782b10acd) (w 0x96a4fec51f0e7d 0xeb212dc66b0bae 0x198629d866109be 0x42c51fc80f04a9)) (q (w 0x293e08586da949b 0x122c528c1a30971 0x151424684be94a7 0x26dc4f888f094ab) (w 0x28c42a243b5876a 0x3741de4a318a1a 0xeda52cc2af14af 0x38c3304a5b855e)))) (q (q (q (w 0x7ec2a5466187a2 0x297e0fd851494bb 0x152a530c029070d 0xec252fc54514be) (w 0x1b6c076840f1142 0x99c1a848a18e5e 0x15742f486050502 0xebc00e803d012e)) (q (w 0x1212531c8010756 0x28f42674a6585ca 0x11ec0cb849e94cf 0x1754446840e94d3) (w 0x25f2533ca6714d7 0xc34533497d8e7a 0x1cc44be8469099a 0x152c284822f049a))) (q (q (w 0x1aec1e084ad1452 0x25fc3984a678792 0xbac11784d1036e 0x29b625685450a8e) (w 0xeaa300c60106a1 0x741404a6f8562 0xc5c17d880114e3 0x176e03985da94e7)) (q (w 0x17a253ac2550e61 0xf453bc01d0aba 0x200417d8a73069e 0x29e618b83ab075e) (w 0x29ee1fb83f904ed 0x283436d4a7d8a96 0x121415783aa94ff 0x2a06111841b0692))))) (q (q (q (q (w 0x742f480970ab9 0xeac1d78a838086 0x11fc4d28a731002 0x27743a0845d0562) (w 0x1be4399848d0cca 0x5244124a85862e 0x17842f3862714e6 0xddc4b1482584d2)) (q (w 0x29ce1a48a0892c7 0x18ba543c96314bd 0x13bc34c84170432 0x14da317c73d1056) (w 0x18e424d4a89891e 0xa1c233844a8937 0x2a36143844a9517 0x2a2a547c26b144d))) (q (q (w 0xaa42674a918836 0x2a443324a9389a2 0xd8432e88f0952b 0x12145138223058e) (w 0xbe254bc41b1522 0x2a0c538c2fb14e2 0x26941d583af1002 0x20a43a082b108fe)) (q (w 0x2774149828708aa 0x1be4399848d150a 0x2a02541c73f062e 0x2a161d2841b151e) (w 0x1d041588a631349 0x227c4858a83150a 0x1474309873f11a6 0x1be439983170812)))) (q (q (q (w 0x24ec3a2874705ee 0x14dc256874894c7 0x1cf41b3836b04ee 0x106c50e4a83891a) (w 0x2a3e54a8a96950b 0xf400e80971485 0xbec1d783ab08f6 0x234c44f890b05f2)) (q (w 0x290e15884090c26 0x2a0a54bc88d0815 0xeac04b860113ae 0x26e4399873b075e) (w 0x11ec54b86349507 0xc3c5418a8b082e 0x1ccc2468a430626 0x2a3c3a082b10df2))) (q (q (w 0x1d0c3a3851d0e7e 0xe9449d874514c6 0x99c5384a4385ee 0x155430185e706a2) (w 0xf400e8097000a 0xbe417d83af0756 0x102430988d3113e 0x8342238a1884cf)) (q (w 0x25f410789e103ba 0x115423481cd0a56 0x111e3a384cd09a2 0xdac20586170cb6) (w 0x25c1a4860106ce 0x1ccc39d83af0756 0x2a3c3a082b1080e 0x252c17b83a50e8a))))))) (q (q (q (q (q (q (w 0x19dc2058613113e 0xc34189830f0632 0x1d041588a4304ce 0x1d0c28e873f151e) (w 0xbdc37c873314c6 0x24ec3a283a50e8e 0x278620d8484812f 0xde4521c35509dd)) (q (w 0x105c545827714c7 0x2a543a082b108f6 0x1d24533873d091a 0x5542284a83878e) (w 0x290a54dc2871533 0x44434c4a438a0e 0x9643988a9d8432 0x119c26981b70e62))) (q (q (w 0x1cc4117862e953f 0x9dc28383550a92 0xc3418c8677153e 0xf2435d83c10e7a) (w 0xac41e3874914ce 0xbdc1d28a8f0e82 0x2a0c31b85d7091a 0x1d1404b851d0e7e)) (q (w 0x223420787471276 0x1cfc04b8a830c6a 0x24ec3a287470a3a 0x9dc2348a9a8c5f) (w 0x934125850712fa 0x299c317854b1452 0xf2435d83c10e7a 0x1d1404b83c70e92)))) (q (q (q (w 0x1d1c28e873f1276 0x20a43208a148c5f 0x2094538874111a6 0x179c18b873f0e8a) (w 0x9a6399873b04d2 0x179e0ee850909e1 0x20a4254846f12fa 0x9a415887410836)) (q (w 0x1cfc3a28293050e 0x11743224269891a 0x19943a082b1104a 0x1ccc39d848d04d2) (w 0xf0c1e2893b0e8a 0x147404b83c70e92 0x18bc3a183170e8e 0x95454e87fe84d3))) (q (q (w 0x1cc430f85d704ae 0x1d1c2a5822f081e 0x1aec1e387490782 0x1d0c18b82690792) (w 0x23c204bc0970c5e 0x2a44111426981ea 0xb0c242445d86ba 0x3dc478446f8946)) (q (w 0x18be1db83bd06be 0x12f2412c317081d 0x36c10644bd8196 0xde415084490746) (w 0x32427984f5070e 0x14c25e88f10142 0x1d141ae83b70776 0x1d1c28e851b0e7e))))) (q (q (q (q (w 0x25c39b83c1080e 0x28562af862c81b7 0x2a0e4ae80f70809 0x8dc547c9d70a75) (w 0x102a54dc7310e5e 0x8dc54ec255111e 0x2a6c293872f0e62 0x111a54fc74701b6)) (q (w 0x111e1358271095a 0x119c4c4820b08a1 0x13dc223420b850e 0xedc53682e31496) (w 0x196c10583e3133e 0x1cf422e840b0c2e 0x20a2223c35d080e 0x88c22ec2870556))) (q (q (w 0xabc2e88a189543 0x267c1db826b04e2 0x26b439745d185ee 0x1aec1c380b90db6) (w 0x17441f183eb050e 0x184c2c888d31542 0x1d0c18b84090c3e 0xd7454f8749088e)) (q (w 0x147428d873f0e8a 0x101c3a382f70e7a 0x25e06d80970e6e 0xb3c135826d1505) (w 0x63a06dc35d0446 0x3dc4ae44478342 0x114c151844c8ba3 0x2a0e11a897e8547)))) (q (q (q (w 0x102a54fc1fb0a31 0xc342664aa187b6 0x128442b893c9547 0x27841728a2690af) (w 0x12343224aa58836 0x2aa6445810a954f 0x2aae15382ab10f9 0x31606280c311e1)) (q (w 0x27e2556c0af014d 0xcea557c26b08ce 0x1ce44ac8ab1871e 0x119c20f4097812e) (w 0x2566250887d144e 0x247a559c55f0c9d 0x2ec55ac0bd00de 0x4340cc82410392))) (q (q (w 0x164412a82590216 0x6dc48b42418bae 0xfa41f28276922f 0x122c1778a50956f) (w 0xe5413b4a51890a 0x83c27b85329573 0x175c45f82550a76 0xc34206861f0c2a)) (q (w 0x16a40c44abb8796 0x119455d4abd8b2a 0x221e443853c9577 0x280e1ed823f1405) (w 0x19da55fc4ad0a89 0xda43a14ac1839e 0x1cf418683171587 0x280c55b86ba958b)))))) (q (q (q (q (q (w 0xad423181870526 0x269c23e862d0b52 0x13ec26c855f0b2a 0x14dc29e81670332) (w 0x1cf424784bf0986 0x184c48586f90e76 0x185445f86191202 0x9620b3c3c1081a)) (q (w 0xd7c47842b5841e 0x13ee225844d005e 0x1334316c36f100d 0xef416784fb0906) (w 0x13ee232873d0776 0xe2c1db82c304ed 0x280e22582a10702 0x964563c20f0a65))) (q (q (w 0x6dc403873106f2 0x1cf424184cf099a 0x128c19e84cc9593 0x103c4478ac89597) (w 0xedc1b78ab89593 0x120c5518ac89573 0x26ac33b8acb1572 0x119427d8a0301ba)) (q (w 0x120e39c80970e7a 0x9da27dc4a30909 0xe2c13b4a0388e2 0x24455a4aa3872a) (w 0x8a40e481c703ca 0x95c12a810b021a 0x175c2c8856501ba 0xb0c34c861f077a)))) (q (q (q (w 0x8dc5518399081e 0x1d0c398872f062e 0x1cf428f873f0906 0x25c37c87330e76) (w 0x1cdc36d87390e8a 0x11ac22544838e92 0x2a362358a8c956b 0x9da15ac5d70569)) (q (w 0x176a55cc3a1073a 0x128c26645db80de 0x119455189691593 0x25c39e851f0e7e) (w 0x37c1154acd8e8a 0x1cc439788ed159f 0xfa4244817b0d76 0x159455182c305de))) (q (q (w 0x25c39e84090c3e 0x2b343a183170782 0x1cdc36d84830e72 0x12a4483854a8907) (w 0x1214210818e959b 0x26042538acd0912 0x25c39e8aa30586 0x25a568c4830e6e)) (q (w 0x120c56883e3072a 0x952241c7370e7a 0x3d41dd4ad1846e 0xb14478835f15a7) (w 0xf6c1e54ad58c5e 0x1cc435d88ed100e 0x2a8c3a48ad5076e 0x95a1e5c38b0e7a))))) (q (q (q (q (w 0xa3c1e548ed846e 0x25c232844b0702 0x296c4e143cb8832 0x112c52dc2790702) (w 0x186448084bf08aa 0x1d0c2478317081e 0x1d243a084190796 0x1ce439b874513fa)) (q (w 0x75c48f43cb8906 0x43411481e500e6 0x175c2c8856504aa 0x2b660e9820c95af) (w 0xedc25688070999 0x112c1c08aa30716 0x14b452a4adb88ca 0x8742994a5588aa))) (q (q (w 0x61456b4add8a1e 0x37c11582570392 0x152c11787310e5e 0x2b744be81910966) (w 0x55c0aa8ad50d76 0x2a8c52d8a55089e 0x18642eb85651202 0x1d0c18b88250c3e)) (q (w 0x1ccc39d873d15b6 0x168a227c0970df2 0x113c4fe4a558ab6 0x1ce439b87450796) (w 0x120c3a084190db6 0x2b140b38ac28797 0x1d0404b8523086a 0x27f439e89690e92)))) (q (q (q (w 0xf9c55141678e8a 0x1cf424183cb02ce 0x59e39c8737012e 0x23b21e5c2c31379) (w 0x59a227c7310ffe 0x152a0b3c0970722 0x26f62548483849a 0x28341fc82410d75)) (q (w 0x1ccc39d873d04ee 0x954117854b0df2 0x288c26242418bae 0x2b0e22184849447) (w 0x1364562c90b134d 0x123c25f85530c82 0x1cfc2328743062e 0x1d1404b84550a3e))) (q (q (w 0x59c1e387410562 0x92c126897c89b3 0x1b6c07681868aa7 0x34c0f580ac830f) (w 0x2e436d80e101ae 0x142b98387015b 0xd3c13c82990a76 0xf41a484db0696)) (q (w 0xeac17c8a79003a 0x1be439989a51366 0x227c469861f0af6 0x102430a88bf0c26) (w 0x293a069c3c7062e 0x2b0c1c340d78172 0xabc1a483a901ae 0x29e653f83ac949f))))))))) (q (q (q (q (q (q (q (q (w 0x164444f80d3149e 0x277430f8613091a 0x11943a183170812 0xf1c21a845509b2) (w 0x1d141cc869902ce 0xa6405640d3812e 0xe1c29d85731186 0xd2c1a780050aa2)) (q (w 0x7401e834909b6 0xbec4d983ab04f2 0x234c44f88bf05f2 0x187c30986150af6) (w 0x1be4399873b0812 0x279c4bf40ad878e 0x1d0c39884d3036e 0x1d1226cc30d062e))) (q (q (w 0x11842cc40ad815a 0x177c2ca803304fa 0x8ec0c485a90aae 0x14dc29d822d0932) (w 0xd2c1a784e50752 0x1be4399873b09b6 0x25fa019c2b30562 0x20c41d64189846e)) (q (w 0x1cf455182d70066 0x25c3a283990d32 0x227c30f85650c2e 0x102430a88bf0c26) (w 0x1cc2019c167078e 0x128c26781b711da 0x175c39780330e86 0xac43a084090c3e)))) (q (q (q (w 0x34c1e384d9015a 0x2a8c16b83990d32 0xce0b380970e7a 0x129c2a283f90235) (w 0x12042d58186815b 0xf41a784e10ab6 0xbe41d783ab003a 0x184c469889f1216)) (q (w 0x26944ee84090926 0x7618b86f90e66 0x1aec2a98aa70a9d 0x1d0400e83c10792) (w 0x11b43a18317015a 0x59c22a852d08ca 0x2a8c39c80330e92 0x25c3a283990e7a))) (q (q (w 0x34e1a483b0803b 0x9e405c889f070e 0x103c4e188410c26 0x19dc5658743062e) (w 0x59c36d8a0d1356 0x61e04b873d1546 0x112c1a7c2791385 0xc5c46487428753)) (q (w 0x61c20c83a9061a 0x1ce40198749003a 0x7639e80971546 0xf041e489bd0d75) (w 0x2b629680ac830f 0x85410882330ab1 0x159412085510456 0x210430f80bb017a))))) (q (q (q (q (w 0x2b2c3a18317081e 0x28344d58677015a 0x1cec39787310db6 0xe2c1ca86f90e66) (w 0x5ec15983990d32 0x25c55184a70912 0xac43a082af0e7a 0xcc3a48167003a)) (q (w 0x763a289fd0e72 0x72019c33f1591 0x88a00ec0970722 0x7404b839514e6) (w 0xe5411189c1078e 0xeaa056c097003a 0xd8c27a416793c6 0x1ce405687488483))) (q (q (w 0x1cbc35c89ba815b 0x19a4514834907f2 0x2a8c1ca84a70446 0xace39c85010e7a) (w 0x1cf433283e30cd1 0x2b41598737072a 0x273a056c097003a 0x1ccc39f826708ca)) (q (w 0x123c4ee42b38df2 0x284a230c3170753 0x107427784938692 0x7426b82b3086a) (w 0x1d041e3852d0562 0xad429944d9812e 0x25f420585050c3e 0x1cc40db81cd039e)))) (q (q (q (w 0xc643a1867709a6 0x1ccc133830d062e 0x25c00e84d70df2 0x10dc562861284cf) (w 0xad618b84610812 0x265c0db81890e61 0x89424044378e7a 0xbe41d7853b087a)) (q (w 0x234c44f890b117e 0xac420486130c2a 0x2b0426944db878e 0x25f426d830d0632) (w 0x13bc39784f7086e 0xe2c00e8a73132a 0x25c13382b50e86 0x135215ac2b1078e))) (q (q (w 0x136e2588437839a 0x99c21a841d0569 0x13641e387410562 0x136611b8aba856b) (w 0x1d222b9c4f71535 0xad639c80ad056a 0xf242a485530d75 0x1cfc159846d0782)) (q (w 0x1d0c18b88a08567 0xd242498a29095a 0xac421a841d09de 0x29ac12a45998e82) (w 0x1d0c11783170e62 0x83c1e08a670a92 0x1cfc159853304ce 0x135c39e8aa30b32)))))) (q (q (q (q (q (w 0x25c28087410562 0x2b439c82b5003a 0xace48b847a84cf 0x13bc3a184650839) (w 0x1d0422a852d08c2 0x14cc10084f2856b 0xbbc17383b688c3 0x73c26d897c8b33)) (q (w 0xc3418c84d50cee 0xad42b9846089b7 0xad600e835d012e 0x1d242b9c3e70cd1) (w 0xd745518599056a 0x1ce400e80970e7a 0xad61338737015a 0x1d0c05c83171081))) (q (q (w 0x10742218465070e 0xe1a2d4c52d09de 0x37452d88410172 0x141426d45ab8776) (w 0x16ac18b874308c2 0x166406e86db0b52 0x1cf41ae8aa30776 0x2b439c8097003a)) (q (w 0xad41e082670e6e 0xd742cc8aa2815b 0xad6175827684cf 0x99e55182670ae5) (w 0x1332230c24304a9 0x12bc2a344db85c6 0x9dc25686688ae7 0x16ae20d8a8c8b53)))) (q (q (q (w 0x74056839f0675 0x1ff4262401d812e 0x102433b86191202 0xc0c3a1830d0656) (w 0x2a8c1448465057e 0x1d1439e851f0e7e 0x25e00e873508aa 0x1cba056c23f0cc1)) (q (w 0x13844d3433b889e 0x119451987430756 0x184c39f889f1216 0x1d243a2840b0a3e) (w 0x1d0a1cfc7370e82 0xe7c18683290752 0x7439a873d1546 0x25c3a084550e92))) (q (q (w 0x1d0c18683a8873f 0x147c39f8465115e 0x1cd439e8aa3057a 0x1d041cf8455003a) (w 0x1d143a48739012e 0xafc45789fc812f 0xcea1cfc73d1546 0x10243a1861f0bae)) (q (w 0xe7c18683290656 0x7439a873d1546 0xe7e25182768677 0x112a19dc33b0e89) (w 0x1cd44fe83a98512 0x1d2419d8419003a 0x25e39c80970e8a 0x151219dc36f108d))))) (q (q (q (q (w 0x1cfc45782e505ce 0x25a445d444f8a3e 0x25c00e8735089e 0x14b439e8aa30e8a) (w 0x25f44b48acc8c2f 0x114415f8155115e 0xea41448add0832 0x2a8c3a2851f0e7e)) (q (w 0x1cd430b86618e7a 0x260a04bc097003a 0x68c0c7461780c6 0x1e403b88f08d73) (w 0x230c2f782b88df3 0xdf41b988468573 0x17be518827686e7 0x1b6a059c0b303fd))) (q (q (w 0x37430b41ff821e 0x20c620084c28ffb 0x7fa45dcab70779 0x232603181ff8172) (w 0x245e13b84a714bd 0x122c026c04d060d 0xddc19d4983859a 0x269614283028677)) (q (w 0xef227dc2bf09f5 0xed24e7c2c90ffa 0xb2442383bd0146 0xd4c06489b0876b) (w 0xb2c013827711e2 0x22bc18482ab057a 0xff24eec2890e7a 0x7242af49e384da)))) (q (q (q (w 0x25c49d49e7838e 0x7942db40978e8a 0x9540e48093141b 0x25fc0e388151072) (w 0x1cbc39886db046e 0x175c26b873b1412 0x88a41cc61f0b22 0x1cda514c35d072a)) (q (w 0x1d2439c8a291072 0x1ce42058743012e 0xd7450487369073 0x28a620e84ef0692) (w 0x185445f89e90a79 0x28c63a48741091e 0x19362f0864d09fd 0x1ce441c8a310815))) (q (q (w 0x278241cc7470e86 0x290c3328277057e 0x16ae20d873d0b56 0xd2406b89890445) (w 0x1b6c3978a0901da 0x28c639e82669413 0x16445188a090e6d 0x2132504c40b0c3e)) (q (w 0x1cf44d8838b1192 0x227c53c4a318512 0x28c41a489c10c26 0x1cd4514861f0b22) (w 0x20e45048501003a 0x102c39c80970e8e 0xb944b348398e72 0xb2c4c786da9383))))))) (q (q (q (q (q (q (w 0x2e400e873513d6 0x1cdc1ae89b1131f 0x36c134840493d7 0x27cc1df826b04da) (w 0xd741648223108e 0x9a6155884881b7 0xa2439e841b1052 0x26c405c8a2c93e7)) (q (w 0x187c2c88a731413 0x102c00e87350e72 0x25c39c89eb0e72 0x20aa4f5c01d0e6a) (w 0x27ac4e34a29857a 0x2acc27f48399072 0x28b6166830693d7 0x133240fc2bf103d))) (q (q (w 0x11944578a3185ce 0x24844bf4a338652 0x27a429e8731091a 0xca42058615117e) (w 0x7439a873d1546 0x27a63a488390e72 0x24c2527c2bf0605 0xcbc4b549318652)) (q (w 0x27a64f4874692d7 0x1284555896304ed 0x1cc4410861e94b7 0x14cc0db820f0816) (w 0x134a410c47111fa 0x11942998a7382e6 0x12bc0f9841d12fa 0x258c2a484f309de)))) (q (q (q (w 0x296c13b837706de 0x25f6280873d14da 0x175c299820f14e9 0x152430f84c7045e) (w 0xc344b484090cd2 0x140439e882112fa 0x25c39c874713d2 0x27d418448219072)) (q (w 0x26c24bec289115e 0xaf406287370926 0x271c45782af0582 0x1ce413582710746) (w 0x2084291801d0e6a 0x2a445408736818b 0x26c206dc0db152a 0x36c4be835d03fe))) (q (q (w 0x36e144830900c6 0x1cf413b83550445 0x227c06d89c683ff 0x102c30f86130b22) (w 0x20e404b8739018a 0x316410801d0e6a 0x36e4d880b91455 0x1cbc06d898f0e6d)) (q (w 0x1644277841d1362 0x7fc30f835506f2 0xca4197840904ee 0x1ce439e80c5061a) (w 0x7439a8839012e 0x36e14189f6818b 0xb9c23a422384d6 0x1cbe51889f888eb))))) (q (q (q (q (w 0x185a23ac47512d9 0xd7439b861794fe 0x187c2c888c9070e 0x7439a83090816) (w 0x10745218276938f 0xa244b68665095a 0x7439a873d138e 0x81c4d849c78a46)) (q (w 0xd5452184f3083a 0xca413b81ff0a0e 0x7439a873d138e 0xd84061838683ff) (w 0x27da061c3090df2 0x23244c48a5b06ba 0xc24205861f0b22 0xcbc135873d0506))) (q (q (w 0x31400e873503fe 0x25c39c88391042 0x115450389dc812f 0x31614483a908a6) (w 0x1cfc0ffc4650751 0x208628d851f0e8e 0x1cd215bc2b708f5 0x273a410c01d1042)) (q (w 0xa2c30f830b0b22 0xb24186862f081e 0xf6c35d83c1076a 0x1ce404b83c70e6e) (w 0x1cfa317c01d0e6a 0x106428f848f018a 0x7439a862f0e82 0x1ce404b83c70e6e)))) (q (q (q (w 0x3163a487430e8a 0xca4197835304ed 0xf0439e83b5108e 0x1ce404b83c70e6e) (w 0x2082317c01d0e6a 0x1d14062862f0832 0x32c4ba40c58e92 0xeec07a88f10c5f)) (q (w 0x1aec1e0835d11ca 0x31400e873507b6 0x25c3a483c70e6e 0x55c22840c58e72) (w 0x1d261b18ad28e83 0x20860ab828d08a1 0x154c2a782ed089d 0x1984551852d08da))) (q (q (w 0x146c28f87470e7e 0xd92227c7450e7a 0x2744d8455386de 0xb340c746618146) (w 0x12840c38485090e 0x742278734830f 0xf2435d80c50782 0x113e39c80970e6e)) (q (w 0x297a134c2690895 0x273a35dc271095a 0xb24186830b106e 0x25c1e08739076a) (w 0xed600e87350512 0xeec4d880dd01ad 0x22cc3fe830a9073 0x20e41a98277057a)))))) (q (q (q (q (q (w 0xaa441b82890e7a 0xea422989dd061a 0x1ce414483b50832 0x31422780970782) (w 0x2ad21dac01d0e6a 0x61448f444f850a 0x1ff61768276830b 0xed63a283b513f9)) (q (w 0x106c0c385ab13e5 0x1cdc04b801d0e6a 0x61e06283b50e72 0x1d1c33483950cc9) (w 0x61c39f83c10a3a 0x61e04b80c5076a 0x1be206bc0d71361 0x19dc18486010116))) (q (q (w 0x103c433830d0642 0xe9c06b880d0c26 0x135c399873b0692 0x25c1e183c5076a) (w 0x7439a82890e72 0x1cdc30b830881af 0xabc45043a78512 0xc2a2d5c30d0e6e)) (q (w 0x1cdc1d385ab0c2e 0x19a41d143a78512 0x30c135827105ce 0xc3433b897d115e) (w 0x2034309840f10ce 0x1cd414480d7074e 0x25c1e08739003a 0x3141da81870e6e)))) (q (q (q (w 0x87c29940c38e86 0x164450440d788da 0xe8c20783550c3e 0x20ac551830d065e) (w 0x1cf40618a6712fa 0x25c39c801d0e6a 0x61c39b80c5076a 0xbb417383028187)) (q (w 0x13bc1ca82770702 0x1d1c52185010cd2 0x10741e0873d0a3a 0x7439a80c30e7e) (w 0x61c04b80c5076a 0x61e18688408187 0x23c401286db0612 0xa244d886610172))) (q (q (w 0x263c1c343a781ba 0x107452183a30506 0x211c15e882b074e 0x99c1db88e50776) (w 0xf0439c873d06ba 0x30c06283b5012e 0x131200ec01d0e6a 0xc9443380978802)) (q (w 0x741c8893a8187 0x3145588744818b 0x228c115401d803a 0xe9e4588916818b) (w 0x9ac1508aab13ed 0x16ae4b48544876b 0x180613b82ef0999 0x151430bc52d0999))))) (q (q (q (q (w 0x221c2054665895a 0x145e1bc85168cef 0x1be6192883110cd 0xeb239ac097081d) (w 0x106c424473781c6 0x6261e381888e73 0x103a39dc1b712fd 0xf6c4f6473d8c3e)) (q (w 0x91c1ed897e8e7f 0x20c611a82568e87 0x20de1e3889111d9 0x213241cc23f0a79) (w 0x21264ba828b06de 0x2a72443c9e511d9 0x16b40d848918432 0x394074855c9143))) (q (q (w 0x118610984609193 0x90c12a81ef0a75 0x6e40de855883df 0x8dc43d88ec91e3) (w 0x39c075855a922f 0x263e1e48a829277 0x271e118821104a9 0x23824a8c3f712a1)) (q (w 0x6f409a48e1867a 0x70441b49cf8372 0x279620d8a6293bb 0x13324f4c1f30a91) (w 0x2642db44438886 0xef405183b693db 0xb5617182d493e7 0x152a46ac8d505f5)))) (q (q (q (w 0x294a4fac1a5034e 0x13424fec9e10836 0x3840864a07834a 0x28ae14282769413) (w 0x28c614580790611 0xee2529c3e30775 0xc0c18589690096 0x250c2404a678596)) (q (w 0x29b617183449287 0x29d613b83770775 0x4aa43dc87b04ad 0xdc415a4a79813e) (w 0xc2215ac3bf077a 0x18b418442d585aa 0xa46150829086e3 0x29fe1af862d870e))) (q (q (w 0x13d2540c35d09e9 0x2a561ae84ef03ea 0x29d254dc195123d 0x17041154a759322) (w 0x2a9e1b08aac8b83 0x1a0a556c36f12e9 0x70c0e087bf066e 0x122c35c84849563)) (q (w 0x18c6318847e8d73 0x29d2559c2ab08a1 0xa242294ab59312 0xc1c14f82b49577) (w 0x53448f4ac18616 0x28144af491f829e 0x151c17783fc940b 0x16942ac4ac38a92)))))))) (q (q (q (q (q (q (q (w 0xd1e17583468b4b 0x1f22562c5b5035d 0x2b26216842f0752 0xa244b083711361) (w 0xdbc1c0884c86e3 0x16b62d681ae95a7 0xa4256ac2af0901 0x29d2148c3870052)) (q (w 0x249a56bc387050e 0xa9c06d4adb845e 0x70447640db84d6 0x2b86232844c95bf) (w 0xe7a571c2851565 0x11c4266439f91fa 0x121c173848a95cb 0x24fe0e1893e95cf))) (q (q (w 0x2ba603580750ce5 0x2ba437180670cfd 0x2bb618d84c495d7 0x103a322c3170c89) (w 0xef246ac31711aa 0x1b0a1efc2c307be 0x2bbe3a786e301be 0x1d7437880df0d9d)) (q (w 0x2bce252848695e3 0x1b7a57ac31705f5 0x18fa57bc76700ea 0x2be63e9800f0016) (w 0x1d5c007800b0dfd 0x3c3124afb8022 0x1bac00886eb0016 0x3c008870295fb)))) (q (q (q (w 0x246257fc76f0016 0x246626784d305da 0x2c0618c82b11345 0x1132581c41b08a5) (w 0x24ac28a4b058836 0xc943ce45138a26 0xf2436a45158632 0xdbc1d1492b878e)) (q (w 0x1d4c1e486bc960f 0x2c2e46982fa9613 0x522586c4a1099d 0xbe2314c55f0c52) (w 0xac417d42f98562 0x2c461b0862c961f 0x1ed21abc35704ed 0x24ae49586c507b6))) (q (q (w 0x12d2589c5010a8d 0x115422644b585de 0x291e27b8a46962b 0x1522482c92b1209) (w 0xff225ac547096a 0x29ec17588b107c6 0x3dc1de492b86fa 0x1e43124b17859e)) (q (w 0x2c4c37a4b1980ee 0x2c6e28f851d0de6 0x2bf258ec4570981 0x2aba58fc1cd039e) (w 0x2bf2557c26d067e 0x133426984af02da 0x7ac2f285589643 0x95c0b480170502))))) (q (q (q (q (w 0x173404182fd04b2 0x16cc416856f0bfa 0x24c43718aeb0366 0xa4c2338b21061a) (w 0x1ba436b86eb04da 0x5e21a86730296 0x15be2508a5d1279 0x1bd40d2847109a9)) (q (w 0x252c376851d1636 0x14042d545e5895e 0x147428f86f50de6 0x5c36f4a5d8dd6) (w 0x114454981b70db6 0xa7c1a08a5d0dda 0x6440a185e50552 0x24ac2a54017895e))) (q (q (w 0x13942db429f8a8e 0x8a40b281ed011a 0x15944dd82550202 0x163c30f85d70b0a) (w 0x1ba41e480e3081a 0x9da046c6df0dce 0xd7428383b705c6 0x161623284ce83db)) (q (w 0x146c28f86f50dda 0x23604686e48b1f 0x150428381ed067e 0x1bac14f822f061a) (w 0x274c1f1808c83db 0x163c37981ed0a8a 0x9340d286dd0d6a 0x1bac186829f045e)))) (q (q (q (w 0x281a046c4af0322 0x150604681ed895e 0x1bbc3718aeb1601 0x19cc36d8489115e) (w 0xb942688b1f033e 0x1bb413b86e70dca 0xf041be88b107c6 0x15042a3854b1636)) (q (w 0x12bc0a186eb011a 0x14c07c4017802e 0x150628f86f2811b 0x1bac4b4847314e5) (w 0x14cc29f84cc8b1f 0x11cc37589690b1e 0x151e25085468a7f 0x1bac1cd88b1157d))) (q (q (w 0x150633485408b1f 0x15042f2c4ad1545 0x150623286ed0dd6 0x12b436f8921131d) (w 0xddc37286b504ee 0x15041f18a7b12d2 0x11c4296858f0dce 0x2bf22a0c6dd0dd6)) (q (w 0x14fe2a08add0a7e 0x2a8a2c7c51f0dd9 0x103a332c6eb0cca 0x8bc19f86e71136) (w 0xc34375829f12c6 0x6dc26486df054e 0x2b1c12a489b8cca 0x1b7c207861f0bae)))))) (q (q (q (q (q (w 0x1b9c2868549045e 0x133c256839b04ee 0xa9c18686eb1136 0xe6e29f85410cca) (w 0xeba29fc2b10dc9 0xd0413b45418562 0x226e12585488ccb 0x1512490c2e71545)) (q (w 0xaac23b492b87ce 0x7624e9c53102ee 0x168c2dc81510266 0x8ac00d80950ab6) (w 0x16fc0d781b1044e 0x60c12985cd105a 0x6c401e822a940f 0x173452ec82d0b7e))) (q (q (w 0x281e0c18253140e 0x11f252ec18314b9 0xe0c106447d8306 0x2c061e386e494e7) (w 0x27f40d189cb15f9 0x2c6e20d89e10916 0x6ac0d481090d69 0x1bdc24684b9146e)) (q (w 0x2c8e14786249643 0x1892592c05503be 0x13d4593c28f06c2 0x2c9620d8055164a) (w 0x2c8c050809f15ad 0x9dc39282cf06b2 0x1bac5928ae7050e 0x2c8436e4b238836)))) (q (q (q (w 0x1c842438afd15e6 0x106c3758ae704ee 0x4f44e584b89653 0x13bc285837f1652) (w 0xb4402983551486 0xa1c13b8b230dca 0xabc592848715ce 0xb46144841b0dd6)) (q (w 0x290c277850b1635 0xdfe20d827106aa 0x9dc25383811439 0xb444f086eb06fe) (w 0x6dc04442d18836 0xdfe0da81af15d6 0xbf418d84d30de1 0x2ba6044867315d2))) (q (q (w 0x1892168c28705a1 0x14b4226802f03be 0x2c9c20d84f505a2 0xbc59384ee805f) (w 0x21e4467402f8836 0x7744ff8afd0952 0x21e620d850109e2 0x121c24586eb1241)) (q (w 0x106c168802f031a 0xb440ee89ff15fa 0x22541bf4b1b8836 0x1b6c0b6816f15d2) (w 0x68c0238afd1212 0x5be0a586e302f6 0x1bac573828704ed 0xdfe20d8b1b0e4a))))) (q (q (q (q (w 0x24dc144827902dd 0x11b4226805513c2 0xbc1bf818d15fa 0x2c6c278850510f2) (w 0x5b41cf841b05a2 0x278457e846d089a 0x14141bf8055031a 0xbc58d84f10e4a)) (q (w 0xbe20d86eb05a2 0x5be251846704ed 0x5bc23b826b13f9 0x13c439285050a12) (w 0x6344f08afd03ba 0x114c0b886eb00aa 0xb4601788290836 0x18921bfc143031d))) (q (q (w 0x114c0ef887982ae 0x2ba61b084f49213 0xbc20d82d11212 0x106c22982d110f2) (w 0x179c57e42d1805e 0x20a422981710952 0x106c1688487005e 0x2bac0e2891490f3)) (q (w 0x24dc16680890ce6 0x52c41484551212 0x1234245802f08a6 0x1b6c20d82d1090e) (w 0xaa4156851909e2 0x114c0b8847704da 0x50c378802f1052 0x2b9c25c81ab034e)))) (q (q (q (w 0x106c168848710f2 0x24240298b208357 0xd641ba86e50dba 0x140c390872509de) (w 0x1bac0d5846b04ee 0x2b9c243802f1052 0x106c168848b055e 0x77439241ab90f2)) (q (w 0x6ac579816f15fa 0x20a422981710dd6 0x106c1688487005e 0x3fe02980fe805f) (w 0x153a0d5c2c9060d 0x11da156ca7b049a 0x2940f042a98552 0xb4615887ec814b))) (q (q (w 0xdd61a489c90e6d 0x1bb4229c02f0de5 0xe7a2a7c51d0a36 0xe7e48c853306f2) (w 0x122236dc4a70a95 0xbb4244487982f6 0x144628882769213 0xa7c2a482ed12dd)) (q (w 0x224a48ac2a712d2 0xe3c1ee4893846a 0x17c127854a92df 0x443334af385e6) (w 0x108621684208ccf 0x5ba1dac2a70769 0x23cc50e416f8862 0x1936215864c943b))))))) (q (q (q (q (q (q (w 0xab215cc25f0571 0x5144cb42ad828a 0x247e08f891e932f 0x2562030c06115e5) (w 0xbc4030495984d6 0xbc63ab8afa80c3 0x2bce392851909e1 0x3e2530c02514c1)) (q (w 0x1a4257dc0070012 0x289a58dc7a30632 0x10c42674b218862 0xa8c23b4b23885e) (w 0x1540c742a3889a 0x63a592c487090a 0x233c4f08055033e 0x1960328082964f))) (q (q (w 0x14ca50aca1508c5 0xc6c3c941fb83f6 0x2b9c25c4b298d06 0x4432944b9890e) (w 0x2cae3eb800b001e 0x1202596c2b10761 0xbcc4fc4b2f8562 0x18cc24042f3899a)) (q (w 0x12bc28985728c67 0x27e61f989708ae7 0x2c00780110259 0x440934b31885a) (w 0x17262cb85c89667 0x157259ac35d09dd 0xa844b34b37817a 0x7143394967870e)))) (q (q (q (w 0x20d641a86ec9673 0x291e1d68a470a75 0xbe379802f0ddd 0x2cc228bc5170a65) (w 0x257259dc21d043e 0x195259ec05100aa 0x1f2c008800f0016 0x240421c8aec967f)) (q (w 0x21ac076858d0df6 0x4a25a0c0690636 0x1c225a1c0110016 0x1e5c008800f0016) (w 0x2d1e28f87aa968b 0x21ac5a4c0df0d89 0x147c3ac4b4b821a 0x60c318886e969b))) (q (q (w 0x2d3e28085328c63 0x2d463c982b10f49 0x1f725a9c44105f9 0x3b45a44b558a3e) (w 0x1c441e4870c9693 0x2c3884b578ca2 0x1aba5acc00f0022 0x146c3e14b5b8a36)) (q (w 0x38c07686b496bb 0x2d8628d87b296bf 0x2d8e0d8885f10d5 0x2d62009c00f0025) (w 0x2c31d4b598f72 0x2d963e4800f0022 0xbea57cc01115f1 0x1d825b3c1b1112a))))) (q (q (q (q (w 0x19c5b14b698a36 0x2db6033886a96d7 0x1bcc5b7c18316d5 0x134a5b8c7e90d1a) (w 0xd7455a4b73866e 0x257415589c096eb 0xbfa5bbc35d0776 0x70c12b4b7980ea)) (q (w 0x2df603a879296f7 0x23ba5bfc075021d 0x9da5c0c1c100ce 0x16ec3274b83889e) (w 0x13fe0f481d909fe 0x16ee4aa87ff0ee9 0x882327c48f08f9 0x3141d742218286))) (q (q (w 0x8c41098a068fff 0x17824aac51b0a3a 0x90c51a4b8587a6 0x2e1e01f818a946b) (w 0x2e261eb83d30bc5 0x2e1e0d78b870365 0x18a25c2c3d71709 0x54227cc4f909fa)) (q (w 0x13f60d781b10036 0x2532314c321081d 0xf1c1eb83d3062e 0x22344ab895f0c52) (w 0x174c2ea88bf1202 0x13f24a6c2570b9e 0x249a2cfc5590b3e 0x1e44864b8b80c6)))) (q (q (q (w 0x22fc50b8252921b 0x190e32586430bae 0x1494294825b0a71 0x127212dc6430982) (w 0xf1c20642df85be 0xa062f48280893b 0xb244f845258aba 0x2a3c2938a9c8bd3)) (q (w 0x8ac52c84808c87 0xc1a4f8c5bf1216 0x154250bc0770596 0x11942994a9d81d2) (w 0x126e2ca849a971b 0x128c5c7c2bf0911 0x128c16184889723 0x2e560e58aec9727))) (q (q (w 0x291e45f88d7148d 0x204224ec3250939 0x204611f80df07b6 0x25da5cbc4691619) (w 0x2e6e30d8b998c12 0x4325ceca9307c5 0x37c1144b9f901a 0x2e8e19284c29743)) (q (w 0x6125d2c3c91125 0x14042a4417f82fe 0x20241a38306830b 0x2e9e186860c868f) (w 0x134447e82ef04ed 0x2a760728a9c91fb 0x9da5d4c3c70a75 0x6dc0d94bab895a)))))) (q (q (q (q (q (w 0x2ebe1f18548975b 0x2ec6038806d0ab5 0x9dc5d9c5070a91 0x2ede25084d0976b) (w 0x6c247ec37711f9 0x3b45234bb990be 0xf1c3214bbb878e 0x24dc0288ac0977b)) (q (w 0x22dc5dd4bbf8916 0xac45004bbb81da 0x67c0d384889783 0x29744a6847e9787) (w 0x17344858183091e 0x253611b81c304ae 0x134426984b11405 0x199619e86648963))) (q (q (w 0x60c11344b18962 0x89c04a8a0c9407 0x2e440a4a5d8456 0x6141558a7a978b) (w 0x52c10642ab969e 0x2f2620d85e6978f 0x15225e5c3411295 0xd042694bcd8782)) (q (w 0x70c4bf4bcf88ce 0x12d628784b497a3 0x2a7253ecbcb14f9 0x117413b4bcb803e) (w 0x2f5603a886a97a7 0x902522c0931489 0x1704437424183be 0x262c5b645c18306)))) (q (q (q (w 0xe7c2674bd7878e 0x2dce2348b72873f 0x155e2ab857d01e5 0x15f6087885f0369) (w 0x4325ecc51f0fc5 0x17241244bdb901e 0x172602381088493 0x16125eec0671109)) (q (w 0x2f725efc1a9034a 0xc5c3454bdd8382 0x263228ac5150cfe 0x1c449d498d81c2) (w 0x11cc0e784d297c3 0x2d6c3584be3866e 0x2d0e0078b4296b7 0x13025c7c4a7171d))) (q (q (w 0x73c3334be58ac2 0x12843f54be7839a 0x24ec4e74be98fe2 0x26361e4898c97d7) (w 0x249a57cc7d315f1 0x16325f6c1c100d6 0x70c48e4a3b9476 0x247420089fa923b)) (q (w 0x27ec20089c497df 0x2fc60e18af6938b 0x25e18b809713f5 0x1a024d9c2b11365) (w 0x25a5f9c691078e 0xbac1a24bf58386 0x2c0658086f697ef 0x2fe636782470fe5))))) (q (q (w 0x2fee36780e10f5d 0x27ec5fec88f10b9 0x2e665cc8a0897ff 0xf542f14c018792) (w 0xf6c3214c0387b2 0x301e2c88a08980b 0x30262e680dd173d 0x1b0a00bc0170735)) (q (w 0x6c2605c79101c6 0x2eea112c257044a 0x8aa606c8a5046e 0x171412b81ad835a) (w 0xc0f8baa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,564555065922452710034360025104),(11,139104932995102),(14,46),(21,14094229639),(22,936862532081139847),(23,127001244287006),(25,72846451646456524242059469),(27,109412682498185),(38,936862535503929483),(48,1139523417747366029),(50,82209907568657337390530567),(70,111610900471954),(75,4169432588352093806640),(82,133055068405939),(86,940939013525403965817992208413),(89,73751411801025943633633427),(97,508963939007463441),(98,1562782060006162458),(105,1558361475654434842),(107,136905574113449),(109,128657491878089),(125,14631010459),(126,1026944424327389391),(127,119860391796882),(147,91819019944070),(148,94018043199622),(149,98416089710726),(150,124804368777350),(154,14905419600110310195234),(155,92918531571846),(156,95117554827398),(157,99515601338502),(164,194621209362531),(168,1324114368224616454),(172,126455112851590),(179,3579082731498653745226),(183,8892398125847945208020),(191,17780452848009533727295386665674227718),(194,1139547611231649980),(195,941305650514968598),(196,4612122917623384465456),(197,10994736881380184383498),(199,11544125578),(213,1058466322915647630),(214,94902890714776554564698127),(236,1378164161628233746),(240,133052988022930),(246,1139543210836074669),(247,14020966716625669070901),(252,1135043461982617785),(253,1121523863249158325),(255,1121528813870399695),(261,132506655015113),(272,136351858401432),(273,1053962173532463305),(274,792372901440366748789819793422),(288,133605831172243),(292,2515266397298923014271456770277404),(301,37783396483989135304392752),(307,1139547611231715547),(308,9150666051479402201286),(320,1837524727892598790),(328,1035943376841785487),(334,15200585535083281694728),(335,9335115476167445512380),(337,9150666051479267508390),(338,1121528813870252208),(340,1117024664621293736),(341,76473745663674069051441309),(342,9335151509361906786461),(345,109416679050661412314103857),(346,8412701700842472407194),(347,7343049349592778218679346689310730),(348,262473514573395310948597170186),(349,12175328519691929477130),(360,9298212923638247186507),(362,70730204160228680669446282),(367,2515288693821595332952751874785324),(376,98967590600762),(377,9298244509318241714317),(380,12322906976431257542726),(413,129207314849999),(415,1085492869623087313),(419,72543814313632103021019278),(423,896269657530032202),(424,1522279351851835410),(427,1026936727209050259),(436,623997044324487282064988283088),(440,1040456872140914830),(441,1103511116020621519),(442,15828256725347812728861),(447,12148105354),(461,1139547611097038878),(463,623997044324478273213512941740),(467,626472622208501129055070486728),(468,127558852821199),(474,1139543211507310793),(485,1139539913509396685),(494,1026944424931451080),(495,1058469622188712090),(497,1139536064883155144),(502,1139544312227045589),(511,1135030266232520860),(512,3023201),(524,16242262243),(526,15705358563),(527,16242229475),(528,1090000867430719627),(539,8892393620597372199057),(545,8892393620048891740359),(547,12684976266),(551,1121523315976560841),(553,129208119345182),(558,133606435250377),(559,13577348635934797078569),(560,1441220608355999797),(561,13282196222757367775272),(567,1085496717980950733),(570,5111781311226121239412233716981960),(571,1117024664621220008),(574,13355929156955920621615),(577,1139540462862180509),(585,950312853863882826),(589,2271899778577775211286597128749090),(590,12987070839973862924305),(591,13429788193594314162220),(600,75264524628591469214933137),(602,76473745650166568704188588),(603,76171219020335037466517712),(604,9298240006267967209642),(606,15503868039),(620,616566985867709923647262564411),(621,1085497268139303115),(636,2535600817310809674953263623241762),(637,1085496717980852429),(638,91284746525813397331984424),(639,4427745561524495081490),(648,9335156008563756302517),(649,9150688575525389566132),(650,1080977169931051089),(651,9298280542513306992820),(652,1135043461982617780),(656,213863065600102),(658,252561531298705554139634548742),(671,981843547941068830),(672,12765628834750780792858),(675,1139544862318485692),(679,15771574302),(680,14351864145614343323654),(681,133055538421906),(682,14499438098204019736582),(683,1825580289944514897476308764278790),(684,14315123789751604543522),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,3023169),(689,3514655),(690,3547451),(691,309519165923766794971811274812),(694,3481873),(695,1139543212648267957),(696,3547409),(697,76473708765689468830515373),(700,3449113),(701,3547417),(702,1734183115005848895502),(705,3416349),(706,1121528814205984944),(707,37782916774041236120223758),(711,15435980830),(712,3547423),(713,14499591230488700059682),(714,14647165183078376472610),(715,14794739135668052885538),(716,130306826453197),(717,215512333041766),(718,16309330098),(719,50180425894263872336332128754988285986),(722,11031603344631304355874),(723,3219755),(724,626472924476876542457211945160),(725,1139544861982884049),(726,1445681871819456550),(728,3481903),(730,3547439),(731,34458075442046894512341010),(733,131951059410991),(735,3383611),(736,32340979549718945017839630),(739,3121467),(740,66497856824778177679360139),(741,80273610948675),(744,1094495119531548811),(747,3547457),(748,3187043),(749,16617053865335653605904364094353457167),(750,222109402808422),(751,14647165200672710262850),(752,14942313105852063088706),(753,15052993570294320398402),(754,1139547611097571556),(755,139104530219189),(756,1058466322915647623),(757,224308426063974),(758,3219811),(759,626472924366164552817562976456),(761,3318091),(763,11584965138294637936671),(765,3481935),(766,3514703),(768,72846340947973834312122568),(771,190769629986872),(772,2842911),(774,1121528814205984976),(776,80273610948709),(779,1121531013564825808),(781,1288072926217846801),(782,1418702609883824188),(784,3285347),(785,3285357),(786,80273610948638),(788,193521630584905),(790,1035943376841785478),(791,14094557319),(792,32644945066125572801159182),(793,1562807901146923050),(797,1035908187906162790),(799,1089951383434608754),(801,4612231007314788229180),(802,508966138500882511),(803,1080944184179867760),(806,297140974714950986839901093940),(807,109412398870107956040917039),(808,702641815480746012),(809,1116972981198831736),(810,1053922586415644778),(811,1711498158918238300),(812,127008761307271),(813,3449209),(814,15503999111),(815,1040447525755445386),(816,127007485812883),(818,1085492868750647441),(819,1026919683100868776),(820,1139547611231781084),(822,1058469622188753101),(826,1441187618846343197),(827,563009333559525436),(843,684627416971264024),(860,129207784521866),(861,9335169527061703000269),(876,1085489020191482032),(877,1139539913106628796),(892,508966138030718993),(893,2951834874649078087697),(895,80273610948666),(897,80273610948672),(898,109411771653769707727052827),(900,927821796849270862),(902,981864992377716826),(904,1008886590141939808),(905,190767348006926),(906,7822338331537795268742),(908,282270278151781429998077952006),(910,626472622171585122908373622984),(912,133605831188693),(914,133605831123122),(916,2951834876848101343246),(918,1135006073687965820),(919,9298244509318241714379),(922,508963939007725616),(923,12765561280206010277917),(924,614091710584585833374241325254),(925,797190466533072956),(926,28991823952),(927,563003284097794077),(928,127558852591751),(929,563003284097728541),(932,1094495670428213395),(1021,13429788191944845393964),(1022,1067478470241165512),(1023,27808651491857247890653210),(1024,12322934001327489499206),(1025,131956831363184),(1026,136355549855856),(1027,125358554357963),(1028,113813011112078),(1029,11142049619144025038865),(1030,3383583),(1031,2629919),(1032,4612122900030191558685),(1033,157784281153584),(1034,1288079525166702614),(1035,1288165847500521494),(1036,126454038732824),(1037,136354878718048),(1038,94017909022854),(1039,1058459725644046478),(1040,127558852665479),(1041,157784281120816),(1042,193521630584911),(1043,1008859099196284955),(1044,1094503917638443206),(1045,15302492313),(1046,3383599),(1047,1035947767907999771),(1048,1441187618846277661),(1049,436893146400604174),(1050,16644882462),(1051,37782510941179012280967216),(1052,14020088505352482938909),(1053,8855473062466563088465),(1054,1080943081916342302),(1055,2028448957264014187371642338213922),(1056,436893146400636950),(1057,3579078221850168516630),(1058,126458870571104),(1059,1058466873409683663),(1060,1026934524561440903),(1061,133605428519114),(1062,1026937277166174350),(1063,128658296479850),(1064,34156139382775536758947882),(1065,1026937277300465809),(1066,8412670174545636294795),(1067,76473524293741835720483018),(1068,2515288693821595256373964144181282),(1069,34156139261147557071765518),(1070,1441214007528063023),(1071,2482463),(1072,8855139778499468304443),(1073,96722109052197495596605496),(1074,16644882490),(1075,193521630584849),(1076,15436030016),(1077,1288079525166702606),(1078,1080956830509564006),(1079,11142315338119512449038),(1080,1360145914559447054),(1081,1013423728900579470),(1082,72846267160992591470190726),(1083,166578092195854),(1084,129758144315435),(1085,2398346977998698528794),(1086,1139543212648366288),(1087,1445681871819423758),(1088,1771099121151404851214),(1089,1139547611231568050),(1090,2398346971950243561486),(1091,37782916774043986845720624),(1092,209463475404880),(1093,157786428899408),(1094,3514721),(1095,2892097),(1096,4464548965583463874585),(1097,29319845686888028321480733),(1098,2744623),(1099,24181431293134594952708110),(1100,3121473),(1101,1139544860908757149),(1102,707150362641645626),(1103,3383643),(1104,1445681871819456526),(1105,2842939),(1106,3416379),(1107,2580767),(1108,3121499),(1109,1134987379708313724),(1110,8412728729038447321295),(1111,127007553347786),(1112,1139536065151606984),(1113,1139531116141191322),(1114,16980418716),(1115,1414228693312036890),(1116,16980418780),(1117,8412701696994047139994),(1118,9335079442422691348680),(1119,3416445),(1120,74957828291418468139728920),(1121,14315123807345938333762),(1122,16980418748),(1123,1589797059895279630),(1124,123615100291544634567647238),(1125,436893149622222862),(1126,1139547611231699122),(1127,1094504467595583658),(1128,2398346971951317434382),(1129,3383631),(1130,508960089509019662),(1131,3416411),(1132,9298280537558256320614),(1133,127007553347726),(1134,2744607),(1135,103915862712458),(1136,1139543210634641553),(1137,936862535235272838),(1138,990912328639307915),(1139,1134992872366907451),(1140,1035913683047817277),(1141,1089956879381569597),(1142,1441220604597854256),(1143,2398328957551734079502),(1144,117269494144196338226946082),(1145,16309330130),(1146,132505111175335),(1147,74962293209726508034556072),(1148,126454307012635),(1149,16711983288),(1150,1085492869354619056),(1151,8855446075509857976462),(1152,3481969),(1153,2914918868503522131982),(1154,1135030266030686301),(1155,129206173802669),(1156,1058460825156141226),(1157,3383659),(1158,1040445877024596103),(1159,94905289007684416478355482),(1160,1441187618644942865),(1161,2398328957552807952398),(1162,139103523446972),(1163,4611978784841981575194),(1164,9298244509318241452204),(1165,226503757889592),(1166,111225344855148633803726895),(1167,2089335797133173826439968242941962),(1168,136905104326859),(1169,11142315338119445266446),(1170,226503757889584),(1171,2398346971951317467150),(1172,173177443942448),(1173,1139544861982810317),(1174,2398346977999235399706),(1175,136347495784491),(1176,1085492868750647503),(1177,129207784136843),(1178,1058466322848465038),(1179,129207784038539),(1180,1139543212648317098),(1181,122407096840658888262115334),(1182,1139544862318485724),(1183,34156139369243293977493518),(1184,3481963),(1185,32342381569829139229523994),(1186,139104060407989),(1187,3416427),(1188,139102986403949),(1189,1085497268072218825),(1190,2535581007247792759327058047754287),(1191,1058466323049865370),(1192,1139547609218121885),(1193,131951059542065),(1194,2454436501159933558788927737159714),(1195,14020088508102268911676),(1196,626470808782878213465190285513),(1197,8412728722990328021142),(1198,133605361270938),(1199,13577366650333239574576),(1200,127007486197902),(1201,16980476117),(1202,702630265642000443),(1203,1026942225169875094),(1204,15302631633),(1205,132505044336841),(1206,74962293209726508034818248),(1207,125359426871515),(1208,15302664396),(1209,103915929870492),(1210,115462613680263),(1211,104576031414278396255133725),(1212,125358554316999),(1213,58828167438379),(1214,8634116677870720508108),(1215,436899745752383536),(1216,1139539913039519898),(1217,1058470171206344843),(1218,1094498968963555482),(1219,1058466322915647686),(1220,14094508182),(1221,19261038684),(1222,436899193714614294),(1223,3579078213603831447581),(1224,120410617782426),(1225,98416760938634),(1226,136905506832565),(1227,1085495067773632685),(1228,2213875024314985824270),(1229,1099011915513651410),(1230,1292566082363932698),(1231,8634067138824709456076),(1232,1441220604597829661),(1233,3579082725451138416654),(1234,1040445877025063113),(1235,13356005721448725102666),(1236,436893146400636942),(1237,436892596644823057),(1238,1288061931101593622),(1239,68916557171886655438127242),(1240,127007687565462),(1241,104576695564622343550132250),(1242,936862535235461264),(1243,114363102093451),(1244,23287570524),(1245,436899747497394202),(1246,1139539913106366621),(1247,1139539913509298381),(1248,125359158288584),(1249,436893149622255686),(1250,4169450606599229636687),(1251,1441187618846318617),(1252,3514715),(1253,132506655146153),(1254,193520556695625),(1255,122105197422654854925770786),(1256,126455716831366),(1257,16108036281),(1258,27918082140),(1259,25569271900),(1260,3579082724901046706193),(1261,563013732344275035),(1262,309514329630138468605683425297),(1263,23624130657),(1264,1094504467595583690),(1265,8265136760399987286172),(1266,133606435250389),(1267,123616834470152191827386402),(1268,1139544860908757171),(1269,2434178864865468816020628893401122),(1270,34458075581659033186435112),(1271,113813011087441),(1272,1022604971449958754996294475818),(1273,120960977551507),(1274,139102986313901),(1275,8634058125577939419334),(1276,125359426871453),(1277,1585329197751697487),(1278,76171292834334579537576138),(1279,136904701657257),(1280,12765561280205473407007),(1281,11585037196439035723823),(1282,37783101309056312685494320),(1283,155186539809360769894013406616960666820642),(1284,1288079523287638030),(1285,125358487208136),(1286,34458075464564892649193490),(1287,136905506963637),(1288,27649646684),(1289,436899747497394250),(1290,2434149150677748454006948261855266),(1291,986402681496150155),(1292,9150593983438795636934),(1293,1058466873409683661),(1294,9298276039463033012434),(1295,129758143275051),(1296,1441218405574606873),(1297,37783101295536166142435376),(1298,193528878342224),(1299,8707921672962785788108),(1300,1026941125456912537),(1301,8523422699330979070151),(1302,1058460275534053515),(1303,1292583126337929242),(1304,114363102011527),(1305,1121528813870244045),(1306,123617277192009961460531234),(1307,4612172457219889520669),(1308,104576695564619044209549341),(1309,1292595222710714416),(1310,175933739245628),(1311,157784281153592),(1312,133597307232307),(1313,139104530219221),(1314,282275719461735382394102431750),(1315,1032515441575152628765896966170),(1316,134156726722611),(1317,76473450461721297466007696),(1318,2398346976348290105366),(1319,1058460275534569670),(1320,9298240006267967611082),(1321,9335079442422691332250),(1322,10883876259756947619846),(1323,120960977551387),(1324,120960976511003),(1325,1139543212648333516),(1326,6368958896100940945220405467365416),(1327,9335169527061367455956),(1328,14094033031),(1329,16309305557),(1330,1062978719844114637),(1331,8412701701392563749003),(1332,7383693401798483610300883088785451),(1333,21542740048),(1334,8265082710607321956496),(1335,12765628834750780817487),(1336,100957333674368742474727496),(1337,116010826219686),(1338,1026941125658214554),(1339,98832305488410670100766730),(1340,98416425255046),(1341,1139536064882999453),(1342,626470506366937860168507170961),(1343,8486488675484553076870),(1344,133605831172274),(1345,3579082717203458818077),(1346,623996742166823858302160109778),(1347,1139547061408858332),(1348,14020088509751939129436),(1349,132506655146185),(1350,136904701657289),(1351,563013731606036540),(1352,1094507216374653129),(1353,132506990485680),(1354,133605831172277),(1355,28790497372),(1356,127558852591785),(1357,16616688737389691836617105506075492358),(1358,117570471193471488694116358),(1359,1135043461982617789),(1360,193522435891229),(1361,16711975116),(1362,73450951463264434129682638),(1363,73448811289628777125167251),(1364,3579082725447916797974),(1365,139104396075209),(1366,117111881121927),(1367,76171219020334487710736585),(1368,67707557569739948162424879),(1369,127007083511974),(1370,1026941125657837718),(1371,1026942225773822109),(1372,136904500150425),(1373,127008761307302),(1374,2150183021712667094620374800023562),(1375,1139544862318362829),(1376,8412701699742960402574),(1377,76473561110659443088392348),(1378,1950085030084952102),(1379,136905574121529),(1380,15369625702),(1381,1085496718383489169),(1382,1139539913106604205),(1383,11584825526705652490269),(1384,1441220604597854264),(1385,125358487232654),(1386,1630414672719790122),(1387,8523422703179470684310),(1388,101166211055667),(1389,6973162020229423120398),(1390,139104932921525),(1391,11806479192865622056977),(1392,1121528813870399654),(1393,127007486189734),(1394,1121528814205796553),(1395,129207784546474),(1396,133605830836371),(1397,113259361722383),(1398,13577312602188029493265),(1399,113260167282715),(1400,131951865233435),(1401,9298276039463032750258),(1402,12322934001327489499150),(1403,113253993013263),(1404,1089970077414260850),(1405,10470252679),(1406,98967590600734),(1407,98967590600768),(1408,1135026959375114270),(1409,1094503917571063974),(1410,1094503917638443174),(1411,1117015867051802776),(1412,1008892084679827514),(1413,1860030631871332366),(1414,1139543212648366256),(1415,12322906976431257542670),(1416,8966153560996902494342),(1417,1139547611231781052),(1418,127008760971369),(1419,1058466873409249419),(1420,932325396946477086),(1421,9298086833846011830353),(1422,13577348635934797389872),(1423,1085466478122246174),(1424,8671001163217602461900),(1425,16175112368),(1426,129758144512172),(1427,1094504467595583665),(1428,8265069165717538734161),(1429,1116991675178483832),(1430,12765628834200420999194),(1431,13355924648408021327914),(1432,124806650757288),(1433,68915413320611904489603206),(1434,134156727894235),(1435,1012654900665982928595003260938),(1436,648580472037040158),(1437,136904432885932),(1438,133605361016971),(1439,1053941280395296874),(1440,279805582076014257052965920785),(1441,1026919682631098536),(1442,927840490828922958),(1443,126458467868762),(1444,981870484633411611),(1445,10552519480646496935950),(1446,15435980858),(1447,1139547611231748280),(1448,8265123242997524987979),(1449,12322888955985366671374),(1450,128658296430698),(1451,67707889381477186628796509),(1452,1008905284121591904),(1453,136355683434520),(1454,136354475171936),(1455,85768014356507),(1456,136354072518746),(1457,27505239328232134907518990),(1458,1035926881885814886),(1459,24181431311148993462222862),(1460,16643940410),(1461,27505239328232134907518993),(1462,10551947470166701629457),(1463,32342123247851515010080785),(1464,599233706487747262475506417711),(1465,8892371088853192482961),(1466,1094500068474699926),(1467,1094502817858281626),(1468,12322780866295170981919),(1469,1441214007528095791),(1470,8265069139324829949967),(1471,1288072927291629590),(1472,2398328957001978265617),(1473,75264155693717694021492940),(1474,122408351372412926619615298),(1475,747805852612901954708832616486),(1476,123315045737123898500644930),(1477,5276061572045281288234),(1478,1121530463808970936),(1479,1139539912234213546),(1480,1085496716705767594),(1481,1085496717511073962),(1482,13577312602188029632529),(1483,9335137998015349260457),(1484,32342160285471891861512206),(1485,264946977058585738129508089873),(1486,76473450484243694521901232),(1487,227051231723534),(1488,11584825526706189361181),(1489,13577312604388260708369),(1490,29319808793399880902377501),(1491,1121528814205984849),(1492,14020088509750865256508),(1493,9335137999114659856584),(1494,1360184397399375886),(1495,9335151504965135564988),(1496,122406174417886809864421391),(1497,1139544311153205436),(1498,76473524235186793153626300),(1499,1139543212648169648),(1500,1292559484488859662),(1501,8458542304514273450104985848602655),(1502,4612231007314721120316),(1503,71032804635591001771688075),(1504,104576031414278396255363103),(1505,129206173704365),(1506,1288112512663248927),(1507,101167016362023),(1508,1139544312159985845),(1509,963137300016940955029874106391),(1510,139104597016669),(1511,1085494517279621265),(1512,4169401060404111048751),(1513,8966176092744169717964),(1514,10551947481162623344671),(1515,37782510941167466200686609),(1516,136354877866099),(1517,176473696845838),(1518,2398346971400487747601),(1519,1121528813870096557),(1520,1002758937318736161087940681743),(1521,1121528812259319953),(1522,1445717610041507888),(1523,8892357563211104788625),(1524,9335169524304802873450),(1525,136128068075627420567365118791552516448262),(1526,2914878330610391531537),(1527,34156139337732942140547119),(1528,927803648934010895),(1529,9298140877039728304144),(1530,34155991763780352464134191),(1531,8265136755452319170704),(1532,9298239962829606625341),(1533,8855419025868774957083),(1534,1589832795231289391),(1535,34155733486838174628380719),(1536,32342344752912628957028366),(1537,123314123386407213708361757),(1538,4612231007312976248861),(1539,1950108668511100942),(1540,176482018385934),(1541,8043708243427744768027),(1542,1032515439619671655611617468447),(1543,129357461045743320324849679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386730,get4 s2386730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a62a881690ab1 0x4a608c2cd00ad 0x2dba009c00b0022 0x3d43844c138382) (w 0x24bc3f54c1581ee 0x306628d879e982f 0x240a60dc1e51181 0x2dca60ec25d04be)) (q (w 0x55c0964b73839e 0x123c3ce4c1f883a 0x128c3064c218f36 0x2c00886469847) (w 0x1dfc41f4c25801e 0x20fa613c7a70e16 0x30a638f87cd0f12 0x1eb2615c3c30bc5))) (q (q (w 0x17da616c7ed078e 0x12b430645f78306 0x2ae44988c22985f 0x18cc500439d873a) (w 0x67c5a14c238306 0x6d2619c1751863 0x2f543774c3580ea 0x30e606f810c986f)) (q (w 0x1bc2603cc070c1d 0x37c4874b399672 0x1d843fc86d30dea 0x1d740c187e69877) (w 0x301e6038a38987b 0x30fe3a780750db9 0x216a620c4311649 0x1c3242dc17b091a)))) (q (q (q (w 0x310e008800f0016 0x1e7a612c7cf1849 0x310a622c7990a3e 0x147c3b84c438f52) (w 0x1dc428e8778988f 0x4e34280129893 0x1e8a342c3db0da5 0x1b3a625c6c307b6)) (q (w 0x1fe2626c7f307b6 0x30643d046858d0a 0x1e8428e87989833 0x1e8c610853c989f) (w 0x434304854098a3 0x31562508b2498a7 0x146262bc37303f1 0x14743e44c5986e6))) (q (q (w 0x3176224838698b7 0x317e3b180ed0f69 0x4b2630c2710745 0x1f82631c0c90196) (w 0x1faa632c51b0a3a 0x146c3474c3b9876 0x222634c68d18cf 0xc643464037806e)) (q (w 0x20443694c6b8f3e 0x2352636c7610ff2 0x2b2413448d580ea 0x60c3f64c6f8512) (w 0x2c5c3d94c718ec6 0x1fe41e083c70d0a 0x31be21a8c6e98e7 0x2f666328bd90fe9))))) (q (q (q (q (w 0x20ca61ac1831869 0x112a419c075062e 0x146c3f84c75885e 0x31e628f87de98ef) (w 0x2c2e30983191615 0x1b4a63dc51f0fc9 0x2b3e3b08c17159e 0x2cce007800b1665)) (q (w 0x1d461f80ed0f21 0xe8a63ec10f0216 0x1d4263fc3870542 0x9e450c4b099612) (w 0x131421c82fc9903 0x134417389f69907 0x8a2642c289115e 0x7144634c8796be))) (q (q (w 0x1d42644c06710ce 0x2d2c645c6bd01c2 0x146c3584c8d821a 0x324607a8652991f) (w 0x324e2c488a5121d 0x30e644843b0185 0x16d44698b530365 0x1ac2320c64b0c82)) (q (w 0xb2435c4c899032 0x5540ba844c8d73 0x325e094848a992b 0x1fc243bc8770361) (w 0x1b3a5d1c68f1746 0x1eba338c671064a 0x14743f24c9992ae 0x1eca64ec7f91937)))) (q (q (q (w 0x2dda64fc7ab0a3a 0x9bc5574b77885e 0xce1398032955f 0x285247bcb2311ed) (w 0x50c2b94a15884e 0x49609284f88ae7 0xb7a24dc4290935 0x4bc4aa42df8852)) (q (w 0x12c60a284b0825f 0x4921cfcb23073d 0x2c8c47e41258856 0x12c60e684b089f3) (w 0x2d0a47ec31905f5 0x77c04641a38346 0x255627a83bb076e 0x1bd25a1cc930219))) (q (q (w 0x19da649c7c318da 0x19de3e187f90d0a 0x20fa650c3c70815 0x1cda41fc45b08b2) (w 0x16fc44f82291492 0x1bec22081b28e6f 0x329611f8ba09947 0x2f12653c0750b81)) (q (w 0x1c8450e4bc58b22 0x25561ae89551953 0x16dc2d0800102a1 0x11f2000c1230b26) (w 0x57400084250852 0x8ac0da819903ce 0x60c1886f0bee 0x163445289470b62)))))) (q (q (q (q (q (w 0x1bba091c0ed0b12 0x74c2fb415d90e2 0x2d7c5a486e4884b 0x1d40918bd48853) (w 0x12e609484b890e3 0x324279837918fd 0x18ea655c36103be 0x41c0444cad8a3a)) (q (w 0x6bc5f881b4820f 0x83409f815897e3 0x20d262bcc5718b2 0x102c30f85910216) (w 0xd7407b83ba98b3 0x1d0c1e087ab0d96 0x8dc0e188910312 0x1f943b887df0d52))) (q (q (w 0x32ac65688650a3a 0x32b65ec8407003a 0x2ea2657c2c913e5 0x18b2658c3c713ae) (w 0x1eac1e0835d108e 0x8dc0c487dd0c86 0x1e143e387e5129a 0x70c432851d018e)) (q (w 0x32b45ec801d10d2 0x32ce07b88ba995b 0xbe2656ccad1005 0x8bc4924cb5862e) (w 0xa0c4598276924b 0x16b62d682569167 0x86440a880f10b9 0x147441a86a90f56)))) (q (q (q (w 0x175c42e4cb790ca 0x15741908c2a9973 0xc7405d840f0816 0x21742ea888d081e) (w 0x1bb43d58219017a 0x1c5c3c287c70d52 0xe400e8cb70a3a 0x28b603b8a2c9857)) (q (w 0x32e265bc1111075 0x103c39a861f0a52 0x1b2c65b8cb98386 0x1eac00e81c3131e) (w 0x21a4615851d0eb2 0xfac474897e9857 0x23543cc4cb78782 0x32dc1de82af0596))) (q (q (w 0x21a428e86ed0386 0x32ee00e8cad1856 0x32465581df154d 0x1b2a553c40718ca) (w 0x70c3d58aa7131e 0xd8c5ec4aa78eb2 0x2a9c0e18cb70776 0x32ec656851d0c76)) (q (w 0x3192553c01d10d2 0x30ac65b83b706ba 0x21a428e80530386 0x30ae656801d154e) (w 0x18425382bf05e9 0x142420e827714f6 0xc3441d89890a0e 0x1b2c31684f309ea))))) (q (q (q (q (w 0x70c4c78c651972 0x7428e87590f92 0x18b45148caa9977 0x1eac65b89f318ca) (w 0x28404e80a31976 0x101c28e87c90c76 0x32b455388690386 0xae2434cc2b003a)) (q (w 0xae61d783ad06d6 0x31fa401c8691005 0xd4405f8367019a 0x157400286050aea) (w 0x205443580190126 0x26ec30f83490b22 0x21a607684070816 0xfac35488e91121))) (q (q (w 0x2dd41dd80c70782 0x1312448c7c906ba 0x13ca514c2590a52 0xfac1dd4aa786aa) (w 0xc94516868e9857 0x27ec20687a1061a 0x17543f5888d18e6 0x1e343fc88ed129a)) (q (w 0x8aa639c1c30faa 0x16fc5168cad982e 0xc5c2e6868f0f42 0x224c12b830d064a) (w 0x70c11a83c901c6 0x225a65bc7610e8e 0x183a21cc4390876 0x308c1d7843f158a)))) (q (q (q (w 0xa0c1988305055e 0x2d408483c114f6 0x1a3c031805b0222 0x290c2f38b6f16c6) (w 0x1f5c20e87eb182e 0x1fc43a381c30fc6 0x3b45ec800d0ef2 0x12345d143318ec2)) (q (w 0x16340bd89010912 0x225e3478b6d16d6 0x163448085fb1905 0x2b1618b8bd500ea) (w 0x202440f8a7b1769 0xcc4166889700ee 0x32dc3698bd90fae 0x1d846398ac50f42))) (q (q (w 0x1f8c3a387790386 0x16c60843318fe2 0x18c347817b182e 0x16fc4358b6d0456) (w 0x8bc12b85cd101a 0x3b456287a10662 0x1ecc65b86d30dea 0x1fc43a387610386)) (q (w 0x16e40187e30ef2 0x1bd418b807516cd 0xb2c16787a1182e 0x2f6402d895d055e) (w 0x1de43f887470386 0x2bc655405b9006 0x29c3d9898f0da6 0x3240ef836116ea))))))) (q (q (q (q (q (q (w 0x1d8402d865317b2 0x1f5c20387470386 0x16e40187790fe2 0x2e430f8591102d) (w 0x1e3439388690816 0xe437a87b30ec2 0x8cc118883e815f 0xcc64808257098a)) (q (w 0x103c30f86190bae 0x1734198858c907f 0x4443584331901a 0x2b160e48c1a912f) (w 0x200c3f1851f015d 0x26dc186883e9747 0x1d843ea878d0e4e 0xc5c1988bd4907f))) (q (q (w 0x1c9c0e1883f0f42 0x1ecc3b087d50f1a 0xf0c1e287470dea 0x16c3f187b31746) (w 0xcc640187f10ef2 0x1d1c56781c31251 0x1fc43b086d3046a 0x262241fc7790dea)) (q (w 0x203445e89ad0172 0x95c5ec85cd06ba 0x1fc43eb81c318e6 0x1bd43a386d3046a) (w 0x14c3b0833101ee 0xcc602d88030ef2 0x24a620e84f517b1 0x2f646558b8f1055)))) (q (q (q (w 0x29ec49489bd031e 0x1d1c0e181890ff2 0x18b405087d7080e 0x28c07d83870542) (w 0x1d843d987f1013a 0x200c3bc83310ca6 0x1264562492980b6 0x31b433b897f0e7e)) (q (w 0x22f41e080cd0ff2 0xb24150884718fe 0x20fc1c3862d0676 0x3d437a86d3046a) (w 0x27405187611252 0x1f5c20383310ca6 0x16c40187790fe2 0x13602a804c80b7))) (q (q (w 0x1eaa066c1110d5d 0x1c7413b43318a3a 0x1c7611b86428cef 0x88c33b473f878e) (w 0x20d443887991262 0x1f9452187dd0f92 0x219428e87710e7e 0x135c02d801d0447)) (q (w 0x187a3ccc41d17b2 0x20fe2058869178a 0x2aac50c88750ced 0x141c4de8c5509d2) (w 0xf041e4893d0d96 0x20d441f87c9080e 0x1e143b8873f0fca 0xe4432851d0e2e))))) (q (q (q (q (w 0x16c3cc8bd909ae 0x4ac49c8af290d3 0x4ee09681290276 0xe5c251832912d9) (w 0x32ac31688f31056 0x2f6409d83610192 0x21a402d84070f32 0x9cc173896c8f33)) (q (w 0x21a64fb830304d6 0xcc2494c2af13dd 0x5dc10647998f32 0x128458688f702e2) (w 0x23de10689d102ef 0x26b649c81a118a9 0x5624e8c5431739 0x7d44f449ef91ea))) (q (q (w 0x2f641ae83ba83eb 0x1c743f249e98f32 0x2b16432851d0ee2 0x2b12567c1b711d9) (w 0x1dc24f4c9e90782 0x2f644f4851d1122 0x24c418148918f32 0x2b164f7820c93d3)) (q (w 0x107426b822300b5 0x88e5ec8331003a 0x2e7605080a309e9 0xf9c4b380b918b1) (w 0x3dc1db89550782 0x2a04479812b00a6 0x88c5ce80dd06ba 0x88e4488bd9083a)))) (q (q (q (w 0x13ca4aacbd50ded 0x10144b3837d040e 0x1284251835d076e 0x3dc4998489085a) (w 0x101c09d805300a2 0x2f64111805b1122 0xecc5e140538f32 0x5dc0b98b3113ea)) (q (w 0x18b209dc50911ee 0x2e74279813b18ae 0x14c050809d0146 0x2f64111889100b6) (w 0x150437140538f32 0xcdc516413b8dde 0x5de250848882e7 0xfac167841d1439))) (q (q (w 0xfea111c3bb077e 0xcdc50b437d8e42 0x1fe416681768767 0x21dc0c487eb02f6) (w 0x3b403381c116de 0x290c3fc41778dea 0xb0414183c704ee 0xc1c18480af083a)) (q (w 0x1a3c19b807702e6 0x1ecc26b87d702ee 0xc6465140af8ec2 0x27b20b9c0750382) (w 0xec40cc81bd03ce 0xac4437822b0bee 0x3b43ea87eb182e 0x5de3a380750ec2)))))) (q (q (q (q (q (w 0x12240ccc2af1205 0x6c40d9817b0882 0x238452d41e780ea 0x1fe45f481e7036e) (w 0x1a3c0bb8479181a 0x229446b85b102e6 0x1e845ea85890b1a 0x1ecc3b080ed015e)) (q (w 0x1f8c3eb805b0976 0x1d1c32987790dea 0x2be5ec84d700a6 0x1b4c22080df1205) (w 0x261403a82230afa 0x2e420e8c170f42 0x2dd415782cf0596 0x1d1c3eb835d12ba))) (q (q (w 0x2f6405787610fc6 0x2be02986530dea 0x24c433b80b10a31 0x26241bd8cab09e6) (w 0x101c1b080c9014e 0x2f640ef87d700b6 0x18b2058c053015e 0x2f6405883610192)) (q (w 0x3245ba40af815e 0x5ce0e98a028163 0x5de16482b5130d 0x24556836512e9) (w 0x10b40a28c4083cf 0x11444e9820c8447 0x2a9a1b2cabb09da 0x13c18445198a0e)))) (q (q (q (w 0x3f41aa895a8e8f 0x77c5744799864e 0xe3c1ab895a9123 0x23de16283b686af) (w 0x11d623a842f0e5d 0x256e21784310999 0xef24bac0c914fd 0x21fa4c2c2cb136e)) (q (w 0x9a243fc85d0386 0x23dc4cf426998ea 0x1b0c652874e91ef 0xaf44b849d38dc6) (w 0x27d615f897093db 0x22bc4b684a312e1 0x26c250bc38f13ea 0x1f5c13b4a7f8172))) (q (q (w 0x25f2553c391071e 0x19b2574c8af05ca 0x22e41d3897106ba 0xd644cf4ba38712) (w 0x4e425c4bb584e2 0x1f3c13b4139825a 0x2f162508a268973 0x165a5f4cc990f59)) (q (w 0x64c215860302ca 0xdac1a888ed03de 0xeb22cbc2550a76 0x20543048c1181da) (w 0x306e0c18b628c13 0x31060f280910b6d 0x8dc50088a912ad 0x1e943de8b510dce))))) (q (q (q (q (w 0x1ffa454c76b0f7e 0x315e15880e3047e 0x8dc46b85410ed1 0x316643785c10b5e) (w 0x1d9c11b89d718a1 0x1dd418b8a0493af 0x12544f54a058312 0x59438f87cd06d6)) (q (w 0x2b444ab8ba90a7a 0x1c1224ac23703de 0x12543ba8957091e 0x150415883ab140a) (w 0x242c44f861f0bae 0x102c30a88bf0c26 0x1da411b8be8892b 0x1c1418b88888e0b))) (q (q (w 0x2f0436f47058f5e 0x227c47687690ee6 0x102c30f86130bae 0x280439f86de9113) (w 0x184c44f82b1092a 0x24c2cb44958816 0x205460882370456 0x1bbc38d877301da)) (q (w 0x159444f88bf092a 0x184c30a85d70b22 0x1256382840b0c3e 0x165e3d78bc10de1) (w 0x106c17787210805 0x213c3f54403954a 0x1c6e0c18c568e0b 0x291a39fc42d1641)))) (q (q (q (w 0x9b41fd484f916e 0x29041d548b784d6 0xac40c18a030902 0x27ae485889f0b7e) (w 0x17344f581890f79 0x1032502c23711da 0x1ae18c806b1616 0x8dc3c986430f41)) (q (w 0x291e5ea801c9483 0x3b42a0860f0b22 0x106c177837c9617 0x16fc427437d954a) (w 0x2f52427c5cd0b9e 0x2c8600e85cd101a 0x2f060e781cd1885 0x304236cc2eb0db1))) (q (q (w 0x1eca062c0ed018a 0x2fa63d287690e3a 0x25b262bc4171951 0x72636c2eb05de) (w 0x253400e4c7380ea 0x2eee4528bba98eb 0x10942784c838b12 0x308c30784170aca)) (q (w 0x109607682b10a82 0x2972611c1c30039 0x29043b3487990f2 0x2812520c4110782) (w 0xfec17584f9036e 0x28161e0837d06ee 0x1dcc36f80ed18b1 0xf0400e8a0515ee)))))))) (q (q (q (q (q (q (q (w 0x13e40db8a4106fa 0xddc20883fb05d6 0x125624a88a8940b 0x135c1e08a41140a) (w 0x2802454c41106fa 0x30344ea49b99372 0xf0439d84f893ab 0x22a45f4473b8ed2)) (q (w 0x1e4a454c4110782 0x22a41b4849513ae 0x9cc26b83c106fa 0x10441bb83fb05d6) (w 0x27564ea86e29153 0x5ca4ebc18f0911 0x5ce00e84f10aca 0x74c1d588a31405))) (q (q (w 0x13dc27784f10692 0xac44f586630a76 0x28063b587bd046e 0x1e4c3c889d50ecd) (w 0x2806500801c93ab 0x13e2502ca6f0ddd 0x27545008889036e 0x13dc0b948898782)) (q (w 0x8dc2058a8f0c3e 0x22243b487a50f5a 0xf0420e89d5092a 0xddc1fd82eb09ae) (w 0x21e20b9c8a90822 0x2b4429e81650336 0x10ac2eb8565117e 0x25fc547861f0c2a)))) (q (q (q (w 0x1efa24ac2370816 0x23b40db84f91846 0x1b9c11b80ed109e 0xbac1e087a50ed6) (w 0x1252427c37707f6 0x12561e082e505de 0x12543b48a470dbd 0x213c205861f0b22)) (q (w 0x135c1e0817313aa 0x5ce1bb841107f6 0x12563c883170f5d 0x1f9a427c17b16d5) (w 0xac44d345978b2e 0x1e945ea86e690f3 0x1ed44aa801c9113 0x1e8c205861f0b22))) (q (q (w 0x5cc20887c50782 0x8640c1892c82e7 0x147436948a9846a 0x30da496c8e9046a) (w 0x1ffa2a0cb5f0a82 0x2d440c180e3046a 0x246a4aac7bd0d8e 0x21c400e491b846a)) (q (w 0x1ef4373851d13ab 0x28166088a049403 0xff2520c4a11525 0x2a9420d82ef1486) (w 0x278e13589e294df 0x72549cc5b0fad 0x10943734be997fe 0x30363de87a50f26))))) (q (q (q (q (w 0x3bc57a8a7714e1 0x147415882f901e2 0x1bd436b86ef0276 0x3be18b8a0504c2) (w 0x1daa078c38f1161 0xac4249495592aa 0x2d2c020883e8927 0x150409d83af0e0e)) (q (w 0x184c1308591113e 0x2d7c20589bb0c3e 0x7426b83c112aa 0x4ee0b988b501e2) (w 0x15064f18a6f18d9 0x1e9436282350e75 0xff42a0813b0ed2 0xddc45a896901e2))) (q (q (w 0x13a4606473b82e6 0x1eec00e8a8b0416 0x1ee43e18a7b0a3a 0x5cc39d83f50782) (w 0x21ac02089b892ab 0x1df438386e3107e 0x102c30f859109ae 0x20fe1a4820a8083)) (q (w 0x1045ea8a05106a 0x187c3098591113e 0x741e08a7b0816 0x1f2c21286ea8083) (w 0x7402084330f2e 0x1cec0b983c112aa 0x109639f8a5a8083 0x105c246890b08f9)))) (q (q (q (w 0x2a2c4a58613003a 0x25a453d8c9f0816 0x1043d487a50f5a 0x1cec1fa83f9084a) (w 0x3c2020c1730782 0x70c4c740f1916a 0x10963b986cd0fce 0x1b4a375c8610ee9)) (q (w 0x224c12984c50a52 0x175c480801d0386 0xc5c204861f0c32 0x31244028c4f125a) (w 0xf0409d8a6f1036 0x4ee0b980f10082 0x1b143d78c231505 0x3c409d87690f4a))) (q (q (w 0x4ee02081730782 0x1f0c3c984d71401 0x94c22e884484a7 0xfd43dc87c314f6) (w 0x72129c1730276 0x1a7c10c840b17fa 0x1cee3b387a10f3a 0x227c5ea80ef0b2d)) (q (w 0x187c309859111a6 0x1cec00e83c10816 0xddc1e083a30526 0x23cc24987ca81df) (w 0xf04077882b0f2e 0x4ec1fc83f50082 0x20d2077c25302e6 0x184c1a4889f1822)))))) (q (q (q (q (q (w 0xc5c065840912ce 0x11744028c4f00b6 0xddc1e083a304de 0x10c45528a928527) (w 0x94c07782931056 0x4ec1fc83f50082 0x8645f440ef82e6 0x1ebc41586a104a7)) (q (w 0x1e443d987690f4a 0xfd41fc80ef0f52 0x5cc1e080410276 0x3be0c1801c8083) (w 0x1b1c5a880e30ffe 0x13e209dc3910f7a 0x23340f9824f034a 0x1404561860d083a))) (q (q (w 0xff417782eb02e6 0xa4e020839106ee 0x15944f58c0b0455 0x10940c1861f0c26) (w 0x321c52483ac884b 0x227c30f856516be 0x109400e44938c26 0x8bc09d82930816)) (q (w 0xe4428083771586 0x4ee1e081730082 0x25fc0db86d907f9 0x2b0c11787a50782) (w 0xe440b9850106ee 0x1eba149c7690082 0x1da44bf82931846 0x2b0c11783c10527)))) (q (q (q (w 0x1e940b9850106ee 0x4ee02083910276 0x8bc1d586070edd 0x23141a4820f0562) (w 0x1e5c47988fb0f96 0xf0409d8a7b0f52 0x4ee020839502e6 0x8ac27983750b89)) (q (w 0x241c5ac817b03e6 0x140443e84730912 0xa720f9c0e3045e 0x178c18a827b08b2) (w 0x95c12a89e701a2 0x2a405581f30f7e 0x1cdc2e685810202 0x1b1c3dd876b01c6))) (q (q (w 0x1e0438787930d46 0xe6428083910f6e 0x124c20540a9845e 0x2a611785010152) (w 0x2a43d2822f0525 0xb5c17582ef05ca 0x14041bb8ac307fa 0xf040b9813b14de)) (q (w 0x29ea054c0410722 0x4ec05483f90e7e 0x1060b98041072a 0x173444f89770db9) (w 0x1a6c10c83c11342 0x1d8c35e87610e96 0x2a6020874f0eb6 0x1b7433c80e11735))))) (q (q (q (q (w 0x45c3a7875b0d7a 0xffc02083c10152 0x2ae02088648153 0x1d42054c0a90806) (w 0x2dea054c0a90082 0xe4405440d19132 0x256c13b40a987fe 0xfbc1f98aaf0826)) (q (w 0x1d4c158806a81c3 0x1d3c3ad801d0cf2 0xfec139836880d7 0x40645b83770746) (w 0x1aa09dc2b113b1 0x7bc47841738782 0x4440b9875083e7 0xddc1fd82eb0202))) (q (q (w 0x38605480e10082 0x4060e681cf05e1 0x1b62055c0e10155 0xfec0358a0f0202) (w 0x1c8402083c10722 0x1d4405580e1083a 0x117c092406b8082 0x250433188790a6e)) (q (w 0x914305889f1202 0x123c15885670756 0x18d444684088157 0x315c43c40e1862e) (w 0xd244fc875301c2 0x1d2c3ae87610156 0x1d5c3a7875b0ec6 0x2a403584350782)))) (q (q (q (w 0xc5c3f340ab8082 0x38617f82fd0562 0x1d4c00e848f17dd 0x1d6c3b1874b0eba) (w 0x3444ab41258e9e 0x2ac1c8812481a3 0x2ae03580410782 0x1d42092c4551389)) (q (w 0x2194055c0410156 0x10f443c41738082 0x184c469890b1002 0x1d6c15883c113f6) (w 0x1d4c3b1875d0e9e 0x1ac0b987590722 0x1043a880ab0082 0x1ac1be886480d7))) (q (q (w 0x27e405440ab8082 0x2ac054c0410eae 0x1c1c18ac48157 0xbc40c781dd132a) (w 0x12245e184731676 0xb9436c84cd090a 0xddc1fd82eb05de 0x2a41be80ab0082)) (q (w 0x16945c3417380d6 0x126410a82110876 0x2fbc5ff80970b6a 0xe64204869b0c3e) (w 0x11e41e0801d0386 0x1d2c3ac87550dfa 0x25e3a7875d062e 0x7360e18c3f0361))))))) (q (q (q (q (q (q (w 0x1d8c3a98173012d 0x1ac1be80ab0082 0x30fc600406b8152 0x1d7204bc74f0dba) (w 0x2a442468829024a 0x1d3c1e08aa5050e 0x1ac020875714f6 0x2ae22b8bf48153)) (q (w 0x1332092c53f0ddd 0x25c00e417388e6 0x1ac35e80f10ea6 0x25e020875b0ea2) (w 0x1d4c432883f1425 0xe5c129869a84f7 0x1d2c3b0827b0eba 0x29ec3ad82b10ea6))) (q (q (w 0x1d443a7809707ea 0x1ac02083c10eae 0x9ee078806a84a7 0xff42a080ab0eb9) (w 0x1d4c537875906ee 0x1ac1e0801d04f6 0x1d843a7875704a6 0x2192055c0410e96)) (q (w 0x2ac1fa87530152 0x2a6020825300d6 0x28fa055c80f16f5 0xfe455142538432) (w 0x1ac054809704f7 0x249a04bc0410eae 0x12240db8c3f02f6 0x1d72149c2e50db2)))) (q (q (q (w 0x8bc2a1829317a2 0x1d4c1bb8ac307fa 0x1d2c28083c101e2 0x2a404b801d0082) (w 0x1d5c13d409780d6 0x1ac0548041012e 0x16446398a088083 0x22e42d4406b8c1e)) (q (w 0x2a6216833e812f 0x3c62528bc309a1 0x1d3c3ad8b990d79 0x131c513427b8ea2) (w 0x1a408742938672 0x130c0ce8a14853b 0xcac55142ff898a 0x60c5b34315915e))) (q (q (w 0x203c56843398562 0x2dec00e436990d6 0x1fa41ef897086eb 0x43443787b101ba) (w 0x1734406882d16da 0x1f4c35782191222 0x1bcc033875f0fea 0x1ddc63487450382)) (q (w 0x2f6c418437d8722 0x44c36883df81be 0x1d1403381c106fa 0xe443bb8c690ebe) (w 0x21cc3cf437d8de6 0xc221f7c06300ea 0xa243cf43f380ee 0x9521f7c07507de))))) (q (q (q (q (w 0x1b4447580df17b6 0x45c3578219022a 0xdf43af874507de 0x2f643fa87770de6) (w 0x6b4086437d8722 0x9542e6880d0b7e 0x1ddc36888eb01be 0x6b637987450ebe)) (q (w 0x18c03a88db0f3d 0x8bc5e687f687df 0x954568840b09ee 0x196c2e686130a56) (w 0xdf43e0858b101a 0xd4c173827687f7 0x2e43d88ab51176 0x434087886b01ba))) (q (q (w 0x1f4c0d683fb07fb 0xfee379875f0eee 0x14e43f48bb70fed 0x16244a388bf08fa) (w 0x1b440a480df021a 0x1abc47881110bb2 0x86412882130a4e 0x10d45e783ef07f6)) (q (w 0x1c8c3e88bd90fea 0x134424686f30ebe 0x70c3f784d308aa 0x2a8a1fdc7770e8a) (w 0x1f4c0c187e90946 0x2ad40f180a487ff 0x2e43d8891f041a 0x52c06e808f01d2)))) (q (q (q (w 0x6d4086810f10d6 0x170c2e285b10ac6 0x83c12883ff14ba 0x1d7c3c587d10fa6) (w 0x1fbc0dc81bd0de6 0x2963bb87450386 0x2eaa1fec7d307f9 0x2b4411787f712a2)) (q (w 0xff440685cd04aa 0x1d7c3e980a5035a 0x1d140e187ef0de6 0x248418340a58eee) (w 0x29403180750f3e 0xfec23284710fc2 0x70c3f784d109a6 0x1f4c3bb87450de6))) (q (q (w 0x6b60e18776814b 0x103217ec07505f9 0x4721fdc30f078a 0x32431f43fd8732) (w 0x23bc37943ff8196 0x43a201c7770172 0x109603384099772 0x31ba22cc15f035d)) (q (w 0x258416684191546 0x1e7c03183ff0fa6 0x117e3a286f300ea 0xcac22f8aa317b1) (w 0x1d43cf87d3066e 0x1d7a22fc6f30e8a 0xe1418444938466 0x1d1403a879f00c6)))))) (q (q (q (q (q (w 0x273a22fc45f0de6 0x30aa263c0d503e2 0x1ec436880f70706 0xf0c1ea83d30fee) (w 0x2034309840b07fe 0x1bcc05c845f021e 0x1022293c37d0f82 0x273c09a8885032a)) (q (w 0x952295c211042a 0x1f442958403098e 0x1abc3a287770e46 0x17342c58579018e) (w 0x2e422f810f101a 0xe141f944038de6 0x100c2f083130f3e 0x102c18682db0a4e))) (q (q (w 0x1f043c587d1081e 0x203430983ff06fa 0x1bcc05c845f021e 0xf0c45987b085b7) (w 0x1fdc47189b706ce 0x31ac1918b850bc6 0x32c207840b061a 0x1f043c587d307fe)) (q (w 0x7ac09a855f06fa 0x1c8c5c0888102be 0x2f740e08425032a 0x203430987d10eee) (w 0xb6c3468067021e 0xc8e37980b90e8a 0x184c191831f081d 0x1a34033810f101a)))) (q (q (q (w 0x1f0405c86f305b6 0x5a216dc74506fa 0x57c54d4015802a 0x6c40478043003e) (w 0x16d4087810d0366 0x31920b4c1eb0b22 0x16f405d821b06e2 0x1f4c2ac85930aa2)) (q (w 0xb6c391878b0fa2 0xc7e24987768437 0x1fa449c839d083d 0x1f4c47681830fee) (w 0x1d7c0bd87450eee 0x85c35781af0fea 0x16d43a2821502be 0x57e3bb85d704b2))) (q (q (w 0x2104191ca9d0ebd 0xc7c0af821b0ab2 0x1c403a806d0f3e 0x95c0f5816900c6) (w 0x1c8c3c587d104b2 0x187c2eb87450eee 0xe761be87c1081e 0xcdc052c1b70149)) (q (w 0x1ddc3a281c10d1a 0x100e1af89b087ff 0x7c406c82990069 0x15d405f821104aa) (w 0x1544002856911e2 0x4340478021008a 0x1d45bf82fd05f6 0x7040de83ff0f3e))))) (q (q (q (q (w 0x16442bd88d3073a 0x103c30f86130bae 0x1f04391878b0fa2 0xd63a2877706fa) (w 0xd4635830d0149 0x21da052c37d0f82 0x1ec40c1863114b2 0x178c60183c30492)) (q (w 0xf041be87c10abe 0x96412b81eb0a6a 0x1e2c39187450eee 0x2ae43fa40bf8fa2) (w 0x1f4c10a82170d5e 0xef43d840d98eee 0x11fc06e82af0562 0x36405f819510ee))) (q (q (w 0x96412b81690c6e 0x1ddc391878b0fa2 0x3661e0874500ea 0x178c60183c301e5) (w 0x10c002855d0afe 0x6c4437808f003e 0x20b45bf810d0366 0x1fa406c85cd101a)) (q (w 0x1e2c3e884a1095a 0x1d41be87c10e46 0x1572002c48d0e8a 0x6c4047801f0086) (w 0x20b45bf810d0366 0x1d7a06cc075101a 0x3642e680f391da 0x1f4400287f71712)))) (q (q (q (w 0x1d143bb87230f16 0xd43cf830f0626 0x16052837d0f82 0x28d436882150199) (w 0x1f0439187d10e86 0x1ddc12c825706fa 0x8bc2a587f71712 0x1f043c587d104ae)) (q (w 0x3361e0877706fa 0x297c49c860d083d 0x1fdc2ab886f0fd2 0x5ec02183670786) (w 0x300c5c4808f003e 0x4340d981b10bc6 0x203441680d916fe 0xf0400280cd0b9a))) (q (q (w 0xc34391878b0fa2 0xc4c3a2807518d6 0x1f0401a879f061e 0x962002c0a506fa) (w 0x25fc30f85d702d2 0x1d405280050816 0x1c8c3c587d10f3e 0x1d143bb837d0f82)) (q (w 0x1564191810a800b 0x1c4036815f0436 0x7ac0b4831f00c6 0x16441ff897f04b2) (w 0x1f44205861f0bae 0xdf43e087230f16 0x29600287450eee 0x128425684191705))))))))) (q (q (q (q (q (q (q (q (w 0xde43af88ed0fee 0x83c3e9860d171a 0x1fda066c77704b2 0xaf43d883c70a96) (w 0x864357882b05ce 0x1f4c06687f5115e 0xd4186837d0f82 0x1bcc05283c1000a)) (q (w 0x1ddc12b822f04b2 0x1f4c2f2854a819b 0x3cc3fb415f97b2 0x95c11780cd02be) (w 0x1bcc05283c10eee 0x27c421f81ae819b 0x261435c87e90306 0x1f8420f882d0e8a))) (q (q (w 0x1ec43af82370ebe 0x1ddc1be87c1078e 0x29141d840f38782 0x1c40368307055e) (w 0x21ac40a80ed00c6 0x65644f880d0786 0x1334239894515f1 0x1fdc0af85e503da)) (q (w 0xf043e98bd901e6 0x10645c8827681e7 0x5ec1b78abb15c6 0x26c40d981b10296) (w 0xb6c3a287d307de 0x3342e6882d01e6 0x2940028035061a 0x1bcc00283ff0de6)))) (q (q (q (w 0x18340d382a4800b 0x60c47687fa806b 0x99431e875f014b 0x6742cf82ff0abe) (w 0x95c26181eb02d6 0x175c2da890104b2 0x1cd4207861f0c32 0xdf43e087230fa2)) (q (w 0x143f781ad0eee 0x5ac50a40cd8e8a 0x57e4a484c081e7 0x20b42e6825901e6) (w 0x1fbc0d687770e46 0x5ae21a8745000a 0x2be4260815b1429 0x15242a5850f091a))) (q (q (w 0x10d43a281ad0e46 0x58c0af41a78fea 0x1fa40c1859f035e 0x1c8c3e881a7137a) (w 0x1d7c21a8745035a 0x334190816b02bf 0x1fbc1be87c1086a 0x8cc475822f000a)) (q (w 0x1d7c11b87f70462 0x167a0b5c3c10eee 0x55457141a788b2 0x14342538af904ee) (w 0x26f42a4854b0a1e 0x9640d381830fd2 0x5ac32585d70b6a 0x1c8c3e887d30782))))) (q (q (q (q (w 0xc5c3cf8745035a 0xdf43e08435019a 0x23ac11780050fde 0x8dc3fb82310466) (w 0x5ae3fa87770ebe 0x18e435782150b29 0x130453d80a50742 0x96407981a702be)) (q (w 0x18642eb85b51202 0x1fdc0b5840b0c3e 0x23ac11b82330462 0x1f443e9822f0ebe) (w 0x1d140d687770e46 0x33418e83210fea 0x1fbc1be87c1086a 0xb243d8415f800a))) (q (q (w 0x14d416f84890786 0x5ae24687e90f16 0x6243d882c90911 0x1f04246816b0fee) (w 0x1fbc0d6877706fa 0x60c3f4817b000a 0x26f457c416b8e8a 0x263c3fb86d115ba)) (q (w 0x18c0d587b10312 0x28540b1815b0366 0x1fa40b584c108aa 0x6b43bb87230306) (w 0xc8418687f50e8a 0x1f0406683170f3e 0xf0400287ef06fa 0x25400d871882c7)))) (q (q (q (w 0x89c2d68927007a 0x1c8c3c581630456 0x6b41be87c112fe 0x24042e685bf105a) (w 0x1fbc3bb8b7b0ba6 0x29520b1c745000a 0x13f401e80950036 0x8ac11385ad124e)) (q (w 0x118c290862a8037 0x4cc00d816b0982 0xc84391878b02c6 0x25fc06683170f3e) (w 0x20b40d6837d0f82 0x174c48085cd0b7e 0x143f7877716f6 0x5f400d403d8e8a))) (q (q (w 0x1c8c3c5803d0262 0x17342df882d035a 0x143f7877716f6 0x10d40af875f0e8a) (w 0x8640a589128037 0xdbc13b86af15c6 0x10640318a4f1056 0x31bc1b889b10512)) (q (w 0x32e418683170f3e 0x1f043e9801b0a46 0x6b416d877706fa 0x6e3a280050fde) (w 0xaf40c18b630f61 0x6b452783030fd2 0x1d7c3a280050fde 0x10ec463403d8de6)))))) (q (q (q (q (q (w 0xf41868735081e 0x1f041c08ad300c6 0x143f781ad06fa 0x1f4c55187e10e8a) (w 0x1ec201ec01b17b2 0xbb41db848516e2 0x6b44b488070656 0x107c3a280050fde)) (q (w 0x2f641c587d31546 0x25601e875f0036 0x175c12c816904ad 0x1fa424680be819b) (w 0x8cc3fb86db0a96 0x1ddc12b88ed045e 0x1d1400287ef035a 0xf04379875f05ae))) (q (q (w 0x1ec442387e8817f 0xf04416819510de 0x6b4066861f0816 0x1ddc3a280050fde) (w 0x1f043e8878b0e46 0x85405f413186fa 0xc8409885cd04b2 0x33430f840f0816)) (q (w 0x1f04391878b0fa2 0x1fbc0d6877706fa 0x2a8c3578745000a 0x1d7c00d8bd90fa6) (w 0xf604a803d0de6 0x1fdc0ca89250a95 0x1fa43d8894d1372 0xabc17382e5057a)))) (q (q (q (w 0xf40318307103e 0x1bcc04a80c30d1a 0x1c8c3c587d10ebe 0x6b43bb837d0f82) (w 0x1f843a280050fde 0x6c5ec87d31546 0x25621d84c0807b 0x6c5ec83990079)) (q (w 0x1d4066873c8037 0x1c8c3c587d10de6 0xc5c3a281ad0eee 0x1fbc3e0801b0f3e) (w 0x240a002c37d000a 0xc5c465401b80ea 0xa9c1508986807b 0x30e0e2880a817f))) (q (q (w 0xbf2098c3c70755 0x3b43a5413384f2 0x1ef45b786e682bf 0x74c11641638d06) (w 0xfc435d41698306 0x11c02a82f482d7 0x22c42098958832b 0x37439441ad87c2)) (q (w 0x7b61db8a53055e 0x294c15780dd1205 0x12bc24141f1876e 0x3b4517886a8437) (w 0x996250829e8493 0xa6624282e3144d 0x9ea16dc46909a5 0x7dc0fd427b9612))))) (q (q (q (q (w 0x217403a88a083ef 0xaf451541fb8386 0xbfe42983070612 0xc0a0a1c1430969) (w 0x218c3b4431f85ca 0x103c2b686188647 0xe3c5d140818102 0xedc04683ba86cf)) (q (w 0x3240658646811b 0xc8e191875086f3 0xdf63d780ed0eb9 0x1e1a1cec1c3035d) (w 0xe8612f826308f6 0x24721d5c51f0009 0x68424343ef8ac2 0xdcc49e41a18a96))) (q (q (w 0xcbe197893107c6 0x19c1928a3b0219 0xfc61648bbe86e7 0x2e5a1f7c3ef16f5) (w 0x14344bc43ff836e 0x204c30d44138a66 0x25a427c44258396 0x95c44c8ba888b3)) (q (w 0x118e171890888bf 0x11ce3ba8bf904ad 0x2de223dcb010dcd 0x117a23fcb7f11ba) (w 0x1e4c3b387910386 0x1efa241c79d0f46 0x1ca2243c5151652 0x1e4c3de84938562)))) (q (q (q (w 0x4ee1e3813a896b 0x1b1a263c1630f49 0x1ef43e287930e36 0x13e648287530f4a) (w 0x43200dc01b0039 0x3ca091c0ed0246 0x2e3214dc4c10536 0x12fa27ec21d0a0a)) (q (w 0x4a225fc295052e 0xb8c18445058142 0x137c5d4450f8616 0x22fc11484df9822) (w 0x3b42c488a511ae 0xe1a28ac3c710d6 0x148614483610192 0x2eba293c2bd0609))) (q (q (w 0x294a295c26d0a1a 0x68a29bc26d06a6 0x317420e41a38862 0x238a29fca8106ba) (w 0x70c61e454187e6 0xce13880328a87 0x13ba2abc389154d 0xf9c35d45618a02)) (q (w 0x15a600489748acf 0x23da295c2750a55 0x2c8c22c457591ca 0x9d613a853688b3) (w 0x25b225bc95b096d 0x231414f453792b6 0x15e61998a16853f 0x15022bdc1211579))))))) (q (q (q (q (q (q (w 0xd944d84541800e 0x2960cb80a486cb 0xdca0cbc42b0571 0xf8c0f642b9838a) (w 0x14e291805283db 0xa4a1b3c39106cd 0x148c40142938666 0xd96144836486e7)) (q (w 0x432000c0ed0001 0x15fe03381c11026 0xbbe2a482ef1625 0xc1a2c0c8531461) (w 0x11422c5c8090ffa 0x26722c9c46911ea 0x2cba2cbcc3901be 0x1af2273c3b109ce))) (q (q (w 0xf041ed83bd113a 0x147c3dd459f874a 0x12c02782b48b4b 0x1b7c57b8248856b) (w 0x1b9a2d4c7690e96 0x1c4c1d645bd8816 0x8dc641886a8ba7 0x134461984cc8bcb)) (q (w 0xa6657384a30532 0x1fb43da88710ec5 0x1d82303c7a30dee 0x1d3a30dc69b0432) (w 0x18ae371879101da 0x2d2a318c0ed1659 0x92231fcb49133a 0x1ed43b187ed0562)))) (q (q (q (w 0x1ed232dc7a30dee 0x6a433342d185a2 0x1a3646681850cd2 0x1e92357c2991789) (w 0x1efa25ac6e7096a 0x1aee373879303f6 0x1b4657585bb10ed 0x1b662c48947165d)) (q (w 0x1b6e0c281a90cd1 0x2f40868beb0199 0x90c2c88c7d00ea 0xf1c65086430c3e) (w 0x1bf43a687550d36 0x21da379c7510e9e 0x2df4373471382f6 0x1c6e1e387a28e33))) (q (q (w 0x1c8637880750f39 0x239c35e82470ec5 0x1c8e284889a848f 0x1a0238dc71b0f21) (w 0x8dc44347378382 0x22fc32b84888e77 0x4f41e38615031e 0x56427b877b1942)) (q (w 0x32410684f31106 0x243b3852103be 0x195e3b4876b06c2 0x68e24281a30915) (w 0x14da39fc2cb1965 0x111c2444745871e 0xddc4b48600888f 0xfac45a83e28c03))))) (q (q (q (q (w 0x1dd418b87668ebf 0x174616785d08eef 0x5ca3c5c3170eb9 0x282c27941738946) (w 0x1c520fac50903ea 0x2c59880110e4a 0x7d60fa800f0cce 0x102c20783131711)) (q (w 0x16dc001857a8ccf 0x1a4c10c86f48007 0x24c43a3896a8af7 0x12b42a547158506) (w 0x8aa3a3ca7b04ee 0x13d22e3c53d0b8e 0x77c1b08521083a 0x180623286008f3f))) (q (q (w 0xfd61fa86c91161 0x252a364cb491915 0x8d43b347b1895e 0x45434047c18d86) (w 0x1f4e0e184c28fa3 0x102019c03312e1 0x2458847e192ba 0x68625481a08fd3)) (q (w 0x1fbe2c282ed0549 0x71403383df0ed5 0x1fd63df86c70dce 0xc943098aa10fe5) (w 0x37c61c89a9101a 0x1d0c36f47f780ce 0x1fc3fb8b390dee 0x43c5e5856a8fef)))) (q (q (q (w 0x164401d80590366 0x125c04089a90b6a 0x1be4033861f0932 0x1b0435b8867038a) (w 0x1b3c33886b50daa 0xee03f87f50fee 0x1b9c3b583df0ea5 0x106c5ce40598d8e)) (q (w 0x8ac2df891a80ff 0xc5c4e14081846a 0xfde1fb8bb2892f 0xf9c17288af0081) (w 0x102172c4ad0a96 0xd7410543e792fa 0x2cc4284854907ce 0x2a2c3d8845111ea))) (q (q (w 0x9dc52d828708ce 0xb96462891505ca 0x9da14cc46f0531 0x8aa1f3c33b017e) (w 0x146c3bc44998c3a 0x18761c88c488ad7 0x9e01380291606 0x1ddc1e388570ef5)) (q (w 0x16a44d489bb055e 0x18c020874b01da 0x29841a487690dbe 0x16a600e80270ed6) (w 0x3b412489291351 0x9c3b585a90e96 0x18c3b48a610692 0x2982013c0290dbe)))))) (q (q (q (q (q (w 0x9e013802986ba 0x16a602580f50e05 0x1c0c04f807f16e9 0x1dbc20d89371502) (w 0x15a4381409f804e 0x9c4ae894f009e 0x2a3a338c09f06ba 0xf043b5877b047e)) (q (w 0x2fc423866d07c6 0x13cc14884f707ce 0x1afc050809d0e96 0x19c402585a90e06) (w 0x27c1ae80270ede 0xf8e0648702813f 0x14bc32b45a9804e 0xd840ef84f30746))) (q (q (w 0x1c0c62483990716 0xa0c04f861d05ee 0x16a414883870602 0xc06013870306c2) (w 0x1da43ba815f0571 0xae633d801d013e 0x2e44624876f1545 0x123430e876b0572)) (q (w 0x1ec40e804f0912 0xc02013c6df004e 0x2f12013c02700ee 0x122a027c4a114ca) (w 0x2f4a15cc48510b6 0x3b41d8430193ca 0x70403380cc8747 0x1a2c03386f08917)))) (q (q (q (w 0xbbe28082ee8b53 0x1eec3ac894d0fc9 0x208230ec7850f8e 0x140c279465788ca) (w 0x81c287827706b2 0x10bc235828d004a 0x10bc1b842079042 0x81e01482071042)) (q (w 0x1e41acc39107f9 0xa341038419126a 0xd940f342078cb2 0x19640ab800718c6) (w 0x2052103c657040e 0xb232bcad1101e 0x214c2934025804a 0x79c1d587c91546))) (q (q (w 0x81c065828b155a 0x1672016c35900f2 0xb406588490402 0x2122016c35900f2) (w 0xb447d80790196 0x24c4434402d86b2 0x19ec433877483cf 0x70c39a42078ed6)) (q (w 0xb34026848886b3 0x17402680568757 0x15e03b89b70582 0x2b4202ec4a50911) (w 0xe4424344a5911e 0x2c8c3f78aa28a4f 0x2ccc5988ae08ce3 0x143e28782768d6f))))) (q (q (q (q (w 0xc0c574845d1381 0x11764b480410512 0xafc36ac0f1031d 0x207a37cc3291722) (w 0x2534381476f80c6 0x191c30885cb0caa 0x2b2428746119156 0xc4032450f8512)) (q (w 0x1961f886b88063 0x268a1f8c1b708b1 0xefc1dd82af0782 0x184c51283b6877f) (w 0x434394880d055e 0x521dfc3bf01ba 0x7bc122808f01d6 0x95c087810d0106))) (q (q (w 0x16442b888bf1222 0x103430f86150bae 0x5603381c1078e 0x30e216ec2dd10b1) (w 0x29041324459914e 0x1a41b446b9976e 0x1fd61938a4e8f63 0x20621f1c0cb07c5)) (q (w 0x1a9c4b882bf115e 0x1fde34f83910d62 0x323a3fec3911911 0x304c33747ff8722) (w 0x1a5c2c0801d0d26 0x1a9c290869d0d36 0x14350869f0d56 0x22bc16082bd0ffe)))) (q (q (q (w 0x1a7c07e89710ffa 0x3f43fb83890d4e 0x19be1c486a70d3e 0x123fbc4a3164d) (w 0xe4435887f70a36 0xcfc4b884a309a2 0x1fde3fe86a70712 0x2a123ffc39116b5)) (q (w 0x14d43ff87390702 0xe241c783910d4e 0x63a3fbc7f70ffa 0x121446781a1058e) (w 0x1acc1d384a70836 0x1ff420883890fee 0xe3c35389710722 0x8dc0c189428343))) (q (q (w 0x1a7434c80dd082e 0xd741578a75143a 0x14d428d80051096 0x1aac1c886b10712) (w 0x1a9c1ee81a10d36 0x4f401b43a7871e 0x25cc1c3807d0232 0x1a5c04e8105049e)) (q (w 0x12f453a854b128a 0xb1417182e905ce 0x146c002884b06ba 0xbdc1c886b112e2) (w 0xe3c35383dd0cde 0x1a4a01bc3a70d66 0x1ac428d869910e2 0x684355866f0722)))))))) (q (q (q (q (q (q (q (w 0xdc350869b086a 0x13442eb8a3c806f 0x38c1d7848d0c1e 0x1f611b83d1146e) (w 0xe4435880371031 0x38e1368714806f 0x230a082cb030009 0x1208cc3c3078a)) (q (w 0xfa455141a185de 0xbbe540800484db 0x1e821c7cbbb0009 0x1e4a1d3c68f00d2) (w 0xeea1e2c6e31352 0xccc18343d187c2 0x13d627a80048823 0x8e611c81d50451))) (q (q (w 0x12337caa50009 0x10433446979106 0xc2426582a88d33 0x45436942a98896) (w 0x1a9e3f480048997 0x1ac607682370451 0x142e542850b1335 0x1238ac2370a29)) (q (w 0x106c50747e9919e 0xd761ae80048fef 0x120f0c4d703c1 0x142400241dd83ba) (w 0x13c627880048a13 0x12277c4ef0009 0x106c00244f389e6 0x106626b84188837)))) (q (q (q (w 0x12275c4eb0009 0x13a400244ed89da 0x1406280800489d3 0x12283c5070009) (w 0xd6c002435586aa 0xd8e1b1800486b7 0x121b0c3610009 0x77c00245038a06)) (q (w 0x108626b842083bf 0x107a3fec95d0009 0x2874002441f89ae 0x19a633480048fff) (w 0x12400c9950009 0x2a1400243ed87da 0x201e26b8a5e9007 0x12405ca430009))) (q (q (w 0x1c94002480f9052 0x204e4f080048e4b 0x2a1a133c2670009 0x1ce4002481989ae) (w 0x206e53180048e73 0x1240ec9e50009 0x2a5400247498e92 0x20a64fe80049043)) (q (w 0x12289c4d70a25 0x2bcc0024831919a 0x215e59a8004907f 0x122b9c4d70ae5) (w 0x2d3c00248599626 0x218659e800490b7 0x12431cb770009 0x283c002487396ea))))) (q (q (q (q (w 0x6160c280049107 0x12155c2ab0009 0x179c00248879792 0x223e26b8bd88bcf) (w 0x3062449c4d71889 0x266c002489989ae 0x224644880049143 0x12120c2410009)) (q (w 0x135c2b345198a32 0xd961b280048acf 0x123ccc7990009 0x2e7400240b18162) (w 0x1060208004914f 0x12458cbb50009 0x135c0b5484b9096 0x15862b0800482d7))) (q (q (w 0x6b204bc0970009 0x2c1400241ad89ae 0x13f627e8004916b 0x154a28bc4d70a2d) (w 0x14fc00244d789ae 0x154e2ce80048a7f 0x12290c5210009 0x1f84002459d8db6)) (q (w 0x1c8e39180048db7 0x12346c68d0009 0x1e7c00245d18ba2 0x7d60fa80048f3f) (w 0x122f2c5e50009 0xb94002445d88ba 0xfde1fb800485cb 0x1203fc07f0009)))) (q (q (q (w 0x27c00243018602 0x9e0138004813f 0x12014c0290009 0x142c00246998d32) (w 0x163fb80048a17 0x1dca375c6eb0eb9 0x1da436f874b0bee 0x139e15884e68fc3)) (q (w 0x14422e4c0510b91 0x51c2a58549095a 0x13f420e88828a23 0xa6e14d84c28a93) (w 0x3182156c4b30559 0x28427947f784d6 0x231e1a484ee916f 0x232e0db848d0e75))) (q (q (w 0x167442c81a513a1 0x10da0d2c4af028a 0xfd42a643418682 0xd06238834087eb) (w 0x5141a08a7b0435 0xca42684341895e 0xa845594437895a 0x2dec0e18be48543)) (q (w 0x233606e89a8895f 0x233e12389650ef5 0x8dc11a83f50fb5 0x10c4219826f045e) (w 0x13541a1801284df 0x5040a381b70382 0x1f3c218842f028a 0x289c3e540138386)))))) (q (q (q (q (q (w 0x1d413780ed0b82 0x10b41d487970eae 0x1ea4218842f04e6 0x2bf457f801d0026) (w 0x4e0a381450282 0x4e00983911525 0x4c219851b10ad 0x4e1c887d7085a)) (q (w 0x742137c3eb049d 0x10bc2668b23010e 0x21e0a281410862 0x1ea2100c20110b5) (w 0xea442b8797196a 0x9e41ce85b30bfa 0x10b4226844b0296 0x4c3dc842f0866))) (q (q (w 0x5140a3814115fe 0x802139c0870f9e 0x9cc5498553085e 0x10b459287cb0306) (w 0x51400e87570862 0x231413788b88403 0x27ea137c145028e 0x225417c42738782)) (q (w 0x52c13c8317073a 0x2b24226844b0f2e 0x10b43d4851f0f92 0x51c0a08aff085e) (w 0x1f3c00987b9028a 0x9bc00e8183010e 0x10c42168b250f96 0x8061008757028a)))) (q (q (q (w 0x1cb41118c750f95 0x1e0c21187570402 0x5140a3814115fe 0x21c3e780130f72) (w 0x38c42a89e88027 0x214c18240878026 0x60c5aa40e380ee 0x107c28f875900ca)) (q (w 0x3b451741418026 0x4c0714145902a 0x19ec01d874a81c7 0x233c123874a828f) (w 0x1a0c5f9840c8403 0x241436483ac8447 0x257c200849c848f 0x4c14c426f864a))) (q (q (w 0x4c13b429989f6 0xfd6009887484ef 0x25a2200c0131055 0x4c07e44238026) (w 0x10b6009897081fb 0xcfa217c013135d 0x4c426433f8026 0x10ce00988028863)) (q (w 0x3a008c0130021 0x4c005400f8026 0x11360098aa28017 0x296a26ac0130bdd) (w 0x4c13345538026 0x17060098ab684cf 0x1ce22d5c0130b55 0x4c53d45ef8026))))) (q (q (q (q (w 0x1ce60098a668bfb 0xdc23abc0131091 0x4c56043718026 0x1e5e00988bc8f07) (w 0x2b4a3d4c01315ad 0x4c45647b98026 0x1f2e00989308f93 0x259a3e7c0131229)) (q (w 0x4c43947d78026 0xaae00982aa8fb7 0x22ea401c01314f9 0x4c33b482b8026) (w 0x212600989e88cef 0xd5a3ccc0130f31 0x4c05843578026 0x5de00981768163))) (q (q (w 0x27b2426c0131165 0x4c2bc48558026 0x21ce00989f48af3 0xf7243ac01317cd) (w 0x4c4fc43dd8026 0x19960098664912b 0x7c218ac0130629 0x4c13241f18026)) (q (w 0x7b600981ec84cb 0x30c20d6c0130359 0x4c42948ad8026 0xbfe00982fe90a7) (w 0x1602197c013065d 0x4c20945818026 0xad600982b48827 0x1a322c5c0130b15)))) (q (q (q (w 0x4c3a3468d8026 0xce00980328e8f 0x7d239fc0130e7d 0x4c35741f58026) (w 0x1176009845c8d5f 0xc02300c0130c01 0x4c35b43018026 0x79e00981e68d6f)) (q (w 0xf9a032c01300c9 0x4c13643e78026 0x142e009850a84db 0x25ba35cc0130d71) (w 0xbac25b40138026 0x22e620e82ee9167 0x54245dc2c10899 0x5842ad85a30876))) (q (q (w 0x131408f801f011e 0x6cc087810d0106 0x16d42c885711202 0x714433861f0c32) (w 0x16cc446886682c3 0x219e437874c8b47 0x5860e281610b46 0x12042d1c1830e99)) (q (w 0x98c12f85af128e 0x231628d878c917b 0x1132433c8bd10cd 0x13ec18048bd9466) (w 0xcec42444fb8836 0x98412f83a28677 0x106c23783008747 0xb24144833a9093))))))) (q (q (q (q (w 0x98412f81308677 0x233e20d80648263 0x1b843be80751839 0x264442580dd057a) (w 0x1ccc1ae842d0026 0x60c11a887a91b7 0x37407b874d0d82 0x1e3a46ec7870eca)) (q (w 0x14743c648e78cd2 0x23ce28e878491d7 0x23d63c2839111d5 0x1e0412f825d092d) (w 0x209224bc78911b6 0x262c08648f78c26 0x108c0d5806311f7 0x253c1e080dd0dc2))) (q (q (w 0xd7446d8781108e 0x23720d5c4970efa 0xb2c3fe87330386 0x6ac3cf862f0b96) (w 0x1e241ae84970efa 0x108c4db41ab8eca 0xd7416588e50ffa 0x240c03a8732892f)) (q (w 0x1b8412f825d01ba 0x2e423f873291bb 0x97437088dd0fb6 0x237624b877d04be) (w 0xb0c3c2844d11d5 0x212642581ab1092 0xba433e88750111 0x20844d5802305c6)))) (q (q (w 0xe1c3be82d305de 0x12f4065862f083a 0x237446d87810052 0x37442581ab0dc2) (w 0xa6424835d0776 0xe1c2cc82e30885 0x324120856905a6 0x212401485cb0f3e)) (q (w 0x23741ae81ab1096 0x1b041f88a828053 0x1d9405880f50e9a 0xf040d588db0f02) (w 0x357 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,2312457168329683110406533138440232),(2,1121525515335147634),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,15101305051),(10,170157800778035604002412226907182364614673),(11,139104932995102),(13,355825057190371354),(14,46),(18,114363102060679),(19,8671005656366835449920),(20,120960976830531),(21,14094229639),(22,16711803015),(23,127001244287006),(24,82209907568657337927475207),(25,132506923630817),(26,1121528813870252205),(27,15100739608),(29,76171182081769100989030417),(30,508960089508986894),(32,121510666289266),(38,114363102224523),(39,76473450479738995382894798),(41,126452830773345),(43,936862535705043083),(44,1008892084880801806),(45,1117024664419352673),(46,1085496716369961130),(48,1139523417747366029),(50,129207784661199),(53,1562799103778480157),(62,596749967690269139898234003485),(63,1058472916428152946),(64,2398342472749400956954),(67,1085484072321990795),(70,990912328638890130),(74,13577312604388663361575),(75,76473745654662473360932978),(79,1058466318552809536),(82,7383589410300383460056998363914283),(84,1085492319867273425),(85,1292595219824869423),(86,940939013525403965817992208413),(87,1117019161760940129),(88,120406859210866),(89,73751411801025943633633427),(95,129207314800841),(97,11142342353119804121105),(98,27808651527886044909617183),(102,8782530966338704686193726175043598),(104,37783101309053562094321711),(105,1558361475654434842),(107,136905574113449),(108,1022662088029662530512739385375),(109,128657491878089),(112,827016490425324027076103684110),(113,7822351843439678726283),(119,7181131819),(120,1085496716772851885),(121,297137347494716231541116469282),(125,14631010459),(126,123709286916303),(127,119860391796882),(128,1085466478122246202),(130,1058472919313989746),(131,62871116281940435107168392),(140,117269494288334069109948482),(145,282282671486287045049010348046),(146,1053962164874338334),(147,91819019944070),(148,94018043199622),(149,98416089710726),(150,124804368777350),(151,299613830707999702000601530415),(152,1558314197057232963),(153,12323321301549594304543),(154,14905419600110310195234),(155,92918531571846),(156,9298240006262598221958),(157,37782879903088132489469969),(160,8486488676031959261227),(161,9335174029561348718773),(162,3357676757270472679446),(163,76171182081769106693423151),(164,194621209362531),(168,1324114368224616454),(172,126455112851590),(174,1360215733547810830),(175,50032074285083),(176,2292177233700448645677644880396298),(177,579423643544551076710890995759),(179,3579082731498653745226),(180,11585361481450729627674),(181,9335169526510873321587),(183,8892398125847945208020),(185,9187564045424129581225),(187,8670956116774760267930),(191,17780452848009533727295386665674227718),(194,1139547609687883890),(195,941305650514968598),(196,4612122917623384465456),(197,10994736881380184383498),(199,11544125578),(202,8707854109071897878667),(203,57491484122092335728539755907505143818),(204,7489733916781627785230),(208,1139547608681250930),(209,1058470170803470504),(210,9335174030110097776754),(211,50180425894265383641185104880162127906),(213,995415924038058051),(214,76473450479738445626982515),(230,91281499948405366939050026),(236,1378164161628233746),(238,12148170866),(239,12013690994),(240,98968060182643),(243,614091105900292572029103235270),(246,626463856315559594915524763662),(247,14020966716625669070901),(248,5131994389537595341754876398133262),(249,64475265903537215234865257121279500322),(250,76472675576862014193336434),(251,136904768463029),(252,1135043461982617785),(253,34155069282441685553725471),(255,1121528813870399695),(256,16912711741),(259,1585399025263312960),(261,132506655015113),(269,1139543211641249949),(272,136351858401432),(273,106394770294026689950908432),(274,792372901440366748789819793422),(284,11585073224685896048666),(288,124259511984242),(291,856730677777242087376860889119),(292,3357676757270472679438),(297,1292599617871380505),(301,37783396483989135304392752),(306,9335137998013873062076),(307,139104932814962),(308,1117024664487215302),(310,136904030511261),(311,37783101309056312618123281),(313,1585388572453380175),(314,139102919499930),(315,14228750536),(317,579423646275164631312976044046),(320,1837524727892598790),(328,1035943376841785487),(329,72846451650959024357851345),(332,1085496717980836020),(333,61146921975065661993044060364001869858),(334,1288072926217814033),(335,1139540462124204220),(336,15503794342),(337,9150666051479267508390),(338,1121528813870252208),(340,614088083290492036487918715022),(341,9335174000970690699378),(342,9335151492319476555933),(345,109416679050661412314103857),(346,986403230782185611),(347,7343049349592778218679346689310730),(348,581900130225930512271197724686),(349,12175328519691929477130),(360,9298212975317508284491),(362,70730204160228680669446282),(365,1085494517749383337),(366,2515288693821595278891962281033762),(367,307042076882487431396084695084),(370,9335137995815051034738),(375,124259512238194),(376,98967590600762),(377,9298244509318241714317),(380,12322906976431257542726),(382,12322785372643577421855),(383,8523382166934332252302),(384,129208120082546),(394,1121523314701451409),(399,995409880751382726),(401,1441271737995706424),(407,9335137998014544224463),(408,126458467917914),(412,264946674421302480245042307086),(413,1085496718316495055),(415,132506252378321),(416,9335174030107010637969),(419,72543814313632103021019278),(423,896269657530032202),(424,1522279351851835410),(426,14295916658),(427,1013423729303273619),(428,4169432588351288385583),(429,117112149532786),(430,14698569842),(432,14161174642),(433,120410684416114),(434,8855477600705102135410),(435,1139539913442296027),(436,37782289463144991978414094),(440,127007485771918),(441,1080990363399692385),(442,175929444278332),(444,131951529902192),(446,1080983764852793371),(447,12148105354),(455,1032479775902164654429017956383),(461,1139547611097038878),(462,11142342363015744405542),(463,76171514199765411257778348),(464,199027308986435),(465,1558295503346032671),(467,9150512881256066441231),(468,127558852821199),(469,1062978718636040331),(473,1085487920612253835),(474,1139543211507310793),(479,66196436693305054948745230),(482,8265069130530817261582),(485,1139539913509396685),(488,1139534415481421978),(494,123709890977992),(495,2398342468350616248334),(497,10134569024),(499,129207314800844),(502,1139540463198052466),(503,34156139337725794375401519),(505,936862535235281035),(506,8892366588004559020166),(507,1139527816330846322),(509,1585320401255915597),(510,16711942288),(511,9335137998015349202993),(512,1671321),(513,1040451924338589843),(516,1771099123350428106766),(520,1085491219147604110),(521,9335174025161289031864),(524,15705333875),(525,129208120270962),(526,15705358563),(527,15436898419),(528,1062974317032202355),(529,1810641),(530,34155069282443883503108113),(532,119857236893723),(534,1843404),(535,7785453852792479875210),(536,116562125701262),(537,76171477279255118197964914),(539,1139543210769096880),(540,31738103154494604124217358),(547,1062978718233239690),(550,2040012),(551,1121523315976560841),(553,129208119345182),(556,1418666320295337998),(558,127008425853042),(559,37783211944481458322112560),(560,1441220608355999797),(561,129206643695786),(567,1085496717980950733),(569,11807051246232075632688),(570,623996742093032377856596467912),(571,1117024664621220008),(573,1135030266030170142),(574,13355929156955920621615),(575,2914918868504595914774),(577,5111761499046967536007330199470127),(579,1080987069696835665),(581,1072086299601892661338254336017),(585,32342123342444148541308942),(586,8855419053355559501905),(587,120410415915122),(588,37783211921946417352228890),(589,277331515939561726010775109666),(590,12987070839973862924305),(591,13429788193594314162220),(594,1589839392301080632),(599,4169450606597081890863),(600,1121528812594897041),(602,579423646275164598329103564814),(603,9298244509318241820880),(604,1080980472493310064),(606,15503868039),(607,1657386792527667271),(611,579423646274885375150797488175),(613,1117016412377776156),(618,76473745650166570851860680),(619,119860928594035),(620,616566985867709923647262564411),(621,1085497268139303115),(623,517286689366230118061172669833153459150879),(627,7343088965789655503642497999257626),(628,134705409843314),(629,134705409581170),(630,124808731189362),(631,134155586912370),(632,134155586650226),(633,134154512908402),(634,124258908258418),(636,623992510225402357356692242479),(637,1085496718316396658),(638,1121528813870030962),(639,4427745561524495081490),(640,139104933027954),(641,136905641074802),(642,806238351946498182),(643,139104664330354),(644,139104664068210),(645,76171477279255118063509618),(647,8523350638987691802726),(648,9335137989766931775669),(649,9150688572223633391731),(650,309519770017737200168606097422),(651,9298280537012527595635),(652,139102516559986),(656,127007485747314),(658,252561531298705554139634548742),(659,1121528262436192337),(661,1139547609620979900),(667,9150670557827942711496),(671,8634062612682207576178),(672,114363102445707),(673,8855491033430806093867),(675,1139544862318485692),(676,1121528814071357554),(679,15771574302),(680,14351864145614343323654),(681,139104396075212),(682,14499438098204019736582),(683,15101165688),(684,14315123789751604543522),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,1139547610090717298),(689,3514655),(690,3547451),(691,9335169526510470668403),(692,126458535723155),(693,16643940416),(694,3481873),(695,1139543212648267957),(696,3547409),(697,9335169526508390031475),(698,1053963273782313099),(700,1117025214511456463),(701,1116976274834137118),(702,1734183115005848895502),(703,2398346971400487780369),(704,116562125267079),(705,3416349),(706,1121528814205984944),(707,37782916774041236120223758),(709,1067469673812541582),(711,15435980830),(712,3547423),(713,1085494517749563561),(714,14647165183078376472610),(715,2213875024314985848846),(716,130306826453197),(717,215512333041766),(718,1139547609687761010),(719,66196141712057802028720186),(721,58828368764971),(722,126458870521952),(723,3219755),(724,1080943082922696719),(725,139104597410001),(726,2398346971951317467174),(728,3481903),(730,3547439),(731,34458075442046894512341010),(733,131951059410991),(734,193529079627806),(735,3383611),(736,121510733349021),(739,37782916774041237999403034),(740,8117414163180929843339),(741,80273610948675),(744,1058466319492538482),(745,3394610782210705539086),(747,3547457),(748,3187043),(749,16617053865335653605904364094353457167),(750,222109402808422),(751,14647165200672710262850),(752,14942313105852063088706),(753,15052993570294320398402),(754,309519467786282299260091490318),(755,139103388999794),(756,1058466322915647623),(757,224308426063974),(758,3219811),(759,74962256311735308865028210),(761,3318091),(763,94904624852840169098043423),(765,3481935),(766,139103053611165),(768,1121528813870358728),(771,623992510003987340193853915183),(772,3394610782212584628246),(774,1121528814205984976),(776,5111761502066625447662411179319343),(779,1121531013564825808),(781,1116976274834145337),(782,623991301299109810337193926703),(784,3285347),(785,3285357),(786,80273610948638),(788,193521630584905),(789,119860592492571),(790,1035943376841785478),(791,14094557319),(792,104576031409769848825667615),(793,1562807901146923050),(797,1035908187906162790),(799,65892212823396703455666190),(800,111527207249060129654824974),(801,4612231007314788229180),(802,508966138500882511),(803,1080944184179867760),(806,297140974714950986839901093940),(807,109412398870107956040917039),(808,702641815480746012),(809,1116972981198831736),(810,1053922586415644778),(811,37782289463144991978414102),(812,127008761307271),(813,76170960693846110863245326),(814,15503999111),(815,1040447525755445386),(816,127007485812883),(818,132505379938449),(819,123323420671525002857275458),(820,1139547610761887858),(822,1058469622188753101),(823,71335294367430789385797746),(824,136905372786864),(826,1441187618846343197),(827,76473708761179823500034248),(834,9298275991627162722397),(838,76473745587108476802629746),(843,1139547609016713330),(844,9335174027361251868786),(851,1035941174060408946),(855,76473450479738995181469876),(856,94905288935630121780789279),(859,9187564043223227007144),(860,1139543212648005808),(861,594278926303371890855812390954),(868,119857236664347),(872,72543149883980306501066778),(874,8892389103803202625674),(876,10588913037351588585514),(877,995408780903792754),(885,131951865233469),(889,36225641437888865119903586997034672159),(892,1085496716705767562),(893,2951834874649078087697),(895,80273610948666),(897,80273610948672),(898,136355147202666),(900,927821796849270862),(902,981864992377716826),(904,1008886590141939808),(905,6309002671831384277006),(906,309519770017737202917385166862),(908,1008919572671488015),(909,9298140911124588765262),(910,4612231007314788229179),(912,1080977167783157775),(913,1139531664151781490),(914,124259109585010),(916,2951834876848101343246),(918,1135006073687965820),(919,9298244509318241714379),(922,508963939007725616),(923,8043428983966091583535),(924,986403781008212107),(925,4612172457769041354800),(926,28991823952),(927,986402131270672523),(928,127558852591751),(929,563003284097728541),(930,9150670557827942850768),(931,9335137985368885264541),(932,990912325082046578),(939,113809520967815),(943,139103053766856),(951,1058459725644046351),(955,1080977166776803392),(961,986402131404865678),(965,1080917242319331386),(971,1139531116342493384),(972,1013424829016227954),(975,128656753188978),(980,1040451924539949206),(984,309512515798619631599745228817),(988,14161666190),(992,927827290380279867),(996,1013431426891784399),(997,132505379938511),(999,16980254908),(1000,1013429773462618128),(1001,13577312604387119996975),(1003,121510129402006),(1005,120406859235442),(1008,11585609240453465915439),(1012,1062978720179241074),(1015,1121528813870227632),(1018,1058469621383405766),(1019,136354475909272),(1021,13429788191944845393964),(1022,120410080493682),(1023,9298276030116244635762),(1024,136903292002418),(1025,76473450484245341574242449),(1026,136355549855856),(1027,9335169523761758765171),(1028,113813011112078),(1029,139103389261938),(1030,3383583),(1031,1058473471284658290),(1032,4612122900030191558685),(1033,1062978720179503218),(1034,1288079525166702614),(1035,1288165847500521494),(1036,1139547061006073971),(1037,15168348274),(1038,129208120156274),(1039,1058459725644046478),(1041,157784281120816),(1042,193521630584911),(1043,1008859099196284955),(1044,76171182131349938308202610),(1045,986399382491603098),(1046,3383599),(1047,1035947767907999771),(1048,1139547610090455154),(1049,4169401053256077271062),(1050,16644882462),(1051,37782510941179012280967216),(1052,14020088505352482938909),(1053,8855473062466563088465),(1054,1080943081916342302),(1055,9298276030114096889970),(1056,436893146400636950),(1057,3579078221850168516630),(1058,126458870571104),(1059,1058466873409683663),(1061,120960977551474),(1062,9335038906177552965786),(1063,51684936361685581805379601),(1064,34156139382775536758947882),(1065,116562259992721),(1066,123709756661963),(1067,134155586986098),(1068,1139547610761625714),(1069,1139547610493157490),(1070,1441214007528063023),(1071,2482463),(1072,120407999996018),(1073,128107802738802),(1074,16644882490),(1075,481921996989784078),(1076,614091105900292572028834799814),(1077,1288079525166702606),(1078,1080956830509564006),(1079,11142315338119512449038),(1080,282282671486287056044932063263),(1081,129207717454027),(1082,1085466478256726161),(1083,1771099123350428139534),(1084,109412398870107956041179215),(1085,2398346977998698528794),(1086,1139543212648366288),(1087,4169256925423617753102),(1088,1771099121151404851214),(1089,136904365744242),(1090,2398346971950243561486),(1091,1139539913844629618),(1092,86446461225628508497600559),(1093,157786428899408),(1094,3514721),(1095,16644882547),(1096,15167807602),(1097,126457662562382),(1098,15101304989),(1099,1116979028982431768),(1100,136353267212366),(1101,1139544860908757149),(1102,707150362641645626),(1103,3383643),(1104,1099007517198532722),(1105,2842939),(1106,3416379),(1107,124255217016946),(1108,299613830671079185656737644569),(1109,1134987379708313724),(1110,98967926169768),(1111,127007553347786),(1112,8634067138824910782578),(1113,9298244509318241820877),(1114,1058473471284396146),(1115,1098993768202395762),(1116,1053968771340189810),(1117,136903090856075),(1118,136905372786895),(1119,3416445),(1120,74957828291418468139728920),(1121,14315123807345938333762),(1122,16643940419),(1123,134155586125907),(1124,123615100291544634567647238),(1125,8744553896798023327803),(1126,698111273925337102),(1127,1058472920723611762),(1128,2398346971951317434382),(1129,3383631),(1130,4169401053257889341471),(1131,3416411),(1132,9298280537558256320614),(1134,120405852307523),(1135,103915862712458),(1136,1139543210634641553),(1137,936862535235272838),(1139,9187541519174017630275),(1140,1035913683047817277),(1142,1441220604597854256),(1143,2398328957551734079502),(1144,117269494144196338226946082),(1145,15436030019),(1146,15436881987),(1147,226506979418191),(1148,126454307012635),(1149,436899743470403598),(1150,12322861933837510909966),(1151,8855446075509857976462),(1152,3481969),(1153,2914918868503522131982),(1154,1135030266030686301),(1157,3383659),(1158,1040445877024596103),(1159,94905289007684416478355482),(1160,1441187618644942865),(1163,4611978784841981575194),(1164,9298244509318241452204),(1167,2089335797133173826439968242941962),(1169,11142315338119445266446),(1171,2398346971951317467150),(1173,1139544861982810317),(1174,9150620974240502358075),(1175,136347495784491),(1177,129207784136843),(1179,129207784038539),(1180,1139543212648317098),(1181,122407096840658888262115334),(1182,1139544862318485724),(1183,34156139369243293977493518),(1184,3481963),(1186,139104060407989),(1187,3416427),(1190,2535581007247792759327058047754287),(1191,1058466323049865370),(1193,131951059542065),(1195,14020088508102268911676),(1200,127007486197902),(1201,16980476117),(1205,132505044336841),(1209,103915929870492),(1211,104576031414278396255133725),(1213,58828167438379),(1214,8634116677870720508108),(1215,436899745752383536),(1216,1139539913039519898),(1217,1058470171206344843),(1220,14094508182),(1221,19261038684),(1222,436899193714614294),(1223,3579078213603831447581),(1224,120410617782426),(1225,98416760938634),(1227,1085495067773632685),(1228,2213875024314985824270),(1230,1292566082363932698),(1231,8634067138824709456076),(1232,1441220604597829661),(1234,1040445877025063113),(1235,13356005721448725102666),(1236,436893146400636942),(1237,436892596644823057),(1238,1139543212648317117),(1240,127007687565462),(1241,104576695564622343550132250),(1242,936862535235461264),(1243,114363102093451),(1245,436899747497394202),(1247,1139539913509298381),(1249,436893149622255686),(1251,1441187618846318617),(1252,3514715),(1253,132506655146153),(1254,193520556695625),(1255,122105197422654854925770786),(1257,11585483105583132950578),(1258,34458333921665900396109855),(1259,1062978718233100426),(1261,563013732344275035),(1262,309514329630138468605683425297),(1263,23624130657),(1271,1085493967993495686),(1272,1022604971449958754996294475818),(1273,120960977551507),(1275,8634058125577939419334),(1277,1585329197751697487),(1279,136904701657257),(1281,11585037196439035723823),(1283,155186539809360769894013406616960666820642),(1286,34458075464564892649193490),(1288,27649646684),(1289,436899747497394250),(1290,297137347494716228791800496162),(1292,9150593983438795636934),(1293,1058466873409683661),(1295,129758143275051),(1296,1441218405574606873),(1297,37783101295536166142435376),(1300,111232981865750740874043440),(1302,1058460275534078091),(1304,114363102011527),(1307,4612172457219889520669),(1308,104576695564619044209549341),(1315,1288079526509109279),(1317,76473450461721297466007696),(1318,2398346976348290105366),(1320,9298240006267967611082),(1323,120960977551387),(1326,6368958896100940945220405467365416),(1332,7383693401798483610300883088785451),(1333,21542740048),(1334,8265082710607321956496),(1337,116010826219686),(1340,98416425255046),(1343,127007687565335),(1345,3579082717203458818077),(1348,14020088509751939129436),(1349,132506655146185),(1350,136904701657289),(1351,563013731606036540),(1355,28790497372),(1356,127558852591785),(1358,117570471193471488694116358),(1359,1135043461982617789),(1360,193522435891229),(1364,3579082725447916797974),(1365,139104396075209),(1368,67707557569739948162424879),(1373,127008761307302),(1375,1139544862318362829),(1379,136905574121529),(1381,1085496718383489169),(1382,1139539913106604205),(1383,1441249195926757435),(1384,1441220604597854264),(1386,1630414672719790122),(1388,101166211055667),(1389,6973162020229423120398),(1390,139104932921525),(1391,11806479192865622056977),(1392,1121528813870399654),(1394,1121528814205796553),(1395,129207784546474),(1396,8634116679520659046607),(1397,113259361722383),(1398,13577312602188029493265),(1399,113260167282715),(1400,131951865233435),(1402,12322934001327489499150),(1403,113253993013263),(1405,10470252679),(1406,98967590600734),(1407,98967590600768),(1408,1135026959375114270),(1411,1117015867051802776),(1412,1008926173768163386),(1413,3948017612972643278879),(1414,1139543212648366256),(1415,12322906976431257542670),(1418,127008760971369),(1419,1058466873409249419),(1420,932325396946477086),(1421,9298086833846011830353),(1422,13577348635934797389872),(1423,1085466478122246174),(1424,1445705513467076639),(1429,1116991675178483832),(1431,13355924648408021327914),(1432,124806650757288),(1435,1012654900665982928595003260938),(1437,136904432885932),(1439,1053941280395296874),(1440,279805582076014257052965920785),(1441,309517350763947246979794550798),(1442,927840490828922958),(1443,126458467868762),(1446,15435980858),(1449,12322888955985366671374),(1450,128658296430698),(1451,67707889381477186628796509),(1454,136354475171936),(1456,136354072518746),(1457,27505239328232134907518990),(1458,1035926881885814886),(1460,16643940410),(1461,27505239328232134907518993),(1462,10551947470166701629457),(1465,1085494517682217105),(1468,12322780866295170981919),(1469,1441214007528095791),(1471,1288072927291629590),(1472,2398328957001978265617),(1474,122408351372412926619615298),(1476,123315045737123898500644930),(1477,5276061572045281288234),(1478,1121530463808970936),(1479,1139539912234213546),(1481,1085496717511073962),(1482,13577312602188029632529),(1487,227051231723534),(1488,11584825526706189361181),(1490,29319808793399880902377501),(1491,1121528814205984849),(1494,1360184397399375886),(1496,122406174417886809864421391),(1499,1139543212648169648),(1502,4612231007314721120316),(1504,8892312527214696603738),(1507,101167016362023),(1514,10551947481162623344671),(1515,37782510941167466200686609),(1519,1121528813870096557),(1520,1002758937318736161087940681743),(1521,1121528812259319953),(1526,2914878330610391531537),(1527,34156139337732942140547119),(1528,11142761224169368928294),(1531,8265136755452319170704),(1532,9298239962829606625341),(1533,8855419025868774957083),(1537,123314123386407213708361757),(1538,4612231007312976248861),(1539,37782879876059934434238478),(1540,176482018385934),(1543,129357461045743320324849679),(1544,12765561280206010277919),(1545,32342123274879160088256529),(1546,8080601732130087682126),(1547,136355146301483),(1549,32342123247851515010080782),(1551,1053967118582825098),(1552,8855491110951476633678),(1553,7583834161),(1554,1080962878159519856),(1555,539769061058762446553242501160),(1556,594245071879327059109264850984),(1557,1139531116342124698),(1558,9298212975316300472413),(1559,9335174030110903369933),(1562,91277847339953085844078623),(1564,1288061931101593614),(1565,94909975115782900746747951),(1566,1080992560945946667),(1567,113253590360079),(1568,34458075464564892649193495),(1569,981883686357368922),(1571,15435980864),(1572,16644882496),(1573,9298086840441269624910),(1574,9298239962829606887517),(1575,136354878570574),(1576,940910601039015841510602686524),(1577,32342160285471891861487630),(1578,1139543212648317100),(1583,1135026961186545691),(1585,15234949258),(1587,136349106462736),(1591,1117024664487215311),(1592,1135035757279698987),(1593,5301854223),(1595,136355548913776),(1596,131956831314032),(1597,138553901154419),(1598,10552519508133482323990),(1599,9150593983438795243670),(1600,9150593983438795636807),(1602,72846414748459278496555184),(1606,1288149350664626190),(1608,74961481197161656525832312),(1609,9298276029012974174258),(1610,127008761061545),(1611,8670987639219748421766),(1613,138553901154425),(1614,138555109982332),(1615,136354878668890),(1616,193522435891291),(1619,264943046905883795369207521306),(1622,94909827478717237681414170),(1623,1058466873409659027),(1624,563013731606028348),(1628,4464621025927287545903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c3eb83e901f1 0x23741ae85cb0196 0xa601481ab0052 0x59e130825f02cd) (w 0x44005800f0b95 0x1e3c36087230436 0x59c1e083c70792 0xa43bf833f0f02)) (q (w 0x2cc4405400b861a 0x1e3c36087230436 0x1dfc1e083c70792 0xa43bf81670052) (w 0x12042d187328023 0x97417c85f9128e 0xa43bf826304be 0x24e44568bb682cf))) (q (q (w 0x6ae20d89cb110e 0x172c169c1570209 0xdfc41f81df0cbe 0x19bc0ca860d0866) (w 0x272c2518ae70016 0x106c18084fb103a 0xe8c3a6400b8052 0x120431a89c90dc2)) (q (w 0xa43bf826304be 0x1ccc2d1800b0f0e 0x1df2005c00b0f0e 0x5540b384510512) (w 0xe2419f416788d2 0x440b38786832b 0x6543c0830d103a 0x1f2c4e1877c8023)))) (q (q (q (w 0xc3412f825d0022 0xe8a008c1950f02 0x59e37081830c66 0x1dfc131825f0e9a) (w 0x1e1c0cac7330052 0x2e00580110356 0x462808abf0899 0x1e3400883c11425)) (q (w 0x1dfc130825f0a3a 0x1e0400587850052 0xbe63098ca085d3 0xa43bf8131113e) (w 0x4c63c082e90f1e 0x23d2174c3910f19 0x1b82005c1310016 0x277447341318492))) (q (q (w 0x214c3c0867d068e 0xc1c2c5830d01fa 0x2c014877f0eca 0x4c21a3c77d0e9a) (w 0x98412f813180c6 0xfc63a680290efe 0xfc41a382bf0899 0x1e1a1a3c38b0efa)) (q (w 0x98c12f834702ce 0x1ccc014877f0e9a 0xb344b088f282cf 0x1e343be81950f0e) (w 0x98412f813102ce 0x4c63a680290efe 0xa241b88c6304d1 0x4c41f8851d0f0a))))) (q (q (q (q (w 0x2c3be81670f1a 0x17ec5bc87328017 0xa43bf83a30c16 0x97c12e800b0e9a) (w 0x147c3c2400b8dc2 0x4c611a8ba08053 0xdc2014c0290015 0x9240b3c0b900c6)) (q (w 0x1b84130825f028a 0xad42e541958052 0x258420188af017e 0x2c28d878d005a) (w 0x6543bf82c90052 0x2aa418688ae817f 0x253c42380dd0782 0x1b8405f80b90706))) (q (q (w 0x1dfc16480290f02 0xeea05fc74d032a 0xb3c0cac2c3085e 0x98e1ca882b0b82) (w 0x37406f877f0d82 0x146c48182490f1a 0x1d3405f877d00ea 0x2c130825f04ba)) (q (w 0x108c45740bf8dc2 0x1dfc0a2874c856b 0x32414485cb0e72 0x98412f80b90706) (w 0x106401486590dc2 0x219a0a2c00b017e 0x2312130c7650386 0x18c130878903fe)))) (q (q (q (w 0x1064014878706e2 0x51605f81450016 0x12340a58bad0b09 0x251c3c483a115c2) (w 0x17e4130878d0b6a 0x2de403a851b0bfe 0x1e1c20c81450efa 0x2c12f825d017e)) (q (w 0xa639980290dc2 0xa4005851b05d1 0xa241c484308017 0x2fe43988ae8053) (w 0x106c0a2cae70601 0x11dc135882883ff 0x220c2f3872502de 0x15440981a303ba))) (q (q (w 0x203c0b8841b03fe 0x106c1344171820a 0x81429684f084bb 0xdfc41f425f8836) (w 0x97414982050356 0x203c082841b04be 0x41620d814502e2 0x4120a2c4a70601)) (q (w 0xafc13b41718702 0x237c27a41ab850a 0x6ac33781710a96 0x5141f6881300aa) (w 0x5160ff81050836 0x4141c083910865 0x41620d881b028a 0x22d40ee81550345)))))) (q (q (q (q (q (w 0x3ac08641458836 0x2ec59b406f80de 0x10400841718016 0x6ae33284d08023) (w 0x145a0ffc4a70899 0x55445a846d043e 0x12ac226415588da 0x5560ff815515fe)) (q (w 0x285436f84bf05f9 0x240426181bb037e 0x103c309861911a6 0x22bc3b387770c8a) (w 0x128c17382ed0eea 0x78c1c8844d0ed6 0x148c246870102aa 0x14920aac731086a))) (q (q (w 0x23c0108297008a 0x2354419803d1352 0x86005831700ea 0x9da01ec8230219) (w 0xa841a9882b0586 0x9da022c4bd02ae 0x27cc07c408f86a6 0xa0c35341bb877a)) (q (w 0x1ff20f1c361070e 0xcdc51841ff8592 0x9764ce810a840b 0x324201425f81da) (w 0xd74336842c84c3 0xa4e14782d2850b 0xb1c169c8910251 0xc0457384a71026)))) (q (q (q (w 0x10ca163c2930836 0x106c1b082e99036 0x2bac15c837c868f 0x22424385bb0da2) (w 0x3c0a28c9502f2 0x106c49b8105107e 0x32320a2c453003a 0x120c03a81b510be)) (q (w 0x2a7c0fe85c90402 0xa8c278814b09ee 0x114c0a2813f03ba 0x11c36d801d0946) (w 0x63440982ed1306 0xd1c094805100aa 0x2b9c0bd82710526 0x11e082841b0602))) (q (q (w 0x106c4ff8883001d 0x106c1808ae7031a 0xa4c16982c7008e 0x3e20d830115ce) (w 0x21843ed850505dd 0xa4c1808ae7001e 0x2f84085400f8836 0x1fca023c00b021e)) (q (w 0xe6435640558556 0x13e027856e8253 0x51628585091141 0x1aba0bcc50309e5) (w 0x2244095404f809e 0x25820c6c51f05de 0x2fe42c342a385aa 0x126a155c7f30de2))))) (q (q (q (q (w 0xaac08181ef05c2 0x22fc2c18bf90e3e 0x1fcc4d081650b12 0x20342e684730d9e) (w 0xaac0cd86f1021a 0x43440685cd08e6 0x31dc03f41038de2 0x1374279419b900a)) (q (w 0x204411f8a8f09ee 0x6ec3cb83c10fe6 0x66c4c4844d0586 0x28c050809d001a) (w 0x3d436787bf0eba 0x5940bf419b8de2 0x19d412b89c70456 0x5fe00585d70aca))) (q (q (w 0x243ef841d0319 0xabc00d418d801a 0x102c62687970037 0x1dd4375817f0c3e) (w 0x1f3438f808b017a 0x1b3c3ae80a301ba 0x7c20bfc6f101ea 0xf0462683d50bb6)) (q (w 0xc4c18786130816 0x5fc0858841101a 0x9e40c686610f3a 0x22c3f383871312) (w 0x27406e87cd0e3e 0x1bc407a86cf0146 0x1c8400e417f8016 0x1d743678c390cc2)))) (q (q (q (w 0x66c0bf418d8de2 0x30f4240417f880e 0x212c20b801d055e 0x19b43f3851b1122) (w 0xf741c8842d0fe2 0x28c4c4817f0f7e 0x3d40c68589128e 0x18c18587208147)) (q (w 0x120461c8449055e 0x83c4a08563041a 0x8ac04085c30b8a 0x229c3f38c3d082e) (w 0x28404e80dd00fe 0x1bac367875d0de2 0x1fe00e80f50eea 0x27463b80a30251))) (q (q (w 0xe440cd407f80fe 0x147c120841d100a 0xb243cb409d8fbe 0x1fc04e40a183c6) (w 0xd7c1bc87a880ff 0x2c204ec07f001a 0x297203fc07f18f2 0x159412b825502ca)) (q (w 0x6dc49340a38bae 0x1fe04e807e8253 0x7204ecaf10205 0x63611b817f8afe) (w 0x744a980670079 0x1fc107837d0337 0x45434587750de2 0x1fc410c819a8377))))))) (q (q (q (q (q (q (w 0x1bc41be868b0d5a 0x8dc02a419b80fe 0xdf40cd817f045e 0x44c378807f0eba) (w 0x6ec08a868b0eea 0x1dd411b875c80ab 0x254c2d4803c8337 0xc20ddc6f1003a)) (q (w 0x15b40c085510a4e 0x1e7436885590fe2 0x85410c858d0466 0x2db42bf802903d6) (w 0x744a9807b0376 0x1f3438f808b0012 0xdf43ae87750f5e 0x1a2c356807f0de2))) (q (q (w 0x15463c800b001a 0x31da018c113022a 0x29a459740558722 0x1bc0b841bb8562) (w 0x6ec31b85910216 0x181431086230292 0xf341e783510c06 0x22c51c89770762)) (q (w 0x1bc45fd86cf0e3e 0xac421a80310d5a 0x1ebc02a81050fce 0x1ebc035879d00fe) (w 0xc403f86f10d9e 0x32435340318f3a 0x1541c9803100d7 0x14841c888048063)))) (q (q (q (w 0x1f9a018c0550062 0x1484007879d10e2 0x10d4378807f0f5e 0x2402d875d003a) (w 0x2606080310f7e 0x2202ac19b0fe5 0x13fc11440098732 0x26ec30f836b0aca)) (q (w 0x1541e38ca11962 0x148c3ae86970fe6 0x77c03f87af0116 0x22e1b080310f7e) (w 0x14643f980551779 0x32404587f118fe 0x77c03f87af06c2 0x2401887bf0eea))) (q (q (w 0xc6005855a8013 0x177a02ac00b0ab9 0x2c2f0408b8016 0x66e00588c28183) (w 0x15420f1c00b0bc5 0x2c2aa423f8016 0xae6005864c8557 0x2322169c00b1275)) (q (w 0x2c48f42d58016 0xbb60058a0685c3 0x4ba185c00b1709 0x2c5c4412f8016) (w 0xd46005894c868f 0x2a721b5c00b1761 0x2c16f437f8016 0xe0e0058c0285bf))))) (q (q (q (q (w 0x362066c00b0199 0x2c33340d98016 0x5600580148743 0x4621d1c00b0915) (w 0x4c1b3400b8016 0xd9e25d83728233 0x5821b9c4d71361 0x1dcc36f876b00ce)) (q (w 0xb2c3c140678cf6 0xec6192867882c3 0x1d743b180d10eb5 0x15fc3b940d18e96) (w 0x1ce21e6c6ef0d12 0x21e144808706de 0x1b7c33981c102b9 0x25ac39f415d803a))) (q (q (w 0x23e40bf436f8596 0x1f9411b836f0dda 0x147c3ac87710d0e 0x21e04383b3092e) (w 0x1dac341857f0dcd 0x21ec4b0814086df 0xb2c36f86dd0767 0xf3e02580dd092e)) (q (w 0xb2c2bf83b30cf1 0xf3c02580dd092e 0x70c48b43b38b76 0x31e40a087590fca) (w 0x374165851f12c2 0x7404384970096 0x147c4b08770879f 0x12c24b82cb079e)))) (q (q (q (w 0xec1c886f4879f 0xee33986dd0a36 0x146c3b083df0da5 0xf7e24b83910ad6) (w 0x249c0a082b50779 0xf7c0a384970596 0x1dc00e85bb0076 0xf3c043849700c6)) (q (w 0xee1e781610402 0xa0c043c2a70605 0xee01d82cb0e7e 0x9d43af884d010d) (w 0x21e01d82cb077a 0x1d7c14182a70611 0xecc03387748283 0x214c07e829f045e))) (q (q (w 0x20242c5830d0f96 0x5041db8353136e 0xe44b0841f00ca 0x7401d84970596) (w 0x325a01dc0870096 0xec096803b195e 0xd741dd404b93e6 0x107427684bc80cf)) (q (w 0x2c6c1d1873c810f 0x50639587d90d22 0x20040a3c3490491 0x122439687b5055e) (w 0x58625181731726 0xa7e1a4835d0cb5 0xad61688c5f1205 0x2364147c28f0e81)))))) (q (q (q (q (q (w 0x63c0b042cb8fca 0x50414f833d0962 0x743e286f700ea 0x1d8c1c8844d0716) (w 0x1c3bd80cb070e 0xeda0b0c02d0f46 0xa7c15a859909b6 0x1e8c45986f700ea)) (q (w 0x63e13c802d089a 0x1d414f852d09dd 0x63c01687a30dee 0x12ec1658435083a) (w 0x5cc396418f82c2 0x1f140a0833d0962 0x5841c083911002 0x11343bd801d0dee))) (q (q (w 0x720a0c02d0716 0x1be20a0c141031e 0x58619484a30756 0x63e32084390989) (w 0xa7e0b281931419 0x740e180750199 0xb4606587568597 0x8a2181c4f7118d)) (q (w 0x1dca021c2270086 0x9640d7833d92f6 0x14cc2eb85b5041e 0x103c22a843b0c3e) (w 0x8fc2ac43ab8e6a 0x17a4164804a8767 0xf7e59881a2879f 0x21aa1f6c317077d)))) (q (q (q (w 0xf9a1f8c3c71116 0x17f428843e78fee 0xc84005442f8496 0x70c152879c8863) (w 0x73c16d4433836e 0x96406780828873 0x33e4e7801c8107 0x70c066861f1049)) (q (w 0xe8c30f444380ea 0x87410f8c428893 0x57e0af8768843b 0x20aa239c0370d45) (w 0xd8445b42c5858a 0xce618d833888ef 0xee2240c41d0ffd 0xc1a1dcc35f01ea))) (q (q (w 0x262413b448390a6 0x125e1aa81788917 0x12d224dc4a70cd1 0x1ee41c344ab8e32) (w 0x5b40ba8450896b 0x5d616989ce82db 0x12fe2c88b7f0039 0xfec067836d0181)) (q (w 0x271c12c80d50816 0x3562e685770c26 0xe8212cc4a51941 0xfee4e3836d8abe) (w 0x1b1a252c5cd0c26 0x106c02744c387d6 0x136e117837489af 0x1f12276c8270f49))))) (q (q (q (q (w 0x191a277c4ed122e 0x44433c44ff80fe 0x142e08986cc8a0b 0x47e090811f0369) (w 0x4863b48bd50ecd 0x14460da85430365 0x1b4c1e4898b148d 0x146c3d987c30ec2)) (q (w 0x1ef41e4898a8a2f 0x229413d80010d9a 0x16342d88589128e 0x5140d14001991a) (w 0xebc1a489cb055e 0x106c26b8905048e 0x7436484350002 0x6646858911ae))) (q (q (w 0xf6406080cf04ad 0xf5411a813103ca 0x1b14191898b139a 0x1e9c3d287510ed2) (w 0x1734309811f0002 0x163440688a50b62 0x7403a8c8d0b12 0x240a067c51705ee)) (q (w 0x1c543fc414584f2 0x144c09f81d0848f 0x15cc35c85471006 0xffc595413f8942) (w 0x8bc125824d04ae 0x139c2fb4323827e 0x1d8407687eb182e 0xc8c12343af803a)))) (q (q (q (w 0x235c4a385cd075e 0x2f542c4880d114a 0x1f0c3b0801d00ea 0x33c28d856b0f66) (w 0x86c4a28b30848f 0x3344a382b287ff 0x9e45bc85ff0bf2 0x272c23484171532)) (q (w 0xac4391821b05e2 0x1d5437e875b0082 0x1d4067815f01da 0x91c17b84d7003a) (w 0xbc413c85928567 0x1c8c10d8903061a 0x1d6c02082b1161e 0x16342fd82f709ae))) (q (q (w 0x73c34444e7821a 0xbf4186831905b6 0x2cfc2348a9904f2 0x1ef402087230436) (w 0x16342fd84e710e2 0x10d426b82b3021a 0x1d412380cf05ee 0x4ec28241cf803a)) (q (w 0x1bcc063800f0eb6 0x57c0768c5f0ec2 0x1bca09dc2f709da 0x1d843b1800f018e) (w 0x1fe2159c7530e96 0x35216dc7790bca 0x17943ec86b30432 0x1dea06ac613139a)))))))) (q (q (q (q (q (q (q (w 0x2e406380d51942 0x35630982db001e 0xda4063821908e5 0x1dac3e187c5001e) (w 0x1d417b82b301aa 0x1d4c4d9875a81ab 0x1fac616871c8567 0xacc43887bd0ee6)) (q (w 0x16c408f80d50c0e 0x16242c6880d11ae 0x1d40e7813b021a 0x33c17b8435003a) (w 0x8bc09440d5848e 0x1a82094c54b099e 0xe342eb822f1442 0x11f413b863707ee))) (q (q (w 0xa1c094848d095a 0x272c03a8a99082e 0x310c00e818308d2 0x135c391821b0f5a) (w 0x1a82094c2f70082 0x2e40638c7d04a6 0x7c1bf822a8277 0x20b42df8c7d1246)) (q (w 0x309c23085cd101a 0x28c30f89cd0336 0x60c49381bd0372 0x1d409d800f0f5a) (w 0x190c1e983d7003a 0xbdc09487b5046e 0x1ecc3a887a70e16 0x91c06a87a50ed2)))) (q (q (q (w 0x6b440c401f819e 0x235c4a383af0942 0x745ea8589114a 0x2da400f82f70a36) (w 0x45405686d2819f 0x319c45288d7117e 0x745ea857f0b12 0x146c2b587f9046e)) (q (w 0x7c5b480cf01da 0x23844a28972815b 0x10b452584ad022a 0x33e1c482e5082a) (w 0x2c3c06c82950501 0x17fc2e680bd16f2 0xe8c48881c11702 0x45434d861b0cf2))) (q (q (w 0x1d460386bd0226 0x1040678763003a 0x1bf43a5875b0562 0x41417b84350eaa) (w 0xda06ac01f015a 0xda41e68219022e 0x1040678607046e 0x1d443887730fd6)) (q (w 0x10d406a80ed003a 0x7c056810505ee 0x18fc5f687d0815b 0x8dc00e80750306) (w 0xbdc02080cf0f6a 0x4143d687690ea2 0x2b400f87b30a36 0x30e40b38814803f))))) (q (q (q (q (w 0x319a056c3c91316 0x9342bf8b2b16e6 0x1b4c09f822f0496 0x3b400e87c3015a) (w 0x2b65b4851b0ef2 0x2264056816b0aa5 0x7c44c40ad803e 0x321404282a881ab)) (q (w 0x304c63383370512 0x7420c851b0fd6 0x4a64e58b690ad6 0x2b6056841901aa) (w 0xa2464280851369 0x4ee19980291576 0x328409fc88d181d 0x8dc00e816b8a2a))) (q (q (w 0x1f0c3b087f901da 0x2b40cdc51b0ad6 0x2b419980be815b 0x106409440ad81aa) (w 0x2cc2056c0d5015a 0x303a05fc21b0e46 0x1b0c3e083c9152e 0x1d3c3b380ad0002)) (q (w 0x7c3c9801d0c56 0x103c117813e8003 0x1e4c18687cf078a 0x35421c8b4481ab) (w 0x18ac000821b0e46 0x304c33f8041019e 0x135c3cd801d0ece 0x600f80ad0e9e)))) (q (q (q (w 0xbc2094c4691531 0x29fa09fc21b0e46 0x1af44dd898d0692 0x4a409f86c91612) (w 0x117414480cf0ea6 0x194209fc001015a 0x6dc3888b571506 0xc246428a4b00f2)) (q (w 0x6b6144897d0a82 0x1f3c0fa81a912c5 0x2aea0d4c3290f96 0x1e405f81cf824e) (w 0x150418481ad1496 0x13ec06781a912fa 0x4a41da852108ba 0x1e438140bf8512))) (q (q (w 0x25f42a083091496 0x117427d80bf0352 0xa2429083b50252 0x6a618f89f6819f) (w 0x4fc00080ad019d 0x1e8c38d86428003 0x1b0c4548036827f 0x41408a81170f36)) (q (w 0x15fc33f813f0f26 0x1e8c11b87a1003a 0x7c3a7862b0ece 0x1bfa09fc001015a) (w 0x6b619b820507e6 0x8340b6822103a1 0x238c4da8c63010e 0x4ec1c98c850a82)))))) (q (q (q (q (q (w 0x187c65087530666 0x740d686790746 0x1bf43aa82890a42 0x4fc27d87630e96) (w 0x28620d6c0ad0002 0x9c41578063028e 0x25f4457830904d6 0x2ac40b141478512)) (q (w 0xd544d880b91082 0x51c18683370f96 0x21c10641f581da 0x74403d8c630442) (w 0x150460f816d010a 0xa409d8393190a 0x148414484fb0666 0x19ec5eb876a810b))) (q (q (w 0x51c0fa83370ef6 0x4fc27d801d010a 0x60d680ad0002 0x1e443a880cf16c2) (w 0x1cda043c01f0002 0x18c3868927040a 0x2b600e83090a82 0xcdc20784490d01)) (q (w 0x2143d280ad061a 0x1e9c38582890a42 0x740c1801d0ed2 0x8dc5b084fb0f5a) (w 0x7c3c880870f6a 0x600087690ea2 0x31dc00fc80d11ed 0x2d7444c801d17aa)))) (q (q (q (w 0x21e0008b6916c2 0x24045ca829701e5 0x163401e82330462 0x72c18d86fb084a) (w 0x3b41d3868f10d6 0x2c841ba40ad8e4e 0x4543698235019f 0x146c21a87f1015a)) (q (w 0x21c0008b691132 0x18c4d4408796c2 0x1a3c47f8325015b 0xf0c16f40f38f86) (w 0x187c325840b0536 0x70c4d480cd0642 0x25841668c628277 0x8c41ba413f86e2))) (q (q (w 0x20340be85cd0276 0x18c4358b63007a 0x11e400e81c3027e 0x3b40cd84190a6a) (w 0x1c9c3d987c318de 0x10d428d8c770faa 0x4ee5b480870002 0x106209fc13f18dd)) (q (w 0xa2463785570fea 0x132c347416d8a36 0x5b409d419b846a 0x1b22043c0870002) (w 0x2e45e3413b822a 0x21e043856a835b 0xb1c0e5c9d50fcd 0x1ab410c82590fe6))))) (q (q (q (q (w 0x1ebc3ae8087086a 0x74600087f10f7e 0x744063800f0395 0x1ebc3ae879d086a) (w 0x27520e5c0870002 0x4143f381d1886a 0x1e743ae87af0396 0x720e5c0870002)) (q (w 0x91e18b81f59972 0x92e3a787610ea6 0x1faa129c3171085 0x94c05c81d1001e) (w 0x11ca129c7a10f86 0x1ef410c800f018e 0x91c00e887110ba 0x10d440a880d0b9a))) (q (q (w 0x1ef2140c24b04a6 0x2e4007824713aa 0x92c12984350502 0x4d41e180c0848f) (w 0xc8410b840b0503 0x7465c885d063a 0x184c1ba82330462 0xa5638387950b9a)) (q (w 0x2440ec80310b71 0x70c03685f7025e 0x2e4007879b003a 0x16fc43588150032) (w 0x1c1c3c98295101a 0x4be1258253048e 0x1ecc3d2849503e9 0x72c0438001025e)))) (q (q (q (w 0x23bc1c9861a825f 0x72c00e8c3f0386 0x4ec06941d9825e 0xc6c13c8679070e) (w 0x17fc30782fb16f2 0x7461f81c3019a 0x1d6c15881d90172 0x4140e587550dfa)) (q (w 0x1aaa069c087025e 0x1fac10c82350a16 0x74438885d16f6 0x72c21a880d0b9a) (w 0x34c043812f020a 0x72069c0d3148e 0x45433f813b9826 0x3bc11541d98f82))) (q (q (w 0x7641ba85cd0b7e 0x34c3a7862b0f36 0x21c09781050396 0x14a457687d081a7) (w 0x21dc0fd864b0d92 0x70c03a8183019a 0x1d443d987ad003a 0x34c38587a70f22)) (q (w 0x21c09781050396 0x18c05c84b481a7 0x7418681231082 0x9a420d87e7028e) (w 0x1d741be87bf0512 0x1e437f412f886a 0xc9418485410cf2 0x148400e8cb9061a))))))) (q (q (q (q (q (q (w 0x72e3b087530512 0xa6c0bd848d0fd1 0x21741198231034e 0x24042d885cd06ea) (w 0x70c21a858d101a 0x420d8c6e83b3 0x21720fac0d3010e 0x7460b81c3034e)) (q (w 0x17341ba82330462 0x10d42c6880d0b62 0x21aa123c7270faa 0x72c123881702ce) (w 0x404380d3025e 0x424363416783ea 0x8bc11a80ff0092 0x18c43d89610546))) (q (q (w 0x214c091818306f6 0x32e421181630f7a 0x51c00e830d0386 0x7d40b382890a42) (w 0x10d409781cb01da 0x12606980870002 0x3fe03181230039 0x10d43ae87e70052)) (q (w 0x2e41b2412f820a 0x21fc0e188ef0296 0xe4c031801d0c36 0x4ec34741478052) (w 0x4ee11a86d3022a 0xdd42e685bf1959 0x3b43f5813b02c7 0x70c10c803c8277)))) (q (q (q (w 0xe4c031801d006e 0x51c076813b0052 0x40248105025e 0x1c3201bc0d3010e) (w 0x1504184868100f2 0x7465c830d064a 0x22bc31b8ad48093 0xe2403180fd019a)) (q (w 0x60c02487a50052 0x106c3d6801d0386 0xa242908269082e 0x1e9c3a887b30f5e) (w 0x21c00080370e16 0x20943b5403781a6 0x1dcc40681050c26 0x10d4398887117aa))) (q (q (w 0x21c3b3874b0ed2 0x12600080370eea 0xc243b580b9030d 0x48c031802906e2) (w 0xa24637841b0ee6 0x1da40438731086a 0x401b874b02be 0x8d40bf40018092)) (q (w 0xe8c00e403781be 0x1261e0840d0c3e 0x194c02280dd1355 0xdc3698049162e) (w 0xe9c18c83bf06be 0x1f5439387610f86 0x428d889918ce 0x126108836c806f))))) (q (q (q (q (w 0x6e43fc8ad1112e 0x184c1128323037a 0x163440685b10b9a 0x21e00e87270faa) (w 0xfac2508275100d 0x5444e788d081a7 0xe8207ec2150422 0x3f456885d5111a)) (q (w 0x5c415580310b42 0x225c07ec237017a 0x21c08780d30ff2 0x37c07480e50da6) (w 0x1f5444c843501ba 0x21e28d801d0e4e 0x30415d827d1205 0xf640c085f30062))) (q (q (w 0x95c4e781d707aa 0x8e4098898b0456 0x17342c488a5046a 0x2302018c10d101a) (w 0x6e40ea80c18092 0x23b45688229037a 0x1b4c19187f9046e 0x22942e686130062)) (q (w 0x21c0868589101a 0x1f5444c8479074a 0x1d428d801d0e4e 0x22643b087c3003a) (w 0xc601b80010a36 0xde58b81951055 0x114043c35f0ca5 0x432069cb170776)))) (q (q (q (w 0x203406980dd18e6 0x8d436983eb11ee 0x223441240d38fe2 0x34c1ba81058baa) (w 0xc4000851b0fe2 0x1142069c89916d2 0x11542ff814b0266 0x8dc51180cd11a2)) (q (w 0x1fc43fc83170386 0x146c03a87d50e4e 0x34c5b48031003a 0xc02018cb5d1132) (w 0x34e000841b0796 0x34c20d835d05d1 0xc601880d38002 0x29e445a893310c5))) (q (q (w 0x3c14982ef0412 0x3c44eb412f8836 0xec16484a1065e 0xc419d800081e3) (w 0x18c18688cc8267 0x4fc457839702ee 0x1f0c16483e70512 0x4ce09980310002)) (q (w 0x4ca056c30d0159 0x401888cf0a36 0x1b52018c0d30ad6 0xcfc2378b930842) (w 0xe2421683bd02de 0x155a019c0130066 0x1d45cf41338586 0x8dc1ba801d0b9a)))))) (q (q (q (q (q (w 0x4641de87f901ba 0x4cc01987f10026 0x401887a10ec2 0x2692019c0d30a36) (w 0x17ba08cc3dd0f92 0xcb4146833302da 0xb2408c83cf0096 0x15ac00080310066)) (q (w 0x305c24c403181a6 0x1b4c64980df09ba 0x30e2019c51b0ff2 0x1f0c369898b18e6) (w 0xf045b4851b1132 0x1e8461a87ea81a7 0xc420c8a8a8233 0x4ee1a8801c8267))) (q (q (w 0x1f543e187eb0ff2 0x4cc5b4851b18ee 0x406983eb0b82 0xd4c00040d38062) (w 0x4cc54582768267 0x10640008567133e 0x1a143e141338062 0x4cc100851b0066)) (q (w 0xce069803116d2 0x3dc1dd82c5011d 0x12f464883ba8267 0x146c32e8133010e) (w 0xc406980330832 0xc420c8a8b0002 0x159c047899e8067 0x37c11a8162810f)))) (q (q (q (w 0x20b40d8408f8ec2 0x305c03a81c311ee 0x743d087c30fe2 0xcc018851b01a7) (w 0x98432940338ad6 0x401d84190cb2 0x984093413f8062 0x51e32c803b1576)) (q (w 0xcc09fc51b027d 0x22c464081f08067 0x82c00e875f00ea 0xc2c205415186ba) (w 0x6e4051861f0bba 0x1d41df89270626 0x1fe411b801d182e 0x1f5421a835d02a2))) (q (q (w 0xcc3d087c30ec2 0xc406980310002 0x51c63189b081a7 0x40b1c03b06ba) (w 0x3012069c03301a6 0x40a887630402 0x1d4c3a780d30066 0x187a0b3c6bd0062)) (q (w 0x2e41e0840b097e 0x12f444e87db00ce 0x59c3a783a506ba 0x59e3a980010066) (w 0xd741df8c3f0039 0x59c3ae83170e9e 0x4019874f0ea6 0x5b617384d082cf))))) (q (q (q (q (w 0x102c1e0884b133e 0x203418681b70c26 0x1d45bf83bf110a 0xc40a88201003a) (w 0x5be000803306ba 0x2bbc3e080ef04b9 0x59c018816f0f36 0x184c4ef884a81df)) (q (w 0x434481880d055e 0x1f6c06e801d00ea 0x3bc05c838704f2 0x5be019800106ba) (w 0x52416b849f08f9 0x176420086391542 0x1a7c2ca8941111a 0x170c2e281b911e2))) (q (q (w 0x21ec10b82190426 0x740c180810456 0x1c1c3cd86c30f82 0x1f6c06e816f0f2a) (w 0xc421a80ef0172 0x425d816701a6 0x4b43ff40818066 0x3be45887490aea)) (q (w 0x262405c898b16fd 0x54407783c10b82 0x1e8a0b7c35d097a 0x19c61583c10e3a) (w 0x20400e816f182a 0x12f40b380d30062 0x206019800106ba 0x37c00e87191685)))) (q (q (q (w 0x52c2be40d38d8e 0xa1c4c484510172 0x170438c818308ce 0x1f1406980ef003a) (w 0x2043de879302a2 0x4018835d097a 0x262a040c1670066 0x1b3c0468c390782)) (q (w 0x1d41df831700fe 0x5de0e1887a81a7 0x2bbc3e0879d0306 0xbba0bfc0d30f36) (w 0x1d242ba812b025a 0x5fc0c0c35d07d6 0x400e835d097a 0x8dc3d141878062))) (q (q (w 0x164445f8b7f18a2 0x2e4205861f0c2a 0x3bc1e085c11312 0x741ae84bd02fe) (w 0xcc0008031030e 0x1f6a0c3c08102ce 0x102443b80b901ba 0x7438c81830386)) (q (w 0x2040c387bd0f7e 0xcc018800102ce 0x206000803302c6 0x5bc10085970d7d) (w 0x1dac000803302a2 0xc43b9874b0306 0x2043988af70ece 0x1ddc1ae83be82a3))))))))) (q (q (q (q (q (q (q (q (w 0x1dac000803302a2 0x2043988af70ece 0xce000803302c6 0x45436984591875) (w 0x305c03a8bed18ce 0x21c3fc8237003a 0x226420c8a8b07ba 0x201a040c51b0ec2)) (q (w 0xa6c3fc8275091a 0x8cc11b823101ba 0x33449388770c96 0x1d40e181fb112a) (w 0x23c00e8c170da6 0x1c9c3b080810fe2 0x10d428d88990faa 0x15ac01880330002))) (q (q (w 0x14fc110820c8103 0x2344c9824f0192 0x6044a2854b0726 0x267c25e85750b32) (w 0x21e1f0835d00ce 0x404080330062 0x14fc0fc820c811f 0x23463181df08ee)) (q (w 0x19c2ba80ef0ffe 0xd7425e80131162 0xcc018808f02a3 0x542018c0010102) (w 0x4643b04033810e 0x21e09f80308103 0x404381630061 0xc642a884a8003)))) (q (q (q (w 0xd9c03c82d100a5 0x22fc26f86b080f3 0x17342e785bf113e 0x67416e4087846e) (w 0x85c1288b1d098a 0x1a5435484570426 0x23e10c86ad0d4a 0x57a08cc001111d)) (q (w 0x219209fc0dd077a 0x3b464f41518002 0x5be000815102cf 0x1fe436983eb00cd) (w 0x23e20c3c0df01ba 0x14741ae87e51856 0x30ac363419581ba 0xf8426141b187a2))) (q (q (w 0x5440ca81868397 0x5be08c800102de 0x1f6c0c3c0cb00a5 0x152c27489ac832b) (w 0x1a3a0eac4a1127a 0x8bc29b857f0cca 0x24f42a58aab0a0e 0x2cba0fac01d0942)) (q (w 0x1c1460b8081087e 0x16344a385b103ea 0x1e840208bd50b12 0x20600e87b30fc6) (w 0x19da0fac1610aa5 0x202c3e581e70506 0x2040f3c1f5083a 0x70c03a818e8103))))) (q (q (q (q (w 0x743d087f103f3 0x1e843f887e3062e 0x4544968b7a83f7 0x2d04406868f0b9a) (w 0x1fc43f181c317aa 0x7ec3e1801d0f42 0x1fc42c080f28413 0x16c31783550516)) (q (w 0x2e3c216405b880e 0x3ce00e8b6b02f6 0x29c2798509016d 0x77c1b080c90a32) (w 0x28c451680fb0ca6 0x1a3c08b8335022a 0x1f0c00e81c301e6 0x1fc43d9820900b6))) (q (q (w 0x66c43d40a78102 0x29c3f58c171826 0x16c3e1801d0386 0x2043f887b30412) (w 0x5bc08c80010ff2 0x1c1fa405b82a2 0x2a41718a19088e 0x2aac283853704ee)) (q (w 0x13c0ea893d0a96 0x1eaa003c0410942 0x1474627870510e2 0x1e00e80070103) (w 0x1eec35481170d0d 0x40f38006814f 0x44c3dd40078232 0x28a4496808f062e)))) (q (q (q (w 0x14740e18b7b10ba 0x1734627801d100a 0x11e42c6880d1202 0x4346398c4e811f) (w 0x20400e408f811e 0x16c0038001011e 0x20608c816f02a2 0x7465c80791075)) (q (w 0xd5a03cc51d100a 0x293431d881f0172 0x24b45188a2d00c6 0x86408a8335007a) (w 0x1eec07980a70d0e 0x201400e81c30a3a 0x21ec08a892c814f 0x1c1460981830d0e))) (q (q (w 0x1eec00e81c3014e 0x147440287ab00f2 0x54402d80070002 0x16c64d808102de) (w 0x2aac29b40078002 0xc340f6405b8942 0xbba02dcaab00b6 0x16c20e870502d2)) (q (w 0x1d40868589114a 0x16e00e8c4f06ba 0xd74317812b05dd 0x107403cc2410076) (w 0x16e02d80f10103 0xa1404781fb0f85 0x70c03a8876811f 0xe1a053c01d182e)))))) (q (q (q (q (q (w 0x212c06582af028a 0x4c436583eb0302 0xd740868589114a 0x31cc20e82ef03a6) (w 0x313c04780a70a3a 0x28202dc05b100a 0x1e420e812d18c6 0xd7402d803b0c5e)) (q (w 0x4640008151193a 0x212a003c00702de 0xe1c2e082790332 0x6540c38afb1312) (w 0x1d1202dc35d00a6 0x10542ab808f8946 0x1f0c63982da8143 0x2863d985350142))) (q (q (w 0x7940e381c90005 0x173435888ed16f6 0x9742c4880d114a 0x3b411b8657102a) (w 0x20342e683748007 0x28406787f0814f 0x1ecc00382370002 0xa7a050c1190ec2)) (q (w 0x8ac56888ed0122 0x203445285cd0d62 0x2a607682370b12 0x2de1c786151941) (w 0x15e4078c7b30f86 0x4e2079c761046e 0xc1c16682bf06ae 0xb44078879901f7)))) (q (q (q (w 0x2e4054810d00c6 0x1e8407987f10006 0x1f5408c84790142 0x1d8411b87b301da) (w 0xcc2050c0070a6a 0x2112078c86501da 0xcc4079c237177a 0x1054047842c8227)) (q (w 0x432047c8650226 0x7403a88050156 0x3c44328237011e 0x23e00080070142) (w 0x44c62781610859 0xb4407d40ab90ca 0x2a43cc810d00c6 0x313c3e380030172))) (q (q (w 0x14d423c88050a3a 0x219405581130662 0x1c00080f1011e 0x1042047c1190142) (w 0x2bc3e140a188ea 0x194c06d89b70142 0x1e843cf8337040a 0x20140868bd500c6)) (q (w 0x15fc0e180a90d1e 0x24bc00e891704ba 0x8dc29a87d50f66 0x1ec434340ab8e0a) (w 0x11cc3658219022a 0x1f61c9841500fa 0x28dc34381150d95 0x1f4402848f084a))))) (q (q (q (q (w 0x14743d582370562 0xa0c07f80a080fb 0x2863d5833310d2 0x20142478c2304b5) (w 0x2ef403e8c4f0142 0x2ac28e87ab01e6 0x59c11b85350e0a 0x23c003800102a2)) (q (w 0xb3c240407d8232 0x23e369865307ca 0x147447c88950f75 0x19c065808f032a) (w 0xd7405887db0ffa 0x14d400080df01ba 0x1c0a8807d0232 0x5940c980c0811f))) (q (q (w 0x184c11488ed03ca 0x162440688a50b9a 0x8dc0858a4d04ba 0x212a050c7270faa) (w 0x2bec2e082790036 0x1f6c3168989070e 0xd7417b80a10172 0xf0427b8a8e8037)) (q (w 0x194c0ff884708ee 0xec03c862f083a 0xd7411b801b0f42 0xbbc142841c8037) (w 0x1e6452822903a6 0x4c63980310f41 0x1f0c03c8589021a 0x16a009c2370036)))) (q (q (q (w 0x14c3178c4f18e6 0xe4c239401b86ba 0x1e42e78ad10432 0x8dc28e801b0f76) (w 0x40a8808f0026 0x1e03e80070232 0x1012009c80d05f1 0x17440468b9306ee)) (q (w 0x6e1ae800d10c2 0x600080071891 0x1834003c4a30899 0x7457589268063) (w 0x994231822f02f6 0x2c341538345036e 0x317c4d5405390fa 0x16e3e287a30d22))) (q (q (w 0x1a6c03480830539 0x16442b888ed0cf2 0x13b40c640798bae 0x1f6111840f0ea6) (w 0x175c03c88ed0e9d 0xe6402d807d0c3e 0xa9c1a287ef036e 0x11940298031061a)) (q (w 0x143433240538002 0x16e250887d0b56 0xc403cc38b0cc9 0x2029c0530002) (w 0x2b7435b407d87fa 0x1e423280350872 0x8044bf84f88107 0x1d415a408d920a))))))) (q (q (q (q (q (q (w 0x8dc653408f8f46 0x2863a887910f5a 0x1d4c38c823711a1 0x37404780a113b6) (w 0x13dc0fe808d0212 0x7dc00e8203171a 0x10e435b81b7091a 0xd4152860d05e6)) (q (w 0x112c13c8ae10296 0x20c546860108ca 0x4029841900fa 0x14e000807d00f2) (w 0x1420d82990601 0x236275820c800b 0xd421c84fd0d6d 0x1e403e800100a6))) (q (q (w 0x332029c00100fa 0x152a03cc5b5023e 0x1f611786eb0bfa 0x139461483c30ba5) (w 0x95412b822902ca 0x22942e689c700fa 0x6442548589101a 0x1c84187831317aa)) (q (w 0x1e743ae8c250d5a 0x17da050c49506fa 0x162412488a509ca 0x1f9c3908bd50562) (w 0x292055c79d0eba 0x1512057c5950c72 0x2034253861313be 0xdf425c810d0156)))) (q (q (q (w 0x2c624a831700ea 0x17f4156889b1689 0x10cc226898f0d86 0xc3424a80b10e9e) (w 0xe2c296846d08d6 0xa6a058c001003a 0x5f410a8211015e 0x21dc01e89010b9a)) (q (w 0xc440e1858d101a 0x13b43df847310d6 0x1c3c3db87930f4a 0x2c4057c7190ea6) (w 0x14c21a8523003a 0x2aa058c0010732 0x102a050c4950142 0x205405d823f0016))) (q (q (w 0x1b4038880d111a 0x1a7c01e85cd0baa 0x1e543a787070c56 0xc5c19081c310ba) (w 0x30656c82288017 0x114403e88a5070a 0x21b410f84a70b12 0x12e405080ab17aa)) (q (w 0x10d41be879d0eba 0x1f624a800115ba 0x21ec4bf817d0501 0xd2c1e189ba8143) (w 0x284119855f03c6 0x1a7c00582150422 0x1e543a787070c56 0xc5c18e83210386))))) (q (q (q (q (w 0x74057849500fa 0x2c402984350a46 0x41cc83950716 0xdf439089a880fb) (w 0x69c31e80a48143 0x1b4383869f02e2 0x67403c8c3f00ea 0x2dec3e9842703d6)) (q (w 0x2840e1835910ba 0x240463e844d05ae 0x18642eb85b50b22 0x2861cc840f0c3e) (w 0x70c5b184a7143d 0x1c6422684ab0e52 0x1e4c3d284ed0f7e 0x10d400e80a10ea6))) (q (q (w 0x1f6000805300fa 0x1d7411b8c730a29 0xdd2052c3170fe6 0x1e8c38d8237010e) (w 0x294055c79d0e9e 0x8dc06740a5892a 0x1e4c3d287c50f7e 0xb2c30f40af8ea6)) (q (w 0x1d8c3ae83c7081a 0x2c63aa86fd0ea2 0x1fcc067cc7307e1 0x7c5ea40db8f5e) (w 0x1cc087401f803a 0x1ce07482d502e2 0xbf45118297068d 0x103400e81c301b2)))) (q (q (q (w 0x17342ea88d3111a 0x1e9c3da823706ea 0x2c406d801f0e16 0x7c0558790803f) (w 0x14c03e80af014a 0x1f63c5874e803f 0x1134438849b0fcd 0x1e7421a8041003a)) (q (w 0x2c22a8ac6814b 0x741cc822f095e 0x10434c8185091a 0x125403e80a50a02) (w 0x21c40ec87bc8017 0x1e4c3d287bf17aa 0x10d43a9870f0f6e 0x29400580a0814b))) (q (q (w 0x2e21a8523003a 0x1fcc00e87210bc9 0x2961c785ce8143 0xc5c3d1823706ea) (w 0x2ae24a807d0142 0x9140c581cd0039 0x242c1ba806f10f2 0x5242eb85b50b22)) (q (w 0x17b42d3861f0c26 0x1d741e3859b081a 0x429187630e9e 0x2e4420406f886a) (w 0x33c3f640b181da 0x3e058800f03a2 0x1e8a058cc23106d 0x1bc05080b1001e)))))) (q (q (q (q (q (w 0x8dc5358374801f 0x3c3a887b50f5e 0x7c00580af0156 0x6ea005c00100a6) (w 0x235c4a3863109c2 0x3c2c48a46801f 0x2c2c1e1808b0c72 0x12ec28f8b550f8e)) (q (w 0x1ca2007c30f0626 0x3b45aa82b118e6 0x13c5a68893001e 0x224a007c41f0a6a) (w 0x31ec11b851518e6 0x332007c00f169a 0x128c30f84d1036e 0x7461f844d1942))) (q (q (w 0x7e18686fd0eaa 0x1734440823f03e5 0x2034220827f117e 0x13e63e847f0b12) (w 0xa441c38023020d 0x17c1a481090c5a 0xe642268a13016a 0x39c02780b90d4e)) (q (w 0x9ec62980dd01d6 0x404158801d187e 0x19e400f85490eb6 0x1bf43aa830d0632) (w 0x1d8c1e3874f0eb2 0x7e008838b0082 0x334086827f02e9 0x1bf43aa8c3f05fa)))) (q (q (q (w 0x7bc00e85910e9e 0x18542eb88d3117e 0x7c206861f0c26 0x443b183c70eb2) (w 0x20040ee8a72803f 0x5cc565872d0a62 0x12c40a089ef089a 0x2f5421e86d8809f)) (q (w 0x1fb400e8c71011e 0x2c6a029c7e50f46 0x13e1c5830d009e 0x14c00e80751352) (w 0x14e00887a301da 0x7c0298237016d 0x3e000800b001e 0x7e007800b168d))) (q (q (w 0x6b2003c00709a1 0x2f0444288d103ba 0x12c410e8007036e 0x1d418683190d02) (w 0x17fc5a94053803a 0x1be03a807911a2 0x70400386650d01 0xe2c029806f036e)) (q (w 0x8dc3c887a70f56 0x743a880110f6a 0x1241cc86a080a7 0xe82037c7a70e16) (w 0x434491814f05aa 0x2b442e6880d105a 0x6e4051861f00de 0x1d40c18927037a))))) (q (q (q (q (w 0x1e9c38587ab003a 0x443da82370f22 0x7c02987ad0ea2 0x3e00780010016) (w 0x2f5440688f718f1 0x2c4498b4d003a 0x7e0058b47001e 0x1d3c61f81c3031d)) (q (w 0x1d6403e801d0eba 0x1be24d844c80a7 0x20342f288f70fe6 0x23b203ecbd500ea) (w 0x1bc3d18237014a 0x7403e879d0386 0x2c00080530082 0x1f7203ec01f001e))) (q (q (w 0x1444070844110e2 0x1d42c685b10bf6 0x23e029801d17aa 0x2b4440a8c410d61) (w 0x71c2eb85910aca 0x255c39d866b0392 0x1e8c38d82371842 0x2863cd879d0f2a)) (q (w 0x74257845510b5 0x1a34246822f043e 0x1e740508699030a 0x10744418041011e) (w 0x4005807d00a6 0x7200fc01f001e 0x12543c887af03f2 0x2c007801f0f56)))) (q (q (q (w 0x6dc3328006801f 0x1f1411b88ed06de 0x20342e6838b0022 0x42d2801d1112) (w 0x13b43c9800b0ea6 0x222400e401f801e 0x1bc3e280030152 0x7c3df851f0082)) (q (w 0x1eec3a9800108f2 0x1e943c987b70016 0x2a412f4003801e 0x8dc00e88890306) (w 0x1edc3a980110f8a 0x43de87a50f26 0x1c640e18c1a803f 0x169400f87bf003a))) (q (q (w 0x1d4c3d280030f7a 0xf7a001c00b001e 0x9e41e08acd0252 0x23f417e840d055e) (w 0xc3406685ff0c3e 0x21f456e81b70cf2 0x1bf43aa8b0d00b6 0x1802005c01d08ca)) (q (w 0xb0c226400f872a 0x14e00783bd003f 0xf6c35e828f1139 0x43440686130816) (w 0x11941d2805301ba 0x400587630002 0x2e3a7801d187e 0x9e43af838103e1)))))))) (q (q (q (q (q (w 0xc34397405b951a 0x11941c083bf076e 0x1064225805b001e 0x7461f807d88ca) (w 0x23e00580010e9e 0x14040d280d70d6d 0x108c25b40a189fa 0xc6420740a388ca)) (q (w 0x40406686790c3e 0x29637e8755036e 0x22c405289971231 0x7461f80a10146) (w 0x1194005808f09fa 0x72005c74f0002 0x1d3c37e87550886 0x2e001800b0eba))) (q (q (w 0x106402dc05b0895 0x1cf41868030811f 0x7403a810d0b22 0x1f2051c05301ba) (w 0xc051801d00ea 0x295c06a407d8002 0x743af8c2f05c6 0x3052051c395089a)) (q (w 0x2962328053051e 0x16b4054c1b70ce1 0x52c00e81830157 0x29420c879b15c2) (w 0x1e8c11b84d91896 0x4001807d0146 0x129c495407d8016 0xbd2051c44d0a5a)))) (q (q (q (w 0x1d7c25382c300c2 0xc342438395089a 0x70c25c406195ba 0x37411283951302) (w 0x175c2da8591021a 0x1841df873d06a6 0xc00e80750016 0x400180a30002)) (q (w 0x296099811a80c3 0x1d7c32e80af8c8e 0x10641cc831700fe 0x2ba058c00108d6) (w 0x1d7c00e865d06b2 0x2c41df800306be 0x1d41cc845508d6 0x18420c8003003a))) (q (q (w 0x23ea057c00100fa 0x93408d40b195e2 0x309426a84b30a96 0xe0422540b5862e) (w 0x1d7c05a83bf016f 0x27fc0578add072a 0xe6403a80610832 0x1f40008003003a)) (q (w 0xf042e0809c80c3 0x2bc46268102813b 0x229429880c0815f 0xde406e810d0b12) (w 0x2740578133006e 0x236411b846b08f2 0x2762228c73086a 0xb3c4998a510779))))) (q (w 0x1fc04e865d0272 0x1f6403c864a813b 0x1d40e18a23098a 0x27418b801d016b) (w 0x2c5a04ec00108aa 0x7403a80af04da 0xc5c03fc07f0c8e 0x57c28f08f2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,1008926177123377183),(2,1121528814138876018),(3,1121528814138687664),(4,1080944732324888602),(5,69823731151884710633226271),(7,136905372786909),(8,9335174030110030938226),(9,157788307988571),(10,20771215915287549316696197796276199441),(11,139104932995102),(13,76171219024834238442725490),(14,46),(15,136904970035403),(16,279806186944833509777505271839),(18,114363102060679),(19,8671005656366835449920),(20,127008694198414),(21,14094229639),(22,16711803015),(23,127001244287006),(24,1121528814138876112),(25,74962034932788728581177458),(26,1121528813870252205),(27,71032509456153477731557530),(29,14698537099),(30,2398328957551734112270),(32,121510666289266),(33,1414163272303001611),(34,8671010166564472438919),(35,122414291183444772698447894),(36,479138343840596640478417246265181223534617),(37,8670960626971927199878),(38,114363102224523),(39,41875732783974291076291220836797128785),(41,9187564045425673199770),(42,1841990940500246534),(43,936862535705043083),(44,1008892084880801806),(45,5132066193989657687980017895858190),(46,1085496716369961130),(48,5132021625729468937890548853252127),(50,129207784661199),(51,120960977158258),(53,126457662824562),(55,1139547610694778994),(57,1012721393246394805571377389593),(60,130869909614858717284786190),(62,596756922666705187109763293215),(63,2810232856133918552605684707628292889580675103),(64,1053968771340427378),(65,1139547611097522321),(66,74962293187205760447799410),(67,6510963002542203947807878729392159),(69,1787984033285242952),(70,9039927014399304450162),(71,42041886266115338352996191891286646798),(74,13577312604388663361575),(75,76473745654662473360932978),(78,2810220605137901366372474386699979070493909023),(79,1058466318552809536),(80,9335174030110903459954),(81,1139547610694885595),(82,8265132257349846892683),(83,157787502420028),(84,136905372786737),(85,616566985867439687325635133478),(86,941330943711633434),(87,2810232856133918584821446127736525375549218847),(88,72541305065485238616186894),(89,73751411801025943633633427),(90,5111447026004122587629095246749727),(91,127558852821203),(95,626470506182411861086416937019),(97,11142342353119804121105),(98,27808651527886044909617183),(104,76171182126769912957845551),(105,4868320586087969249119373701275679),(107,136905574113449),(108,124836680667673518697365535),(113,7822351843439678726283),(119,41875712484228992996991608041315025010),(126,766324105029919325253474878068103205835157989981673340938),(128,1085466478122246202),(130,176479200354383),(144,86446239810638834926215199),(145,282282671486287045049010348046),(146,1053962164874338334),(147,91819019944070),(148,132506654916777),(149,98416089710726),(150,124804368777350),(151,129208120205426),(153,990912327967809675),(154,14905419600110310195234),(155,92918531571846),(156,9298240006262598221958),(157,37783101309057962288357435),(159,990902972991135771),(161,9335174029561348718773),(163,127008761405647),(164,194621209362531),(170,1121526615115620416),(172,126455112851590),(174,1360215739990261774),(175,119851062648859),(176,132506923425997),(177,127008291545202),(181,20771520151431603538327723393564270618),(182,1085481873164558512),(184,15089589791725851959306),(187,34154552751091272816869402),(188,1121513419297931378),(191,326709956605345333995773273240218167009311),(192,9335106464016898244722),(194,1139547609687883890),(196,4612122917623384465456),(203,57491484122092335728539755907505143818),(208,1139547608681250930),(209,1058470170803470504),(211,50180425894265383641185104880162127906),(212,8634071641874446803142),(213,1085497266796888209),(216,9335038905074483724316),(229,1139532216457232412),(231,8523413689378851078278),(239,12013690994),(240,98968060182643),(241,1837523629186318408),(250,139104396075215),(255,1058466322848104562),(256,16912711741),(259,1585399025263312960),(269,1139543211641249949),(287,1751918947952836614),(288,124259511984242),(300,4612122917623384465464),(305,9187537015030137725082),(307,139104932814962),(310,136904030511261),(311,37783101309056312618123281),(313,1585388572453380175),(315,14228750536),(327,15571148935),(333,61146921975065661993044060364001869858),(336,15503794342),(338,1121528813870252208),(347,7343049349592778218679346689310730),(348,36272091640008665385730100),(349,12175328519691929477130),(361,14942272545964605792262),(368,255045873156951779398740230154),(374,18943669410322057190275958781101072418),(375,124259512238194),(382,12322785372643577421855),(383,8523382166934332252302),(384,129208120082546),(385,124252666609747),(389,14942425704640249831496),(394,1121523314701451409),(412,2292177231887023076820097089806350),(414,128647155802155),(416,9335174030107010637969),(419,15053106169082507141192),(423,896269657530032202),(424,309519165923802827066224107567),(428,4169432588351288385583),(429,117112149532786),(430,14698569842),(432,14161174642),(433,120410684416114),(434,8855477600705102135410),(437,14942074387581001416719),(439,8264789916148805525530),(441,8523377660582100615283),(442,175929444278332),(444,131951529902192),(446,1080983764852793371),(449,15052993577442286829597),(455,1032479775902164654429017956383),(461,1139547611097038878),(462,11142342363015744405542),(463,76171514199765411257778348),(464,15054128499942016950351),(465,130869909614858166656557073),(468,127558852821199),(469,5050924176774767076677574724026415),(472,648580475258544186),(473,247603725516224686323537100806),(474,1139543211507310793),(476,990912328102027411),(479,66196436693305054948745230),(485,1139539913509396685),(486,8633724803120554696730),(497,10134569024),(502,66196436765371994835509262),(503,34156139337725794375401519),(504,37782510941179011878084622),(509,3925366737142264389427441521291632739199762457),(510,16711942288),(511,76473450484243144698560669),(512,1671321),(513,1040451924338589843),(516,1771099123350428106766),(521,9335174025161289031864),(524,15705333875),(525,129208120270962),(526,15705358563),(527,15436898419),(528,1062974317032202355),(532,119857236893723),(534,1843404),(535,1139543210299138205),(536,117269973917192983598030929),(539,1139543210769096880),(540,1085494517749325969),(547,1062978718233239690),(550,2040012),(551,1121523315976560841),(553,129208119345182),(559,37783211944481458322112560),(561,129206643695786),(567,1085496717980950733),(573,1135030266030170142),(577,954876934013198478),(581,116562327077014),(585,32342123342444148541308942),(587,136903493304434),(588,37783211921946417352228890),(590,12987070839973862924305),(594,560806111901621871709627161056004849025049),(599,4169450606597081890863),(600,1121528812594897041),(606,15503868039),(611,579423646274885375150797488175),(618,76473745650166570851860680),(620,616566985867709923647262564411),(621,175934544945217),(630,1008926169741123611),(631,5111721883147820033823718980796447),(632,134155586650226),(633,134154512908402),(634,124258908258418),(638,1121528813870030962),(639,1080984316354281584),(640,139104933027954),(641,136905641074802),(647,8523350638987691802726),(648,91282754871937933362118670),(656,127007485747314),(661,1139547609620979900),(672,114363102445707),(679,15771574302),(681,139104396075212),(687,15089887040847405711394),(688,1139547610090717298),(689,3514655),(692,126458535723155),(698,1053963273782313099),(701,1116976274834137118),(703,2398346971400487780369),(709,1067469673812541582),(711,15435980830),(716,130306826453197),(718,1139547609687761010),(719,66196141712057802028720186),(722,126458870521952),(724,1080943082922696719),(726,2398346971951317467174),(728,3481903),(731,34458075442046894512341010),(734,193529079627806),(735,3383611),(736,121510733349021),(739,37782916774041237999403034),(744,1058466319492538482),(747,3547457),(754,309519467786282299260091490318),(757,224308426063974),(763,94904624852840169098043423),(765,3481935),(772,3394610782212584628246),(774,1121528814205984976),(776,5111761502066625447662411179319343),(779,1121531013564825808),(782,623991301299109810337193926703),(786,80273610948638),(788,193521630584905),(790,1035943376841785478),(797,1035908187906162790),(801,4612231007314788229180),(802,508966138500882511),(803,1080944184179867760),(807,109412398870107956040917039),(810,1053922586415644778),(814,15503999111),(818,132505379938449),(820,1139547610761887858),(826,1441187618846343197),(843,1139547609016713330),(860,1139543212648005808),(861,594278926303371890855812390954),(895,80273610948666),(897,80273610948672),(900,927821796849270862),(902,981864992377716826),(904,1008886590141939808),(905,6309002671831384277006),(908,1008919572671488015),(910,4612231007314788229179),(913,1139531664151781490),(922,508963939007725616),(926,28991823952),(929,563003284097728541),(931,9335137985368885264541),(932,990912325082046578),(943,139103053766856),(951,1058459725644046351),(955,1080977166776803392),(971,1139531116342493384),(975,128656753188978),(992,927827290380279867),(997,132505379938511),(999,16980254908),(1005,120406859235442),(1008,11585609240453465915439),(1021,13429788191944845393964),(1024,136903292002418),(1030,3383583),(1034,1288079525166702614),(1037,15168348274),(1039,1058459725644046478),(1042,193521630584911),(1045,986399382491603098),(1046,3383599),(1047,1035947767907999771),(1048,1139547610090455154),(1050,16644882462),(1051,37782510941179012280967216),(1052,14020088505352482938909),(1054,1080943081916342302),(1061,120960977551474),(1063,51684936361685581805379601),(1064,34156139382775536758947882),(1067,134155586986098),(1068,1139547610761625714),(1070,1441214007528063023),(1071,2482463),(1077,1288079525166702606),(1079,11142315338119512449038),(1082,1085466478256726161),(1083,1771099123350428139534),(1085,2398346977998698528794),(1086,1139543212648366288),(1089,136904365744242),(1090,2398346971950243561486),(1094,3514721),(1096,15167807602),(1097,126457662562382),(1102,707150362641645626),(1103,3383643),(1105,2842939),(1106,3416379),(1109,1134987379708313724),(1112,8634067138824910782578),(1116,1053968771340189810),(1117,136903090856075),(1118,136905372786895),(1119,3416445),(1125,8744553896798023327803),(1128,2398346971951317434382),(1129,3383631),(1131,3416411),(1137,936862535235272838),(1140,1035913683047817277),(1142,1441220604597854256),(1147,226506979418191),(1148,126454307012635),(1149,436899743470403598),(1157,3383659),(1158,1040445877024596103),(1159,94905289007684416478355482),(1160,1441187618644942865),(1163,4611978784841981575194),(1169,11142315338119445266446),(1171,2398346971951317467150),(1177,129207784136843),(1180,1139543212648317098),(1183,34156139369243293977493518),(1191,1058466323049865370),(1215,436899745752383536),(1216,1139539913039519898),(1224,120410617782426),(1228,2213875024314985824270),(1230,1292566082363932698),(1231,8634067138824709456076),(1235,13356005721448725102666),(1236,436893146400636942),(1238,1139543212648317117),(1240,127007687565462),(1242,936862535235461264),(1245,436899747497394202),(1247,1139539913509298381),(1254,193520556695625),(1257,11585483105583132950578),(1259,1062978718233100426),(1261,563013732344275035),(1272,1022604971449958754996294475818),(1273,120960977551507),(1277,1585329197751697487),(1279,136904701657257),(1281,11585037196439035723823),(1288,27649646684),(1293,1058466873409683661),(1297,37783101295536166142435376),(1334,8265082710607321956496),(1348,14020088509751939129436),(1350,136904701657289),(1355,28790497372),(1356,127558852591785),(1373,127008761307302),(1382,1139539913106604205),(1383,1441249195926757435),(1389,6973162020229423120398),(1390,139104932921525),(1391,11806479192865622056977),(1392,1121528813870399654),(1394,1121528814205796553),(1396,8634116679520659046607),(1397,113259361722383),(1399,113260167282715),(1400,131951865233435),(1402,12322934001327489499150),(1403,113253993013263),(1405,10470252679),(1406,98967590600734),(1408,1135026959375114270),(1411,1117015867051802776),(1414,1139543212648366256),(1418,127008760971369),(1419,1058466873409249419),(1420,932325396946477086),(1423,1085466478122246174),(1437,136904432885932),(1442,927840490828922958),(1446,15435980858),(1450,128658296430698),(1457,27505239328232134907518990),(1458,1035926881885814886),(1462,10551947470166701629457),(1468,12322780866295170981919),(1469,1441214007528095791),(1471,1288072927291629590),(1477,5276061572045281288234),(1479,1139539912234213546),(1490,29319808793399880902377501),(1491,1121528814205984849),(1515,37782510941167466200686609),(1519,1121528813870096557),(1521,1121528812259319953),(1526,2914878330610391531537),(1527,34156139337732942140547119),(1528,11142761224169368928294),(1531,8265136755452319170704),(1540,176482018385934),(1543,129357461045743320324849679),(1544,12765561280206010277919),(1545,32342123274879160088256529),(1546,8080601732130087682126),(1552,8855491110951476633678),(1558,9298212975316300472413),(1564,1288061931101593614),(1566,1080992560945946667),(1571,15435980864),(1573,9298086840441269624910),(1574,9298239962829606887517),(1576,940910601039015841510602686524),(1578,1139543212648317100),(1583,1135026961186545691),(1592,1135035757279698987),(1593,5301854223),(1596,131956831314032),(1597,138553901154419),(1606,1288149350664626190),(1616,193522435891291),(1628,4464621025927287545903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4147847900fd 0x109c03c873c80ff 0x7403a81c3016a 0x404e80af00fe) (w 0xc030807d0016 0xf042e080b080ff 0x2bc462688fa813b 0x2c632e84fe815f)) (q (w 0x2c2060c0bb01f9 0x106404e80af0266 0x7403a800108d6 0xc03e806100fe) (w 0x27418b80b4813b 0x1840058455003a 0x2dfc40684a4813b 0x249c06081bd0372))) (q (q (w 0x2c435682370072 0x1c7c3e68c3d0fe6 0x2be03a8419086a 0x17fc17e82790895) (w 0x70c05a842700f2 0xe6403a80af062e 0x1fc04e8419003a 0x2c001800100c2)) (q (w 0x104c54c406180fa 0x10845a28b3b094e 0x2b7416783bd159a 0x7e00f89f280ff) (w 0xb3c03f89ff0345 0xa3c56e801f0e12 0xe543af407f8146 0x13744e9407f80fe)))) (q (q (q (w 0xf042e0809d8a76 0x37401b8aee815f 0xd1c1908358806f 0x75c02a853b003a) (w 0x8a401f801909ba 0xdc086822b0216 0x1e5422a846b015e 0x17342df880d0e0e)) (q (w 0x8dc1ba85cf117e 0x2ba00cc07f0f46 0xde03f87a3072a 0x4e458b8c4b0139) (w 0x641478037003e 0x17342e785bf117e 0x1fc3d1823706ea 0x12cc5a240198f3a))) (q (q (w 0x280a01bc1430a96 0x17342df89f109c6 0x135401b822f06ea 0x10644ff879d0ebe) (w 0x74546879b0306 0x4ec3d140378832 0x1e5400c879b006e 0x403e80610f3a)) (q (w 0xefa00cc00b0006 0x113403a8599174e 0x7201bc35d003a 0x4bc1ae826d02fe) (w 0x31cc1f6403f8002 0xdc01f857509fe 0x4097835d097a 0x68c1618300807f))))) (q (q (q (q (w 0x15620d89ff1106 0xc0058019007d 0x19c25e8c14807f 0x13641e08c4b06ba) (w 0x25fa030c0a10f46 0x1f61e083eb0f82 0x123456e8455095d 0x6143348b45045e)) (q (w 0x740e1807d0b3a 0xada03ec50101ae 0x17c40f481490086 0xc2c04582b90c4e) (w 0x14e431483d707a6 0x242c45f888d18a2 0x17342e785d50b7e 0x1e8c11b8c2106ea))) (q (q (w 0x1e54030879d00fa 0x6402a803f0f36 0x429184350016 0x1ae2005c003074a) (w 0x26b449c8c55033e 0xfe47c88fa8033 0x10e1e083eb0a3e 0x8bc474852b0e8d)) (q (w 0x32c0a9820c80ab 0x7845b2863b043e 0x18621783410266 0x1b2c47c899d1871) (w 0x1545f6868700c2 0x2d540c1851f00ea 0xe5400e841f0032 0x1d45a685690086)))) (q (q (q (w 0x1b2a021c001003a 0x6aa01fc03f07b6 0x9dc2e083bd05ce 0x1a1c0db899901ba) (w 0x8dc01f8bed124e 0x147c5aa87e50306 0xe541c5827708de 0x400e8075083e)) (q (w 0xc0058043169a 0x3a416c82ba8087 0x21bc57a85f513f6 0x234c06c861f021a) (w 0x23dc03c880d105a 0x1c5c00e80750386 0xe9428f8c790f8e 0xc0058043169a))) (q (q (w 0x1132021c00b1126 0x185a02ac35d1322 0xf04425899f05ce 0x43440686130816) (w 0x107442b805501ba 0xc6433c8101000e 0xfb41df875d061a 0x18603a835d1002)) (q (w 0xc340038acf009d 0x8b411b8c70809f 0x107427a81d30452 0x13e1ae8267009e) (w 0x9e442582af16f1 0x1f6226838707d2 0x13c06980f706f2 0x203445285fb0b9a)))))) (q (q (q (q (q (w 0x37408685890b1a 0xd741f683bf00aa 0x134a027c06100ea 0x17042388ae51196) (w 0x13c00e40618782 0xc021800b0002 0x6dc003879a809f 0x173411582570306)) (q (w 0x1d3c2c4880d114a 0xb0c43a88b880eb 0xfa402f884b0112 0xe1c2458afb0046) (w 0x43405c80630c5a 0x19fc33280750216 0x8dc02a80dd0afe 0x1d3c133801d0f46))) (q (q (w 0x8e1ae88010716 0x16242e888bf18a1 0x32c1e0810f0e12 0x2bbc3ed80670172) (w 0x29c086407581ba 0x1e8c11b879d00ea 0x17443cd40758e9e 0x32c00e870906a2)) (q (w 0x1e5406e8aef0fb6 0x99c3d1806b0e9e 0xac297808c80ff 0x74c31682ef09e6) (w 0x16fc08582290172 0x2dec60785cd0ac6 0x8dc03a807f003a 0x8c3ce82670f46)))) (q (q (q (w 0x1d3c000835d00d6 0xc0058043009e 0x7c58b81368017 0x6dc02c83eb07fe) (w 0x6458684a1051e 0x7438c808f08ca 0x6600084650f26 0x1742648b3b073d)) (q (w 0xb3c49984210062 0xa3c00f871100a2 0x8e007846500a6 0x1ef40c180a9124d) (w 0x8dc00e87190046 0x400180190f8a 0x1c4200cc00b0ea6 0x1b1c0e5835f162e))) (q (q (w 0x8e06e80df0362 0x113431e82d70ff5 0x84410a855f0536 0x8c43b803d02fa) (w 0x10d43878523051e 0x70c03c864b0a6a 0x28c23c801d0f6e 0x39405e83b28047)) (q (w 0x84410a823301d2 0x1aec49388770812 0x1a8c01187bd0306 0x741cc87190386) (w 0x8e3df87b70e1e 0x37436382630f79 0x70c0868c3910de 0x2034416801d0e32))))) (q (q (q (q (w 0x1f1411b83750b9a 0x400c87bf0046 0x169400587530006 0x1c3de40198016) (w 0x8ac4768183036e 0x203433288a50b9a 0x374086836f0b12 0x8dc38c838b00aa)) (q (w 0x6400e82670f8a 0x2c3a980010006 0x1546048b7a800f 0x1f1411b801d0e32) (w 0x1c3df875304ce 0xc000800b0032 0x1e1e5844c8007 0x143a005c12d039d))) (q (q (w 0x2a00cc4350716 0x1d72011c03b0806 0x1d4433c8763093a 0x19e40e2826e8057) (w 0xf6c41c40318ea2 0x99c020403d891e 0x26fc2a9404380de 0x17144468ca0809f)) (q (w 0x1d2c00186dc80a3 0x1761e384d880b3 0x113413582bd0f2d 0x2234139866880eb) (w 0x2dec1f785d5091a 0xf042468bee80ff 0x1fc117818510b2 0x1b7c37386f10dc6)))) (q (q (q (w 0x46133801080ff 0x226096812715c1 0x1bd2045c0011069 0x23b2047c0010a9e) (w 0x9ac00c4087810e 0xd6c0bc409d889a 0x24342a0800a8143 0x1bc465c830d107a)) (q (w 0x941b2400b8512 0x2c6419389b511c6 0x2c3738029085a 0x1bd428d82890f3e) (w 0x1bdc580871c8017 0x1bd428d8163017e 0x1b7436f808f0016 0x9600e80010116))) (q (q (w 0x1b9c28d81630109 0x74047800b004a 0x436f86f50116 0x96028822a8017) (w 0x107c00589bf0899 0x1f941e380868053 0x31e428f81c30f56 0x169400e841f00ca)) (q (w 0x2d3462380290b1e 0x68402684468053 0x2e3c15f82eb094e 0x136005806f089a) (w 0x7fc44e87430d79 0x1d2c005802d074a 0x216226800a80df 0x1dc03c861f0055))))))) (q (q (q (q (q (q (w 0x1d740e1875500c6 0x19e2015c01d0e96 0x214186832b002a 0x1bf4166802b060e) (w 0x1d4400e874b0eaa 0x4f44eb40158ec6 0xafc4ed8159091a 0x113427b852f011a)) (q (w 0xd840ef80c909e6 0x1d4400a86ff1122 0x70c026876300de 0x1d2c3ae86dd0ea6) (w 0xa400e800b005a 0xae014804c802b 0xc1c0bd8177013d 0x10142cc82eb0912))) (q (q (w 0x253c06e80f50402 0x4e40ef83630142 0xec164804b09fe 0x12e005802d003a) (w 0x2db433d881f0899 0x1dec3b480270026 0x2c00e86df0ed6 0x1a444278488804f)) (q (w 0xafc138881f0b16 0x123404a81b2809b 0x192c2c684890b62 0x2d8c03c886b02f6) (w 0x1f643da804d00c6 0x70c15f86f70fca 0x12240bd80c2809b 0x9c440f858b0d02)))) (q (q (q (w 0x1234257406f857e 0x23440bd843b0912 0x1eac0378063124e 0x173c11b82bf071e) (w 0x70c47685cd105a 0x1bc0c486e480df 0x1be00e804d0386 0x13b4435876f06dd)) (q (w 0x203403786e70f4a 0x13411b88ed0b9a 0x12c00e80270386 0x21401480150056) (w 0x18c40f85a8809b 0x1efc3f987af0bca 0x9c042804d0de2 0xa400a802b0096))) (q (q (w 0xc5408e4015803a 0x2c1cc844d057e 0xe440054015802a 0x18ea00ac015004f) (w 0xb428f807506be 0x1f92014c00b0076 0x147c30e402b86a2 0x74623802916aa)) (q (w 0x2c01684ff002a 0x10c4207404b8076 0x2ec272823f1376 0x16fc44688150bee) (w 0x1362e685d5101a 0xdac45281d70bed 0x8540d381350b5e 0x8c4119804d10ba))))) (q (q (q (q (w 0x1aa443d807100da 0x1eec3d5882f16c6 0x60c1cc87170f8e 0x31e45aa851f0386) (w 0x2d3400e80150016 0x12e2c7804b188e 0x13602580150101 0x1714071888d040d)) (q (w 0x74c3f083811176 0x742b088311036 0x12c3cf8703083a 0x1b6005802d002a) (w 0x6bc1b581bf0269 0x1f82037c2e11246 0x24c0488c111146 0x1f8203ac7690e96))) (q (q (w 0x18242c48099114a 0x57c3a580750216 0x2a5c2d940758ed2 0x8f411d807500de) (w 0x1dec24783c70b8e 0x1e7c381803900da 0xcf43b5815f0ed2 0x1db43ba87710ee6)) (q (w 0x2c016874b0e02 0x54025804d003a 0xeac07183b080db 0x158440d83811176) (w 0x1d7420e801d0a02 0xb43ac879f0dfe 0x10fc42840758016 0x21e0e1839d0876)))) (q (q (q (w 0x2362608a970c91 0x227c02380930759 0x1c4169836b101a 0x4d4508882d0a22) (w 0x90c046843b08b6 0x123c1e380d1048a 0x1d440e180750ec6 0x1d6c3ae87590ea6)) (q (w 0x11e00e86fd0eaa 0x1ef434483250755 0x2d8a038c00b003a 0xc94182868100c6) (w 0x2c00e83ab061a 0x1c600e80710306 0x1eac3ee8c130d0d 0x22ec07184c700e2))) (q (q (w 0x206c0ef812b0702 0xb428085611062 0x134023841d0016 0x1b40e180150096) (w 0x227c0cb4071803a 0x173422f8321063a 0x8dc41b803901da 0x195461687ad11da)) (q (w 0x120a03ac7bd0fda 0x2361c684010582 0x235c1e1834d1821 0x42c190858903c6) (w 0x23435980bb0e6a 0x124421d814d0abe 0xe4043839d00de 0x21dc03187d90e56)))))) (q (q (q (q (q (w 0x304c34881c30306 0x16dc0ad815880df 0x2e4048820f041a 0x8b440a885d03a6) (w 0x20b445285630b9a 0x8cc03785af0b66 0x1f643da887b0462 0x70c005802d18be)) (q (w 0x1e9a037c01d0306 0xd4411b842b08be 0x2c016861100de 0x1be3cf801d0386) (w 0x13bc03787c70055 0x1c43cf80750306 0xb400e82f70386 0x13403680470016))) (q (q (w 0x38a015c0150096 0x158440d83811176 0x126418180c480df 0x1bc3f98237078e) (w 0x304c004868b0c8e 0x30f43f387af06fa 0x1b4023802b0f7e 0x2c016801d009a)) (q (w 0xae0258015083a 0x4ac037883d0755 0x1bdc280883103be 0x1bb437783510386) (w 0x1ba436f86f10dce 0x1074025802b0dba 0x7400a800b005a 0x43442f89228057)))) (q (q (q (w 0x2aec031815f0296 0x7420c809d028e 0x11e3b9874b0016 0x2a2435f83c10e91) (w 0x193c4858663007a 0x1a5c279877b09ee 0x77c1208363082e 0xf6016803b0e06)) (q (w 0x1da409180630139 0x1dcc3b58047007a 0x54005874b0eea 0xf60158435003a) (w 0x1ec1e0805f0211 0x3404d840b045e 0x32342768375089a 0x8c1b989b106fa))) (q (q (w 0x43408780dd0172 0x20b42b1888d0b9a 0x52c03185110b66 0x10642278abb0032) (w 0xf400e800b005a 0x167a006c0150056 0x19ac4d38a89055e 0xbfc33c40198c6e)) (q (w 0x6403c83a300c6 0x13cc3b184f70a06 0x9041b184170d2e 0xb401d86ff03be) (w 0x1bf400e81c30016 0x5c444240198eaa 0x18c0d08039045e 0x11342f5869b0dfe))))) (q (q (q (q (w 0x148c1cc8521013a 0x2c37e8435005a 0x8e006802b007a 0x148404e80770dfd) (w 0x6401187630062 0x2c016875b0ea6 0x70c006802b002a 0x1a5a00cc01d007a)) (q (w 0x13c2011c1df06c6 0xec011812d0256 0x1502011c501005a 0xc6144809d015a) (w 0x1ef43d6865501da 0x8c0158015005a 0x68201cc00b001a 0x274226806315b6))) (q (q (w 0x70c01c8183008f 0xac00c801d007a 0xac290800b001a 0x18443884039801a) (w 0xb401d85210097 0xd42026c01d0016 0xc40768c5f0f4e 0x1d4025818309de)) (q (w 0x70c005802d05ee 0x6401c804d003a 0x54015803d001a 0x66006802b0a42) (w 0x2c01d837d0061 0x13fc1be80088063 0x643df80310c8e 0xac005802d001a)))) (q (q (q (w 0x1234574854c8013 0x1cd449f822f061a 0x115429680630b5a 0xea404e81470296) (w 0x11c0e184191576 0xd440e181830dee 0x1b7c37886e70dde 0xac00486dd0dd2)) (q (w 0x9c00e80150016 0x240278c7a8013 0x5ac3d5400d883e 0x8dc28f882f0f76) (w 0x1945a6800d188e 0x2ca006c41f003a 0x2d9411788e903b6 0x21ec298852d0c76))) (q (q (w 0x13345f180570962 0xca42568687036e 0x11341c58c13086e 0x20bc3b887ab0306) (w 0x2d34014851f16aa 0x2c004801d005a 0x1841dc4015801a 0xaf41838063007e)) (q (w 0x1dc431d844d0652 0x147c3ac87e50f76 0x24005802d0076 0x8dc0124019802a) (w 0x20bc3dd87ab0306 0x147c5aa87590fca 0x3400a8019188e 0x2400588bd003a)))))))) (q (q (q (q (q (q (w 0x560fa8008801b 0xe0404b87cb0351 0x5420e85611036 0x240058023076a) (w 0x240b08084802b 0xe8c30f8ca08033 0x113419480570cf2 0x1d8c3a8879f0dfe)) (q (w 0x1bf43aa874b0ea6 0x7400a8081005a 0x240058019001a 0x304c02b86908047) (w 0x1dec3da88ab0fda 0x15c5eb867a804b 0x943b587690e06 0x8c3cf844d0652))) (q (q (w 0x3400a80190102 0x74005802d0012 0x195402b83cc804f 0x6dc0b683068053) (w 0x60c4cc891700c6 0xa611b83290052 0x3b4386805707f9 0xca401280270052)) (q (w 0x204011879f089a 0x2c01680150032 0x22f40068009003a 0x163c006c00b0012) (w 0xc1c0e08b8a8047 0x189402b82c10ce6 0x125c3cf844d0f96 0x1b940288a0303a6)))) (q (q (q (w 0x5437b8081046e 0x6437781830046 0x2c004801d005a 0x3437386df0dba) (w 0xe44004800b117a 0x260422640098016 0x28c14787030842 0x1dc40aa835f000e)) (q (w 0x243b383bf0a3e 0x57c4d440078002 0x46a003c76b000e 0x1134210826b1056) (w 0xb3c1cc8155090a 0x11435f400b8272 0x2c4d480dd01be 0xefc28f877106be))) (q (q (w 0x1c3bd83f10ed2 0x1dac3bb8af70002 0x7402c86df0ece 0x2c5c31240078012) (w 0x46c1f5801f0017 0x147c37680a3051e 0x136a006c0090006 0xfe430f854b0bae)) (q (w 0x562268825094e 0x1b9400a8ba50d69 0x1bd40e18399001a 0x1b9c37183171972) (w 0x1c00180590de2 0x1ad2006c009003a 0xf041ed801f0016 0x1154446828f13f6))))) (q (q (q (q (w 0x288c37685d50dca 0x1bdc28f88ed106e 0x70c65c86f5001a 0x1b8c37886e7062e) (w 0x7402c80070006 0x2402140078012 0x361ae83ec8017 0x2c3bd83f10ed2)) (q (w 0x1dac3bb8af70002 0x1d2c3ba86df0ece 0x2e0038009003a 0x1fc37b810511d9) (w 0x1b9c22981c30116 0xc36e86e30de2 0x2400e80070016 0xd7c0528702800f))) (q (q (w 0x1dac57b877507da 0x1b7c3af80090ece 0x1dc454683990cba 0x1b7c00087310a3e) (w 0x1da2005c0070832 0x243b3815f0926 0x123c0108644802b 0x147c00a800b0ef6)) (q (w 0x1dcc3bb873115ee 0x1dd436f87670ed6 0x2e00480070e02 0xc5c20c8b1506b1) (w 0x23dc4168bf10296 0x740c1851f0dda 0x1b8c37886e70dde 0x1c02c800b0006)))) (q (q (q (w 0x3400a400b8012 0x1dac3b9877715ee 0x1c00187750ece 0x3600e800b0012) (w 0x32e437b807f0de9 0x1b9c377831706a2 0x1ba436f86e30de2 0x2c00e800d0dba)) (q (w 0x52003c009000e 0x1d9c33d877300d2 0x22a005c0090dbe 0x1b7a006c0070722) (w 0x56004874b0242 0x15ec35a823505d9 0x6636b8117022a 0x6457583390ce5))) (q (q (w 0xcc0e1802f0dca 0x1b7c371851b0a9e 0x2437a86f10dba 0x40068435000e) (w 0x1e0038391003a 0x2bdc3b481230ee5 0x36004874b0dbe 0xf0423d835d01dd)) (q (w 0x1bd437b82370c86 0x437386df0dba 0xc341a740198012 0x86c57e84390252) (w 0x60402081250e46 0x1b8c28d854f0032 0x22c37a80070012 0x6600081150dce)))))) (q (q (q (q (q (w 0x55c25e82a1160d 0x44408a808b0032 0x1bdc13587468033 0x2fb411782370802) (w 0x146c017838d0306 0x22c36e86f5000e 0x1b7c00e80090dc6 0x8600080190ce6)) (q (w 0x153c2e6882d02b9 0x2bac010857b1222 0x1bd400c8673003a 0x6600480010dbe) (w 0x8606e87db0851 0x84c205855f0705 0x22342e689cd04aa 0x17142df81b9037a))) (q (q (w 0x1b9c010822b10f6 0x60c5f68673022e 0x1bd428d802f018e 0x2437186e90dae) (w 0x1b7436f86b5046a 0xf042de40218002 0x37421480670066 0x223401781830456)) (q (w 0x175428d854f0b7e 0x842bd86750b9a 0x1ad411a801d0116 0x1b7c36e86f50032) (w 0xa000c0090002 0xf8c03e40038012 0x1dca00cc35d01ee 0x1afc07c890f0036)))) (q (q (q (w 0x163445285fb0032 0x15406e810d0b12 0x1ac57b87670e96 0x1dc428f80110ef6) (w 0x2400e8003000e 0x4c3b440198002 0x443bd8019002a 0x1dc43b580070a3e)) (q (w 0x4004801d0006 0x4c1c880008027 0x561cc86928027 0x1f6c50d83e915f5) (w 0x6c31280cb089a 0x1ac00080070022 0xfea00cc35d0012 0x22342e681b9037a))) (q (q (w 0x3742e285bf122e 0x60c0e98055044e 0x6420e86ef05de 0x5437186e90dae) (w 0x4437b8237003a 0x2437686e70a3e 0x1b7c36e8001000e 0x6e44bf40198026)) (q (w 0x12340d5401b846e 0x23b429e8673036e 0x18542eb88bf15be 0x85400d80490c3e) (w 0x8dc37486d704b2 0x1bdc00c86e51602 0x1b9c28f80110716 0x2437186df0dba))))) (q (q (q (q (w 0x4c00e80150dda 0x41c880070002 0x118c09f87128023 0xe542268a6d17ee) (w 0x119443e8b0d036e 0x4e00380090106 0x4c20c805b0015 0x1194041867b0632)) (q (w 0x2bdc3b58767000e 0x4008801d0012 0x22421080b68017 0x1da400f8053077e) (w 0xa3c306830d07e2 0x243b3846502aa 0x4e003800f0ef6 0x223408680730741))) (q (q (w 0x52c0da85b30ac6 0x4c20c833d15c2 0x2c3bd83990d3a 0x1db43b3876b15ee) (w 0x7402c80070e02 0xc00480010022 0x1c002800c8017 0x1d9c3b58037086a)) (q (w 0x24005801d0006 0xe440088001000e 0x5c00340038002 0x7c58b8088800b) (w 0x2aa005c465051e 0x10640c18ae10296 0x3637b82370dde 0xf6c23d800b0d69)))) (q (q (w 0xe4437b86e709b2 0x74002800d001e 0x1b740008011000e 0x1f3a002c0030dbe) (w 0x2e1cd803517be 0xddc458805d0dc9 0xa941a186650dce 0x8dc5f68673163e)) (q (w 0x740c1800b0dee 0x14017845309fa 0xc36e86df0dc6 0x400380090022) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h59 h80 h91 h95 h97 h107 h108 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2386730 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u95 (R u91 Z1368 91) 95),Z2379,Z3697⟩,⟨(R Z377 u16 16),(R Z1770 u43 43),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R Z694 u16 16),Z1997,Z2992,(R Z3987 u96 96)⟩,⟨Z1037,(R u108 (R u107 Z2198 107) 108),Z3451,Z4085⟩⟩,⟨⟨(R u1 Z103 1),(R Z1446 u96 96),(R Z2539 u97 97),Z3765⟩,⟨(R u65 Z449 65),(R u108 (R u98 Z1827 98) 108),Z2781,Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4010⟩,⟨(R u82 Z1107 82),(R u108 Z2269 108),Z3500,Z4112⟩⟩,⟨⟨(R u1 Z207 1),Z1512,(R u59 Z2614 59),Z3826⟩,⟨(R u91 Z541 91),Z1882,(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨(R u82 Z909 82),Z2056,Z3222,(R Z4029 u87 87)⟩,⟨Z1190,Z2329,Z3591,Z4138⟩⟩,⟨⟨Z289,(R u34 (R u1 Z1668 1) 34),Z2666,Z3868⟩,⟨Z622,(R u34 Z1924 34),(R u59 Z2926 59),(R Z3967 u79 79)⟩,⟨(R u18 Z973 18),(R u107 Z2106 107),Z3335,(R Z4063 u93 93)⟩,⟨(R Z1286 u93 93),Z2358,Z3639,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1381 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3735⟩,⟨Z402,(R u107 Z1789 107),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨Z722,(R (R Z2009 u111 111) u119 119),Z2998,Z3994⟩,⟨Z1046,(R u108 (R u107 Z2250 107) 108),Z3462,Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z471,(R u98 Z1837 98),Z2788,Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),Z2040,(R u59 Z3080 59),Z4014⟩,⟨(R u82 Z1120 82),Z2294,Z3521,Z4126⟩⟩,⟨⟨(R u65 Z227 65),Z1525,Z2636,Z3831⟩,⟨(R u107 (R u91 Z554 91) 107),Z1892,Z2901,Z3954⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,(R (R Z3226 u125 125) u128 128),(R Z4033 u87 87)⟩,⟨Z1200,Z2333,Z3602,Z4142⟩⟩,⟨⟨Z309,(R u34 (R Z1729 u2 2) 34),Z2680,Z3878⟩,⟨Z632,(R u98 Z1938 98),Z2946,(R Z3973 u79 79)⟩,⟨(R u18 Z984 18),(R u34 Z2122 34),Z3351,(R Z4069 u96 96)⟩,⟨(R u18 Z1297 18),Z2364,Z3651,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1406,(R u108 (R u80 Z2474 80) 108),Z3756⟩,⟨(R u1 Z420 1),(R Z1795 u97 97),Z2756,Z3917⟩,⟨(R u80 Z814 80),Z2014,Z3010,Z4000⟩,⟨Z1076,(R u108 (R u107 Z2255 107) 108),Z3467,Z4104⟩⟩,⟨⟨Z146,Z1501,(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨Z488,Z1866,Z2795,Z3938⟩,⟨(R u18 Z890 18),Z2044,(R u108 Z3117 108),(R (R Z4019 u87 87) u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3540,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1617,(R (R Z2645 u119 119) u123 123),Z3850⟩,⟨Z579,(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128),Z3958⟩,⟨(R Z941 u27 27),(R Z2088 u43 43),Z3317,(R Z4055 u93 93)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2339,Z3616,Z4147⟩⟩,⟨⟨Z317,(R u98 Z1739 98),Z2690,Z3896⟩,⟨Z638,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3399,(R Z4073 u96 96)⟩,⟨(R u18 Z1305 18),Z2369,Z3665,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1413,Z2512,Z3761⟩,⟨(R u1 Z426 1),(R u34 Z1803 34),Z2768,(R Z3922 u87 87)⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),Z2020,Z3017,Z4006⟩,⟨(R u18 Z1087 18),(R u108 (R u107 Z2259 107) 108),Z3493,Z4108⟩⟩,⟨⟨Z194,Z1506,(R u59 Z2602 59),Z3813⟩,⟨Z512,Z1875,Z2805,Z3942⟩,⟨(R u82 Z902 82),Z2051,(R (R Z3199 u61 61) u64 64),(R Z4025 u87 87)⟩,⟨Z1184,(R Z2324 u111 111),Z3560,Z4134⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2653,Z3857⟩,⟨(R (R Z591 u16 16) u44 44),(R u34 Z1910 34),(R u59 Z2914 59),(R Z3962 u79 79)⟩,⟨(R Z966 u87 87),Z2096,Z3323,(R Z4059 u93 93)⟩,⟨(R Z1259 u27 27),Z2344,Z3620,Z4151⟩⟩,⟨⟨Z333,Z1746,Z2700,(R Z3902 u93 93)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z1979 u47 47) u55 55),Z2966,(R Z3981 u87 87)⟩,⟨(R u82 Z1012 82),(R u108 (R u98 Z2157 98) 108),Z3434,(R Z4077 u96 96)⟩,⟨(R u82 Z1329 82),Z2375,Z3682,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u95 (R u91 Z1372 91) 95),Z2380,Z3703⟩,⟨(R Z378 u16 16),(R u107 Z1777 107),Z2732,Z3909⟩,⟨(R Z695 u16 16),(R (R Z2005 u111 111) u119 119),Z2994,(R Z3988 u96 96)⟩,⟨Z1038,(R u108 (R u107 Z2200 107) 108),Z3452,Z4088⟩⟩,⟨⟨(R u65 Z118 65),Z1453,Z2541,Z3767⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),Z2782,Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,Z3071,Z4011⟩,⟨(R u82 Z1109 82),(R u108 Z2275 108),Z3505,Z4113⟩⟩,⟨⟨(R u1 Z211 1),Z1513,Z2623,Z3827⟩,⟨(R u107 Z542 107),Z1886,(R (R Z2883 u55 55) u64 64),Z3949⟩,⟨(R u82 Z910 82),Z2057,Z3223,(R Z4030 u87 87)⟩,⟨Z1191,Z2330,Z3594,Z4139⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z2671,Z3873⟩,⟨Z628,(R u98 Z1932 98),(R u59 Z2927 59),(R Z3969 u79 79)⟩,⟨(R u18 Z974 18),Z2109,Z3337,(R Z4064 u93 93)⟩,⟨Z1288,Z2361,Z3641,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 (R u91 Z1384 91) 95),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3738⟩,⟨Z406,(R u107 Z1790 107),(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2010 u111 111) u119 119),Z3001,Z3997⟩,⟨Z1048,(R u108 (R u107 Z2252 107) 108),Z3463,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨Z472,(R u108 (R u98 Z1839 98) 108),Z2789,Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),Z2041,(R (R Z3097 u44 44) u64 64),Z4015⟩,⟨(R u82 Z1121 82),(R (R Z2297 u47 47) u61 61),Z3524,Z4127⟩⟩,⟨⟨(R u65 Z231 65),Z1545,(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u107 (R u91 Z558 91) 107),Z1893,Z2904,Z3955⟩,⟨Z917,Z2070,(R (R Z3227 u125 125) u128 128),(R (R Z4050 u93 93) u96 96)⟩,⟨Z1202,Z2335,Z3613,Z4144⟩⟩,⟨⟨Z310,(R u98 Z1735 98),Z2681,Z3879⟩,⟨Z633,(R u98 Z1942 98),Z2947,(R Z3974 u79 79)⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3372,(R Z4070 u96 96)⟩,⟨(R u18 Z1299 18),Z2365,Z3652,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1407,(R u80 Z2476 80),Z3758⟩,⟨(R u1 Z421 1),Z1799,Z2757,(R Z3919 u79 79)⟩,⟨(R u80 Z816 80),Z2016,Z3013,Z4003⟩,⟨(R u18 Z1077 18),(R u108 (R u107 Z2256 107) 108),Z3488,Z4105⟩⟩,⟨⟨Z150,Z1502,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z491,Z1867,Z2799,Z3939⟩,⟨(R u18 Z891 18),Z2045,(R (R Z3119 u123 123) u128 128),(R Z4020 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2311,Z3542,Z4131⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3852⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128),Z3959⟩,⟨(R u91 Z951 91),(R u107 Z2091 107),Z3318,(R Z4056 u93 93)⟩,⟨Z1235,Z2341,Z3617,Z4148⟩⟩,⟨⟨Z318,(R u98 Z1740 98),Z2691,(R Z3897 u79 79)⟩,⟨Z643,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3417,(R Z4074 u96 96)⟩,⟨(R u82 Z1319 82),Z2370,Z3668,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1418 u27 27),Z2525,Z3762⟩,⟨(R u65 Z441 65),(R u34 Z1811 34),Z2776,(R Z3924 u93 93)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u96 96),Z2021,(R u63 (R u59 Z3019 59) 63),Z4007⟩,⟨(R u18 Z1089 18),(R u108 Z2261 108),Z3495,Z4109⟩⟩,⟨⟨(R u1 Z199 1),Z1507,(R u59 Z2603 59),Z3814⟩,⟨Z513,Z1877,Z2859,(R Z3943 u87 87)⟩,⟨(R u82 Z903 82),Z2052,(R (R Z3200 u61 61) u64 64),(R Z4026 u87 87)⟩,⟨Z1186,(R (R Z2325 u111 111) u125 125),Z3561,Z4135⟩⟩,⟨⟨Z275,(R (R Z1632 u16 16) u64 64),Z2654,Z3860⟩,⟨(R u108 (R u80 Z610 80) 108),(R u34 Z1916 34),(R u59 Z2915 59),(R (R Z3963 u79 79) u87 87)⟩,⟨Z970,Z2100,Z3325,(R Z4060 u93 93)⟩,⟨(R u91 Z1264 91),Z2345,Z3632,Z4152⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1752,(R (R Z2721 u55 55) u61 61),(R Z3903 u96 96)⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z1982 u47 47) u55 55),Z2972,(R Z3982 u87 87)⟩,⟨Z1023,(R u108 (R u98 Z2158 98) 108),Z3439,(R Z4078 u96 96)⟩,⟨(R u82 Z1332 82),Z2376,Z3684,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 (R u91 Z1378 91) 95),Z2381,Z3706⟩,⟨(R u80 Z387 80),Z1778,(R (R Z2747 u119 119) u125 125),Z3911⟩,⟨(R u80 Z700 80),(R Z2006 u111 111),Z2995,Z3991⟩,⟨Z1043,(R u108 (R u107 Z2205 107) 108),Z3458,Z4091⟩⟩,⟨⟨(R u65 Z125 65),Z1455,(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R u65 Z452 65),(R u98 Z1829 98),Z2783,Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,(R u59 Z3073 59),Z4012⟩,⟨(R u82 Z1113 82),Z2276,Z3517,Z4124⟩⟩,⟨⟨(R u1 Z212 1),Z1515,Z2624,Z3829⟩,⟨(R u107 Z547 107),Z1887,(R (R Z2884 u55 55) u64 64),Z3951⟩,⟨(R u82 Z912 82),Z2059,(R (R Z3224 u125 125) u128 128),(R Z4031 u87 87)⟩,⟨Z1192,Z2331,Z3595,Z4140⟩⟩,⟨⟨Z307,(R u34 Z1719 34),Z2678,Z3874⟩,⟨Z630,(R u98 Z1936 98),(R u59 Z2928 59),(R Z3971 u79 79)⟩,⟨(R u18 Z981 18),(R Z2115 u97 97),Z3339,(R Z4065 u96 96)⟩,⟨(R u18 Z1290 18),Z2362,Z3642,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u91 Z1391 91) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3739⟩,⟨(R u1 Z415 1),Z1791,Z2753,Z3915⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2011,Z3003,Z3998⟩,⟨Z1059,(R u108 (R u107 Z2253 107) 108),Z3464,Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R Z484 u2 2),(R u98 Z1841 98),Z2793,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,(R u108 Z3111 108),Z4016⟩,⟨Z1132,(R (R Z2299 u47 47) u61 61),Z3536,Z4128⟩⟩,⟨⟨(R u65 Z232 65),Z1546,(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z565,Z1894,(R (R Z2906 u119 119) u128 128),Z3956⟩,⟨Z924,Z2071,(R Z3228 u125 125),(R Z4051 u93 93)⟩,⟨Z1224,Z2336,Z3614,Z4145⟩⟩,⟨⟨Z314,(R u98 Z1736 98),Z2682,Z3881⟩,⟨Z634,(R u98 Z1943 98),Z2958,(R Z3975 u79 79)⟩,⟨(R u82 Z997 82),(R u34 Z2135 34),Z3395,(R Z4071 u96 96)⟩,⟨(R u18 Z1302 18),Z2367,Z3654,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1411,(R u108 (R u80 Z2479 80) 108),Z3759⟩,⟨(R u1 Z423 1),(R u34 Z1800 34),Z2762,Z3920⟩,⟨(R u80 Z818 80),Z2017,Z3015,Z4004⟩,⟨(R u18 Z1081 18),(R u108 (R u107 Z2257 107) 108),Z3489,Z4106⟩⟩,⟨⟨(R Z164 u2 2),Z1503,Z2594,Z3808⟩,⟨(R Z509 u66 66),Z1868,Z2802,(R Z3940 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2046,Z3177,(R Z4022 u87 87)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2320,Z3543,Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2647,Z3854⟩,⟨(R (R Z588 u16 16) u44 44),(R Z1903 u97 97),(R Z2911 u128 128),Z3960⟩,⟨(R u91 Z952 91),(R u107 Z2093 107),Z3319,(R Z4057 u93 93)⟩,⟨Z1242,Z2342,Z3618,Z4149⟩⟩,⟨⟨Z320,(R u98 Z1742 98),Z2697,Z3899⟩,⟨Z651,Z1955,(R (R Z2964 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3427,(R Z4075 u96 96)⟩,⟨(R u82 Z1323 82),Z2371,Z3670,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u91 Z1424 91),(R Z2537 u97 97),Z3763⟩,⟨(R u65 Z443 65),(R Z1824 u44 44),Z2778,(R Z3925 u96 96)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u96 96),Z2025,(R u63 (R u59 Z3023 59) 63),Z4008⟩,⟨(R u18 Z1094 18),(R u108 Z2265 108),Z3496,Z4110⟩⟩,⟨⟨(R u1 Z205 1),Z1509,(R u59 Z2608 59),Z3817⟩,⟨Z517,Z1880,Z2871,(R Z3945 u93 93)⟩,⟨(R u82 Z906 82),Z2053,(R (R Z3201 u61 61) u64 64),(R Z4027 u87 87)⟩,⟨Z1187,(R (R Z2326 u111 111) u125 125),Z3582,Z4136⟩⟩,⟨⟨Z277,(R u34 (R u1 Z1663 1) 34),Z2664,Z3861⟩,⟨Z618,(R u34 Z1917 34),(R u59 Z2916 59),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u18 Z971 18),(R u107 Z2102 107),Z3327,(R Z4061 u93 93)⟩,⟨(R u91 Z1265 91),Z2356,Z3633,Z4153⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z1753,(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R (R Z668 u79 79) u93 93),(R (R Z1983 u47 47) u55 55),Z2978,(R Z3985 u93 93)⟩,⟨Z1025,(R u98 Z2160 98),Z3445,Z4079⟩,⟨(R u82 Z1334 82),Z2377,Z3686,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 (R u91 Z1379 91) 95),Z2435,Z3733⟩,⟨(R u80 Z399 80),(R u107 Z1780 107),(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u80 Z711 80),(R (R Z2008 u111 111) u119 119),Z2997,Z3993⟩,⟨Z1044,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3460,Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z455,(R u108 (R u98 Z1836 98) 108),Z2787,Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),Z2039,(R u59 Z3075 59),Z4013⟩,⟨(R u82 Z1115 82),Z2283,Z3519,Z4125⟩⟩,⟨⟨(R u65 Z226 65),Z1516,Z2630,Z3830⟩,⟨(R u107 (R u91 Z548 91) 107),Z1888,Z2897,Z3952⟩,⟨(R u82 Z914 82),Z2063,(R (R Z3225 u125 125) u128 128),(R Z4032 u87 87)⟩,⟨Z1197,Z2332,Z3596,Z4141⟩⟩,⟨⟨Z308,(R u34 Z1720 34),Z2679,Z3875⟩,⟨Z631,(R u98 Z1937 98),Z2932,(R Z3972 u79 79)⟩,⟨(R u18 Z983 18),Z2117,Z3341,(R Z4067 u96 96)⟩,⟨(R u18 Z1293 18),Z2363,Z3644,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1394,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3741⟩,⟨(R u1 Z417 1),(R u107 Z1792 107),Z2755,Z3916⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2013,Z3004,Z3999⟩,⟨(R (R Z1070 u87 87) u93 93),(R u108 (R u107 Z2254 107) 108),Z3465,Z4101⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z486,Z1852,Z2794,Z3937⟩,⟨(R u18 Z887 18),Z2043,(R u108 Z3113 108),(R (R Z4018 u87 87) u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3538,Z4129⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1547 u93 93) u96 96),(R Z2644 u123 123),Z3849⟩,⟨Z573,Z1898,(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨Z936,Z2083,(R Z3229 u128 128),(R Z4053 u93 93)⟩,⟨Z1227,Z2338,Z3615,Z4146⟩⟩,⟨⟨Z315,(R u98 Z1737 98),Z2683,Z3895⟩,⟨Z637,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2145 98) 108),Z3397,(R Z4072 u96 96)⟩,⟨(R u18 Z1303 18),Z2368,Z3661,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1412,Z2488,Z3760⟩,⟨(R u1 Z424 1),(R u34 Z1802 34),Z2767,Z3921⟩,⟨(R u80 Z821 80),Z2019,Z3016,Z4005⟩,⟨(R u18 Z1083 18),(R u108 (R u107 Z2258 107) 108),Z3491,Z4107⟩⟩,⟨⟨(R Z191 u66 66),Z1504,(R u59 Z2596 59),Z3809⟩,⟨(R Z511 u66 66),Z1874,Z2804,Z3941⟩,⟨(R u82 Z901 82),Z2047,(R (R Z3198 u61 61) u64 64),(R Z4024 u87 87)⟩,⟨Z1182,(R (R Z2323 u111 111) u125 125),Z3553,Z4133⟩⟩,⟨⟨Z244,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2652,Z3856⟩,⟨(R (R Z590 u16 16) u44 44),Z1905,Z2912,(R Z3961 u79 79)⟩,⟨(R u91 Z963 91),(R u107 Z2094 107),Z3321,(R Z4058 u93 93)⟩,⟨Z1254,Z2343,Z3619,Z4150⟩⟩,⟨⟨Z330,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2699,(R Z3900 u87 87)⟩,⟨Z653,Z1958,Z2965,(R Z3980 u79 79)⟩,⟨(R u82 Z1011 82),(R u108 (R u98 Z2154 98) 108),Z3432,(R Z4076 u96 96)⟩,⟨(R u82 Z1325 82),Z2374,Z3680,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u91 Z1429 91),(R Z2538 u97 97),Z3764⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z2779,Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),Z2026,(R u63 (R u59 Z3029 59) 63),Z4009⟩,⟨(R u82 Z1103 82),(R u108 Z2266 108),Z3498,Z4111⟩⟩,⟨⟨(R u1 Z206 1),Z1510,(R u59 Z2609 59),Z3823⟩,⟨(R (R Z536 u27 27) u43 43),Z1881,(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨(R u82 Z907 82),Z2054,Z3220,(R Z4028 u87 87)⟩,⟨Z1189,(R (R Z2328 u111 111) u125 125),Z3589,Z4137⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1666 1) 34),Z2665,Z3866⟩,⟨Z621,(R u34 Z1922 34),Z2922,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 Z972 18),(R u107 Z2103 107),Z3328,(R Z4062 u93 93)⟩,⟨(R u91 Z1277 91),Z2357,Z3635,Z4154⟩⟩,⟨⟨Z353,Z1765,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z1984 u47 47) u55 55),Z2989,(R Z3986 u93 93)⟩,⟨Z1032,(R u98 Z2163 98),Z3446,Z4083⟩,⟨Z1337,Z2378,Z3688,Z1337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
