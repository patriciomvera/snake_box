import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2539076 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 4094009387) (lf 5436465169) (lf 3293453)) (node (lf 114910844690577) (lf 102266796671155) (lf 5973401685) (lf 3547567)) (node (lf 14698127515) (lf 35738222026781) (lf 1941733) (lf 3408241)) (node (lf 368681) (lf 14027399367) (lf 7852679219) (lf 113260167282716))) (node (node (node (lf 9740205152083657170950) (lf 16241279040) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992653) (lf 63228026216531) (lf 3490077)) (node (lf 82814444134824463330082835) (lf 12685090997) (lf 121510733439179) (lf 3293515)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 1044962122311188646) (lf 3187075)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 68727329415221) (lf 117658348077086))) (node (node (node (lf 10537279629) (lf 133054732320846) (lf 10537279629) (lf 10537279629)) (lf 96768768688270) (lf 5704933397) (lf 3309863)) (node (lf 30238650327047) (lf 828762948696850582) (lf 6241755165) (lf 3391835)) (node (lf 87971601760398) (lf 1745097) (lf 58830516477995) (lf 9664225296)) (node (lf 7046897705) (lf 7315497035) (lf 16443449529) (lf 15435874339))) (node (node (node (lf 13892722831) (lf 15436914790) (lf 13892722831) (lf 13892722831)) (lf 97318457409704) (lf 5973401683) (lf 3522871)) (node (lf 84628054252200188107194376) (lf 1414163272303001642) (lf 1859683) (lf 3342691)) (node (lf 2214830097) (lf 127007486189767) (lf 7315742765) (lf 548888)) (node (lf 10994520702001000833058) (lf 1695823) (lf 3293443) (lf 11677958190)))) (node (node (node (node (lf 1006706695) (lf 126456320278586) (lf 1006706695) (lf 1006706695)) (lf 3288702989) (lf 663569) (lf 3490065)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 5973286937) (lf 3260741)) (node (lf 120409073901723) (lf 68723570860061) (lf 57731273482279) (lf 3506545)) (node (lf 1482921) (lf 14564335817) (lf 7718199347) (lf 15369207836))) (node (node (node (lf 1269901) (lf 14630469699) (lf 1269901) (lf 1269901)) (lf 1433647) (lf 120410953392339) (lf 3440927)) (node (lf 10182981059645284720658) (lf 3825655859) (lf 120960977617050) (lf 3457359)) (node (lf 8117414157133615890572) (lf 1441187618644951072) (lf 7047274569) (lf 3416479)) (node (lf 100067236446375) (lf 13893214411) (lf 1103514964915290292) (lf 126454441230366))) (node (node (node (lf 112710479126669) (lf 15369683030) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 6241820693) (lf 3309867)) (node (lf 118209782210711) (lf 35737953558581) (lf 121510733389981) (lf 3244381)) (node (lf 18144022470673) (lf 1876181) (lf 1630361895557480490) (lf 15369109520)) (node (lf 11342766217) (lf 7315628109) (lf 15638143161) (lf 100067235512366))) (node (node (node (lf 11745353871) (lf 16242221170) (lf 11745353871) (lf 11745353871)) (lf 1466419) (lf 5839151127) (lf 3473723)) (node (lf 50029859676187) (lf 103916399648939) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 4362346521) (lf 126457663258823) (lf 130307900154029) (lf 827416)) (node (lf 11745468587) (lf 1504246261309030414) (lf 3514795) (lf 113261912113206)))) (node (node (node (node (lf 2617368583) (lf 548928) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 114912791199888) (lf 3326229)) (node (lf 1812111379) (lf 3825639445) (lf 119311374647496) (lf 3211591)) (node (lf 51131384569883) (lf 68723839311901) (lf 6913024039) (lf 3342709)) (node (lf 1876149) (lf 14564270217) (lf 133605898215603) (lf 10469998620))) (node (node (node (lf 1400975) (lf 16241279043) (lf 1400975) (lf 1400975)) (lf 1360113478899417102) (lf 119861130461395) (lf 3178789)) (node (lf 17044108140563) (lf 3691307031) (lf 6241869909) (lf 3277139)) (node (lf 1288047087694594070) (lf 811075) (lf 15638257865) (lf 3383707)) (node (lf 3288670247) (lf 129207314800843) (lf 843863) (lf 11677319203))) (node (node (node (lf 43432789811215) (lf 14362312790) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 16443416787) (lf 3440943)) (node (lf 48929945346057) (lf 35737953443865) (lf 121510263619740) (lf 3440993)) (node (lf 35736342749209) (lf 56630151028807) (lf 129758144512202) (lf 9664692240)) (node (lf 15637815465) (lf 13758980237) (lf 1711436585663037500) (lf 113261375242286))) (node (node (node (lf 927837191354318991) (lf 133056342933606) (lf 927837191354318991) (lf 927837191354318991)) (lf 63225878470707) (lf 119311441748119) (lf 3326269)) (node (lf 50029859659795) (lf 846779546229620890) (lf 133056612303075) (lf 3441003)) (node (lf 10805821584) (lf 7047028807) (lf 7047094321) (lf 1015832)) (node (lf 15772000427) (lf 114363102478478) (lf 3178761) (lf 15369420854)))) (node (node (node (node (lf 79187223900077411688054791) (lf 827456) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218155) (lf 50033618231379) (lf 3424537)) (node (lf 5570224147) (lf 12416622771) (lf 1558296054712647754) (lf 3424585)) (node (lf 121508719730843) (lf 103916332548268) (lf 128108608643239) (lf 3277175)) (node (lf 56628003282983) (lf 58829174317131) (lf 1099011914909499570) (lf 102265185058846))) (node (node (node (lf 1663147) (lf 13825253454) (lf 1663147) (lf 1663147)) (lf 97318524510351) (lf 1744981) (lf 3309861)) (node (lf 47830836387863) (lf 101717107859607) (lf 68725718605853) (lf 3473751)) (node (lf 88521357615247) (lf 630857) (lf 1925227) (lf 95667175669776)) (node (lf 3825606697) (lf 1053962173398221003) (lf 2007273) (lf 548899))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 4362477609) (lf 16443482325) (lf 3162419)) (node (lf 84626873552489231146975240) (lf 101717040857256) (lf 193520221224992) (lf 3539297)) (node (lf 4362346527) (lf 98530627489893313900199942) (lf 129207784521898) (lf 11677319192)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 3187075) (lf 15369355310))) (node (node (node (lf 82209907429036952849055752) (lf 16241361010) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816619602099) (lf 118761685926038) (lf 3440961)) (node (lf 10671595675) (lf 102816283967642) (lf 893029) (lf 3244397)) (node (lf 417827) (lf 7047159881) (lf 202317119488048) (lf 100066027552796)) (node (lf 15772115115) (lf 5436465229) (lf 3326217) (lf 12214829110))))) (node (node (node (node (node (lf 286727) (lf 119859250413626) (lf 286727) (lf 286727)) (lf 3020251149) (lf 5436465169) (lf 3326221)) (node (lf 6493974569610265067656) (lf 133053122248883) (lf 5973401673) (lf 3178821)) (node (lf 120409073885339) (lf 68723839311931) (lf 2007269) (lf 3441009)) (node (lf 434217) (lf 14564270279) (lf 64329148424243) (lf 117658213859356))) (node (node (node (lf 13422952585) (lf 1015872) (lf 13422952585) (lf 13422952585)) (lf 15906349229) (lf 50033618214931) (lf 3522845)) (node (lf 29138736029715) (lf 12416622741) (lf 121510733373595) (lf 3342667)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 127558852591782) (lf 3219847)) (node (lf 127005338443943) (lf 12175328519691929477186) (lf 13724904574675183108148) (lf 119857371365406))) (node (node (node (lf 11611021453) (lf 13825441870) (lf 11611021453) (lf 11611021453)) (lf 96768768655502) (lf 6241853525) (lf 3162411)) (node (lf 47830836371463) (lf 101167352037526) (lf 8389369885) (lf 3473755)) (node (lf 87421510402190) (lf 1876169) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 7046766601) (lf 6241787981) (lf 1908953) (lf 15704342563))) (node (node (node (lf 96217938927759) (lf 15704342629) (lf 96217938927759) (lf 96217938927759)) (lf 97318457409680) (lf 5973401671) (lf 3211577)) (node (lf 1269787) (lf 1414163272303001626) (lf 63229100089443) (lf 3359079)) (node (lf 4362346525) (lf 127008023060679) (lf 8389501005) (lf 13825064984)) (node (lf 10994736874783114616866) (lf 43435743043599) (lf 3326211) (lf 102266795671606)))) (node (node (node (node (lf 1543577607) (lf 128655343566906) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 114912858316945) (lf 3522833)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 12691760790363645214744) (lf 3293509)) (node (lf 14698373275) (lf 68723839311925) (lf 7047274567) (lf 3539313)) (node (lf 1876137) (lf 15638077641) (lf 134706483716307) (lf 126454307012636))) (node (node (node (lf 1400973) (lf 1876035) (lf 1400973) (lf 1400973)) (lf 26941189349391) (lf 133605092925651) (lf 3473695)) (node (lf 10182981059645553156114) (lf 3825655847) (lf 120960977551514) (lf 3490127)) (node (lf 1302559) (lf 581699) (lf 7047274537) (lf 3473789)) (node (lf 126455515512999) (lf 129207314784459) (lf 942183) (lf 128653464518686))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 7852433429) (lf 3326251)) (node (lf 12215107735) (lf 35737953558569) (lf 121510666338508) (lf 3318163)) (node (lf 35736342749213) (lf 125358554317000) (lf 130307900334283) (lf 126453501706256)) (node (lf 15637749927) (lf 14027432139) (lf 134155989614776) (lf 102266258800686))) (node (node (node (lf 13892837519) (lf 1015909) (lf 13892837519) (lf 13892837519)) (lf 32439284441139) (lf 5839052823) (lf 3506491)) (node (lf 32437539397651) (lf 103916399648923) (lf 133606435250403) (lf 3342697)) (node (lf 4362346513) (lf 126458200129735) (lf 130307833233580) (lf 15435874328)) (node (lf 129204361732267) (lf 1504245711217672206) (lf 3547567) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 13825065024) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 114912791167120) (lf 3211543)) (node (lf 5570207763) (lf 7852204085) (lf 1794139) (lf 3260743)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 6912794663) (lf 3162487)) (node (lf 125356406571176) (lf 15638012041) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 1663119) (lf 1015875) (lf 1663119) (lf 1663119)) (lf 1360113478899384334) (lf 133055269994707) (lf 3195173)) (node (lf 47830433718291) (lf 11437233557518980268054) (lf 6241869901) (lf 3342675)) (node (lf 1288047087694594062) (lf 598083) (lf 15638257833) (lf 9663873040)) (node (lf 3825541159) (lf 14698537163) (lf 843831) (lf 12214255651))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 4362477615) (lf 14295916693) (lf 3457327)) (node (lf 48932092846103) (lf 11511025036863824265240) (lf 6241787937) (lf 3473761)) (node (lf 2214846489) (lf 43435608825863) (lf 129758144512170) (lf 10469212184)) (node (lf 12416524425) (lf 14832771277) (lf 1711436585662906428) (lf 117659421818926))) (node (node (node (lf 1187857) (lf 15436054630) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 119311441649815) (lf 3350935)) (node (lf 50031738740763) (lf 103366643826858) (lf 1876069) (lf 3457387)) (node (lf 10805805200) (lf 4899528713) (lf 202317388120144) (lf 86871887822876)) (node (lf 12550791339) (lf 114363102445710) (lf 3211529) (lf 126456051843126)))) (node (node (node (node (lf 40133852209159) (lf 1876032) (lf 40133852209159) (lf 40133852209159)) (lf 12685025453) (lf 47834460741651) (lf 3522841)) (node (lf 3422773267) (lf 12685058227) (lf 1558296054712647706) (lf 3162443)) (node (lf 121508719763613) (lf 103915929829532) (lf 127008828350631) (lf 3309943)) (node (lf 56628003266567) (lf 58829979623499) (lf 133605831098546) (lf 10603724830))) (node (node (node (lf 909820593553129612) (lf 15369617486) (lf 909820593553129612) (lf 909820593553129612)) (lf 97318524477583) (lf 5973385299) (lf 3326245)) (node (lf 47830433718279) (lf 100617327796375) (lf 8389369941) (lf 3539287)) (node (lf 720663361889681550) (lf 696393) (lf 59930565173323) (lf 100065222246416)) (node (lf 3288670217) (lf 1679437) (lf 2007257) (lf 13825064995))) (node (node (node (lf 9961593097067841052678) (lf 133055537627226) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4362477585) (lf 14832803989) (lf 3277107)) (node (lf 84628054144109948558278664) (lf 1531963) (lf 193520221159456) (lf 3162467)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 1941613) (lf 12214255640)) (node (lf 1400875) (lf 14832738445) (lf 3195139) (lf 126455514972206))) (node (node (lf 88520417992841) (lf 133602945179827) (lf 118761685827734) (lf 3473729)) (node (lf 102815008792731) (lf 1548349) (lf 958565) (lf 3342701)) (node (lf 811043) (lf 5973286921) (lf 1990771) (lf 102265050841116)) (node (lf 1053944579064430763) (lf 5436465229) (lf 3178765) (lf 12482773050))))) (node (node (node (node (node (lf 548871) (lf 12483076154) (lf 548871) (lf 548871)) (lf 7315234859) (lf 663629) (lf 3293455)) (node (lf 7674566190327676371080) (lf 133053390684339) (lf 5973401625) (lf 3195205)) (node (lf 12550660251) (lf 68723570860085) (lf 1892455) (lf 3457393)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 7718330451) (lf 119857237147676))) (node (node (node (lf 13423149193) (lf 13825065027) (lf 13423149193) (lf 13423149193)) (lf 15906218125) (lf 63228026183699) (lf 3359007)) (node (lf 46730922074131) (lf 16443220149) (lf 120960977617098) (lf 3359055)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 127008761233574) (lf 3375485)) (node (lf 127005875314855) (lf 120410416455883) (lf 16443662549) (lf 10604027934))) (node (node (node (lf 13758505101) (lf 119861129461846) (lf 13758505101) (lf 13758505101)) (lf 96218677297294) (lf 7852466261) (lf 3195179)) (node (lf 47832447049751) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 1318945) (lf 1745101) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 11879653543) (lf 7315529805) (lf 1908921) (lf 16241279011))) (node (node (node (lf 113810124972175) (lf 15705350250) (lf 113810124972175) (lf 113810124972175)) (lf 97318457376912) (lf 5973401623) (lf 3359035)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3178857)) (node (lf 35736342700049) (lf 127008023109831) (lf 8389500973) (lf 14362001432)) (node (lf 10994736881380184383522) (lf 1504246261309063238) (lf 3350935) (lf 12214337590)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 114912858284177) (lf 3424531)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 14564384981) (lf 3342661)) (node (lf 1286173) (lf 35738221912093) (lf 7047274535) (lf 3277173)) (node (lf 1482925) (lf 14027399305) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 1663117) (lf 15435874371) (lf 1663117) (lf 1663117)) (lf 26941189316623) (lf 133605361361107) (lf 3490079)) (node (lf 14228553877) (lf 3825655831) (lf 120410617757850) (lf 3539279)) (node (lf 18144022454287) (lf 614467) (lf 7047028777) (lf 3506557)) (node (lf 126456052383911) (lf 14698520779) (lf 942167) (lf 133051511095326))) (node (node (node (lf 25839664226311) (lf 128657222615126) (lf 25839664226311) (lf 25839664226311)) (lf 35737416622121) (lf 14564368595) (lf 3359023)) (node (lf 14362591383) (lf 35737953558553) (lf 121510666338460) (lf 3375457)) (node (lf 2214846493) (lf 1630279) (lf 130307900334251) (lf 128652524994576)) (node (lf 12416589993) (lf 14832738507) (lf 68726792364093) (lf 11677466670))) (node (node (node (lf 13892968591) (lf 1876092) (lf 13892968591) (lf 13892968591)) (lf 63225878454323) (lf 12617969311018801217558) (lf 3522875)) (node (lf 50031738724379) (lf 103916399583387) (lf 128658297356515) (lf 3359083)) (node (lf 88521357631633) (lf 1646665) (lf 130307430383788) (lf 15704342552)) (node (lf 12550774955) (lf 114363102478534) (lf 3383707) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 14362001472) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 114912656949392) (lf 3277079)) (node (lf 1812127763) (lf 4094074901) (lf 51133398212635) (lf 3293511)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 13208337187768711561254) (lf 3211639)) (node (lf 1368103) (lf 1663051) (lf 134156727894194) (lf 95668115193886))) (node (node (node (lf 1400987) (lf 117661569302606) (lf 1400987) (lf 1400987)) (lf 1360112928808026126) (lf 133055538430163) (lf 3227941)) (node (lf 17044108140551) (lf 101717107957927) (lf 8389369947) (lf 3359063)) (node (lf 1288047087694561294) (lf 630851) (lf 15638012073) (lf 85771570872336)) (node (lf 2751782921) (lf 15772278987) (lf 712759) (lf 12482723875))) (node (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 3288719377) (lf 14832836821) (lf 3506479)) (node (lf 48932092846101) (lf 12416639157) (lf 5973352481) (lf 3490145)) (node (lf 35736342749201) (lf 47834057990151) (lf 129758144315562) (lf 10603446296)) (node (lf 15637881001) (lf 15906513101) (lf 1711436585126035516) (lf 119858445107246))) (node (node (node (lf 82209907429036952849072140) (lf 133056611369066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3375425)) (node (lf 50031738707987) (lf 103366643826842) (lf 827491) (lf 3506539)) (node (lf 319523) (lf 5973352521) (lf 202317388120112) (lf 10469269532)) (node (lf 129205167055019) (lf 113813011087502) (lf 3227913) (lf 128655075131446)))) (node (node (node (node (lf 40133852274697) (lf 15435874368) (lf 40133852274697) (lf 40133852274697)) (lf 11879686285) (lf 63228026200147) (lf 3277083)) (node (lf 5570256915) (lf 12148170901) (lf 1558296054712582170) (lf 3195211)) (node (lf 121508719730829) (lf 35738222010417) (lf 127558852821190) (lf 3342711)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 2007157) (lf 10603749406))) (node (node (node (lf 1155085) (lf 126457662455886) (lf 1155085) (lf 1155085)) (lf 96218744414351) (lf 6241820755) (lf 3162407)) (node (lf 47832447000599) (lf 101167352135846) (lf 6241820701) (lf 3211609)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 59930565173291) (lf 102264245534736)) (node (lf 7046832169) (lf 5436448843) (lf 2007225) (lf 14362001443))) (node (node (node (lf 10671497359) (lf 14630748250) (lf 10671497359) (lf 10671497359)) (lf 97318524526737) (lf 16443416725) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 33539064487963) (lf 193519952724000) (lf 3195235)) (node (lf 2214830105) (lf 98531217821732469624815622) (lf 8389501035) (lf 12482723864)) (node (lf 58827026571307) (lf 15906480269) (lf 3227907) (lf 128654538260526))) (node (node (lf 97317584773263) (lf 133603213615283) (lf 118211594469526) (lf 3506497)) (node (lf 120407194837147) (lf 35738222026805) (lf 1876195) (lf 3285391)) (node (lf 368675) (lf 7047028745) (lf 7852679267) (lf 10469507100)) (node (lf 1417261) (lf 5436465225) (lf 3195149) (lf 12482797626))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15369453626) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4094042157) (lf 663625) (lf 3457297)) (node (lf 7674638247921714299016) (lf 1482805) (lf 5973385241) (lf 3227973)) (node (lf 14698143899) (lf 68723570860077) (lf 7047274595) (lf 3482023)) (node (lf 1417385) (lf 13490512009) (lf 7718330419) (lf 10469810204))) (node (node (node (lf 1171597) (lf 14362001475) (lf 1171597) (lf 1171597)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3408159)) (node (lf 46732801155093) (lf 1499191) (lf 990912328639266970) (lf 3408207)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 1908841) (lf 3391869)) (node (lf 127005875364007) (lf 129206509478091) (lf 16443662517) (lf 15369224222))) (node (node (node (lf 13758603405) (lf 14362124374) (lf 13758603405) (lf 13758603405)) (lf 1450033) (lf 5973385237) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 1515577) (lf 121510733455517) (lf 3539291)) (node (lf 18144022470681) (lf 1876173) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 12416524455) (lf 5436448781) (lf 1777849) (lf 1015843))) (node (node (node (lf 113811198713999) (lf 16241279077) (lf 113811198713999) (lf 113811198713999)) (lf 97318323159184) (lf 5839151175) (lf 3391803)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 2214797329) (lf 117661570236615) (lf 110016824868412175078228012) (lf 14630469656)) (node (lf 102816082665643) (lf 1504246261309063182) (lf 3482023) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 12483264570) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 114912791199944) (lf 3277077)) (node (lf 1543675923) (lf 4094107701) (lf 14564384969) (lf 3162439)) (node (lf 51129237069837) (lf 68723839311917) (lf 6913024071) (lf 3309941)) (node (lf 1876141) (lf 15638143177) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 1269903) (lf 15704342595) (lf 1269903) (lf 1269903)) (lf 1360113478899417126) (lf 133605361377491) (lf 3522847)) (node (lf 1237015) (lf 3691405351) (lf 1810525) (lf 3162451)) (node (lf 17044242358287) (lf 680003) (lf 13282128667113555558440) (lf 3539325)) (node (lf 1384489) (lf 15772262603) (lf 942135) (lf 10604216350))) (node (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 14832804051) (lf 3408175)) (node (lf 14362787991) (lf 35737953542169) (lf 121510666272924) (lf 3408225)) (node (lf 18144022437905) (lf 47834058006599) (lf 129207851638955) (lf 133050571571216)) (node (lf 11879653513) (lf 15906480331) (lf 1711436585663037532) (lf 11677491246))) (node (node (node (lf 113811198828687) (lf 128658296356966) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 119311441748167) (lf 3277117)) (node (lf 32437673615379) (lf 102816351084699) (lf 133056343867619) (lf 3391851)) (node (lf 10805821596) (lf 5973286983) (lf 7315529777) (lf 16241279000)) (node (lf 129205167038635) (lf 936862535504150670) (lf 3424519) (lf 12214640694)))) (node (node (node (node (lf 4764917767) (lf 14630469696) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 1728595) (lf 3375385)) (node (lf 3422740499) (lf 7852236853) (lf 50033349713947) (lf 3342663)) (node (lf 121506840682651) (lf 103916399599773) (lf 128108608643271) (lf 3252619)) (node (lf 30239724216359) (lf 50033081294923) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 1663131) (lf 119860592590926) (lf 1663131) (lf 1663131)) (lf 97318524510375) (lf 133055538446547) (lf 3260709)) (node (lf 30238650343447) (lf 101717107957911) (lf 6241869853) (lf 3424599)) (node (lf 1288046537603203086) (lf 696387) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 7046766631) (lf 15772377291) (lf 1684408939645157430) (lf 524323))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 4362477613) (lf 16443449557) (lf 3522863)) (node (lf 48932092846089) (lf 12416639145) (lf 193520221225040) (lf 3514795)) (node (lf 2214846481) (lf 56630151012359) (lf 1062978719843958954) (lf 286744)) (node (lf 15637749897) (lf 14027432077) (lf 3162371) (lf 11677769774))) (node (node (node (lf 82209907429036952849072136) (lf 15704490090) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3408193)) (node (lf 10404369013426366930962) (lf 103366643761306) (lf 860261) (lf 3539307)) (node (lf 352291) (lf 7047094345) (lf 202317387923504) (lf 95667980976156)) (node (lf 15772016811) (lf 1712209) (lf 3293449) (lf 133053121708086)))) (node (node (node (node (lf 9740205152083120300038) (lf 15704342592) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906250925) (lf 50033483997203) (lf 3375389)) (node (lf 5570453523) (lf 16443154611) (lf 1558295504352788506) (lf 3244363)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 127558852821158) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 68727329415253) (lf 113260301500446))) (node (node (node (lf 1207006484530167821) (lf 128656685744206) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 96768768688294) (lf 7852433491) (lf 3211559)) (node (lf 47830836371475) (lf 101167352135830) (lf 8389369933) (lf 3359067)) (node (lf 87971601793166) (lf 1679561) (lf 59930564976683) (lf 9664200720)) (node (lf 3825541129) (lf 6241755211) (lf 16443580633) (lf 14630469667))) (node (node (node (lf 11745239183) (lf 15435874405) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 1761367) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 33539064422427) (lf 1585317652275527712) (lf 3309923)) (node (lf 35736342732817) (lf 118211393167559) (lf 7315742797) (lf 524312)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 3260675) (lf 133052584837166))) (node (node (lf 114910844559501) (lf 133603213631667) (lf 1777753) (lf 3522881)) (node (lf 12550643867) (lf 35738222026797) (lf 1908965) (lf 3375473)) (node (lf 434211) (lf 99135754527527676485877768) (lf 7852679251) (lf 10469531676)) (node (lf 3288703019) (lf 663631) (lf 3244301) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a43dc42f08ed 0x96c3e6487d89f2 0x94c39f487f84aa 0xf9243fc87f0e72) (w 0xe241a5488187fe 0xfd41c083f09107 0x221e0278230910b 0x1892371c7310dc5)) (q (w 0x222e33a88898e62 0x1cc433a488d8262 0x22464458326911f 0xfc2449c0f30261) (w 0x225e03388958816 0xca433fc5eb0cfd 0xca42f4867c9133 0x13ac28e489b8c5a))) (q (q (w 0x227e398864c913b 0x2022450c15909b9 0x1b32451c85701e6 0x229e09a88a59112) (w 0x1992454c8a51141 0x10243a548ab8e62 0x22be2048736915b 0x1932458c1c7057d)) (q (w 0xec425248b3911e 0x22de16382be916b 0xfcc45cc3cb1105 0x22f639886fe9177) (w 0x22fe205840d0695 0x23061fa888506d5 0x1be2461c5eb0c5d 0xcf42b386870e2e)))) (q (q (q (w 0x182636b86088acf 0x7d412248c58e12 0x232613f82be918f 0x232e252858b0aa1) (w 0xca2466c89f0dfd 0x1c1c31548cf84a6 0x2bc15f48d18ca6 0x23562d8880891a7)) (q (w 0x235e204816709b9 0x56446cc0f30265 0x22ee45d83f491b7 0x1e6446ec1df0461) (w 0xd9442b48df8f2a 0x1c8432c48e1908a 0x19660c282750c62 0xc8a471c0c90285))) (q (q (w 0xe2423d48e58606 0xcc2aa48e78702 0x234409948e98482 0x54c05b813491d7) (w 0x23be14c828091db 0xb84478c8ab0ce9 0x1e041d8878c91e7 0x194c11948f58f0a)) (q (w 0x4d431588f78bce 0x23ee22688b891f3 0x4d247ec1a70a3d 0x136a47fc3271116) (w 0x1ca43674901914e 0x1bc09f49038e4e 0x241e03487c8920b 0x1b52484c5ed0e49))))) (q (q (q (q (w 0x243633e890b8dae 0x2446193890f89b6 0x1aaa354c7070d51 0x245632a89138dae) (w 0x136a48bc23307d2 0x1ca433b4919914a 0x1cc435f491b8e4e 0x19aa48fc6cd123b)) (q (w 0x1ca433349218bd2 0x1b12492c6271247 0x40440149219242 0x2474392492781fe) (w 0x24ae36784da9253 0x61430786fd0c6d 0x179434640a98152 0xfb2496c63b067a))) (q (q (w 0x2434193492f86ca 0x24ce2f386529263 0x8ca47bc8f70cf5 0x197a326c5ed0c9a) (w 0x9a4171465f8e62 0x1ade38f86b6926b 0x189235ac7310d69 0x17ac3854937917a)) (q (w 0x16d43f249398af2 0x16d43d0493b902a 0x17ac32b493d8f2e 0x25060f48240927f) (w 0xb124a1c5b50ff1 0x1ad43664945834e 0x25263948726928f 0x4fa316c5e90c59)))) (q (q (q (w 0x1bc120494b80d6 0x253e4248192929b 0x64a4a8c6830679 0x179431d495390da) (w 0xbc12245e5830a 0x79c17b82f3056a 0x25561d984aa8c77 0x16524abc069027d)) (q (w 0x256e27e89598a06 0x257617a803505e5 0x1b324afc03105f1 0x258e1198961913e) (w 0x4144b2c0690285 0x25a6035881292cf 0x50a4b5c1f50aa9 0x16b4410496d80de))) (q (q (w 0x2424352496f902a 0x25c627585529213 0x90a4b9c8f7064d 0x1cc43524975834e) (w 0xfa44bcc6cd12ef 0x25f639486c092f7 0xfca4bfc36507e5 0xfa43cf498186be)) (q (w 0x2616354862a9307 0x262609a898787d2 0x18ac35581351305 0x194c32a85e70bd2) (w 0xfcc01983ec8bd3 0x1aae1d984a48ca7 0x9124c1c1a70a45 0x263601c898b834e)))))) (q (q (q (q (q (w 0x1b41f983f106d6 0xc0c1808790931f 0x2024180878a9323 0x1e3c180880c9327) (w 0x1ddc18887e0932b 0x266644d8134932f 0x266e27e85030b25 0x1b44cec1f30481)) (q (w 0x16c42d5884e933f 0x268e2f387049343 0x155427849a58af2 0x88c2aa49a7806e) (w 0xf542b649a9842a 0xd1420a49ab8a02 0x1cc437649ad8682 0xc240ef82e4935f))) (q (q (w 0x26ce12883289363 0x20a4dac8f70651 0x1bb24dbc02b0062 0x26e62a28575117a) (w 0x26ee14c82a105e9 0xb8a4dec6750649 0x1d924dfc32511e2 0x1c842eb49c182d2)) (q (w 0x61400386311387 0x8d24e3c1dd138b 0xb343b249c983be 0x8c445983269397) (w 0x17642eb8006939b 0x17b437685448baf 0x1bb637685468bb3 0x1bb24e7c9490e01)))) (q (q (q (w 0x24cc11746ed8bda 0x1ca432749d18cd2 0x1342333c66713a7 0x23c417249d5889e) (w 0x275e16687e291e3 0x13ba2f5c5eb0cd9 0x22ac39244ef89fa 0x15624ecc2e30cdb)) (q (w 0x154a4edc035006e 0x17440ed89dd8ab6 0xc4019855893bf 0x1a9645e86a493c3) (w 0x9122f3c5e70cf5 0x7d412048bd83b6 0x179e2f3870493c7 0x1bca382c04b0461))) (q (q (w 0x86c12049e58e0e 0x71412049e7842a 0x27ae01a824493d3 0x1bba138c27105c5) (w 0x233411849ed8e52 0x1bbe4e986ee919b 0x1abe34187210d5d 0x1a0c34dc7210d35)) (q (w 0x17524e9c33d073e 0x9a415f49ef8aba 0x11e41c1836893e3 0x10bc25649f388fa) (w 0x27de2ae857693eb 0xfd2458c8b10355 0xd7c1a549f986ca 0x27f6184877c93f7))))) (q (q (q (q (w 0x27fe1208035027d 0x11e4500c4550695 0xfc2473c3d311ce 0xd41204a0380de) (w 0x281e0c68266940b 0x1fea47dc8fb08f5 0x113c1a54a0983be 0x9940c382629417)) (q (w 0x9960c382d884c7 0x15da506c1f70489 0x1bc1fa4a0f919a 0x195e49c86569423) (w 0xb1249cc1c70355 0x1c942ea48b19162 0x270c34145ed8bda 0x27124e1c33d000e))) (q (q (w 0x4fa137c26b04de 0x9fc1624a1380ba 0x285e13f82f8942b 0x13b2496c92d0309) (w 0xe0c1b344ed89fa 0x286e49884d89433 0x13362668345099d 0x1c22267c40909b9)) (q (w 0x10bc23c4a1d8dae 0x288622c8592943f 0xfb2511c42d0952 0x13c39d4a258762) (w 0x4c445284d8944f 0x129407184af1453 0x12a2515c42f13ea 0x4c2516c4ad079a)))) (q (q (q (w 0x9fc2cd4a2f8172 0x28ce28d84ee9463 0x270a51ac7290c4d 0xe042914a37872e) (w 0x24941724a398716 0x12a401b84a49477 0x28fe1888324947b 0x1afa520c10905e9)) (q (w 0x135a2f6c4990bda 0x290e1ff83e712f2 0x92522c55d0a85 0x74e0e98a47870e) (w 0x1fe2524c46509b1 0x1b02525c7e50606 0x127444986c1946a 0x10644e14a3581e6))) (q (q (w 0x3a424e4a4d8846 0x1c1c3614a4f873a 0xe742a484990de6 0xa7c15282f28de7) (w 0x294e45284dc94a3 0x1442008a558266 0x2966073813094af 0x11f252dc0250119)) (q (w 0x12d424e4a5d86ca 0x27a64f4824494bf 0x298601b802f07e1 0x126c531c91f09b1) (w 0x287650e86d494cb 0x1652533c3a51129 0xb3c2454a6984fe 0x1c9c3948677064a))))))) (q (q (q (q (q (q (w 0x1af40c2830b0baa 0x1a1436587230c72 0x1752535c33d0d16 0x15ca536c4db063e) (w 0x4fa537c529080e 0x10bc3ea4a7181fa 0x29d60a9875894e7 0x137453bc97907c9)) (q (w 0x29ee17d82f694f3 0x4c253ec5b30fb5 0x29f43e44a7f94a6 0x2a061ff857294fb) (w 0x5743ca80f90eed 0x16cc3e44a8382a6 0x2a1e020803a950b 0x6aa544c1f9142d))) (q (q (w 0x16c43e94a8b838a 0x2a3e36784d8951b 0x1d62346c68d0679 0x2a4e3e68a9182d2) (w 0x13ac54ac5a50b25 0x15b40c38536952f 0x165c23c82b70b96 0x1f641a285a5091a)) (q (w 0x62429b85ca9533 0x50a54dc28111de 0x246c2ea4a9d80d6 0x2a8603583f4953f) (w 0x1f6c5468a9914f9 0x29b653685769533 0x1d62551c5b10fb5 0x19b42ea4aa5890a)))) (q (q (q (w 0x1f2c18482e3154f 0x1ddc07182690216 0x22940984aa98202 0x11dc1da83689557) (w 0x1b6433f8a3e955b 0x19863408660955f 0x1362558caa50fa5 0xc241714aaf955e)) (q (w 0x2a8e55187d29567 0x2ad62b98a1d09ad 0x2a6255bc2f30f95 0xda423b4a97952e) (w 0x2ae61b583ec9533 0x55c26d88a50265 0x1e5439c80f30812 0xfc4025806b00c2))) (q (q (w 0x3cc53f4abb8f96 0x3243ac879502a6 0x11dc23e847f015e 0xffc1b48abd8f96) (w 0x9fc55d8a8d0fa2 0x2afe25a87db14fa 0x2aee55d8a611511 0xaf443f81c90119)) (q (w 0x91c2d3819305ae 0xffc26d8577028a 0x1c045428abb0fa2 0x173c39387290d9e) (w 0x156c55f85970b3a 0xf742b483d5079e 0xd2c3f084b50fb6 0x15da55fc7d9152e))))) (q (q (q (q (w 0x6ac15e4ac187fe 0x2afc25287d49587 0x2a5c1a583d9079e 0x7e41404abf8fb2) (w 0x64c299851f034a 0x164c2cd8559053e 0xf3c2b48abf09d6 0x2a5e3ec8a970696)) (q (w 0x2a9e1818aa705c1 0x15643e581db0f9a 0x156c134859104fe 0x247c26d4abf952e) (w 0x136c0ac8794958b 0x1ca421886cf0192 0x16f42e782bf0e4e 0x1f3425a84930b3a))) (q (q (w 0xbec1818ab6958f 0x1b3c54884da956f 0x2adc2ea87270e52 0x1f3456385950a9a) (w 0x2aec3e883ff157e 0xf543f084b514fa 0x1c9e54b855b068a 0x1ca61a5842b1519)) (q (w 0x1f6c54b87d90e4e 0x29f617b87ca8e4f 0x1f6439383cf0e51 0x2a32393c7db152e) (w 0x2a5c39387d5085e 0x1c8434147278fb6 0xb0a341c33d0db6 0xad447746db839a)))) (q (q (q (w 0x7e42ce85950b96 0x1b5c237872d0b9e 0x149c36a851d0a3e 0x1f441ff8ab509ae) (w 0x15643f0892f096a 0xd2c3ea83cf07aa 0x156c3ec842b085e 0xad639384eb152e)) (q (w 0x1562394c4510861 0x15b42f68219072a 0x10c43e583450606 0x1f34394859504fe) (w 0x156c3ec8493096a 0x1f4c2da87c9082e 0x156401a84aa8e53 0xd2c1e783d91577))) (q (q (w 0x1f8255fc4eb085a 0xad455f87d50e52 0x1c9c2758a970fb2 0x6f42228a6a856b) (w 0x15dc2e7837904ae 0x1b5c384872d0ae6 0x1f3454884db0daa 0xf5449787d107fe)) (q (w 0x10ac1a583bb079e 0x1f5c3d887cf0fa6 0x1c9c54b855b0fb2 0x2afa394caa5096a) (w 0x1c9e3938a970fb2 0x1f5415a87290fc1 0x69428f42b58e4e 0x1652394c5330e4f)))))) (q (q (q (q (q (w 0xcf2535c5a704f6 0x273c2e746878d0e 0xd9c28e4a978ae6 0x2afe2938572954b) (w 0x1e52563c2a505e9 0x3240718a8314fe 0x2af423e8a89015e 0x2a643ac847f06d2)) (q (w 0x2a0e3ed85b30f92 0x2af617083030f99 0x6bc32c809f0935 0x64c183830505ba) (w 0x165c2ce85a70ba6 0x1cb435f8abd04d2 0x1b3436b87310cd6 0x1ec425a84d70daa))) (q (q (w 0x16cc2bd87d90fae 0x1f2c1f883f70fc2 0x76c0fc81f10062 0xb763ed83a70aaa) (w 0x12d436ac6cd09b5 0x224c31287e10e62 0x1f2c1f8815307ee 0x7e401887950eb2)) (q (w 0x2bc1d385550192 0xb7423f8479150a 0x155216ec7db056a 0xffc5414625872a) (w 0x1f641a582dd0fa2 0x1e540578a2a85bb 0x11fc1b4810708fa 0x29843ac815d1532)))) (q (q (q (w 0x129426483d30eee 0xb743ea8a2d0756 0xafa16ec7d90696 0x3cc17345c18b82) (w 0x1f6c16e8a8c9457 0x2a0e0e5853685bb 0x165a542c59d0ba5 0x173a55ec5a704f6)) (q (w 0x3cc24e4ac98b3a 0x1a2e345833c9597 0x4d2566c4e10b25 0x18be34080af0c5e) (w 0x25e61f3897909b5 0x2b3e200815700a2 0x1372357c6af0679 0x1cc436a4ad192f6))) (q (q (w 0x1f8433284b502a6 0x1e543ac80f305ce 0x2a6c1f880c907ee 0x7e401881db0f96) (w 0x11e454c8aad0aaa 0x199613487d9091a 0x2a8a362c6d70d89 0x16942cb82b50cca)) (q (w 0x42c256466585ba 0x155401a84ac8dab 0x1f54546848d155a 0xb743ed82b50cca) (w 0x199644786be85bb 0x154c35fc0390aa1 0x223e0ca82bc8e63 0x174a54dc36508ed))))) (q (q (q (q (w 0x13ac35f4aa38cda 0xad416e86bf92e2 0x2ab61a683e885bb 0x4ca569c2cd0651) (w 0x924c3c051130e 0x140c2d44ad58392 0x14de27f85368b53 0x15aa2b6c5010ad9)) (q (w 0x5dc0f1456b8a02 0xd76195835c83c7 0xe821d1c32d0745 0xcb41cf43a1865a) (w 0x7960bb81e4873f 0x168a297c4f70a5d 0x5e413b45a389f6 0x9d60bc827484ef))) (q (q (w 0x109a0cec1750339 0x5dc0f04427865e 0x67e0ba819e83c3 0xd621adc32b06b5) (w 0x5ec27343598656 0x13960bd84e489cf 0x28320bdc17b09d1 0x5e432c44e980d2)) (q (w 0x271e0bb89c68cb3 0x293251bc32d146d 0x17840034a4d865e 0x178e2f180068bc3) (w 0x1a2edc5db000d 0x177c00345dd8bba 0x662f78018800f 0x612050c60d0141)))) (q (q (q (w 0x18cc0c245df8c62 0x183631a81848bdf 0x612318c6370309 0x1a1419e41858c72) (w 0xcf6344833c8c67 0x16da1bfc69906fd 0x1c542db46358e32 0x18e638d85b68c6f)) (q (w 0x16da342c71d0b6d 0x1c7c30c45b78e26 0x6638f80188c33 0xdfa050c71f0141) (w 0x1c1c303437f8e3e 0x188636b86208c0f 0x186a305c6810c15 0x1a04311461b8d02))) (q (q (w 0x1a06390868e8c47 0x190a31ec7210c79 0x1c842db46438e42 0x1a2639186dc8b6f) (w 0x19122fec7230bf9 0x1c8c34e46458e46 0x176e39185da8d1f 0x18ca2f7c7230bdd)) (q (w 0x1c5c2fa46338e46 0x177638b85dc8beb 0x1a1a306c7170c19 0x1bf434946878e2e) (w 0x1e37e80068d27 0xcf2318c6fd0c61 0x1b2c2fb433d8dfa 0x180636586008bef)))))))) (q (q (q (q (q (q (q (w 0x1a52302c6cb0c09 0x1b2c35046958d96 0x178636585e08d33 0x17e2345c6cb0d15) (w 0x19cc30145f98ce6 0x184633986108c07 0x19c2325c6730c95 0x19cc2f146718ce6)) (q (w 0x139e19884e68bc7 0x5ea272c33109c9 0x13d4273417b8662 0x139627a84e489cf) (w 0x13c20bdc4f502f5 0xd44d344f189fa 0x1a760ab8a568ce7 0x2aca350c97d0d4d))) (q (q (w 0xadc47746cb81da 0xb8c33685d08daf 0x1bf618083248dbb 0x15da383c2df0a8d) (w 0x1c5619387138bce 0x197238bc6c10265 0x65416147198bc2 0x1c761d28ab88e37)) (q (w 0x166a38fc44f1441 0x4ca390c59508a2 0x269e1f58723930a 0x2ada510c6c1093d) (w 0xc3c2f24a5783b6 0x21fc4cb83269567 0x1754494849c9573 0x2b5e18484b901da)))) (q (q (q (w 0xd3e1aa834f1385 0xd5618185e7064d 0x2b3256cc4b9149d 0x27945224acd882e) (w 0x2b764d1857695b7 0x1b8256fc4e10b35 0x1752570c4e70bc6 0x105c2cb4ae385f6)) (q (w 0x4d2573c26915cb 0x6542914ae99186 0x1c8c1f34aeb8a4e 0x1c8a576c0510e47) (w 0x2b7a577c0510806 0x22da56fc269082e 0x40c3e548b784d2 0x28fc19287770606))) (q (q (w 0x28de2128a3695e3 0xf92579c6a10931 0x24a424d4af5869a 0x173c48483e495ef) (w 0x17b2484c55d073a 0x1f4a57cc55d073a 0x1b0424d4afb8b5a 0x2bfe2d587da95fb)) (q (w 0xc240768af70ba5 0x4c4445832495ef 0x15cc35283e49603 0x2c1609887949607) (w 0x15b257acaf508ed 0x2c262ac8b078432 0x2bc23d4b0b8aa2 0x234e13488d2961b))))) (q (q (q (q (w 0x12aa587c68b0dd1 0x10a451e4b118762 0x2bde25c8af69627 0x2c562b285631259) (w 0x15ca58bc9490ba1 0x2a8c3654b198aba 0x2a8e25c85890afe 0x2c2a58dc3950949)) (q (w 0x105c23c4b0b8762 0xca42f38578963b 0x3a425c849a963f 0x2c8e05681289643) (w 0x286a592c7d90325 0x1abc2134b2782c6 0x105c1ce84988d5f 0x2cae009835c9653))) (q (q (w 0x1262596c90b09ad 0x13ac20b8551072a 0x19fc3564b2f85ba 0x2cce0b483249663) (w 0x173a59ac9490b9d 0x2a4426e4b378aba 0xd3420b84769673 0x2cf644084991677)) (q (w 0x126a59fc43508ed 0x2d0e0718b41882e 0xf925a2c3630a39 0x2b82595c3e71656) (w 0x12642a18013013a 0x26bc1f283e7093a 0x135c3668977123a 0xcec5954ae1873a)))) (q (q (q (w 0x176c3588691084e 0x4c5a3c09d000e 0xf941f3849d0932 0x135c3668977123a) (w 0x2d2e27585509693 0x2d361e183bf07c9 0x131634386c90989 0xf92364c1010955)) (q (w 0xefc2a14b4f8746 0x10bc51e4b518792 0x2d562f286ea96a7 0x2d5e4fa810109a1) (w 0x174c5acc90309b1 0x2d7648684d896b7 0xd8c44e838f08ed 0xd045ab4b5f85ba))) (q (q (w 0x10bc16e83b7067e 0x2d8608089f496af 0x42c5b1c3b70955 0x86419f856c96cb) (w 0x13ac5a58559056a 0x14941c2851e96cf 0x2dae08182f496d3 0xa0a593c301164d)) (q (w 0x2db617c82f70536 0xbda5b7c9190261 0x2dce0fc8b7181fe 0x12a42cb80e31269) (w 0x57c55c87cc96eb 0x2ae639c87770f9a 0x15ca5bbc55d0fb9 0xfee1fd8b798ac6)))))) (q (q (q (q (q (w 0x2c725bdc27f12b9 0x9fc15e4b7d815e 0x2df65be849a96ff 0x1c4257ecafd0261) (w 0x3f43bb4b818bca 0x1324263834a9707 0x15641ec8b06970b 0x16b43ef4b078aa2)) (q (w 0x183432381e2970f 0x2d8e0838b629713 0x1740b94b8b8f2a 0xd3423d848f170a) (w 0x4f4471804b07d2 0x1f2408380c90fb2 0x136c36689770b5e 0x12bc3ca87df07fe))) (q (q (w 0x2e2e5c387d31716 0x1d6402e81670e71 0x2e360a28795027e 0x25425c5ca931715) (w 0x1f525c7cb4f0d36 0x2c3c2974b8b9716 0x2e463528576961f 0x5b4025887f07ce)) (q (w 0x12ac09e8143072a 0x265c3e64b9381fa 0x136c36789490baa 0x3245c987770986) (w 0x16b42d787d30f92 0x1f843ee83ff0aba 0x17525c9c7950faa 0xc245cac4db1206)))) (q (q (q (w 0x2e4c3ef4b978986 0x147a5c9ca931716 0xa641424b998352 0x13725cdc2c50586) (w 0x2e143bb4b9d88fe 0x14bc0f0836d172e 0x18342a286eb0c8e 0x81c2d0857d0bca)) (q (w 0x15dc2e785d5037a 0x1f5c3ec855d0ae6 0x268c36689af0f62 0x136c36789490da6) (w 0x41c5c64b9f895e 0x1e5428283ff173e 0x2e8657f87e10fba 0x2e8e1b1848f08f5))) (q (q (w 0x1f7c5c58ba11725 0x12c5564b8b8faa 0xd2a556c14308f6 0x14725c9c48f091a) (w 0x14c45a24ba18a62 0xd2c1d58aba968b 0x2e5a55dc7d9168a 0x42c33987cb0ab6)) (q (w 0xedc25586c90eee 0x1f543ec8b131576 0x5642d687d307fe 0x1f845c587df0f9a) (w 0x12ec24084d68ce7 0x14741c18aa49577 0x1f7c3398afe974b 0x11541e988828ce7))))) (q (q (q (q (w 0xe542508af49107 0xc0c5548a7c8943 0x15b42ea89a9156e 0x1f842ad83d90a9a) (w 0x174a2a6cb07095e 0x1f2c18182e10b02 0x15342aa81db03f2 0x16b43e987cd0942)) (q (w 0x1b3c2f589771292 0x29d426d86d90d9a 0xffc25787e10fbe 0x91c01880888a9b) (w 0x5bc55c8997064e 0x1d642aa81530f9a 0xeac1ec83db0992 0x1b643e9867f1726))) (q (q (w 0x11fc44184d70b5a 0x4ac3ef87d90a9a 0x2e2c33983ff095e 0x34409a454d8faa) (w 0xc0c192467380ee 0xde40de8b0e94fb 0x1b22554c5730aee 0x130c5ca4ab7875a)) (q (w 0x56455b8777132e 0x2c4c5a287cd0696 0xffc2ae85ad0fa6 0x2ade3f087df0fb2) (w 0x29e255cc303064d 0x11fc1a6846f1636 0x1f742788ab695eb 0x2e2c3ea87df15fe)))) (q (q (q (w 0x29d45cf4ab78a9a 0x1f743ef850507fe 0x2adc3ef8aff0fc2 0x15365c587d50a9a) (w 0x2ae2141c28305e5 0x78253ac7cd10fe 0x147255bc5df0c86 0x2d0c5564b0f8a4e)) (q (w 0x1f2a589c0c908f2 0x2d0e181899716e6 0x175417d8b73132d 0x2df40984b8b8fc2) (w 0x11dc1a6888096fb 0x2e7e20b8497172b 0x156c5d3c1f90aa9 0xe5407987cb1716))) (q (q (w 0x1e545be8b9f0932 0x25242d787c91626 0x1b3c4618977123a 0x2a4426d86d90d9a) (w 0x2e1c3e987cd07fe 0x15343f084b50fbe 0xa9615285a8970f 0x2c4e4bb891d1625)) (q (w 0xb945c5c9210935 0xd561aa8578973f 0x15f45d4c9af1489 0x15742b98a970dfe) (w 0xe743ef852707fe 0x2a5e2a684b50fba 0x27b45d5c57d0a85 0xd3448488810d4e))))))) (q (q (q (q (q (q (w 0xffc2ae87db0a3a 0x1f8425a8a970b56 0x1f741ce84f10fbe 0x28da484c54d170e) (w 0xa3c0554a37883a 0x3a409680df01b6 0x4b605780c90f2a 0x2a5e05780c91609)) (q (w 0x183c4a883730259 0x1c2eb847d0ba6 0x105c2bf841d084a 0x297c24c834d0026) (w 0x24744a483e507ce 0x1b34367861b12ee 0x1f3c3eb84d70db2 0x16b43e984b50f62))) (q (q (w 0x11fc3ef85af0f92 0xd4c296837e825b 0x1774343860d0036 0x159418281e30c8e) (w 0x125c2e785d305ce 0x15fc20e84250b12 0xe743d887cf0fae 0xd4e1818a1a8037)) (q (w 0x2e340b687cd10fe 0x1ddc3ca80c9027a 0x126c07180ed01e6 0xeec2d787c90036) (w 0x1f4c3ac87d91726 0x17ac36887df0b5a 0x2524366891d0db2 0x153425a84d70d9e)))) (q (q (q (w 0x154200dc90908fe 0x156c161847d0a36 0x15fc24b85cf152e 0x1f242d687d3082e) (w 0x2b8a1b9c3950b5e 0x7e42aa82f70ab6 0x1f2c1b9849b01c6 0x171c3e6801b02d2)) (q (w 0x1b3448e86d91186 0x11fc26b86cf1292 0x4b41ce87dd072a 0xeec3ac84b507fe) (w 0x1f7c2d687d31726 0x6e2a689090fb2 0x1f82096c91f0939 0x6e3ef8aff0036))) (q (q (w 0xe0c5d2846f05b9 0x16521b9c89d09d6 0x247424c437f8b82 0x15443668395083b) (w 0xafc1ff859109ae 0x1f2423f84b50b8e 0x11c420b82b50b66 0x16c43e9848f05ba)) (q (w 0x6c2e183730fb6 0x123c16e8a7307c2 0xdcc3ed85b10fa6 0xb7600d83e10b86) (w 0x13ac29882b50e61 0x3cc54487ca86e7 0x2c4c3ca8b7d01c6 0x1b34461891d092f))))) (q (q (q (q (w 0xffc54884db0db2 0x12d416e801b0f9a 0x1f6c2d987c90fc2 0x1f6c546801b06e6) (w 0xbca1b9c01b06e6 0x1f2c296c27f03de 0x6a2a6c2fb0606 0x1afa24bc91d092e)) (q (w 0x1f6c44e8363056a 0x230c24b87c90b66 0x2a4426d86d90d9a 0x1bfc53644978036) (w 0x25dc2ad89490da6 0x220439886a70d52 0x13ac5b3834d072a 0x1f4c2d887db113a))) (q (q (w 0xdcc3e683ff092e 0x1f8416e801b096a 0xdce5ab8b5285bb 0x16c43ed83b716cd) (w 0xb743ea83730fa6 0x157455a42dd8036 0xffc5a4449787fe 0x6c2bd87b10f9e)) (q (w 0x141c5d486cc8b83 0x17761ff849709ae 0x1702307c16906a5 0x1f741ce845f0bba) (w 0x2b822e0c4b508fe 0x16c425a83ff0aba 0x1f3c3f085c10fa6 0x1f7400d857b0f62)))) (q (q (q (w 0x12622e0c47f05ba 0x25dc48e888108ce 0x119e1ff84d70d9a 0x2cf22eeca1d09b5) (w 0x1b34368c977123a 0xffc54884db1213 0x12d43ee839d0f9a 0x2bcc4404a6d8fc2)) (q (w 0x1f4c233846308c2 0xe743f084b514da 0x119e16e85c10fba 0x17062d1833b0a5d) (w 0x13b438686e70a0a 0x81c2c986310bde 0x17540de859d052e 0x268c4a485770b9e))) (q (q (w 0x125c26b86d30d9e 0x29b62bd83ff0aba 0x11fc3ee87b10fae 0x2a363f0801b085e) (w 0x2daa24bc527092d 0xc0c4cb87cb04fe 0x151452b85d4956b 0x1b3436789af1292)) (q (w 0x157453684d70b22 0x2e943e684e107fe 0x1ec43eb87e1092e 0x11fc00d87dd07c2) (w 0x2a343e985b10fb6 0x125e16e84670faa 0x2bd453f80af08f9 0xffc25480e308fe)))))) (q (q (q (q (q (w 0x1d6407e879502a6 0x291252bc42f0952 0x16fc2c984e11636 0x1a0e34184e68b7f) (w 0x26bc2df844d0921 0x149c1c785730dfe 0x12bc261877714ae 0x6c23387d5092e)) (q (w 0xb743ee855d07fe 0x2a3648586f48b7f 0x2b8619f83450921 0x2ce2571c16909b9) (w 0xe5452286f51216 0x1f3427081010956 0xf841ff85bf174a 0x16c43ed847f0fba))) (q (q (w 0x130c3bb8a570fa6 0x119c3ea8497095e 0x125e3f0801b05ba 0x17544fa8101132d) (w 0x1b3c4bb89490942 0x1f3454884db0d9a 0x12bc3f083ff0aba 0xf4c1a544a196a6)) (q (w 0x128625087dc8b7f 0x1d643e6848515c5 0x295e0568126932f 0x15cc384890b132d) (w 0x2b8e29383ff0aba 0x1f2c579c27f05e9 0xc9457882fb0606 0x1f3436c81690cfe)))) (q (q (q (w 0x6c16389970eb2 0x2aa61cc8aa8932f 0x118c4bb89a31102 0x29b4392872b0902) (w 0x1f5c51e84af0b9e 0x1f4c2d887b10f9e 0x16743ee855d07fe 0x11b455d8aa894db)) (q (w 0x1ad44d1890b1102 0x1c94395872d12ee 0x1f2a554c55d07fe 0x174417d830312ba) (w 0xafc1a680af1552 0x105c2c5858f0a3a 0x172c2ce87cd14da 0x1f5c1ff855d132e))) (q (q (w 0x1f2457187db0f9e 0x12843e985b10b6a 0x125c3ee87e10036 0x6e16e84670faa) (w 0x165a16ec3ff1631 0x164a233c5a704fa 0x9fc56144978862 0x265e2758b448943)) (q (w 0x4fa536c6ad07d1 0x2b0e0328aa982da 0x3cc07687950eee 0x2e0c5c64ae381c6) (w 0x2bc60a9815d0f2a 0x2e4c1d3892f15fd 0xd9428e4af58fb2 0x1f4457d8aff160b))))) (q (q (q (q (w 0x19409f4b138036 0x183c0fc87ca9637 0xf543ac887f0aaa 0x2e4c57a83a70816) (w 0x16b458987d309e2 0x1f7c00d87d10fb2 0x170c3f087cd08fe 0x2bd654984da8c1f)) (q (w 0x26b403083b507e9 0x2c4e2498365167e 0x2ce64a8869b0741 0x2bc41fb804b1201) (w 0x1d643ca83ed07ea 0x11ec05780c90766 0x1f4c3ed87c906ca 0x1f442d685ab0b5e))) (q (q (w 0x114445a47598036 0xcc1f9490188b2 0x2afa578c365125e 0x1b4c2ae8b051346) (w 0x2c4c26d87dd09e2 0x2bfc3ea8af107ee 0x183c00d87d11522 0x2a463ef87e10f9a)) (q (w 0x2bea55fc2c70b95 0x1f7c3ac87df1522 0x28742bb460f8c1e 0x2a465c284aa8eb3) (w 0x2bee1a0835f167d 0x156457fc03107e1 0x29842554b13876a 0x95c12c85e4967b)))) (q (q (q (w 0x265c15a8b2e9693 0x2cbe1448658856b 0x1f842e982fb1685 0x2d5e23885ca9687) (w 0x165c15f82bd0396 0x27c25b5c27f0942 0x2b8c18182e3152e 0x1f445b587cb14ea)) (q (w 0x17ac461867f0036 0x153459249f18f9a 0xb1c16a82d7064a 0x1f245a1859d13e2) (w 0xad43ed85b30f9a 0x183c3f083730faa 0x1b3448e86d90cfe 0x29ca2a6c6cf1292))) (q (q (w 0x153215acb5f056a 0xed45b3454d9526 0x1f4c539c5b10fb6 0x183c00d87d10a9a) (w 0x29d61ca83f08a9b 0x153454bca9309b1 0x291456684988a9b 0x1bac38885c0959b)) (q (w 0x15dc0de82070bca 0x2bc22e0c2970ae6 0x1f5c28285c107ee 0x1b4c4d1857b0f62) (w 0x1b3c4a485cf0baa 0x32454e46eb8aba 0x38c079879515c7 0x9fc3ea87cb14ca))))))))) (q (q (q (q (q (q (q (q (w 0x16543e48417085e 0x1f6c27685b30b26 0x25242e7859d0dd6 0x1f2e3ee855d0d9e) (w 0xe54592c06107e1 0x2ad43e64acd959a 0x102439c8acd0faa 0x16d42e087c907ee)) (q (w 0x1f5c3e587d30b62 0x15ec00d87d10f62 0x268c36689af123a 0xbec2e7859d0da6) (w 0x157436789490baa 0x1f2e54987e10fba 0x1c3e345870f0b45 0x183c2a687cb152d))) (q (q (w 0x1f2e1e68a008a9b 0x2ac457883f715e9 0x1bac15a87dc952f 0x1c3a15ac6cd123a) (w 0x173c2e08297080a 0x29cc3ee855d0baa 0x1f443d887cf0fae 0x268c3f0857b0036)) (q (w 0x120436789490da6 0x141415a87d30906 0x2a5c00d87d10fc2 0x168a15ac01b0fa2) (w 0xc3c12c85c19702 0xb1c19283290616 0x2d0c2ce844513e2 0x15ec3d887d70f9a)))) (q (q (q (w 0x252436c867f0fc2 0x2a4c2d887d30d9e 0x1bae3ed85b30f92 0x111429582070b81) (w 0x173c2b98577052e 0x1bac3ee855d0baa 0x1f842bd87b10fae 0x252436989a30fb6)) (q (w 0xa5c19246eb8d9e 0x11144f8870f058e 0x15ec3e787d70b3a 0x1f4c2d987c90cfe) (w 0x1ec63e687db0b62 0x1ec42e78b4316ed 0x1bac1ba84050f9a 0x252436c87e11526))) (q (q (w 0x111438746eb8d9e 0x15745644297852e 0x10bc3ee84ed0b26 0x1f4c37587d506e6) (w 0xad43ed87e10b62 0x1b3c4a4860f0a9a 0x1bae0858a8886e7 0xfc23d8c38507d9)) (q (w 0x1f7603087d7876a 0x136c1fb84090e72 0x10ac54a49f19526 0xfcc1d489fa94e7) (w 0x102439c806107e2 0x1f6454984db07ee 0x175414b85ce8e73 0x13b45398738852f))))) (q (q (q (q (w 0x1f6c2d887d313e2 0x6c3e882b506e6 0x225215ac54d0c1e 0xe9c1f64373874e) (w 0x183e54284968a9b 0x4fa39cc8990db1 0x1f6e1fa87d9806e 0xa0244ac35f0ca5)) (q (w 0xf3450548998536 0x15cc50e84dc93e3 0xe7e1cf854293f7 0x1ddc257810112a9) (w 0x1f8425a87d50986 0x6e00d87d1056a 0x2e8215ac44d0869 0x7140d4477786c2))) (q (q (w 0x282e1ea834a8fc3 0x133c542ca1d0af1 0x24841724a938812 0x2ac61af887a952f) (w 0x1d662048759099d 0x151255aca8509b9 0x3b424d4ac983b6 0x2bd62938578959b)) (q (w 0x1d6a5a1c64303c9 0xbdc3f14b5f82d2 0x12d43fc4b6785f6 0x1f24483824096d7) (w 0x286a5bbc24704a6 0xbdc17d8b7d96d6 0xd4e25a83529703 0x1de42ae8b730fe9)))) (q (q (q (w 0x15dc17d83110fc6 0x1fe412983271572 0x1b6433f83f107ee 0x2df25c1c6d31346) (w 0x1fb45c087e31496 0xe401b83b316ee 0x15745cb877896fb 0x1cec3f187f51586)) (q (w 0x96c4cf803503ee 0xbda5c0c24716ee 0x1f8c0828b8783e6 0x2e041938ab905f6) (w 0x2e0c3fc867f0f92 0xfc41fb84dd0db2 0x1fd25bec06b16fa 0x157408282f703f2))) (q (q (w 0xbec52587f90fc6 0x174a525c3270aee 0x12ac2c087f9095e 0x3b407587ed0cb2) (w 0xc9417282e1059e 0x1f8c3bc875b0602 0x1cec09f81f302da 0xc401a80390f92)) (q (w 0x96c12b825903b6 0x25245258b7704a6 0x1b3c33f85eb1346 0xffc26e86d90da6) (w 0x3ae5be87e90fde 0x111c14880930151 0x126c0dc820901aa 0xc9419381150226)))))) (q (q (q (q (q (w 0x1b3433f8623123a 0x1fa2049c3010db2 0xfdc53080a987fe 0x12dc075809309b6) (w 0x41c3bc87e30fda 0x1ecc07180f9020a 0x15543fa40938fde 0x2d9a06ac55b0aba)) (q (w 0x1c4c104c3271572 0x2d7c12887f901aa 0x8240ed82308523 0x1fb2223c67f127e) (w 0x188e25784b50956 0x1c4e1f4846309b9 0xa42525c6ad0db2 0xcc018802f0802))) (q (q (w 0xa4403587e88523 0x2abe2618aae8523 0xa46148805d0e75 0x2d9e18884c31435) (w 0x1fd25c0c3110ef1 0x16ac3f94b8383ea 0x1b6431184da971b 0x1f92223cb5f088e)) (q (w 0xd3456842918522 0x188e23c847d08fe 0x241a5d0c1f505f1 0x2ae43f242918522) (w 0x12d44878ab8920f 0x24a5d4c7f9174b 0x1562049c7e516be 0xc242ea4b5f89d6)))) (q (q (q (w 0x15745c180d4975b 0x2a7c55c40d58f92 0x1f2412a89f6953f 0xbdc0fc81f30fea) (w 0x2ebe0fc82f89707 0x161420384050d5d 0x27dc21d8461013a 0x268c52f8499148a)) (q (w 0x19d433d891d135e 0x1fe45bb8209096a 0xe41d98b7d0fda 0x4fc0a287ef0fce) (w 0xe543f282910126 0x1fd2104c29107e2 0x82614882090fae 0x24c09f814516f9))) (q (q (w 0x17525bbc7e50522 0xc9c0dc82cf162a 0x1b3c33f8949064a 0x1ecc3f384db0db2) (w 0x1f943ad81450fde 0x2c561488093027e 0x12bc25a89550fd9 0x121c58a4b7d8126)) (q (w 0x1cea58ac75b0912 0x1de43f1816d1706 0x2c5417d83110606 0x2df426d86d31346) (w 0x24c09f814516ee 0x8241fb87e50522 0x179c4fb42098ff2 0x96c3fa832716ef))))) (q (q (q (q (w 0x5b4255873b076e 0x130c25a87790fda 0x5140758b15095e 0x1f941488093027e) (w 0x1fe410487e907fe 0x954029844681d7 0xe40f984010f92 0x1f8c0b682f70e76)) (q (w 0x1fe418883030ef2 0x8243f480eb05f6 0xa44049813f0fca 0x3ae07785e28127) (w 0x174a104c30b0649 0xa4618583250526 0x111e124824d0bbd 0x2c5618188f11571))) (q (q (w 0x17825bec0670481 0x12dc5934b8381e2 0xbf41678324964f 0x92412681849763) (w 0xbdc14d82f89767 0x2ede3f88192976b 0x2c3a3f0c23b0fc1 0x11342c94b0f89c2)) (q (w 0x7dc01d445788ae 0x2eee05c875a9773 0x2e925dec1f505ed 0x135a5dfc16b04a2) (w 0x115a096c0f3025a 0x1b41fa445789d6 0x2f0e22684309783 0x2f164f481ad0489)))) (q (q (q (w 0x1742519c57b1465 0x147a5e3c4dd1206 0x1bc1f94bc98346 0x2f3648f84989797) (w 0x73c5234bcf89b2 0x296a523c0850112 0xe4e04681d70726 0x2c265a584eb1611)) (q (w 0x2f4613e85a70b29 0x4ca5e9c1a3047d 0xd841a54bd581d2 0x2f6617d832697af) (w 0x27ba5edc1610ee5 0x19b618489b10cda 0x8ca4d8c1950465 0x77c46646578cae))) (q (q (w 0x23c419348cd93ee 0x2f7e14d831a97bb 0x113c2df4be18436 0xa022dfc4ad0956) (w 0x2f8e2cd8593053e 0x166a47dc8fb07e5 0xa7c2cd4be5885e 0x27125f3c42f0b26)) (q (w 0xa042cd4be98402 0x1d8a5f3c42f17ce 0x7cc5b64beb859a 0x96c5bb8ab896db) (w 0x2fb60d382c296ef 0xe40d683651421 0x1bc1218241038e 0xd9401c8bc49423))))))) (q (q (q (q (q (q (w 0x1f6a5f7c3f307e2 0x72c0d447db80d6 0x1d9a5f8c51d0a4a 0x57c1934bf382d2) (w 0xf642b6415f8602 0x199e33382e097eb 0x16fa5fbc3650a49 0x2fe61fa83f10702)) (q (w 0x2fc25fdc3630695 0xa1415f4bfd86ca 0x2e6c0d58189038e 0x66c0cc89c497ff) (w 0x27dc50e84de8337 0x3006261866c89bf 0x1552601c2550e79 0xf4c20a4c058ab6))) (q (q (w 0x13fc5828860980f 0x94c5694c0989fa 0x27e447d8a5c9817 0x22cc11748fb86ca) (w 0x30361d483f09167 0x15b2607c3650a45 0xd8c23d4c118446 0x305617d89cc9827)) (q (w 0x1b54219844f0955 0x29d61fb8a74982f 0x1c1260cc4af0955 0x113c219470583b6) (w 0x12b41ec89d48867 0xdaa60dc5550956 0x3e409f436b870a 0x154c1e78558983b)))) (q (q (q (w 0x307e2d8881c879f 0x16439b4c21902a 0x13c3a14c2380a6 0x1f92612cc230f3e) (w 0x20f2613c81d0b66 0x15e2614c7e90b66 0xffc4fd4c2b8806 0x1e6c0ab873e93f7)) (q (w 0x30be2d987ea985b 0x16d43f94c318b62 0x4f2618cc311096 0x1d9c0a987a3020a) (w 0x3ec09e4c33828a 0x1dc43c881530f5e 0x51461984b5096e 0x30ce1ff84d709ba))) (q (q (w 0x1e0261ac1691815 0x30de3ff879f01ce 0x266261cc4c309b1 0x16d44224c3b816e) (w 0x250c4284c3d8fda 0x30fe2d987f89287 0x16cc3d44c4190e6 0xffc1f34c438f2e)) (q (w 0x311e1298812988b 0xf3c2a98c1105ed 0xe241c585ca9823 0x204c02c879a9893) (w 0x156c5c888809897 0xffc2ac8553072a 0x7842f086489723 0x313e4348192989b))))) (q (q (q (q (w 0xbe2628c8070325 0xbc1204c538212 0x315e08282f698ab 0x79c62ccc5505ed) (w 0x31763d3819298b7 0xe744fb86a507cd 0x318640d819298bf 0x147a631cb6906cd)) (q (w 0xa841794c6589d6 0x7340e3823e98cf 0x31ae227843098d3 0x31b60f389e705ed) (w 0x1e42633c29918cd 0x15e2637c4b5096e 0x27ac0a14c718bba 0x31d64bb83e698e7))) (q (q (w 0x31de2f286e109cd 0xf9a63cc39d07c9 0x42417b4c7b873a 0x1e14261885c98fb) (w 0xc417b4c6f98de 0x27d263fc105027e 0x149c28f4c818066 0x32160e382429907)) (q (w 0x2a92572c59d15c9 0xd0e27e834309fe 0x1eaa643c4e10a89 0x32c23c4c898aba) (w 0x32361db86c89917 0x130c3d18c8f8ee6 0x82648c4af096a 0x612006c37b001a)))) (q (q (q (w 0x1dc101800d0bee 0xcfc209420380ea 0xffc26d44118822 0x31a401882428827) (w 0x2e2a649c1cd038e 0xb343aa4b8b81da 0x16bc3cb4c958f2e 0x1d5264cc7ad192f)) (q (w 0x16c43d04c9b82d2 0x327e2d587a8993b 0x12a2650c39d0939 0x77c2a24ca38206) (w 0x329e25a87a2994b 0x32a63b9815d0ea9 0x32ae1c783831139 0x2d2c27583d51625))) (q (q (w 0x2c4e1da8b09076a 0x147a656c3b50ab1 0x49c3b94caf8a66 0x15b456b82250446) (w 0x10c2658c7af0ab6 0x94c5c84cb3876e 0x91c0434b918f36 0x32d611a822f184a)) (q (w 0x308c65bc40307d1 0x1e52611c0870e6e 0x1e7c1a682411722 0x7c42a9821f13c2) (w 0x1e625c8cb1309d6 0x32440ed81f9154e 0x15b43cd855b079e 0x13ac1348b910e62)))))) (q (q (q (q (q (w 0x245465a4aa78f5e 0x1e540e281c91846 0x7dc0158c5d1356 0x6543cf81db0432) (w 0xd2c1b18cb28f2b 0x166c3d38559079e 0x2e462758aa70e42 0x2784589834d0f29)) (q (w 0x14cc28f80391696 0x169c5c881f118ba 0x1e562758aa70b2a 0x7c45f88a6b18b9) (w 0x13ac29281cb03ee 0x24f2553c795113a 0x2274298834b14e6 0x13ac55383cf0f2a))) (q (q (w 0xdc6584b138f4e 0x1e8c589827f0f32 0x1c842c9842d08a6 0x14c41a585a50e3e) (w 0x154c3ca889d0f4e 0x2a9c2ac8395079e 0xec41f8479589d6 0x2c4e03383f0954f)) (q (w 0x21da5c8c38b0a6d 0x121441a4c23873a 0xe1454c4c918ec6 0x12143b64cb188ee) (w 0x32d6242876e9967 0x8fa65cc06911c5 0xa1415e4cbb8062 0x2fbe0368bee997b)))) (q (q (q (w 0x90a474c1f711d1 0x1e543d64cbb9976 0x1d52660c7a9197f 0x72c12140bd817a) (w 0x41447141cb83a2 0x3316034899c9987 0x331e25784a918dd 0x18f43198005033d)) (q (w 0x6dc29786e50dce 0x5ac39b4cc989ee 0x76c2aa4ccb82b2 0x333e02c87e8999b) (w 0x13725ddcbbb0fd5 0x58c4884cd187fe 0x11c45e149118602 0x335622c82a499a7))) (q (q (w 0x30b2541c4ff1505 0x6d40064c2d9996 0x1abe19786ae801b 0x2ce2387c4fb0e1d) (w 0x5dc6264b39865a 0x2d9e0b18b66989b 0x66a38ec33f0e39 0x123c57d419b82ea)) (q (w 0x2a8e1848aa295f7 0x2fe2665c20f1259 0x10043a84cd78762 0xe7456b4cd99086) (w 0x336e20b89f295af 0x11ea66ec29b057d 0x25244f74cdf86d2 0x3182671c6cf19c3))))) (q (q (q (q (w 0x1512672c27b03d2 0xe44604ce78aba 0x33ae0ae877c99d3 0x27fa676c03518a9) (w 0x164427749ff80d2 0x2d565aa852e99df 0x33c62a983cf0ad9 0x2302631cc630a49)) (q (w 0x16442564cf3876a 0x15743ac4cf589e2 0x33e61ce849e99ef 0x8fa67dc39d0a91) (w 0x7145bf4cfd83d6 0x231403b4cff8942 0x340627e8192918b 0x16a2681c2790325))) (q (q (w 0x100c4204d0588a2 0x18c43374d078e9e 0x14dc1c587b09a13 0x1fd40fa8c588f63) (w 0x343621785929a17 0x104a687c0e50bc5 0x34462618ce399c6 0x12aa689c0b50bc5)) (q (w 0xedc36a4d158206 0x27bc4e789f69a2f 0xbdc18b8d02939f 0x9e41784d1985f2) (w 0x9fc1794d1b862a 0x347e50e89f69a3b 0x2802690cb490d19 0x280623c847d0706)))) (q (q (q (w 0x348e13f82790b51 0x349617c802f13cd 0xbca68dc0ff1a35 0x156c2ba4d259a4a) (w 0x33c410f85529a4f 0x34ae12a87369a53 0xaf2696c2790579 0x6946814d2f834e)) (q (w 0x174a698c2bf0586 0x1e82572c49b15ca 0x1e543d54d338b5a 0x3245f64d358f5a) (w 0x319c6348d009a6f 0xb5416b8d009a73 0x2b1e5638a689a77 0x34f601a803913e9))) (q (q (w 0x30aa69fc46b0269 0x18ac4c389a30a16 0x14420188d901e6 0x350e41d81929a83) (w 0x215a5c6cb8d0fed 0x39c3c24d458b56 0x352609988d91a8f 0xfa26a5c5ab1011)) (q (w 0x16ac4374d4d8a26 0x351a6a8c8751a9f 0x16bc5db4d4781e6 0x35560ed823e9aa7) (w 0x21c26abc0531081 0x2e365c685af0b66 0x356606280b70ec9 0x1daa6adc5b31095)))))))) (q (q (q (q (q (q (q (w 0x16cc42b4d5d8b66 0x16ac2d787f29abf 0x358e2d787ec9ac3 0x35960b0815d0e65) (w 0x359e07680f30ee5 0x20026b4c0e90ef5 0x35ae3ae87990172 0x1fa25ddcd591775)) (q (w 0x23626acc7f518f6 0x64a6b6c23111a2 0x24541f34d6f90c2 0xe542a349158462) (w 0x35ce0278d6c9ae3 0x10bc5168a010951 0xe141c7887a9403 0x145c1d98cb0871f))) (q (q (w 0xd2c3e5871f10f6 0x12a451689f5071e 0x164453438f885e 0x1641f54d758826) (w 0x35e65f4822e9aef 0x7e42ac8cef05f1 0x29a2677c6d50216 0x76c1174d7b8b7a)) (q (w 0x35fe12983269afb 0x360616681510649 0x16742f285650ba1 0x13840bd85950dc2) (w 0x36160f182e09b07 0x14ba6c3c3dd0ad9 0x23e26c4c50d036e 0x1242654d8b80b2)))) (q (q (q (w 0x26626c6c123023e 0x213a6c7c251009e 0x207a6c8c5af0b6a 0x32926c9c87711ca) (w 0x73c1304d958aba 0x165a0e7c089010a 0x2a5c24e4d9784fe 0x366e25781249b33)) (q (w 0x3cc6cec04f0265 0xb8428889d09b3f 0x9a413f88010606 0x14ec2a8884c93a3) (w 0x14ee1ca84e10ab6 0x368641a8b250e89 0x15dc1fb83ff0812 0x654117889f0dfe))) (q (q (w 0x27442ca85bd057a 0x2054129885109c2 0x213229dc53b072a 0x13840ed85410ab2) (w 0x14ec61749d1872a 0x1c74585453b93a2 0x1c761fb83ff106a 0x27462a883b11069)) (q (w 0x2112617c4bb0d15 0xc2c5594da38762 0x7d46948c589567 0x369617d83031002) (w 0x31625bcc40516f1 0x154c6788d290446 0x76c6b84da783ea 0x19c12083f11ae3))))) (q (q (q (q (w 0x36ae5a487109b53 0x5140ac8c7f0f41 0x36b6191832905f6 0x20026d7c5750bce) (w 0x183a6d6c8e51b5a 0x211434584b50872 0x15e45bc871d080e 0x213c0bd85070dbe)) (q (w 0x211c41383030b56 0x214440a850509c2 0x268c33b8949109a 0x794117460f8cf6) (w 0x15dc28485651b63 0x28c43f545098af2 0x12d424c85b3082e 0x192c284871d108a))) (q (q (w 0x15ec29d817b0dc2 0x20046d387d31342 0x227c48e89a30c1e 0x141427086750cf6) (w 0x2ae2284c84d10a2 0x183e428853b9382 0x33ba38eca5f1b45 0x12840c38cf10072)) (q (w 0x368c2d284309b47 0x26843f58a691462 0x183c4008da70b66 0x13842848dad058e) (w 0x213442888150a0a 0x21145a789d08a13 0x174425a855b0ade 0x361414685d30c1f)))) (q (q (q (w 0x1b8434c864b1692 0x141c2878b790dbe 0x16ac4a489a302f6 0x19dc33d88ab12ee) (w 0x95c3de88470cea 0x1f4c6d388011b4a 0x213440a850904a6 0xa42146c85109c2)) (q (w 0x1aa43928b790c1e 0x361433488ab1346 0x192c5a482890526 0x5ec36f86e10d32) (w 0xc942d585070a1e 0x369c4e08801051a 0x94c12b87d31b4a 0x1ef4423884d0a12))) (q (q (w 0x5ee428881509c2 0x2ae4146c4d313dd 0x27dc39286750606 0x97c4a744d38dfe) (w 0x2002284cda904ba 0xc9c55c82fb16f6 0x15d4385867f1382 0x20542d985070fd6)) (q (w 0x138c42788510aba 0xa4c387460f82f6 0x174419284bf0976 0x1a3234cc55d13de) (w 0x36a24e8c4bf0976 0x15cc6d1c83507ee 0x19ec4d789a305ba 0x168a6d9c55d0cea)))))) (q (q (q (q (q (w 0x174425d82931b56 0x1c04485894909b6 0x36a26d5c5730e12 0x1a6441a8725135e) (w 0x36ac1fb840707fe 0x1ef44238827064a 0x1d146d989c10aba 0x91c12987d304b6)) (q (w 0x20040f98c588d33 0x141c34c82fb0606 0x183c12382530fa6 0x214440a817b09c6) (w 0x7f40ed8cf082f7 0x1562271cd8505c2 0x12fc617460f876e 0x36a62ad8730985f))) (q (q (w 0x36ae4a781eb0aa5 0x360c2e881af0ab6 0x1654135859d0b4e 0x9a42c3884f0c6e) (w 0x13843de884709c6 0x1b843258689109a 0x19d4455817b09ca 0x9ae3e986771292)) (q (w 0x161c2be89df05c1 0x252433a88ab09c2 0x63467844e38cee 0x9a4170828103b6) (w 0x35f42a949df8b2a 0x174428f855b032a 0xa9c4ef859d0b72 0x9ac271884f0c6e)))) (q (q (q (w 0x19dc44f88ab1292 0x213442584e10cea 0x20040bd84e50d12 0x199e333822e89c7) (w 0x200418184e30a75 0x654657894e89c7 0x15942a98db103de 0x213442584e10ab6)) (q (w 0x5ec27286e10c96 0x101c617453b85b6 0xb443b24d838aee 0xc9c185830f0bca) (w 0x27043de88471b5a 0xb5413c888e9b6b 0x17442b2853b1b62 0x192c2d7857d0fd6))) (q (q (w 0xb6c0bd84e50dc2 0x13844268da70fa6 0x14ec6c185d4911f 0x1f4c447884f17a2) (w 0x138442388271b4e 0x5ec27286df109a 0x14ec2e28d2c911f 0x65c6d7851f0fd6)) (q (w 0x36c40d981b7032a 0xc2c18787d30bca 0x25244d1888f1b4e 0x19d433b867b113e) (w 0x211c27182db1b6a 0x213442584e10f7a 0x5ec27286e10c96 0x369c12987d2832f))))) (q (q (q (q (w 0xc0c129826a89c7 0x15ec65e426b832e 0x1fac31b81a70a77 0x270419282c70592) (w 0x94c5a487d3050e 0x223e42587bd108e 0x138c400830304d6 0x13943708689032e)) (q (w 0x65e0bd84e1109a 0x2d52135c1a71975 0x27dc2ba84070382 0x15743de88471b5a) (w 0x104c6d184da89c7 0x8c4008819e89cb 0x101c3414d2d845e 0x27dc25f84bb0afa))) (q (q (w 0x25244d189ef0ba2 0x360e19386770cf6 0x5ec42388271382 0x1a0a6d1c1970aba) (w 0x12fc25d857d06f2 0x15c44f785d109ba 0x19f46d989491216 0x5ec42388270cee)) (q (w 0x31da341c2470aba 0x137263bc57d0526 0x36be203857306f2 0x36bc4e88633111d) (w 0x242c27284bf0976 0x1cac39689af1346 0xc9463b85d10e4a 0x96c12c87450d06)))) (q (q (q (w 0x27046d1824704ae 0x5ec3de8847104e 0x200418181970aba 0x26c2f18684911f) (w 0xb940088587055e 0x22ac46e822f05c2 0x1ef441384d3113e 0x77c129830302f6)) (q (w 0x200444787d3032e 0x1fac5e88d908b0f 0x20d43a288fd0a12 0xfdc1ff84090a4e) (w 0x26bc4d189f70aea 0x212c27086750cf6 0x1faa284c55d02f6 0x31dc42782cb14d2))) (q (q (w 0x1ef4423859d0afa 0xbda447c17b09c2 0x211408184ab1ae2 0x223c2e784af096a) (w 0x1bfc38089af1292 0x142463bcdad09c6 0xc2c188830f0f06 0x15740bd8da305f6)) (q (w 0x1d92284c587032e 0x36bc6178185059e 0x26bc4d1890b09ca 0x1744392872b0e5a) (w 0x209c3418325111e 0x65c2ae87bd108e 0x270412c8257048e 0x161c284825b0e8a))))))) (q (q (q (q (q (q (w 0x340c2e282bc89cb 0x1ca447e81a70d07 0x1b8427385af0fd6 0xc2c62c8b4903ce) (w 0x142412384e505f6 0x13843de8849108e 0x13962c3817b1096 0x2dc2284c55d1b05)) (q (w 0x2d540db822f03b6 0x268c48585751b5e 0x19d433d867d113e 0x15740bd87bd108e) (w 0xc44187878318ee 0x270428482fb0616 0x15740bd8847104e 0x1f4c1298587032e))) (q (q (w 0x76c656417b89ca 0x65e2ca826905c2 0x1e820bdc17b10a1 0x36a42ba44e59776) (w 0x2052284c51f0a4e 0x3ec561417b82f6 0x14260d385088b0f 0x169c15e81a1129d)) (q (w 0xb8413485950b7a 0x65a447c1db03d6 0x31142e888350b3a 0x154c02583950ab6) (w 0x223c69482410ab2 0x268c284884b1342 0x19ec45589771292 0x200419386750cee)))) (q (q (q (w 0x27044288da71b4a 0x1b445e8544832f 0x15d437f8c63135e 0x142647e81a70a4e) (w 0x12fc25d83ff13a5 0x27dc537888f896a 0x25244d18a4513de 0x134c33b867b135e)) (q (w 0x22f62ae83031572 0x253c4e9c1f31a49 0x9fc6bd82bd0342 0x22f440089a117a2) (w 0x21342ae85091096 0x209c42889c1032e 0x65e40a817b108e 0x147c2ad81a31b55))) (q (q (w 0x16742dc85a70ba2 0x16cc6c8884b13be 0x19d433b88ab1292 0x369c6d28801064e) (w 0x14264e088510fd6 0x27bc4fb8daf111d 0x223e4a489a31216 0x19dc33d867d148a)) (q (w 0xc0c2698ab9135e 0x15740bd8847104e 0x223c33e44d390a2 0x157419386770cf6) (w 0xbdc07f8782911f 0x22f644782fb0622 0x209c522854503b6 0x27044efc17b108e))))) (q (q (q (q (w 0x32b64008c778aba 0xb2c164830f16a9 0x36b41938daf0aea 0x26bc33f890b0dfe) (w 0x141465686f70dea 0x15744e087bd108e 0x142442684d31ab6 0x65c3f588511382)) (q (w 0x2743574197902a 0x12642e9843f0afe 0xec442284b514be 0x211c20383ff106a) (w 0x252433a891d072a 0x147c42545098cee 0x32b60ca85270a1a 0x126404e843b1385))) (q (q (w 0xec426c884514be 0xffc28488350b9a 0x446568579080e 0x268c485822f0462) (w 0x19ec33e889f123a 0x1ef442388270cea 0xe542a981db0ac6 0x2682692c55b0aa2)) (q (w 0x8bc696819516fe 0x1c3a6adc2a7113e 0xc2c2e7843f0afe 0xe5428484b50932) (w 0x12c5538559108a 0x8bc119883503b6 0x32b41fb840507fe 0x242c2ba85771b5e)))) (q (q (q (w 0x227c48e89491346 0x19d433b867b0cfa 0x297c4224d71904e 0x30441ca80e30206) (w 0x18f46ad4d838ab2 0x76c11781b30bbe 0x211c44f891d1b06 0x13626c1c2c70f7a)) (q (w 0x30bc34585cf088a 0x15dc0e08405030a 0x1bfc3928daf0aea 0x20043c18d830d9a) (w 0x2ae41858311061e 0x36a46b88dad064e 0x1ef442388271382 0x11160cb88150fa6))) (q (q (w 0xaac6d689c11a49 0x156c2a981db045e 0x35f46784d25913e 0x2e6428f8187032a) (w 0x19fc4e083269ae3 0x35c429385750e16 0x212c3e9889f1a4a 0x36b2692c7eb0b66)) (q (w 0x1fac69286751396 0x34965b987829397 0xbec18183111002 0x2c424e5c84d1396) (w 0x11144e54b118206 0x11160cb8815109a 0x134c400855d13bd 0x76c68e49cb9382)))))) (q (q (q (q (w 0x32b45aa822f1342 0x70417d830b061e 0x36b419385751b5e 0x19fc49f890b0dfe) (w 0x272c37b86f5135e 0x211c4e084d31002 0x1f4c40a855d0f7a 0x22f24e5c445032e)) (q (w 0x151440081db1382 0x211c4138a451b2a 0xc9a45ec55d02f6 0xb244e084e3061e) (w 0x26bc33f86ff1b5a 0x1fac2d988bd0dee 0x1f4c40a84451396 0x18f46964197832e))) (q (q (w 0x214245ec5df088b 0x2bc0984197832e 0x277e03688c69397 0x19c4c5854f07e1) (w 0x32b61fb84090e8a 0x130c4228b110f05 0x1d12588c4af096a 0xfdc20483f300ce)) (q (w 0x2ac05780d89ae3 0x9cc0e081c3058a 0x14bc245826904da 0x1ba430886bd1b0a) (w 0x30bc4e886330c92 0x15941bc84c30976 0x15dc26e84db0ac6 0x19e430c830306aa)))) (q (q (q (w 0x19f4485867b1346 0x32b441a40ab9572 0x14cc34140d987fe 0xd344b58983043e) (w 0x12c62283e9072a 0x277c463823f106a 0x364055880103ea 0x268427781a71382)) (q (w 0x21244238827109e 0x1f4c42689771156 0x172c0f58d3a8157 0x20d41d888cb0aaa) (w 0x11fc25784bb171e 0x14a4285855b0ac6 0x137426d88450a4e 0x209c5d283550aee))) (q (w 0x19ec4d1884b108e 0x270455c867d1216 0x1d1206cc84d09d6 0x102428488351626) (w 0x9b61fb840507fe 0x27041818ab901b2 0xd9909a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741134342),(6,1188999232510689289),(12,127242025229758921382625287),(13,1425454),(73,12215115830),(80,127242468005662085500534803),(84,113261912137782),(85,562186683904899709025361931451093427290158),(94,711616573571579927),(106,61057653792546199668441134),(108,3724555240336446486014070197987718008154841136),(117,123615100291544634567647238),(150,27808651554918638796890143),(175,11806208973588706598929),(189,14362107990),(194,14905419600110310195234),(203,124259175940144),(205,255045873673483133110347685906),(206,10846928735012546469894),(207,10847144912192706764806),(229,128104850071694),(231,62870562861605474578579596),(233,13356179593),(240,1342104577880981547),(241,1342130966160048171),(242,1342130966965354539),(257,203543699398976242476939802418115188018589915515330574),(260,11806479192865420779552),(305,11879694480),(306,101717040857261),(309,127005875372207),(310,794828537509111158156978430012),(311,2028404386284037923462673126932486),(312,11585073225236054728730),(314,11289920813158069854226),(315,11289920815357093109778),(321,8929070911221921120426),(326,14020088504801988935713),(328,114859759342597481028821024),(331,63140865383266934065693321275441217602),(338,134706416484541),(346,133055538471123),(366,1657393389530579023),(414,14794739153262386675778),(417,127008962691278),(423,2028456387322359838346025126608914),(425,37782289566731082144284704),(426,37782769146048201573662752),(428,12027664488512367419398),(429,12027736546106405347334),(430,12027736550504451858438),(437,128108541427911),(441,1058459725644046478),(447,8966135552647921811606),(455,8966167083895043580058),(457,8597119583838905966732),(463,896368328807712184897381187660),(464,1486246156383649867),(465,1486246157188956235),(487,129207784546474),(509,1657393389329047629),(520,14027440272),(521,193520221151264),(526,1860037229746470986),(531,12470512451469814947858),(537,133055739773139),(546,963208628226785770182269026344),(547,117269494144196338226946082),(555,1094503917571219669),(563,133604757168309),(587,9003105606939157643476),(592,73450729886136926427529384),(610,2515266406971510306941989988876316),(614,14832844956),(615,193519952330769),(617,64681479339959740732407840),(623,37782879880568485152423968),(625,500948817568197987386811588043083321049132),(626,963870386419318807),(627,194621209362531),(628,129204361674911),(630,15705358563),(631,16242229475),(632,16242262243),(644,6511235379275671625290095033679932),(662,8966176069101918019757),(663,1621353597059530792),(667,128108541313192),(669,6863017558368784269427),(678,1058460275534569670),(691,2515288693821595292415957181939756),(693,15906717868),(694,15906472108),(707,932347937874485393),(721,1675403390463148084),(724,134706416484532),(731,1751962934055714870),(735,8412701700842472407194),(736,289712427268365146958739079202),(747,1751936541212688390),(748,1860046026913366058),(749,1769950939722170374),(750,202866069995552),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(755,3023169),(756,750253929316182053738829234190),(757,3547451),(758,37782916774058281973399612),(759,14499591230488700059682),(762,3252489),(763,3318025),(764,3350793),(766,3219725),(768,3318029),(769,3350797),(770,3318031),(771,3481873),(772,3514641),(773,3547409),(774,14647165183078376472610),(775,129207784661162),(780,3449113),(781,3547417),(784,3514653),(785,64987511112381206024683534),(786,129758144053323),(790,3514655),(791,1950141653927059470),(792,14794739135668052885538),(793,14499591248083033849922),(794,1801502529956790326),(795,1765473732937826358),(796,1819516928466272310),(797,6936818046562217615533),(798,3186983),(801,3186987),(802,3219755),(805,3350827),(806,1860013037537509390),(809,13960339654),(811,3837283081693209870350),(812,282280554095039643588122443794),(815,3383607),(816,3547447),(818,2842945),(819,18136064235226508149735462),(822,37782879880552540019073050),(824,3350845),(825,47525417885100442990887960881211252750),(831,3547457),(832,3187015),(834,1837531326975754294),(835,14647165200672710262850),(836,3219811),(837,14942313105852063088706),(838,15052993570294320398402),(839,3219787),(841,3285319),(842,3318087),(844,4340745174649612746463786488528945),(845,3187019),(846,396360199998488593),(848,2842959),(850,3023183),(852,3481935),(853,120960977617103),(855,282280555275775397087943393298),(858,3383639),(859,3449175),(863,133606502392039),(864,2842911),(866,3514715),(868,120960977551517),(869,11585118278274758623261),(872,124829560836974808341798986),(874,120410617757883),(875,102266997989527),(877,824256049930616982),(878,37783211994004011390222362),(881,3383655),(885,1094503916765667511),(886,1860046026913169450),(887,2973999),(889,32342381650910976496230442),(894,11806208973589243494429),(898,1360181105307025455),(899,109411771653769707727052827),(903,35365286459720864111280180),(905,106397794942985758702829582),(906,3984857043629607616544),(907,1562766664964194318),(908,1382641371768307718),(909,101167351906343),(910,7018295619367111311143577739411482),(911,133605831188693),(912,133605831123122),(913,24181431311140196295327758),(915,1044962122311065769),(916,127008761110697),(920,15839617250),(924,1589806406348177440),(940,486437141489123345),(955,127008761307337),(970,1094503917570736158),(984,1049465170907709608),(997,1026942225639629000),(1003,129206576603278),(1004,111611168940174),(1005,113812742340767),(1006,129206576603281),(1008,100067437764751),(1085,1094495120471548102),(1086,13429788191944845393964),(1087,11678122033),(1088,183623744045126),(1089,125359158403281),(1090,113813011112078),(1091,11142049619144025038865),(1092,3383583),(1093,2629919),(1094,1445673074652561430),(1095,2535566149850778673622334185013280),(1096,1292568831210160160),(1097,10551947470165694996502),(1098,118211460325577),(1099,932357836364963985),(1100,103916332564659),(1101,1292568830941724704),(1102,1094503917638443206),(1103,3383599),(1104,1585315452715278367),(1105,8486484160886587252763),(1106,2892063),(1107,1589788262728384526),(1108,1292581476936196127),(1109,3383611),(1110,126453501706321),(1111,86871082934302),(1112,1035928531555958934),(1113,1445681871819456550),(1114,1058466873409683663),(1115,100615380738099),(1116,1026940026280878283),(1117,8412692695292820635790),(1118,411078048925814595148352666896638757109794),(1119,1026937277300465809),(1120,1035945575932575886),(1121,3547423),(1122,111526358554691710335696904),(1123,1058448728514674830),(1124,1094477526137757846),(1126,37782879826509344557883406),(1127,1441187618644942880),(1128,2482463),(1129,101167351095319),(1130,126456320155706),(1131,193519952273425),(1132,10551947470165694996494),(1133,10551947473466041819150),(1134,11142315338119512449038),(1135,747772005199160331514836926478),(1136,8043712770668483002454),(1137,968374535870169230),(1138,11806479192865622130736),(1139,8412710711340798976150),(1140,129758144102575),(1141,1364608281359892494),(1142,1288059732078305294),(1143,102266998014131),(1144,1445688469694529562),(1145,1445688469694595114),(1146,7490080713748104462364),(1147,1445681871819423758),(1148,14508844000472858901004302),(1149,8523422700980246069390),(1150,1044962122311065775),(1151,19647258394216945615552526),(1152,1103511116020621519),(1153,3121505),(1154,932341340871843994),(1155,96720780746995556891885600),(1156,106695673542755370721206346),(1157,3514721),(1158,2892097),(1159,176477790928928),(1160,3394561233270834855965),(1161,3514703),(1162,24181431311148993462222862),(1163,24181431293134594952708110),(1164,157786093256736),(1165,3121473),(1166,3383643),(1167,2892123),(1168,2842939),(1169,3416379),(1170,2580767),(1171,86322065391674),(1172,3121499),(1173,228704593248288),(1174,2028448957264014187371642338213922),(1175,1040449725382910154),(1176,1589806406616612896),(1177,3481903),(1178,1414228693312036890),(1179,3023135),(1180,126456253759655),(1181,14362787904),(1182,117659959279646),(1183,3547439),(1184,96768768712846),(1185,14362787964),(1186,1040432131183337622),(1187,2892119),(1188,3416445),(1189,113810192195738),(1190,932341891634380959),(1191,963869287847886934),(1192,14315123807345938333762),(1193,98967590600828),(1194,120960977592474),(1195,96218006151322),(1196,133606032556210),(1197,16309330098),(1198,12617998514),(1199,102816283836559),(1200,2892079),(1201,1589797059895279630),(1202,96217939001494),(1203,102816082550934),(1204,87420771614784),(1205,1062978718233223343),(1206,932341340804694166),(1207,16242098240),(1208,1094504467595583658),(1209,19647258394225192422604814),(1210,1040432131049119886),(1211,3383631),(1212,3394561240968422752270),(1213,1589814654229069838),(1214,3416411),(1215,1040449725382910094),(1216,968388282987126926),(1217,1044962120432017583),(1218,2744607),(1219,24181431293125797785845777),(1220,24181431293125797785813006),(1221,1040432130981970062),(1222,1040443126635159694),(1223,7896143326083057901743),(1224,85766269542459),(1225,8486340029205837258813),(1226,8929061886975671803965),(1227,1094503917571203273),(1228,19647110820264355939139598),(1229,16309330130),(1230,102816149790862),(1231,113812004274351),(1232,16242098279),(1233,3481969),(1234,233653200879664),(1235,23879015370781403396653070),(1236,129206173802669),(1237,15906513068),(1238,14295900304),(1239,3383659),(1240,1360178899908419598),(1241,11806208971939372072977),(1242,19647110820272602746191886),(1243,792727553399988360),(1244,3984978662262573498410),(1245,102816753819802),(1246,1855518784631537696),(1247,19647258443769736931311642),(1248,117653516066849),(1249,247613398103517356855681761286),(1250,247607957051759260403119570950),(1251,2170465435547780508135207559380998),(1252,11142315338119445266446),(1253,1288112508703596570),(1254,19647258394225192691040270),(1255,4612167954170420625456),(1256,15053106169082238533698),(1257,102816284008621),(1258,121510196510876),(1259,6863008486290155315225),(1260,1715904447336824858),(1261,15772434587),(1262,129207784259693),(1264,15772434575),(1265,1058448728581857422),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1269,96218408771726),(1270,3416427),(1271,1711436585058926652),(1272,1026942225236975816),(1273,1035946125889749142),(1274,1094495120404332698),(1275,1657393389530382384),(1276,1040449725315760270),(1277,486445940266885152),(1278,702630265642000443),(1279,96768768606367),(1280,8966144560948835467414),(1281,936862535503962271),(1282,96768768565390),(1283,99517681959056),(1284,837728358858350635),(1285,1067478470241165512),(1286,129204361674894),(1287,3984857034282886316046),(1288,64987400589598832329089183),(1289,87971601793169),(1290,1094477526070509718),(1291,1094477526070542490),(1292,119311374598343),(1293,3394597262067920928800),(1294,3023201),(1295,1094495120471548054),(1296,1292583126337929242),(1297,1094498968963555482),(1298,1058466322915647686),(1299,6715263390866586460175),(1300,3394597243924032733206),(1301,11584965138294637936671),(1302,120410617782426),(1303,10551929440923711389721),(1304,1094498968359362743),(1305,124807925784691),(1306,27808651491856696322809878),(1307,2332724719933924086383570313297926),(1308,127007620407462),(1309,1292566082363932698),(1310,14765744338),(1311,11806479192865420607517),(1312,986391685037965471),(1313,414379549531914254),(1314,1630371791766306890),(1315,7674741838959682371724),(1316,1585317652208025623),(1317,15938378736838400802830),(1318,247615514129579597174357114886),(1319,104576031414278396255133725),(1320,134702725243050),(1321,157785824821280),(1322,3246987262537337356302),(1323,66498742345067553988231308),(1324,10551803340134145040406),(1325,62871522110316105037914252),(1326,1040449725517127830),(1327,1558314196654440474),(1328,13960339611),(1329,190771442155552),(1330,3394610785512663023642),(1331,986402131606118542),(1332,1099011914909311159),(1333,133605830877365),(1334,1945599024791339022),(1335,202317388111945),(1336,986376289995956366),(1337,133605831139541),(1338,113808983597131),(1339,1589814654229102662),(1340,3246987288378746650656),(1341,102815746965565),(1342,11806479192865622130720),(1343,3246987262537337356310),(1344,202317388120143),(1345,128108541313191),(1346,194070782279728),(1347,7453250304037310570638),(1348,1094503914618151066),(1349,126455716888743),(1350,2974049),(1351,228704593313824),(1352,8412701696994047139994),(1353,468422742979641361),(1354,133605831123154),(1355,1562782060006162458),(1356,8486475169637500305608),(1357,1040450275608510671),(1358,113810125045910),(1359,309517654212968340240143351840),(1360,113813011087519),(1361,4612203982417885093917),(1362,8560329705974331457736),(1363,1058466322915647630),(1364,716158662750642318),(1365,1589788262728417302),(1366,827009236169709322316370542671),(1367,4612082370932482768925),(1368,8966104026902922125513),(1369,123617277192009961460531234),(1370,468422745127256096),(1371,247605539200129040543652315170),(1372,11806479192865622065184),(1373,1585335794150318160),(1374,133604757135541),(1375,134155989614649),(1376,202317387915312),(1377,932332544577454225),(1378,190771442090016),(1379,73450582312183786861117594),(1380,1630397080600928354),(1381,12765561280205473407007),(1382,12765561280206010277917),(1383,414374601393692689),(1384,3246987288378477903886),(1385,11806208971389683367961),(1386,13423141001),(1387,37782916841612276182507549),(1388,104576695564619044209549341),(1389,1914098568290648138),(1390,233653469315120),(1391,133597307232307),(1392,14564376781),(1393,968387731620356250),(1394,7708172377343631389729685710012442),(1395,134156726722611),(1396,1950076232918024206),(1397,127006881423399),(1398,24181431311140196295327761),(1399,2914918847612801204241),(1400,127008023118031),(1401,1094478076094898330),(1402,202325776531504),(1403,4612208486017445355549),(1404,37782879880570134554337340),(1405,1089990971021189321),(1406,27808651527870649867649046),(1407,114363102478507),(1408,19647258430245742634549270),(1409,3984965138268276998214),(1410,1044962122311327951),(1411,129207784677578),(1412,1094503917571113162),(1413,1058470171944542412),(1414,118761685827607),(1415,127006881423459),(1416,71032288041170947294339158),(1418,37781330205425513064038426),(1419,1878069771875745852),(1420,1657393389530579024),(1421,932333094467485841),(1422,118761685434451),(1423,3837283091039662768160),(1424,12765709898993713274909),(1425,66498742345067554189582476),(1426,114363102478481),(1427,3357703773920434716701),(1428,12766097217358431739983),(1429,827042477460455760500823244872),(1430,235851418894416),(1431,282280554205729115229634494482),(1432,2744641),(1433,1441187618913452057),(1434,1878069771875745884),(1435,1711436585663029340),(1436,32040223946947669793529928),(1437,118761684885575),(1438,990912328505090250),(1439,8929206035155875692742),(1440,1558361475721682970),(1441,1751958533056069675),(1442,127008761372873),(1443,3724379633863331451581623626217549261437100038),(1444,15089887047994768236578),(1445,1094504467595583690),(1446,1504253408134668358),(1447,827043686533867342118183862342),(1448,1630361895557636173),(1449,133605428519127),(1450,259998239548003133278107533346),(1451,9003056061295472607383),(1452,209463139827744),(1453,4612208486567603830816),(1454,176477790994464),(1455,1094503917571096746),(1456,1094495120404332701),(1457,129207382007967),(1458,129207382007995),(1459,562998336295403549),(1460,127008761258150),(1461,100061799997494),(1462,1089973926376104090),(1463,3394561215127013769238),(1464,103366643761309),(1465,129205234262173),(1466,777500098112323837167787278395),(1467,37782879826512643830841361),(1468,202318528970829),(1469,133603280773303),(1470,932341891634380945),(1471,1094477526137757862),(1472,6715317473095985897526),(1473,122407096840658888262115334),(1474,1026942225773822109),(1475,103366643802266),(1476,262473513392659557448776220706),(1477,11621863147636018077725),(1478,16242229430),(1479,454634856505781752285016908601761049657410),(1480,128108541386920),(1481,125358889951436),(1482,12323397936969086001226),(1483,4612172451171568713757),(1484,8560329705972183711912),(1485,1089973376687325334),(1486,193528609767456),(1487,27808651527886044909617178),(1488,1058448728716075162),(1489,127008023060630),(1490,37782289530702285125320736),(1491,129758144315579),(1492,450637680314046471085530415136),(1493,13355969693751284949066),(1494,14020088505352482938909),(1495,129205167079578),(1496,11806208973589042167833),(1497,122105197422654854925770786),(1498,102816485294234),(1499,819754099772031030),(1500,8670879537985821458572),(1501,117659958239255),(1502,1058449279075868826),(1503,37782289530702285125312529),(1504,113813011087535),(1505,119861331804371),(1506,1035927981598785678),(1507,37783211994019405962379296),(1508,1044962122311000233),(1509,936862535235526815),(1510,1589821252104241226),(1511,3394610785512663367712),(1512,133605830910133),(1513,1040428282691272873),(1514,10551947455322220896270),(1515,8523422699330979070151),(1516,1441255788969852960),(1517,711654505246343185),(1518,19647258443765338347929626),(1519,103915862720668),(1520,103915862761628),(1521,1094498968359354550),(1522,1094498968963571890),(1523,8966135553749580988598),(1524,2028404386888390116774549011972102),(1525,927784408554348599),(1526,1040432681274695830),(1527,968388282986971311),(1528,1040455772025569454),(1529,119852807757857),(1530,15906611372),(1531,1040455773166624934),(1532,8412701699742960402574),(1533,8523422700980582056135),(1534,8523413693780991590574),(1535,8929260061856581927062),(1536,4612167936026263920666),(1537,837748699420827695),(1538,129206173646957),(1539,121510062260368),(1540,125908511481958),(1541,11806208971389616259097),(1542,114363102503054),(1543,1044962121573064870),(1544,1058470169796755610),(1545,1040450275608436886),(1546,57124143269719434202447886),(1547,8929210537655118815386),(1548,120410080493661),(1549,8670956114023967588506),(1550,87971601817742),(1551,15435751488),(1552,15436791872),(1553,1053910488633172043),(1554,927828394320977935),(1555,15436529728),(1556,126457663111246),(1557,1657381842778980369),(1558,10604380193),(1559,14942425704639981224002),(1560,15436791990),(1561,12987489715424695353423),(1562,1441187618577834009),(1563,7600896314770914394139),(1564,1585335794216992797),(1565,160949132097932079029763121166),(1566,119861130215514),(1567,12214829159),(1568,15436529788),(1569,126456052301854),(1570,183623744045070),(1571,113254932553775),(1572,134154445988024),(1573,927828388952268815),(1574,19949416053143706691321862),(1575,1089970077414260850),(1576,837768498281513018),(1577,986391134678106271),(1578,96768768688283),(1579,103366643761311),(1580,846779546095444138),(1581,846779546095444141),(1582,810742502202261534),(1583,37782879876060487411433486),(1584,98967590600768),(1585,1040455773099507878),(1586,1094503917638443174),(1587,102816753819818),(1588,101716571013289),(1589,121510666354899),(1590,842269349196808334),(1591,14631010397),(1592,468424944150511648),(1593,788221204926480526),(1594,1860030631871332366),(1595,896333272873609994038250315824),(1596,12322906976431257542726),(1597,12322906976431257542670),(1598,986391685037899935),(1599,103366643679391),(1600,1094495120403939471),(1601,127008760971369),(1602,833262699832221838),(1603,1630427866926506026),(1604,1053929182612791326),(1605,972895731106365598),(1606,129207382007965),(1607,8670960626968637456412),(1608,117661569327182),(1609,12416573609),(1610,819741997962567710),(1611,100066162270238),(1612,133053122068510),(1613,86865780940830),(1614,117658348216350),(1615,126454441336862),(1616,12765628834750780792858),(1617,990912328639144093),(1618,13355929156955920621615),(1619,981871588574732318),(1620,86871887847454),(1621,1094503917571219657),(1623,127008760996006),(1624,8597218685024632193230),(1625,128649974718551),(1626,133048558100567),(1627,1504245710948802574),(1628,968374536943952026),(1629,11812593830),(1630,8929061902373466046630),(1631,1058472916629209118),(1632,1058432781501906974),(1633,968376736504078478),(1634,102816149790879),(1635,115459191160925),(1636,31738066279019207557824551),(1637,18112759891526742782501747786997104674),(1638,129758144315435),(1639,7600878243190485016591),(1640,193519952715808),(1641,119861331779735),(1642,134706416558269),(1643,8670996655768945770638),(1644,113259362353233),(1645,1035946125620854867),(1646,851281496925184150),(1647,8486475169637231820950),(1648,1878069771271635004),(1649,4612167954170353516576),(1650,73448995856160252103032896),(1651,1630371791766306858),(1652,1035945575932321934),(1653,85766202204185),(1654,11812593819),(1655,1058472370967756987),(1656,129207784276138),(1657,1058472370632253582),(1658,8634098664021563957402),(1659,4612167951969249656849),(1660,12765628834200420999194),(1661,13355924648408021327914),(1662,1058442681200779430),(1663,73450729886136926427553966),(1664,124806650757288),(1665,8412557571359201657000),(1666,134706416476340),(1667,1089984369185931345),(1668,11695686131284848214050),(1669,56826413423923039533088822),(1670,1099011914909573335),(1671,123615100178952994481725446),(1672,4612167947022252638237),(1673,123615100178952994213257234),(1674,990912328102273181),(1675,129207314825403),(1676,68915671624569631903293594),(1677,842273747780321437),(1678,1094478076094898346),(1679,1589839395119824944),(1680,2028448957264014187378789700739106),(1681,1103498469489172659),(1682,8670933588330389618716),(1683,202326045163568),(1684,129207784317098),(1685,711647909250457630),(1686,747804643539490373091471999016),(1687,1040432681274720431),(1688,69823878640316744065187990),(1689,117658348314654),(1690,1040418382992457758),(1691,8523364137141049614495),(1692,8375664084311025746090),(1693,124806986391724),(1694,133605361377451),(1695,10551929462364255281166),(1696,255043154070035871857494974481),(1697,927840490828922958),(1698,126458467868762),(1699,981870484633411611),(1700,86446239585456102966550542),(1701,126456320385082),(1702,12322888955985366671374),(1703,128658296430698),(1704,133056612319338),(1705,819754099772031091),(1706,96768768655403),(1707,8929151935873978343439),(1708,827014676003959742973000204302),(1709,68627358840714616415199425797950881832),(1710,15435489304),(1711,126458467663927),(1712,15436529779),(1713,119858982183002),(1714,9663946781),(1715,711654509138894875),(1716,6862891406993494630427),(1717,963872585442344983),(1718,225322920576877649162462814222),(1719,1035926881885814886),(1720,7896138817533949689937),(1721,225322920576877649162462814225),(1722,3394556719773790756886),(1723,12322780866295170981919),(1724,3367548648892260790728930442054176270729756678),(1725,1094498966815842487),(1727,1441187618913378336),(1728,11806208974138932191257),(1731,15906209933),(1732,197919140020263),(1733,23878056036510077672480790),(1734,539805937133561809179447034001),(1735,19647110815760756311769105),(1736,16242098231),(1737,11806970107764993884208),(1739,1099011913835569335),(1740,27808651491857247890653210),(1741,6936696433977169379421),(1742,10551749296938616569873),(1743,86441553675605619815735313),(1744,7896143323326627561488),(1747,129207784399023),(1748,15772434541),(1751,1657518184167186464),(1752,747805852612901954708832616486),(1754,123624471935642052732657712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539076,get4 s2539076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec5888b8f1069 0x14a42858563096a 0x209c2bc857709b6 0x9b4308c84d108e) (w 0x19ec33e89a31216 0x7d468e82fb064e 0x212c4e080d91002 0x21344bb80ab09d6)) (q (w 0x13ac42540ab8fa6 0x20d206cc5b31b22 0x15541d183b11656 0x8bc34f868103b6) (w 0x12ec664868712a2 0x21142ad856306f2 0xd542bb84dd09b6 0x227c4238827174a))) (q (q (w 0x19ec4d1884d12ee 0x270455c867d1216 0x10242848da084db 0x1a0e1fb840507fe) (w 0x2ac1818ab904da 0x3644e089a10fd6 0x19246d8426d909a 0xde425d8c2f1992)) (q (w 0x137426d85630aca 0x268c48585790aee 0x2d3a465c67b0cfa 0x2c444e8883506de) (w 0x137426d84b5097e 0x1a8c4268847104e 0x18f40f28d5a93bf 0x70430685df0c8e)))) (q (q (q (w 0x277c36989a30af2 0xca4185830f058e 0x209c4658db5064e 0x25dc44f87bd108e) (w 0x232e40089c10fd6 0xfc40ed804b1399 0x10141fb85090aaa 0xfc24efc3ff106a)) (q (w 0x1c72382c5550e0a 0xe542a782f701c6 0x277c17d87050a9f 0xfdc4e0891d113e) (w 0x8ca38ec3ff106a 0xfc42cf804b1992 0x156c2a585750b9e 0x19ec4a489a30e3a))) (q (q (w 0x268406c889f0cee 0x2c44203840507ee 0x152e42783ff106a 0xc9c17d83111a49) (w 0x9b440088cb0a96 0x1fac05589a11382 0x1552136c84d01b2 0x2e3c0ed88350762)) (q (w 0x156c2b184bb045e 0x211428685290a16 0x2e941aa857709b6 0x25dc44f8847104e) (w 0x242c33d89a3109a 0x2ae43418ab90cfa 0x212c3f580ab0606 0x36413684eb1382))))) (q (q (q (q (w 0x242c308454b909a 0x184633d867d1346 0x9fc19382fb12b9 0x142417d854e8d07) (w 0x136414b855b0e0a 0x101c1ff88351622 0x252448583f7080a 0x1a0c33b867d0c22)) (q (w 0x212c4e0854b1002 0x2ac136857b09d6 0x25dc44f8847104e 0x213406c87eb123a) (w 0x2ae0cb881510a2 0x9b640089c109a5 0x2ac1368c7710a1 0x136a055c815135e))) (q (q (w 0x1d92136c5770b9a 0x209c6da868d090e 0x20d458884d9108e 0x9b4202840707fe) (w 0x270455c83271002 0x19d440a884d10a2 0x9b605586ff0d9a 0xc9c185830f09c5)) (q (w 0x1bfc33a88511382 0x9b429c84ed0a0a 0x2ae40a81970156 0x159a0cbc063027d) (w 0x7dc120426d8792 0xd9a271c9e109a7 0x90c5b4852500ce 0x17542b784da8a13)))) (q (q (q (w 0x213412384e28a97 0x1faa2a7c2530fa6 0x91c2a780d904d6 0x2ac12987d3109a) (w 0x1045dc40d9902a 0x1e0c08083b700be 0x153e25a84c3108a 0x19f44a4890b0a95)) (q (w 0x156c474454b8cee 0x14522b7c5d50acf 0x20d42b88d71069a 0x1b8c485841309b6) (w 0x153c2b787250e5a 0x3644258cbb032a 0x1d14123817b0606 0x2704428884d04b6))) (q (q (w 0x205405582530fa6 0x7d402f824081b3 0x1f4c12380d91002 0x2ac12d874504a6) (w 0x267206cc84d102a 0x3154255454f80be 0x1514422839503b6 0x26bc25784b5148a)) (q (w 0xc0c19286750a96 0x5ec42889c10aba 0x2ac12987d3048e 0x2f1a0bdc0d9102a) (w 0x1c4419d83790b46 0x2d245aa85710677 0x15742d782c90d32 0x14240d388510fd6)))))) (q (q (q (q (q (w 0x91c3de88470a0a 0x94c3e9825904ae 0xc7406c825b0e8a 0x142640a80ab0642) (w 0x253c2a5c05f1281 0x1fac65d81a114d6 0x142442585b31342 0x94c3e9824702f6)) (q (w 0x2054055825b0e8a 0x2d2419d8b548a13 0x15c413587eb0592 0xc74190855d0d32) (w 0x15ec282817b10a2 0x211c28484f109da 0x96412b82470f7a 0x205405582530fa6))) (q (q (w 0x1d1206cc0d90a72 0x94c3e9825b0a9e 0x20040558247102a 0x12d426d40ab81b2) (w 0x5ee036824081b3 0xc762f1869706b9 0x19da190c3b719dd 0x3e4509433b962e)) (q (w 0x15be1d983f08a13 0x25b22b8c1a3195d 0x96c615461181c6 0x166c39084308d07) (w 0x1a6612382408d2f 0x1c162ea853f0939 0x1c464a4897d15c9 0x222438ec6cd0825)))) (q (q (q (w 0x36620480d88e43 0x23c00783751385 0x136c2e983c70896 0x44c099813109b2) (w 0x18b44858725022a 0xb8c33588ab0c42 0x23e18480e70986 0xf1e07984b516dd)) (q (w 0x2b32310c4051a41 0xaa41714745896e 0x301c1f84765864a 0xabc17047d3910a) (w 0xabe44f88ab045e 0x239415482ab0ccd 0xabe18182af0cea 0x174a333c0ef0bad))) (q (q (w 0x1542f047eb896a 0x15d41bb852e906b 0x211e103820f0aee 0x1c42465c8d10461) (w 0x2fe2474c4b501e6 0x25062ac89e1006a 0x23a6079893511d1 0x122a19ec33d0c69)) (q (w 0x1552245c6330d7a 0x151a35ec213043e 0x26bc0ef855d111e 0xc0c12983270cea) (w 0x253e0ef82e0911f 0xb94170809b165d 0xd441fe83e49383 0x277e351868d0746))))) (q (q (q (q (w 0xb8a572c52711f9 0x2224455889311a6 0x234e07983270cea 0x15e20eac1d50e4d) (w 0x54333472787fe 0xa6c15082bc9623 0x2cbe02c88d89627 0x32f25b4c4b90e21)) (q (w 0x141c2ba4bb98342 0x301e2868232978f 0x9da63bc0530461 0xc5c5db47198e32) (w 0x229c26e4cad862a 0x32be0f98b70914f 0xc6a677c34d0a45 0x348617a82f9042a))) (q (q (w 0x6a692c4050e1d 0x6541168d5b8486 0x1c62116c2470096 0x2aaa04dc1790136) (w 0x1c6653284d908d2 0x1c64230846515f9 0x25dc69f83e88e33 0x2aae36c86cd1186)) (q (w 0x137423284631311 0x342418949899556 0x2bf603689e89557 0x1552684c04f11fd) (w 0xc443c045698ad2 0x34261288d089ae3 0x35f620483ff0e85 0x148a514c0e91451)))) (q (q (q (w 0x1545c14d838a66 0x365622c8d229b0b 0xd2a6d0c5b50eb5 0x9741204da38a6a) (w 0x1e5a6d5c1e71b4b 0x6546774ccf999e 0x117c5dd80bc9b5b 0x36ce1688184817b)) (q (w 0x2e46dac0590269 0x97c0d082429b6f 0x36ee2f385749b73 0x2732514c4b71451) (w 0x18aa6dec25100a6 0x94c5604add95ba 0x36fe1db85549583 0x370640980530e7d))) (q (q (w 0x370e5608a1d0825 0x37162098a1d1501 0x104a6e3c2531895 0x297a542c3ff150a) (w 0x12d43a34dc9873a 0x329c3d74dcb8ea2 0x37362578126994f 0x373e209890d119d)) (q (w 0x374626084bd0d19 0x2f526e9c4af09b5 0x3cc38c4dd59186 0x375e2d6878e8e33) (w 0x17fa6ecc1a51979 0xb1c16145f58bea 0x17fe1198329032a 0x19ac193822b05c9))))))) (q (q (q (q (q (q (w 0x6945bf4ddb8cfa 0x175c0df85de9bbb 0x377e185809a837f 0x378642d84b70f1d) (w 0x362a6f1c4b50e31 0x19326f2c2ab055a 0x31a326c6750562 0x19d43b246138c26)) (q (w 0x1d9631388891246 0x12626f3c1c70a3d 0x16bc6604de98cca 0x28dc24d4cc18b66) (w 0x12d44394a37893a 0x37b62ae883e9bd7 0x37be3c083151a85 0x268442585ad10e1))) (q (q (w 0x375e6eb87829097 0x6aa6f8c1630f01 0x12d442c4df38392 0x77c5154df590ee) (w 0x37de25b877c9457 0x173a527c4b7149d 0x84c0c94df99252 0x37f607381329bf7)) (q (w 0x5346eacdd50d8d 0x3a45774a4f949e 0x24645ea4aef873a 0x55c39a4dff896e) (w 0x23343a84e01829a 0x2b62701c73d0e9a 0x10044c34dd59baa 0x38045ed8736930f)))) (q (q (q (w 0x1ffc02c879897b7 0x38160a68a589c03 0x1cc2703ccc10f2d 0x6540ec4e098a02) (w 0x76c2ad8a0e9c17 0x5640a9875e941f 0x326e0ac8c9a9c1b 0x1d4a6aecd5d0eb5)) (q (w 0x32a66548153029a 0x383e41e85ab1081 0x19ca708c8550325 0x2072339c8c30c16) (w 0x1d240c94e138b56 0x1d4c0b387348e93 0x8645a54d659aca 0x130c4214e1596be))) (q (q (w 0x13c09a4e178f02 0x1dc424288509c33 0x387600f80da9c37 0x211642285b110ad) (w 0x387e42885b110e5 0x388641b80530e8d 0x210a711cbc31579 0x37b42ea4e259bda)) (q (w 0x385440f4e279086 0x28ba714c395073a 0x116c0564e2b81c6 0x2c1a08fc11f024a) (w 0x116e25584ad0b22 0x11f2716c9ab0aa9 0x3cc42e4e2f8a36 0xe4423d4e31901e))))) (q (q (q (q (w 0x13621c8c02503a6 0x3cc39e4e3398de 0x4d4098804f0e8e 0x38de0718a7e9c6b) (w 0xf7a71cc101094d 0x77c43b4e3b8102 0x6246ec4e3d901e 0x1641ff88a69bb3)) (q (w 0x1b342008c74914f 0x38fe1b2847a98eb 0x1562720c5ab10e5 0xd9445d4e4383f2) (w 0x391e2398a189c8b 0x24fc4bb8d4d0465 0x30ac6a6c70b0dfe 0x10244fb4e4984aa))) (q (q (w 0x2a4e12a8a929c97 0x393652c88930f09 0x393e0d281d10a3d 0x64a475c8eb0461) (w 0x16c44264e518f12 0x102439a4e5390de 0x395e659884c9cab 0x1e0a4a5c0f91295)) (q (w 0x200272cc78b0b62 0x2e5a400c75d090a 0x12143c14e5b8aba 0x1ac3eb47838ea6) (w 0x2e2e5c586ca9cbb 0x5023ecc05d0fb1 0x398602e8e5f8192 0x2802731c06b11f5)))) (q (q (q (w 0x266e21781071336 0x20c044838d0049 0x39960178140871b 0x39a60648e67827a) (w 0x361a6abcd570e9d 0x8a443f4d87844a 0xe3e27f838e9cd7 0x2f22a5c25d0a95)) (q (w 0x5b428440bd854e 0x2b1e13c8ac68a13 0x2d5266ec2a119b9 0x5dc55b4b5589ee) (w 0x9b627c826c956f 0x363a684c1551a11 0x5245774d8f82aa 0x23e0a6808e95df))) (q (q (w 0x9ba423c181108d 0x53c339426f82f2 0x80e0bb82028ce7 0x28a2736c4eb0b25) (w 0x58c5574a29829a 0x37fe0a68dfe955f 0x64a09cc1391985 0x9543a642198432)) (q (w 0x53c3b34e6f83be 0x2f52738c7a30e8e 0x21743c8804f0292 0x29625eac7af0ea2) (w 0x100c4664147828e 0x39d61118cf09ce7 0x33ca73bc26b0035 0x12d426c4e7980da)))))) (q (q (q (q (q (w 0x39f612a874a9cf7 0x24b2586c34d1619 0x372a496c52b0a52 0x76c1724e7f8812) (w 0xb8c5738acc9d03 0x2a62566c8ab123a 0x6245dc4ae78856 0x39ce12a8e729773)) (q (w 0xb8a741c42f0949 0x2c72742c30901ce 0x40cf4b1d88fe 0x5e42f786590c7e) (w 0x13d427c8ca48003 0x81c14581b10002 0x237451582e5046a 0x248c4f6893303be))) (q (q (w 0x607986270c56 0x1eaa0bcc0ff05e1 0x247c65041b191be 0xa2e07684b70826) (w 0xbc602c8001165d 0xbca27ac157099d 0x64a46fc2bd046e 0x1f5c6be4ca583ce)) (q (w 0x38b43eb4e8787ee 0x315464047d7876a 0x134a716cd3d0482 0x326c3cd44d380be) (w 0x1040b74e899c1a 0x1cfa045c08b010e 0x371c11a4e8b82ce 0x5a43ae4dc7845e)))) (q (q (q (w 0x87c4d54e8d8ff6 0x1b4120855507e2 0x33424d5c1f7076a 0x2d643f54e8f9216) (w 0x4045484b59896a 0x3a4e20683ee9d23 0xbe417a81db1829 0x41407f8772982b)) (q (w 0x22ce45983269d2b 0x1d7a74bc5e7119d 0x3e43a94e8b9d16 0x126c21f8b389d33) (w 0x7dc3074e9b893a 0x3a761238c548c1f 0x1e7a6fbcdf7102d 0x1ea274fc81302b2))) (q (q (w 0x245a750c81d02b2 0x49a48bc50b0a1a 0xbf44964ea3853a 0x268c193857905fe) (w 0x24745a089f2925b 0x104c5b786cd015e 0x24b43154ea587fe 0x31e2496c8890cea)) (q (w 0x117409346a18d42 0xd042268cde9d4f 0xe457f4ea9886a 0x3aa675489f295ff) (w 0x138e0fb8d2909c5 0x34a617b8039182d 0x3aae41184c30ef9 0x3ab601b802f1181))))) (q (q (q (q (w 0x3abe0b581690e65 0x132a758c0ff1951 0x56440d4eb38e3e 0xc0c4744eb58f4e) (w 0x22dc1714eb79246 0x22de33e866b064a 0x3ae61d885bf1449 0x57e0ef88f102bd)) (q (w 0x90c12281cd1949 0x382627e8e0891e3 0xbe275dc1071539 0x42c60b4ebd83e6) (w 0x25560838954982f 0x12aa75fc46f0949 0x2cf2760c3ad0216 0x17ac1724b3d8766))) (q (q (w 0x233c12988f69d87 0x3b16129857491ef 0x257a763cb771005 0x257e661827f020a) (w 0x1e7c3c08e850ffd 0x3b2e01a84a69d93 0x1bb26aac2471aa9 0xecc60b46ed83b6)) (q (w 0x2f605e84e49d9b 0x24ba272c53d045d 0x157459a453d876a 0x39ce0298e72966b) (w 0x19da767c25b139d 0x2fec43d4ce199c2 0x3b462ae854697f7 0x11da769c1f31789)))) (q (q (q (w 0x2ddc40643818702 0x1cf276ac74f10ea 0xb3458f4ed784b6 0x3b3e1888ece9db3) (w 0x6a76dc0e305c5 0x1a846504edd9316 0x1fd433687788d43 0x328442e466d8ff2)) (q (w 0xee276fc8771086 0x16cc40443b9879a 0x27bc42c4ee18fc6 0xe740ef89149dc7) (w 0x3b7c24d8ee29dcb 0x18c2773c94912fa 0x7fc27d86b10372 0x10fc2138ab90522))) (q (q (w 0x2b5a21fc3250ba6 0x207c40988230aba 0x10fa358c77d102e 0x32c23d4ad7813e) (w 0x3bae77386769dd3 0x126a776c0b70ee1 0x1443a84eef81e6 0x224c3608eee9de3)) (q (w 0x3bce2d9881c8d83 0x1fb266fc0c919bd 0x77c1574d5f9abe 0x3bde0a284da9deb) (w 0x3be6411816b09b5 0x3bee3fa85b310dd 0x205a77ec159103d 0x3cc3504eff82b2)))))))) (q (q (q (q (q (q (q (w 0x3c0604b86588d43 0x6e412b8289055a 0x2ae4192889305c6 0x1cbc33f88c30bd6) (w 0x204c07983031c4e 0x3c0e3cf8839106e 0x1e8a494c92913dd 0x3bf43d54eff9dfe)) (q (w 0x247420b8eee9dfb 0x3c1e0a987709e0b 0x246c53e4f098f5e 0x3b41848d989e17) (w 0x1d8a786c39d1b33 0x5a46134f0f82d2 0x2fcc40b4f119aba 0x3c4e0b4876c97e7))) (q (q (w 0x3c3c26c4f15903e 0xc0c713872d1216 0x3c5e4218f0f9026 0xe744f7855d0e0d) (w 0x1b344d7891d1942 0x3c6626c86cf1292 0x3c6e40b83031dc5 0xffc596cb2d0e59)) (q (w 0x96c5694f1d9e36 0x210c74f8f0295a7 0xb9404c843e9e07 0x3cc4498eef0606) (w 0x3c643d587c3103e 0x230c2f5891d1292 0x1b6436686cf0cfe 0x2cb44f7443f89b2)))) (q (q (q (w 0x4b2596c30307fe 0xe74596879b07fe 0x4b678e843f1dfa 0x8ca21fc0531229) (w 0x1c1c6504b2d9b5a 0x36b64d7891d073a 0x22366c080b71119 0x132a77ec9350e21)) (q (w 0x1d2a78fc33f0682 0x1262790c73b0b66 0x77c4a7854915be 0x26bc48e88ab073a) (w 0x14c63a84da929f 0x3be43a84adf8802 0x17ac4e04c7599b2 0x3aca66cc67f14fa))) (q (q (w 0x1afe35f84eb07b2 0x11642f589350b2d 0x1754265872f089e 0x24d6257855b07b2) (w 0x19d433b88ab1df9 0x3be61638a7c9d67 0x2a5e0798a971ddd 0x389a77ec5b30fd9)) (q (w 0x31e2791c8130606 0x11dc4bb8f25869a 0x2be44f784170e4a 0x1b3c2094f2787fe) (w 0x3cae018813e9e53 0x253e4f7894f0e49 0x1d8a796c37916a9 0x10ec1cd86af0912))))) (q (q (q (q (w 0xb8c24d849d013e 0x3cbe41c857b08be 0x24a798cb330ec5 0x204c7988cb917d6) (w 0x2fae791872f0cfe 0x94c44784d5139d 0x3cbc0718beb0036 0x1cbc39285eb123a)) (q (w 0x20fc4098f231e2e 0x328226ac839104a 0x2b5c17149299252 0x1b3c2f58ee705ca) (w 0x104c48184130db2 0x24a43e18f1315af 0x2f8a5f5c57b1d66 0x11e452280c909c2))) (q (q (w 0x2be43928417135e 0x3c5e16d839d13de 0x6c3a680691551 0x2e92791c25304b6) (w 0x3c5c1ff8f231e26 0x2fae22f8beb01c6 0x2fac789cf27103d 0x6f479644d589aa)) (q (w 0x1bfc4fb84d705ba 0x15746d683ff0d9a 0xc1c3db8813103e 0x13540dec303060a) (w 0x3acc56b4beb8a0a 0x207c3d580f302b2 0x2c3a56bc57b0f86 0x31e42a182dd069a)))) (q (q (q (w 0x1cac4bb89af1346 0x27bc2ae83ff0e4a 0x3c9c56b4b0f873a 0x6f45f58f031b5b) (w 0x117c28284cd0d7e 0x309a5f5c57b095e 0x37e46504f038606 0x96c3a54df98aba)) (q (w 0x3c5e0a2816d174a 0x3c5c79580e3173d 0x16cc0ed881d07fe 0x12bc26a80930aaa) (w 0x132c1e683d9082e 0x337c6148a99089e 0x3c0c5f584cd1e3e 0x135678f8beb19be))) (q (q (w 0x224c26c80d30ec5 0x3acc31386cf14fa 0x3a7c18180f31d6e 0x2e7e25788130f3e) (w 0x33626d6c45f1b59 0x104c5d286d904b2 0x3a245d2825707fe 0x2a5c3d28cc107fe)) (q (w 0xf641e6855503b6 0x2a6420b844f0996 0x2fac2bd84af1b5a 0x330626a8b9f1e3e) (w 0x105c4f88ccd152d 0x24d44948ad71532 0x330440d879b01e6 0x3c7c5f584af08be)))))) (q (q (q (q (q (w 0x104a49ac4d5173e 0x3bbc48e86cd1c1a 0xc0c3cd8a99082e 0x3c7c26a8b9f126a) (w 0x1cba26ac4af17d6 0x248c47449359d86 0x6a54bc62711d3 0x2fcc2094ad780b2)) (q (w 0x1afc78d872d1216 0x2e7e26a8837095e 0x96412b8ccd1381 0x252455c8a7d1e36) (w 0x1b3c2d9867f0bd6 0xc0c42984db0db2 0x132c1ec8bf3102e 0x12bc54c844f13e2))) (q (q (w 0x2e7c42b88550af6 0x135441b83ff1e3e 0x5645628aca89ab 0x2fae12d8d40973f) (w 0x30fe4398cdf187d 0x14243a881670ee1 0x1b4436684131e12 0x133435f8877073a)) (q (w 0x1354421885d095e 0x1b3478384128da3 0x30fc3d78eef123a 0x1b4478f8a99082e) (w 0x1354421885d095e 0x94c0b48ba489ab 0x253c3b683ff103e 0x2cca4a7c1bd0da3)))) (q (q (q (w 0x1b6433f881f059a 0x2c3c3b683ff09ae 0x6c2e38d370126 0x4b478e81bd129e) (w 0x117c28286bf1e1e 0x135423f857b095e 0x3a7c75b8a8e837b 0x3984788494f8f3e)) (q (w 0x30fe0a28eaf151f 0x91c4ff81171e45 0x6c61f8f191436 0x11fc25783030da2) (w 0x3c440258e5e8da3 0xe7478c8a43028a 0x3c3c26686d1103e 0x12bc26a847f037a))) (q (q (w 0x11fc2578f0f1e3a 0x253c40946d189aa 0x117c368812d106e 0x135423f857b095e) (w 0x76c2c88556825b 0x270406489f3057e 0xb34168820b0fd2 0x252459985d5058e)) (q (w 0x1b64367867f0bd6 0xc0c0b484d91436 0x15ec41c88130ec6 0x1b460fb85548aaf) (w 0x253e17082a91381 0x17540dc820b199a 0x19fc2f5894914fa 0x2d6c36c86cf09f6))))) (q (q (q (q (w 0x2cce18184d91436 0x30fe23f84af187e 0x32447181170281 0x17443f8232822f) (w 0x45c02583e90a26 0x25dc1ff86d10036 0x1b6436687e5127e 0x11fc25784d90b66)) (q (w 0x1cfa660c81d09aa 0x33040a28167151e 0x13342bd8c3f0ebe 0x4b4257847f0aae) (w 0x132c1ec83cd037a 0x6a2abc4d508aa 0xf645994a8f84a6 0x2cce257847f079a))) (q (q (w 0x3bbc61fc0af19b5 0x2ccc40b879b1126 0x1b6436688c3123a 0x4b42ab8e8909b2) (w 0x11fc2bd84af037a 0x4b626a84550996 0x20da0dec5fd0dcd 0x76c6b9455787fe)) (q (w 0x2cce1ce8a448bfb 0x298e0ac8a631595 0xb3406e8441084d 0x178c3fc80af0d66) (w 0xd3400988e308fa 0x105c52188810096 0x3cc07a84990f5e 0x21dc76f839d01c6)))) (q (q (q (w 0x20cc3e3857b08be 0x1b6430d885d1086 0x1364366891d12ee 0x12bc23f877102d2) (w 0x94c603857881eb 0x1b4408b801b0096 0x1ebc0798ea4884f 0x133442e83ff084e)) (q (w 0x1b6449f8f1f0f96 0x5a426c86d31346 0x1dc442185b30ff2 0x1afc439847f095e) (w 0x132c1ec882301ea 0x4b426a886d08aa 0x1e7c0aa874281eb 0x13fc5cc412d9026))) (q (q (w 0x22da213c4fd0316 0x1d143c044418602 0x242420944d5906e 0x1b461ff879e8d67) (w 0x3a2a3a1c1f70035 0x247438e49099d5e 0x290e6f888128e3b 0x164a565c9830035)) (q (w 0x13b477d8c291652 0x2b360768acc9653 0x10fa660cd711085 0x207c39f839d0806) (w 0x246c6bf443f9cd6 0x3366034803a999b 0x329266dc39d15bd 0x329617b82f504fa))))))) (q (q (q (q (q (q (w 0x204c40f8cdb0e7d 0x9fc064837e99b7 0x334c1bf4d7199be 0x35ce07d895686ff) (w 0x36b636189e51665 0x1bfc209831f13ed 0xffc37a89af1216 0x1b8432581e0863f)) (q (w 0xc7c522854709ce 0xe74587855d061e 0x1ffc405880f0ff6 0x32ba0f0c2290a0a) (w 0x2ada325cd730236 0xc9c2a282c904ae 0x6bc33f89af064a 0x389c680872f0e4a))) (q (q (w 0x119c65782fb062e 0x20fc41c84e10452 0x1762370c8431bda 0x389c17c872503b6) (w 0x164465782fb0232 0x37b43f48e9f0dc2 0x13844218813107e 0x12bc2bd81e10c96)) (q (w 0x167447885ca8bb3 0x252409a87eb0096 0x104c36c86cf1186 0x1acc1ce88770f56) (w 0x145c17d8e8909fa 0x11dc0578caf0a36 0x192c257846708f2 0x1ace08c8ebc8c97)))) (q (q (q (w 0x1762370c591195e 0x15ec0f086e10c96 0x96455b45d9895e 0xc941948545061e) (w 0x19fc4d789490522 0x136436c86cd0d9e 0x1fa43b18169059a 0x210c409883f1bda)) (q (w 0x3ec66c464b9072 0x12c6be862291e3 0x32c744803b04be 0x23c408c819317a6) (w 0x192c657831705d2 0x2e4c2dd83db0b2e 0x138411485d908fe 0x784370846709fa))) (q (q (w 0x2dfa2ecc4af0af6 0x17646cb81a70b7a 0x12bc2bd81e10dc2 0x20fc6f685448bb3) (w 0x68c6c1464b9086 0x2ade2b881928dc3 0x132c1a38caf062e 0x7842ec871f17a2)) (q (w 0xee407a857b095e 0xc7c4e741e1899a 0x6c599825307fe 0x1ffc405880f0ff6) (w 0x1d8c33f8c348bb3 0xbdc0ed864b0dee 0x204c3f484e101fe 0x10fa61acb7b0036))))) (q (q (q (q (w 0x47c28481451b9e 0x16342e582c71916 0x119c07f895d0056 0x2dec5b881db0036) (w 0x176423b8517186a 0x3d426681e109c2 0x2d746054b71895e 0x1fa43b1816916bb)) (q (w 0x302c3b64c359026 0x26bc67d881f0fea 0x136436c86cd0cfe 0xbdc08f81db028a) (w 0x336623f84e101fe 0x370a6b9c3ff07d1 0x336461a4d839912 0x119c2578b7b0036))) (q (q (w 0x13f45c983db08fe 0x78427085d916e2 0x2dc625780f5099a 0xa5a66cc0ff05e9) (w 0x302c24486771292 0x1fa43b18c351d3e 0x209442188131bda 0x164466c4d979072)) (q (w 0x78427085d916e2 0x2dc625780f5099a 0x35f46bf85091d3d 0x94c39789cf0cfe) (w 0x204c41f87d11c4e 0x3c4c63a4cd99086 0x25dc33f86cd0646 0xd341638d730d5a)))) (q (q (q (w 0x16442c684770b96 0xc428482f91cd6 0x37c600d813f0096 0x207c7358c251399) (w 0x76c01886f3039e 0x164426582f907a6 0x17646458417089e 0x1384744801b01ea)) (q (w 0x33642998df1095e 0x12bc27080f50bb2 0x34ec0d282bc8de7 0x17643798df184fe) (w 0x1bce25780f509c2 0xe741558323103d 0x25dc11983e71ab2 0x1b64366867f127e))) (q (q (w 0x14247358d7d09ae 0x21da191c13f0096 0x76c2ce8cfb16b6 0x1b344d782f90b2e) (w 0xd346b94d5989b2 0x32c01d847d0096 0x25dc17d8d5905d2 0x207a6acc4d90d9a)) (q (w 0x105c5e7839d1afe 0x136436c867f1ab2 0xbec27083231d12 0x35666bf88228647) (w 0x1bcc23f83231869 0x47408c82fb0772 0x34046f8801b0236 0x17645b88317062a)))))) (q (q (q (q (q (w 0x12bc07a84cd09c2 0x3a346e1411d83c2 0x203c3fd801b0aba 0x302a191c7ff1016) (w 0x1d8c0a28d7d121e 0x27ba2eccc7f02da 0x17646cb46f3999a 0x1f44409857b0fd2)) (q (w 0xbec66c45d996f6 0x382a2ecc4af0bb2 0x24fc194822f058e 0x35f477b86d90cfe) (w 0x7b421f81930a66 0x98c735802303b6 0x31fc0b682f7028a 0x172a3e8c01b01f6))) (q (q (w 0x14cc645858f1bce 0xbdc0f681930b1f 0x2f441a380ff05ea 0x33361298a8496e3) (w 0x17645e887d116e1 0xd1c1dd84af0646 0x2dc6257832316f6 0x336e26d893119b5)) (q (w 0x3abc78a8f271045 0x14247358d7d19b6 0x3c9c3a84cdb8036 0xc46de81cf0e9a) (w 0x163c17c4d9783b6 0x10fc6168d968b1f 0x163c0ed8031039e 0x336c00d8bd10326)))) (q (q (q (w 0x64a2c7c31705f6 0xc5c5e8858f0e52 0x17645b881190236 0xf6c1e983bb068e) (w 0x36d22c7c4af0646 0xaac45e45d9816e 0x35fc27b828f041e 0x94c5428dcf1b86)) (q (w 0x3c9440f4b7182ea 0x371c0ca8b710a42 0x19fc49f897707fe 0x14cc26c86d90d9a) (w 0x7b40a28193035e 0x3fc17b811f03b6 0x6c61a8bd10a0a 0x30d43e88b7b08fe))) (q (q (w 0x11fc5e88b7b0036 0x1f461ed8347095e 0x252448585d318e9 0x654119864f0caa) (w 0x39ac299859d0a42 0x334c28481930b26 0x4fc09e804b08e6 0x207a290c01b17a2)) (q (w 0x25246ac8d7f13de 0x136436c86cf0cfe 0x11fc00d85211d12 0x9fc1bf8a308a43) (w 0xc5c08d852086ff 0x163c3e882fb0232 0x1c7c26583470646 0x12bc78f81e1023a))))) (q (q (q (q (w 0x104a08cc4cd01ea 0x1384564411d9216 0x68c2b889af047e 0x273c7088725048e) (w 0xbec18a83171dc6 0xffc42c855d195e 0x1f545f98dc283c3 0x205c42c855d03c2)) (q (w 0x46441b885d1006 0x46626680f5095e 0x45a0f0c5b30fc5 0x143c599411780d2) (w 0x1b344bb89af1102 0x45c3cc81590826 0x12bc3fd832303c2 0x203c3ff880b073a))) (q (q (w 0x7cc47841179012 0x1c9437682f683c3 0xe746fc85cf01c6 0x1b3461943238aba) (w 0x164c5948cd3123a 0x27ca290c47f09da 0x2be420b858f8196 0x14842ce832305f6)) (q (w 0x3a82191cefb1882 0x31e42b984db0a16 0xffc4d186a90d9a 0x1264361891d0aba) (w 0x105c77d8521873a 0x7841918a991882 0x30a41ed8f1f0772 0x45c276871f0996)))) (q (q (q (w 0x12bc266811901ea 0x15746e1881c83c3 0x310477d8f110b66 0x2cd436743238126) (w 0x2a642ce847f09b2 0x3bec29084170b26 0x13b41918e891882 0x12bc61481e10036)) (q (w 0x2dea0f0c1191e3e 0x10fa191c27f0d66 0x336461681db1b2e 0xbec08d808d05f2) (w 0x2dec6f9818701fe 0x35ec5bf8cff0942 0xc8c00d827f095e 0x7846b8837f09da))) (q (q (w 0x3c7c07a84cd022e 0x1c7c26583db07a6 0x3bf208bc11909da 0x200c42b84cd0646) (w 0x78608c80f5022e 0x370c77e8d711dfd 0x20dc25788171e3e 0x157442b80f51006)) (q (w 0x21640f087d510ba 0x45e08c84ed022e 0xc9412382fb18b1 0x113c22a8a988233) (w 0xd1c1a484ca83c3 0x1afc07a8ee08647 0xf341ec8ba7022e 0x45c35f81e10996))))))))) (q (q (q (q (q (q (q (q (w 0x380411843479e3e 0x337c3a1837f84a6 0x2ad21dcc7fb03b6 0x6c129822f0a1a) (w 0x24fc1dc847f03ee 0x3a3420983ff0db2 0x12bc3ff88090ff6 0x15540ed834701ea)) (q (w 0x78426583cd07b2 0x7e478f81170d7e 0x132c1ec83cd0aaa 0x45c35f8f1f03c2) (w 0x45e12d899881eb 0x186433c41e180a2 0xee60498796868f 0x26fa08cc1190651))) (q (q (w 0x2fb416282c704d2 0x90400d443f834e 0x2eec05e879688ab 0x148625c8d98817b) (w 0x2022359c5b50fd1 0x35a235fc78b0612 0x4d2376c1311126 0x83c5aa47d180a2)) (q (w 0x24ba3eac5790aee 0x1844fc48f1874a 0x1d3c05b8116937f 0x2fc45e580671932) (w 0x12c0b482cd09e2 0x391445c876f074e 0xd94434848d1726 0x22e61538b8d1b22)))) (q (q (q (w 0x224c17d8b871019 0x1c2c33f88c3064e 0x11ec05786990af2 0x2fc401b80330072) (w 0x216c2788b050a4e 0x22e41da865307ee 0xa9c5c68d9106ca 0x52c090878e9593)) (q (w 0xb401b8ac9028a 0x114c57d886913e2 0x22e454d8365167e 0x22e66c882a7171a) (w 0x1dbc0a282471db1 0x22e43d689570482 0xcc01c865307ee 0x149c1b28bf1006e))) (q (q (w 0x2e341da84f1160a 0x20841d98d91054e 0x10d40658a5c9173 0xd940358ee9091a) (w 0xa9c5c688b913f2 0x2bac11949f19b22 0x1bc3ef8255156a 0x24fc46188ed0f5a)) (q (w 0x1d3c0b388d70db2 0x11fc5c9876f0816 0x24bc1fb836510d2 0x2e3445c89f90096) (w 0x23e20b3cd91054e 0x28e412a8157032a 0x2ff464c84f11d72 0xbc4f8874f0fbe))))) (q (q (q (q (w 0x2bc4df8bc100d6 0x27e4025816708f6 0x21a41b288b9125e 0x59e1538b8d1b22) (w 0x94c467864d1331 0x193602c82531bca 0xfa245cc3110ba5 0x5e440648ed961a)) (q (w 0xbec18883030f1e 0x27c618a8b8682f3 0x23fa564c0410241 0x1a32575c05104b6) (w 0xefc57cc4870912 0x360426e84131566 0x1aa433a86cd07ce 0x2664315888904b2))) (q (q (w 0xb341ff80b7026a 0x2acc5a68af8961b 0x1b346c084dd0826 0x64a594c3ff0cea) (w 0x203404d8dab050e 0x197c09882b304de 0x90c0d18b291112 0x91c12b8259045a)) (q (w 0x193400d8b8d10d2 0x2dc16681e10e9e 0x3a2458680570096 0x1f143b788791042) (w 0x59c42088671062 0x2be2137c2a71932 0x21d44b5880d01d6 0x15dc4fb855b0782)))) (q (q (q (w 0xe543e2883110ce 0x242c09884dd0e16 0x19d433e867f1112 0x377c1594b298652) (w 0x19846c08a7d0262 0x9bc356867f1186 0x2dc1f18b29045a 0x193400d82cd07fe)) (q (w 0x20847448b0d00ae 0x20c43e2876f10f2 0x32640b3884110ce 0x26c159426f854e) (w 0xca4098830b045a 0x230c3308d8114fa 0x26e16680b70cfe 0x12fc31986911655))) (q (q (w 0x137420984870912 0x9bc04d86ad0db2 0x3a241ff8b0d00ae 0x219c64c88791042) (w 0x16cc15387c51062 0x1dbc0b388410b6a 0x2cac1ca84aa8137 0x1e3c42d869101fa)) (q (w 0x130c25f84b50c66 0x104c2438489095e 0x20c443386d909ba 0x26c3b785b50b66) (w 0x8b60b3884107fe 0x96c07d8aa90e9d 0x28fc194880d0f1e 0x26c3b782cd14fa)))))) (q (q (q (q (q (w 0x19fc330c82104df 0x29c2116c04b045a 0x12d43c7885b02da 0x8b443c4a718986) (w 0x12c3308878845b 0x8b611686ad0cfe 0x1372330c107027d 0x5b44ca496192c2)) (q (w 0x18c120866103e6 0xca400d874f048e 0x26c605832515a6 0x19863b78821059a) (w 0x26c08383951831 0xf9c33e890b0826 0x2104330867512ee 0x2102330c22d02ce))) (q (q (w 0x12c41364aa987fe 0x104c1b8839d0422 0xf9c2bb807501b2 0x268c303890b07d2) (w 0x19ec33e8b1f12ee 0xb34569825b0cea 0x19fc031826e95a7 0x104c6e786d90036)) (q (w 0x2b4c3a78879096a 0x2084166866110b6 0x2aa43b788411062 0x18e11681670136) (w 0x1dbc03181691041 0x35fc1238e7680c7 0x5943b7409b864e 0x59e12d82c7163e)))) (q (q (q (w 0x6543ef8d570cad 0x96c0b382c317da 0x341c3a780630fee 0x1f7c6ab823282cf) (w 0x18c3fb8195034e 0x9be67783e8845b 0x149c11688411aae 0x227c4bb89a30d06)) (q (w 0x341c42086750cf6 0x22ca330c74f04b6 0x1841f94683832a 0x2b4e47681349553) (w 0x12c02c897f1081 0x2c36129882092ff 0x10ee21d84610d5d 0x21e2357ccb5109d))) (q (q (w 0x2cd65b78b29896a 0x1bfc26d83c90aed 0xb0a5b8c4050d9a 0x8bc0c9819505ae) (w 0x172a5d3c1db03da 0x2eee1618a831a0a 0x88410d816f0105 0x126a5e5c2f71a32)) (q (w 0x3fc42d878f096e 0x64c5e580e30216 0x2e9c5dd82d703a6 0x1d3c11488b104f2) (w 0x227c03187f7009e 0x21a402588fb123a 0x11ec1af8479082e 0x74e3d680591082))))) (q (q (q (q (w 0x8a443488fb17fe 0x1eb402c88410096 0x21e25f9c0630fee 0x8bc2868c3386aa) (w 0xecc202803b03b6 0x216c4a886850082 0x224c33380eb0f1e 0x1f144188867028e)) (q (w 0x13c3a780550096 0x4c407180591082 0x18c4108159015e 0x21c42888544828f) (w 0x8bc43a89bf0abe 0x30d60ed81f90072 0x1c2c33f8a7b1afd 0x158c43c4a7b9042))) (q (q (w 0x101461a8a7b0aee 0x2a4423a8e9294f7 0x1e3c42d83b30daa 0x1a342eb8d0f01e2) (w 0x51c4068a7b12a2 0x2fcc057813101c6 0x21a4444889f135e 0x5643e2883110ce)) (q (w 0x154025876f1042 0x164420804f0e9e 0x21e20a3c84f0f5a 0x35fc34682d11566) (w 0x219c33a8b71119e 0x29ee41087c51062 0x19ec6c484051349 0x175c19486e512a2)))) (q (q (q (w 0x8cc05880b501a6 0x222444f8147026a 0x20c4433876f14f6 0x56465a847f0f8a) (w 0xfa24d2c7ad1042 0x12cc26d4bf380b2 0x102403b4c3587f2 0x11e414f8d0498b3)) (q (w 0x332c2bb4c75857e 0xb3c16889a316e2 0x266447f862b1112 0x172a64cc159026a) (w 0x242c45b4c7598ea 0x1dc06b84dc9997 0x96c0f086070d9a 0x341c420862b1112))) (q (q (w 0x17c03681350e9e 0x2d4206bc8210096 0x24b20f0cb4d0a1e 0x136c0f08af91692) (w 0x22244f686a90d9a 0xffc24386270c56 0x143e2858a8083c3 0x26bc48986ff07ca)) (q (w 0x157c1cc85470dea 0x4c402b80eb0d1a 0x12241ff81e1026a 0xf1c42d41e1890e) (w 0x22141fb88790b7e 0x21a40f0884115fe 0x20843e2883110ce 0xe401a81db10e2))))))) (q (q (q (q (q (q (w 0x16fc42d41e1850e 0x22141fb8a7f01e6 0xe401a886915fe 0x21d40f48c4f03c2) (w 0x9040f9880d03ee 0x3a2406b8cbb0342 0x212c06487ad0ede 0x18c3fb826b015e)) (q (w 0x24b618188788733 0x1c32d827505c2 0x230c2f5813500ae 0x228453f86d901de) (w 0x7841cc884107fe 0x203443a8c4f050e 0x76c0f981f703d2 0x20c465d81a10482))) (q (q (w 0x208474480d70f8a 0x212c06487ad0ede 0x2bc03187f704d6 0x9d61e5840e83c3) (w 0x1c941ccc4af13dd 0xb843c788ab024e 0xac01a8303011e 0x90443c887503b6)) (q (w 0xa1414d829d09c6 0x1f144188867101a 0xafc13484ef1042 0x18c3fb826b03c2) (w 0x3b3c3c7465b933a 0x12ac43a8d19095e 0x21a475488791822 0x13bc03187f71042)))) (q (q (q (w 0x3b5443c499d9096 0x20346a0885b0c1e 0x341c420825b133a 0x1b401780330e9e) (w 0x13bc32d803100be 0xb0c0d0826b10e2 0x56403187f703c2 0x2614622465b9042)) (q (w 0x1bc502896c933b 0x3aa40838cb8940b 0x78432d87ad140a 0x18c3fb826b1096) (w 0xfdc25b891083c3 0x3aa407c8a610f1e 0x238c406810710b6 0x2fb411d884b1986))) (q (q (w 0x18c3fb88210586 0x20409f423b848e 0x15c46318a0304ce 0x13c410980350072) (w 0x69c03484e9048a 0x1fdc11d80c91096 0x33211dc1e100c6 0x262c274c03913f2)) (q (w 0x1b411d80630fee 0x280e3d885ca8cb7 0xa141fa829f08e6 0x9140f980391772) (w 0x99a502c06d057a 0xec1f8821d00fe 0x5e4469880c80ff 0xecc42d887905f2))))) (q (q (q (q (w 0x1eb40ac824700fe 0x68403688210476 0x78411b80630fee 0x216c25786aa80ff) (w 0xfdc23a8b3516de 0x38c01b8a6107ea 0x212c50282bb00fe 0x18c3fb806d0cb6)) (q (w 0x208411d87ad02b2 0xffc619407f815e 0x4d468388a882f3 0x7dc4c5804b00be) (w 0x32d40d38c6309e2 0x18c3fb884f1096 0x87641087ad02b2 0x13c447e852702f1))) (q (q (w 0x262c0f981f7101a 0x5640f0824701ae 0x1dbc42088210f5a 0x1fdc11d80af00fe) (w 0x2ae440640d780c6 0xa7c38588df0cfe 0x21d41ff89f702f3 0x138c15288790b52)) (q (w 0x11d465883410b96 0x18c3fb847306d2 0x1eb40ac81e1048e 0x1fc10e88411042) (w 0x35c277823b015e 0x27dc1528178853f 0x21e443a84511a0a 0x1fdc2e584e308ee)))) (q (q (q (w 0x5640f0824700c6 0x2bc10e88210f5a 0xa7c06b84ef0476 0x5e603f884107fe) (w 0x17dc10ec0911c39 0x83c29481850bc2 0x15e414782d100ae 0xca409a87d10aee)) (q (w 0x230c30d89a3064e 0x228436c86d30cfe 0xa7e1ff815914fe 0x1e3c4f88c331019) (w 0xc9c098811101c6 0x97433f88c3189e 0x15e4542874f0e16 0x326429381d100a2))) (q (q (w 0x11fc243848902f2 0x20c443383ff053e 0x5640f082470f8a 0x1dbc42088210f5a) (w 0x21c411d80af00fe 0x4046e6407f81ae 0x252442d804113de 0x23c33b88d30f1e)) (q (w 0x21e443a8ab90606 0xa74133880d09c6 0x219c0c682790536 0x78412387c51062) (w 0x208411d87ad02b2 0x2fb427782c30342 0x1fdc03f82bf04d2 0x11fc63a40d780c6)))))) (q (q (q (q (q (w 0x242c2bc84dd0a4e 0x5e633d867d1346 0x32bc43c83110f1d 0xc9c10d82bf050a) (w 0x9743a7840902f2 0xb0c0d080d7189e 0x1fdc03f8bed1096 0x5640f0824700c6)) (q (w 0x1fe410823b0f5a 0x313a06bc0b10bc5 0x1fdc16b82d503d2 0x2df20bcc07f00c6) (w 0x104c3a7884104ba 0x36fa0f0c4b501b2 0x10242bb8ed50ab6 0x216c2a5874f04b6))) (q (q (w 0x19f44d1890b03c2 0xb1c4068a7d0cf6 0x5a416b82d5189e 0x208403187f70ede) (w 0x8ee0bc887900fe 0x1d3a14fc1031a31 0x21d44208aa700ce 0x27bc20983f70812)) (q (w 0x1e3c18884c309b6 0x242c0f0885b053e 0x46433b867d1292 0x5a443c81790476) (w 0xb5416b8c4f0ede 0x2084434807f058e 0x2ee203fc0630fee 0x3a244cc4179839a)))) (q (q (q (w 0x1fdc05780c90f5a 0x4d20f0c82100c6 0xa96027823b9196 0x13c22d4c07f04c5) (w 0x376432dce4f03f2 0x324425826105ae 0x84c03f80630fee 0x84c03f82608d57)) (q (w 0x8c428985e89153 0x210402c8d8b07fe 0x144e3d6807f0fbe 0x2cd408f80e90f1d) (w 0xfc442d83f70102 0xac01c851317f2 0x76c057886910e2 0xbbc32d87ad048e))) (q (q (w 0x73465e82bd05d2 0x1fdc2d488a90312 0x8ea289c6ab00c6 0x1aac3d685130096) (w 0x2bc03f87df048e 0x2c34118451383b6 0x1f7c09a862b1266 0x16a60ed80af00fe)) (q (w 0x1c240a385290af1 0x2c342d8890b0d9a 0x26920a3c07f0fbe 0x51e0a384dd0912) (w 0x11cc1a58b0d0872 0x22141fa83f70816 0x212c01c876f15fe 0x13c3a7886910e2))))) (q (q (q (q (w 0x1fc3ef80591082 0x16442084e90f5a 0x1f7c3d680310b52 0xc3445e44e980fe) (w 0x35fc11781b3059e 0x2b0c3c78b0d119e 0x208403187c510ce 0x216a186c07f0fbe)) (q (w 0x176c40684231d9a 0x34b445e863f05fe 0xc9c11781b3059e 0x1d3c12889b3009a) (w 0x24fc35a846d061a 0x137436c86cd0cfe 0x2bfc1fa83f7069a 0x18c3e2883110ce))) (q (q (w 0x76c03f87df1042 0x213c01c80350062 0x2d9c43c404d9342 0xe34586816d0f1e) (w 0x7c40fc8d3b1bb2 0x1346ab8c6309e2 0x2bc03f87df1042 0x212c01580310a26)) (q (w 0x3244278cb50ede 0x13603187f709d2 0x2c341ff89610461 0x76c03f87df1082) (w 0x144e128874e8847 0x19fc49f8231061a 0x2bfc1fb84dd0db2 0x1dbc65a804d0846)))) (q (q (q (w 0x32401a884f1342 0x208403187f709d2 0x1360ed807f0fbe 0x24fc1868513045d) (w 0xfdc26e86d90cfe 0x1fc3ef882115fe 0x1f7a186c03503b6 0x1952211c07f161a)) (q (w 0x2104211822f1d1e 0x26843b78cb5061a 0x1fc3ef80c9109e 0x1fdc026819503b6) (w 0x1dba026c4e900c6 0x108e410830d82d2 0xa3c168820f1179 0x136211804c89d3))) (q (q (w 0x24fc19484e9064d 0x14246f044e98cfe 0xffc02e88410ade 0x137426c874f07ee) (w 0x18143204513899e 0x2b040088d2d00b6 0x13a411782310eb2 0x19fc19482d1127e)) (q (w 0x208462b89948023 0xfc03c405b85f6 0x10245aa8339003a 0x14243a7401d9526) (w 0x180402d810d003a 0xb440088201030a 0x268c1948327051e 0x1b64369867f0c16)))))))) (q (q (q (q (q (q (w 0x1f144338b0d0a26 0x108c03f87df1042 0x32d43b789a1009a 0x1fdc3d680c9109e) (w 0x274236401180c6 0x1f540c28371106a 0x2ad42bb81c1041e 0x106c236401d851e)) (q (w 0x1a54345883506b6 0xb443b7405b80aa 0x1ba4423818506b7 0x101c202805b80b6) (w 0x4c409a828f003a 0x1ad44d18329064e 0x1b34369867f1186 0x1f1441888670db2))) (q (q (w 0x32d44538b0d1042 0x1f7c05784230022 0x2744e1441b80fe 0xd341f9409d887a) (w 0x15bc42d443d9082 0x6cc11744e981e2 0xc4c0c282df0a27 0x19bc37389d1108e)) (q (w 0x1c2ed85e3106a 0xc9c147811109d2 0x19fc49f89a30652 0x10f423686bb0d72) (w 0x4d40258055013a 0x1f1441888670262 0x229c4208b0d1042 0x136403f87df015e)))) (q (q (q (w 0x106c26e8405080e 0x2762118011196a 0x1f14418886700b5 0x101420380af114e) (w 0x4465a841b09ba 0x18ac4d186290d6e 0x19d41938329051e 0x1f7c586809d1112)) (q (w 0x16e410842300fe 0x374443e81df0625 0x19bc37c8575185e 0x18345aa81850bca) (w 0x8ec0d982010c62 0xc9c147805b11f2 0x22244d186750652 0x101c202809d0c56))) (q (q (w 0x219c20d84dd09b2 0x2bc41087c51062 0x2c340088cb50846 0x4d202dc07f0fbe) (w 0x268c1948327003a 0x1b4c33f88c30d6a 0x137453f86d90d9a 0x32d4586805b07ee)) (q (w 0x20c4433884f1342 0x1fc3ef88210f8a 0x760088423015e 0x216c31c8b831669) (w 0x20c428289f90766 0x117c21180af0f8a 0x210402a804b00c6 0x1fc3ef801100b2))))) (q (q (q (q (w 0x21c45c9814680b7 0xd2c586843900b6 0x21a41fb840d0816 0x743b7812b0846) (w 0x1fc3ef80591082 0x121c4d2405b8022 0x27603f87df0912 0x80416f80e51555)) (q (w 0x8bc4fb828f1af2 0x24fc4d18329064e 0x1b4c286852b0cfe 0x137453f8ab50db2) (w 0x17dc10e883481cb 0xbdc406414780aa 0x38c0a3818505fe 0x4c414782d105f6))) (q (q (w 0x230c30d8329064e 0x1f1441888670cfe 0x2bc03f87df1042 0x274039804d0846) (w 0x136008812b0ede 0x7742b08bc70a89 0x219c6178878843b 0x2444e142df9062)) (q (w 0xd1c06e441b8892 0xb3c6d94347919e 0x219c16f841b068e 0x2bc41087c51062) (w 0x13436c84d900aa 0x1fc3ef8b0d013a 0x108c008812b0ede 0x7c05280da85bf)))) (q (q (q (w 0x6142fb88350d16 0x19d419482cf05a2 0x4c431488890c32 0x1bdc385821d05be) (w 0x3942038405009a 0x20c44338b0d013a 0x108c05788210f8a 0x1543b780730256)) (q (w 0x210402d87dd10ea 0x4403f87df00b2 0x1f7c02d897f10e2 0x13600e801100fe) (w 0xcf202dcb0d0139 0xa545d942df890e 0x12ec43c433d81ba 0x4d444486cd09b2))) (q (q (w 0x108c00880af009a 0x23fc100823a868f 0xb3c1688bb3030a 0x78419e83248837) (w 0x20843e288670836 0x743b7807f0fbe 0x222433a86290c32 0x108c057804d026a)) (q (w 0x101c345401d8022 0x13641e18347003a 0x1b34418886709ba 0x2bc02681351112) (w 0x1dbc02d80110846 0x1fc3ef80110256 0x102404e8202803b 0xa940958867099e)))))) (q (q (q (q (w 0x23e40d98d09051e 0x181c4108d8f04a2 0x4d444486cd0c56 0x1f7c00e874f009e) (w 0x4421180af00fe 0x2e00581be8023 0x25400a81b317d1 0x4d409982330462)) (q (w 0x7614788c3127e 0x175c33180b105a5 0x20c443385df0bde 0x8ba026c0630f8a) (w 0x18c3fb82010e36 0x16e008807f0fbe 0x1a346e884b101ed 0x3de00385e30c3a))) (q (q (w 0x8cc04a80150bc5 0x222444f8db50266 0x2743b741bf80b2 0x1fdc0358cc283c3) (w 0x21f2101c84b00c6 0xce4169c1df1572 0x2d5445e880d0df2 0x7041078d310c1a)) (q (w 0xca419382c7051e 0x1d6436c867f127e 0x219c43484cf1526 0x208403187f70f8a) (w 0x1fc3ef8b0d0022 0x38fc427433d8a0a 0xf0e23f8347996a 0x1e220dc011067a)))) (q (q (w 0x76c1be8227007a 0x70417d88bd0faa 0x268c1948327051e 0x156c33f893f0c16) (w 0x2a4c3ac86d90da6 0x1e60fe8409099e 0x1f14433841b0786 0x1f7c586801100c6)) (w 0x2084131874f0a0a 0x22780fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(3,1805979736741134342),(5,2028404385679464301660220191555593),(6,1188999232510689289),(8,16241582194),(12,127242025229758921382625287),(13,1425454),(14,589385676195802809921743210661550512922638),(38,4908625391641772898370419261890566),(45,91282828433761185806286893),(49,16241279031),(60,1962701069818289530986996361047558029717012497),(63,16241778802),(69,7674638255068741222536),(71,309515235402071392051897032733),(73,12215115830),(77,11806956639297712128032),(78,8928935763094683385881),(80,127242468005662085500534803),(84,113261912137782),(85,1753174),(94,117659959279639),(106,61057653792546199668441134),(107,123615100178952994213257222),(108,1585335794418319377),(114,80076315231483555771712691342278171882949019875590150),(117,123615100291544634567647238),(122,1094496220117393614),(123,16617236399593237088009325659243560966),(139,19647110748206211541377038),(140,96720965439677298989531168),(142,235851418820640),(143,6936786507619185672332),(150,927828394321231905),(156,7932942225441545248923),(163,2482852305116529630772343909778045425966232907136488308751),(175,2170378777931900061016850704842769),(179,599232802080940975370944708673),(188,8929061901823307538601),(189,113811266068650),(194,14905419600110310195234),(203,788217906391629969),(205,255045873673483133110347685906),(206,10846928735012546469894),(207,10847144912192706764806),(216,747786512751789650465547075598),(222,2957581),(223,8377647825138995449960361045000223),(229,128104850071694),(231,62870562861605474578579596),(233,562186683681795680475415630445493092737039),(234,1040455771153162409),(240,1089957978893393968),(241,1342130966160048171),(242,1342130966965354539),(257,8929260073401722331250),(260,11806479192865420779552),(268,1067478468093370536),(270,111234531329197037987422253),(275,8929264576998463651872),(278,747788932263779966500077453360),(285,14508844018487257410486286),(305,11879694480),(306,101717040857261),(309,127005875372207),(310,307042076882487431396084695084),(311,100953866267494516076961806),(312,11585073225236054728730),(314,114912791191752),(315,11289920815357093109778),(321,8929070911221921120426),(325,3948013102774603743261),(326,14020088504801988935713),(328,114859759342597481028821024),(331,63140865383266934065693321275441217602),(335,68916852234211894783967389),(338,14508844018487257410486289),(343,37781330205429361757511722),(346,133055538471123),(361,495504297567688632768814535452146192965664),(366,1657393389530579023),(367,18943567993329533289007267544159404057),(376,18943669410329915909079727572120764447),(390,133048557903905),(398,252565762575990229080561827846),(399,109714630297981767958143037),(400,129208053096635),(401,15369740506),(413,1445724207648178236),(414,73148535257128932858920977),(417,127008962691278),(419,73148535455338447915335769),(423,2028456387322359838346025126608914),(425,37782289566731082144284704),(426,37782769146048201573662752),(428,12027664488512367419398),(429,1089933786348986409),(430,12027736550504451858438),(437,128108541427911),(441,1058459725644046478),(447,747778050270980239340666740778),(448,972895731106586825),(454,6494010606653822582924),(455,1094502817254269082),(456,968375635985744009),(457,8597119583838905966732),(460,1711489362825142332),(463,896368328807712184897381187660),(464,1486246156383649867),(465,1486246157188956235),(476,12214255646),(483,37782289530698984778358806),(487,129207784546474),(509,1657393389329047629),(520,14027440272),(521,193520221151264),(526,1860037229746470986),(531,127008962429102),(537,133055739773139),(541,34458075608697675058839570),(543,4685689757393953241241532473016346),(544,1059731987518848873124778450970),(546,963208628226785770182269026344),(547,117269494144196338226946082),(554,96768432914478),(555,1094503917571219669),(557,8966176086145354850458),(563,133604757168309),(581,247614909629780805311978291224),(587,9003105606939157643476),(592,73450729886136926427529384),(610,2515266406971510306941989988876316),(614,14832844956),(615,193519952330769),(617,129204428857489),(618,104580127104908851625443387),(623,37782879880568485152423968),(625,15772434607),(626,91277921253052160548397094),(627,194621209362531),(630,15705358563),(631,16242229475),(632,16242262243),(634,193519952322577),(644,10671595665),(647,1657384043413102663),(649,11142090152090762821673),(656,4612095886679368613917),(662,8966176069101918019757),(663,1621353597059530792),(667,128108541313192),(669,6863017558368784269427),(670,1058472920455184591),(677,11745468561),(678,1058460275534569670),(679,102816149790865),(683,119860592590929),(691,129204428857453),(692,1058458625931321514),(693,15906717868),(694,15906472108),(695,120410483581070),(696,127008761045161),(707,932347937874485393),(711,8486470663288825233566),(721,1675403390463148084),(731,1751962934055714870),(735,8412701700842472407194),(736,289712427268365146958739079202),(747,1751936541212688390),(748,86441110935733452277014553),(749,1769950939722170374),(750,202866069995552),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(755,3023169),(757,3547451),(758,37782916774058281973399612),(762,2203913),(763,3318025),(764,3350793),(766,423402998674928286149736914961),(767,6491118844266153468700924303376398),(769,3350797),(771,3481873),(772,3514641),(773,3547409),(774,14647165183078376472610),(775,129207784661167),(776,932341340804661275),(777,118477903405421912725274630),(780,3449113),(781,3547417),(784,2028448958775171461897076169121826),(785,64987511112381206024683534),(786,129758144053323),(790,3514655),(791,1950141653927059470),(792,14794739135668052885538),(793,14499591248083033849922),(794,1801502529956790326),(795,1765473732937826358),(797,6936818046562217615533),(798,3186983),(801,3186987),(802,3219755),(805,13356496664934795034666),(806,2914878327861612380191),(809,13960339654),(811,3837283081693209870350),(812,282280554095039643588122443794),(815,3383607),(816,794830653756624404299846787119),(818,2842945),(819,117570471193471488694116358),(822,579410950266148948882554740762),(824,3350845),(825,1072082975572320985181528924174),(831,3547457),(832,3187015),(833,50475051315882719361450016),(834,1837531326975754294),(835,14647165200672710262850),(836,3219811),(837,14942313105852063088706),(838,15052993570294320398402),(839,3219787),(841,3285319),(843,1094498968896454834),(844,96218677100593),(845,3187019),(846,396360199998488593),(848,264946977058590268120166260767),(850,3023183),(852,3481935),(855,133055269191769),(856,8634058124475004092475),(857,113261912186958),(858,3383639),(859,3449175),(862,129206173704365),(863,8486340029207381065789),(864,27808651527885493341773846),(866,3514715),(868,120960977551517),(869,11585118278274758623261),(872,113260301525022),(874,120410617757883),(875,102266997989527),(877,824256049930616982),(878,37783211994004011390222362),(880,127006881996969),(881,3383655),(885,1094503916765667511),(886,86445058993852977741291542),(887,2973999),(889,37782879880555839426519072),(894,11806208973589243494429),(898,7708172341677700124820318760296474),(899,109411771653769707727052827),(903,35365286459720864111280180),(904,1032515441575152628765896966170),(905,106397794942985758702829582),(906,3984857043629607616544),(907,1562766664964194318),(908,3394610784961363705887),(909,101167351906343),(910,190771442081824),(911,133605831188693),(912,157786093248544),(913,24181431311140196295327758),(915,202317119479856),(916,127008761110697),(920,15839617250),(924,1589806406348177440),(929,15771983918),(930,1558295504352665629),(932,810742502202146832),(940,486437141489123345),(946,86742825904327642453377050),(955,127008761307337),(961,117658213883932),(970,1094503917570736158),(984,1049465170907709608),(997,1026942225639629000),(1000,10551893412126692392977),(1001,995409330659524750),(1002,7464179298093001931776033357627426),(1003,1058459723429658766),(1004,111611168940177),(1005,113812742340767),(1006,129206576603281),(1008,100067437764751),(1013,1711436585662898236),(1024,117660227149882),(1050,122406174417886809864421391),(1058,126458468679770),(1059,1657522581810946093),(1061,16242229462),(1085,1094495120471548102),(1087,11678122033),(1088,183623744045126),(1089,125359158403281),(1090,113813011112078),(1091,11142049619144025038865),(1092,3383583),(1093,2629919),(1094,19647258425742143007178777),(1095,309517352276665848110608932896),(1096,1292568831210160160),(1097,10551947470165694996502),(1098,118211460325577),(1099,932357836364963985),(1100,103916332564659),(1101,1292568830941724704),(1102,1094503917638443206),(1103,3383599),(1104,1585315452715278367),(1105,8486484160886587252763),(1106,2892063),(1107,3246982767184114343958),(1109,3383611),(1110,126453501706321),(1111,86871082934302),(1112,1035928531555958934),(1113,19647258394225192691089440),(1114,1058466873409683663),(1115,1059731987518848873676346228762),(1116,14020088509750529499165),(1117,8412692695292820635790),(1118,411078048925814595148352666896638757109794),(1119,1026937277300465809),(1120,1035945575932575886),(1121,3547423),(1122,111526358554691710335696904),(1123,1058448728514674830),(1124,1094477526137757846),(1126,37782879826509344557883406),(1127,1441187618644942880),(1128,2482463),(1129,3732416480631746550397719739105311),(1130,126456320155706),(1131,193519952273425),(1132,10551947470165694996494),(1133,10551947473466041819150),(1134,11142315338119512449038),(1136,8043712770668483002454),(1137,968374535870169230),(1138,11806479192865622130736),(1139,8412710711340798976150),(1140,126039482375444899532595231),(1141,14508844018487257410519054),(1142,100953275899579284265820174),(1143,102266998014131),(1144,8523382168583667310797),(1145,1445688469694595114),(1146,7490080713748104462364),(1147,2398328957002448109582),(1148,14508844000472858901004302),(1149,8523422700980246069390),(1150,1044962122311065775),(1151,19647258394216945615552526),(1152,1103511116020621519),(1153,3121505),(1154,932341340871843994),(1155,96720780746995556891885600),(1156,1179681),(1157,3514721),(1158,2892097),(1159,176477790928928),(1160,3394561233270834855965),(1161,3514703),(1162,24181431311148993462222862),(1163,31738103154494604124217358),(1164,157786093256736),(1165,3121473),(1166,3383643),(1167,2892123),(1168,2842939),(1169,3416379),(1170,2580767),(1171,86322065391674),(1172,37782879880570134352855066),(1173,228704593248288),(1174,1089933786349019195),(1175,1040449725382910154),(1176,1589806406616612896),(1177,3481903),(1178,1715904447336759322),(1179,3023135),(1180,126456253759655),(1181,14362787904),(1182,117659959279646),(1183,3547439),(1184,8670996659618042208458),(1185,14362787964),(1186,1040432131183337622),(1187,2892119),(1188,3416445),(1189,113810192195741),(1190,932341891634380959),(1191,6368958896100940945220405467365416),(1192,14315123807345938333762),(1193,98967590600828),(1194,120960977592479),(1195,96218006151322),(1196,133606032556210),(1197,16309330098),(1198,12617998514),(1199,1094492919501873311),(1201,1589797059895279630),(1202,96217939001494),(1203,102816082550934),(1204,87420771614784),(1205,1062978718233223343),(1206,932341340804694166),(1207,16242098240),(1208,1094504467595583658),(1209,19647258394225192422604814),(1210,1040432131049119886),(1211,3383631),(1212,3394561240968422752270),(1213,1589814654229069838),(1214,3416411),(1216,968388282987126926),(1217,1044962120432017583),(1218,2744607),(1219,2914900833214291722257),(1220,3210093800228508655630),(1221,1040432130981970062),(1222,1040443126635159694),(1223,7896143326083057901743),(1224,85766269542459),(1225,8486340029205837258813),(1226,8929061886975671803965),(1227,1094503917571203273),(1228,19647110820264355939139598),(1229,1094495120403980438),(1230,157785220792334),(1231,113812004274351),(1233,3481969),(1235,23879015370781403396653070),(1236,129206173802669),(1237,15772278959),(1238,14295900304),(1239,3383659),(1240,1360178899908419598),(1241,11806208971939372072977),(1242,19647110820272602746191886),(1243,792727553399988360),(1244,3984978662262573498410),(1245,102816753819802),(1246,1855518784631537696),(1247,1040449725315760273),(1248,52174511276858908223245567086349860904),(1249,247613398103517356855681761286),(1250,247607957051759260403119570950),(1251,2170465435547780508135207559380998),(1252,11142315338119445266446),(1253,1288112508703596570),(1254,19647258394225192691040270),(1255,4612167954170420625456),(1256,15053106169082238533698),(1257,102816284008621),(1258,121510196510876),(1259,6863008486290155315225),(1260,1715904447336824858),(1261,15772434587),(1262,129207784259693),(1263,67797402372312751034125638329254379586),(1264,15772434575),(1265,1058448728581857422),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1269,96218408771726),(1270,3416427),(1271,1711436585058926652),(1273,1035946125889749142),(1274,1094495120404332698),(1275,1657393389530382384),(1276,1040449725315760270),(1277,486445940266885152),(1278,702630265642000443),(1279,96768768606367),(1280,8966144560948835467414),(1281,73752961471657618573820072),(1283,99517681959056),(1284,837728358858350635),(1285,1067478470241165512),(1286,129204361674894),(1287,8744526850458294542350),(1288,64987400589598832329089183),(1289,87971601793169),(1290,1094477526070509718),(1291,1094477526070542490),(1292,119311374598343),(1293,3394597262067920928800),(1294,3023201),(1295,1094495120471548054),(1296,1292583126337929242),(1297,1094498968963555482),(1298,1058466322915647686),(1299,6715263390866586460175),(1300,409875946682949654),(1301,94904624852840169098043423),(1302,120410617782426),(1303,10551929440923711389721),(1304,1094498968359362743),(1305,124807925784691),(1306,27808651491856696322809878),(1307,57491443542417847953778846112267059206),(1308,127007620407462),(1309,1292566082363932698),(1310,14765744338),(1311,11806479192865420607517),(1312,986391685037965471),(1313,113260167282721),(1314,1630371791766306890),(1315,7674741838959682371724),(1316,1585317652208025623),(1317,15938378736838400802830),(1318,247615514129579597174357114886),(1319,3948013102772724670478),(1320,134702725243050),(1321,157785824821280),(1322,3246987262537337356302),(1323,66498742345067553988231308),(1324,10551803340134145040406),(1325,62871522110316105037914252),(1326,1040449725517127830),(1327,1558314196654440474),(1328,13960339611),(1329,27808651554915339658027039),(1330,3394610785512663023642),(1331,986402131606118542),(1332,1099011914909311159),(1333,133605830877365),(1334,1945599024791339022),(1335,202317388111945),(1336,73145878804400524390973533),(1337,133605831139541),(1338,113808983597131),(1339,1589814654229102662),(1340,3246987288378746650656),(1341,8356951954140987575026197993881625),(1342,11806479192865622130720),(1343,3246987262537337356310),(1344,202317388120143),(1345,128108541313191),(1346,468424944083402784),(1347,7453250304037310570638),(1348,1094503914618151066),(1349,126455716888743),(1350,2974049),(1351,11677474865),(1352,8412701696994047139994),(1353,468422742912532497),(1354,133605831123154),(1355,86749393237969451354644511),(1356,8486475169637500305608),(1357,1040450275608510671),(1358,113810125045910),(1359,309517654212968340240143351840),(1360,113813011087519),(1361,4612203982417885093917),(1362,8560329705974331457736),(1364,114363102445713),(1365,2515266397298923014271456770277404),(1366,827009236169709322316370542671),(1367,562998336295469085),(1368,8966104026902922125513),(1369,123617277192009961460531234),(1370,468422745127256096),(1371,8523422707025748287660),(1372,11806479192865622065184),(1373,1585335794150318160),(1374,133604757135541),(1375,134155989614649),(1376,1657384041802375215),(1377,932332544577454225),(1378,190771442090016),(1379,8966135536155247419546),(1380,8117288054694580748433),(1381,1044962120432017454),(1382,1022612225890252600466699935773),(1383,414374601393692689),(1384,3246987288378477903886),(1385,6775032974612055878588697816588302),(1386,13423141001),(1387,95662813470735),(1388,104576695564619044209549341),(1389,1914098568290648138),(1390,157787166998576),(1391,3394556734618204373009),(1392,14564376781),(1393,968387731620356250),(1394,1040455771018879081),(1395,73450730016758360065032392),(1396,1950076232918024206),(1397,23878683284352080350986257),(1398,24181431311140196295327761),(1399,3948013102772724670481),(1400,127008023118031),(1401,1094478076094898330),(1402,202325776531504),(1403,4612208486017445355549),(1404,15052993573043099418649),(1405,1089990971021189321),(1406,113811198918825),(1407,13960339627),(1408,19647258430245742634549270),(1409,3984965138268276998214),(1410,1044962122311327951),(1411,129207784677578),(1412,1094503917571113162),(1413,1058470171944542412),(1414,133048557772847),(1415,69820078250699005998260284),(1416,963137300016940955029874106391),(1417,103916131229862),(1418,37781330205425513064038426),(1419,1878069771875745852),(1420,1657393389530579024),(1421,932333094467485841),(1422,118207567044691),(1423,3837283091039662768160),(1424,12765709898993713274909),(1425,66498742345067554189582476),(1426,114363102478481),(1427,3357703773920434716701),(1428,133048558133339),(1429,827042477460455760500823244872),(1430,91282459710525253729247246),(1431,86441553765684210439553055),(1432,2744641),(1433,13356005718149586182223),(1435,1711436585663029340),(1436,32040223946947669793529928),(1437,118761684885575),(1438,120960977600719),(1439,8929206035155875692742),(1440,1558361475721682970),(1441,1751958533056069675),(1442,127008761372873),(1443,3724379633863331451581623626217549261437100038),(1444,15089887047994768236578),(1445,1094504467595583690),(1447,827043686533867342118183862342),(1449,133605428519127),(1450,31738066224962816010682402),(1451,9003056061295472607383),(1452,4612208486017848016928),(1453,4612208486567603830816),(1454,27808540770857659402551321),(1455,1094503917571096746),(1456,1094495120404332701),(1457,129207382007967),(1458,129207382007995),(1459,562998336295403549),(1460,1032515441575152628214060523546),(1461,100061799997494),(1462,1089973926376104090),(1463,3394561215127013769238),(1464,226504563097632),(1465,129205234262173),(1466,777500098112323837167787278395),(1467,37782879826512643830841361),(1468,202318528970829),(1469,133603280773303),(1471,1094477526137757862),(1472,6715317473095985897526),(1473,122407096840658888262115334),(1474,1026942225773822109),(1475,103366643802266),(1476,262473513392659557448776220706),(1477,37782326473739374294351901),(1478,16242229430),(1479,454634856505781752285016908601761049657410),(1480,128108541386920),(1481,125358889951436),(1482,12323397936969086001226),(1483,4612172451171568713757),(1484,8560329705972183711912),(1485,1089973376687325334),(1486,193528609767456),(1487,27808651518886542639063071),(1488,1058448728716075162),(1489,127008023060630),(1490,37782289530702285125320736),(1491,6125852257484752987494266740015151),(1492,450637680314046471085530415136),(1493,13355969693751284949066),(1494,14020088505352482938909),(1495,129205167079578),(1496,11806208973589042167833),(1497,122105197422654854925770786),(1498,102816485294234),(1499,819754099772031030),(1501,4908912641791555203531862099525782),(1502,1058449279075868826),(1503,37782289530702285125312529),(1504,113813011087535),(1505,119861331804371),(1506,1035927981598785678),(1508,1044962122311000233),(1509,310368593048406687194521348909188330406024),(1510,1589821252104241226),(1511,3394610785512663367712),(1512,133605830910133),(1513,1040428282691272873),(1514,86446239594516636052193327),(1515,8523422699330979070151),(1516,1441255788969852960),(1517,86871888756769),(1518,19647258443765338347929626),(1519,103915862720668),(1520,103915862761628),(1521,1094498968359354550),(1522,1094498968963571890),(1523,8966135553749580988598),(1525,255043154070062899502573150225),(1526,1040432681274695830),(1527,968388282986971311),(1528,1040455772025569454),(1529,12322785372643577421855),(1530,15906611372),(1531,1040455773166624934),(1532,8412701699742960402574),(1533,601708682971479263127449272524),(1534,8523413693780991590574),(1535,8929260061856581927062),(1536,4612167936026263920666),(1537,837748699420827695),(1538,129206173646957),(1539,11142306355109513519118),(1540,125908511481958),(1541,11806208971389616259097),(1542,114363102503054),(1543,1044962121573064870),(1544,1058470169796755610),(1545,1040450275608436886),(1546,463043377573595008880301309966),(1547,1089991520709853371),(1548,120410080493661),(1549,8670956114023967588506),(1550,87971601817742),(1551,15435751488),(1552,15436791872),(1553,1053910488633172043),(1554,927828394320977935),(1555,15436529728),(1556,126457663111246),(1557,1657381842778980369),(1558,10604380193),(1559,14942425704639981224002),(1560,15436791990),(1562,1585317101915709472),(1563,7600896314770914394139),(1564,1585335794216992797),(1565,160949132097932079029763121166),(1566,119861130215514),(1567,1035946125620305943),(1568,15436529788),(1569,126456052301854),(1570,183623744045070),(1571,113254932553775),(1572,134154445988024),(1573,927828388952268815),(1574,19949416053143706691321862),(1575,1089970077414260850),(1576,837768498281513018),(1577,986391134678106271),(1578,96768768688283),(1579,103366643761311),(1580,10035244966473436872712),(1581,846779546095444141),(1582,810742502202261534),(1583,37782879876060487411433486),(1584,98967590600768),(1585,1040455773099507878),(1586,1094503917638443174),(1587,102816753819818),(1588,101716571013289),(1589,121510666354899),(1590,842269349196808334),(1591,14631010397),(1592,468424944150511648),(1593,788221204926480526),(1594,73148572348830995663216790),(1595,11142189231282564972561),(1596,12322906976431257542726),(1597,12322906976431257542670),(1598,986391685037899935),(1599,103366643679391),(1600,1094495120403939471),(1601,127008760971369),(1602,833262699832221838),(1603,1630427866926506026),(1604,1053929182612791326),(1605,972895731106365598),(1606,129207382007965),(1607,8670960626968637456412),(1608,117661569327182),(1609,12416573609),(1610,819741997962567710),(1611,100066162270238),(1613,10603733025),(1614,117658348216350),(1615,126454441336862),(1616,12765628834750780792858),(1617,990912328639144093),(1618,73450656103665879947215002),(1619,119857371389982),(1620,10604478497),(1621,1094503917571219657),(1622,6973711533059362496566),(1623,103366643802269),(1625,128649974718551),(1627,1504245710948802574),(1628,968374536943952026),(1629,11812593830),(1631,1058472916629209118),(1632,927827290380312637),(1633,968376736504078478),(1634,102816149790879),(1635,115459191160925),(1636,31738066279019207557824551),(1637,874040981626041832441477595162),(1638,3837337141932376580128),(1639,7600878300365559554063),(1640,193519952715808),(1641,119861331779735),(1642,134706416558269),(1643,8670996655768945770638),(1646,103916131229846),(1648,1445724207044067388),(1649,4612167954170353516576),(1650,73448995856160252103032896),(1651,1630371791766306858),(1652,1035945575932321934),(1653,85766202204185),(1654,11812593819),(1656,129207784276138),(1657,1058472370632253582),(1658,8634098664021563957402),(1659,4612167951969249656849),(1660,12765628834200420999194),(1661,13355924648408021327914),(1662,1058442681200779430),(1664,124806650757288),(1665,8412557571359201657000),(1666,134706416476340),(1668,2398346971400487747601),(1669,56826413423923039533088822),(1670,1099011914909573335),(1672,4612167947022252638237),(1673,123615100178952994213257234),(1674,990912328102273181),(1675,129207314825403),(1676,68915671624569631903293594),(1677,842273747780321437),(1678,1094478076094898346),(1679,1589839395119824944),(1680,842272098311438490),(1681,1103498469489172659),(1682,35365286459723612890349620),(1683,202326045163568),(1684,8929210537654179291290),(1685,711647909250457630),(1687,1040432681274720431),(1688,69823878640316744065187990),(1689,117658348314654),(1690,1040418382992457758),(1691,8523364137141049614495),(1692,8375664084311025746090),(1693,124806986391724),(1694,133605361377451),(1695,10551929462364255281166),(1697,927840490828922958),(1698,126458467868762),(1699,981870484633411611),(1700,86446239585456102966550542),(1701,126456320385082),(1702,111527207249060129654824974),(1703,128658296430698),(1704,133056612319338),(1705,819754099772031091),(1706,96218407903275),(1707,8929151952371149299727),(1709,96768164479022),(1710,15436529688),(1711,126458468417626),(1712,15436529779),(1713,119858982183002),(1714,10470162465),(1715,711654509138894875),(1717,963872585442344983),(1718,225322920576877649162462814222),(1719,1035926881885814886),(1721,183623744012302),(1722,3394556719773790756886),(1723,12322780866295170981919),(1724,3367548648892260790728930442054176270729756678),(1725,1094498966815842487),(1726,13825605713),(1727,1441187618913378336),(1728,11806208974138932191257),(1729,4746475074089231479057357035798558),(1730,1002758937318736161087940681743),(1731,1941645),(1732,197919140020263),(1733,23878056036510077672480790),(1734,539805937133561809179447034001),(1735,2398328957001978265617),(1737,11806970107764993884208),(1738,1103503417291497651),(1741,6936696433977169379421),(1742,10551749296938616569873),(1743,86441553675605619815735313),(1744,12214525976),(1745,1049464071731642537),(1746,788225053955334286),(1747,129207784399023),(1748,15772434541),(1749,842269349196734606),(1750,12802603395938299633743),(1751,1657518184167186464),(1752,747805852612901954708832616486),(1754,10551893420373096783894),(1755,86441406191725022686732313),(1756,824254950418817166),(1757,176478864867376),(1759,129758144454826),(1760,927820692370874383),(1761,3984911094522052993056),(1762,486445940535320608),(1764,12765709907790410670106),(1765,119856431865872),(1767,3394556729671006150688),(1769,193528878202912),(1770,309517351944682983435171766286),(1771,133055269535772),(1773,1059696320886729280101571313679),(1774,8966158054153451397289),(1777,4612095893826194112543),(1778,23878388113937700028153887),(1780,1445706064028385354),(1781,126450683060315),(1782,1053955570891857998),(1783,62266653421680964301078556),(1785,126455515504777),(1786,128657491050589),(1787,119857237172288),(1788,37783211989518006096617498),(1789,1026919682966642856),(1790,10551803340134145040398),(1791,409871548636438542),(1792,7600896314764337471503),(1793,579412158749192656499387793422),(1794,1288061931101593622),(1795,129204831371294),(1796,1925349),(1798,270367),(1799,133056343687246),(1801,15435980864),(1802,1094503917571096749),(1803,113260167405646),(1804,10551749296938616537105),(1805,14362312793),(1807,15436791932),(1808,8043708236831480209423),(1809,8966099523852983263413),(1810,128656685768782),(1811,14020579451587936239676),(1812,73450766716523544792621120),(1813,10552235715935009497113),(1814,1094495120404119727),(1815,8523418197380820164758),(1816,981886981669904411),(1817,1585386926071545888),(1818,708167595791243854139286085654),(1819,5718887023599782453270),(1820,990912328639266973),(1821,584374197026853189020225249420),(1822,1053944575707963435),(1823,1040450275608486038),(1824,15436054643),(1825,129207784521915),(1826,69823878775441777262977166),(1827,119310837670039),(1828,31435871699590946763186190),(1829,1657393389530120209),(1830,86446239585456102966550550),(1831,1040455771018895529),(1832,810742502202245148),(1833,128658297241706),(1834,85771571306524),(1835,128657222615129),(1836,126458199769116),(1837,4612167947571941343261),(1838,129206576603295),(1840,968374535937319057),(1841,8523422700980246143126),(1842,87971601801366),(1843,10738720918),(1844,118209782218911),(1845,9664077871),(1846,1099011915513651410),(1847,8633724777281293246507),(1848,981871589849776161),(1849,4612167947022185652241),(1850,1067482319471222954),(1851,127005875372078),(1852,1058472370632253615),(1853,1585335794418778144),(1854,1035907085977919535),(1855,119856431865937),(1856,1414224295265525786),(1857,1094495670428688586),(1858,11585118260681968443421),(1859,129202281103441),(1860,1294369),(1862,12482723873),(1863,235851150385184),(1864,1026941125121343645),(1866,102814739316764),(1867,1661864000386097184),(1868,87421576511512),(1869,57491484122094753617131021208209915930),(1870,96218677207089),(1872,126454441230369),(1873,66497856869826268782346380),(1875,74054823978158554413744268),(1876,8929260079450915717270),(1877,10469744704),(1878,126458200187035),(1879,9664208929),(1880,102814941667361),(1882,15369224225),(1884,71032804604059206840533146),(1885,120410416078998),(1886,102816284008602),(1887,8117553800062038524103),(1888,120960977576123),(1890,1657384043480096815),(1891,4422025845073558185439650098970641),(1892,777488611213829415970521333810),(1893,990912328639266987),(1894,1089991520709894331),(1896,1630371791766110250),(1897,1035930730847658126),(1899,837748699890663473),(1901,1414215499172503602),(1902,1040432130646196270),(1904,126456320933946),(1906,264946674421302480245042307086),(1907,1032512722968162813316231036954),(1909,794828235425369800535599185946),(1910,68173412163607),(1911,12765561280206010277919),(1912,648586521364127759),(1913,15435563063),(1914,37782879758955350617096239),(1916,11806749441829015871520),(1917,128658296979562),(1920,282280554095039643588122443799),(1922,15237960914989107077151),(1925,14056981969858187427872),(1926,309517351981630540618521722909),(1928,15436529697),(1933,114856586921469712085499963),(1936,126456052187152),(1940,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70444f86ff0fa9 0xb0c0b3822d06f2 0x4403187f70f8a 0xca414782c70a0a) (w 0x10241138661064e 0x1fc3ef8b0d0e9e 0x1e419e41679042 0x219c3a7826302ce)) (q (w 0x2c3441080630f8a 0x1e6282807f0fbe 0xb6c6d8855d10f1 0x1c6c03f87df161a) (w 0x190c37d82d3101a 0x1f542ef85e50672 0xa3c0e0820f117a 0xca41938577058e))) (q (q (w 0x1b4c33f893f1346 0x219c55a84dd0db2 0x208403187f70f8a 0x1fc3ef8b0d0022) (w 0x106429f8bce82cf 0x190c3468db10962 0xd6c11785df0bca 0x20843e2883110ce)) (q (w 0xb6c03f87df161a 0x4416382c3032a 0x2d52113c0630fee 0x89c2ba822d8382) (w 0x23ec2b7884f10b6 0xb0c0ca82330096 0x21a4163828f00b6 0x1f7c58680110f8a)))) (q (q (q (w 0x101420383f700fe 0x14140b383ff1082 0x216a113c0630fee 0x270a169c56f1652) (w 0x38405980bb0892 0x23ec427876f01be 0x70c0db82330096 0x1f14418886710d2)) (q (w 0x10142038b0d0022 0x14140b383ff1082 0x242c26c86790c32 0x1fc3ef88cf0cfa) (w 0xc2c43c40b39042 0x101c3e280b316aa 0x2ee410850502ce 0x1b920dbc5cd10f1))) (q (q (w 0x2ec2978201088a 0x13640db85750166 0x89c467867d1216 0x1f7c586882100c6) (w 0x14140b3840700fe 0x8cc02582d28167 0x136416382c3032a 0x1c2433f890b0652)) (q (w 0x4441080b30e16 0xfdc03f87df161a 0x14140b383ff1082 0x2d52059c0630fee) (w 0x15d469881c103fa 0xca40db82c7051e 0x242c33a86ff09b2 0x21a40598655113e))))) (q (q (q (q (w 0x208403187f70f8a 0x1fc3ef8b0d0022 0x2ce2828167080e 0x203205dc5131179) (w 0x2ce41080b3125a 0x21e425a8b3d10b5 0x21040598a1b095e 0x20840b383f707fe)) (q (w 0x141403f87df161a 0x370c1e08b2a8167 0xb7c53d84c112ee 0x1e3c3b78489090e) (w 0x18d43498e6702da 0x2084418886708be 0x78403c85050022 0x2cc03f87df161a))) (q (q (w 0x2cc357806307fe 0x1e41a3884080f3 0x1e600880b308fe 0x2eec458827917fd) (w 0x80c5ff40b388f2 0x18c3fb876f013a 0x1fc3ef8b0d0022 0x38c5e5416780f2)) (q (w 0x74c0308ba70266 0x21a45ff82030f5a 0xb5c6278391161a 0x19d444f888905aa) (w 0x19f448584cf0e9e 0xd7c05982c7119e 0x4403c884b08f6 0x1fc3ef80630fee)))) (q (q (q (w 0x258a059c1671042 0x235c549804f0a1a 0xca400e83268383 0x18b4098401d8cfe) (w 0x177c02686550cce 0x219c0ef82ff045e 0x2c3441087c51062 0x4c20e9c07f0fbe)) (q (w 0x1342038147828e 0x1bfc10e84dd030a 0x27b430c862d1216 0x193c3288655113e) (w 0x7043e2883110ce 0x2c3403c887102ce 0xb3c03f87df00aa 0x2aaa0f0c82105a2))) (q (q (w 0x4c426c811113a2 0x185c30d88890db2 0x1a3400f80a501b6 0x1342fb80e5080e) (w 0x16c6bc85e5030a 0xb0c0ca81d303c2 0xc9c16382cf05a2 0x1f1441888670652)) (q (w 0x4441080630fee 0xdcc43a80550776 0x59c3b781c10e9e 0x1fc3ef8b0d10e2) (w 0x12c43480b31726 0x51a02dc0791096 0xb3c1688185009a 0x20843e2883110ce)))))) (q (q (q (q (q (w 0x1e443881670382 0x1fc3ef8055161a 0x7c05380e0814b 0x178c0c285f30d1a) (w 0x7e02a88350bb6 0x2c406e80910261 0x145427285748123 0x1a44295819906b2)) (q (w 0x29404885db003e 0x242c10e84dd080e 0x1b8c4d786191346 0x19ec33e8889113e) (w 0x21d402d86750cf2 0x70402a874f06e6 0x2c343e2883110ce 0x21c42d8807f0fbe))) (q (q (w 0xeec3b7816707c2 0x212c43480b31726 0x216a00fc04b00f2 0x5b43c784b7020e) (w 0x59c26c84cf0e9e 0x50409c8bfe80b7 0x12c00f87ad11c6 0x1fc00880630fee)) (q (w 0x17fa00fc0791096 0x502052c67f127e 0x212c03288e300b6 0x1b64267874f00f2) (w 0x44586801f014a 0x1fdc410807f0fbe 0x15d202dc16700c6 0xc9c0db80a78a1a)))) (q (q (q (w 0x222449986750466 0x2c3441081330c56 0x1e4438807f0fbe 0x23e405a804c81b7) (w 0xb3c16882c3032a 0x8743b78329058e 0xdcc43a88710dee 0x1d3c43480b31726)) (q (w 0x1eb403c884b099e 0x1c2c0b386d900b6 0x1f7c0088b0d014a 0x18c3fb882100fe) (w 0x2c407b404d803e 0x227c09a88dd016a 0x36c02686751112 0x20c4433837310ea))) (q (q (w 0x2e4c1dd876f0f8a 0x1e442588690166 0x137420384d90e16 0x29436c84cf0e9e) (w 0x1f7c0088b0d003e 0x18c3fb882100fe 0x18402d87ad02ce 0x29436c84cf0e9e)) (q (w 0x208403187f7003e 0x1fc3ef8b0d0022 0x2a0c161401f82ce 0x13623d8c75070a) (w 0x14fc2438a7104d9 0x13740258d570f5a 0x8bc4408bf31582 0x25dc4d1890b136a))))) (q (q (q (q (w 0x14a428681fd113e 0x313c33a867b0cfa 0xb5c4678dcf163e 0xd3402682c705aa) (w 0x2c34410883108f6 0x21041ff88710fbe 0x1e4425876f003e 0x18c3fb807f0022)) (q (w 0x7436c84dc809b 0x219c3d6809d00b2 0x2c3441087c51062 0x7c42083ff0fbe) (w 0x265202dc07f0ede 0x238c0a0816d0272 0x294193804b1aae 0x11fc26e86d90cfe))) (q (q (w 0x21041ff805b009a 0x2c3403c884b003e 0x1f7c41080630fee 0x2084186801100fe) (w 0x7e0828bae8023 0x27a2026c3d50aa9 0xb34192405b83ea 0x1e602c89a680c7)) (q (w 0x35fa03fc3ff15a1 0x94c50d409d8622 0xe241c18a248167 0x38612a888681b7) (w 0x12aa072c01d0e15 0x12d424c40f78212 0x4e635283e88223 0xe620a3cdad15b1)))) (q (q (q (w 0xbec4f7416785f6 0x7060d38524836f 0x9020e9c0810829 0x2a3459941e197c2) (w 0x86c110808c8407 0x7ec0368ce8843b 0xb4e071849a844f 0xea16fc3950f61)) (q (w 0xecc5308aff00da 0x83c10282e4861b 0x3cc51088d885cb 0xcf62d58d6e8673) (w 0x200a1a3c06b0add 0x26f21acce4d0dda 0x544446435b959a 0xe161298b1e8707))) (q (q (w 0x15da08cc1f50231 0x7ac6d2439184b6 0xf0e2d8883c8733 0x12b220cc4690261) (w 0xe74567441b8762 0x21342da87f48847 0xca4155822e8873 0x2d5221ec67f127e)) (q (w 0x634130444586ee 0x38c65242618312 0xc9c15682fb0262 0x112633f88c30652) (w 0x9ba260c8890265 0x2f4c12281d10096 0x12d4209426f8346 0xfcc1d28bd689cb))))))) (q (q (q (q (q (q (w 0x136a274c8bf07e2 0x3462c45138812 0x127625b849c8adf 0xfca2d4c25b1c95) (w 0xc540c945e980ca 0x16b405545ef862e 0x8cc0ca8a388bef 0x17fe26d86d9127e)) (q (w 0x8cc11a8e6f1805 0x18162da80aa8c03 0x185e24084830d19 0x127230cc48509b9) (w 0xa544e2449d81da 0x3740dd8009040e 0x4d406f83290122 0x137430386d28013))) (q (q (w 0x24192409180ea 0x91402f82668013 0x37e0f980dd9976 0x8ba0ddc42f1719) (w 0x4d4695420784a6 0xa5649f88c30462 0x421c4c3890829 0x105c24f461d8b56)) (q (w 0x18e62f38ac08c6b 0x18fe1da81f70ab1 0x13c2048add0265 0x2260b780888ca3) (w 0x35fa32dc3b11281 0x18e46bf46618cea 0x198e0ed89148c73 0x315a337c2cd1875)))) (q (q (q (w 0x13c47c467983f2 0x1a4e0aa8e188d23 0x12b234acc451085 0x2baa355c4ab13aa) (w 0x2bac3a5415582aa 0x1abe30e8e0f103a 0x1ea235cca991095 0x2e1c17d86af0c3a)) (q (w 0x1b401780af04fe 0x1abe034805f185a 0x155469183450ad9 0x14cc2788e470b96) (w 0x61c35785710dc2 0xcc0f982b704fe 0x86c06f46af80da 0x1abc15d8b871976))) (q (q (w 0x30ac39b40df805e 0x1b962018e488d5f 0x42376c8a51cf5 0x246c3f546f98b5a) (w 0x94c4fb46fb864e 0x1d3e37c80aa8e37 0x1e7a3b7c5ad1029 0xf2c02646af8d5e)) (q (w 0x1eb65c980cc809b 0x348a3e2c0ff1a31 0x1d3a3eacd951d4e 0x6a3efc0c904fe) (w 0x114421a47f7848a 0x1ea4527878a901b 0x20c630e8d5110ae 0x42c69484710da9))))) (q (q (q (q (w 0x204c66088fe9083 0x274409484f8f3e 0x208a42dc7811086 0x164418486784a6) (w 0x33343cd48318f52 0x28a441b48698f3e 0x21a2438c8a70f02 0x35d47074869994e)) (q (w 0x21e66bf881c90eb 0x36d4444861d0cea 0x20dc25a887490fb 0x21d6434887d1086) (w 0x230c4a485d317a9 0x213c1f586ad0d4e 0xe5410e8e6b184a 0x13c44d4802502de))) (q (q (w 0x1ae4291851f069a 0x9fc6378bdf030e 0x87617d82bb015e 0x230c1938db50f35) (w 0x26146bb487d8cfe 0x94c37d48879b6a 0x1e6c3d787a3111b 0x204c44688369153)) (q (w 0x1894443488d9086 0x11dc394834d09e2 0x223437c80ab1532 0xc5c68c856d1152) (w 0x2bc17d82eb043a 0x16ec281859d0fbe 0x28f41a0840f0b72 0x9e46828d23068a)))) (q (q (q (w 0x2fca10ec27f1b2a 0xd3452384f11d0e 0x2a6423b816f0a3e 0x18ac37c86a90156) (w 0x22a2312c0af0262 0x1e6c3b987af0622 0x204c660888c9153 0xa407f88a90c4a)) (q (w 0xbda312c0e3005e 0x365451e8625043a 0x348c1a08345081e 0x16ec2dc82791a0a) (w 0x9fc15d87df0b3a 0x64c39486b8843b 0x8740fc81ed09e2 0x348c1a085bb0a06))) (q (q (w 0x87613f82791a0a 0x32a461680ff1591 0x37c1224625828a 0x21d206fc2bb03e6) (w 0x1eb42e585270a66 0x2bc1a483451a32 0x34621a4c2f705f6 0x149c27f88750a66)) (q (w 0x350a35cc2f705f6 0x1f40ec8c5d114e 0x11fc056812100f6 0x12ac1a486b90b96) (w 0xc5c038801b015e 0x2cc3cd407b85ee 0x2ce4538e0e80fb 0x391c291834980fa)))))) (q (q (q (q (q (w 0x2bc35c85cb08fe 0x346243ac2f705f6 0x11c42e584ff1b46 0x132436a8c17098e) (w 0x6c03d84af10ea 0x1ee013802f0066 0xcfc1e9816f14b5 0x389a266c4cd0d56)) (q (w 0x22244a486cd0826 0x21d643481350c4e 0x172c23f887100f9 0x12ac63788750a4e) (w 0x2f7c0c389a9099a 0x9fc10e807b17c2 0xaec15b80af04f2 0x9c019804b0036))) (q (q (w 0xbec3ef80df00e2 0x172a038c02f05ee 0x334056845d091a 0x1ee3ef82b704f2) (w 0x1c63ef8e8900e1 0x1f642184b5106d 0x12bc2548ca7114e 0xbdc17d8e890692)) (q (w 0x20c4707434988fe 0x42c07f89db0c3a 0x13bc05784710692 0x6c7238523019a) (w 0x87422e86248693 0x37c00d8d951a46 0x744041421d8fbe 0x3fc68c804103ae)))) (q (q (q (w 0x13fc0a28ca9185a 0xd2c214884a88bb 0x2a445c283ad1946 0x346435c85350a66) (w 0x133622e84ff0036 0x21f43568d7d07cd 0x1ae67358c25109e 0x1ae4044838b04e9)) (q (w 0x2f7c110803b072a 0xbdc17d84cd17c2 0x37c00d80af04fe 0x2263ef807108ba) (w 0x19d4366841310b5 0x31bc43481311112 0x224071810b01fe 0x6c057852708ba))) (q (q (w 0x1c603887df01be 0x9fc03883490b95 0x37c3ef82bb056e 0x8ec62e4071843a) (w 0x39ac612802303b2 0x22600d8c2d04c6 0x1e6c3d78ca71b05 0x32a2059c0b30f3e)) (q (w 0x22405981451b1a 0x212c247848d015a 0x172c28f847f1082 0x226278801b015e) (w 0x2ce0a280831859 0x103c1a28b3f0199 0xac01880870b7e 0x1aba13ac3690072))))) (q (q (q (q (w 0x309414a823b0e16 0x74405982751cd6 0x64c29a853303ae 0x22429384ff0b86) (w 0x7b40fc802b0072 0x76c01882e905de 0x37c00d821d00e2 0xadc057827904fe)) (q (w 0x347a038c7df0576 0x207443984db04a6 0x2382044c61d1aa2 0x117c044861d1bd6) (w 0xfd41fb853306d6 0xe457f8bf90326 0xc417781ed03f2 0x6c038827904fe))) (q (q (w 0x2aa059c4ff01be 0x1be404481d797ee 0xd9440e421d89e2 0x16b455480ab0c3a) (w 0x102437988210e7e 0xd94055427587ee 0x2aa437c8d51052b 0xa5443943498e9a)) (q (w 0x1d44554861d0df2 0xbec204834904ea 0x8741fb8a6105ee 0x1be40eb8872852b) (w 0x3fc63741d78c3a 0x15746a843498216 0x268c055857517ee 0x94c6bf867b0df2)))) (q (q (q (w 0xecc68a436b89e2 0xdac2578eab102e 0xd2417b82fb096a 0x6c278829503ae) (w 0x88c17b42958a4e 0x14cc1fa8193005e 0x155472184ef0a2e 0x13fc0598295076a)) (q (w 0x1c415d827904fe 0xd9406640b381be 0xed472184ef0a46 0x1f7c03882bb04fe) (w 0x10420a42958166 0x22141f8803b008e 0x76457d802286d7 0xdac03082631096))) (q (q (w 0x22b410e40239a32 0x88401d80610c3a 0xadc0118bdf18de 0x147c06f801b00e2) (w 0x2cc13f829509e2 0x2d5a011c2eb0576 0x76636a8c171a0a 0x94c25a8275139d)) (q (w 0x88642a88651036 0xadc13c81d90046 0xa5427881d70166 0xaec03880df0036) (w 0x21e2011c2fb04fe 0x98e397867f0c3a 0x174c2e8855d1be9 0x1eb42e5859d04c6)))))))) (q (q (q (q (q (q (q (w 0x8c1d983a90442 0x2cc28f82b705f6 0x6c14a84f103ae 0xaec3ef807101be) (w 0xfdc10e402384fe 0x2220ebca610692 0x11cc2e587d518de 0xfd446081d907ee)) (q (w 0xc4015803915fe 0x147c15b827905ee 0xa540eb80b309e2 0xaec03880df0036) (w 0xba4011408984fe 0x220c2e540238112 0xecc3128cd50646 0x11741b581cf00f6))) (q (q (w 0xadc13f82e9062e 0x18407f814501be 0x32a4616804100e2 0x10408f87df0046) (w 0x5146548c2d01fe 0x8e3ef82790046 0x2fdc4fc83b509e1 0x1ee4ed8c1080e3)) (q (w 0x154a021c0430719 0xe74391408983ea 0x37e25a84228167 0x94c08fc55d103d) (w 0x73e2bc857310ce 0x222407484191641 0x1e5464441d7923a 0x19dc4a485d503ae)))) (q (q (q (w 0x76625c86f90cea 0x2ae417d8b7b0ef5 0x1a0a10ec2531afe 0x2c4c14381db1766) (w 0x348450b883505f6 0x38c078827f15e6 0x22245178359026a 0x1dcc05c821d0cea)) (q (w 0x1df43ba877f0f0e 0x16d465487790ea6 0x76210ec4930df2 0x75c3cd87a90622) (w 0x24f20ecc5b10cea 0x1eca110c45f0136 0x168c38686310136 0x1754108844b09f6))) (q (q (w 0x45408988b90522 0x3a40eb861f0e4a 0x12e42d685b50442 0x28fc18883270372) (w 0x84422585c08443 0x44c45c82910baa 0x75c30f8725022a 0x1f043d4885f01d2)) (q (w 0x28fc19381b90442 0x12e42d885ad0622 0x29a429087fa8227 0x2d2c27581db072a) (w 0x156c2ce811f12e2 0x45625c85d50ba6 0xbec1848b7b0ff5 0x20740eb8725022a))))) (q (q (q (q (w 0x76408987e50f36 0x44e2d886f90b6a 0x49a06fc0df1025 0x125c229844f006e) (w 0x10c208ac4eb1cda 0x11a424f411f8926 0x19ac31686c50262 0x47c2cd826905ce)) (q (w 0x1fec07981150b4a 0x47e0f78217042a 0xe543948a6b0326 0x25c45a584eb03b6) (w 0x117c2ad855d103e 0x44c3be84930df2 0x1e6c40d85b50fca 0x47a0ebc5b1103a))) (q (q (w 0x38541ca879b03b6 0x1ca440d845f0326 0x16d43f284eb14d6 0x1be42d8881d0926) (w 0xd3403c801a823f 0x1ddc44e88fd1026 0x1694079834b0a62 0x88c29681150ff6)) (q (w 0x47c2a983cf044a 0x29ac0c98e15072a 0x1be422f84eb0e52 0x206c2da87e50926) (w 0x1e62d8881d0f36 0x607980010265 0x34740ed8c870d2d 0x47e37c827f08be)))) (q (q (q (w 0x31820ecc2d71bb9 0x1d7a110c95d062a 0x47c37b88c31c56 0x764110831715e6) (w 0x207c6f187fb04fe 0x1e6c40e81d700f2 0x1be42da877d0fca 0x1e608984930b62)) (q (w 0x47e37c831716f5 0x47c4e9821d0035 0x47e37c827f0226 0xe820ebc25d0035) (w 0x1a1c24c855d0d3e 0x101c2408461052e 0x136c26c8413080a 0x16b436386d90e5e))) (q (q (w 0x12d42da87ef0fce 0x614168875a83b3 0x233c6bf8835051e 0x38c0788ca50036) (w 0x19fc4618131026a 0x63c0c386f903b2 0x1ecc3f3879703fa 0x44c3bc83170fde)) (q (w 0x8762da811f00f2 0x177c00d824d0039 0x25242eb8ca50522 0x1b3c071812f0cfe) (w 0x11a45248a650db2 0x87405f84650186 0x61c37c8079096a 0x1f9c3cb81fd031e)))))) (q (q (q (q (q (w 0x1de418b87ef0f66 0x30e08985b5023e 0x47e2ba83770459 0x191c0f2855d0e36) (w 0x23e418581b30c1a 0x94c4678d7f0476 0x222433a862b1346 0x2f4455b421d826a)) (q (w 0x25240db8b868443 0x4cc52480e30d9e 0x12d40ec88c3026a 0x1be411084eb0fea) (w 0x16d43f8845f1862 0x87418788fe836f 0x1e5c2d88253017a 0x16d43f7845f0f66))) (q (q (w 0x16d43cb81b70036 0xc9c17d8cae836f 0x76c67386f70cfe 0x90c12287f5048e) (w 0x8840d1805b09c2 0x30c402587f10df2 0x4c20d1c5b508be 0x6144e38b83017e)) (q (w 0xc9c185830f117a 0x88633f893f1186 0x1ecc3f385b103b2 0x76612985b50fde) (w 0x10e427581f919e1 0x68c00d805503b2 0x117c61886f9035e 0x15d40ee84448347)))) (q (q (q (w 0x1bdc38585450e36 0x15742d885b50442 0x9f44ae41d984a6 0x6dc0d18bb7195a) (w 0x1be42da87970ef2 0x6de69d8b7e8347 0x1a5a110c4ed034e 0x3fc72c422584fe)) (q (w 0x117c11084eb1742 0x2a22110c6f904fe 0x117c2758e5901fe 0x94c45942638df2) (w 0x9d60ed82fb032a 0x285c13a80cd1429 0x9fc4ae801b08be 0x334c2e542798df2))) (q (q (w 0xa845288cdd157a 0x6dc0d285190326 0x2574276827905da 0x1be413f822104c6) (w 0x117c37c822509fa 0x71c4dd8192836f 0x30c0db81a28443 0x30e03c81130926)) (q (w 0x34042d38e230b95 0x68e69d81a50a32 0x68c69d80cd0585 0xb0c22f80cc8347) (w 0x220dbc5b50fc6 0x1b6433f88c30c36 0x1ed425a880109b2 0x263ae88050ffa))))) (q (q (q (q (w 0x1e640db8d6b058e 0x6de22f80790186 0x2416782d103b1 0x1ff43da845f0eba) (w 0x16c410e8055100a 0x35ac00d88050f6a 0x202c270879908be 0x16c440486f909d6)) (q (w 0x68c0fe81b7034e 0x1e424986f908be 0x16c440485b50fc6 0x277440540098186) (w 0x1b4c4d184df0aee 0x4bc53241a389b2 0x10142038a4d08da 0x2ec02a81db0346))) (q (q (w 0x24fc00e86b50652 0x1b64366830b0cfe 0x1ed425a84d91436 0x14741a688050ffa) (w 0x202447e801b04a6 0x20042da87e30b62 0x262a0d1c45f0f32 0x1f8c135821300da)) (q (w 0x6de2d888090b6a 0x1be40db8a6b18a1 0x20242da87e30e52 0x7f462841b78b62) (w 0x16c440481a30e52 0x1be42da87e314d6 0x380407285748347 0x1ff43da879904a6)))) (q (q (q (w 0x120c69240e5900a 0x39ec26d85cf0902 0x252404d830b096a 0x1c24380867f1216) (w 0x1f8c2d685750e16 0x1ff42d888090b6a 0x169408a41d984a6 0xe9c10b82150696)) (q (w 0x15744058e150aa6 0x6a08ac8070ab6 0x117c08a81d9036e 0x14cc62885310a4e) (w 0x29ac2d888090346 0x1be424985b50fc6 0x6de0d38c62822b 0x202c6bb83951c29))) (q (q (w 0x8742ae86ad08d6 0x94c70080e5003a 0x4543ff81b70036 0x149c2998c5103fa) (w 0x20140048a6b0346 0x1dec3cc87b50ffa 0x117c06187e31012 0x44c2d886f90b6a)) (q (w 0x378c3d4400980f2 0x7dc4c540798b62 0x1bc0648e790187 0xd44c58eac81cb) (w 0x33b40408a608227 0x64c0d08cba822b 0x211403c88728347 0xf2c1f940798b62))))))) (q (q (q (q (q (q (w 0xa943d741d987ea 0x1faa0fece3d0ea2 0x2dba10bceef0b06 0x8c161421d815e) (w 0x85416b8d4284c7 0x9f618b878084f3 0x24e416a89d30325 0xa560e3883b04fe)) (q (w 0x32445bd8b6704f9 0x29a4421851b08f6 0xb542e385bd0326 0x6c12981c71076) (w 0xae413f8295128a 0x1bbc325427d9026 0x52c3794295840e 0x41441b879f0972))) (q (q (w 0x76c17c82eb8216 0x20fc6f78843052a 0xbac3c0429585f6 0x7b418b82f91086) (w 0x20fc5bd82fb052a 0x9fc53484e109d6 0x6c0d281951026 0x42c4464295834e)) (q (w 0xbec18b82f91486 0x169c0c98b7b03da 0x69400d82950b3a 0xa5613f883b034e) (w 0x35fc1938e9d0035 0x52c09888890cea 0x3fc08287810f3e 0x204c13f82f901c6)))) (q (q (q (w 0x4fc096414b815e 0x22cc0a28031136e 0x6c6f98a8b04a6 0x52c0ed82ed03e6) (w 0xafc0ca881305f6 0x257414a827f04fa 0x9e40a5412d84fe 0x2dfc4ae82fb0542)) (q (w 0x4b613f812d142a 0x8542de8d3b14d1 0x208a0a5cb7b16fe 0x1df4098862716d2) (w 0x1eba13cc79b102e 0x3a543d1827d96d2 0x19d433b88890262 0x3fc0858279119e))) (q (q (w 0x2bc0718b7b05f6 0xbc122801b020a 0x2dfc163827f05f2 0xbe407f81051952) (w 0x2a3a0a5c27f0296 0xa56193824719da 0x9f433b42eb8cea 0xbb6676801a84fb)) (q (w 0x3a543d1827d0529 0x32a417588890262 0x38c5bd82fb04fe 0x9f6085810501fe) (w 0x42c13e8ca904f1 0xbec07180ff020a 0x9e6057827f16f6 0x230427684751461))))) (q (q (q (q (w 0x140c0c9427d87ea 0x69428d8595158e 0xc401c83f504fa 0x9e450b8a89042a) (w 0x52e5bd827f0296 0x8541108d0112b1 0xa840e3827f142e 0x34044e989388443)) (q (w 0xbc1fa8d7b0a36 0x71c1508221006e 0x2dec0a582c5057e 0x2bca096c12d04fe) (w 0x9fc15f82c50442 0x88613182bc8297 0x33210cc5010431 0x38bc2764263885e))) (q (q (w 0x3c3213ccbe5085e 0x544337427d8972 0x10e0c3804282a3 0x44a175c1771711) (w 0x13ec74d4113805e 0xdae12a86508647 0x2c3a1c6c0530dc9 0x224409943a1896a)) (q (w 0x3342207c04f04a2 0x944152441988fe 0x108e0858ebc854b 0xfc2222c99d0269) (w 0x4d2225c8851416 0x38c6cd444f815e 0x1eba22ec49f0932 0x249c3bd44699de2)))) (q (q (q (w 0x124c25784c30956 0x125e64e87a888e7 0x2352266c02f0085 0xcc2df44df80f2) (w 0x1b5c2cb451f805e 0x160e2428a788a43 0x121470d84b50ecd 0x168e22f84dd09b6)) (q (w 0x16f6064842b08f1 0x236a2e0c7170935 0x1cc2306c303152e 0x2dc3f6461b8ada) (w 0x7445e9461f8ece 0x36ac00d46259792 0x191e38e849a8c63 0x1cfc3a88ba50e8d))) (q (q (w 0x2e943cd46518e7a 0x19be3d187990f5e 0x3522341c0f319f1 0x208a357cd471476) (w 0x12d4439880f17d6 0x1b6e0e286da8d73 0x1b9619489911dd5 0x1a54377cc2310b9)) (q (w 0x5c409446959086 0xab453e4129815a 0x19466be86508df3 0x134a386c9750035) (w 0x96c39b471784ba 0x19be337871d8f36 0x203a3cac5571221 0x1f564c8877b0622)))))) (q (q (q (q (q (w 0x15e42ba83ff1c49 0x12ac21984ac8fbf 0x1fae1818a9e8867 0x8662a882190ab1) (w 0x20861f089691839 0x2082418c3b31d21 0x5843be8c2d028a 0xffc26b41618e7e)) (q (w 0x21061ff88129043 0x1552427c3b716c1 0x14dc0c3856d006a 0xd2c35584590b96) (w 0x2c1c27e8b8509d6 0x2bfc2aa45378762 0x14dc1ec83d310b7 0x7ac2b445378762))) (q (q (w 0x15a61db8e8283d7 0x274206ec1f701b9 0xff626c84dd07fa 0x1754148820b0bbd) (w 0x82e19383250372 0x25244f68bab0ba1 0x2f942b484ec90d3 0x12a407182e304d2)) (q (w 0xedc4fa4871885e 0x13b413482e301c6 0x174c2ce85930b2e 0x248c2178871095e) (w 0xde44e848719292 0x6fc2098cd106aa 0x242c33a825307fe 0x21d61818d7f0cfa)))) (q (q (q (w 0x7fe17081ff05d5 0x1fd243cc9350ba9 0x21f63bc873b15de 0x200c0748d670ef5) (w 0x16c405540e99a8e 0x1d9c1668816911b 0x22a620183909123 0x3d245cc2530aed)) (q (w 0xf142a148bd93ea 0x102452a43bd877a 0x1e6a1e2c04f01ce 0xf1469587af16ce) (w 0x2c442fd43c580e6 0x230c01f8233026a 0x158c0488a55127e 0x1d6402786d90aca))) (q (q (w 0x1dfc3ba84cf04aa 0xf1472a87730f22 0x144a1e2c07317b6 0x37f444486cd0986) (w 0xde41364543809e 0x15e446e82e5097a 0x102412a836b0a26 0x24cc36685431066)) (q (w 0x18ac44489231346 0x13c0738dfd0c4e 0x1024488879a85cb 0xb9469587af0986) (w 0x199c2f842e580e6 0x4cc62c800d002a 0x182c3398233026a 0x13c12a893f1186))))) (q (q (q (q (w 0x36244b9877c897b 0xde42e68c2f0dd2 0x1c2c28985790aee 0x95402784bd0db2) (w 0x1e443bf87870eea 0xf141728e550ee6 0x3162172c07317b6 0xde4304848b01a2)) (q (w 0x23e432b865508ca 0xf1602782550466 0x1c2c30586730add 0x17e43748d890af2) (w 0x15e225ec9d1185e 0x150e1bc837b118a 0x144c36c801d0ef9 0x1dd43c3877f097a))) (q (q (w 0x12f612a804f0a86 0x2dc428984bb0789 0x8cc32a889f1216 0x9543c3877f097a) (w 0x2d0c2fd43c5809e 0x158c49f803f0462 0x24436c85650aba 0x13c1e284cf0eb2)) (q (w 0x39543b9879104aa 0x1434116407380e6 0xf16486809a8123 0x12f619488e51d19) (w 0x15be3a981630ebd 0x17c648584af0a25 0x16c440e84eb13c1 0x17e464088148bf3)))) (q (q (q (w 0x16442c745f9805e 0x1a40178a891742 0x144a2c7c06d13c2 0x1b343af814f0d72) (w 0x3cc05781371112 0x11fc34e41378ff6 0x3cc39f881308f6 0x53e3cd88170ff6)) (q (w 0x53c1a68c2d130d 0x163c3fd80f3026e 0x17c409879b0e7e 0x205c025806d00d2) (w 0x4b461341378bf2 0x205c1b580f30ff6 0x1cfc09b801b0bf2 0xcc2aa855b185a))) (q (q (w 0x1841f0879b0062 0x1084212831c826f 0x31ec1f284990026 0x53e1ce8977123a) (w 0x10862a88a0f0ab1 0xd2a2acc5c30a39 0x127a22bc4571956 0x39ac4fb458f81e6)) (q (w 0x944027801c8bf7 0x21cc188878a8d3b 0xf84096874e8d73 0x232e2e28220918b) (w 0x21ca46ac2c70441 0x20b442f8809111e 0x2ac72985b111af 0x137e26f80aa91bf))))))))) (q (q (q (q (q (q (q (q (w 0x222e53e888b1125 0x1cfa470c42f0c39 0x94c55a48e5899e 0x216e1da885a922b) (w 0xea48dc06d1da5 0x29841d4804515fe 0x91c62d492780c2 0xca417d87d50036)) (q (w 0x25ca496c325119e 0x6c73582f705f6 0x5144b3805d0062 0x1df40a1813d0096) (w 0x8c1108105032a 0x24e630e878a926b 0x230c5f68ad70265 0x104c05586d91d52))) (q (q (w 0x1e0408583490b5a 0x24d465487730046 0x2506071827f0f1e 0x18744acc3650f15) (w 0xdc2d683f50156 0x9fc3c78941005e 0x16447d87809283 0xbec4b98dd70096)) (q (w 0x6c0f6825305ee 0x1df43c48bed1a62 0x8844a08023032a 0x9fc49a8ca90ee6) (w 0x35920f6c27f1272 0x9d40a28ca91426 0x1df417c81f30036 0x9d60f6895d0442)))) (q (q (q (w 0xfdc1ff8a610f01 0x3a541a48b6f126b 0x9d407181051d62 0x7b60f682bf015e) (w 0xa540a28e651951 0x9a417188ab0cea 0x1dec3be87d5057e 0x38ca13ac0e303da)) (q (w 0x1dcc06481070f06 0x19f4444890b0262 0x1df43ea82950cea 0x9d405780e303da) (w 0x32a40b48e9884eb 0x15ba13ac77d04ea 0xedc5af493982d2 0x39643c681db18de))) (q (q (w 0x223c4598a1b1bae 0x1e443bf878704a6 0x6c0d38e589283 0x1df449c81951282) (w 0x64c13d874e9283 0xaf43c48db90a96 0x17447187831282 0x7b43ea877b04ea)) (q (w 0x255463142bd8efa 0x1e342578c6f09d6 0x223c50d874f1cb2 0x250415e801b04a6) (w 0x1e1c02e88e30f06 0x1dec3ea87910efe 0x1df413a893903da 0x286c60c8784857b))))) (q (q (q (q (w 0x96c5d280330f06 0x1cd472a813f1cd2 0x1f543c882bd02e6 0x9d449c81ed0ef6) (w 0x306c3c242bd8efa 0x96c5bb8ba50f1a 0x1df43c887351caa 0x1e0443a801a8e9f)) (q (w 0xc43a7806100be 0x1dfc3ba87870066 0x6a3a7c77d0f22 0x31bc37988d30d32) (w 0x1554355878d0f0a 0x1e4401d8d87008a 0xaf43b9874f0faa 0x1dec13a877d1272))) (q (q (w 0x29ac30e404583da 0x23ca34cc78b09da 0x1a64697809b04d2 0x36e42a581f70326) (w 0x1dcc3a787d50f12 0x9d43be8939057a 0x1a660ed81ed0ef6 0x234c3c08bf90f09)) (q (w 0x1a6400d825310ea 0x1dd43c38789008a 0x1d3c3ea87910efe 0x1df449c82bd0ee6) (w 0x1160f6877b04ea 0x223c43a88d311e9 0x1dfc3ba878704a6 0x7b43bd87d50f22)))) (q (q (q (w 0xaf43b9877d1272 0x39642178abc8d33 0x1e2c469861d0f0a 0x9044c58193048e) (w 0x1a6400d8db90a96 0x1f543c480450072 0x24e415e87730e9e 0x7b43bd82750efa)) (q (w 0xedc2f884aa808b 0x2ae43c687850cfa 0x395412d8b7711a6 0x1f543c880450e6a) (w 0x9d449c81ed0ef6 0x11615e87730efa 0x189c53e82ad06b1 0x16bc3c788e90cee))) (q (q (w 0xb6c02287790f0a 0x7b63be87910606 0x9d65d08bdf1779 0x16d42d989590155) (w 0x1de41fb8e551552 0x2c6c6b242bd808a 0x1ca2f8c1451952 0x1cd4035801b05ca)) (q (w 0x26fc4fc8bc11aca 0x2ac2d9878b06ca 0x1a6602287790b6a 0x2a6c36684170839) (w 0x1e146378b9309b6 0xdc1d983a90be2 0x2ac3c58699072a 0x1e2415e85b50b66)))))) (q (q (q (q (q (w 0x126215ec0450ef2 0x21ea20eca5f168e 0x107234cc3ad1726 0x4c34c878518de) (w 0x24741f28c45069a 0x1dfc3ba878912ee 0xe543c783ff0f22 0x31bc2178cc68027)) (q (w 0x32a43ec8d64883b 0x10742098699828a 0x1e0401b80130d9a 0x16d405585b3057a) (w 0x1143bc85af0f1e 0x1dec1238cc4883b 0x302c53e83290036 0x19fc3c88753059a))) (q (q (w 0x1de449c84130db2 0xaf43c0877d008a 0x91c12f84488d57 0xa544fa44498a9e) (w 0x11243ea877b03da 0x1aac3b9864d0036 0x10742d7878f0f12 0x24e420986d90cfe)) (q (w 0x1143bc85b50156 0x7b615e87810efa 0x16a42ad8b4b0f19 0x268c0f687351152) (w 0x1e043c884130da6 0x1e2c2d7878f057a 0x1de449c841d0b66 0x31ba0f6c77d008a)))) (q (q (q (w 0x10740f684af1d06 0x16d42d780ab0f1e 0x1152022c0450ef2 0x1df20f6c24704a6) (w 0x153c39a42959272 0x91c12d801b0ef6 0x1e4419488cf14fa 0xaf602282c70efa)) (q (w 0x1e041fb8b251ca9 0x19f4485841309b6 0x1e3220ec295057a 0x3a0c3c7444993de) (w 0x185c06380ab04e2 0x1c2f1861515f2 0xb8c450800f012e 0x22ac48581330262))) (q (q (w 0xaf433a867d1112 0x24d43b987d50ef6 0x1dd43c381070216 0x1e4425f877d0efe) (w 0x12bc63784ab01c6 0x1c52003c295083a 0xdc00340c78ab6 0x39440258c8484e3)) (q (w 0x24b409982470036 0x19fc4618329119e 0x107602282c70efa 0x31b433a804b0981) (w 0x76c76844c1925a 0xc6c13a82f70f1a 0xb1c3be87910982 0x107437b8007072a))))) (q (q (q (q (w 0x1dcc02282711376 0x1641d9878084eb 0x233c33a88890266 0x297c3c282750036) (w 0x9c44dd841d0d8e 0xb1c3be87910ee6 0x9c60038395008a 0xecc06780130f01)) (q (w 0x1de42da85af0b66 0x42400381430046 0x1942d487348027 0x12c622878111ea) (w 0x4246908013072a 0x24744d18a5f0f0a 0x1e4433a867b12ee 0xaf400383950efa))) (q (q (w 0xdc4dd401384e2 0x4e00380450026 0x50c18d802304c9 0x1c01c803305ee) (w 0x4c07189bb1a42 0x10a011c045052a 0x6c039873502de 0xbdc18d821b18da)) (q (w 0xb6c00380390066 0xa5400980e31376 0x1e2a009c023008a 0x31bc22440238b56) (w 0x10e3c883b3076a 0x291416e85071655 0xedc4a8878d0d02 0x12fc25d836f08c6)))) (q (q (q (w 0x104c4408cd118de 0x242c021878107fe 0x25dc4d789491346 0x19d433b867b0cfa) (w 0x4c3ea8699057a 0x1e443be8007072a 0x281a003c77f0f0e 0x243466840138312)) (q (w 0x39d42a94043919e 0x1965bb879a808b 0x1ce07c805d0275 0x9965f8847517c5) (w 0x8ca138c5bb1cd9 0x9542bc82759b12 0x1d3412d881e852b 0xb761818764857b))) (q (q (w 0x29fa20ec1d90695 0x5746ae4449816e 0x21c436744c1854e 0x2b9a34cc6bf0c2b) (w 0x2a62355c341091a 0xc0c03143818702 0x132434c84d680c7 0xeac4398e83095e)) (q (w 0xffc430847f1726 0x2f8c27685b3107a 0x16bc00882db085e 0x135e15385b50156) (w 0x2a6419f884f09a1 0x2f8c27684d70ad2 0x16d4055842f05b6 0x135e2d78011054e))))))) (q (q (q (q (q (q (w 0x106c34cc3d314c1 0x2ac4276834b116a 0x1d3e217886117c6 0x1afc26086151871) (w 0x21cc7418b850f16 0x11fc2478b93074a 0x218416d84d70e9e 0x4415385b50156)) (q (w 0x22d2260c5b30b5e 0x165c27686d70a6e 0x16943558a73143e 0xb6c2608341091a) (w 0x442da80ab085e 0x18c40e44c18b5e 0x135e1538f1080c7 0x27bc12c82a903fd))) (q (q (w 0x2e9419282911afe 0x12d42d9885f0606 0x207415384c11abe 0x1b3c33f85eb1292) (w 0x135c20985378db2 0x357c43983ff096a 0xa9c26085b3107a 0x19fc0318d5c8c2b)) (q (w 0x1be444940638db2 0x3cc47482dd0cee 0x16bc00887a91d42 0xc0c15384c11abe) (w 0x1afe2d98873103a 0x172a36bc0f91539 0x23bc2f6818905be 0x2f8c2ca84170502)))) (q (q (q (w 0x12d477d84ed0aba 0x13046af82db0c2a 0x207418185af0022 0xb7e2d98873054e) (w 0xa0447781891405 0x38c56188ac8bdb 0x268c24d878b0ae6 0x1c94395891d159a)) (q (w 0x1afc6af84b50baa 0x16bc00884c10c2a 0x21cc153881d0606 0x1ac0ec45738b66) (w 0xd454e472b88ea 0x15cc2ad85550e56 0x149c3d885350696 0xb7c2d988610d7e))) (q (q (w 0x17b42cb842b082e 0x16d405582db0c2a 0x14d62d78011054e 0x2a821adc16306b5) (w 0xd6c3c586d708ea 0x165c29a85cb058e 0x1afc6af84b50bda 0x4416d84c10c2a)) (q (w 0xc0c2da80ab0b5e 0x16cc43982a7103a 0xb7e30a82df076a 0x136229ac0b71125) (w 0xb7c23f84d700c6 0xa9c2608d5f096a 0x3032031c5b310e6 0x22541a542df80d6))))) (q (q (q (q (w 0x16d405586bf05be 0x169430a85b310c2 0x18e2d7801100c6 0x12d41fb853709b5) (w 0xa9c2608d5f00c6 0x18e26b85b310e6 0xb7e0ef8cfb0c95 0xb7c41f80530e99)) (q (w 0x3b43a942df9c42 0xaa444882cd05c6 0x1b6433f85eb064a 0x31bc35884d91322) (w 0x44275847f0983 0x391226bc0630b5e 0x28b229bc4fd00d6 0x3a8a2b9c42f020e))) (q (q (w 0x165a2f6c2811132 0x3e42f684710b76 0x15cc26b80f5008e 0x123429b84fd1726) (w 0x2ac2d7801100c6 0x16ee15382db0b6a 0x180446e82ab1b25 0x19fc49f89af05be)) (q (w 0x39ac26e86d90d9a 0x1ca16fc2db1afa 0x259400d82df02da 0x13ac270847f01f2) (w 0x13f45c9857309ae 0x2ac031848d0a6e 0x16ec2d780110b6a 0xca412d875080e7)))) (q (q (q (w 0x2ddc39942df94fa 0xb7c16687710eda 0x297c38383a089af 0x204c40b855d073a) (w 0x26bc26b8823103e 0x1b64366867f123a 0x15ce0318d7d09ba 0x16ee604806f1c89)) (q (w 0x9c6138846f0ab1 0x9c426085090ae5 0x442d98be70b76 0x11fc03182db0b5e) (w 0xa9c2da80ab091a 0x1424260446f80e6 0x11bc5fe827108fe 0xb6c039806317ce))) (q (q (w 0x16d405585af0022 0x17ec40f44c1854e 0x268c13884d71046 0x137436c86d30cfe) (w 0x6c5fe84c11afa 0x16bc008807308de 0x16d4055847f00c6 0x13ac2714073854e)) (q (w 0xd94604841c84e3 0x1e142848746883b 0xffc1d08b771cb6 0x29f2237c30300c6) (w 0x19fc2f581db129e 0x1cbc12b825903da 0x20e403e8e270fd6 0x18c138855d08de)))))) (q (q (q (q (q (w 0x11be18185af0022 0x12d41ce8bcd0825 0x11be2378813102e 0x165423a85b90a39) (w 0x11c07c85ed0286 0x21741a5828b000e 0x105c237884310da 0x1a420e80f517c6)) (q (w 0x2f9c2d98b4514e6 0x16d405582db00c6 0x11e2d78011054e 0x27fc0b687450f19) (w 0x1b3412382bd123a 0x207c1ff8413174a 0x20fc43b8df510b2 0x16cc034841d008e))) (q (q (w 0x18c5f38b4504e2 0x445f1841714e6 0xa9c2da80ab0b5e 0x10ac20e404785b6) (w 0x14842e5428b9536 0xf7c12f8410857b 0x16942d3834b0326 0xac07a856b057a)) (q (w 0x91469e81e90072 0xd8c28d85171976 0x13f423c84771536 0x146c23a8c7288df) (w 0x3c6c42e44c180d2 0x19d433b8acd1292 0x1c35883010dfa 0x284445e812718de)))) (q (q (q (w 0x8dc01a80390056 0xa8429182c7085e 0x324c26082d90546 0x1a4237858b0b96) (w 0x18c02382db04e2 0x4415385b50156 0x1e5211bc0730b5e 0x2fbc358899106b6)) (q (w 0x31bc12382c70102 0x99c2848007085e 0xb640c682370482 0x11bc2c585cb1926) (w 0x11c13882db00d2 0x16bc008806300e6 0xa8615385b50156 0x1f6c07186e50d61))) (q (q (w 0x142463782a1032e 0x8dc120824704ce 0xb1c64982d9031a 0x162c21784170b96) (w 0x9c4034846f0982 0x1cc031804705b6 0x16d405585af0022 0x38ec09f4197854e)) (q (w 0xe4015856b04ce 0x91407a81e9006a 0x1464145834b1976 0x13040cb86e10a62) (w 0x1a4237842f0856 0x16cc138804709fa 0x44039806305b6 0x11e2da80ab0b5e))))) (q (q (q (q (w 0x144a0cbc6a51855 0x17ca11bc25512c6 0x12bc4bc42418bb6 0x9c625684a9072a) (w 0xe543668dd30949 0x38c09987231112 0x254005427184e2 0x4cc03b8291061e)) (q (w 0x25244d98327026a 0x1b3c33f88c30c16 0x94425a84db0db2 0x24946fe400b809e) (w 0x7d452842a19d0a 0xd6e14c89448547 0x2be2237c03907e9 0x199452f40d781ae))) (q (q (w 0x71429144c19572 0x86c69c44d783a2 0x69c11f8d2f05e6 0x340c10d863a8a43) (w 0x69c11f881b039a 0x15ce0d3822103ea 0x15cc5d0852113b5 0x1af4133452183ea)) (q (w 0x34bc63481a7047e 0x7dc4c5803300be 0x318410f89708ae7 0x9ec13581d11bf6) (w 0x15cc0d3881b18ca 0x16e60d380dc843f 0x15cc2dc818d0509 0x9ac290821f02f2)))) (q (q (q (w 0x8e4135421f8f9a 0xf1c40b45218f9a 0x208c74484ad07fe 0x318c47184750f36) (w 0x2bc0e081a71026 0x15cc5fb896e8ae7 0x1f340d3821f09e2 0x148401a80391736)) (q (w 0x14863e681a70ff6 0x148417482ef170d 0x37ec65d42e98f9a 0x7540d3881b05aa) (w 0x87c27882e91a5e 0x65c65b41d58f9a 0x17c409873f032f 0xd3447e852700da))) (q (q (w 0x12c10f84f10382 0x75411f82471316 0x1f320eac7cd034e 0x9ac3e642e980da) (w 0x20546168d3e85df 0x25dc63d881710f6 0x1c2c37f834d1186 0x149c2e48c2b032e)) (q (w 0x65e39f84030f36 0x25dc37f89f71045 0x65c4c1834d196e 0x1a410f881f048e) (w 0x204c20187cd03aa 0x65e177873f05d2 0x1ab44618c2d0fa1 0x204c201879b04de)))))))) (q (q (q (q (q (w 0x9ac11c8bed015e 0x1cfc1748069032e 0x118c40a42398f9a 0x1b344fa8cb709ea) (w 0x18ac44488170d52 0x30b422287d11c52 0xbc019823918c2 0x34bc5f6827b015e)) (q (w 0x204c034879b032e 0x1cfc0ea87cd05d2 0xf8472385ca832f 0x208c23f8cf68473) (w 0x58639f81610b96 0x34bc2c682391026 0x1b6c0e881cd1306 0x87c40f82671c9e))) (q (q (w 0x91c4c5821303aa 0x1f340d381970486 0x8e60288812832f 0x7544a286db19c9) (w 0x1f340d382431316 0xaf40b08a1885d3 0x1b84697858d0b22 0x99c72781d1039a)) (q (w 0x87c40f81f305d2 0x91c4c5821303aa 0x69c0cb804b0486 0xd9411c41618f9a) (w 0x74406489830f36 0x69c02582430db6 0x90c109816104ce 0x1cfc0cb804b1316)))) (q (q (q (w 0x34ba0b0c7cd034e 0x97c630827b05aa 0x5840ea87cd04ba 0x1df20b0c7cd04d6) (w 0x59c17b40ed81da 0x15141ca81db0956 0x34ba0b3c55d148a 0x294356419784d2)) (q (w 0x32409e8aad028a 0x14447687d083a3 0x12c4259895083ab 0x15bc2848c9a8473) (w 0xd7c2f442e99d5e 0x2fea177c8bf0696 0x131e26484c71726 0x1d7a27acbe50021))) (q (q (w 0x23a4008452185d2 0x1cec02887e88adf 0x52451d8dfc8ae7 0x420a4c04f01ce) (w 0xe54331459b8b36 0x18722a9c5510aa6 0x330471345b9825a 0x1e640b280648b77)) (q (w 0x1d543cd87af0e6e 0x39c4763874680cb 0xb8a0b2c81710ba 0x2a1a2f4c0f30606) (w 0x53472d45f380be 0xecc5c28e38829b 0x396c0ae85208bf7 0x26ac43785fb0f16))))) (q (q (w 0x10a436a880910e6 0xfc444283f7117e 0xecc03088611182 0x1ea4134808e8c03) (w 0x240408384ef0b2e 0x30044378cd71616 0xd1442f882d0f82 0x10a443986d51012)) (q (w 0x230403083b310c2 0x180400d83b300c2 0x180445f83f08c03 0x1841d988610f16) (w 0x615907a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(3,1277980),(4,5829734127279257632800),(5,170157800656313907468360582786161293123601),(6,1188999232510689289),(8,1982578),(9,12148154512),(12,127242025229758921382625287),(13,1425454),(14,71946493676246668789299004826024402958),(15,129205167079583),(17,126454307119132),(33,3246982777081329737760),(34,129207784415402),(35,788217349924118560),(38,129206643695786),(45,1058448728514699406),(49,15435522103),(50,6862900443333096243230),(56,8929264581400738447502),(57,977368534273679392),(60,69521278372114502424944672),(61,129207784399018),(62,119860592615502),(63,396360202615783438),(68,1062978719843836079),(69,7674638255068741222536),(71,309515235402071392051897032733),(72,31736959352764399027019810),(73,12215115830),(77,11806956639297712128032),(78,11806479192864816627741),(80,127242468005662085500534803),(82,1072111387911702669827462397966),(83,1657384043412848679),(84,113261912137782),(85,1753174),(89,264946674421302465400494309390),(93,411078048925822023393198867443441444667426),(94,117659959279639),(97,1058472918307430542),(99,8744117014646671933472),(106,61057653792546199668441134),(107,2028461336664185536118772591681542),(108,1585335794418319377),(109,1058466323519627465),(110,1058442131243597990),(111,62264291878107022088200209),(112,1360112928807968785),(114,8670902060383414247575),(116,8043618172539943247899),(117,123615100291544634567647238),(118,702611573944311835),(122,1094496220117393614),(123,990912328102273183),(136,1558314196654506058),(137,963884131993116827),(138,932341340938920081),(139,19647110748206211541377038),(140,96722736381154319414001696),(142,235851418820640),(143,7464194160022897387598720870481954),(148,544757697290793402821548048524),(150,133603213631566),(155,601709891971067834701324607552),(156,1661872248266997774),(163,37782879907591732116840477),(164,18136064221712409658892305),(165,1094477526070411414),(166,4612167947571941335069),(167,562165579976300144974562315531499812175906),(168,2398324453952106733582),(170,2914878330609317625873),(175,2170378777931900061016850704842769),(176,127005874454574),(178,65893320069440623117811792),(179,940943845724080294949532033122),(188,8929061901823307538601),(189,113811266068650),(194,14905419600110310195234),(203,1040432681274695731),(205,255045873673483133110347685906),(206,10846928735012546469894),(207,10847144912192706764806),(209,8412539555311223431340),(216,747786512751789650465547075598),(219,8523413693231168676015),(221,1035948325248590006),(222,2957581),(223,8377647825138995449960361045000223),(224,1040455772025577647),(229,128104850071694),(231,1657453312712769583),(232,294039691734152220993784279180682342031374),(233,941364485729689761),(234,6775032974612055878588697816588305),(235,97318390079534),(236,113813212414094),(240,6973675500414187045006),(241,1342130966160048171),(242,1342130966965354539),(245,1058458625931337901),(246,93468018352177),(254,4746544408706988136209745254285334),(255,52174349017582079009859655311515041832),(257,13023964324822814253135),(259,1360122824748253222),(260,11806479192865420779552),(261,64475265903537215234865257122017591328),(267,63145347823026137274167280543772074015),(268,1058470170803470504),(270,5571331085408615522330),(271,1058472918306521134),(272,102816686727334),(274,8966135553199758074039),(275,70730646913613845308473515),(278,31738066224965565326655522),(283,3394412599637912461326),(284,14315123812294747291714),(285,14508844018487257410486286),(288,1193490187418746886),(304,12148154542),(305,1094495120135536791),(306,601708682897674255939212263575),(309,127005875372207),(310,307042076882487431396084695084),(311,100953829121806994521063503),(312,66196436616743308373516302),(314,108814466071654692806844430),(315,11289920815357093109778),(316,73450877604221746274427030),(318,37782879876059936313393181),(321,8929070911221921120426),(325,601708682528739386011101020262),(326,14020088504801988935713),(328,114859759342597481028821024),(330,911232683379998947027810656270),(331,63140865383266934065693321275441217602),(335,68916852234211894783967389),(336,37781108803955435071840270),(337,1103511113872875695),(338,19646778751849431402987537),(343,37781330205429361757511722),(346,133055538471123),(350,73753441159066077399302295),(361,1558330689396105298),(366,86745039536134485736423450),(367,11806564761258542170144),(370,711654506991312913),(372,4362346520),(373,32040223802814887383883816),(374,11812429870),(375,68916704772862492212977809),(376,18943669410329915909079727572120764447),(390,986402681496395916),(398,252565762575990229080561827846),(399,109714630297981767958143037),(400,129208053096635),(401,7018003432872599576237763172302874),(412,27506087995559712257204238),(413,1445724207648178236),(414,1035926881885814899),(417,127008962691278),(419,120410483581087),(420,12550627421),(423,2028456387322359838346025126608914),(425,37782289566731082144284704),(426,37782769146048201573662752),(428,86446239720617418101612566),(429,8523229028602338467990),(430,12027736550504451858438),(437,3984708406698016194577),(441,1058459725644046478),(447,747778050270980239340666740778),(448,8486475169637500330190),(449,2398346975798534291481),(450,3837283091039662759968),(452,119311039037584),(454,468430991397347345),(455,1094502817254269082),(456,1657384041869484049),(457,8597119583838905966732),(460,1058442131310518414),(463,896368328807712184897381187660),(464,8522958770837213798460),(465,1486246157188956235),(476,12214255646),(478,1630361895557537869),(481,126457662333006),(482,13024441748162542534688),(483,37782289530698984778358806),(487,129207784546474),(509,1657393389329047629),(510,1010265462141132818458998226976),(519,19647258389713345988214801),(520,14027440272),(521,193520221151264),(524,193528609759264),(525,1058466323049865370),(526,69823399137573463825432678),(528,71032730740451889146880014),(529,120409074057391),(531,127008962429102),(537,1089991520709853338),(540,128657223237738),(541,34458075608697675058839570),(542,130868618297737561342558240),(543,4685689757393953241241532473016346),(544,1059731987518848873124778450970),(546,2914918847612801171470),(547,117269494144196338226946082),(548,26599319758289209143803929),(549,8744783628215493673102),(551,1288112508703596558),(554,96768432914478),(555,8966176092744169758924),(557,8966176086145354850458),(558,856711332602670283501880361034),(563,133604757168309),(564,711647914283884559),(567,113812742430862),(569,8080583733672483201082),(581,247614909629780805311978291224),(587,126458199785502),(590,1558295503815794717),(592,73450729886136926427529384),(606,11806753945428643217456),(608,309512515614152190862112849946),(610,2515266406971510306941989988876316),(611,73450766964293001950191773),(614,792728652911698065),(615,193519952330769),(617,129204428857489),(618,104580127104908851625443387),(619,127006882013353),(623,8486484176285388226592),(625,15772434607),(626,1585335794418704416),(627,194621209362531),(628,69823878784447326914224270),(630,15705358563),(631,16242229475),(632,16242262243),(634,1017933926738837618),(644,10671595665),(647,1657384043413102663),(649,193520220766225),(655,1026941125591105679),(656,270360),(662,8966176069101918019757),(663,1621353597059530792),(666,86441553675610017862246425),(667,69823841881953629843873951),(669,6863017558368784269427),(670,1058472920455184591),(673,26901551294266455890206734),(677,11745468561),(678,1058460275534569670),(679,102816149790865),(681,584378731272890501937238499342),(683,119860592590929),(684,127008761389254),(691,129204428857453),(692,1094503916833038551),(693,15906717868),(694,15906472108),(695,126035128894303908177338399),(696,127008761045161),(697,7600878292668978028559),(705,26297088411495035268497433),(707,932347937874485393),(711,12765556771658043711519),(717,124258908258418),(721,1585386921440968736),(724,1657393389530259473),(731,1751962934055714870),(732,102816618963022),(733,114856586867443558987186241),(734,8966090515554149785759),(735,8412701700842472407194),(736,27808651527870649867649038),(747,1751936541212688390),(748,86441110935733452277014553),(749,1769950939722170374),(750,202866069995552),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(755,3023169),(756,94905288935630121780789279),(757,3547451),(758,66497783087353573571510412),(759,1026924631440031901),(760,113809923719201),(761,7453272829182474403985),(762,2203913),(763,1753203),(764,1094503916765306944),(765,8412701701392563765405),(766,423402998674928286149736914961),(767,4685754138131874153745763090563086),(768,569518614619144127645485342746),(769,3350797),(770,1753143),(771,3481873),(772,3514641),(773,3547409),(774,73446855637470453929598990),(775,129207784661167),(776,932341340804661275),(777,118477903405421912725274630),(778,69521315004386725637767194),(779,15052993573043837698114),(780,1585314902959194137),(781,129207784538284),(783,981884780364947479),(784,2028448958775171461897076169121826),(785,64987511112381206024683534),(786,1040455770481967273),(790,3514655),(791,1950141653927059470),(792,842268247806033966),(793,14499591248083033849922),(794,1558361475654434842),(795,1765473732937826358),(796,3984852540029980237856),(798,3186983),(799,129207784562863),(801,3186987),(802,3219755),(803,3394610782213926813722),(806,2914878327861612380191),(808,65894058065304357106352144),(809,13960339654),(811,3837283081693209870350),(812,282280554095039643588122443794),(813,1058471271926030543),(815,3383607),(816,1855518784631463968),(819,117570471193471488694116358),(822,579410950266148948882554740762),(823,65893320069440621305397278),(824,3350845),(825,1072082975572320985181528924174),(828,129205234262175),(831,3547457),(832,3187015),(833,104576031409769848825667615),(834,1837531326975754294),(835,14647165200672710262850),(836,3219811),(837,14942313105852063088706),(838,15052993570294320398402),(839,3219787),(840,14508844000472858901004305),(841,10551830369978246414353),(842,12323479003411378044942),(843,1094498968896454834),(844,121509928083611),(845,3187019),(846,8782530966338704681682979587874833),(848,264946977058590268120166260767),(852,3481935),(853,1094501167718375630),(855,539789007449265794708884676622),(857,113261912186958),(858,3383639),(859,3449175),(860,1035913683047817277),(862,129206173704365),(864,27808651527885493341773846),(866,3514715),(868,120960977551517),(869,11585118278274758623261),(872,113260301525022),(874,120410617757883),(878,37783211994004011390222362),(880,127006881996969),(881,3383655),(885,1094503916765667511),(886,1292601818639695904),(887,1053962167894270027),(889,37782879880555839426519072),(892,96718677547955176427749399),(893,37783211917445566571085856),(898,7708172341677700124820318760296474),(902,1040432131048849454),(903,35365286459720864111280180),(904,1032515441575152628765896966170),(905,106397794942985758702829582),(906,3984857043629607616544),(907,129204361732241),(908,3394610784961363705887),(909,13577366647032892629039),(910,86871082672158),(911,133605831188693),(912,157786093248544),(913,24181431311140196295327758),(915,202317119479856),(916,127008761110697),(920,15839617250),(924,1589806406348177440),(929,15771983918),(930,1558295504352665629),(932,810742502202146832),(940,486437141489123345),(951,14362239040),(955,127008761307337),(982,1026940025743589527),(984,1049465170907709608),(994,8412557571358597644445),(997,1026942225639629000),(1001,995409330659524750),(1002,102265050898493),(1003,1058459723429658766),(1005,113812742340767),(1006,129206576603281),(1007,1657453319558070320),(1008,100067437764751),(1013,37782916774043986778521632),(1019,93469629595694),(1024,117660227149882),(1030,134706416533715),(1040,193520221225039),(1048,1026941125456887965),(1050,122406174417886809864421391),(1056,13825089600),(1058,126458468679770),(1059,1657522581810946093),(1061,16242229462),(1063,1094503916765896861),(1069,129758144364751),(1075,8321900591),(1076,126035128898816856807784508),(1084,37782916774041237999403034),(1085,1094495120471548102),(1086,579410950266383153657041829919),(1087,11678122033),(1088,183623744045126),(1089,125359158403281),(1090,113813011112078),(1091,23879015370789649801011222),(1092,3383583),(1093,309512515282083774287235506198),(1094,1753191),(1095,309517352276665848110608932896),(1097,10551947470165694996502),(1099,932357836364963985),(1101,1292568830941724704),(1102,1094503917638443206),(1103,3383599),(1104,1585315452715278367),(1105,8486484160886587252763),(1106,2892063),(1107,3246982767184114343958),(1108,1657384041802375185),(1109,3383611),(1110,126453501706321),(1111,86871082934302),(1112,1035928531555958934),(1113,19647258394225192691089440),(1114,1058466873409683663),(1115,1059731987518848873676346228762),(1116,1657384041869484079),(1117,8412692695292820635790),(1118,8966113033551817031834),(1119,1026937277300465809),(1120,1035945575932575886),(1121,3547423),(1122,117661637238967),(1123,1058448728514674830),(1124,1094477526137757846),(1125,128105655492774),(1126,37782879826509344557883406),(1127,1441187618644942880),(1128,2482463),(1129,3732416480631746550397719739105311),(1130,102816619479097),(1131,69520097298577837082927136),(1132,10551947470165694996494),(1133,10551947473466041819150),(1134,11142315338119512449038),(1135,70730646913602292315185184),(1136,120410953375847),(1137,968374535870169230),(1138,1585346239577718816),(1139,8412710711340798976150),(1141,14508844018487257410519054),(1144,8523382168583667310797),(1147,2398328957002448109582),(1148,14508844000472858901004302),(1149,8523422700980246069390),(1150,1044962122311065775),(1151,19647258394216945615552526),(1153,3121505),(1154,932341340871843994),(1155,96720780746995556891885600),(1156,1179681),(1157,3514721),(1158,2892097),(1159,176477790928928),(1160,3394561233270834855965),(1161,3514703),(1162,3837319128083622912032),(1163,31738103154494604124217358),(1164,157786093256736),(1165,1035941726299537583),(1166,3383643),(1167,2892123),(1168,2842939),(1169,3416379),(1171,114363102503057),(1172,37782879880570134352855066),(1173,228704593248288),(1175,1040449725382910154),(1176,1589806406616612896),(1177,3481903),(1179,3023135),(1181,14362787904),(1182,117659959279646),(1183,3547439),(1185,14362787964),(1186,1040432131183337622),(1187,2892119),(1188,3416445),(1189,113810192195741),(1190,932341891634380959),(1192,14315123807345938333762),(1193,98967590600828),(1195,96218006151322),(1197,16309330098),(1199,1094492919501873311),(1202,96217939001494),(1205,1062978718233223343),(1206,932341340804694166),(1208,1094504467595583658),(1209,19647258394225192422604814),(1211,3383631),(1213,1589814654229069838),(1214,3416411),(1216,968388282987126926),(1217,1044962120432017583),(1220,3210093800228508655630),(1221,1040432130981970062),(1222,1040443126635159694),(1223,7896143326083057901743),(1225,8486340029205837258813),(1227,1094503917571203273),(1228,19647110820264355939139598),(1229,1094495120403980438),(1231,113812004274351),(1233,3481969),(1235,23879015370781403396653070),(1237,15772278959),(1238,14295900304),(1239,3383659),(1240,1360178899908419598),(1242,19647110820272602746191886),(1244,3984978662262573498410),(1247,1040449725315760273),(1248,52174511276858908223245567086349860904),(1251,2170465435547780508135207559380998),(1252,11142315338119445266446),(1253,1288112508703596570),(1254,19647258394225192691040270),(1256,15053106169082238533698),(1259,6863008486290155315225),(1260,1715904447336824858),(1261,15772434587),(1263,67797402372312751034125638329254379586),(1264,15772434575),(1265,1058448728581857422),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1269,96218408771726),(1270,3416427),(1271,1711436585058926652),(1273,1035946125889749142),(1274,1094495120404332698),(1275,1657393389530382384),(1276,1040449725315760270),(1277,486445940266885152),(1278,702630265642000443),(1280,8966144560948835467414),(1284,837728358858350635),(1286,129204361674894),(1290,1094477526070509718),(1291,1094477526070542490),(1292,119311374598343),(1293,3394597262067920928800),(1294,3023201),(1295,1094495120471548054),(1296,1292583126337929242),(1297,1094498968963555482),(1299,6715263390866586460175),(1301,94904624852840169098043423),(1302,120410617782426),(1304,1094498968359362743),(1305,124807925784691),(1306,27808651491856696322809878),(1307,57491443542417847953778846112267059206),(1308,127007620407462),(1310,14765744338),(1312,986391685037965471),(1314,1630371791766306890),(1315,7674741838959682371724),(1317,15938378736838400802830),(1321,157785824821280),(1322,3246987262537337356302),(1323,66498742345067553988231308),(1324,10551803340134145040406),(1326,1040449725517127830),(1327,1558314196654440474),(1328,13960339611),(1329,27808651554915339658027039),(1330,3394610785512663023642),(1331,986402131606118542),(1332,1099011914909311159),(1333,133605830877365),(1334,1945599024791339022),(1335,202317388111945),(1337,133605831139541),(1338,113808983597131),(1339,1589814654229102662),(1340,3246987288378746650656),(1342,11806479192865622130720),(1343,3246987262537337356310),(1344,202317388120143),(1345,128108541313191),(1346,468424944083402784),(1350,2974049),(1351,11677474865),(1352,8412701696994047139994),(1353,468422742912532497),(1354,133605831123154),(1357,1040450275608510671),(1358,113810125045910),(1360,113813011087519),(1361,4612203982417885093917),(1362,8560329705974331457736),(1364,114363102445713),(1366,827009236169709322316370542671),(1367,562998336295469085),(1368,8966104026902922125513),(1369,123617277192009961460531234),(1370,468422745127256096),(1372,11806479192865622065184),(1373,1585335794150318160),(1374,133604757135541),(1375,134155989614649),(1376,1657384041802375215),(1377,932332544577454225),(1378,190771442090016),(1381,1044962120432017454),(1384,3246987288378477903886),(1385,6775032974612055878588697816588302),(1386,13423141001),(1387,95662813470735),(1389,1914098568290648138),(1391,3394556734618204373009),(1392,14564376781),(1393,968387731620356250),(1394,1040455771018879081),(1396,1950076232918024206),(1398,24181431311140196295327761),(1400,127008023118031),(1402,202325776531504),(1403,4612208486017445355549),(1404,15052993573043099418649),(1405,1089990971021189321),(1406,113811198918825),(1407,13960339627),(1408,19647258430245742634549270),(1409,3984965138268276998214),(1410,1044962122311327951),(1412,1094503917571113162),(1418,37781330205425513064038426),(1419,1878069771875745852),(1420,1657393389530579024),(1422,118207567044691),(1425,66498742345067554189582476),(1427,3357703773920434716701),(1430,91282459710525253729247246),(1431,86441553765684210439553055),(1432,2744641),(1433,13356005718149586182223),(1435,1711436585663029340),(1436,32040223946947669793529928),(1437,118761684885575),(1439,8929206035155875692742),(1440,1558361475721682970),(1442,127008761372873),(1444,15089887047994768236578),(1447,827043686533867342118183862342),(1449,133605428519127),(1450,31738066224962816010682402),(1452,4612208486017848016928),(1453,4612208486567603830816),(1454,27808540770857659402551321),(1455,1094503917571096746),(1457,129207382007967),(1458,129207382007995),(1459,562998336295403549),(1460,1032515441575152628214060523546),(1461,100061799997494),(1462,1089973926376104090),(1463,3394561215127013769238),(1464,226504563097632),(1465,129205234262173),(1466,777500098112323837167787278395),(1467,37782879826512643830841361),(1468,202318528970829),(1469,133603280773303),(1471,1094477526137757862),(1472,6715317473095985897526),(1473,122407096840658888262115334),(1474,1026942225773822109),(1477,37782326473739374294351901),(1479,454634856505781752285016908601761049657410),(1480,128108541386920),(1481,125358889951436),(1482,12323397936969086001226),(1483,4612172451171568713757),(1484,8560329705972183711912),(1485,1089973376687325334),(1486,193528609767456),(1487,27808651518886542639063071),(1488,1058448728716075162),(1489,127008023060630),(1490,37782289530702285125320736),(1492,450637680314046471085530415136),(1494,14020088505352482938909),(1496,11806208973589042167833),(1498,102816485294234),(1502,1058449279075868826),(1503,37782289530702285125312529),(1504,113813011087535),(1505,119861331804371),(1506,1035927981598785678),(1510,1589821252104241226),(1511,3394610785512663367712),(1512,133605830910133),(1516,1441255788969852960),(1518,19647258443765338347929626),(1520,103915862761628),(1521,1094498968359354550),(1523,8966135553749580988598),(1526,1040432681274695830),(1529,12322785372643577421855),(1530,15906611372),(1531,1040455773166624934),(1532,8412701699742960402574),(1533,601708682971479263127449272524),(1534,8523413693780991590574),(1535,8929260061856581927062),(1536,4612167936026263920666),(1538,129206173646957),(1539,11142306355109513519118),(1541,11806208971389616259097),(1543,1044962121573064870),(1544,1058470169796755610),(1545,1040450275608436886),(1546,463043377573595008880301309966),(1551,15435751488),(1552,15436791872),(1554,927828394320977935),(1555,15436529728),(1556,126457663111246),(1558,10604380193),(1559,14942425704639981224002),(1560,15436791990),(1562,1585317101915709472),(1563,7600896314770914394139),(1564,1585335794216992797),(1566,119861130215514),(1567,1035946125620305943),(1568,15436529788),(1569,126456052301854),(1570,183623744045070),(1571,113254932553775),(1572,134154445988024),(1573,927828388952268815),(1574,19949416053143706691321862),(1576,837768498281513018),(1577,986391134678106271),(1578,96768768688283),(1583,37782879876060487411433486),(1584,98967590600768),(1585,1040455773099507878),(1586,1094503917638443174),(1587,102816753819818),(1588,101716571013289),(1589,121510666354899),(1590,842269349196808334),(1591,14631010397),(1592,468424944150511648),(1594,73148572348830995663216790),(1595,11142189231282564972561),(1596,12322906976431257542726),(1597,12322906976431257542670),(1598,986391685037899935),(1599,103366643679391),(1601,127008760971369),(1604,1053929182612791326),(1605,972895731106365598),(1606,129207382007965),(1607,8670960626968637456412),(1610,819741997962567710),(1611,100066162270238),(1615,126454441336862),(1616,12765628834750780792858),(1617,990912328639144093),(1619,119857371389982),(1620,10604478497),(1622,6973711533059362496566),(1623,103366643802269),(1625,128649974718551),(1628,968374536943952026),(1629,11812593830),(1631,1058472916629209118),(1632,927827290380312637),(1633,968376736504078478),(1634,102816149790879),(1636,31738066279019207557824551),(1637,874040981626041832441477595162),(1639,7600878300365559554063),(1640,193519952715808),(1643,8670996655768945770638),(1648,1445724207044067388),(1649,4612167954170353516576),(1653,85766202204185),(1654,11812593819),(1657,1058472370632253582),(1658,8634098664021563957402),(1662,1058442681200779430),(1664,124806650757288),(1668,2398346971400487747601),(1669,56826413423923039533088822),(1670,1099011914909573335),(1672,4612167947022252638237),(1673,123615100178952994213257234),(1674,990912328102273181),(1675,129207314825403),(1676,68915671624569631903293594),(1677,842273747780321437),(1678,1094478076094898346),(1680,842272098311438490),(1683,202326045163568),(1687,1040432681274720431),(1689,117658348314654),(1690,1040418382992457758),(1691,8523364137141049614495),(1693,124806986391724),(1694,133605361377451),(1698,126458467868762),(1701,126456320385082),(1702,111527207249060129654824974),(1703,128658296430698),(1705,819754099772031091),(1706,96218407903275),(1709,96768164479022),(1710,15436529688),(1711,126458468417626),(1712,15436529779),(1713,119858982183002),(1718,225322920576877649162462814222),(1719,1035926881885814886),(1721,183623744012302),(1722,3394556719773790756886),(1723,12322780866295170981919),(1726,13825605713),(1727,1441187618913378336),(1728,11806208974138932191257),(1730,1002758937318736161087940681743),(1732,197919140020263),(1733,23878056036510077672480790),(1735,2398328957001978265617),(1742,10551749296938616569873),(1743,86441553675605619815735313),(1744,12214525976),(1747,129207784399023),(1748,15772434541),(1751,1657518184167186464),(1754,10551893420373096783894),(1755,86441406191725022686732313),(1756,824254950418817166),(1757,176478864867376),(1759,129758144454826),(1760,927820692370874383),(1761,3984911094522052993056),(1762,486445940535320608),(1764,12765709907790410670106),(1765,119856431865872),(1767,3394556729671006150688),(1769,193528878202912),(1770,309517351944682983435171766286),(1773,1059696320886729280101571313679),(1777,4612095893826194112543),(1778,23878388113937700028153887),(1780,1445706064028385354),(1782,1053955570891857998),(1786,128657491050589),(1787,119857237172288),(1788,37783211989518006096617498),(1789,1026919682966642856),(1790,10551803340134145040398),(1791,409871548636438542),(1792,7600896314764337471503),(1793,579412158749192656499387793422),(1794,1288061931101593622),(1795,129204831371294),(1796,1925349),(1798,270367),(1799,133056343687246),(1801,15435980864),(1803,113260167405646),(1805,14362312793),(1807,15436791932),(1810,128656685768782),(1811,14020579451587936239676),(1814,1094495120404119727),(1816,981886981669904411),(1818,708167595791243854139286085654),(1819,5718887023599782453270),(1822,1053944575707963435),(1823,1040450275608486038),(1824,15436054643),(1826,69823878775441777262977166),(1827,119310837670039),(1833,128658297241706),(1835,128657222615129),(1836,126458199769116),(1837,4612167947571941343261),(1838,129206576603295),(1840,968374535937319057),(1841,8523422700980246143126),(1844,118209782218911),(1845,9664077871),(1849,4612167947022185652241),(1851,127005875372078),(1853,1585335794418778144),(1854,1035907085977919535),(1855,119856431865937),(1856,1414224295265525786),(1857,1094495670428688586),(1860,1294369),(1863,235851150385184),(1867,1661864000386097184),(1876,8929260079450915717270),(1877,10469744704),(1878,126458200187035),(1882,15369224225),(1884,71032804604059206840533146),(1885,120410416078998),(1887,8117553800062038524103),(1888,120960977576123),(1890,1657384043480096815),(1892,777488611213829415970521333810),(1893,990912328639266987),(1894,1089991520709894331),(1899,837748699890663473),(1901,1414215499172503602),(1902,1040432130646196270),(1904,126456320933946),(1906,264946674421302480245042307086),(1907,1032512722968162813316231036954),(1910,68173412163607),(1911,12765561280206010277919),(1913,15435563063),(1914,37782879758955350617096239),(1916,11806749441829015871520),(1917,128658296979562),(1920,282280554095039643588122443799),(1922,15237960914989107077151),(1925,14056981969858187427872),(1933,114856586921469712085499963),(1936,126456052187152),(1940,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4230ec9710021 0x15ec142442f885e 0x9ee13d8010850b 0x422d3c5a70021) (w 0x164c00845958b2a 0x165e2cb80108b27 0x422ccc5990021 0x15ec27844eb89d6)) (q (w 0x16362c6801089e3 0x422c8c5910021 0x15ec21a458b8b16 0x10ae2158010886b) (w 0x10da216c42d0021 0x9fc00844378af6 0x16962d2801084ff 0x13ba31dc9f50021))) (q (q (w 0x28c400844ef8af6 0x198e51180108c97 0x42332ca150021 0x15ec59f46a5957a) (w 0x1afe44e80108d63 0x4236bc71f0021 0x265c00846db94e6 0x1bf643d80108dcb)) (q (w 0x42383cb750021 0x2ac400844a18942 0x1cae2bd8afa8e3f 0x2ffa399cbe70021) (w 0x15ec5cd474f8af6 0x1d9658480108ea7 0x2db23bacbd10021 0x343400847818af6)))) (q (q (q (w 0x1e1e53480108f07 0x423c6cd1d0021 0x119c008478f96fe 0x1e565f1801088cf) (w 0x423e6cd3d0021 0x14b400847d19192 0x1f6650f80108a5b 0x421c7c38f0021)) (q (w 0x29ac008481b9402 0x1a5e34b801090e3 0x42388c7110021 0x15ec425487596be) (w 0x21ee2bd8e0e9097 0x3aa222dc45b0021 0x38b400848918af6 0x22664af8010912b))) (q (q (w 0x4244ec57b1d99 0x3a0c00840f581ea 0x23a65bd80109193 0x42476cbfb0021) (w 0x15ec0bc48ef942e 0x23ce2bd8c7482f3 0x42141c57b0505 0x4b400848f598ca)) (q (w 0x24065b48010825b 0xad20a5c14b0021 0x9e400842b58af6 0x16f62de801084f3) (w 0x1c2131c2630021 0x256c00840718af6 0x20362bd880c924b 0x10ca496ca950021))))) (q (q (q (q (w 0x15a400844338af6 0x15ee45e80108ad3 0x42427c84f0021 0x2d4c008460d8c1a) (w 0x24d64cd8010917b 0x4222bc4570021 0x99400845f98bf2 0xaf615e801084cb)) (q (w 0x42145c28b0021 0x1aac00846eb8dd6 0x89611280108d57 0x4209bc1370021) (w 0x77c1034011898e 0x207a263c80310b2 0x205c3cd87fb1456 0x53c1b88c789273))) (q (q (w 0x15743668dc512ee 0x1fb43fa87f909b6 0x16bc3f387b30fd2 0x11fc2e5414f8b56) (w 0x33144f482669283 0x41417b83170a12 0x1a40f081f300d2 0x4140f982f705f2)) (q (w 0x97c12e819283c3 0x253e07c896484bf 0x3a020adc15b000d 0xe44a649558bd6) (w 0x1df24acc06f13f2 0x9f640f881304fa 0x6a4adc9f90bed 0x6540d38817098e)))) (q (q (q (w 0x47e08f8576898f 0xba2310c4070c41 0x257663082e982d2 0x1f924afc5af0fc5) (w 0x17424b0c01b013a 0x153c39d49638ab6 0x1fe45b3824704b6 0x259e3f2877908fe)) (q (w 0x30e436c867f12c1 0x11fc3ad815d0ff2 0xbaa0aec9670ef2 0xb84129825713de) (w 0x16842c085eb1292 0x2d6c0dc86d90d9e 0x130c5578b671872 0xc0423f87ef02c6))) (q (q (w 0x1fe40ae87e30ef2 0xa7417a415d8fca 0x5740818123015a 0xf445c94123889a) (w 0x48c18a80ad0242 0x1fc468a8ca3089a 0x2e12081c15d0206 0x1fc42fb8103091e)) (q (w 0x16a4685410382ba 0x1cec34e801b0026 0x1fe43f387b30fde 0x3fc09241218fca) (w 0x1b640ae81210092 0x2e4c73d86d31346 0x11fc08187ed0ff2 0x25ac43f41218fe2)))))) (q (q (q (q (q (w 0x35f40a7857300ea 0xf5c024892f0e76 0x2c8c01e83d107ba 0x358425a815d0242) (w 0x2e4c73d86d90c16 0x11fc3fc848d0fe2 0x1d6c2d680ab02a6 0x35201ec1030fda)) (q (w 0x15fc5e783951afe 0xbec5ac85d50fca 0x252436c867f096a 0x148a06ace7b0d9e) (w 0x91c39d81950726 0x8c40708235069a 0x6c0ed805917e6 0xffc0a7896b0aaa))) (q (q (w 0xf341ed892f0fd2 0x35401e888307b2 0x358449f89771726 0x12d473d86d90d9a) (w 0x54c2d680ab0ff2 0x1fc408187ed0eb6 0xee201ec79708fe 0x121452940d582a6)) (q (w 0x86c18c41039b6e 0x48e13485968243 0x2ef206ac0d50eb5 0x3e409d414f995a) (w 0x22244bb81d48277 0xa762758da683ab 0x205a0bdc1e902f5 0x56c67540ed81da)))) (q (q (q (w 0x94c6dd415b8a42 0x1fc45c942e19afe 0x136a175c42f145a 0x1fa406a83ff14ee) (w 0xbac37e871f069a 0x28b41a584af072a 0x10bc33184a90c76 0x23b468b87f109da)) (q (w 0x1ccc2178a2d1726 0x1b5c399810b0fe2 0xbac08584a885d7 0x48a175c42f0e66) (w 0xc245ad82e30b3a 0x42c3fc80d50fc6 0x1f2c3bc857b01c6 0x17ac257842f170a))) (q (q (w 0x1fc445e8cd10db2 0x123c06a847f0fd2 0x18ea17ac3b30247 0x1fc444182f514c2) (w 0x1e5a091c123117a 0x298408383f716de 0x2a6c276841b01c6 0x12bc175842f01aa)) (q (w 0x48c3ec80af117a 0x25245d687f885eb 0x155452c855b0c4e 0x1f343f187970ef2) (w 0x128c68b8107109e 0x2bc45e84af01aa 0xc5621781230fb2 0xc5618a83b70c75))))) (q (q (q (q (w 0x3542e9811d0e59 0xc2417a87e9095e 0xd8c3fc8b850ef2 0x48c37e82eb09da) (w 0xee2184c8bd0fe2 0x16742cb8269011e 0x1ecc3f787e30612 0x2e143bc842f0fce)) (q (w 0xbac27683630ff2 0x22f43f881230dfa 0x9143e44309862a 0x1f341ca8033110e) (w 0xc2404987970daa 0x35418a84ed0a36 0x1bf41a682eb085e 0x1fa409187d9015e))) (q (q (w 0x2e4c055412385ea 0x2b84175c7f10b5a 0xc265fe8d6085eb 0xc241b2854d09e1) (w 0xc266b08345117e 0xc564bb8b2d07d1 0x2ad429381a90a45 0x3541ff824709ae)) (q (w 0x245429385228633 0x5b404187e515aa 0xf8406a804b199e 0x94c3f2408387fe) (w 0x20c29181950466 0x24fc3e4833f0632 0xf5c06a8cd10db2 0x333c0b6813a8107)))) (q (q (q (w 0xd3472383e90096 0x57420885c30106 0xf846b087c905d6 0x3344366897707fe) (w 0x148a041c47f01aa 0x216523808515aa 0x148c3f08ad50119 0x214025807f069a)) (q (w 0x333c129801c810b 0x2140b687e50f2e 0x1ecc3f780490b86 0x1b641f0833f0fce) (w 0x21623f80d519a2 0x159401f81bd0529 0x14c03a807706fa 0x1cec54982550eb2))) (q (q (w 0x182c4d18083010a 0x334436c86d3127e 0x43406a847f07fe 0x1f2417583bb02ba) (w 0x303a041cd610ff2 0x1b64293893f1362 0x1cec2678a9304aa 0x11fc72283090096)) (q (w 0xbac1a287f101aa 0x16b40558d610f92 0x21404187e8810b 0x27dc123854e8107) (w 0x1b4c4d183ff0fea 0x21606a87e919a2 0x7d413780ff029d 0x33443668977010a))))))) (q (q (q (q (q (q (w 0x3543f48d6107fe 0x39146b040858ff2 0x12440b8808500ce 0xcfc0ae87f108fe) (w 0xf404182eb068a 0xb9c10081e2807b 0x3bbc650858905c6 0x24742f0864916d6)) (q (w 0x1b6436680b10bd6 0x15c1ff8cd114fe 0x1ecc0258e450fd2 0xd143f880d50fce) (w 0xbd43ad8d6101e6 0x8a43cb803d0fc6 0x216041847f05d6 0x1fa439d80671c89))) (q (q (w 0x21452a83ff0812 0x35423f80f31ac2 0x20c17583450fe2 0xbd401e87e30f2e) (w 0xfdc47880a8810b 0x4ee06a8906811b 0xeac2c0896307bd 0x53e3f787f503fe)) (q (w 0x21a42ac83951d7d 0x53c29c855d09e2 0x96412d873b0092 0x4ec3f28bb10606) (w 0x13243ad82290ff2 0x1b3c4a485eb02ba 0x23426e86d90cfe 0x354175808305ea)))) (q (q (q (w 0x2143f68d6108fe 0x16fa01ec03d0fc6 0x1fc401e83cb0202 0x1fb4175815d067e) (w 0x126049803d810a 0x64a041c1cb0325 0x2161a182d705aa 0x2363ea89fd1045)) (q (w 0x1e9a09dc20503c9 0x154c02580591986 0x140427e80890036 0x1fc447e833c829f) (w 0x62c27f84fd0b5e 0x24920aec191031e 0x25720dec1910502 0x72e0c781910316))) (q (q (w 0x29f426c82c71281 0x1cbc396867f1216 0x215425a81cb13de 0x35bc2d888490f06) (w 0xc0c27f850309fa 0x6440c58c6112a6 0x38244328807031e 0x23f40de41e382ba)) (q (w 0x13fc27e815d03c6 0x1e242848748837b 0x223c0b1816b1d6a 0x382443281bd0036) (w 0x20ac279880712a6 0x63c0c8818b18c2 0x233c2f3871a837b 0x140c2e582c712a6))))) (q (q (q (q (w 0x6440c58c6109fe 0x1c6c43641e3831e 0x11fc66886d31346 0x53c43281cb03c6) (w 0x2184582883b07fe 0x1e1c2d685ab1092 0x6f427f850309fa 0x6440c58c6104a6)) (q (w 0x15746e1414f831e 0x109c43041cb896a 0x6c0a787f10b66 0xc446578788829f) (w 0x20ec4a983a105f6 0x21843c18b0510aa 0x1fc42da85b31092 0x2240ae88650f0e))) (q (q (w 0x13fc28184fd029e 0x6440c58c610a02 0xe42044c1bd031e 0x184616414f8812) (w 0x62e457866e82bb 0xf8447085ab025a 0x1ea43cd873702d6 0x65411b418f819a)) (q (w 0x3ae42558a39095e 0xbc02589ad0d62 0x24bc39b836502d6 0x11c400d879b0066) (w 0x224036818f019a 0x65429386568323 0x13c20decbf7160a 0x24bc1fb81bd0322)))) (q (q (q (w 0x9440c780cd0066 0x1b400d87370f36 0x4b433741918096 0x24bc1fb8191085e) (w 0x1e6c0b5818f019a 0x63e1f080330e6e 0xf84096889d086d 0x149c6538c708323)) (q (w 0xe415c85cb03da 0x105403089bf00e2 0x16ac3d48af107ee 0x10ac2288e890f36) (w 0x11c41a083450852 0x2f3426d41bd819a 0x22445f8aa883c7 0x7fc457806483ff))) (q (q (w 0xdc21a87ab11de 0x6f41d983b50072 0xfd2032c0cd08ea 0x33423a8065031e) (w 0x18445f83ee831f 0x6f4032818f03ff 0x19604480cd08ea 0x7920c7c06107e9)) (q (w 0x143432185750aba 0x2ae440288090bbe 0x143469341bd82ea 0x6f40fe88730aaa) (w 0x8ec14781b30402 0x233c6bf803111f2 0x19d431589a304a6 0x6ce02581351112)))))) (q (q (q (q (q (w 0x1fec09b83c71c79 0x3a240d9823b102e 0x4b402580af07ee 0x6c43f83ed07c2) (w 0x268c57a8c0e8367 0x4d447c862b032a 0x6cc5788e8907ee 0x39ac02580af04c6)) (q (w 0x1940c7806d0036 0x2bc451c85be8367 0x77c6a741bd8112 0x13bc2d588090cb6) (w 0x266446a82058112 0x6542d581bd103a 0x1ac461688f90476 0x6c73581b3005e))) (q (q (w 0x63c23880af00da 0x63c4d6804b00ca 0x16e43fd418f87da 0x63e0c783f48367) (w 0x38d40dec0f31441 0x16e4137c7470e7a 0xe541f0874b0766 0x16ac46e8808852b)) (q (w 0x2442bc42eb9a9e 0xbac215834b06da 0xed4044817707ee 0xa9434881950442) (w 0x268c6c7828f058e 0x181c03a820d1266 0xfdc02786930c56 0x105c14a8d0904a2)))) (q (q (q (w 0x205c19c81b28123 0x1cfc40e83b3009e 0xe5420b83e10122 0x4b44d686b08123) (w 0x205c02783390ff6 0xe5420b83e10e7e 0x1941f98c2d0766 0xa2a0d9c18f08e2)) (q (w 0x83628280711472 0x9ba14ac2510d21 0x65415d829505f2 0xe401b81b3041a) (w 0xe5420b80910766 0x63c0ec83f3185a 0x246057806508e2 0x4a20d9c1bd1125))) (q (q (w 0x16ac21588710996 0x30b436388c306b2 0x3a40b8845c837b 0x2022137c417093e) (w 0x105c0d9826f037a 0x4b40b241bd985a 0xf8442c88570b56 0x21c40c9416587ee)) (q (w 0x6f440485ab13ce 0x22420b8c2d0366 0x4b440685ca837b 0xb40ec8165037a) (w 0x13b41f98afd1722 0xe44c582450572 0x6c23883b3076a 0x1940c783950122))))) (q (q (q (q (w 0x63c01983e1015e 0x352c0d98d448123 0x3a2415b80af05f2 0xfcc45f820d0856) (w 0xe542388065082e 0xecc04880610572 0xe4044818f006e 0x6cc4044165831e)) (q (w 0x8342d5822110ae 0x10ac2388417015e 0x9be54185ca837b 0x4c424c84b51c61) (w 0x24fc461891d098e 0xbe40e7870b0dfe 0x262c582801b0a4e 0x2bc0de82bb04de))) (q (q (w 0x11441fb8471082e 0x1034744842b09e2 0xe5403283f3117e 0xecc048806102ca) (w 0x63c01b8039076a 0x7fa032c0cd0112 0xb943fd40918112 0x21fc19341658e7e)) (q (w 0x19423a80cc831f 0x2343ea87fa80cb 0x6f66e584da811b 0x1fe20e7c0650195) (w 0x6cc40741ff8b5e 0x18c770426f90ba 0xa562d7809280c7 0x2aa152c4750fb5)))) (q (q (q (w 0x89a175c1cf0192 0x2534121817b034e 0xecc5fc422780de 0x263a17ac0890862) (w 0xbd41a0834503a6 0x644089813f044e 0x73c064806f01ca 0x19f448585a281cb)) (q (w 0x1fec72d8822844f 0x89c6bf4309903e 0x6c175808d0612 0x56c064819107ee) (w 0x1c45f842d01ca 0x89e04481cf0a12 0x89a18cc3090ef9 0x1d92113c2eb0b5a))) (q (q (w 0x335c1da8cf3086e 0x73c20580c9044e 0x126c40b42278112 0x1b3433f891d1afe) (w 0x31bc2d1815b0db2 0x89c0718107011a 0xbac20b850902b6 0x6441fb80e50036)) (q (w 0xbd2113c1cf0192 0x89c4d68431020e 0x73c03581cf0192 0x13744a3846c844f) (w 0x1dc4447875e85eb 0x395c40087610ed2 0x2f64472433d890a 0x31bc56181271cd6)))))))) (q (q (q (q (q (q (q (w 0x1ad433f86cd09b2 0x51419e846d0d76 0x31ac09f802d08a6 0x29841f8834d0862) (w 0x105c05783f3068e 0x644035801b05d6 0x73c1138e5d0192 0xd3417a40e581ca)) (q (w 0x25640e989568323 0x74e5828bfd0716 0x6a60d481c71891 0x27a400982d91891) (w 0xa2c17781a912b2 0x74c278858b0856 0x1ac2828af1041a 0x287406c41a98112))) (q (q (w 0x21fc62081c793ee 0x2241fb88bf1e42 0x35842158bc507e6 0xe40d48efb1abe) (w 0xecc1da80370752 0x73c238847500d6 0x6a607280cf01ca 0x33a0ddc1bb1861)) (q (w 0x6a455080e508ea 0xa9406741a9839e 0x73c0d4814501ca 0x71e20481c68353) (w 0x3bec6af8f211882 0x1f8c1e387f8839f 0x74e3cb80d50fda 0xd14264843501e9)))) (q (q (q (w 0x836044834a81eb 0x22ea113c08911cd 0x2240c9428b8112 0xa960448b928327) (w 0x2e1216cc0891105 0x22447d42eb8112 0xcf604485be85df 0x1f2a1a1c08917f1)) (q (w 0x22468c43478112 0xd66044881a8697 0x2a421bec0891cc5 0x224476438b8112) (w 0xa7e044829e8723 0x37ea1c9c0890bdd 0x22445f43bb8112 0xf36044865a8797))) (q (q (w 0x68a1e8c0890f89 0x22428f41a38112 0xf7604487ac87b7 0x20c21f7c0890895) (w 0x224274440d8112 0x10d60448456884f 0x17ea008c0890021 0x22412f44378112)) (q (w 0x20e044808284bf 0xc9a044cab30649 0x207a225c79b0e3a 0x12bc28986d90d3a) (w 0x218c3e1882f0956 0x43c01f444d82ae 0x182431680750266 0xfc32a8274807f))))) (q (q (q (q (w 0x1a3431986030dce 0x15e427c85610abe 0x9542a184430aee 0x254120800c821f) (w 0x4cc03b8175002a 0x182c3398233026a 0x43c385893f1186 0x43e12a84cf09b6)) (q (w 0x190428682b1033d 0x5404a81b50bc2 0x4cc03b857902ea 0x182c4d18233026a) (w 0x1b64369893f1186 0x8200ac255021e 0x70c068803f0bea 0x136c2bb85790422))) (q (q (w 0x1d403b8135099e 0x1824316890b0dfe 0x8612a8655113e 0x34400685f5007d) (w 0x242c09a84cf09b6 0x2914419400d8c5a 0xcc419686f5007f 0x1824006807680eb)) (q (w 0x8cc07081dd00ea 0xcd400283330042 0x12c002c255002a 0x193c4f6803e801b) (w 0x332200ac331065a 0x4d42ba82b10a1a 0x1bdc4d788c30dfe 0x8cc419855d148a)))) (q (q (q (w 0xcd4198832d002a 0x209a00ac3370666 0x6a471f40218b6a 0x1de15280759536) (w 0x346197832d0b1d 0x43e197832d0221 0x89a088c1690ec1 0x18443ce41b5843a)) (q (w 0xcbc19680d1093e 0x8462d9882c8387 0x87640881590f39 0x47a113c14518fe) (w 0xc9c19481dd0616 0x26bc33f843d0dfe 0xcb4522855d0dee 0x16cc12987b90662))) (q (q (w 0x204411388330483 0x1c9414689f6844f 0x291412089af0dfe 0xcb411382fb1066) (w 0x89e40882530662 0x1b6c10681f9079d 0x13ac2da88270dca 0x89c2d78211105e)) (q (w 0x3bd441942118f9e 0x1f3c12982110ffa 0x8340ed83ce844f 0x13ac41986db055e) (w 0x94c113882f0dca 0xa9c03185af1022 0x8410887fd0f9e 0x84627583cc8043)))))) (q (q (q (q (q (w 0x1562113c4eb17f9 0x20bc03a836509d6 0x27944408a45104a 0x20cc08786c30d52) (w 0x16bc198832d0656 0x16cc41685b5104e 0x13ac14e87328483 0x19c53382a484eb)) (q (w 0x16a4412874100ea 0x26bc48986ff1102 0x9d44178a450dea 0x90441488331022) (w 0xa9c198832d0656 0x20b42da88270b5e 0x2f72010c0210b66 0x1ff43bf81df0602))) (q (q (w 0x41c08581011952 0x906417881101c6 0x1bdc33f81110135 0xcc41968303148a) (w 0x20cc01087e71022 0x4b43fe8211105e 0x20b401087e7104a 0xfa088c8270b62)) (q (w 0x220435389ed0662 0x24b2108c32b065a 0xedc10c4275885a 0x13ac3948871051b) (w 0x444108882f053b 0x1f9c41385b1105a 0x1ca414641118042 0x1f9c21786a509d6)))) (q (q (q (w 0x38143bf42118042 0x1bac427879d0ffa 0x10bc4f980af0192 0x20ba146c0210fce) (w 0xcc4146803f807e 0x1ab446183e10222 0xcb444086a713da 0x84401f428d8656)) (q (w 0x27b40888331051a 0xcac19688810d4e 0x12bc1fb81b48423 0x1e740ac8a61036b) (w 0x22d420d80e3020e 0x2094088842f1022 0x94c120428d8422 0x32a40da830d0f9e))) (q (q (w 0x41c01481010f3a 0xecc51e863b01c6 0x10bc1088825051a 0x2b12088c8110222) (w 0x78a0dac10f096a 0x160a0f1c32f065a 0xcb419583ff05d2 0x6d2108c7611022)) (q (w 0x4b441983ff05d2 0x1f9c08888291022 0x13ac31f41b58042 0x1e7410e83388483) (w 0x262c0f48192851b 0x1f9c394887100da 0x20c4a042af8042 0x2bc13d858d08da))))) (q (q (q (q (w 0x1bc45f68d2f0d6e 0x76c0f485491a76 0xcb4195806d1316 0x16c4416832f0662) (w 0x20bc15780210fce 0x209c2d8882d0482 0x15d42ae88328483 0x24fc37f822f1992)) (q (w 0x77c2a486f7135e 0xccc19a8331065a 0x94c0da87fd066e 0x862157c0211022) (w 0x13ac4388729076a 0x1f3c157882f0563 0x209c2d8882d0482 0x90641280210fce))) (q (q (w 0xf2c3a08bbf1065 0x20a440883f107ee 0x20940da87fd0222 0x12c035828c855f) (w 0x444414832f065a 0xa3641281b50ffa 0x1e7410e80af0365 0x10ac24685bd08f2)) (q (w 0x843f3832f065a 0x44441481b50ffa 0xa341da82ae843b 0x876120821d104a) (w 0x34407188e30f39 0xa3437a86c5093e 0x87441781df0a92 0x1ff41978331065a)))) (q (q (q (w 0x9040888829036a 0x1dfa10ec0210fce 0x38c0a286c50882 0x32e40a081c3129e) (w 0x6d43fe88110192 0x90441281111052 0xfa0e1c0210fce 0x27944d58331065a)) (q (w 0x70c3ce80d10d86 0x44441481b50ffa 0x1b410e87cf104a 0xfe412821d0f9e) (w 0x34436186a91101 0x444414832d0656 0x34601f81b50ffa 0x38c4718211104d))) (q (q (w 0x2204353897d093e 0x20a4197832d0656 0x3443ce803f0222 0x20ca068c0210fce) (w 0xfac353897d021e 0x20a401f80d10096 0xfe196832b0222 0x32e43e7825103a1)) (q (w 0x1d042008a7908fe 0x4f4025814502da 0x2044196832b11c6 0x3e401087e70192) (w 0x1d423f84ce81a3 0x29436c85ab105a 0x209403787cf04a2 0x12c01f881101a2))))))) (q (q (q (q (q (q (w 0x5b43a0814511c6 0x1f9c06480f9027a 0x16b441340d18042 0x34601f80d10223) (w 0x330a0dac5ad007d 0x94c35680a50096 0x2044196832b1102 0x1f3c01087e70192)) (q (w 0x2cc404d41c383c2 0x70c3fe83011102 0x209c196832b104a 0x58c2d5882d036a) (w 0x1f9c40880d10efe 0x20b41be803f0042 0x209c064803f0b56 0x34601087e7036a))) (q (q (w 0x58e01f85ab1059 0x2bc02582ef0221 0xcbc19681b30672 0x3443ce8159007e) (w 0xf6a0d9c1631022 0x1d44fc892f01b6 0x58c01f85ad104e 0x1ff40d988290762)) (q (w 0x2e8c1db838a81b7 0x38c07388290efe 0x2bc4d38339104e 0x209444380590b5a) (w 0xcb419587fd01b6 0x1e740ac803f065e 0x36e0b1881101a2 0x16435682530149)))) (q (q (q (w 0x564196832b1aee 0x1f9c40880d10f3a 0xb6449741b38042 0x74646281c380ea) (w 0xec401087e70956 0x58c0d988250216 0x12d4419421181b6 0xcb403a847f179e)) (q (w 0x3443ce8159065e 0x44441481631022 0xfc10881b3104a 0x14f46da88248223) (w 0x1b1c1fb88271186 0x12d408781e30b5a 0x3443ce8159007e 0x44405781631022))) (q (q (w 0xcb41958886821f 0x2044068879d02b2 0x43e08788328367 0x20a41d881d11169) (w 0x6cc41280e5021e 0x1f9c06d8111015e 0x245206dc1630042 0x11fc329852707ee)) (q (w 0x209c03a8365160a 0x3443ce8159036a 0x36c27881631022 0x94c00a40e5807e) (w 0x2044068879d02b2 0x20bc072882500b2 0x56068879d01b6 0x1bfc2a48d550af1))))) (q (q (q (q (w 0xffc353897713da 0x209c1b288251102 0xcc4196832b0b5a 0x23f429381c1034e) (w 0x1f9c01f853909e2 0x58c00a87cf0042 0x1b41f5882481b7 0xcac0fb898b0096)) (q (w 0x1ab401087e7065a 0x20bc0b180150f9e 0xcac44040e581b6 0x8b4393410f865a) (w 0xc9c17f8329050e 0x1ff40bc82470776 0x12c4c588c70486 0x1e740ac83330f72))) (q (q (w 0x36c41785051022 0x25dc37f80e50cfe 0x1f3c0b181a7021e 0x843f380d1002a) (w 0x91c67e410f807e 0xa6416b83290326 0x2bc4a28bed058e 0x1e740ac810f026a)) (q (w 0x1f9c0d3881101a2 0x58c00a87cf0042 0x230c33f80db105e 0x4643a9410f81ca) (w 0x56401f8bed058e 0x69c40880d10f3a 0x1f9c0b180150f9e 0x19fc06d882f0042)))) (q (q (q (w 0x12c03840db81ca 0x2bc0da8135104e 0x230c087882501b6 0x543e781a701ca) (w 0x3443ce8159007e 0x58c01087e71022 0x862688a3c802b 0xfe00a80b11a25)) (q (w 0x14e40ef827d1045 0xdc418e407187c2 0x1fc52a8095002e 0x541ff8059114e) (w 0x34644d8132802f 0x6b206dc4290419 0x64a072c8c700b6 0x7d402d8c6d176a))) (q (q (w 0x4460b68e60821f 0x1d7208cc53311e9 0x19fc1a9832913ae 0x144a0b1ce7b0db2) (w 0x304a0b5c16b0e72 0x11e20b6c20d086a 0x10d40b681798856 0x39ac612842082db)) (q (w 0x21c40c941ad9afa 0x6b20d9c4eb0e52 0x7140e48143010e 0x27844ed81930232) (w 0x1704401411989d6 0xb8462541ad8d5e 0x32a404680e9035a 0x50c2f68cbf18de)))))) (q (q (q (q (q (w 0x169c5cc85950a4e 0x1e5420b81190312 0x6c2ad83d50366 0x7e4177857b0aa2) (w 0xac1d781f703e2 0xf3c0ed89db13c2 0xf3c3e684eb02da 0x4c208cc4eb02da)) (q (w 0x5b600a81351b0a 0xd3a0d6c6ad0e25 0xf2c3ee41b3802a 0x11dc0308388836b) (w 0x30420e2c3f507da 0x7e443a84eb006e 0x1ee0fc807a8393 0x27020e8c2291161))) (q (q (w 0x17ac19383250372 0x243c53e41b98cfe 0x34bc00d41e3896a 0x7d601f813083e3) (w 0x1782108c015138d 0x542f1421d802a 0x9f600a84c48483 0x1a2a143c0150d0d)) (q (w 0x544a8428d802a 0xabe00a868c8533 0x175a16cc0150c65 0x542ed42e9802a) (w 0xa5e00a82968603 0x2e3a18ec0150e1d 0x545c1432b802a 0x3ae00a80ea865b)))) (q (q (q (w 0x66a197c0151899 0x54617419b802a 0xcce00a89d08663 0x23a19ac015111d) (w 0x544ef408f802a 0xce600a8834866f 0x9b21a7c0150ccd 0x5400e426d802a)) (q (w 0xdf600a8af8803b 0x122a0dfc015037d 0x5430b4389802a 0xf5600a86208763) (w 0x2a1edc01507f9 0x5411c400b802a 0x5600a80d68473 0x18a06bc0ff11dd))) (q (q (w 0x4ac0744063854e 0x40e0a9810281d3 0x2aa0a9c15706d5 0xad452e407980f2) (w 0x6a4256415780ea 0xdae1d981071d76 0x264c3a5815f10dd 0x1e2c30a8cf31cfa)) (q (w 0x38c1f08809103a 0x44c00d802f0202 0x4c464481fc82bf 0x222448584dd08ca) (w 0x35fc38a86750cfa 0x7f63ea80ab0036 0x207c3cd804f0009 0x39ac0fe80058e7e))))) (q (q (q (q (w 0x21d41f8842707ee 0x2ac1d985b102be 0x32a4017803501c6 0x4b41b5842d0202) (w 0x10bc089801b07c2 0x1cfc20480048227 0xd0c03085f9000b 0xdac2d8881d02c2)) (q (w 0x38341d9863b0156 0x7ea0afc36b0f36 0xec18680870426 0x6d40488041070e) (w 0xee1d980610796 0x17fa048c3b30685 0x237c1b083ed07ee 0x21fc00d83e1025a))) (q (q (w 0x1d9422d88b0836b 0x244025806d036a 0x18ec1f0812d0076 0x57c74484af00ca) (w 0xecc25584ad085a 0xcfc268833f06d6 0xecc25584ad085a 0x6c4226874c8077)) (q (w 0x19d471e889f0de6 0x18443f818f139a 0xecc25584af0096 0xf6442d83430036) (w 0x1034106898f011a 0xf84096803b067a 0x10b40af8e890c76 0xdac1d984ab095a)))) (q (q (q (w 0xbc1d988848077 0x1bcc40540658076 0x28f20afc7fb101e 0x63e01d81130d32) (w 0x1f5c3e986bd0999 0x83436b84ed02de 0xecc0178035031e 0x44c0808a3d00ca)) (q (w 0x136a0b7c36b0076 0x57c171866b1216 0x2342578ca901c6 0xd44c5801b10ea) (w 0x11642cb826907ee 0x5bc1f883d3041a 0x28f403283b3005e 0xdac1f0812d0202))) (q (q (w 0x1eba01dc03b0226 0x1964118751081e 0x44e39e8b970e69 0x2f7469989f90409) (w 0xec1d9879b0f32 0x5be083802f01c6 0x1cf45ee895b0409 0x38c01d83b3081e)) (q (w 0x63e735816f005e 0x25242c089630aa9 0x77c31382a1103e 0x1df40a48d9d009e) (w 0x5bc0c787fb0e7e 0xec1d980651cd6 0x41c01a80e3011a 0x1d2c5bb887280cb))))))))) (q (q (q (q (q (q (q (q (w 0x384c6a585ab1a9e 0x262c18689ab07ee 0xd401d80650036 0x1802014c029005e) (w 0x221410680230b56 0xec1d988971316 0x8e017803501c6 0x202443982531629)) (q (w 0x16ac05589f9040a 0xbc07183b30b5a 0xa4011801b0076 0x1dbc4fc881c8047) (w 0xec1d980230b56 0x8e0838ca9005e 0x81405581c30955 0xec1d989cd0b5a))) (q (q (w 0x1b400d8e6b02ca 0x17c4025806100d6 0x8c048808d0046 0xa61d988c08047) (w 0xecc032c06d0685 0x7120a4c0230202 0xecc21b833f06be 0x5940d4874e82cb)) (q (w 0x3343a7416f8076 0xec0b7802900d6 0x5be2fb803a8053 0xafc092829b0509) (w 0x13c458285c902e2 0x9c0358c8d0352 0x1d40e1816500c2 0x524014816f13f2)))) (q (q (q (w 0xec1d980230202 0x143798e408047 0xbdc17d8d4f0036 0xd0c030803102ba) (w 0x70c19084af06d6 0xecc255803b113a 0x42c03280230216 0x2f12002c3b30046)) (q (w 0x1b41d989f9006a 0x358431d4023800a 0x1b41d989f90046 0x4c449e4023800a) (w 0xc9c33a8889017a 0xfdc654808d0612 0x41c08580e307e2 0x91c0808007000a))) (q (q (w 0x91428d83cd19da 0x8c4608bc1006a 0x1cea011c3b300da 0x1f943f187f916ee) (w 0x5343fc40298fea 0xee3fa87e30ef2 0xecc03680230685 0x1ebc04e87728047)) (q (w 0x1ac0ae40658f36 0x70c6b0409d8122 0x141d9863b0956 0x36204800c8293) (w 0x53639d82e50fc5 0x16d439d800d0fe9 0x24403080230036 0x52400280ab013a))))) (q (q (q (q (w 0x14048806b127a 0x21d40dd400d8292 0x5242568433001a 0x141d980910062) (w 0x13bc0318122801b 0xbc00283cd19e6 0x30c2048c00d0216 0x13b404ecd610e66)) (q (w 0x3408580050122 0x28f4257866c8123 0x109c0a64149885a 0x6c2da87e30292) (w 0x42c08080e30046 0xbc4fc80ab020e 0xd41d98875000a 0x2ac2d68091001a))) (q (q (w 0x34017809113f2 0x10bc25440058766 0x8e1288c76801b 0x2466a689170af1) (w 0x219c60a80e301a1 0x164411827f058e 0x23e20a4c80f025a 0x1e3c057819510ce)) (q (w 0x4b402c81490fa2 0x9fc00f4149901e 0x278c56b812c829b 0x5343d781330096) (w 0x38c19286751112 0x14b447782fb0436 0x6a0a6c82303de 0x166a0a4c2db0292)))) (q (q (q (w 0x278c27686ef0c6a 0x25f433a8327048e 0xbc313888910ba 0x23bc07181310846) (w 0x34bc05781f305f6 0x208c13f82bf11d2 0x1bbc31a415d8292 0x214413c89f310ba)) (q (w 0x2e448e8665128a 0xc945808675015e 0xbcc47782fb01c6 0x254c3b881e7029a) (w 0x57416382d505ae 0x524411827f07c2 0x4146904149825a 0x254c13f88e9062e))) (q (q (w 0x5243d782d505ae 0x6c43388b2829b 0x41417c81db03e6 0x1e3c474819505f6) (w 0x9fc0a487af029a 0x5a43b841499046 0x1ba20a4c1491046 0x3e4046414d851a)) (q (w 0x17cc133415d820a 0x39ea0b2c1f70d7a 0x282440f416986fa 0x63e275879482df) (w 0x5663fd81590f31 0x9c20d8c2690e21 0x15746e241b587fe 0x12d448c88d88377)))))) (q (q (q (q (q (w 0x79e0fb8dbe838b 0x334414783790459 0x19d436683270652 0x7ee1ad8bec83df) (w 0x54338817f0625 0x2d425a84b306fa 0xe5c340829882ff 0x25dc1f483e706ba)) (q (w 0x95c0bf84db0d9a 0x2d40698329064a 0x19fc46188d9026a 0xffc6ff8489090e) (w 0x14bc1368a8082ff 0x7ba0fec25904ae 0xc9c2bc8577041e 0x2224001867503fa))) (q (q (w 0x1a04373813306ba 0xa6416c84b5092a 0xf9c63d8c3509b6 0x1ab436c870b07d2) (w 0xffc244848702fe 0x31e413685768007 0xc4a0bfc6ad0e16 0xca416780d31126)) (q (w 0x5fc33f88c3064e 0x15e449b813083fb 0xfc120852f01e2 0xd740fe817d0302) (w 0xb6434086710dce 0x12dc259823906fa 0xffc2448487096a 0x28da0bec00300ae)))) (q (q (q (w 0x18a20c0c4db123e 0x52050c0a30142 0x7436c40a3816a 0x205c07987fa83fb) (w 0x83e1808612840b 0xe2a128c3630419 0xad423e4267875a 0x7341dd426d88f6)) (q (w 0x1d20e6c243048a 0x10ac23b427988fe 0x10ac2d28596850b 0xa6e033801a851b) (w 0xa860ad85091211 0x12bc51e42e59d12 0x205c5b3885c85e7 0x31b400d43018f0a))) (q (q (w 0x16e02d801a8613 0xc9a186c6e10035 0x43c00d431385fe 0x4ac6f18008821f) (w 0xd0e0db801a867b 0x8d21adc5271229 0x2fb21aec17702ea 0x11ac568435f839a)) (q (w 0x94c119436b88ca 0x69c0fd835e8717 0x2bc1afc04b03f7 0xeb66e4880a872f) (w 0x65a1d9c0af087d 0x248c44585e9058e 0xc0c1d988930c4e 0x464055419781e6))))) (q (q (q (q (w 0x262a062c0af018a 0xece1b2806d08de 0xe5e53f839714a9 0x15e21f5c04b14a9) (w 0x1a120f7c3ff03de 0xbf40f78b490762 0x268c33a809b05fe 0x29fc31588890966)) (q (w 0xa9c282889316de 0x6a1f6c3ff01e6 0xe74178872306be 0xbc607982a70a0a) (w 0x188a1afc1fb0035 0x3340fd43fd8b22 0x103605d88ce8803 0x103e27b84f90ae9))) (q (q (w 0xbbe03380cb05dd 0xfe61fc84bf09b5 0x17941edc37d07b5 0x7ba20dc3f9059e) (w 0x63406e41ef8dfe 0xe543568c448867 0x38041298421003a 0xffc3da88050256)) (q (w 0x19d418981ee8843 0xc4e1fb83ea83df 0x404254826701b5 0x99e23a875281b7) (w 0x262a1f5c2dd0261 0x12c700801b0f9a 0x1ffc095842f04e2 0x164129801c886b)))) (q (q (q (w 0x1640da44378036 0x30606081348883 0x109a226c175040d 0x214c2ef406780ce) (w 0x5aa213c0f3069e 0x85c2f4416b84b6 0x19dc455891d1292 0xc9210bc3030cea)) (q (w 0x2604106433b8676 0x16404844518796 0x76c0f6445784a6 0x104c257856888b3) (w 0x117658b862688b7 0x11ae27d84f90ba1 0x1b3424d8b1d1cf5 0x12d4313888912fa))) (q (q (w 0x9ec0d0819288db 0x28d2161c2bf0586 0x11be25a83c714ea 0x11c649f835d0039) (w 0x28223ac5af0151 0x7d45a4842504e6 0x8e4157801505d2 0x15c0c0817d0966)) (q (w 0xe2448003090e 0x1f418182170135 0xffc050c7ff1086 0xdf43ae417d8aae) (w 0x20142bc83fb1692 0x96419441818f6a 0xde41168b5503eb 0xc3c3da85050302))))))) (q (q (q (q (q (q (w 0x91c13541818136 0x1fa116c5270af2 0x13c41a680c30096 0x60411688fd1306) (w 0x268c4a48291086e 0x1b6436986cf0cfe 0x200c40784b509b6 0x2b5a0c0c8050f6a)) (q (w 0x1dc21fdc1c5032e 0x21ac3e383970006 0x3cc22f8505032e 0x22243e381ee8007) (w 0x6c1298b2f174a 0x4d2001c5050006 0x1096075803f00ae 0xdf421289cb087d))) (q (q (w 0x10de42987bf0ece 0x2fcc1aa83710665 0x10dc00d8253037e 0x242c45084db07f2) (w 0x19d433e888912ee 0x214c42e83030136 0xe0c080030f7e 0x17da050c0a1106d)) (q (w 0xe0be80a10006 0x1b3423c891d1681 0x2ac26d80af0092 0x378c25a83c70b5e) (w 0xb2421340a181e6 0x7fc0508d6282fb 0xe001847512be 0x19da050c3ff0ffd)))) (q (q (q (w 0xc0c04d81818ade 0x155c05083ff1086 0x2a14572801a83ff 0x202c5a4837f09d6) (w 0x2ccc148830f03ca 0x24fc4d789490136 0x1b3436784e70cfe 0x136c34486450db2)) (q (w 0x12d400486370d0a 0x20143da880f0ffe 0x79615385050256 0x1dc443584890471) (w 0x2bc1e38a7f16de 0xfec43b423981e6 0x16dc11c811905e2 0x8e622f82a70a0a))) (q (q (w 0x65e0cb8a8f1749 0x11941b5839715ad 0x1f1c11c83ed0156 0x3cc0cb884310d6) (w 0x2c645a7419783ca 0x1a3c16c836f06f2 0xa641a7813083cb 0x6b4241846500ae)) (q (w 0xfe425d81e50c6e 0x268c48588a109b6 0x19f433f888912ee 0xc0c04d86750cf6) (w 0x1efc429883710ba 0xa9c0ff81971006 0x389a0cbc0030a0a 0x224c06282ad1e16))))) (q (q (q (q (w 0x210c18180f305ba 0x155c05083ff00fa 0xb2c0fa41ad8152 0x614423820a83cb) (w 0xa4419682e90dd2 0x15c06041f581e2 0xeb40628b6e8183 0x25240f280c103ea)) (q (w 0x19fc461891d1346 0x1b6436686d30d9e 0x1ffc3f184b509b6 0x141440287b5101e) (w 0x2ac08c87f4818b 0xc0c6f184b51252 0x74c3fc87e9015e 0xf1a0e9c0f30256))) (q (q (w 0xf3a0f1c1e3055a 0x1b9436d820d03ee 0x2cec1f241e589d6 0x6c0f286ef04de) (w 0x18ac23f864d0d52 0x78c079889314fe 0x78c4a181e31dda 0x3140e981e31086)) (q (w 0x240c78d40c5835a 0x6438141d389b6 0xdbc1bd8daf00ae 0xb241558389084e) (w 0x661818a7d1b02 0x3046d780eb055d 0x19d433d88891346 0x5f200cc8a10032)))) (q (q (q (w 0x19fc4618a7d0182 0x12ec1f580190db2 0x96412b81d3097e 0x79442c855d0e2a) (w 0x214c3df864d0036 0x187c22f88030606 0x20dc42e8c3d0fda 0x65c00181ad018a)) (q (w 0x660578cca8007 0xda2060c41b0ecd 0x11ec1c480c586da 0x641e3417d802a) (w 0xc0c25a83ff0826 0x352c0798e41032f 0x30fc34141ad90f6 0x78e444891d1126))) (q (q (w 0xc6a280030359 0x1b644618ad2835b 0x2a120f2c6cd12ee 0x7dc2e581ed0a4e) (w 0x36e462885a705aa 0x79439e804b0732 0x7d620986cd03aa 0xe5405781eb0585)) (q (w 0x3a20f5c3e7026a 0xb0a074c0e302ca 0x134c1d780e91396 0x14439e83991b72) (w 0xa942e381eb0096 0x1b34461897703ea 0x203c25a84130db2 0x3804129809081d3)))))) (q (q (q (q (q (w 0x137a0b2c7ff0256 0x2840b2801b01d2 0x3a609588090ffe 0x15541f4855b0a1d) (w 0x18ac1ca89a30d52 0x59607988db0e46 0x121c46183e302fd 0x29fc5b7826f0912)) (q (w 0x2bc20b87711126 0x234c16186a505fe 0x36e40f68d3b1a02 0x59402584690732) (w 0x3cc09581f709c6 0x15bc495416590e6 0xffc0b28303096a 0x2ae40fb81ec82cb))) (q (q (w 0x18342b7804b0cee 0x5960b288430606 0xffc129809103dd 0x18ac444893306ba) (w 0x2ae20bfcb2f00b2 0x210c0c0c3030302 0x59400d817f04a6 0x2ac6f18e1e82cb)) (q (w 0xc0b280e882ff 0x141c10140e9835a 0x203c25a81bb09b6 0x20243ff80a11016) (w 0x97c2a581a282cb 0x105c3548b9483d7 0x7d6449826f0c56 0x11fc0fa80af02f9)))) (q (q (q (w 0x117c0f186cd19a2 0x12cc02b87c710d6 0xffc5cf87230962 0x65c07988770dde) (w 0x3c020bec16501e6 0x29f444985e90512 0x95c33f88c30bd6 0x27bc3f5872f04b2)) (q (w 0x210c03e83031bda 0xa9c0be883f1072 0x3a40b2817f02ca 0x159a074c1ad0006) (w 0x252455c85d5048e 0x104c36c86cf0cfe 0x7b41aa41658606 0x172c29381f700be))) (q (q (w 0xa1a0bec5a705aa 0x1aa434f83e906a2 0x4d4222862b0746 0xe646dc819282ff) (w 0x5f40bf804b032f 0x14e442981550e8e 0x28c3b341558606 0x55409781e519a2)) (q (w 0xcda051c8530f7e 0x1b344618977084a 0x11fc66887670db2 0x14e442987bf0146) (w 0x244c062832a8147 0x2bc23d88b7069a 0x14e4429885702aa 0x59425d84bf0606))))) (q (q (q (q (w 0x29fa062c85d106e 0x31423f8cd10032 0xc0c2ab88570146 0x20dc0b284bb097e) (w 0x200c095807910ba 0x155c41b84570036 0xa4c18e401990ae 0x19d42e88daf14fa)) (q (w 0x18ac44489491346 0xc0c09a81e50c4e 0x1b8c2a085148147 0x2c0c38586ff0372) (w 0x14a41a88a6f033a 0xd3c10e82990c82 0x1c5412b825908ae 0x36bc1c440c581de))) (q (q (w 0x28c0f286ff016a 0x35cc03f847f12ee 0x28e22f805706ae 0x2c0444486cd0181) (w 0xc0c42987bf0262 0x334400a87668183 0x30405788b71216 0x96412b80a3018a)) (q (w 0x157425f84bb0e2a 0xa9c42e830303a6 0x214c2ab88371006 0x6442c88570f7e) (w 0xc0d680e9108a 0x640018d608033 0x12d42b78f288147 0x3b846148c410606)))) (q (q (q (w 0x6400180a31abe 0x32ec35e80dc8007 0x69c13386e1076e 0x136c1ca84728033) (w 0x7435686d907ce 0x6d400c801b04a6 0x6a00cc7b5100a 0x12c70080a38186)) (q (w 0x1ffc095880f0032 0x4e200cc0030142 0x23f40e0822d069a 0x1c6c00e870a8183) (w 0x30400d80c584a6 0x129a06ec7b5100a 0x99c01a81bb095e 0x7044c5898d0a4e))) (q (q (w 0x380400d81a711fa 0x13c440780dd0096 0x1ffc09580191016 0x662fb80030142) (w 0x1ffc27584210685 0x1644131894481bb 0x30609580c1036a 0x4ac060804b0801)) (q (w 0x30605084350ffe 0x30400d8e010189 0x10d406e880b101e 0x20143da80a10032) (w 0xf1200cc0030256 0x12bc1758413011a 0x1714219853a8183 0x11c438540c58a66)))))))) (q (q (q (q (q (q (w 0x94c1aa857910d6 0x69c06240dd80b2 0x149c1ff80dd0036 0x4e6025827081d3) (w 0x69c4c180c304ce 0x110c34d82988187 0x136c1b783bf0746 0x1b645f983e71142)) (q (w 0x37427b84710d5a 0x30c00d805904a6 0x6424980e907fe 0x11e2061c0030a72) (w 0xfa423f86ad0c5e 0x3b2a03fc3ff00fe 0x1fc025898b131a 0x7041a682670182))) (q (q (w 0x1fe29884f1034e 0x372074c2670a49 0x149c03f801b07fe 0x1fe06180190006) (w 0x1ab45f9834d0a39 0x94c06e84f708e2 0x23f400d805907fe 0x64061807f09e2)) (q (w 0x1604764407f8bee 0x12bc17580c38ba6 0x5966468c3682ab 0x6c19984071229) (w 0x90410780150ba6 0x3c2c0827303f6 0x4c4171804b015e 0x2de40aa81650266)))) (q (q (q (w 0xa9c09585270a62 0x222422f87bb1072 0x19dc4a486751156 0xc0c04d867b1346) (w 0xae42e5400f9086 0xd8c5d1859d0a46 0x12bc0aa85d3091e 0x385c06140159086)) (q (w 0x25240078015191a 0x26c33a86771156 0x3e09588430606 0x1f7c25d85a107a9) (w 0x149c71385d11632 0x19ec47e89491346 0x157404d801b0cee 0x20fc4218303066a))) (q (q (w 0x1eec41c800f09e2 0x64001807f0bee 0xd042478390801f 0x30451e4015867e) (w 0x4e203fc015085e 0x9744c585911afa 0x9ec0c983bb036e 0x14cc2e2826b1a5e)) (q (w 0x3041b389828183 0x13dc2388a4a8183 0x1641ff825301ba 0x2ac06080c38036) (w 0xc00c800f00fe 0xffc4bd84128183 0x21467a8d2e8273 0x262c12182130202))))) (q (q (q (q (w 0x134409c804b131a 0x2512042c1a7095e 0x21451e8591019a 0x4ac47e8983069a) (w 0x30c2988341067e 0x1fc055829d0182 0x1fe0018019001e 0x1b7c34f84e7073d)) (q (w 0x12fc25d8331050e 0x268c4858e271b5e 0x19ec33e89af1292 0x37b404d86750cee) (w 0x20fc41c88430606 0x64007829d00fe 0x3e00184930a0a 0xbac209848f03c9))) (q (q (w 0xcea00cc3ff095e 0x2d243b585a1059e 0x12bc06d836d0666 0x396c67187150f16) (w 0x353c43983030aba 0xc6a584ef0c1e 0xffc2d587c110be 0xefc1d1407f801e)) (q (w 0x237462286a30826 0x227c4bb81bf0db2 0x16412981ef08e2 0x217c3e0807f0036) (w 0x3c6a584930b56 0x21ec007884b0006 0xe1c045407f801e 0x83437e838104be)))) (q (q (q (w 0x1aac1ac8a2d07ba 0x2dba042c42f0d4a 0x27ca045c42f05e6 0x38c04580c1815e) (w 0x12c028873d010a 0x16c4055842f036a 0x21609588090142 0x35f421786a503d5)) (q (w 0x1fc001842f04e2 0x1f3415d82448187 0x134442784ed09ea 0x1aac2548359145a) (w 0x44a09cc04b085e 0x35f43a881e70ab6 0x44e0258197109e 0x27cc05783ff0115))) (q (q (w 0x30c09c80e3085e 0x30e001800f00fe 0x7dc0f381ed018d 0x167407186dc818f) (w 0x166c2c984a904d2 0x6cc1d882f482ab 0x15c077812f01d6 0x248c14482e281d7)) (q (w 0x2c041d886271692 0x22da077ca7f0262 0x3bc05784651d1e 0x12fc0aa841701d6) (w 0x338c38a84af0976 0x31c276886f0aba 0x26240258e1f0606 0x16c41ff885f0f82)))))) (q (w 0x3c04280c30156 0x6d2042c00300fe 0xd3437e40c3885e 0x5962178440818f) (w 0x2ac02c83ff1311 0x1fc042801b02ca 0x858006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,8043708259919546548255),(2,1794255),(3,1277980),(4,5829734127279257632800),(5,20771215900428943745784300115717251089),(6,990912328974418034),(7,69823066979073343541739551),(8,8523391177982414659698),(9,12148154512),(10,1040451924875878514),(11,2129905574750980839403272060272671),(12,547235693985569042722189467662),(13,1425454),(14,8782530966035846037480816169443342),(15,129205167079583),(16,986404880721215644),(17,11142189240628413808657),(20,70729023455985529061294112),(29,70729023455992126131060767),(30,977381185301667894),(31,1841990941372784663),(33,3246982777081329737760),(34,129207784415402),(35,788217349924118560),(36,119309226369078),(38,129206643695786),(45,1058448728111824942),(49,15436562487),(50,11806627861680298917918),(51,8523382166934332498065),(56,47152054978073312753049647),(57,977368534273679392),(58,127008090284239),(59,127008023109836),(60,8486484176283508367392),(61,15772434619),(62,119860592615502),(63,62266542723170780540305439),(65,1049437680969285774),(66,62266542723150989331005471),(68,8296297847301297351307029624668192),(69,542282721176018801094190907414),(70,12483526717),(71,37782621477511771707400221),(72,3800389610588288180238),(73,12215115830),(77,11806956639297712128032),(78,1035952173807517878),(80,113262180573242),(81,1058472918307160110),(82,1072111387911702669827462397966),(83,1657384043412848679),(84,113261912137782),(85,1753174),(89,264946674421302465400494309390),(93,411078048925822023393198867443441444667426),(94,117659959279639),(96,1035946125889749015),(97,66196621237306432799629326),(98,581902246916354813553578131571),(99,986407080079278151),(104,19647110820264355939172366),(106,12214255649),(107,842273747042017394),(108,1585335794418319377),(109,990912328974794909),(110,257515709602629719823147597855),(111,62264291878107022088200209),(112,1360112928807968785),(114,8671005645374336917646),(116,571996610391704227035112325235),(117,9135355430082780816060191909720926813864889376783),(118,981870484969185307),(119,9135355424637265720045146892830686186358268182550),(122,8154429270511809306781),(123,990912328102273183),(129,3210093800229515288601),(135,1058448727105191982),(136,968374535870193809),(137,2620635683907951984891416753614331276460949519),(138,932341340938920081),(139,19647110748206211541377038),(140,1058472920454709362),(142,235851418820640),(143,911156513674562002119505051682),(144,103916332548273),(145,986406528108871734),(148,544757697290793402821548048524),(150,102816619053134),(155,581901339631788854069122973760),(156,4665496491564454881167909499846671),(157,1342132619454136363),(163,37782879907591732116840477),(164,102816619135090),(165,842273745968218226),(166,1625854446699905096),(167,202317387800593),(168,2398324453952106733582),(169,486414600359854097),(170,4584369330238999902557572564484155),(171,8523377664983972364403),(172,102265185058849),(173,1277985),(174,10671579197),(175,70729023050615381633130528),(176,127005874454574),(177,460568705351049822266276053024),(179,940943845724080294949532033122),(180,1010265462141132820108064063513),(181,50581897412625),(182,1002817873374779577945752330262),(183,1053944571681431595),(188,972895731307430002),(189,113811266068653),(192,309519467564804273485992165407),(194,14905419600110310195234),(197,8043618172539137949726),(199,8671010161618616500338),(200,60147306544643027249659926),(201,12081004712),(203,8670793972343089799310),(205,31133529438104465258635282),(207,10847144912192706764806),(209,824257699667894444),(212,14161666199),(216,1032479775902142136430881038362),(218,8080619703639388446734),(220,71946777714161043026866710741162213408),(221,4612167960768295854112),(222,12987489691780497276944),(223,1022662088029581465168818470943),(225,1040453024387555530),(226,37782289530698984778358798),(227,4612167953618517098513),(228,129208119943282),(229,37782879876059936716087328),(230,833264898855452814),(231,70730646931614497103020064),(232,1035928531555762223),(234,1022603762376443580140264611857),(235,97318390079534),(236,113813212414094),(240,12550791327),(242,874050957662197947152369704974),(243,129758144454831),(246,93468018352177),(247,1020093422894431849621536129056),(248,1040432681274720302),(254,7159938197743712403565036066562062),(258,981886977643372571),(259,1360122824748253222),(260,11806479192865420779552),(262,14228750536),(264,264949393471234821048244518918),(267,794795288396242611798003900447),(268,1058470170803470504),(271,1058472918306521134),(272,102816686727334),(274,8338910223695779127410),(275,71032915266509249380204658),(283,3394412599637912461326),(285,14508844018487257410486286),(288,224852409729030),(296,1040449725651321031),(303,98967926202513),(304,12148154542),(306,571996610391591634844800704626),(310,981902929555538035),(314,124259512524914),(315,11289920815357093109778),(316,127008023109721),(317,100617462112370),(318,307039356319764441765379637276),(319,102816619585650),(321,6936818044912748806259),(322,972895731307823218),(325,977397681265098894),(326,118211795632242),(330,12215115891),(331,7707625168855826912316079257256008),(333,113809185431598),(334,1058472920723415154),(335,8080516178031825715357),(336,1302561),(337,1103511113872875695),(338,14564384972),(343,1837523629186318408),(344,1058472919918108786),(346,119861331779699),(350,73753035258635561605455986),(361,1558330689396105298),(367,11806564761258542170144),(368,3984965130020664500256),(370,33),(373,121510733349021),(374,11812429870),(375,69823399115041720115642513),(384,981870486714253360),(388,842268248410013742),(390,127006881947694),(393,7711383085937965916186),(394,8377382952218088548518203918508046),(396,8633913981794037268512),(399,109714630297981767958143037),(400,129208053096635),(401,7018003432872599576237763172302874),(405,55497419007053436558229603100800909382),(406,14942272545964605792262),(407,2140029502325308669958),(409,1837537374155546696),(410,37782879916584636378374176),(412,14942074387581001416719),(413,37783211994006760236449824),(414,562999987039109151),(419,121510599155912),(420,12550627421),(421,6899906535768945041562),(425,37782289566731082144284704),(426,37782769146048201573662752),(428,986406526230118514),(429,8596579099100687228960),(431,1040432129304018990),(441,1058459725644046478),(446,1837523629521862681),(449,2398346975798534291481),(450,3837283091039662759968),(453,1360122824748220430),(454,468430991397347345),(455,1049459124130234482),(456,69823546729544850863652978),(457,103916399558813),(464,8522958770837213798460),(473,1040449725315604655),(476,12214255646),(477,98967926169768),(478,1630361895557537869),(481,126457662333006),(483,37782289530698984778358806),(485,116562259992721),(486,129207784661199),(488,842273747042107549),(493,1010265462141132813510994296857),(503,1067469673812541582),(508,1585335793613381664),(510,4604639348350786864185344386138126),(518,29233400297994858860348610568661120457011376701472),(519,24696889392),(520,14027440272),(521,193520221151264),(524,193528609759264),(525,479138343840552070405467397469908809023513),(526,69823399137573463825432678),(529,120409074057391),(533,118211795902578),(534,120410819158130),(535,120410953375858),(540,128657223237738),(541,34458075608697675058839570),(542,130868618297737561342558240),(547,117269494144196338226946082),(548,26599319758289209143803929),(549,11806627855084101566494),(550,1360122824748253219),(551,1288112508703596558),(552,7933054828629254611086),(554,96768432914478),(556,78069688049707),(557,106394143082208534408585248),(558,1292601820317581372),(563,115461271756914),(565,208915598712892),(566,86748360332910008081842202),(567,512550097742839631575158874134),(568,1072086299564922611997035716622),(587,126458199785502),(590,1558295503815794717),(592,69520134538887693346340978),(606,11806753945428643217456),(608,309512515614152190862112849946),(615,193519952330769),(617,129204428857489),(618,104580127104908851625443387),(625,15772434607),(626,1585335794418704416),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15705333875),(644,10671595665),(663,1621353597059530792),(666,86441553675610017862246425),(667,69823841881953629843873951),(673,26901551294266455890206734),(678,1058460275534569670),(683,119860592590929),(692,1058466873409724530),(693,15906717868),(694,15906472108),(695,126035128894303908177338399),(696,127008761045161),(701,8154429267762761384050),(707,932347937874485393),(709,134705409843314),(710,134705409581170),(712,124808731189362),(715,134154512908402),(716,1099002567986659442),(717,124258908258418),(721,1585386921440968736),(722,16443416690),(723,16443154546),(724,1657393389530259473),(733,114856586867443558987186241),(748,86441110935733452277014553),(750,202866069995552),(754,15089887040847405711394),(757,3547451),(763,1753203),(766,423402998674928286149736914961),(770,1753143),(774,37783138130469271665631246),(775,129207784661167),(780,1585314902959194137),(781,129207784538284),(782,1062978720179241074),(783,981884780364947479),(785,64987511112381206024683534),(786,1040455770481967273),(790,3514655),(792,842268247806033966),(796,3984852540029980237856),(797,986406529451376754),(798,3186983),(799,129207784562863),(803,3394610782213926813722),(805,1017928977057505394),(806,2914878327861612380191),(808,65894058065304357106352144),(809,13960339654),(811,3837283081693209870350),(812,282280554095039643588122443794),(815,3383607),(816,1855518784631463968),(828,129205234262175),(831,3547457),(834,1837531326975754294),(842,12323479003411378044942),(843,1017933376915914866),(848,264946977058590268120166260767),(850,115461003321458),(852,3481935),(853,1035946126091075698),(857,113261912186958),(860,1035913683047817277),(863,1058473471284658290),(864,27808651527885493341773846),(866,3514715),(868,120960977551517),(869,11585118278274758623261),(872,113260301525022),(877,124259244089458),(886,1292601818639695904),(887,1053962167894270027),(889,37782879880555839426519072),(892,96718677547955176427749399),(893,37783211917445566571085856),(894,986407080079966322),(898,7708172341677700124820318760296474),(899,777500097263769101223275757627),(902,1040432131048849454),(906,3984857043629607616544),(907,129204361732241),(908,3394610784961363705887),(909,13577366647032892629039),(910,86871082672158),(912,157786093248544),(916,127008761110697),(917,981902930159935603),(920,15839617250),(921,8338914727845095194738),(929,15771983918),(930,1558295504352665629),(935,8486340044054076768371),(937,837770147146154099),(940,486437141489123345),(951,14362239040),(954,124257364779122),(955,127008761307337),(960,842273197621723251),(961,1099002568590942322),(966,846779546565165170),(967,842274297670320242),(984,1049465170907709608),(1001,995409330659524750),(1004,986407080079573106),(1007,1657453319558070320),(1013,37782916774043986778521632),(1019,93469629595694),(1040,193520221225039),(1056,13825089600),(1058,126458468679770),(1061,15436791923),(1063,1058466323385000050),(1069,129758144364751),(1080,124257096343666),(1084,37782916774041237999403034),(1085,126457662562382),(1086,579410950266383153657041829919),(1090,113813011112078),(1092,3383583),(1094,1753191),(1096,8486484176836486152307),(1097,10551947470165694996502),(1098,986406527706718322),(1100,968376736504078450),(1103,3383599),(1105,8486484160886587252763),(1106,2892063),(1108,1657384041802375185),(1109,3383611),(1110,126453501706321),(1113,19647258394225192691089440),(1115,1059731987518848873676346228762),(1116,1657384041869484079),(1118,120960977657970),(1120,1035945575932575886),(1121,3547423),(1124,990912328974811250),(1125,128105655492774),(1126,37782879826509344557883406),(1127,1441187618644942880),(1128,2482463),(1129,3732416480631746550397719739105311),(1131,69520097298577837082927136),(1132,10551947470165694996494),(1137,968374535870169230),(1140,103366643867762),(1141,14508844018487257410519054),(1143,842273747041992818),(1144,8523382168583667310797),(1145,70125667499463421895819379),(1147,2398328957002448109582),(1148,14508844000472858901004302),(1150,1044962122311065775),(1151,19647258394216945615552526),(1152,1032495794575179479080858001434),(1154,932341340871843994),(1156,1179681),(1157,3514721),(1158,2892097),(1160,3394561233270834855965),(1165,1035941726299537583),(1166,3383643),(1168,2842939),(1169,3416379),(1171,114363102503057),(1175,1040449725382910154),(1176,1589806406616612896),(1177,3481903),(1178,986406526565662834),(1180,777497074875284440977139712047),(1181,14362787904),(1183,3547439),(1185,14362787964),(1188,3416445),(1189,113810192195741),(1191,96217939026070),(1194,1950152650922614810),(1195,96218006151322),(1202,96217939001494),(1206,932341340804694166),(1209,19647258394225192422604814),(1211,3383631),(1214,3416411),(1220,3210093800228508655630),(1222,1040443126635159694),(1228,19647110820264355939139598),(1231,113812004274351),(1233,3481969),(1237,15772278959),(1238,14295900304),(1239,3383659),(1240,1360178899908419598),(1242,19647110820272602746191886),(1244,3984978662262573498410),(1247,1040449725315760273),(1252,11142315338119445266446),(1254,19647258394225192691040270),(1260,1715904447336824858),(1264,15772434575),(1268,96218677321870),(1269,96218408771726),(1270,3416427),(1271,1711436585058926652),(1273,1035946125889749142),(1275,1657393389530382384),(1277,486445940266885152),(1286,129204361674894),(1292,119311374598343),(1293,3394597262067920928800),(1299,6715263390866586460175),(1302,120410617782426),(1305,124807925784691),(1312,986391685037965471),(1314,1630371791766306890),(1322,3246987262537337356302),(1323,66498742345067553988231308),(1327,1558314196654440474),(1328,13960339611),(1329,27808651554915339658027039),(1330,3394610785512663023642),(1334,1945599024791339022),(1335,202317388111945),(1342,11806479192865622130720),(1343,3246987262537337356310),(1350,2974049),(1353,468422742912532497),(1358,113810125045910),(1361,4612203982417885093917),(1362,8560329705974331457736),(1366,827009236169709322316370542671),(1369,123617277192009961460531234),(1370,468422745127256096),(1372,11806479192865622065184),(1373,1585335794150318160),(1375,134155989614649),(1376,1657384041802375215),(1378,190771442090016),(1381,1044962120432017454),(1389,1914098568290648138),(1391,3394556734618204373009),(1393,968387731620356250),(1396,1950076232918024206),(1398,24181431311140196295327761),(1403,4612208486017445355549),(1407,13960339627),(1410,1044962122311327951),(1418,37781330205425513064038426),(1427,3357703773920434716701),(1433,13356005718149586182223),(1435,1711436585663029340),(1436,32040223946947669793529928),(1442,127008761372873),(1454,27808540770857659402551321),(1457,129207382007967),(1458,129207382007995),(1463,3394561215127013769238),(1464,226504563097632),(1465,129205234262173),(1467,37782879826512643830841361),(1472,6715317473095985897526),(1477,37782326473739374294351901),(1483,4612172451171568713757),(1486,193528609767456),(1487,27808651518886542639063071),(1488,1058448728716075162),(1490,37782289530702285125320736),(1492,450637680314046471085530415136),(1496,11806208973589042167833),(1498,102816485294234),(1502,1058449279075868826),(1505,119861331804371),(1518,19647258443765338347929626),(1520,103915862761628),(1529,12322785372643577421855),(1530,15906611372),(1531,1040455773166624934),(1534,8523413693780991590574),(1536,4612167936026263920666),(1538,129206173646957),(1539,11142306355109513519118),(1541,11806208971389616259097),(1551,15435751488),(1552,15436791872),(1555,15436529728),(1556,126457663111246),(1560,15436791990),(1563,7600896314770914394139),(1566,119861130215514),(1568,15436529788),(1569,126456052301854),(1570,183623744045070),(1571,113254932553775),(1573,927828388952268815),(1577,986391134678106271),(1578,96768768688283),(1583,37782879876060487411433486),(1585,1040455773099507878),(1587,102816753819818),(1588,101716571013289),(1591,14631010397),(1592,468424944150511648),(1597,12322906976431257542670),(1598,986391685037899935),(1601,127008760971369),(1604,1053929182612791326),(1605,972895731106365598),(1606,129207382007965),(1607,8670960626968637456412),(1610,819741997962567710),(1611,100066162270238),(1615,126454441336862),(1616,12765628834750780792858),(1619,119857371389982),(1625,128649974718551),(1628,968374536943952026),(1629,11812593830),(1631,1058472916629209118),(1632,927827290380312637),(1636,31738066279019207557824551),(1639,7600878300365559554063),(1640,193519952715808),(1648,1445724207044067388),(1649,4612167954170353516576),(1657,1058472370632253582),(1664,124806650757288),(1672,4612167947022252638237),(1675,129207314825403),(1677,842273747780321437),(1689,117658348314654),(1690,1040418382992457758),(1691,8523364137141049614495),(1693,124806986391724),(1701,126456320385082),(1703,128658296430698),(1705,819754099772031091),(1709,96768164479022),(1710,15436529688),(1711,126458468417626),(1712,15436529779),(1718,225322920576877649162462814222),(1719,1035926881885814886),(1722,3394556719773790756886),(1726,13825605713),(1727,1441187618913378336),(1732,197919140020263),(1733,23878056036510077672480790),(1735,2398328957001978265617),(1743,86441553675605619815735313),(1744,12214525976),(1748,15772434541),(1751,1657518184167186464),(1754,10551893420373096783894),(1760,927820692370874383),(1761,3984911094522052993056),(1767,3394556729671006150688),(1769,193528878202912),(1770,309517351944682983435171766286),(1773,1059696320886729280101571313679),(1778,23878388113937700028153887),(1780,1445706064028385354),(1782,1053955570891857998),(1786,128657491050589),(1787,119857237172288),(1788,37783211989518006096617498),(1790,10551803340134145040398),(1793,579412158749192656499387793422),(1795,129204831371294),(1801,15435980864),(1803,113260167405646),(1805,14362312793),(1807,15436791932),(1810,128656685768782),(1811,14020579451587936239676),(1816,981886981669904411),(1819,5718887023599782453270),(1822,1053944575707963435),(1833,128658297241706),(1836,126458199769116),(1844,118209782218911),(1845,9664077871),(1849,4612167947022185652241),(1851,127005875372078),(1853,1585335794418778144),(1855,119856431865937),(1860,1294369),(1863,235851150385184),(1867,1661864000386097184),(1877,10469744704),(1878,126458200187035),(1888,120960977576123),(1890,1657384043480096815),(1899,837748699890663473),(1901,1414215499172503602),(1902,1040432130646196270),(1904,126456320933946),(1906,264946674421302480245042307086),(1907,1032512722968162813316231036954),(1911,12765561280206010277919),(1913,15435563063),(1914,37782879758955350617096239),(1916,11806749441829015871520),(1917,128658296979562),(1922,15237960914989107077151),(1940,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c42789491c4d 0x3405784af026a 0x4ac0718c3706b2 0x5f644a801a82cb) (w 0x19d41938d7f048e 0xc0c0b281331112 0x20fa0b2c7ff1086 0x4e400d8335109e)) (q (w 0x1ffc41c80e3186e 0x385c5b7417f9086 0x27cc4278d7d015e 0x65e025842f032e) (w 0x9a425789d90ba5 0x1e0c2cd81550b3a 0x210c21784ed1bda 0x18b40608130833b))) (q (q (w 0x6740cb801b1bb6 0x210c181816502fe 0x1ffc095842f0d4a 0x1fc042883d111a) (w 0x272007c003001e 0x7540f7407f89de 0x28cc506408584b6 0x13c40da84770096)) (q (w 0x79c38b856c813b 0x1b6407389548183 0xf6420987790aaa 0x39e3f484af01ea) (w 0x1de45cb855b03cd 0xeac07384ab0202 0x1fe4181809d0182 0x12405480850e76)))) (q (q (q (w 0x14143f187e90f66 0x12ec664408589e2 0x25cc2b1841306f2 0x94c31c81e5002e) (w 0xc0c22f805901ba 0xec17580da813b 0x6c0428b450c1e 0x1243fc80a9013a)) (q (w 0xc3f487e30f66 0x17dc2d7800f0a0a 0xee007800300fe 0xe4451680e30115) (w 0x2bc28b82bd0b4a 0x1fe21787d90dfa 0x2dc71b40858e66 0xa943ae808b945a))) (q (q (w 0x10bc050808508fe 0x38c1c140858246 0x22c3b8409d945a 0x10bc03f847f054a) (w 0x19fc37c8a7e8117 0x334451686d901c6 0x22c03f847f054a 0x3b6a045c42f07fe)) (q (w 0x1cbc1548a2d0bd6 0x16942e8833b0722 0x1bf428b82bd0b3a 0x286181842f0fb2) (w 0x284152809d0ec5 0x22c42183031bda 0x48c39984eb010a 0xec0078003085e))))) (q (q (q (q (w 0x38c05e80ee810b 0x1ecc3f7812b0952 0x19fc77c85ca8117 0x33444fd86d90a4e) (w 0x162c07580ef08ca 0x12ec25f808b082e 0x15746718715095e 0x1ecc3f784eb0872)) (q (w 0x26243f187f90606 0x22e3f480a90156 0xccc293836d1549 0x2fc232824113f6) (w 0x55420b80eb01de 0x1c5425784bb097e 0x183c21c855d19c6 0x1fe418187b30fde))) (q (q (w 0x333c00d80570fc6 0x1fa405480ab1312 0x11640dc409d8256 0x334438a86d904ae) (w 0x22c21c847f0aba 0x2624025809d09d6 0xc0c05487ef0156 0x16d43f187e90ff2)) (q (w 0x3c00180850156 0x48c61840858076 0x12e42c08b8a8117 0x39ec2ab409d95ee) (w 0x12d432340bf89ba 0x942060c4170ff2 0x36e23c847b0852 0x141403a848d0839)))) (q (q (q (w 0x39e03a85f681bb 0x3be2d780eb8092 0x3cc36c861f15d1 0x21ca07aca5509ba) (w 0x364407415581b2 0x232206cc8030e7a 0x59647883a507a6 0x1cf40bfc255038d)) (q (w 0x3a3c37a41979006 0x9540298c06833b 0x1cac06e41ad871a 0x6860d0801a8367) (w 0x6a0dbc23f0035 0x69c00d41b983e6 0x1a6034801a834f 0x6a0e0c23d0035))) (q (q (w 0x1bc00d406d80da 0x17e02f801a80df 0x6a0e9c1e90035 0x8a40d541d5933e) (w 0x78e4f4801a8357 0x1d3a0f3c2290941 0x1e0400d41e98452 0x7ce62a801a83d7)) (q (w 0x6a0facc690035 0x25b400d41f79976 0x7fe47e801a83f7 0x6a101cd370035) (w 0x255c00d420b9356 0x84e65c801a841f 0x6a10ec4e30035 0x15c400d422d89a6)))))) (q (q (q (q (q (w 0x8f65de801a8473 0x6a11fcba10035 0x18fc00d4243920a 0x9461148260848b) (w 0x6a12ac4230035 0x68c00d4115822a 0x95e1148bfc8347 0x6a12cc6250035)) (q (w 0x8a4132425d8546 0x11e023801a84c3 0x6a131c91b0035 0x259400d41e183c2) (w 0x20e041801a84cb 0x6a12fc25f0035 0x253c00d417b82f6 0x9ae4f5801a84cf))) (q (q (w 0x6a113c229044d 0x73400d40e581ca 0x316062801a839b 0x6a114c98d0035) (w 0xecc00d426f85de 0x44e089801a84e3 0x6a09cc1390035 0x1ac679401b80ce)) (q (w 0x9ce5628ca080cf 0x53a04ecaa30139 0x14243a5414f8ab6 0x1834025846e850f) (w 0xa46284873e8513 0x98627582610231 0xa4e3fd803b0f31 0xa4a14cc51708ed)))) (q (q (q (w 0x156c08f415982b2 0x102414d873e8547 0x208c40b83c708de 0x91627582448553) (w 0x1812155c0850ff5 0x13ac10e426184c2 0x98403185af055b 0x98615380630b5e)) (q (w 0x10c40c683450c35 0x140c786970502 0xc0c225418d89d6 0x5dc226418f8f5e) (w 0x1574187811e8503 0xa6c76b8150823f 0x1234145875d0096 0x1fec155807506ca))) (q (q (w 0xa9c77085b50156 0xd940ec80768517 0x32161c06f0573 0x200c3bd80fd81fa) (w 0x338c1d084af0986 0x1c2c33f84bc8593 0x1d7412d88a9059a 0xb2404685090e7a)) (q (w 0xa2c3cc82c30ffe 0x203c2ae87fb0b5e 0x16d405582611016 0x200a145c2a71dc2) (w 0x1d40b2847f02c6 0xaac2da80ab00ee 0x94c2d782a700c6 0x58e3fd828b101e))))) (q (q (q (q (w 0x1d41a2853704ad 0x3f4401425780ee 0x370c04684af096a 0x2ac12b87ff0c72) (w 0x58c3cc85b51dc2 0x16bc153880f0aba 0xa2c3fd82611016 0x100c29f83e681fb)) (q (w 0x8e01188a900a6 0xaa207ec2e501f9 0x1dc0b2875f016e 0x38c224875e82c7) (w 0x4403f800d08fe 0x9ca008c2a70e66 0x4440b8205096a 0x58c40988410632))) (q (q (w 0x18c023893b0f36 0x207c07e85af054e 0x1fe172882304c2 0x205c73d88a50a69) (w 0x1d40b2847f0ebe 0x71440b416380ee 0x210462583190022 0x18c49d812b02c6)) (q (w 0x3f4130882300fe 0xc62008c2a70b5e 0x2104095ce730522 0x443cd82571026) (w 0x3f415380631276 0x1fc4118261103e 0x45c3a8401185ca 0x9bc16680b70096)))) (q (q (q (w 0x1dc1b2877103b2 0x1fe15387af010a 0x24bc3a3839514c5 0x3d41fb84091cfe) (w 0x764137847f0096 0x1dc1b2807502ca 0x18c00885af010a 0x11c15385b50156)) (q (w 0x9bc0c540f581fa 0x18c2d7807702ca 0x11c15385b50156 0x674522411781fa) (w 0x1384050839508fe 0x12bc65387331192 0x322408b879f19c6 0x1fc18180f51a6a))) (q (q (w 0x18c00885af04c2 0x16d405580fd008e 0x12c0a84047854e 0xd943b887af03b2) (w 0x1fe153825700ee 0x110c103814d1b11 0x104c2af889f06f2 0x1f7c56081ef19a2)) (q (w 0x1b64385807f1086 0x1f1c4358e3d087a 0x141413080fd10ee 0x11c008825300c6) (w 0x2162050c5b50156 0x1db43d581650a6a 0x3d6153825700ee 0x12ec6fa80c70655))))))) (q (q (q (q (q (q (w 0xfe40398ba506f2 0x34d41ff8cd10826 0x3d4042883f0fbe 0x22244bb89a31216) (w 0x19d433d867d10c6 0x2ac0508ab91dea 0x3f42d782530b6a 0x18c13080470022)) (q (w 0x1bbc576401185ca 0x11e3d788430ea2 0x18e43b80230ea1 0x24a039c3610419) (w 0x11643f540a18022 0x215c45184b510f2 0x21cc181855d000a 0x2dda063c81d1012))) (q (q (w 0x31c14d874b115a 0x202440e88730f52 0x31e1058d4f0b56 0x215c133809d000d) (w 0x16ac064880910e6 0x358406380051096 0x39ec069875a818f 0x15bc33b86cf14fa)) (q (w 0x30c409187ed0512 0x1fe41818797018e 0x3d600887e50fc6 0x91c12f81c70e79) (w 0x45e0bd81a281fb 0x202c40780fd1005 0x31bc488879081fb 0x12bc0b88124829b)))) (q (q (q (w 0xe5401b802d173e 0x10541eb812882c7 0x22141f887d3135a 0x1d44204814d02c6) (w 0x205a094c82310ba 0x53640f873f038e 0x58e42c85a90e8d 0x27bc1e083750645)) (q (w 0xd4c5d286fb0fd6 0x58c25a80f30982 0x19ec48e89491346 0x2ae418186750cee) (w 0x62c1f08129029a 0x91c090825f01fa 0x13b40028871022e 0x1b407a80c70416))) (q (q (w 0x5ca07ec0a101eb 0x238c0a08267022a 0x295a08ac06f0192 0x165c0b985a50996) (w 0x97c3fb81a90576 0xb41d481fb0242 0x3ab410781170072 0x13b443881151182)) (q (w 0x1bc07e80050416 0x2ae2016c0c701ea 0x3bc01640c7842e 0x13c45fb85f681eb) (w 0x3d403680a281fb 0x3d40d380fd005a 0x2b6c33440f5805a 0xbac2528707072a))))) (q (q (q (q (w 0x1384134808f0ef2 0x169421682750b2e 0x23e3f787b30682 0x4439d84090051) (w 0x1fb4047801a8053 0xa6c15c80ab067a 0x1f943fc83030052 0x3d412287f50fc6)) (q (w 0x441dc8011005a 0x203c00488028037 0x9c4066835e8053 0x23e036802d0036) (w 0x5cc0568121024d 0x2044d680130fa6 0x8a41218aff0056 0x1bc13587f71ab6))) (q (q (w 0xb400d81a7011e 0x3240f4401385ca 0xb65d880ba8037 0x19dc091856f0fd9) (w 0x1fe41818ab91862 0x1e5c06a87e31ac2 0x4c00887e504a6 0x206113818c80df)) (q (w 0x44009806f01d6 0xcd400887f880df 0x1f8c3f2806f0fea 0x4c00880d50fde) (w 0x21cc25a80c680df 0xf342d5825310ae 0x384c64f801309de 0xfbc398408f9a96)))) (q (q (q (w 0x2b61da86db13c2 0x11e4063c5270579 0xfdc2d2842b18e2 0xa9444283f1041a) (w 0x11c436c80d881ab 0x94c402804b00c2 0x1cf2075c0130ff6 0x3541fb840b0016)) (q (w 0x1ed41da80eb07e2 0x4c3fd8253100a 0x144078803096a 0x20243cc85b10156) (w 0x5e4228400b811e 0x1cfc1b980f5854a 0x11bc057846d1b3e 0x81440b8079026e))) (q (q (w 0x3f6009879b1046 0x10ac1aa80c701e9 0x8341fb84150b4a 0x94c152888507e2) (w 0x53c3a340c78026 0x31c01880610aaa 0x217455c867b1346 0x4560098253076a)) (q (w 0xbf417f81af0bc9 0x29fc46987b106fa 0x2bc15b82bd0ee2 0xa342d2842b01ea) (w 0x8341fb84150966 0xa9444283f101aa 0x1f1c079801304a6 0x156c0a940d590d6)))))) (q (q (q (q (q (w 0xc403085550ea2 0x3cc1da801301aa 0x4540c08005022a 0x1e40098253000a) (w 0x1bc005800501fa 0x18406340d5811e 0xed406a818b0f5e 0x23c00280fd00f2)) (q (w 0x17f42aa40c78016 0xd141b983ef0ea2 0x29c11940d5874e 0x18ac2aa89330ab6) (w 0x11c446c81db0e16 0x217406a804b1ada 0xe9c3d7887310d6 0x76c07040a784a6))) (q (q (w 0xdcc1f787470aaa 0xb8206ac3a7068a 0x76c28685550ab6 0x35402589cd12e6) (w 0xc0c1d3856f10ae 0x2ae433a889f0cee 0x1841b940d584a6 0x4c05380d50316)) (q (w 0x23c005800501fa 0xfdc0e2400b818e 0x6cc1b2804b0a9a 0x208c40b876f00ee) (w 0x1400587fb0f36 0x2ac07581b2811f 0x1400587990b5a 0xbec092808c814f)))) (q (q (q (w 0xbc0ab80af11fe 0x26fc0e183d702e2 0x12c03b83a70a9a 0x16b405581b306ca) (w 0x14005801304a6 0x9e41a940c7811e 0x1e8c3d782531a66 0x1404780a7018e)) (q (w 0x2c158800b0026 0x21ca005ce8900de 0x16ac46b408f866a 0x2c0098e131a9e) (w 0xce41278184814f 0x31e0cd89c9045e 0x25c77789211271 0x35640b87fb0132))) (q (q (w 0x189c04f89231271 0x1fec06a81310d82 0x10ea04fc817040a 0x297c26c8a6f0736) (w 0x25f448586ff0936 0x31c3278655113e 0x21e41838305013e 0x205c411855d096a)) (q (w 0x207440f816f040a 0x4c3fd87b71032 0x27e00580a7000a 0x81c28685111371) (w 0xa5c26c40d584a6 0x1014485894901c3 0x31c43848701080e 0x26424d40eb8aea))))) (q (q (q (q (w 0xce4444891d02da 0x38204cc055065a 0x386366872516e2 0x38444f80990715) (w 0x14342958529030a 0x57c187830b01d6 0x94c407855d096a 0x201440588091006)) (q (w 0xc8a07ac0130f6a 0x1bec2038405123a 0xc0c5d280f30cea 0x21dc6fa88591572) (w 0x12c420f8eee81fb 0x101c31382af12fa 0xdf40588ab50262 0x14340cc85e50ee2))) (q (q (w 0x35410380c70abe 0x94c0ef886b0f8e 0x19640d781aa818f 0x2bc04b82c70582) (w 0xb9c44988cf04d2 0x227c491862d0cea 0xbfc063864f0caa 0x21ac42e8bdd05fa)) (q (w 0x77c12980111c62 0x1bec42940978026 0x25c19a830309f6 0x23a04bc01304a6) (w 0x94c07e809710be 0x27c07a801307c2 0x1bc00580a7000a 0x25e19a87ae811f)))) (q (q (q (w 0x1e643d2879b0f56 0x4c005808f013f 0x4cc46889c8811f 0x2fdc0258205032a) (w 0x13c43b782b9000a 0x29e40f87fb0026 0xae4055833d1045 0x1440b80010096)) (q (w 0x443fd881f014e 0x23c28280130016 0x29e147811e8003 0x4d4057800502ad) (w 0x12c1c586550c5a 0x2ac5fb80dd032a 0x4c27885ad0eee 0x31e005808f0002))) (q (q (w 0x2ac0cb80610571 0x202c0028029101e 0xa6009808f0016 0xae4329847f0625) (w 0xcd206ec36500ea 0x3ce0798e3110a6 0xfd41fb80b90321 0xdc5308e1b0ee2)) (q (w 0x105c2188453024e 0x1ca01bc0410156 0x1061e583f3124e 0xfdc2a48a8d0b45) (w 0x1ce1fa83f3072a 0x1cc28d80cd0589 0x2ac037859909c2 0x1032020c0410b4a)))))))) (q (q (q (q (q (q (q (w 0x19a445589330cea 0xdc020826905ce 0xbfc38c8751095e 0x13c17d808d05fa) (w 0x21ac42e80ab0096 0x3744758bdd0f8e 0x3f40ef80f3162a 0x94c28283e10022)) (q (w 0x31c01480050026 0x27c005808f0002 0x21e2000c0130016 0x2e0ef855d096a) (w 0x212a000ce890001 0x358400080130036 0xa605080008037 0x155423c848d07dd))) (q (q (w 0x1ac0568591006a 0x3240e88a9d076a 0x4009802900ce 0xcd43fc401b8036) (w 0x1f943f187ef0fea 0xa600d80130022 0x14240718c010ef9 0x5fc064873f153a)) (q (w 0x142d888170156 0x1fec40f881d1046 0x6c01480010026 0x57425a815e806b) (w 0x1405588e31006 0x202440785b100d6 0x6c01480010026 0xb8c4558660806f)))) (q (q (q (w 0x744071815d04d2 0x1ac01a80c911c6 0x4c01480370002 0xc0c25a86f28053) (w 0xa47298e1f108a 0x6c0098037000a 0x3bc040401b806a 0x9b2014c01b0026)) (q (w 0x2ac1b280c9000a 0xa4000801b0b5a 0xa600d80290562 0x142404680ed0015) (w 0x208c40b817f0e7e 0x400287fb103e 0x57a005c0130052 0x65c25a8509011a))) (q (q (w 0x4c407880b1006 0xb7a01ac0050002 0x158433f893f005a 0x1d4426787590db2) (w 0x1dc459387910a12 0x217471e88771c36 0x1400887c710d6 0x401a801304a6)) (q (w 0x120459c8498805b 0xd4c203840508c2 0xcd442c8df5174a 0x19dc48e894908d6) (w 0xb41818ab90cea 0x4c1f08253006a 0xae400580ab000a 0x6c282800100d6))))) (q (q (q (q (w 0x252c0ad400b8052 0x6000800b028a 0x443f2803b0f2d 0x87c709400b8002) (w 0x31456540138016 0x12c4bb83e9069a 0x69c04d80a30cea 0xffc18185ab0f52)) (q (w 0xa4c007879f0f5e 0x4e009800b0002 0x1e5c00180850115 0xe00080110fca) (w 0x1a940da80510225 0x1e6c2d880ab085e 0x87c40e80011026 0x27ca00dc0130006))) (q (q (w 0x104c05786cd1e0a 0x1e440b84b5078e 0x204c41188410036 0x43fd821f0f36) (w 0x63a00dc0130006 0x1b640be825f0cfe 0x125c217845b0d4a 0x32fc000879f0f32)) (q (w 0x2e94123822c8053 0xffc01487a30316 0x3c3cc879f0f5e 0x6c00980030002) (w 0x6600c8c8c8027 0x1c75587211bf9 0x205c3b7879b0032 0x21046258823038a)))) (q (q (q (w 0x4c0ac879b1026 0x130c64740198002 0x1e8c4858413095e 0x1ebc55c8ba50cfa) (w 0x3c3cf83ff04a6 0x4c0ac800b0032 0x30c40b40198002 0x26240558823038a)) (q (w 0x1e6c40988411896 0x6400080130ff6 0x1e8c485845a8037 0x125c55c8ba50cfa) (w 0x32fc1ff82530f5e 0x6c00787990f3e 0x400980190006 0x660b08e128027))) (q (q (w 0x204c10280b3102d 0xc1422e401b8002 0xfc2f281350b42 0xdf40f283f88053) (w 0x5c4fd402d88fe 0x1d7c014802c802f 0x2334127824b002e 0x16ac3b788230aba)) (q (w 0x210400c8c4b1312 0x20643cd8813103e 0x4c149800b0f6e 0x39dc3d440198002) (w 0xc0c38a82470b56 0xffc14987af1912 0x4c00c800f0f3e 0x1eac04b800b0002)))))) (q (q (q (q (q (w 0xa4c00c800f0f4a 0x2e00080130016 0x10bc0da81010271 0x400781611026) (w 0x6ec28586a08033 0x2ac00c8817096a 0x207441183190b62 0x204c40f884102c2)) (q (w 0x4009800f0ff6 0x125a00cc00b0006 0x91c02f88bd0e1a 0x1c5439b84af194e) (w 0x32241818b7719c6 0x1e7c3d583ff0f5e 0x4c00c87990f36 0x6600580030002))) (q (q (w 0x262400d80c30155 0x204c40f88411896 0xc0008013001e 0x6404f80190016) (w 0x4404980038026 0x3e277821c8017 0x32400781a70ea5 0x3e2fb800b0006)) (q (w 0x4e064810704c9 0xc06480011122 0x172423c40198016 0x69c10181ff01d2) (w 0x2c00180c90032 0x3e2fb800f09e2 0x8da00cc74308a9 0x2d8c0ca873f095e)))) (q (q (q (w 0x238c3a9805d0096 0x26c200dc0c9020e 0x24fc3a98e6b1b82 0x104c3be86d90a12) (w 0x204c3fd84b5013a 0x4ac40f40298002 0x208c01488170036 0x3c3fd88131082)) (q (w 0x2c00180c90002 0x2d8c6be8dd28037 0xa608388e300ba 0x110c1e485cd04f9) (w 0x136c2bb8543021a 0x380c0b9897309ba 0x1d4c02e81951afa 0xa4207813d0926))) (q (q (w 0x12c052870b0db2 0xc064810711c6 0x2c000801b04a6 0x2945364029801e) (w 0x105c26a87fe805b 0x247448584790826 0x286c33a867d08fe 0x4637808d1afe)) (q (w 0xb403e403584a6 0xd34471804b046e 0x35f4328819501f2 0xd4088875304da) (w 0x32400d82530052 0xc0058001001e 0x39ac052400f8bee 0x6e064804b00ba))))) (q (q (q (q (w 0x443f280c904cd 0x4400987e48053 0x24743a240138006 0x27cc20984170d9a) (w 0x1df400988171bee 0x1fec00180c90052 0x1f940b080011026 0x58440e888d0022)) (q (w 0x27ca009c0110fca 0xb4c1094029885e 0xb606489f3082e 0x12d420986cd123a) (w 0x43ff880f1006 0xb42098836806f 0x31bc45b86c51216 0x84c133815d01c6))) (q (q (w 0xa401b80c90002 0x2c06480130002 0xd7a016c003001e 0x324016803780d2) (w 0x3962016c0030016 0x15745cb8b77050e 0x394c12380188077 0x1b6433f803b064e)) (q (w 0xc0c1ff80690c32 0x387c404883d0ed6 0x4c00180010b62 0xc32009c02d0156) (w 0xeec04182bd1432 0x7c413d85910b1a 0x7dc76e81d31a76 0x69c01b8c6300d2)))) (q (q (q (w 0x4016800b0026 0x1fb2009c00f0006 0x2a409182531752 0x400887e50fc6) (w 0x406480288033 0x2340d886ca8053 0x1cfc284877d01da 0x1b3c49f85eb035a)) (q (w 0x208c25a84130db2 0x204c40e8029102e 0x6400080030ff6 0x210a016c00f0026) (w 0x43ff8837174a 0x1b640aa8856806f 0xdc02980a50122 0xd40888d7d0ca2))) (q (q (w 0x32401682530052 0x4c00780030032 0xb661080298002 0xcaa01bc0010785) (w 0x334455d848308c6 0x18e433e85631216 0x7bc1818ab912ee 0x1f0442f8335174a)) (q (w 0xffc2d88e1f1012 0x2ac0168253006e 0x24d2014c0130052 0x3704772402d8192) (w 0xde03885091cd6 0x46440f802d102e 0x204c3f288410192 0xee00080110ff6))))))) (q (q (q (q (q (q (w 0x6600780190025 0x10641f83351085 0x13e00087ff1072 0x1a5406c8ba502c5) (w 0x29435686d90e16 0xd4088865100a6 0xb408c804f07fe 0xec12980190192)) (q (w 0xa400080130006 0x4ac4114019801e 0x3c001829d103e 0x204c3fd80290026) (w 0x442080110fca 0x204c01b87fa805b 0x12743be40358002 0x1b3439f891d0a12))) (q (q (w 0x12d41ca841315be 0x1ca443888230432 0x3c01a881f09d6 0x204c3fd80290026) (w 0x443f280011082 0xb440b40118006 0x11846f440118022 0x8641a98ab9072a)) (q (w 0x21c441b884300fa 0x104275829d0e52 0xa400087ff1072 0x94c00c80ab001e) (w 0x600580130022 0x200c25a8da91b85 0xb640784eb053a 0x1c2448586190eb9)))) (q (q (q (w 0x203c016880b0e36 0xa040f7402d87fe 0x94c3568977127e 0x118c1ad86be806b) (w 0x8641ca83e5069a 0xffc275872910e2 0x32cc3b48334806f 0x23201dc4851c36)) (q (w 0x35fc55c80630a12 0x1b4c33f893f1346 0x94c01d8cd10db2 0xc0168035006e) (w 0x4400580010a0a 0x4c01480190156 0xa847448001801e 0xfe41ed40018002))) (q (q (w 0x2e16d80008007 0x2007c3210001 0x42c000401183f2 0x6608480008027) (w 0x2014c1050001 0x3ec000402d81fe 0xde17b8000806b 0x9da01dc2f90001)) (q (w 0x9fc00040418016 0x1460dc8000809f 0x2029c3170001 0x192c000406383aa) (w 0x1a65b2800080cf 0x2035cb730001 0x1dd4000406f83ce 0x1ce0f5800080e3))))) (q (q (q (q (w 0x203cc00b065d 0xc24000408198fa 0x21663380008107 0x2045c34b0001) (w 0x1e34000408d9a2e 0x25e3c78000811f 0x204ec4670001 0x18c4000409f9a36)) (q (w 0x28e76080008143 0x2056c8ef0001 0x8f400040b38506 0x7e00f80008173) (w 0x2061c23f0001 0x3dc00040c5853e 0x3361c98000818f 0x2202dc05b0001))) (q (q (w 0xf4400040098016 0x37633c800081b3 0x2074c12d0001 0x88400040ed84aa) (w 0x3d60a5800081e7 0x207bc8e90001 0x290400040f98692 0x3f612e800081f7)) (q (w 0x207fc2630001 0x232c000410183c2 0x41e1128000820b 0x2084c8990001) (w 0x2ed4000410b82ce 0x4466298000821b 0x2005c00b0275 0x35c00041138b0e)))) (q (q (q (w 0x396072800081af 0x2087c10f0001 0x1ec00041158392 0x60a4800080f7) (w 0x20c08bc1e30325 0x47e06583588107 0x4866188d610026 0x49616b81a101e5)) (q (w 0xdc17d8d1110e5 0x21ec6a7878b0026 0x494062800f0b56 0x3e0908051000a) (w 0x484007804f01d9 0x80403c400f9d12 0x38c025810e80f3 0x30a076c131026a))) (q (q (w 0x2bc071812f07fa 0x4cc02580e4821f 0x1b6446180ed021e 0x357c1ff84b509b6) (w 0x8746188c291882 0x39600780ff1ac2 0x151c02b80f100f1 0x24744d78c7b14be)) (q (w 0x136c67186cd12ee 0xffc2ae839d096a 0x30a477d8c411abe 0x3c07f8c4301ca) (w 0x338419340579d12 0x18c04f82470d72 0x18e40e887300a2 0x71a03cc29b0141)))))) (q (q (q (q (q (w 0x35bc03c874b04b6 0x21cc40e84b500c6 0x4942d58d4f10ae 0x3ca031c4ef043a) (w 0x74c0e0819305aa 0xb94031409f824a 0x1262031c00f00ae 0x1b34599891d0b0a)) (q (w 0x12d46718413063e 0x215c439881d073a 0x3c2d5887b1a9e 0xb94277821d00c6) (w 0xc9c02581ec80c7 0x24043d188170266 0x1b64367867f1186 0x38c17d8c6f0826))) (q (q (w 0x23c06b8001000e 0x13c07487430186 0x31bc7738f2881cb 0x23c06b80e305f6) (w 0x19c20b8051015a 0xf8400780e509da 0x3a2402b806301d2 0x434041400f8202)) (q (w 0x1cfc06f881680af 0x16a031c81f1046 0x338c3f4405b805e 0x37e2033c7f50ff2) (w 0x16bc01e40838afa 0x1e8c0e38736807b 0x23e3d7871d0f56 0x17dc007803d00e9)))) (q (q (q (w 0x375402580a0807b 0x1fb43bc87e910fa 0x325c6a987f50ff2 0x86c0f940a18b5e) (w 0x874059805b1a02 0x28202dc05100e6 0x16c2788259005a 0x1cc009803d001e)) (q (w 0x30414c405b80a2 0x1fb43f480ab0b96 0x2142d785ad0092 0x286071821d01fa) (w 0x1fa425c8083028d 0x1fd43fc87ed0ef2 0xb405085af192e 0x38c01e801300b6))) (q (q (w 0xf6028800f00e6 0x16e03c829b022d 0x30f201ec2e50079 0xf7a004c9430012) (w 0x172c50c82a50af6 0xc3429981f50b1a 0x14c066856b0472 0x10440138033006e)) (q (w 0x15c01d806d00be 0x16445a24053801e 0x3c1428477041a 0x1b6c1064073854a) (w 0xf7c039851b06c6 0x19a039c00f0af6 0x12ac25780678b6a 0x31bc03340798156))))) (q (q (q (q (w 0x6dc03980ab00f2 0x14c18d8be10446 0x17c01980270822 0xbec01d82ad00da) (w 0x3c0288057006e 0xbc08b4027807a 0x15e01782b880a7 0x23c1fb80bd16dd)) (q (w 0x15c0098a6101f2 0x3c01e82ad00b6 0x15e028802701c6 0x18c26d83111261) (w 0x4c07c808f008e 0x38c12381d71afa 0xb4003805303e6 0x144013800f055a))) (q (q (w 0x1e172803d00ae 0x432004c0090155 0xc02013c00700a2 0x14642e5847f14ca) (w 0x3e404287f7048e 0x144009802f05da 0x169c038800f005a 0x9c04e80e3082e)) (q (w 0x1e744803d000e 0x30c05c808b17c1 0x13c408281fe804f 0x2b409281b7004e) (w 0x3cc16a81cd013e 0xbc003800f034e 0x69c07982d5039a 0x1e080800f000e)))) (q (q (q (w 0x3e0bb844d0f6d 0x19d4293889f0629 0x9e12988cf070a 0xbe1db80110aa9) (w 0xf642081030ebd 0x8d2023c3951809 0x1b243bc40518422 0x104c2618395095e)) (q (w 0x14e36c86ad188a 0x79426d84af0145 0x2bc2d680ab01b6 0x2a402988c31b6a) (w 0x14e00387e90092 0x15e12983110e29 0x2ac05481e509c9 0x12402987ed0b5a))) (q (q (w 0x1c66787e90ff2 0x39c2d787971ac2 0x1266b085af0092 0xbc01b822317e9) (w 0xbe03480130022 0x35d405782b50c45 0x205c27284b503ca 0x14e1ff80591046)) (q (w 0x36432a8c6f0239 0x6540d280110466 0x94c01382c701e6 0x1c02c83ff00a6) (w 0xbec0358cc080a7 0x126402385d480b7 0x19dc2bf891d1292 0x16c6bf86fb0cea))))))))) (q (q (q (q (q (q (q (w 0x204c623883700fa 0x4400380531086 0xb5c0d280f2808f 0x124017804680a7) (w 0x243427240478bee 0xbc06c87a300ca 0x1c02987af0022 0xbe023879f0092)) (q (w 0xbc023c4ef00f5 0x1b2401c80c4805f 0x13942578eab102e 0x5c23f81e50826) (w 0x1edc40f88410aba 0x117c02c85051046 0x242c20c88f2802f 0x195c32a80af0a4e))) (q (q (w 0x3cc0ca823311f2 0x1641ff8027058e 0x29c47b402784a6 0x5a02dc25312e6) (w 0x5e2fb8053004e 0x33242cf84bb0b9d 0x22e46d7805b080a 0x1b64385872f0fbe)) (q (w 0xe406c402788e2 0x173c2578e170956 0x210c009810b0afa 0x3c424d4013907e) (w 0xdf459b82410afe 0x4c41b80bf00fa 0x1cbc45c84050ec6 0x1b1c36c86f70e16)))) (q (q (q (w 0x3894013805500a6 0x311c41f82a71072 0x14143dd88431026 0x2ec0ed80d88027) (w 0x233c1858cc1061e 0x4c33f893f0136 0x20e40298505054e 0x311c40988430f76)) (q (w 0x1c0248017000e 0x15740134013805e 0x16ac3e0885f10e6 0x94c15380591a9e) (w 0x1240098e1310f6 0x292009c02f000e 0x2ea00bc8c3089e 0x24fc06288cf03b6))) (q (q (w 0xc2c18787730cfe 0x18e402b870b194e 0x1ebc2ae871b1b86 0x1e4c15386d100a6) (w 0xbc3d5879f0f4a 0x4c024879b04a6 0x4c64f8505000e 0x93420d80888027)) (q (w 0x19d436680030492 0x18f40cf8050804f 0x822017c24d088e 0x1b6433f802f059e) (w 0x25405a803f0006 0x9c44481331b6a 0x9e013889f00b2 0xbe25680390075))))) (q (q (q (q (w 0x1dc32980310099 0x11c00983650572 0x3b1201dc5ad0156 0x1cfa023c4f709f2) (w 0x11fc2938a9300c2 0x207403a82b9160a 0x1362d580070ede 0x6540ab80af11f1)) (q (w 0x146003800517ee 0x15740ca8c831d89 0x214442687bd00b6 0x94c00b870b00a2) (w 0x1342d585ad000e 0xae4055401789e2 0xec2d680170096 0x22e200bc0490026))) (q (q (w 0xdc57f83f70bba 0x1bcc17d86b9005a 0x134439855d096a 0x215c01d8d4f09e2) (w 0x4c2d58007000a 0x1840474017802e 0xec00b80050572 0x327c00b8d330026)) (q (w 0x50a009c2e5002e 0x4a00bc05d019e 0x22c0b9402d852a 0x238c734805d0062) (w 0x4c2d680ab00a6 0x2e745564037805a 0x238c00d86ad0db2 0x212c40e83ff0192)))) (q (q (q (w 0x1c2d5803710f6 0x4c014802d0026 0xb66b080ef0037 0x6c0098ae30bed) (w 0xb940098029005a 0x6e06581188027 0x4cc05780e301e9 0x4c07480071b6a)) (q (w 0x4c074800700b2 0xde01e8812805b 0x94c4cc85b5199d 0x187201dc0bd0156) (w 0x80414789a30546 0x23fc315817503b6 0x1646da8d8b0476 0x1c12985050026))) (q (q (w 0x1d8c16687e8807b 0xdc01d803d0093 0x2f40558cbf000e 0x6e74480130036) (w 0x31046ae81bf0005 0x242c33a82531852 0x11c62188cf0cfa 0x19ec44f89a3001e)) (q (w 0x6c61388cf0cea 0x242001ce89000e 0x1646f287f30152 0x3254024800704a6) (w 0x3a2400d8003184e 0x3dc00880448007 0x205a007c01309d6 0x16c440a845b09ca)))))) (q (q (q (q (q (w 0x207401688890d9a 0x4c00080e90f36 0x467448003001e 0xc6c11a81db01ad) (w 0x3dc0c48187032a 0x1c009806f012e 0xee17d80f68037 0x19d400d82c7064a)) (q (w 0xb431588891266 0x1c00980e900b2 0x1214021401b801e 0xf6003801301d2) (w 0x373c2578569194d 0x3a4003803d0f42 0x22ca01ec7550026 0xc6c12980d703b6))) (q (q (w 0x6240c3819505f6 0xb1c037809701ee 0x3a24008801b007a 0xc00780070026) (w 0x11fc37e88168007 0x2fcc26e8c7b069a 0x464208013000e 0x312c001881f1276)) (q (w 0x2224366862b0d52 0x204c3f2879b0bb2 0x6e74480070ebe 0x48c0548c5f0fd9) (w 0x94c32687f50ff2 0xf600380590026 0x47c03e8297017d 0x27dc6d780e3080a)))) (q (q (q (w 0x25244d1890b0262 0x19dc33d867d1112 0x311c7128c0b0cea 0x6c7448013000e) (w 0xc41f88431072 0xf43f48763016e 0xf600d8e890006 0x1b3416881dd0835)) (q (w 0x9c44489990476 0x333c3f4875b026a 0x10e42da87b30fde 0xf405580bd1286) (w 0x3a2400380030a0a 0xf461840278036 0x3a5c5604027804e 0xc3d780071912))) (q (q (w 0x1e5c166879f1d12 0x6e01387550036 0x8cc1638195012d 0x4c0038253119e) (w 0xc008881e804f 0x4c074800700b2 0x2224366862b0d52 0x9c00d8e89005a)) (q (w 0x4c074800700b2 0x222433a862b1266 0x4600d8e89005a 0x4400380371029) (w 0x24cc4448675004e 0x3a402c802d0c56 0x1c00d8e890026 0x322401d86388023))))) (q (q (q (q (w 0x400980e9000e 0x3a24008879b0026 0x452001c01b0006 0x6e77980118026) (w 0x12bc04082fb19c5 0x6431d800d0072 0x8ac4fb402785ca 0x26bc4d18c450a8e)) (q (w 0x139436686d312ee 0x15740138817073a 0x204c00988411046 0x6c40f82e5000e) (w 0x5a00dc7e50006 0x5e0ad8909006a 0xa00dc01b1275 0x9e009801b0212))) (q (q (w 0x3e00d800f183d 0xe467184af018d 0x44407d82a105f6 0x2082016c013009e) (w 0x138425a8b33151a 0x40168107102e 0xc009800f103e 0x2054242801b1026)) (q (w 0x232000c75f004e 0x13946af400f885e 0x35fc33e890b1882 0x1c17280dd05f6) (w 0xc00780110002 0x3e0088c290026 0x3e00780111861 0xd1c2d28abf1b9d)))) (q (q (q (w 0xe3c516820d095e 0x10bc31d8015001a 0xb9400980070032 0x142401181bc8023) (w 0x227c4bb89a31216 0x19ec33e8df518de 0xb944678dcf0cea 0x2acc31c401587fe)) (q (w 0x1fd43fc86850aba 0xb3416887b30fde 0x4c172845f000e 0x1db40e587668037) (w 0x4400a801b0ee2 0x3c28282e5000e 0x16ea008c0030002 0x27dc6be85091c2e))) (q (q (w 0x19dc33d89491346 0x1fa4421883f1816 0x3c00180110ec6 0x1c000825305ca) (w 0x20408d813e8023 0x28b401c80330042 0x64217863b001a 0x541668d5c801b)) (q (w 0x1aac049800d1852 0x1c00080030022 0x1fe2006c013001e 0xb344d187f513ee) (w 0x121430c80430da6 0x1acc6d083ff04a6 0xc00680ab002e 0x3600780070002))))))) (q (q (q (q (q (w 0x21a007c2870d71 0xf4c0c48251004a 0x5cc268831b067e 0x31c09f842d0236) (w 0xe4018802b005e 0x6408880fb042a 0x340278003000e 0x31bc6e740118026)) (q (w 0x3d415f8035058e 0x3a402780070192 0x2f0c2e540158026 0x64c28c85a70d4a) (w 0x41c69d8053012e 0x7c05684ed042a 0x5408380f70052 0x3402780010006))) (q (q (w 0xc15080110026 0xf840748c268003 0x3600980010007 0x208c05b86ed0269) (w 0x1e6c3af87e5102e 0x560fe8e7a8023 0x5443b487570ece 0x1dc0b2800700fe)) (q (w 0x11fc15c804b0026 0x543fc401780ea 0x5c3d987ef0fda 0x5941f080e9000e) (w 0xae4025801300ee 0x2d7200ac07508fe 0x543aa8797194e 0x12c23f801104a6)))) (q (q (q (w 0x1dc15c807502ca 0x41f080e9000e 0x1400040118026 0x3a40088009002b) (w 0x26009800107c2 0x10ac645400d801a 0x461b982a508a2 0x5446c7804b0e96)) (q (w 0x357400385b3059a 0x5e00983e101d2 0x266439d804b0021 0xf8407480071b1e) (w 0x2dc40b440198026 0x744448ab30db2 0x6e129813511fe 0x1c0258011144d))) (q (q (w 0x4600983e101d2 0x1fbc00c82d10036 0x35746af80170f66 0x4c1f080e91882) (w 0x8c200bc00704a6 0x227c76286490016 0x34433a850d065a 0x2e129832911ee)) (q (w 0x1c2c00580d31cf5 0x1fcc008801d0db2 0x2d405b87b30fde 0x5c30f8c411aba) (w 0x14e400a83e101d2 0x3400982530002 0x3a470380070012 0x2e009800107c2))))) (q (q (q (q (w 0x14bc15981830081 0x197437483771b12 0x5b44fb8ec501e2 0x222432f89a30262) (w 0x302c3e086750cf6 0x4c05b85b3059a 0x462ae800704a6 0x291418584950de5)) (q (w 0x774283852b030a 0x4c40b680d51d8a 0x222444f89af1346 0x5e2ae86750cf6) (w 0x3ac04c852901c1 0xc3c0c284b50036 0xca419382d1059e 0x1c1298013002e))) (q (q (w 0x5e3f787b30aba 0x4bc18584bb0e09 0xef44da8211055e 0x141c286852b007e) (w 0x3544fb8ec50a52 0x24744d789491346 0x19d433b867b113e 0x2d42ae82530652)) (q (w 0x141c76240198162 0x227c4f686ff0a8a 0xb3c10880d50c9e 0x2d4058801905a2) (w 0x1ecc3f787f3002e 0x35746af855d0022 0xf840748efb1882 0x310c00380130002)))) (q (q (q (w 0x3a40068c310016 0x24009800107c2 0x1812004ce89002a 0x24049800704ae) (w 0x4c00083e101d2 0x156c1fb885a8017 0x252448585d509b6 0x5ac33b867d001e)) (q (w 0x16cc25a82cd1816 0x146af8c411aba 0x3a400380931de6 0x2c004800107c2) (w 0x4c00140058026 0x1bca001c0010016 0x31040e384b5001e 0x546af80051df6))) (q (q (w 0x241f080e904a6 0xc00580130002 0x1bca006c5b3000e 0x73c25a81131702) (w 0x357c0028efb1882 0xf840748253002a 0x2c00980010012 0xb9400680070006)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h56 h59 h69 h76 h95 h97 h124 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539076 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1081 18),(R u48 Z2020 48),Z3378⟩,⟨Z399,(R (R Z1282 u73 73) u81 81),(R u48 Z2224 48),Z3620⟩,⟨(R u69 Z653 69),Z1503,(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u18 Z890 18),(R u98 Z1826 98),(R u59 Z2916 59),Z3949⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4076 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1119 82),Z2076,Z3456⟩,⟨Z429,(R u82 Z1325 82),Z2307,Z3668⟩,⟨Z719,Z1623,(R Z2644 u123 123),Z3866⟩,⟨Z948,(R Z1875 u5 5),Z2972,Z3970⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4111,(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2126 34),Z3505⟩,⟨Z529,(R Z1391 u123 123),(R u48 Z2344 48),Z3735⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1736 98),Z2719,Z3904⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R u124 Z3113 124),Z4005⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4142,(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1230 u96 96) u120 120),(R u59 Z2173 59),Z3579⟩,⟨Z591,(R (R Z1469 u31 31) u61 61),Z2488,Z3774⟩,⟨(R u48 Z792 48),Z1778,(R u56 Z2757 56),(R Z3926 u76 76)⟩,⟨(R Z1044 u5 5),Z1958,Z3325,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1088 18),(R u56 (R u48 Z2031 48) 56),Z3397⟩,⟨Z403,(R u18 Z1290 18),(R u48 Z2241 48),Z3637⟩,⟨Z660,Z1510,Z2598,Z3831⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u59 Z2928 59),Z3954⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4083,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1129,Z2091,Z3463⟩,⟨(R Z483 u2 2),(R u59 Z1345 59),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z723,(R (R Z1631 u31 31) u64 64),(R u56 Z2653 56),Z3875⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1882 69),(R Z3016 u126 126),Z3975⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,Z1184,(R u34 Z2135 34),Z3524⟩,⟨Z557,Z1395,Z2364,Z3745⟩,⟨Z779,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R u124 Z3117 124),Z4017⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4148,(R u69 Z340 69),(R u69 Z340 69)⟩,Z1235,(R u59 Z2186 59),Z3594⟩,⟨Z622,Z1478,Z2513,Z3799⟩,⟨(R u48 Z796 48),(R (R Z1795 u67 67) u97 97),Z2789,(R Z3932 u76 76)⟩,⟨(R u69 Z1052 69),(R (R Z1983 u47 47) u55 55),Z3337,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4065 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),(R (R Z2061 u112 112) u120 120),Z3420⟩,⟨(R u1 Z411 1),(R u18 Z1302 18),(R (R Z2271 u76 76) u112 112),Z3644⟩,⟨Z681,Z1516,(R u59 Z2609 59),Z3849⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2958,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4097,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3488⟩,⟨Z513,(R u59 Z1361 59),(R u48 Z2330 48),Z3703⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u124 Z2681 124),Z3881⟩,⟨(R u18 Z971 18),Z1892,(R u63 (R u59 Z3035 59) 63),Z3981⟩⟩,⟨⟨⟨Z309,(R Z4123 u126 126),Z309,Z309⟩,Z1190,(R u98 Z2151 98),Z3539⟩,⟨Z574,Z1411,(R (R Z2381 u112 112) u126 126),Z3760⟩,⟨Z783,Z1752,(R (R Z2747 u119 119) u125 125),(R Z3917 u126 126)⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64),Z4022⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4155,(R Z351 u67 67),(R Z351 u67 67)⟩,Z1248,Z2200,Z3604⟩,⟨Z631,(R Z1494 u95 95),(R (R Z2539 u81 81) u97 97),Z3805⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u34 Z1802 34),(R u56 Z2878 56),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u69 Z1059 69),(R (R Z2008 u111 111) u119 119),Z3351,Z4043⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4071 u96 96),Z113,Z113⟩,(R u82 Z1109 82),Z2065,Z3434⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3654⟩,⟨Z707,(R (R Z1548 u96 96) u126 126),Z2624,Z3855⟩,⟨Z924,Z1855,(R Z2962 u123 123),Z3965⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4106,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1158,Z2117,Z3495⟩,⟨Z519,Z1375,Z2339,Z3721⟩,⟨Z752,(R u34 Z1719 34),Z2700,Z3900⟩,⟨(R u18 Z981 18),(R Z1899 u97 97),(R u128 (R u124 Z3108 124) 128),Z3989⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,(R u56 Z1200 56),(R u98 Z2160 98),Z3553⟩,⟨Z586,(R (R Z1441 u76 76) u96 96),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3764⟩,⟨(R u48 Z787 48),Z1768,(R (R Z2752 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨Z1021,(R u98 Z1948 98),Z3318,Z4027⟩⟩,⟨⟨⟨Z379,(R Z4166 u126 126),Z379,Z379⟩,Z1262,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨(R u69 Z646 69),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3944⟩,⟨(R u69 Z1069 69),(R u48 Z2013 48),Z3359,(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4055,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1082 18),(R u56 Z2021 56),Z3380⟩,⟨Z400,(R (R Z1285 u73 73) u81 81),(R u48 Z2228 48),Z3632⟩,⟨Z654,Z1504,(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2922,Z3950⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R Z4078 u96 96) u126 126),(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,(R u82 Z1120 82),Z2077,Z3458⟩,⟨Z462,(R u82 Z1328 82),Z2311,Z3670⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z950,(R Z1877 u5 5),(R Z2989 u60 60),Z3971⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4113 u126 126),(R u69 Z276 69),(R u69 Z276 69)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3517⟩,⟨Z530,(R (R Z1392 u95 95) u123 123),(R u48 Z2345 48),Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u18 Z986 18),(R u34 Z1916 34),(R u128 (R u124 Z3114 124) 128),Z4007⟩⟩,⟨⟨⟨Z334,Z4143,Z334,Z334⟩,(R (R Z1232 u96 96) u120 120),(R u59 Z2178 59),Z3582⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2499,Z3784⟩,⟨(R u48 Z793 48),Z1780,(R u56 Z2767 56),(R Z3928 u76 76)⟩,⟨(R Z1046 u5 5),Z1971,Z3327,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1089 18),Z2041,Z3399⟩,⟨Z404,(R u18 Z1293 18),(R Z2247 u60 60),Z3639⟩,⟨(R u69 Z664 69),Z1513,(R u59 Z2602 59),Z3832⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2946,Z3955⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4088,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1132,Z2093,Z3464⟩,⟨(R Z484 u2 2),(R u59 Z1350 59),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u56 Z2654 56),Z3877⟩,⟨(R (R Z966 u67 67) u81 81),Z1886,(R u63 (R u59 Z3029 59) 63),Z3976⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R u56 Z1186 56),(R u34 Z2137 34),Z3525⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z1399,(R (R Z2376 u112 112) u126 126),Z3756⟩,⟨Z780,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z3912⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R u124 (R Z3121 u123 123) 124),Z4018⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4151 u126 126),(R u69 Z341 69),(R u69 Z341 69)⟩,Z1236,(R u59 Z2190 59),Z3595⟩,⟨Z624,Z1479,Z2525,Z3800⟩,⟨(R u48 Z797 48),(R (R Z1796 u67 67) u97 97),(R (R Z2801 u120 120) u126 126),(R Z3934 u76 76)⟩,⟨Z1053,(R (R Z1984 u47 47) u55 55),Z3339,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4067 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R (R Z2062 u112 112) u120 120),Z3424⟩,⟨(R u1 Z415 1),(R u18 Z1303 18),Z2276,Z3647⟩,⟨Z694,Z1525,(R u59 Z2614 59),Z3850⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4101 u126 126),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3489⟩,⟨Z516,(R Z1362 u31 31),(R u48 Z2331 48),Z3706⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1714 34),(R u124 Z2682 124),(R Z3895 u76 76)⟩,⟨(R u18 Z972 18),(R u69 Z1893 69),(R u63 (R u59 Z3036 59) 63),Z3983⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,(R u56 Z1191 56),(R u98 Z2152 98),Z3540⟩,⟨Z575,(R Z1418 u60 60),(R u48 Z2450 48),Z3761⟩,⟨(R u48 Z784 48),Z1753,(R (R Z2748 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨Z353,(R Z4157 u126 126),Z353,Z353⟩,Z1254,Z2205,Z3613⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2541,Z3806⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u34 Z1803 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3940⟩,⟨(R u69 Z1063 69),(R (R Z2009 u111 111) u119 119),Z3352,Z4044⟩⟩⟩,⟨⟨⟨⟨Z150,(R Z4072 u96 96),Z150,Z150⟩,(R u82 Z1113 82),Z2068,Z3439⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3661⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),Z2636,Z3856⟩,⟨Z936,Z1860,(R (R Z2964 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4107,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1161,(R u34 Z2119 34),Z3496⟩,⟨Z521,Z1381,(R u48 Z2341 48),Z3724⟩,⟨(R Z772 u111 111),(R u34 Z1720 34),Z2706,Z3901⟩,⟨(R u18 Z982 18),Z1905,(R u128 (R u124 Z3109 124) 128),Z3993⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4130,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u56 Z1202 56),(R u98 Z2161 98),Z3559⟩,⟨Z587,Z1447,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3765⟩,⟨Z789,Z1769,Z2753,(R Z3923 u76 76)⟩,⟨Z1023,(R u98 Z1949 98),Z3319,Z4028⟩⟩,⟨⟨Z384,Z1265,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z647,Z1500,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),Z2912,Z3945⟩,⟨(R Z1071 u81 81),(R u56 Z2014 56),Z3372,(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4057,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1083 18),(R u56 (R u48 Z2025 48) 56),Z3388⟩,⟨Z401,(R (R Z1286 u73 73) u81 81),(R u48 Z2230 48),Z3633⟩,⟨(R u69 Z658 69),Z1507,Z2594,Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u59 Z2926 59),Z3951⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4079,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R u82 Z1121 82),Z2083,Z3460⟩,⟨Z463,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z952,Z1880,(R u124 Z2994 124),Z3973⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4114,(R u69 Z277 69),(R u69 Z277 69)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3519⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),Z2354,Z3739⟩,⟨Z777,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R u128 (R u124 Z3115 124) 128),Z4011⟩⟩,⟨⟨⟨Z335,Z4144,Z335,Z335⟩,(R (R Z1233 u96 96) u120 120),(R u59 Z2180 59),Z3589⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),Z2511,Z3793⟩,⟨Z794,Z1789,(R u56 Z2768 56),(R Z3929 u76 76)⟩,⟨(R Z1048 u5 5),(R (R Z1979 u47 47) u55 55),Z3328,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1093 18),Z2044,Z3405⟩,⟨Z405,(R u18 Z1297 18),(R u124 Z2252 124),Z3641⟩,⟨Z671,Z1514,(R u59 Z2603 59),Z3847⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2947,Z3956⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4091,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1135,Z2096,Z3465⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u59 Z1351 59),(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),(R u56 Z2666 56),Z3878⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1887 69),(R u63 (R u59 Z3030 59) 63),Z3978⟩⟩,⟨⟨⟨Z306,Z4119,Z306,Z306⟩,Z1187,(R u98 Z2145 98),Z3536⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z1400,(R (R Z2378 u112 112) u126 126),Z3758⟩,⟨(R u48 Z781 48),Z1746,Z2733,Z3913⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z3197,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4152 u126 126),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1242,(R Z2192 u47 47),Z3596⟩,⟨Z628,Z1481,(R (R Z2537 u81 81) u97 97),Z3801⟩,⟨Z805,Z1799,(R (R Z2805 u120 120) u126 126),(R Z3935 u76 76)⟩,⟨(R u69 Z1057 69),(R (R Z2005 u111 111) u119 119),Z3341,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4068 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R (R Z2063 u112 112) u120 120),Z3427⟩,⟨(R u1 Z417 1),(R u18 Z1305 18),Z2285,Z3649⟩,⟨Z695,Z1532,(R Z2617 u55 55),Z3852⟩,⟨Z917,Z1852,(R (R Z2960 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4103,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3491⟩,⟨Z517,Z1369,(R u48 Z2332 48),Z3716⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1715 34),(R u124 Z2693 124),Z3896⟩,⟨(R u18 Z973 18),(R u69 Z1894 69),(R u63 (R u59 Z3037 59) 63),Z3985⟩⟩,⟨⟨⟨Z317,Z4126,Z317,Z317⟩,(R u56 Z1192 56),(R u98 Z2154 98),Z3542⟩,⟨Z581,(R u124 Z1424 124),(R u48 Z2453 48),Z3762⟩,⟨Z785,Z1764,(R (R Z2750 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z4024⟩⟩,⟨⟨⟨Z377,Z4159,Z377,Z377⟩,Z1259,Z2211,Z3614⟩,⟨Z637,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3941⟩,⟨Z1064,(R (R Z2010 u111 111) u119 119),Z3353,Z4045⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4073 u96 96),Z159,Z159⟩,(R u82 Z1114 82),Z2070,Z3446⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3663⟩,⟨Z717,Z1617,(R (R Z2641 u119 119) u123 123),Z3857⟩,⟨Z938,Z1866,Z2965,Z3967⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,Z1167,(R u34 Z2122 34),Z3498⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),(R u48 Z2342 48),Z3726⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2707,Z3902⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u128 (R u124 Z3110 124) 128),Z3995⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4132 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1211,(R u98 Z2163 98),Z3560⟩,⟨Z588,Z1453,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3767⟩,⟨(R u48 Z790 48),Z1770,(R u56 Z2755 56),(R Z3924 u76 76)⟩,⟨Z1027,(R u98 Z1950 98),Z3321,Z4029⟩⟩,⟨⟨Z387,Z1268,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z648,Z1501,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 Z886 18),(R u34 Z1815 34),(R u59 Z2914 59),(R Z3946 u96 96)⟩,⟨Z1076,(R u48 Z2016 48),Z3373,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4058,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1087 18),(R u56 (R u48 Z2028 48) 56),Z3395⟩,⟨Z402,Z1288,(R u48 Z2236 48),Z3635⟩,⟨(R u69 Z659 69),Z1509,(R u59 Z2596 59),Z3830⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u59 Z2927 59),Z3953⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4081,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1126,Z2088,Z3462⟩,⟨Z475,Z1341,(R Z2324 u111 111),Z3682⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),Z2647,Z3874⟩,⟨Z961,Z1881,(R u124 Z2995 124),Z3974⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4116,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1182,(R u34 Z2132 34),Z3521⟩,⟨Z536,Z1394,Z2362,Z3741⟩,⟨Z778,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R u128 (R u124 Z3116 124) 128),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z336,Z4147,Z336,Z336⟩,(R (R Z1234 u96 96) u120 120),(R u59 Z2184 59),Z3591⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),Z2512,Z3794⟩,⟨(R u48 Z795 48),(R (R Z1794 u67 67) u97 97),Z2778,(R Z3930 u76 76)⟩,⟨Z1051,(R (R Z1982 u47 47) u55 55),Z3335,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4064 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R (R Z2058 u112 112) u120 120),Z3417⟩,⟨(R u1 Z408 1),(R u18 Z1299 18),(R u124 Z2257 124),Z3642⟩,⟨Z680,Z1515,(R u59 Z2608 59),Z3848⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2948,Z3958⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4093,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3467⟩,⟨Z512,(R u59 Z1356 59),Z2329,Z3697⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R Z2671 u60 60),Z3879⟩,⟨Z970,(R u69 Z1888 69),(R u63 (R u59 Z3031 59) 63),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z308,Z4121,Z308,Z308⟩,(R u56 Z1189 56),(R u98 Z2148 98),Z3538⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z1406,(R (R Z2379 u112 112) u126 126),Z3759⟩,⟨Z782,Z1751,Z2745,Z3915⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨Z346,Z4153,Z346,Z346⟩,Z1247,Z2198,Z3602⟩,⟨Z630,Z1490,(R (R Z2538 u81 81) u97 97),Z3803⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u34 Z1801 34),(R u56 Z2875 56),(R Z3937 u76 76)⟩,⟨Z1058,(R Z2006 u111 111),Z3343,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4069 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),Z2064,Z3432⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),Z2294,Z3651⟩,⟨Z701,Z1534,Z2623,Z3854⟩,⟨Z922,Z1854,(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4104,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1156,(R (R Z2116 u73 73) u97 97),Z3493⟩,⟨Z518,Z1370,(R u48 Z2333 48),Z3719⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1716 34),(R Z2696 u120 120),Z3897⟩,⟨(R u18 Z974 18),(R u69 Z1898 69),(R (R u59 Z3042 59) u60 60),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,(R u56 Z1197 56),(R u98 Z2157 98),Z3543⟩,⟨Z585,(R u124 Z1429 124),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3763⟩,⟨(R u48 Z786 48),Z1765,(R Z2751 u125 125),(R Z3920 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z3317,Z4026⟩⟩,⟨⟨⟨Z378,(R Z4161 u126 126),Z378,Z378⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨(R Z643 u5 5),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3943⟩,⟨(R u69 Z1065 69),Z2011,Z3357,Z4047⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4074 u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1115 82),Z2071,Z3451⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3665⟩,⟨Z718,Z1620,(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z941,(R Z1874 u5 5),Z2971,Z3969⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4109,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3500⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),(R u48 Z2343 48),Z3733⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1735 98),Z2710,(R Z3903 u96 96)⟩,⟨(R u18 Z984 18),(R u34 Z1910 34),(R u124 Z3111 124),Z3997⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4141,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1214,Z2170,Z3572⟩,⟨Z590,Z1455,(R (R u48 Z2461 48) u64 64),Z3773⟩,⟨Z791,Z1777,(R u56 Z2756 56),(R (R Z3925 u76 76) u96 96)⟩,⟨Z1038,Z1955,Z3323,Z4031⟩⟩,⟨⟨Z395,Z1274,Z2223,Z3619⟩,⟨(R u69 Z652 69),Z1502,(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u18 Z887 18),Z1824,(R u59 Z2915 59),Z3947⟩,⟨(R u18 Z1077 18),(R u56 (R u48 Z2019 48) 56),Z3375,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
