import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 3288719405) (lf 1761367) (lf 3309861)) (node (lf 30238650343447) (lf 35737953558553) (lf 14832853197) (lf 113259898847256)) (node (lf 1302559) (lf 1679561) (lf 128108407095464) (lf 12214362166)) (node (lf 127005875364007) (lf 13758980237) (lf 13724918087123332661300) (lf 16241279077))) (node (node (lf 13490135177) (lf 63225610018867) (lf 118211594469526) (lf 3162439)) (node (lf 963870386419859607) (lf 67624059232283) (lf 6241853521) (lf 119857237147676)) (node (lf 35736342749213) (lf 13893181639) (lf 129207784521898) (lf 15369453626)) (node (lf 15637881001) (lf 114363102445710) (lf 66528440295481) (lf 15637881001))) (node (node (lf 43433863667727) (lf 3825639445) (lf 119311374647448) (lf 3244397)) (node (lf 32437673631771) (lf 35738222026781) (lf 1876069) (lf 10604027934)) (node (lf 4362346513) (lf 14027399367) (lf 7449927759) (lf 14362001475)) (node (lf 7315234859) (lf 1728595) (lf 2007277) (lf 7315234859))) (node (node (lf 114910844559501) (lf 4353710855362368028694) (lf 121510733373595) (lf 9664200720)) (node (lf 51131384569877) (lf 4228341815) (lf 128108608643271) (lf 983075)) (node (lf 1482925) (lf 129206509478091) (lf 67627683307571) (lf 14362124374)) (node (lf 26941189316623) (lf 7852433491) (lf 778303) (lf 26941189316623)))) (node (node (node (lf 1368201) (lf 4362477615) (lf 4353854988144777773078) (lf 3162411)) (node (lf 47830836371475) (lf 66524816023605) (lf 14832738461) (lf 126454038577176)) (node (lf 88521357615247) (lf 1876173) (lf 67627280850987) (lf 12214640694)) (node (lf 1384489) (lf 15906611405) (lf 1103514964915290292) (lf 128658296356966))) (node (node (lf 5033287691) (lf 102816619602099) (lf 5973401673) (lf 3342667)) (node (lf 3246879176145877778440) (lf 103916399648939) (lf 51683221176352) (lf 128653330300956)) (node (lf 2214846489) (lf 127008023109831) (lf 13429720636300764741676) (lf 12483231802)) (node (lf 32438747504683) (lf 663631) (lf 545000433883349080) (lf 32438747504683))) (node (node (lf 96217938927759) (lf 12685058227) (lf 51133398278219) (lf 3252619)) (node (lf 32437673615371) (lf 103916399665309) (lf 958565) (lf 133051511095326)) (node (lf 88521223381137) (lf 14564335817) (lf 7449944113) (lf 15704342595)) (node (lf 7315365933) (lf 102158438020455122562727954) (lf 1941693) (lf 7315365933))) (node (node (lf 7674638247921714299016) (lf 101717107859607) (lf 120960977551514) (lf 15369109520)) (node (lf 103914654638235) (lf 4228309023) (lf 1044962122311188646) (lf 11677491246)) (node (lf 1368103) (lf 128656686547147) (lf 134706483716307) (lf 133055269191766)) (node (lf 4058562945234340462606) (lf 7852499029) (lf 3227907) (lf 4058562945234340462606)))) (node (node (node (lf 1630351) (lf 4362477585) (lf 119311441748119) (lf 3277117)) (node (lf 118208171548823) (lf 101717107875993) (lf 778319) (lf 86871887822876)) (node (lf 720663361889681550) (lf 47834058006599) (lf 4501501009324950503466) (lf 133053121708086)) (node (lf 7046832169) (lf 4058707078566841499718) (lf 8121147447) (lf 15704457322))) (node (node (lf 112160656195725) (lf 102266796671155) (lf 66526426882073) (lf 3318163)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 63229100089443) (lf 95668115193886)) (node (lf 35736342732825) (lf 1646665) (lf 1067481769849749676) (lf 14630469696)) (node (lf 129204361732267) (lf 663625) (lf 544999333566283832) (lf 129204361732267))) (node (node (lf 13892837519) (lf 12416622741) (lf 67626072694859) (lf 3219847)) (node (lf 120407194837147) (lf 12685107357) (lf 2007269) (lf 12482723875)) (node (lf 319523) (lf 15638012041) (lf 7047094321) (lf 119860592590926)) (node (lf 15906218155) (lf 133605361377491) (lf 1007727) (lf 15906218155))) (node (node (lf 3422724115) (lf 101167352135830) (lf 6241869901) (lf 9664659472)) (node (lf 103914386186381) (lf 292768064666533920) (lf 8121032807) (lf 11677769774)) (node (lf 10847144912192706764834) (lf 6241755211) (lf 134156727894226) (lf 126458467762266)) (node (lf 792729753094504590) (lf 16443416787) (lf 3350935) (lf 792729753094504590)))) (node (node (node (lf 891803995751956616) (lf 97318457409680) (lf 972895731106496662) (lf 3227973)) (node (lf 12282224791) (lf 101716906541208) (lf 6376087583) (lf 10469507100)) (node (lf 87421510402190) (lf 12027736546106405347394) (lf 129207851638955) (lf 113262180548666)) (node (lf 15637749927) (lf 114912858300615) (lf 7986798679) (lf 15637749927))) (node (node (lf 25840603766799) (lf 3825639475) (lf 103972048106303450790821912) (lf 3342691)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 133606435250403) (lf 10603749406)) (node (lf 4362346525) (lf 5973352521) (lf 909359) (lf 15704342592)) (node (lf 128654538801323) (lf 114912791199944) (lf 8255266907) (lf 128654538801323))) (node (node (lf 1187857) (lf 1499191) (lf 4501428942933745811482) (lf 86871082516496)) (node (lf 119857371906203) (lf 4362592315) (lf 4353927054535982596166) (lf 14630469667)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 60480119504944) (lf 128656685744206)) (node (lf 15906349229) (lf 133055538446547) (lf 974943) (lf 15906349229))) (node (node (lf 117108525703317) (lf 1515577) (lf 6241755165) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 614467) (lf 108807751456828358694338600) (lf 133052584837166)) (node (lf 12282306727) (lf 7315628109) (lf 2007157) (lf 15435874405)) (node (lf 96768768655502) (lf 16443482325) (lf 3178789) (lf 96768768655502))))) (node (node (node (node (lf 1161964990027153418) (lf 35737416622121) (lf 65426915254343) (lf 3326245)) (node (lf 47830836387863) (lf 66524816023607) (lf 121510733389981) (lf 117657945423896)) (node (lf 18144022421519) (lf 1745097) (lf 1925227) (lf 113261912113206)) (node (lf 15503581351) (lf 14832771277) (lf 16443662549) (lf 16242221170))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 1777753) (lf 3211591)) (node (lf 1253401) (lf 4501284810151336230938) (lf 5973352481) (lf 10469810204)) (node (lf 2214846493) (lf 127008023060679) (lf 1941613) (lf 126456320278586)) (node (lf 15637749897) (lf 113813011087502) (lf 66528440164409) (lf 15637749897))) (node (node (lf 10671497359) (lf 7852204085) (lf 119311374549144) (lf 3285391)) (node (lf 50029859676187) (lf 35738221977629) (lf 827491) (lf 15369224222)) (node (lf 88521357631641) (lf 14564270279) (lf 7449927727) (lf 14630469699)) (node (lf 4094042157) (lf 50033618231379) (lf 2007261) (lf 4094042157))) (node (node (lf 114910844690577) (lf 4353710854812276670486) (lf 120410684874907) (lf 113259361976336)) (node (lf 3394471143134332141588) (lf 4228341807) (lf 127558852821190) (lf 100067235512366)) (node (lf 1876141) (lf 129207314784459) (lf 4501537042520553046098) (lf 15369683030)) (node (lf 4058562945784431853606) (lf 6241853525) (lf 549504033107984446) (lf 4058562945784431853606)))) (node (node (node (lf 1630345) (lf 3288719377) (lf 4353854988144777674774) (lf 3244331)) (node (lf 47832447049751) (lf 66524816023593) (lf 995415378645057692) (lf 128653061865496)) (node (lf 88521357582479) (lf 1876181) (lf 59930564976683) (lf 15369420854)) (node (lf 3288670247) (lf 15906480269) (lf 8121147507) (lf 133056342933606))) (node (node (lf 5033517067) (lf 133602945179827) (lf 8120901719) (lf 3277139)) (node (lf 119309428007061) (lf 103916399648923) (lf 51682952740896) (lf 133051376877596)) (node (lf 35736342749201) (lf 14430101703) (lf 15906726093) (lf 548928)) (node (lf 58827831894059) (lf 5436465169) (lf 545000433883349048) (lf 58827831894059))) (node (node (lf 113810124972175) (lf 12148170901) (lf 67626206978131) (lf 3342711)) (node (lf 50029859659787) (lf 12685107381) (lf 1876195) (lf 10604183582)) (node (lf 88521290514584) (lf 15638077641) (lf 7449747505) (lf 16241279043)) (node (lf 11879686315) (lf 120410953392339) (lf 1810621) (lf 11879686315))) (node (node (lf 7674638256168252850316) (lf 100617327796375) (lf 120410617757850) (lf 126453501706256)) (node (lf 121506840682651) (lf 4228243487) (lf 127558852591782) (lf 113261375242286)) (node (lf 56628540153895) (lf 128657491853515) (lf 134706483716275) (lf 14362280022)) (node (lf 97318524510375) (lf 7852433429) (lf 3285391) (lf 97318524510375)))) (node (node (node (lf 1368215) (lf 97318524526737) (lf 119311441649815) (lf 3350935)) (node (lf 12282175639) (lf 101717040857256) (lf 778271) (lf 95667980976156)) (node (lf 87971601793174) (lf 56630151028807) (lf 4501501008774590709802) (lf 12214796342)) (node (lf 7046897705) (lf 4058707078566841499662) (lf 7986896999) (lf 16241328242))) (node (node (lf 112161729937549) (lf 133053122248883) (lf 8120901717) (lf 3162467)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 106993846205060452603936802) (lf 100066161770526)) (node (lf 2214830105) (lf 5436416071) (lf 909419) (lf 827456)) (node (lf 129205167038635) (lf 663569) (lf 8255332459) (lf 129205167038635))) (node (node (lf 13892968591) (lf 16443187381) (lf 4501428942933745877066) (lf 3244411)) (node (lf 120409073885339) (lf 12685058205) (lf 1892455) (lf 524323)) (node (lf 352291) (lf 8560262142083443769480) (lf 60480388137040) (lf 13825253454)) (node (lf 12685025453) (lf 119861130461395) (lf 1007711) (lf 12685025453))) (node (node (lf 5570453523) (lf 828762948696850582) (lf 6241869853) (lf 85772107743256)) (node (lf 121506572230797) (lf 292768064666468384) (lf 7047274537) (lf 15369355310)) (node (lf 100617059377319) (lf 6241787981) (lf 134156727894194) (lf 128657491050586)) (node (lf 96768768688294) (lf 14295916693) (lf 3178773) (lf 96768768688294)))) (node (node (node (lf 10268844169) (lf 97318457376912) (lf 118761685926038) (lf 3260741)) (node (lf 14429708439) (lf 1531963) (lf 6376054863) (lf 10469531676)) (node (lf 1318945) (lf 12027736550504451858498) (lf 129758144512202) (lf 117660227125306)) (node (lf 12416589993) (lf 114363102478534) (lf 7986798647) (lf 12416589993))) (node (node (lf 43432789811215) (lf 4094074931) (lf 119311441764505) (lf 3211625)) (node (lf 1269787) (lf 1548349) (lf 128658297356515) (lf 113260301500446)) (node (lf 35736342700049) (lf 7047094345) (lf 7449960551) (lf 16241279040)) (node (lf 128655344107691) (lf 114912791199888) (lf 8255266875) (lf 128655344107691))) (node (node (lf 114910844559503) (lf 65424767508519) (lf 4501428942383386017818) (lf 95667175669776)) (node (lf 119859250954395) (lf 4362592311) (lf 4353927054535982596134) (lf 15435874339)) (node (lf 1417385) (lf 58829979639883) (lf 1990771) (lf 133054732320846)) (node (lf 15906218125) (lf 1744981) (lf 974911) (lf 15906218125))) (node (node (lf 116560313385109) (lf 35737953558581) (lf 12839352759550854397980) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 680003) (lf 128108608430249) (lf 11677925422)) (node (lf 127005875314855) (lf 14027432139) (lf 66528306159701) (lf 15436914790)) (node (lf 96218677297294) (lf 14832803989) (lf 3195173) (lf 96218677297294))))) (node (node (node (node (lf 1171593) (lf 3288719401) (lf 48934106488855) (lf 3162407)) (node (lf 47832447000599) (lf 66524279136297) (lf 14832853149) (lf 119856968712216)) (node (lf 34636696870935) (lf 1876169) (lf 67627280851043) (lf 117659958689846)) (node (lf 15503646887) (lf 15906513101) (lf 16443662517) (lf 983141))) (node (node (lf 110511187435657) (lf 63225610002451) (lf 5973401685) (lf 3293511)) (node (lf 48930482233367) (lf 4501284810151336165402) (lf 51683221241936) (lf 15369207836)) (node (lf 18144022437905) (lf 14430052551) (lf 7315742797) (lf 128655343566906)) (node (lf 8560118009301034123400) (lf 1712209) (lf 66528306077753) (lf 8560118009301034123400))) (node (node (lf 11745239183) (lf 7852236853) (lf 119311240331416) (lf 3309941)) (node (lf 50031738724379) (lf 35738221912093) (lf 860261) (lf 126454441230366)) (node (lf 88521357631633) (lf 15638012103) (lf 7449731119) (lf 1876035)) (node (lf 3288702989) (lf 63228026216531) (lf 2007229) (lf 3288702989))) (node (node (lf 6493974569610265067656) (lf 101717107957927) (lf 120960977617098) (lf 117657408552976)) (node (lf 3394471143134332141580) (lf 4228341791) (lf 127558852821158) (lf 102266258800686)) (node (lf 1876149) (lf 129207314800843) (lf 4501537042520553046066) (lf 126458199326806)) (node (lf 4058562945784431853582) (lf 7852466261) (lf 3162371) (lf 4058562945784431853582)))) (node (node (node (lf 1237135) (lf 4362477613) (lf 4353854987594686316566) (lf 3162419)) (node (lf 10671562903) (lf 66524816023577) (lf 778331) (lf 133051108442136)) (node (lf 87421577519247) (lf 125358554317000) (lf 4501501009324950700106) (lf 126456051843126)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 8121147495) (lf 15436021862))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 5973401625) (lf 3211609)) (node (lf 119309428072601) (lf 103916399583387) (lf 50583441113120) (lf 10469965852)) (node (lf 2214846481) (lf 15503843527) (lf 15906726061) (lf 13825065024)) (node (lf 90068884532266470469812234) (lf 5436465169) (lf 545000433883217976) (lf 90068884532266470469812234))) (node (node (lf 113811198713999) (lf 16443154611) (lf 67626206978123) (lf 3162491)) (node (lf 50031738740763) (lf 103916399599773) (lf 1908965) (lf 11677319203)) (node (lf 88521290514576) (lf 15638143177) (lf 7315726417) (lf 983107)) (node (lf 12684992683) (lf 133605092925651) (lf 134156258083004) (lf 12684992683))) (node (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 1810525) (lf 128652524994576)) (node (lf 103914386186389) (lf 35738222010417) (lf 127008761233574) (lf 117659421818926)) (node (lf 56628540203047) (lf 1679437) (lf 134706483585203) (lf 14630559834)) (node (lf 97318524510351) (lf 14564368595) (lf 3293443) (lf 97318524510351)))) (node (node (node (lf 1630359) (lf 97318524493969) (lf 118211661586583) (lf 3178821)) (node (lf 14429659287) (lf 101717040857240) (lf 6376087639) (lf 100066027552796)) (node (lf 87971601793166) (lf 56630687948871) (lf 130307900334283) (lf 12482773050)) (node (lf 11879653543) (lf 4058707078566841466894) (lf 7986896983) (lf 11879653543))) (node (node (lf 112161730035853) (lf 133053390684339) (lf 8120901705) (lf 3228003)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 106994141352965631956762658) (lf 102265185058846)) (node (lf 35736342732817) (lf 5973286983) (lf 909415) (lf 1876032)) (node (lf 129205167055019) (lf 114912858316945) (lf 8255332443) (lf 129205167055019))) (node (node (lf 113811198828687) (lf 16443154581) (lf 3468402267056396386330) (lf 83572547584016)) (node (lf 120409073901723) (lf 12684992669) (lf 65427989127207) (lf 13825064995)) (node (lf 417827) (lf 1663051) (lf 60480388137008) (lf 15369617486)) (node (lf 11879686285) (lf 133055269994707) (lf 1007679) (lf 11879686285))) (node (node (lf 10182981059645553156114) (lf 101167352037526) (lf 51133398229021) (lf 86871619387416)) (node (lf 121506572181645) (lf 292768064398032928) (lf 66527500754985) (lf 126455514972206)) (node (lf 11745435815) (lf 7315529805) (lf 134156727763122) (lf 133055537627226)) (node (lf 792729753094504590) (lf 14832836821) (lf 3277077) (lf 792729753094504590)))) (node (node (node (lf 13490069641) (lf 97318323159184) (lf 972895731106496662) (lf 3293509)) (node (lf 118209782210711) (lf 67624059232307) (lf 6376054815) (lf 113260167282716)) (node (lf 18144022470681) (lf 118211393167559) (lf 129758144512170) (lf 119859250413626)) (node (lf 11879653513) (lf 936862535504150670) (lf 7986667575) (lf 11879653513))) (node (node (lf 43433863553039) (lf 7852171315) (lf 119311441666201) (lf 3309929)) (node (lf 17044376608787) (lf 35738222026805) (lf 133056343867619) (lf 117658348077086)) (node (lf 2214797329) (lf 7047159881) (lf 7449960527) (lf 983104)) (node (lf 3288703019) (lf 114912791167120) (lf 8255135803) (lf 3288703019))) (node (node (lf 97316510998665) (lf 4353710855362368127014) (lf 121510733439179) (lf 100065222246416)) (node (lf 119859250970779) (lf 4362592303) (lf 4353927054535982366758) (lf 15704342563)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 67627817787443) (lf 13825409102)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 909407) (lf 8707709976289488486540))) (node (node (lf 116560313417877) (lf 66524279136309) (lf 14832853205) (lf 10201071640)) (node (lf 8117414155484147122316) (lf 811075) (lf 128108541542600) (lf 102266795671606)) (node (lf 15503532199) (lf 14832738507) (lf 66528306159669) (lf 15704342629)) (node (lf 1450033) (lf 16443416725) (lf 3227941) (lf 1450033))))) (node (node (node (node (lf 1237129) (lf 35737416622097) (lf 4353854988144777773126) (lf 3211559)) (node (lf 30238650327059) (lf 66524279136281) (lf 14832803997) (lf 15369175064)) (node (lf 88521357615255) (lf 1745101) (lf 67627280851019) (lf 119858981978166)) (node (lf 1035927981531660455) (lf 14027432077) (lf 16443416757) (lf 1876088))) (node (node (lf 2885804043) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3162443)) (node (lf 3246879176145877778452) (lf 4501284809600976371738) (lf 51683221241888) (lf 126454307012636)) (node (lf 35736342749209) (lf 15503794375) (lf 7315742765) (lf 133053390143546)) (node (lf 1400875) (lf 5436465225) (lf 66527500640313) (lf 1400875))) (node (node (lf 13892722831) (lf 12416622771) (lf 1794139) (lf 3342709)) (node (lf 32437673615379) (lf 11658617006051033448476) (lf 893029) (lf 128653464518686)) (node (lf 88521357598865) (lf 13490512009) (lf 7449944145) (lf 15435874371)) (node (lf 7315267629) (lf 50033618214931) (lf 1941725) (lf 7315267629))) (node (node (lf 7674566190327676371080) (lf 101717107957911) (lf 120960977617050) (lf 119856431841296)) (node (lf 88521223397525) (lf 4228309039) (lf 1044962122311188646) (lf 11677466670)) (node (lf 125356406571176) (lf 119860593524939) (lf 4501537041969656250418) (lf 128657222615126)) (node (lf 4058562945784431820814) (lf 5973385237) (lf 3187075) (lf 4058562945784431820814)))) (node (node (node (lf 1368207) (lf 4362477609) (lf 119311441748167) (lf 3277107)) (node (lf 100615985504407) (lf 101717107974297) (lf 778327) (lf 10201530392)) (node (lf 720663361889681550) (lf 1630279) (lf 4501501009324950700074) (lf 128655075131446)) (node (lf 3825606697) (lf 1695823) (lf 8121147479) (lf 133056611369066))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 66526426882121) (lf 3244381)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 1859683) (lf 10603487262)) (node (lf 4362346527) (lf 15503909063) (lf 15906480301) (lf 14362001472)) (node (lf 102816082665643) (lf 663629) (lf 545000433077911608) (lf 102816082665643))) (node (node (lf 11745353871) (lf 12685090997) (lf 67626206978075) (lf 3187075)) (node (lf 102815008792731) (lf 12685107373) (lf 1941733) (lf 12214255651)) (node (lf 88521156264080) (lf 14564270217) (lf 7315726385) (lf 117661569302606)) (node (lf 11611234445) (lf 133605361361107) (lf 1007735) (lf 11611234445))) (node (node (lf 7674638256168252833928) (lf 101167352135846) (lf 6241869909) (lf 133050571571216)) (node (lf 121506572230805) (lf 292768064666533936) (lf 1908841) (lf 119858445107246)) (node (lf 10847144907794660253730) (lf 5436448843) (lf 133605898215603) (lf 15369715802)) (node (lf 97318524477583) (lf 14832804051) (lf 3326211) (lf 97318524477583)))) (node (node (node (lf 1630375) (lf 97318457409704) (lf 118761685926086) (lf 3195205)) (node (lf 118209782161559) (lf 101717040758936) (lf 6376087631) (lf 102265050841116)) (node (lf 87971601760398) (lf 12027664488512367419458) (lf 130307900137643) (lf 12482797626)) (node (lf 12416524455) (lf 4058707078016750108686) (lf 7986896951) (lf 12416524455))) (node (node (lf 1171471) (lf 1482805) (lf 8120901657) (lf 3309923)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 10603724830)) (node (lf 2214830097) (lf 7047028807) (lf 909391) (lf 15435874368)) (node (lf 102266259734699) (lf 114912858284177) (lf 8255332411) (lf 102266259734699))) (node (node (lf 927837191354318991) (lf 9002857885867424759956) (lf 4501428942933745877018) (lf 85771570872336)) (node (lf 102265185861787) (lf 851282596235411612) (lf 57731273252903) (lf 14362001443)) (node (lf 811043) (lf 50033081294923) (lf 60480387940400) (lf 126457662455886)) (node (lf 15906250925) (lf 133055538430163) (lf 974959) (lf 15906250925))) (node (node (lf 99516339658901) (lf 100617260679318) (lf 6241820701) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 581699) (lf 8121032777) (lf 128654538260526)) (node (lf 127005338443943) (lf 5436448781) (lf 133605831098546) (lf 14630715482)) (node (lf 96768768688270) (lf 16443449557) (lf 3293461) (lf 96768768688270)))) (node (node (node (lf 11342651529) (lf 1466419) (lf 118761685827734) (lf 3342661)) (node (lf 14429905047) (lf 67624059232299) (lf 6375989279) (lf 117658213859356)) (node (lf 18144022470673) (lf 127007486189767) (lf 129758144315562) (lf 12483076154)) (node (lf 15637815465) (lf 114363102478478) (lf 113038991888536552793096246) (lf 15637815465))) (node (node (lf 25840603750411) (lf 4094107701) (lf 119311374647496) (lf 3342697)) (node (lf 17044376608779) (lf 35738222026797) (lf 133056612303075) (lf 119857371365406)) (node (lf 4362346521) (lf 7047028745) (lf 7449960495) (lf 13825065027)) (node (lf 4094009387) (lf 114912656949392) (lf 13946292525157864652858) (lf 4094009387))) (node (node (lf 97317584773261) (lf 4353710855362368126998) (lf 121510733439131) (lf 102264245534736)) (node (lf 1286173) (lf 4362592287) (lf 4353927053985891008550) (lf 16241279011)) (node (lf 1876137) (lf 120410416455883) (lf 64329148424243) (lf 119861129461846)) (node (lf 1433647) (lf 6241820755) (lf 909375) (lf 1433647))) (node (node (lf 1237015) (lf 35737953558569) (lf 121510733455517) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 128108541542568) (lf 12214337590)) (node (lf 12282355879) (lf 15906480331) (lf 13724904574675183108148) (lf 15705350250)) (node (lf 35737416622125) (lf 9003002018649834406036) (lf 3260709) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a3cac3d1082d 0x19823cbc20b0422 0x1e5e3cb865b0412 0x14dc3ccc4910721) (w 0x14dc3ab479b8752 0xd24186479d8a6a 0xe8c1d083610f3f 0xe8c1a0839e8f43)) (q (w 0x1e9604a841e8f47 0x1e9e1b0830d063a 0x13643d4c30f082d 0x1e9c28d84af0ad2) (w 0x134439c867d0e5e 0x13623d5c5830b82 0x1e5c2ac47ad8b1a 0x14d429c86f48f5f))) (q (q (w 0x1ece10382f48f63 0x166c3dac16d09bd 0x1ede3c687130df6 0xbca3dcc4370d11) (w 0xed41cf47bb8582 0x1e323dfc04d0f7b 0x84417a47b98f72 0xb6c09782810f83)) (q (w 0x1c4c365868f0ce2 0xb7c14187c08f87 0x19d433c8655025e 0x16aa3e2c7c3086e) (w 0x1f123e3c58d0506 0x3404d83a1076e 0xd843d3830d013e 0x105c20f85690a36)))) (q (q (q (w 0x170426884230656 0xd2422247c58b06 0xe6c2b484170f93 0x1f2e2c185c10a36) (w 0x107a3e6c4b909c5 0x1f461d087cf801a 0x16c23e9c34b069a 0x25421045b1851a)) (q (w 0x1f5e21e830c8fab 0x15a428d83610f4e 0x160c2e084d10faa 0x13c42c685a88f4f) (w 0x1b8a3edc6890fb3 0xbd23eec2dd05b6 0x1f6c09f87df851a 0x1f6e3ee87970f86))) (q (q (w 0x1f6a3f0c2830b59 0x11c028800f04ee 0x13443d0841100a6 0x124c25547db8af2) (w 0x16c23f2c12f0fc7 0x1f94362867509e2 0xd4c1d283b70f86 0x107c003809f0136)) (q (w 0x1f142bc856d0fb6 0xd8418687d309c6 0x1e9c3e584d10b06 0x108400687a08b63) (w 0x13442d887a1882e 0x16f42f145b18b06 0x16c42b487a08f87 0x19aa2d8c58309a2))))) (q (q (q (q (w 0xecc32c47a18766 0x1ede3d887b68f8b 0x1bb22d8c32b0b61 0x1c14118816d036a) (w 0x1f6e00783a08f97 0xc7c27684e30696 0xd942c183d28fcf 0x1fa62e085b10a36)) (q (w 0x1fae16d828304b9 0x163410f87050f96 0x1fb616c87c28f97 0x14d43e5822f0e36) (w 0x15dc3f387650b1a 0x1d7c186848d0fd2 0x146c28e836506c2 0x1dac2c2858309a2))) (q (q (w 0x136a3e5c5c10b62 0x9e413787e982d2 0x14d4278858d0b56 0x1fc600683a28fdf) (w 0x12bc3f747f38a32 0x1fd61b284648fdf 0x13c43e387ef0e09 0x1f2c25c856b0eca)) (q (w 0x16c62bc85b10ed6 0x1b1c1d284370fc9 0x25c04e839b0d16 0x9e413847c7882a) (w 0x163427887c70b56 0x5ec1a585008f8f 0xca427684e30736 0x15e426887c70f12)))) (q (q (q (w 0x66428047c78f22 0x138c1cd834b0f97 0x16aa3f7c32909da 0x1f1c38782830b22) (w 0x1e4427885790aee 0x13443b387ef0f12 0x25c38747c78b62 0x10dc141841b0d16)) (q (w 0x13c43ec85ab0846 0x1f1c2b687f78b1a 0x1fbc3c487910af2 0x1f1e2d884d10ece) (w 0xe843f7c37b0f3d 0x105c210800d0ff3 0xca43fb87888ff7 0x160c2bc84d10ff6))) (q (q (w 0x1f1c2d887670f22 0x108c3ec87888fef 0x34007841f09da 0xcac1b5837b0742) (w 0x15e43e387f707a2 0x1f1e2d887670f22 0x111404887e50d8d 0x1fec1cd83a50692)) (q (w 0xca420b84210846 0x1d9c3e384bb0ad2 0x16c62c184d10b62 0xc323e3c1410955) (w 0x1fee1da87f7876e 0xe6c1d287c70cda 0x1f1c33647fd89a2 0xd0418683b50fff)))))) (q (q (q (q (q (w 0x123c21584d1074a 0x200e008839e9003 0x10ac2c187fd1002 0x1ff62d8848f0f22) (w 0x15e43ec832d0f11 0x20062d887910856 0x1f1a402c015022d 0x11c33687c78766)) (q (w 0xc341db87fe900f 0x201c1d083a506f6 0x160c3fe880109a2 0x16c424787910856) (w 0x1ffe18784068ffb 0x10ac3ec87e10e19 0x1f0c39448018b1e 0x14d42cd82db036a))) (q (q (w 0x1e343bb87130f6e 0x1fd413b848f1002 0x146c25785690ad6 0x5418683610a3e) (w 0xc3c1968321002e 0x160c2e1857909a2 0xd843fb47b78b82 0x1fde02383a30742)) (q (w 0x17f4320c6490c81 0x14d43f648018a52 0x14a432086188fdb 0x11c40e4852985fe) (w 0x12ac2548557084a 0x7ea320c48f05e6 0x20260bf8807836a 0xb7416d86fb0e26)))) (q (q (q (w 0x20360b681e29017 0x14d43a6880b0c81 0x8441d987ed0e52 0x1e142cc848f0282) (w 0x1b2c16f86408fdb 0xc3419887ed00a2 0x1d341b283610eee 0x8440a085350f0a)) (q (w 0x1f740f246418766 0x14c00782770df6 0x69c3f9856b006e 0x190428f851b0746) (w 0x1e3429a86710422 0x17042d887b70fee 0x190626885830ffa 0x24c3f6c17f04e9))) (q (q (w 0x202e1d284aa8fe7 0x10ac407c5790fb1 0x20443d084aa9023 0x20460a0842b091e) (w 0x204e23285690a35 0x160c3db87f71021 0x13c42d4481189a2 0x163c408866b0856)) (q (w 0x1edc3fb85790c82 0x13442c187fd0b62 0x6643f385008c83 0x190425c84e309da) (w 0x16c43fe84d10f6e 0x190610482f48b63 0x1ad23dbc42b0b59 0x9c23f3c6b1036a))))) (q (q (q (q (w 0x1f6439b47f780fe 0x16c439e842b0af2 0x204627785a88ffb 0x10ac3fe831f09c6) (w 0xc3439e85790b1e 0x1ce42e0851b06c2 0x1ff626885830b62 0x20561d9813d0955)) (q (w 0x19f439b84370fb1 0xc743e987a709c6 0xd8418687fd0e5e 0x17042bc84d10a36) (w 0x16c439c873d0b06 0x1f4e17186e68f4f 0x108c21584370f55 0x14d4278858d101e))) (q (q (w 0x1cf43d384b90e6e 0x1ada2d8c5b10e72 0x2443d3c6ff05d2 0x1cbc33e841b012e) (w 0x1eae211842b086e 0x10dc39787a50cf9 0x1c723fec4230856 0x1bf240bc5b90b76)) (q (w 0x1d9240cc2d905b6 0x1d7a40dc58d0b1e 0x1daa40ec48d091e 0x207e40d878d0b32) (w 0x208637d858f0dd9 0x208e2c7859d0e25 0x208c3b585910e09 0x1fe63fc83a2904b)))) (q (q (q (w 0x209e2c685910e19 0x209c389859b0f19 0x13ac0d0826e904f 0x13c43d7482982f6) (w 0x123424986be8f5f 0x20b60d581e49057 0x1b92417c6b10d6a 0x1a7a418c2dd05b2)) (q (w 0x1d7c34184730286 0x12ac254842b086e 0x169c2ac48338236 0x20de17a84ab106b) (w 0x183241cc18309d5 0x27408c460d8c9e 0x20f610481e29077 0x20fe1a08349083d))) (q (q (w 0x1634420c4f10b5d 0x211612382309087 0x1392423c3ed0fdd 0xb7c17948498302) (w 0x213616887149097 0x44a427c091022d 0x214635886ed0122 0x1c0a429c0550229)) (q (w 0x2ba42ac6e300aa 0xb6417948578522 0x216e24984a890b3 0x187a42ec2e10d69) (w 0x217e30182ff0be2 0x11a2430c3290735 0x1f5a431c48106be 0x123c39747d78876))))))) (q (q (q (q (q (q (w 0x219e24786ec90cb 0x1c0a434c48d0edd 0x1ada435c75d0b22 0x1daa436c2d905ca) (w 0x21be39787050506 0xc32438c18104ed 0x10ac38948738902 0x1540fb48758e0a)) (q (w 0x89c2f5860e90ef 0x1d8c0b345eb8bfe 0x185630a82fe90f3 0x21ee38d858f0e51) (w 0x21f635e858f0d95 0x21fe35985910d95 0x180a440c5370d75 0x187c2f8c1590be2))) (q (q (w 0x1aca120c2ff0482 0x13442b9460385b6 0x462442c4cb1107 0x123c38d488781aa) (w 0x222e0da81f29113 0x154446c2e70dcd 0x2152447c72d0dfe 0x215644782dd05b6)) (q (w 0x462447c1b50a3d 0x162c39d489180aa 0x164439e48938e7a 0x165439d48958dfe) (w 0x20040ac48978e5e 0x226625c851c9003 0x1dca44dc31d0741 0x227640b87250b7a)))) (q (q (q (w 0x227e35882e50dc9 0x227c17582e30d69 0x1bac24f86b0913f 0x228e29986c69143) (w 0x7ea452c18109d5 0xf143b848a78302 0xb0435348a98f16 0xb0439348ab8e46)) (q (w 0x151439648ad8d56 0xb7435848af8dce 0xbac37348b18d6e 0xbd2458c8b105be) (w 0x3bc03e48b385be 0x124c35e40ef87f6 0x124c36243fb891e 0x1b2425886c6916b))) (q (q (w 0x22e6125807c916f 0x15c245dc4930d85 0x79a45ec4cb09a2 0x164c3b448bf85d6) (w 0x30435348c18b32 0x1bda461c7230d8a 0x1bea462c5390a66 0x147a463c6ed0856)) (q (w 0xefa0ecc1cd03b2 0x982464c303060e 0xcb41d048cb810a 0xa5c0ae8294919b) (w 0xa5e21885ac852b 0x154a467c2230545 0x50c08948d189e2 0xa4a46ac09111a7))))) (q (q (q (q (w 0x1dc246bc15b02c2 0x16b246cc70702da 0x87c15848db886e 0x237e19583a291bb) (w 0xe82470c1a106a5 0x93c15948e3874a 0x193c2f248e5848e 0x239e0ac80030bf2)) (q (w 0x23a606a80430ccd 0x23ae3c882830e71 0xa476c20703c9 0x98a2f2c5e70bca) (w 0xecc2ab45e7843e 0x236e14388da91df 0x6ea478c0150741 0xaec17848f38396))) (q (q (w 0x23de0fe82f491eb 0xa0c34748f983f2 0x12c428948fb8502 0x1ca40d586fa91fb) (w 0x1b8c14186e691ff 0x240e248875a9203 0x1d72482c4910e05 0x35423349078922)) (q (w 0x123424887509213 0x174c11182a69217 0x5b40f4490d8bc2 0x21941408682921f) (w 0x244e1b2851a9223 0x45a25ec4cb0979 0xd941d1491580a2 0x2466247874e922f)))) (q (q (q (w 0x246e248881d06ca 0x156248ec28305e9 0x247e2ee83b30416 0x248624884930d75) (w 0x7e2491c82b06ca 0xb041784925802e 0x24a60da81f6924f 0x2432495c22304b9)) (q (w 0x124c33a492d834e 0x24c614186b6925f 0x159a499c4930d65 0x148c2ab49358446) (w 0x24e610581e4926f 0x1194439c47d10e5 0x246624889189277 0x79a49ec3f70b11))) (q (q (w 0x20412f493f82da 0x1ac24a1c2871283 0x124c36349458926 0x7340e981f6928f) (w 0x252e0ca81f69293 0xf524a6c5230a19 0xecc256494f87e2 0x17842ee81e4895b)) (q (w 0x254e15d82f292a3 0x24124aac04b029d 0x144485495780a2 0x256e248872c92b3) (w 0x16b24aec9070506 0x193c313495f8af2 0x25861b2846a8c4f 0x139a4b1c4ef0b5d)))))) (q (q (q (q (q (w 0x17843e044e7865a 0x259e21885ae92cb 0xe8a4b4c5790b55 0x1e5c2ab496b80a2) (w 0x25be143873c92db 0x25c602880130231 0x4624b9c31d083d 0xca41d1497588c6)) (q (w 0x25e627885aa92ef 0x4c4bdc0170841 0x25fe1fa830c92fb 0x26061c1883f0836) (w 0xe724c1c055073d 0x1cb24c2c00f002e 0x5c20f498780a2 0x262e00b83a29313))) (q (q (w 0x8724c6c3430835 0x211c20f498f82c2 0xa1c13a86fe908f 0xcac210499184f2) (w 0x265624687309327 0x21924cbc8430e6d 0x256c4ca84631326 0x26662768736932b)) (q (w 0x265424981190d6d 0x266e47e8736932b 0xe3c24989870d6d 0x56c14c4995932a) (w 0x256e4ca895a933b 0xe8a4cac37d08cd 0x124c39686b7130e 0xc324adc95b0922)))) (q (q (q (w 0x56c10c499f87de 0xcac39642198436 0x86e432895b0922 0x86c249809b0d6d) (w 0x256e0b684da8437 0x268639b84b10e71 0x15624d1c4f10aa9 0x86c43249a583fa)) (q (w 0x219602a83a28437 0x256a4d3c95f0ae9 0x12bc2b9495b89e2 0x26ae11782769353) (w 0xae24d6c4f10ab1 0x217c0ac49af845e 0x1bb424a86ee90bf 0x12ee26584ba9363))) (q (q (w 0x1baa4d9c4910eb1 0xecc25549b58922 0x26e61e8841a936f 0x26ee240836308d1) (w 0x15c24dec7d70f49 0x26fe1e7846707f2 0xbc24e0c2c110b1 0xd941cd49c38baa)) (q (w 0x26364c68420938b 0x15742f5c5eb02b1 0x173c20449c7847a 0x265423549c98ba6) (w 0x236e2c888da932b 0x178a4e5c22f0aed 0xd0427549cd8b16 0xda423249cf8696))))) (q (q (q (q (w 0x9342b6858893a3 0x275606a82b293a7 0xe4a4ebc5790b51 0x11624ecc5370752) (w 0xd6c28949db819a 0x277e1d584aa93bb 0x13c44f0c4370b5d 0x20c216840a93c7)) (q (w 0xc341e5836693cb 0x27a6194842093cf 0xe6a4a5c94b03f5 0x15142f148039006) (w 0x27b614685ae93d7 0x14ac28d49ef8cee 0x1b9a4f9c36113e3 0x13c42c689f593da))) (q (q (w 0x27e60a3811693ef 0x1f1c32d49fb8096 0x2344fd47c78dce 0x27f61af87bc93f7) (w 0x4624ffc22f0ae5 0x33c08a4a018132 0x281602581451407 0x4bc358804b1405)) (q (w 0x34408a4a038236 0x28261d48552940f 0xe4a505c0850815 0xaec15a4a0d8756) (w 0x2846045840a941f 0x2822509c1290955 0x11cc2534a1589e2 0xe9e1d384aa942f)))) (q (q (q (w 0x102a50cc1290ced 0xb443494a1b862a 0x9d250fc473143b 0xbfa510c1790522) (w 0x5c272461f8c3e 0x160c2b84a2389c6 0x1eb2513c4b9144b 0x1bd43d88a2989e2)) (q (w 0x250617489409457 0x1bd4468c7b111a1 0x28be14385ae945b 0x44a50ac5411429) (w 0x1f0c3724a318236 0x28d62918a149467 0x28aa51bc4f109b1 0x1f6437a4a39895e))) (q (q (w 0x28f618a83909477 0x106a51fc3a50aa5 0xe6a520c417002a 0x129a521c30f074a) (w 0xe942524a45827e 0x264c19587f0948f 0xe8c18787ac8fe3 0x13c440183bf008e)) (q (w 0x1eb451a86ea8f5b 0x12bc3d883070df6 0x1eb637a85830ae2 0x1eb63d685151449) (w 0x28aa51ac139094d 0x18c41878637096e 0xbfc023861d0742 0xec41d983af0cb6)))))))) (q (q (q (q (q (q (q (w 0x1bc436686e9074a 0x1eb651387ac9493 0x289e32d804b0d61 0x9d2509ca130d61) (w 0x293600b8a4b802a 0x9c2527c3a90aad 0x294e1378a518026 0x1eb452ac52b0619)) (q (w 0x33422b47ad8de6 0x1bac51f880294af 0x1ec437d84f11412 0x101a51fc6f50a46) (w 0x29242a94a59862a 0x1bec2788a090dd6 0x148c281855b0f62 0x1bcc1bf830d07b6))) (q (q (w 0x101a51fca3f0dea 0xeb42a94a49891e 0x2976218840694b7 0x15fc30e86310c89) (w 0x66c13a4a5f85fe 0x298e46384a694c3 0x9da532c3a90949 0x5ec2724a67802a)) (q (w 0x186630c82fe94d3 0x138a535c6f314a9 0x29be2808a6d865a 0x13b2538c4b914d9) (w 0x29bc53881990ffe 0x29be25c848d0de6 0x154c538c4ef1445 0x29ce37585370752)))) (q (q (q (w 0x29ca53ac32d09d9 0x1bb41e0852314de 0x29ac1e688c71042 0x29ae51f84b90f5a) (w 0x1f2e27187cb09d9 0x1bb441088c71491 0xf0453586ef07a2 0x12e43e5830f0f5a)) (q (w 0x12aa3d6c6f3147e 0xd843f84a3f827e 0x286650c86b094d7 0x12aa537c0cd054d) (w 0x6c0334a738246 0x29e63d885e294ef 0x105c21080970889 0x1bcc535830c94f7))) (q (q (w 0x187630e82fe94d7 0x15c253ec36308c9 0x13c42c684af13ae 0x1f9437349d78dea) (w 0xc3c21080910d62 0x108c22289d71456 0x29ac3758a410752 0x4c41784a6b8df6)) (q (w 0x2a061b1893a94ff 0xd8440183b50f8d 0xc544eb8a2a9507 0x1bd44638a830dd6) (w 0x2a044d886ed0df6 0x1bcc1868a6b0de6 0x71e0e385289363 0x275e0978141144d))))) (q (q (q (q (w 0x26c513c043022d 0x504358865b14d7 0xe4a540c11b025e 0x28743724a838076) (w 0xe5250ec0cd0186 0x280c3494a858076 0x2a1e18a879a9407 0x28aa4edc5bd13b5)) (q (w 0x1e41ff4a89862a 0xa8e2de82a29517 0x2a36418822f0fb9 0x2a3e089800d0229) (w 0x26408b4a91819e 0x4bc2534a9380a2 0x2a5e0468914952b 0x1b9a54cca890de9))) (q (q (w 0xa344f14a95952a 0x2a5435889fb0cee 0x1bd43e386e70b1a 0x1e44fb8676952b) (w 0x11b423983ff0d26 0x231c54c86eb152a 0x26c437a8571095e 0x146a4fbc6ed0df6)) (q (w 0x28e651c8a9b86ce 0x27de4d8858313ed 0x1ac43728a1d0545 0x1bac54a89fb143e) (w 0xaec3e38a99151a 0x87c2e684430dce 0xfd42b88575095e 0x1bb44fb842307ee)))) (q (q (q (w 0xa8e37d89b10f5a 0x28aa3e3c3f71481 0xa8c20b89f7861e 0x160c2b884af0df6) (w 0x1f5c4f74a1d9362 0x1b9c2788a1d0846 0x26c418386f30546 0xa8e37a86fb0b1a)) (q (w 0xea434981390955 0x173437386eb01da 0x11f41ff84670fea 0xa8c37788c70f5a) (w 0x35441849ef9362 0x160c4f74a1d9162 0x2a2437549ef9362 0xfd42b887f5095e))) (q (q (w 0x1bd437689ef07ee 0xa8c37786fb1362 0x108404d8a1293df 0x1f5c33b8a2b061e) (w 0x1bac52083a90846 0x27bc37d83070de6 0x284e2b884af1362 0x284c3f8c3650fe1)) (q (w 0xa8e4f782a30dde 0xa8a509c3f51481 0xa8e4d889ef0f8e 0x219c24687f10ddd) (w 0xe8a151c2a3136a 0x231c40847c78a32 0x290437d88211446 0x1fc62b883f70af2)))))) (q (q (q (q (q (w 0x1fc2408c329082d 0x1e6a3f8c2a30972 0x1bac37987cb061e 0x1bcc3f8830d06c2) (w 0xa8c25c851b06aa 0xa3417842a38f5a 0x1fc618783948f5b 0x16224d8c28105e9)) (q (w 0x133c298458989a2 0x13fe26684fe8a63 0x140227ec4cd09f9 0x25644154501899a) (w 0x24f6268893c92b3 0x15fa4e9c4d113a5 0xbdc18d457f8992 0xd7617c835c8637))) (q (q (w 0x13e20d6c1530359 0x13242c044f9898a 0x89e0aa82268b03 0x5c21e4c2fb0791) (w 0x5440b7417182a2 0xc6617b831882df 0x12d218bc2f7062d 0x55c25944b582ae)) (q (w 0x55e0ab84b68967 0x288225bc9571265 0xa344c849578126 0x271e26489c69323) (w 0x20ca417c89f105d 0x14d43d74833903a 0x250e17489428f5f 0x102a4f7c2e904bd)))) (q (q (q (w 0x1244255440b891e 0x288624f89de943f 0x115a4f2c49313c9 0x16745084a89891a) (w 0x2a1624f8a849423 0x178a505c42d1415 0x17b40014a8d8b3a 0x17be2f780028bdb)) (q (w 0x562001c5e90005 0x17ec0ac45e98bf2 0x17ee2fe81588bf3 0x5622fec5ff02b1) (w 0x185c17f41598c02 0xbfe30d82fe8bff 0x16fa2cfc64b0b3d 0x19342df46018ca6))) (q (q (w 0x185e32786328b7f 0x181230dc64f0c41 0x193c30446058c9e 0x16fe32785be8c13) (w 0x17fa2fcc6510bf1 0x192431a45ff8ca2 0xe32480028c43 0x18622fdc6490bf5)) (q (w 0x190c2fe46198c92 0xbfe32182fe8bfb 0x18922fbc6310bed 0x18c42f646258c62) (w 0x1876318861c8bdb 0x12d22f7c6130bdd 0xbf425944b585fa 0x55e17e81568967))))) (q (q (q (q (w 0x12ca25ac4c30969 0x130c0ab44b38986 0x12fe26584be82af 0x14c2309c3f113a5) (w 0x16443f54631870a 0x18d624889d88c67 0x276a321c155138d 0x4b451044998932)) (q (w 0x192e24e8a108c93 0x282a326c58d13c5 0x109c30e464f8b3a 0x92c03d4427885e) (w 0x14ec1ad8a3c8ca3 0x1fae00782768ca7 0x178a4e3c53b0bc5 0xd6c22949d38b72))) (q (q (w 0x276606c82b288a7 0xae415981cd0371 0x278e1ad845a93b7 0x200a505c0850811) (w 0xfc42bb4a1186be 0x22c4f74a218ae6 0x28f629e89d293df 0x178a54ac8c50bc5)) (q (w 0xc3c1c84a998a7a 0x2a7e06782b2953b 0x2a0a550c32d0745 0x61413a4a83875a) (w 0x2a960d085009547 0x23144e94aa784ea 0x16442f149d38dee 0x2aae0b484ea9553)))) (q (q (q (w 0x26a2556c28d0b59 0x16ec2f149a9843e 0x2ac61e08408955f 0x2ace04189c90bc5) (w 0x26c55ac32f0841 0x2ae614385aa956f 0x154a55dc0c508ad 0x20c2044abd8a46)) (q (w 0x1f2c37a4abf8862 0x27362da89cc9583 0x2102561c5370bc5 0x187431e4ac5851a) (w 0x29661e28a58958f 0x178a564c3c1080d 0xc545604acb8b66 0xbd2560c6f3061e))) (q (q (w 0x118c4014acd84f2 0x2b462db85e2959f 0xe42569c09b022d 0xbd256ac53d06b6) (w 0x16d42f14ad78276 0xf041aa846495b3 0x2b761e0841a95b7 0x2b7e2c585b51585)) (q (w 0x1ac2570c0110841 0x1bcc0b34ae38fca 0x1bdc1e0845295cb 0x12e419787ca95cf) (w 0x2b7c37d4ae98de6 0x2bae048841a95bf 0x2bb624384890619 0x2a2a577c4af0acd))))))) (q (q (q (q (q (q (w 0xc6a545c583079a 0x12842ff83910c46 0xf0420b431b886a 0xf5c20b4af1861e) (w 0x2bd6257856495e7 0x9c257bc091083d 0x6142764af9851e 0x2bf625c8afb865e)) (q (w 0x1bd43d2c32f0f49 0x10dc33b85e30a82 0x2bf45734aff8846 0x1bd437180970836) (w 0x19dc57f858d0b22 0x1bec21188c7086e 0x2b9e5328adf0df2 0x146a540ca810dcd))) (q (q (w 0xd6c18d4aff8972 0x1bd43718afd0dee 0x2b0c2eb858d0b22 0x1ba437888c70856) (w 0x11c456f86f90df6 0x15fa18dcae708de 0x15c2121c5af0486 0x16a256fc583079a)) (q (w 0x25c20f42438486 0x2bf62c2857295cf 0x2a042554b018456 0x15a453d4b038752) (w 0x2b0c5818820960b 0xa42f7431b8636 0xda22f7c3950722 0x231c2554b0786fe)))) (q (q (q (w 0x1864317847a9613 0x18664108ac288f7 0x11941b187d71481 0x2c2e19787d48c5f) (w 0xe541c8802906b9 0x2c361c080668723 0x286604d80951431 0xf44587c09f1569)) (q (w 0x162c37a86e30df2 0x1bec561858d0b22 0xc6e18d86ef0c32 0x154c2ac8379038d) (w 0x1bc428181c789e2 0x290230cc6fb0dd2 0x17c431f4b1187a2 0x2c4e19184168c7f))) (q (q (w 0xc8c3e6834d082d 0x25420c4b158546 0x1a4c53986b0962f 0x11b423380d301aa) (w 0x13bc555863294e7 0x24042d685af0aba 0x29cc2524aab8dc6 0x2c661d485b70dca)) (q (w 0x6144ab850109d5 0x2aaa58dc3d50606 0x1bec58d86e70b9e 0x2c641e087ff0df2) (w 0x1be437688c70b9e 0x28fc33b47ff8636 0x231c1d486e70ffe 0x12945648a728fff))))) (q (q (q (q (w 0x1ffc37a83150752 0x1b9446386ed0b9e 0x1ffe18d86f90b6e 0x13b251fc24d0b11) (w 0x2aae0c28a73864e 0x139413a83271549 0x61404c8b1989da 0x12e44638ae31637)) (q (w 0x240453885ae95c7 0x1bec1d486e715c6 0x12e4463831b0b9e 0xea42554a718ffe) (w 0xae416781b895c7 0x2c7e4b184ea963b 0x26ac137801504f2 0x2c862e7822f030a))) (q (q (w 0x11ec234836d06d1 0x1ac409c83e901aa 0x1f9425584a509ee 0x2c8448085af0b5a) (w 0x1ba437886e70752 0x231c2e786fb071e 0x1bdc2dd86e5088e 0x1ffe3ff831b14e2)) (q (w 0x1ffc480c46d14c9 0xd543cd47ff918e 0x1ffc37a831508ca 0x34c1594a718dda) (w 0x231c4808a709643 0x1ffc37a83151592 0x231c376831b0b9e 0x15c42e08a9a8fff)))) (q (q (q (w 0x170615183010972 0xc54203844b0949 0xe3c1d485c10dea 0x1bdc2da86f90b9e) (w 0x101a2e0c6ef0b72 0xc0c1e94a718b9e 0x16d437c84b91582 0xf0453885b90dee)) (q (w 0x231c3ff86ef0b82 0x1bd2560c31b0dda 0xf045388ac1062a 0x231c376831b0b82) (w 0xdf454d45c18ffe 0x287a3ffc4b915fe 0x35434986b10246 0x1702538c46701a6))) (q (q (w 0x2a7420c4ac19606 0xea42328355012a 0x2b26197841e953b 0xad4581c2490465) (w 0x174455e4b238572 0xc941864abd8752 0x2af428d8363137a 0x2b2437a84bd09e2)) (q (w 0x19dc54e83cb012a 0x1bdc5608423086e 0x1bec37986f90b66 0x2a762e0831b0ba2) (w 0xea404d87e30d61 0xa8c1a184211432 0x2af621185bb0dee 0x2c4421183a914e1)))))) (q (q (q (q (q (w 0x2c4455e86e507a2 0x170418d8a9d07a2 0x2a762ae825e94e3 0x10dc33b8325162d) (w 0x214255eca650846 0x19dc254811b0246 0x2af422f8901086e 0x21cc24286930752)) (q (w 0x29c423684010de6 0x1932428c6fb0b82 0x11bc0e34901850e 0x148c51c4a71894a) (w 0x108c20b830f142a 0xcc437a83a914e2 0x1bc41518b150602 0x1bdc377838f0dd2))) (q (q (w 0x2a0450f4a158df2 0x27dc20f4a398752 0x19dc31b8157012a 0x10d421984370c3a) (w 0xc341b68a390846 0x1ba437886f315d2 0x17442e08a15079a 0x1be42dc86f70df6)) (q (w 0xc6c42886ef0b6a 0x1614116857286db 0x13ec2968ae513ef 0x12e419187cd1536) (w 0x1bcc4de4a158602 0x29c419284370cee 0xc041988a150dea 0x1ba437883a906da)))) (q (q (q (w 0x17042e886fb071e 0x16d437c85bd0dca 0x214437785b90dee 0x108c2d7431b8636) (w 0xc0c1a08af28663 0xc0c1918af286db 0x21461b484688b83 0x9ba50ac3d513a1)) (q (w 0x1f405c4a39845e 0x2a061678ae494e3 0xc3255ec35b0725 0x2a3a23fc48308fe) (w 0x26c5644ac181a2 0x107a58ac42315d3 0xea42544b178136 0xe443138614964b))) (q (q (w 0x189e192841e8723 0x452563cac709f1 0x91c11a4b27806e 0x614594c27704ea) (w 0x12aa596c0991657 0xdc3f84b2f8846 0x2b223f8c119083e 0xe0c3cf4b31813e)) (q (w 0xf54232479f87ea 0x27c61b189f09667 0x2da59ac2330561 0xb545724b378046) (w 0x164c52c4b3985a6 0x2cee25c8a2294b3 0xc3259ec0931545 0x8bc1594b3f8706))))) (q (q (q (q (w 0x2d0e01680649683 0x15c2540c24f1501 0x8bc5294b4587a6 0x2d2608d82f4968f) (w 0x2d2e0ab86170bd1 0x12c5a6c1450229 0x2d4619484e2969f 0x196c0258a19022d)) (q (w 0x46c094813d0d62 0x2d4e1e284069433 0x129a5aac3ed0fe9 0x2cca50cc6771432) (w 0xd841864b5786be 0x2d6e0e881b696b3 0x1fd23e8c32b0fa1 0x282a5aec3f907e2))) (q (q (w 0xc1c5ab4a0b885a 0x275e4eb88cc96af 0x2d256cc7b115b1 0x11a25afc0150016) (w 0x271c37a4b6188fe 0xd843eb8a18938f 0xc6c37586f310c2 0xc642034a198846)) (q (w 0x2d963d889cc96c7 0x1f425aac3f516a9 0x286618d86eb1432 0x19da5b3c6130b99) (w 0x108c21b841f012a 0x28641d284a516d3 0x1bec18d86eb0652 0x1bbc37d8b651433)))) (q (q (q (w 0xd944014b6b8df2 0xe942918a2c96db 0x286425e851b16da 0x1bac37d8b6b06ca) (w 0x275c3734a198636 0x275e18d86eb094e 0xd943fa8acf08d1 0x275e52389d6945b)) (q (w 0xd9428d85c71459 0x291c1d288d0948f 0x1bbc1b2851b0a46 0x275c37a84bd16ca) (w 0xc6c3758a19118e 0x1f6a468c6fb0df2 0xe6423247db8652 0x291e1a687ca9433))) (q (q (w 0x2d443798b658fa2 0xd2c3e54b6b8652 0x1bcc1948b5116d6 0x2dac46389d696d7) (w 0x234425f831b0dd6 0x2dbe1e0842096d7 0x149c2aa81bd0a1d 0x136c30e818d02b2)) (q (w 0xebc2bd857d0b5e 0x1bc451d84f10762 0x14ec25886cd0dd2 0x15f62d9858b0dea) (w 0x16cc37d858b138d 0x188a51dc6f90dee 0x2dac51d46238bfe 0xc0c24548d191a2))))))))) (q (q (q (q (q (q (q (q (w 0x83410785f09477 0x13d40b584da96d7 0xa8e18e82a282d7 0xcb427ac0470741) (w 0x2dce028811896e3 0x25fa5bac32b083d 0x11c32d4b7786fa 0xd2c1a687d096f3)) (q (w 0x1bcc25c87cd0f96 0xcb43e54b7b8652 0x2df625c86f30606 0x12e45be85b11689) (w 0x4e45014b7d8a06 0x196c5198a038dce 0x1bac25384a50766 0x1bd42c687b10636))) (q (q (w 0xd9455786f69467 0x11c501839f0dca 0x12941d283b30cb6 0x1ec418d86eb094e) (w 0x28cc37786f50b1a 0x115a4ebc6fb13ae 0xe943e84a0395ba 0xa8e15184169467)) (q (w 0xedc56ec3210741 0x2b9a5c0c04716ff 0x164437a86e30652 0x2dec4e94b838b1a) (w 0x2e0c19487950dde 0x108c46384370cee 0x1ef25c2c31b0dd6 0x11c18687bd86c2)))) (q (q (q (w 0x28cc3d786f31702 0xc6c37582a3079a 0x19dc5c185e28547 0x108c46387af886e) (w 0x2e143d8831b0dd6 0x1bdc58886ef0b72 0x231c5c286f50546 0x23444eb84230df6)) (q (w 0x23461b0839a8547 0x275e408856916a1 0x10fa519c36b10c1 0x8c25c1c301060e) (w 0x27ec3584b858492 0x2e1e10f856693f7 0x28b25c4c30f11c5 0xa8c2368b8b9016))) (q (q (w 0x1f8a5c6c31b0dd6 0x2aac1864b8f91c6 0x2e460c28a749557 0x2e4e0c2832d09d5) (w 0x2e5637c858b0df5 0x27d25cbc3ed07ad 0x1bec33b85e30a8e 0x21843e883610fae)) (q (w 0x2e5437984ab074a 0x16d418d86eb0dda 0x2d924fac6ef0df2 0x12fc27184ab074a) (w 0x1bac19486f313ea 0x1be456c86ed0636 0x1bea4fac6ef172a 0x71a56cc32916d2))))) (q (q (q (q (w 0x1ec437d84a1086a 0x1bc42818ad90dea 0xa8c377846f0dd2 0x1f2a56cc31b0dd6) (w 0x108c37983290b82 0x2b6437b84bf138e 0x1bac3768b9513ea 0x1bbc37c85b50636)) (q (w 0x27d652384e2938f 0x1bc430a861b16c5 0xf142ca831b0dd2 0x291c1d884aa948f) (w 0x271c269846f08e2 0x29e415186f90dde 0x1be44e385950b6a 0x271c20088c70dde))) (q (q (w 0x345978ac8938f 0x28b41b283a50746 0x1bac19482a308da 0x4c20f4a2d8636) (w 0xe942558423148f 0x28b425f84ed0fb6 0xc6c37589c70652 0x271c4638b8c8fb7)) (q (w 0x165454a4a2d8fb6 0x1bdc2d987db0dda 0x12aa3edc6f9145a 0x1bec5c586f70afa) (w 0xa8c236831b0dd6 0x15f637c87db138e 0x2da24e3c3850619 0x1bdc2588a2b061e)))) (q (q (q (w 0x231c3d884350c32 0x1f6c37a86f90df6 0xa8c2be83e30942 0x186604589c88afb) (w 0x90e30e86450485 0x1b8a3edc80b1465 0xdfc4304a2b9552 0x20a459c85cd070a)) (q (w 0xc1c3e58a7b0ade 0x1f6c19486f30602 0x1bbc239869308da 0x1bac2be8b7b0546) (w 0x2c143e547db8636 0xd241a589d6945b 0x160c51683011466 0x2dec19486f30fb6))) (q (q (w 0x28ac18d86eb0afa 0x1bdc2dc88c50df6 0xc6c375857d16f6 0x108c3d747db8dde) (w 0x1bdc46285b90fb6 0x15f418d86eb16f6 0x274a3d7c6fb0dde 0x1bac3d7882116fa)) (q (w 0x1ebe377857d0636 0x1f6e25583b10485 0xa2417882450b55 0x20dc106820f0be2) (w 0x11c425084350c3e 0x1f6c278858d08de 0x1bd43d8858d09e2 0x11bc37d86e70f5e)))))) (q (q (q (q (q (w 0x1ba437886ef08e2 0x15f42ad82a30d9a 0x1bc61d287e28d9b 0x26c0068b8f0d61) (w 0x1b8a3d7c32913d2 0xc74210809f11b6 0x2b7c2b884450af2 0x1f5c33b87af0976)) (q (w 0x11943fa86fb06be 0x1bcc58883d10846 0x1b342be82a308da 0x2de23d7c31b0dd6) (w 0x196a3edc3a1136e 0xcb43ed4821936e 0x231c405831b0dd6 0x2dfc18647db8f5e))) (q (q (w 0x1bcc1e7804713fa 0x160c5c0830c9017 0x202c232857106be 0x1bcc5c684bb1042) (w 0x1b342be82a308da 0x231c3ed831b0dd6 0xf1420442a38f5e 0x1b363eb8af68afb)) (q (w 0x1ebe32d81410dcd 0x4fc09789fb0ced 0xc6c37582a30dce 0x178a151c2a30f5e) (w 0x16545a9431b903e 0x1f6e18e87948f5f 0x97a405c47308b1 0x23c08b482180fe)))) (q (q (q (w 0x274e25784da918f 0x275e1a6819f0a01 0x1f24fdc3810065 0x12e43e549fd87e6) (w 0x7e40c184ba9457 0x26c3824a2d836a 0x29e6499848f0232 0x1b8a54ac48f094d)) (q (w 0x2b660fe820903f2 0x1c1424788750955 0x2c162dc870e95ef 0x90259cc9b70cb9) (w 0x63c0e2837707ce 0x45a071c0e501c6 0x1acc33c8043011a 0x504097813f0cba))) (q (q (w 0x69c0f240e58236 0xe5420184aa838b 0x2bda120c49b0bc6 0x19741d586ff01ca) (w 0x100402880430e06 0xf9e4e086fc86ef 0x100e1d580e50955 0x20da57bc28d0e25)) (q (w 0x82441b4b638752 0x108c20186fe96cb 0x4420f87030cba 0x12dc00680510086) (w 0x12a21bbc3770e0a 0x2cbc20d440388e6 0x6d415c44b78922 0x2de65978a4096d3))))) (q (q (q (q (w 0x2d2597c11b165d 0x8740ae819b13fa 0x2c0fd81f90396 0x2de4597841f002e) (w 0x27f61bb81170236 0x8444fe87dd106d 0x46c38986ff029e 0x16602c8377022e)) (q (w 0x27f638984370955 0x46c02c81430cf2 0x7e202cc377022e 0x12e42904b2f8026) (w 0x4fc3ef871296f3 0x1c0a5bdc08d0cf2 0x2dec37f4b7d8746 0xd541ad8b7c96f7))) (q (q (w 0xe8c1da836a96fb 0x2df44054b7f8742 0x6d434a87070e1e 0x20640fd80cf01aa) (w 0x17542f086ff0fba 0xddc009801516f6 0x4c56c4b7b8176 0x2dee5bd83770dfe)) (q (w 0x1c4a5bec4370e25 0x46c0a386790f5a 0x1a5437e82c11032 0x2dec08b86ff028a) (w 0x2e0606a865d06ee 0x264c19584630745 0x107c1f687f89717 0x1b8a5c6c9930656)))) (q (q (q (w 0x7f45bf82091252 0x2dfc00b8ad896ff 0x27f256cc3770dfe 0x36c56c87030752) (w 0x5140a386790236 0x45c5c08707091a 0x27f632e837716f6 0x45c0a38b7d0cf1)) (q (w 0x129c32e837716f6 0x19740a2869508e6 0xddc5bd81170236 0x1c1c06a83e695b3) (w 0x27f40a2869515b2 0x45c08d865d0dfe 0x1c121f3c37716f6 0x27f6482848f171a))) (q (q (w 0xddc3858b7b07ce 0xddc38589fc87cf 0x1c342a0805893fb 0x1c2c5c68ac90e06) (w 0xecc43a83e706ee 0x41c4fe83e70846 0x16608389fd094e 0x19e43898437136d)) (q (w 0x16423986950286 0x16608389fd07ce 0x1a54160821105e5 0x35406886fd1032) (w 0x1661f380590e0e 0xf9a4fec42d1529 0x1c14216848f136e 0x45c04686790136))))))) (q (q (q (q (q (q (w 0x16637f837700b2 0x19e254ac13b0dfd 0x46c08b8a95011a 0x1661bb83e700b2) (w 0xf9e216848f0955 0xe8454ac3a90e05 0x16408c8015074a 0x19e421684ab06ee)) (q (w 0x123c08a811b011a 0x16408c809b0e0a 0x824179437786ee 0x7fc10185e895b3) (w 0x13b428c81fa83ff 0x11cc51a42038306 0x1efe1b087be96f7 0x92615a82490571))) (q (q (w 0xad25bec28b0be1 0x20e43714b7f81a6 0xd342a085450e1a 0x4b44db4b818686) (w 0x1340728b38972b 0x14e437187f90dfe 0xc0c2ee84230e16 0x3965c087030686)) (q (w 0x22ca59cc00f09d5 0x11cc5444b81851a 0xfdc1f685709733 0x177421189b69737) (w 0x2e761bb86b3025a 0x197402685390dc5 0x1c0a5cec3a1173a 0x2e765ce8b9f8a6e)))) (q (q (q (w 0x1bfa5d0c04503f1 0x6d415a4ba38fca 0x2e9e25c8b9a974b 0x2e741d284231745) (w 0x1c3a5cec3770d66 0x2d4c3884ba38a66 0x2ea600b81fa96a7 0x3945a98ba7087d)) (q (w 0x1c3419487050846 0x175c5ce830f0a6a 0xcb43864b538bba 0x2d54195843e9757) (w 0x2e740728b530e0e 0x7e447981fa81cb 0x1c3c29d8baa91e7 0x1392072cb9d01ca))) (q (q (w 0xddc3594b5382ee 0x3960728b9e973b 0xdaa5d5c0550741 0xeac50f4bad86f6) (w 0x14741bf8366975f 0x110a5d9c5211763 0x59a220c4410606 0xb7c2f144438e16)) (q (w 0x2ede02681f8976b 0x2e9c511834d0619 0x4420f4bb98972 0x7ca5dec1171777) (w 0x3c0f9417782ee 0x16542be4bbf83ee 0x2f061ad84588afb 0x2f0e11e86450afd))))) (q (q (q (q (w 0x178411188211325 0x1b2c14384630bb2 0x24841af87d7125e 0x124c45d83fb1056) (w 0xab40fd89449043 0x86c1fb85cd0c82 0x248445d85e10ff2 0xcac4c9800d129a)) (q (w 0x34c348813312fa 0x177425888210d6a 0x118c23083550ba6 0x1b2c1438923128e) (w 0x24841af87d7125e 0x124c45d83fb1056 0x15c42bc88da9043 0x134c25d88210d92))) (q (q (w 0x24bc36584631246 0x20ac490835f0fae 0x208624988bb07f6 0x1b14194897d163d) (w 0x1b2c49782871042 0x17641af84630fae 0x20ac49083fb1176 0x247a410c4230926)) (q (w 0x13ac32c894509de 0xe8c007804700a6 0x124c49083fb0652 0x146c41f89c6923f) (w 0x190410d492f938a 0x24cc09b827504f2 0x79c069816d0d22 0x19644a2820b105e)))) (q (q (q (w 0xdc007804700a6 0x22d42ee85e10746 0xf4425e892f128e 0xcac4c983cb123e) (w 0xfec490882b0926 0x200c3cf84691176 0xfec45d832b083e 0x2862417c82b1242)) (q (w 0x119245ac4211302 0x20ac18683cb1426 0x24ca497c8bb07f6 0x1e7c2338821013e) (w 0x22d44978399082e 0x22ec18683cb1242 0xed41db882b07f6 0x6ac28743b59242))) (q (q (w 0xcac023839c916b 0x251619584f4925f 0x25124a3c87308cd 0xed649083fb076a) (w 0x2084499809f07f5 0xcac1fd84170842 0x34417482188ce 0x24ce1268232905f)) (q (w 0x25360fd81a70a25 0x11924c0c28d0c81 0x20ac49083fb1042 0x286610885589043) (w 0x1b2c10d83b309e2 0xed61da86590bba 0x208423e800d0ff1 0xca445d89e91022)))))) (q (q (q (q (q (w 0xfec49083b50d8a 0x12fc4fa48219056 0x1b1419488bb1246 0xfec1e88921076a) (w 0xed4362891f1056 0x20bc1d1491f9042 0x24841da86c50652 0x4c539482f87f6)) (q (w 0x248c1af84bf061a 0xf2c48f841f105e 0x20ac45d882107a2 0x24841da86c50652) (w 0x17321dac49307f6 0x6ac28943fb8a62 0x20ae02983a29043 0x20be0fe89c10435))) (q (q (w 0x20ba45dc11b03f2 0x24b40fb482f8236 0xa04178491f905e 0x248e140825e9243) (w 0xed2496cb97083d 0xfbc59f4bc58136 0xd0459fc46b08d2 0x219448d88f2978f)) (q (w 0xed404d80150026 0x2f260ad81ba9237 0x15dc2b8824d0461 0x20be41781f69797) (w 0x21945d6cbad0741 0x211e42383a0979b 0x2f3e195899310ca 0x13c48c8ad30769)))) (q (q (q (w 0xf442bb4bd1876a 0x15c4126857697a7 0x6fc473424d87a2 0x934118857691cf) (w 0x247c481424d87a2 0x2f4445d897d07a2 0x1a7406a87190176 0x1d3c04d811901a2)) (q (w 0xed4485804f091e 0x1784491491f8922 0x5fc45d49238bb2 0x34408487190d3a) (w 0x242c24883b501aa 0x2f4648f890517a2 0x24145e8804f1075 0x12443a783b5123e))) (q (q (w 0x60413a491f891e 0x247c02a8a0097a3 0x24444b24bd5876a 0x7e403186650436) (w 0x4c0468a790742 0x46c5ea809b002a 0x15424781150232 0x1da24b2c91f076a)) (q (w 0x5841188577121a 0x20bc38281a70376 0x21941b284630976 0x22ec0bf80170306) (w 0x2ec24788890d3e 0x35448d811701a2 0xed448f805512ca 0x264c2318864905f))))) (q (q (q (q (w 0x35448d882f0656 0xed448f805512ca 0x15404d8bce905f 0x2436056814e9177) (w 0x20bc3b788bb0ebd 0xed4247848d123e 0x26c4ac8116905f 0x1a1248dc81d076a)) (q (w 0x4d44e0491f827e 0x264c1f6841e92b3 0x9dc48249658656 0x146a53cc21f0446) (w 0x14825adc52116b6 0x69c0d589b315de 0x20bc37585d30bb2 0x86a4d9c9030922))) (q (q (w 0x29e44d98951040e 0xf0423183d11206 0x3c00886630842 0x35408687190086) (w 0x1d3c01b891b076a 0x124441786eb091e 0x240c08983b49207 0xca42764903801a)) (q (w 0x26ce43782f492a3 0x29e61b2882d0ecd 0x240e1da80511205 0xed226fc30f09bd) (w 0x2222577c903022e 0xed42f080d5124e 0x246c09983b5022a 0x2442493c9030436)))) (q (q (q (w 0x281c34f4911891e 0x2343418911124e 0x123c481891b076a 0xe8c5e3839e9207) (w 0x26448187049223 0x26c577848f076a 0x1482481c3b515de 0x82c0f1491b86ca)) (q (w 0x41c4348b8c924f 0x2162434c903076a 0x82c32f4aef8412 0x41c5c58868978f) (w 0x1552434c903076a 0x18242f44b8b89de 0xbdc3118316979f 0x188e10489b0862f))) (q (q (w 0x188a5eac383077d 0x2f1408c4bd78bc2 0x1dea434c869076a 0x2f1626584cd16a2) (w 0xca44bb884713d1 0x2f660b684dc908f 0x1d525edc4b109b5 0xd1420f4bdd8922)) (q (w 0x17843dd4bdf869a 0x2bba3ddc9030236 0x240c08d821b0582 0x124438c882f136a) (w 0x344248869d01aa 0xed4434890b0232 0x2bbe25e8b5a90d3 0x21a25f0c4910d01)))))))) (q (q (q (q (q (q (q (w 0x2412434c3b50136 0x1904056895d04ea 0x3c008841f088a 0x46c2f083010436) (w 0x2b841e5882f136a 0x21a448183b50216 0x26045f0410b9216 0x178410d80110d9a)) (q (w 0x2f7441789b50236 0x241c4348903076a 0x44276410b8216 0xc8c20f4905801e) (w 0x242e10481e4920f 0x42a4aec1c50a3d 0x42e1da886900a2 0x20be085882f10cd))) (q (q (w 0x17762ee85e114f1 0x219e068848508d1 0x177443389590d3d 0x24641da88890436) (w 0x82c247810b103a 0x2644d945dd905e 0x240c08d85e10436 0x35408c882f0416)) (q (w 0x21a6085881d076a 0x17724c0c01509d9 0xed4028848f10d2 0x1eea2eec10b1232) (w 0x1c123ddc82f0412 0x35408c8bd70132 0x1a0c34f87bb0e36 0x12c0a381450436)))) (q (q (q (w 0x46c1da85dd0cca 0x42c40e89191206 0x28022eec48f105e 0x23434147bb81aa) (w 0x254c159821f1246 0x46c2f087bb0e0a 0x86c06a811900fe 0x177401b848f1206)) (q (w 0x1eee085881d076a 0x1a7a434c2090435 0x207408d80d11382 0x123c43487bb1112) (w 0x42c1da8903105e 0x46c42c481d8436 0x1c1248cc21b1206 0x50c3418a010c46))) (q (q (w 0x207448c82c10d3e 0x21a43dd88890436 0x178424785dd006e 0x42c481811b076a) (w 0x5a40f1410b905e 0xed604c82748437 0x2dca2eec3ef07a9 0xf3c4a3426784ce)) (q (w 0x14446647bb861a 0x20be10382f2903b 0x9da3efc7df0eed 0x22260fd8869855e) (w 0x240e28e837f0a41 0x246629b83ad1431 0x1ad429b83ad1509 0x1962491c7190cbe))))) (q (q (q (q (w 0x198a4dac03d0082 0x26d64da86bb0072 0x1562450c8a10545 0x223437f4a19875a) (w 0x167420447dd8fba 0x4b4330488d8116 0x16745054a798d6e 0x282629b8a089417)) (q (w 0x46c037812f14f1 0x2f76104872c97af 0x2f8639680410d6d 0x2f8e2f085d51015) (w 0x59a5f2c78302cd 0x13c08b4be78e42 0x21743594be9811a 0x17842ea845890bb))) (q (q (w 0x2fb61e28a8897d7 0xb9617482e50df9 0x21725f7c35b17c5 0x6bc5df42e585ca) (w 0x180a5f8c6c302ce 0x1af2301c7a705be 0x1e9e211842b0836 0xa441478bf11161)) (q (w 0x2fce301886d0d6a 0x17843d3814115c5 0xf5a3d3c0530d76 0x17345fac45f07de) (w 0x8bc0fd87a70c26 0xac40bf80930cb2 0x1b2c0e581d70426 0x21b435a8bf30d6e)))) (q (q (q (w 0x59a3d3c8b10c06 0x1e9c15a4bf78d86 0x2fcc5fb81cb03a6 0x1ad43018291051e) (w 0x6bc0b347a790da 0x25e25fcc73517e7 0x2bd44824bfb8bb6 0x17545fd873703f6)) (q (w 0x87c39e82790bb6 0xac4117873b04ca 0x22c4147829117f2 0xb7c301886d0e2a) (w 0x1eac2564af58f4e 0x19842368bf514f2 0x22c40eb82130b9a 0x59c57a857903e6))) (q (q (w 0xac415a822f04ca 0xa445fc873d0e6a 0x1c544588603051e 0x1eae43687a705be) (w 0x1eaa57ac73502cd 0x2bd44368715059e 0xa3c14887a705be 0x24c13b47a78c06)) (q (w 0x74c5df47ab82fe 0x2fee02781f897eb 0x4625fec04f1291 0xeac4194bff809e) (w 0x300e1d584a89803 0x2bac602c0ad022d 0x2f345f7872c95d7 0x2ec06a86990e62)))))) (q (q (q (q (q (w 0x140c5f481190286 0xa4a603c08d009e 0x30260cb824704ca 0x302e0c281830fb9) (w 0x17842ef83ab1579 0x303e3e98714981b 0x1f72608c32d0031 0x12e42764c13809e)) (q (w 0x1cdc18a872e982b 0x306625c84e4982f 0x2bd4170828f0dfd 0x6c40cd8c1b8e2a) (w 0x30760fd81f9036a 0x75c28e84f113a5 0x6d40d88c1a983f 0x308612782b09837))) (q (q (w 0xb8438a8c090526 0x30740cb8c1b0dfe 0x1cf460f87369847 0x308c147818115ea) (w 0x5a40cb8c1b03ee 0x306e2ef85db183a 0x30760cd819703e5 0x306e3d3804f1835)) (q (w 0x1a6428f83551015 0x2ec06a80cf0e62 0x6cc29682cf056a 0xa3c148871515ea) (w 0x306c37387dd05c6 0x202e3d385e10baa 0xdf460dc5890b99 0x289a60fc36b060e)))) (q (q (q (w 0xe1c4014c23828e 0x7745f780310e5a 0x1a6460f8c230432 0x2ec06a80cf0e62) (w 0x307e1678739056a 0x46c1d487fd0955 0x46408989870022 0x23c2f08c1f055e)) (q (w 0xa4457a873d0f4e 0x307e405822f051e 0x307c5fc804f03f5 0xa4414787a704ca) (w 0x11cc08d84ac983f 0x1a6408b87fd0cc2 0x3c00b8c230e62 0x9dc15980d5019e))) (q (q (w 0x1cf43d3808f183e 0xa3c1488af5059e 0x1ff618784ec895b 0x308c330879711dd) (w 0x148c0e881d7177e 0x1e9c04785df095a 0x12b6147829115ea 0x13c42ef85db17b5)) (q (w 0x1cec4b4857297b7 0x1cdc25d84f117b6 0x176c13b81690302 0x23c405873904f2) (w 0xb8c373873d0f4e 0x99402788f297b7 0x1b9c3d3880b17b6 0xb8e256871505c6))))) (q (q (q (q (w 0x2fe2256c5d517d9 0x2f6e0fd81f90336 0xa4a5f6c2cf1669 0x2f6e5ed8bf9832e) (w 0xf4a603c017180d 0x308c10e4c1f87de 0x5840468c0703f2 0x1e9c6098bdb02ba)) (q (w 0x1c543ee880b0e72 0xb8e17186ff05c2 0x23ca405c2470465 0x14725edc1fb0362) (w 0x30960d88c078a5a 0x309e0d789490569 0x2c22614cbff0f4d 0x17842ef87f10bc2))) (q (q (w 0x14437583ab0236 0x2b408981470cb6 0xb8c16e87a70226 0x2343d381191852) (w 0x91c6104b098f4e 0x30a61e08a889843 0xb6c58480590f4d 0x5fc0fd405985c6)) (q (w 0x1e9c02780591857 0x1bb46148ae0985b 0x26ac37c8473095a 0x23c05d85d5001e) (w 0x1a4c50e86ef00b2 0x2c243d38831019e 0x30be61682e305ba 0x298c575c08f15d5)))) (q (q (q (w 0x1bbc23985e10782 0x1a4c02c8139143a 0x2c243d38831019e 0x11cc54482e305ba) (w 0x33c3498c2f14c7 0x30b450e88310dde 0x2ec17182dd0baa 0x12b250ec7a71612)) (q (w 0x1dbc3c184ad88e6 0x5fc0b389ab0d4a 0x33c16e8ae5011e 0xb6443c8be701aa) (w 0x17545314c2d8176 0x1a4c06a86ef0176 0x30b40d782dd019e 0x1641478291143a))) (q (q (w 0x298e3d382e31612 0x298c0288bef0dd5 0x6bc37786930dee 0xb7406a80cf0366) (w 0xa4450e8c2d0176 0xb8c5848059051e 0x5fc5fd4a638f4e 0x72c531883117df)) (q (w 0x1641478291185a 0x28743d382e31612 0x3c6028a4694c7 0x23c1578277002e) (w 0x2bac1e880da980b 0x2fa402782350286 0x3014418828f0f56 0x2c2402c8a1d14c6))))))) (q (q (q (q (q (q (w 0x2e6202cc7a705c6 0x1bbc34982e38baa 0x1ab421b86728f4f 0x1ddc21b8684943b) (w 0x2bae4188c0e94c7 0xa640bf824704ed 0x2baa584c05915d6 0x2c240cd819717f6)) (q (w 0xb8437f4c0f813a 0x115a40cc8190e2a 0x10dc40a445788e6 0x30b631c84b4902b) (w 0x2062569c04915a5 0x5c4964819981e 0x16414a4c0f92fa 0x30c60bf8888985f))) (q (q (w 0x13c04d8119185e 0x178450b4c2f9032 0x11ac4ca83689867 0x30de04d8bfe986b) (w 0xb6c3874c3981aa 0x5fc13b4c3b8e72 0x30fe0678c36987b 0x2b9657a82dd15c9)) (q (w 0x2e663988b990d31 0x20640cb8c210531 0xfb45dd4c4180b2 0x19844ef89869777) (w 0x277c3754c438bc2 0x108c62182dd0cb6 0x17840288011083e 0x46402181130236)))) (q (q (q (w 0x206404e82770556 0x2b8232dcc2f0fba 0x1a62496c011125a 0x1a4a4efc731142e) (w 0x285e2f086ef142e 0x108c50b82dd13bd 0x1a624efc5e10836 0x17842ea873108ae)) (q (w 0x1bbc22b8692942f 0x277c1e08a1705ba 0x46c05d80d5019e 0x17842ea81171076) (w 0x30bc3ee809d1032 0x277e04e8bba88af 0xf5a50bc0d50569 0x115c50b8ae113be))) (q (q (w 0x206462089ab0cb6 0x115e61787dd013a 0x20ec157897d04ed 0x277e04e84210022) (w 0x129a5ddc0590531 0xcc07e846d0bc2 0x108c08d84450602 0x1ec5dd815b029e)) (q (w 0xfb413b865b048e 0x10c008841f001e 0x277c04e81130232 0x206461787dd08ae) (w 0xb743d3407b80b2 0x35406785d51732 0x277c1e0807b0176 0x30bc40c87dd08ae))))) (q (q (q (q (w 0x115e01e839480f7 0x156232dc3150e05 0xb2c15847a78bbe 0x1f7402781149033) (w 0x2eca5ccc0cf13bf 0xb6c3864bb3836a 0xb6c2214bbb8e6e 0xb6c34c4c2f95ea)) (q (w 0x2ec5f54c418d2a 0x1cb45f5c47306b6 0x140c08b8015179a 0xddc16d80d50e62) (w 0x4c08b4c438fba 0x31046218c3b100e 0x277c5cc87dd009e 0x2e660da852093bf))) (q (q (w 0x180a61dc523111d 0x117c60f49df93be 0x307e0c181f888bf 0x5d45d04c43920a) (w 0x311e0d78bf7188b 0x311e623804503ed 0x8540ba804503e1 0x2cbe0068b2e9893)) (q (w 0x75c0ad816117e1 0x8bc5fa82b097e3 0x312e29c855897eb 0xeee1dd83010779) (w 0xef60ad81bb1839 0x31362a182091345 0x12aa5bfc2d116fd 0x16d435f45d38ba6)))) (q (q (q (w 0x16f455d4c4f8d92 0x31460858a449577 0xf142b34c53885a 0x315e43f85e298ab) (w 0x140262cc0d308cd 0x31760d08c5b869a 0x317e1a683430f99 0x2d142c28aa70461)) (q (w 0x5400b8367060e 0xcb4193832f1446 0xf3c5124aa78972 0xd8c631c30d18c3) (w 0x12e43618327154e 0xd8c4df830c954f 0x287a4dfc4b90d86 0x1adc0a083b30856))) (q (q (w 0xdec1c080690cb2 0x288c0cf89bf06ce 0x24140058bf70d7a 0xabc0d9832f064e) (w 0x1aec25c8aa7045a 0xf4a4dfc6cb065a 0xcbc193830d06c6 0x1b0c4df85771442)) (q (w 0xc9c63149bf8972 0x12e436189bf1206 0x12e44df890306ce 0x297433a4903865a) (w 0x6841e083f3016a 0x2e9c2c185010ae2 0x288c005801514aa 0x125c19786bd10fa)))))) (q (q (q (q (q (w 0xc3c25c86c30d7e 0x2bfc365832d0d76 0x296c32c49bf9206 0x2204280819f00d2) (w 0x3184186838b070a 0x288c27789050016 0x148c19686bb0d86 0x26fc25c890315fe)) (q (w 0x60c0db4327864e 0x14021c5c573045a 0x21fc55c49038602 0x26fe36581850d66) (w 0x27d44df80b50ce9 0x15e43e684ef0012 0x94c361801304aa 0xc9c27681610716))) (q (q (w 0x249c32c438b8972 0xd2c1a8890500d2 0x1ac444f85010a72 0x72c0e781b10366) (w 0x5a40d3838b17ee 0x1f3425c84ed0332 0xa1c12e438b864e 0x5a400980b50cea)) (q (w 0x21fc42e86b309da 0x8ac11682470496 0xd442c28573043e 0x1b2c28089f517ee) (w 0x13b40cc86c30a5a 0xe2c28e83270f9a 0xd941cf43278972 0x1ca4218867a8717)))) (q (q (q (w 0x21761a585008d63 0xb8414d837705c9 0x2640bf801885c3 0x10b434742e5809e) (w 0x10dc341487f8856 0x2aea43fc87f0ed6 0x10b4346489f88e6 0x26fe11a826e924f)) (q (w 0x287e08b800f04e9 0x295600f8095016d 0x1b1452dc3270d91 0x7e252ec58d0b16) (w 0x155a553c19f0332 0xb6c3974ab98422 0xc445634abb8e0a 0x1962563c4c505ee))) (q (q (w 0x2e257fc12f0282 0x1043814ba780ee 0x318e29f85e298c3 0x18c2416c53f1059) (w 0x2154301463183ae 0x29e657f8a7890ab 0x223257fc55d1785 0x12542be488d893a)) (q (w 0x2f0e0468c228afb 0x2a2a611c09f1879 0x125c3294a8b8876 0xdb61a4836c8ca7) (w 0x5aa52cc49714b1 0x124c5da416b8b22 0x286629b8a188927 0x193a45ac5bb1169))))) (q (q (q (q (w 0x4045eb464f891e 0x188e16d8622976b 0x2b825ebc2dd1215 0xc545634ae1801a) (w 0x2a0e24f8a82958f 0x116a55fc49d157d 0xb740f24c65892a 0x26c616d89b098cf)) (q (w 0x1902634c49b080d 0x12745594c6b85ba 0x71e29a81c6893b 0x180a559c48d094d) (w 0x121c5454c139826 0x282e2478a0a9517 0x2c9224ac4950f5d 0x14fc45a47af8922))) (q (q (w 0x2c962468b7a916b 0x2f5a571c49115c5 0x14f44ee4b7b8a72 0x31be2488ac298db) (w 0x2a0a51ec4971479 0x4fc3d64a838a6e 0x2f3602a8bcc98e3 0x14c2562c58d1589)) (q (w 0xeac22b4c7383a2 0xdaa22bc48f062a 0x5fc594446188c2 0x28a629a8a28891f) (w 0x217a63ac46d08cd 0xd94488485f8392 0x195c1d5869c98ef 0x31ee24a873098f3)))) (q (q (w 0x2baa63ec17f03f1 0xb8414d886d17de 0x2fbe2678a9a95d7 0x319263fc31518d1) (w 0x1a62640c39f06aa 0x29cc2804c838266 0x3413a4c8589ca 0x32262ed8840990f)) (q (w 0x286e2f085db1435 0x44a645c56f0979 0x6dc28e4c8d811e 0x18fe31f84f8991f) (w 0x1e9e57581fd0f4d 0xed23e9c2d90fa5 0x21b41708c9182fe 0xc938fa6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652362),(44,12416393279),(61,118209916428351),(113,9135411188751258165245873797788206449078548275226),(114,119309226336310),(119,121508115734677),(133,95),(171,194621209395299),(172,14905419600110310195234),(181,4464607518428148195369),(183,1324114368627277863),(184,1324114369164148775),(187,1040428282691272873),(214,10994736881380184383498),(226,6309281903255759478798),(227,2454434036463710244688289382072386),(236,129206173802669),(255,117269494144196338226946082),(257,8671010157771131052174),(268,11879694480),(269,6161707950666083065898),(275,11289920815357093109778),(288,302090618255765989608212660238),(289,20106967042861848192901968291642802242),(292,102816485294234),(294,8966135553749580988598),(307,7637785313064145641626),(330,12416630936),(331,4464643554371254550553),(337,95663820357678),(368,12214329403),(369,409872650295549978),(370,891813343278653576),(383,14794739153262386675778),(395,30226318708691662164000839),(396,1468229558850879559),(397,8486466111304243068990),(403,1094503917570736158),(408,977347647512576056),(430,12175328519691929477130),(438,1089990971021205705),(443,12215115830),(453,1058466322915647630),(456,1226685282260015467361762109561884892551757890),(467,423386748786647072),(474,101167352037535),(477,14027440272),(478,1053944579802652841),(484,12470512453668838203410),(499,47834124779545),(509,9003065071243036688556),(513,423388398120861725),(517,531473140380385302),(531,122408203798455938494070850),(544,14564376728),(545,819754099772031030),(553,36876185524866912287866959),(555,4058747614811778310161),(559,121510397894811),(560,1053963822531436699),(573,247616118703174372530829410332),(575,1026942225773822109),(583,1089973376687399062),(585,549504033107746847),(586,517963990832963654),(588,414381198463688735),(590,292187097978407962403097796633),(598,4243161012352271491098),(601,194620672491619),(602,194621209362531),(603,7933045790085596438560),(605,15705358563),(606,16242229475),(607,16242262243),(623,7342335626572483805222),(627,1044962122311262374),(634,114363102445713),(636,13282196222757367775272),(638,15638249672),(639,15638249640),(640,15638003880),(660,269902968788159846498022473772),(664,130307833036972),(702,517963990832963606),(703,1675403390463148084),(704,1675405039931916340),(708,134706416484532),(719,123314861355260900778098742),(728,134706483552362),(735,14352120894779474788410),(736,8929264583050610270409),(745,67625871343648),(750,133055739773139),(754,1751936541212688394),(755,6604465837232600956950),(756,14315123789751604543522),(757,2312442300355490579888528234397714),(758,1823994135250616330),(759,8295777903114884582873340615868434),(760,15089887040847405711394),(763,3318037),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,14499591248083033849922),(768,14610375311811408511034),(769,12215107647),(770,3186983),(772,3186987),(774,3186995),(777,16443400371),(778,14315123807345938333762),(779,3187043),(780,4538295406734017486879),(781,3187015),(782,14942313105852063088706),(783,15052993570294320398402),(784,3252579),(785,292764215503224857),(786,3318087),(787,118761685852310),(791,71032804608569404544401561),(792,130307833077937),(793,544971292731129894),(794,5302206478),(799,2434149150677748454006948261855266),(800,292768064398024736),(801,37178785752499914044407826),(804,48383813476369),(805,396364600662482975),(806,66527366152217),(807,47833453879321),(808,116560246276245),(809,3948067152569081397327),(813,7600878270131204579382),(856,837753099548024890),(870,8412683683694915084441),(888,114904870944799),(970,1094495120471548102),(971,11678122033),(972,495439944778072134),(973,5302206534),(974,15436726383),(975,125359158403281),(976,126453501706321),(977,113813011112078),(978,127008090284185),(979,57179973869627),(980,118761685925959),(981,100617260753049),(982,4464404833902377828377),(983,6174662688),(984,15436464239),(985,2398355983548618637329),(986,35667370426252419142180911),(987,545000433883209784),(988,126454038577241),(989,8966144560948097646746),(990,1058459725644046478),(991,1058459725644292241),(992,292768064397901841),(993,4353927049037618855995),(994,86871082934302),(995,8670992145571644792974),(996,119311240405144),(997,1040456873416392902),(998,1094503917638443206),(999,118761685827727),(1000,118761685909711),(1001,11677458491),(1002,118211594469529),(1003,1026940026482163865),(1004,66528238952536),(1005,8966104026902922125513),(1006,12215238719),(1007,65889777875698621601808409),(1008,4464643554371321733175),(1009,48383880593439),(1010,48383880863775),(1011,8670739917045080899614),(1012,6161744005855139651682),(1013,100617260548239),(1014,101167352111254),(1015,1026940026280878283),(1016,4381532836666137127547448691654735),(1017,101167352111257),(1018,1058466873409683663),(1019,101167352135703),(1020,8412692695292820635790),(1021,1026937277300465809),(1022,127008760971335),(1023,73450951463264434129682638),(1024,269902968788123804504984715298),(1025,13960339658),(1026,109412145684622),(1027,1058448728514674830),(1028,1058448729051619470),(1029,133053323591859),(1030,33249260347934903160397866),(1031,134698295418968),(1032,1040450275608510671),(1033,74055672631994579234283722),(1034,66526761918481),(1035,119859250684011),(1036,102816485359786),(1037,126458199482487),(1038,127007553347743),(1039,15436791927),(1040,36876296263881447094837295),(1041,12214788183),(1042,14362787959),(1043,15436529783),(1044,1040440377856114857),(1045,113813011087535),(1046,3947882487389555646478),(1047,2398355985747641892881),(1048,102266258858047),(1049,8043744274978979127376),(1050,4464607510730358857776),(1051,299614738435449638393766871072),(1052,127558852591791),(1053,968374535870169230),(1054,4058576464279895359526),(1055,118211527385238),(1056,545000433010802744),(1057,66527366414392),(1058,102266998014131),(1059,8523422700980246069390),(1060,1044962122311065775),(1061,292766964349403167),(1062,103914385440826),(1063,968361891486441614),(1064,8634067138824441004186),(1065,932341340871843994),(1066,100065155334207),(1067,55314591967526261657600136),(1068,292766965087731744),(1069,50582903848991),(1070,15638077608),(1071,18112759891526742782501747786997104674),(1072,1040449725382910154),(1073,120410416455834),(1074,932356186829086879),(1075,120410080534685),(1076,6899906536318566621334),(1077,113261912449102),(1078,10603716667),(1079,117659958689849),(1080,1040432131183337622),(1081,125359158419656),(1082,117659958714422),(1083,932341891634380959),(1084,963869287847886934),(1085,117660227395642),(1086,117658348347422),(1087,14362542169),(1088,113260301770782),(1089,133606032556210),(1090,16309330098),(1091,986391133402873998),(1092,56524034363536096271450254),(1093,1058448728581857446),(1094,396364601467789343),(1095,1062978718233223343),(1096,932341340804694166),(1097,16241320000),(1098,12214788160),(1099,133055269232704),(1100,1094504467595583658),(1101,968388282987126926),(1102,128657491705979),(1103,423388398255300637),(1104,927837191353647150),(1105,128653464559646),(1106,1044962120432017583),(1107,1040432130981970062),(1108,8929260079443331440723),(1109,8486340029205837258813),(1110,8929061886975671803965),(1111,113261375512640),(1112,11678236735),(1113,292764765326147615),(1114,486447590205251631),(1115,8929278060856559296542),(1116,116560246309013),(1117,1026938926433427615),(1118,16309330130),(1119,4058499894839288782862),(1120,133055269232743),(1121,8486340030308973068315),(1122,15704899695),(1123,824246703410585742),(1124,14295900304),(1125,35666521691354353029660697),(1126,127007553347726),(1127,36876480528639309231087642),(1128,1058460275534569670),(1129,716158662750707862),(1130,968361341596418201),(1131,12416630957),(1132,8486484158686758821927),(1133,66528238559257),(1134,103366643761203),(1135,118211393175694),(1136,65289669010057027776749704),(1137,113812742193233),(1138,102816753819802),(1139,2028404386888390116774549011972106),(1140,6899798441129872670736),(1141,128649974456375),(1142,33247858395380902785064974),(1143,60480387678225),(1144,114363102060686),(1145,1053944579131490446),(1146,851216067862134816),(1147,797172872333688864),(1148,52896629566719383340253216),(1149,83567246254135),(1150,36876480744837932821069866),(1151,837765196256469035),(1152,66527366144025),(1153,15638044840),(1154,15503999119),(1155,1040450275608436886),(1156,990912328639144095),(1157,4058576464279895359502),(1158,977382834770772112),(1159,33249260347934903093248014),(1160,8412701699742960402574),(1161,1062978719844098255),(1162,113810192195734),(1163,1058466322848465038),(1164,57179906777105),(1165,1058470171944542378),(1166,4464404833902042415136),(1167,981868287690809377),(1168,2398355985748178763801),(1169,7600896314770109022266),(1170,109413219557518),(1171,1089954680358510679),(1172,1058448728581857422),(1173,35667554709024130099240998),(1174,1089990971020722319),(1175,968388282987135121),(1176,711635265403674654),(1177,134706416238771),(1178,36876591447815424003498039),(1179,130299510521904),(1180,4058562945234340290574),(1181,1026941125658230984),(1182,134706416525492),(1183,33249260347934903160397838),(1184,4353683833214512390169),(1185,4464643520833666670617),(1186,118211460325521),(1187,1026941125658214554),(1188,103915594293390),(1189,96218677321870),(1190,433329189410821919893816623178),(1191,134706416500947),(1192,1040455773166624934),(1193,851216067862069280),(1194,7637677213477405655183),(1195,12282306713),(1196,292766414593564689),(1197,36574359970396518425747503),(1198,584378730387581885042152300558),(1199,1103448437078818872),(1200,1058466323049865370),(1201,1049405241550372920),(1202,118211795869846),(1203,4464643547774184783897),(1204,1103448437078949944),(1205,113813011087519),(1206,783705507382526032),(1207,35188197744665),(1208,113810661957786),(1209,972895730905194646),(1210,8080624275417260540046),(1211,1040449725315760270),(1212,545000433883340856),(1213,118211594215574),(1214,14430126247),(1215,1026942225639637192),(1216,127008760971415),(1217,936862535503962271),(1218,114363102478503),(1219,87420771614784),(1220,118761685573782),(1221,113813010833550),(1222,118211594494102),(1223,99517681959056),(1224,747680009636225049),(1225,118211594543254),(1226,120410617782426),(1227,1035894440654798904),(1228,1017922378577788992),(1229,569489294552019764384471973930),(1230,101716906582168),(1231,1026942225236984008),(1232,1053968764360220736),(1233,544996035299958832),(1234,97314161885264),(1235,73449991975806942420074552),(1236,134156726853683),(1237,1094477526070509718),(1238,544996034964226096),(1239,1094477526070542490),(1240,292764215570333721),(1241,64684246351570797366476832),(1242,927828394320977935),(1243,51682952347665),(1244,1094495120471548054),(1245,129207314784410),(1246,1026938926232289433),(1247,8929061902373466046630),(1248,292766414593589277),(1249,553978492321464352),(1250,1058466322915647686),(1251,1067478470241165512),(1252,553991138517336086),(1253,1094498968359362743),(1254,4464630040274307604542),(1255,127007620407462),(1256,8634067138824709456076),(1257,8375353294700285845542),(1258,986391685037965471),(1259,15638143153),(1260,8043627195683594027164),(1261,1053945129088696474),(1262,36876296263881448235851818),(1263,102816552321087),(1264,545000433077649433),(1265,36876185524866361928048666),(1266,531472589483401241),(1267,68916704768358342830153928),(1268,1040449725517127830),(1269,4501537030423508926511),(1270,4464643547774251966489),(1271,4353823445353052389407),(1272,129207784661197),(1273,129207784562893),(1274,1040456873416532166),(1275,133605830910133),(1276,716156463458951310),(1277,111611974123661),(1278,50583373611033),(1279,1099011914909311159),(1280,100615985512590),(1281,534855082268661278025188073498),(1282,932347937874485393),(1283,986376289995956366),(1284,7248609359),(1285,47834259185689),(1286,4058707078016749674510),(1287,102815746965565),(1288,120410483581133),(1289,121510465020114),(1290,599233709292125307270466224332),(1291,986391685037899935),(1292,57179906637841),(1293,3800425643785434161174),(1294,85772108242972),(1295,828762947488833686),(1296,133605831123122),(1297,15571149026),(1298,133605831123154),(1299,87971601760401),(1300,66527366496326),(1301,8966176092744169619654),(1302,8375664079363223412878),(1303,4464643547774251884569),(1304,87421510402081),(1305,70730683825120790760251596),(1306,423388948413816861),(1307,4464643551073793753158),(1308,1094477526137757862),(1309,995415378108162204),(1310,531483586009358398),(1311,134706416484531),(1312,14497276114),(1313,113813010128967),(1314,423388948413816857),(1315,118761685827751),(1316,531473140380483654),(1317,109413756493990),(1318,13356171447),(1319,60480387932208),(1320,101167352135847),(1321,12349530290),(1322,7969961814928823419033),(1323,36875705900513246224801823),(1324,4243215057748501389391),(1325,1058472916629209118),(1326,1058432781971808286),(1327,289712427268365160154757873716),(1328,824256049930616982),(1329,119856968712281),(1330,51683221241935),(1331,109413689344166),(1332,1044962122311065769),(1333,118208238706833),(1334,127558852821199),(1335,36875595084923220812709919),(1336,534854176828936409132123234440),(1337,127008761258150),(1338,127008761307302),(1339,7674566194725924225164),(1340,10604380193),(1341,7933054830278254051511),(1342,1058466873409683661),(1343,2398355985748245848089),(1344,6973711534709032681518),(1345,43435675607057),(1346,4058644027621698166801),(1347,56630687948874),(1348,549489738181656602),(1349,1094492921246490777),(1350,4501501001627026833463),(1351,10738720922),(1352,102815075917981),(1353,113811735707807),(1354,113261912137782),(1355,113810192195737),(1356,4501537037571341279294),(1357,8707921672962785788108),(1358,304568917292938240479640084502),(1359,846779546229530781),(1360,127007486197902),(1361,127005942538390),(1362,15638003897),(1363,128104850071694),(1364,4501550550019490693175),(1365,8523422707027896008887),(1366,4464643554371321733145),(1367,4353927056184645763131),(1368,7785057475544413298710),(1369,50583642505248),(1370,127008023134358),(1371,127008023134367),(1372,495455338007896081),(1373,117659958689855),(1374,33249408066022474269712398),(1375,4464643538428000198681),(1376,120407261962397),(1377,549504032034119742),(1378,544992185666773017),(1379,297137346941367964621597106216),(1380,127008090284182),(1381,4353949575832922734654),(1382,833201669352587296),(1383,986404330831208603),(1384,4353949575832050057275),(1385,968370137890807953),(1386,3948026620171965292614),(1387,2398355983548685688849),(1388,292768064666460192),(1389,120960976576587),(1390,114363102470286),(1391,133605831139541),(1392,14430126223),(1393,5906227232),(1394,810743601982406719),(1395,972895730301067417),(1396,127008090284191),(1397,11811676219),(1398,125359158263965),(1399,8929282604045249757358),(1400,118761684885575),(1401,8929206035155875692742),(1402,98967590600768),(1403,819690870134980633),(1404,824258249557745814),(1405,127008761372855),(1406,133605830860978),(1407,1819521877275213875),(1408,133605830877365),(1409,133053592027315),(1410,1053942376617959478),(1411,130307833053387),(1412,6863022061967606202431),(1413,127008023134361),(1414,62871706699349633019265160),(1415,127008023134391),(1416,133605361385687),(1417,1040450275608510665),(1418,127008022716505),(1419,118761685827743),(1420,1040455771018805398),(1421,127008761110687),(1422,8633927509641927180442),(1423,69822771741062090338271288),(1424,986391685037965469),(1425,1089973926376063130),(1426,50033685176349),(1427,87971601793039),(1428,1089973376687325334),(1429,1089998115900416150),(1430,1089998115900416159),(1431,11812593815),(1432,127008090284215),(1433,8929215044004330766538),(1434,8929070911221921120426),(1435,65288783422205408773849233),(1436,127558852591759),(1437,133606435258599),(1438,127005942538393),(1439,8412701700842472407194),(1440,1094478076094898330),(1441,53199119357155448965939336),(1442,9003105606939157643476),(1443,133603213639863),(1444,725115278295760944),(1445,282282369181081190045405478946),(1446,716158662750642318),(1447,932332544577454225),(1448,1044962122311327951),(1449,1044962122311000233),(1450,1058466323519676623),(1451,8929215044004330725581),(1452,8670996651920655474888),(1453,1058470170803519662),(1454,1103511116020621519),(1455,972886933268275348),(1456,8412701696994047139994),(1457,299614738435445134794139500576),(1458,299614738435449638393766862880),(1459,1062970472500002995),(1460,1058448728716075162),(1461,15089887047994768236578),(1462,129207314809039),(1463,118210788769875),(1464,127007553347729),(1465,113810125045910),(1466,118761685901462),(1467,1026942225639629000),(1468,1094503917571096746),(1469,35737282363406),(1470,1012671525831125987457279295522),(1471,120409073991837),(1472,4464404826203917377561),(1473,14564376781),(1474,103916332564659),(1475,6604483882421463040082),(1476,113808983597127),(1477,128100487495728),(1478,1026938926433222798),(1479,7637843837313205141535),(1480,127008761307319),(1481,127558852665527),(1482,51682952339473),(1483,133055538471123),(1484,1058470170803527855),(1485,133605831155925),(1486,12214255646),(1487,113261912383542),(1488,96768768655505),(1489,128655075172406),(1490,1058449279075868826),(1491,65288783476248604570755208),(1492,109413152407694),(1493,936862535235526815),(1494,8634058125027915120782),(1495,48383813484561),(1496,8670987648019868508330),(1497,8670987648019868377263),(1498,7674638245172531699743),(1499,932341891634348177),(1500,8966176092744169758924),(1501,126456051843135),(1502,972895727750733974),(1503,11812593834),(1504,36876185524866912287842330),(1505,10671562897),(1506,125908511481958),(1507,837748699420827695),(1508,128655344099497),(1509,1094498968359354550),(1510,8634058125027579388063),(1511,11031603344631304355874),(1512,1040432681274695830),(1513,1094498968963571890),(1514,121510062260368),(1515,495431696293117966),(1516,35667370430758767548620847),(1517,837765749569536142),(1518,113254932553775),(1519,128107534688406),(1520,927828388952268815),(1521,409868252249038874),(1522,1089970077414260850),(1523,837768498281513018),(1524,96218006151321),(1525,5718972598043170824221),(1526,8929066404873380405418),(1527,8671001163217602461900),(1528,8744598960287524306974),(1529,8412557569709665771688),(1530,8965959893570219778218),(1531,810742502202261534),(1532,101717040857255),(1533,96768768655519),(1534,103915594293407),(1535,96217939001494),(1536,65894353100627797011456017),(1537,423388947809566737),(1538,532370741000900062143799582873),(1539,129207784284330),(1540,12416606375),(1541,15503515711),(1542,3948013102774872055822),(1543,1089990971020861590),(1544,8523328098446211137672),(1545,12214984767),(1546,1094503917571063974),(1547,1035945567341568064),(1548,1094503917638443174),(1549,8929287102147990094004),(1550,101716571013289),(1551,127005405601934),(1552,102816753819818),(1553,118209782366383),(1554,129207784300717),(1555,842269349196808334),(1556,950326597759229978),(1557,100617059385486),(1558,224308023312483),(1559,819754099772031039),(1560,6899906538516851638414),(1561,409875948830457885),(1562,1053962723422486682),(1563,118209245339802),(1564,986406528444915871),(1565,1058456975657263213),(1566,100617260753046),(1567,968376735967207581),(1568,100066027626524),(1569,127008761053359),(1570,96768768680081),(1571,56523923687580201645121566),(1572,96218677321873),(1573,57179973746735),(1574,544994935452475439),(1575,1089990967195295774),(1576,50583440990233),(1577,50583373881369),(1578,36876591447815424607707186),(1579,55011954513092553654911006),(1580,990912328639144093),(1581,15638143144),(1582,15638143161),(1583,1094503917571219657),(1584,7600878243190485016591),(1585,4501537037571341140015),(1586,4501415429385480650778),(1587,4058576456583313965070),(1588,4353827965996922167366),(1589,35737886384160),(1590,4501487493027436552234),(1591,67078128787518),(1592,544971293200973849),(1593,130307833036971),(1594,120410617364573),(1595,8670996655768945770638),(1596,927827294809628700),(1597,8043298378478862778432),(1598,100617126535310),(1599,4353895520541424107599),(1600,515045623493308057539496787994),(1601,85766202204185),(1602,127008760987814),(1603,101167352037519),(1604,544992185666756664),(1605,126459072635059),(1606,824246703410593945),(1607,8707921672960638042284),(1608,101167352111263),(1609,12348547131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8414d80991611 0x198410a8c9310da 0xecc3e98aeb05b2 0x31961e28c649613) (w 0x1b12649c05311e1 0x32561878315114a 0x325e3c584f10f25 0x326639b89ad0e79)) (q (w 0x9b23d3cb090f4d 0x59a64dc17f0132 0x12f428e4c9d8f0e 0x328616c873c993f) (w 0x177c5e889ad0e6d 0x2bac0fe82e105b2 0x26b66508b090fa6 0x13c413b81810e6d))) (q (q (w 0x66c14c87a7048e 0xb8416c89ad00b2 0x26465087d315d6 0x229216cc2e110da) (w 0x1ec13842e192c6 0x1f4e1f8841a8f4f 0x9c2288c35b0a21 0x13bc274486d812e)) (q (w 0x2bae2658166935b 0x159a584c22902cd 0x17f43084ca18962 0x328e02981f88c23) (w 0x1032652c0d90569 0x2a82653c5e10bb6 0x6d45df4aa180a6 0x32ae1e885709953)))) (q (q (q (w 0x12a2656c0d308d1 0xb345844caf8272 0x7ea658c2b9056a 0x8bc1584cb3808a) (w 0x32de5848a52996b 0x9c2528ca511471 0x32e600981791612 0x32ee5e8800d114d)) (q (w 0x2fc428e8bf5097a 0x2fc616c86b5036a 0x7ea5fac01109d5 0x2cbc4d54cbd80a6) (w 0xb6435a88b10c06 0x2c245978276997f 0x1ad430181af0d86 0x30d2660c8b105b2))) (q (q (w 0x296420386bf0782 0x180c2f085db192a 0xb6435a88b1036a 0x2dbc2b344078d76) (w 0x308c0fc821f0022 0x176c2ea8b2f02fe 0x32225b7c6031162 0x330e3658c9584f2)) (q (w 0x180c66188490d89 0x1ad40da855b097e 0x258a662c8b105b2 0x331e36582790bb6) (w 0x2fdc25d82530ae5 0x8bc65f81730302 0x22c40d781b50c06 0x331265fc2d90d6a))))) (q (q (q (q (w 0x137c20f4cc5998e 0x1b1445b8cc50846 0x176c0b4818104d2 0xb6435a81b50bbe) (w 0x137e301855b1162 0x241436288b716dd 0x6d426f84bf03f2 0x156c45882d90d6a)) (q (w 0x9dc157840689bf 0x10c40d08053165e 0x241436286cb1982 0x16433a860303f2) (w 0x1ad40da855b097e 0x137c35e88b105b2 0x1b2c2188cc2880f 0x180c20381810d8a))) (q (q (w 0x1af402c86751162 0xd0c4bf440789be 0x286226fc41b0842 0x101c364497f89de) (w 0x9dc0f58407997e 0xb6435a88b10562 0x93c1678bf69433 0x164114829896df)) (q (w 0x1b1265fc2d90d6a 0x10c425f84ed1986 0x330602c86750d96 0x10c46608ab10ae9) (w 0x308c00a86cb0d7a 0x1fc1348bf704a6 0xac450c81af036a 0x176c4588b6f197e)))) (q (q (q (w 0x19d416c86b50bc2 0x101c0f945e180b2 0x1784458819b032e 0x178619784ea880f) (w 0x321a203c4070c05 0xc841ce4a19801e 0x101c5298602873b 0x2dbe50c894a9563)) (q (w 0xb3c5848603080e 0x1ad455886030d86 0x101c50c4ab185b2 0x2ac44584c878c06) (w 0x2fc45b78b089563 0x1ad430184070d86 0x32ea5f8c8b105b2 0x7ea65dc603080e))) (q (q (w 0x2fc445b8c870fd2 0x22c465d86c509e2 0xac436585df0bb6 0x1ad43018ab1196a) (w 0x2a9c5844ab185b2 0x1b0c0bf8a1904de 0x22c40d78603080e 0x2fc655882d90d6a)) (q (w 0x1b2c643c28d0c99 0x19d45f888490d8a 0x1adc30184070fe6 0x1ad445881b5097e) (w 0x9ba558cab105b2 0x2d1c5584bf18302 0x180c20382d90d6a 0x2ac61e08c74880f)))))) (q (q (q (q (q (w 0x9c413a817b1611 0x32ee04f827498eb 0x1aea65fc5350d89 0xc9c3634cc1862a) (w 0x232e14388ca9987 0x2baa662c09d17a1 0x31d2663cc21183a 0x139427681a1002a)) (q (w 0xb2c1594cc982f6 0xb644ef867a9997 0x333e3bf8166999b 0x1c0a668c75502cd) (w 0x1e22669c75702da 0x1b9266ac5430a7e 0x1a8266bc2a305b2 0xb644164cd98182))) (q (q (w 0x336e08584a6905b 0x233a152c5bb0549 0x33466c48cf8b6e 0x33761ad849899b3) (w 0x337e0b481a703e5 0x1c924cfc99f1481 0x1a0a670c5b70b66 0x1372671c08b0102)) (q (w 0x24aa26ec16d0b36 0x334348492b85b2 0x20c38d4ce5818a 0x1c12673c67b0d6a) (w 0x338e67186790106 0x59a674c2d903c9 0x5b445f4ceb8ef6 0x197c39186b50072)))) (q (q (q (w 0x1c4c0b6878c99db 0x33c608585e299df 0xf444ca84df08cd 0xd141a68794932b) (w 0xd041a48794868b 0x33ce24f83968683 0x239a67ac08b04c1 0x239e0f381e3004e)) (q (w 0x26a267bc09304e9 0x16ac31984db0af2 0xa340938c6a9353 0x301e0d98c0699f3) (w 0x232a67dc1b31969 0xd8c28f4cfd82da 0xa0409382f099ff 0x340e65c82749a03))) (q (q (w 0x34162a28041117d 0x101a16fc2df080d 0x14fc3ac4d0785d6 0x66c10b4d098a8a) (w 0x19c0ce82169a17 0x8bc2ba4d0d80d6 0xc542a083949a1f 0x26760b0899c9a23)) (q (w 0x12aa689c5bd08b1 0x7e268ac10b10fe 0x32a438d4d1782ea 0x346e02c8c909a33) (w 0x46c0978be90d79 0x15541d7885e9a3b 0xafc5a5485f8ab2 0x34743414b4b8b6e))))) (q (q (q (q (w 0x2f0c3324d1d827e 0x1a0c09781410d7a 0xbbc179828d1a3f 0x207c6784d218ed6) (w 0x347a691c53509a6 0x349617a8d1f827e 0x6cc693c957196d 0x349a694c7630a3a)) (q (w 0x1c6c693cd290a5a 0xa3414486831696 0x349413c828b10de 0x1d8c3b08d231a42) (w 0x1d9c3b584af0dae 0x349615e82f09697 0x55c31c85f10512 0x3474654871b0b6e))) (q (q (w 0x83410786ed1a46 0x1d845a581fd0412 0x2d2e3b3876b0dae 0x1cba18dc4d30635) (w 0x66c6484b4b9696 0x75c2e482b11612 0x1bb40da8ca90a3a 0x1cbc55d82dd05be)) (q (w 0x1d9c5a582d90e36 0xe825a5c4af0ec6 0x16ba691c047124a 0x191a251c2f50946) (w 0x914694c57f16d6 0xbc42d785ab0866 0x2d2c29d831a848b 0x2a4434f4d2b8216)))) (q (q (q (w 0x46c09781390d7a 0x21ba697c2f51a5b 0x1d3a698c279168e 0x154c50483a51a46) (w 0x82410886ed0cca 0x34ac282855503fa 0x14ec3b584f10e5e 0x3541e945059696)) (q (w 0x272c51085c50566 0xb7c55d89ff045e 0x141439782d90e36 0x12bc5a584b10ed2) (w 0x79c01381ac8a0b 0x10d41d3402783c6 0x2d2e59e8682874f 0x29d2691c55b137d))) (q (q (w 0x2f240f94a758306 0x56c6644bc9990a 0x2f42664c181190a 0x5c40f14d2b965e) (w 0x13bc0c184e49a67 0x67c0d08d2a9a6b 0x34de4248181190a 0x34e62828765095e)) (q (w 0x34ee4378d1d05e9 0x34945b54d3d9a72 0x1d8425986391a7a 0x21bc68e85050dae) (w 0x24ac6164d259a72 0x2f2415e816916d6 0x140c48e81fd05e2 0x34e4382886f1a4a))))))) (q (q (q (q (q (q (w 0x12bc36b87611a3a 0x1c6c3b585050eca 0x1bb41048d209257 0xa7c0f14bc99256) (w 0x6246428cf102d2 0x2f2415f82bd0be2 0x1b5c3b084b30c72 0x1c6c2828765095e)) (q (w 0x24ac37685390412 0x24ac3768539155e 0x26ca0c4c10b0e36 0x1d9425787631992) (w 0x2aaa495cd2d0a0a 0x18743a783db13e6 0xebc1d883a910de 0x1bb429c88371a5e))) (q (q (w 0x1d8c3b087411256 0x1dac0858765095e 0x18dc3b381891a5a 0x1bb231bc5050966) (w 0x18dc0fe82091952 0x16a231bc1890ece 0x15ee42f84330af6 0x34bc6988acb0ed1)) (q (w 0x18dc29981890216 0x24ae2998cf090bf 0x34d412249b38c6e 0x332443789b30b66) (w 0x18dc42f82090dda 0x1d8c3b081891a5a 0x14143b284af0dae 0xaf45be41898ed6)))) (q (q (q (w 0x8241798641057e 0x1b5c3b0871b048b 0x18e44128d390dda 0x347c282858b096a) (w 0xbd225ac76b0312 0x347c25a86379a62 0x34e43b486ed0412 0x1dac0c488250b16)) (q (w 0x13945538c848313 0xa1413e85f0896b 0x68452584ec84fb 0x1cba142c4e5190a) (w 0x332437641898312 0x1d8c3978abb05ba 0x1c6c2828765095e 0x1d7a0c4c18905b2))) (q (q (w 0x2d8c3a7450588ca 0x1c6c2de875f06ca 0x148c28e851b036a 0x155468e810b0a6a) (w 0x42c18d876b09e2 0x217e69b87650a6a 0x1da44d9cd311a5d 0x1d9c2dd85b30e36)) (q (w 0x14d4085831b10be 0x34ec3978d370eca 0x614142431b8e5e 0x217e539830c850b) (w 0x1d7c219846f094d 0x2d6c12283650c3e 0x1b5c3b087410e36 0x1d3c3418d270dda))))) (q (q (q (q (w 0xec41d48279051a 0x347c41b82f5075e 0x42c37685390ec6 0x347c32042458ed6) (w 0x1bb4397824510de 0x34ca122c7670636 0x2aae2f48a4b8c0a 0x1412565c539155d)) (q (w 0x11b41e0844906aa 0x153425385630a1a 0x16cc2bd85a70b4a 0x2b2c38d8d310ed2) (w 0x62436b87610e82 0xa24179810b0a72 0x1dac68f86410516 0x6ac52544498762))) (q (q (w 0x34c4293871b0bd2 0x162c2d087690aaa 0xa2414584490b1a 0x1d8468f8641106e) (w 0x1dac08585390dae 0x1416557871a8893 0x112414185911a5e 0x14e4085876b048a)) (q (w 0x916397831b0dda 0x1da218dc04d0715 0x1dac40f858b0972 0x14d459e87648893) (w 0x158e13c8b3c8a9b 0x1a0a2bdc6370e5d 0x9e4437828d0a9a 0x14e43768d1d05ea)))) (q (q (q (w 0x20022a6c76b0e5e 0xa2c68f82f3057e 0x15541d784a30512 0x12e43b284f10ab2) (w 0x1b5c3b08ad10ed2 0x1dac08582450e5e 0x12f2251c7670a9a 0x9e4437828d1696)) (q (w 0x1c6c6968d2f0af6 0x914397876b0946 0x128e12287670892 0x42c25185330a09) (w 0x140c25f872f1366 0x1992282c2450946 0xea41d9874f16e2 0x1dac68f8837074a))) (q (q (w 0x14cc25d85050bb2 0x1cbc12284a30a06 0x1d3c0268c1e848b 0x7f429a85370eca) (w 0x82437682110cca 0x452251c72f048a 0x2edc3a745058092 0x28dc26d831302d2)) (q (w 0x14a2189c4f10312 0x310c376452986f2 0x9140fe872f0412 0x12ac21985288a9b) (w 0x1d3c1d48a090f5e 0xc4c0b481f9009a 0x6243b0874109b6 0x844332820d03fa)))))) (q (q (q (q (q (w 0x1bb468e810b0946 0x13c439782450412 0x1534189c7650ed6 0x12e456887688af7) (w 0x128c085857b0626 0x1bb40fe8d190ece 0x1d9c39782450412 0x207c2248d368627)) (q (w 0x1bb43b38313104a 0xc4e39782450412 0x1d9427887e91741 0x1bb40fe81890a9a) (w 0x91410886650412 0x1dac18985330e5e 0x11260c18ba08313 0x7f40c484a38976))) (q (q (w 0x84433282090dda 0xc4c281872f048a 0x209469b881e8313 0xc4c28181890946) (w 0x82410886ed0cca 0x626397824503fa 0x2822122c2030745 0xd5431a431389de)) (q (w 0x153602988f28947 0x26aa2bdc05318f9 0x13c45345a582fe 0x18de00789aa8bb3) (w 0xb7c55d80991879 0x62439782dd0dda 0x1d860278a008daf 0xb7437682df055e)))) (q (q (q (w 0x1c6c55d86d70e5e 0x3242437c18905b2 0x1644ce49b3983a 0x26cc5848c91146f) (w 0xb7c37686d710de 0x1d8c3978abb05ba 0x6260c482d90e36 0xbc236bc1fd1239)) (q (w 0xb642f1486f85b2 0x292e1b0851e9367 0x28862bb8a2107a5 0x1602557c2d90f85) (w 0x18142f443e187c2 0x181616c88ce8b03 0xe7a467c5bb0ecd 0x155a55dc7a317aa))) (q (q (w 0x16ec4d94acb8a6e 0x2d2e2db876895a3 0x136a5b1c0870bc9 0xb646314b7d82ae) (w 0x2f2630b84b2976f 0x159a5eac04103d1 0x191c259856507c2 0xf862f485f10c2e)) (q (w 0x12ce13e863916f9 0x185e25c858310bd 0x24e231ccce30d79 0x18b421c485f8072) (w 0x75c28f44398bfe 0x162c3b445ff8396 0x24e60d08a688c5b 0x15fa30bc52b0c2d))))) (q (q (q (q (w 0x29a62d585af07ca 0x1eba5bec4f11895 0x5cc4df4c2d88da 0x319e01e8c6698c7) (w 0x332629985350f11 0x1d6a68cc28305e1 0x1a5268ec78f0a7a 0x16543c94d1f8506)) (q (w 0x87c3194d218b1e 0x349e103891c9a4b 0x307a696c30f09d5 0xc9c65f4c1f80a6) (w 0x18441634d2f9146 0x184601180b4858f 0x27ba659c1b51965 0x10a42054d318b3a))) (q (q (w 0xea43314d338622 0x16643864d358766 0x84c0fb4d398b3a 0x1c0a69ec1af1a77) (w 0x31843594d3f95c6 0x23ec57b867898c3 0x23ec4b7867c95ef 0x34b60b48d2c92df)) (q (w 0x100467180850ce9 0x19f416e86769a83 0x8540b981f89a87 0x292e2958a4a9a8b) (w 0x1e3a476c1a711d9 0x146a6a3c5b50b72 0x22c2be4b5996b2 0x24fe2a1893e9a93)))) (q (q (q (w 0x2aca4f7c28313dd 0x35363548d4b88e6 0x1e0a6a7c2830c81 0x7141584d51917a) (w 0x1d642d9875a838b 0x35561048a4e9aa7 0x355e3a885b90eb1 0x1972633c20718cd)) (q (w 0x174a6acc6710506 0x145c58345d38752 0x1cb401e8660960f 0x35762d9877e9ab7) (w 0xb1a6afca3d0d8d 0x358611f81bf031a 0xbc26b1c76d08f5 0x11dc30f4d658586))) (q (q (w 0xc545ec4d6788f2 0x35a61608d1897b3 0x1a72321c0730c85 0x5ec4df49c19382) (w 0x132426285a8937f 0x35ae13c82748993 0x35b634a85910d59 0x22ca6b7c27b1385)) (q (w 0x16cc3ba4d71825e 0x30426a3cd470ee6 0x6c0498047030a 0x35ce06686fc9823) (w 0x3e26bac077015d 0x1e426bbc07705a6 0x96c68248ff91fe 0x35ee6778d049af3)))))))) (q (q (q (q (q (q (q (w 0x33ea6bec58b0eb5 0xa4459b4cfb859e 0xa3c115886c966f 0x27be2c789ee9aff) (w 0x195a6c0c5b30d91 0x1daa6c1c1390282 0x12ea316cd210c5a 0x10ac2d74d85830a)) (q (w 0x43a6c4c2831b0f 0x2fda087c08d0086 0x1ab2164c2cd0592 0xa0c3ae4d1f9a3e) (w 0xa0c64e4d8b8e06 0x10ac34f4d8d8886 0x1d942cd87049b1f 0x11cc3d747059a72))) (q (q (w 0xb541698be69b23 0x1d942ca878a9b27 0xb7417948c19182 0x1b2c2c686c49b2b) (w 0x366609c869c9b2f 0x2da6cdc22318a9 0x16546504d9d8526 0xc342958b589943)) (q (w 0x367e44a85e296b3 0x1a626d0c5e70561 0x6ac5374da38246 0x3696239869894df) (w 0x59a6d3c5b70e29 0x165c3594da98396 0x164c3864dab8d92 0x16ec6674dad8b2e)))) (q (q (q (w 0x16ec3c74daf97ce 0x1d9a6d8cce10e4e 0x178a6d9c7690b66 0x16ec3ac4db5904e) (w 0x10ac2054db78e32 0x16443834db9862a 0x16ec3c84dbb8eee 0x16ec35a4dbd8e52)) (q (w 0x16e43bb4dbf8d8e 0x16e43b84dc18f22 0x1c3a6e2c7891b87 0x1ad26e3c6fd0b76) (w 0x1b226e4c7190082 0x16f435f4dcb8b6e 0xd545414dcd8d6a 0x1c0c554875c9b9f))) (q (q (w 0x1bf42c887289553 0x374e2c7875c9ba3 0x37562da85bd0e4d 0x375e09781290cf9) (w 0x375438e85b70ee9 0x4bc09f86749bab 0x1a142de867a9bb3 0x1a142da868c9bb7)) (q (w 0x1c1c2de86fc9bbb 0x4a409186729bbf 0x19d409986909bc3 0x10dc3ae41339bc2) (w 0x36043634de18d02 0x2f062dc8bc09b03 0x1ca26f1c76f02cd 0x19a40b34de5886e))))) (q (q (q (q (w 0x37a627887369bcf 0x19ea6f5c4ad0e75 0xdac1ce4de59bca 0x12a41d48de0873b) (w 0x4f433a4ded894e 0x4a432a4def825a 0x1d3a6f7cdef0cb2 0x163c3af4dd39ba6)) (q (w 0x163c34f4df18eee 0x33c15a4df38d5a 0x37de1b28b5a9beb 0x90a378c6f11199) (w 0x1f641d8837307d2 0x37ee00689aa9bf3 0x37f639185bb0f11 0x107a4bdc97b04e9))) (q (q (w 0x16343944dff93ea 0x11c5c64e018e46 0x381618384449c07 0x381e04f81851355) (w 0x16343c54e098976 0x164c3c94e0b8b16 0x1d6c1d5866e9c1b 0xca45e28dfe9c1f)) (q (w 0x384642e83a09bff 0x37fa709c0131909 0x5744df4dff89a6 0x382c706878c937f) (w 0x138e26684e29c17 0x107a6becd7d0eb9 0x233c38d4e0d8652 0x1c642de8750919f)))) (q (q (q (w 0x385e19487f89c2b 0x1f4e49e87d30b11 0x16342558df9094d 0x30c38e493d89e2) (w 0xecc1058c4a9bf3 0x2d2c38d4e1989e2 0x5ec0cf84e49c37 0x387e2c6877a9c3b)) (q (w 0x287a710c3b30cad 0x6141da4a1f813a 0x289e04c8a269c47 0x3896021809d022d) (w 0x2b82713c58d0f21 0xf43ae4e2987a2 0xdf42304e2b8ce2 0x1e9e04e87a688c3))) (q (q (w 0x3502716c1df0f2d 0xb446c94d4184b2 0xa9e16c82a69b27 0x3442152c2d90549) (w 0x125c56a449b8936 0x227e246889e95ab 0x115a636c5b918d9 0x167467a44578a8a)) (q (w 0x34462c7829699eb 0xe9a680c2db1a01 0xb743d943a78922 0x1ece2c88d888923) (w 0x232a31fc4c50c7d 0x16ec5db48cb8b22 0x14a62638528976f 0x355230bc4d10c2d)))))) (q (q (q (q (q (w 0xb746934d558a8a 0x24fe173893e9a4f 0x2f626b1c7431ac5 0xb9c6a74bd98a82) (w 0x36262da8d9a9a9f 0x792537c5b914dd 0xb6c48e4d9b8a8a 0x27ae24f89ea9c5f)) (q (w 0x16ba718c2e704c5 0x12342014e338b1a 0x12362d98ca08807 0x23f224fc49f1585) (w 0x132412148fd8a76 0x2b0e25c85708487 0x268a650c2e919e9 0x125c5e049a38a6a))) (q (q (w 0x2f062cc8bd8892f 0x29ba5ecc59d1b11 0xbac4f54a6f85b2 0x33d6091840293d7) (w 0x214247ec5b311f9 0x30d41ea83ef060e 0x36260e581b890a3 0x20ea71ac0d5151d)) (q (w 0x3546074e379432 0x9d471b8c0f813a 0x199c23986569c6f 0x38ee0e881669c73) (w 0x38f6345864d0f11 0x1996332858f0ce1 0x1b12252cd350949 0xc3c48b4cc19982)))) (q (q (q (w 0x39062db865e9c7f 0x16dc33d4e438cde 0x19ea723c68d1c8b 0x199a724c68b0b76) (w 0x1272725c65f0b7a 0x16543644e4d8782 0x82c45f4e4f8d7a 0x325c2d74e518072)) (q (w 0x1ac6358871a9ca7 0x1a1272ac53903cd 0x49635f8667024a 0x1a2a72bc3ad0935) (w 0x222a72cc7670862 0x604642488b82e6 0x1c6e215871a9cb7 0x1e2a72ec42b0af9))) (q (q (w 0x324272fc78f0a76 0x5746314e6180f6 0x37fc0cc8e1298c7 0x11925a8cb5112a2) (w 0x2c4c1864dff87a2 0x17e430381709627 0x22d2303c15502e3 0x62c30384c3098e)) (q (w 0xa940f481c30476 0x14fc0d5882d14de 0x14f43ab42a5819a 0x1c8c2de87708987) (w 0x22d629a87228c0f 0x29be43c842b1939 0x2f926e5cdcb0d69 0x1c8a709cbe70b6e))))) (q (q (q (q (w 0x16dc3944e638b6e 0x1c6a733c7931ccb 0x2d2e733842b1696 0x396238dc71b0e51) (w 0x39a63588dbd0b76 0x104152c2d90549 0x287e03d8a1e9cd7 0x13aa736c4231661)) (q (w 0x14d43c64e6f98ba 0x39ce1468c6a9ce3 0x39d66eb8dd90d6d 0x19ea09ec13d0cc1) (w 0x27e273bc715027e 0x16e439849f98092 0x184614886109cf3 0x39ee18e88630619))) (q (q (w 0x39f63ad85b50ea1 0x1e0a73fcd6b18d5 0x4f433e4d5d9aba 0x10ac20d8188827b) (w 0x368c35b4e818846 0x3a0e10f82a69b47 0x15624e0c9c10e31 0x15d22d0c2f50b42)) (q (w 0x152c17a4e85879a 0x16cc39d454b8956 0x16f43984e878e72 0x16dc38c4e898e2a) (w 0x36966d287309d17 0x1a422a5c54b0bc5 0x368e6d18139025e 0x3a36396812f0d75)))) (q (q (q (w 0x1b12747c48508cd 0x1cb2748c737025e 0x278e39c873113c6 0x3f2749c12f1d11) (w 0x12143564e958496 0x3a660a18c8c9d2f 0x3a6e39b853b0e71 0xa6274ec0cd1405)) (q (w 0x3a7e4728059032e 0x2d2059c1490165 0x1cb21a3c343068e 0x130c3c44ea1982e) (w 0x1a2c2d9868c8987 0x1e2c2d987889d47 0x14ec2a087589d4b 0x4fc32a44c38986))) (q (q (w 0x3a4c6e646558282 0x1a6409b86609d27 0x4bc39a4ea79b06 0x2cfc4e24ea98d86) (w 0x2b741864eab86ca 0x2d6c19684bc95bb 0x20a2756c365122e 0x5fc2a64eaf845e)) (q (w 0x3ace73986749d63 0x7e40fd819b17e5 0x3ade06a883a9d6b 0x27c0bf804f1652) (w 0xcc613c83309d73 0x56c1398c750469 0x13342808c5d02ba 0x25941eb899284e7))))))) (q (q (q (q (q (q (w 0x3a162c18e849d77 0x2cca75ec3f30161 0x27d275fc30706fe 0x24e44df44e389c6) (w 0x27d65238a72937f 0x27e231ccd410c71 0xf3c4e84d418122 0x207425d4ec1860e)) (q (w 0x3b1608d8c6a9d87 0x19c03681d50069 0x3b1e57b82f483ab 0x2482764c32b162d) (w 0xdac1d149218576 0x3b36108865e9d97 0x245a767c09b16e5 0x133c28d4ed1865a))) (q (q (w 0x94403e4ed38996 0x1c3a76ac0b1016e 0x25bc37f4ed78b22 0x3b6e71787289db3) (w 0x1f3a76ec1ab1b35 0x48432b47cf8022 0x357c35d4edf8256 0x42c52b4d5f8d7e)) (q (w 0x3b8614088b294af 0x1d5a771cd971abd 0x295a772c75d0b1a 0x1f3c41d4ee78782) (w 0x3bae09787389dd3 0x198a776c12f0e61 0x1cc2777c72d0282 0x19b2778c6670282)))) (q (q (q (w 0x42c2544ef38282 0x3bb677686be8953 0x1a8277aceeb0d8d 0x26ca77bc6bf0242) (w 0x247c3984ef98216 0x1ce409f868a923f 0x3b5e76b87909df7 0x50477ecbc30cbd)) (q (w 0x1eba77fc7151cee 0x132c5f74f01825e 0x3c0e2cd8cf097df 0x2a3a601c10b1805) (w 0x14f439c4f058236 0x42c6cf4f078e5a 0x114e22986c69b3f 0x150639685410e6d))) (q (q (w 0x3b9c589c8bd1625 0x3c2606d8ee89dcf 0x3c2e39e858d0e6d 0x3c3629985370eb1) (w 0x3ba404e80eb1779 0x2d360278b4c977b 0x29da774ca570d75 0x29143404a778f9e)) (q (w 0x3ac08b4a458e5a 0x2b82787c09d1076 0xea43a84f118782 0xa6c44e89b29e27) (w 0x1d4278bc10b1e2b 0x389c3c44ee99dd2 0x3c6619289bc9c4f 0x3c6e44a81391ad9))))) (q (q (q (q (w 0x3c760858a63094d 0x132c78fc4cd1445 0x36466c88d6c9e43 0xb645748f091b69) (w 0x42c786829b113a 0x3c7648f8f1c9e47 0xb646788bbd104d 0x2ba47918f0d113a)) (q (w 0x25c74e4f238536 0x26cc638886b0d02 0x1d7434e86bb0582 0x26ce08582d90e5a) (w 0x280a74ec10b1bd9 0x36440858e9d012e 0x3c5c672829b113a 0xa6c44e89b31e1a))) (q (q (w 0x1d424d9cda31e1a 0x368c4d98a038f5e 0x389a4d9cf2308da 0x3c5266ecd9719ba) (w 0x3ba26c8c10b1e1a 0x295c2294ee988da 0x2c4c1e08ee90216 0x1224243829b113a)) (q (w 0x3374772445388da 0x3c8c2368d9108a6 0x3bb43d744539366 0x11b479184530ea2) (w 0x121e2e387fe88a7 0xc9e2de8ee7064d 0xc9a4d9c10b155d 0x1ffc25c838915be)))) (q (q (q (w 0x16f4544432788da 0xe2456f848a94af 0x21ba557c7ff0972 0x1e742f1486f8582) (w 0x2c4e08585bd05b2 0x1c1a51dc3011475 0x1ddc39886a11ad2 0xb6478488271626)) (q (w 0x2c4e2298aaf0536 0x2c4c5018ce514ad 0x295e2368a410782 0x132c26882310ae5) (w 0x2c4e5de8aed02ca 0x3d446b8d0b00dd 0x1ebc70a40f5816e 0x1e745de882719e2))) (q (q (w 0xa6c16c846d090e 0x280a46bca5708a6 0x1aea193c46d064e 0x26cc5014cdd8752) (w 0x235c193846d0f3a 0x387c3c34a0388a6 0x189e04f86269ad3 0x280c4138d6915da)) (q (w 0x114c52b88d7064e 0x1cc409c86a0864f 0x3c2441389b311af 0xc9c6d184870f3a) (w 0x3aa2501c29b08a6 0x36d252bcaed1626 0x121c3ce85bd177a 0x42c22982d91406)))))) (q (q (q (q (q (w 0xb6478585e29627 0x26f26c8c10b0b7a 0x2a6c2578a29061e 0x364409786cb0b8e) (w 0x12245898e751d22 0x295c243879d060a 0x114c1938a030536 0x20fc07a80b088a7)) (q (w 0x2440128ad3177a 0x114c48f8ef11dda 0x46c14d8a0314ae 0x195409e40f5864e) (w 0x8c44228ba6827b 0x114e6cc872c864f 0x121e0858f1b094d 0x1a02422cda3094d))) (q (q (w 0x1dfa501c72d18a2 0x3c7252bc755147a 0x114a569c76f0fae 0x2c4e08584a718de) (w 0x2e9e0858453094d 0x2c9639c8b250d51 0x46c64680bb1a25 0x2114085835b19b6)) (q (w 0x2c4c2438ba7164a 0x111421182d908da 0x16f407a83f51476 0x299477244878216) (w 0x121c5578b13108b 0x108c16c846d0b7a 0x1a82243c10b01ea 0x11b42438731146a)))) (q (q (q (w 0x121e08580f50846 0x1f5c51acc6f1489 0x2916085842314ae 0x29960858a6510d5) (w 0xd6c17284991b2d 0x129224cc8a51c4e 0x42c2368f0f0086 0x12946ec84a6894b)) (q (w 0x2f82252c10b08da 0xd6c31a80371e1e 0x126466b84a50e72 0xd3c1a18a651406) (w 0xa6c2368445069a 0xd3e08583f50846 0x22f46b4840f09c5 0x29141a787d70996))) (q (q (w 0x122407a82d908da 0x28d21a7c5bd090e 0x1d5224cc10b0846 0x12643eb84a598de) (w 0x111462f88448933 0x42c1fa842308da 0x133c3ff8d68894f 0xd3c24c84a70fae)) (q (w 0x3d416c846d0b7a 0x122456984870912 0x3d607a846d090e 0x45a1a7c9891355) (w 0x38b40f244878c6e 0x2b62253c9b50933 0x243c37f484585ba 0x22f66838be10e6e))))) (q (q (q (q (w 0x2b224c4c22d17e5 0x42c62b4a03965e 0xad44c482b2946b 0x29161178c229313) (w 0x6e2532cc030cc1 0x3bfc35a4ad3805a 0x235256cc715025e 0x69c6cd48d5819e)) (q (w 0x2c9619788389627 0x2e9e197818309d9 0x13aa5dec27918d5 0xc4e19781830626) (w 0x2efa1a7c09f069d 0xdf44474bf383fa 0xfbc50943898712 0x26a614189a89427))) (q (q (w 0x31463818f010d65 0xfbe1f783f91a1d 0x1eba1fcc13f0f5d 0x11143e74ad995b2) (w 0x344e509848a98af 0x3d438c846d15b1 0x4b60968c0281eb 0x1ce252bca570edd)) (q (w 0x349c3334ad9947a 0x1e1c2c88a569807 0x2b6656c87309b23 0x42c7868d571551) (w 0x28f409c86a89553 0x37042f14a3d985a 0xea465745e38216 0x42c2368a3d0d42)))) (q (q (q (w 0x3c6c3d74a3d95b2 0x28f62368aa9147a 0x2aa635481390e71 0xb6c56cc7af0e59) (w 0x46c301846d06ee 0x28f607a8a3d13be 0x1962657c3a51895 0x31aa32cc691026a)) (q (w 0x36d66168d999b16 0xbd270fc7af1b31 0x2f0c3394bf397e6 0x114c1fc81391b06) (w 0xa8c2368db51b46 0x28f4509848b0712 0x1bfa1fcc10b01ea 0xfe439b873d12b6))) (q (q (w 0xe2428d82a3095e 0x284c3ce848b06fa 0x2abc41380f50b8e 0x344a1fcc10b147a) (w 0x28f41fc87dd0712 0x11b46f643f981ea 0x4bc6af44538216 0x4bc365495b8b22)) (q (w 0x28f609786b29427 0x3ac07980670439 0x280c4c481fb0396 0xd3427d83510f9e) (w 0x2abe0c18b25139e 0xa8c6a787af0eb9 0x11b46c88aed155e 0x42c2e387ff05a2))))))))) (q (q (q (q (q (q (q (q (w 0x2abc1bb8c50955f 0x2abe1fc80f508da 0x295c5768f1908a5 0xfe42448aaf104e) (w 0x223c70f82a288a7 0x1224236845306ce 0x42c2e383f901ea 0x171c3ff895a88a7)) (q (w 0x46c5488a3d1426 0x1ffe1fc845301ea 0x39d24adc12f1dc5 0x2fbc5768a579e32) (w 0x46c54887ff12b6 0xfe407a848908a6 0x171c1b3888e88a7 0x30b439647ff8912))) (q (q (w 0x2a4452b495b88a6 0x1cd4576895b0236 0xfe407a848908a6 0x1f7461f860288a7) (w 0xfe607a83f908a6 0x114e34585b90d09 0x27fa244cb050e0d 0xfe407a85c31c12)) (q (w 0xd3e222834e92b7 0x35fc436829102cd 0x28ec2458309069e 0x256c67d83ef045e) (w 0x129a1a7c3f901ea 0x342c004800f00ca 0x69c45888a11356 0x3ac079809f168e)))) (q (q (q (w 0x2d0465a879d019e 0xd3c16887ff1c0e 0xfe44ad80f519f6 0x3d676f865881d7) (w 0xd3e2c885970f25 0xd3c388858b0e25 0x1d7429e879087df 0x129e08584aa87f3)) (q (w 0x115222cc10b08b1 0x42c20644558216 0x10260858408881b 0x20da22dc10b08b5) (w 0x42c1c944ab8216 0xe5608583948727 0x26da1cbc10b072d 0x42c54646598216))) (q (q (w 0x17be08585ee8fff 0x1fc241bc10b1399 0x42c1c847f18216 0xa8e08582a28723) (w 0x2b4240ac10b1029 0x42c66b48a18216 0x26de0858bb692b7 0x24f24e6c10b1531)) (q (w 0x42c55e493d8216 0x28360858a0c94af 0x152a4f1c10b13c5 0x42c5b2454b8216) (w 0x1f0e08587c2951b 0x7ea085c10b1729 0x30aa135c26b001a 0x2ec22d4a99801a))))) (q (q (q (q (w 0x338c31c86b2955f 0x2af667686fc8c73 0x102a568c0850815 0xf042044b05861e) (w 0x2e560fc82a296cb 0xe4a5dbc3150819 0xdc24d4bef86aa 0x155c0e4863e9857)) (q (w 0x344964c3f8ab2 0x31461878394925b 0x335e1048d7918d5 0x212a671c46d0951) (w 0xaec4224ced8422 0x7f469582a29a27 0xbcc42282f104f2 0x246627789189a57))) (q (q (w 0x12fa6afc11b05e5 0x2c240cd89391116 0x6045e88277133a 0x35fe571875a9af3) (w 0xebc25483790aad 0x2dd604f8b749b07 0x12a26c8c0410729 0xdec1dc4db5874a)) (q (w 0x382657680fe9bdb 0x318a658c0d31961 0x2e043464c638336 0x331404b86c91cea) (w 0x1e4c316873b17a2 0x382c0c081f303fa 0x22ca5c0c34f0e22 0x27404b86c91cea)))) (q (q (q (w 0x331639d834f0e22 0x84c337814105e9 0x9dc0cd824717ca 0x7f45c08279198a) (w 0x18b439d85db03e6 0xd3c3888e0b0302 0xa446bc8b289703 0x382c0c082750f06)) (q (w 0x2ca2662c34f0e22 0x2e046628be5035e 0x60413a8277048e 0x27c1a787111c16) (w 0x2e061a787110c5a 0x78a662c3a5094d 0x34843b44e1f831a 0x389e1a78711013e))) (q (q (w 0x2a32248c2790921 0x18fa546c5d70bb6 0x9e4551463f8326 0x31ac1a787111c4e) (w 0xd3e5c086f90e76 0x382a551ce1f1555 0x108c253434f869e 0x1a345e1866e9557)) (q (w 0x4bc09f81410d92 0xd3e39d834f1703 0x33c270fc53919e1 0x2343464e27869e) (w 0x2e065c0873a9dbf 0x33c2030c06101fd 0xd946bf4ee38a8a 0x3ba61478be49dcf)))))) (q (q (q (q (q (w 0x1d6c1218b71192d 0xe941d483b1075e 0x1d2c32c84a70cde 0x3bc63c98b81069e) (w 0xca77fc3db0846 0x2e0432c4f09828a 0x28fe51f85cc9e1f 0x2a440a28f0f0cdd)) (q (w 0x14b460d4f0f8846 0x3c2407c4f1582c2 0x31c43c94f0981fa 0x17543c187d70d1a) (w 0x36c477388669e2f 0x108c5c08f0f1baa 0x37547738db09e1f 0x28fa773c4231702))) (q (q (w 0x3c6e15982b50a2e 0x3bc41e1846f08a9 0x1dd46a38f1b0176 0x3b9c16883550846) (w 0xf5462c43c39dfe 0x1da477f8ee70786 0x36c41b18f168787 0x3b9e15d82d11baa)) (q (w 0x1e2c2e6851509c5 0x36c42d6864d0af2 0x3c5e3c98423069e 0x3c6c1598c73147d) (w 0x264a78dc0d316fe 0xd9c1d083d7001a 0x1a341468f171e36 0x1fbc18687d70686)))) (q (q (q (w 0x3b9c3c98eff0f06 0x1c4278bc3c30e76 0x1624129886d0fc2 0x11142e68a3f0af2) (w 0x3b9c78b830106fe 0x108c1a7873b0f26 0x1a321e1c3c31dfe 0x1e0c3eb87e19ce6)) (q (w 0xbd46b082f29dcf 0x82402081e503ce 0x12f26b0c5d10baa 0x35841518bb31072) (w 0xd0c1a688030eb6 0x1e043c1830d0692 0xa6c2ea8b810dbe 0x2c2c2224f179a8e))) (q (q (w 0x146c25e8b831e37 0xf5c78b83010a56 0x37c78786c91a8e 0x1cec77f83c3195a) (w 0x3b9e77387929e1f 0x147a78ac2d51e29 0x1be40db8ee70a56 0x2c943c54ee79b62)) (q (w 0x1a343c9828d0c9a 0x1e0c18687d7069a 0x16240ae85009e2f 0x3c7629583010b9a) (w 0x6840d180af0f91 0x3b40788be5071a 0x13ac78e82d301d2 0x14ac4f884bd0306))))) (q (q (q (q (w 0x1cec78a8ee71e2e 0x2ccc2348411081e 0x3c3c6ea8db108ca 0x3c65c08eff0786) (w 0x1a321c6c2dd19e1 0x10ac21b87691a82 0x45c0a387e08787 0x3b7a3f0c04b1702)) (q (w 0x1be45c087e11ce6 0x1f863c98b811afe 0x1c4276fc3a90955 0x1a340a38d4f144e) (w 0x1e4c5c087e1086e 0x27c418647e18df2 0x21cc23283cb1dcf 0x1046794eff8f06))) (q (q (w 0x148c4a985cc9e1f 0x2e041f883a90aae 0x254e2ea85d10412 0xd54283895d0f1d) (w 0xd3c4f5852305d6 0x141e29b83930aae 0x1da24aec5bf0c29 0x3c5e211842b0fa2)) (q (w 0x271278ec5390719 0x3312791c3490686 0x14e442f4f258846 0x2dba42fc1011a0e) (w 0x2c2440c4b6f836a 0x44a40cc78317ca 0x278a4aac11912aa 0x10341c785d5020a)))) (q (q (q (w 0xc5465341058bb6 0x46405d89e2994f 0x1adc03f84470baa 0x278c01b839693c7) (w 0x111c082838f0bbe 0x329c18a850306b6 0x278e06a8468820b 0x19f2653c4310e79)) (q (w 0x11cc138805913fa 0x27f41178dea93fb 0x33c34c80bb0132 0x19824fec0d50e62) (w 0x341e08d8137144e 0x37ae1da8b47181d 0x341c4fe872f00f6 0x30ca4fec0cf0d32))) (q (q (w 0x46c06a8731085a 0x3ad2619c2d90e2a 0x52a683cd0f04a6 0x30ce06f80a31866) (w 0x1640a38b470c05 0xb6438a8c330cfa 0x322417087369867 0x1cbc2188277002a)) (q (w 0x35145848c230e7a 0x180c2ed87351a7a 0x16433e82791162 0x1cf2170c2d90e2a) (w 0x395a644c737192a 0x329c6444f278076 0x1982644c0590cfa 0xf046874c0d981a))))))) (q (q (q (q (q (q (w 0x3ca6218840a994f 0x2142795cbad0745 0xeb41ca4f2d855e 0x3cc61d68a569e5f) (w 0x22c2799c3c50209 0x266279ac60302fe 0x1ce44ccc4bf1e66 0x1c540068015100e)) (q (w 0x1cbc39d88b105b2 0x1c545a38f35013e 0x9d2799c60305b2 0x180c7998f359e6a) (w 0x395e72b86609e67 0x2a6279acf350c05 0x5fc00688071e5a 0x1c544588603071e))) (q (q (w 0x27c0bf826f05b2 0x3ccc3988f35168e 0x180c45882d90e2a 0x13b41aa899a9e67) (w 0x14c00a81a70746 0x177c2ea817f197a 0x1ce439d8f330e5a 0x22c43018b47097e)) (q (w 0x2a62799c2d90e2a 0xb6438a8f33036a 0x22c43f686031162 0x30f44584f338c06) (w 0x32247994f358c06 0x16479a822f1af2 0x1c5445886031e66 0x3cca644c73505b2)))) (q (q (q (w 0x3ad264ac73d192a 0x3ccc79a822904ca 0xb6438a88b10c06 0x108c64a42658e6a) (w 0x322439782650f9e 0x3cd41178d790e6e 0x22c416c87150e6a 0x99679980590c06)) (q (w 0x180c1328a991161 0x325600682649913 0x7e40cd82e10439 0x1c5464481af192a) (w 0x99413488b105b2 0x1032132cf330c06 0x12bc63642e1861e 0x1cf476c82968c07))) (q (q (w 0x19f42ed85710af2 0x1cea14bc265011a 0x412458c7391332 0x13b414b87370782) (w 0x2f3439688b10e72 0x1cc400980150fba 0x12bc4a6410584ca 0x2f34396835b020a)) (q (w 0x177c2ea8013002a 0x1ce41328c130fba 0xe941f341058e62 0x277c08d87dd1926) (w 0x23433e82d90e2a 0x282c37f429784ca 0xf04132808d0cfa 0xa5c0828107186a))))) (q (q (q (q (w 0x99416c871513be 0xa5e0098806820b 0x1c543ee8c13020a 0x416132809905b2) (w 0x329a458c42d15c5 0x6845fa494d8af2 0x31d44728af502f6 0x99406a81190e6a)) (q (w 0x266616c8715020a 0x4644cc8a371431 0x41416c871501aa 0x395c4c3499984ca) (w 0x41408c80370086 0x99416c871501aa 0x46460989990e6e 0xb6438a873101aa))) (q (q (w 0x44a4ccc10504ca 0xb6438a89df13fa 0x1004132883304ca 0xeb44cc8447020a) (w 0x28de51382649417 0x1a625fac18109d9 0x46c0a2842b1a96 0x277a644c99904ca)) (q (w 0xb6438a8c89146e 0x28dc5058660946f 0xcb44038bcc9417 0x116a51bc0550306) (w 0xb8c34c4c8986aa 0x14408c80bb019e 0x266408282d90e2a 0xf14505872d04ca)))) (q (q (q (w 0x1f72171c73d1332 0x18de16c87150c6e 0x1a642398c3314c9 0x99416c8715019e) (w 0x277c08c811b1332 0x1c5413281050b4a 0x121c4ef45a585b2 0x121e13282d90e2a)) (q (w 0x16963ee8c130b49 0x26ac13889fd1d3d 0xb6438a8265045e 0x30322d2c1050b4a) (w 0x1982505c0370092 0x169439d4a658cb2 0xabc51045a585c6 0x3cac25d8017197a))) (q (q (w 0x1cec24381090802 0x1cb43ee8a3705c6 0x4144cc84470b4a 0x28de16c871504ca) (w 0x2f8e432835517c5 0x1f7451b8807002e 0x121c08480bb1332 0xb8c39d85a50e5a)) (q (w 0x1c540678699020a 0x1c544fe826505b2 0x462243c26505b2 0x1cb424388910c6e) (w 0x994171873b0b4a 0x287c4ef4105820a 0x121e609811885c7 0x414397809b04c9)))))) (q (q (q (q (q (w 0x18de614897c8b4b 0x1ec11785a51c6d 0x41439782d90e2a 0x1694243499984ca) (w 0x1a62243c99904ca 0x35439880cf17d6 0xb6438a8265090e 0x302c645897c93fb)) (q (w 0x27f439c8bb3100e 0x3544cc87dd071e 0x1cbc17184870212 0x99416c8715020a) (w 0x1cb41958be293fb 0x35434c873113fa 0x1f7424380bb019e 0x994082872f1332))) (q (q (w 0x1cc2243c2d90e2a 0x354195869917c6 0xb6438a80bb019e 0x1cbc24387a70fba) (w 0x4624ccc265020a 0x21544cc85a58b4a 0x1cbc24387a70e5a 0x282c42ac265020a)) (q (w 0x30e43988b690e72 0x1cbc24387a70fba 0xb6438a8265020a 0x21522d2c2650b4a) (w 0x1a6423980bb092e 0x169406a8731019e 0x125e16c871504ca 0x125c39c8637100d)))) (q (q (q (w 0x42434c873108e6 0x169405d80cf01aa 0xb8c24387a70fba 0x1c5413281050e5e) (w 0x33c2082c2d90baa 0xd6c22d42658b6a 0xdf61be836685c7 0x1bfa243cc211669)) (q (w 0x3b6224bc67d010a 0x283433045a595ee 0x215630286fe8c6f 0x116a4cccc51083d) (w 0x335467849fd819a 0xb7e16f81049417 0x2a6a3eec7dd0545 0x26c250fc51b06f6))) (q (q (w 0x6d45f949b1824e 0x2f8e6c5872c946f 0x1e7241ac83505e9 0x34ea5f5cf0d0972) (w 0xb7c6784c0b8362 0x304e3168cf0981b 0x215a614c46d19b5 0x129a42bc01f0126)) (q (w 0x30ce2d782f50aa2 0x85e0ae8161042d 0x2fca628c3b30951 0x142442f4bf3835e) (w 0x82c2998cf10aae 0x322e15d89c28417 0x32562958363111d 0x1162653c53519e1))))) (q (q (q (q (w 0x60c65e445988e6 0x352e00d80189a77 0x15d271bc53f19e1 0x574116898908be) (w 0x14f42dc85109caf 0x3a7e0dc82b08a23 0x203276cc54319e1 0x277c37e480d8a86)) (q (w 0x28a439b49df85b2 0x1cec2da87309e67 0x1094214861e9e6b 0x256610889589e6f) (w 0x14f61ad853d0725 0x96012805d1c11 0xbd202eccc919e1 0x4ac1794e098256))) (q (q (w 0x3cee48288a69e73 0x1cc279ec19b165d 0xa0c38a4ef79dee 0x4843564f3f8e52) (w 0x163c6784f418e7a 0x1cec6a787929e87 0xdc49f4f458e22 0x2b462188ad09e8f)) (q (w 0x1d6a7a4c349077d 0xe943c983a91e2e 0x3d2e15e8b6a9e2f 0x336a22dc3c108b5) (w 0xf041704f4d8856 0x1032170c4650746 0x17440f24f4f8116 0x3d4414f88589ea3)))) (q (q (q (w 0x101a7aac0411ea7 0xd40374f5785d2 0xea428340238046 0x24dc28d4f598082) (w 0x3d561048f549eb7 0x3d4e10482d91ea5 0x2c327aac2d91ea9 0x80c3c54b0d86f6)) (q (w 0x3d7e2158ae29ebb 0x32b27b0cb4b15c5 0x1fc4e44f63890a 0x6143b48b4b1652) (w 0x2d2c30c4f659662 0x3d5437c46198ed2 0x25dc523875b03f6 0x1c4430c87cf065e))) (q (q (w 0x148439d84bd1eca 0x11941e087271702 0x1c427b3cdb11baa 0x3c47b34f698c32) (w 0x375424288670d92 0x3c47b28f689ecf 0x123a7b2cdd5090a 0x18644e4871100fe)) (q (w 0x3d9425e8b5b1696 0x219c3648db10ed2 0x375424284650782 0x1a342d289e08c33) (w 0x189c78c8793192e 0x27c477f87830b9e 0x121430c80f1097a 0x23da4f0cdb11baa)))))))) (q (q (q (q (q (q (q (w 0x25439d8eff8b4a 0x27845648b311406 0x18641e58f15036e 0x36c42ea84651ece) (w 0x375424280f11702 0x3c42318a408c33 0x3d7437c49e1890a 0x16943c98f550c9a)) (q (w 0x26c34686c90e76 0x1f3c313841f137a 0x278474789e7064a 0x3c43938b810f06) (w 0xd943ad8363090a 0x27866ea8db10c32 0x3d82501cb4b094d 0x18641b2875b1702))) (q (q (w 0x18666ea89e11b62 0x27867238de51559 0x155a556cd610545 0x293c38c4f5d8412) (w 0x375424285d10fea 0x3d966d8852303fa 0x339c0a4801b0161 0x19644e48e4300fe)) (q (w 0x386c5a58715025e 0xf041f683cb07e6 0x37540688dcb1eca 0x3e402f803299cf) (w 0x339c74783f301fa 0x37542428db10a5a 0xce18386190b6e 0x29046e58b4b0fc9)))) (q (q (q (w 0x119c38c80d10752 0xfc45ae83f70e2a 0x36c4019805f8b9a 0x18642db8dd5090a) (w 0x12f42808b248067 0x16240db89f102ba 0xd8c2e68b330a3e 0x121478a830d0a56)) (q (w 0x17c6d840fd8e42 0x2ab202fcdd5090a 0xd9428b8719177e 0xfde368871f0baa) (w 0x2ca40bf818515dd 0x272403f808b0dfa 0xf041e58e1b1696 0x372c09783f708ca))) (q (q (w 0x37546d880df01a2 0x1c6408d8ae2955b 0xfcc1b28b4b01f2 0x2ab474784690796) (w 0x3f4019805f0e2a 0x16dc6ea84851b62 0x7c05840338c32 0x12744e48e4700fe)) (q (w 0xfb41e58e1b1696 0x173c2e885d50782 0x2b8c38c405f9baa 0x36c46ea87f501fb) (w 0x29045a54aad825e 0x372c02f8aad0846 0x213406880ed01d2 0x17e6ea84851b26))))) (q (q (q (q (w 0x1eca556c2091895 0x20a427586fd09de 0xc3c18a872302fa 0x2d2c11a871918d2) (w 0xf041e583651c36 0x399c02f8e8f08d2 0x37542428db10b9e 0xcc6c9884d05a6)) (q (w 0x2ba02fc6190b6e 0x391c0d181a1012a 0x12f4680832f09d6 0x308c0ba89f10dfa) (w 0x147c6e58235036e 0x34407680e91666 0xc3429589bb06c6 0xb544268d9300be))) (q (q (w 0x36c401982bb05a6 0x16dc3908dd5090a 0x118c28f40338c32 0x27c6118421036e) (w 0xc947238d010dfa 0x1c846d88dd51e32 0x4bc7b0405f8602 0x17c59983650e32)) (q (w 0x372c1818db11baa 0xc0c78a80d1046a 0x37542428db10066 0x16dc42682d30576) (w 0x3c641ea405f8c32 0x3a618183010e42 0x3a47238c711ccd 0xaec426805f1d1e)))) (q (q (q (w 0x18642db8dd50baa 0x344784405f8066 0x173c07489e0846b 0x173c4f042d39cce) (w 0x2d2c3f149e19cce 0x1c641d489e11e32 0x372c09782d30fea 0x1c542c48255046a)) (q (w 0x1c8402f85cd0af2 0x3c5418086190b6e 0x12146d880330606 0xd943d1405f9baa) (w 0x1c640fe8a4e846b 0xf5459987f507ee 0x174438a812f1e32 0xc0c180872101be))) (q (q (w 0x148c6ea84850066 0x18642db8db100be 0x16dc6f285d280bf 0x200c006883e85a7) (w 0x1c641b287a31666 0x17c38a812f05a6 0xcc1818dd5090a 0x17e30c85b71b62)) (q (w 0x3794169c13f15c5 0xcc07487151c8e 0xd9438c80d11d1e 0x36c402f8dcb10ce) (w 0xce30c85b71baa 0x17545d28d550545 0x17e29180cf05a2 0x3a1c79a85171ec5)))))) (q (q (q (q (q (w 0x219c02f8d4681d3 0xad4074838f160e 0x17e01980cf05a2 0x148c2e888ef0ccd) (w 0xb446a38ba50f2e 0x3b3c3b440e9819e 0x2a3c32c8143124e 0x3a42da8b810cde)) (q (w 0xcc0678e7d169e 0xfcc328405f80be 0xdfc5478f090286 0x17c2428cad18b2) (w 0x33c15982b503a2 0x173202fc03305a2 0x121462c8a3f07e2 0xff478440e985a2))) (q (q (w 0xfc651f85cd060e 0x3a721fbc5d51d8d 0xfdc04c811900a2 0x5140a18f350f2e) (w 0xfc42368a8f0236 0x3a46a38ba50366 0x33c15a82b300be 0x378a02fc03305a2)) (q (w 0xe4a074cbe50b6a 0xfde25483f1889a 0x1ebc73e43fd8ba2 0x174e3118ddc889b) (w 0x141a30cc3551875 0x65440345078082 0x351a0fbc1b503ee 0x2cd2328cdd51952)))) (q (q (q (w 0x33d435582d116de 0x307410a866f0766 0x351c0da877517ca 0x14c1b348ef9baa) (w 0x12f451f88a7060e 0x2fb40eb85ff0562 0x194447782cf184a 0x19466ea8d47036a)) (q (w 0x32a43c986d70e21 0x19440ae81611032 0x37546a381b50baa 0x176425e4651825e) (w 0x17660da8c2517da 0x37546a3804f03ed 0x37542ec80e88daf 0x60c72945d99a8e))) (q (q (w 0x87414183c31966 0x206465487930e22 0x1b2436b85d902c2 0x37542e781b50ca2) (w 0xecc25543c39a8e 0x17442ea866f0282 0xa8c10487930fc2 0x176636485d50786)) (q (w 0xbca328c2d11be9 0x329236bc12f0baa 0x375406f86d70576 0x17541e182a30412) (w 0x2da36bc5d90202 0x2c3b489270292 0xe84337832b002a 0x79a40cc0370072))))) (q (q (q (q (w 0x7940df82c7031a 0xbd413c823f1032 0x375414d85d10baa 0x1aac10487810dbe) (w 0x4bc66d812f089a 0x175415180f1074a 0x1b5c35585d90786 0x3c62ec812f0952)) (q (w 0x1744226c4ab0f25 0x17541e182a30412 0x3bc236bc5d9025e 0x1dd423786d70942) (w 0x128407882f28943 0x17541e182a30412 0x1e2a078c5d9025e 0x17342bc8b710fb2))) (q (q (w 0xdc168839f0a2e 0x174423981e50d56 0xf0c15182090eea 0x375407881a70baa) (w 0xecc33783a51a8e 0x336c3c983a91cfa 0x1b5c2ec812f1e2e 0x3c5c66d40f19e6a)) (q (w 0x3c6078846d0952 0x3c21e1cc970ab1 0x194435040f19702 0x128609581350d7e) (w 0x12843338bc31dd9 0x351c0da80f10b6a 0x2eca28bcf351baa 0x8540268177097a)))) (q (q (q (w 0x3b7a2ecc1f7036a 0x3cd4328c5d10baa 0x3c42da87770a2e 0x145c0298e7c8a2f) (w 0xb2c16780e88a2f 0x9ac3f646d79baa 0x87c60486330e0e 0x201c0b486d70562)) (q (w 0x3cd40da851703ee 0x16d43bb8dd51a8e 0x7f4654451781e2 0x351c6ea85170eeb) (w 0x37543ba8d468a2f 0x6d460e8b6e8eeb 0x4ec17982bb166a 0x17540ae85d90cce))) (q (q (w 0x351c0da80f10b6a 0x1dd428b8ddd1baa 0x12f46bc87068277 0x313c0928bb31dc2) (w 0x13c659800d00a6 0x145c6ee876f03de 0x3c42da8ca90eea 0x3092092cdd51a8e)) (q (w 0x17665848181097a 0x1764383828104b9 0x87c092880702d2 0x175409d86d70562) (w 0x3c42da876f0b9e 0x37746ea8d47036a 0x31aa092cf350a2e 0xc1c51f413b9dda))))))) (q (q (q (q (q (q (w 0x147c028837d06ce 0x1b5c07481b30a5a 0x3a66ea82471a8e 0x16d40218ad70ccd) (w 0xa8c79a820901e2 0xa446ee85d5024a 0x4ec405827901d2 0xa8c07885b504f2)) (q (w 0x3a679a85d5024a 0x2bc2e945179432 0x199a250c0050942 0x108c65281490216) (w 0x3b846ee80af016a 0x16d438380e91baa 0x92c5818c4f01e2 0x1400685170466))) (q (q (w 0x4941518f350412 0x3c42da8eed0baa 0x23a408684a08ba7 0x8cc15a824b0212) (w 0xa8c6ea85d31606 0x3a479a85d5024a 0x3c42da85170e0e 0xa8c2e8890a81d3)) (q (w 0x69c79a80370baa 0x3bb2074c12501d2 0x712084c0f10b6a 0x3754086c5d10baa) (w 0x3cd410480e9006e 0x344c2ea81250546 0x175409282a30212 0x344c08641099e6a)))) (q (q (q (w 0xa0c3bb410d8412 0x71607885b51e6a 0x9e40e2826d0e0d 0x199c103800f05ea) (w 0x494151808d0086 0x42479a80e90baa 0x1a820e2c0f10b6a 0x7145188135019e)) (q (w 0x16d404680430cce 0x37540848f3501e2 0x7161688a9e826b 0xacc15888ed11d1) (w 0x344c01b85d10baa 0x3a40848135123e 0x3c42da8dd51e6a 0x3a62ea81250546))) (q (q (w 0xe4c1aa89370a3d 0xbca084cd470ba2 0x3cd410482bb123e 0x16d42ea81250546) (w 0x357c08b413581e2 0xa8c1048135011a 0xaec07485d5024a 0x23408c41359e6a)) (q (w 0x59c29681dc8943 0x292c01889570432 0x33c3b78baf1cfa 0x23408b811b0942) (w 0x3a46a38bc30cce 0x8a407885b5024a 0xc66ea81350562 0x10ac3af84911bd5))))) (q (q (q (q (w 0x46c25080310eee 0xa8c04681171e6a 0x3a45e186670baa 0x3c42da81251baa) (w 0x10ac20f875e8063 0x108c05a87770016 0x8cc243824b0cb2 0x45c08d82b10062)) (q (w 0x4d45e18667011a 0x3c42da8dd501d2 0x121e1d288cc8063 0x46c3338d270eed) (w 0xa8c04681171e6a 0x4940748bc30baa 0x378a248c0f10b6a 0x9b228bc291051e))) (q (q (w 0x124438385170436 0xc40d381b3055e 0x2f0c3338f35040e 0x16d42e884a1011a) (w 0x175409282a301e2 0xc66ea8d4701d2 0x37546a381b3196d 0x86e07885b50ede)) (q (w 0x462136c17904d9 0x26410d826d055e 0x340a10dcdd501d2 0x16d404c876f02b6) (w 0x327a136cdd501e2 0x378c29683b5030a 0x86c158822904da 0x351c09a80f10b6a)))) (q (q (q (w 0x247c31141359baa 0x175409282a31e6a 0x4d438380311bba 0x45a09ac0f10b6a) (w 0x16d448f421b8236 0x3cd4635803101e2 0x9e42ea81250546 0x13c426e4031826a)) (q (w 0x1860318060826b 0xa8c02083a90211 0xc462785d5024a 0x1ddc141813a8213) (w 0xc42ea81250546 0x3c42da87071e6a 0x9b61888c3e8277 0xad416380df01b1))) (q (q (w 0x63415d81bf047e 0x22fc42588b3034e 0xa6c2e885d503ca 0x17541468c328623) (w 0x124621681270b9e 0x313c36c876d0621 0xa8c79a82091baa 0xc477685d5024a)) (q (w 0x4ea188c0f10b6a 0x16d401c86671822 0xa8c0208e7d01e2 0xc462785d5024a) (w 0x301c28b8d028943 0x351c6ea84a1097a 0x3c42da813b0ede 0xc4409d80930943)))))) (q (q (q (w 0xc442488ddc8623 0x1ddc79a8031189e 0x1f7a188c0f10b6a 0x4941518f350412) (w 0x16d40188eed0baa 0xaa42e6449181e2 0x424291846d09bb 0x2e3473e8d550f5e)) (q (w 0x128408682290fa6 0x1d7c2488ddd012e 0x4ec1048eed0622 0xa8c07480311e6a) (w 0x3c42da876f024a 0x3b7a018c5d51baa 0x14b42e640e98412 0x3c64ab8b09059e))) (q (w 0x4262408f1910e5 0x43411487d301e2 0x4960c480970062 0x27c400c81850979) (w 0x4ee04b87d7081e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652362),(17,4219246330294658387534535309074577),(18,4624854908588223342843527471177865),(19,6044430440735662447284741625708582),(24,16242131067),(25,133053390495867),(44,12416393279),(46,1053968764830138430),(47,133051578556539),(48,66498631664601462463430801),(61,118209916428351),(89,65288783368158364753363089),(113,9135411188751258165245873797788206449078548275226),(114,119309226336310),(116,36574064682858857487523872),(117,1094496220117393614),(119,121508115734677),(120,604185771975874125960983240857),(122,711654512695713825),(126,927843783725760544),(130,524351),(132,1026942225773944985),(133,5905834001),(134,56523849661852645966741518),(135,720663361889706129),(146,2698710072333902225879763052585044575120523278),(150,50582836731921),(153,86871888822305),(154,4464607518426269147183),(157,329432381876776287498259786952191266373768),(158,10201727009),(171,194621209395299),(172,14905419600110310195234),(181,4464607518428148195369),(183,1324114368627277863),(184,252569993152190513141984321570),(187,1040428282691272873),(196,1753174),(214,10994736881380184383498),(226,102816283877533),(227,2454434036463710244688289382072386),(234,62871669612204502599975048),(236,129206173802669),(251,1058448728514699406),(255,117269494144196338226946082),(257,8671010157771131052174),(261,35667259642185392702349329),(267,12148154542),(268,11879694480),(269,87421241901089),(275,11289920815357093109778),(282,1058466322848489614),(288,302090618255765989608212660238),(289,2454463750349346649189708462620738),(290,8671010159970154307726),(292,102816485294234),(294,8966135553749580988598),(306,531487985331036222),(307,7637785313064145641626),(309,824257149844930711),(310,1338194453102704315403547246347234642418270242),(313,599233407466489758337000063126),(318,123617129618052973334986786),(322,15503999159),(330,12416630936),(331,1058448728514551950),(337,11677450286),(338,264949999373044715355489165326),(339,549471593488007194),(355,247606446115881701997610811420),(356,6973711525362110013470),(361,48383813754905),(364,516155),(367,1294399),(368,544759813612053073616658161686),(369,4501487489178541875226),(370,891813343278653576),(383,14794739153262386675778),(393,1040449723167506511),(395,30226318708691662164000839),(396,1468229558850879559),(397,8670956117324985655441),(403,534846318737317434148089176200),(408,977382832086106216),(416,1094495120404390089),(418,1094502817254269129),(419,7416487435122425118868),(423,16241320050),(430,12175328519691929477130),(438,1089990971021205705),(443,12215115830),(446,121510666289355),(452,1058467422225785007),(453,1058466322915647630),(454,549504033107746863),(456,149741855744620889021833260342896732192834),(457,495439944778072078),(458,495439944778039310),(459,495439394686681102),(462,70730204164734479723208846),(467,66525755678752),(474,101167352037535),(477,14027440272),(478,1053944579802652841),(481,8929260022269263609904),(484,12470512453668838203410),(496,1360508812254935739502189928356846109486022690),(499,47834124779545),(503,16241836151),(504,37178527655730861717446670),(507,37178527646717615081259022),(508,128656685858927),(509,9003065071243036688556),(510,4538308913684407386126),(513,50033148035101),(515,10603716638),(516,531473140380483606),(517,531473140380385302),(518,531472590289027094),(531,122408203798455938494070850),(540,2434136767347830231678982132613144),(544,14564376728),(545,819754099772031030),(548,127005405601937),(550,599197437458627089907235291168),(553,1053962169773678616),(554,414381199000682522),(555,463918595676954641),(556,549489187284557850),(557,950326597691981850),(559,121510397894811),(560,128657693171867),(573,247616118703174372530829410332),(575,1026942225773822109),(579,127007485706321),(580,1053962171786944566),(582,4243233078744013488178),(583,1089973376687399062),(585,549504033107746847),(586,517963990832963654),(587,819738700904136727),(588,5313157723275376541710),(589,463918595744325646),(590,292187097978407962403097796633),(591,549504031027347487),(593,13623746574),(594,1031437572553752638),(595,5906235424),(596,6174670880),(597,36574064687362457114902560),(598,4243161012352271491098),(601,11053922031468704976763639736124109587891098009634),(602,1040455770481934478),(603,7933045790085596438560),(605,15705358563),(606,16242229475),(607,16242262243),(609,128658297176175),(612,66528373153880),(622,9003074078441150505131),(623,8412710711340798935190),(625,127008761389254),(627,1044962122311262374),(634,114363102445713),(636,13282196222757367775272),(638,15638249672),(639,15638249640),(640,15638003880),(642,788217906391629969),(643,73144218304665274968039455),(648,486447589735653418),(651,8043613682685285965914),(660,32947139713123221101887532),(664,130307833036972),(670,481935193277063182),(672,126457662529600),(677,36876591326200090780434464),(678,1053956124741853350),(689,127005875183673),(701,113811735838895),(702,517963990832963606),(703,1675403390463148084),(704,10884029392041627942946),(708,134706416484532),(719,123314861355260900778098742),(720,299617459108839581668115611680),(722,12215058489),(728,134706483552362),(735,14352120894779474788410),(736,8929264583050610270409),(750,133055739773139),(752,127558852731046),(753,8634058077193454338110),(754,1751936541212688394),(755,6604465837232600956950),(756,14315123789751604543522),(757,2312442300355490579888528234397714),(758,1823994135250616330),(759,1012668200547315341821214998546),(760,15089887040847405711394),(763,3318037),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,129206173704365),(768,14610375311811408511034),(769,1022375945392742442),(770,517946946456313882),(771,1035947773545898086),(772,3186987),(774,3186995),(776,65288746528713412862705809),(777,16443400371),(778,14315123807345938333762),(779,9039999101135031689382),(780,1058448728514207819),(781,3187015),(782,14942313105852063088706),(783,15052993570294320398402),(784,3252579),(785,292764215503224857),(786,3318087),(787,118761685852343),(790,16242098295),(791,71032804608569404544401561),(792,130307833077937),(793,544971292731129894),(794,5302206478),(795,5313157732623037497358),(796,963870386419859479),(799,297137347494716231541116469282),(800,292768064398024736),(801,37178785865093753489162280),(804,48383813476369),(805,396364600662482975),(806,66527366152217),(807,47833453879321),(808,4538444021122533294112),(809,3948067152569081397327),(810,83572547919905),(812,5905842193),(813,7600878270131204579382),(818,117657408823312),(856,963872585039945786),(870,8412683683694915084441),(888,8523328085247909953567),(898,126458199982199),(909,117660227149882),(944,100617059295386),(970,1094495120471548102),(971,11678122033),(972,495439944778072134),(973,5302206534),(974,15436726383),(975,125359158403281),(976,126453501706321),(977,113813011112078),(978,127008090284185),(979,968374537145278527),(980,118761685925959),(981,100617260753049),(982,4464404833902377828377),(983,6174662688),(984,15436464239),(985,544992735355478071),(986,35667370426252419142180911),(987,545000433883209784),(988,126454038577241),(989,8966144560948097646746),(990,1058459725644046478),(991,1058459725644292241),(992,292768064397901841),(993,531485235276660795),(994,86871082934302),(995,8670992145571644792974),(996,119311240405144),(997,1040456873416392902),(998,1094503917638443206),(999,14497276047),(1000,118761685909711),(1001,1103514964042612886),(1002,118211594469529),(1003,1026940026482163865),(1004,66528238952536),(1005,8966104026902922125513),(1006,12215238702),(1008,8929007845431491575873),(1009,48383880593439),(1010,48383880863775),(1011,8670739917045080899614),(1012,6161744005855139651682),(1013,100617260548239),(1014,101167352111254),(1015,1026940026280878283),(1016,534855082600846817327569305679),(1017,101167352111257),(1018,1058466873409683663),(1019,101167352135703),(1020,8412692695292820635790),(1021,1026937277300465809),(1022,127008760971335),(1023,549499633517707319),(1024,269902968788123804504984715298),(1025,13960339658),(1026,109412145684622),(1027,1058448728514674830),(1028,1058448729051619470),(1030,3800308532600855978026),(1031,134698295418968),(1032,1040450275608510671),(1033,74055672631994579234283722),(1034,8120377361),(1035,119859250684011),(1037,126458199482487),(1038,127007553347743),(1039,15436791927),(1040,36876296263881447094837295),(1041,12214788183),(1042,14362787959),(1043,15436529783),(1044,1040440377856114857),(1045,113813011087535),(1046,481917598943272974),(1047,2398355985747641892881),(1048,102266258858047),(1049,8043744274978979127376),(1050,299614738250982197656671354912),(1051,544998784213147710),(1052,127558852591791),(1053,968374535870169230),(1054,4058576464279895359526),(1055,118211527385238),(1056,545000433010802744),(1057,66527366414392),(1058,35738154819616),(1059,8523422700980246069390),(1060,1044962122311065775),(1061,292766964349403167),(1062,103914385440826),(1063,968361891486441614),(1064,8929278094399113904282),(1065,932341340871843994),(1066,6715132791975823499290),(1067,824251651280019604),(1068,292766965087731744),(1069,50582903848991),(1070,15638077608),(1071,25841342078993),(1072,1040449725382910154),(1073,120410416455834),(1074,932356186829086879),(1075,120410080534685),(1076,6899906536318566621334),(1077,113261912449102),(1078,968375087236792473),(1079,292766415130460189),(1080,1040432131183337622),(1081,125359158419656),(1082,117659958714422),(1083,932341891634380959),(1084,963869287847886934),(1085,117660227395642),(1086,117658348347422),(1087,14362542169),(1088,113260301770782),(1089,133606032556210),(1090,16309330098),(1091,986391133402873998),(1092,56524034363536096271450254),(1093,8670811988390934077609),(1094,396364601467789343),(1095,1062978718233223343),(1096,932341340804694166),(1097,16241320000),(1098,12214788160),(1099,133055269232704),(1100,1094504467595583658),(1101,968388282987126926),(1102,128657491705979),(1103,50033282474013),(1104,64878568890427),(1105,128653464559646),(1106,1044962120432017583),(1107,1040432130981970062),(1108,8929260079443331440723),(1109,8486340029205837258813),(1110,8929061886975671803965),(1111,113261375512640),(1112,47834057670681),(1113,292764765326147615),(1114,126456320352314),(1115,8929278060856559296542),(1116,116560246309013),(1117,1026938926433427615),(1118,569514684466311551904930717738),(1119,4058499894839288782862),(1120,133056343752823),(1121,8486340030308973068315),(1122,15704899695),(1123,824246703410585742),(1124,14295900304),(1125,4464503913093844484121),(1126,127007553347726),(1127,1053959973032124502),(1128,1058460275534569670),(1129,716158662750707862),(1130,968376734893449369),(1131,119857237147681),(1132,8486484158686758821927),(1133,66528238559257),(1134,103366643761203),(1135,118211393175694),(1136,65289669010057027776749704),(1137,113812742193233),(1138,102816753819802),(1139,1226677109833341273835234809431831535356755986),(1141,128649974456375),(1144,114363102060686),(1145,1053944579131490446),(1146,851216067862134816),(1147,797172872333688864),(1148,52896629566719383340253216),(1149,83567246254135),(1150,517972787932512298),(1151,1053944579064004651),(1152,66527366144025),(1153,15638044840),(1154,15503999119),(1155,1040450275608436886),(1156,990912328639144095),(1158,977382834770772112),(1159,33249260347934903093248014),(1160,8412701699742960402574),(1161,1062978719844098255),(1162,113810192195734),(1163,1058466322848465038),(1164,128098406768657),(1165,1058470171944542378),(1166,4464404833902042415136),(1168,6973162027926541303833),(1169,7600896314770109022266),(1170,109413219557518),(1172,1058448728581857422),(1173,67078129016894),(1174,133055538454671),(1175,968388282987135121),(1176,711635265403674654),(1177,134706416238771),(1178,36876591447815424003498039),(1179,130299510521904),(1180,1040455771153162409),(1181,1026941125658230984),(1182,36574212364917081419300896),(1183,463901001410535438),(1184,4353683833214512390169),(1185,4464643520833666670617),(1186,118211460325521),(1187,1026941125658214554),(1188,103915594293390),(1189,96218677321870),(1190,1094477526070108243),(1191,134706416500947),(1192,1040455773166624934),(1193,4908887882084074784399731041247279),(1194,7637668204628749254806),(1195,12282306713),(1196,35738087563281),(1197,12483674158),(1198,20439192892361412631107624969131540538),(1199,1103448437078818872),(1200,1058466323049865370),(1201,1049405241550372920),(1202,118211795869846),(1203,4464643547774184783897),(1204,1103448437078949944),(1205,113813011087519),(1206,783705507382526032),(1207,10201014327),(1208,113810661957786),(1209,972895730905194646),(1210,8080624275417260540046),(1211,1040449725315760270),(1212,545000433883340856),(1213,968389380955103382),(1214,14430126247),(1215,128098406629393),(1216,127008760971415),(1217,936862535503962271),(1218,114363102478503),(1219,87420771614784),(1220,73450656103665879947215002),(1221,113813010833550),(1222,118211594494102),(1223,99517681959056),(1224,747680009636225049),(1225,118211594543254),(1226,8966144560948835467414),(1227,1035894440654798904),(1228,65289927034742093155786766),(1229,569489294552019764384471973930),(1230,12416557208),(1231,8412710711890890293448),(1232,1053968764360220736),(1233,66527702081584),(1234,97314161885264),(1235,73449991975806942420074552),(1236,4928925150844233405804474863640614),(1237,1094477526070509718),(1238,1040455772025438313),(1239,1094477526070542490),(1240,292764215570325529),(1241,64878568759355),(1242,927828394320977935),(1243,64878367170607),(1244,1094495120471548054),(1245,129207314784410),(1246,1026938926232289433),(1247,8929264587446643253417),(1248,62266542601553249636319264),(1249,553978492321464352),(1250,1058466322915647686),(1251,1067478470241165512),(1252,553991138517336086),(1253,1094498968359362743),(1254,549504032906534974),(1255,127007620407462),(1256,8634067138824709456076),(1257,8375353294700285845542),(1258,986391685037965471),(1259,15638143153),(1260,8043627195683594027164),(1261,1053945129088696474),(1262,36876296263881448235851818),(1263,100066296062006),(1265,990912328102273183),(1266,531472589483401241),(1267,68916704768358342830153928),(1268,1040449725517127830),(1269,549504031027224607),(1270,4464643547774251966489),(1271,4464503914743112024095),(1272,129207784661197),(1273,129207784562893),(1274,8523413694331284431046),(1275,133605830910133),(1276,788217356233130129),(1277,111611974123661),(1278,4501415426636164587551),(1279,1099011914909311159),(1280,100615985512590),(1281,8929188004258516697120),(1282,932347937874485393),(1283,986376289995956366),(1284,7248609359),(1285,8634112121488494018607),(1286,495439394686246926),(1287,102815746965565),(1288,120410483581133),(1289,86869472190497),(1290,599233709292125307270466224332),(1291,986391685037899935),(1292,12349530255),(1293,3800425643785434161174),(1294,85772108242972),(1295,8707921672962785812686),(1296,1094498968896454834),(1297,15571149026),(1298,133605831123154),(1299,100616052662417),(1300,66527366496326),(1301,8966176092744169619654),(1302,8375664079363223412878),(1303,4464643547774251884569),(1305,70730683825120790760251596),(1306,6715326478648993103902),(1307,71031291772808704465240096),(1308,1094477526137757862),(1309,121510666248348),(1310,819741997962543137),(1311,8929287102147990094003),(1312,14497276114),(1313,113813010128967),(1314,1094492919501873327),(1315,118761685827751),(1316,531473140380483654),(1318,13356171447),(1320,1094477526137757874),(1321,12349530290),(1322,7969961814928823419033),(1323,4058765631409378418702),(1324,4243215057748501389391),(1325,1058472916629209118),(1326,1058432781971808286),(1327,289712427268365160154757873716),(1328,824256049930616982),(1329,119856968712281),(1330,79170743304224),(1331,109413689344166),(1332,112434565867713786131447860),(1333,118208238706833),(1334,127558852821199),(1335,963869287847886937),(1336,534854176828936409132123234440),(1337,127008761258150),(1338,127008761307311),(1339,65289927295978364233457804),(1340,10604380193),(1341,7933054830278254051511),(1342,1058466873409683661),(1343,2398355985748245848089),(1344,6973711534709032681518),(1345,43435675607057),(1346,4058644027621698166801),(1347,56630687948874),(1348,549489738181656602),(1349,1094492921246490777),(1350,4464648038178196152352),(1351,10738720922),(1352,102815075917981),(1353,113811735707807),(1354,113261912137782),(1355,113810192195737),(1356,100617059385495),(1357,8707921672962785788108),(1358,304568917292938240479640084502),(1360,127007486197935),(1361,1226679837741495613525919272475096149085470754),(1362,15638003897),(1363,128104850071694),(1364,128653330300961),(1365,14563278880),(1366,57179973885999),(1367,698125018559299658),(1368,120406858768467),(1369,50583642505248),(1370,127008023134358),(1371,127008023134367),(1372,495455338007896081),(1373,995409330659524750),(1374,4665414777546452971141873311023151),(1375,4464643538428000198681),(1376,120407261962397),(1377,1099011915513651410),(1378,544992185666773017),(1379,297137346941367964621597106216),(1380,127008090284182),(1381,59378997256240),(1382,833201669352587296),(1383,986404330831208603),(1384,4464643538427195088921),(1385,8633859946850014077069),(1386,481935193277063238),(1388,113255872200736),(1389,120960976576587),(1390,8412670175095660576910),(1391,133605831139541),(1392,14430126223),(1393,5906227232),(1394,810743601982406719),(1395,972895730301067417),(1396,127008090284191),(1397,124806650757288),(1398,125359158263965),(1400,118761684885575),(1401,8929206035155875692742),(1402,98967590600768),(1403,100065759207481),(1404,824258249557745814),(1405,127008761372855),(1406,133605830860978),(1407,1819521877275213875),(1408,133605830877365),(1410,896281202939060246),(1411,130305953980587),(1412,8412557571359201657000),(1413,127008023134361),(1414,7564079388915934544008),(1415,127008023134391),(1416,133605361385687),(1417,6309142291667310993422),(1418,127008022716505),(1419,118761685827743),(1420,1040455771018805398),(1421,127008761110687),(1422,8633927509641927180442),(1423,69822771741062090338271288),(1424,986391685037965469),(1425,1089973926376063130),(1426,127558852731055),(1427,87971601793039),(1428,1089973376687325334),(1429,1089998115900416150),(1430,1089998115900416159),(1431,11812593815),(1432,127008090284215),(1433,8929215044004330766538),(1435,65288746528717261354746001),(1436,127558852591759),(1437,133606435258599),(1438,127005942538393),(1439,8412701700842472407194),(1440,1094478076094898330),(1441,53199119357155448965939336),(1442,9003105606939157643476),(1443,133603213639863),(1444,725115278295760944),(1445,1089988770051088473),(1446,788217356501598353),(1447,932332544577454225),(1448,127008761372879),(1449,1044962122311000233),(1450,1058466323519676623),(1451,8929215044004330725581),(1452,8670996659617572446408),(1453,1058470170803519662),(1455,972886933268275348),(1456,8412701696994047139994),(1457,117570471175457090184601610),(1458,950324398467506198),(1459,1062970472500002995),(1460,1058448728716075162),(1461,15089887047994768236578),(1462,129207314809039),(1464,127007553347729),(1465,113810125045910),(1466,118761685901495),(1467,1026942225639629000),(1468,1094503917571096746),(1469,35737282363406),(1470,544992185129762863),(1471,120409073991837),(1472,16241279009),(1473,14564376781),(1474,103916332564659),(1475,6604483882421463040082),(1476,113808983597127),(1477,128100487495728),(1478,1026938926433222798),(1479,7637843837313205141535),(1480,127008761307319),(1481,127558852665527),(1482,792724803412279342),(1483,133055538471123),(1484,1058470170803527855),(1485,133605831155925),(1486,12214255646),(1487,113261912383542),(1488,96768768655505),(1489,128655075172406),(1490,1058449279075868826),(1491,127008761372847),(1492,109413152407694),(1493,936862535235526815),(1494,8634058125027915120782),(1495,48383813484561),(1496,8670987648019868508330),(1497,8670987648019868377263),(1498,7674638245172531699743),(1499,4353895519991332724758),(1500,8966176092744169758924),(1501,126456051843135),(1502,101709188030496),(1503,11812593834),(1504,3837386685927263756335),(1505,10671562897),(1506,125908511481958),(1507,837748699420827695),(1508,213862125977699),(1509,1094498968359354550),(1510,8634058125027579388063),(1511,11031603344631304355874),(1512,1040432681274695830),(1513,1094498968963571890),(1514,33248374904214966652682271),(1515,495431696293117966),(1516,4243192539750297198647),(1517,837765749569536142),(1518,113254932553775),(1519,128107534688406),(1520,927828388952268815),(1521,113261912113209),(1522,1089970077414260850),(1523,837768498281513018),(1524,96218006151321),(1525,133605898174575),(1526,8929066404873380405418),(1527,914291202865094670),(1528,1040432681274720431),(1529,56523739206568186084786208),(1530,1040455772025577647),(1531,810742502202261534),(1532,101717040857255),(1533,96768768655519),(1534,103915594293407),(1535,96217939001494),(1536,65894353100627797011456017),(1537,539785382922449352048301695008),(1538,532370741000900062143799582873),(1539,129207784399021),(1540,12416606375),(1541,1058442131310518414),(1542,86869606842478),(1543,73147945028910507017625755),(1544,1040445325658235025),(1545,1089988765756014654),(1546,1094503917571063974),(1547,1035945567341568064),(1548,1094503917638443174),(1549,8929287102147990094004),(1551,127007485984943),(1552,102816753819818),(1553,118209782366383),(1554,129207784300717),(1555,842269349196808334),(1556,14831779872),(1557,644071377401937999),(1558,14831706144),(1559,819754099772031039),(1560,6899906538516851638414),(1561,36574359871296433486757920),(1562,1053962723422486682),(1563,118209245339802),(1564,986406528444915871),(1566,100617260753046),(1567,19940651254394088964519503546731003938),(1568,100066027626524),(1569,127008761053359),(1570,96768768680081),(1571,56523923687580201645121566),(1572,96218677321873),(1573,57179973746735),(1574,544994935452475439),(1576,6174277649),(1577,50583373881369),(1578,36876591447815424607707186),(1579,968390481540219023),(1580,990912328639144093),(1581,15638143144),(1582,15638143161),(1583,1094503917571219657),(1584,7600878300365559554063),(1585,8929061901823307538601),(1586,4501523517975896342554),(1587,4058639516323945988113),(1588,4353827965996922167366),(1589,35737886384160),(1590,481939042305957930),(1591,67078128787518),(1592,544971293200973849),(1593,130307833036971),(1594,69823878640316744065187990),(1595,8670996655768945770638),(1596,927827294809628700),(1597,8043298378478862778432),(1598,100617126535310),(1599,4353895520541424107599),(1600,515045623493308057539496787994),(1601,85766202204185),(1602,127008760987814),(1603,66527366225945),(1604,914297800673083418),(1605,851247953900666912),(1606,824246703410593945),(1607,8707921672960638042284),(1608,101167352111263),(1609,114363102257303),(1610,1058466322714157231),(1611,133056342933609),(1612,1035888392803975216),(1613,828762948696924319),(1614,98967590600824),(1616,391843957598109727),(1617,113811266068646),(1618,8043627195683057156252),(1619,67078128984126),(1620,129205167063215),(1621,1099011914909573335),(1623,114905944817711),(1624,68916852234211894783967389),(1625,1058448728514674833),(1626,1094478076094898346),(1628,8412557571909225906343),(1629,118209849516198),(1630,113811198918822),(1631,126454441304094),(1632,8486430102296889712670),(1633,1094501713648107550),(1634,14026473504),(1635,8375664084311025746090),(1636,15705358447),(1637,102816485359770),(1638,819743103312715800),(1639,1053941280395296874),(1640,927840490828922958),(1641,8486430115490425069607),(1642,128658296397871),(1643,35968458011863079559888927),(1644,981870484633411611),(1645,6174736416),(1646,113260301525022),(1647,96768767647783),(1648,128655343706227),(1649,14831714336),(1650,711654509138894875),(1652,4058549434985549742094),(1653,1035926881885814886),(1654,292766963275653137),(1655,1035927977906790439),(1656,67078129041470),(1657,4058639521273291726862),(1659,101167352037529),(1660,544971292194103321),(1661,1094503914618151085),(1662,299617156619161784526542594073),(1663,1062978719374221482),(1664,292766964819157017),(1665,8412557571909225906326),(1666,355810761995763743),(1667,4929190097820775491742683230421134),(1668,128656685785135),(1669,101716705263788),(1670,62870562861605474578579596),(1671,1099011913835569335),(1672,544999332425170969),(1674,117657945374752),(1675,96768768680078),(1676,4464404833902378016800),(1677,824254949747793983),(1678,1089999766509469807),(1679,819740898450939932),(1680,16241320023),(1681,6863017558368784269427),(1682,806210858115325990),(1683,4464404830053214715921),(1684,289712427268365154106101604386),(1685,8523219956523910791200),(1686,127558851551271),(1687,133601266884638),(1688,391843957598208031),(1689,531472590087725078),(1690,13825605713),(1691,127008761110703),(1692,126456051982423),(1693,127007485976746),(1694,842269349196734606),(1695,927841584702472224),(1696,968370137823649937),(1697,95667712679960),(1698,824254950418817166),(1699,133056612221051),(1700,4243161012903638130719),(1701,7305658334849832984718),(1702,8633778846318163853344),(1703,544971292731105312),(1704,15369650290),(1705,1089999766509543502),(1706,59378930032687),(1707,1053962173397557326),(1708,819734301381173264),(1709,927820692370874383),(1710,133056612311163),(1712,20438908871767620104631249861729312796),(1713,65889888668765151050661916),(1714,2398355983549021290525),(1715,15052993575241854238749),(1716,15436914807),(1717,100616455241785),(1718,100066028085276),(1719,4538191809097369034784),(1720,35737886392351),(1721,6863008500583537827867),(1722,55617266144289887205113992),(1723,8117382631936224346265),(1725,69519949783159397037760543),(1726,133054732361806),(1727,1089984367172452384),(1728,1089999763288317982),(1729,60478307303456),(1730,128658095661223),(1731,545000433077903416),(1732,128654740144299),(1733,927841584031473721),(1734,6715425585332478287929),(1735,963856090285154332),(1736,4058644027621698297887),(1737,103915124400186),(1738,292766964349526048),(1739,126454441369630),(1740,7600878256385832640544),(1741,2914864813214439653390),(1742,534845109737661303627906728072),(1743,819722209773223998),(1744,465521978325794411181817249814),(1745,10604478497),(1746,119857237172288),(1747,102262836715584),(1748,1026919682966642856),(1749,1089971175985963038),(1750,126456051982451),(1751,8633913994994351669371),(1752,133056611958907),(1753,1089999767046414422),(1754,14026506272),(1755,1053955574985613390),(1756,4464643547224429158422),(1757,119858982215770),(1758,128655343706232),(1759,1053944577990287390),(1760,128657491189880),(1761,1035947769317908582),(1762,1053968771272630374),(1763,1053944579600900150),(1764,7600896314764337471503),(1765,1089973375009251358),(1766,981886983952359454),(1767,111605732073489),(1768,102266796171322),(1769,117661569572942),(1771,10200817695),(1772,86871619674145),(1773,981886983549706264),(1775,981886985562972214),(1776,113259898937422),(1777,981883686357368922),(1778,102264782659642),(1779,810742502202146832),(1780,126451958227008),(1781,7932942225992777457819),(1782,114912791191752),(1783,86871620321313),(1784,119861129699418),(1785,117658214129692),(1787,8670987648569691291822),(1788,8043618117555973234715),(1789,1094477526070509711),(1790,1053968769125146726),(1791,1094495670428688586),(1792,126456320417850),(1793,1026938926433222801),(1794,119310770569368),(1795,1094501717473976503),(1796,2398355983548685738001),(1797,16242229367),(1798,1040450275608486038),(1799,1089984369185931345),(1800,1049452525919731854),(1801,8929061900173704495227),(1802,981897980947685454),(1803,69823878775441777262977166),(1804,66527366078481),(1806,1040455771018895529),(1807,67078128648239),(1808,85771571306524),(1809,127005942538399),(1810,968374535937319057),(1811,1089938187684266046),(1812,133605361377423),(1813,927820696128970767),(1814,9664077871),(1815,544971292731113504),(1816,4353679326865904680982),(1817,544992736429408312),(1818,120409073909919),(1819,549504032906395695),(1820,981870490338172944),(1821,1067478468093370536),(1822,8634112137981370122296),(1823,1058466322848006215),(1824,837748703783444496),(1826,837753101829955608),(1828,1053944577587634200),(1829,981886983012835344),(1830,522446363948789168384311025689),(1831,1089988768172007454),(1832,495421800084398097),(1834,279249568330465294),(1835,4949509651067026421044859769364655),(1836,8634040080387332194393),(1837,1040455771018879144),(1838,544998782938046486),(1839,1089999768120082543),(1840,968374536943951935),(1841,1035930177131929702),(1842,102262836756595),(1844,8634040099081110380633),(1845,264949999373134790097285537823),(1846,127008022913113),(1847,1040450824223269030),(1848,15436021871),(1849,544971292194111513),(1850,10604445729),(1851,102264782405665),(1852,119855022694464),(1853,68916852360328629752225946),(1855,6752256010983573938208),(1856,115458788237401),(1857,806211407468380186),(1858,133605092925618),(1859,133056611442752),(1860,119859250683968),(1861,927843786075037774),(1862,113260301500449),(1863,120410617389210),(1864,126454441230369),(1865,981886983952359457),(1866,66497856869826268782346380),(1867,121510732693532),(1868,824246153520562329),(1869,128658296397888),(1871,8633923006042299809964),(1872,1035945575864393792),(1873,1089999762885664792),(1874,1089999768120156262),(1875,10470162465),(1876,15369224225),(1877,71032804604059206840533146),(1878,73148683042801838890270862),(1879,8966158060200966676649),(1880,1053956124741918895),(1881,47758178229947552298696734),(1882,68915671633582329186009230),(1883,8080642281021287686286),(1884,8929210538203599462559),(1885,1089990971021189270),(1886,65289853522512868277403784),(1887,8929291605748087439565),(1888,8966171583096624423118),(1889,1053967121334788255),(1890,88515048570927),(1891,6715299425711926149152),(1892,118761685901471),(1893,8634058125027982229646),(1894,837748699890663473),(1896,1058472920723611790),(1897,15772459210),(1898,65289816399338940839149704),(1899,128655075237994),(1900,549504032637960239),(1901,6862481561285260869664),(1902,32341680539510592244146190),(1905,549504031027347503),(1906,126457662595150),(1907,8670996659618042249416),(1908,73146838206245638688153714),(1909,128649974259743),(1910,119857371365409),(1911,113259361976353),(1913,1053921484755968033),(1914,128653464518689),(1915,981871590655082529),(1916,67078129041467),(1917,128653061865505),(1918,837756952133451792),(1919,6715412063531567661088),(1920,50582837010463),(1921,549499634591449143),(1922,10671570977),(1923,128656685785152),(1925,15436013632),(1926,15705161839),(1927,4058639521273291857951),(1928,14429577299),(1929,119860592590929),(1932,1026938926232314009),(1933,8523373161384681029832),(1934,67078128672815),(1935,15504023778),(1936,1892581),(1937,1058466323519627465),(1938,14564335648),(1939,463918595676823569),(1940,4464643538427194843158),(1941,1053962173465280654),(1942,599233709255209296725185814699),(1943,495439394417811470),(1944,4058765631409310801934),(1945,1035894441325936704),(1947,15052993573043837698114),(1948,2398355985747708993553),(1949,1040455771018879146),(1950,101716571005079),(1951,102258474164279),(1952,85769960300575),(1953,549505682375368766),(1954,1089971173032583200),(1955,644071375254192175),(1956,119311039037584),(1957,123616354697178089867583522),(1958,66526628208672),(1959,4353823459647710224415),(1960,4538178291700880195598),(1961,4538191808547076177934),(1962,37177383831479907757850655),(1963,10603716663),(1964,8928737585466874126367),(1965,8670987639217332027440),(1966,495455338007896111),(1967,66526292598816),(1969,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2418684bd13e1 0x25c1e5813b0c4e 0x26d400d862f0277 0x354c2db8719024a) (w 0x17442ea80e90eb6 0x49601881890212 0x17340eb8e3b177d 0xa3c3e981671292)) (q (w 0xc4604b87ed0522 0x2413b861301e1 0x16dc25b87150276 0x3a1c396873b0752) (w 0x4940c480970062 0x175408483110546 0xa8a092c1890062 0x147470980e9036a))) (q (q (w 0x133c6ae87350eaa 0x594265815f02c6 0x1faa09dc5d10baa 0x3c60c4809701e2) (w 0x9e41488bf302cd 0x354c07482a30fda 0x17543e980f11d0e 0x62408480970ba2)) (q (w 0x8a413840e98062 0x4ec09280e9051e 0x12f2074c189012e 0x17340e6851d1656) (w 0x25c3e98e130a5a 0xa441478db10312 0x42409280e91432 0x3a60c480310276)))) (q (q (q (w 0x3c6240852b0b99 0x147c156803301ad 0x14ac4dd836301e2 0x1f5c3e740f18062) (w 0x2ce2078c7d301e2 0x140423284bd081e 0x10f4240836313e2 0x3c40ae87cf0fae)) (q (w 0x108c57140f18062 0x354c1d489990213 0x3c62e8803701e2 0x7f410489250545) (w 0x175425585d5024b 0x2e5209dc3a90ba2 0x107a188c1fd0412 0x3a1c6a981090276))) (q (q (w 0x10ac619413b81e2 0x1732248c5cf0baa 0x33b2250c4d1099e 0x1ec467844b78256) (w 0x336c55884088b6b 0x17660188cf08ba7 0x6e21c0c3810069 0x1ada313c069039e)) (q (w 0xb74082462f8412 0x312a3afccf10daf 0x10436247759c5a 0x1fae1a58dec8fbf) (w 0x202e08d806514f1 0x1472256c4ad0d25 0xcec31f4819836a 0x8bc51048e98aaa))))) (q (q (q (q (w 0x65c472816691db 0x242e66283a091df 0x247e0808f5719e1 0x12b2493c2db0209) (w 0xb6437280bb019e 0x99e13382b29333 0x99c06a89990ddd 0xb64372807b0dda)) (q (w 0x26664cc86ec84cf 0x1b9406a86ef1bd6 0x14450049e185b2 0x1be413389e11403) (w 0x23c5b942678dd6 0x278404c895493c3 0x255616c86e505a2 0xaac37787a71331))) (q (q (w 0x1b94133895501aa 0x99e37c86eb05b2 0x32d24aaca010dd5 0x5e425d8a810f8e) (w 0x26ac1388185002e 0x354510809900a2 0x99c11787a712aa 0x1b8c37582d90dca)) (q (w 0x1b5c133c927080e 0x249c1bb84068dc7 0x1b9404c84068dcb 0x66c12381668dd7) (w 0x5fc0fc8bdb04ee 0xb6439080551922 0x1641578c9a8f4f 0x33c0a7817f197a)))) (q (q (q (w 0x1bac44881170f4e 0x1b8c20380550dca 0x6ec1b280da8dd7 0x1e9c1578c3c8f4f) (w 0x154448817f03f6 0x51410980631306 0x31f404c8055022e 0x1b8c20380550dd6)) (q (w 0x30c438c46eb8dca 0x1bac37186e505b2 0x101c02784070232 0x101c37280990dc6) (w 0x1b8c08082de8dc7 0xe82372ccf10dc7 0xe821bdc3a306f6 0x2a4c53c46eb809a))) (q (q (w 0x544d547a78236 0x10ac25347c7802e 0x14024ccc18912ab 0x20a641484eb139e) (w 0x15cc23185c51681 0x8bc1b584bb1396 0xae416880d89397 0x245c5108519196a)) (q (w 0xdec1d188291396 0x27c04c800d0742 0x20a63e3822f0026 0x14646108cfb15d5) (w 0x8bc13b8179168e 0x27842d8857293c3 0xdec1d189cb0a06 0x20a413b800f030a)))))) (q (q (q (q (q (w 0x37ea414c7c7045e 0x3ad474f49cb801e 0x15cc2c285c5133a 0x374c4b349e1845e) (w 0x12ec27584ef0eba 0x1d3c3aa827913c2 0x31ac15149e18d02 0x1aec09389e1100e)) (q (w 0x24c04f80990d02 0x9e43e386e31356 0x49e39689cb168e 0x278661081a71079) (w 0x1b8c4f08cfb19a1 0x5e40b48b470e5a 0x6143ce817f0546 0x27863718829024e))) (q (q (w 0x15e43ae8ee512f1 0x1d5c4f084bb0ae6 0x9e44148127030a 0x20f2093c22f168e) (w 0x220a414c5390dc6 0x734477888395d6 0x93c0cb822f135e 0x1cf4688867c91df)) (q (w 0x23bc5a049e185e2 0x23be117827104ee 0x2afa518ce730eb9 0x3234345494d929a) (w 0x46c09081310d8e 0x292e0b08bec8263 0x3d12527c46d1e99 0x2a7e12c8a819702)))) (q (q (q (w 0x25bc558c4371865 0x173c2ea8e870f26 0x2e046ae8f191d46 0x292c2984abf8602) (w 0x2afc0c44ad798e6 0x2bbe0c18a72957f 0x3a1c3c98c970f65 0xa8c25f8aef1607)) (q (w 0x2a7e55f85d5153e 0x13b40fe83a50785 0x5fc02981f90742 0x2e0452743c38ba2) (w 0x313255fc7931b66 0x61441e8ea50a12 0x1e3c2e885d502d2 0xa3467b868c95df))) (q (q (w 0x2bbc635879304f2 0xf0c1514aef8f26 0x2afc50a832115de 0x351c25f85d51d0e) (w 0x1c4418183011702 0x193475243c3953e 0xa8a54fc4bf174e 0x3a1c1468a9f1ce6)) (q (w 0xf0c78c8ea30f26 0xc045c08d5d0baa 0x6e40b082328787 0x23d42e64a9f93b6) (w 0x2e042ea8947129e 0xf0c4398e870506 0x253e3c98d471aba 0x7f41088ba10cdd))))) (q (q (q (q (w 0x22c130816905ea 0xa0c4a780d51b02 0x175456b87931d0e 0x1c446a38b810b9e) (w 0x11224a7cdb11b66 0xa0c17a8b0303fa 0x3a1c5c085d50f26 0xab46248be4957f)) (q (w 0x2afc3374aef859e 0x24241aa8d811506 0x2d5c1ea8b331aa6 0x21cc6d8894f060e) (w 0x1c446a38d5d0786 0x2a7c591494f9b66 0x3d141514a9f81aa 0x253e5c085d5129e))) (q (q (w 0x2a062ea8a810545 0x24ce49985c50565 0x1a340fc8b2f01e1 0xa0c17a864d03fa) (w 0x2e9c3c981751d4a 0x24cc2e682cb17ca 0xdfc0d78c391d0e 0x17542348b2310c6)) (q (w 0xf0c4398b81097e 0x253c3888d471aba 0x306a078cdb11502 0x25409d493395de) (w 0x2c94752864d0d1a 0x3a1c38882831aba 0x2afc5d384fc957f 0xf0c5c084bf0f26)))) (q (q (q (w 0x36c406a8a81129e 0xe8a078c0f11a8e 0x13f6029832b06be 0x2a044a78d4701e2) (w 0x2cbc701866e81e3 0xa0c17a81fd0422 0xf2c3c989d11d0e 0x253c54080f1061a)) (q (w 0x21cc5c085d50e22 0x3c66a38d5d0786 0x253e04f83cb1325 0x36a416585870b99) (w 0x10ac32c866f1a8a 0x14c43c9894f1b66 0x351c6ae8873061a 0x5fc0fc8cbd035e))) (q (q (w 0x2d5a2c3cdb100a6 0x21cc5c0858709fa 0x3c46a38d5d0786 0x3ad40748c568b0f) (w 0x308c114840102fe 0x3ae41838b810f26 0x35741e1809f0fda 0x161c6d880f11a8e)) (q (w 0x1734129826e81d3 0x19bc49982cb0452 0x3541aa8d811506 0x3a44288ebf1666) (w 0x35741e18873060e 0x3c40bf8db11a8e 0x36ca074c5871aa6 0x27443c983cb1ebe))))))) (q (q (q (q (q (q (w 0xf0c4398b81061a 0x161c6a98d471aba 0x10408640e981d2 0x200c64b8cae8b0f) (w 0x24ce5ab835f16a2 0x21443e7890d1431 0x464547805f0fc2 0x141c36480d50132)) (q (w 0x8244998d530752 0xf0c43984bf1d0e 0x36c40788d471aba 0x17e2ea80e90546) (w 0xa8c6a9895313a1 0x3a1c18685d501d2 0x351c1e1887300be 0x5c73f405f9aba))) (q (q (w 0xf0e02383a1002a 0x2e041d283b30cde 0x3a1c2ea80e90546 0x325a078c0f100be) (w 0x3c462584ef14da 0xa8c743820900be 0x17e25f85d501d2 0x5a40b68c851d49)) (q (w 0x87c119863302ba 0x1ebc6a940e9897e 0x141e10a8da881e3 0x36023d6c7ad1d45) (w 0x351c098812101aa 0x16cc16886a91d0e 0x251a098cdb100be 0x333a3f0c3030796)))) (q (q (q (w 0x17c2d982cf12ae 0x4c43d68db10596 0x1e4474382bb0baa 0xbc2098c05f0b66) (w 0x17543c882830272 0xb443548e870576 0x16cc098870f1b62 0x3bac635413180be)) (q (w 0x1c3c54f82831b02 0xa8c3c88db11a8e 0x17c2d98e870baa 0x27c701866c8f5b) (w 0x12fc5a88ea51c32 0x17c2d987911aba 0x194610486509267 0x13c4752818509cd))) (q (q (w 0x16cc3c884bf09de 0xe941e144e780be 0x139c32c8c4b0cda 0x1d644998db30856) (w 0x8243c88eeb0ca2 0xf0e02f85b31d0e 0x184c0dc81d10b99 0x35450b89090566)) (q (w 0xa8c3d683c31b02 0x4c46d88d470baa 0x194606a876089cf 0x184c2e6837f0a61) (w 0xacc2338469035e 0x3cf413b4759856a 0x6bc1578ccf04de 0x2b3450c476182fe))))) (q (q (q (q (w 0x1d845df81fb03fa 0x5fc3288d811dd6 0x17c2d98e870baa 0x36c409884e70eb2) (w 0x4ec71e47619a8e 0x1f4c2e68ad709fa 0x12440c48ba71aba 0x34c6d1870f0506)) (q (w 0x1d84743879101aa 0x4c42738759097e 0x17c2d98d471b62 0x1eb404a8e3c8f5b) (w 0xa0c2488189174e 0x1d8406a8da30e1e 0x12fc273875901a6 0x3a1c0988db11a8e))) (q (q (w 0x139e02f85b30f22 0x175478c8ab11d45 0x357443984810b9e 0x1c3c14184910312) (w 0x139c24286a90272 0x16cc74387911a8e 0x14c078476180be 0x1214354813908da)) (q (w 0x3a1c02f85b31a8e 0x27c43f865881e3 0x8543f689570cda 0x7e475a81fb1b52) (w 0x35743b0817f01e2 0x121435481391b62 0x17c2d98d4709ce 0x1b3414c40f19d0e)))) (q (q (q (w 0x56c50c80111e5a 0x2640dc811916e6 0x35450b82b301aa 0x36c46ae83c31b02) (w 0x351c27384810262 0xf0e2ea80f10546 0xa8c1e18d4f0e1d 0x1214354813901e2)) (q (w 0x3a1c6a385d509ce 0x3c602f85b30f22 0x46c0978e351b01 0xf0e7438db11a8e) (w 0x36c40ef80e91d3d 0x1c3c0b087910262 0x1c3a074c05f0b66 0x16cc273c791123a))) (q (q (w 0x1b362ea8e8700be 0x98409d80811d45 0x7e40c48169171a 0x360459780450922) (w 0x35746a385cf01aa 0x19b43c8870f0506 0x16cc36681fd0422 0x3a41518db100be)) (q (w 0x175474380f10786 0x1e7c05a814a8277 0x7408c806900ca 0x12145978045006a) (w 0x2394125848110e6 0x19b409d82b30eb2 0xa8c36681fd0422 0x35746a385d501d2)))))) (q (q (q (q (q (w 0x16cc74381311b62 0xf0c078816100be 0x21fc13c8c3281d3 0x5fc61187ab04de) (w 0xf0c07482291d3e 0x3a1c3c880f102c2 0x16cc6d885cf0baa 0x52a02fc13100be)) (q (w 0x1ae03580690036 0x1b1a074c5d11571 0x62472c8099093a 0x12ec1e08e0710e2) (w 0x1e4434589ff1a1e 0x3a7c528828f04a6 0x17c2e785d10baa 0x93c5a340f182c2))) (q (q (w 0x1a2a078c05f01e2 0x175413c829114fe 0x12ec2e285728263 0x1aa40988a3902f6) (w 0xb3c1688739199e 0x4c615d80f100be 0x341a09dcb4700bd 0x396436389cb1c9a)) (q (w 0x1e4434580990ece 0x5cc14889ab1846 0x17540d78a51199e 0x3c43bf85cf0ba2) (w 0x5ee02f8131196a 0x49a1e1c0930531 0x5a40d385d117aa 0x56c65a83c31356)))) (q (q (q (w 0x17540bd82a31d3e 0x124602f80f10262 0x12ec5108c050531 0x124436380d5030a) (w 0x2d0407883c31356 0x32d40bd8e9f02b6 0x17c5a3805f0262 0x17442ea8bd481e3)) (q (w 0x3bdc1784131824e 0x1cf20bdc5d50e62 0x19f439789e1129a 0x1ada1e1c27905e2) (w 0x9e409983c305e2 0x17c2e785d50576 0x24c04c82d10276 0xf0e02f8cb5013e))) (q (q (w 0x22942e689030a61 0x2bf40dc84bb1cae 0x5740b081650b0a 0x3ad2248c05f0f8e) (w 0x12760fc819b1106 0x272c09d82690372 0x27c156849100be 0x24c09d899d0786)) (q (w 0x276c0e6849c8923 0x272c2488b4111ca 0xf0c09d826900be 0x9a64418166839b) (w 0x1cf21e1c9f70531 0x6244058c6b0f6e 0xb3c65a8d89039e 0x5fc00481670546))))) (q (q (q (q (w 0x2f4c2bc84d11396 0x17546c2857313ee 0x26ac0cb82790b9e 0x73e09d805f039a) (w 0x32d461082cf1bc5 0x175409882a28923 0x12440d386bf02d2 0x73409d89ab032e)) (q (w 0x73c07885b900be 0x9a425d8afc8263 0x26ac0cb81af0302 0x4c409d805f039a) (w 0x26ac0cb81cf0922 0x3c42dc813b039a 0x30141e1413180be 0x3542488d851442))) (q (q (w 0x26ac47781970262 0x3c42dc813b039a 0x16ec39c40f180be 0xf044d341318e2a) (w 0x10ac0c4413b8812 0x73e04189c8839b 0x3c444e8b1100bd 0x15d4211895e8787)) (q (w 0x160c1e785748923 0x14c60978130893b 0x1a2e32f85bb0cd9 0x36f421183c30399) (w 0x173c2d643c381e2 0x36f452986cd84f2 0x9da3b0c3c301e2 0x1fc20447679b0a)))) (q (q (q (w 0xf041e185cf0ece 0x15e42ba83d1119e 0x3c402f889d0ec2 0x15e436687f68787) (w 0x2f4c6de8573039a 0x3c402f889d0786 0x173c0e684088d9b 0x233c2bb83c11b7a)) (q (w 0x17c44e83c317a6 0x17a078c6cd01e2 0x1a2a1e1c89d093a 0x5046df8e491786) (w 0x14c60988531027e 0x1b3634b85bb0d51 0xda60178b4f06d1 0x368a3b0c2d11641))) (q (q (w 0x1d9e08d87611c6a 0x1a6435b811f0cc1 0x1d9c29840f581ea 0x235c2dc8aa8823f) (w 0x3bb42dc8ef48ecf 0x47c2988767038a 0x99e13382a2823f 0x3642298c0a31bad)) (q (w 0xb9c40647ad8a8a 0x1fde2a28f0e8fa7 0x3c62405c5371e5d 0x16f44fe480d8602) (w 0x20f616e883c9107 0x1f82467c59d1e9d 0x286c37147e18616 0x240e17581e491af)))))))) (q (q (q (q (q (q (q (w 0x243a175c2eb03d1 0xba4130490f8a86 0x24ce16c8edc923b 0x9aa132c59504c9) (w 0xb647a8426b855e 0x3a61d680e8928f 0x35822d0c5db0b41 0xc14406494d9eaa)) (q (w 0x20f629c883c901b 0x16824a7c1051b3d 0xd3413945a18bae 0x254e2cd89a884e7) (w 0x2c42170c05305c1 0xc624d3c3d10922 0x1cc13184d715c6 0x1854315861b0792))) (q (q (w 0x336c23c83df05fe 0x190c2d643c9866e 0x233a1efc5cf0812 0x14c68b461b862a) (w 0x190e0468bfe8c57 0x173c4d4c87f0811 0x17142ba83c10802 0x46403f82b300be)) (q (w 0x286e73c873893c3 0x9a24f0c04f13c1 0x13ac2c281f9033e 0x1e242ba804f0306) (w 0x16140b34a5180be 0x13c2ba8a2d033e 0x1dc40c184ed09d6 0xc5452885b90ede)))) (q (q (q (w 0xc3c1e08bcd1aae 0x3704218840b0812 0x21402f85cf035e 0x294607880d50912) (w 0x294415889211435 0x278406a84530912 0x248608f80f10baa 0x370421882870275)) (q (w 0x1224042805f0b9e 0x275209dc45301e2 0x4ec4f0c0d5163a 0x190c4f0413b9242) (w 0x286a490c13b01aa 0x175415982bb1a32 0x37040788489023e 0x16e46a649e19242))) (q (q (w 0xc1c1fd4a51823e 0x17c2ba83d308be 0x286c215828312be 0x10042e789e1055a) (w 0x6bc6e080f10912 0x16e46f142ad9242 0xb2c027894b199e 0x248415682b1059e)) (q (w 0x10ac5288c02855b 0x3c424481c5023e 0xab45e185d50546 0x286c4908dc10276) (w 0x16e43c4413b9242 0xfee06888d2855b 0x27ea22fc5d511ed 0x50c43380fb06d2))))) (q (q (q (q (w 0xda60ad80d1090a 0x8c469cd270d15 0xa8c0ad8dbd1706 0x10fa011c5d517d2) (w 0x47c05880230692 0xf0c04680f11b8e 0x13c0ba81f08047 0x23dc69382a291ef)) (q (w 0x1f401181470d16 0x6ec22f8c8b06d2 0x227408f85d502b6 0x371c6de82830786) (w 0x51c469402381e2 0x2b0403e43699b7a 0x23444e8369015e 0x60c4218dfc86d3))) (q (q (w 0x2d421f83470032 0x13c1fd807d039a 0x36f4046889d0802 0xd1c1b482a2868f) (w 0x47c2ea80230526 0x36f414183c30802 0x8e078813b1b8e 0x8c00d87c10d15)) (q (w 0x371c141811f0baa 0x8e09d8dbd01e2 0xa8a1a3cae31b6d 0xbd463581fd10ee) (w 0x8c0b081bb068e 0x17546de8283039a 0x3c46e38401023e 0xa0468840238276)))) (q (q (q (w 0x15e45b28574839b 0x2146de8e69039a 0x17c2e780231c92 0x3c409d8dc70802) (w 0x21621589c88047 0x7363a485bb0e2d 0x8e09d80230261 0x21209dc431039d)) (q (w 0x8c6df808b0782 0x1eda042c0f11b8e 0xa0c04285750af2 0x371c098805f0b9e) (w 0x2baa042cdbd01e2 0x1d720e7c2cf0596 0x1fec46643698c36 0x10401c875d0ce2))) (q (q (w 0xf0e3c3810d006e 0x307c0cf80531c21 0x173222fc32d1072 0x73c5378e57126e) (w 0x53405c47b78802 0x7c0cd821500fa 0x7f40e587b702ba 0x21fc21181f903f6)) (q (w 0x1ede25d81830802 0x14022814d1da9 0x1d741d487b7001a 0x12ec1e182a308be) (w 0x17542b9876110fe 0x214200811f0ba2 0x1cf401186cb0f0e 0x17c2118dc1079e)))))) (q (q (q (q (q (w 0x10343fe878c8f6f 0xb840ba875d0c36 0xacc0d78463193a 0xf042e285c30562) (w 0xb862b485850116 0xe943fd820b0ce1 0x82e3c385cf0baa 0x2dc15b80e700f9)) (q (w 0x23ec0d382cf016a 0x247417581670526 0x5a40be80130012 0xc543c684ed0082) (w 0x173c2e888cf061e 0x22c39e87870782 0xade2ea82a30e26 0x82c2e28acf0565))) (q (q (w 0xb8415182b70eba 0xf3c3db85850ad2 0x1b2c3898dc10f22 0x17c2e785d50846) (w 0x82e042802301e2 0x3c4365888d0e25 0x82e10583c10046 0xc044e8800f0ff1)) (q (w 0x15dc25d84eb0686 0x30a41a1834d00be 0x160c6e08787023e 0x28b215bc42300be) (w 0xa8c01b86710a0e 0xac41e186351506 0x692170c7870baa 0x171417042eb803e)))) (q (q (q (w 0x11941aa835f0eba 0x8c3658085023e 0x15dc25d85850e7a 0x21cc2ba8583061a) (w 0x17c10587871b82 0x27442368f0085c3 0x370439e80230d96 0xe3c17083010416)) (q (w 0x117c1e182a285c3 0x15dc25d811f0baa 0x214170875d00be 0x160c01186cb0e7a) (w 0x82e02f820b0aea 0x82c215811f15c5 0xd0e49886b285c3 0x16a21a6c42b0415))) (q (q (w 0x15e434c864b0792 0x17541e0857518b2 0x111c08f855b0b9e 0x1bfc04587330e56) (w 0x214105842b01e2 0x3c437f888d00be 0x47c527820b0856 0x135c18c43c38416)) (q (w 0xc64039840c8633 0x191c3068a69044e 0x5642f885e90c4a 0xbd411d82c50316) (w 0x362c619407385e2 0x47c07885cf0baa 0xd341e182e10416 0xd342e78c328633))))) (q (q (q (q (w 0x47c1e1820b0baa 0x135e5b8865c8793 0x1974508804715b9 0xa0c253810b074a) (w 0x3c4442849d0792 0xd341e1820b023e 0x34c2085c05f0632 0xa0c0458ca100e6)) (q (w 0x19146b2857e80e7 0xfa419d861d08f6 0x129c2d785ad06e6 0x156c2e785d51e9a) (w 0x1adc223811f00be 0x42c1a186c10d72 0x82c21580f10046 0x1b1c2dc86be8217))) (q (q (w 0xd360c583de8633 0xbc417a842f058a 0x1754698891d00e6 0xdce04582830b9e) (w 0x8ec0e1818b058d 0x247417881c385ea 0xdcc11dc08b1a62 0x17c2ad85cf0baa)) (q (w 0xa0c042829b023e 0x82c50d80f10912 0x1b74011810b0632 0x8ea1b9c5b90efa) (w 0xa6c08f85cf0baa 0x82c50d8283010a 0x8ee24480230632 0x1df436e80f10216)))) (q (q (q (w 0xf1c22a43c38b72 0x109c113847506ae 0x17f40ac83df0c1e 0xbd416182c50316) (w 0x30c698891d05e2 0x1df43a483730786 0x173c2ea85b90dba 0xa6c08f805f0ab6)) (q (w 0x82c50d8283010a 0x122401183190116 0x8ea0c5c0f10216 0x62c3b686d901e2) (w 0xd3417a423b8216 0x24741628073085e 0x8ec06f817b1a62 0x62c36c876d05c2))) (q (q (w 0x286c14183190116 0xa6c105810b0912 0x173c2ea8023010a 0x47c02f855b01e2) (w 0x15fc1f48cda8047 0x16b40c885f10c8e 0x17c2ad85cf0b5e 0x1ce08f85d505ea)) (q (w 0x12ec3c48bd31b85 0x216011818900be 0xbc416182c500e5 0x173c264811f0baa) (w 0x42e588818880e7 0x27620bdc05f0046 0x47c2ea82f10576 0x5ec44e810101be))))))) (q (q (q (q (q (q (w 0x1b3a039c0730846 0x1cc0aa81510c66 0x2c2c25d407381e2 0xa0c24483d117a6) (w 0x3c401181890b4a 0xf4455a418b80be 0xf44248817a8417 0x17c01181890b9e)) (q (w 0xc4c6ab423b8316 0x14bc1c288031d3e 0x6242918c7306fe 0xb8644e82b10046) (w 0x28ec5bb879f10c1 0x2ba417085cd01d6 0x12ec55b8569110a 0x23d402f80230312))) (q (q (w 0xc4e0c5811f0baa 0xd36574832f09c5 0xd34042c9790109 0x15cc2bc818b0b9e) (w 0xc4c011818900be 0x37c039823b0632 0x16e435040738316 0x22740e283138d52)) (q (w 0xd5e04d820a838b 0x6240e28bd30976 0x355a0e2c05f0046 0x7442e685b1129a) (w 0x17c2ea82a30372 0x1b7444e831305a2 0x39c05a41d18efa 0x3ad404a801f14aa)))) (q (q (q (w 0x10dc0ba87cf08a6 0x16142d681670846 0x227402f85cf0af2 0x173417084ba803f) (w 0x221400f805f0ae6 0x6bc02f80230312 0x74444e82d10566 0xc4c2dc818b023e)) (q (w 0x8ec03981c50632 0x39e3fd8944803f 0x2274168801f0561 0x7e11d80730626) (w 0x2bb44068ab108a5 0x47c2e785d5003e 0x17c0118189110a 0x1cc11d83130316))) (q (q (w 0x24740e1825e803f 0x30ca0e1c0811a02 0x107c21185cf0baa 0x70c22980950656) (w 0xa6c00f86d90eda 0x12240e28319113a 0x173c08f818b00e6 0x8c0c4823b0baa)) (q (w 0x15e404241c381e2 0x173c5168573174e 0x227402f80230312 0x10cc1ac8d62810b) (w 0x4b43248a0d074e 0x21401b80450cce 0x7f43b985d10562 0x7c0e18d5705ea))))) (q (q (q (q (w 0x71418c831305a2 0x175411d889d00e6 0xa8a042c18b023e 0x70c6ab8085129a) (w 0xc6400f86d90eda 0x175408f8073038a 0x269a00fca1b0476 0xcbc21080950b4a)) (q (w 0x2f4c25d83d10b9e 0x7c02f80230312 0x1f54222401f81e2 0x3a1415b8f1a80e7) (w 0x2f4c25d857502f6 0x17c011818907a2 0x291a00fc01f1b82 0x254448283291c2e))) (q (q (w 0x1e8c4e3839e810b 0x3c4117889c823f 0x5ee66c8df881e3 0x1ca20c5c3e70cf9) (w 0x33c20e1c67b051a 0x67c0bb41c58b22 0x2ec17141d196a6 0x1d4406687188477)) (q (w 0x33417142b78d76 0xb8e6f28ae285c3 0xc4e71689b51205 0x29821acc1b1177d) (w 0x20448e4373832a 0x46c07d8da286ff 0xf1e10888348787 0x1b2a1e4ca130e79)))) (q (q (q (w 0x3cfc37e43438686 0xfa67448cf087bf 0x1cdc39e864d0cf9 0x1b2c4808674884f) (w 0x1b2a217c6c50d66 0x31b476b44559d66 0xbd223acdbb10d6 0x11ee35b82df0686)) (q (w 0x5cc445819b1471 0x127651886808923 0x10423dc20908f5 0x27746614507893a) (w 0x19f2297c6bb0d7e 0x60c4794577886e 0x16a606e80f88aff 0x17c63b785b90efd))) (q (q (w 0xab60b682ad11b1 0x1d9c0978a910631 0x17f650d889d0236 0x8bc2448d4f1435) (w 0x227400f85fd1b82 0xcac795460f8062 0x1f3c47c461b80a6 0x122450d828302d2)) (q (w 0x7c2fe8dc1045e 0x183c1518031113a 0x286c6e086330baa 0x7c1178489043e) (w 0x3702307c89d0062 0x186c15186259a9e 0x286c11784890baa 0xc444e801f0bfa)))))) (q (q (q (q (q (w 0x186c5718d568c37 0x183e30784230bfa 0x7c11782ad0911 0x289a156c89d0062) (w 0x1774235461b828a 0x41467845dd88d2 0xe7c64989748c8b 0xb443ac46dd80aa)) (q (w 0x2194031845d029e 0x25c400a8b2f11e6 0x1d6602a86dd1122 0x354231898b11e5) (w 0x53a3acc0550eb2 0x324c59780631d1e 0x1d9e44888530c86 0x1cbc3bec42b0e79))) (q (q (w 0xe9425384230832 0x15447980170742 0x1d9c083811b01aa 0x1fd41d28ce2820f) (w 0x15408d81070716 0x5448b88f2820f 0x41c48a84198026 0x41e02a876701aa)) (q (w 0x190c00a89170eb1 0x1d6608380551122 0x66c03e8aab16bd 0xe94464821d02ba) (w 0x7e45ed8063029e 0x118c36e83a3002e 0x15406a80d1020e 0x1062083c7590236)))) (q (q (q (w 0x41c08a811701aa 0x87c510410780aa 0x3a24632873b054e 0x1cbc0d385190e2a) (w 0x4c04d81fb100e 0x41c398886506aa 0x15408b81150176 0x106602a8117002a)) (q (w 0x21c236ec53f1df1 0x14d439b4759843e 0x1ede00b88068ecf 0x1b123eac3730439) (w 0x1c423fec70d0116 0x384a445c6fd0b6e 0x234e0b2815f02c6 0x23d638a85b70e75))) (q (q (w 0x23de3b785bd0e41 0x197a47cc3a90e59 0x1408b4921808e 0xe42498c11b011a) (w 0xe463cc837105f2 0x1e66744813f1bb5 0x2924446865b0ff9 0x196e5248cc10812)) (q (w 0xea43ab89a30eb9 0x1dda3fec5d10aae 0x119249bc7290b7a 0x59c2c285710a2a) (w 0x8d24a6c52d099e 0x50c503497180a6 0x19d414686ca92eb 0x9c4436809d1317))))) (q (q (q (q (w 0xce4071486d84f2 0x108c215810a81c7 0x84c10a8bf68217 0x33c24d3cc470673) (w 0x308c72749c780be 0x5744d349c99b56 0x27660c181fa934f 0x143c45b8a750d89)) (q (w 0x1b1c25f85110d76 0x16144e48cf08a1f 0x5aa12bc40704ae 0x149c36282c7116e) (w 0x1abc25f850f190a 0x1b2c45186c70d82 0x12ec22f852e82d7 0xbbc0b589f7095e))) (q (q (w 0x95c13c828f0d66 0x101c15881a703d6 0x7f411b86b70536 0x5ae18c86bf1146) (w 0xc640b582291469 0x1dc06f840701a6 0x33c20b5c2c91146 0x1b2412bc05f0b16)) (q (w 0x228c365816b1312 0x5ae16486c3080e 0x308405780131965 0x5ac14d81df0fce) (w 0x1dc16486c3004a 0x2c42788330804b 0x2cbc3628d97015e 0x1dc365801b0892)))) (q (q (q (w 0x6c5a14025804a 0xce45fb816b808a 0x39d44d38da3004a 0x150c3af40258236) (w 0xb262998724858f 0xb7a198c4e70e71 0x944058440780f6 0x339434b4251816e)) (q (w 0x30e66c871d0186 0x253a273c82519e1 0x34842ec450f9436 0x1a74160872c8a23) (w 0x14be2578bd88a4f 0x1f9e275830f0f59 0x1032451cd730e0d 0x3a82228c7f708a2))) (q (q (w 0x2ae245bc30f1456 0xc5c26c494f875a 0x13661468698862f 0xb642038b470d2d) (w 0x12a40718cda880f 0xb0416c885905e2 0x269e0a0867081c7 0x7a26cc4d90ce5)) (q (w 0x14324e4c05f045a 0x14a21b7c36f06ea 0xcf42ac49dd867a 0x283604c887093c3) (w 0x28461e6843b0835 0x12e41918c5f13e9 0x19cc09c867c93eb 0x28d600b8f2a9463))))))))) (q (q (q (q (q (q (q (q (w 0x3b9a527c05503f6 0x3c8c1864a519e46 0x15744a04a5396aa 0x236c2d7854719e2) (w 0x10dc2538437020a 0x1bfc39e867d0a62 0x150c3da455d8b4a 0x29562ad892c8f6b)) (q (w 0x20ea530c119088e 0xa440a74a6d801e 0x1cd442682cf1612 0x24343e7414f8536) (w 0x53c50b484d9962 0x9dc13a8043125a 0x23bc089883b14da 0x6cc426414f813a))) (q (q (w 0x19f2426c7351612 0x2134148873d102a 0x198413a82770226 0x24b441d809d0086) (w 0x3c04e88ef1076 0x2b44ce48159076 0x30e40dc87cf1432 0x20540a78a610e62)) (q (w 0x20ec47781130e76 0x10ac204414f813a 0xe5a40ac73d0373 0x115c3304397982e) (w 0xdc716893e909b 0xa8c0078c150e6e 0x44021804f020a 0x9e44cb873c933b)))) (q (q (q (w 0x267437f83b5132f 0x3054006841f0846 0x1cba4cec00f0022 0x261c151899d109a) (w 0x1cdc082804f0086 0x21360078011182a 0x17ac30480010359 0x8e40c781bd0bd2)) (q (w 0x243c131826103ce 0x272c37f808b02da 0x156c01b8e890b7a 0x1b4c39981050a06) (w 0x1664398884d0d6e 0x305439b85430e5e 0x150c678800f0022 0x1cbc2cc81050546))) (q (q (w 0x3c0088c150e6e 0x1cb479386608003 0x1cbc000804500a6 0x3c0088c150e6e) (w 0xa8a000c84d0d6e 0x4142a1854100a6 0x1924396418f8e6e 0x1adc02280530cc2)) (q (w 0x3420f8423109a 0x129a0dec0110002 0x107c211823991f2 0x15060088001001a) (w 0x287c72a81fd1769 0xb4429585cd0ad2 0x39d43eb802f020a 0x1bfc0b685411b46))))) (q (q (q (q (w 0x1439a80371396 0x3420f86b70e6e 0x3c0088c1515c2 0x213402b81050546) (w 0x15e00080eb037a 0x3a240828f0b19e1 0x4460a818f00ae 0x29e432c4057801e)) (q (w 0x108c02b80470cc2 0x21340068001083e 0x3c944e240018022 0x6f63be84a680af) (w 0x15c3ca85418e5e 0x400889c5074a 0x108c3ca872e80af 0xdc47c84a70936))) (q (q (w 0x3054000872d0e6e 0x15e02b800f0022 0xf042328355072d 0x1cbc2cc842318fe) (w 0x25e21cbc72d0e6e 0x3b44a685cd0af2 0xf0437f8467166e 0x10ac2058c7f0116)) (q (w 0x166639e811b0b32 0x1bfc2f5c3c11e9d 0x1cdc2cc872e8c13 0x2c4750872d1b46) (w 0x11c1cb80b704f2 0x39d408d86b714f2 0x30540c780011c52 0x3400780050022)))) (q (q (q (w 0xe5e02b884d006e 0xe5a2ccc28f15e9 0x402b8da3090a 0x233c37f4057909a) (w 0x213676c8736872f 0x1cf408288370e61 0x22a411d8788906f 0x26ac40481190ee2)) (q (w 0x17540bf804f0ca2 0x1bd473087650dc6 0xb7c16c87230dae 0x31dc398423b9776) (w 0x11449289bc8f13 0x243e21b84a69153 0x1cba492ce9b19e1 0x163c39e494d92aa))) (q (q (w 0x10b43f1499d8e5e 0x404049867d1cea 0xf9e29883e6943f 0x143426d854f1931) (w 0x1cdc00c84b102d2 0xf9c33e8c110036 0x11c50f83550b66 0x1ce41b285d88a63)) (q (w 0x1cec1c786e30a62 0x6146598b288a63 0x14cc3b382a30e72 0xe9450f85310a72) (w 0xe3c37183a30742 0xe2c2ec4531808e 0x153e023838f0dc6 0x14b405a86110b31)))))) (q (q (q (q (q (w 0x294c49d851b07e6 0x12522ccc735061a 0x19f42cc87310efa 0x1ef42a7839913ca) (w 0x1d9c25e873b0e5e 0xc840058015008e 0x1d9c4e3830f065a 0xe3c3718531065a)) (q (w 0x23f21ccc72f133a 0xe940d5880306aa 0x1c546fb84a70e72 0x1b8c08380d50546) (w 0x12f463d873b071e 0x1cec187832d0e6e 0x1cbc5e1867d085a 0x46c33e842d1216))) (q (q (w 0x2645498bc316e6 0x1cbc02383990d6e 0x46c5498e74820f 0x1ce409886dc8733) (w 0x23cc36e82a2892b 0x2f0c08d818a8a63 0x1df44cb418b9526 0x24c00d8079015e)) (q (w 0x46c73a8da31822 0x62e3be818b094e 0x1fea2a7c47f0fe9 0x62e39a83a50316) (w 0x1d9c0938b6d07d1 0x62c1c786e3119a 0x41c023872f133a 0x1ce409885308b33)))) (q (q (q (w 0x49c38a86e30b32 0x62c1d08017071e 0x11c397899d020e 0x62e24a8714820f) (w 0x31dc1e7854f01ad 0x3ac415144958606 0x62e1c786e30316 0x2ec0668a010d6d)) (q (w 0x69c74187148a63 0x1d9a2a7c17f197a 0x153c10e819b17e2 0x7e41c786e319e2) (w 0x5fc65e81b100a6 0x14c43c4454f8316 0x1f52298c7350176 0x153c7448917002a))) (q (q (w 0x32f40fc81b10a62 0x62c38a805302fe 0x13bc5c98c988a63 0xe9471685391896) (w 0x1b8c15183651006 0x1b8c70f454f871e 0x1b8c1518e89071e 0x62c298854f071e)) (q (w 0x1b8c0c78cf08317 0x12bc5c3418f871e 0x3c0c7890504ee 0x49c39d83c5001a) (w 0x1dd20c7c38f0316 0x2e4c46684ef074a 0x49c018818f109a 0x62c1c786e30546))))) (q (q (q (q (w 0x1cc4397899d020e 0x14c60298808831f 0x150c29081a70931 0x1dd224cc737097a) (w 0xe424c8b9309de 0x17741d280d50d6e 0x63c1b281271006 0xe3c37185310546)) (q (w 0x2674083818b0cc2 0x17c5c889248073 0x62c01c8127097e 0xe3c371899d020e) (w 0x17c371805c820f 0x49c29884bf1722 0x2e44505418b871e 0xa8c09384bf00be))) (q (q (w 0x63e1c786e30316 0x12f428d852312d9 0x245c5528a188933 0x6141968b93139e) (w 0x12622a7c3651006 0x1ec41b28803074a 0x49c0c5818f0a9e 0x21a4290418b871e)) (q (w 0x177425e8017002a 0x49c1b2854f122e 0x63c24cc047071e 0x16661f680b0831f) (w 0x62a308cd890c4d 0x12fc5c888c1031e 0x63e1c781270932 0x49c0c7862d0315)))) (q (q (q (w 0x49c316418b871e 0x3cc51f418f871e 0xc0c65282b503ba 0x6845848501039e) (w 0x3450c851904ee 0x614466881d1006 0x2e4425f8b93099a 0xdea079c38f024e)) (q (w 0x21741df81a11432 0x2e4c1968185139e 0x200c28a80f283bb 0x12fc298821903ba) (w 0x62c1c781271722 0xc041a5839c81e7 0xe762158a4883bb 0x63c01886e30b69))) (q (q (w 0x14c424cc38f024e 0xe8c0c5837b06d6 0x14560798a19149a 0x3ad4795822914cd) (w 0x14c6029817f0a62 0xe3c37181df0b69 0x6bc0af821c8b6b 0x5fc65e853103f2)) (q (w 0x16d4151453180a6 0xc437185150a62 0x63c0c5838f024e 0x25543c640f381e6) (w 0x3c4018418f8eca 0x9dc0d08b0881e3 0x1d7a28ac4cd04ea 0x62c24c45318f62))))))) (q (q (q (q (q (q (w 0x58c18480348933 0x8245be8e908b6b 0x14e42ec46279426 0x2174757862d0ecb) (w 0xe3c37182a30316 0x233424c832d1726 0x126607980470932 0x1720eec1dd0a01)) (q (w 0x3c40ee8b93103e 0x12640bf8cb31a8a 0x11c0c5838f0dc6 0x121c62540f381e6) (w 0x62e1048b9309de 0x2dd20eec00d11e1 0x2c3449744999556 0x11c19589bd0ff6))) (q (q (w 0x46c5138ea90036 0x35d23bac09312ca 0xfd4030477d851e 0x19c3fd80790162) (w 0xfd65a1802d03a6 0x6403c8321087d 0x59c0bc8857166e 0x368c754877d07ea)) (q (w 0x11c00d87751526 0xfd6049811b0f4e 0x16623bac29f105d 0x76c2e6459987e6) (w 0x1ca20edc2d501fe 0x3d343bac6710eea 0xd7c07847899ea2 0x58c6d7436186c2)))) (q (q (q (w 0x118c51247a782be 0x36ba404c7bb061a 0x7c115822f12ae 0x2dd4734484d80be) (w 0x33e472448578846 0x6841da8dbf109a 0x36bc0bc8dbd0262 0x17c00f822b045e)) (q (w 0x7c1178856909b 0xa342d7885780be 0x13c409885cf1c92 0x17c00f822f1b7a) (w 0x21a414882ea90d3 0xa8c4268b931bfa 0x5e41c786e30af6 0x7c115822f1b5e))) (q (q (w 0x255c43442eb80be 0xbac0cf8b931bfa 0x7c117822b1b5e 0x258c5c942eb80be) (w 0x215c14688691bfa 0x36f409885cf1c92 0x213602f801f045e 0x36fc0958acd1679)) (q (w 0x304442e8ec30d16 0xbac0ad8b931722 0x1b8c75882a30412 0x7c1178131071e) (w 0xd4a42bc84d00be 0x32ba010c3210042 0x20221a9c1310412 0xd4c010880306c2))))) (q (q (q (q (w 0x1b8c75882a301e2 0x56c27f84bb071e 0x36f442b8dfd09e2 0x8bc1758163109a) (w 0x1fe2010c05f003e 0xc8432c868b008e 0xfd44018361061a 0x8bc1758163109a)) (q (w 0x845cd8423003e 0x32bc42b84bb00be 0x82442b8dfd09e2 0x4c46de8eb10546) (w 0x1b8c02f801f045e 0x27c4c94021871e 0x1f2422083ed05d7 0x13c45c9860686a7))) (q (q (w 0xfd4253436189de 0xd4e1d2842306a6 0xe621b0c361126d 0x255449b439987ea) (w 0x6da1fac3990312 0x14ac2b7851f0f56 0x24ec1e7830d13e2 0x1e5c3ba89468883)) (q (w 0x25c41db80370546 0x11041c786e3046a 0x41c43f810b0e36 0x2dd41fa83650732) (w 0x129c01083a506a6 0x1732220c399074a 0x1e5c3c444ff9026 0x21cc11a83b7006e)))) (q (q (q (w 0x15ec15184ff08da 0x11042ff81d90a5a 0x1b8c1cc83f506ca 0x41c1d28021071e) (w 0x7661a98b750312 0x35a1a9c3991405 0x2e3441f8eab00a2 0xcc1a9809f0656)) (q (w 0x841d281d90062 0xe6424c83f483b3 0xd4e01081d916da 0xe3c3718e7f0545) (w 0x1eac1158da887eb 0xfd46518cbd1a8a 0x27b46ed43f5808e 0x62400b842b07ea))) (q (q (w 0x392c02389450742 0x7741a983990766 0x3a2449b80310b9e 0x840ec8b6d06c2) (w 0x153c25e8a5083b3 0x264c4b2812707ae 0x7640798b75013e 0x23da0ecc021071e)) (q (w 0xd941a9c03113fe 0x76426584d11da6 0x5a441e40218042 0xd8604b87ec83b3) (w 0x28c21fac3a10d39 0x368c09f8ea71786 0x126649586a88883 0xea471089450d39)))))) (q (q (q (q (q (w 0x6d469d44ff874a 0x38845b8869c8a9f 0x3c0a345c3a50752 0x5744c747758a6a) (w 0x82436b84aa8f13 0x202618788ce8f2f 0x2602426c4071881 0x194447648578026)) (q (w 0x310420386970d26 0x101e16c86d705be 0x255c26c864d0ce5 0x1a940fc81fb1b52) (w 0x195a328c17f0d5a 0x11413c87c18f82 0x2c0422086511432 0x19462038d370d4e))) (q (q (w 0x21a622080450f81 0x233e2208d1f05e9 0x233c188816912a5 0x1a54356853509e2) (w 0x101c3288d1f10d2 0x12d60c184b491e3 0x101c43488f10d4e 0x12d2328c6511a3e)) (q (w 0x13fc6c744b5920a 0x1a8c2208797127a 0x14e42ad86ad0d36 0x13fe20386510546) (w 0x321234dc1851631 0xa4a351c4e50342 0x1a8c0be8c0915fa 0x22e412a857290d3)))) (q (q (q (w 0x232c33980b500fa 0x138c1818ac90d3e 0x5a400480170f96 0x1a5420386ad0d4a) (w 0x1a9c42b869b10d2 0x3b1405b40b589fe 0x16bc21184310ce6 0x2c19784ef0d3e)) (q (w 0x21a405a84ed09ca 0x215c34d8d6d1a3e 0x194415184ff0d4e 0xfd205ac6ad080e) (w 0x1a6212ac3a50752 0x68c28040b5816a 0x35ac46741a386a2 0x1c220831105ea))) (q (q (w 0x2434c884d000a 0x9d468f869886a3 0x1a9c27885af04f2 0x2c6f981a309d6) (w 0x1a7c21580070012 0x9d468f400b8d5a 0x2c7c35343f584f2 0x2e1a8800a880f)) (q (w 0x1eca1a8c4f11b0d 0x10ac42144ff89e2 0x136459e8d1e8ca3 0x622339c6ad04f2) (w 0x1ab4211842b0f9e 0x1a6e35684f10b5e 0x34c434880430f81 0x2b8434a84410d3e))))) (q (q (q (q (w 0x1b3410f856f045e 0x1a6c35384b9003e 0x1262348c699016a 0x126634880b50972) (w 0x126624c869b0d4d 0x25417a8125083d 0x10ac50e81890882 0x16bc34c86ad0846)) (q (w 0x49624c86ad09e2 0x129a24cc4410d31 0x622345c4990d16 0x108c2158a1d0f4a) (w 0x1a9a345c6ad0d16 0x2df2092c68b024a 0x5fc349868b8412 0x1a9c50c825507ea))) (q (q (w 0x347c3398a4d0126 0x1a64092827909b2 0x1f1c17241258d5a 0x310436b82df0d26) (w 0x2e00582d90d2e 0x2cc41978e6f04e9 0x1a9c04f84b91b0a 0x4942c68d6d1be6)) (q (w 0x2e05a86ad0016 0xbd46208e6105bd 0x31ac34981f903fa 0x5c04a869907ea) (w 0x62404a841f0f9e 0x108c356842b143a 0x46205ac6990882 0x496027817f1112)))) (q (q (q (w 0xb7c34982558132 0xb6434b8c410dae 0x1a7408d8bae85cb 0x26405a8b73151e) (w 0x81c1728b488ce7 0x101a348c2790cae 0x3c34e869f14b2 0x45c5498011125a)) (q (w 0x1aac2c582790d22 0x35435080b50d5a 0x2645e186570ce6 0x101e00582550d26) (w 0x3cc3538a590d39 0x101c6f58e230d3e 0x195c33980d50d42 0x2d400586ab1786))) (q (q (w 0x11062208c6a880f 0x1a6420384d90d32 0x49434944078d5a 0x123a203c099080e) (w 0x195e00584070132 0x2862339c2e50c81 0x44c08d867304f2 0x129a348c0990232)) (q (w 0x245c753869b98f2 0x2f0c0078a4d0d52 0x13641fa80db0dba 0x2d4356858b04f2) (w 0x1aac34b85b70132 0x195c34986910016 0x1a721fac699080e 0x162c753804b1dc6)))))))) (q (q (q (q (q (q (w 0x1a5c2db82e50d5a 0x46c08b800b0d56 0x195c34983f50ce6 0x12e04c8699080e) (w 0x1a640258d1f0881 0x12402a869a87eb 0xa5c08c4407816a 0x17c2db869701aa)) (q (w 0x152c00586ab0062 0x1aac2c58499080e 0xb9405a86ad0016 0x1a4c34c804b1a3e) (w 0x16dc2a5404b87ea 0x2c355858b0d2e 0xa5e17280b50d5a 0x2c355858b0a95))) (q (q (w 0x2d617280b50d5a 0xa5c05a8a3700bd 0x2d634c82e50016 0x347a14bc093091d) (w 0x2d413c84d90fe6 0x1a9a05ac6990d5a 0x1a5c2db8b3d058e 0x1a4c00586ab0b16)) (q (w 0x347c35684d904f2 0x162c3af42c78d32 0x1a9c2a1800b0d56 0x2d426c8693167a) (w 0x1a643568d1f04f2 0x2c603805e85cb 0x24c68184bd05ca 0x136468f82c7167a)))) (q (q (q (w 0x1ab400586a504f2 0x1a4c33980b50d32 0x12c6d18699016a 0xd3c1ab88268017) (w 0x9642ce81890b2e 0x62425c834c8097 0x209c2cb834f0b3a 0x116c21040b584b2)) (q (w 0x16740c485cf065e 0x9640258dbb104e 0x1d741ad81190176 0x209c2ce8189108e) (w 0x164405a87910f0e 0x26c12c804b1b76 0x19c2163c59d0312 0x10c16342e59e62))) (q (q (w 0xdc028875d05ca 0x36ec05a8791058e 0x16442eb86cb0096 0x4c5c6404b84b2) (w 0xb1e12c8826816b 0xb9626580511c2d 0xd361188b851d29 0x9dc1b982471b51)) (q (w 0x3be21abc1eb1922 0xb4465a43f58a66 0x1106179873a880f 0x1c4222dc47318a1) (w 0x1b5c16d86f904aa 0xb64393873b05be 0xc224cce2705b7 0x1e3a26cc05f12c2))))) (q (q (q (q (w 0xb6c1a7805f1c6e 0x19ce04a8e0c8caf 0x1a46211842b0ed2 0x1be2349cb6d0eb5) (w 0x31ac37c469b8cae 0x1e4a34ec73b1702 0x1cec346869d051a 0x1cec1048f588d3b)) (q (w 0x2e046da469f8df2 0x9e46b846a188da 0x1a843fa83f316be 0x245c1cf8a53061a) (w 0x1a743c182350f7a 0xd9437c873b0412 0x1a7c3ad805f0062 0x33c434f875b008e))) (q (q (w 0x1be416d834f0a72 0x11ae5f7846a8d3f 0xe4c1aa8ce308c9 0x1d2c23b895c8d43) (w 0x111c02f85030f02 0x19cc59946dd8062 0x1964628842308da 0x14e41b28f5b097a)) (q (w 0x2e041d283bb1192 0x19bc39d82070d3a 0xeee34d86f90d3e 0xf8c29481c110bd) (w 0x19646288f5d13c2 0x1a6c28182070766 0x1cec5c0869f0cde 0x1a4a339c74b0df2)))) (q (q (q (w 0x1be41dd86730a8a 0xb6c1a787650d36 0x2f0c34e43bb8df2 0x2dca1ddc3bb0d92) (w 0x20bc3374673811a 0x2e0437c82db0776 0x7244ee46938e76 0x19647ae8c4b07c6)) (q (w 0xecc29c820718a2 0x1a6e01988ac840f 0x2e043a58503040d 0x1cec1dd866f0d26) (w 0x81e37c86570df2 0x129a1ddc2db0899 0x2e04487868d0d22 0x1e2c3c985370eb6))) (q (q (w 0x10ac121444d8a6a 0xca4186876907b6 0x1343df83a1063e 0xec41d785470cde) (w 0x1d2c22683a50766 0x14dc3ad834f0f06 0x81c29a878b0f26 0x11365c08f5e8487)) (q (w 0x1e4c226845f0eb5 0xcbc4de444d840e 0x1e0c018869b192a 0x1da467882070e76) (w 0x90c16d834f089a 0xa3451b869a889b 0x113434684990e76 0x2e0410382db0f26)))))) (w 0x44d8486 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094503916698198080),(1,1787965338231652362),(5,1277980),(15,15704932475),(16,13893034107),(17,128654806835287),(18,6899870500373311791134),(19,6044430440735662447284741625708582),(24,16242131067),(25,133053390495867),(28,1058463574069272640),(37,7986405406),(43,133606434529344),(44,12416393279),(46,1053968764830138430),(47,16242262139),(48,66498631664601462463430801),(53,62870636585529175610343564),(57,8006855318472157102278),(61,118209916428351),(66,8523422707028097401039),(89,65288783368158364753363089),(90,1026938926433362062),(97,8043618172539943247899),(113,2028468761282069918467342052073498),(114,119309226336310),(115,1026938926769234065),(116,554002133096603665),(117,1094496220117393614),(119,121508115734677),(120,128657491681403),(121,117661637238967),(122,86871888756769),(126,927843783725760544),(130,524351),(131,117661637206080),(132,14563270688),(133,133605360607321),(134,56523849661852645966741518),(135,720663361889706129),(143,8744783628215493673102),(146,842273747377578134),(147,133603213631566),(150,50582836731921),(152,128655343706176),(153,86871888822305),(154,4464607518426269147183),(157,4538444025521720516633),(158,10201727009),(167,7932942225441410990144),(171,194621209395299),(172,14905419600110310195234),(181,53199193202680189032800401),(183,1324114368627277863),(184,252569993152190513141984321570),(187,1040428282691272873),(189,8043618171432042995739),(196,1753174),(197,8523328107791522471983),(199,1035945568885145632),(209,1908873),(214,10994736881380184383498),(220,545000431937011734),(222,47834125041696),(225,837753097937174585),(226,549505682375163959),(227,2454434036463710244688289382072386),(230,128655343706179),(231,124807254859944),(232,1040455770481967273),(234,62871669612204502599975048),(236,91813583380522),(237,9003001995006777204884),(238,13960339607),(251,1058448728514699406),(255,117269494144196338226946082),(257,8671010157771131052174),(259,16241770610),(261,1094501717742641302),(267,12148154542),(268,11879694480),(269,87421241901089),(275,11289920815357093109778),(282,1058466322848489614),(284,113255603765280),(285,126453904359487),(288,302090618255765989608212660238),(289,133056678477935),(290,8671010159970154307726),(292,102816485294234),(294,8966135553749580988598),(296,7969808679346279465096),(298,102816619552927),(299,8929278040516399579198),(306,517974436394754110),(307,95662746484766),(308,1094473677444317352),(309,6899906540717217112215),(310,1338194453102704315403547246347234642418270242),(313,73148609309874236937257110),(318,123617129618052973334986786),(322,15503999159),(330,12416630936),(331,1089973376687399065),(337,11677450286),(338,264949999373044715355489165326),(339,549471593488007194),(342,8634112174265387573287),(347,8043708259925788049435),(355,15436013623),(356,128655343607866),(361,48383813754905),(364,516155),(365,16241279039),(367,1294399),(368,36876185511350615042121759),(369,837753098876698656),(370,69823841881953629843873951),(373,118211594543287),(383,14794739153262386675778),(392,747675607831658545),(393,62265509529859517351018527),(395,160631556181250642002593194041945920995400),(396,1053962170176331806),(397,8670956117324985655441),(403,534846318737317434148089176200),(408,8633895939906529001504),(412,6641625099887354978334),(416,1094495120404390089),(417,100066161795102),(418,1094502817254269129),(419,8634004070282144972832),(422,66497783087353573571510412),(423,16241320050),(424,545000433010794552),(425,9003042556544374202491),(427,68915524023598193443070102),(428,129204428857517),(430,12175328519691929477130),(432,968375087236767897),(436,62264107392649688668102687),(438,1089990971021205705),(439,4501501008774590767181),(441,100617193595030),(443,12215115830),(445,113813212414094),(446,121510666289355),(447,4353683833213707083801),(448,111611974221965),(452,1058467422225785007),(453,1058466322915647630),(454,549504033107746863),(456,18279035125076699032666660217813532742),(457,495439944778072078),(458,495439944778039310),(459,6715006701082532904991),(460,13893034017),(462,545000431937011782),(467,66525755678752),(474,101167352037535),(477,73144218439773814685827104),(478,1053944579802652841),(481,8117414156033902870561),(483,299614738250982197656671223825),(484,10604183585),(495,102266795671609),(496,1360508812254935739502189928356846109486022690),(499,47834124771353),(500,8043618150546623955006),(503,16241836151),(504,37178527655730861717446670),(506,67078129016891),(507,37178527646717615081259022),(508,128656685858927),(509,986375740105891990),(510,4538308913684407386126),(513,50033148035101),(515,1094477526070542493),(516,531473140380483606),(517,531473140380385302),(518,531472590289027094),(524,8670902055984361103424),(531,126454038265912),(535,1035927980457787422),(540,2434136767347830231678982132613144),(544,8928737576121830604832),(545,819754099772031030),(548,127005405601937),(550,1090000317943005245),(552,2495028562604699297414883911655446),(553,1053962169773678616),(554,5829855710172860907550),(555,463918595676954641),(556,549489187284557850),(557,50029926785041),(559,15503843503),(560,128657693171867),(565,66196436950026726450782222),(570,70730204155713530868023338),(573,6715326447308683608094),(575,1026942225773822109),(579,127007485706321),(580,1053962171786944566),(582,4243233078744013488178),(583,1089973376687399062),(584,8966176068551893704873),(585,549504033107746847),(586,4929207434422672393067064959680654),(587,819738700904136727),(588,133049095176302),(589,463918595744325646),(590,7600743148397011525664),(591,549504031027347487),(592,15369732284),(593,13623746574),(594,1031437572553752638),(595,5906235424),(596,6174670880),(597,36574064687362457114902560),(598,430850286021438318554980401178),(601,11053922031468704976763639736124109587891098009634),(602,15503999151),(603,35738154688529),(605,15705358563),(606,16242229475),(607,16242262243),(609,128658297176175),(612,66528373153880),(619,8523332624587973640208),(620,1089986572437373051),(622,9003074078441150505131),(623,8412710711340798935190),(625,127008761389254),(627,963870384003596350),(634,114363102445713),(636,13282196222757367775272),(638,986406529787338927),(639,544992185599664183),(640,15638003880),(642,788217906391629969),(643,510086308140224849058749218831),(647,1053962171786838080),(648,1089990963973775422),(650,8597025012095827361942),(651,8043613682685285965914),(659,927827290380279867),(660,32947139713123221101887532),(663,8375339773454902059063),(664,1035923579995078703),(670,481935193277063182),(672,117653113405472),(677,36876591326200090780434464),(678,1053956124741853350),(679,1058472919918141615),(686,6715299454852541186079),(689,127005875183673),(699,83571004612672),(701,113811735838895),(702,517963990832963606),(703,1053969318881386638),(704,10884029392041627942946),(707,463043376429959936050941132831),(708,134706416484532),(716,7859263322892843270280),(719,123314861355260900778098742),(720,4464648038178196160544),(722,12215058489),(724,544759510679549847462653173908),(728,134706483552362),(730,15369207949),(735,14352120894779474788410),(736,8929264583050610270409),(745,66194370752548790237134870),(748,1089990964510834750),(750,1089991520709853338),(752,127558852731046),(753,8634058077193454338110),(754,1751936541212688394),(755,6604465837232600956950),(756,14315123789751604543522),(757,7785057471694914379807),(758,1823994135250616330),(759,1012668200547315341821214998546),(760,128658230165627),(763,3318037),(764,14499591230488700059682),(765,14647165183078376472610),(766,128657491189793),(767,129206173704365),(768,14610375311811408511034),(769,1022375945392742442),(770,517946946456313882),(771,1035947773545898086),(772,63777552130987108726210591),(774,3186995),(775,128657491943547),(776,70729835076710823032373384),(777,16443400371),(778,14315123807345938333762),(779,9039999101135031689382),(780,1058448728514207819),(781,100615985537169),(782,14942313105852063088706),(783,15052993570294320398402),(784,3252579),(785,292764215503224857),(786,70730203781850436070662176),(787,8486213886632345853985),(789,113811266068649),(790,16242098295),(791,86864707313694),(792,130307833077937),(793,544971292731129894),(794,5302206478),(795,5313157732623037497358),(796,963870386419859479),(799,297137347494716231541116469282),(800,292768064398024736),(801,96217939001497),(802,67078129041472),(804,48383813476369),(805,396364600662482975),(806,66527366152217),(807,47833453879321),(808,66527366406200),(809,3948067152569081397327),(810,83572547919905),(812,5905842193),(813,569514684466311556304588169298),(818,117657408823312),(825,113810125045913),(837,544992185129902127),(840,73148535414776362508894297),(845,8929061868833729945661),(848,66196436751851850104569870),(849,127008761127078),(856,963872585039945786),(870,1053944577856069660),(875,516143),(878,599200157689353728255695732765),(881,639039),(882,67078129041486),(885,936862535235526801),(888,8523328085247909953567),(898,126458199982199),(909,117660227149882),(940,1040432130981806131),(943,67078129041455),(944,120409074057373),(947,15435948096),(954,67077122015287),(958,55315034689386229911437448),(964,12148154512),(970,1094495120471548102),(971,4464607505781549817888),(972,981886983549706273),(973,5302206534),(974,15436726383),(975,125359158403281),(976,126453501706321),(977,113813011112078),(978,127008090284185),(979,1053968219369799803),(980,118761685925959),(981,100617260753049),(982,360331405596942367),(983,6174662688),(984,15436464239),(985,544992735355478071),(986,4353895526037841174575),(987,1058455326389821582),(988,126454038577241),(989,8966144560948097646746),(991,1058459725644292241),(993,531485235276660795),(994,86871082934302),(995,133604018970807),(996,119311240405144),(998,1094503917638443206),(999,14497276047),(1000,118761685909711),(1001,463901001410535466),(1002,824256050131812496),(1003,1026940026482163865),(1004,66528238952536),(1005,8966104026902922125513),(1006,12215238702),(1007,8486213898727913283599),(1008,120410953392282),(1009,48383880593439),(1010,48383880863775),(1011,70126220681052069856403487),(1012,6161744005855139651682),(1013,128107132076235),(1014,101167352111254),(1015,1026940026280878283),(1016,534855082600846817327569305679),(1018,1058466873409683663),(1019,355825057190502431),(1020,8412692695292820635790),(1021,1026937277300465809),(1022,1035941172248150064),(1023,549499633517707319),(1024,269902968788123804504984715298),(1025,13960339658),(1026,109412145684622),(1027,1058448728514674830),(1028,896264160105914399),(1029,43435407056910),(1030,14430052505),(1031,134698295418968),(1032,1040450275608510671),(1033,74055672631994579234283722),(1034,531472590288977942),(1035,119859250684011),(1036,1062978719843836079),(1037,126458199482487),(1038,127007553347743),(1039,15436791927),(1040,36876296263881447094837295),(1041,12214788183),(1042,14362787959),(1043,15436529783),(1044,351316508217262118),(1045,113813011087535),(1046,481917598943272974),(1048,102266258858047),(1049,8043744274978979127376),(1050,299614738250982197656671354912),(1051,119854485848128),(1052,127558852591791),(1053,968374535870169230),(1054,35737282363430),(1055,118211527385238),(1056,545000433010802744),(1057,66527366414392),(1058,35738154819616),(1059,8523422700980246069390),(1060,1044962122311065775),(1061,292766964349403167),(1063,968361891486441614),(1064,8929278094399113904282),(1065,932341340871843994),(1066,6715132791975823499290),(1067,15503999127),(1068,292766965087731744),(1069,50582903848991),(1070,15638077608),(1072,1040449725382910154),(1073,120410416455834),(1074,932356186829086879),(1075,120410080534685),(1077,113261912449102),(1078,7932924208287813410846),(1079,292766415130460189),(1080,1040432131183337622),(1081,125359158419656),(1082,117659958714422),(1083,932341891634380959),(1084,963869287847886934),(1085,117660227395642),(1086,117658348347422),(1087,14362542169),(1088,113260301770782),(1089,409872651033993247),(1090,16309330098),(1091,986391133402873998),(1093,1089973376619864118),(1094,396364601467789343),(1095,1062978718233223343),(1096,932341340804694166),(1097,16241320000),(1098,12214788160),(1099,133055269232704),(1100,1094504467595583658),(1101,968388282987126926),(1102,128657491705979),(1103,50033282474013),(1104,64878568890427),(1105,8043618185727237677083),(1106,1044962120432017583),(1107,1040432130981970062),(1108,68916704736816650817577105),(1109,8486340029205837258813),(1111,113261375512640),(1112,47834057670681),(1113,292764765326147615),(1114,126456320352314),(1115,601709891897276354259921199168),(1117,1026938926433427615),(1118,569514684466311551904930717738),(1119,4058499894839288782862),(1120,133056343752823),(1121,8486340030308973068315),(1122,15704899695),(1123,824246703410585742),(1124,14295900304),(1125,4464503913093844484121),(1126,127007553347726),(1128,1058460275534569670),(1129,133056276414587),(1130,968376734893449369),(1131,463919145969770518),(1132,8486484158686758821927),(1133,66528238559257),(1134,103366643761203),(1135,118211393175694),(1136,65289669010057027776749704),(1137,113812742193233),(1138,102816753819802),(1139,1226677109833341273835234809431831535356755986),(1140,19940651269256018859975326234243858466),(1141,128649974456375),(1142,8966135553199758074039),(1143,1094477526070411414),(1145,1053944579131490446),(1146,133053390217280),(1147,125908712636539),(1148,13825089600),(1149,83567246254135),(1150,517972787932512298),(1151,1053944579064004651),(1152,66527366144025),(1153,4058499894839557218318),(1154,15503999119),(1155,1040450275608436886),(1156,990912328639144095),(1158,977382834770772112),(1160,8412701699742960402574),(1161,1062978719844098255),(1162,113810192195734),(1163,1058466322848465038),(1164,128098406768657),(1165,1058470171944542378),(1166,4353683833213707083798),(1167,549504033107664927),(1168,932347387044118544),(1169,7600896314770109022266),(1171,516151),(1172,1058448728581857422),(1173,67078129016894),(1175,968388282987135121),(1176,87421443186721),(1177,3947959048583220944910),(1178,36876591447815424003498039),(1179,119859250684024),(1180,1040455771153162409),(1181,1026941125658230984),(1182,36574212364917081419300896),(1183,463901001410535438),(1184,4353683833214512390169),(1185,4464643520833666670617),(1186,118211460325521),(1188,103915594293390),(1189,96218677321870),(1190,963836846080000032),(1191,495455337940787217),(1192,1040455773166624934),(1194,66526292607008),(1195,12282306713),(1196,35738087563281),(1197,12483674158),(1199,1103448437078818872),(1200,1058466323049865370),(1203,4464643547774184783897),(1204,1103448437078949944),(1205,113813011087519),(1207,10201014327),(1209,972895730905194646),(1210,986375740105891982),(1211,1040449725315760270),(1212,545000433883340856),(1213,968389380955103382),(1214,14430126247),(1215,128098406629393),(1217,936862535503962271),(1218,114363102478503),(1219,87420771614784),(1220,73450656103665879947215002),(1221,711652308370792478),(1222,118211594494102),(1224,747680009636225049),(1225,118211594543254),(1226,8966144560948835467414),(1228,117655864999968),(1229,569489294552019764384471973930),(1231,8412710711890890293448),(1232,1053968764360220736),(1233,66527702081584),(1234,97314161885264),(1235,79172890796065),(1236,7895891075568073588758),(1237,1094477526070509718),(1238,1040455772025438313),(1239,1094477526070542490),(1240,292764215570325529),(1241,64878568759355),(1242,927828394320977935),(1243,64878367170607),(1244,1094495120471548054),(1245,129207314784410),(1246,1026938926232289433),(1247,8929264587446643253417),(1248,62266542601553249636319264),(1249,553978492321464352),(1250,1058466322915647686),(1252,128655411290235),(1253,133603213631631),(1254,549504032906534974),(1255,127007620407462),(1256,8634067138824709456076),(1257,8375353294700285845542),(1258,986391685037965471),(1259,15638143153),(1260,127005338452110),(1261,1053945129088696474),(1263,100066296062006),(1265,990912328102273183),(1266,531472589483401241),(1267,68916704768358342830153928),(1268,1040449725517127830),(1269,549504031027224607),(1271,4464503914743112024095),(1272,129207784661197),(1273,129207784562893),(1274,1094503917571203273),(1275,133605830910133),(1276,788217356233130129),(1277,111611974123661),(1278,4501415426636164587551),(1279,1099011914909311159),(1282,932347937874485393),(1283,986376289995956366),(1284,7248609359),(1286,1040432131183337631),(1287,102815746965565),(1288,1094492921246458006),(1290,599233709292125307270466224332),(1291,986391685037899935),(1292,12349530255),(1293,128657491189824),(1296,1094498968896454834),(1297,15571149026),(1299,100616052662417),(1300,66527366496326),(1301,8966176092744169619654),(1302,8375664079363223412878),(1303,4464643547774251884569),(1304,85772107784216),(1305,70730683825120790760251596),(1306,1053962173465026702),(1307,71031291772808704465240096),(1308,1094477526137757862),(1309,121510666248348),(1310,819741997962543137),(1311,8929287102147990094003),(1312,14497276114),(1313,113813010128967),(1314,1094492919501873327),(1315,118761685827751),(1317,1089973926376087722),(1318,13356171447),(1319,8634058125026035843231),(1321,8670996655769617293516),(1322,119861197004915),(1323,4058765631409378418702),(1325,1058472916629209118),(1326,1058432781971808286),(1327,289712427268365160154757873716),(1329,119856968712281),(1330,79170743304224),(1332,112434565867713786131447860),(1333,118208238706833),(1334,968374536407081114),(1335,963869287847886937),(1336,534854176828936409132123234440),(1337,127008761258150),(1338,127008761307311),(1339,65289927295978364233457804),(1340,10604380193),(1341,7933054830278254051511),(1342,1058466873409683661),(1345,43435675607057),(1346,4058644027621698166801),(1347,56630687948874),(1348,549489738181656602),(1349,1094492921246490777),(1350,4464648038178196152352),(1351,10738720922),(1352,102815075917981),(1354,113261912137782),(1355,113810192195737),(1356,100617059385495),(1357,8707921672962785788108),(1358,304568917292938240479640084502),(1360,127007486197935),(1361,1226679837741495613525919272475096149085470754),(1363,128104850071694),(1365,14563278880),(1366,57179973885999),(1367,698125018559299658),(1369,50583642505248),(1373,995409330659524750),(1374,4665414777546452971141873311023151),(1376,120407261962397),(1377,1099011915513651410),(1378,544992185666773017),(1379,297137346941367964621597106216),(1380,127008090284182),(1381,59378997256240),(1384,4464643538427195088921),(1385,8633859946850014077069),(1386,481935193277063238),(1388,113255872200736),(1389,120960976576587),(1391,133605831139541),(1392,14430126223),(1393,5906227232),(1394,810743601982406719),(1395,972895730301067417),(1396,127008090284191),(1397,124806650757288),(1398,125359158263965),(1400,118761684885575),(1401,8929206035155875692742),(1402,98967590600768),(1403,100065759207481),(1404,824258249557745814),(1405,127008761372855),(1406,133605830860978),(1407,1819521877275213875),(1410,896281202939060246),(1411,130305953980587),(1412,8412557571359201657000),(1414,7564079388915934544008),(1415,127008023134391),(1416,133605361385687),(1417,6309142291667310993422),(1418,127008022716505),(1419,118761685827743),(1421,127008761110687),(1425,1089973926376063130),(1426,127558852731055),(1427,87971601793039),(1428,1089973376687325334),(1430,1089998115900416159),(1431,11812593815),(1432,127008090284215),(1433,8929215044004330766538),(1437,133606435258599),(1438,127005942538393),(1439,8412701700842472407194),(1442,9003105606939157643476),(1443,133603213639863),(1445,1089988770051088473),(1446,788217356501598353),(1448,127008761372879),(1451,8929215044004330725581),(1452,8670996659617572446408),(1453,1058470170803519662),(1455,972886933268275348),(1456,8412701696994047139994),(1457,117570471175457090184601610),(1458,950324398467506198),(1459,1062970472500002995),(1460,1058448728716075162),(1461,15089887047994768236578),(1462,129207314809039),(1464,127007553347729),(1465,113810125045910),(1466,118761685901495),(1468,1094503917571096746),(1469,35737282363406),(1470,544992185129762863),(1471,120409073991837),(1472,16241279009),(1473,14564376781),(1475,6604483882421463040082),(1476,113808983597127),(1477,128100487495728),(1478,1026938926433222798),(1479,7637843837313205141535),(1480,127008761307319),(1481,127558852665527),(1483,133055538471123),(1484,1058470170803527855),(1485,133605831155925),(1486,12214255646),(1487,113261912383542),(1489,128655075172406),(1490,1058449279075868826),(1491,127008761372847),(1492,109413152407694),(1493,936862535235526815),(1494,8634058125027915120782),(1496,8670987648019868508330),(1497,8670987648019868377263),(1499,4353895519991332724758),(1500,8966176092744169758924),(1502,101709188030496),(1503,11812593834),(1504,3837386685927263756335),(1505,10671562897),(1506,125908511481958),(1507,837748699420827695),(1508,213862125977699),(1509,1094498968359354550),(1510,8634058125027579388063),(1511,11031603344631304355874),(1512,1040432681274695830),(1513,1094498968963571890),(1515,495431696293117966),(1517,837765749569536142),(1518,113254932553775),(1519,128107534688406),(1520,927828388952268815),(1521,113261912113209),(1522,1089970077414260850),(1523,837768498281513018),(1524,96218006151321),(1525,133605898174575),(1527,914291202865094670),(1528,1040432681274720431),(1530,1040455772025577647),(1531,810742502202261534),(1532,101717040857255),(1533,96768768655519),(1534,103915594293407),(1536,65894353100627797011456017),(1539,129207784399021),(1541,1058442131310518414),(1542,86869606842478),(1543,73147945028910507017625755),(1545,1089988765756014654),(1546,1094503917571063974),(1548,1094503917638443174),(1551,127007485984943),(1553,118209782366383),(1554,129207784300717),(1555,842269349196808334),(1557,644071377401937999),(1558,14831706144),(1559,819754099772031039),(1561,36574359871296433486757920),(1562,1053962723422486682),(1563,118209245339802),(1566,100617260753046),(1567,19940651254394088964519503546731003938),(1569,127008761053359),(1570,96768768680081),(1572,96218677321873),(1573,57179973746735),(1576,6174277649),(1577,50583373881369),(1578,36876591447815424607707186),(1580,990912328639144093),(1581,15638143144),(1582,15638143161),(1584,7600878300365559554063),(1585,8929061901823307538601),(1587,4058639516323945988113),(1588,4353827965996922167366),(1589,35737886384160),(1590,481939042305957930),(1591,67078128787518),(1592,544971293200973849),(1593,130307833036971),(1594,69823878640316744065187990),(1595,8670996655768945770638),(1599,4353895520541424107599),(1600,515045623493308057539496787994),(1601,85766202204185),(1602,127008760987814),(1603,66527366225945),(1604,914297800673083418),(1607,8707921672960638042284),(1608,101167352111263),(1612,1035888392803975216),(1614,98967590600824),(1617,113811266068646),(1619,67078128984126),(1620,129205167063215),(1621,1099011914909573335),(1625,1058448728514674833),(1626,1094478076094898346),(1628,8412557571909225906343),(1629,118209849516198),(1630,113811198918822),(1631,126454441304094),(1634,14026473504),(1635,8375664084311025746090),(1636,15705358447),(1637,102816485359770),(1638,819743103312715800),(1641,8486430115490425069607),(1642,128658296397871),(1643,35968458011863079559888927),(1645,6174736416),(1646,113260301525022),(1647,96768767647783),(1648,128655343706227),(1652,4058549434985549742094),(1653,1035926881885814886),(1655,1035927977906790439),(1656,67078129041470),(1657,4058639521273291726862),(1661,1094503914618151085),(1662,299617156619161784526542594073),(1663,1062978719374221482),(1664,292766964819157017),(1665,8412557571909225906326),(1666,355810761995763743),(1668,128656685785135),(1669,101716705263788),(1670,62870562861605474578579596),(1674,117657945374752),(1676,4464404833902378016800),(1677,824254949747793983),(1678,1089999766509469807),(1679,819740898450939932),(1681,6863017558368784269427),(1682,806210858115325990),(1684,289712427268365154106101604386),(1685,8523219956523910791200),(1686,127558851551271),(1687,133601266884638),(1688,391843957598208031),(1689,531472590087725078),(1690,13825605713),(1691,127008761110703),(1692,126456051982423),(1693,127007485976746),(1694,842269349196734606),(1695,927841584702472224),(1696,968370137823649937),(1697,95667712679960),(1698,824254950418817166),(1700,4243161012903638130719),(1701,7305658334849832984718),(1703,544971292731105312),(1704,15369650290),(1706,59378930032687),(1707,1053962173397557326),(1708,819734301381173264),(1709,927820692370874383),(1715,15052993575241854238749),(1716,15436914807),(1719,4538191809097369034784),(1720,35737886392351),(1723,8117382631936224346265),(1725,69519949783159397037760543),(1726,133054732361806),(1727,1089984367172452384),(1729,60478307303456),(1730,128658095661223),(1733,927841584031473721),(1734,6715425585332478287929),(1737,103915124400186),(1738,292766964349526048),(1739,126454441369630),(1740,7600878256385832640544),(1741,2914864813214439653390),(1742,534845109737661303627906728072),(1744,465521978325794411181817249814),(1745,10604478497),(1746,119857237172288),(1747,102262836715584),(1748,1026919682966642856),(1750,126456051982451),(1754,14026506272),(1755,1053955574985613390),(1756,4464643547224429158422),(1757,119858982215770),(1758,128655343706232),(1759,1053944577990287390),(1760,128657491189880),(1762,1053968771272630374),(1763,1053944579600900150),(1764,7600896314764337471503),(1765,1089973375009251358),(1766,981886983952359454),(1767,111605732073489),(1768,102266796171322),(1769,117661569572942),(1772,86871619674145),(1773,981886983549706264),(1775,981886985562972214),(1776,113259898937422),(1778,102264782659642),(1779,810742502202146832),(1780,126451958227008),(1781,7932942225992777457819),(1782,114912791191752),(1783,86871620321313),(1784,119861129699418),(1787,8670987648569691291822),(1790,1053968769125146726),(1791,1094495670428688586),(1792,126456320417850),(1794,119310770569368),(1796,2398355983548685738001),(1797,16242229367),(1798,1040450275608486038),(1799,1089984369185931345),(1802,981897980947685454),(1804,66527366078481),(1806,1040455771018895529),(1807,67078128648239),(1809,127005942538399),(1810,968374535937319057),(1812,133605361377423),(1813,927820696128970767),(1814,9664077871),(1815,544971292731113504),(1816,4353679326865904680982),(1817,544992736429408312),(1818,120409073909919),(1820,981870490338172944),(1823,1058466322848006215),(1824,837748703783444496),(1826,837753101829955608),(1829,981886983012835344),(1832,495421800084398097),(1837,1040455771018879144),(1838,544998782938046486),(1839,1089999768120082543),(1840,968374536943951935),(1841,1035930177131929702),(1842,102262836756595),(1845,264949999373134790097285537823),(1846,127008022913113),(1848,15436021871),(1849,544971292194111513),(1850,10604445729),(1851,102264782405665),(1853,68916852360328629752225946),(1856,115458788237401),(1858,133605092925618),(1860,119859250683968),(1861,927843786075037774),(1862,113260301500449),(1863,120410617389210),(1864,126454441230369),(1865,981886983952359457),(1867,121510732693532),(1868,824246153520562329),(1869,128658296397888),(1872,1035945575864393792),(1875,10470162465),(1876,15369224225),(1878,73148683042801838890270862),(1879,8966158060200966676649),(1880,1053956124741918895),(1883,8080642281021287686286),(1884,8929210538203599462559),(1885,1089990971021189270),(1886,65289853522512868277403784),(1888,8966171583096624423118),(1891,6715299425711926149152),(1892,118761685901471),(1893,8634058125027982229646),(1894,837748699890663473),(1896,1058472920723611790),(1898,65289816399338940839149704),(1899,128655075237994),(1901,6862481561285260869664),(1905,549504031027347503),(1906,126457662595150),(1908,73146838206245638688153714),(1910,119857371365409),(1911,113259361976353),(1913,1053921484755968033),(1914,128653464518689),(1916,67078129041467),(1917,128653061865505),(1918,837756952133451792),(1919,6715412063531567661088),(1920,50582837010463),(1922,10671570977),(1923,128656685785152),(1925,15436013632),(1926,15705161839),(1928,14429577299),(1929,119860592590929),(1934,67078128672815),(1935,15504023778),(1936,1892581),(1937,1058466323519627465),(1938,14564335648),(1939,463918595676823569),(1940,4464643538427194843158),(1941,1053962173465280654),(1945,1035894441325936704),(1947,15052993573043837698114),(1948,2398355985747708993553),(1949,1040455771018879146),(1952,85769960300575),(1953,549505682375368766),(1955,644071375254192175),(1956,119311039037584),(1957,123616354697178089867583522),(1958,66526628208672),(1959,4353823459647710224415),(1961,4538191808547076177934),(1962,37177383831479907757850655),(1965,8670987639217332027440),(1966,495455338007896111),(1967,66526292598816),(1969,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb142f484f30aa9 0x7f435585230586 0x32a45bf88190b7e 0x1b7c34d829b036a) (w 0x111c10385030f02 0x1e2c121873b0062 0x2002226c44d097a 0x90c24c437586ea)) (q (w 0x14cc3c7444d889a 0x17c16d834f19e2 0x4c006880689e7 0x13ce10384f30a8f) (w 0x1cec16d844d05e5 0x17c1fa878e889b 0xfd60fe834f089a 0x113621b86910d19))) (q (q (w 0x3ba22aac5371df1 0x1a343888bd10522 0x81c03f80830116 0x84c10a8be48107) (w 0x91c43845bf840e 0x1d6c375866e8bd3 0xe9410383a90766 0x1a341b087108caf)) (q (w 0x21bc63882790506 0x1e4c5c0820705b6 0x1c9c34d80330d56 0x17c654873b0932) (w 0x35fa1b0c2070932 0x270c14187110042 0x1e4c39d869b1702 0x32a424c83611696)))) (q (q (q (w 0xd86103849900be 0x7f45c082db0881 0xeea220c2bb06c2 0x16fc337873b0766) (w 0xeee1b081fd1702 0x4b469983710db9 0x19bc3ad8e0f0726 0x201c6598cbd006e)) (q (w 0x1c44045826302d2 0xb6c1a783bb0452 0x1b24158821f0536 0x34c35581b5142e) (w 0x81c02f8441174a 0x1b7216dc4990062 0x2a143248479066a 0x285c364829b025a))) (q (q (w 0x2e9406986ab036a 0xc4103805f0882 0x1e4a096c3a90932 0x1cec65981690c66) (w 0xcd602f82070cde 0xeee1b2832b1055 0x16fc11483350e21 0xeec3ad812d0cde)) (q (w 0xac410f82db0ed2 0x17c10381b50882 0x4b61b084990062 0xd8416dcb8107e9) (w 0x1d6a096c12d0e4e 0x34ec3c543358a6e 0x6d429b85350eb6 0x3caa1b0c207025a))))) (q (q (q (q (w 0x15444880d5065a 0x13cc1b08d1d1cbe 0x1c9a1b0c12d040e 0x4b216dc36105b6) (w 0x307c72f42438486 0x90e09682070486 0xb6e096833505b6 0x90e09682430669)) (q (w 0x102a19acb81094d 0x19bc3b482130106 0x195c1d9830f0652 0x1b24103834f066a) (w 0x14dc3ad824305b6 0x20e09685350f16 0x1d6c041844d0f25 0x4b429a878b0a6e))) (q (q (w 0x102c5c484a68107 0x67c0ca84ea825b 0x90e0c18cb2840f 0x2fc415881d3198d) (w 0x18da16dc18103e6 0x2c242ff821306aa 0x201c01b87350336 0x32f4396853703e6)) (q (w 0x201c50c81b50302 0x2a6443843358302 0x1cf219ac1b5066a 0x1cbc44b84ef12ce) (w 0x308c60a84eb0cfa 0x2fc413c80150126 0x1cb21a7c18110e2 0x23d4082803918de)))) (q (q (q (w 0xe63738897066a 0x36a457a81d71131 0x12e41158c43033e 0xd3c0c087351832) (w 0x138462e841c869f 0x60404f8b2886c3 0xd3c01c834f066a 0x12fc48240398dce)) (q (w 0xe40c088f30072 0x387459743358dce 0xcd40d78b090a2a 0x12fc42481810e6a) (w 0x21c219ac6e70072 0x12fc5fa8335002a 0x3cea19ac6e70072 0x1b9c19a8039097e))) (q (q (w 0xd3e02986e6866b 0xd843978f430e79 0x21c445281310ade 0x2cbc62180111396) (w 0xcd401c86e7020a 0xfd64bf866086c3 0xfd4452830f1015 0xd3c39686e703fa)) (q (w 0xe478383610cc2 0x22921a7ca19069e 0x8740cf819b149a 0xd3c0fc88a70396) (w 0x1cb21a7c6e70302 0x1adc08383618076 0xdc47989ab0132 0xd3c33083350072)))))) (q (q (q (q (q (w 0xd821fac6e70302 0x27445286b70652 0xdc0fc8373033e 0x8ac61143618302) (w 0x72c1fa836115ea 0xd3c01b88a703f2 0xcd437381810cc2 0x8ac04f88708397)) (q (w 0x84c10a8af5066a 0x1cba1a7c1cb0dce 0x7c39e834f1e86 0x85457a85330456) (w 0x1ce437381050426 0x11240e583350072 0x1cc201cc6e70396 0x31434c41cb94ae))) (q (q (w 0x14e401c8766818b 0x95e12b8082869f 0x33c21b0c09d0249 0x14cc45043738b2e) (w 0x102e29c867687eb 0x14d434082450d11 0x4c00a88f30a6e 0x14140248117019e)) (q (w 0x305404142458816 0x11bc23886148817 0x46c5488798883b 0x1a0a220ca311bb2) (w 0x333433c8a6b0ffe 0x9146ec811b144e 0x376451884470882 0x1a12122c11b0caa)))) (q (q (q (w 0x28c408d82451582 0x2f4c04144419bb2 0x197401d8702889b 0x196471c8cda8933) (w 0x13ce285839289c3 0x20a285cd310311 0x2f1c55e45158962 0x1856589851c8b7f)) (q (w 0x14ec5e985150a25 0x1e4425d8f2b003e 0x1e340d381b5055e 0xcac02983a306aa) (w 0x144c05a8cbc8a27 0x37205ac0530f0e 0x14c3c389171176 0x15e42e645138656))) (q (q (w 0xaec28685650a46 0x88c2588605104e 0x14ec12687130106 0x3cac2308dbd1d62) (w 0x2ec3c687910976 0xcac02983a306aa 0x2d605a85130e52 0x22c67885e7003d)) (q (w 0x3cac29d80d50d96 0x11861c786e30f22 0x22c06c8d931b41 0xe3c371829b0202) (w 0x1c4c23089171296 0x1dac40f816901e6 0x5c029878d016a 0x252a05acd3b197a))))) (q (q (q (q (w 0x14c4a4446180a6 0x118412482b5193a 0x100a05ac0b508c3 0x1ddc48a83a50236) (w 0x4c00b86ad0742 0x14c06780d503f6 0x2d623080b50d96 0x209c7058a45103d)) (q (w 0x9e470486708807 0x13c50c80450d96 0x60401c81f303fa 0x100c2ed81df114e) (w 0x67c62d87ce88c3 0x2efc0c18b2503f6 0x11862018461104a 0x3272258c1fd03e5))) (q (q (w 0x212a286c175059e 0xaec124850d0962 0x3272258c6cb056a 0x4ac16686711892) (w 0x92439e84b11e82 0x3272095c6cb056a 0x4ac0278bfd1296 0x4ae0da8249056a)) (q (w 0x2d43ae897f09d5 0x6d43388ca903fa 0x2a0c30c80e8859b 0x1c4c174873d093e) (w 0x19c4365875d08c2 0x2e62074c1b5016a 0x3a465a84bd1b9e 0x443658671059a)))) (q (q (q (w 0x32a40f7804f008a 0x2d43ae812b0556 0x3ce439e40e9836a 0xaec3658bbf03fa) (w 0x19c40da80e90562 0x13c16f804f008a 0x4ae02782de81d3 0x118470581ed1885)) (q (w 0x33c40f6c0e9097e 0xfe40958e2900be 0x17c60941ef81d2 0x7bc07483f90256) (w 0xba64e58822859b 0x12dc793826d1015 0x9fc13d83ad0422 0x87c11787131a62))) (q (q (w 0xfe43ae86e1003e 0x1dac16682e9139a 0x114338873d03de 0x4ac0748791006e) (w 0x7be3ae804f0d96 0x100c3b58603174d 0x11840f681a705d2 0x3a43c881ef0eee)) (q (w 0xfe409585e30eba 0x3a602981ef01d2 0x68c28081a10171 0x686220867c8257) (w 0x5560aa81511c61 0x20a0f6c8990105 0x8ac04141ef87a2 0x8b611680828457))))))) (q (q (q (q (q (q (w 0x20a136c5850105 0x15c404142cd8ae6 0xf462ba808285d3 0x1622201c4b90105) (w 0x156c25f44618ab6 0x12c62b58082893f 0x20a25bc56f0105 0x156c11944b98ad2)) (q (w 0xf5e2ad83d68467 0x20a25fc5830105 0xf34041450d8b62 0xf3e1e78082879b) (w 0xf621eac55b07a9 0x15b404143d98ab6 0x8be11780828a27 0x224a28ac55b112d))) (q (q (w 0x156c25e453b8ab6 0x15964d58082897b 0x20a2b4c55b15e5 0x1f34041456b95be) (w 0x15be54580828adb 0x20a2b8c55b0b81 0x156c50a45738f2a 0x160e2ad8b2c8aeb)) (q (w 0xdb22c2c55b1665 0x2d14041436d8ab6 0x16c65a380828b13 0x20a2e0ca2b0105) (w 0x1f6c04145e39736 0x93612680828bcf 0x20a301c55b1651 0x2ee404146198f76)))) (q (q (q (w 0x192659d80828c6f 0x20a32acb110105 0x27fc04146579956 0x19de65a80828cdf) (w 0x20a341ca390105 0x2f2c041468595fa 0x1a364dc80828d13 0x20a1a0c3410105)) (q (w 0x27dc0414691932a 0xd161a280828d27 0x20a34dca210105 0x185c041469d96f2) (w 0x1a7e69780828c2f 0x2302316c55b0c59 0x156c70546ab8ab6 0x1b762ad8d7c8d93))) (q (q (w 0x303a36fcac30105 0x3a1404146eb8ab6 0x1c462ad8eba8df3 0x372a139c55b04e5) (w 0x156c75647278ab6 0x1cee2ad8eb88e6b 0x2d2a3a5c55b137d 0x156c1f7475b8ab6)) (q (w 0x3ae075808287df 0x20a3b2cec10105 0x262404147699bfe 0x1e0667d80828ed7) (w 0x318a3c1c9af0105 0x156c428478b8ab6 0x1e4e2ad8a3e8f1f 0x2d5a3cacc190105))))) (q (q (q (q (w 0x49c04147998ab6 0x9a61348082824f 0x2c8a3ddc8ef0105 0x156c5cb47bd8ab6) (w 0xc62ad80308f83 0x20a02fc55b00bd 0x221404147cb9396 0x1f1e3e380828f9b)) (q (w 0x17723edc55b1495 0x3abc04145dd8ab6 0x20062ad888a8fe7 0xca405c8130105) (w 0x42c04140338ab6 0x14462ad85108217 0x20a409c55b11a5 0x12440414823916e))) (q (q (w 0x101e20380828923 0x20a415c9f50105 0x15c041420b8416 0x6000808280af) (w 0xa5a247c55b091d 0x284404142978ab6 0x13662ad84d8905f 0x20a426c8ed0105)) (q (w 0x156c2ec4495892a 0x214671480828bb3 0x95a19ac55b0669 0x2fac04142578ab6) (w 0x156e6ac86608107 0x217e6ef8283126d 0x13e4434c1c10fa5 0xcf430e863d02b2)))) (q (q (q (w 0x1b847ae8c4b06f2 0x12a410487850e9a 0x1fec1e483db0fca 0x1e1c13d827f074a) (w 0x174412c83430506 0xabc349826886f3 0x24a45df84bb035e 0x73c2e282cc84d3)) (q (w 0x336a3f2c2b107b7 0x26c08b84230236 0x221600b8a47009e 0x12840b381d70b99) (w 0x1f94155822d0c26 0x2214236826903d6 0x5d4523897d0f82 0x30dc06a8183002e))) (q (q (w 0xcac5e641eb809e 0x9a47868cf084d3 0x249c0f588070c1e 0x35408083770096) (w 0x7ae1b0804f186e 0x15fa134c1ef1869 0xfd437e42ab809e 0xfd6215877686c3)) (q (w 0xa8a250c3ef19e1 0x1dca2bfc5df0a7e 0x23a42ab45df8a66 0x91609f82448c27) (w 0x48c5ce477395ea 0x1f961bb82de8f83 0x11cc38184fd0e0d 0x1f5c2118cdb15c6)))))) (q (q (q (q (q (w 0x7ac35981210e16 0x17a27ec6ff0d2a 0x1acc09087e5146e 0x13f457b869503d6) (w 0x3941f78cf10dfe 0xca427a44fd8fca 0x2b8c1d987030cba 0x13d621184a7074a)) (q (w 0x4dc3598a6b0cb9 0x1a5427a811b0246 0x4de02f8cf08247 0x1c2c3eb8e730cf1) (w 0x95a27ac6ff0e26 0x312c1d4870316b2 0xc04183820909e2 0x12f437f813909ea))) (q (q (w 0xa8c38981230e1a 0x1a54072870b09fa 0x39425041238fca 0x200427ec7e509eb) (w 0xc0470241238246 0x1e645298136910b 0x108c3858ae30e06 0x6242ca87e501ca)) (q (w 0x11cc383846d0246 0x13dc29440e58d2a 0xbcc2ac8557058a 0x1a543e080e48247) (w 0x108c3e08cda81cb 0x1612072c0e50d2a 0x11ce18383630902 0xf5409487d70cf1)))) (q (q (q (w 0x1c0c35983ed15c6 0x26ec5298a911d1e 0xcc018805f01a6 0xfb607284230e16) (w 0xfb61f689df09e9 0xd063b483411bd9 0x13d61bb8a3d0dfd 0x13de39e81390d59)) (q (w 0x392a3ccc9a70e79 0x1a5a3e0ce890282 0x1cc23f2c7150272 0x369425440c5818a) (w 0x222e17a873c9113 0x320a0b7c16f04b9 0x225e0d08893827e 0x226639b81390d4d))) (q (q (w 0x601880011435 0x191637385450c89 0x14540a780d514a9 0x2286006800f0aca) (w 0x3540a78bef0bb9 0x159445086450062 0x3c0068545006e 0x19841d6804f0dce)) (q (w 0x1ef20a7c9870086 0x191606a81051626 0x1ce46cd85091595 0x414000864500ae) (w 0x13c3738e2d006e 0x261c0218661075a 0x12dc4d68c4a8003 0xe3c06a8c3513b6))))) (q (q (q (q (w 0x19841d6800f0022 0x24fc39b8057130e 0x10c71680370dfe 0x1ce40e5804f0dce) (w 0x1b9c2a2803700ae 0x10c33083ad009e 0x1bfc0008373130e 0x13c3738545020a)) (q (w 0x30ca000c14f130e 0x13d437f85a505be 0xd1427488270e26 0x15cc2f18423088a) (w 0x93404a80131212 0x336a0a7c1ef0842 0x11b427a86550846 0xcac2118d3e8397))) (q (q (w 0x13d40e5814f0caa 0x100c37889d0829f 0xd161b28d3e8397 0x7bc27a89931a7d) (w 0x1da2222c6550846 0x13d432a8423068a 0x12ec44281ca868b 0x25404d86b3068a)) (q (w 0x214432a8423088a 0x53e0f7814f09ea 0x11b421184f519b5 0x1eba0a7c655029e) (w 0xa4314835d06e2 0x1b3c3cd83950bde 0x140c22384f50e02 0x62404483a90a6e)))) (q (q (q (w 0x13d45714029829e 0xa40a78189080a 0x17c52980308053 0x108c27e8d3f0113) (w 0xfb20e5c70b09ea 0x72c44280e50292 0x108c25383b30cba 0x92c11940e589ea)) (q (w 0x1c620e5c2b301f2 0x13d469f434598de 0x229a1f6c87506bb 0x2762202c871055e) (w 0xb4c1334445809e 0x1b9c37d84310202 0xa8c02c8d430dda 0x99c04c8c7484cf))) (q (q (w 0x1112133c7dd0de6 0x127c25a42d3836a 0x22c2133c26705a6 0x1b8c68d8687048a) (w 0x5940b18e6110f2 0x1a1a169c76f02be 0x15d468d846d18a6 0xe3c185830905a6)) (q (w 0x206473088790dc6 0x1c84268866f099e 0x57c0b184cb05b2 0x30bc57282df02ca) (w 0x58c0b2815f15ea 0x13a60108cf085a7 0xd4e26884cb06a5 0x244a27ecf210ef5)))))))) (q (q (q (q (q (q (q (w 0x210a2bac4cf0996 0x33ac3c38a6f1b1a 0x134432b866f0c92 0x5940af8af5099a) (w 0x16d22f7c4cb02c6 0x1b0c0a38d0d1522 0x193c01b80410d0e 0x115c18a849b1bce)) (q (w 0x20641518f2119d6 0xee416984cf0996 0x1d541d483050612 0x5940b188790aea) (w 0xdc235430582be 0x35404c811907aa 0x15d43aa85d10616 0x57c3d68bf688af))) (q (q (w 0xc5422b816302ca 0x132c40c82a319d6 0x15d43aa82d3099e 0x57c0b2816310f2) (w 0x132c182870b1e3e 0x17bc2ba87550752 0x10475b86c2860b 0xa8c1048615006e)) (q (w 0xb4c26784cb1032 0x58c0b2815f15ea 0x1f4a22bc5750eaa 0x3c84675851d034e) (w 0x82418284570e16 0x133c26588190546 0x58c0b2815f15ea 0x31fc675430585a6)))) (q (q (q (w 0x8c401087550c92 0x354443c8a6f0782 0xc1440986570f9a 0x57c26684d10996) (w 0xc162e7816302ca 0x33ac0b686330f0d 0x1c2c790821f0546 0x23dc1a987cd1032)) (q (w 0x133c26583050062 0x58c0b2815f15ea 0x29bc420430585a6 0x58c57a87871b1a) (w 0x173c675815f02ca 0x57c0b185f10cae 0x132c268805f0cde 0x3c840b283050f4e))) (q (q (w 0x59411887cc860b 0xb4c4db82a286a7 0x7660ec84e488af 0x57c57a84cd0996) (w 0x26da235c16302ca 0x1dfc0d5846b1ad2 0x1c8426784cb191e 0x11ae0b182d30546)) (q (w 0x2dd43e78a9b11e5 0x9d413c88430846 0x13442c4817f013e 0x33ac267830b0612) (w 0xd4c26584cd1092 0x1e1c0b2815f02c6 0x9e46488ea88aeb 0x21e45378651127a))))) (q (q (q (q (w 0x33ac3c385750cae 0x5941a9846b1092 0x58c268815f0996 0xd4e3a284cd0982) (w 0x5fc32882791a45 0x5944248ceb0f0e 0x13340b1815f0996 0x10ac2a5446b86a6)) (q (w 0x34428244c18506 0x50475486a51bce 0x57c57a811b0272 0x1c2a282c16302ca) (w 0x57c57a846b0982 0xc14169816302ca 0xd4c3c3858b0a0a 0x15d604f848e8a0b))) (q (q (w 0x33c45e285370ea9 0x162618282d30eea 0x14143b185750e16 0x14161a987870b16) (w 0x1c2a2c4c5970b11 0xd4c3b185890aea 0x2bd426087868b13 0xb4c0b1816502be)) (q (w 0x1dca2dac595060a 0x16d408d8ea917d2 0x5940af846b0e16 0x14143b7835302c6) (w 0x27c388446b8b12 0x115e2c984568a0b 0x132c22b81d90ef5 0x5940af8af5099a)))) (q (q (q (w 0xb4c15181ab02c6 0x132c2358c8f0efe 0xd4c3908163099e 0x19bc2c587868357) (w 0x7660d584d10996 0x764385859b09f9 0x2fdc299849283b3 0x132c40c81eb0efe)) (q (w 0x5940af8af5099e 0x7640d5830502c6 0x57c78e8af486a7 0xd4c151816302ca) (w 0xd4e18282d303b2 0x2b8c38580f30ea9 0x1e1c53781390982 0x13442e682d10d4a))) (q (q (w 0xc141698af5099e 0xd4c43c81d90356 0x115e0af816502c6 0x594537446b88da) (w 0xd4e1a9816302be 0x132e235849399b6 0x4e47548ac10d49 0x57c57a84cb0236)) (q (w 0x129209cc16302ca 0x7660ec830505a6 0xc2c184848b08ad 0x3aa424942d38272) (w 0xd4c559430588d6 0xc1450286690282 0x4e43b781d905a6 0x59457a81ab08d6)))))) (q (q (q (q (q (w 0x6e209cc16302be 0x57e35e86cb10fa 0x6220b1c41116e9 0x1fc40f81659352) (w 0x6ae04981630782 0xf64183840b1d95 0xf3c18641d987a6 0x7741bd849f139e)) (q (w 0x4e400684ed122e 0x6ac00681d905a7 0x58e00a801302c6 0x137209bc137079d) (w 0x15345978cbd0c62 0x31cc2e641ab8026 0x34c435b41d9856a 0x29c413c89c30dfe))) (q (q (w 0x76415d82d1029a 0x7c10f8a790d26 0x1c541ef8c6a83b3 0x6ac15181d9060b) (w 0x33c400f85bb0a26 0x1b8c1e787f91992 0x1c0508189071e 0x117423181dd06f6)) (q (w 0x5448b84bb0746 0x29e40b18705001a 0x23241ea41ab8272 0x1e420d5c1dd0356) (w 0xf0403f81ab0372 0x3400a89170312 0x4da0d5c1630e0a 0x1c140d587fb1992)))) (q (q (q (w 0x77448b838f0dc6 0x4e40b1800d002a 0x4de00a801305a6 0x27f40d5c5350ee1) (w 0xefc0ee41d9916a 0x4dc1e983070606 0x57e03f815e8613 0x21d410483791ae1)) (q (w 0x62440a81890812 0xe3c37185470546 0x1022185c70500fe 0x1fc2de830b0e36) (w 0x1c1418481890782 0x58c00a80130816 0x1c6a184c13707b2 0x1ec42a3840913fa))) (q (q (w 0x57c03f830919e2 0xdac009840b0e0a 0xe8c1aa83d3060e 0x6240ee800d002a) (w 0xe3c37183c102c6 0x1dda0afc13707b2 0x1c1403f815f0372 0xc1c1b580130816)) (q (w 0x3400a83a307a6 0x58c0c4813707b2 0xf3407341378782 0x39420afc139026e) (w 0x6e635f866711b2 0x4da0eec50d0599 0x26cc0dc4309812a 0x59a0dcc8270b7e))))) (q (q (q (q (w 0x86414a81a5180e 0x4e43d881b90d26 0x6940e782b08617 0x146425b8219052a) (w 0xa8c3d8830b0372 0x1c0af838f0dc6 0xd2c1d180130816 0x1054006837b061a)) (q (w 0x58c18487d1079a 0x1e09c81370822 0x222c6ed864d0c0d 0x14640fa81fd19e2) (w 0x7720d2c38f0dc6 0x328c28187890462 0x37bc41385a5034a 0xe8c009840b02be))) (q (q (w 0x151c09b8415001a 0x57e0b18309000e 0x57c2e881d90d3d 0xe8c1aa80070a8e) (w 0xf04009800d0816 0x1f42003c137082a 0x105400385691192 0xa8a0afc1370822)) (q (w 0x14d429c87b90406 0x33c41d1838f0dc6 0xfbc1c786e3094e 0x25141d28031001a) (w 0x105400381630612 0x39d2003c15f026e 0x1e09b8007012a 0x1054003800d122d)))) (q (q (q (w 0x36b402e4007826e 0xe3c371801312a2 0x7bc24f805f02c6 0x3caa02ec137000e) (w 0x1c02e8415001a 0xd0c3204007826e 0x26c003405d8d6e 0xf0403f8164826f)) (q (w 0x1c141698bac82bf 0x1c028801302c6 0x59609b815f002a 0xf64205870502bd) (w 0x4c00a816506ca 0x1c0468163026e 0x10542068188826f 0x57e1e0807f061e))) (q (q (w 0x5409b896b000d 0x104c21d87f8800f 0x1c20b41378272 0x5961eb80ea82c7) (w 0x5920d2c03319e1 0xc320b2c3070906 0x4e43f741b98272 0x77609c87d683b3)) (q (w 0x26f20fac13910e5 0x4e44f342038272 0xa5609c87f88433 0x1e7a0b3c13902cd) (w 0x4e423f42d38272 0xc2e09c85c08613 0x22ea186c1391719 0x4e4576434b8272))))))) (q (q (q (q (q (q (w 0xdae09c884686a7 0x24421bcc139167d 0x4e430c43d98272 0x104e09c893a8823) (w 0x2c2220ac1390c6d 0x4e465c44178272 0x11ae09c84de88af 0x1a4223fc1391a05)) (q (w 0x4e44cf44838272 0x124e09c8b608917 0x1daa252c1391cf5 0x4e46d444cb8272) (w 0x133e09c87fa899b 0x212073c13901cd 0x4e408f40858272 0x134609c8c76823f))) (q (q (w 0xd5a26ec1391045 0x4e445443578272 0x125609c849489bf 0x22227ec13914a5) (w 0x162c3a640898272 0x256c2bf88208273 0x140c0e682fd05f2 0x1c706450d8e2e)) (q (w 0x16dc49a45199022 0x27f22a6c2fb05fa 0xe722b4c2fb05f2 0x15a21cec2fb05ee) (w 0x16263a185698b7a 0x25a22b4c5690d71 0xbdc3da459b89de 0x4bc35c45b585fa)))) (q (q (q (w 0x1cac635811b1c6a 0x1706514874c8b7f 0x1cac2dfc2830b7d 0x17be2dc87430e9a) (w 0x33c22f8c8dd0c65 0x17be17385390bde 0x17bc30ac5910e99 0x18661738e1e8bdf)) (q (w 0x16fc01846298b2e 0x1d1a2dfc74d0c52 0x16fc39545b58b6a 0xbdc51445bf8dd2) (w 0x2e2c3ca462985fa 0x148c2f8853902d2 0x1d1c10481a703da 0xaec37487490c52))) (q (q (w 0x97c052867e8be3 0xb340af821f016e 0x16bc2bc84230dbe 0x68c08d84030b56) (w 0x102c3ca86a309de 0xb9c2f881e302d2 0x100c14182090a72 0x1ba43a686290e8e)) (q (w 0x82417382ef0e92 0xbd4374874d0506 0xb9c2e7874d0506 0x1ba42f7872b0412) (w 0x186437440a58b7e 0x78e0be840a82bf 0x296052861502bd 0x57e17c82f70f35))))) (q (q (q (q (w 0xbbe29c87c30e85 0xbbc12684030b69 0x1c5c37482e704b2 0x29430a850d0e92) (w 0x29438b86150a9a 0x1d042ce839c814b 0x296052874d05cf 0x104a177c4031bed)) (q (w 0x178c042450d846a 0x179a042c4030a32 0x7bc1b284131e46 0x14c19582948b6b) (w 0x16fe029830c8657 0x1d1c17e82f70b81 0x57c69d873e8b83 0x16dc02f8717036a))) (q (q (w 0x59a2f1c5c1014a 0x6d43498c0703a2 0x93417341d18806 0x1c5c2de874d0e86) (w 0x29412c840303a2 0x7ec01b8cf285cf 0x30d406a82af0d72 0xbdc0c184b5096e)) (q (w 0x29422f873f05f2 0x73400f85b90e86 0x17442f182e70e92 0x100c53a41cd8b82) (w 0x14dc39f80a505cf 0x153429987490b82 0x153649381cd19e2 0x1cfc2a6854f0e2d)))) (q (q (q (w 0x33c429985370e92 0x73405285c1124e 0x100c0e8824c814b 0x29630a80a4839b) (w 0x294380815f024d 0x29427487008a9b 0x1ba4173874889d3 0xb9e27485390a66)) (q (w 0x841738ca70e8d 0x1c5c16c815f0e7e 0xb9e05287010a9a 0x1d04173858f0e99) (w 0x57c175873e85cf 0x29438082e703de 0x1d342c7839c85cf 0x16222a7c74109d3))) (q (q (w 0x16262a6871705ce 0x1cfc2c480510d71 0xbe4557883a8b13 0x16f4052870105f6) (w 0xb9c3a1854d0e2e 0x1d0c2b485890a9e 0x57c2a6871705ce 0xb9e09c8cf082bf)) (q (w 0x1b922a6c5390dd1 0x19fa2a7c38f0042 0xb74374842d1a36 0x31a405287010e56) (w 0xb743748e610e82 0xbec17b85db0dc6 0xb7605287010e56 0x57c17d82fd0acd)))))) (q (q (q (q (q (w 0x843cd873e885b 0x1c0417bc2f905ee 0x4e421642f9814a 0xbe60af821f05f2) (w 0x275466582cf02cd 0x16dc018871701aa 0x9dc0cb82e702be 0x1d0404e82f904e2)) (q (w 0x1c040af82dd09d2 0x28342a642cf814a 0xb7616780a50e02 0x1d1a173c535059d) (w 0x1d3216ec2e705ba 0xb9e2eb8741073a 0x17442eb8b8705b9 0x57c17d82fd059e))) (q (q (w 0x4e60af8139181a 0xbf45c342cf8a72 0x57e2eb815f05f6 0x1c040af8c2305cd) (w 0x4e416786e9014a 0x296052870105ee 0x2b8a09cc07f0eb1 0x1d6c2db80330fca)) (q (w 0xd6c2de845882bf 0x31622380c50d32 0xb3e4ab828f02cd 0x6d461287d503e5) (w 0x283a16ec4bd00be 0x9bc13a82f304d6 0x7cc0fe82f504f2 0x6040ef8039036a)))) (q (q (q (w 0xc3c48c84ea84df 0x9bc4918e8b1c82 0x16dc08080390302 0x9be02f81df0042) (w 0x390410883ad0955 0x17446d38e8b1cca 0x151c16e42e78042 0x17c13782e702fe)) (q (w 0x9be02f817f1966 0x3a2c247809f02bd 0x9be137815f8042 0x48a16ec0970c05) (w 0x3c041d4820908ee 0x16cc2e880330d2e 0x3a2c05285b71cca 0x9bc15180211b4e))) (q (q (w 0x175454e85aa8247 0x203410c426f8b9e 0xbde1e581b885cf 0x31aa17cc0430231) (w 0x70c6d385b70fca 0xf46d3865f1786 0x175415187351d16 0x16dc443803300be)) (q (w 0x391217dc0370062 0x60c6a08e631202 0x7f410881f90cbe 0x17546d383df05ea) (w 0x39942db873b1002 0x45c08d88870062 0xbee01b82fb0062 0x20e217ec0d708d1))))) (q (q (q (q (w 0x2f7c28d84bd064a 0xc417e81f50b8e 0x11aa17ec05f0066 0x3a04571435b88ba) (w 0x20340a58066873b 0xe7410c883f003a 0xec32f8c0b0702 0x1ad473280371d16)) (q (w 0xd8c0198da30b6e 0x17c01882fb05fa 0x17c01882fd06ca 0x25dc25e401d85f6) (w 0xa8c6e483651bee 0x16dc02f80310baa 0xbec00e82fd806e 0x10b623187bc803b))) (q (q (w 0x115222cc7df19a5 0x39d422ac49d0082 0xd945f0880d08bb 0x11ae17d805f0062) (w 0x106c6d181dd08a9 0x2f84235821918b2 0xd9400e836306b6 0x86617d805f0062)) (q (w 0x201c0bf842d12f9 0x175410c82a3036a 0x7401b805f0062 0x2e640c184bc8433) (w 0x11745f0435b900e 0x12f44f8842d8406 0xd6c15182fb11be 0xdc00e82190062)))) (q (q (q (w 0x115600b85d500be 0x80c3e4814b03a9 0x11ec02088288297 0x52c295851f034e) (w 0x25f45f083cb1b46 0x2422a81851592 0x26d47b18169002e 0xd6c15182fb11be)) (q (w 0xdc00e82190062 0x620a5c5d500be 0xcbc27581d58346 0xc9417b846488ab) (w 0x27c428d842d0b8e 0x237c0a58455097a 0xc41ad82a305f6 0x17c01b801d0432))) (q (q (w 0x141c5f0401d8baa 0xa8c069814b8266 0x5448b85d50a8e 0x27c04d8095006e) (w 0x866018805f003a 0x17c018852b19fd 0x25404f814a85ef 0x26c2ea85470546)) (q (w 0xdc00e8015122e 0xd6e3c982b285f7 0xb4401882fb00bd 0xd6c58387bc85f7) (w 0x245c04f846905f6 0xdc02f801d002a 0x86601882190fc2 0xa8c10c84850295))))))))) (q (q (q (q (q (q (q (q (w 0x26c04f85d50a8e 0x7400a8917012a 0x52e01b803100be 0x17545978eff1b4d) (w 0xcc34b811d013e 0x39142db809b0d6a 0x26c0a582fd012a 0x144186401d803a)) (q (w 0x52e01884a0823b 0x314210cc1451c49 0x11bc52f42fb8282 0x114217ec0a508e2) (w 0x166c166435b8b9e 0x5a400f84030f2a 0x164412f8261043e 0x1146105860e885b))) (q (q (w 0x11560dc8415120d 0x1154180832f0615 0x114622884030ad6 0xc2e197882b0615) (w 0xcbc27184b70841 0x77c29844559592 0x2342232c82708bb 0xca421181dd198a)) (q (w 0x62435888d688d7 0x164123829888f7 0x5fc418429984ee 0xb6449386fd020a) (w 0x26414c82748943 0xb6437e82df0942 0xef41da4299924e 0xb7c49386fd02e6)))) (q (q (q (w 0xb6414c81051062 0x24e42c18402877b 0x5cc16f83bd076a 0x1bf408288310532) (w 0x11ea1dac92705b2 0x9d403f808f013a 0x1bf414c817305be 0xb640828831124e)) (q (w 0xb7a1dec2d90e46 0x1bf414c817317f6 0x414418892705b2 0xa641da83bd0336) (w 0xa6671182de82e7 0x9d42d886eb14d9 0xb660b982df013a 0xed60b9888705bd))) (q (q (w 0xf142468c070ded 0x115c10f83b50dde 0xb7c04c82711432 0x1bd416c86ed02e6) (w 0xed614c84bd0dae 0x1fc0478f291a85 0x176c1da82750df6 0xb64376831505be)) (q (w 0x1b8c14c86d70dea 0xa642d881728533 0xa6616f80990fda 0xb7a16cc09905bd) (w 0x49616c8173024a 0x41437d84311589 0x1b5c14c80591a86 0x12b43774105824a))))) (q (q (q (q (w 0x33c06a80bb0dae 0x8ea16cc2df02e6 0x5cc04c804f080a 0x8ee08282d905be) (w 0x159461e81850de9 0x41411d822f0132 0x62416f81730dae 0x41614c82df00f6)) (q (w 0xb7c14c807b0311 0x46c57186e280f7 0x41608282df0226 0x1ec08284310df5) (w 0x26414c80591a86 0xddc09286d705be 0x33c402cc2df124e 0x41602c87fe80f7))) (q (q (w 0x1b2a092c42b0fc5 0x25543ae417392aa 0x90602c82408477 0x387a12fc05904bd) (w 0x20244e2429980b2 0xb7e26c807a85b3 0x33f21daccc900f5 0x16468c43bd80b2)) (q (w 0x10c602c8510880b 0xbf223dc22304bd 0xccc2d68cdb047a 0x167432587e31a62) (w 0x8f419d82fc8667 0x97c2d685af19b6 0x1640f342fd8fc6 0x79602c81e483cf)))) (q (q (q (w 0xbd20f4c05903d1 0x16417942f580b2 0x98602c826085e7 0x12aa178c05905e1) (w 0x16412e433b80b2 0x98e02c826284bb 0x17b2001c0a50005 0x2940e3448d814a)) (q (w 0xbfe05282fe838f 0x187a250c0a50c39 0x2942f244ab814a 0xa8e02c82a2895b) (w 0x9a26cc0591195 0x294473402780b2 0x2945b144e980b2 0x144605285288a0f))) (q (q (w 0x24f2294c0a51acd 0x1642a54531814a 0x153602c8ec68a97 0x2a8a132c05904c9) (w 0x164695456980b2 0x166e02c8f428b13 0x10e22d6c0591069 0x29479b4439814a)) (q (w 0x171e02c8a368b83 0x329a2eac0591865 0x1641e345db80b2 0x71602c81c4878f) (w 0xcc2071c0a501c5 0x164188433180b2 0x176602c85d88623 0xfa22f1c05918dd)))))) (q (q (q (q (q (w 0x16477143e980b2 0x296052841c8bcb 0x17212bc05904ad 0x164260405d80b2) (w 0xd1602c8344883b 0x139a0d2c0590349 0x1640b744c180b2 0x139e02c892a82df)) (q (w 0x48a1b9c05906e5 0x1640a5412380b2 0x16602c842c8297 0x97a216cf0d00f5) (w 0x38466d45e7843e 0xa040408d01014e 0x16403d40e1825e 0xcae19582a28503))) (q (q (w 0x7463ce81d11e19 0x30a06fc0df02f5 0x16344bc40c38202 0x17b629b894e82f7) (w 0x36e22f7c58f15a1 0x16341de45f18b1a 0x4d629a8134877b 0xe5230acd390cb5)) (q (w 0x163c20e46198a6e 0x15761f7855c883b 0xc4a133c1eb04cd 0x14ec03d43138202) (w 0x187e3c5821c8c3b 0x1c52314c6c900f5 0x17c03d463190aa 0xb62320ccd50c6f)))) (q (q (q (w 0xd8438742d99b6a 0x896112826286c3 0x1ea322c1ef08cd 0x6c58646498b26) (w 0x12ec25b8b0e8c9f 0x19a61e088828cb7 0x135662584d503cd 0xa8a337c58d00f5)) (q (w 0x128431e467f97d2 0x207c03d463d89f2 0x1a4613c82f48d0f 0x59a34ccda700f5) (w 0x27c186469f8336 0x11c42af8a888d4b 0xbfc57f82270196 0x17d42fb860d095a))) (q (q (w 0x1c41f580750be6 0x4a405480a7067e 0x250446d85af047a 0x4f2038c4370102) (w 0xaac74d40758146 0x224c3968419140a 0x4fc08d80750a6e 0xa8a03ac0a31cea)) (q (w 0x2fa203ac0750a72 0x2a5a053ca790236 0x198c53c80a98236 0x68405382a30a8a) (w 0x2fa445740a780ea 0x46c54b8a790236 0x684053814114f2 0x2f0c0d040a780ea))))) (q (q (q (q (w 0x1a22065c0a700ea 0x14bc27641298806 0x6477680950312 0x6c0c184f5122e) (w 0x1d40d08399065a 0xa8c01286b514b6 0x89e06580a70a72 0x12bc1118c550311)) (q (w 0x642768715012a 0x6c0c182430816 0x13d419689171dda 0x1744113812f069e) (w 0xa8c03a81a10bae 0x11c06580a70a72 0x14dc7464075814e 0x1ad203ac0cb00ea))) (q (q (w 0x3fa053c715025e 0x1a82113c02d05aa 0xaae020823d8752 0x1ea17fc08b1cb9) (w 0x2f44151433f8e0a 0x8fc19e863e87d7 0x12b617982f515c6 0x1ea276c88100f5)) (q (w 0x14dc3a8452f8b16 0x17a62f48bd08abf 0xa9a2f9c2231285 0x2822153c63319be) (w 0x83c10684f90a22 0x17d61f7807a89f3 0x17de04a801b04a1 0xa8a306c0790371)))) (q (q (q (w 0x91c1e846338532 0x117c151424784a6 0xf462db807a84a7 0x12c03d463f8b2e) (w 0x1ac6261807a8d43 0x106a35cc01f00f5 0x98235fced51d7a 0x4dc28c46c380fe)) (q (w 0xc8c0dc413786d6 0x59c28981da8647 0x12c3af41db8156 0x76c13a46d78a8a) (w 0x13d44ab877d04ee 0x3c002811b0dae 0x1ea0edcea71dde 0x29540ed46d79c02))) (q (q (w 0x5941fd88d50f82 0x2c5c1018ae11d4e 0x2fa4151809b0202 0x14400880430236) (w 0x1cdc0a0866a83b7 0x1b41c380648283 0x46c0ed811680cb 0x10c09e41db8136)) (q (w 0x10e04d81db0436 0x39d453c864f03b9 0x1954021811b0ed2 0x10f473a41db90a2) (w 0x368c32a81db0612 0x203418441db8086 0x86e0218e751b46 0xf242c580d30349))))))) (q (q (q (q (q (q (w 0x114151854503b6 0xbc03380471d1a 0x6c08d8da303ba 0xfee0218a791cea) (w 0x69402182d11b45 0x3a342a283fb01f6 0x19c02280470546 0x7741e4802f0b16)) (q (w 0x368c10d81db0236 0x10c73a8a790036 0x66c0e9816683b7 0x238207dc06f01f6) (w 0xb40dc8167064a 0x1f3c033402d805e 0x2c405b8079005a 0x25400d81db0bee))) (q (q (w 0x46c73a8da314f2 0x46c53b41db8086 0x10c73a804314f2 0xc960218e748437) (w 0x2dc05880790059 0x25453c801b0bee 0x10c08d821b064a 0x25400d86be805b)) (q (w 0x46c016813301ea 0x3ec50c402d8086 0x1bc10b87cb01ba 0xbc08d8067008a) (w 0x1ea07aca791b46 0x16447a38e9108a2 0x29540b280f509ea 0xf2404a81db15c2)))) (q (q (q (w 0xa8c2a2806f03fa 0x19c0238e8d008a 0x774017811b0036 0x10c0168a791b46) (w 0x29e2016c0431cea 0x6c73a402f8086 0x1332017c043005e 0x19e0fc81fb0336)) (q (w 0x118428982770525 0x342c0e9806f8b9a 0xe1403280670336 0x107c0dc8165002e) (w 0x133c4068a410f9e 0x17dc05b80b100f2 0x368c017802d0236 0x10c73a809514f2))) (q (q (w 0xa8c31386308163 0x65c1a08c4509d6 0x59c06e82910336 0x2ec15d824f05a2) (w 0x317411380f701fe 0x368c1d2811b0156 0x7741c384cf05a6 0x2c40168a790876)) (q (w 0x1ea055c0431cea 0x31140db851f113a 0x255c27a859114f2 0x6206ec3c91cea) (w 0x20c06e805b032a 0xf5c4ab834d059a 0xb4416a837902ce 0xe1c26780ed0b8a))))) (q (q (q (q (w 0x2bc03b8a79070a 0x16e73a8da30236 0x12e427187d91d21 0x16c2e6857908c2) (w 0x103c05580af00ee 0x2546d1802f0236 0xf241a482d30846 0x10ec0ee838503b2)) (q (w 0x10c73a80b1005a 0x108c40785cc80b7 0x77416983850792 0x16c210832f1d22) (w 0x10c73a80b1012a 0x189c5f040ab805a 0x59c10a82a3127e 0x293405784f500ee))) (q (q (w 0x29e46d18e750236 0x1a7a03bce9103fa 0x2ac16a8077049e 0x2b842108065065e) (w 0xbc1d2811b00b6 0x10ec26780951b46 0x39d405881dd14f2 0xe7a016c02d0086)) (q (w 0x108c28c402f899e 0x16e4c681b88087 0x19634b81210d69 0x1ea03bc1f10545) (w 0x1d478340ab904e 0x2c602682a2815f 0xcc2db80651b4d 0x6e41b680ea80cb)))) (q (q (q (w 0x3bca06ec383099e 0x1ce477a8efb1786 0x154003811681db 0x3de04a899281eb) (w 0x7a07dc09508a1 0x31ac15140ff8bce 0x4ce0d782a28243 0xa8a0b2cc270545)) (q (w 0x18b403d41af83ee 0x7662ae86b6836f 0xa8a0edc2bf10b1 0x257c36f41f1896a) (w 0xa342c7813b0782 0x7de49b807a8277 0x1ea10bc4c905f9 0x171c151421b9b82))) (q (q (w 0xa1c07f807a844f 0x93e218818881ff 0x396a143cae31d15 0x29454442d38e96) (w 0x10a41e280cd0f0a 0x2960c483f50856 0x129a17ec72700f5 0x5440f443258762)) (q (w 0x1c6c07e415382a6 0xd262ef807a8683 0x1ea1b6c5350e19 0x19c5e843798592) (w 0xe1621585308707 0xd62199c71b0665 0xea432943598426 0x1d743bb878d0f22)))))) (q (q (q (q (q (w 0xe7e21584e0870f 0xa604580290e05 0xfee3d78f4d0eb9 0x9020b9ccdd02e5) (w 0x5ba01dc3ab0076 0x17a41c1416f8b02 0xc2c0c442418302 0x1c621d5c08b0707)) (q (w 0x10c0c4440f9366 0xb7616e8de08087 0x27a2210c4230fc5 0x100c5c84431813e) (w 0xd543348a7a8877 0x28cc4308301060e 0x163c4d943078652 0xd547888882887b))) (q (q (w 0x118619488610742 0x1e5a25ac58b0bc5 0x4e420444b98a72 0x4e61e2842b0ace) (w 0x180a204c09f0481 0x1ec3168181013e 0x70425644c98a6e 0x8246aa8c4b03ca)) (q (w 0x17942c586e10752 0x132415185450082 0x27c5e841c189a6 0x1b7416e854b04f2) (w 0x4e40c444cd8302 0x1d7416984af099a 0x70436e86330dba 0x25c0c086028273)))) (q (q (q (w 0x255453182a30312 0x1ddc1d48ae30972 0x4e601881390ea2 0x15520e0c3ef0689) (w 0xfcc2d4434587de 0xf5e0a4841b07ae 0xbd21a2c0310689 0xf5c33184cd8422)) (q (w 0x108c03f857106a6 0x1a0415d85270312 0x181420e854b04be 0x1c0c5f182230be6) (w 0xfbc08083450eba 0xc409c81c1019a 0x7042af807a8383 0x4e6018813907de))) (q (q (w 0x70610883b30675 0xd1621185190e35 0x152c13c8b3d0385 0xc4394858b068a) (w 0x196433841c38272 0x13420443538846 0x184c237851087af 0x82425383b119b6)) (q (w 0x138604f836a8813 0x6a420482bd0b11 0x138401b8ce905ea 0xd4c1eb82a30412) (w 0x2d44211849f0a06 0x18b437087770a32 0x4e426985d70b16 0x14e412941a98386))))) (q (q (q (q (w 0x14640c444099366 0x13862a584230856 0x6a40e184090271 0x10260d485d88387) (w 0x229c0fc81b10c3d 0x4b2288c18100a6 0x62412083f500fe 0xa8c28883d7009a)) (q (w 0x70c20485390bbe 0x152a0d4c1390352 0x108c4d981c387be 0x4e4018824f0a32) (w 0x70a127c1a907de 0x88c1f04345868a 0xf5c13f82f487af 0x84417982bf057a))) (q (q (w 0x2f2405243d789a6 0x6241e28d490ace 0x1c4c11183ef0062 0xca44718420814b) (w 0x19c402680a50a32 0x1e14370871307ae 0x14e4151853309a6 0x6a41f78345049e)) (q (w 0x2662052c0310272 0x156c07283b30a32 0x10c2a543d78506 0x133432e841d0087) (w 0x2ca1ebc3ef07ae 0x1fc267869500f2 0xf142be8c81113e 0x39409b818910ea)))) (q (q (q (w 0x33413c828315ee 0x39403f847a80f3 0x152a059c51906d6 0x1e405981890856) (w 0xd1405283d7009a 0xc412785390546 0x1e60d483ef0272 0x1c1c20e82830085)) (q (w 0x4e401880790eee 0x10e09781a907de 0xc403cc5e30e59 0x2ce1a789b2814b) (w 0x146209cc037026d 0x1ce417f818908d6 0x17cc33e89b30a66 0x1c5439880b30dfe))) (q (q (w 0xd3c3af40a5814a 0x10c29d8031066a 0xb472e81888167 0x62405984f50116) (w 0x1cf429d80a5005a 0x1a8a021c0430e62 0x2965e888710cb6 0xa8c03d80831a6d)) (q (w 0x12dc1ce40838bca 0x1ca45e888710d46 0x25c17140b38302 0xea425c82a30166) (w 0x2ce38c872910f6 0x6a61d484ad0ab1 0x6a45b585c10b3d 0x11c42c482bf057a)))))))) (q (q (q (q (q (q (q (w 0x175c269885b0fc6 0xa8a127c3a904b2 0x93c3ae42418482 0x2b8a127c7850dc2) (w 0x163c0c482e39cda 0x21c217fc0b3049e 0x34dc201809f0cb6 0x56423784a0866b)) (q (w 0xec42d1828b19b6 0xa8c25c8c6b075e 0x162415f82bd066a 0x62417f86d50ea6) (w 0x2ce059824f0b1e 0x1e441708af115a9 0x173c3f184230616 0x21ac1d48dd1104a))) (q (q (w 0xbc47a584aa849f 0x11c42d184350676 0x175c42d87e308de 0x93c2c887090d9e) (w 0x2cc4358dd10752 0x93e2018d368167 0x292170ca6315c5 0x93c0c082e1012e)) (q (w 0x36ec78984b90546 0x2cc3a887771be2 0x37241f88f00812f 0x227412782a3014b) (w 0x25c08083a90106 0x25c29b89b30a6e 0x2ce12782a28107 0x26cc170c5391e1a)))) (q (q (q (w 0x20e04b80830e32 0x25542118b310311 0x3c4c3bb875115c6 0xeac02c40838106) (w 0x178c19ac89d05ff 0x10c39486fd07be 0x20c04b85371366 0xc2c786436b8086)) (q (w 0x1c0c20e8189081e 0x25c1b5875d1c2a 0x1ea1b5c0430106 0x1ddc3838283066a) (w 0x25c041836b0abe 0x24841d040838086 0xa8c3cb83a50766 0xca427184031d62))) (q (q (w 0x175c394887b0a32 0x69c29181ec812f 0xafc15e85690c26 0x964269858918d6) (w 0x1b8412782a30412 0x20c04b85d70f0a 0x2d440c443358086 0x10c20183350b1e)) (q (w 0x15a463543358106 0x3ac415188ff0412 0x134c2c482bf057a 0x175c370878504b2) (w 0xcd40218083012e 0xa8c1d28a8c86d7 0x163c0c48eb1060e 0x10c04b833506d6))))) (q (q (q (q (w 0x11c33340978106 0x1e5c1d283b30742 0x138c2018eb10546 0x1ddc6f885190652) (w 0x20c02185d7012e 0xc1e78e82a2812f 0xc1a19ac021049e 0x8402183351d62)) (q (w 0x108204bc0970106 0x209428c8461074a 0x25c0418dd11b76 0xf7c17f8344860f) (w 0x25c04187290dfa 0xa8a17fc043060e 0x26cc29c833594ea 0x100c04182ff060e))) (q (q (w 0x1342ad42ff8086 0xd163f1812d0766 0xde21b5c8750a95 0xe7617f889d060e) (w 0x1e441d7c5331365 0xa0c5d189b28763 0x1464211854b078b 0xf1420e836a87af)) (q (w 0x20c1d883d70312 0xbfc44e8307012e 0xfd42ea42ff873a 0xa0c2018b510312) (w 0x22741a4436b8eee 0xc1c17f870706d6 0x20e0218083012e 0x39ac2c783830e71)))) (q (q (q (w 0x134c12c803900f6 0x14dc38a8e890e62 0x25c44a83e8812f 0x1cf4021872d0a6e) (w 0xdc5c740978106 0x108c2018739054a 0x134c28c832916a2 0x622152c03904b2)) (q (w 0x10c1a782a5087a 0x20c39e87150e62 0xd1410b42a5812e 0x62429c842b0546) (w 0x100c1d58b511366 0x1cf438a87310086 0xa9444a86ff012e 0xebc39c40438106))) (q (q (w 0x1c5415288950086 0x23ca021c0830e62 0x4bc02140838302 0x29cc306812a812f) (w 0x4ae20a84030f2a 0x1cf42c78e8900f1 0x10c0168189012e 0x13d403a891e80f3)) (q (w 0x1cf42c78e890732 0x10c0168189012e 0x139c39c407980f2 0x1cf42c78079042f) (w 0xb40c480971d12 0x12d439440438086 0x25e091871900f3 0x216c3f184350a51)))))) (q (q (q (q (q (w 0x101417a82c316d6 0x1e401986970247 0x1c7c04b86fd07be 0x1c641d487290da2) (w 0x25e29b81a880f3 0x162437084d3057e 0x82426482a28353 0x16dc25a85b70352)) (q (w 0xfbc2f141a980f2 0x6a603c85b70352 0xa5e14682970d01 0x1d7421582dd0311) (w 0xa9414b854a854b 0xa5e36e875d0302 0x5ba152c5b70531 0x1014106820f057a))) (q (q (w 0x1c0c5f1822305ea 0x1b7415282a3052e 0x6a43a986d50eba 0x1e603c85b709a6) (w 0x3d6a0b7c2d30545 0x37240d4c2090946 0xafe29b83a90202 0x734161c71b094d)) (q (w 0xea415f82a3049e 0x73603c84030086 0x14e402083a90351 0x1e4201824f0546) (w 0x76e0ed80968353 0x18ec2fc82bd1add 0x76c27c820d041e 0x178c3f1885b084a)))) (q (q (q (w 0x1e1437087130752 0xb4e699850309a6 0x10ac4128b650251 0x10c201824d0312) (w 0x9340c4882505a6 0x62401480430806 0x100c02181a9049a 0x1ea0d4c1cd00f2)) (q (w 0x7361858dd305c2 0xc4c0a481850255 0xa8c170829f0a4e 0x162420189f1049e) (w 0x6a40218719039a 0x4ec340424f80f2 0x62421581cd049e 0x1e40d4875d0616))) (q (q (w 0x62421585d48277 0x4ec4358be3049a 0x1e420181a90eba 0x33145b640798086) (w 0x6a60c4813b8856 0xd9428c8f2510c1 0x18b422f8632839b 0x1e40108043039a)) (q (w 0x39945508632849f 0x62214fc3ef06ca 0x12e415142d39e9a 0xd945b683a51542) (w 0x10c03c824f053e 0x100c53a8df6849f 0x1e60218079049e 0x1872127c5e50e59))))) (q (q (q (q (w 0x1e439685371b4e 0x23e41858540853f 0x41a14fc29f00f2 0x1e4021829f039a) (w 0x1f8c521864a85bb 0x1bfc0e681890856 0xd9403c873d05ba 0x4a203cc043053e)) (q (w 0xa0c1404129879e 0xa7e09780788503 0xb7618f83b70735 0x1614003801b0b31) (w 0xd9416e83090fea 0x6144f8812a85bb 0x1a146ce42e18806 0x4ac193801302fa))) (q (q (w 0xb8420189f1082a 0x39d408d80430036 0x1e40808a791b46 0x624057859a8257) (w 0x1cf40808065005a 0x10c16e8079053e 0x39d46d1802d0236 0x4ac080807914f2)) (q (w 0x2be297872880f3 0x1ec24f8afb0c59 0x17c2fa807900be 0x8240ed412b80f2) (w 0x1b843ae8729053f 0x131c50442dd8546 0x3c3409542e1898a 0x2d440db42ff80f2)))) (q (q (q (w 0xc262998790860f 0x127c0958a751189 0x2c3a095c2ff00f2 0x11404142ff83de) (w 0x1ec0c4803b0cca 0x1d741fc82dd05fe 0xf24095804309a6 0xee03c8dbd0202)) (q (w 0x2dea16ec1ef0861 0xa8c47f818b006e 0xee03c803b1d62 0xc0419780731481) (w 0x30b40f7876513a2 0x1d742f1875d104a 0x4041e4812b0086 0x1ce01d80791b7a))) (q (q (w 0x108c3f18851090d 0xc06412818b8a32 0xec039830900f6 0x1e408083c91b7a) (w 0xa8a01dc0430256 0xbfc02140738106 0x36dc03d40838256 0x10ac1a3807a8613)) (q (w 0x3c3417f81890b1e 0xec09580790086 0x21bc35442ff825e 0x87c03f825e8627) (w 0x7160e2801f08a2 0x712140c08b0501 0x7160a785910506 0x624412828107d9))))))) (q (q (w 0xec0958043038a 0x71603c8f0d05fe 0xb740c4858f0a9d 0x166c0c442dd8086) (w 0xb7475888c485ff 0xec09581c500f2 0x20942c8814e85bb 0xffc1258230863f)) (q (w 0x14c66288cc8497 0xc7c03c8360864f 0xec021812b05ba 0xa0419388c48653) (w 0x62c0c4842b0652 0xb7418f81c500f2 0x4bc021812b0076 0x77))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102815008677952),(1,218255339962378),(3,14161666199),(5,1277980),(14,118205755318287),(15,15704932475),(16,13893034107),(17,128654806835287),(18,6899870500373311791134),(19,737845512785097024938428432422),(20,581898014753630906328421752855),(22,1761313),(23,954876934013198478),(24,14630740083),(25,102265118482547),(28,127005874454574),(29,127006075789343),(37,7986405406),(43,129202213765184),(44,69820004526785198222139414),(45,968390482211733654),(46,819741996754403358),(47,15704481907),(48,66498631664601462463430801),(50,837756400364838945),(51,833264898855452814),(53,62870636585529175610343564),(55,39216688530718176048950521532924608662),(56,164716273731138326809206290220923505311769),(57,8634116660276856209454),(58,129208119320609),(59,792727004046802990),(60,129208119935007),(61,8188248174),(65,1040449723906318367),(66,1058472920455176306),(68,977394932284088435),(75,297136439951769763032865194016),(82,2297229951784391287302648035117810616753315871),(83,102265185058849),(84,113810125037601),(85,126456052007022),(87,837736608618627130),(88,113809185431598),(89,1058472918306930734),(90,932347938948333688),(97,981886983817388059),(98,5755866086190589935675),(101,10671218721),(110,8154442783510117359761),(111,981886975428763675),(112,3246919721187310542873),(113,247615815549269652104945049626),(114,119309226369078),(115,118211728760977),(116,102816082419832),(117,995415378846400626),(118,15704342561),(119,121508115734677),(120,128657491681403),(121,117661637238967),(122,950373332574011551),(123,118211594543257),(125,1040449721691234418),(126,927843783725760544),(127,70726625091006877292240918),(130,67077591982135),(131,117661637206080),(132,14563270688),(133,120404644347993),(134,56523849661852645966741518),(135,720663361889706129),(142,118211392823446),(143,1067469673812541582),(144,95661874151456),(145,20106601875297271141225111148638232605),(146,544983389036609567),(147,102816619053134),(148,71032915284526946693070962),(150,62567150571847133683777558),(152,128655343706176),(153,102815948431406),(154,544992184458731567),(155,1040449725315358862),(156,1040449725315358735),(157,8670956116769457758240),(158,10201727009),(160,126453501706273),(165,119858982183022),(167,986406528108871734),(169,60476293931022),(170,531454995753885718),(171,194621209395299),(172,14905419600110310195234),(175,837770147749912691),(177,972895730905170071),(178,842268248410013742),(179,12081004712),(181,53199193202680189032800401),(183,8523413677836461826094),(184,252569993152190513141984321570),(185,927828390495649822),(187,1040428282691272873),(189,66528238952504),(196,1753174),(197,69823546725036846611693599),(199,1035945568885145632),(208,10200817688),(209,1908873),(210,837755850273480814),(212,8670956120623520096288),(213,126458467835994),(214,10994736881380184383498),(215,1058448728111824942),(219,117655932395630),(220,14228750536),(222,47834125041696),(224,544996032413696017),(225,460568705240490955013957828640),(227,299613529841761504478550949960),(229,544750443698991235197847158899),(230,8671010166568365187104),(231,124807254859944),(232,927844339320504431),(234,1049447575969775758),(236,819742003801514048),(237,297136439951769769080447582240),(238,119311441690777),(241,1058472919314014322),(242,495422350444281870),(243,495422350444249102),(244,495421800352890894),(245,118210050777247),(246,1062978720179241074),(247,120410953375858),(248,15503999022),(250,14832853192),(251,981886981402181742),(255,117269494144196338226946082),(257,118211191816345),(259,127006882013353),(261,1040451924875460722),(267,128651048697920),(268,968374535870193809),(269,1053962167626154094),(274,4353949545591721869331),(275,8670811923511693918240),(277,100617462112370),(278,102816485367922),(279,102816619585650),(281,100067639189619),(282,1058466322848489614),(284,113255603765280),(285,927789357363478560),(286,8080619720684972802062),(288,1040432129304018990),(289,1058472918575866001),(290,83568991150113),(291,115461137539186),(292,102816485294234),(293,604181238061297200779742331059),(294,8338914727845095194738),(295,927808601366986799),(296,7969808679346279465096),(297,15503843374),(298,102816619552927),(299,128650981564526),(302,531455546046693414),(303,531455546046693398),(304,531455546046595094),(305,531454995955236886),(306,63229301317719),(307,69822365953252905672663086),(308,8634062633025789968498),(309,6899906540717217112215),(310,16443154546),(311,37178933583186820344504342),(313,70428452365695938834120819),(318,123617129618052973334986786),(322,15503999159),(323,7600896295526709526560),(330,977397681265098894),(331,38385637015236807501523521726612774944),(332,8188248111),(335,297136439951769769080380473376),(337,1425454),(338,64878904041519),(339,3570137406133145780789373523345434),(341,66196436751851298201272351),(342,8634112174265387573287),(347,8043708259925788049435),(351,4766925868022441796280789489803295),(353,963872580207853600),(355,15436013623),(356,128655343607866),(358,134155586650226),(359,101717107900569),(361,117655865098272),(364,4766908537160655304012883466387487),(365,69823841746828046554751146),(367,7748564840751192498286),(368,827471),(369,1040449723704139808),(370,69823841881953629843873951),(371,7933050324479871901849),(372,134155586912370),(373,118211594543287),(375,71032915284523648158122098),(376,35738154893344),(377,35738154827808),(378,35737886392352),(379,112711351361651),(380,87421510402193),(381,6174547985),(382,6862900429039982198814),(383,117655932444782),(384,571994494476241355027238879263),(386,837769590141739040),(387,8523413689377240277102),(388,8634004070281809608782),(389,129208120172658),(390,118211392749710),(392,91268995096625),(393,70727916309024102689472544),(395,160631556181250642002593194041945920995400),(396,1053962170176331806),(397,8670956117324985655441),(401,1040449725651321031),(402,5906178080),(405,977399330868158510),(408,1053942375476756512),(409,2386432926430651732918321603446711877491752991),(410,127008761307182),(412,6641625099887354978334),(413,4464607505781549826080),(415,1035945574254198894),(416,963883582437670944),(417,100066161795102),(421,118211392954527),(422,66497783087353573571510412),(423,12281831488),(424,545000433010794552),(425,119306676273184),(427,6752305564330484818070),(428,129204361732241),(429,304560755936689072120994717718),(430,113261912195126),(436,62264107392649688668102687),(438,126456051916854),(439,4501501008774590767181),(441,67077927714871),(442,269902968788146322503121567778),(443,12215115830),(444,1053944575574327354),(445,113813212414094),(446,121510666289355),(447,4353683833213707083801),(448,111611974221965),(450,4464625532826792157216),(451,8634112174270958207063),(452,1058467422225785007),(453,1058466322915647630),(454,549504033107746863),(456,18279035125076699032666660217813532742),(457,495439944778072078),(458,495439944778039310),(459,6715006701082532904991),(460,13893034017),(463,8043483056852192387104),(467,66525755678752),(474,128658296488054),(477,1058466323385409711),(478,4464575984431777832985),(481,8117414156033902870561),(483,36574064727903100299640849),(484,10604183585),(486,118211795902578),(487,120410819158130),(488,64878904459323),(490,117661972979827),(492,986402131404865678),(493,851283145856974962),(495,102266795671609),(499,47834124771353),(500,981886981267898432),(501,1040432681274490926),(502,117661570089014),(503,12214788211),(506,119852807954519),(507,37178527646717615081259022),(509,113255872389152),(510,4538308913684407386126),(513,129208120270962),(514,544971293066715168),(515,842273747042017394),(517,1058472919313989746),(518,531472590289027094),(520,986400482003206258),(521,120410617757896),(522,1058472920589369458),(523,842273747646120104),(524,8670902055984361103424),(526,4501550537373160759328),(531,126454038265912),(534,128656685875318),(535,1035927980457787422),(540,297135835857889432578000748568),(541,1058472919918108786),(544,83567246057496),(545,819754099772031030),(546,127005338452127),(548,127005405601937),(550,1017933926738837618),(552,1040449721489907826),(553,1053962169773678616),(554,1040449723436286066),(555,842274297670369447),(556,569514684466311547505743290383),(557,50029926785041),(558,126452025442351),(562,126456052006959),(569,1058466323318284403),(570,70730204155713530868023338),(575,842274297670369430),(577,986406526230118514),(580,1053962171786944566),(581,995414279334756552),(582,222653386473482),(583,837770147750133875),(584,8670811988390866919538),(585,986399382491603098),(586,581898015011997952938223976562),(587,819738700904136727),(588,7600878292668978028559),(589,463918595744325646),(590,7600743148397011525664),(591,15705333875),(594,8080642294766793973914),(595,5906235424),(596,6174670880),(597,1837523629186318408),(600,134705409581170),(601,11053922031468704976763639736124109587891098009634),(603,124808731189362),(604,544979539739402272),(605,15705358563),(606,15436898419),(607,16443416690),(608,117659958984814),(609,128658297176175),(613,6936818041063652671602),(614,35737886261265),(615,116562259992721),(616,1058466322848104590),(618,35969601881146179354746894),(619,8523332624587973640208),(620,544983387358937113),(622,71032288036674493754171456),(623,7933018782787859325073),(624,571990864562561298478777434144),(627,8188248171),(628,18278913334047361019040247772334014482),(630,927828392845164574),(633,33249481911539516882378766),(634,12214255649),(635,10469965857),(638,1058466323519627468),(639,544992185599664183),(640,15638003880),(642,981902930159788147),(643,14351814606019314769930),(645,963801110274261023),(646,8670956118424497504398),(647,1053962171786838080),(649,134704335839346),(650,117655731068992),(651,8043613682685285965914),(652,127008090284239),(664,4464625532826792165408),(669,7986896960),(670,481935193277063182),(672,117653113405472),(675,129205167054999),(677,4501537027124034469920),(678,819738699427610656),(679,113811735363694),(685,100065222270992),(689,127005875183673),(690,842273746773524594),(693,124259244089458),(694,1058473471284658290),(695,968391028410359922),(697,986407080079966322),(698,968376186748395635),(699,83571004612672),(701,113811735838895),(702,517963990832963606),(703,11677851755),(705,1040433780786192499),(707,463043376429959936050941132831),(716,7859263322892843270280),(717,67078330368087),(720,4464648038178196160544),(722,12215058489),(726,36574064727903100299771936),(728,102816686727282),(730,1058466323385409650),(735,118211392954518),(745,66194370752548790237134870),(746,4464643538976615366688),(748,119854687215726),(749,8188248167),(750,986405979695562867),(752,127558852731046),(755,806209208243904534),(757,7785057471694914379807),(758,59378930032657),(759,544983388365709337),(760,544992185599778838),(762,100063746351214),(765,14647165183078376472610),(766,128657491189793),(767,129206173704365),(768,14610375311811408511034),(770,517946946456313882),(771,1035947773545898086),(772,63777552130987108726210591),(775,128657491943547),(776,70729835076710823032373384),(777,2434161531891603756653941711274018),(778,69520835506141545387188306),(779,9039972078437486870642),(780,43985767284750),(781,100615985537169),(784,3252579),(785,292764215503224857),(786,70730203781850436070662176),(787,8486213886632345853985),(788,126452025417838),(789,113811266068649),(790,14362271859),(791,86864707313694),(794,5302206478),(795,128650780237934),(796,963870386419859479),(798,297137347494842347175700660264),(799,63229301055543),(800,1053968764561678383),(801,96217939001497),(802,990912328974418034),(804,67077927714919),(805,396364600662482975),(806,66527366152217),(808,66527366406200),(810,120411020517490),(811,1099002568590942322),(812,5905842193),(823,67078330368103),(825,113810125045913),(827,846779546565165170),(831,87971601784878),(833,842274297670320242),(835,126458199490670),(836,1017928976990388338),(837,544992185129902127),(838,986407080079573106),(840,101709188038688),(841,124257364779122),(844,837734409595371584),(845,1017933376915914866),(846,1058472919582457970),(848,67077591719966),(849,127008761127078),(850,118211393020046),(853,126458199466099),(856,1053968770467315830),(860,128654806794350),(865,680108418677530662),(868,15436013683),(870,1053944577856069660),(875,1035930177064779834),(878,113257684557902),(892,118211795632242),(898,126458199982199),(909,117660227149882),(915,837756400364838942),(941,963872583094001753),(943,67078129041455),(944,120409074057373),(947,15435948096),(948,990912328974811250),(958,55315034689386229911437448),(960,1058448729051603058),(961,842273747041992818),(964,12148154512),(967,8634062632476034154611),(970,1058473471284396146),(971,4464607505781549817888),(972,9664659489),(973,5302206534),(974,15436726383),(976,126453501706321),(977,113813011112078),(978,127008090284185),(980,118761685925959),(981,100617260753049),(982,360331405596942367),(983,6174662688),(984,15436464239),(985,544992735355478071),(987,1058455326389821582),(988,126454038577241),(989,842273745968218226),(990,842273197286178931),(991,1058459725644292241),(994,86871082934302),(995,109413957820530),(997,102816619290738),(999,14497276047),(1001,463901001410535466),(1005,842273197487636595),(1009,48383880593439),(1010,102265050841121),(1011,70126220681052069856403487),(1012,6161744005855139651682),(1013,128107132076235),(1014,101167352111254),(1016,534855082600846817327569305679),(1017,8523287577596651708530),(1018,1058466873409683663),(1019,355825057190502431),(1022,1035941172248150064),(1025,13960339658),(1026,109412145684622),(1027,1058448728514674830),(1029,74055414373065701268734066),(1030,14430052505),(1035,119859250684011),(1036,1062978719843836079),(1037,126458199482487),(1038,127007553347743),(1039,15436791927),(1042,14362787959),(1043,15436529783),(1046,481917598943272974),(1047,968391028141899890),(1049,8043744274978979127376),(1051,119854485848128),(1053,968374535870169230),(1054,35737282363430),(1056,545000433010802744),(1057,66527366414392),(1058,35738154819616),(1061,292766964349403167),(1062,8338910223695779127410),(1063,968361891486441614),(1064,120410952818802),(1065,932341340871843994),(1067,15503999127),(1068,292766965087731744),(1070,15638077608),(1071,8043618185731868467257),(1073,120410416455834),(1074,932356186829086879),(1075,120410080534685),(1076,4021854109070092787757),(1077,113261912449102),(1078,7932924208287813410846),(1079,292766415130460189),(1082,117659958714422),(1083,932341891634380959),(1086,117658348347422),(1087,14362542169),(1088,113260301770782),(1091,986391133402873998),(1092,981870486042968096),(1094,396364601467789343),(1095,1062978718233223343),(1096,932341340804694166),(1098,12214788160),(1099,10470228001),(1100,126454307012641),(1101,968388282987126926),(1102,128657491705979),(1105,8043618185727237677083),(1109,8486340029205837258813),(1113,292764765326147615),(1114,126456320352314),(1118,569514684466311551904930717738),(1119,4058499894839288782862),(1121,8486340030308973068315),(1122,15704899695),(1123,824246703410585742),(1126,127007553347726),(1130,968376734893449369),(1135,118211393175694),(1138,102816753819802),(1141,128649974456375),(1148,13825089600),(1149,83567246254135),(1150,517972787932512298),(1152,66527366144025),(1153,4058499894839557218318),(1154,15503999119),(1158,977382834770772112),(1162,113810192195734),(1163,1058466322848465038),(1165,1058470171944542378),(1166,4353683833213707083798),(1172,1058448728581857422),(1175,968388282987135121),(1176,87421443186721),(1177,3947959048583220944910),(1179,119859250684024),(1183,463901001410535438),(1186,118211460325521),(1189,96218677321870),(1190,963836846080000032),(1194,66526292607008),(1195,12282306713),(1196,35738087563281),(1200,1058466323049865370),(1207,10201014327),(1209,972895730905194646),(1210,986375740105891982),(1213,968389380955103382),(1217,936862535503962271),(1218,114363102478503),(1221,711652308370792478),(1222,118211594494102),(1224,747680009636225049),(1228,117655864999968),(1229,569489294552019764384471973930),(1232,1053968764360220736),(1233,66527702081584),(1234,97314161885264),(1240,292764215570325529),(1245,129207314784410),(1248,62266542601553249636319264),(1249,553978492321464352),(1250,1058466322915647686),(1252,128655411290235),(1257,8375353294700285845542),(1259,15638143153),(1265,990912328102273183),(1266,531472589483401241),(1269,549504031027224607),(1271,4464503914743112024095),(1272,129207784661197),(1273,129207784562893),(1276,788217356233130129),(1277,111611974123661),(1283,986376289995956366),(1284,7248609359),(1292,12349530255),(1293,128657491189824),(1297,15571149026),(1299,100616052662417),(1302,8375664079363223412878),(1303,4464643547774251884569),(1306,1053962173465026702),(1309,121510666248348),(1319,8634058125026035843231),(1325,1058472916629209118),(1326,1058432781971808286),(1330,79170743304224),(1332,112434565867713786131447860),(1336,534854176828936409132123234440),(1337,127008761258150),(1340,10604380193),(1342,1058466873409683661),(1347,56630687948874),(1350,4464648038178196152352),(1351,10738720922),(1352,102815075917981),(1354,113261912137782),(1355,113810192195737),(1363,128104850071694),(1365,14563278880),(1366,57179973885999),(1373,995409330659524750),(1379,297137346941367964621597106216),(1381,59378997256240),(1385,8633859946850014077069),(1388,113255872200736),(1389,120960976576587),(1392,14430126223),(1393,5906227232),(1395,972895730301067417),(1396,127008090284191),(1397,124806650757288),(1402,98967590600768),(1404,824258249557745814),(1410,896281202939060246),(1411,130305953980587),(1418,127008022716505),(1421,127008761110687),(1426,127558852731055),(1427,87971601793039),(1431,11812593815),(1432,127008090284215),(1438,127005942538393),(1446,788217356501598353),(1448,127008761372879),(1453,1058470170803519662),(1455,972886933268275348),(1459,1062970472500002995),(1460,1058448728716075162),(1461,15089887047994768236578),(1462,129207314809039),(1464,127007553347729),(1465,113810125045910),(1466,118761685901495),(1470,544992185129762863),(1471,120409073991837),(1473,14564376781),(1480,127008761307319),(1481,127558852665527),(1486,12214255646),(1487,113261912383542),(1489,128655075172406),(1492,109413152407694),(1493,936862535235526815),(1496,8670987648019868508330),(1497,8670987648019868377263),(1499,4353895519991332724758),(1502,101709188030496),(1503,11812593834),(1504,3837386685927263756335),(1505,10671562897),(1510,8634058125027579388063),(1511,11031603344631304355874),(1515,495431696293117966),(1517,837765749569536142),(1518,113254932553775),(1520,927828388952268815),(1521,113261912113209),(1523,837768498281513018),(1532,101717040857255),(1536,65894353100627797011456017),(1539,129207784399021),(1541,1058442131310518414),(1553,118209782366383),(1557,644071377401937999),(1562,1053962723422486682),(1563,118209245339802),(1567,19940651254394088964519503546731003938),(1570,96768768680081),(1573,57179973746735),(1581,15638143144),(1584,7600878300365559554063),(1587,4058639516323945988113),(1589,35737886384160),(1590,481939042305957930),(1593,130307833036971),(1602,127008760987814),(1603,66527366225945),(1604,914297800673083418),(1607,8707921672960638042284),(1608,101167352111263),(1612,1035888392803975216),(1614,98967590600824),(1617,113811266068646),(1620,129205167063215),(1629,118209849516198),(1630,113811198918822),(1631,126454441304094),(1635,8375664084311025746090),(1636,15705358447),(1637,102816485359770),(1641,8486430115490425069607),(1642,128658296397871),(1643,35968458011863079559888927),(1646,113260301525022),(1648,128655343706227),(1655,1035927977906790439),(1666,355810761995763743),(1668,128656685785135),(1674,117657945374752),(1679,819740898450939932),(1682,806210858115325990),(1684,289712427268365154106101604386),(1686,127558851551271),(1688,391843957598208031),(1689,531472590087725078),(1690,13825605713),(1691,127008761110703),(1693,127007485976746),(1694,842269349196734606),(1696,968370137823649937),(1698,824254950418817166),(1700,4243161012903638130719),(1701,7305658334849832984718),(1703,544971292731105312),(1707,1053962173397557326),(1709,927820692370874383),(1720,35737886392351),(1723,8117382631936224346265),(1725,69519949783159397037760543),(1729,60478307303456),(1730,128658095661223),(1733,927841584031473721),(1738,292766964349526048),(1739,126454441369630),(1740,7600878256385832640544),(1745,10604478497),(1746,119857237172288),(1747,102262836715584),(1750,126456051982451),(1755,1053955574985613390),(1757,119858982215770),(1758,128655343706232),(1759,1053944577990287390),(1760,128657491189880),(1762,1053968771272630374),(1763,1053944579600900150),(1766,981886983952359454),(1768,102266796171322),(1769,117661569572942),(1773,981886983549706264),(1775,981886985562972214),(1778,102264782659642),(1780,126451958227008),(1781,7932942225992777457819),(1783,86871620321313),(1787,8670987648569691291822),(1790,1053968769125146726),(1792,126456320417850),(1802,981897980947685454),(1804,66527366078481),(1813,927820696128970767),(1814,9664077871),(1815,544971292731113504),(1817,544992736429408312),(1818,120409073909919),(1820,981870490338172944),(1823,1058466322848006215),(1824,837748703783444496),(1826,837753101829955608),(1829,981886983012835344),(1842,102262836756595),(1846,127008022913113),(1848,15436021871),(1850,10604445729),(1851,102264782405665),(1860,119859250683968),(1861,927843786075037774),(1862,113260301500449),(1863,120410617389210),(1864,126454441230369),(1865,981886983952359457),(1867,121510732693532),(1868,824246153520562329),(1869,128658296397888),(1872,1035945575864393792),(1875,10470162465),(1880,1053956124741918895),(1892,118761685901471),(1894,837748699890663473),(1896,1058472920723611790),(1899,128655075237994),(1901,6862481561285260869664),(1906,126457662595150),(1910,119857371365409),(1911,113259361976353),(1914,128653464518689),(1918,837756952133451792),(1920,50582837010463),(1922,10671570977),(1925,15436013632),(1926,15705161839),(1929,119860592590929),(1934,67078128672815),(1945,1035894441325936704),(1956,119311039037584),(1958,66526628208672),(1959,4353823459647710224415),(1961,4538191808547076177934),(1962,37177383831479907757850655),(1966,495455338007896111),(1967,66526292598816),(1969,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c439e808305fd 0xe403c87390a7e 0x4c403d40438076 0x10c44a80790107) (w 0xec39c85330076 0x123c151403b80f2 0xbd40fe82a68087 0x11a2095c0cd0506)) (q (w 0x71605d80c11d2e 0xec140c8b5015d 0xec31442a78062 0x1fc24742dd8062) (w 0x15d40c4842b0afa 0xc4111812a85ff 0xbfc1b681ab0f62 0xb7473881ab0f62))) (q (q (w 0x1ea095c03b054e 0xa9e36482239cca 0x12f40af82bf0545 0xf7c091415f8e32) (w 0xcc34b815f0dfa 0xa9c38c83a9015e 0x2be01d86d10e3e 0x154c32f83a50635)) (q (w 0xd9428d85230382 0x1c8c27880af1bee 0xec09582a7097a 0xe9c21981c6815f) (w 0xb841d48ae30f5e 0x1b241e880ae8247 0xaec03040af8076 0x104c1df83f310b2)))) (q (q (q (w 0x47c0fe80d703ea 0x14c2bd85dd046a 0x27c427e8b7516da 0x18625e83650a36) (w 0xdb420e83bb0311 0x22d43d885d100c2 0x4ac057879d1ce2 0xa8a030c03b0202)) (q (w 0x332431b40af8aea 0xec364806101af 0x4ae738807a80c3 0xed20afceb10545) (w 0x7241ba41c78d92 0xa2c17689a30ab2 0x154a0e4c4f10512 0x18a2153c36f0a4a))) (q (q (w 0xafe030803b1b4e 0x1d9a16ec76700f5 0x18603082bf0076 0x1dc215fc03b0dad) (w 0xafc06687770cde 0x191434340cd8076 0x30405d86ad090a 0x7bc74788c285db)) (q (w 0x1ec05d881b0b1a 0x40406682bf05da 0x1c62066c0610076 0x2512176c0211e02) (w 0x3762b780eb01ba 0x15bc3d780e70e31 0x1c417d867b1c96 0x18417686fd07be))))) (q (q (q (q (w 0x1b4438f80df0b9e 0x24dc061871d089e 0x113c49b82d3019a 0x1ba06fc0cd0e3a) (w 0xa44570852d05aa 0x376c03385170ade 0x308c64382750456 0x3d54151817f013e)) (q (w 0x40401082b701d6 0x181c49b80c3113a 0x1be2de80610076 0x24dc03784051145) (w 0x217c4e1406f8542 0xfd478984a68187 0x6240618021056f 0x37c2de82a100de))) (q (q (w 0xc300406f819a 0x27c12684bb0a06 0x3a3c34b80bf017a 0x2ec22381ef0906) (w 0x3d7c38c40038da2 0x1ca400181890042 0xec03080cd00de 0x2f427f86fc817b)) (q (w 0x1ca439180030312 0x33403780610076 0x191454381888007 0x1ab43ae8355090a) (w 0x30405d878d038a 0x24c34040bd8042 0x2fe13c828d0fda 0xa2c0ac820d10b1)))) (q (q (q (w 0x1b5424682f10512 0x3240858ae30ea6 0x8415080bd018e 0x1bc06680610076) (w 0x347c4e140bd8006 0x22c5db875c8187 0x36f43898365018f 0x2552064c5cf0f1a)) (q (w 0x10ac30a40df952a 0xd94202870e82b3 0xf040c480c902b2 0x121474784690c8a) (w 0x30415080bd0186 0x33403780030b76 0x18401d81010176 0xea408080a48007))) (q (q (w 0x114766406f8e32 0x9e4147806705ea 0x1bc15187ed02fe 0x84643867b0126) (w 0x29638e87290e46 0x14ac5f3826d0b99 0x3ac1ac84df188a 0x3061998188817b)) (q (w 0x392c20282bb017a 0xbd415181fd0422 0x1c7c480806f0cf6 0x29437e889d0e3a) (w 0x1c2037c7230e52 0x1c7c33d8de501c2 0x122a038c7290da2 0x2f60ee80dd1476)))))) (q (q (q (q (q (w 0x30e267889b0371 0xf3425f824b0df1 0x1340ee80bd0186 0x392c090889d0f7e) (w 0x1c7c03880c1099a 0x13637e871d0e52 0x1ba038c64714d1 0x380405283df009a)) (q (w 0x13601d82bf00c2 0x19a037caab0f9d 0x5fc61182750456 0x10426a40a5813e) (w 0x2f63ae82990412 0x1bc05e80a50545 0x2f63ae878d0752 0x2dd41e680e706a5))) (q (q (w 0x3272060c0bd05d6 0x1eac4ab8bdb0456 0x30434340c382fe 0x306030803b0156) (w 0x1be1d4806f0149 0x32610483a90b41 0x324037c06f0545 0x19a064c07b1dca)) (q (w 0x322066c7ed02fe 0x37603080c10076 0x5fc066822b04ed 0xec06e8686819b) (w 0x24ba06ec03b0156 0x2a341d287a11912 0xbac2df83c10546 0x1dc42c6881b013e)))) (q (q (q (w 0x8ac57c40e18b1a 0xec070807a81cf 0x2ac06e80030182 0x3d5403740c18076) (w 0x622037c0211c2a 0x16f4010806f056e 0xf9415e8d2880df 0x13c42d784050b56)) (q (w 0x1b6449b85cf05ea 0x377c42f85bd0eda 0x30401d860700de 0x97a026c061009a) (w 0x1be2e782f1053a 0x25ec21182791085 0x2f2060c1ef0d1a 0x7bc175881f0192))) (q (q (w 0x18401d807b103e 0x2f601d80ab009a 0x1c64064c10b15c5 0x29206ec0210e52) (w 0xd8c20940a590a2 0x20bc406805b01c3 0xa8c7aa849d013e 0x16e01081ef014a)) (q (w 0x3243c683a90935 0x1752052c05b0312 0xa8c05fc10b017e 0x173c052875d1ea6) (w 0x279434740a58042 0x3243c680c3062a 0xdc2e780410546 0x1d742e780be8187))))) (q (q (q (q (w 0x72442c40bf8042 0x2fc151820918d6 0x1d743ab87530daa 0x16c0c480a50186) (w 0x16e06e85bb0042 0x846db80c91b79 0x18405e803b00b6 0x38c356405b809a)) (q (w 0x2b8c2118654814b 0x30e07081dc817f 0xfec69983a90721 0xc547a7864b07ba) (w 0xec3c2878d0e26 0x2f42e7804d088e 0xa47af838f00b6 0x16c1c780bf0312))) (q (q (w 0x3262818061009a 0x1e1423684850149 0x38fc20640a58dc2 0x173c7a982a300a6) (w 0x38fa06ec7f50782 0xf0406e840d006e 0x22c05285cf0fea 0x1c4c3ae85b50312)) (q (w 0x30c34040a58e52 0x1fc040868d131a 0x16d4141871900de 0x1ba061c1ef029e) (w 0x1c0c38c8be30052 0x30c0c4813b00c2 0x2f400180c9014a 0xe030804d00b6)))) (q (q (q (w 0xa610f82830a15 0x36f400f8dc7049a 0x2f402d80030976 0xe030803b009a) (w 0xa8a022c0450545 0xec45a404d8af6 0x10ac096405b8006 0x1a94066818900fe)) (q (w 0x1e742eb87b100a6 0x29629a88aa80df 0x1b6c5b5854900e1 0xbd429a85d70ef2) (w 0xa0c17882bd0506 0xec0308e7106da 0x39c4037805b0006 0xe01d80610006))) (q (q (w 0x1a9202dc5b50351 0x25cc0dc406f80a6 0x3a2416e407183ba 0x2f601d80031e16) (w 0x23e409280bf0311 0x2f439e80610e5a 0x15c24a40c38006 0x62408386088193)) (q (w 0x133c55d87690fea 0x245c1c5830f0192 0x30c02b810106ca 0xec0018f0b00c2) (w 0x3a6c0414061817a 0xec0018f0b00c2 0xec01686868007 0xc0808e9300c3))))))) (q (q (q (q (q (q (w 0x18603080028107 0x1cda05ec12f0005 0x1862061c72d0be2 0x3a8447c80c30206) (w 0x2f439e803b0e5a 0x30e001802d0312 0x15c06484cf0715 0x30c03080650262)) (q (w 0xc0808a790106 0xec05e8767017a 0xee10782f48007 0xea030c3a90e31) (w 0x35140b3403b84fe 0x6142f040839816 0x107c1e58322817b 0x14dc38c40c38836))) (q (q (w 0x30e0ee80c28193 0x3b2066cb830829 0x12146d140dd905a 0x67c3f5806c81c3) (w 0x139464284930036 0x1d72071ca73120a 0x15fc07640eb8a6e 0x41629c81048207)) (q (w 0xc5a083cba90745 0x10d419241218866 0xf0423682d8824b 0x7740b1807082b3) (w 0x27cc2b581b9063a 0x3d402a850c80e3 0xb841c840f586ca 0x10941d487af062a)))) (q (q (q (w 0x379407e41638852 0x2fc0b18188838b 0x83602584ec82c7 0x1544c18235077d) (w 0x260c151420f86ca 0x19ec51787288497 0xa2e11882cc84db 0xa8a0c3c1df030d)) (q (w 0x6d415141b18362 0x5fe0bf82a2836b 0xa8a029c0530545 0x5d415141838306) (w 0x13e02782a282eb 0xa8a0f9c1f30545 0x7ec15141f983f2 0x6060c082a283f7))) (q (q (w 0xa8a147c1df0f61 0x15415140498092 0x85610a82a280ab 0x2312109c2130545) (w 0x2194151429d83be 0xade4a582a28543 0xa8a15ec88f0545 0x77c5ad42bf945a)) (q (w 0xb561a582a285a7 0xa8a16ccbcd0545 0x2efc151417782ee 0xbb65d982a285d7) (w 0xa8a17dc8070545 0x224415142ff9846 0xc6e64882a2862f 0xa8a18ecb2f0545))))) (q (q (q (q (w 0x2a9c151431f9756 0xc9666382a28647 0x323a193cd370545 0x32f4151432983be) (w 0xd1669e82a28667 0xa8a1a3c1df1bed 0xe2415143498996 0xd4e22482a28697)) (q (w 0xa8a1b0c1df15a5 0x2da41514363964a 0xdbe43b82a286d7 0xa8a1bac8530545) (w 0x32a415143839032 0xe466a082a28713 0xa8a135c26b0545 0x24a4151439d9a76))) (q (q (w 0xebe4fc82a28757 0xa8a1d8c6430545 0x9415143b78c56 0xeee20c82a2804b) (w 0xa8a0b5c16b0545 0x1edc15143bf988a 0xce619c82a2878b 0xa8a1e6c4910545)) (q (w 0xd5c15143d7949e 0xf760ef861086af 0xa8a12ac2550545 0x151c15143e19946) (w 0xfc661b82a287cb 0xa8a121c2430545 0x3a415142db85b6 0x2d605a82a281d3)))) (q (q (q (w 0xa8a1fac4450545 0x99c15141eb83d6 0xfe65a682a284cf 0xa8a0e8c1d10545) (w 0x3d4151406780ce 0xbbe0ef82ee81eb 0xa8a081c1df0205 0x41c15140838106)) (q (w 0x77e1ac82a2820f 0xa8a14bc2970545 0x83c151406f80de 0xa8e0168188841f) (w 0x6221acc53505f9 0x195435e43ff8f66 0x373442084230856 0x1b2c16383590bb6))) (q (q (w 0x96400183430d8a 0x18c00b83e086b3 0x83c12582a101ea 0x12f44f98365068e) (w 0xc416382dc81eb 0x92e0188280841f 0x1812140c2c70bb5 0xc5c0a180bb014a)) (q (w 0x6243dc8091109e 0x154140841d0a96 0xb1c125807b051e 0x296141803106b2) (w 0x17640d58a970489 0xb1c10780a50236 0xc4095835901ea 0x2961ac82c701ea)))))) (q (q (q (q (q (w 0x2ee3ce82c70d31 0x13347228bc31c81 0x176c01987e51202 0x2ec14182c70e46) (w 0x1e741ac82c707a2 0x2943ce8223014a 0xe4432f4033858e 0xe446f2826c814b)) (q (w 0xb1c266865f07fe 0x13c412c83df0e2a 0x2ee1ac87230e52 0x3d608d867f1ced) (w 0xc1205dc3590176 0x1ecc151412b84b2 0x1c5427880bb0256 0x3b2205dc7230e52))) (q (q (w 0xe14298872f0846 0x1cdc39983bb0236 0x1ec02d8e888357 0x542cc802e80b7) (w 0xe8c75389310826 0xd9402b88670f46 0x136433e807b1d12 0x5b402d811b0546)) (q (w 0x1cdc39e87670356 0xbe1ac8033058e 0x10742118ec90311 0x181a02dc2830a96) (w 0xb540c4813b09fe 0xd6401782c700f6 0x6ac2e8805a8357 0x16e1ac802f058e)))) (q (q (q (w 0x19fc0d5c13f0881 0xd6402d820f8236 0x353c017405b805e 0x210c44c422380b6) (w 0x181a122c36510ce 0x117414182451086 0x88c15182c70856 0x16e017835900b6)) (q (w 0x1e2440582d70b99 0xf3c0fc84cf023e 0x7d420981b1002e 0xe2c48b8867020e) (w 0x15449b8365046a 0xd6401982c700f6 0x365208fc05b1ce2 0xd9443386ad0582))) (q (q (w 0x6c6104807b126e 0x110408780d103ed 0x46c3cc84f7027e 0x39c408f81b103eb) (w 0xb1c05d802f00b6 0x2f0c532402f86b2 0x1ec33e8e890216 0x1e7416387371202)) (q (w 0x13c00b831080b7 0x624211809b083e 0xa0c20e8e2f0a96 0x133477e867a8177) (w 0x2a08fc723190e 0xfc417880d10582 0x2e278828307fe 0xea401980bf031d))))) (q (q (q (q (w 0x47c005802f0eae 0xbc019805b0506 0xebc725400b86b2 0x19346ed84cd011a) (w 0xb1c05d800b0c0e 0xcc017805b0506 0x23444b400b86b2 0x3a2402b8a07022e)) (q (w 0x83c08d879d00f6 0xbc01982c70016 0x21bc356400b86b2 0x13c05f8d1512ea) (w 0x24dc3ae83a90e7a 0xcc017879d00f6 0x2c39482c706b2 0x19c44ac86ac80b7))) (q (q (w 0x23ec0278bc312ea 0xb1c03d893700b6 0x1cf439483590f3a 0x24da02dc00b005e) (w 0x1ec024844112ea 0x16c3cc84f7027e 0xd64163800b0e7a 0x2532005c02f0f3a)) (q (w 0x1cb403d8e89017e 0x1263ce82c711f2 0x1241418c6b0015 0x4d2024c02f0066) (w 0x1d7a02dc7371d42 0x43a05dc79d058e 0x50444c860701a2 0x110405d84ff0236)))) (q (q (q (w 0xa8c02d8359027e 0xbc0058049005a 0x16e0b18ae28093 0x96423289370b7a) (w 0x1d74394879d0a06 0x12439e81f50f1a 0xb1c017879d0016 0x452005c03306b2)) (q (w 0x564234402f809e 0x1dda019c36512c2 0x94c0054049883a 0xd041e380a48177) (w 0x1c5439481c3038a 0x3902052c0c900c2 0xbd40fe821106a6 0x1c541ef86b5014a))) (q (q (w 0x1e410640a580f2 0x7e2064c5b70016 0x60c027836313ae 0x96405280c915d2) (w 0x2c03c804b0176 0x43e7af872c8193 0xf4405241158e7a 0x1e402582590176)) (q (w 0x1074075411f8016 0x16dc0c48115023e 0x12c05d8259014a 0x296064800b00f2) (w 0x294025807500f5 0x2ee00580790e4e 0x2ec07a80cb0c7d 0x1c9c14c40a5814a)))))))) (q (q (q (q (q (q (q (w 0x4ac05240bb8096 0x29402582a48193 0x326064800b00f2 0x12c3f285390349) (w 0x324052800b00f2 0x3ac06583d081d7 0x1e405280bb0096 0x7c2052c0c90016)) (q (w 0x29400580bb8806 0x100c1a383e88193 0xc2c0c4804b022a 0x2c05280790192) (w 0x322065c0c91a9e 0x2f8a075c73d18d6 0x1d7c49b82ef03b6 0x1cf4370820901d6))) (q (q (w 0x12c26980cb0e52 0x294064853900f2 0x1a72065c2590016 0x118c08840eb9762) (w 0x100c34482d30026 0x27c402b81b914e6 0x46c03c8a5b0252 0x96400584030192)) (q (w 0x288a07ac0cb014a 0xfa2088c4030346 0x14e403c804b01ea 0x59a07ac00b0192) (w 0x9445fc411f832e 0x5a43618129816e 0x32c08d80790096 0x96400580a50222)))) (q (q (q (w 0xca430b828a8257 0x4ac642815d02b6 0x2c05280c90806 0x23405b40c984b2) (w 0x4fc0d080c904f2 0x1e452d80cd01ea 0x444065802d0236 0x1ad2005c00b014a)) (q (w 0x148c30940798006 0x2c6708372814b 0x33842cb83b48193 0x127c19a40cb8016) (w 0x32c0058f0d01eb 0x82419840c98192 0x3e41f983d48197 0x1ea07cc4851d1e))) (q (q (w 0x3384064812b853a 0xde2064c00b0b2e 0x9341ff413f8016 0x3246fe84bb09e2) (w 0x1c9440b8dbd0e2a 0x1620acc2590016 0x36f4064845100fe 0x94c07e40c98016)) (q (w 0xf7c0ac80c90e36 0x9646e88259027e 0x3241048eda8193 0xb9428c40c98e2a) (w 0x3446bb823081fb 0x9642fe801f090a 0x1f9403d811b0016 0x2c16480a71cee))))) (q (q (q (q (w 0x29e06482a30b3a 0x17b401e83ad09e5 0xd0c32840c998ce 0x4fe15186c50792) (w 0x33240acc0030d41 0x3441fc415d8016 0x19b417882c10d9a 0xa0c0768c6b099a)) (q (w 0x36f42dd889d1b7e 0x29c005815d0262 0x94c786415d8006 0x2c095800b02b2) (w 0x5660ae80030096 0xd34118816113f5 0x1214068886707f2 0x7c05385bb0626))) (q (q (w 0x2c0988283113a 0x36fc07680cb04b2 0x5640988dbd0b76 0x29c00582590006) (w 0xc65f82fc8017 0x26402140a78d92 0x10e00580a706ee 0x622053c15f0d65)) (q (w 0x1b2c360806f070a 0xc00586b30d8a 0xd5c19940438086 0xddc04c817f009a) (w 0xfaa021c00b0086 0x138413c898b0126 0x1b2c35b872714ba 0x10c001800b0d66)))) (q (q (q (w 0x32e0058376809b 0x15406580990481 0x17d2026c043009a 0x338424f816f1746) (w 0x136021800b009a 0x2ce059837714b5 0xc021804d014e 0x1cc06580a78016)) (q (w 0x13405980a700aa 0x10e00580030086 0x2c021839909e9 0xc0058b9c8087) (w 0x1adc6cb8f1c809b 0x186c06d40738006 0x3864330809905f2 0x1a1a053c7370e7a))) (q (q (w 0x1cc04c811d051e 0x136021804d0042 0x1acc0108a5d1e39 0x1b2c35b800b0086) (w 0x2dc43e240738006 0x14fc3658797074a 0x13402180730d8e 0x10a039c0030d6e)) (q (w 0x1cc016887d0532 0xc00586b30042 0x1ce21d804c8087 0x2ce00583770085) (w 0x13405985830085 0x752039c0b300e6 0x36145c9832d00a2 0x1cc0598b910132)))))) (q (q (q (q (q (w 0x1cda021c04d0086 0x26c186404d8c92 0x2bc0c4407380a2 0x2c00186b302e6) (w 0x42c25340b38086 0x29741d4807b1b9a 0xc36586bb1102 0x1aca059c0b30086)) (q (w 0x93a065c00b0006 0x2aac59840ed8086 0x3b42c985150e6e 0x1e42db80cb11f2) (w 0xe5203cc0430166 0x1b2a076c1e71a5a 0x1aec085c3a90972 0x10c05980790006))) (q (q (w 0x47600186b680f3 0xea4098cb7d0d95 0x82436280430d76 0x1e408e800314b6) (w 0x39b46cb40798166 0x1b2c4aa818900f6 0x3c3435d8dbf0752 0x32c35d8ae30086)) (q (w 0x1e6001804300f2 0x369c1a780390099 0x19e2026c00b0dfe 0x70421b865d0722) (w 0x2e7c38983ed06ba 0x13403c80430016 0x2cc05781b68167 0x32c3ad82868197)))) (q (q (q (w 0x2be05980af0086 0x17443ce8537052d 0x2cc0268043015e 0x2c1bb8078809b) (w 0x13429c8698815f 0x32e0268f1d0167 0x31ac57185a71895 0x39942db8e8b00c2)) (q (w 0x13405982090196 0x1b8414f40618086 0x162c29d85930e52 0x10c02680610dba) (w 0x18602189c0809b 0x902059c1090fe1 0x8ac03340cb809e 0x264027831b04ee))) (q (q (w 0x134057807902fe 0x53c6ef8464823b 0x30405341598016 0x29e04e87370e7a) (w 0x2740f78bbd12f5 0x57614c811c8183 0x181c49b83a90d15 0x36a0afc0431c2a)) (q (w 0xdc715883b0432 0xea43cb878d09aa 0x3040af815d1dca 0x56429c80a70412) (w 0x10c08e8079009a 0x3060218114814f 0x13c45e18d351559 0x36e3ae849d0eae))))) (q (q (q (q (w 0x10ac43f8bc31c55 0xea418a8395094e 0x30406d83a9031e 0x624021811d0a72) (w 0x2b8a053c079014e 0x306021872d162a 0x2c54a87970e25 0x18206dc0430a72)) (q (w 0x1d743cb8d350432 0x36c10480430a72 0x29c03c811d0182 0x36e37081da80c3) (w 0x1841d487970e52 0x14e403c80c10412 0x18605384d3023a 0x186c7168d5b1265))) (q (q (w 0x1842a040c1818a 0x1c52062c04311f2 0x1bfc021872d0182 0x21d457140c18016) (w 0x10c18441598e06 0x5742018b1a82bb 0x10c29c804d1ba6 0xea4161404d80f2)) (q (w 0x29c03080af009a 0x255406d4079823a 0x62426983a90412 0x18406280af009a) (w 0x13603c811d014e 0x18632f80c90e49 0x1c6203cc0c10e71 0x1cc2030c04300c2)))) (q (q (q (w 0x6ec03b407980f2 0xce40bf816b0106 0x24c00d877d008a 0x189c08d800b09ea) (w 0x39d46d18a7919ba 0xc02186b7009a 0x296c032807a80ef 0x19602680431102)) (q (w 0x22043658dbf0b35 0x13415180430006 0x134016887d00ca 0x289a001c0770006) (w 0x13427a80030236 0x30ac46340658016 0x3bbc09e81411a6a 0x13d4151811b0086))) (q (q (w 0xc032800b009a 0x1e406e806080ef 0x6140088e2d0816 0x34406580370b06) (w 0x14dc74c808f118e 0x10c7778ea7027a 0x2c02684f50236 0xe03280770006)) (q (w 0x174c03f804f0231 0x46c513813c8017 0x13614d80028087 0x1cf46f48a090e59) (w 0xe0c290852306ca 0x18600181b5097a 0x13c40fd81570fd1 0x1cf439b80570c42))))))) (q (q (q (q (q (q (w 0x6d428184470c02 0x2ac0268003104e 0x23e44d2406180c2 0x13c40bf833303e6) (w 0x6d4030873d0e6e 0x2b1c21c40618006 0x155c19b81910b4e 0x28c170847908ee)) (q (w 0x28243cd8ae30f5e 0x2f8c2d28d1f0752 0xd541b28003044e 0x368c1c185230a42) (w 0x1840da84bd16fe 0x6a405a40658006 0x1de00181b50b6a 0x89c03b805b17c5))) (q (q (w 0x140c2238b7f1b46 0x89a02dc003036a 0x368c386878d0506 0x1840da8b7f00b6) (w 0x41a02dc00300ca 0xc0da836500a6 0xe0c29189a280c3 0x2b2a032c003097a)) (q (w 0x7f403287570752 0xbec0f9836501d2 0xe0c0bf85210a46 0xc02d81b5097a) (w 0xf3411783da80cb 0x6d402d80650cee 0x16e030879d0006 0xe940de8121094d)))) (q (q (q (w 0xd5418782a70736 0x266c799812509e2 0x1cf439987371342 0xe3c664805f0e72) (w 0x3a3c5838b6680c3 0xb447b18761090a 0x35a032c00301a6 0xa03bcdad00b6)) (q (w 0x8a400140798f7a 0x28e11680028107 0xa053c2cb0005 0x6d400140af8366) (w 0x31606980028183 0xa064c0d50005 0x33c00140cb855e 0x3461588002819f))) (q (q (w 0xa069c2b50005 0xb4400140d58566 0x36e15c800281af 0xa06ec04d0359) (w 0x4cc0014107845e 0x4861548002823b 0xa092c5650005 0xaf400141338b62)) (q (w 0x55e15f8002827b 0xa0aec2ed0005 0x594001415f85f6 0x5965bf800282c7) (w 0xa0b5c8e50005 0x115c001416f882e 0x5fe341800282e7 0xa013c04d004d))))) (q (q (q (q (w 0x332c001404d88fe 0x65e34980028323 0xa0d0c3250005 0xd2400141a3868a) (w 0x6a61a58002834b 0xa0d6ca910005 0x1e0c00141b191aa 0x6d61b580028367)) (q (w 0xa0ddc9e30005 0x38d400141bd9bd6 0x70e1c180028383 0xa0e2c3890005) (w 0x89c00141af835e 0x76e135800283ab 0xa093c1270005 0x73c00141f58ec2))) (q (q (w 0x7de6038002839f 0xa0fcc3ab0005 0x434001420d8f76 0x83e2c38002821b) (w 0xa108c7cb0005 0x1f6c00142198f8e 0x9601280028447 0xa113c7f30005)) (q (w 0xf1400142299392 0x8b612a80028457 0xa117c84d0005 0xf9400140f381e6) (w 0x90612180028463 0xa121c2db0005 0x3a400142458492 0x9263c0800281d3)))) (q (q (q (w 0xa05ac0b50005 0x7ac00141cb8396 0x92e133800283d7 0xa000c0010005) (w 0x221c001424d880e 0x9567b1800284a3 0x59a001c1d10005 0x58e0b181d1856e)) (q (w 0x3a3c63985130b99 0x35c0fa848510c6 0x170c32241f5818a 0x209c1da42598cae) (w 0x282135c05b04cf 0xc8400c829514e2 0x674208814d0606 0x218c12c82150336))) (q (q (w 0x32c02983b702ea 0x9ac114801f02ce 0x1dc02d84bb03ea 0x32c13440a1823a) (w 0xda43c64175889a 0xefa0cdcd3512aa 0x66c365419d842a 0x67469a89550e26)) (q (w 0x59c0658c350782 0x33240558229003e 0x2840ba8189023a 0x28602d84bb00ee) (w 0x5d62b5832b0ca9 0x4a443f87e3085d 0x68c1d28f49029a 0x4c0e8837b0742)))))) (q (q (q (q (q (w 0xccc0298009002e 0x5d4382807b0452 0x16c25d8cc902ca 0x5ea004c0a100ee) (w 0x2fc3ab875d17c6 0x4e25d86570af2 0x1dc02d8cc9067e 0x1dc00940a18012)) (q (w 0x3d3a009c05b0012 0x1e3418a8a8715b6 0x2f8c1fd8f5f08da 0xd0c1a840bf9a62) (w 0x56405f86c50d96 0x62400f821f0b9e 0x2402d80a10026 0x368c0fa81648013))) (q (q (w 0x4e004807700b6 0x4c00480651b45 0x4c0b28da28027 0x1bc07940098012) (w 0x17c083801e8027 0x1a1a03bc1c700df 0x332403b8107089a 0x16c004806f0976)) (q (w 0x1b2c063878c8013 0x62430a88750856 0x23f43c8405b904e 0x371427f818880ef) (w 0x99c2448a1b0c1e 0x3324413821b0182 0x2aa050c0090182 0xa0c0ea40bf8f3a)))) (q (q (q (w 0x2d4055836d0ece 0x129c2d68c988157 0x2ae05080aa818f 0x4a619980531469) (w 0x2ae41380ab0769 0x7f41d083a5018d 0xccc1758053002e 0x28c0e84017816a)) (q (w 0x1744050801680a7 0x352409f40178156 0x10ac27a82a31dda 0x342055c0b50546) (w 0x35c05881df00a6 0x4a2029cda314f2 0x5c05580530012 0x176200bc0090142))) (q (q (w 0x5c3ce88270012 0x28600b80be80a7 0x1014055cda515b1 0xd9a058c2bb01ae) (w 0x148c09e85cd0352 0x3440fe84b10ffa 0x57406080b1038a 0x110c05180d08163)) (q (w 0x12640d781df039e 0x1c0c1fb80c1006e 0x1e740588a950e0e 0x75435b40b182ba) (w 0x10e2058c0b10686 0x129c045833d08de 0x87c13184db0952 0x7f44d880d11b06))))) (q (q (q (q (w 0x7e41d48169039e 0x1d743bb815f035e 0x3a43c687130e7a 0x209c05887850d96) (w 0x57425780c10f3a 0x14c00b80090142 0xc64307802880a7 0x370400f8a1b0912)) (q (w 0x209c004805300f6 0x92029c0170f3a 0x29e421583150c96 0xa8c1e48e911d1a) (w 0x5e00b805309ea 0x5a012c4bd02b9 0x12f40ae80138026 0x93406c40538012))) (q (q (w 0x2406080530366 0x4c3584053802e 0x2402980f10d92 0xbfc1174013802e) (w 0x14c25d8013020e 0x1e2004c0170012 0x1e32009c0c90182 0x1e40d38f4d00ee)) (q (w 0x1c1aa846708da 0x62402a831707b2 0x240f580130192 0x7ac00980c90f1e) (w 0xdd43c740178012 0x32400980170236 0x45a009c00903d6 0xc7c118821d00c6)))) (q (q (q (w 0x1540eb822b035e 0x3040e1802506de 0x9940244017897a 0x207c0188cc900c2) (w 0xddc1eb81a70312 0x240f58013002e 0xfb420e8114804b 0x5c0188189070e)) (q (w 0x24009802503d6 0x15440282d8804b 0x130c01886868093 0x7ac00b811b0092) (w 0x4e0048013004a 0x3240f583b110fd 0x7ac0c4881f0016 0xba005c0090192))) (q (q (w 0x24064800b0236 0x2c0f588328017 0x3041188915016a 0x154115831f074a) (w 0xdf42e640178012 0x12c4575852d0bfe 0x6bc0e780d10146 0xbac00b815d009e)) (q (w 0x2c00980090182 0x12ec065869a802f 0xb640f58015062e 0x4c005801707ae) (w 0x7ac34340138012 0x2400b80130986 0x3d346008e38804b 0xec40678bc30cfe))))))))) (q (q (q (q (q (q (q (q (w 0x370418a85ef08a6 0x942448d571b8a 0x4c00581eb0312 0x225a005c009002e) (w 0x2c08d81ad0cfe 0x8b4004400b8012 0x8cc06d40098016 0x4e12281628017)) (q (w 0x59a00bc0a30321 0x5ba012c11d033a 0x1ae2017c2150426 0x3d4004404987de) (w 0x156129800880a7 0x6d402a8f0d0091 0x6d478686b88093 0x31b46dd406180aa))) (q (q (w 0x209476b886b04d2 0x171416684af00c2 0x15402480d5036a 0x14a024c0db034e) (w 0x17c029c42d0182 0xc72030c3ef0182 0x18e22a832f040e 0x370203bc8250859)) (q (w 0x62469a807712aa 0x30d40318a7900ef 0x94c0f88025096e 0x48403080a3034a) (w 0x9602480090182 0x60c0f9406180f2 0x2401280d303a6 0x5dc008820680c7)))) (q (q (q (w 0x28c03181670026 0x9400480610092 0x9621187a88027 0x4c065801f00a5) (w 0x316a024c3ef0182 0x195442883630646 0x4c065801f0982 0x2402a80030182)) (q (w 0x11d403d40538092 0x7c0d381f1095e 0xc06080130196 0x14c024800900aa) (w 0x14e0628da28093 0x156024839d0011 0xbac11182070439 0x60c0fd80110482))) (q (q (w 0x10b2030c0090092 0xfbc0248009073a 0x16ba030c06100be 0x53405c85a510fe) (w 0x173403b848501de 0x34425888250176 0x275c0e981d70f9e 0x13ac575829309de)) (q (w 0x440028789040e 0xbac0fd80e9008a 0x4c02a818303e2 0x4e00480610092) (w 0x13ac14989d7016d 0x146f78789040e 0x7ec022800d0022 0x4c08d82eb0306))))) (q (q (q (q (w 0x2862008c0490012 0x7cc06981d30342 0xc9c24f815f0182 0x4e00480110302) (w 0x9d413c8a7905e9 0x7f4017801303b6 0x127c06081f30486 0x4419381810072)) (q (w 0x84403340138012 0xbe0c0817f02d6 0xc0c1e9805305e9 0x89c27582470a02) (w 0x84410c80670622 0x5fc13c82ff005e 0x60401c8013020e 0x1ea008c0090022))) (q (q (w 0x5410340038006 0x13c0f8811902ae 0x44004811d02ce 0x4e008800907ea) (w 0x4c0b0824b002d 0xfd2009c0110012 0x560088009023a 0x32c00f82530005)) (q (w 0x5412580bb07ea 0x7ac41280090026 0xe008822d0022 0x36b4018800988ba) (w 0xb9c5eb81d88023 0xd941e0805b003a 0x17242e5851b08ce 0xa3c0d389bb097a)))) (q (q (q (w 0x260018dad0012 0x26004823301a9 0x62475083970d6d 0x566d6845c8027) (w 0x2400840178006 0x2402f80148013 0x1f4c22c40098006 0x46104883d03ca)) (q (w 0x186200ac8bd0005 0x77420f830f0752 0x247433e818900fe 0x1bfc0b6837f1782) (w 0xe4a017c4f10006 0x24005402b8056 0x2e6a780028013 0x9e0df8bcf004d))) (q (q (w 0xe6110827b04b9 0x982022c0d701f1 0xe471781ff0a0e 0x2f845f187530daa) (w 0x176a01fc03f0082 0x72438940499b5a 0x892027c7090d9e 0x353c39b4053810e)) (q (w 0x79a02ac0030f1a 0x16e001816d0ba2 0x13443968be31ae1 0xc402d80370082) (w 0xc02e800300be 0x62202ac01700aa 0xcc26789c5094a 0xce1b2846908fa)))))) (q (q (q (q (q (w 0x5406e88f90055 0x17ec30580330e5a 0x1b4c39982050402 0x8240018e2d046e) (w 0x13445ee40158006 0x16cc00a80370082 0x5c2e8803100be 0x18bc02a80030012)) (q (w 0x31aa00ac00300aa 0x1bfc015cd95009e 0xce2d985d10006 0x1c3401982090dfd) (w 0x560018017002a 0xce00a80491d21 0xc407081cb1b45 0x46c00480a70066))) (q (q (w 0xd9446f4009802a 0x540b6818e802b 0x240c716804703d2 0x246c5b683a5034e) (w 0x17ac20940158006 0x245c11a8189061e 0xd9400a8037003a 0xc42e88dad097a)) (q (w 0xb14052851c802b 0x8240d3800b04f6 0x1a9c0088c6b108a 0x4a005c0030e6e) (w 0x98c0f385610412 0xc0aa800b02da 0x5406285d11b5a 0x22c25e80170062)))) (q (q (q (w 0x13a2008c0090312 0x82401d803900a6 0x334c3a986d5108a 0xc008804117c2) (w 0x5c00a85d11b5a 0xbc101896e8023 0x1fdc18782090e7a 0x69c290835517ba)) (q (w 0x2c0b681e703d2 0x27c4008801d02a6 0x3142e88dad0006 0x2400b8031002a) (w 0x9c4224009897a 0x2e104803b107a 0x1b0435785030072 0x2e13d800a8023))) (q (q (w 0x150c0b680110d6d 0x36b400180090d8a 0x150c281802a8013 0x1bfc00182090e1a) (w 0xc6d686410012 0xfc0f08e2e8013 0x1042cb872d0eba 0x17c09580028023)) (q (w 0xfbc27340158b2e 0x5600a870f00be 0xa00bc05d0005 0x31ac00140278532) (w 0xc10488b28057 0xbdc065820e805f 0x1e92019c0311376 0xac47d803303ba))))) (q (q (q (q (w 0x36642cb80270006 0x2400a80170006 0x240c0df80968067 0x362c1418209108a) (w 0x624045815518d6 0x165c00484d30066 0xce0018539002e 0x20433e81090f49)) (q (w 0x13bc2a887e68073 0x165c48e826f02d2 0x10cc1b884aa8077 0x1ebc5718635074e) (w 0xc100803b04fa 0xee39e87330da6 0x9bc27783a901d9 0xfe00483730006))) (q (q (w 0xfc4b780950185 0xec48181a705ee 0x5c1b980310072 0x1cf439680030a72) (w 0x62201cc0090066 0xcc39e8039021e 0x4600180170022 0x165c0e680310531)) (q (w 0x4400480150006 0xe609d80308067 0xc29c859700f6 0x62400880150e7a) (w 0x53405b403b8066 0x3402380050112 0x11cc13c88fb04aa 0xc463583651da2)))) (q (q (q (w 0x54019803b0022 0xc14c80030012 0x6fc0b840058b2e 0x212c481818d0512) (w 0x8242a28d051166 0x1bfc38486cf09a6 0x318400187030e26 0x1400486b30006)) (q (w 0xc01c8298801b 0x62438983ef002a 0x394004800d0a32 0x9cc05e4005800a) (w 0x6240c2809f1662 0x1cf42b18c6a8013 0xc571842b10fe 0x2cf4340400d8802))) (q (q (w 0xbd43968279051a 0x1d740018bdd0e5a 0x5603281648023 0x14004800d0021) (w 0x3636e8f1c8013 0x1cdc396859313d5 0x9e40b989908023 0x6e440684270cfa)) (q (w 0x1cf404f823d0796 0xce00185390e5a 0x8240bc86911975 0xcc086816f0006) (w 0xc400e89f103ee 0x140018009097a 0x1b24001853900f6 0x3d7c397401d8012))))))) (q (q (q (q (q (q (w 0x2b8a019c72d0e7a 0x20c0b3895710fe 0xc25e81f7041e 0x31ac13c804c8073) (w 0xc01c849d0126 0x1401984bd03ee 0x14e403d801d0012 0x2400e86ab0006)) (q (w 0x2409886c4803b 0x337400186b70412 0x145414c4009803a 0x741718010803b) (w 0x18f2008c05f0e5a 0xf8c2928193067a 0x129c2548f5d1896 0x1e443c283a918d6))) (q (q (w 0x82402f807b0b16 0x17c29c800d09a6 0x14e400280110c52 0x36004805f0006) (w 0x2429c82570d95 0x153c004c003001a 0x734282400d800a 0x24006862d0023)) (q (w 0x127c183400d800a 0x140048021001a 0x1400480210c52 0xa740088008801b) (w 0x34001828f000a 0x16002800901e6 0x46c6d180c50089 0x9a004c005005a)))) (q (q (q (w 0xc400282a30b2a 0x5140d640058012 0x3601b81e48013 0x462ca80c90bb1) (w 0x765b9800705bd 0xa3a008c0110545 0x15da010c10300ea 0x2ac39e8ae30362)) (q (w 0x8242a640278e5a 0x46404d89988067 0xe647c873d0002 0xcc046800d0231) (w 0x69c00180390412 0x1400e800500f2 0x3240a5400d87de 0x2ca006c005001a))) (q (q (w 0x27403d86dd0752 0x54486401d836e 0xc400787cf1976 0x1d74215874e801f) (w 0x17741aa8393094e 0x44c5b98031001e 0x26408c803705f2 0x2dcc17c8d35003a)) (q (w 0x3e00680050132 0x8240db86910379 0x20dc00680310006 0x14e4002800f0192) (w 0x44547400d8006 0x84006811b000a 0x109a002c003001a 0xc185800d98d6))))) (q (q (q (q (w 0x3e0028e750b4a 0x4673a85a50019 0x59c0be8b050815 0x44201819703ee) (w 0x62431c882510fe 0x3e0028003001e 0x4600284030509 0x109c00ec2790265)) (q (w 0xc600e802a8043 0x1473a8021000a 0xf9a007c00f0022 0x7b2010c67d11f2) (w 0x69c0df823f014a 0x3414481884b02a2 0x82426980050082 0x16412740338006))) (q (q (w 0x1400186ff0e7a 0xe60028a5b005e 0x7c10f85a504bd 0x1cc201dc00313d6) (w 0x14f418784230ae6 0xea01fc7ad094e 0x1adc040800f112a 0xee33e872d0dfe)) (q (w 0xa010c0210311 0xba01fc005007e 0xbe01d8e750b4a 0x1163898a951519) (w 0xbc33a86230d65 0xbe0018e750076 0x3c017806f0859 0x10447c803e8077)))) (q (q (q (w 0xfe00281270006 0xbc00787390042 0x5a40bf40219cea 0x82463581e704f2) (w 0x84024c0050006 0xc0078d090082 0x39d4002802f024e 0xc4368c6a801f)) (q (w 0x39d4002802f020e 0x3c43e800f0d6e 0x104024400f8076 0x8600281270006) (w 0x120a017c0050615 0x8e201dc0c90136 0x19f439e8437005a 0x225c0678f048093))) (q (q (w 0x1240c48115009b 0x356c49f4049801e 0x11b40dd404f9c5a 0x1a6c06580ea80a7) (w 0x241442b82510232 0xaa02ac0050806 0x1662d280490356 0x12200ec01d18d5)) (q (w 0x10c00280590062 0x38ca007c059001e 0x13c409a8007004a 0x1bfc39b873d061a) (w 0x49c001808500ae 0x16946358005071e 0x3c1c781270006 0xcb40f14007800a)))))) (q (q (q (q (q (w 0x100c0cb81f702ce 0xef439e4025800a 0x31ac33e86ff0e6e 0xc00381890b4a) (w 0x94002838f024e 0x62c3074007801e 0x49c35b889500f6 0xc14e8c6b071e)) (q (w 0x3c1c781270b4a 0xa018c007000a 0xe3c09385a5001a 0x360188005001e) (w 0x19f437f80ff0e79 0x8a018c38f024e 0xc14e838d0bce 0x18e401580308047))) (q (q (w 0x16940038003053a 0xe3c093800d104a 0x1e73a8005001e 0x1342006c3a509ad) (w 0x49c180403180ae 0x16d2021c005071e 0x1cc0034049800a 0x125c07f4057801e)) (q (w 0x12c01280570312 0x49c00383770202 0x19f4002800f071e 0x66442e40578e7a) (w 0x2074196856d0816 0xac02b4059800a 0x3c1c781270b4a 0x16940154057800a)))) (q (q (q (w 0xae002838f024e 0xc02c829d00ad 0xc202bc007001e 0x1342018c0050192) (w 0x1932028c0c900a2 0x141c781270b4a 0x15c39b873d0cfa 0x134007802b001e)) (q (w 0x33bc1314007800e 0x33ba007c8270006 0x87c131402b8276 0x4c1e0823c809b) (w 0x4e0018be10e5a 0x35ea02bc0050ca9 0x8246b88be30506 0x4e001828f0026))) (q (q (w 0x1e14370800b1239 0x140c001813b0e7a 0xa3c413802b0116 0xae02481890006) (w 0xee405b806b0299 0x1e5453986a3033e 0x59c42b890502fa 0x7dc4f88197006a)) (q (w 0x100c0178111019a 0x5600a8007000a 0x15c0ee848114f9 0xd6003800503de) (w 0x1c346308a950935 0x4c02e40498e06 0x5401a81890092 0xe9434540138006))))) (q (q (q (q (w 0x200c37f87130e1a 0xd94012805d0056 0x4ca009c0030026 0x1c0028249059e) (w 0xea41fe40138026 0xae1c68002802b 0xd645f825b1165 0x1cb4001801513d5)) (q (w 0x1452d800317c2 0x15e0098731004a 0xe45f182830065 0x14e40028a5b0116) (w 0xbc0c48003004a 0xbc012805702b2 0xcc01788248067 0x2f8400a872c8067))) (q (q (w 0x544e98070802b 0x5b403d84f1000e 0xc14780050e6e 0x22342258f4c802b) (w 0x1ec00a81890856 0x4c37f873d0e62 0xcc4138003051e 0x33bc0058d708027)) (q (w 0xc10487850dc2 0xcc14785031a9e 0x212a005c0030026 0x140c10488b30392) (w 0x1c4c38486cf0006 0xa3c009800b0e1a 0xc02e80330006 0x1cf409187368017)))) (q (q (q (w 0x49c00185450042 0x7435b4013800a 0x2c28180110026 0x38a005c003000a) (w 0x46c00380c502fa 0x100c0058da314f2 0x15b2008c025000a 0xd6c18784dd09f6)) (q (w 0x2bd40088eed020a 0x940fb81971d1a 0x1401680030806 0x4600582a30116) (w 0x16bc2a180050965 0x4e2ce800302da 0x4c10088691345 0x3a44001842b09e2))) (q (q (w 0x140c36987330022 0x4bc00583c90546 0x1b12008c00b09ea 0x4435b8a5b09fe) (w 0xa8c27a80050792 0x24c00340118016 0x9c4073811e8027 0x9340578013024a)) (q (w 0x440038005020e 0xa005c00b1b46 0x142430940118556 0x212c481827b037e) (w 0x3ea00ac2091a62 0x198200ec007000a 0x1f8c09683b3008e 0x10ac571872d0116)))))))) (q (q (q (q (q (q (w 0x1cf444a801d0312 0xc14e889500f6 0x1b840208014804b 0xbd4475828317c6) (w 0x134c00f821f0412 0x30fa019c003053a 0xe943f182f30852 0x541048037119a)) (q (w 0x9fc13d82830dc2 0x22c019802311d6 0xa74269801d0312 0x7c10f85cf0006) (w 0x335c4354015804a 0x9400a802b0086 0x143a00ac003053a 0x760058003053a))) (q (q (w 0x82443581390069 0x1894015882519ae 0xa740038015003a 0x3200ac00b0006) (w 0x62406f89550cb2 0x21d43898005029e 0x3600a8005029e 0x760038047026d)) (q (w 0x197400e88250531 0x12243cb8a950766 0x5437f8713001a 0x360058003053a) (w 0x37043078029003d 0x140f78010802b 0x7407b872c803b 0x7600281ef000e)))) (q (q (q (w 0x7bc00180111b31 0xc66a8005003a 0x7bc07b800d0016 0x7a008c007000a) (w 0x1cdc10b816d009a 0x3a00ec08b0006 0x27bc00f821f0116 0x335403d801f043e)) (q (w 0x62400e88270006 0x34413800b0022 0x53c0248188801f 0x140068003001e) (w 0x1b40a483808023 0x26140ca815b00d2 0x1c00d8003030e 0x2d7c0b2807c803b))) (q (q (w 0x1c00283cf087e 0x6e425f82e88047 0xc84011841306be 0x74096807f0032) (w 0x1974023801b07ba 0x2ab432c8279074a 0x1c00184f118d6 0x1c3438988270976)) (q (w 0x8a40a788750312 0x1bfc005800d000a 0x335403d8011001e 0x34413800b0006) (w 0x1cdc50d85da801f 0x3c00688270016 0x4400a807a8023 0x209c005800319aa))))) (q (q (q (q (w 0x1d7a008c00f001a 0xc66a80110912 0x3c00688270016 0xfc397400d802e) (w 0xe3c39e87390b1e 0x1409385450ebe 0x1514010806f0006 0x340018005024e)) (q (w 0x42c093400f8016 0x3c35b8003000a 0xd840b2400d801a 0x314007c4850786) (w 0xc2dc80d71dda 0x29e40058ef51b46 0x35c0074011801a 0x31453c800b0006))) (q (q (w 0x1d7a007c00d1b46 0x2c00181030022 0x3415184f50b3a 0x84410c8d4a8023) (w 0x3c34d8d850026 0x29e4016800b000e 0x140068011020e 0x12a41aa80528017)) (q (w 0x324339400d8c6a 0x1640178054801f 0x23412840118016 0x2c0038a1b0002) (w 0x14048820a8003 0x156c17a4013800e 0x8ec104800d007a 0xc0e081471a6a)))) (q (q (q (w 0x6240088001000e 0x1c007800b0026 0x189424440158016 0x4400080150006) (w 0x565e180068003 0x1d7a00bc1430359 0x2c0098019904a 0xc008829d0002)) (q (w 0x6e07e8b508027 0x140488027105e 0x369200ec00b000e 0x10ac7a68a650012) (w 0x2c39e801d0312 0x12c02240098026 0x244417801b0532 0x40400380050006))) (q (q (w 0x2400c80010016 0xc008829d0002 0x2600780068003 0x46c0d68bc31d4d) (w 0x600580070002 0x1cda007c0150015 0x19c2008c6ff009e 0x4e356877708b6)) (q (w 0x140d8803b0676 0x38b4147800b000e 0xc00080111a6a 0xdc006823a8023) (w 0x36003808d04a2 0x2c006839f0025 0x3c00881891a6a 0x4600b8006801b)))))) (q (q (q (w 0x2222006c00b001a 0x2c33080310766 0x4e4aa8012802b 0x4c1d9855b18d5) (w 0x5403980510312 0x34001800f0022 0xecc5be40118016 0x38b439b873d0cc2)) (q (w 0xab469284888027 0x4c03d801f1b82 0x44007800d0012 0xc147800b104e) (w 0x33c59340038002 0x3a9c7778d350936 0xa8c054800f0282 0x2c00380030236))) (q (w 0x92425d40018002 0x231c0568ae7045e 0x59c1088219030a 0x9c407380c90522) (w 0x41c0478125041a 0x1c002800b0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h56 h67 h95 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z1186 56),Z2170,Z3495⟩,⟨Z518,Z1400,(R u126 Z2363 126),Z3928⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2699 u120 120) u124 124),Z4036⟩,⟨Z961,(R u98 Z1938 98),(R Z2991 u62 62),Z4147⟩⟩,⟨⟨(R u67 Z176 67),Z1239,(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨(R Z561 u73 73),Z1457,(R u48 Z2446 48),Z3951⟩,⟨Z780,(R u67 Z1779 67),(R (R Z2752 u119 119) u125 125),Z4058⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),Z3080,(R u82 Z1011 82)⟩⟩,⟨⟨Z320,(R u18 Z1302 18),(R (R Z2272 u112 112) u124 124),Z3813⟩,⟨Z621,Z1503,Z2541,Z3973⟩,⟨(R u48 Z797 48),(R u98 Z1826 98),(R u63 Z2823 63),Z4081⟩,⟨(R u18 Z1083 18),Z2064,(R u128 (R u126 Z3214 126) 128),(R u18 Z1083 18)⟩⟩,⟨⟨Z395,(R Z1366 u155 155),Z2311,(R Z3903 u96 96)⟩,⟨Z690,(R u63 Z1566 63),Z2623,(R Z4013 u124 124)⟩,⟨(R u82 Z910 82),Z1881,Z2931,Z4116⟩,⟨Z1135,(R u34 Z2125 34),(R u63 Z3246 63),Z1135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u56 Z1191 56),(R Z2193 u171 171),Z3517⟩,⟨Z525,Z1407,(R u126 Z2375 126),Z3934⟩,⟨Z752,(R u98 Z1740 98),Z2709,Z4042⟩,⟨Z970,(R u98 Z1948 98),(R Z3015 u124 124),Z4153⟩⟩,⟨⟨(R u1 Z207 1),Z1262,(R u48 Z2228 48),Z3670⟩,⟨(R Z590 u140 140),Z1478,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3956⟩,⟨(R u48 Z784 48),Z1789,(R Z2778 u62 62),(R Z4063 u124 124)⟩,⟨Z1025,(R u56 (R u48 Z2019 48) 56),(R (R Z3092 u64 64) u188 188),Z1025⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2281,Z3854⟩,⟨Z632,Z1532,(R u34 (R u18 Z2561 18) 34),Z3978⟩,⟨Z814,(R u98 Z1836 98),(R u56 Z2866 56),Z4093⟩,⟨(R u18 Z1094 18),Z2089,(R u128 (R u126 Z3218 126) 128),(R u18 Z1094 18)⟩⟩,⟨⟨Z402,Z1375,(R (R Z2326 u111 111) u125 125),Z3911⟩,⟨Z700,(R u63 Z1572 63),(R Z2644 u123 123),Z4020⟩,⟨Z917,(R (R Z1901 u69 69) u97 97),Z2946,Z4121⟩,⟨(R Z1155 u151 151),(R u34 Z2134 34),Z3321,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u56 Z1202 56),Z2200,Z3602⟩,⟨Z545,Z1428,(R u63 (R u48 Z2390 48) 63),Z3940⟩,⟨(R Z772 u111 111),Z1751,(R Z2724 u181 181),Z4047⟩,⟨(R u18 Z983 18),(R Z1979 u167 167),(R u63 Z3025 63),(R Z4160 u124 124)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1282 u73 73) u81 81),Z2233,Z3756⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2499,Z3963⟩,⟨Z789,Z1799,(R Z2802 u120 120),(R Z4069 u96 96)⟩,⟨Z1053,(R u56 (R u48 Z2028 48) 56),(R (R Z3097 u64 64) u188 188),Z1053⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1328 82),Z2293,Z3868⟩,⟨Z648,(R u126 Z1536 126),(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u56 Z2878 56),Z4104⟩,⟨(R u82 Z1109 82),Z2102,(R u63 Z3238 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),(R u48 Z2331 48),(R Z3916 u124 124)⟩,⟨Z705,(R (R Z1629 u64 64) u160 160),(R u56 Z2652 56),Z4026⟩,⟨(R Z941 u3 3),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4127⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),Z3328,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1232 u96 96) u120 120),(R Z2218 u111 111),Z3635⟩,⟨(R u67 Z555 67),(R (R Z1446 u96 96) u124 124),(R u63 Z2398 63),(R Z3946 u96 96)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1769 u3 3),Z2745,Z4053⟩,⟨(R u82 Z1000 82),Z1985,(R u63 Z3035 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2247,Z3774⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),Z2525,Z3967⟩,⟨(R u48 Z793 48),(R u34 Z1810 34),(R u63 (R u56 Z2815 56) 63),(R Z4074 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2058 u112 112) u120 120),(R u63 Z3138 63),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z353,Z1341,(R Z2300 u173 173),Z3897⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 Z1557 63),(R Z2615 u179 179),Z3997⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4109⟩,⟨(R u82 Z1120 82),(R (R Z2116 u73 73) u97 97),(R u63 Z3242 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z498,Z1394,(R u48 Z2344 48),Z3923⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2671,Z4031⟩,⟨(R u67 Z951 67),(R u34 Z1922 34),Z2965,Z4141⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3488,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1187,Z2178,Z3496⟩,⟨Z519,Z1401,Z2364,Z3929⟩,⟨Z729,(R u98 Z1736 98),Z2700,Z4038⟩,⟨(R u67 Z962 67),(R u98 Z1942 98),(R u126 Z2997 126),Z4148⟩⟩,⟨⟨Z184,Z1248,Z2223,Z3644⟩,⟨Z565,(R Z1470 u157 157),(R u48 Z2453 48),Z3953⟩,⟨(R u48 Z781 48),Z1780,Z2753,Z4059⟩,⟨(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),Z3081,(R u82 Z1012 82)⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1303 18),(R (R Z2274 u112 112) u124 124),Z3823⟩,⟨Z622,Z1512,(R u34 (R u18 Z2551 18) 34),Z3974⟩,⟨Z804,(R u98 Z1827 98),(R u63 Z2824 63),Z4083⟩,⟨(R u18 Z1087 18),Z2065,(R u128 (R u126 Z3215 126) 128),(R u18 Z1087 18)⟩⟩,⟨⟨Z399,(R Z1367 u155 155),Z2320,Z3906⟩,⟨(R Z694 u142 142),(R u63 Z1568 63),(R (R Z2641 u119 119) u123 123),Z4017⟩,⟨(R u82 Z912 82),Z1886,(R Z2933 u185 185),Z4117⟩,⟨(R Z1151 u151 151),(R u34 Z2128 34),(R (R (R u63 Z3247 63) u64 64) u191 191),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u56 Z1192 56),(R Z2195 u171 171),Z3521⟩,⟨Z531,Z1412,(R Z2377 u112 112),Z3935⟩,⟨Z755,(R u98 Z1742 98),Z2710,Z4043⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R u63 Z3019 63),Z4155⟩⟩,⟨⟨(R u1 Z213 1),Z1265,(R u48 Z2229 48),Z3703⟩,⟨Z607,Z1479,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3958⟩,⟨Z785,(R u67 Z1790 67),(R u126 Z2787 126),(R Z4065 u96 96)⟩,⟨Z1038,(R u48 Z2020 48),(R (R Z3093 u64 64) u188 188),Z1038⟩⟩,⟨⟨Z335,(R u82 Z1322 82),Z2282,Z3857⟩,⟨Z633,(R u126 Z1533 126),(R u98 (R u82 Z2577 82) 98),(R Z3979 u124 124)⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1837 98),(R u56 Z2869 56),Z4097⟩,⟨(R u82 Z1103 82),Z2091,(R u128 (R u126 Z3219 126) 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z403,Z1381,(R (R Z2328 u111 111) u125 125),Z3912⟩,⟨Z701,(R u63 Z1573 63),(R (R Z2645 u119 119) u123 123),Z4022⟩,⟨Z926,(R (R Z1903 u69 69) u97 97),Z2947,(R Z4122 u124 124)⟩,⟨Z1156,(R u34 Z2137 34),Z3324,Z1156⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1211,Z2205,Z3613⟩,⟨(R u67 Z546 67),(R (R Z1442 u96 96) u124 124),(R u63 (R u48 Z2392 48) 63),Z3943⟩,⟨(R (R Z773 u95 95) u111 111),Z1752,(R Z2726 u181 181),(R Z4048 u124 124)⟩,⟨(R u18 Z985 18),(R Z1982 u167 167),(R u63 Z3029 63),(R Z4165 u124 124)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1285 u73 73) u81 81),(R u48 Z2235 48),Z3765⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2511,Z3964⟩,⟨(R u48 Z790 48),(R u34 Z1800 34),(R u63 (R u56 Z2808 56) 63),(R Z4071 u96 96)⟩,⟨Z1058,(R u56 (R u48 Z2031 48) 56),(R u63 Z3135 63),Z1058⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1329 82),(R Z2297 u173 173),Z3869⟩,⟨Z654,(R u126 Z1545 126),Z2594,(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4106⟩,⟨(R u82 Z1113 82),(R (R Z2112 u73 73) u97 97),(R u63 Z3239 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1391 u123 123),(R u48 Z2333 48),Z3918⟩,⟨Z706,(R (R Z1630 u64 64) u160 160),(R u56 Z2654 56),Z4027⟩,⟨Z948,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z4128⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3412,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1233 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨(R u67 Z556 67),Z1447,(R u63 Z2399 63),Z3947⟩,⟨Z777,(R Z1770 u3 3),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3036 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z309,(R u18 Z1293 18),Z2253,Z3794⟩,⟨Z618,Z1500,(R (R Z2537 u81 81) u97 97),Z3969⟩,⟨Z794,(R u34 Z1811 34),(R u63 Z2817 63),(R Z4076 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2061 u112 112) u120 120),(R u63 Z3139 63),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z389,Z1350,(R Z2302 u173 173),Z3900⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1560 63),(R Z2616 u179 179),Z4005⟩,⟨(R u82 Z906 82),Z1866,Z2912,Z4111⟩,⟨(R u82 Z1121 82),Z2117,(R u63 Z3243 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1395,(R Z2354 u62 62),Z3924⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2683,(R Z4032 u124 124)⟩,⟨Z952,(R u98 Z1932 98),Z2968,Z4142⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3489,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u56 Z1189 56),Z2179,Z3498⟩,⟨Z522,Z1403,(R u126 Z2365 126),Z3930⟩,⟨Z736,(R u98 Z1737 98),Z2705,Z4039⟩,⟨(R u67 Z963 67),(R u98 Z1943 98),(R u126 Z2998 126),(R Z4149 u124 124)⟩⟩,⟨⟨Z185,Z1251,(R u48 Z2224 48),Z3649⟩,⟨Z572,(R Z1471 u157 157),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3954⟩,⟨Z782,(R u67 Z1781 67),(R u56 Z2756 56),Z4060⟩,⟨Z1021,Z2011,Z3086,Z1021⟩⟩,⟨⟨(R u67 Z332 67),(R u18 Z1306 18),(R (R Z2275 u112 112) u124 124),Z3848⟩,⟨Z628,Z1514,(R u34 (R u18 Z2557 18) 34),Z3975⟩,⟨Z805,(R u98 Z1828 98),(R u63 Z2826 63),Z4088⟩,⟨(R u18 Z1088 18),Z2076,(R u128 (R u126 Z3216 126) 128),(R u18 Z1088 18)⟩⟩,⟨⟨Z400,Z1369,(R (R Z2323 u111 111) u125 125),Z3907⟩,⟨(R Z695 u142 142),(R u63 Z1569 63),(R (R Z2642 u119 119) u123 123),Z4018⟩,⟨(R u82 Z914 82),Z1892,(R Z2934 u185 185),Z4118⟩,⟨(R Z1153 u151 151),(R u34 Z2131 34),Z3317,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u56 Z1197 56),(R Z2196 u171 171),Z3553⟩,⟨(R u67 Z543 67),Z1413,(R u63 (R u48 Z2385 48) 63),Z3937⟩,⟨Z761,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2721 u181 181),Z4044⟩,⟨(R u18 Z972 18),Z1955,(R u63 Z3023 63),(R Z4156 u124 124)⟩⟩,⟨⟨Z287,Z1268,(R u48 Z2230 48),Z3726⟩,⟨Z610,Z1481,(R (R (R u48 Z2461 48) u64 64) u176 176),(R Z3959 u124 124)⟩,⟨(R u48 Z786 48),(R u67 Z1791 67),(R u126 Z2788 126),(R Z4067 u96 96)⟩,⟨Z1048,(R u56 Z2021 56),(R (R Z3094 u64 64) u188 188),Z1048⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2284,Z3865⟩,⟨Z634,Z1534,(R u98 (R u82 Z2583 82) 98),Z3981⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1839 98),(R u56 Z2871 56),(R Z4099 u124 124)⟩,⟨(R u82 Z1107 82),Z2093,(R u126 (R Z3228 u125 125) 126),(R u82 Z1107 82)⟩⟩,⟨⟨Z404,(R Z1388 u95 95),Z2329,Z3913⟩,⟨Z703,Z1617,(R (R Z2646 u119 119) u123 123),Z4023⟩,⟨Z935,Z1905,Z2948,Z4125⟩,⟨Z1158,(R u98 Z2145 98),Z3325,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1214,Z2211,Z3632⟩,⟨(R u67 Z547 67),(R (R Z1443 u96 96) u124 124),(R u63 Z2394 63),Z3944⟩,⟨(R (R Z774 u95 95) u111 111),Z1763,Z2732,(R Z4050 u96 96)⟩,⟨(R u82 Z997 82),(R Z1983 u167 167),(R u63 Z3030 63),(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1286 u73 73) u81 81),(R u48 Z2240 48),Z3769⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2512,Z3965⟩,⟨Z791,(R u34 Z1801 34),(R u63 (R u56 Z2811 56) 63),(R Z4072 u96 96)⟩,⟨Z1064,Z2041,(R u63 Z3136 63),Z1064⟩⟩,⟨⟨Z346,(R u82 Z1334 82),(R Z2298 u173 173),Z3895⟩,⟨Z660,(R u126 Z1546 126),Z2603,Z3993⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4107⟩,⟨(R u82 Z1114 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3240 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1392 u95 95) u123 123),Z2338,Z3919⟩,⟨Z715,(R (R Z1631 u64 64) u160 160),Z2656,Z4028⟩,⟨(R u67 Z949 67),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨(R Z1178 u119 119),(R u98 Z2154 98),Z3417,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z1234 u96 96) u120 120),(R Z2220 u123 123),Z3639⟩,⟨Z557,Z1454,(R u63 Z2401 63),Z3949⟩,⟨Z778,Z1777,(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),(R u63 Z3037 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2258,Z3799⟩,⟨Z619,Z1501,(R (R Z2538 u81 81) u97 97),Z3970⟩,⟨(R u48 Z795 48),(R u34 Z1813 34),(R u63 Z2820 63),(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 Z1077 18),(R (R Z2062 u112 112) u120 120),(R u63 Z3140 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z391,(R Z1363 u155 155),Z2307,Z3901⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1562 63),(R Z2619 u179 179),Z4007⟩,⟨(R u82 Z907 82),Z1877,Z2919,(R Z4112 u124 124)⟩,⟨Z1126,(R u34 Z2119 34),(R u63 Z3244 63),Z1126⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1398,(R u126 Z2361 126),(R Z3925 u96 96)⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R (R Z2694 u120 120) u124 124),Z4034⟩,⟨(R u67 Z953 67),(R u98 Z1936 98),Z2969,Z4143⟩,⟨Z1182,(R u98 Z2163 98),Z3491,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1190,(R Z2191 u171 171),Z3500⟩,⟨Z524,Z1404,(R u126 Z2374 126),Z3933⟩,⟨Z751,(R u98 Z1739 98),Z2708,Z4040⟩,⟨(R Z965 u81 81),(R u98 Z1944 98),(R u126 Z3010 126),(R Z4150 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z1260,Z2226,Z3661⟩,⟨(R Z588 u140 140),(R Z1473 u157 157),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3955⟩,⟨Z783,(R u67 Z1782 67),(R u56 Z2757 56),Z4062⟩,⟨Z1023,(R u48 Z2016 48),Z3091,Z1023⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1316 82),Z2276,Z3849⟩,⟨Z630,(R Z1525 u62 62),(R u34 (R u18 Z2560 18) 34),Z3976⟩,⟨Z808,(R u98 Z1829 98),(R u56 Z2865 56),Z4091⟩,⟨(R u18 Z1089 18),Z2077,(R u128 (R u126 Z3217 126) 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z401,Z1370,(R (R Z2325 u111 111) u125 125),Z3908⟩,⟨Z698,(R u63 Z1571 63),(R Z2643 u119 119),(R Z4019 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1900 u69 69) u97 97),(R Z2938 u185 185),Z4119⟩,⟨(R Z1154 u151 151),(R u34 Z2132 34),Z3318,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u56 Z1200 56),Z2198,Z3559⟩,⟨Z544,Z1423,(R u63 (R u48 Z2388 48) 63),(R Z3938 u124 124)⟩,⟨(R Z771 u95 95),Z1746,(R Z2722 u181 181),Z4045⟩,⟨(R u18 Z981 18),Z1958,(R u63 Z3024 63),Z4159⟩⟩,⟨⟨Z288,Z1274,Z2231,Z3745⟩,⟨Z612,Z1490,Z2488,Z3961⟩,⟨(R u48 Z787 48),(R u67 Z1792 67),(R u126 Z2799 126),(R Z4068 u96 96)⟩,⟨Z1051,(R u56 (R u48 Z2025 48) 56),(R (R Z3096 u64 64) u188 188),Z1051⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1325 82),Z2286,Z3866⟩,⟨Z647,(R u126 Z1535 126),(R u98 (R u82 Z2586 82) 98),Z3983⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1840 98),(R u56 Z2872 56),Z4103⟩,⟨(R u82 Z1108 82),Z2096,(R u63 Z3237 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z405,(R (R Z1389 u95 95) u123 123),(R u48 Z2330 48),Z3915⟩,⟨Z704,(R (R Z1628 u64 64) u160 160),Z2647,Z4024⟩,⟨(R Z940 u3 3),(R u34 Z1906 34),Z2958,Z4126⟩,⟨Z1161,(R u98 Z2148 98),Z3327,Z1161⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1230 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3633⟩,⟨Z548,(R (R Z1445 u96 96) u124 124),(R u63 Z2396 63),Z3945⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1768 u3 3),Z2736,Z4051⟩,⟨(R u82 Z998 82),(R Z1984 u167 167),(R u63 Z3031 63),(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1288,(R u48 Z2242 48),Z3773⟩,⟨Z616,(R Z1498 u125 125),Z2513,(R Z3966 u96 96)⟩,⟨(R u48 Z792 48),(R u34 Z1802 34),(R u63 (R u56 Z2814 56) 63),(R Z4073 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2044,(R u63 Z3137 63),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R Z350 u69 69),Z1337,(R Z2299 u173 173),Z3896⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1547 u96 96),Z2604,Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4108⟩,⟨(R u82 Z1115 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3241 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z497,(R (R Z1393 u95 95) u123 123),(R u48 Z2342 48),Z3922⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R u56 Z2664 56),Z4029⟩,⟨Z950,(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125),(R Z4131 u124 124)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3418,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1235,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨(R u67 Z558 67),Z1456,(R u63 Z2402 63),Z3950⟩,⟨Z779,Z1778,(R (R Z2750 u119 119) u125 125),Z4057⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3042,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3800⟩,⟨Z620,Z1502,(R (R Z2539 u81 81) u97 97),Z3971⟩,⟨(R u48 Z796 48),(R u34 Z1815 34),(R u63 Z2821 63),Z4079⟩,⟨(R u18 Z1081 18),(R (R Z2063 u112 112) u120 120),(R Z3149 u62 62),(R u18 Z1081 18)⟩⟩,⟨⟨Z393,(R Z1364 u155 155),Z2309,Z3902⟩,⟨Z671,(R u63 Z1563 63),(R Z2620 u179 179),Z4011⟩,⟨(R u82 Z909 82),Z1880,Z2922,Z4114⟩,⟨Z1129,(R u34 Z2122 34),(R u63 Z3245 63),Z1129⟩⟩,⟨⟨Z512,Z1399,Z2362,Z3926⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R (R Z2695 u120 120) u124 124),(R Z4035 u96 96)⟩,⟨(R u67 Z960 67),(R u98 Z1937 98),(R Z2990 u62 62),Z4144⟩,⟨Z1184,Z2166,Z3493,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
