import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 792729753094504590) (lf 68725718605909) (lf 85772107743256)) (node (lf 117108525703317) (lf 3825655831) (lf 1941613) (lf 1785946)) (node (lf 121506572181645) (lf 12953559217) (lf 3187075) (lf 121506572181645)) (node (lf 1482921) (lf 120410953392339) (lf 3162443) (lf 1482921))) (node (node (lf 1663119) (lf 132503030849709) (lf 139103053717661) (lf 131951865233436)) (node (lf 118209782210711) (lf 106115288719541) (lf 16175177905) (lf 118209782210711)) (node (lf 720663361889681550) (lf 117661570236615) (lf 3293467) (lf 720663361889681550)) (node (lf 7046897705) (lf 14295916693) (lf 3408225) (lf 7046897705))) (node (node (lf 43433863553039) (lf 1466419) (lf 15705358563) (lf 105565330604086)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 68727329415221) (lf 7969714099905612644488)) (node (lf 18143888220177) (lf 129207314784459) (lf 3211559) (lf 18143888220177)) (node (lf 1342130966965354539) (lf 118211594469526) (lf 3285391) (lf 1342130966965354539))) (node (node (lf 6493974569610265067656) (lf 7852204085) (lf 131957033582792) (lf 113262583201856)) (node (lf 14698127515) (lf 139100906021037) (lf 1711436585662906428) (lf 14698127515)) (node (lf 106113677910161) (lf 13893189830) (lf 3473723) (lf 106113677910161)) (node (lf 7315234829) (lf 1794139) (lf 3383707) (lf 7315234829)))) (node (node (node (lf 4764917767) (lf 96218677297294) (lf 68725987057693) (lf 113259898847256)) (node (lf 17044108140563) (lf 101717107957927) (lf 68727060930605) (lf 138553498501216)) (node (lf 8117288054694580748428) (lf 12953460897) (lf 3326211) (lf 8117288054694580748428)) (node (lf 10847144912192706764806) (lf 119861130461395) (lf 3162451) (lf 10847144912192706764806))) (node (node (lf 909820593553129612) (lf 106114751783057) (lf 9298167940976811278492) (lf 105563719991326)) (node (lf 117659959279767) (lf 101717107875993) (lf 7852679251) (lf 117659959279767)) (node (lf 87421510402190) (lf 860233) (lf 3522845) (lf 87421510402190)) (node (lf 15637749927) (lf 14832803989) (lf 3162467) (lf 15637749927))) (node (node (lf 11745239183) (lf 133602945179827) (lf 7047274535) (lf 126456051843126)) (node (lf 1269787) (lf 35738222026781) (lf 138554908754132) (lf 1269787)) (node (lf 53328528777233) (lf 14698537163) (lf 3309867) (lf 53328528777233)) (node (lf 12550774955) (lf 53332287348761) (lf 3359091) (lf 12550774955))) (node (node (lf 792721505079378056) (lf 12148170901) (lf 1925227) (lf 128655746220096)) (node (lf 120409073901723) (lf 139100905906333) (lf 16980484285) (lf 120409073901723)) (node (lf 106113677893785) (lf 113813011087502) (lf 3375425) (lf 106113677893785)) (node (lf 15906218155) (lf 1558295504352788506) (lf 95667175669776) (lf 15906218155)))) (node (node (node (lf 109962438246537) (lf 35737416622097) (lf 123709890977949) (lf 1245208)) (node (lf 30238650327059) (lf 101167352135830) (lf 132507057873069) (lf 138553901154406)) (node (lf 8117414157133615890572) (lf 1745097) (lf 3547567) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 1744981) (lf 3293529) (lf 127005875364007))) (node (node (lf 13758505101) (lf 132504104607917) (lf 6510321753) (lf 128653464518686)) (node (lf 101715094462613) (lf 1531963) (lf 13651113095330339110962) (lf 101715094462613)) (node (lf 35736342749213) (lf 15638143177) (lf 3490079) (lf 35736342749213)) (node (lf 12416524425) (lf 5839151127) (lf 3342697) (lf 12416524425))) (node (node (lf 113811198713999) (lf 133053122248883) (lf 128108608413863) (lf 113262180548666)) (node (lf 32437673615379) (lf 68723839311917) (lf 942135) (lf 32437673615379)) (node (lf 53330676293657) (lf 893005) (lf 3506479) (lf 53330676293657)) (node (lf 129205167055019) (lf 123709622509781) (lf 3277175) (lf 129205167055019))) (node (node (lf 1812127763) (lf 16443187381) (lf 1630362445917470762) (lf 119860592590926)) (node (lf 85837127663781805736280084) (lf 9298023808193998979228) (lf 2072817) (lf 85837127663781805736280084)) (node (lf 106113677861009) (lf 7583948873) (lf 3522881) (lf 106113677861009)) (node (lf 15906349229) (lf 120960977617050) (lf 113259361976336) (lf 15906349229)))) (node (node (node (lf 1400973) (lf 62126769446953) (lf 121510733389981) (lf 113260167282716)) (node (lf 84023517546404981246148614) (lf 35737953558553) (lf 1135037413930401964) (lf 1982578)) (node (lf 1288047087694561294) (lf 118211393167559) (lf 3293461) (lf 1288047087694561294)) (node (lf 126456052433063) (lf 7852433429) (lf 3490139) (lf 126456052433063))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 123709823844512) (lf 105564793733166)) (node (lf 101715094446217) (lf 1414163272302936090) (lf 134156727763122) (lf 101715094446217)) (node (lf 53328528793625) (lf 1486237360290627659) (lf 3227941) (lf 53328528793625)) (node (lf 1400875) (lf 118211661586583) (lf 3506539) (lf 1400875))) (node (node (lf 113811198828687) (lf 3825639475) (lf 127008761233574) (lf 128655343566906)) (node (lf 10671595675) (lf 106115557187741) (lf 1684408939645157430) (lf 10671595675)) (node (lf 123705863954589) (lf 15906611405) (lf 3326259) (lf 123705863954589)) (node (lf 4094009387) (lf 119311441666201) (lf 3375485) (lf 4094009387))) (node (node (lf 5570453523) (lf 9002857885867424759956) (lf 129758144512202) (lf 1687630)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 1974465) (lf 103914386186389)) (node (lf 368681) (lf 7584096329) (lf 3227973) (lf 368681)) (node (lf 1360113478899417102) (lf 53332555817045) (lf 128652524994576) (lf 1360113478899417102))))) (node (node (node (node (lf 1543626759) (lf 96768768688294) (lf 68725718605853) (lf 86871619387416)) (node (lf 116560313385109) (lf 3691405351) (lf 68727060930667) (lf 138553095848026)) (node (lf 121508719730837) (lf 12953559201) (lf 3195139) (lf 121508719730837)) (node (lf 1482925) (lf 133605092925651) (lf 3359055) (lf 1482925))) (node (node (lf 1400987) (lf 106114751783081) (lf 139103053652125) (lf 1277980)) (node (lf 100066162573463) (lf 101717107974297) (lf 16175145137) (lf 100066162573463)) (node (lf 87971601793174) (lf 126457663258823) (lf 3375389) (lf 87971601793174)) (node (lf 11879653543) (lf 14832836821) (lf 3490145) (lf 11879653543))) (node (node (lf 25840603750407) (lf 63225878454323) (lf 16242229475) (lf 113261912113206)) (node (lf 7969822190145161576596) (lf 1548349) (lf 1675403390463148084) (lf 7969822190145161576596)) (node (lf 35736342732825) (lf 14698520779) (lf 3309863) (lf 35736342732825)) (node (lf 102816082665643) (lf 1777753) (lf 3457393) (lf 102816082665643))) (node (node (lf 720655664502898824) (lf 7852236853) (lf 1080992019110232232) (lf 119859653066816)) (node (lf 120409073885339) (lf 139100906021021) (lf 1711436585126035516) (lf 120409073885339)) (node (lf 123705863954577) (lf 113813011087502) (lf 3506491) (lf 123705863954577)) (node (lf 11879686315) (lf 1558296054712647754) (lf 83572547584016) (lf 11879686315)))) (node (node (node (lf 92919001391241) (lf 1450033) (lf 123709890978005) (lf 119856968712216)) (node (lf 17044108140551) (lf 101717107957911) (lf 13429734148749316948012) (lf 128658296356966)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 3350935) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 133055269994707) (lf 3342675) (lf 100617059377319))) (node (node (lf 1207006484530069517) (lf 132504104607919) (lf 9298154428528259072156) (lf 113260301500446)) (node (lf 1253401) (lf 106115288703129) (lf 7852679219) (lf 1253401)) (node (lf 1318945) (lf 14564270279) (lf 3359007) (lf 1318945)) (node (lf 12416589993) (lf 1761367) (lf 3309923) (lf 12416589993))) (node (node (lf 13892722831) (lf 133603213615283) (lf 6913024039) (lf 131953610063926)) (node (lf 32437673631771) (lf 68723839311931) (lf 138554908508340) (lf 32437673631771)) (node (lf 53330676293661) (lf 15772278987) (lf 3359023) (lf 53330676293661)) (node (lf 129205167038635) (lf 53332287332377) (lf 3309941) (lf 129205167038635))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 59930564976683) (lf 131954281152576)) (node (lf 14698373275) (lf 9298023808194401697948) (lf 16980353213) (lf 14698373275)) (node (lf 123705863938201) (lf 6510207053) (lf 3408193) (lf 123705863938201)) (node (lf 12685025453) (lf 121510733439179) (lf 100065222246416) (lf 12685025453)))) (node (node (node (lf 109962438312073) (lf 62126769446959) (lf 139103053766869) (lf 86871887822876)) (node (lf 47830836371475) (lf 101167352037526) (lf 139104127639757) (lf 1917034)) (node (lf 1302559) (lf 1745101) (lf 3383707) (lf 1302559)) (node (lf 100067236446375) (lf 5973385299) (lf 3359067) (lf 100067236446375))) (node (node (lf 11611119757) (lf 132503030833297) (lf 1585320401323098144) (lf 131951999451166)) (node (lf 119307280507029) (lf 33539064422427) (lf 133605898215603) (lf 119307280507029)) (node (lf 53328528793629) (lf 15638012041) (lf 3522847) (lf 53328528793629)) (node (lf 15637881001) (lf 12617969311018801217558) (lf 3359083) (lf 15637881001))) (node (node (lf 11745353871) (lf 133053390684339) (lf 127008828350631) (lf 119859250413626)) (node (lf 50029859659795) (lf 68723839311901) (lf 843863) (lf 50029859659795)) (node (lf 53330676293649) (lf 630797) (lf 3522863) (lf 53330676293649)) (node (lf 15772016811) (lf 119311441764505) (lf 3309943) (lf 15772016811))) (node (node (lf 3422740499) (lf 12685058197) (lf 1630362445917274154) (lf 123159127523406)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 2072801) (lf 85837127663781805736280076)) (node (lf 123705863905425) (lf 7584096335) (lf 3547567) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 120960977551514) (lf 119856431841296) (lf 8707709976289488486540)))) (node (node (node (lf 1663117) (lf 62126769446929) (lf 139103053766813) (lf 119857237147676)) (node (lf 100615985504407) (lf 35737953542169) (lf 1135039063399170220) (lf 2064508)) (node (lf 88521357615255) (lf 127007486189767) (lf 3211543) (lf 88521357615255)) (node (lf 3825541159) (lf 14564368595) (lf 3539291) (lf 3825541159))) (node (node (lf 1171471) (lf 132504104607889) (lf 1859683) (lf 131953073193006)) (node (lf 119307280490633) (lf 103366643826858) (lf 133605831098546) (lf 119307280490633)) (node (lf 35736342749201) (lf 120410416455883) (lf 3309861) (lf 35736342749201)) (node (lf 58827026571307) (lf 118761685926086) (lf 3539307) (lf 58827026571307))) (node (node (lf 927837191354318991) (lf 7852171315) (lf 1621353597059530792) (lf 131953878499386)) (node (lf 102815008792731) (lf 103916399665309) (lf 2072701) (lf 102815008792731)) (node (lf 88521357598865) (lf 1062970472097464460) (lf 3211577) (lf 88521357598865)) (node (lf 7315234859) (lf 123709622493337) (lf 3391869) (lf 7315234859))) (node (node (lf 29139004497941) (lf 1499191) (lf 129758144512170) (lf 138552290541646)) (node (lf 121508719730843) (lf 1441187618644951072) (lf 1843393) (lf 121508719730843)) (node (lf 434221) (lf 7584096273) (lf 3260741) (lf 434221)) (node (lf 1360113478899384334) (lf 53332555817037) (lf 131951059927056) (lf 1360113478899384334))))) (node (node (node (node (lf 2617368583) (lf 96768768688270) (lf 68725987057749) (lf 102264782405656)) (node (lf 116560313417877) (lf 3691405335) (lf 68726792478797) (lf 131956428636256)) (node (lf 121508719730829) (lf 12953526449) (lf 3260675) (lf 121508719730829)) (node (lf 12081004712) (lf 133605361361107) (lf 3457359) (lf 12081004712))) (node (node (lf 1663131) (lf 97318524493969) (lf 9298167940976811344076) (lf 138548935098396)) (node (lf 117658348617879) (lf 106115288719529) (lf 132506990739632) (lf 117658348617879)) (node (lf 87971601793166) (lf 126458200129735) (lf 3391773) (lf 87971601793166)) (node (lf 12416524455) (lf 16443449557) (lf 3514795) (lf 12416524455))) (node (node (lf 43433863667727) (lf 11289920813158069854226) (lf 16242262243) (lf 119858981978166)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 139104664576213) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 15772262603) (lf 3162411) (lf 53328528777241)) (node (lf 11745468587) (lf 53332287348821) (lf 3482023) (lf 11745468587))) (node (node (lf 792713258540826760) (lf 12416622771) (lf 128108541313192) (lf 123158187999296)) (node (lf 12550660251) (lf 106115557138589) (lf 16980549869) (lf 12550660251)) (node (lf 123708011454623) (lf 13893189774) (lf 3522875) (lf 123708011454623)) (node (lf 12684992683) (lf 1558296054712647706) (lf 85771570872336) (lf 12684992683)))) (node (node (node (lf 110511187435657) (lf 35737416622125) (lf 123709890977997) (lf 123155503644696)) (node (lf 30238650343447) (lf 100617327796375) (lf 139104396091627) (lf 131956831289446)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 3482023) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 133055538430163) (lf 3359063) (lf 127005338443943))) (node (node (lf 10537279629) (lf 132503030849681) (lf 9298167940976408625308) (lf 123155906297886)) (node (lf 31337759301653) (lf 106115288604825) (lf 64329148424243) (lf 31337759301653)) (node (lf 18144022470681) (lf 15638012103) (lf 3408159) (lf 18144022470681)) (node (lf 11879653513) (lf 5973401683) (lf 3342691) (lf 11879653513))) (node (node (lf 96217938927759) (lf 133603213631667) (lf 6912794663) (lf 1490998)) (node (lf 50029859676187) (lf 68723570860061) (lf 942183) (lf 50029859676187)) (node (lf 35736342700049) (lf 15772377291) (lf 3408175) (lf 35736342700049)) (node (lf 15772000427) (lf 53332287234073) (lf 3342709) (lf 15772000427))) (node (node (lf 1543675923) (lf 12685090997) (lf 58830516477995) (lf 1572928)) (node (lf 981886983952629915) (lf 9298023808194401632412) (lf 139104664395965) (lf 981886983952629915)) (node (lf 106113677893777) (lf 7583948877) (lf 3473729) (lf 106113677893777)) (node (lf 15906250925) (lf 120960977617098) (lf 102264245534736) (lf 15906250925)))) (node (node (node (lf 1171597) (lf 62125695688721) (lf 121510733455517) (lf 102265050841116)) (node (lf 30238650327047) (lf 100617260679318) (lf 139104127639725) (lf 138554169589866)) (node (lf 1288047087694594070) (lf 14228750536) (lf 3244301) (lf 1288047087694594070)) (node (lf 126455515512999) (lf 7852466261) (lf 3391835) (lf 126455515512999))) (node (node (lf 13758603405) (lf 106114751733905) (lf 15101305049) (lf 1294366)) (node (lf 101715094462601) (lf 1414163272303001642) (lf 134156727894226) (lf 101715094462601)) (node (lf 18144022437905) (lf 1663051) (lf 3178789) (lf 18144022437905)) (node (lf 15637749897) (lf 119311441748119) (lf 3391851) (lf 15637749897))) (node (node (lf 13892837519) (lf 133053390700723) (lf 127558852821190) (lf 123157785346106)) (node (lf 50031738740763) (lf 106115557187765) (lf 843831) (lf 50031738740763)) (node (lf 88521357631641) (lf 14832738507) (lf 3162419) (lf 88521357631641)) (node (lf 15772115115) (lf 123709622509769) (lf 3187075) (lf 15772115115))) (node (node (lf 5570224147) (lf 16443220149) (lf 1630361895557480490) (lf 128656685744206)) (node (lf 85837127663781805736230924) (lf 1441187618913452080) (lf 2072769) (lf 85837127663781805736230924)) (node (lf 8265006124671624773784) (lf 6510206993) (lf 3178821) (lf 8265006124671624773784)) (node (lf 1433647) (lf 120410617757850) (lf 123154966773776) (lf 1433647)))) (node (node (node (lf 1269903) (lf 106114751783085) (lf 123709890928797) (lf 123155772080156)) (node (lf 118208171548823) (lf 35737953443865) (lf 1974385) (lf 118208171548823)) (node (lf 88521357615247) (lf 127008023060679) (lf 3277079) (lf 88521357615247)) (node (lf 7046766631) (lf 14832804051) (lf 3318163) (lf 7046766631))) (node (node (lf 25840603766799) (lf 8855301943827497320616) (lf 194621209362531) (lf 1425454)) (node (lf 119309428007049) (lf 103366643826842) (lf 2007157) (lf 119309428007049)) (node (lf 53328528793617) (lf 129206509478091) (lf 3326245) (lf 53328528793617)) (node (lf 58827831894059) (lf 118761685926038) (lf 3244397) (lf 58827831894059))) (node (node (lf 1187857) (lf 4094107701) (lf 132506789404873) (lf 1523770)) (node (lf 120407194837147) (lf 139100906021045) (lf 1711436585663037532) (lf 120407194837147)) (node (lf 106113677910169) (lf 1695823) (lf 3359035) (lf 106113677910169)) (node (lf 3288702989) (lf 123709622395033) (lf 3416479) (lf 3288702989))) (node (node (lf 10182981059645284720658) (lf 3825655859) (lf 129758144315562) (lf 1753174)) (node (lf 121508719763613) (lf 11806208974138999439392) (lf 138554573062336) (lf 121508719763613)) (node (lf 160532187676712) (lf 1728595) (lf 3293509) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 68725987057755) (lf 1179664) (lf 1360112928808026126))))) (node (node (node (node (lf 2617434119) (lf 96768768655502) (lf 68725987057741) (lf 105563317338136)) (node (lf 1237015) (lf 3691307031) (lf 68726792478765) (lf 1835104)) (node (lf 6936696433977169445004) (lf 12953526433) (lf 3293443) (lf 6936696433977169445004)) (node (lf 1368103) (lf 133605361377491) (lf 3539279) (lf 1368103))) (node (node (lf 1663147) (lf 132503030849705) (lf 9298167940976811344028) (lf 102265185058846)) (node (lf 117659959230615) (lf 106115288719513) (lf 1990771) (lf 117659959230615)) (node (lf 87971601760398) (lf 729161) (lf 3490077) (lf 87971601760398)) (node (lf 11342766217) (lf 16443482325) (lf 3539297) (lf 11342766217))) (node (node (lf 10671497359) (lf 102816619602099) (lf 1892455) (lf 123157516910646)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 139104664576181) (lf 7969822190145161560200)) (node (lf 35736342732817) (lf 129207314800843) (lf 3244331) (lf 35736342732817)) (node (lf 129204361732267) (lf 53332287348809) (lf 3539313) (lf 129204361732267))) (node (node (lf 792721505079378060) (lf 12685058227) (lf 131957033337000) (lf 126456722931776)) (node (lf 14698143899) (lf 106115557073053) (lf 16980549821) (lf 14698143899)) (node (lf 88521223381137) (lf 13893157006) (lf 3350935) (lf 88521223381137)) (node (lf 11611234445) (lf 1558296054712582170) (lf 86871082516496) (lf 11611234445)))) (node (node (node (lf 110512261243017) (lf 35737416622121) (lf 139103322218715) (lf 131951596797976)) (node (lf 47830836387863) (lf 101167352135846) (lf 132507057873101) (lf 1884262)) (node (lf 8117414155484147122316) (lf 1679561) (lf 3514795) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 133055538446547) (lf 3211609) (lf 127005875314855))) (node (node (lf 11611021453) (lf 106114751766673) (lf 1843297) (lf 126454441230366)) (node (lf 84122774184073) (lf 864792845361676440) (lf 7718199347) (lf 84122774184073)) (node (lf 18144022470673) (lf 13490512009) (lf 3473695) (lf 18144022470673)) (node (lf 15637815465) (lf 5973401623) (lf 3211625) (lf 15637815465))) (node (node (lf 113810124972175) (lf 102266796671155) (lf 128108608643271) (lf 105565599039546)) (node (lf 50031738724379) (lf 68723839311925) (lf 942167) (lf 50031738724379)) (node (lf 53328528744465) (lf 1679437) (lf 3457327) (lf 53328528744465)) (node (lf 12550791339) (lf 12691760790363645214744) (lf 3252619) (lf 12550791339))) (node (node (lf 5570207763) (lf 12416622741) (lf 1630362445917470794) (lf 138551351017536)) (node (lf 1286173) (lf 9298010295745849426076) (lf 139104127525053) (lf 1286173)) (node (lf 123705863938193) (lf 6510207049) (lf 3506497) (lf 123705863938193)) (node (lf 12684992653) (lf 990912328639266970) (lf 105562780467216) (lf 12684992653)))) (node (node (node (lf 1269901) (lf 62126769446957) (lf 139103053766861) (lf 105563585773596)) (node (lf 47832447049751) (lf 1515577) (lf 132507057627309) (lf 1966192)) (node (lf 1288047087694594062) (lf 1630279) (lf 3293453) (lf 1288047087694594062)) (node (lf 126456052383911) (lf 5973385237) (lf 3473755) (lf 126456052383911))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 15101304993) (lf 138549069316126)) (node (lf 119307280507017) (lf 1414163272303001626) (lf 134156727894194) (lf 119307280507017)) (node (lf 35736342749209) (lf 58829979639883) (lf 3195173) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 119311441649815) (lf 3457387) (lf 8560118009301034123400))) (node (node (lf 13892968591) (lf 1482805) (lf 127558852821158) (lf 126456320278586)) (node (lf 10404369013426366930962) (lf 106115557187757) (lf 712759) (lf 10404369013426366930962)) (node (lf 88521357631633) (lf 15906480331) (lf 3277107) (lf 88521357631633)) (node (lf 3288703019) (lf 123709622509721) (lf 3219847) (lf 3288703019))) (node (node (lf 3422773267) (lf 16443154581) (lf 130307900137643) (lf 131955220676686)) (node (lf 121506840682651) (lf 1441187618913452064) (lf 1974497) (lf 121506840682651)) (node (lf 8265006124671490523280) (lf 7583948817) (lf 3195205) (lf 8265006124671490523280)) (node (lf 1360113478899417126) (lf 1810525) (lf 126453501706256) (lf 1360113478899417126)))) (node (node (node (lf 1400975) (lf 97318524526737) (lf 123709890863261) (lf 126454307012636)) (node (lf 118209782161559) (lf 11511025036863824265240) (lf 1657386792527921200) (lf 118209782161559)) (node (lf 720663361889681550) (lf 127008023109831) (lf 3293463) (lf 720663361889681550)) (node (lf 3825606697) (lf 16443416787) (lf 3375457) (lf 3825606697))) (node (node (lf 43432789811215) (lf 8855234388183685070992) (lf 133606435250403) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 68727329415253) (lf 6789122479188201341064)) (node (lf 53330676293663) (lf 13893214411) (lf 3162407) (lf 53330676293663)) (node (lf 1342130966160048171) (lf 118761685827734) (lf 3309933) (lf 1342130966160048171))) (node (node (lf 97316510998665) (lf 3825639445) (lf 132506789404841) (lf 138550948364346)) (node (lf 12550643867) (lf 103916399599773) (lf 1711436585663037500) (lf 12550643867)) (node (lf 123705863954585) (lf 1504245711217672206) (lf 3391803) (lf 123705863954585)) (node (lf 7315267629) (lf 1008925627771322520) (lf 3539325) (lf 7315267629))) (node (node (lf 99516339658901) (lf 3825655847) (lf 129207784521898) (lf 123159932829786)) (node (lf 103914386137229) (lf 12953559225) (lf 3162371) (lf 103914386137229)) (node (lf 1417385) (lf 12470512451469814947858) (lf 3342661) (lf 1417385)) (node (lf 97318524477583) (lf 53332555816989) (lf 138548129792016) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e234ec3870775 0x17ba10ac2150436 0x85610a85e90426 0x1a1c2f4c3730cf1) (w 0x193234fc6970c73 0x178429544d589aa 0x454350c5690a57 0x1a9600f83648d47)) (q (w 0xbe2353c5e10ad1 0x35408a46a98d42 0x18d432e813f0d57 0x1441b246ad8d02) (w 0x15c628885708d5f 0x14c417d850f0add 0x1ace06a86548d63 0xc5235ac43f08a9))) (q (q (w 0x17842a546b787b2 0x1aee295859e8d73 0x157226ac4d50d1d 0x167429d455d8bc2) (w 0x11f235ec17d0afa 0x1a9c2a546bf8d4a 0x1b0e14b82908d83 0x119a362c31f06c1)) (q (w 0xe1c1f646c78352 0x1b2e01083668d93 0xd82366c33f0629 0x1b4618f86cf8d96) (w 0xfcc369c01d06c9 0xd2c35f46d58692 0xcf619e83648d7f 0x822299c5110a65)))) (q (q (q (w 0xdec2fe46d783a2 0x1a4c27286be8db3 0x1b6e12682ba8d7f 0x14ba36ec21305f5) (w 0xa4236fc54f0b8a 0x134c33e46e1810e 0x35408b46e38d1e 0x1932373c13f0dcb)) (q (w 0x1bae33e86e989ae 0x7e2376c01d07e5 0x4ec2fa46ef837a 0x58c09346f1827e) (w 0x14d42ea85548de7 0x4a22aac17d048a 0xe9425a46f58142 0xbd237bc383077a))) (q (q (w 0x9c426542f58596 0x1be636f811684e3 0x1bee09c808d0231 0x15a237ec265049d) (w 0x123423e46ff8aba 0x1c0e0c884568e03 0x1c1617c86a10231 0x1c1e2ed85dd0b41)) (q (w 0x48a384c09d024d 0x16942d1470b813a 0x1612386c56f0b47 0x17742b545858b8a) (w 0x17842c9470f8bb6 0x158a389c59f0e23 0x17742af47158a1e 0x166238cc52d0e2f))))) (q (q (q (q (w 0x1c442ec47158e2a 0x105c19d83f28e37 0x1ade1e986b68e3b 0x7ec2a7c50d0a9d) (w 0x1ae42ec456d8ada 0x144c2a581fa8e3f 0x1c8612082b68a97 0x154a2c6c5e10b19)) (q (w 0x71410245538a22 0x1c8e0c88294838b 0x176a20bc4170629 0x143c29845db8bba) (w 0x156c2eb85368a1f 0x154092453182fa 0x156e2ba830c8a6f 0x14f2392c3d70dd5))) (q (q (w 0x1af2285c17d0a16 0x49212fc30d04be 0x8c15d453d80a6 0x7c16046bd857a) (w 0x1c3638682f88e4f 0x4a2394c1d10405 0x154330472b80a6 0x1cbe0e8847c8e5b)) (q (w 0xbe2398c43f08f5 0x17842c147338ada 0x1cd62ee85948b07 0x14ba39bc31f06cd) (w 0x15c1b347398b0a 0xea408180848e77 0xcfc1b2473d84e6 0x1d061a483ec8e7f)))) (q (q (q (w 0x9c3a1c1910411 0x15c1b38365064a 0xb2c16486248e8b 0x1d2635881188e8f) (w 0x21214fc531053d 0x1b7c08c408584d2 0x125c252453183f6 0x18bc065861e892f)) (q (w 0x14342e1461f8cae 0x1a24201867e8a1b 0x7c423e45c38c3a 0x17842d9468983ca) (w 0xb340de82b88e97 0x1d3e2b682fa8e9b 0x48a2e4c5e10b91 0x16ca2f0c09d02aa))) (q (q (w 0x1c3c17b45b38d4e 0x1d4e3a585d88ea3 0x1d56132826d0579 0xbdc3abc6ff056d) (w 0x1d6e2ea84fe8eb3 0x1d760be80010a6a 0x1b0417c41bb8376 0x13fc000475f83f2)) (q (w 0xd241b244ff8a02 0x1d862ee854c8a03 0xe74216455f8abe 0xa6614c86108ec7) (w 0x18f237fc6ff0571 0x15923b2c65d037a 0x120427145118a22 0x1d9e2ae85d88acb)))))) (q (q (q (q (q (w 0x1da6011802508fd 0x1dae00f802108fd 0x105a3b6c37b0ced 0xc641b044138826) (w 0x1dbe2e285b6882f 0x7ac10245618ac2 0x68c102477183ca 0x1dd601182088ee7)) (q (w 0xae23bbc1bd08e5 0x16d22b0c4730ac2 0x17542c445b58ec2 0x17542c045898aea) (w 0xce618683390aea 0x84c31d82110bf5 0x120c271458183ea 0xf5418c83be8c77))) (q (q (w 0x1de61bb866a8ec3 0xa423bdc38707e9 0xda23bec195034a 0x103418a477f863e) (w 0x1e0e16686168f03 0xc523c2c3a30629 0xaba3c3c3d107aa 0xe7418a478982fe)) (q (w 0x1e3620587808f17 0x8223c7c4370249 0x1df414a479183a6 0x144c2ec84e28f27) (w 0x43ad85748a27 0x9d42654575861a 0x41a3cac4ed0eb7 0x4923cbc03305ce)))) (q (q (q (w 0x93414a4799808e 0x1e7612682c08f37 0x4923cfc2d7057d 0x10ca3d0c04702c6) (w 0xc4c214470d8e1a 0xe1c1de4427884e 0x1e8e1d384b48853 0xd823d2c38507e2)) (q (w 0xd541f847a7868e 0x23c08a47a987ea 0x1eb612684ba8f57 0x14b23d7c4530885) (w 0x941f647b18bba 0xb4c17b47b387e2 0x12661ac84988f6b 0x164a3dbc0e90579))) (q (q (w 0x11ba289c3e30a26 0xcbc00947b98906 0x16563d885948f77 0x1ec606a83e70d56) (w 0xf6e1ee83db0629 0xf7619b80cd07cd 0x16de2db85c50b2d 0x171619b847507c6)) (q (w 0x1ef613582750575 0xf023dfc0cb0229 0x1dcc10447c1863e 0x13ec27982f08ee7) (w 0x1b4e01286d28f87 0x1f161f287130865 0x49a3e3c1b10021 0x12da3e4c04f02b6))))) (q (q (q (q (w 0x56c08f47cb849a 0x14cc3d5411f808e 0x1f3e0ea879c8f9b 0x1f460c7845f08ad) (w 0xc323e9c5a10865 0x154094457f8afe 0x1f5e02583648fab 0x1ed235dc6bb0229)) (q (w 0x4923ecc5a70ae2 0x5cc21c47db8042 0x1f663ec84328fbb 0xeea3efc2cd056d) (w 0x65414747e18646 0xa3c0c081948fc7 0x12ec13584ca8fcb 0x1fa621f87e7896a))) (q (q (w 0xfca3f5c2a5051d 0x115a3f6c47f0046 0x15e418647ef831e 0x1fc619084548af3) (w 0x1b1e22a86c708b1 0x11fa3f9c2750579 0x1fd61a586a58d4a 0xf9a231c1a908c5)) (q (w 0x15f418647f781aa 0x16262c4830c8afb 0xfd22ccc5a50b31 0x1a9c2c947f981d6) (w 0x1a9e1e887e08b27 0x11ec3fdc02708f1 0x1cc421f87fa8ffb 0x1ffe18f83ba8ff7)))) (q (q (q (w 0x45a400c76709c1 0x69c0094803807e 0x1e561d38794900b 0x2403c0530f21) (w 0x142400045078a0e 0x140e28180008a13 0x5f2000c5050001 0x14e40be45058a6a)) (q (w 0x5f629d817c8a6b 0xc3229cc5770619 0x174426c430d8af6 0x13662e984d88a77) (w 0x149a292c5dd0a49 0x15cc29445278b4a 0x15ce2ea85a88a53 0x151229fc5d50a7d))) (q (q (w 0x175c28145458baa 0x14e62eb85388a07 0x15e229ac5cf0a69 0x170400045778b9e) (w 0xc362e0830c8003 0x146228bc59d0a2d 0x167428f45198b3a 0x14862ce85208a3f)) (q (w 0x141a2bcc59d0b21 0x16742be45078b3a 0x15662b385588af7 0x1f7a284c5670a11) (w 0xa2c37e4567819e 0x15f616482f68517 0x12ea2c8c39d0f45 0x45a1cfc4b7073e))))))) (q (q (q (q (q (q (w 0x142a2cec35f0e72 0xcd41b245a585a2 0x138c38d83e68b53 0x17061668403019e) (w 0x20a2e7c40307b9 0x4242e8c10d04e6 0x175612686bc8ba7 0x1b0a2ebc37d0971)) (q (w 0x1c6c1f245dd8482 0x120c19b85128d87 0x1f7e2ca83e48f47 0xb3406786c309c1) (w 0x16162c2835e8d87 0xbf62ef857105f9 0x13842b384ad07c9 0x202e0f4849a9013))) (q (q (w 0x904370480d88fe 0x122c2bd85be8dc3 0x203e0af87088b7f 0x159a361c4030d85) (w 0x100c25784a91002 0xcd406483f28953 0x20461be83bc895f 0x202620180cf1011)) (q (w 0x204e066840307c9 0xdfa40ac14b0e19 0x2741de45898b12 0x10842118314902f) (w 0x108e0a882f68843 0x122a40cc38d0775 0x117422a448b8b7a 0x206e21f85bd863a)))) (q (q (q (w 0x11e240ec09d077d 0xe0c25a481f887e 0x131c25b44c5898a 0x20861a683f2898f) (w 0xd0423c482381c2 0xb940c24825891e 0x20a61c387b2904f 0xeea415c50b0b61)) (q (w 0x1c1c219482d863a 0x3ac410470789c2 0x20be00581b69043 0x115a3f6c34d0fd9) (w 0x1f92418c459065a 0x20523f2c4cb04e2 0x99c12848338592 0x20de1608835857e))) (q (q (w 0x75441cc0df057d 0x20f606487209077 0x20fe16b81cb057d 0x2062420c3d70871) (w 0x1eca40cc311063a 0x93414748438716 0x1f7e3ef8114908b 0xc52423c50b0b99)) (q (w 0x106620c8849882a 0x11e423f83591015 0x14d42a381be9017 0x151e0c98456837f) (w 0xa54149826504a5 0x213616582f69097 0x312427c2cb05f1 0xb2c38648518016))))) (q (q (q (q (w 0x1d463a884e08e1b 0x214e12681cb0575 0x1f8a42ac24d0579 0xb344044857849a) (w 0x13c0ab81249013 0xc7c1a4836090b3 0x1b2e36586c490b7 0x1b1242ec41907e5)) (q (w 0x9642aa485f8696 0x218e0ca829290c3 0x130a432c0a10fa9 0x1e122e5c57b0b96) (w 0x211c261486786aa 0x98c1ca85ca908f 0x21a61a5836484c7 0x98c26e486b8096))) (q (q (w 0x94092426389c6 0x138c24084a490db 0x21c618c86ce90df 0x492439c267049d) (w 0x131418a48758da6 0xd543c548778882 0x21e612084b68f17 0x1b1a43dc39b0719)) (q (w 0x64a43ec4550662 0x1adc40e487f8346 0x220638a82b8903b 0xa3a441c3190775) (w 0x26c09348858482 0x222606783e4910f 0x126a445c43f0d8d 0x139627284cb0306)))) (q (q (q (w 0x812446c0d90249 0x1c32447c47d0942 0xc7c26a470d87fa 0x73c15f48918dd6) (w 0x22561b986429127 0x7741a9839704bd 0x77607980f1033e 0x191a12fc0471119)) (q (w 0xdcc323439786ea 0x10243ec48978c96 0x192626686488fb3 0x138a44cc43f08fd) (w 0x2254325489b859a 0x22560ea82c08c97 0x7e244ec05706c9 0xb6c0c2489f8d82))) (q (q (w 0x34428448a185be 0x229616782f69147 0xb3c17b826109c1 0x834107850484c3) (w 0xb2c37f884e914f 0x107c20e83148dff 0x20ce1ff88329153 0x22ae162829b05ed)) (q (w 0x22b6106820f02f9 0xafc457c2670581 0x21fe0ff887e9163 0x12d2459c3ff0f89) (w 0x22d621f83a50736 0x82245bc39b0711 0x1e020cbc773032e 0x63422b47818746)))))) (q (q (q (q (q (w 0x22ee0ac81249173 0xf8a1cbc3970bd5 0xaea2f5c4330e26 0xb9c41347138496) (w 0x207c21f880c904f 0x22f60c68202901b 0x61245fc0cf0e99 0x45a460c2ab055a)) (q (w 0xc6c18a48c3819a 0xd6423e48c58e3a 0x23262788632918f 0xb343a687670c75) (w 0x104e20983f08e9b 0xbc23b3c2d30ea1 0x23360f588cb84ce 0x93a43dc87b077d))) (q (q (w 0x233e25d84b504d6 0xf041de832b0645 0x234e1bb85f491a3 0x12ea46ac3870975) (w 0x235e1c384b504d6 0x12ea0ecc1d90eb9 0x1d761c388d7049e 0x65a46cc1910525)) (q (w 0xd9c1b2831f004e 0x11640d4819291b7 0x1cfc18a445588aa 0xb0416a825091bb) (w 0x157c15a4251857e 0x23862da847291bf 0x492471c31f08b1 0xc7418a48e581ce)))) (q (q (q (w 0x23a618f845491cf 0x6040d282530521 0x1412475c84b032a 0x154c0fb48ed8a8a) (w 0x1b0636081f691df 0xd9a478c31911b9 0x202c1f948f3876e 0x23de0f8849a91eb)) (q (w 0x1d7a47cc31d077d 0xe741f948fb8586 0xe2a47ec7f90716 0xd5c23f438b873a) (w 0xdcc33048ff88f6 0x1142f349018cca 0xf42f849038082 0x1992481c9030c56))) (q (q (w 0xe5c321490586e6 0x241e01c806a872f 0x17ba480c9010cd5 0x24263328629027a) (w 0x190a485c3730c59 0x10242194643912e 0x2436248847a912f 0x23fc23d88f7057d)) (q (w 0x88c10e818491ef 0x244607482c0921f 0xafa489c01d0409 0x244c15f491581ca) (w 0x100c17e863a922f 0x199217ec2d3028e 0xe7c138491986f6 0x13dc3324271896e))))) (q (q (q (q (w 0x19941ba86609237 0xdd42f7491d8bde 0x24864188320923f 0x116248cc9190bdd) (w 0x10fc22b4923887e 0x249e48f8660924b 0x19aa494c26d0575 0x694101492b89e2)) (q (w 0xe741c4492d8356 0x19541ba8650925f 0x125423d49318bda 0x70c3b882be9267) (w 0x24a61328928926b 0x8060d581a50401 0x18923b6c3750ed9 0x17ea49bc3fd07fe))) (q (q (w 0x16142cb493986e6 0x1f122c2c3e3062e 0x1de4396493b87fa 0x43c0bb472d8bde) (w 0x24f61ba85fc8ef3 0x1024341493f8cf2 0x1a5a341c9370c36 0x7c15f49378db2)) (q (w 0x1dea4a0c0e5024a 0x12f42eb49438042 0x19cc46986848baf 0x1db449c85f08d0b) (w 0x10aa342c6850edb 0x170a469c30f0622 0x120c31845c38d06 0x1a0e05183bc8c63)))) (q (q (q (w 0xf9a49cc00d0181 0x6f42384945866e 0xcc419586b488e3 0x25260c7824e928f) (w 0x151a4a5c45f0949 0xa4c127494d88ce 0x123c22e8314929f 0xbac0c182ec92a3)) (q (w 0x18441e4868685d7 0x1f824a9c67d05db 0x1bd24aac3bb065a 0x7c101495780a6) (w 0x256e129828e92b3 0x81a46dc05711b5 0x39437a495992b2 0x116c29c85ae92bb))) (q (q (w 0x54c31645af833a 0x31a378c6f10bce 0xf543c0495f80fe 0x1bc637889088f03) (w 0xbf2254c2cd0951 0x132c25b42fd8436 0xc8435a4909873e 0x258e2d1843292c3)) (q (w 0x259615282a10309 0xefa175c2eb04f1 0x176c31d43238646 0x9c1b249678b42) (w 0x25ae0a2861692d3 0x119a4b6c0231225 0x17f24b7c4571062 0x25ce33c897186ee)))))))) (q (q (q (q (q (q (q (w 0x48a4bac4b30885 0x20ac22d49778136 0x11ec47f849a9057 0x2486490845892f3) (w 0x19ba4bdc33707d1 0xccc009497d87fa 0xb5c16a81848667 0x260616a86bc92ff)) (q (w 0x9c24c1c09f0521 0x16dc23a4985849a 0x24240c784408b6f 0x26261268845130f) (w 0x21124c5c41f0f0d 0x6124c6c8570346 0x100c340498f848e 0x9415f49918c46))) (q (q (w 0x26562d484729327 0x14224cbc3870969 0xd343fc49998116 0x267611682049337) (w 0xb0415f82df131d 0x268619a847c933f 0x1e124d1c02b01e9 0x1e161de83c10656)) (q (w 0xaec160801d0ee1 0x25e40f6847a8ee3 0x269e0d7896e934b 0x25a24d4c191051d) (w 0x63c4c749ab803e 0x24824d6c2910526 0x175c27049af831e 0x88c45e45d787ca)))) (q (q (q (w 0x24a449681849363 0x1fce3f987ca9253 0x24b601180270ef5 0x186a4d9c2a50309) (w 0x26d608b86e50196 0x23860de88e10ddd 0x1ec22b0c1bd0ac1 0x35430949b7866e)) (q (w 0x33430a49b9819e 0x7e436f86e49377 0xfc24dfc03d137b 0x27061c387a90f0a) (w 0xcc619683310d39 0x1a74227834912a9 0xcc418a88670b22 0xe1c1f887a90ef6))) (q (q (w 0x11fc4ba82c08663 0x113e3fc80eb03aa 0x24ca433c24b098d 0x84c17c49338396) (w 0x11ec25089a492ab 0x11240ce845a8943 0x116e02285308893 0x10921d2c3a50991)) (q (w 0x25d608581070072 0x91426185590b99 0x85433544c384b6 0x6b411e42158b02) (w 0x80a11ec06700c6 0x1b6a144c2bb0512 0x12e22acc2d70392 0x1344ce4581849a))))) (q (q (q (q (w 0x1e260c187888b9b 0x45a4d2c88107cd 0x4924e1c0d5007a 0x6f44df49c582ca) (w 0x2726202857a938f 0x245a2d2c2cf0b49 0x11ec4bc84a103e2 0x8c3de49cb83a2)) (q (w 0x101c202857e939b 0x21e625e8878939f 0x1ef24e8c5a509bd 0x1f2c126890903aa) (w 0x272620389c893a7 0x256246fc8df03ed 0x6444d349d58322 0x622381c9d50e06))) (q (q (w 0x160fb81f9000a 0x101c20283730671 0xce631d837907fa 0xce2202c1cf0ee1) (w 0xce617c856b0bb6 0x12203c3950865 0x452002c5050a7e 0x10fc3714505810e)) (q (w 0x269e1a487d68ee3 0x8124ebc04d0249 0x1240e249d983a6 0x1fc623387f0838b) (w 0x113a4edc04b06cd 0x68c2a3444f869a 0x2212251c4a308ae 0x122a442c191052e)))) (q (q (q (w 0xe7c1c4448b8a6a 0x1cd42eb45358976 0x25427f45d78bb6 0xc1938574812b) (w 0x13841a9839900da 0x3c408b81150866 0x143c2d185d901e6 0xadc2b1855d0a4e)) (q (w 0x1b616680cb0812 0x22221a9c59507b9 0x9f415b457587fe 0xa0c15a49dd85ee) (w 0xd1c352428383ee 0x1ae42ae82828d4b 0x9f413f88de8507 0xb2c141856905ea))) (q (q (w 0x246048809484fb 0x7e204ac1710615 0x3542eb42838dbe 0x9c414842f587fa) (w 0x35439082f491bf 0x14e42c783ce85eb 0x120c19c84728a73 0xbe42b4874b037a)) (q (w 0x130a19cc2cb0426 0x6f415a407980f2 0x172c0bd825b0b7e 0x138c2708351072a) (w 0x15ac193855d0bb6 0xb2c17c870d0ad2 0x1dc430417b87fa 0x19a03bc2b9056a)))))) (q (q (q (q (q (w 0x1b8415b42b5806e 0x15a4295855d0d56 0x1fba1a8c0d505f2 0x92426343958366) (w 0xa3a263c43f0987 0x1b922c7c26704da 0xcdc3bb45bf808a 0x1bbc2af82b88dc3)) (q (w 0xa8c4af455f837a 0x1fbe26786988eef 0x277e34d83fd0d01 0x267a41cc1cf1071) (w 0x79417849e181be 0x7f24f1c2bd0582 0x1aea4f2c1190dbe 0x1aee3e284330762))) (q (q (w 0x1aec1d683af0fbd 0x1f7e02b87728d77 0x13824f3c019021d 0x87c10249e987fa) (w 0x27b614c864c93d7 0x46214cc2990cd9 0x27c604789ef808a 0x27ce112818b040d)) (q (w 0x123634b848d0d25 0x27d610880410ebd 0x17ca4fbc3730d2d 0x230a2ffc5ff07fa) (w 0x35435d49f98a66 0x27f60c7895a93f7 0xbec0c382970525 0x63c42249ff83f6)))) (q (q (q (w 0xad611982b49403 0x18a501c0370219 0x1aa502c02d0096 0x16944e74a07805a) (w 0x282e05c806a9413 0x7ca135c26b0309 0x35431f4a0d8586 0x283e01c81088c7f)) (q (w 0x2fa174c2e91405 0xff44fd4a0380fe 0x284e340869b1423 0x116a50ac7650d25) (w 0x152a50bc27f0502 0x21422a5c569050e 0x146c04c48518552 0x1c5c2b489dc8a37))) (q (q (w 0x260a4eec52d0a56 0x30a50cc2a30492 0x21440c282a300fe 0x273e1b789ce9437) (w 0xdc0e5849103e5 0x52c0a985e4943b 0x28863f7867c943f 0x19d633a84830ced)) (q (w 0x11d208fc0d9023d 0x4cc30b4a238e96 0x2416482866a944b 0x1fda1eec3ff07b9) (w 0x6122dbc1bd0b6e 0x134432447f783c6 0x289e06581168c93 0xf7409989f90b35))))) (q (q (q (q (w 0x19740de869287bb 0x64e0c9896e93f3 0x1a6c31188bf0d01 0x8fa45fc65d0d26) (w 0x1a2a0c1c1810306 0x4cc3df468b899a 0x4fc09c86069453 0x4fc0a886029457)) (q (w 0x28be0478610945b 0x207a518c5e90d2d 0x1972519c89903d2 0x27c43084a359426) (w 0x28de2d385330c6a 0x28e634d84090c45 0x28ee30c84090cf5 0x189433d80451185))) (q (q (w 0x288450086e29187 0x18240a286189403 0x183c0a286208c13 0x19ec33a84e2828b) (w 0x19e427c89f68c33 0x19d605282908c43 0x28de0558a370cf1 0x28f60b6822f0615)) (q (w 0xb9c34b837b0bfa 0x288433a8249030a 0x13e451c80ab0756 0xdc369810c947f) (w 0xc1c34b837b0bfa 0x28e40c282e709f2 0x28fc520c2a107ee 0x28dc2194a3f8c42)))) (q (q (q (w 0x1ee43494a37947e 0x16b419a8347087a 0x197434b88a306ca 0x10c26784d309f2) (w 0x23c3d581190076 0x167c3a585a70a66 0x18d451b8a3f0866 0x10c09c86348087)) (q (w 0x10e09c8a350d36 0x1b8c0c780a50525 0x10c15283ab0156 0x1a6a021c3c909b6) (w 0x19d2021c04309ea 0x3243e645ad849a 0xbfc21982bd0b4e 0x4e405585ad1482))) (q (q (w 0xeac510824d0792 0x16b627a86210086 0x10c2d682a51401 0x10fc4e940438756) (w 0x19d616b88528b5b 0xd1e1a386d30ef5 0x11043f385910e81 0x19f41c3834710b6)) (q (w 0x22fa1a3c0430c42 0xc2a3a0c52d0e2e 0xb9c51e47ab904e 0x228e22983c08f9b) (w 0x28a431149d38526 0x24da3a0c7410cba 0xc7c4ed4a3589f2 0x8bc0178064946f))))))) (q (q (q (q (q (q (w 0x12c4ed87bb030a 0x28d451b87e30492 0x188433e80ab03ea 0x21f41df4a378086) (w 0x1f0418f84b3147b 0xbc3dd8060947f 0x26cc49b89db0096 0xc1c27c82a10156)) (q (w 0x26d432e402f860a 0x18840178a368543 0x17cc06a85ec805f 0xc1e08c8115007a) (w 0x26ce310886b1469 0x1fae0c089870fd5 0x1d040b6802d00cd 0x21c49b82350096))) (q (q (w 0x26cc27c8621068e 0x12c46e4347805e 0x21c422089370dee 0x26cc3f58347147e) (w 0x188401784f90cfa 0x21a43b6402f8086 0x5c00e8061068f 0x1af43e781a70606)) (q (w 0x21142d687e3131a 0x93427c867512ca 0x26042ac81848ceb 0xa944c446f7849a) (w 0x19d43a0c9810dee 0xbe0fa802f049a 0x19d620480cb0e99 0xfba46ec04b0efd)))) (q (q (q (w 0x1b431143ef81c2 0x28ea036c65d0d36 0x28f24c3c43306e6 0x1b443b6498d863e) (w 0x19e41a588dc9367 0x23764d9869706e6 0xec02287370cf1 0x26ce0fa8a1513ca)) (q (w 0x21f4363885b1031 0x61c4d946c7863e 0x4e446e844512de 0x1334347487d810e) (w 0x21f44d9c69911bb 0x10c33e84f9005e 0x1a0406a893a90fb 0x1f0418f837d0f4e))) (q (q (w 0x1e9e09c83730cf2 0xf0c1df831f0bd1 0x197434d86970f4e 0x10c27c867d10fa) (w 0x11144c686208f4f 0x19f427c802f0f4e 0x26ca3d3c87d0086 0x1e9e3d387c1805e)) (q (w 0x26cc43ec18113f9 0x1e9e01787a7054a 0x61249dc2471301 0x21ec4e9483f907e) (w 0x3ac012847f0f5e 0xa4c12381d5107e 0x7441f487b8522 0x111449d834b0efe))))) (q (q (q (q (w 0x10c310867d0d8e 0x1f0427c87a7005e 0x19e429989ee8c43 0x1b1e34b89870b4e) (w 0x10ca346c4cd0d19 0xc2a3e0c40912ce 0x8d436382d902da 0x217c222416d8eda)) (q (w 0x21c0b686c791c6 0xa940bf818f135a 0x13e4021867d1366 0xbc09c87a70c42) (w 0xdcc36386788087 0x10bc0c789530d2e 0xa96266869082db 0x26ca363c1d508fd))) (q (q (w 0x10c31084f902da 0xf7a017c0ab005e 0x10e1de83c10656 0xba0b6c9630ac5) (w 0x2612017c63509ea 0x1842195c8530882 0x5a43d543c1805e 0xc3c50c87f08c43)) (q (w 0x10fc24d81850fea 0x1db411780948f4f 0x1e9c0f88a330696 0x25627c843f0ffa) (w 0x32407086bb0d01 0xb4088810707ee 0x286403f82e50cfa 0x188a35dc18502e2)))) (q (q (q (w 0x19d634b86930cea 0x13e43d5c65d0d36 0x28d41e080950d76 0x25427c86748d77) (w 0xf0451a86bb0f9a 0x19643e086148ceb 0x25427c86750cb6 0x8bc18582c30f9a)) (q (w 0xf0451a81710d76 0x7b418546758d36 0x10fc3fe87a703e2 0x1c7c26e41ed89f2) (w 0x61c25e83f703ee 0x82c14782790222 0x92403f82e5005a 0x1a4c0c286210906))) (q (q (w 0x1f340fa8a150d2e 0x1a6c0f684f90c43 0x4ac0998a350c46 0x26ba33ac3c10cea) (w 0x281a35dc43f0fea 0xbbc185471f82d2 0x8d438f817105df 0x5fc0c089370016)) (q (w 0x19d61e0867509f2 0x4441a28023118d 0x2fc35b805f020e 0x1fc510809f1436) (w 0x1f3402fc87d030a 0x5a427c830b126e 0x19d4308887d104e 0x4cc311471f805e)))))) (q (q (q (q (q (w 0x260c120806c8f4f 0x19d430887a71442 0x17a238fc71f005e 0x288434b809f131a) (w 0x13e4308871f088a 0xa4a33ac02f0cea 0x1aee0c786bb013e 0xefc51041ed83da)) (q (w 0x17f401e8531010e 0x61c3d785fd027a 0x60c0f1895b0942 0x209c185820b047e) (w 0x60e0b483c303ea 0x1f34413805f0615 0x17e0b481ed10fa 0x260c061807f04a5))) (q (q (w 0x17c0c1423f813e 0x17e0b481ed10fa 0x2561e086bb0129 0xef406183a10109) (w 0x5c4510809f1306 0xf0402f8095146a 0x17e27c86750786 0x2160b886210d35)) (q (w 0x8d4030804b1461 0x5c401680850016 0x13e449b83c10f56 0x8fc510408580be) (w 0x18443d581710786 0x13e402f8085126e 0x218a02fc02f0cea 0x612042c6e3013e)))) (q (q (q (w 0x60e3f180958492 0x60c0058235140d 0x60e0fa87cd02e2 0x7b6311813300d9) (w 0xf040fa805f0109 0x5fc11a82ee810b 0x60c042823f8302 0x28d41e0817100be)) (q (w 0x17e31a805f1366 0xbc02f82a70c21 0x2634518402f89ea 0x1efc355861a80bf) (w 0x21140c786f6810b 0x21ec222805e8307 0x60c04f89ad02fe 0xbc1e082a709f2))) (q (q (w 0xa9c01781831442 0x260c500405f8782 0x26cc153824d10ae 0xbc0fa83c100be) (w 0x9342d68740805f 0x72406f879e80bf 0x63c0d784568307 0xa9e117806684a7)) (q (w 0xfd2177c6f903f1 0xc2a1e0c3f30ec6 0x5b2310c2d902d2 0x10bc2e188bf12a6) (w 0xd2402a836482db 0x1aee1b3876c8ceb 0x48a29bc0d90a6d 0x1543b646f781b2))))) (q (q (q (q (w 0x6140128a328df3 0x9240c7876b0dea 0x10fc05082910526 0x1d0602a88688e3f) (w 0x159e2b387151111 0x21d23b1c16104bd 0x5141b98609009e 0x39c29a414582da)) (q (w 0x11c0938125051a 0x5b621f871f12de 0x512304c04711c9 0x11c30481270142) (w 0x5843b1823f02da 0x51627c8a35005e 0x1b8a0b6c04710d9 0x5140ca82930142))) (q (q (w 0x5840fa8763047e 0x19f20a2c02f146a 0x2840934195899e 0x514510823f808e) (w 0x51651a802f02c2 0x1c7e091801d024d 0x5140ae87638136 0x15439b4145805e)) (q (w 0x1e9e07389c08f3f 0x259238fc0a10e3d 0x11c0928017054e 0xbc51a8161028a) (w 0x17f40208678828b 0xa9e0da83328083 0x71210ac1f50429 0x55c12f41c5843e)))) (q (q (q (w 0xcce12387f284bf 0x26223d5c2331439 0x10fc25a47af8302 0x1eae16f87aa8f83) (w 0x48a3ecc14b0fb1 0x1f3c3f547e381ca 0x93402f885701ca 0x51401781f51442)) (q (w 0x28842ac896480bf 0x1bd202fc14500be 0x25722acc1610df2 0x5140178559023a) (w 0x5143f1805f09f2 0xbe017805f0142 0x22ca02fc1e90309 0x13d4017411d819e))) (q (q (w 0x1a1a017c4fb0d0e 0x7c44bc414589f6 0x15660c5872883d3 0x18d237cc19112dd) (w 0x25cc34b41ed83da 0x1b603686868e53 0x20423f5c82d0629 0xbc31e47f18786)) (q (w 0x62c4bf86bc805f 0x25923f9c24d108a 0x13d43f982ff0656 0x243a195c02f1366) (w 0x64414789d5048e 0x25940e182888fe7 0xcac3f9830505fe 0x7fc35d4289805e))))))))) (q (q (q (q (q (q (q (q (w 0xa4425d828f0772 0x1104371890f0492 0x26cc27c802f0452 0x88c10e80948657) (w 0xa3c0ff8346812b 0x8a44d9832b012a 0x81204ac02f09f2 0x1db402b8365004e)) (q (w 0x13e4017809503ff 0x9240e281848447 0xa440b880a48657 0x5844ac818b0656) (w 0x25418589b30446 0xda45184347805e 0x110425d83698772 0x12410281d3004e))) (q (q (w 0x62c1958291068e 0x2544d9822312b2 0x256204ac02f09f2 0x244c4a1432b8316) (w 0x19a1a3c92d040a 0x1aee02482050032 0x1aea3b6c04913b1 0xbc04a83010606)) (q (w 0x25627d86870446 0x5400e810703d9 0xa2427a8791100e 0x9a418083090482) (w 0x27544878249088a 0xbc0c88703051e 0x13ec343809509f2 0x25940e281fe812b)))) (q (q (q (w 0x254182802f09f2 0x18a2017c4fb0d0e 0x17ba04aca2b145a 0x544302414f829e) (w 0xccc48441c58c9e 0x9343e7844103db 0x9343be879a83ff 0xa26070885c8447)) (q (w 0x1f2c29a84ed07e5 0xaf41608441004e 0x804422428f8f9e 0xb8400e81850316) (w 0x73c36d82c105ba 0x9341474201849a 0xc260238128851f 0xcce18c871d0629))) (q (q (w 0xb0415e81b911f5 0x39406f861289db 0x1b0636082f88d77 0x8f4006842105d1) (w 0x12c0b3802d00c6 0x53e0a786068e3b 0x1df609589770f32 0x1b8a3c8ca250c51)) (q (w 0x204602987f38dea 0x73c160824d1365 0xe440558042905b 0x162c28e837f0132) (w 0xc03a85090002 0xdf429986ab0dca 0x10bc21987c50b4e 0x59c083404381aa))))) (q (q (q (q (w 0x52c09f861280eb 0x4fc315437f8f22 0x106c1f843918cc2 0x162e1058958885f) (w 0x1eb401d802706d1 0x93422084ed0582 0x1b8c4d982230f9e 0xda634b863d0426)) (q (w 0x19e41bd886b0bf9 0x1a6c19c869306e6 0x1e461a485e88c57 0x21ac3d6ca150571) (w 0x15a42fe86790aba 0x33c17c837b06e6 0x197431e82130592 0x1f3e12f86d88f8b))) (q (q (w 0xf9c22588ef0b35 0xc641b183350b6e 0x20c08783f70842 0x17f401d802d0e3a) (w 0x131426189c7137a 0x1a3c2208693142a 0x19b434b863d0426 0x197406a89b30dc6)) (q (w 0xd2c3eb8936821f 0x188c3e78635021e 0x19b432e862b0f8a 0x43e34b863d005e) (w 0xadc04382410f25 0x15a4295855d0d5a 0x19e408782c305f2 0x1f3c31a80d506e6)))) (q (q (q (w 0x188c31e865d0426 0x19b41b486810f8a 0x1dea087c697005e 0x26cc08783638f22) (w 0x20b4087c6970dc6 0x169c29986ac86d3 0x19740218433010e 0x23c2021c6350d02)) (q (w 0x112e1de83bf0706 0x112c04385a90f61 0x197431a80430786 0xcfc43b40438d02) (w 0xd9c1b288690632 0x10c1fe869b00ae 0x19b413d80570dea 0x1b8c1b4810f005e))) (q (q (w 0x1a3c26684d31366 0xd8c34b85e90d02 0x43e34b86e31366 0x17a2147c28f03fd) (w 0x43e08786970da6 0x188c2fe825f0c69 0x43c0a58153027e 0xc8a087c02f0cda)) (q (w 0x23441c683110736 0x28402a822306c7 0x19a1b4c6f512ae 0x1244ce444b82ce) (w 0x18ae27881fe8b6f 0x1c763b584a10409 0x74422084f103d9 0xcaa0f6c24d0582)))))) (q (q (q (q (q (w 0x74c38e432b844e 0x89c0c582028e3b 0x1bbe02286ee8f23 0x9400e8023111d) (w 0x54c0a885e28f63 0x1df404d87990f8b 0x1df609581230256 0x106c1a684410fcd)) (q (w 0x10923ccc3f107ea 0x5242f747cf8b22 0xa3a0a4ca1f0c2e 0x13c434d428f86d2) (w 0xa3c32e817b06d3 0x17f410889b3094e 0x1a043be810f093a 0xa3e017866d0c7a))) (q (q (w 0x204414780470fe5 0x1b8c05089c0851f 0x1c02147c28f1366 0x1a4c0dc869b0696) (w 0x8444e382ef02f6 0x35409f849d007a 0x131434d417b8c6a 0xcfc18c83fd062a)) (q (w 0xd941b380430882 0x5ec2fe804b10d6 0x1a042538635027e 0xb2c17a417b8cba) (w 0x14b41b482ef8e2e 0x19740bd86790b7e 0x1a0437184d30c56 0x4fc347810f04f6)))) (q (q (q (w 0xbc336828f0c6a 0x16720bdc9b30c7a 0x2794311844d0196 0x19e43d280450f32) (w 0xd240438441142a 0x1dec4e08335069a 0x1a3c31e86e3070e 0x26cc0bd862b0cba)) (q (w 0xa3c31a813f021e 0x10a0bdc02f0cda 0x129c31a813f00ae 0x200c2db85fc8087) (w 0x166c4d285330372 0x113606a8945066e 0x1a4c0e985b7127d 0x1b8c0218679089a))) (q (q (w 0x9ec34083fd1426 0x1a6c1658635027e 0xbc336865d09e2 0x235c0c24043821e) (w 0xd1c1a682210882 0x7b402186e30ef6 0x43c0bd832b1366 0x177415b4043851e)) (q (w 0x5ee2b7856305ee 0x1bd2147c1cf0581 0x3ac47e432b8da6 0x11365118568868f) (w 0x15b636e82130ad9 0x127a2cec7db07e5 0x7c43e145b78426 0x93407287268bbb))))) (q (q (q (q (w 0xe5443e462b92ba 0xcee19d8786872b 0x202a1a3c349068d 0x1c062c887e70f16) (w 0x1eca393c1470bc5 0x5342f2477d870a 0x1c9c300478b8286 0x1e66169863a8e4f)) (q (w 0x11ca3edc8e70d39 0x1e6432f44738906 0x1fce30a86590cb6 0x18f2408c0e50f41) (w 0x1e2c393482d8e86 0x18140a186148e4f 0x188c166869a8c0b 0x190614c8640907f))) (q (q (w 0x1a6c34b874d0c45 0x4c42f2474d8d26 0x3541f245e58276 0xc8e050832290a7) (w 0x17c21c8c3910ce5 0x17c6339866102a6 0x25122aac0730aa9 0x50c30d45938b26)) (q (w 0x4b4314460b8c16 0x1802096c6170c0e 0xb344d2461b826e 0x17c2166c337019e) (w 0x47c2f645f184be 0x193c0e28153013a 0x7161b98654823f 0x10fc1ac85910855)))) (q (q (q (w 0x1c842eb485f8ff6 0xc3c18884248e43 0x55404e86f690c7 0x21b649f868690d7) (w 0x21d627b842704be 0x1f14306814d0be9 0x285419b89a48f8b 0x3644bb48778d26)) (q (w 0x16544a2415582aa 0x10fc1ac87ce90f7 0x157439047cf8ff6 0x1932390c5690ad6) (w 0x21c140859902f6 0x15ac4db8945109a 0x19e434382ef0d26 0x21f6165863501aa))) (q (q (w 0x18f4447c22d13a9 0x231e09f86869167 0x19b41fb887d0c6a 0x354440885290fb) (w 0x19b416586351103 0xd641aa847d0372 0x1f841be839d084a 0x218c1fb887d0f9e)) (q (w 0x13e434084f710ea 0x107c47348758d36 0xdf431183bb083a 0xcdc24187a30b82) (w 0x19b434b82cb0d26 0x58c38f43bb87ee 0x21d41dd867890fb 0xc8e46983228777))))))) (q (q (q (q (q (q (w 0xc8c472c1590ded 0x21e427043238142 0xb2c3364879856e 0x1c4428885d910f2) (w 0x18d406a88530b36 0x1f9c1be84d50646 0xfdc1dd84410b22 0x27dc34343bb8d02)) (q (w 0x21d41dd869e90f3 0xeee43a869f09f6 0x12041be83350a25 0xfdc3fd87eb101a) (w 0x67c056829e8a27 0x3c442782610912 0x4c444d8085109a 0x18d429985290bb2))) (q (q (w 0x2224191859b0e22 0x33c1be827b0e42 0x217c31187e109aa 0x1a5c1dd83f711a6) (w 0x2b633682cb10ea 0x4dc2b1850f0d55 0x27c1208611056e 0x3541de84b9010e)) (q (w 0x1aac0cf85548a53 0x7ca2aac84d109e 0x1e4c39e8101043e 0x21440608777030a) (w 0x17f4308809f001a 0x1554095813b026e 0x144415b824104b6 0x22042cd81b90a66)))) (q (q (q (w 0x12f4294837d10a6 0x1c8413d88a9094e 0x7ce1fb82cb01aa 0xae41f381b91341) (w 0x177c2ec85110e22 0x120424481f309c2 0x7ce06a82cb07ee 0x27c35581370c21)) (q (w 0xf941be83bd010e 0x177c2ec85330e22 0x18d406a81f309c6 0x107c28984d50646) (w 0x19b416580ad083a 0xeec43a83f70d2e 0x13ec056c8750d3e 0x1f3c01784d483e7))) (q (q (w 0x1a041dd80ad03e6 0xdac1b78588815b 0x1c6c4a241f38726 0x1c5c17a425b8c76) (w 0x18c431942f58a5a 0x2b6056869a8647 0x2b21ddc1310c35 0x4fc3e94489886a)) (q (w 0x19b4343863505de 0x109c1fb83c310d6 0x122443183a307be 0x27dc27c8681015a) (w 0x2b624486870cf2 0x1ee2177c4830dc1 0x2b434d4489866e 0x144e1648622815b))))) (q (q (q (q (w 0x188a294c4f30159 0x1556343866d0296 0x1a7a056c4f10159 0x18b2056c0ad0a52) (w 0xdfc332861d0262 0x18d409f866c86ff 0x81a30dc6870a53 0xdcc4954631845a)) (q (w 0x53c33243738cc2 0xc7422a414f8f8a 0x257a38dc43f0dc3 0x1f9237ec24f0dfa) (w 0x109a390c7cb049a 0x10ec244477789ee 0x17641be874b0fce 0x196c16987f30f46))) (q (q (w 0x196432f86150c9e 0x1e6431147938ca2 0x176c34d86930d2e 0x19b44f682f70ad6) (w 0xc8c02284ec8f47 0x175c30c84e30192 0x84c17c856b0bb6 0xd4c46143238d2e)) (q (w 0x19ec31286950c6e 0x18a4066825a86a7 0x198433586690c2e 0x178a191c3530646) (w 0xd4e0a181471022 0x180435d87a10f15 0x184a1a9c11306a6 0x19b2276c6030286)))) (q (q (q (w 0xeec276435386a6 0xb0c4a0412d825a 0x1a6a1ddc71f0f46 0x1e8c276c62305a6) (w 0x1f0a30cc3f70cda 0x1af40c884050b1e 0x1014191863c880b 0x186412686bd0586)) (q (w 0x2b43bb87930776 0xc8e213843707ee 0x7fc3e589cd1211 0xc8c2208619049a) (w 0xfdc05687770f26 0xc8c1a9812c8647 0x2b43bb8793084e 0x2743f1432387ee))) (q (q (w 0x10dc213440582be 0x1a4c12d86968c33 0x188a312c6790d36 0x13b431a8625019a) (w 0x10141fb84ed8cda 0x2b43c98323084e 0x18d2191c3f70eee 0x189633686230262)) (q (w 0x196c24487530f31 0x196432f86150c9e 0xeec34146378ca2 0xeec20284ec8777) (w 0x189440b83528777 0x18dc2c086190776 0xe9c2c883d10876 0xfdc3bb8323073a)))))) (q (q (q (q (q (w 0x1a9a191c427015a 0x2b432e4353873a 0x10160ea847c8777 0x10ac1ac83550776) (w 0x234c213885f06a6 0x109c27d86810646 0xd4e38789548647 0xf7e43183a307bd)) (q (w 0xc8c27b815710d9 0x13b641c8930884f 0x2b430cc8390cb9 0x18d231bc32301fa) (w 0xef428780870232 0x128c0fc84b30aa2 0x612251c63d0416 0x128c0e484991296))) (q (q (w 0xaf40dc824b049a 0x2b44818931057e 0x13dc07b80fd0256 0x128e213863d0646) (w 0xbec32cc261114d 0x1c442b985710bb2 0x17141f1843d0b36 0xdf44f68693066e)) (q (w 0x934341866d0cf2 0x197415f82bd0372 0x129c1fb84a302ce 0x3f40958447015a) (w 0x109c31e832301ee 0x13b215ec6810c6e 0xf7c0b380fd015a 0x128e15e832309ee)))) (q (q (q (w 0x168c276c4330d0d 0x8442fe45738aa2 0x15cc15f81b903f2 0xf0c1fb8931123a) (w 0x128c31e89030c7a 0x2b415e83df02ce 0x13dc07b80fd0256 0x3de34d84270646)) (q (w 0x21b215ec0db0a79 0x6344ac43df89ee 0x20e416f82db030a 0xc8c1dd83df045a) (w 0x128e43d8116884f 0x167c1f181f30865 0x7ce296852b0e6a 0xef41df837d0b09))) (q (q (w 0x15c42ed86588b0b 0x15cc2d385a103f6 0x2442c283c30866 0x7cc4f78087050e) (w 0xcdc25180d30c9a 0x19e431a80450d26 0x18f434384a70756 0x109c27b83df04be)) (q (w 0x1a6c33683f70646 0x8e40d880608123 0xb040c2801f0f5e 0x3ec16d810505be) (w 0xc8c048824d0baa 0x1a041dd83df01ee 0x4fc08f862680c3 0x1f12048c64f0caa))))) (q (q (q (q (w 0x34e12f8123013a 0xe42082c4f70d0d 0x34c48f411f8be2 0x13dc08f80db04be) (w 0x14a419180f700c2 0x2b427b8091020a 0x1354030c32300c2 0x24406f81ec8123)) (q (w 0x18405683230cba 0x34e39084d48123 0x164405680910cba 0x18627c80610882) (w 0x107420f898b0fd5 0x165c3b784888123 0xcdc1f1869701ef 0x10ec33c869b0d26))) (q (q (w 0x20e208fc37d07ee 0x22a4418818d1142 0x107421a87eb023e 0x47c048418d883e) (w 0x63437088a88123 0x1e542ea411f8122 0x13f4048811f0f96 0x2b419180610cba)) (q (w 0x19440e2865a8123 0x63607d828e823f 0x1a020d8c3530c75 0x13ec34f40918122) (w 0xc8a030c09100c2 0x1352048c0ad0c32 0x71622087950f96 0x19740e2809101a5)))) (q (q (q (w 0x2b403084410b22 0x9340c685d480c3 0xe741d187e08123 0x1a0c00780c6815b) (w 0x61449480910966 0x40c16f88f70582 0xaf441c80fb05b6 0x13dc3c38315086e)) (q (w 0x744191841d083e 0xd54397400f80c2 0x2b4212409186b2 0x3c43187cf0122) (w 0x1c02007c3bb00c2 0x13dc26a843f0e36 0x7fa007c061001e 0xc8c00785ad01be))) (q (q (w 0x1012007c3bb00c2 0x2b4212835906aa 0x3c03087cf10c6 0x186279800f8776) (w 0x1a7a007c4f1001d 0x179a007c00f00c2 0x1992030c613028e 0xb0c382409186e6)) (q (w 0x1862f28060815b 0x34e32684d10d31 0x3ee454898b1031 0x1d62036c06d0c69) (w 0x236414a82970482 0x81431e41038322 0x45435589ba831b 0x1b742a58748838b)))))))) (q (q (q (q (q (q (q (w 0x1141098a170426 0x7ce16984e083db 0x7fe14282810eb1 0x48a15ec02d0211) (w 0x104407d4323803a 0xf2c1e6857e81f7 0xd664ea863c86a7 0xdce17c89550416)) (q (w 0xe461c983ad0b11 0x267a1d1c0890a11 0xa0c08c43bb81c6 0x7da1efc03d0507) (w 0x66c0ec41f78336 0x7ec0fc8071000e 0x14cc2a98119022e 0xaa441741d984ba))) (q (q (w 0x20aa202c18f08be 0x7dc00241a18342 0xbec0ec82f8800b 0x154c4ff41d98ae2) (w 0x282c08341f78ae2 0x109e0728894884b 0x2ee08480bb00d5 0x60423344378072)) (q (w 0x48e0ae812288bf 0x173a0aec0e907e5 0x13c448240f781ee 0x142633084f30967) (w 0x73c3b989350309 0x11660c884588a53 0xa22a5c59507d1 0xd2436989ab00ae)))) (q (q (q (w 0x16264f686408ae7 0x194a2c8c7190571 0x175a042c085038a 0x71c4f541c58806) (w 0xec61d88114838f 0x10ca2cac41f141d 0x404035459787fa 0x16b635881168203)) (q (w 0x1d3a2e7c2d9057d 0x175e1408287850e 0x11450b82870e91 0xb5c10e8916850f) (w 0x11444f41c38386 0x45a16bc2130dba 0xffc1f345e58a56 0x17c643f836687cf))) (q (q (w 0xf1e1e283c70afd 0x6121f3c0cf07cd 0xbda170c2dd05c2 0x1a8c17c457f8d46) (w 0xbae16082ea8c27 0xbac14688db0151 0xa8c44842eb8186 0xcfc1ed42eb85d6)) (q (w 0x189e1ed84388c33 0xbaa30cc6190d5d 0x22a418a83a70752 0x6c1048063001a) (w 0x1b4c1b384f31356 0x614357843906aa 0x14410f82290c32 0x8a6357816d044a))))) (q (q (q (q (w 0x1a0432e89b90e99 0x18f411e81eb1326 0x10e445484fb07ee 0x18c1ed800d09ee) (w 0x9c00d833f0696 0x8a4279816d0042 0xb2c2af416d8692 0x5b60b687d68453)) (q (w 0x8f633681310c45 0x20d2175ca2b0cc9 0x12621edc42703aa 0x22f224cc1f109de) (w 0x74c23f44ef844e 0x59c49c46198696 0x8140d186d68c6f 0x75448a463b83a2))) (q (q (w 0xd7e022835e8c83 0x194615182470521 0x200a329c17100d5 0x61210dc21b0d52) (w 0x1e4410186558442 0x4dc1754247848e 0x25604a860d0c5a 0xbae17c870f13d1)) (q (w 0x18b64f7873906bd 0x1984338821305d5 0xbae33b867b0ce6 0x196607580df0b85) (w 0x14ac06683b11025 0x15a431a83b18e22 0xe661cc88468cb7 0x3c40f98261041a)))) (q (q (q (w 0x275429185d90c7a 0x18d432680cd0762 0x82c20184cf09ae 0x1ed416982f9033e) (w 0x138c0f083988ce3 0x3cc07881f304c2 0x3341d885230bb2 0xbe40cf86710c5e)) (q (w 0x134c26782d30f6a 0x33632d866d0806 0x1412079c2df0ba9 0x3cc31141e18a56) (w 0x682079c7ef019a 0x19320d0c49f0652 0x14d2079c4d701e6 0xeac3b841f3849a))) (q (q (w 0xb6c31142df8fde 0x61216dc18f030a 0x1e6c2c780a50552 0x1af41d582db108a) (w 0xb7c22087ef049a 0x6943aa818485b7 0x1ba416d81f2834b 0xf843f783ab01e6)) (q (w 0x64449040cd819a 0x336066865c81e7 0x27a216dc9ab0f39 0x176c15b8853095a) (w 0x35429687170e6a 0x118a16fc3fd0dca 0x1b4c16d432988a2 0x7940d242db8cf2)))))) (q (q (q (q (q (w 0xa4414a88550f3a 0xe0420941a5849a 0x228c22041e58622 0xc2a1ccc8d5070e) (w 0x17ba1d8c235055a 0x18430b8629025e 0x5c60b883b080c3 0x165211cc2390809)) (q (w 0x100c16643b182de 0x5b60b9816c859b 0x10da0b9c0e50a51 0x14c0b9440582ce) (w 0x844354811682e7 0x8441ef4413807a 0x10de3ca84b887bf 0x1cda147c0eb051d))) (q (q (w 0xcb419444518076 0xb2c17a86e68653 0x3b400b811085eb 0x22e40d788bc81db) (w 0x118e06a897a865b 0xdfe095810d06fd 0x11ba24fc0650d09 0x1a0433c8693066e)) (q (w 0x15640d5884488df 0xe41ad44ad8316 0xbdc2d9846e86b7 0x10ec26a866d087e) (w 0x1854169865e88df 0x3b408544d38e8e 0x1416113865481db 0xe2e1f9838b07e9)))) (q (q (q (w 0x17e23c805f08fd 0x1eea144c3490511 0x11e6033806502ce 0x187433281470be9) (w 0xd3436441498292 0x148e4e7843288ff 0xcc41f883f710dd 0xc9c0ee4529870e)) (q (w 0x87c112818483bb 0x86e09d821a864f 0x1b6a2acc63f0c89 0x10ca0f3c1ef03ce) (w 0x167c17c82f703ba 0x14b429585250ad2 0x1dec00741ef8592 0x188c0ab85fc8b2b))) (q (q (w 0x18fe21f87688c2b 0x104a322ca210dc6 0xa6421146558276 0x9f214cc6110cda) (w 0x52c3034423837a 0x18720a5c6010c1a 0x200415c46018286 0x196e36987d48c3b)) (q (w 0x1c4a32fc43f0ed5 0x4ec31942d585aa 0xc522fdc66b0bf6 0x432319c8b5128e) (w 0xb42e8427384e6 0xfa62d483e88ba3 0x18d2060c39b0181 0x1aaa2d4c611026e))))) (q (q (q (q (w 0x2832335c84d0d42 0x19c617d82f70416 0x302339c2a31405 0xbc11e40c18742) (w 0xc44d580288cef 0xcfe02586d3067e 0x18f233dc96d0c79 0x84c0c6405380a6)) (q (w 0x22c40b9418d8416 0x264a341c1cf01ca 0x13a6398889909d2 0x1a5616185d509a5) (w 0x1a8e16182bf09a5 0x6ce22b81b312dd 0x11ea353c7571099 0x1cdc26a41e983d2))) (q (q (w 0x129c069447b8cfa 0x27740ff811481a7 0xafa0ffc2cb0c9a 0xfc446789970f2a) (w 0x129427e46a9870e 0xc0c275878f119a 0xd3424c82c10662 0xfd4010812501fa)) (q (w 0x39c1f8892d057e 0x1a6426b867d070e 0x21cc21b449989a2 0x2854226884c886f) (w 0x173434d866d0b12 0x28c449f84f109f2 0xfc404e878f0d0e 0xd343498349066a)))) (q (q (q (w 0x197449686a90876 0x84092812b0932 0x1e9c1c380e707ea 0x135c33e84d10d32) (w 0x11c090444d84f6 0x126643b865c8243 0x13ae22a83b9119d 0x1354268865f0d31)) (q (w 0x1da4094465f84f6 0x18e424646a9887e 0x1c743fe861909e6 0x197c23486a909d6) (w 0x134434c84d5087e 0x123613d84d70cfa 0x3bc275c3750c29 0x19e427b82f10d0e))) (q (q (w 0xd2c47b81f10606 0x13a4320812504ce 0x109c36381d50ffa 0x134434c843f01ca) (w 0x123432f827b09aa 0x99e072812883e3 0x56c33682c90531 0x15c41ba85fd02c2)) (q (w 0x1a4c19b83e70b36 0x56e226868103e2 0x16244c885930af9 0x594407869b0cda) (w 0x188c0ad868709e6 0x4ac072865d01b2 0x19e409480c9024e 0x135426b867d0e6e))))))) (q (q (q (q (q (q (w 0x113434081f10d26 0xdd4343412784f6 0x4a631181590c2a 0x16244c885930f69) (w 0x13cc4e2869b0cda 0x3bc067815b0d0e 0x1a4c22686810252 0x135c33e809d03e2)) (q (w 0x49c08d812b04f6 0x236c47440ef8cba 0x5cc0e788ae8253 0x56427e41619126) (w 0x60418184e705e2 0x1942fe417382fe 0x5cc15f801906ee 0xa9c23381af02e7))) (q (q (w 0xee425a831d013a 0x3bc08d816108aa 0x135409381290cf2 0x1a6413d84d70cfa) (w 0x5ca0d7c69709a2 0x151c22b81a3034e 0xee425a8697035e 0x3bc08d816108aa)) (q (w 0x135409381290cf2 0x1a6413d84d70cfa 0x1d9c275417389a2 0x1a6c336858913be) (w 0x13dc27884f90d0e 0xee425a84bd02e6 0x113404e816108aa 0x19e4077811b0256)))) (q (q (q (w 0x19f426a81270252 0x134434c827b09ae 0x1a6c24185c081df 0xcdc34b887909e6) (w 0x188c34086930cf2 0x173449f411b8cba 0x1a1c2e1883f0932 0x197408d84f709e2)) (q (w 0x49406480e50046 0x4a433c80ef111a 0x1a0426a84d70cfa 0x3be0f8827b089a) (w 0x126427b85cd10d9 0x26443bf883f0cf2 0x36401280230cba 0x1a0409280c901ca))) (q (q (w 0x13c434d81f1089a 0x9ec26b867d09aa 0x188c0ab893e8237 0x46c39b867902b6) (w 0x9ec26b867d09aa 0x9ec26b847a824f 0x1ec28a89a28253 0x121c2e585770a4a)) (q (w 0xf2c1e6856b090a 0x1f643da876708de 0x16241ba861505a6 0x135c33e809d0c22) (w 0x19b426886990256 0x11340f886930cf2 0x13e4094826704f6 0x11344ef81270cba))))) (q (q (q (q (w 0x46c278869b01de 0x13cc34d407b820a 0x188c2fe82fd0237 0x5640b1866d0b12) (w 0x135c33e8165101e 0x1a4c13d844d0d02 0x49e03d869703e2 0x135c33e87370bd1)) (q (w 0x1a1c03d869709aa 0x46a093c27b024e 0x46a094c3370f72 0x16e42cc89451322) (w 0x1dfc33c88790252 0x49406480d9004a 0x10ec03d8697024e 0x135426b867d01de))) (q (q (w 0x1a4c13d844d0d02 0xdd4082407b83e2 0x1ec02a867901df 0x48e04e8122824f) (w 0x1ec09380470bf9 0x25c4023807a824f 0x15433c81270d2e 0x4a631a807b80f6)) (q (w 0xfc43c383f709d9 0x3542d186810f52 0x213c0ff856f0192 0xf0c13d84d70cfa) (w 0x17f433683690276 0x49c31a822d0456 0x13e433641598416 0x13c434d815b8846)))) (q (q (q (w 0x10fc31e86930416 0xda20b0c4d10d32 0x4ec34080d503fe 0x5642fe866d070e) (w 0x19f40b0822d0456 0x49c31a827b09ae 0x21220acc4d10d32 0x1a743d483f1063a)) (q (w 0x3543118681070e 0x4ec0ff80c90196 0x8b411585fd0cda 0x49c31a84d70cfa) (w 0x1a6c0ac84d10d32 0x18f20acc27b09e2 0x13c434d815902b6 0x134434c843f0d26))) (q (q (w 0x4f408241598416 0x6e42508a1482b7 0x26fc46b868082c3 0x8c42fe818502b6) (w 0x9f4336823b046e 0x19f4278869b02c2 0xac4268869909ae 0x56410581270c6a)) (q (w 0x17c4471415b8c7a 0xb2c34d4161863e 0x19e440184f113ba 0x4ec34080d502c2) (w 0x17f40c2866d11ae 0x8b411382210456 0x135c33e815902b6 0x18d4268869904f6)))))) (q (q (q (q (q (w 0xb2c4ee4159824e 0xa1414086a682b7 0x19b4165815b0d56 0x18d434080d509f2) (w 0x186a0b0c69b024e 0x19f20b2c4f709f2 0x134434c84d71052 0x13c430d816082e7)) (q (w 0x49c0b984f909ee 0x5ce368800e82c3 0x176c25c883d0a51 0x169c2d084bd0a22) (w 0x1a6c16584330e0e 0x13dc278866d0d0e 0xfdc0ac83c309f2 0x19f40b08173070e))) (q (q (w 0x566268869909ae 0x19b406581ef1451 0x1e3427c86230d0e 0x1a74043831d0832) (w 0x49c31a81590852 0x19f40b0817307ee 0x594268869909ae 0x49e13d84d5024e)) (q (w 0x56611980370895 0x17aa0b0c08d0d55 0x58c4eb41658792 0x69e0af89768347) (w 0x1a5a0d7c2490a69 0x1a1c1bb81ef89ee 0x7433c85fd0086 0x82c10280570092)))) (q (q (q (w 0xae417c81b90eca 0x14b429587170ad2 0xac4017866d0d26 0xe1c231868083e3) (w 0x5ec468859906fa 0xbc31a866d0cf2 0x1cfc3c341ff8d26 0xec36980430d0e)) (q (w 0xa42102c087077a 0x6e43b287df055e 0x22ac2b4855d0572 0x26412280ab04ae) (w 0x1cc000851d0aae 0x19b413d83ab0482 0x604382b1005e 0x1a04102837d07d1))) (q (q (w 0x158c2cc86d31382 0xec2538001056e 0x21c0ff80870006 0x18d40f88117022a) (w 0x1a1a000c9b30d26 0x43e27984f1021e 0xe1c3d2842f0fcd 0x32c06a86230d02)) (q (w 0x43c34d41f18192 0x4017866d0596 0x631a844103e2 0x2ea0f8c0dd0bc1) (w 0x13cc34240bb82ce 0x816132872283ff 0x24a2113c3a306a5 0xbc336422b83d6))))) (q (q (q (q (w 0x26a411582ba8463 0x1412115c1910406 0x8ce4d489d50492 0x156a11bc9230d31) (w 0x28b211dc3f907f6 0x1834179814b04be 0x235434c414b8f8a 0x17f401f8678848b)) (q (w 0x17f409e868684cb 0x234308413d8c6a 0x4bc2c88a26811b 0x1a6201ec03d0196) (w 0x39c29e412f8976 0xddc077869684cf 0x1242fe40ef8cf2 0x181a077c05701de))) (q (q (w 0x4dc2f1414b8296 0x4ec301427d8bce 0xada13ec27d029a 0xb7a140c0d50596) (w 0x10641f742858596 0x21c43c642998692 0x13ec34242a78daa 0xb7e3988698855f)) (q (w 0x1a62179c3870d31 0x92c34c42498492 0xbf625b86988497 0x1a62181c4b50d31) (w 0x10fc34c43878972 0xf2625384c88747 0xe321e5c4a70889 0xe0c34c438d894e)))) (q (q (q (w 0xe161c286988707 0x9521c7c4a7071d 0x93434c4255894e 0xf363bd8698849b) (w 0x1a621f3c4a70885 0x1f9c34c43e98f4a 0xfe63cd869887df 0x1a621fdc7e90d31)) (q (w 0x206c34c4423898a 0x10fe35a8698885f 0x1a621cfc39f0d31 0x129c40c4443903e) (w 0x112e34e8698888b 0x1a62226c4a71085 0x222c34c445790ae 0x11ee3ae869888df))) (q (q (w 0x212a242c4a711d5 0x203434c4487894e 0x9462538250891b 0x1a62138c2710d31) (w 0x242434c44a1930a 0x12de4b08698896b 0x1a6225cc9970d31 0x1b6c34c44bb8f96)) (q (w 0x13264228698898b 0x1a62268c7af0d31 0x233c34c44d78b02 0x13ae496869889cf) (w 0x1a62214c4290d31 0x270434c43318662 0x1416433869889db 0x1a62263c4c70d31)))))))))) (q (q (q (q (q (w 0x226434c44c38986 0x147646f86988a2b 0x1a62294ca330d31 0x1e9c34c45358f82) (w 0x88e11186988a7b 0x1a621b1c4a706c5 0x129c1ca42018402 0x155e3158698872b)) (q (w 0x1a621a3c4a7068d 0x1df434c400f801e 0x158e36486988ab7 0x1a622bbc5d50d31) (w 0x1e7434c457d8fb6 0x162649286988b03 0xf6a2c9c8550d31 0xb6c34c43db894e))) (q (q (w 0xe9625383a485b7 0x1a620e2c1c50d31 0x129c41b41a5834a 0xe661cc86988b43) (w 0x1a621c5c4a70715 0x165434c447f88fe 0x79e0f386988b2b 0x1a62256c4ad0d31)) (q (w 0x5cc34c42f585ea 0x13a6274869882e7 0x1a622e0c6950d31 0x6bc34c42d585aa) (w 0x172e3198698835f 0x1a622e6c63f0d31 0x434c4437886e 0x7ce0f986988003)))) (q (q (q (w 0x1a6207dc4a701f5 0x8c4f342338466 0x19841668616894f 0x15d431142cd8cd2) (w 0xe431345d58d0e 0xc2a2f0c00d1152 0x34c00745e39182 0x224436545e78dd6)) (q (w 0x272c2a345eb8dd6 0x180e1d189ca8be3 0x1a02093c1270cb9 0x1152067c623019e) (w 0x544300460d91ce 0x5444b5866482a3 0x51c311414b8296 0x277c34341478bfa))) (q (q (w 0x180619b868082a3 0x186626987830cdd 0x205a313c1db0381 0x12c378462b87ae) (w 0xb6c1a3838e8c67 0xc443a2463986ba 0x21c436683608c7f 0x1aac06a854a8cbf)) (q (w 0x1a042ea865c8a97 0x145450a83de8ccb 0xf7e37185fd0cda 0x12c02b801f0c7a) (w 0xd241b28349005e 0xcbc50286f08d2b 0x4ac33b82890822 0x133c36a802f0d2a))))) (q (q (q (w 0x18d404386390cfa 0xaf233bc6cf0772 0xb6c04242bd82ce 0xd7408a80c9057a) (w 0x1a661ae82da8d2b 0x199234ec7ad0cb9 0x1f7434c86d3057a 0xe3c1c483a106fa)) (q (w 0x1a5215ec8b7125e 0xaf42cd85330c36 0xe8445b87dd005e 0xaf6497838f0712) (w 0x166e2fe813b0461 0xb24311816b01d9 0x14ac2b483730586 0x42400c87428ccb))) (q (w 0x32401d863d02d6 0x45408c8307010a 0x1a5c332865c810b 0x18e42cd8231010a) (w 0xe241d0892f09ee 0x10b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,579425459553110007126321225760),(2,6125540257300004097690147737665578),(7,995415378846400626),(23,1581239),(30,18136064221712409658892305),(32,113259361722383),(33,126456119378017),(41,10671480878),(47,1058470170803470504),(48,864778000343892001),(54,76170591614823062464512032),(58,56825306493165181198278796),(59,6368958884011645846577117779017768),(60,4317051569790614159411),(61,1302583),(66,2576042360786319660731896733552558358090997782),(70,83566574952471),(72,1139533864853045312),(74,1008911880251703329),(86,57124143269711187126960142),(93,544759208005242478348265988236),(96,7859263322892843270280),(102,58034269075629479643529248),(103,119857236893723),(105,1491059),(118,544759510679549847462653173908),(119,1433743),(121,8523413693231168676015),(123,309519165923793816569373777949),(125,8523409193480435769459),(128,66799645508284469707153544),(129,4685689757393953241241532473016346),(130,1974368),(135,16980426935),(141,1843324),(142,29319808829438023770046493),(143,1080987069697179706),(144,720663361889681553),(145,968380033428308121),(147,16174759991),(148,450590),(150,864778000343957537),(151,124258908258418),(158,123155906691105),(162,1581152),(163,85771571175457),(164,1008911880117420065),(165,1008911880117485601),(167,1008911879848984609),(168,138553499271261),(170,100615985537177),(172,8892109852585470599310),(173,86745039536134485736423450),(174,990912328102273183),(176,86441553675610017862246425),(178,240188176272914189469111025689),(182,1013423727491358865),(184,869298093518168209),(185,1040453024588947570),(189,1059731987518848873676346228762),(190,222104838832168),(193,106115422855325),(198,765690009562390577),(201,8855477611151536537768),(202,1753203),(203,1035927981598785678),(208,911158025053400114022767263788),(209,1013406134097363089),(210,842273745968218226),(211,1013410532143874201),(215,8338910223695510675570),(216,309519165923766780676683456544),(217,1080990919330046118),(221,32340684347767820887670790),(223,3910943956098768789544),(225,106115422871725),(226,1032495794575179479080858001434),(227,1058442131310518414),(236,130868618266211813188427790),(238,5760432135305116262818064030212122),(240,1860069661379649562),(242,1139531116678127770),(243,842273747243212914),(244,9298240006267967348906),(246,34155069282441135797829663),(247,1843312),(248,986406526565720217),(249,8338910223695779127410),(251,1072111387911702669827462397966),(255,139104328728720),(256,1139513522344288370),(258,8523229028602338467990),(266,1080969473349263407),(269,34155069282443883503108113),(273,8486344547653704138866),(275,29319734988390493575110662),(276,309517350985362228406894411790),(277,8523238035801391882410),(280,1499200),(281,8892371076209278574706),(283,1058472919313989746),(284,8892371075658583056529),(285,1747449987975569480),(286,105563585519647),(287,968374535937319057),(290,1017933926738837618),(291,72844680538322124993282214),(292,100617462112370),(293,102816485367922),(294,102816619585650),(296,7121285485649173102707),(297,1040455771018895529),(298,102266796662899),(301,309519165923766794971609792538),(303,10671595665),(304,114859759342597481028821024),(305,940872212995096054234085949512),(306,113259361591311),(307,120408268603551),(309,134702188298408),(312,1135031363327901810),(313,66497598520821549844570252),(318,711652313672458273),(320,94905288935630121780789279),(321,14508844018487257410486286),(322,2535585955985303166299219354181646),(323,23878683261842879380979743),(324,120410416414877),(325,102266997989527),(327,120409074057391),(332,986403781008228509),(335,2103172047373022330904),(336,86446239720617418101612558),(338,138553901154419),(339,123709756727503),(343,131955221340304),(346,8892109854235006476430),(350,36225803843267404235914984012827058198),(358,4746593936584871744530098501935146),(362,869297544567799922),(363,279798327561762288056119066655),(365,102816619053134),(367,1062978720179241074),(368,139100906021032),(372,76472675437228434505547921),(373,343044507239979073989135101605219794280480),(374,123155503587415),(375,896306371543924372040243961903),(377,120410953375858),(378,309519467786282299260091490318),(382,134155586650226),(385,134155586912370),(388,87421510402193),(390,220457719136328),(401,87971601760399),(403,98967926202513),(404,131957033328807),(405,968387731620356238),(406,1040455770481967273),(408,1049459124130234482),(409,76472638732920062094139546),(412,309519165923789298674753200160),(413,8302021240799134081227),(414,129206509478030),(415,13893214353),(419,986405980031377523),(424,3732416480631746550397719739105311),(425,1837521980254421017),(428,127005875372078),(429,8707854107422428995729),(431,12322780866295170981919),(433,8486484176836486152307),(436,1974396),(441,96722588789153246367678496),(447,554663635604325655665584472097),(449,118211795902578),(450,120410819158130),(451,134154512908402),(453,986405979695562867),(454,119860996235379),(455,119861130453107),(456,4206258514807447158802),(458,8523413677836462268531),(459,1008919578443644982),(460,70730241089731879131857010),(463,124259109585010),(465,129208120270962),(466,138554908549235),(472,8301958157414907936913),(477,8080516178031825715357),(480,76170591763467142023053466),(483,1837521980254511180),(484,138554908508275),(485,15705333875),(486,986406529451376754),(493,8670811987840037240947),(494,32342344752912628957028366),(495,2386454716300493652301578754068090016684564502),(499,15436898419),(500,1017933926604423282),(503,1135031365140103282),(508,842273746773524594),(509,9298217486069867888754),(514,544759209075239204665674637457),(515,12987034802380415344672),(521,19647258389713345988214801),(523,118211393175753),(524,121510733349021),(528,139103053611165),(529,1139534964968824946),(530,3813551096499689358700880822673548),(531,129205167079583),(532,986407080079573106),(535,8892389116448459006066),(539,8154406740417702183026),(543,1058473471284658290),(545,1062978720179503218),(546,8523377665534265466995),(548,197919140020263),(549,986407080079966322),(550,990912328907784307),(551,129208053096635),(552,127008023109647),(554,1040455772025569454),(555,69520134538887693346340978),(556,1040455772025577647),(557,23878056036510077672480790),(559,131957033337013),(561,104576031409769848825667615),(567,8855495628300033245298),(568,13355929156955920621615),(569,13356005721448724906026),(572,60150553536432805996773516),(573,8338914727845095194738),(575,1058466873409724530),(578,8486340044054076768371),(579,837770147146154099),(580,109412398870107956041179215),(581,33853944816841031007174696),(582,76171182131349938308202610),(587,1085495067303870637),(588,579412159856051367759137177626),(591,72543814246061062153666696),(592,9298176929482153582706),(593,264946977058585738679398121486),(595,990895283591422100),(596,4612203982417885093917),(598,8670811988390866919538),(599,120960976511003),(601,1139533863912595520),(602,1135031362992357490),(603,71032952232058840738758770),(604,1099002568590942322),(605,1099002566443196530),(609,1139534962821079154),(610,846779546565165170),(611,9335110974215340597362),(612,842274297670320242),(616,76170960554222431746990194),(617,1135009371148263485),(618,1884342),(619,1098993770350174322),(620,1819516928466272310),(626,1103513866007642316),(627,1017928976990388338),(628,9335110974215608942706),(629,120410953048178),(630,986406526230118514),(631,1085494515534741673),(639,26105495558),(640,14698537102),(641,26373931014),(642,1139534963089514610),(643,27179237382),(644,139102046912576),(645,224853617901608),(646,3481969),(647,3514655),(648,3547451),(649,85766269542459),(650,1058472919582457970),(651,3318029),(652,3318037),(653,118477903405421912725274630),(654,9298176927282660294770),(655,3318039),(656,3318043),(657,123323420671523352985853984),(658,3416349),(659,3514653),(660,1058472919582482546),(661,3383583),(664,14508844000472858901004302),(665,3547423),(666,1099007517198532722),(667,113810192195741),(668,3283907800872843280408),(669,1801502529956790326),(670,986406526565662834),(671,3186983),(674,3186987),(675,8560329705972183711912),(677,27506087995559712257204246),(679,3481903),(681,3547439),(682,123158188490785),(683,968376736504078450),(684,8043618185727237677083),(685,120960977641586),(686,3383611),(687,32340979549718945017839630),(688,32644945066126123295170586),(689,990912328974811250),(690,1711498158918041660),(691,37782326473739374294351901),(694,34154552733070276633559054),(696,3547457),(697,120410416210060),(698,12765583798204147130397),(699,103366643867762),(700,3318105),(701,222656742391880),(702,69823546729544850863652978),(703,19647258430245742634549270),(704,842273747041992818),(705,3383631),(706,534855082268526168386226962446),(708,1058473471284396146),(709,11745411121),(710,3383639),(711,103916131229862),(712,1292566082363932698),(713,846779546565034098),(714,8154429267762761384050),(715,12987070831177367224352),(716,3514715),(718,990912325283471514),(720,842273197286178931),(721,3514721),(722,1842040971433844776),(724,86871619674145),(726,19647110820264355939172366),(727,3874275668825586860071),(729,2974017),(730,2973999),(731,13577312604388730609711),(734,1085494518957662409),(735,86441553765684210439553055),(736,9297983257650980724797),(737,1135030266030686301),(738,32342381650910976496230442),(740,3383667),(741,1058472920589369458),(742,129208119681138),(743,869297543829495962),(744,544757696257672149703024877713),(745,66498742218954119836795020),(746,12766155791091555254331),(747,19647073926784454924361742),(749,3416445),(750,1067476819429982364),(752,68007981018575742002372745),(753,7121289985950399856793),(754,1860004240370647054),(755,121510666289334),(756,13825351777),(757,15503843510),(760,5111761502372030161432095437013160),(765,8855301933380123099169),(767,9298140877039728304144),(768,119853948723275),(769,76171182131349937167130738),(770,6862891440529069260833),(772,120407261962385),(773,8043483061248158343201),(774,69823804979456633365512366),(777,19647258394216945615585302),(778,88521356574736),(780,9298023806543120015419),(781,123158188507169),(782,37783211921946417352228890),(783,8486340030308973068315),(784,7121285486749087408281),(786,105563720744993),(787,1342132619454136363),(789,1013428127752511641),(790,23879015370789649801011222),(792,1085463728604979342),(793,8265073695708465455137),(795,65289410557456870878118033),(796,963886332627083447),(797,1058448728514699406),(799,963887432138678447),(800,129205234262175),(801,1080987069697146934),(802,15772336283),(804,15436529779),(805,1080977172481187894),(808,842273747780182166),(809,7121235930108675588232),(810,2398346971400487780369),(812,1135030263950303325),(813,13892837526),(815,118211728761030),(821,309512515282083774287235506198),(824,792352958149339777467081490464),(825,55315034689386229911437448),(826,14698537119),(827,8080624277617894473879),(829,11812429870),(833,12550791327),(834,131956429406352),(836,129206173802669),(837,128658296430698),(838,131956831314032),(844,113812004331634),(846,11585609222868661927962),(847,16107962574),(848,2629919),(849,9297924710858509262909),(850,129207784661199),(853,10551947470165694996502),(854,86446239720618521975595030),(857,8264979067335235330075),(859,119311441690777),(860,3383599),(862,12617998514),(863,139104664281194),(864,19647258394225192691089440),(865,4612208486017445355549),(866,127008023109834),(867,129207784521915),(871,1695942),(872,15503909071),(873,1695899),(875,1058448728514674830),(876,9664602209),(878,11806425149669892284448),(879,2482463),(881,1884374),(882,10551947470165694996494),(883,86441775180659589822799886),(885,1753270),(886,120960977551503),(887,91277847339953085911261215),(888,1008911880251637793),(889,1013397337400287374),(890,968374535870169230),(891,87971601817750),(892,8855477611151603654824),(893,10551974489564368805902),(894,534846318737317434148089176200),(895,37781330205425513064038426),(897,1080990919330029743),(898,19647258394216945615552526),(899,37783211944482009621430304),(900,968361891486441614),(901,968361891486449817),(902,309514329630174497402702397472),(904,3383643),(906,2842939),(907,3416379),(908,2580767),(910,138554237534383),(914,123709622239385),(915,702645114417717281),(916,16107815056),(917,96217939001494),(918,8855301933929879167040),(921,19647258394225192422604814),(922,3416411),(923,127008023109774),(925,13893157039),(926,14832607381),(928,15772278943),(929,1040432130981970062),(930,963884133134033071),(932,19647110820264355939139598),(933,3383659),(935,19647110820272602746191886),(936,37783211921949166198521888),(941,138554908508349),(943,19647258394225192691040270),(944,1013428127551529110),(945,100616052662425),(947,37783211921949165929889821),(948,15772434587),(949,15772434575),(950,129204428857489),(953,96218677321870),(954,96218408771726),(956,37222846487516248348453008865515143308),(960,1013431426891849943),(962,995413729243398294),(963,123709622509772),(964,105565532823704),(966,123709890977992),(967,1013431422864801934),(971,7121222423158889595028),(975,127008023109791),(976,123705729695889),(981,8892389092256384262289),(984,132506923163803),(985,14765744338),(986,11806479192865420607517),(987,986391685037965471),(990,134702725243050),(991,10551803340134145040406),(995,109963579097225),(996,932332544308986001),(998,869295894763380881),(1000,1085494518957400233),(1002,113810125045910),(1006,1013430876934185105),(1014,129207784669403),(1016,118207567044691),(1018,15772434639),(1019,98967926169768),(1020,120410617757883),(1022,15839617250),(1023,1040450275608510671),(1026,109962371203209),(1027,129204361674911),(1028,940939013525403965817992208413),(1029,9298240006267967611082),(1031,1013428124329910414),(1033,12765709898993713274909),(1034,29319845722916825407553565),(1038,968386083359547545),(1040,129207382007995),(1041,129207382007965),(1042,1085496717980950733),(1043,106115557032093),(1046,1040432130646196270),(1048,127008761258150),(1049,29319808829428677921341469),(1053,129205234262173),(1056,1013430876867133593),(1062,11806479192865622130720),(1063,11806479192865622065184),(1064,65288746528717261354746001),(1068,932332544577454225),(1069,127008291610831),(1070,986399382491603098),(1072,34456489031063754745643026),(1073,1135030266232520905),(1074,968387731620356250),(1076,15772278926),(1078,15034073232),(1084,16107962447),(1086,1013428125940572305),(1089,972895731106570441),(1090,1040432130981044275),(1091,824246703410585742),(1094,87971601817742),(1095,1085494516071653521),(1096,13893165238),(1099,12987070831177165439005),(1102,13893189807),(1104,103916399558813),(1106,11806479192865420779552),(1107,1747432393037717551),(1108,123709890822301),(1109,11806208973589042167833),(1110,1819489987075645487),(1112,102816485294234),(1113,1085494516071407662),(1117,1013397337870123150),(1119,94909975052723711884099631),(1120,106115288629401),(1122,76473081472792229632860314),(1123,123149664657439),(1124,139098825031710),(1125,9298023808193931870364),(1126,9298023808193931911324),(1128,1035946125889749142),(1129,1135028616763613340),(1132,1040432681274695830),(1134,1884275),(1136,32644945066125572801159182),(1138,123705729720470),(1139,1040449725651321031),(1140,8523413693780991590574),(1142,164380478373928),(1145,977399330532155534),(1146,76171182131347190535766170),(1148,1040450275608436886),(1151,129207784546474),(1152,1080987069697228864),(1153,927828394320977935),(1155,7563957791726800871560),(1157,1008893185533534238),(1158,1085496717980573866),(1160,986391134678106271),(1161,96768768688283),(1164,1008911879311859776),(1165,132504036835392),(1166,1008919579114733632),(1171,927847086019059776),(1172,842274846889312426),(1175,121510666354899),(1177,1139539913509134509),(1178,842269349196808334),(1182,9664471119),(1183,13825605729),(1188,8523233530552564129959),(1190,72544072590563283458965672),(1191,6863017556719449718934),(1192,8892398125847945208020),(1193,123159664853081),(1194,11806425149670160719904),(1196,11812593830),(1204,13892935822),(1207,1080990919329906854),(1208,9664602191),(1209,13825605745),(1210,41875225666782005104206695762565955729),(1214,9298023757610624966720),(1217,968375087236792473),(1221,1013431426757615773),(1223,842273747646120104),(1224,119857237434461),(1226,13356375032561155268650),(1228,1841989291702673426),(1229,129207314825403),(1235,14698537105),(1236,1040432681274720431),(1237,1695915),(1238,8523238036351483216022),(1240,1040437628540108969),(1243,264946977058585753522872246294),(1249,86441553675605619815735313),(1252,1824026575072108616),(1256,123626685144105584716947496),(1264,842273747042107549),(1265,76169411027718040785748122),(1271,10551893420373096783894),(1272,86441406191725022686732313),(1273,824254950418817166),(1274,23878683284360327426474001),(1275,16106922063),(1276,128655343083563),(1277,29319845736439718850330655),(1284,37782510950181813489213480),(1288,37782510941182860168790047),(1290,128655344123947),(1299,10551803340134145040398),(1303,83568722436119),(1304,16107815009),(1308,138548934877277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19741ef83350a95 0x1d144d5863d0d02 0x1bc4188837d005e 0xaf40428699005e) (w 0xe241c78311064a 0x29431a80870cee 0x21605486cf0772 0x5ae30c84d30c9d)) (q (w 0xbf215ec6ad0cd9 0x5a4084430789ca 0xe3e1dc86ce864b 0x193403d8085810a) (w 0x285406786fe87bf 0x854336865d0d36 0xc4409587450c7a 0xe2409287a11176))) (q (q (w 0x19d402a86390da6 0xbc27984f70e82 0xf7e04283df0142 0x134e04280a10cf9) (w 0x139631f85010711 0x1a041bd811d0c29 0x4ac17686970cba 0xdf433a86d3024a)) (q (w 0x154269809b07be 0x1a1c04280a10c72 0x254c1d9411d87be 0x15a42c68367062e) (w 0x1de22a5c05506fa 0x24bc092801b0742 0x19d436983650712 0x152c17c82c300aa)))) (q (q (q (w 0xbc02e81530422 0x170c42c85fe82a7 0xecc2c6859f0866 0xc5c278812b05da) (w 0x19d43698367024a 0x26c1ef837d010e 0x21402a811d09a6 0x54c272863c85db)) (q (w 0x134c04d83df010e 0xbb404280a100aa 0x13c44be816482a7 0xdf419a83490cc6) (w 0x53c3038365005e 0x154176805d02a6 0x21404d802f07be 0xf7c343811d09a6))) (q (q (w 0x1761f5892e80ab 0x29e1c78055014d 0x1baa08ec1290c99 0x214053809d00aa) (w 0x1ffc4b4819680ab 0x154017805711e6 0x29e02a8882810b 0xbc1928437020d)) (q (w 0xbc324415382d2 0xbc05480550ffe 0xfbc1d3810c82cb 0xafc22080190606) (w 0x65e16c80df1076 0x1fc26586fd070d 0x43408383a9015e 0xbb600a886885b3))))) (q (q (q (q (w 0xc0405781b70309 0x54c172868905fe 0x110417686d305b2 0x13d4230819709ce) (w 0x2143ff819902d2 0x59402a802f014e 0xbc05480a309f2 0x173c0b284e6810b)) (q (w 0xd2c2208027004a 0x2a402a87ff010a 0xf4c32f4025805e 0x28c0548025076e) (w 0xd40314025805e 0xf5c0b48685003a 0xf5c34240858d6e 0x59611a865282a7))) (q (q (w 0xb94173818502a6 0x1adc01a8085020e 0x5a405480b3016e 0x216012802f0146) (w 0x94059c00b055d 0x9e205bc02f0146 0x112c12a841b0792 0x65e1c6800e82a7)) (q (w 0x54e017825102a5 0x54c27a84fb10c5 0xc44197801b0b2a 0x5a408581070022) (w 0xcc00c8185005a 0x2d405b8827020e 0xbc05181690152 0x2302008c085004a)))) (q (q (q (w 0x5a400880c70f2e 0x46042802f0146 0xbc00784450c91 0xf2c30686488037) (w 0x11ec2be8440816b 0x6c1a685cf016a 0x4340148355062a 0xcc0f187cd00b6)) (q (w 0x5a4185802f043a 0xa60b882ae8037 0x94054801b030a 0x20403f80b1010a) (w 0x6e01780a30022 0x594019c025055d 0x2bc00d882701fe 0x4601780a30022))) (q (q (w 0x3e446080b3018d 0x6e0b482e7104e 0x95413c83a70791 0x2bc0c280ed001e) (w 0x19c031822f060a 0xa400b801d02d2 0x4407080df0036 0x2a40518025010a)) (q (w 0x13e401984f5005e 0x6e03f81068023 0x11fa012c5a505ed 0x209425c8315074e) (w 0x1a92014c3a3085e 0xe8c47440338746 0x24cc196818480b7 0xe8c30181d10a0a)))))) (q (q (q (q (q (w 0xc743c687b28103 0x1eca042c2f30896 0x2161798085086a 0x10ca054c3a30fe9) (w 0x28429e40af8b3e 0x2ce24887fc8163 0x1c7205ac3a30e05 0x2de1d1845509e6)) (q (w 0x1254237831107f5 0xc0c097826b121a 0x8dc21f81a90746 0x243423740c785be) (w 0xc441c181af030a 0x8dc21f81a90746 0xc1a085c0b7018e 0xe244a883bf051a))) (q (q (w 0x23fc2e580c70216 0x10fc11b83a305be 0xc3c24640c7816e 0x130c1cf895108ce) (w 0x9c221805f0492 0x10fc0d483a3018e 0xfea05bc0b7046e 0xc5418e838909e6)) (q (w 0x31e05b83a311fe 0x5fc233834b096d 0xe0c27b810b8936 0xc4447f851505be) (w 0x139a097c3a3018e 0x25bc233828d0be2 0x126c085817f077a 0x172c28a82df09ee)))) (q (q (q (w 0x31c1cf831111fe 0x31e279812f0746 0x42e06380270885 0xc4c097c4f70919) (w 0x31c085847709e6 0x604124854682a7 0x252402f41658746 0x17e1d1858902ca)) (q (w 0x119c0d98181129d 0x5961d1805f0652 0x12d428e81811299 0xee438e81d502ca) (w 0xc5424783fb0642 0x11dc27980b70746 0x2de0a980c70216 0x11dc279830f025d))) (q (q (w 0x2da063c0c70216 0x2662054c0c70152 0x142433740898112 0xd7423481bd059a) (w 0x31e1c08314816f 0x18ec49a88b10309 0x55c11f410b83a2 0x54e0638784825f)) (q (w 0x18a20abc5910229 0x9f430385ef026a 0xc542e588f8826b 0x124c1a2844282cb) (w 0x5a61d1842302ca 0x666127845f00bd 0x66425a81810325 0xc3c47f835703a6))))) (q (q (q (q (w 0xe8c273838302ca 0x5941c183bc8327 0x1b1c0c941658b96 0x5941d1848f06ae) (w 0x94c0da849e8327 0x2a425a818500be 0xa8202fc3a30ed6 0xbac02281fd0dbe)) (q (w 0x9dc1bf84a702d6 0xbf40c384bd0eb6 0x17c0c0824912de 0x64c01786f50c6a) (w 0x642ca863d091e 0x75422187f50ed6 0x8c01381d3039a 0x59447f81b90626))) (q (q (w 0x13ac0b480a90746 0x17e1d1816511fe 0xbe417b819f00ed 0x106203bc5710a22) (w 0x1ada035c06b001a 0x17840334165880a 0x28420b4c16d00d2 0x37c2c0416d827e)) (q (w 0x65e0cb892e8327 0x14020ccc1d509d1 0x32c20941a9803a 0x188c31a85fd0cba) (w 0x6f401e41b38c7a 0x19a4314864f0c2e 0x18940b581b30bde 0x1454462831b0512)))) (q (q (q (w 0x19d41ae82db005e 0xe141b089ab134e 0xd9402b863d07ea 0xacc0fc403d8692) (w 0xf437141b385f2 0xf60d48349079a 0x6a601e885b0329 0xd241d586d30715)) (q (w 0xd42b941b5807a 0x1541c08315090a 0xd2420b803d0532 0x15c32a863c836f) (w 0x19d41b2862f0c3e 0x1a4416581b70692 0x133432b86670bee 0xf401781b50cfa))) (q (q (w 0x125a02bc1a9134e 0x232c466817f08ca 0x7c0a982bf0582 0x105c1b280550832) (w 0xd1c07587f907e6 0xbc1a481a900ae 0x6c41524153807a 0x1a2c346863d1232)) (q (w 0x7c31982bf0586 0xbc1b282a70096 0x113c0a983f70cea 0xfcc01e83470d8a) (w 0x227402b80eb0692 0xccc1b040578692 0xf41a4838b03ca 0x30a01ec6d300ae))))))) (q (q (q (q (q (q (w 0xe6c1d080c10f8e 0xf4448836080af 0x21c08c403d8692 0x54e17983f08183) (w 0x6a60cf81d710c1 0x1d6193807f00e9 0x23620d8c0c9022d 0x21c05641b5840a)) (q (w 0x6de1bc823a815b 0x5f438281df09c5 0x14ac2b482610b4a 0x5f608c852d0bb6) (w 0x4a20dec5030a35 0x4e6017864d0272 0x18420e6c02f01a5 0x262c2e941398272))) (q (q (w 0x4e40a241d187a2 0x41c13486bc8273 0x2ea0a2c2e5005a 0x3e4062873d01fe) (w 0x2c1568011017e 0x4ac09c823502e2 0x3b405c80688017 0xdc086801d0616)) (q (w 0x2c4134069830a 0x4e409585e30177 0xdc0708424817f 0x2ec1858139017e) (w 0x7423c40378256 0xc54210803912ea 0xef41df8637073a 0x2f448340bb81da)))) (q (q (q (w 0x1a205dc0bb0d6e 0xaac05d80b90202 0x4e427d80110616 0x209c01b800b0256) (w 0x60c0c240378016 0x4e401b86210556 0x8bc0c240378016 0x1a406f814480d3)) (q (w 0x1a601b800b0256 0x9e205cc6d3001d 0x108405c8255074a 0x41c08883d901c2) (w 0x1fc008802d0186 0x1a40c2802f0556 0x8bc005812b0272 0x2e0058827006e))) (q (q (w 0x1a1a008c02f0239 0x13ec31180110266 0x2e27d813d0016 0x48a008c34310b9) (w 0x2c0958709003a 0x17fc2fa400b8272 0x17bc0a08616806f 0x11041f740698e4e)) (q (w 0xe413983b08173 0x8240d587f68177 0x2c30d40bd840e 0x10440958840817f) (w 0xe843d940c5817e 0x4d401681090ba2 0x4ac20880e1018a 0x1892062c0bf0016))))) (q (q (q (q (w 0x1c9a062c0c50016 0x3e6095870b0c12 0x18440a086090bdd 0x2c07c86170e16) (w 0x10442ce40f98256 0x3e609580e701f2 0x7c40958609029d 0x3fe06280f90016)) (q (w 0x52c0a4809d0241 0x3e4095800b01fe 0x31606280e7018a 0x155205bc0b70cd1) (w 0x3fe12f80f98016 0x18c03381ad0025 0x27409586f68027 0x3e407f800b029e))) (q (q (w 0xc6402b831480c7 0x274095881d077a 0x1a430840578d6e 0x10ac1ce862b00d3) (w 0x5342fe40f98016 0x2c396888c81ff 0x15c0cb41018256 0x40407f86110c56)) (q (w 0x13dc21c80f9083a 0x15e09584f30f0e 0xf5c06c803503a1 0xd6095841f0872) (w 0x203a034c00b00d1 0x4ac034809d0646 0x1a401a805680d3 0x1bca01ac063018a)))) (q (q (q (w 0x5c0094057813a 0x11c21c878f11a6 0x1e1c018801280d3 0x15c12f806907aa) (w 0xd4095804709e6 0x1d82018c0c500c6 0x10e44548035814e 0x1bc403083d700af)) (q (w 0x186005812b026a 0xd431a88a90479 0xc4005812b0872 0xd600580310c36) (w 0xd4031c3d70c35 0x15a01ac0310016 0x254096833f0f0e 0x2c0958061006a))) (q (q (w 0x16a433640358062 0x42405d808280af 0x1e1c01c8013003a 0x3c21c83d107aa) (w 0x4b409580c511ba 0xc401a8095026a 0x174408440618016 0x4e01c8013003a)) (q (w 0x3c4208031017d 0x4ac01a806111ba 0x3ec3124035818a 0x2c0958439001e) (w 0xd43688031018a 0xc4005861b006b 0x186116863c8073 0xc400580630071)))))) (q (q (q (q (q (w 0xf544c580128073 0x4d401a878707a2 0xc401c8095025a 0x53a005c00b0256) (w 0x88431e401384be 0xd60e1863c8063 0x148a01cc9350c79 0x15a42cf88ab0a16)) (q (w 0x1c14295820d041e 0xb2c047804513e2 0x1a6085863c80c7 0x332040c0810c79) (w 0x18f2041c1131422 0x1acc33f408f81e6 0x29e1ca86f8813b 0x1a0431183ff13f5))) (q (q (w 0x2ee33e86870cba 0x236205fc1e10ad1 0x59c03540bd817a 0x316106807680d7) (w 0x2f60c881b50179 0x3ce01d863104c9 0x3e627882850d35 0x3ee1ae819101e6)) (q (w 0x3ec31e804501f1 0x1a04343861b0cba 0x3e6089866d01a6 0xe8c02f828b04e1) (w 0x17b4116895881f7 0x3542ac819106ea 0xc8204ec127013a 0x8cc22c883101f6)))) (q (q (q (w 0x16b207dc3a30322 0x26da07fc2970b16 0x18c404385f9006e 0x3fc01d803f017a) (w 0x644118823301f6 0x13c404e865d0c9a 0xde09380f906ba 0xfe33682f50d35)) (q (w 0x13c4022865d0d0e 0x186c07c80370c7a 0x1c1201bc6810226 0x40c07980870b16) (w 0x21c081409d8322 0xde27b803681e7 0x1c5c33588850501 0xb2c07986ab0a5a))) (q (q (w 0x1b440ca40f381aa 0xde01b867881f3 0xd2c0d785290309 0xe8c3e886d10746) (w 0xde368803681ff 0x40634d816d0209 0x4043378a111235 0x13c432e80370cfa)) (q (w 0x40618f873a806f 0x65201bc0370d01 0x4fc08241078016 0x1a6a01bc66d006e) (w 0xdc34f40f381e6 0x16fc3508372820b 0x3cc34d863d0596 0x197433c869709e6))))) (q (q (q (q (w 0x34c079c105006e 0x5a2084c0f90d02 0x4ac2fd860f0096 0x19b408381088097) (w 0x42e01b86968213 0x1a02086c0bd0c79 0x56c08d40f381e6 0x1c943ee41118c9a)) (q (w 0x25c408881610c22 0x197406a86790c9a 0x41407986810bce 0x120416f40f38216) (w 0xb1400281a10372 0x15a41b986dd058e 0x14bc295850d0a9e 0x416109827b088e))) (q (q (w 0x131c17488510309 0x28bc34d83f702ce 0x19142e5808313f6 0x17c19e867d0176) (w 0x270c043803b0bfa 0x18f408282bd0dce 0x1a5c32e8687016a 0x44c01b810901e6)) (q (w 0x6403a80a48107 0x1d0c05e82070046 0x4041bd85fd00a2 0x188c16181130322) (w 0x14ac2b483730592 0x84c00286dc80eb 0xb1403a863d142a 0x153c2b48373058e)))) (q (q (q (w 0x9ec223852f0a56 0x24c27f81b6800b 0xc39b867d13f6 0x1415e86e70076) (w 0x3cc34b865d0d0e 0xe0418113006e 0x2852002c2cb0235 0xae401d8087017a)) (q (w 0x157437286ab00eb 0x141b985690a56 0x2a434b865d01aa 0x1a0408480370006) (w 0xc2f580f28007 0x2a434340038cda 0x137a049c13f0107 0x1764140846300f2))) (q (q (w 0x16e43a585110b32 0x1c0c21d84890b76 0x96c2b084010c7a 0xcdc34d82cb0906) (w 0x1a1c34b869309e6 0x35413d813f0cf2 0x2942c7801a80f3 0x2f41938023005a)) (q (w 0x6e0c882070e86 0xdc32e809300f1 0x1bba03cc0030212 0x1a02049c63d0426) (w 0x2c375407980f2 0x2c03c86ea814b 0x42404140798006 0x6a041c003027e)))))))) (q (q (q (q (q (q (q (w 0x231c001405180a2 0x1a6c1098228816b 0x354279803b0c7a 0x15c349816900a2) (w 0x4ac2fe865d0d02 0x12c041813b0016 0x1e409b8625016a 0x1bac08980370006)) (q (w 0xe33680030016 0xfdc01bc56508f9 0x12e00f8823069a 0x142c028c3530a45) (w 0x61203cc36b0536 0xa7c11c825702b2 0x213402580790c22 0x83c106869b0596))) (q (q (w 0x15a42cf81b309e2 0x14bc29585db0a9e 0x12e31e827b0a5a 0xa6c0c488ad0e65) (w 0x89c2914083853a 0x21342b785a306d6 0x140c28385410106 0x20e165808b0112)) (q (w 0x5600a806b1045 0x30c42e83410d6d 0x19cc151807f001a 0x82c00a8159030a) (w 0x8e40b380070e66 0xb2c0418611037a 0x46404384f10d36 0x32c06886230096)))) (q (q (q (w 0x19e413d84470192 0x654447863d099e 0x5603c829e801b 0xadc107820d0486) (w 0x1a6c165884f109a 0x1c5c2b4859f09e2 0x3408b852d0a56 0x223c31e867904f6)) (q (w 0x1a1c447863d008a 0x21b400186790cba 0x1a1c33c89f701a6 0xf040168478801b) (w 0x8441a6876b0bfa 0x10fc0c387330416 0xfa418a845d1062 0x13c41d187d1104a))) (q (q (w 0xb2c0228645005b 0x13c407d869b0c7a 0x34001865d0052 0x3400180290dd6) (w 0xcc2006c68713ee 0x91414685890ed2 0x19e2014c3a300be 0x19b4001803d001a)) (q (w 0x32c05f8372801b 0xc74311816b077e 0xc3c68411081e 0x14ac513404b8cba) (w 0x18f41b980450ad2 0x7431187430592 0x12c1f988230046 0xc006834d0cba))))) (q (q (q (q (w 0x15a402285e48047 0xb2c08183730c7a 0xfb434d80c9076a 0x8c3c084f307e6) (w 0x19741a684f70d2e 0x8e001800d0cf2 0x652025c4f70019 0xfea011c0d30046)) (q (w 0xe8c205880b00ba 0xa402584f30fda 0x8c1d18003001a 0x3423d86ea801b) (w 0xf400180230746 0x231c006c66d0006 0x188c20888228047 0xc00681310046))) (q (q (w 0x285430e400d8cda 0x1b406584ab013a 0x8e089869b0c46 0x3432e84f102d6) (w 0xa6069869f07ee 0x341e585bd0329 0xce422c863c8097 0x1a1c349869b063a)) (q (w 0x47c1e581950d2e 0x106c20c804b01a6 0x186c00680030052 0x28e434340298226) (w 0x1974278816b0046 0x16f42264023801a 0x44063404b8622 0x8c0ca80e107e2)))) (q (q (q (w 0xc02580030052 0x34c014800d0796 0x289c03a87be8047 0xdcc2b4852b0aba) (w 0xa632e80cb0592 0x19b408380230d3d 0x8c01e80028047 0x1384203830c8047)) (q (w 0x177c29d84d91392 0xdac10680770b4e 0x2854022875f06de 0xb2c49f888f0c7a) (w 0x197422384f10d36 0x12e33c827b0d0e 0xb2451387190d39 0x24f202ec65d0196))) (q (q (w 0xc52035c679111e 0x117420c855b06b6 0x11d42408335094a 0x83403b85bb08e2) (w 0x1d7c2fe86230416 0x285402289f500ba 0x1a6c165806b0c7a 0x1a4c343865d09e2)) (q (w 0x186c21d867904f6 0xc00680230226 0xf1c2bd817c80db 0x1d61d783c50862) (w 0x11d415a83350dd9 0x16ac12b843d030a 0xfdc4e4850b02ce 0x18c21985230c22)))))) (q (q (q (q (q (w 0x16ec1b5836f00ea 0x83410780770b4e 0x17f402e875f0c46 0x18f450a89f5008a) (w 0x13c434d806b0596 0x9ec349865d088e 0x12c03687d10cf2 0x44c30d80030046)) (q (w 0xf434f800d0d0e 0x49c32640238006 0x8c2f5869f0046 0x6e024801a8047) (w 0x19b2024c4ed0cf9 0x143af40238046 0x18f450a80450426 0x197427b8697014e))) (q (q (w 0x8a002c3cb0cf2 0x13cc011404b89ee 0x34002802280bb 0x1e042be40058cda) (w 0x24a031c40b081a 0xddc2fe816f0036 0xdcc31185690d72 0x1a6c16586930052)) (q (w 0x21433c865d0d2e 0x8c006804b00ba 0x19b40898003000a 0x2384257855e800b) (w 0x120c31e80450426 0x17f434982cb0036 0x1a6c33c865d0d2e 0x4ac09d84110226)))) (q (q (q (w 0x189427984f70016 0x44c0018023000a 0xc01e866d001a 0x10a2006c0d3000b) (w 0x454043808d0e4a 0x18c0a980c90222 0x8c375865d0c9a 0x19b4001800d000a)) (q (w 0x3619d85628007 0xe00280a50005 0x25c024400591ba 0x43c26a401b810e) (w 0x1db2011c0030d36 0x114132863d045a 0x136c27b8687007e 0x6fa014c35d0d02))) (q (q (w 0x255412c82170432 0x1c5c2b48281109e 0x1aac0ab852d0a56 0xfe06a82cb0cd6) (w 0x3b2024c50f02f5 0x188c136826f02de 0xdf40c6881306a2 0x23442cc81d3030a)) (q (w 0x18f40e3817b13e6 0x12408b85bf0076 0x86c2fe803f010e 0x44c01486970d3e) (w 0x8c16584690006 0x3c32e868101aa 0x6a2014c00506ba 0xae4426884f00e6))))) (q (q (q (q (w 0x14ac38b85690502 0x12606a82cb0a5a 0x13dc34386d30085 0x45c01d88688087) (w 0x10c34b803f0092 0x1423480290cf2 0x1a0406a84d504f6 0x1b8c00180230cba)) (q (w 0x44c00040298006 0x1401480030cba 0xc26a80030dc6 0x10541a680b88003) (w 0xbcc1e681530c46 0xc06586e30192 0x1974000800509b6 0x75c00a40298046))) (q (q (w 0xadc4278259033e 0x14ac38b85690b3e 0x4542bf81570a5a 0x21c468403f8596) (w 0xbcc13d835d007e 0xfc01e8678807f 0x11fc1fb84e0807f 0x9141c38441097a)) (q (w 0x1c5c2ed82b70482 0xd74468404385e6 0x12400686788093 0x45404384290f02) (w 0xfc34380430a5a 0xa437182f30596 0x8c00280030cba 0x600184d50002)))) (q (q (q (w 0x167c1f287f10b2d 0xff4296852b0e6a 0x9240c58184800b 0x19b2006c2910526) (w 0xc37140018002 0x1b8a000c0010016 0x38400840038016 0x4603a84328017)) (q (w 0x1b0c20184ab0acd 0x1a1c0938a308047 0x13e4325402989f6 0x13ec014802f0c8e) (w 0xefc1c088e68053 0xbc375403f877a 0xbc2f580288087 0x10e36880428053))) (q (q (w 0x135201fc6b7007d 0x1a3a014c02f0052 0x1a02024c9530da2 0x12e32e869b1012) (w 0x18f202ec1d30c79 0x73c31e40638406 0x1b60c8863c80d7 0x18f2026c04d0c79)) (q (w 0x89431e405980b2 0x1d610f863c80e7 0x18f203bc8070c79 0x7d422b407f8ee6) (w 0x2360fa84548107 0x18f2049c1f511d1 0x1b5c31e40979226 0x29e4ac863c813b))))))) (q (q (q (q (q (q (w 0x18f205ac9290c79 0x1ec431e40b98df2 0x2f6277863c8177 0x18f205fc28f0c79) (w 0x91c31e40c39352 0x32e0fa8222818f 0x1262068c4ad0c79 0x18c431e40d583ea)) (q (w 0x3b6341863c81c3 0x18f2079c1a30c79 0x3bc31e40fb8456 0x406100863c81df) (w 0x18f2081c72b0c79 0x7d402d41058eea 0x4264d8863c80b7 0x18f2006c00d0c79))) (q (q (w 0x100c12d410b84ce 0x8e2548022821f 0x4461a680e711e9 0x45624182d10341) (w 0x47e01480010251 0x601480010c69 0x20b2090c11f0c99 0x16419541239356)) (q (w 0x49e09080010dc6 0x49c00080590245 0x28432d40598242 0x48e00081210dc6) (w 0x14d402a87690fa9 0xa41d184fd0d7e 0x156000812308d2 0x1a1c39b804f0db1)))) (q (q (q (w 0x48c02a8697032a 0x1b4409140558002 0x48c01980fe824f 0x49e093819481ff) (w 0x15602a812101fe 0x12404d87c90db1 0x4843438697088e 0x1b6207fc1230002)) (q (w 0x20cc31180d910b2 0x84c01e868101fe 0x19b432e86870d2e 0x36600080590052) (w 0x55445f87150ba9 0x111c02c83ad0092 0x169a024c0010246 0x165c38680c5818a))) (q (q (w 0x1a6c34082cb0092 0x27e406c84f1007a 0x19f4343865d0cda 0x15409081270f3e) (w 0x48c02c811f0052 0xcc054403d8002 0xf409186d1032a 0xec3a589948067)) (q (w 0x120c427875f0ad2 0x84c279869b0596 0x27e427b86930d2e 0xf432e866d0066) (w 0x2a2019c0590052 0x221c308403d820e 0x188c0a38143009e 0x401485370cda))))) (q (q (q (q (w 0x47c019864d0256 0x12613184328067 0x40a027c25d0229 0x1b41b180a101ce) (w 0x15601980a1090e 0xfca02cc0330bd1 0x16434b40d98042 0x14c08640598d0e)) (q (w 0x28417988d080a7 0x40e019867881ff 0xbba073c0e70611 0x436109884f0b66) (w 0xcc08f80ff0c99 0x3fe00088dd0dc6 0x25c208ac1630c11 0x1b8c33c869710fa))) (q (q (w 0x484000803300b2 0x41602681048247 0x48c036805901e6 0x198c05480b6824f) (w 0x221a05bc25f022a 0x4a60af81a7003a 0xe8c05484f30221 0x25ca088c12300b2)) (q (w 0x40198121024e 0xa433641278d2e 0x4bc0258622825b 0x1c442ed8971022a) (w 0x213c2b4856b0aba 0x19e410981210d36 0x13cc32e81950066 0x49c000812d0222)))) (q (q (q (w 0x43408d404b80b2 0x45433c86810d26 0x4096865d0066 0x25cc0258059024e) (w 0x41c025c6970066 0x4363b1814a80b3 0x4095825f0052 0x44608f804b0c9a)) (q (w 0x3ce079806d0209 0x48c08881150079 0x44201ec04b0002 0x47c32680010252) (w 0x193c05b8660820b 0x2de07980330052 0x1a6c067899101a9 0x182c279816b0cf2))) (q (q (w 0x16408280b70c0a 0x44408a80f3007a 0x4019802904be 0x47c025864d0246) (w 0xf40198972807b 0x12e278803d8d2e 0xe5a028c36b00a1 0x193202cc033023e)) (q (w 0x402680e100da 0x2026c03d023e 0x23a03bc06d00ee 0x16403b83cb00aa) (w 0x23740008033009a 0x15604d80e6809b 0x4840ca80a101cd 0xa449340778002)))))) (q (q (q (q (q (w 0x284243408f8066 0x8443998195030e 0x1a6c2fe80410596 0x13c404780330cba) (w 0x1dc0008059007a 0xda2026c687009a 0x197434086230046 0x412f804d007a)) (q (w 0x136019893e8047 0xf427b86870046 0x97c0004023820e 0x412f804c80b3) (w 0x1bc1b78390809b 0x3c42ba836b0b2e 0x5ec29385990b46 0x1a6c3118681019e))) (q (q (w 0x134289804b0b86 0x197437180a10d0e 0xa407f86790cda 0x409080230066) (w 0x42a025c03d09ee 0x22cc029809b02ee 0x136000803d0052 0x1be3b4834d0781)) (q (w 0x1bd424881af0309 0x17343e8876b0ffa 0x4011803d0746 0x12c459893c80ef) (w 0xb44fc408f807a 0x97c2fe804113ea 0x19e434380dd011e 0xa433682cb0066)))) (q (q (q (w 0x8c278869b0cba 0x4090803d0096 0xe8c412806e805b 0x31440a404189e2) (w 0x17f402a8953112e 0x28e402089f913ea 0xb2c016804d0c46 0x19e434d865d0cda)) (q (w 0x47c01480b10d0e 0x12c01184f10066 0x8e0008121007a 0xb602c803310d9) (w 0x19744a988330c45 0x26c050820b0d02 0x1b402980a70d0e 0x352019c0010462))) (q (q (w 0x40c32e8681019e 0x5ac2e1803300ee 0x4842788023005a 0x13dc01e804b0052) (w 0xb40864023807a 0x1934000812b0052 0xf427b811f0046 0x18d2011c2b10003)) (q (w 0x92c00040298266 0xce16e8000805b 0x201ec1cb0001 0x3ac000404183aa) (w 0x13607180008097 0x2029c0e90001 0x37c000405581ca 0x1be06d800080b3))))) (q (q (q (q (w 0x203bc2bb0001 0xb8c000408f857e 0x2c61608000814f 0x35a05bc0230381) (w 0x93400040c58046 0x1ae0358000819f 0x206ac1c90001 0x1ef400040d787f2)) (q (w 0x376410800081b7 0x2041c0830001 0xe4000409d813a 0x37e25080008073) (w 0x2070c98f0001 0x12ec00040e39336 0x39e262800081cb 0x2074c4c90001))) (q (q (w 0x135c00040eb89a2 0x3ce4d6800081e3 0x205ac0b50001 0x15dc00040ff8f56) (w 0x4164f180008207 0x2085c6c70001 0x109c000410d8b02 0x4561dd80008223)) (q (w 0x208dc15d0001 0x164c000411f9142 0xd601a80008243 0x332091c3db0001) (w 0x278400040cd8046 0x4a63208000824f 0x2096c2db0001 0xb8400040bf817e)))) (q (q (q (w 0x31e0638000825f 0x2098c1a50001 0x196400041338b42 0x4de3288000826b) (w 0x209cc7b70001 0x79c00040cb8196 0x34606880008277 0x209ec1990001)) (q (w 0x3b4000413f85aa 0x5060f9800081db 0x20a1c5570001 0x22c400040fb81f6) (w 0x4060808000828b 0x189a0a3c9110001 0x20400040238046 0x5260c980008103))) (q (q (w 0x612000c0690001 0xe60a2803900fe 0x1a634984730d35 0x1a433c86010d25) (w 0x4bc05d84fc80d3 0x237408680d101ce 0x1fe26a802f00ba 0xe7c08181010eb5)) (q (w 0x110446e80cf01ca 0x52a03fc4d500fe 0x1d6c17e40138026 0x1fe279807e8177) (w 0x1daa05dc0bb00ed 0x1354000810d07ce 0x184c336400180ba 0x2d400680870c6a))))))))) (q (q (q (q (q (q (q (w 0xb0c33d820b03d6 0xf9c02c80e70c4a 0x17426a802f0ed2 0x2ea000c0010192) (w 0x1fc46e80cf073e 0x1ac000844109aa 0x3bc01c400181da 0x3dc340400d80d6)) (q (w 0xe634d86930cf2 0x1a1a02ec3fd015d 0x189431184fb0052 0x4fc01a81848053) (w 0x3201ac0010212 0x25c006407f8da6 0xe434b409780d6 0x1dc17e80330876))) (q (q (w 0x1d40c2802d01b6 0x18d402c862300e6 0x12c03f806b012e 0x40698081001a) (w 0x43a019c07f03fe 0x19e4340866d05a6 0xcc34b869b0d26 0x32402c804b0c46)) (q (w 0x2040358035001a 0xce069807f0002 0x15a438883e50d01 0x2fc09a891d05f2) (w 0x1dc1c382c306fa 0xc40c2802d01b6 0x32404b820b00c2 0x13c427b80bd006a)))) (q (q (q (w 0x1ac06980010066 0xa2016c07f001a 0x36006802d00b2 0xa605c825306b1) (w 0xa41e580ef0139 0xa6000800d00da 0xa4067806b01f5 0x30a014c001001a)) (q (w 0x18c0638031016a 0x34014806d00d6 0x8a000c0ed0002 0x360d081db11da) (w 0x15240c48179016d 0xb5c2b685070a86 0xa60dd81fc8047 0x32016c23101a5))) (q (q (w 0x1d2416782d10336 0x171c382845b0506 0x36022821303b2 0x1d3c03880070045) (w 0x8e10980450b5a 0x1ccc09382d30c45 0xa5c1498187031e 0x1a6c00680870046)) (q (w 0x111c234827b0426 0x19e434b80450082 0x1a7c2798001005a 0x3646e863501a6) (w 0x84c399804f0ad9 0xfcc01381268047 0x14cc06081f68063 0x16c425f89d08067))))) (q (q (q (q (w 0xdb4224819d0b5e 0x120c01185b706e2 0x177c34984f30d36 0x84c02280330b8e) (w 0x34c223802d0cf2 0x237434f800d0002 0x92006c6350d2e 0x144106820f00f2)) (q (w 0xa2011c5690b3e 0x83c453853f0312 0x9414d88a4804b 0x22402885a70ae2) (w 0x45c4f780710116 0x1ae402280230a56 0xdbc29c40258046 0xb628388ac8053))) (q (q (w 0x188c130829f0f69 0x61407f80359472 0x184411c809f026e 0x84410780230bfa) (w 0x19b40ca827b041a 0x176c278869b005e 0xe629585690a5a 0x974168819b0029)) (q (w 0xbec17c81fb002b 0x153c2b4859f0072 0x19b413d852f0a56 0xe6278869b005e) (w 0x151400380b703f9 0x83403888a7005a 0xfdc06e8150800f 0xa4c22980b2805b)))) (q (q (q (w 0xf0c14b83bf01e6 0x130416787070ea2 0x137425f83ce809f 0xdac219848b06de) (w 0x1ae42ed85a30046 0x1c2bc854d0aa2 0x1e106820f115a 0x23c19a82c3006d)) (q (w 0xefc18b804106be 0x169c2ef84330786 0x13c00380330b0e 0x45c04380c9005a) (w 0x1274234803913de 0x6542678001008a 0x1a6c343802f0cda 0x2174340400789e2))) (q (q (w 0xc5c3168335066e 0x1ed41e18623077e 0x15a4285829f0a46 0x11408c852b0b3e) (w 0x54406c8158805b 0x9840c283f71472 0x1a6c343802d04ae 0x14ac2b4852d0bb6)) (q (w 0x184400080450232 0x140258680805b 0x184404f802d0192 0x84410780250bfa) (w 0x19b4223827b041a 0x13c434d8687005e 0xf2c2de87d10d26 0x34c0ca800d000e)))))) (q (q (q (q (q (w 0xb600080450232 0x116c38280150e91 0x464295859f005a 0x19b4000804504f6) (w 0x13c434d8687005e 0x31200ac0d3001a 0x3d2016c3fd0812 0x15ac25f852500fa)) (q (w 0x1a8c3da87670056 0xfc08a80c5069e 0x172015c0c907c2 0xd7c2c285830786) (w 0x61201bc045066e 0x1a04015813701aa 0x264004802d006e 0x145c28c851f0a42))) (q (q (w 0x83404388ad053e 0x94308820f0422 0x9ec349869b088e 0x542004c0710002) (w 0x1a1c1fb8a390062 0x12c4236835e8057 0x61c1be831703fa 0x172414983bd077e)) (q (w 0x9641e185530b06 0x1c1c2ef85d9052e 0xb3c01584e10ea2 0x11406480090982) (w 0x1a4c34d86870002 0x2c01a4009810e 0x1a042ed8569007e 0x45c002852d0a56)))) (q (q (q (w 0x83c01286110012 0x114223827b041a 0x1a4c34d86870002 0x11ac2714009810e) (w 0x217431182d30ebe 0xdc1af8681066a 0x10cc1e183bf062e 0x161c34d86870056)) (q (w 0x11401985df0b4e 0x45c00286808017 0x2400580c90096 0x1f442de8015010e) (w 0x1a6c00383cb0d26 0x133c0ca866d0d0e 0x34c00684f1005e 0x3427b8001008a))) (q (q (w 0x1631a88dd0cf2 0x1e1fa80270161 0x1646e80f90009 0x1a1c34085970d35) (w 0x1608380048013 0x2e00288650329 0x21b2006c1230009 0x34c00286f5008e)) (q (w 0x2840ca4015832a 0x1f540698005004b 0x1402a8015000a 0xae00f8132802b) (w 0x11f2016c0930c91 0x4a401081450bba 0x1400686f50082 0x32010c195002a))))) (q (q (q (q (w 0x1401088e5004a 0x13c4394400d802a 0x382010c6f5008e 0x1f4414a82930f12) (w 0xb4c39988dd030e 0x17f434d86230422 0xec02380210e52 0x28437a823111ca)) (q (w 0x3406981950796 0x860008005002a 0x341e5802d0001 0x8400581950042) (w 0x57c01581248017 0x2c0028015034e 0x1402a81cd020e 0x1354051805e800b))) (q (q (w 0x4f2005c6eb000a 0x114056400d800a 0x84c31a80cb0206 0x1a5c002812d0002) (w 0x8604a80159202 0x45c04380c90261 0x14096800113de 0x140968001008a)) (q (w 0x342798020804b 0x612010c00b09e2 0x63c13a81e9121a 0x37c07481030082) (w 0xae00283a301ca 0xbc40fe81b90291 0x40c0c0817f030e 0x4002808301d2)))) (q (q (q (w 0xbdc1618102805b 0x153c2b4802d052e 0x114012852f0a56 0xac0008005025a) (w 0x254018c66d0c6a 0x1a5a019c0210016 0x15a401682970dba 0x94297852b0a9e)) (q (w 0x140968001008a 0x84015866d0c6a 0xc005803309ee 0xe010800b0056) (w 0x1a5c00081ed0c85 0x19b404a84f10cf2 0x8c29586fa8017 0x193402282870c22))) (q (q (w 0x19e400086870d36 0x2e005866d012a 0x18d2010c4f10d2d 0x7b40f7400b8016) (w 0x19b433c864d0002 0x2e31a80a50016 0x8e096890b1191 0x7ec14b818701d1)) (q (w 0x1400082130dba 0x15a404880210067 0x114297852b0a9e 0x2c0968001004a) (w 0x2a01ac095000a 0x8e01a80050046 0x740e280670be5 0x434064804b002e))))))) (q (q (q (q (q (q (w 0x7f40ba86230372 0x3a40758187023e 0xbe414b820b0422 0x33c08182c305ee) (w 0x14ac2b4852d0d36 0x114012852f0a9e 0x254002812d0002 0x2c01180030cda)) (q (w 0x1404240038c6a 0x153c2b48032802f 0x94022852f0a56 0x76002812d0002) (w 0x2c001805703de 0x442001c6350cda 0x472005c005019e 0x1ec00140238226))) (q (q (w 0x21e409640338c9a 0x50a01ac0050066 0x82c3604037800a 0x163c4028065030e) (w 0x10b40bb8105061e 0xe1408d812501fa 0x9c00f80190586 0x51c09c80070372)) (q (w 0x400280cf00a6 0x19b4019803509e2 0x171434940078006 0x9d4078837d0d02) (w 0x43409081050372 0x50421d812d019e 0xdc00285c300aa 0x9e4fa85fc8033)))) (q (q (q (w 0x97c09081b90586 0x1c00c806f0292 0x4b433680030016 0xcc01a84f10002) (w 0x1e0018013000a 0x6e416187a1004d 0x14096810d0242 0x19b400180550002)) (q (w 0x492003c0070066 0x154002810d003e 0xc01980070256 0x1352003c6d10007) (w 0x14001835d025a 0xd7409686eb000e 0x13ec001c0050006 0xc27c8878800f))) (q (q (w 0xc02180070cf2 0xe001802f09aa 0x1bac00282f301c5 0x14c413f8748800f) (w 0x4e19a862c8017 0x1a1c34b805b0bd1 0x135400280010dd6 0xd7400680148033)) (q (w 0x13f40028019025a 0xc5c009810a801b 0x19e402f8087011a 0x141d180010dd6) (w 0x135400283a30fea 0x19c411840138c6a 0x61409d803d0922 0xb414b82a90546))))) (q (q (q (q (w 0x14bc295854f0ad2 0xc0008025008a 0x14278802b025a 0x3631a8013001a) (w 0x2a426a401389e6 0x1e0068005000e 0x1e00380130061 0x1040a4400d814a)) (q (w 0x1c312800d000a 0x2e2eb800a800f 0x7b4109867908a2 0x433686eb0d2e) (w 0x191c2f5864a801b 0x4e278800d801a 0x12200ac1b10035 0x54c25283f70902))) (q (q (w 0x167c29685db0662 0x7743da40198a56 0x188c51c82d3112e 0x167c00c80c9009a) (w 0x14b429585250ad2 0x27ba00cc20b0d36 0xdac1b78019002a 0x1a1c33c8287008a)) (q (w 0x3400980010cda 0x193437586d1000a 0xdac1c98028801b 0x1cd42cf83e30012) (w 0x261fe852d0a56 0x27bc04381650b09 0x188c2fe80c90012 0xf741ba84a30416)))) (q (q (q (w 0x40228287066e 0xff41d580030156 0x2436886788013 0x1a1c34986810d36) (w 0x3400281730cda 0x193437580070026 0x4b2004c63509aa 0x82006c0050966)) (q (w 0x36004800d003a 0x4e0dc804b0219 0xc04f839901ad 0x4200ac005019e) (w 0xbec17b820f1412 0x61c00981fc8023 0xdbc008829701d2 0x1a1c1b5866d0cfa))) (q (q (w 0x14ac2cf8569002a 0x114012852f0a9e 0x460008005025a 0xbda009c0cd0cf9) (w 0x4c414b80590b82 0x33c001809f1306 0x4c3404015800a 0x1a6c008866d002a)) (q (w 0x942958569001a 0x2631a8009000e 0x29c081400d814a 0x140048625001a) (w 0x1415480ea8023 0x1c00680138006 0x47c08140118022 0x1400680090c4a)))))) (q (q (q (w 0x85400540098022 0x2400b86ea8017 0x1b4400787dc801b 0x34004800307ae) (w 0x13dc005400d800a 0x1b4400689030c9a 0x1bac33680090002 0x2e052863509aa)) (q (w 0x2c336801d0d2d 0x13408f8120801b 0x1a42da81f8801f 0x3c33686970426) (w 0x13cc0a480130372 0xd7427b800d0c4a 0x402280070012 0x18d4002800b025a))) (q (w 0x4c2003c0230003 0x4003809b00aa 0x13e4000c003000a 0x135400080430d3e) (w 0x427d8001005e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h60 h69 h95 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z1176 u95 95),Z2335,Z3918⟩,⟨Z498,(R u59 Z1351 59),Z2753,(R (R Z4131 u60 60) u124 124)⟩,⟨Z715,(R u128 Z1647 128),Z3318,Z715⟩,⟨(R u82 Z907 82),Z2091,Z3661,(R u82 Z907 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1212,Z2374,Z3957⟩,⟨Z557,Z1421,(R u128 Z2900 128),Z557⟩,⟨(R Z772 u111 111),(R (R Z1794 u67 67) u97 97),Z3447,(R Z772 u111 111)⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3759,(R u18 Z985 18)⟩⟩,⟨⟨Z310,Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4035⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),Z2972,Z613⟩,⟨Z788,Z1886,Z3500,Z788⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2222 u111 111) u123 123),Z3823,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z400,(R u18 Z1303 18),(R (R Z2694 u114 114) u124 124),Z4067⟩,⟨(R u69 Z653 69),Z1535,(R (R Z3200 u61 61) u64 64),(R u69 Z653 69)⟩,⟨Z811,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3594,Z811⟩,⟨(R u18 Z1095 18),Z2276,Z3881,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1181 u95 95) u119 119),Z2345,Z3928⟩,⟨Z513,Z1369,Z2768,Z4140⟩,⟨Z719,(R u128 Z1652 128),Z3327,Z719⟩,⟨(R Z941 u17 17),(R (R Z2112 u73 73) u97 97),Z3697,(R Z941 u17 17)⟩⟩,⟨⟨(R u69 Z244 69),Z1216,Z2379,Z3966⟩,⟨(R (R Z564 u67 67) u73 73),Z1428,(R u59 Z2915 59),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),Z3458,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3765,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z329 69),Z1265,(R u59 Z2603 59),Z4044⟩,⟨Z618,Z1503,(R (R Z3012 u114 114) u124 124),Z618⟩,⟨Z792,(R u69 Z1893 69),Z3524,Z792⟩,⟨(R u69 Z1057 69),Z2230,Z3833,(R u69 Z1057 69)⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1322 82),Z2700,Z4074⟩,⟨Z660,Z1546,(R u128 Z3218 128),Z660⟩,⟨Z815,(R (R Z2010 u111 111) u119 119),Z3614,Z815⟩,⟨(R u82 Z1109 82),(R (R Z2302 u47 47) u61 61),Z3900,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1190,Z2359,(R (R Z3938 u60 60) u124 124)⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),Z2783,Z4157⟩,⟨Z723,(R u98 Z1736 98),Z3339,Z723⟩,⟨Z961,Z2117,Z3730,Z961⟩⟩,⟨⟨(R u69 Z277 69),Z1223,(R u40 Z2446 40),Z3976⟩,⟨Z594,Z1447,(R Z2937 u61 61),Z594⟩,⟨Z780,(R u98 Z1839 98),Z3465,Z780⟩,⟨(R u82 Z1010 82),(R u59 Z2186 59),Z3800,(R u82 Z1010 82)⟩⟩,⟨⟨Z336,(R (R Z1285 u73 73) u81 81),Z2630,Z4053⟩,⟨Z630,Z1515,(R u63 (R u59 Z3031 59) 63),Z630⟩,⟨Z796,(R u40 (R u34 Z1917 34) 40),Z3542,Z796⟩,⟨Z1064,Z2250,Z3855,Z1064⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1329 82),(R (R Z2722 u55 55) u61 61),Z4104⟩,⟨Z694,Z1552,(R u128 (R u127 Z3292 127) 128),Z694⟩,⟨Z820,(R u40 Z2017 40),Z3619,Z820⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3906,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1200,Z2364,Z3949⟩,⟨Z536,Z1400,(R Z2804 u114 114),(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R Z749 u31 31) u47 47),Z1777,Z3418,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z2137 34),Z3739,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨Z288,Z1227,(R (R Z2483 u104 104) u111 111),Z4019⟩,⟨Z605,(R (R Z1471 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z605⟩,⟨Z784,(R (R Z1874 u5 5) u33 33),Z3491,Z784⟩,⟨Z1023,Z2211,Z3808,Z1023⟩⟩,⟨⟨Z346,(R u18 Z1290 18),(R (R Z2646 u119 119) u123 123),Z4060⟩,⟨(R u69 Z646 69),Z1529,(R (R u59 Z3042 59) u60 60),(R u69 Z646 69)⟩,⟨Z807,(R u98 Z1948 98),Z3561,Z807⟩,⟨(R u18 Z1081 18),Z2258,Z3873,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1337,(R (R Z2747 u119 119) u125 125),(R (R Z4112 u60 60) u124 124)⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),(R u128 (R u127 Z3299 127) 128),Z703⟩,⟨(R u18 Z890 18),(R u40 Z2028 40),Z3635,(R u18 Z890 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2330,Z3913,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1177 u95 95) u119 119),Z2339,Z3919⟩,⟨(R (R Z509 u66 66) u73 73),(R u59 Z1356 59),Z2755,Z4132⟩,⟨Z716,(R u128 Z1648 128),Z3319,Z716⟩,⟨(R u82 Z910 82),Z2093,Z3680,(R u82 Z910 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1213,Z2375,(R (R Z3959 u60 60) u124 124)⟩,⟨(R (R Z559 u67 67) u73 73),Z1423,(R u128 Z2903 128),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z3451,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z3762,(R u82 Z997 82)⟩⟩,⟨⟨Z317,Z1242,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4038⟩,⟨Z614,Z1500,(R (R Z2989 u50 50) u60 60),Z614⟩,⟨Z789,(R u69 Z1887 69),Z3505,Z789⟩,⟨Z1051,Z2223,Z3829,Z1051⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1306 18),(R Z2696 u114 114),Z4069⟩,⟨Z654,Z1536,(R (R Z3201 u61 61) u64 64),Z654⟩,⟨Z812,(R (R Z2006 u104 104) u111 111),Z3595,Z812⟩,⟨(R u82 Z1103 82),(R (R Z2297 u47 47) u61 61),Z3895,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z184,Z1182,Z2356,Z3930⟩,⟨Z517,Z1370,(R Z2776 u50 50),Z4153⟩,⟨Z720,(R Z1653 u95 95),Z3328,Z720⟩,⟨Z948,(R (R Z2114 u73 73) u97 97),Z3706,Z948⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1217,Z2380,Z3969⟩,⟨Z565,Z1432,(R u59 Z2916 59),Z565⟩,⟨Z777,(R u98 Z1827 98),Z3460,Z777⟩,⟨(R u82 Z1007 82),Z2170,Z3773,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1268,(R u59 Z2609 59),Z4046⟩,⟨Z621,Z1504,(R (R Z3017 u114 114) u124 124),Z621⟩,⟨Z793,(R u69 Z1894 69),Z3536,Z793⟩,⟨Z1058,Z2236,Z3848,Z1058⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1323 82),Z2710,Z4075⟩,⟨(R u69 Z664 69),Z1549,(R u128 Z3219 128),(R u69 Z664 69)⟩,⟨Z816,(R u40 Z2013 40),Z3615,Z816⟩,⟨(R u82 Z1113 82),Z2307,Z3901,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1191,Z2361,Z3940⟩,⟨Z525,(R (R Z1392 u95 95) u123 123),Z2787,(R (R Z4160 u60 60) u124 124)⟩,⟨Z724,(R u98 Z1739 98),Z3341,Z724⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2119 34),Z3733,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z281 69),Z1224,(R (R Z2458 u47 47) u64 64),Z3977⟩,⟨Z595,Z1455,Z2958,Z595⟩,⟨Z781,(R u98 Z1841 98),Z3467,Z781⟩,⟨(R u82 Z1011 82),(R Z2192 u47 47),Z3801,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1286 u73 73) u81 81),Z2636,Z4055⟩,⟨Z631,Z1516,(R u63 (R u59 Z3035 59) 63),Z631⟩,⟨Z797,(R u40 (R u34 Z1918 34) 40),Z3543,Z797⟩,⟨(R u69 Z1065 69),Z2253,Z3856,(R u69 Z1065 69)⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1331 82),(R (R Z2724 u55 55) u61 61),Z4105⟩,⟨Z695,Z1606,(R u128 (R u127 Z3293 127) 128),Z695⟩,⟨Z821,(R u40 Z2019 40),Z3620,Z821⟩,⟨Z1126,(R (R Z2326 u111 111) u125 125),Z3908,Z1126⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1202,Z2365,Z3951⟩,⟨Z544,Z1406,(R Z2805 u114 114),(R (R Z4167 u60 60) u124 124)⟩,⟨Z751,Z1778,Z3424,Z751⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3741,(R u18 Z972 18)⟩⟩,⟨⟨Z300,Z1228,Z2488,Z4030⟩,⟨Z606,(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z606⟩,⟨Z785,Z1880,Z3495,Z785⟩,⟨Z1027,(R (R Z2217 u111 111) u123 123),Z3809,Z1027⟩⟩,⟨⟨(R Z351 u67 67),(R u18 Z1297 18),(R (R Z2671 u50 50) u60 60),Z4061⟩,⟨Z647,Z1532,Z3177,Z647⟩,⟨Z808,(R Z1955 u104 104),Z3582,Z808⟩,⟨(R u18 Z1083 18),Z2262,Z3874,(R u18 Z1083 18)⟩⟩,⟨⟨Z471,Z1341,(R (R Z2748 u119 119) u125 125),Z4113⟩,⟨Z707,(R (R Z1631 u31 31) u64 64),(R u128 (R u127 Z3300 127) 128),Z707⟩,⟨(R u18 Z894 18),(R u40 Z2031 40),Z3637,(R u18 Z894 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2331,Z3914,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1179 u95 95) u119 119),Z2341,Z3924⟩,⟨(R (R Z510 u66 66) u73 73),(R u59 Z1357 59),Z2761,Z4137⟩,⟨Z717,(R u128 Z1650 128),Z3323,Z717⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2096,Z3684,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1214,Z2376,Z3960⟩,⟨(R (R Z560 u67 67) u73 73),Z1425,(R (R Z2908 u104 104) u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z3452,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),Z3763,(R u82 Z998 82)⟩⟩,⟨⟨Z320,(R Z1259 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4040⟩,⟨Z616,Z1501,Z2997,Z616⟩,⟨Z790,(R u69 Z1888 69),Z3517,Z790⟩,⟨(R u69 Z1052 69),Z2224,Z3830,(R u69 Z1052 69)⟩⟩,⟨⟨(R Z402 u104 104),(R u82 Z1316 82),(R (R Z2697 u114 114) u124 124),Z4070⟩,⟨(R u69 Z658 69),Z1538,(R u128 Z3214 128),(R u69 Z658 69)⟩,⟨Z813,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3596,Z813⟩,⟨(R u82 Z1107 82),(R (R Z2299 u47 47) u61 61),Z3896,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z185,Z1184,Z2357,Z3931⟩,⟨Z518,Z1381,Z2781,Z4154⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,Z721⟩,⟨Z950,(R (R Z2115 u73 73) u97 97),Z3716,Z950⟩⟩,⟨⟨(R u69 Z275 69),Z1218,Z2381,Z3972⟩,⟨Z568,Z1437,Z2922,Z568⟩,⟨Z778,(R u98 Z1828 98),Z3462,Z778⟩,⟨(R u82 Z1008 82),(R u59 Z2173 59),Z3774,(R u82 Z1008 82)⟩⟩,⟨⟨Z334,Z1274,(R u59 Z2614 59),(R (R Z4048 u60 60) u124 124)⟩,⟨Z622,Z1510,(R u63 (R u59 Z3029 59) 63),Z622⟩,⟨Z794,(R u69 Z1898 69),Z3538,Z794⟩,⟨(R u69 Z1059 69),Z2241,Z3849,(R u69 Z1059 69)⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1325 82),Z2719,(R (R Z4077 u60 60) u124 124)⟩,⟨(R Z667 u73 73),Z1550,Z3222,(R Z667 u73 73)⟩,⟨Z817,(R u40 Z2014 40),Z3617,Z817⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3902,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1192,Z2362,Z3945⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),Z2788,Z4161⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3375,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2131 34),Z3735,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z282 69),Z1225,(R u128 Z2473 128),(R (R Z3979 u60 60) u124 124)⟩,⟨Z599,(R (R Z1469 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),Z599⟩,⟨Z782,Z1852,Z3488,Z782⟩,⟨(R u82 Z1012 82),Z2200,Z3803,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1287 u73 73) u81 81),(R (R Z2641 u119 119) u123 123),Z4056⟩,⟨Z634,Z1527,(R u63 (R u59 Z3036 59) 63),Z634⟩,⟨Z804,(R u98 Z1936 98),Z3553,Z804⟩,⟨(R u69 Z1069 69),Z2254,Z3866,(R u69 Z1069 69)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),Z4109⟩,⟨Z697,(R (R Z1628 u31 31) u64 64),(R u128 (R u127 Z3294 127) 128),Z697⟩,⟨Z826,(R u40 Z2020 40),Z3632,Z826⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3909,Z1129⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1210,Z2368,Z3952⟩,⟨Z545,Z1411,Z2859,Z545⟩,⟨Z752,Z1780,Z3427,Z752⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3756,(R u18 Z974 18)⟩⟩,⟨⟨Z308,Z1230,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4032 u60 60) u124 124)⟩,⟨Z611,(R (R Z1496 u95 95) u125 125),Z2965,Z611⟩,⟨Z786,Z1881,Z3496,Z786⟩,⟨Z1038,(R (R Z2219 u111 111) u123 123),Z3813,Z1038⟩⟩,⟨⟨Z353,(R u18 Z1299 18),Z2679,(R (R Z4063 u60 60) u124 124)⟩,⟨Z648,Z1533,(R (R Z3198 u61 61) u64 64),Z648⟩,⟨Z809,Z1958,Z3589,Z809⟩,⟨(R u18 Z1088 18),Z2267,Z3875,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z483 u2 2),(R u59 Z1345 59),(R (R Z2750 u119 119) u125 125),(R (R Z4122 u60 60) u124 124)⟩,⟨Z713,(R Z1632 u64 64),(R u128 (R Z3316 u124 124) 128),Z713⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2332,(R (R Z3916 u60 60) u124 124),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z1180 u95 95) u119 119),Z2343,Z3925⟩,⟨Z512,(R u59 Z1361 59),Z2762,(R (R Z4139 u60 60) u124 124)⟩,⟨Z718,(R u128 Z1651 128),Z3325,Z718⟩,⟨Z917,Z2102,Z3688,Z917⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1215,Z2378,Z3965⟩,⟨(R (R Z562 u67 67) u73 73),Z1426,Z2912,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),Z3456,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),Z3764,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z328 69),Z1262,Z2594,Z4041⟩,⟨Z617,Z1502,Z2998,Z617⟩,⟨Z791,Z1892,Z3521,Z791⟩,⟨Z1053,Z2228,Z3832,Z1053⟩⟩,⟨⟨(R Z403 u104 104),(R u82 Z1319 82),(R (R Z2699 u114 114) u124 124),Z4073⟩,⟨(R u69 Z659 69),Z1540,(R u128 Z3216 128),(R u69 Z659 69)⟩,⟨Z814,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3613,Z814⟩,⟨(R u82 Z1108 82),(R (R Z2300 u47 47) u61 61),Z3897,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨Z187,Z1187,Z2358,Z3936⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),Z2782,(R (R Z4156 u60 60) u124 124)⟩,⟨Z722,(R u98 Z1735 98),Z3337,Z722⟩,⟨Z952,(R (R Z2116 u73 73) u97 97),Z3726,Z952⟩⟩,⟨⟨(R u69 Z276 69),Z1222,Z2435,Z3975⟩,⟨Z593,(R Z1446 u124 124),(R u59 Z2928 59),Z593⟩,⟨Z779,(R u98 Z1829 98),Z3464,Z779⟩,⟨(R u82 Z1009 82),(R u59 Z2180 59),Z3794,(R u82 Z1009 82)⟩⟩,⟨⟨Z335,(R (R Z1282 u73 73) u81 81),Z2623,Z4050⟩,⟨Z628,Z1513,(R u63 (R u59 Z3030 59) 63),Z628⟩,⟨Z795,Z1905,Z3540,Z795⟩,⟨(R u69 Z1063 69),(R Z2247 u60 60),Z3854,(R u69 Z1063 69)⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1328 82),(R (R Z2721 u55 55) u61 61),Z4078⟩,⟨Z671,Z1551,Z3223,Z671⟩,⟨Z818,(R u40 Z2016 40),Z3618,Z818⟩,⟨(R u82 Z1119 82),(R Z2324 u111 111),Z3903,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1197,Z2363,Z3946⟩,⟨Z531,Z1394,Z2795,(R (R Z4163 u60 60) u124 124)⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z3378,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2132 34),Z3738,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z287,Z1226,(R u128 Z2477 128),Z3980⟩,⟨Z600,(R (R Z1470 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z600⟩,⟨Z783,Z1866,Z3489,Z783⟩,⟨Z1021,Z2205,Z3806,Z1021⟩⟩,⟨⟨(R u69 Z342 69),Z1288,(R (R Z2642 u119 119) u123 123),Z4059⟩,⟨(R Z643 u5 5),Z1528,(R u63 (R u59 Z3037 59) 63),(R Z643 u5 5)⟩,⟨Z805,(R u98 Z1937 98),Z3559,Z805⟩,⟨(R u18 Z1077 18),Z2256,Z3868,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1334 82),Z2736,Z4110⟩,⟨Z701,(R (R Z1629 u31 31) u64 64),(R u128 (R u127 Z3298 127) 128),Z701⟩,⟨Z829,(R u40 Z2021 40),Z3633,Z829⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,Z3912,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1211,Z2370,Z3955⟩,⟨Z548,(R Z1418 u60 60),(R (R Z2881 u55 55) u64 64),Z548⟩,⟨(R Z771 u95 95),Z1789,Z3428,(R Z771 u95 95)⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3758,(R u18 Z981 18)⟩⟩,⟨⟨Z309,Z1231,Z2525,Z4034⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),Z2971,Z612⟩,⟨Z787,(R u69 Z1882 69),Z3498,Z787⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2221 u111 111) u123 123),Z3816,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨Z391,(R u18 Z1302 18),Z2680,Z4064⟩,⟨(R u69 Z652 69),Z1534,(R (R Z3199 u61 61) u64 64),(R u69 Z652 69)⟩,⟨Z810,(R (R Z1984 u47 47) u55 55),Z3591,Z810⟩,⟨(R u18 Z1089 18),(R Z2275 u124 124),Z3879,(R u18 Z1089 18)⟩⟩,⟨⟨Z497,(R u59 Z1350 59),(R (R Z2752 u119 119) u125 125),Z4124⟩,⟨Z714,(R u128 Z1645 128),Z3317,Z714⟩,⟨(R u82 Z906 82),(R Z2088 u33 33),Z3641,(R u82 Z906 82)⟩,⟨Z1161,Z2333,Z3917,Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
