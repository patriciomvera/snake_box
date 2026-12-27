import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2577737 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469269532) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 15906480331) (lf 7584161841)) (node (node (lf 5570256915) (lf 113261912113206) (lf 5570256915) (lf 5570256915)) (lf 4094107701) (lf 118211795902611) (lf 2072795)) (node (node (lf 14563877015) (lf 133054732320846) (lf 14563877015) (lf 14563877015)) (lf 33539064487963) (lf 136903762043033) (lf 3277107)) (node (lf 15101075609) (lf 1859779) (lf 193520556802128) (lf 3359083))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 11812552870) (lf 114912858300615) (lf 1666395641519685682)) (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 11437233557518980268054) (lf 6241820693) (lf 16980484285)) (node (node (lf 87421711769747) (lf 131956025983066) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311931) (lf 1558296054712647706) (lf 3440961)) (node (lf 434217) (lf 13893181639) (lf 2007269) (lf 3408249))) (node (node (node (lf 5033385995) (lf 133051511095326) (lf 5033385995) (lf 5033385995)) (lf 16174686377) (lf 101553901350691461298487368) (lf 68727597867093)) (node (node (lf 47830836371463) (lf 15369502784) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558553) (lf 1540279456911474710) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 16643981413) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139101174472885) (lf 51133398229021) (lf 3211601)) (node (lf 12282306727) (lf 14027399367) (lf 16712016041) (lf 100065222246416))) (node (node (node (lf 43432789794827) (lf 15033720928) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 132505178546321) (lf 9298262528114529304756)) (node (node (lf 118208171532423) (lf 1597546) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297257) (lf 53332287348761) (lf 3473695)) (node (lf 12953313437) (lf 175926223011888) (lf 139103053766813) (lf 3539291)) (node (lf 12416589993) (lf 113813212455051) (lf 68727060930637) (lf 102264782405656)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 7315234829) (lf 14027432077) (lf 132507057660081)) (node (node (lf 14161191059) (lf 12214640694) (lf 14161191059) (lf 14161191059)) (lf 12416622771) (lf 120410953375891) (lf 1794235)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 1414163272303001626) (lf 136904298930377) (lf 3424567)) (node (lf 1008911880251736216) (lf 1679555) (lf 15101272273) (lf 3285391))) (node (node (node (lf 13355901063) (lf 102265185058846) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 13960339654) (lf 16443662515)) (node (node (lf 117110136316053) (lf 12483117114) (lf 117110136316053) (lf 117110136316053)) (lf 1396146124410372118) (lf 16443416787) (lf 3162371)) (node (node (lf 120407060603027) (lf 15369764960) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 14832853203) (lf 3178821)) (node (lf 1482915) (lf 13893165191) (lf 15235342503) (lf 3539321))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 114912858316945) (lf 112434676557187076642734132)) (node (node (lf 100615582834835) (lf 136352327729216) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 119311441649815) (lf 3293461)) (node (node (lf 10478164998020038606868) (lf 16107044970) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100905971869) (lf 68725987057741) (lf 3293523)) (node (lf 12282290311) (lf 15638077641) (lf 7315742819) (lf 117657408552976))) (node (node (node (lf 44533509398537) (lf 16107044899) (lf 44533509398537) (lf 44533509398537)) (lf 133602810945683) (lf 8855446076609772716176) (lf 1693419988130267224)) (node (node (lf 7895918115861830975622) (lf 16241942642) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280857) (lf 66526963769429) (lf 3195173)) (node (lf 15100797081) (lf 12953559225) (lf 123709890863261) (lf 3408225)) (node (lf 1400875) (lf 981896882577490058) (lf 139104396091565) (lf 113259898847256)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 12685090997) (lf 8929188018558074372242) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 12685107371) (lf 9150593986187843240136) (lf 3391803)) (node (lf 319523) (lf 1876169) (lf 1089996469384528034) (lf 3424627))) (node (node (node (lf 1138699) (lf 113260301500446) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 53331750412361) (lf 16309182643)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 14564368533) (lf 3260675)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311901) (lf 990912328639266970) (lf 3293509)) (node (lf 1482925) (lf 5436416071) (lf 15570878630) (lf 3391869))) (node (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 132506252353743) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 118761685926038) (lf 3522841)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 9298023808194401697948) (lf 123709890978005) (lf 3424599)) (node (lf 3825606697) (lf 1663051) (lf 7181459531) (lf 131951059927056))) (node (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 8929061901273753084066) (lf 63228026200147) (lf 136905641238745)) (node (node (lf 7896026205551422750854) (lf 16913031292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614182553) (lf 123709622509781) (lf 3326245)) (node (lf 10537345169) (lf 1597507) (lf 9298167940976811344076) (lf 3539297)) (node (lf 12550774955) (lf 7315497035) (lf 1135037413527748780) (lf 10201374744)))) (node (node (node (node (lf 2617319431) (lf 10469851164) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 5302214727) (lf 1990771)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 16443220149) (lf 5973385299) (lf 16980549869)) (node (node (lf 32437673615371) (lf 123159932829786) (lf 32437673615371) (lf 32437673615371)) (lf 1548349) (lf 51133398278219) (lf 3244349)) (node (lf 1368227) (lf 1026937276964864194) (lf 958565) (lf 3309941))) (node (node (node (lf 1812062219) (lf 10604027934) (lf 1812062219) (lf 1812062219)) (lf 11879686289) (lf 53331750395921) (lf 66528306159701)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 120409073901723) (lf 16107044965) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 68725987057755) (lf 3342663)) (node (lf 1368103) (lf 7047094345) (lf 16712081641) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 14362001443) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225610002451) (lf 123709085556881) (lf 139104664330421)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297269) (lf 53332287348821) (lf 3522845)) (node (node (lf 10671579287) (lf 138554706460786) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 139103053766869) (lf 3293529)) (node (lf 7046766601) (lf 50033081278475) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 10330573028832560988168) (lf 13825253454) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9150418326558640242840) (lf 136904298930391) (lf 3309867)) (node (lf 15100780689) (lf 811075) (lf 1843297) (lf 3309923)) (node (lf 1417261) (lf 5436448781) (lf 1974385) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 13758980237) (lf 7583965233)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 133605361361107) (lf 2072763)) (node (node (lf 14563877013) (lf 136353267253326) (lf 14563877013) (lf 14563877013)) (lf 33539064422427) (lf 136904298930389) (lf 3309875)) (node (lf 15101075601) (lf 630857) (lf 193520556769360) (lf 3244397))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 1441962) (lf 114363102478534) (lf 1666395090623021106)) (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 7852433429) (lf 16980353213)) (node (node (lf 87421711769739) (lf 133055537627226) (lf 87421711769739) (lf 87421711769739)) (lf 68723570860085) (lf 1558296054712582170) (lf 3506497)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 15638225095) (lf 3424633))) (node (node (node (lf 5033517067) (lf 136350046027806) (lf 5033517067) (lf 5033517067)) (lf 12953460881) (lf 101553901283135817486237712) (lf 68727597867061)) (node (node (lf 47832447049751) (lf 12885770304) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 1540279456911376406) (lf 3244303)) (node (node (lf 8043618171440365453450) (lf 16644874360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115557073053) (lf 68725718605853) (lf 3244369)) (node (lf 12282290311) (lf 14564270279) (lf 136905372803273) (lf 102264245534736))) (node (node (node (lf 9961593089371192508422) (lf 1876131) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 100617462112403) (lf 132506252353681) (lf 9298276040562678857908)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297241) (lf 66526426882121) (lf 3490079)) (node (lf 15100797085) (lf 175926222979120) (lf 139103322218709) (lf 3244381)) (node (lf 15637815465) (lf 120410416439435) (lf 68727060930605) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 13087506460) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 15906611405) (lf 132506789224625)) (node (node (lf 10403111059) (lf 15369420854) (lf 10403111059) (lf 10403111059)) (lf 12685058227) (lf 133605092909203) (lf 138554707230906)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 1414163272302936090) (lf 123709622395033) (lf 3506487)) (node (lf 1008911880251736208) (lf 1745091) (lf 123709823844560) (lf 3482023))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 13893189830) (lf 134706483716307)) (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 101717107957927) (lf 14295916693) (lf 3187075)) (node (node (lf 102814874558603) (lf 15033253984) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311925) (lf 14832853195) (lf 3195205)) (node (lf 1417385) (lf 14430036103) (lf 15571108038) (lf 3187075))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 123709085573321) (lf 139104933028083)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 118211661586583) (lf 3375385)) (node (node (lf 10478164998020038606860) (lf 16241279082) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905906333) (lf 53332555702301) (lf 3342675)) (node (lf 3288670247) (lf 15638143177) (lf 7315742795) (lf 119856431841296))) (node (node (node (lf 114910844559501) (lf 16107462768) (lf 114910844559501) (lf 114910844559501)) (lf 102816619585683) (lf 1728595) (lf 1693419988130267192)) (node (node (lf 7896026205551489900690) (lf 16643981379) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 106115288604825) (lf 66526963769417) (lf 3227941)) (node (lf 12953313425) (lf 12953559217) (lf 139103322218653) (lf 3440993)) (node (lf 58827831877675) (lf 1679437) (lf 132507057627309) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 5436465227) (lf 132506990543024)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 12416622741) (lf 8929206032956583854226) (lf 1711436585663037500)) (node (node (lf 50031738724379) (lf 133055269191766) (lf 50031738724379) (lf 50031738724379)) (lf 12550824107) (lf 8265118743802991411352) (lf 3440955)) (node (lf 352291) (lf 1745101) (lf 827491) (lf 3506547))) (node (node (node (lf 1006739467) (lf 117658348077086) (lf 1006739467) (lf 1006739467)) (lf 62126769446929) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135830) (lf 16443482325) (lf 3285391)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 95509714830349899516968988) (lf 1810525) (lf 3342661)) (node (lf 1876141) (lf 7047028807) (lf 15168225446) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 1597603) (lf 42333143965709) (lf 42333143965709)) (lf 32439284441139) (lf 123709085573265) (lf 139104933028053)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 66524279021593) (lf 118761685827734) (lf 3244315)) (node (node (lf 157232243359766) (lf 136355548954736) (lf 157232243359766) (lf 157232243359766)) (lf 9298023808194401632412) (lf 123709890977997) (lf 3490135)) (node (lf 3288670217) (lf 50033081294923) (lf 7181459499) (lf 133050571571216))) (node (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 8929043885775664726162) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 1253401) (lf 117661569302606) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 136903762043093) (lf 3162407)) (node (lf 12953297049) (lf 581699) (lf 9298167940976811344028) (lf 3162467)) (node (lf 11611234443) (lf 5167996941) (lf 925803) (lf 15369175064)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 5302214671) (lf 64329148424243)) (node (node (lf 10182981059645284720658) (lf 13087752250) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154581) (lf 6241820755) (lf 16980549853)) (node (node (lf 50029859659787) (lf 14630559834) (lf 50029859659787) (lf 50029859659787)) (lf 35738222026805) (lf 51133398212635) (lf 3350935)) (node (lf 1400995) (lf 1630279) (lf 1876195) (lf 3342709))) (node (node (node (lf 2885804043) (lf 15369224222) (lf 2885804043) (lf 2885804043)) (lf 16174686381) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 30238650327059) (lf 119859653066816) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558581) (lf 1761367) (lf 3449251)) (node (node (lf 120409073868947) (lf 16108003440) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 53332555816989) (lf 3162443)) (node (lf 1324080283297005574) (lf 5436416009) (lf 16175145161) (lf 83572547584016))) (node (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (lf 92484965266054652776169490) (lf 132505178579089) (lf 9298276040563618513108)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719529) (lf 48934106603545) (lf 3359007)) (node (node (lf 10671571094) (lf 138555109113976) (lf 10671571094) (lf 10671571094)) (lf 35738222010417) (lf 121510733455517) (lf 3359067)) (node (lf 11879653543) (lf 58829979607051) (lf 68727060930667) (lf 86871619387416))) (node (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 102158438020455122562727954) (lf 136905573990584)) (node (node (lf 10268893333) (lf 15369617486) (lf 10268893333) (lf 10268893333)) (lf 9150449853405433495704) (lf 123709622509721) (lf 3326251)) (node (lf 15101075613) (lf 1630403) (lf 53332555800657) (lf 3342691)) (node (lf 3288703019) (lf 7315628109) (lf 7584194641) (lf 136349643374616))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14832771277) (lf 132507057856721)) (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (lf 7852204085) (lf 120410819158163) (lf 1990875)) (node (node (lf 14564139161) (lf 138552290541646) (lf 14564139161) (lf 14564139161)) (lf 32439015923739) (lf 123709622493337) (lf 3359031)) (node (lf 864778000343957648) (lf 11953940565911115726914) (lf 15101305049) (lf 3309933))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 1441958) (lf 114363102478534) (lf 16443662563)) (node (node (lf 99516339658901) (lf 12483076154) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 14564368595) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 136354072559706) (lf 102815008792731) (lf 102815008792731)) (lf 33539064438813) (lf 1558295504352788506) (lf 3522881)) (node (lf 1384611) (lf 14430101703) (lf 15638225063) (lf 3449251))) (node (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (lf 16174817457) (lf 123709085573325) (lf 112434528969722038816768052)) (node (node (lf 47832446984199) (lf 131954281152576) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136297) (lf 1540278906820018198) (lf 3178773)) (node (node (lf 1286173) (lf 16912449637) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 68725987057749) (lf 3162451)) (node (lf 1499303) (lf 15638012103) (lf 136905372803241) (lf 105562780467216))) (node (node (node (lf 26939175854093) (lf 868387) (lf 26939175854093) (lf 26939175854093)) (lf 133602945179827) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (lf 106115288703129) (lf 48934106505241) (lf 3522847)) (node (lf 10671562897) (lf 1441187618913452080) (lf 123709890928797) (lf 3318163)) (node (lf 15637881001) (lf 981897982156300482) (lf 110016382146554406048989228) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 14832738445) (lf 132506990739664)) (node (node (lf 12013723795) (lf 12214681654) (lf 12013723795) (lf 12013723795)) (lf 12148170901) (lf 8929206034056162730178) (lf 2072701)) (node (node (lf 17044376608779) (lf 15369683030) (lf 17044376608779) (lf 17044376608779)) (lf 1414162721943142426) (lf 136904298930329) (lf 3522871)) (node (lf 1008911880251703440) (lf 1679561) (lf 1859683) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 1712209) (lf 16309313747)) (node (node (lf 954848893111279762) (lf 133053390143546) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107859607) (lf 14832836821) (lf 3195139)) (node (node (lf 120407060603019) (lf 131956428636256) (lf 120407060603019) (lf 120407060603019)) (lf 35738221912093) (lf 14698569931) (lf 3227973)) (node (lf 1482921) (lf 7896134315035445444742) (lf 15571108006) (lf 3219847))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 132504104607913) (lf 132505178595529) (lf 136905641320661)) (node (node (lf 87421443301511) (lf 13825065027) (lf 87421443301511) (lf 87421443301511)) (lf 35737953443865) (lf 118761685926086) (lf 3424537)) (node (node (lf 12684861589) (lf 16643981418) (lf 12684861589) (lf 12684861589)) (lf 7084401006900703232156) (lf 68725987057693) (lf 3359063)) (node (lf 3825541159) (lf 15638012041) (lf 7315742763) (lf 123154966773776))) (node (node (node (lf 14026940553) (lf 16241279011) (lf 14026940553) (lf 14026940553)) (lf 133602945163411) (lf 50033618231379) (lf 1693419988130136120)) (node (node (lf 7896026202252887867526) (lf 16644595832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136902151184553) (lf 66526963769369) (lf 3260709)) (node (lf 15100797073) (lf 12953526449) (lf 139103053717661) (lf 3490145)) (node (lf 58827831861259) (lf 5436448843) (lf 1135039063399366828) (lf 119856968712216)))) (node (node (node (node (lf 873787397950750854) (lf 10469810204) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686285) (lf 5436465223) (lf 132506722107568)) (node (node (lf 14161436819) (lf 138550679928886) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 8929206034056095482002) (lf 1711436585662906428)) (node (node (lf 32437673615379) (lf 136353804124246) (lf 32437673615379) (lf 32437673615379)) (lf 12550758555) (lf 9150562459341049888920) (lf 3506491)) (node (lf 417827) (lf 1876173) (lf 860261) (lf 3539315))) (node (node (node (lf 2885787659) (lf 119857371365406) (lf 2885787659) (lf 2885787659)) (lf 11216124826914660876304) (lf 53331750412305) (lf 2007157)) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 14832803989) (lf 3293443)) (node (node (lf 102815008776331) (lf 868453) (lf 102815008776331) (lf 102815008776331)) (lf 106115557187765) (lf 53332555817045) (lf 3162439)) (node (lf 1876149) (lf 4899528713) (lf 1908841) (lf 3441021))) (node (node (node (lf 112709673787531) (lf 13825064995) (lf 112709673787531) (lf 112709673787531)) (lf 32439284424723) (lf 132505178595473) (lf 139104933028021)) (node (node (lf 118207768879239) (lf 14630469699) (lf 118207768879239) (lf 118207768879239)) (lf 106115288719541) (lf 118211594469526) (lf 3391773)) (node (node (lf 157232243359758) (lf 138554572243056) (lf 157232243359758) (lf 157232243359758)) (lf 9298010295745849426076) (lf 139103322218715) (lf 3539287)) (node (lf 7046832169) (lf 58829979623499) (lf 7181262891) (lf 136349106503696))) (node (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 8929061900174174208146) (lf 63227757748243) (lf 136904835801273)) (node (node (lf 48932092846101) (lf 119860592590926) (lf 48932092846101) (lf 48932092846101)) (lf 9150449853405433594024) (lf 119311441764505) (lf 3309863)) (node (lf 15100780697) (lf 614467) (lf 9298167940976811278492) (lf 3228003)) (node (lf 12550758539) (lf 6241787981) (lf 925775) (lf 10201415704)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 11879669927) (lf 5302181903) (lf 1666395641519816786)) (node (node (lf 10182981059645553156114) (lf 113262180548666) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 7852433491) (lf 16980549821)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026797) (lf 1558296054712647754) (lf 3375425)) (node (lf 1466531) (lf 12027628456416746422278) (lf 1908965) (lf 3252619))) (node (node (node (lf 5033287691) (lf 10604068894) (lf 5033287691) (lf 5033287691)) (lf 12953460905) (lf 53331750363153) (lf 68727329415253)) (node (node (lf 47830836371475) (lf 123158187999296) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 1540279456911474758) (lf 3514795)) (node (node (lf 120409073868939) (lf 16241279077) (lf 120409073868939) (lf 120409073868939)) (lf 103916399599773) (lf 68725718605909) (lf 3342667)) (node (lf 12282306727) (lf 7047159881) (lf 16175145129) (lf 85771570872336))) (node (node (node (lf 17043571204103) (lf 14630469667) (lf 17043571204103) (lf 17043571204103)) (lf 92487031301390908245950482) (lf 132506252353737) (lf 9298276040563618513076)) (node (node (lf 118209782145171) (lf 1876163) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 53332287348809) (lf 3408159)) (node (lf 10671595673) (lf 1441187618913452080) (lf 139103053766861) (lf 3391835)) (node (lf 12416524455) (lf 99740291179273090748661770) (lf 68726792478797) (lf 10939990040))) (node (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 120410953392339) (lf 136904768684216)) (node (node (lf 10268893321) (lf 13825294414) (lf 10268893321) (lf 10268893321)) (lf 9150449853405299277976) (lf 136903762043081) (lf 3211569)) (node (lf 12953264273) (lf 1663171) (lf 1585320401323098192) (lf 3211625)) (node (lf 4094009387) (lf 14027432139) (lf 7584194609) (lf 138548666662936))))) (node (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 15906513101) (lf 132507057856689)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 4094074901) (lf 133605361377491) (lf 1990843)) (node (node (lf 7969822186296669536392) (lf 119861129461846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272303001642) (lf 136903762026649) (lf 3408183)) (node (lf 1008893188419813520) (lf 1646787) (lf 15101305041) (lf 3342701))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 1392806) (lf 13960339658) (lf 16443662547)) (node (node (lf 117108525703317) (lf 15369453626) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 14832804051) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860077) (lf 121510733439179) (lf 3547567)) (node (lf 1417379) (lf 118211393151111) (lf 15637995687) (lf 3506553))) (node (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (lf 16174686353) (lf 132505178595533) (lf 112434676543674628493180980)) (node (node (lf 87421443301523) (lf 133053792796736) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 119311441748119) (lf 3277077)) (node (node (lf 51129237069845) (lf 16913309820) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472861) (lf 53332555767837) (lf 3277139)) (node (lf 1368199) (lf 14564335817) (lf 9150666052578913616040) (lf 113259361976336))) (node (node (node (lf 44533509398541) (lf 1335402) (lf 44533509398541) (lf 44533509398541)) (lf 102816485367955) (lf 8855378520966094717072) (lf 66528305946681)) (node (node (lf 6715326495144419672198) (lf 16241279043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184565) (lf 66526426882073) (lf 3178789)) (node (lf 12953313433) (lf 106115557171377) (lf 139103322218701) (lf 3375457)) (node (lf 15637749897) (lf 927853687049044106) (lf 139104396091597) (lf 13087473688)))) (node (node (node (node (lf 1597579) (lf 117658213859356) (lf 1597579) (lf 1597579)) (lf 11611234445) (lf 15906480269) (lf 132506990739632)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 16443154611) (lf 8043744303020015894674) (lf 68727329235005)) (node (node (lf 32437673631771) (lf 14362165334) (lf 32437673631771) (lf 32437673631771)) (lf 12685107379) (lf 136903761928345) (lf 3359035)) (node (lf 1008911880117485712) (lf 1745097) (lf 13060772240729089523746) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 13087522846) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416572945) (lf 53331750412365) (lf 16309313715)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617327796375) (lf 16443449557) (lf 3227907)) (node (node (lf 120409073885339) (lf 133055940280416) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311917) (lf 14698504347) (lf 3260741)) (node (lf 1876137) (lf 1646665) (lf 127558517047462) (lf 3375485))) (node (node (node (lf 909820593553113227) (lf 12885426211) (lf 909820593553113227) (lf 909820593553113227)) (lf 8855301943827363070096) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 100615985504407) (lf 13826023502) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 972895731106496662) (lf 3490073)) (node (node (lf 8117414155484147122316) (lf 16912449642) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697964) (lf 105181121531399715324264476) (lf 3408215)) (node (lf 7046766631) (lf 8560262142083443769480) (lf 59930564976683) (lf 9664544784))) (node (node (node (lf 14027202705) (lf 16241680498) (lf 14027202705) (lf 14027202705)) (lf 6863008549520194945170) (lf 63227757764691) (lf 1693419987324829752)) (node (node (lf 7896026205551489900678) (lf 16912449603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184537) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 15101075615) (lf 106115490054320) (lf 139103053652125) (lf 3514795)) (node (lf 10994736873683535806474) (lf 6241755211) (lf 1080994217999302828) (lf 123155503644696)))) (node (node (node (node (lf 1006706695) (lf 15369207836) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 5436465167) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058197) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 50029859659795) (lf 138552827412566) (lf 50029859659795) (lf 50029859659795)) (lf 846779546229620890) (lf 1794139) (lf 3522875)) (node (lf 811043) (lf 1876181) (lf 893029) (lf 3178869))) (node (node (node (lf 5033271307) (lf 123155906297886) (lf 5033271307) (lf 5033271307)) (lf 12953460909) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 47830836387863) (lf 113262583201856) (lf 47830836387863) (lf 47830836387863)) (lf 100617260679318) (lf 16443416725) (lf 3326211)) (node (node (lf 120407194820747) (lf 1876074) (lf 120407194820747) (lf 120407194820747)) (lf 106115557187757) (lf 53332555817037) (lf 3211591)) (node (lf 1026919682631073954) (lf 5973352521) (lf 13282160193960214593576) (lf 3539325))) (node (node (node (lf 918828891648401546) (lf 13825761358) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 132506252353741) (lf 136905641074869)) (node (node (lf 118209782161559) (lf 14631329882) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 1777753) (lf 3490077)) (node (node (lf 157232243326990) (lf 136355683172466) (lf 157232243326990) (lf 157232243326990)) (lf 9298023808193998979228) (lf 123709890977949) (lf 3211609)) (node (lf 7046897705) (lf 58829979639883) (lf 13355929156955920744490) (lf 138548129792016))) (node (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 8929061901273685835922) (lf 102157552558725185994768402) (lf 136905574121688)) (node (node (lf 10330573028832560988180) (lf 123159127523406) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 9150449853405433594008) (lf 123709622509769) (lf 3244331)) (node (lf 12953297041) (lf 680003) (lf 9298154428528259072156) (lf 3260771)) (node (lf 837764100167843978) (lf 7315529805) (lf 876623) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 11812552870) (lf 12322785372643846045710) (lf 1666395641519816754)) (node (node (lf 86321931657363) (lf 117660227125306) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 5973385237) (lf 16980484317)) (node (node (lf 85232590957988797898440714) (lf 14630600794) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35738222026781) (lf 12765561280206010400794) (lf 3408193)) (node (lf 1859747) (lf 118211393167559) (lf 1941733) (lf 3375481))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 11879653521) (lf 62128917192721) (lf 68727329415221)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558569) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 8043618172539944263826) (lf 16242221170) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 106115557138589) (lf 68725718605901) (lf 3457359)) (node (lf 1384615) (lf 7047028745) (lf 16712016073) (lf 86871082516496))) (node (node (node (lf 43432789811215) (lf 14631067738) (lf 43432789811215) (lf 43432789811215)) (lf 92487031319405306755432466) (lf 123709085524113) (lf 9150688575524852891828)) (node (node (lf 100615985488007) (lf 868419) (lf 100615985488007) (lf 100615985488007)) (lf 101717107875993) (lf 66526963769431) (lf 3440927)) (node (lf 10671595665) (lf 175926223011896) (lf 121510733389981) (lf 3490139)) (node (lf 15637749927) (lf 120410416455883) (lf 68726792478765) (lf 100065759117336))) (node (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 133605092925651) (lf 2072819)) (node (node (lf 12416393367) (lf 131955220676686) (lf 12416393367) (lf 12416393367)) (lf 1531963) (lf 119311441666201) (lf 3162419)) (node (lf 15100747921) (lf 1728707) (lf 193520556802136) (lf 3309929)) (node (lf 3020251149) (lf 14832738507) (lf 7584161873) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a4aec3c70731 0x1b6a4afc42b0782 0x258638e86db8f72 0x1ee438e496382a6) (w 0x24b427687f692cb 0x4740a9496792a6 0x25ae224842692d3 0x1e8a392c6bf0e49)) (q (w 0x25be390896d8f4a 0x228a4b8c3630cd6 0x13fc1cc4973823a 0x25d63d2876a89ff) (w 0x19b42c189778f46 0x25ee36d876692f3 0x1d9a4bec7b90f3d 0x25ec2c1497f8f72))) (q (q (w 0x1c3e3dc870e9303 0x1d9437749838ece 0xe144c2c1a30e62 0x26264c08152930f) (w 0xaca4bec97d0e09 0x77c2e3498b8572 0x263e1fe895c931b 0x113c1cc49918852)) (q (w 0xf841cc444f8892 0x265635e87a69327 0x206a372c6bf0dc9 0x10aa4cbc9210a76) (w 0x30c4b449998736 0x267618f881a9337 0x20424cfc39b0851 0xaca4d0c35f063e)))) (q (q (q (w 0x10fc2c149a38162 0x269e08e8154934b 0x10a24c8c9910855 0x1eac37f49a988a6) (w 0x68c12e86e70dff 0x26b6071815a9357 0xd724d7c2c30545 0xa5433149b18642)) (q (w 0x190c19186929367 0x1854203860e936b 0x26e605a8156936f 0xc1c4ddc70f0e39) (w 0x55a4dec32106be 0x155446549bf8dbe 0x183a4e0c8bb117a 0x5ec3ec49c38b72))) (q (q (w 0x1d8c3ce872c938b 0x7142d64763870a 0x231443d85b9138f 0x140433e49c99192) (w 0xd844b081569397 0x1b1c3c4872e939b 0x1ec43d98768939f 0x524e9c58113a3)) (q (w 0x1eba4eac8d310b6 0x1dbc3b646c18d82 0x16044ecc72313af 0x1cfe3c5873e93b7) (w 0x16023c5c6bb0e11 0x1ecc38f49dd92f6 0x27861b089df8f62 0x278e094812d0029))))) (q (q (q (q (w 0x1d9c4f2c7b90eb5 0x27a635e871493cf 0x1b74388c7b30e21 0x27a64f4875e93d7) (w 0x226c42689e31141 0x235c42f801493c7 0x4bc093812b10bf 0x27943d7412f93c6)) (q (w 0x27b64ed836093c7 0x23c643b88f10029 0x214645a88510029 0x218643088db0029) (w 0x213644d884d0029 0x68c36387890dd9 0x273c04d49ef8136 0x112c1cc49cf870a))) (q (q (w 0x108a4f8c5670ac6 0x158c1cc49f3874a 0x13d427f49f58ace 0x27de0e2822089ff) (w 0x2c09f49f9848a 0xa9c43d413f8282 0x27ee22283988283 0x218e1cc88630029)) (q (w 0xa9a4fec7b90e09 0x265433649ff92fa 0x28064b7866c932b 0xa9c501c9fd0e39) (w 0x281e35e870a940b 0x1d42504c6e3054e 0x283636f8a0b8f4a 0x1ee43a64a0f8986)))) (q (q (q (w 0x1b7a509c79f1423 0x281c1544a158f16 0x212400a4a178dc6 0x26543a9484990fe) (w 0x28660f98222932b 0x22e444182c31229 0x28760e282b69437 0x224a2aec55d0731)) (q (w 0x287e443888309be 0x130c510ca110ecd 0x1ec2512c5811447 0x1af43714a278f66) (w 0x28a6280867a8dc7 0x1d32515c1df036d 0x24c23a6c36112ca 0x28b644388bd0586))) (q (q (w 0x1af635e876d0b01 0x1bb412f86b30e01 0x243442d81b68d67 0x216e39483848edb) (w 0x21de4a38877036d 0x1ae60d186b90de1 0x1bc61c282831309 0x28aa4c2c64b0cf5)) (q (w 0x19ec33e85a10c9e 0x27641b04a2b8332 0x6640ce82b6945f 0x28ce09a815a9463) (w 0x28d61bd837f09a9 0x1c1a51bc24506dd 0xaa41848a398e22 0x28f63d9875c9477)))))) (q (q (q (q (q (w 0x29062908a3f8e9e 0x2442521c64b0ced 0x179c3094a458b72 0x1c243d289be948f) (w 0x26fe50781568e13 0xffc2a9813f009d 0x20fc2f9883c9493 0x29360e285b09497)) (q (w 0x134527c1c5044d 0x20f2529c42714a3 0x208252ac8310bee 0x22b252bc321063e) (w 0x231a52cc81d063e 0x1a2434388bb08e6 0x2064198894e94b7 0xdec1c085b294bb))) (q (q (w 0x28d4518801494bf 0x233c42b80149463 0x204c088891890af 0x298e0fa822294c3) (w 0x120627a848109a1 0x29962ce85a10cf1 0x299e1e383cb0c29 0x10ac1e383fd08d1)) (q (w 0x150c48c4a698852 0xf3a535c8131266 0x11a21e7c44d0b76 0x1e02536c38f0726) (w 0xea421447818f72 0xbec0d682f694df 0x6ac0d882f885ef 0x1e463d2879085f7)))) (q (q (q (w 0x17c23dcc7b90f19 0x79430a860f080e 0xdfc2674a71835e 0x277c1af44cf86f6) (w 0x277c34a4a738d2a 0x29de3d9870694eb 0x1b043c64a798f1e 0x1a5435d87b48d83)) (q (w 0x10b421446bb8f46 0x1e8e2cf85f08f1b 0x1a4453dca270f41 0xf444cc4a7d8cd6) (w 0x29fe4dd83089333 0x1eac3544a8186be 0x68c00086e71507 0x18e631c866c950b))) (q (q (w 0x210a543c4ed0cd9 0x1ecc3c74a898c6e 0x2a2e3dc879e8f1f 0x28b40b382c70fdd) (w 0x1faa546c29f1262 0xb0c4614a8f82ce 0x2a244224a91929a 0x1aac35480009513)) (q (w 0x1aae01484288d53 0xaa2549c6370c41 0x19ba54ac3071472 0x2a661538a9792fa) (w 0x1fea54dc20b03ed 0xd7a54ec2c10586 0x26ec1854a9f9376 0x2a8e16088789543))))) (q (q (q (q (w 0x1c5a552c44d0731 0xca440846bf8d7e 0x2a1e1638a868e2f 0x1eba553c0b102b5) (w 0xd8c45e4aa98e1e 0x2ab616183629557 0x89a557c9770cdd 0x2ace0dc8ab183d2)) (q (w 0x20aa55aca390545 0xb0c4764ab78586 0x15642ae4ab9916a 0x1576257865e8ab3) (w 0x2aee1af8a030549 0x2af610682130445 0xc2255fc1db0445 0xb1c5474ac184ae))) (q (q (w 0x1242547c29f1436 0x18242f74ac38952 0x2b1e2dd860c958b 0x1852564c1b90b5d) (w 0x1eac3a24acb8452 0x1cea566c7290e8b 0x6043ed473b8f56 0x2b4631b8904959f)) (q (w 0x19ba569c4510b15 0x16d42d74ad58b6a 0x2b660dc82a695af 0x232256dc5db0d2d) (w 0x9c0ad4add858e 0x2b861d2842a95bf 0x201a571c5530731 0x27fc3354ae58652)))) (q (q (q (w 0x2b9e256839893ff 0xe62574c1b1049d 0xd32575c4f109ee 0xe9c26a4aed8426) (w 0x2bc6228861295df 0x1d72284c5090731 0x6ac17e4a7794ee 0x19f414a866095e7)) (q (w 0x15445714af58cee 0x2bde273866c95c7 0x78c33e4af98c6e 0x89c0f9824f03c2) (w 0x112c4fd4afb844a 0x2bf6228842293f7 0x1f763f387dd0029 0xe140008a830e51))) (q (q (w 0x94c12a8a848e53 0x1a9414c86629507 0x6960d280148d4b 0xe6257fcaa9060d) (w 0x168457a445d88ba 0x44c4074b018cee 0xf0c1d64b03920e 0x28be517857e960b)) (q (w 0x15ce2b983930ae9 0x19ea243c48709a1 0xd8a2bac67703ca 0x1acc0d14b079406) (w 0x2c264bd857e8d67 0x2dc0a94b0b82a6 0x2c3e13182b2961b 0x3e2588c7b30db9))))))) (q (q (q (q (q (q (w 0xa92016c02d05a6 0x11cc12b852114ee 0xf4c1ec872894ef 0xf241e085b087a7) (w 0x2c4e4f5830a87b3 0x134258ac10f161a 0x1c241524b1789f2 0x2c66198835e8e13)) (q (w 0x17c2500ca0106bd 0x16e430a45f18816 0x2c7651085829637 0x2c443ae4b1f8986) (w 0x47429189690ebb 0x142c28283989623 0x142e2da86148a0b 0x2c8e3378b218452))) (q (q (w 0x1422592c2d106c6 0x115c22e45098a06 0xf5c088852288bb 0x183410b85f0964f) (w 0x7cc0db4b298c2a 0x2cae0e381bf002a 0x299c30785eb0731 0x2cb64c081548bd7)) (q (w 0x54a597c05f086a 0x13845074b31821e 0x1352599cb0d016e 0x14e42914b35874a) (w 0x2afe55f8226966f 0x15fa59cc04b084d 0x2cf62908b3b93ce 0x1d7c30e876f0f25)))) (q (q (q (w 0x1adc38d873c967f 0x1d4a5a0c00107ba 0x2d0e1528a07940e 0x54c5a2ca150549) (w 0x1d444ba857e968f 0x130450681568ea3 0x283e507815292eb 0x16f42d64b498186)) (q (w 0x10c42c14b4b8382 0x1ecc3b4857e8863 0x1ccc1c247b18f62 0x1c164bf87048e67) (w 0xd7c4bfc9df0d2d 0x2d3e05c8b1e969b 0x3b23a9c76f0ea5 0x1c9458c4b5182d2))) (q (q (w 0x1c9c3864b538ee2 0x133401484d08e1b 0x2d5e194830896ab 0x2d662c0897b02a9) (w 0x1a5a5adc9e70b01 0x30c0a949d393a6 0x102c203858a96bb 0x1cc43b2879896bf)) (q (w 0x13025b0c3850c8e 0x77433e4b639416 0x16b25b2c5c10b5a 0x2da62e08b678382) (w 0x1472396c72d0709 0xac1d64b3b9676 0x16ca5b5c5ab0b5a 0x26342d94b6d8752))))) (q (q (q (q (w 0x16e433b498d8b56 0x2dc608e852296df 0x19a2398c7310709 0x2b341c24b7392ee) (w 0x2dd6283867a959b 0x1d6a3afc76f0ebd 0x30c152475b92ca 0x2dde05384b892cb)) (q (w 0xd7a5a9cb530afd 0xc641b74b7992de 0x2df6216858296f7 0x18325bfc3a50999) (w 0xb445004b818b72 0x2e1602f81549707 0x9d25c3c2dd0cf5 0x168432d4275833a))) (q (q (w 0x123e1bf848e8cb7 0x198232fc5a10cbd 0x67c2c846618b42 0xeb61bd83ac8b23) (w 0x124a139c19d04e5 0x66c0fb449386fe 0x12361bf848c83ef 0x1252248c37f0921)) (q (w 0x67413b449586fe 0x19762d0865c84ef 0x9ba138c19d04e1 0x16844d9426f833a) (w 0x198e2d086629367 0x17ba1f4c37d07d1 0xdf41f345ef8b3e 0xf961be83e487cf)))) (q (q (q (w 0x171a4c7c37d131d 0x167c2f645c78b3a 0x2b0e1bf8ac28bdb 0x2a6a2aec5a10ab9) (w 0xdec5824a9b8336 0x1a9625986a4960b 0x16da0f7c19303dd 0x166432345b78b2a)) (q (w 0xf761ba83dc8c8f 0x1912324c5990c91 0x65412f46458b32 0x9760ca825c84bf) (w 0x179212dc19504b5 0xddc23d45e58b2e 0x11de1bb847688f7 0x6ea23cc37708f1))) (q (q (w 0xdcc1ce41bb8322 0x163e0cb858e873b 0xf3a240c0cb0901 0x167c56243cf8742) (w 0x2a3e5478914958b 0x2caa4d5c1951355 0xdd45a04b2b8336 0x29262b48a489683)) (q (w 0x2d3a1e9c37507a5 0x1ad40004b4f89c2 0x1ade35b80008d6b 0x2356c6ad0001) (w 0x1ac400046af8d5e 0x1ac637381a28003 0x68a373c6e90345 0x1bb40d146e98dd6)))))) (q (q (q (q (q (w 0x68e37781a28dd7 0xe12376c72b0709 0x1ecc36a43858e5e 0x1b363d286cc8dab) (w 0x1b5a367c76f0d9d 0x1c9c36846d78ede 0x1b6639386d88da3 0x1cd2377c7ab0ee5)) (q (w 0x1eac37947278f56 0x1ab63d686ac8de7 0x1bb2373c7ad0dcd 0x1e743ba46ed8f5a) (w 0x1abe3ce86ae8e57 0x1cb2374c79d0dd1 0x1e243bb472d8f3a 0x63c480008e5f))) (q (q (w 0xe12375c7890dd5 0x1d9436443858f12 0x1cd63b287488d93 0x1ad23a4c7650eb1) (w 0x1d9439846b58eca 0x1bee38d86fa8e63 0x5235bc71b0d6d 0x6a400a41998332)) (q (w 0x67e0cf80148353 0x520cdc19b0029 0x69c00a419d833a 0x1c6e4128014834f) (w 0x523acc86f0029 0x21cc00a476590d6 0x5643380148edf 0x6da003c007036d)))) (q (q (q (w 0x440db400d801a 0x6de42981b68023 0x163e2c983790b1d 0x1a922c8c59b0b21) (w 0xe040cf46a58b42 0x6de46e81b6833f 0x1c6a3b9c4071589 0x23a43ac471b905e)) (q (w 0x1d9647287648eb3 0x523b7c8ed0edd 0x1034524401591c2 0x1dde38883088eeb) (w 0x6723c4c11316ad 0xd7a3cec00d000e 0x102c30947a5863e 0x1eb639283608f57))) (q (q (w 0x5523d9c4c70565 0x1ad438148258eba 0x19b450984c08e07 0x219e1ef842690a7) (w 0x2d723bbc7770db9 0x85c3d1486b8222 0x1ae2437c60d0c2a 0x278c2914873865e)) (q (w 0xca42a181130d2e 0x29263268b6e91bb 0xd82562c47f16fd 0x23c2474b5792fe) (w 0x2e2e11483609713 0x2e361b1896f0cdd 0x184c30682290b6a 0x16d40dc85b0971f))))) (q (q (q (q (w 0x2aa41854b918736 0x2e4e2e585d50d2e 0x184c3b082290f59 0x2ca23d6c5230bb2) (w 0x9444c54b958b72 0x17641148b569317 0x2d5e2dc860d0c2a 0x2d8e36f84e716c5)) (q (w 0x29225bdc2b916f5 0x278c2904b978a06 0x214e05c88529733 0x184a5cdc75d0a41) (w 0x2e7611486970bb2 0xca40898b990d29 0x1edc39283649733 0x2e8612b8b46973f))) (q (q (w 0x150c19889e10d29 0x2dc5b149e18c6e 0x2e8e05c84c096c7 0x214a4d1c2511345) (w 0x1aec3364853858e 0x179439887848d77 0x16da103c207174b 0x2e9e373877d8efa)) (q (w 0x29d658c854314e9 0x1b6c4b6871d1649 0x150c5cc4ba98dbe 0x178c2f089869733) (w 0x178e51386928bc3 0x19f25d5c11d1709 0x150c2904bad85ba 0x2cfc28e4baf8222)))) (q (q (q (w 0x16d40dc85ac967f 0x75e0eb85b69763 0xe625d9c0d109a1 0x1a422b6c56d0ade) (w 0x23c249456f944e 0x17925dac4d3099a 0x16ec2d54bb78f06 0x16aa5ddc3a31773)) (q (w 0xf043064bbd8746 0xf243074bbf878a 0xa143234bc18c26 0x21ba323c6690cde) (w 0xf9a5e1c38d0b76 0x75c33643e78802 0x20c23b41d78cd2 0x1a525e2c61f0c3a))) (q (q (w 0x27642bf47b18f62 0x2b345e24bc786be 0x2f1637a81ba959b 0x2f262d983c50b59) (w 0x198a5e5c31f145d 0x15342bf4bcd8532 0x2f46216860c979f 0x54a5e9c3ab09a5)) (q (w 0x8c41ae49dd93ba 0x190c32085e1059e 0x2ed22f0c6970d2a 0x2ed25eac38f0782) (w 0x2eba5ebc38f0746 0xe625ecc6dd147a 0x19e22afc55f0ab6 0xd7c34a82b90c6a)))))))) (q (q (q (q (q (q (q (w 0x1dc43b48725144e 0x2d5e5ab842d0b02 0x1bde37486f703dd 0x2d5a5edc0e117a5) (w 0x274434b4b578b72 0x153419489d293a3 0xad4144827497bb 0x2f860e48bdf856e)) (q (w 0x12944c74be381be 0x13f42798398931f 0x2f9e2df85aa97cb 0x2daa5dec5bf1779) (w 0xe625f4c5ab0786 0x2bd25f5c50f0a0e 0x2fb62dc8b6f0966 0x2576256840512b9))) (q (q (w 0x2bd61c785c315e9 0xd7a5f7c2ef0cf9 0xc841b04bf18642 0x195416c867897e7) (w 0x2fde05b8b1e97eb 0x19f25fcc26b056d 0xc845174bfb85c2 0x2ffe1908b5697fb)) (q (w 0x54a600c3c71785 0xb8c33d4c03816a 0x301e195835e980b 0x16aa604c33706dd) (w 0xe0c1ce4c0b874a 0x1ec35b8b410e72 0x147429080230082 0x261a03dc4c1097a)))) (q (q (q (w 0x195c33d43838396 0x8d437386fc930f 0x1b9e2548398846b 0x2e8a37ec6530731) (w 0x8c1ce4ba389c2 0x1ea011c4c1097a 0xe7c5da407b88e6 0x18041b14c0d871e)) (q (w 0x37459a46018cde 0x304631b8694981f 0x1ae24bbc9770afd 0xa92116c22d0462) (w 0x30c0ab4c138c36 0x9ee13d89aa982b 0x191260bc3d1084d 0x2b9a322c7310f32))) (q (q (w 0x3742684c1987fe 0x10043064c1b8916 0x111c2dc89f3183b 0x2a962238aa4983f) (w 0xe6422685c310dd 0x308e24584d09843 0x10a2612c1e10c29 0xe4c2884c27874a)) (q (w 0x26d412e4c29871a 0x17542e58701061a 0x30402d85230002 0xc1a12ec9a7023a) (w 0x26d619086970b9a 0x9ba615c22917e5 0x3074437426f8516 0x30b61e8842a983b))))) (q (q (q (q (w 0xe3421483c510dd 0x279403d4c2f889a 0x1ee2bf87671422 0x188a618c70104b5) (w 0x1cc43cc4c3384a2 0x30de26f8582986b 0x1e3261cc5b91815 0xea4215478d8736)) (q (w 0xc8412b8aba9877 0x30fe0e48b6c987b 0x124a620c3a90b61 0x23c5bf4c43894a) (w 0x2cd2622c3a509a6 0xfa2623c0930116 0xf2c4c64c4987fa 0x2dcc2c14c4b8b56))) (q (q (w 0x31363a9879296e7 0x313e2e082f10cf9 0xe625f3c3a117cd 0x11cc2604c51880e) (w 0x315623984bc98a7 0x25d262bc6371401 0x10a262cc0b708e6 0x28fc2624c5b8786)) (q (w 0x27a41854c5d8a3a 0x318634f860c98bf 0x2c42631c6550cf5 0x44c53b4c65816a) (w 0x2d43844a778172 0x31a638682a698cf 0x31ae1cc840b0c19 0x16aa51dc2571475)))) (q (q (q (w 0x15545694c6d8b72 0x31c6257866098df 0x1ec2639c2990cf1 0x44c2904c758a9a) (w 0x31e618782b098ef 0x31ee013808f0331 0x220263ec3a709a5 0x32064468c7f8bee)) (q (w 0x14e45fe4c8387c6 0xa0c03c89ee97fb 0x74410180f5093e 0xd840a581490a42) (w 0x1c9436c89e506be 0x3d618f87710ece 0x80c1fc849f0de1 0x127e0a5814903a2))) (q (q (w 0x2d4a378c1211091 0x1d1c23d49ef8a9a 0xcc42a68a2e96a7 0xcc40b18802990b) (w 0x32261688892990f 0x2fca645c31f06c1 0x2252646c53913b6 0x11241f44c8f8662)) (q (w 0xca434b44498856 0x324e0f482229923 0x2fca378c1230de1 0xb441b24c9592fe) (w 0x13b41688bc686cb 0x45408c86b6978f 0x301e1658c06992f 0xcac1af82850d29)))))) (q (q (q (q (q (w 0xc845508bf2850b 0x45c08d86b49933 0x16044f3851e9937 0x15a42b283988a3f) (w 0x2f2a64ec58b13cf 0xb241af4c9f8a76 0x344244ca18636 0x200a651c88b0022)) (q (w 0x18dc30e4c8f991e 0x329e2fb888c994b 0x329c44083c718b5 0x17dc214888098b7) (w 0x14ec59e4ca7911a 0x32ae0038ca29953 0x88a597c11d165d 0x1341f44cad848e))) (q (q (w 0x16ac305842b0446 0x111c43f867f0b22 0x22042f9888f0a2e 0x32be653888d0bee) (w 0x224c658c6370cd1 0x16442d585b50b72 0x17cc447887f1122 0x30b45b84cb3911a)) (q (w 0x2204659868710f2 0xc32616c88d0bee 0x182c1124cb58baa 0x8ec1114cb78b4a) (w 0x225429c8c2c9973 0x27943b5896d195e 0x221c21685830ece 0x329c2f9888f08a2)))) (q (q (q (w 0x135c44685f71102 0x1c9418c8364985b 0x21ec3b8814f1126 0x160c3ef818f17ca) (w 0x4040768229048a 0x134023815b0446 0xfa4001800b0096 0x145c61688270856)) (q (w 0x11544ae842d09ae 0xe642588451110e 0x22042f9888f088e 0x316c653888d0bee) (w 0x56a1b2c87f1116 0x32be0998c2d818e 0x16e42d586850b21 0x32cc34088949977))) (q (q (w 0x160c3b5896d0d0a 0x10b4228888709ae 0x17dc4408365110a 0x329c44685f3111e) (w 0x15345e5887a86cb 0x21e444a8229048a 0x4f434082231006 0x12942988049025a)) (q (w 0x114422388870732 0x109c4ae8c5b09ae 0x22325e5c87f1116 0x2f2c653c88f0be6) (w 0x32ce252848e9797 0x1a1c44a8c8d10f1 0x315418c88910d4e 0x1d9c3928a1106c2))))) (q (q (q (q (w 0x182443d85830ee2 0xe6c1118229048a 0x141c4494c8d885a 0x1f45fb825d0fbe) (w 0x289c0ad84bd104e 0x1b9435f8a1113ca 0x1dc43b387690162 0x14e430c857d144a)) (q (w 0x211c43e88950d16 0x22141b2839b09ae 0x315212ec879111a 0x289633f8891163a) (w 0x32340fa804904ba 0xe6c26b83a51106 0x2574216888506ca 0x11543e08451110e))) (q (q (w 0x316c2238399095e 0x109c653887f1116 0x16342eb4bcb9796 0x315418f874c8baf) (w 0x53c43c88911006 0x21bc35086830cfe 0x9142d3887b0c1a 0x220c11182270452)) (q (w 0x12c42f9888f074a 0x22141cc888d095a 0xf84025804d008e 0x21fc5e5842107c6) (w 0xe6c62d84d71116 0x14e42be474d86ca 0x31542398a408afb 0x2f2e2e686929483)))) (q (q (q (w 0x223c65ec451084d 0x89a65fc88d0be6 0x169c660c2251536 0x32fc1ef8cc390de) (w 0xd9422886810d12 0x22342f9888f0e9a 0x223c3408cc2997f 0x10843a6888d0be6)) (q (w 0x330e34483df06ca 0x222c1cc8447084d 0x330c2f9888f18b6 0x3042662c87f111a) (w 0x2fac3b48893144e 0x153419487df0afe 0x4a441388031666 0x129429881090266))) (q (q (w 0x225443c8cc50726 0x1a1434086891122 0x135c445887f1986 0x21241d288830736) (w 0x221c3a683650752 0x2e542884cc3997e 0x330c256895d0ab2 0x316c445887f197e)) (q (w 0x22341d285f3111e 0xffc2134cbf86ca 0x12b44ae83991987 0x316c445887f198b) (w 0x18d41348632998f 0x12f4334889108d6 0x1c84508896d18aa 0x1a0c43c42698e3a))))))) (q (q (q (q (q (q (w 0xd84198831f112a 0x8a411d8ca304d2 0x184c2da85bd0b46 0x109a134c39b0c1a) (w 0x200c1348ca38802 0x14540c0817510f6 0x316c26b83931852 0xe9444185f3111e)) (q (w 0xd9444683a91092 0x224c65f88850e9a 0x1d341f4842684d3 0x1a0c0fb4c29997e) (w 0x9a61348c289993 0x24411285a90c65 0x1a1c646825d1536 0x1d9c5088c551122))) (q (q (w 0xe6c26b88950afa 0xea442483a51106 0x331c65f88850e9a 0x11444438365085a) (w 0x129425784550f82 0x17cc44784470732 0x21fc4458c5b111a 0x10b42288887144a)) (q (w 0x17cc447839b09ae 0xd9444683a51106 0x30a212eccbf110a 0x9741348b810bce) (w 0xd9644685f3111e 0x21ba2bec0b7137d 0x16e45c083651946 0x17cc447825d04d2)))) (q (q (q (w 0x91c112425d911a 0x97612e8c8084d3 0x2e221b2c1bf0b59 0x28fc25e474d894a) (w 0x30d432349bf8a4a 0x28964458caa8c8f 0xe6251fc1bf0441 0xa3c1394b898742)) (q (w 0x187453c82a69853 0x19dc33e86350572 0x133463d84d2986b 0x16d40dc8a9898b7) (w 0x56a646c5ab0b66 0xd82655c0db0266 0x28141b14cbf9542 0x331e62184d2940b))) (q (q (w 0x10aa665c08d0339 0x10a2666c02b0a5e 0x333e2158c499892 0x334611380491981) (w 0x263e214898f09a5 0xe9e1d38aef0856 0x14c2577c1c50569 0x6641134cd3880a)) (q (w 0x10aa66bc19b19ab 0xe9a66cc37b06fa 0x9140c743a781c2 0x33760268ae099b7) (w 0xb045024cdf8446 0x2ad655a8308940b 0x203a670c3a50b65 0x331c26a4ce38ac2))))) (q (q (q (q (w 0x339612b8620998f 0x11a2673ca651285 0x95c1514ce9880a 0x166c2ce8c0a99d7) (w 0x2b844c78b3499db 0x164c542498f874a 0xe942d84cef86f2 0xf2c1e284d28b63)) (q (w 0x33ce31b866a99e3 0x2c0764cf592da 0xf642344cf78006 0x305e2168c1699f3) (w 0x16b253dca7b0d25 0x13b435d4cfb8b72 0x10b428546bb8c6e 0x94c19183068a17))) (q (q (w 0x1bb43a0844099fb 0x33fe1d089f48883 0x89a680c3ff07d1 0x30c2604d03862a) (w 0x2d0e5a18ba29a0b 0x2274418810f1019 0x341e0f086789747 0x1ffa684c0c30e11)) (q (w 0x1c3ac4d0b9632 0x1a686c93f001a 0x1e72687c23d046e 0x882688c23d046e) (w 0x34003819b0332 0x11cc59e4d13836e 0xc5c34382729a2b 0x344e0088d129a2f)))) (q (q (q (w 0x20ec003800d0e35 0x2b6a68cc83b0022 0x346e1988543173e 0x214253dca7b0cd5) (w 0x7d40038d1d8022 0x347268fc8c103e2 0x34764608007001a 0x183c30a84070f45)) (q (w 0x348e18882209a43 0x31c692c13102b5 0x2e6631b8b989a4f 0x19b2694c23b0449) (w 0xaac17a497792ee 0xeb2155c1dd0512 0x1af43d34d2b9792 0x34b6253848e8d7b))) (q (q (w 0x34be21a843f11fd 0x34c629c853b1041 0x2372699c1c3044d 0x117430a4d3587ae) (w 0x2e7e5cf8c109a6f 0x34e6451853b1009 0xada69dc0e102b5 0x14e459e4d3d8386)) (q (w 0x35062d386769a7f 0x249a6a1c313056d 0x34c669888110a9a 0x331a568cad11201) (w 0x23468b4cc78d0e 0x1d446294d45862e 0x29ae6988a6a8ea3 0x2d562688b5501cd)))))) (q (q (q (q (q (w 0x16b2698c1c70449 0xe626a3c6870b22 0x89222cc45908be 0x8ec68c445f804e) (w 0xe4c2324d498482 0x7840ee82249a97 0xe1c22e8bc29a9b 0x11742c54bc3871e)) (q (w 0x16440ee85ac9a9f 0x192c2e2882f0cfa 0x19545b745758aea 0x31822bac5751a32) (w 0x15d4417883b12ba 0x1a646834c618b72 0x19e2683c60d0c2a 0x179c1cc86531a9a))) (q (q (w 0x20ec4178d490c1e 0x15d468c8d07078e 0xa4433c4d078b72 0x2d0a6a8c6550d4e) (w 0xae423980b904ae 0x19e44208835104e 0x20a433f868117ea 0x20cc3ed88370caa)) (q (w 0x179c5f28beb0a12 0x16e46308d071aa2 0x20ec41786830aea 0x2d0e1eb85228aeb) (w 0x171a230c4610731 0x19d633a81e50796 0x214a5fac5c10b59 0x114c213485389ce)))) (q (q (q (w 0xd440d8835298c3 0x15b41a586a686a3 0x341e16e82b086a7 0x1f826a9c47318b9) (w 0x1f7a6aac8af09ce 0x316a6abc89309ce 0xf242e34d598056 0x137c27387ee9ab7)) (q (w 0x1fec27089309abb 0x13b43f54d5f9aba 0xe4c2334d619212 0x4dc0cc4d63871e) (w 0x358448a4d658266 0xa3c1584d679abe 0x28c651889d49ad3 0x1fd2360c6c10d25))) (q (q (w 0x24ba6b5c92b09c2 0x9d26b6c7f909c2 0x35be15a82b1011a 0x35ba6b8c40f00ad) (w 0x31343114c7998f2 0x892626c47318a6 0x34826b9c1e303be 0xf1433e4d758b8a)) (q (w 0x144c33b43c5899a 0xe442d083970b3a 0x66466c88569aef 0x1cf637d873c9af3) (w 0x26412886350539 0x289c0a483090d2a 0x35ee19486d50e22 0x21224f6c31f13d9))))) (q (q (q (q (w 0x144a6bec0c7019a 0x16426bfc38d0726 0x85c3b945918702 0x31ee1bf8c7a8ee7) (w 0x17c23a6c4c70e99 0x35746b045f18b3e 0x30661be8c189abb 0x1e726b0c0cf1af9)) (q (w 0x39469e479d8022 0x2f561e38bd49a7b 0x33ba57ac39115e9 0x13f41e24cef832e) (w 0x2f8e0028be2878b 0x2fda322c5990c89 0x6cc1a94bf789c2 0x35d60d58d7486a7))) (q (q (w 0x3ba2f5c1b30bd5 0x1e72075c0eb000a 0x13f460640ef836e 0x1e763448cc689fb) (w 0x3d2606c2331a35 0x8442f740f58226 0x5ac0be80ea998f 0x1abc36180629a37)) (q (w 0x1b0e1988a7280c7 0x265662a86371329 0x35f629d81131a29 0x1f5a6c0c2fb06dd) (w 0x20326c1c905086a 0x7da6c2c7bd086a 0x20d26c3c04d0422 0xb546894d898d0a)))) (q (q (q (w 0x167c30742d585b6 0x1a843074d8b8b3a 0x18d423586329b1b 0x36460b188069b1f) (w 0x364e06c826d056d 0x109c1cd83d1137d 0x36560248222937f 0x365e2d68bc90b8d)) (q (w 0x31d6194863718e9 0x19e26c4cd891081 0x29ac5204d998b72 0x36406f8cd69483) (w 0x1f3421b88f69b37 0x367613182b0886f 0x335a6cfc3291821 0x343c0068da18022))) (q (q (w 0x343e11b823d036e 0x1c00680110edd 0x34ac2d94da39286 0x14c420680589a57) (w 0x24226d2c3e3009e 0x369e497891918a6 0x22f46d4c39b163d 0x36b62c88d969b57)) (q (w 0x36be4898637122d 0x109a6d8ca6d0a25 0x16b46958db38c16 0x36de25484d09b6b) (w 0x28da6dcc08b01cd 0x278c34a4dbb8632 0x77c6914dbd975e 0x115422881869a47))))))))) (q (q (q (q (q (q (q (q (w 0x37062d384289b7f 0xcd46894dc3844a 0xe6c56b4dc5866e 0x24fc31b894695af) (w 0x18dc68649479286 0x34008876f11e2 0x67a4a3c947000e 0x166c003800d0022)) (q (w 0x37260e28d969b8f 0x6626e5c26101dd 0x8dc6044dcd8022 0x198625486609813) (w 0x373e4aa863712a1 0x374640f85431249 0x374e25584a90539 0xdba6eac6371125))) (q (q (w 0x220a6ebc2ed047a 0x42c35b4dd99aae 0xa415a410d821a 0x37762c885b29bb7) (w 0x2b9a6efc4c901d1 0x134426a8a350786 0x37862738c5295cf 0x9ac18b808b0565)) (q (w 0x379606b87da9bc7 0x109a6f3c1c50561 0x7046e54de9809a 0x2e1a6f5c2b3056a) (w 0x8f451f4ded8c6a 0x31c6638867c9bdf 0x37c617685c10cf2 0xb1c27380b91531)))) (q (q (q (w 0x37ce17686789533 0x36d26fac0e315dd 0x293c1128cc1009a 0x36d62c88be3038a) (w 0x187a6fbc2570549 0xb9c6e346c18d82 0x526f9c6791be6 0x24dc008800d000e)) (q (w 0x44003819a9bf3 0x3400388569bf7 0x20426fec8fb0022 0x5544d38dff821e) (w 0x66c12282209c03 0x380e00680070332 0x6dc3328ce70022 0x381651b8341068a))) (q (q (w 0x28dc2e2869d0cf1 0x192c33c469d9c0a 0x23dc1eb89188c97 0x37fe08e8dfe9c0b) (w 0x16e4703c36d0c1d 0xf5c5884e098d3a 0x440db8e029c17 0xbb4173859f0bd2)) (q (w 0x7a4110469d8d3a 0x1a747044e038372 0x1fac63388828d3b 0x30c05a87ea9c13) (w 0x4400388609c1b 0x4746014e0f801a 0xe6c62a88829c23 0x17dc44085ab1816))))) (q (q (q (q (w 0x1c34675888d110a 0x160c3b38a110ee2 0x2274605889e9c27 0x1c3415385f70172) (w 0x1f8443c85830ee2 0x384e15c8e131152 0x2e44808c0b1225 0x252c3fc82a70bee)) (q (w 0x1dc43868e131122 0x384e15c85910b06 0x1fd42fb8c0b0fd1 0x240a70ac59109da) (w 0x385e6b385f71816 0x356600180091ab1 0x359c70a8e171299 0x384e0dc85911c26))) (q (q (w 0x302c70ac5f711ed 0x88a70ccd671c2f 0x242270dc00303ee 0x16ac70b839b18aa) (w 0x33ac38587531c32 0x24ac4978919110e 0x6e41728e131146 0xb546a682251a26)) (q (w 0x384e2cf82b90b22 0x385e089811d0ffd 0x385c6758a151805 0x220444e8901142b) (w 0x386652a85f70fd2 0x386470ec5f711e9 0x387e08888049c33 0x223448f8a151079)))) (q (q (q (w 0x38644a588a90fea 0xae42c885ad0372 0x1f7c05b8882942b 0x114450a4e199c1a) (w 0x6040b7817b05aa 0xdb430a842d1c26 0x1a74703859f0bd2 0xb5633f86810d06)) (q (w 0xdba50ac9291c1d 0x1fd26c6c2d51b1a 0x446864e078302 0x383e1228d8c9a1b) (w 0xa9a709c4550c29 0x43c6014e218186 0x2b9e0588ae69c47 0x39a712c2c106bd))) (q (q (w 0x2c00182e905b2 0x33962398ce49c4f 0x19da714c681120d 0x230a715c5a10b3a) (w 0x26c2716c94f1362 0x150c6de497f92fe 0x6c45794dbd8662 0x317e62f852295e7)) (q (w 0x38be4418e191741 0x243c718c5f31221 0x179271ac5e91c67 0x151439847858f0a) (w 0x21ce19588729c6f 0x1cca71cc71d17e5 0x10c271dc5490a8a 0x152471b443189d6)))))) (q (q (q (q (q (w 0x38f630c8d6e9c6f 0x1f225b6c1c716d9 0x840dd4e3f82e2 0x16b46b98d969c83) (w 0xb1415e86b89c87 0x391e09389d49c8b 0xc32724c0b102a5 0x1bcc0dd4e4b83d2)) (q (w 0x8601086b11c9b 0x1c7a727c5390b01 0x8bc22145e38bc6 0x1ccc39686b90e86) (w 0x190410285dd09d6 0x1a5c2c0857f0c86 0x275c38f8a2714e6 0x31ea320c35f0e46))) (q (q (w 0x1ee4566472d87c6 0x13a427585390a92 0xd7c62b8a730e3a 0x2b361f184268e87) (w 0x1aa24eac13113a9 0x143433d4e518232 0x2fd60df8bf49ca7 0x34825dbc6e9176d)) (q (w 0x291472ac9c30422 0x118c3094e579222 0x90411d876c9cb3 0x395c10e85ac9cb7) (w 0x1c346754e5d948a 0x1d2c31e84769cbf 0x47464b861f0c46 0xc2405d80bf0ba6)))) (q (q (q (w 0x1c3c3dc8df7060e 0xc841af871d13fa 0x14cc569447784ae 0x14f423c4e6189ae) (w 0x1adc29185250e96 0x2ec05f803b0baa 0x27944b489a70616 0x14f608e86db0e1e)) (q (w 0x348433e864d0bd5 0x286c1148a451b32 0x1c741af83610572 0x23442f989110a7a) (w 0x1a3444188d310b2 0x243c30c88b90642 0x398e4198685120e 0x21644688477121d))) (q (q (w 0x22e441988831226 0x219e223886688ef 0x2914479867d17d6 0x1a2c2f985f71222) (w 0x1a34469890d121e 0xb043f58a1b0572 0x22e444f8e6308ee 0x58c58144779106)) (q (w 0x2c4084815a9cc7 0x1c3c6fb83091ccb 0x2c0a733c25713fa 0x305c2c04e6982ba) (w 0x1c543af89d7166e 0x241c29c8e690612 0x8a472b82229cd7 0x39be0dc82a89cdb))))) (q (q (q (q (w 0x359c2e68e690615 0x14e42bf869716ae 0x244448383211212 0x289c38e870f0be6) (w 0x39a639189d70e3e 0x149434985a91b1d 0x7a42ea85cd044e 0x398c228830b0852)) (q (w 0x1c3c4f28a271cd2 0x241c190871d0e3e 0x17dc47985f31222 0xd847368a1a9b1f) (w 0x1a342f98d8f06be 0x363e48788b90642 0x173e34b85cf0a45 0x11dc44f86851b1d))) (q (q (w 0xd7c733871c9b1f 0x244c734c3211ccf 0x17d473588f29cdb 0x241c29c8b571222) (w 0x35946d24e6b8642 0xea46bc815d0476 0x16b465782231586 0x29146568d9918da)) (q (w 0x17cc72e88f31222 0x39ac48785910bee 0x234c0b489090d1a 0xae450d82c10fd6) (w 0x244c12b88b91cda 0x227c23b8d8f1106 0x14e458489689b1f 0x25a40b98e189b4b)))) (q (q (q (w 0x39b65cb845c9cbb 0x1852738cc930615 0x16042168e739b86 0x9142fb88f30a72) (w 0x39d648785f31222 0x245434b8e610cdd 0x184c2da85b90bb2 0x39d448484510c2a)) (q (w 0x14f43b3879f0f5e 0x17dc479885911a2 0x243c2f98911048a 0x24243b38e749cc3) (w 0x203c72e817b0db6 0xb1c48a4e5d8652 0x60430a87eb0b72 0x1d9c73a890908a2))) (q (q (w 0x91472e853d1cc2 0x17dc2f988f31222 0x243c441885911a2 0x397635f8e708a7b) (w 0x241a730c4511635 0x14f630c86850a7a 0x39d64198d8f113e 0x18fc1fb8073139d)) (q (w 0x5240a983b70c7a 0x16042bf86950d2e 0x1dc43db86d70dc6 0x15341848e5d0e2a) (w 0x3cc0b9880f021e 0x87a31ec90b11a2 0x17cc487421f8372 0x273e1228e328c7f))))))) (q (q (q (q (q (q (w 0x8940f481b91529 0x242431e8e190446 0x18f644182571066 0x1b0434985d315fd) (w 0x184c48a85d91b5e 0x244431e84511cc2 0x243c2fb85f311e6 0x244c12b868d139e)) (q (w 0xb231ec89f1106 0x395c35889151ace 0x45436782230d52 0x1f24385803900ba) (w 0x5dc6fb8e091c5e 0x91451b82b902f6 0x386448785f31222 0xc8c40781730fd6))) (q (q (w 0x18f418c8329064e 0x1a3442c890b11a2 0x220c48982571066 0x363c73a802d913e) (w 0x193c173867a8647 0x1b064e78d8e8c7b 0x28dc3078a4505f1 0x24443b6820d0422)) (q (w 0x169c026842a952b 0x2a540d88d2103ee 0x23cc1118225037e 0x59c488890f0bee) (w 0x363c3468a958c7e 0x2442191c6c10646 0x1b0631f8a95048a 0x1aa254ac1b9135d)))) (q (q (q (w 0x26d44874aff817e 0x1c7438f870f144e 0xc847358a1b06be 0x1a1448385391172) (w 0x2f1c5ab8914936b 0xc8429c89b50fd6 0x241c31f89111172 0x398c18449b58d0a)) (q (w 0xb041af871d0e1e 0x26d448481690fd6 0x22e419082511106 0x11dc191889f0d0a) (w 0x234048815a936b 0x11dc19189b504ee 0x6c1db87288647 0xfe401984a300e6))) (q (q (w 0x54c2bf85810d2a 0x1ebc0a5814902aa 0x1c3c36b86e313ae 0x43c2a683090e2a) (w 0x14f441940738652 0x47429c89dc87f3 0xc8c1fc889e88ef 0x28da016c323005a)) (q (w 0x1b021fcc28b0512 0xb601683230d1a 0x892191c70f1ce1 0x19fc48b453d837e) (w 0x162a4dac02d0d83 0x14ec63b4d8f93f6 0x395e08e8e289c13 0xd8438e870f0612))))) (q (q (q (q (w 0x220c48982571172 0x1922731c8330452 0x1e5c4d78649893a 0x1aa40dc861f0c46) (w 0x181c2d6803b0ba6 0x244418680bb017e 0x17cc08e8969134e 0x1a044878591120e)) (q (w 0x245c42c88d10d4e 0xc6c18c891304ae 0x1ee438789fd0db6 0x37dc0e780208f2f) (w 0x245450d866b135e 0x244c12b88591216 0x22e418d831d1106 0x39ae31f8a448043))) (q (q (w 0x39c62c681b90b5a 0x464186803b02a9 0x33be05d80bf19de 0x39c467582a9057e) (w 0x1e5c31a861f0042 0x27f438787b912da 0x95c38e87210db6 0xc6c18e88831226)) (q (w 0x181c71847979172 0x38c63538679121e 0x187c7388cef0551 0x1b6c4fe870f0f72) (w 0x2692677c91304ae 0x244433e87c909ae 0x242412081e3047e 0x39d611d8e329ce3)))) (q (q (q (w 0x1d9c73a8e710ed9 0x38c431a865519de 0xd8c15c8a1b057e 0x8a448b88830f2e) (w 0x22e418d831d0632 0x245c731883302ea 0x245c72b83228f2f 0x33be73586788647)) (q (w 0x2444718c6991385 0x286c6778e638c7e 0x39ae1af8cef8572 0x245c44f83230e3a) (w 0xa72191c8b9005a 0x33ac3b682b9014a 0x38d411281b9037e 0x82738c89f0d4e))) (q (q (w 0x25b473886351cc6 0x245c38e872113fa 0x227c4418913005a 0x324c18640218632) (w 0x1c1c4838711023a 0x227c12b8e710d02 0x16ec22686149cc7 0x19642fb839911e6)) (q (w 0x14f42f3876d121e 0x38d471988d3121a 0x1602738c02d122e 0x68c4eb87310a6e) (w 0x25e411787a709d6 0x24243e484970cd6 0x115455285b506c6 0x245450d842d08a2)))))) (q (q (q (q (q (w 0x244471886130c1e 0x241c2fb85f311e6 0x18d47388681121e 0x242c46880211cc6) (w 0x245c4698859121a 0xc644418913005a 0x22e4191831b063a 0xb444f8797113e)) (q (w 0x22e2010c9b51066 0x39ac48b4b8b9716 0x1c3c38e8b8b005a 0x220c48982570612) (w 0x22e4407831f021e 0x26d44198021113e 0x203c33f87968043 0x1c743878309021e))) (q (q (w 0x22e448b822906c2 0xb444f83231066 0xc8e01082511066 0x53c35381711ae1) (w 0x24404381b1051e 0x19fc13b82710016 0xc8c18c831f101e 0xb448b889f0042)) (q (w 0x26d448940219172 0xc8e441889f04ae 0x1dde08787771c45 0x1e5e4898e571c5d) (w 0x1c2c37189691c51 0xb044da89131bee 0x227c01087eb1c32 0x22e401689171106)))) (q (q (q (w 0xfb439440219066 0x2fc01e8b8b8932 0x14842bf85810176 0x275c4b489a716e2) (w 0xc2438a86e30ebe 0x241c1d78909023a 0x23442b0856d0ad6 0x234c42c890d1216)) (q (w 0x29fa6b8c5331066 0xcc3544e29821e 0x2cc40aa80bb017e 0x52c10186b1021e) (w 0xc2438a86d70dc6 0xd841af82bf0576 0x220c42c890b11a2 0x38a408785331172))) (q (q (w 0x20cc4418d71101e 0x2fc01d8b8a8067 0x14842bf85810176 0x54c0aa830d16e2) (w 0x1b6c38789e513ae 0x80e08e871d0e46 0xf418689e916e1 0x2ec05f86a90076)) (q (w 0xee08e815302aa 0x14842bf847109dd 0x1b7436d8a3d0ece 0x1d244c289130076) (w 0xafc28786b10346 0x234415c8a1b0586 0x3cc44188591216 0x143e45c811d075e))))) (q (q (q (q (w 0xec358822f1c7d 0xee42c890b11a2 0x7bc11783d70885 0x1be40d1822d0e82) (w 0xfb439887330dda 0x15fc2c080430932 0x1d9c1868b710a42 0x1b7436d8711147a)) (q (w 0x80c28783630076 0x241c1d78909023a 0x203c2b0856d0ad6 0xcc18e831f0636) (w 0x2164486890b11a2 0x20cc45c888311a6 0x12641c140338a66 0x1484150857f063a))) (q (q (w 0x3894650836307da 0x277451e878b0ece 0x1b7436f86db0406 0x242408e89691622) (w 0x15b42b58907075e 0x243448588d10ac2 0xb0429988d310b2 0x203c18f87768077)) (q (w 0xcc3f58e190076 0x220c44f83230042 0x20cc45c802d122e 0x244a019c15d0043) (w 0x424725403b8cfe 0x2c40dc815b044e 0x244c12b8df719d6 0x1c744fe870f0d82)))) (q (q (q (w 0x1fac160822906c6 0x24442168b248407 0x1c743cf89a50b06 0x33ac38589fd13ae) (w 0x24546b382250372 0xa8648487eb0582 0x33dc4e18e3503ed 0x424119815b1222)) (q (w 0x1c4438e830d06c6 0x6e4675870713fa 0x95c111822503d2 0x58c0af87c90542) (w 0x1fac16089b51226 0x22e401080330406 0x227c441802d122e 0xc243408b028067))) (q (q (w 0x220c33f891304ae 0x322c38e870f063e 0x245c40788b90452 0x80e019889f005a) (w 0xb448b8cef1ccd 0xcc407831f0042 0x244c44182031172 0x2b02010c9b5113e)) (q (w 0x109a019c71d0e1e 0x1faa101c95f19d2 0xea150c2c70302 0x80c479403b9c5e) (w 0x2c0c29185f507a2 0x16043b389e5120e 0x24443e4843f0a66 0x273c01043239212)))))))) (q (q (q (q (q (q (q (w 0xae433f87968707 0x227c1a3817306de 0xd1e010802d122e 0xdbc15c82e50075) (w 0x14f43b644438682 0x203c0878443068a 0x245c0108383068e 0x19aa287c89f005a)) (q (w 0x18d421685618d7a 0x17a42da86a70c26 0x14ec2f989111b1a 0x243c6a689070eda) (w 0x143c1b782b90d02 0xd1c407810f0886 0x840168917113e 0xd1e48a89090706))) (q (q (w 0x6e42da8a9719d5 0x8946c689130887 0x18fc6b389110cfe 0x245444f8167151e) (w 0x245c44183471066 0xd1e1c18021005a 0xa84016803b122d 0x43c0c08883122a)) (q (w 0xd1c010817b101e 0xd1c0b7889f1066 0x1a8c48b43478042 0x241a287c347005a) (w 0x1b944b48e2319c6 0x38646b3857f0ee2 0x242429988830fd6 0x95c65a8b708d7b)))) (q (q (q (w 0x244c48786bf13ca 0x160433f87710ece 0x184c2ac842d120e 0x234c48685e91782) (w 0x1db40878e330a66 0x5cc17282eb101e 0x227c287836f0d7a 0x8401689171106)) (q (w 0x143e48483470706 0x16d416a86810645 0x15fc3b5896d0cde 0x5840b38a8f1ace) (w 0x20cc351836f02d6 0x220c44f89090a1e 0x2454010802d122e 0xb561a385330706))) (q (q (w 0x5bc0c0803b1065 0x15ac2aa8b030542 0x220c44f834705aa 0x2454010802d122e) (w 0xa863728b848077 0x8401d869d1c65 0x2e02010c02d122e 0x1a4c2c185d9085a)) (q (w 0x366433e863509ae 0x2dba016c911148a 0x1a4c2c1863509ae 0x270c30a85d9085a) (w 0x17aa01dc911148a 0x3664690867d095e 0xb564698911148a 0x184c533840b0731))))) (q (q (q (q (w 0xd1e08a8e508647 0x1a521c1c0bb15fd 0x1bbc2c7450f8a72 0x187c32486228ab3) (w 0x19263cd858f0bd7 0x1a8e35886b90dde 0x20ca324c77b0c91 0x12b419146bd9c32)) (q (w 0x1b0626b858a8647 0x326237cc4510c29 0x14e408e86410b9e 0x243c48385f70be6) (w 0x216448588d10d0a 0x1c7c513871d13ca 0x242444f832106be 0x8a40f48c988c83))) (q (q (w 0x190632089148e83 0xc2c34b85cd121d 0x1c7438f870f144e 0x5744078b031632) (w 0x241c29c8bc70fd6 0x1a1444f83211212 0x245c3208833122a 0x1de42e4858e8c83)) (q (w 0x13ac5138e370d26 0x29cc62b87430e3e 0x2424190891306be 0x36bc468890b113e) (w 0x190648a89170c82 0x71452787410449 0x1a144838741823a 0x245c4198021113e)))) (q (q (q (w 0x1d260678aee8e87 0x1fac15c87430042 0x1d0e48a864105a2 0x365c695860b14a5) (w 0x332c2c88225138e 0x35bc15880d3035a 0x8446981c515de 0xae416887eb0e86)) (q (w 0xc2a320c9150c82 0xb843b647438b9e 0x1d5c277477785b2 0x116c23044ef8dda) (w 0xc1c03f827a88c3 0x275c016427b8616 0x1ddc38f8723144e 0x2424114823b06c2))) (q (q (w 0x190444f89170642 0xea016c5f90042 0x1c7c3918a2713ae 0xb5201dc3211212) (w 0xb401d835f0572 0x190444f89170642 0x892016ce330bf2 0xb445c403b838a)) (q (w 0x3a40058cc0805b 0x1db414482d7056e 0x7142d983a91a52 0x16446a685f711e6) (w 0xb56010867f121e 0x1c3c4b489a30611 0x4741b0871d0db6 0xea45298cca8c83)))))) (q (q (q (q (q (w 0x16444e385b30c16 0x8ec120876d04ca 0x714577803b0562 0xb5448785f711e6) (w 0xb56488802111a6 0xb54010867f1b69 0xb631f8911005a 0xac216ac1e516cd)) (q (w 0x33023abc28b0522 0x1de6228877794a6 0x17cc2fb891111e6 0x243c01081c5005a) (w 0x1dee114803a805b 0x24023cbc1bd1add 0x200a42cc94b0bee 0x11cc54949098586))) (q (q (w 0x1c0e381825e9217 0x268e4ad85391249 0x1e7c1af868f0cd9 0x18862398620936b) (w 0x47e35786d3023d 0x1abe1b983770989 0x1c0a369c1b90449 0xd8a381c19500fe)) (q (w 0x291615f89cf845e 0x299e0618b4516b9 0x2032547c045029d 0x84c4e14a978662) (w 0x17cc4904aff8432 0x17dc2f988fe9607 0x2e2e2dc888e96cf 0x1f421e6c3cd005d)))) (q (q (q (w 0x10ce69787c70866 0xa72585c1111615 0x14e43a841038206 0x7c411c822299c7) (w 0x2a7464487de99d3 0x2a7456e87e29913 0x386405c87da95bb 0x17dc3fa4cef8976)) (q (w 0x8926b8c7e91a5f 0x38a611f8d8d837a 0x37ee0db800d1bf5 0x1954717c2e90cf5) (w 0x21ac29d8b089c63 0x38d61cd8c549c67 0x3432585c53b1615 0xb0c3e04d0d927e))) (q (q (w 0x1341f34e3f8faa 0x392e0cc82b087cf 0x2552728c40508c9 0x248272bc81b0662) (w 0x1cca731c81b0222 0x2032733c54b0a8e 0x19a2735c8f50226 0x19f2738c5990b2a)) (q (w 0x30c4424e758b72 0xfdc1034e77920e 0x16aa103c6910d2a 0x388273cc38106f6) (w 0x14ec40e4e7b9406 0x391e0958e469cfb 0x21e273fc8731c75 0x194c33d4e81823a))))) (q (q (q (q (w 0x6760ce8e4a9d07 0x20625e8c5b517a1 0x3a164068e4b87ae 0x19ba743c0c90e35) (w 0x23fa744c2c309be 0x1db2745c8fd0bb6 0x242440f4e8d8672 0x220416189029213)) (q (w 0x28941618da29d1f 0x1c00887649d23 0x11cc3114e93801a 0x8646904e9584ae) (w 0x14e448f42198c1e 0x193c33c4e97929e 0x3a6e23787289d33 0x38d274ec53b100d))) (q (q (w 0x179c5c04e9f89ae 0x46c1ed85249d43 0x3a8e1058dfa87b7 0x2532752c1731031) (w 0x3a9e4a789490d3a 0x3a4a754c24906dd 0x13b44814e939276 0x4744574eab8fd2)) (q (w 0x13b43dd4ead924a 0x160475584350faa 0xb6463147bb8afe 0x1ff4276895a9d5f) (w 0x3ace05b8b309d63 0x360a75ac54d103d 0x360e2c1857f0a72 0x3ade4aa854d1035)))) (q (q (q (w 0x3ac63dd85391d61 0x3ae63fe84e1122d 0x360a75aceb512b5 0x36fc3094d839d62) (w 0x3aee3ab8d6e9d63 0x3af64828e8b0d2d 0x23d275fcce701dd 0x25a26d2c89d1b4a)) (q (w 0x3692760cc53141a 0x2e1a6d2c9051d56 0x1ece31386310f66 0x3b0e33c85a50c65) (w 0x3b1626686710b55 0x3b1426485a71759 0xacc6838ec30c4a 0x13242d946258f66))) (q (q (w 0x169c26a4bad855e 0x2e1c33c8bad056a 0x1ecc312862f0c52 0x189662584d289ab) (w 0x2532314c4050ae1 0x4b429847b38be6 0x3b0e2108530975b 0x1892762c5a70c29)) (q (w 0x27ca312c3a519da 0x356c5bf8bd70e5a 0x33b46058c4b131a 0x1e5a396cd97074a) (w 0x16742d54797835a 0x3b261d284d29d8f 0x3732754c3451d51 0x373600681b7000e))))))) (q (q (q (q (q (q (w 0x2b844c8c37d1321 0x34e44504ecb874a 0x15746db865e9a73 0x135616e84d49b6f) (w 0x934766c5bd1a41 0x18d43534ecf8356 0xa42648b049da3 0x26464c8842a960b)) (q (w 0x2042587c0c9161d 0x16b2769cb3112d2 0x41a0e0c1c103c6 0x138448844ab8956) (w 0x2b6c4904ed58fee 0x10b421484329daf 0x35ae6b5890e9db3 0x33ba76dcbdd1031))) (q (q (w 0xe445e14cef853e 0x37c60d68df09787 0x2eda5d2c5971749 0x6545414bb78b2e) (w 0x191e73886469507 0xc8a4bfc32112fd 0xe3c6a543239b16 0x37c06c819a9a97)) (q (w 0x239c62a88d09dbb 0x8446fd4edf86e6 0x32a60898ca89dc3 0x3b8e3b086bf0611) (w 0x20826aacd55113d 0x12942984ee58226 0xcdc19a8da29dcf 0xcdc19a8d0c9dd3)))) (q (q (q (w 0x3bb635788d09dd7 0x3bbe48784e70fe9 0xdbc0d681bd18f1 0x37220dec2db047a) (w 0x228a0dec1bd0b22 0x30c216dc89f09be 0x3acc40d489f8002 0x892618c7f7107e)) (q (w 0x6f463cc1c5048a 0x3ace0f88222837b 0x3bc60e2862f0561 0x6f41b6823d1b92) (w 0x244461888aa837b 0x24cc26f89169863 0x3bd629c857e9de7 0x6f663c81bd0075))) (q (q (w 0xd0e1a1823706dd 0x338431281df0e59 0x43c18446259816 0x89277bc3290e5b) (w 0x17d44824ef986da 0x38544954efb92aa 0x3bf611e803a9c2b 0xada77fc7b312a5)) (q (w 0x150c6cf4f019ab2 0x154c5e183989b3f 0x122c60745518aa2 0x303e0f483068aa7) (w 0x1db46d184df1429 0x244426f892c9e07 0xb6c4574f0592a6 0x3c2629d89249e0f))))) (q (q (q (q (w 0x3302785c6811231 0x37fc41a4f0d8372 0xe6c5fb4f0f9c2e 0x3c4e0f88dfa9e23) (w 0x2f7a78ac04d0445 0x1d4278bc2b7012a 0x336466b4f198a76 0x3a1e0678e869e37)) (q (w 0x135c26f84d10059 0x1c944b686009e3b 0x2e32300c7710ed6 0x18042c186030bfe) (w 0x2e3674e88ba8c03 0x56a74ec68112b5 0x4d43b740d981b2 0x65c3114f1f8262))) (q (q (w 0x1a0c4ac4197832a 0x3c8e22380589e43 0x273a103c8df040d 0x9046c642cf859e) (w 0xa3c14586a6939f 0x18dc3d8427584ea 0x3c9655284228f63 0x14c2793c2290445)) (q (w 0x11d474d4f2987be 0x3a6e22a8acc88eb 0x1c541af898b0611 0x1a24660498b8e46) (w 0x3cb60e180031e57 0x322a797c3df0a11 0x70c6604f319542 0x89c0f08f129e67)))) (q (q (q (w 0x28640064f13844a 0xdf42114f359a1e 0xdec2664f3786f6 0x1a6c33b4f3986fe) (w 0x16742cf860c8d37 0x22742a18c909e77 0x312a79ec8f5101a 0xdf47974c4b9d8e)) (q (w 0x316c0cf8ce09d8f 0x3cf2797c3a5188a 0x169c15b4f3d9d16 0x3cfe26884d30c62) (w 0x27ea2a8c5550aa1 0xb543cb4f4188fa 0xdf41ef8aea9e87 0x1af667786bc9e8b))) (q (q (w 0x37da7a3c0b11669 0x36c6114f4992fa 0x6640d28d969847 0x3d2e2738b8e834b) (w 0x29ca7a6c33115b5 0x19f433b82b90c6a 0x6bc1798a649e9f 0x16e45f44f51836a)) (q (w 0x22ac7a688b09ea7 0x35d27a6c8051152 0x6e467541db83b6 0x195c179867c9eab) (w 0x3d5e5b78b650b72 0x3d6625384b30c65 0x3d6e09881350ec9 0xe627aec3e90855)))))) (q (q (q (q (q (w 0x89a7afc93b11ca 0x247a7b0cb290b4e 0x27942908b039606 0x3d8479383630e3a) (w 0x3d827b1c53315ba 0x329a7b0c4d30cfe 0x134c7b18f61149e 0x129c2bb839508d6)) (q (w 0x22da7b0c67f09a2 0x3d964618f638bee 0x169c57d4f619ec2 0x1247b08b6f0cee) (w 0x134c24586270286 0x5b40b7815909a2 0x424343816302d2 0x566194881e8287))) (q (q (w 0x249a56ecadd10f5 0x3d864a789051686 0x335a0a1c5870285 0x527b3c0db01c2) (w 0x56a7b4c8570bee 0x2a827b3c1431ece 0x13c114836303d2 0x2d7c20683ff0c26)) (q (w 0xd8a550ca570b0e 0x894128822914fe 0x13342d185a71eb2 0x2ca45508577094e) (w 0x19fc52b85871e76 0x29fe2fb88a88b47 0x1a1c2d18aa1913a 0x3b9677289269ed7)))) (q (q (q (w 0xa740278251181d 0x2b420683ff181f 0x303a056c00b0aee 0xe4c25a83e500b2) (w 0x35cc11d800d015a 0x2b61ff83e480b3 0x1a5c2ec80590c25 0x1c7438f870f144e)) (q (w 0x3b94539835f0c6a 0x3cec594853314ae 0x161c6448f6b1542 0xbdc343867f06a2) (w 0x2d9c2fa894880b3 0x1c7c5138ebd07cb 0x10362998a5706be 0x22c44028c0d1155))) (q (q (w 0x12d645088a90f86 0x3d946448059081a 0x5b4343867f01c6 0x1660ad816f02d2) (w 0x161c206c67f1729 0x50c7b380591c56 0x2afc10a824e8f87 0xc2a606c04f0446)) (q (w 0x3b5c48f4a9f953e 0x14740898e4a981f 0x1c7c4f28a27181e 0x1334235835f0e3a) (w 0x2a7c2d38e6b1dca 0x774179864f0cee 0x30340f481f31456 0x52a0eeca5715f6))))) (q (q (q (q (w 0x5b40ee405180a2 0x1fda0eec16d096a 0x28ae3fa84b58be6 0x329c0ee8c0d8582) (w 0x2b434385330f86 0x1640b781690cfe 0x13a0eec1431ece 0x1d840f486d900a2)) (q (w 0xca41eb8b4318be 0x230c45b88cb0226 0x77444b88bb100e 0x2b4343867f0a66) (w 0x1460b78f670286 0x13443138f3f0ced 0x50c02c805101c6 0x148460740519ece))) (q (q (w 0x289c51e8f6100b3 0x1460b18050815b 0x33020a1c5a718b5 0x2ca40a181dd8d0e) (w 0x1f0e2c3867f1e76 0x35ec79e85f51035 0x3b4c6ff86dd144e 0x26cc3318efb1496)) (q (w 0x332c3198f590d4a 0x122c2d484d10162 0x330462d8d590332 0x1a1c028867f0a66) (w 0xf9444e46638f86 0x1d1c0e886ea8d4b 0x2fcc14281fb0b32 0xd7c34a849d08f2)))) (q (q (q (w 0x20c0ca8f6108f3 0x2b438e83090616 0x1b6c3888a3d144e 0x29546ff8e010dba) (w 0x1a1c352861914ae 0x198c35241958cfe 0x3302331c7c30d0e 0x1bae52b8f4f0286)) (q (w 0x1d1e4a785f71209 0x176c69a46eb8dd6 0x230c45b88cb181f 0x34d646288071176) (w 0x20344088b431031 0x1c4451e830b0652 0x2d0e6ff8ed30dba 0x20f43ff8c0f107d))) (q (q (w 0x2d0a607c8351062 0x134411180b103d2 0x66433e848b06da 0x1a1c6608d590286) (w 0x1bac69a8efb181e 0x11e20a1c6870cfe 0x2b418481930106 0x289c3888a570616)) (q (w 0x11e636e86db0e3a 0x1f0c33181430d49 0x50e34380510a66 0x2fcc331c1e91e4d) (w 0x1b6c388871d0616 0x2e1471f46eb8dba 0x4fc37585a31d1e 0x295c52a8dff0d0e)))))))))) (q (q (q (q (w 0x1dd42bb413f8cfe 0x2a7c25385a383d2 0x4fc0bf8c8916aa 0x19fc52b8a551bfe) (w 0x184a09fc00b0d0e 0x129c2bb8b5f048a 0x2c2c3818116aa 0x3d9409f87468f87)) (q (w 0x103209fc67f0f86 0x4fc550440d9e76 0x1a1c0288587081a 0x17c71f413f8286) (w 0x2b438f835f1d1e 0x3b4c05884d108d6 0x1f0e52b8dff0dd6 0xd7c23580ad0e3d))) (q (q (w 0x1f0c0bf8c8916aa 0x19fc25d8a57032a 0x1c5a0cacc0f1bfe 0x2b651e80ad0a42) (w 0x1c3c3af87af00b1 0x1ef202cc30b0e2a 0x164194880d00be 0x7a405686dd1c02)) (q (w 0x11ac25385770eea 0x3d940c0818316aa 0x1a1c33f8533032a 0x1d1c6078dff0016) (w 0x2ac402c40ad8cfe 0x1344269846b0b4e 0x37fc3758ed30162 0x1620caca57181e)))) (q (q (q (w 0x16623584a70b46 0x14cc52b81951e9d 0x3be20cac0ad0cfe 0x134c33d86770b4e) (w 0x6045aa80e70c4e 0x34d22d1c00b0006 0x2b433f85a3032a 0x4fc352867f1df6)) (q (w 0x2b602886870286 0x5442b8e0b10bd 0x4fe05880e50e36 0x134451886311e01) (w 0x4fe60d84bb027e 0x7a465689f90309 0x2c406b8a551686 0x382c49341439e7e))) (q (q (w 0x2c4422894f120a 0x3cec5948f3f0286 0x14405685870cfe 0x16426841438a66) (w 0x295c23c8ed30162 0x19fc30c85330976 0x1666078dff0d0e 0x16469a84d50379)) (q (w 0x166299813f0cfe 0x2c426886311439 0x241449383d71622 0x50c02c8845129e) (w 0x2b433f80510a66 0x20a47248f3e80b3 0x161c33f8b290d0e 0x9fc687114e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948714),(16,117660227911766),(17,103375185250551454533009480),(22,117660630597718),(25,11843327642267988451354),(29,1499312),(40,4929182673506229621163016773451935),(44,40379864461363033056567433408118227003),(49,193138594659002634868287946758),(57,2535548817783202240660741470543901),(61,19109802615014329022975860717952450594),(86,40379864461363033056567433408118440092),(108,100615985512595),(117,963870386419859607),(119,1026919683100868776),(122,7159938205905548295122350609023005),(129,73752481730198266766049433),(134,123615100178952994481725446),(143,1825580289944514897476308764278790),(151,707150362641645626),(159,389323407946543423320592492859031246290970),(160,93698835389548385819475990),(172,9150287690829337698363),(203,203417369329699),(204,873790146729820294),(205,873792345753075846),(206,7158165463545855164550),(207,124804368777350),(209,14905419600110310195234),(210,74962256271182567629209734),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(221,161630893957126),(222,16644579511),(224,124257096310953),(235,113652309244507547402698824),(237,1135044011469643943),(238,16308813962),(247,1342130966025822218),(251,102266125508746),(257,8855446083207043825808),(259,63140865388219903370051416335550390344),(268,1135039612819316912),(271,11812552743),(278,123616834470152191827386402),(282,277328793864097631546246447120),(301,11289668611578937106450),(302,14564114486),(303,11289920815357093109778),(308,16174596241),(311,851282596369686674),(312,1089973376620331187),(313,1089971177462849682),(314,76473487377727441545355410),(315,1089973376620322962),(317,52174511276858908223245567086349860904),(322,14020966716625669070901),(336,1950102071441309713),(341,1116998273120755879),(359,1441218405574451217),(362,124257230577833),(365,8265105217604838694970),(379,1116998273120780440),(381,1116994424628682904),(401,8892326058356624605360),(417,106115221528733),(419,117570471193471488694116358),(424,1135012671898730652),(425,76473561164692741804105885),(434,15571108009),(449,117570471175457090184601610),(450,14794739153262386675778),(462,1468216364308684806),(467,1026938926433296519),(470,963883583378350214),(482,1121514518809747640),(486,1049431081818857606),(487,1085486271345270920),(489,2028466290842674116885172300431366),(492,14027399334),(493,12765628834200420605963),(494,12175328513094859710474),(498,16107814991),(499,130305953980587),(500,119860459298954),(508,132504104640691),(518,1121529914053075152),(536,1585333595798102089),(537,1080977169931051089),(539,8265069165717538734161),(544,2271877492634163252127011237855298),(545,576930535424586147048366473271),(548,8043721782272227156106),(551,8412670175645416308881),(556,8412728724089973784721),(558,8892357587952331268290),(559,11812397191),(560,8892357580805304238225),(570,19109680895795185690677187267669344262),(571,37782510941179011878084630),(573,12470512453668838203410),(576,118211795427475),(579,1094495120471548054),(582,1089990970954121427),(583,981902380739747986),(584,1089988771796639890),(585,1089990970819895442),(586,1089990970954113170),(591,25942769225122153660684405521167855167062856146970),(597,65289853522526062416937096),(602,131951596757016),(615,118761685803158),(631,2434136767347830231678982132613144),(638,9187568539678377894089),(639,8412692696941886718105),(642,8412728726838417309849),(644,9187505493132019597506),(645,132502963167313),(647,14020088509750865256508),(655,29319845736436971480891418),(670,1441961),(680,8892357587952935329986),(681,1094492920844050579),(684,26106216547),(686,1117027414004408500),(687,8412710713539151020189),(688,36574286156395326885986360),(694,9335079443521531822237),(695,1878069771875745884),(697,1135030266232520860),(698,9335174030106943537182),(702,3247018808625449869326),(711,23757406307),(712,1982691),(728,127557778923686),(731,1621357445551554600),(739,1117024664621220008),(743,7708172341677700124820318760296474),(747,13356465085861937627178),(752,4237577169922119083631047376055497164277121058),(753,1445724207648178236),(754,13429734148749316948012),(757,921139219441970303187357696050),(758,138554573168812),(759,131957301805228),(760,138554371711148),(768,4464621025927824416824),(784,13651113095329869389874),(786,9150675063626324959439),(788,9298167940976811344081),(796,13872496542212319518776),(798,1121529912375124149),(799,14362222678),(800,455617246170867498827846647839),(802,297140974714950986839901093940),(803,62476231120297846563851675032787419202),(804,1010270902270517682980631511090),(805,1139547611231748280),(813,1135043461982863572),(814,1135043461982863540),(815,1117027414004367540),(816,1135041812513841332),(817,401451),(826,131957033476281),(845,1139547610493460696),(846,139104932995265),(849,503638508511097502809284319162434658304034),(852,14351864145614343323654),(853,114363102060679),(854,14499438098204019736582),(855,188022327369750),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,309521584070576447955929595929),(862,7896026205551489114135),(863,3547451),(864,123709823778905),(865,4612208486566060294173),(868,3318037),(870,3449113),(871,3514649),(872,3547417),(873,1441831),(874,3416349),(875,3514653),(876,3547421),(877,3383583),(881,3514655),(882,3547423),(883,9039931532844889342146),(884,14647165183078376472610),(886,14499591248083033849922),(887,3187043),(888,6715331001493094449206),(889,3186983),(891,262473513392650549699564290058),(892,1085495068646301872),(893,3350827),(894,76473745672681269380055234),(895,3186995),(897,282270278373146871828672757766),(898,2892087),(900,2066283061724846407694),(902,3547447),(903,3383611),(904,3416379),(909,711649014735487006),(914,3547457),(915,3187015),(916,2028448957264014187361744988487686),(917,3252579),(918,11584825526706189361181),(919,3285347),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318099),(925,3187019),(926,2711851),(927,3481935),(928,6752071330963258826783),(929,63145348290970494991996903881989120026),(930,3187027),(931,16913121404),(932,101167351980185),(934,119861331779735),(936,34760196396652087829258262),(937,3514711),(939,103916131229862),(940,1089951383434608754),(941,2842945),(942,2842911),(943,3514715),(945,12876277769596593307714),(946,1080944184179867760),(950,963869287847886934),(951,1116972981198831736),(953,15906513073),(955,936862534430285990),(956,8892344067256099463334),(957,1499185),(958,1765472633627410472),(960,3383659),(962,14905473674646081077292),(964,11585118278274758623261),(965,3449143),(966,13892198471),(967,3416435),(968,3449203),(971,1089973376754573481),(974,968382784086392978),(977,138554371571884),(978,1441187618846343197),(981,1085489020191482032),(982,4888575730483018485642105547358234),(984,37783396492990289057349692),(985,16643981425),(988,3383667),(989,106394622638973023098249308),(1006,684627416971264024),(1042,190767348006926),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1065,4464634531228745654297),(1067,927821796849270862),(1068,16242032754),(1069,14315123807345938333762),(1072,1008886590141939808),(1073,64080595611984007657504902),(1075,132505849684173),(1077,10551947485560401289245),(1079,1135039612819472588),(1081,123617277192009961460531234),(1083,1135006073687965820),(1103,1338782651207984607975840436797446),(1134,4612172457219889520669),(1144,1134987379708313724),(1156,9150404801458388541468),(1157,111830250545370408986271794),(1187,76171477310752275358351477),(1198,1026942225639678146),(1199,13893189833),(1200,2629919),(1201,176473696845846),(1202,11437373169657520209951),(1203,9150666047626010296409),(1204,1288079525166702614),(1205,113813212446865),(1206,3449209),(1207,3088705),(1208,4464634540573453647920),(1209,8264979067335235330075),(1210,3247018815222519611406),(1211,4464634536726975152184),(1212,4464634536726706651192),(1213,2892063),(1214,3088695),(1215,37782916774043986778587184),(1216,157786428866640),(1217,2892091),(1218,1139547611231617208),(1219,1121515068766748853),(1220,3579064711049407315990),(1221,129361814882671981649944602),(1222,9150666049830000328902),(1223,125358755668118),(1224,1026940026280861894),(1225,68916594069877852527411339),(1226,309521584070549424160954171448),(1227,8855419025868775497821),(1228,13892149319),(1229,10551947485560669921311),(1230,8855139778499468304443),(1231,13960339527),(1232,96722109052197495596605496),(1233,9298276025712023183453),(1234,1585329197751664657),(1235,1288079525166702606),(1236,123708951281809),(1237,282280554095039643588122443794),(1238,118209782210714),(1239,11437526296992653131814),(1240,11806479192865622130736),(1241,1135043461982617785),(1242,1020159311048953521966351392824),(1243,132506722082992),(1244,1288059732078305294),(1245,2629947),(1246,4611978784842518511658),(1247,515045625596097268704669745178),(1248,8154325639884241059904),(1249,136905372827824),(1250,1013416029231218712),(1251,15571108023),(1252,8338793078423386849334),(1253,1121523864993988761),(1254,2398346971950243561486),(1255,16174735529),(1256,1589839395187032124),(1257,4612172460519632535612),(1258,64684431147823790384267350),(1259,3514721),(1260,2892097),(1261,176478126571600),(1262,3579082725447916797974),(1263,3121473),(1264,37783396492986988710199325),(1265,3121499),(1266,3383643),(1267,8412728729037172129949),(1268,2842939),(1269,2580767),(1270,29319845686888028321480733),(1271,4612122915974116999197),(1272,76472970819354333076381890),(1273,118211460325578),(1274,9335079445721964413122),(1275,12282364074),(1277,8412728724089973891266),(1278,3383607),(1279,36574286156372784414244886),(1280,4464634531777360658488),(1281,2629943),(1282,2398324453952576495638),(1283,2810167),(1284,1292563883072208918),(1285,3449175),(1286,2810143),(1287,3247018808625449877526),(1288,3383639),(1289,3088727),(1290,1008905284121591904),(1291,1292563332980850710),(1292,11812577419),(1293,9150548936445525671993),(1294,12282380438),(1295,9150593984536427307062),(1296,2892119),(1297,1589819052812451862),(1298,819754099772031030),(1299,3416445),(1300,1121530462063755417),(1301,16107372568),(1302,9150593972441799458873),(1303,3579082729848245289008),(1305,102815008735371),(1306,14430003350),(1307,132504104698040),(1308,2580791),(1309,34758831188952051053969430),(1310,3416411),(1311,11812552873),(1312,41875225666765077449196669880588877850),(1313,1139547611231748312),(1314,1441187618577784849),(1315,1139543210836205744),(1316,1121529914053034197),(1317,16107421726),(1318,15570878647),(1319,1499306),(1320,13624598667),(1321,114363102322827),(1322,13825720350),(1323,1134992872366907451),(1324,8929061886975671803965),(1325,864793938631483456),(1326,1134992875118403645),(1327,1597606),(1328,8265123215508995563547),(1329,12550799499),(1330,16711983288),(1331,3209985700644520189978),(1332,8855446081008020537488),(1333,1135030266030686301),(1334,1080987070167130256),(1335,13960339591),(1336,9298244482376448442537),(1337,4612208486566060326968),(1338,37783211917445566571151389),(1339,2332704912893443004169322554957849),(1340,3039543),(1341,37783396497499936803749944),(1342,37783396497499936804012088),(1343,12482895930),(1344,2398346977999235465242),(1345,2028404386284037923462673126735878),(1346,2028404384168011861222355525255174),(1347,13872496542762679066649),(1348,9298275992726473170974),(1349,3088755),(1350,9150593954294085918775),(1351,66497856824778177679360139),(1352,1116998267818156087),(1353,13651153631026661179442),(1354,11437733493362508881970),(1355,7600761188634916823101),(1356,4464580488031405129753),(1357,102266461053066),(1358,1116976274834137143),(1359,2398346977999235399706),(1360,13825949754),(1361,6863008486290155315225),(1362,8892357580805304344770),(1363,10671570967),(1364,3121467),(1365,11806925119050203201584),(1366,1441218405574565936),(1367,1589837195895308344),(1368,1359915),(1369,352295),(1370,18136064262251954405949466),(1371,7084261359569871495198),(1372,1116999922856960055),(1373,2398346976349900914710),(1374,1548461),(1375,1392809),(1376,11585073225236054728730),(1377,1103514963975757970),(1378,1094493471136981199),(1379,132506990543049),(1380,127558517047335),(1381,132506722107441),(1382,120410483581067),(1383,1013416029633888280),(1384,9298248997517256466510),(1385,1085491220020134095),(1386,1693481561116835896),(1387,124255954870343),(1388,1396207697464320022),(1389,14020088508102268911676),(1390,9150449851754151936057),(1391,91819892490375),(1392,14430101706),(1393,8412728729038447247554),(1394,7084252354570109820987),(1395,8412710711340798935063),(1396,8855301946026721869968),(1397,8412728726839155589314),(1398,7084401006900703273116),(1399,12349530262),(1400,1085497267669557424),(1401,1116998273120706712),(1402,9298280542513911234761),(1403,13872496542762007986201),(1404,113643639274792352479641625),(1405,75264487681049130479779979),(1406,1085491219147604166),(1407,136905372442797),(1408,9298280542513307254996),(1409,16107913306),(1410,119310837670039),(1411,170978420654128),(1412,157786428899416),(1413,3579078226246335963158),(1414,1288077324264357913),(1415,828762948898070675),(1416,3394610777814538117142),(1417,1292566082363932698),(1418,26296350451642499535708185),(1419,1121520016703504534),(1420,1441220604597829661),(1421,136905372598448),(1422,188572754444368),(1423,3579064714900986707990),(1424,132505110650929),(1425,113647919311233919278841905),(1426,931027632500442595834974445593),(1427,104576031414278396255133725),(1428,9298244508218461757648),(1429,8412589094906788896914),(1430,3579064711049407315982),(1431,29319808829436374502596625),(1432,1288061931101593622),(1433,3579060201952221806617),(1434,118211594543254),(1435,12765709902292852490266),(1436,114363102093451),(1437,3579082731499056414794),(1438,3579082731499056414746),(1439,35063091961364546388115530),(1440,262466865186225991416331452422),(1442,1292563883072307222),(1443,2066283061724846440470),(1444,3247018808627060531226),(1445,132506319249577),(1446,4612172457769041363000),(1447,3579060207452397428761),(1448,68009973379528992255787142),(1449,14757908718808822603794),(1450,65289927304997658451706002),(1451,75264524164657480039145532),(1452,3579082725447916797966),(1453,190771777732688),(1454,1288077325875011610),(1456,2515308503280075497729613917339700),(1457,10588976081698453446681),(1458,136904366031017),(1459,16107815019),(1460,136904365760681),(1461,8560307181378587918530),(1462,15168299143),(1463,136905574195416),(1464,12765561280205473407007),(1465,4464634540575601393744),(1466,1121530461929537689),(1467,73752592536779443454320793),(1468,207262304403512),(1469,106114683740217),(1470,193528073035864),(1471,118761685926095),(1472,136905372827856),(1473,4464634531777360658457),(1474,1288072926217846801),(1475,1121530462130938039),(1476,8412670174545703395522),(1477,1121524412534620214),(1478,8043645193034236928064),(1479,72846488431799447537066040),(1480,7047012391),(1481,37782879880561336984756250),(1482,9298280541963283046608),(1483,1121529914053107925),(1484,37783396492986989851140125),(1485,1292583676697788442),(1486,114856845130850747745271857),(1487,309521584070553915114385768496),(1488,34758794281953104282992662),(1489,7600896314770914394139),(1490,277331515939597768003812868140),(1491,277330306792363168098576302114),(1492,86749319824808420141703193),(1493,10551947481162623213585),(1494,8117553796212875042955),(1495,12765709898993713274909),(1496,15167463463),(1497,972895731106177177),(1498,8929206035155875692742),(1499,277331515939561726010775109666),(1500,132506319397062),(1501,132506319511753),(1502,136904366022857),(1503,132506990485703),(1504,132506990485680),(1505,138554640179401),(1506,222104033484806),(1507,4464548965583463874585),(1508,15168250022),(1509,14020088509751536091179),(1510,1135043461982617789),(1511,1585335794821431325),(1512,132506989699153),(1513,118761685434503),(1514,1089990971021205705),(1515,1089990971088363721),(1516,10588994098295986184221),(1517,118761685508231),(1518,4612172460518827057181),(1519,8929061901822569136274),(1520,8929061901821495361671),(1521,1089973376687267975),(1522,9187505488733838868674),(1523,136904365957321),(1524,8560307183028392280258),(1525,9187505488733100589209),(1526,76171514204273961640632536),(1527,1121523865061171353),(1528,1441220604597854264),(1529,1441220604597854256),(1530,16711958697),(1531,3579060207452397232153),(1532,842273746773524627),(1533,1121523865061089449),(1534,37782510941183410327478320),(1535,75264524164657480039145531),(1536,138554640113865),(1537,1288059732078313497),(1538,1121530462130856089),(1539,1441220608355999797),(1540,106115422945453),(1541,127558517186767),(1542,1080947477815173175),(1544,14020088512500852293692),(1545,93696068076206599713513494),(1546,1288077325875011598),(1547,13892198475),(1548,1026942225639629000),(1550,1135039612819472587),(1551,1121528812796502221),(1552,623997044324460250020454170818),(1553,1094493471136538771),(1554,1085495067505270953),(1555,14430109903),(1556,1103514961828012178),(1557,1441249195926757435),(1558,87421510426771),(1559,138554640031945),(1560,708174245916458614943049252976),(1561,1666430276136091730),(1562,5050894460773731803735194545209366),(1563,1585333595798167632),(1564,1121528813534765263),(1565,13893189767),(1566,37783174906860530037088278),(1567,124258706972807),(1568,127557241716871),(1569,1089990971155439762),(1570,118761685901459),(1571,118211392790675),(1572,981898531844964490),(1573,1117024664151597254),(1574,34760233285634986286137366),(1575,136903694557337),(1576,8744783628215627874498),(1577,12618090910408166268950),(1578,12618090910408166268998),(1579,37783396492985339442855992),(1580,34759975017706601956188174),(1581,7969961822627082592394),(1582,27808651550416138681237526),(1583,27808651491857247890653210),(1584,123708951314577),(1585,1139547609419415733),(1586,27808651491856697866313753),(1587,2066283061724846432270),(1588,1950089428668301334),(1589,596757225045801650684908077250),(1590,136905372745926),(1591,9335137992516986142927),(1592,76171514217785310546690228),(1593,1121523863249158325),(1594,37783396492990288788676637),(1595,12765561280206010277917),(1596,16174817463),(1597,116009685147786),(1598,972895730904776839),(1599,113261912350774),(1600,13825916982),(1601,986399931039309878),(1602,4612122915974116933661),(1603,68008792684306785945231414),(1604,1116992773347090489),(1605,1441187618846277661),(1606,68311614263863674535338006),(1607,9297978754048064987190),(1608,14020088505352482938909),(1609,1441835),(1610,37782916774043986845720624),(1611,123615100291544634567647238),(1612,4611978784841981575194),(1613,122407096840658888262115334),(1614,68917073725758914401157277),(1615,29319808829428677921341469),(1616,1441187618846318617),(1617,130306088231117),(1618,13651153631026661310546),(1619,16107618358),(1620,3579078226249758760989),(1621,120410952949907),(1622,16174629009),(1623,120407194804371),(1624,13872514559911175979096),(1625,981904030141407378),(1626,11585037204685372932122),(1627,132506789372113),(1628,16174653610),(1629,1121528813064863938),(1630,132506252337354),(1631,2398346977998698528794),(1632,12483608714),(1633,121509995208909),(1634,8412710712440109203650),(1635,131957301805227),(1636,139099765039242),(1637,873796744135131270),(1638,986402129056063623),(1639,119860660584586),(1640,12483608731),(1641,8080619775119255486618),(1642,873791795997261958),(1643,106662426919046),(1644,1695939),(1645,8892339547161784156304),(1646,118211392921739),(1647,118211392962699),(1648,124259244040358),(1649,37783175050993312446734358),(1650,111829918476942290041921591),(1651,15369437304),(1652,12550774929),(1653,11437499272096421175334),(1654,15369691343),(1655,711652309847171095),(1656,128107534688406),(1657,13872514559911175979064),(1658,15532721526545035624504),(1659,963870386017198219),(1660,8855446076609772437648),(1661,136905372745894),(1662,11585118260682304167978),(1663,76472970819354332942098626),(1664,121510666264714),(1665,12550717595),(1666,12617969311018801094687),(1667,1121502422369714342),(1668,3209985700644520189966),(1669,96719895442927891903873054),(1670,1089970077414260850),(1671,125357279051953),(1672,68915929924028158407221394),(1673,1026919682899542184),(1674,34760196396652087829258266),(1675,56826413423925238221193362),(1676,810742502202261534),(1677,963876435344416913),(1678,864790096045736000),(1679,7084391996402309595200),(1680,1135039612819210412),(1681,1049442629576949929),(1682,102815008735379),(1683,102815008759955),(1684,16174653606),(1685,1017931177355690118),(1686,995415378779332754),(1687,10201194520),(1688,1441927),(1689,12282314887),(1691,72846340947976033335263408),(1692,8265123232005697019962),(1693,118208171556999),(1694,118209782366343),(1695,4612122917624928157722),(1696,1121530462130987175),(1697,842273747109200022),(1698,56826413423925238221193367),(1699,127556369473702),(1700,1085466478122352670),(1701,1008923428546789520),(1702,1515689),(1703,72846193360509896266252482),(1704,9335174027362191507637),(1705,34760011924705551143452694),(1706,9150548933144977547322),(1707,9150404799260976144438),(1708,118761685573767),(1709,1117024664621293736),(1710,1008923974476701785),(1711,1117015863091470423),(1712,716156463526002742),(1713,1080981022584717456),(1714,8080547694432385982598),(1715,1117015867252736089),(1716,1103483076057931942),(1717,1008923974476578905),(1718,8929233021562488823895),(1719,8929061902373466046630),(1720,13825671192),(1721,1908905),(1722,1135044011469701289),(1723,1121522216330772632),(1724,752181411381821518),(1726,34760196392146838867107869),(1727,1008925627905581208),(1728,74960522106096258035064984),(1729,871585959134056320822714048603),(1730,7600761199081552486428),(1731,130305752514731),(1732,86869069742110),(1733,16175112368),(1734,12282364073),(1735,68917073743777711762563266),(1736,1013415479945461788),(1737,1094475325906346131),(1738,11812429963),(1739,1117024664151195814),(1740,136905574195384),(1741,873798943695364234),(1742,828762948898177171),(1743,114852565094406981922807837),(1744,68915929865476964466376838),(1745,1116991675178483832),(1746,41875712444610679281744410470527524886),(1747,846824135148410040490903928854),(1748,7342241038884607229974),(1749,554657288743322279862050750486),(1750,1117025764602347686),(1751,9298249001915302977622),(1752,594278926709731764407953981584),(1753,1085495617194115249),(1754,8929309616845847191711),(1755,9150688575523980214422),(1756,6715326496793754263686),(1757,132504104665149),(1758,37783211917454912755327005),(1759,8892272009660182266008),(1760,128107064975527),(1761,128107064975536),(1762,8412584596256037666984),(1763,124806650757288),(1764,1117024664151318696),(1765,8412557571359201657000),(1766,1026919682631073959),(1767,9298249016208954138736),(1768,9150566931049000927325),(1769,7859263338288086687922),(1770,9150404784419448447030),(1771,136902151209129),(1772,9150548930945954291766),(1773,896317493198766215),(1774,16241967270),(1775,65591568229887283272237190),(1776,103367622207080622914215958),(1777,6936818046012461760659),(1778,7932924197298468274200),(1779,12349530290),(1780,114363102224523),(1781,8412557571909225906326),(1782,1121515067424563317),(1783,12953403561),(1784,1135044011536949417),(1785,9187577554575019221164),(1786,118209849516191),(1787,11437499272096421175318),(1788,98967590600810),(1789,1026919682631098536),(1790,927840490828922958),(1791,981870484633411611),(1793,11811512359),(1794,8265123242997524987979),(1795,123708011003928),(1796,12765583798204147130397),(1797,32342160285471893740576790),(1798,963853886832238615),(1799,139104396050625),(1800,10551947470167238500377),(1801,1085495067438088337),(1802,15034073184),(1803,711654509138894875),(1804,963870386016215063),(1805,102266393952391),(1806,119860592730202),(1807,6862891406993494630427),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,1441187618913443865),(1811,9187311814154826997899),(1812,12282306705),(1813,16711983320),(1814,96723363592932890121797680),(1815,1121530462130839705),(1816,1139547609419391129),(1817,29319808829440772280672285),(1818,12618469225971206258775),(1819,122408351372412926619615298),(1820,1855551770315939888),(1821,123315045737123898500644930),(1822,6863017558368784269427),(1823,9150404794861318774800),(1824,161630893957143),(1825,136355549823142),(1826,123617129618052973334986786),(1827,7896048723000072126550),(1830,213857696276486),(1831,1585335794821455952),(1832,8265136755452319170704),(1833,1121530462734844057),(1834,9298280541963551113387),(1835,9298239962829606625341),(1836,1085497267669303441),(1837,1085485170021507158),(1838,1950155399701684250),(1839,15975398314228970872870),(1840,1121528813467590832),(1841,8855419025868774957083),(1842,10670530583),(1843,123314123386407213708361757),(1844,48059413533649632317866039),(1845,8043708243427744768027),(1846,75264598474123358590607554),(1847,1396207697397170198),(1848,206716307021912),(1849,132505111486640),(1850,136905372663992),(1851,8043744286519219970071),(1852,1900739),(1853,11843201539279130247199),(1854,8928926755895965884507),(1855,20771215915288153484462613428554760226),(1856,6863008500583537827867),(1857,1139547609419653304),(1858,927827291252809756),(1859,6752197464743073595422),(1860,113643491624268673533354039),(1861,1080977168656080974),(1862,64684505060910222651138134),(1863,9150512902143969075257),(1864,74960116241692341310070841),(1865,1080962878159519856),(1866,111829881506892948957519927),(1867,1135026959979126877),(1868,1121529913448792245),(1869,1085487920612253835),(1870,136354139701368),(1871,12618550336945597931607),(1872,1139547611097333965),(1873,1026919682966642856),(1874,106113140604956),(1875,869262905857409130),(1876,1139543209829400749),(1877,9150512885652569923662),(1878,9150566947541339070491),(1879,1139547609419407541),(1880,72846488427326089177825432),(1881,12550799533),(1882,9298275991627162722397),(1883,9298239962829606887517),(1884,9298122867041077305433),(1885,8929075414271926919334),(1887,6789212565475876470904),(1888,34759975017706603835285526),(1889,66499000698579723998519450),(1890,1085481872761684135),(1891,75264044999738604926918859),(1892,118761685901462),(1893,1026940026482229455),(1894,1135039609061081257),(1895,138554639917225),(1896,1139540462862303349),(1897,10552519480646496935958),(1898,8855401009271242760281),(1900,1080972771884539985),(1901,47152719137436005583945787),(1902,7158160953350030549130),(1903,12618662935181008764995),(1904,1067478468093370536),(1905,1562782060006227994),(1907,8117553800061904306330),(1908,9150454359204419666040),(1909,8929093430319905046642),(1910,188030850195478),(1911,963853891262038105),(1912,133605897994423),(1913,9298167937122211668057),(1914,1585335794821455960),(1915,11585118260681968443421),(1917,138554572914812),(1918,12953510057),(1919,16644964472),(1921,74961665921321318558793817),(1922,9150666047630171045977),(1923,9150593984536695742522),(1924,9150566911255912357917),(1925,139103254085722),(1926,12483379239),(1927,981871590654828571),(1928,7342241038334381252633),(1929,1026923531794284710),(1930,13624541323),(1931,8929174493463661822102),(1932,34760196392146838866862102),(1933,113809252499590),(1934,63475689917244338323857497),(1935,9150427321111833264248),(1936,133053457334386),(1937,72845492303143909704466573),(1938,72846193301955953345216706),(1939,1392689),(1940,8117553796213210980506),(1941,14698201226),(1942,14698340487),(1943,7969961827574884679814),(1944,19647258443765338347905050),(1945,102266863435911),(1946,1026926829993525387),(1947,13960339651),(1948,14497276099),(1949,16175112400),(1951,8966167077297705115798),(1952,564568668072129022462250311874),(1953,1089995367121346729),(1954,68917073739274662092333259),(1955,118211594543127),(1956,13909362977973501091862),(1957,596758433233301073673889185817),(1958,940910601038799641240698101818),(1960,1121522214183026840),(1961,75264524619587021289668802),(1962,11437733490063571353655),(1963,616566985683652374254644019352),(1965,8855279415932480438384),(1966,981898531912073354),(1967,1080980472493310064),(1969,113262583439424),(1970,13825998912),(1972,113259496685702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577737,get4 s2577737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c3488ded0379 0x4fc4558f4d0bb6 0x1d844f286e50f5e 0x22c44028111164e) (w 0x20a4450889d1152 0x1a1c29980ad00b2 0x279a02cc67f00a2 0x2b62c38f3b1786)) (q (w 0x25fa09fc0590cfe 0x22dc3f482330582 0x220474588ff0f8e 0x5d40bc853307ca) (w 0x50e09f805902f6 0x3bea0cac11d0a41 0x4fe33f813f0286 0x2a820a1c5f71139))) (q (q (w 0x65209fc687027e 0x24da23cc9690eba 0x32747af84d58be6 0x8cc168897e8b47) (w 0x1f1c48188b70fd2 0x1782318ce8b11fe 0x230c4a689490642 0x289c38e8865126a)) (q (w 0x1b7436d837707ae 0x17864b484791622 0x1f443e2832115b5 0x1b943d78b850f9e) (w 0x11ac0ca876113ca 0x4742f080b109a2 0x19022f0c6311606 0xc84119897f0572)))) (q (q (q (w 0x23fc47a87c7116e 0x8cc71646319d16 0x1c7446189490f9e 0x25a458886db07ae) (w 0x13441e280b10572 0x19dc0588cf0878b 0xf14235862708f2 0x17843188b030cfe)) (q (w 0x5e452585a3075e 0x14cc2c3817b02ea 0x2b409f85690aca 0x3bec33f805100b2) (w 0x2a8402c867f015a 0x2ffc48140518d0e 0x22dc3f48321178e 0x166028853311ee))) (q (q (w 0x1fd4056c321178d 0x4fe49588c3129a 0x3cec1e2cb950bee 0x5840ae80590a66) (w 0x159633f80510ae6 0x15942b4cd4b0c51 0x19fc028857302be 0x1ebc5ce89b08acb)) (q (w 0x253a2d1c3210e3a 0x15943a345e18bee 0x17545b845658cfe 0x3a3c2d18a9f13ca) (w 0xc8447a811d11fa 0x18a679d8533172a 0x22da318c0d71e7d 0x168a314c8310c52))))) (q (q (q (q (w 0x4741618b850db6 0x2234461894d0f9e 0x247a2d1c5f7107a 0x168e2d186418bee) (w 0x1a960018d591981 0x18c43148b950b45 0x19fc2998f3b1652 0x168e0288565031a)) (q (w 0x6f2375cb951b49 0x13444408627170e 0x1fa437580b1016a 0x14434388f71062) (w 0x189e33f8f3b0aca 0x1fbc7028c65106d 0x1f3a375c8871256 0x1b942fb883d1756))) (q (q (w 0x190437587bb0ee2 0x5cc313840d037a 0x15942b985330b46 0x103633f80510ad2) (w 0x20ac42180ad0fb5 0x10343a34569906e 0x5c41e2440d8cfe 0x18a420685730a66)) (q (w 0x19fc79d80510aca 0x23dc23b88f4878b 0x382c23b892a8b47 0x2c452a85a30c82) (w 0x10142b884a709a2 0x159429983c5085a 0x15a21e2c0510cfe 0x2ca43188533172a)))) (q (q (q (w 0x1fb22b4c67f1e76 0x246449288bb015a 0x3cfc09f80b11c16 0x14cc02c8b950c62) (w 0x19fc79d8b290c62 0x1442b283c50ad2 0x4fc2fb8058815b 0x12cc26880d716de)) (q (w 0x2b42028571094e 0x14433f8533078a 0x15c412387aa80b3 0x13442c084a7085a) (w 0x2c444f280b10ece 0x241449383d716e2 0x1644998845129e 0x14cc2b2840d02ee))) (q (q (w 0x14633f80510ae6 0x23f202cc5f31259 0x144056c3e516ce 0x1443438aa080a3) (w 0x279451385ce80a3 0x2a7c5f8871d0e3e 0x1fa44f382d11cd6 0x13ec27b83211206)) (q (w 0x23ec47a88b709f2 0x14cc47b88fd120a 0xf162c28050827f 0x19fc02885f7027d) (w 0x4fc2c2892a827f 0x164495413f80a2 0x44c1948c5e881b 0x15ca1ebc3d70967)))))) (q (q (q (q (q (w 0x4fc33f83c502c2 0x1f34150876089ef 0x20dc0bb8b71023a 0x246447b892b1c0a) (w 0x19fc29983c50ae6 0x22da09fc4f7027e 0x135c48288f517fa 0x230a150c2290cfe)) (q (w 0x1c945f983c58bee 0x135c299857f0ee2 0xc8c11482a10bc2 0x12b42bc8571080a) (w 0x2b433f813f00a2 0x101412283228543 0x19fc09f85790ae2 0x2b41508051095a))) (q (q (w 0x3232028c6871542 0x17dc470413f858e 0x258a028c051119e 0x2dba150ce25016a) (w 0x387448f44f78c9e 0x101620287aa8acb 0x54a2b4c3211189 0x5743f745719412)) (q (w 0x168e16586b08b0b 0x23122e7ce170611 0x32241b145e1933a 0x18a654b89048c4f) (w 0x16ca318c1ab1d99 0xbe21d5c3ab038e 0x7d40cd464182e6 0x1c5e05a8a048dd7)))) (q (q (q (w 0x1e0a3bac16d0f9d 0x8a4502472b8e56 0x1eae56889028f07 0x240c3dec5f71299) (w 0x367c55487888f87 0x106c2098b588f13 0x55420b85808837 0x1d844f286e50ece)) (q (w 0x87a20dc41b0a46 0x1c341b182a70452 0x3740cd421f8e4a 0x2a023e3c2b71a7a) (w 0x2bbc15b82b904a2 0x17a4638485f838a 0x258e4e18d990b72 0x21024c3c2e7130d))) (q (q (w 0x1d4c261499d982a 0x386435e882693f3 0x28261328ebe8d7b 0x28c6636837b1ea5) (w 0x376a259c5430965 0x44c62f4a818056 0x283650684c4952f 0xbb617682e71a25)) (q (w 0x2a7e0a989691c3d 0x27ca554c05f02ad 0xa543304ad187be 0xbca593cb6f1cea) (w 0x76c6a34b43852a 0x115c75041db8b72 0x269c4b08bf096b3 0xb646b4867a96bf))))) (q (q (q (q (w 0x1c7436d8b3096cf 0x7241d48ddc970f 0x322c4b081548393 0xf8c3ac4b9d821e) (w 0x31f25d5c42714de 0x170c3734c0f81ca 0x27b22e1c67d0cf6 0x1bc12746e78a76)) (q (w 0x1ae035824e9837 0x55210dc21b029d 0x7843cb4c5f821e 0x319612387d28f2f) (w 0x31c616c8d691b31 0x31f6001800b01d1 0x20624d80810e51 0x126e25080750e51))) (q (q (w 0x2dba250c4891669 0x85c58d47298ca6 0x1d40a94cf19702 0x1d6203ac0b301ee) (w 0x343269ac0cd018e 0x2242175c2eb05ca 0xb5c6864d598586 0x72e0e588729ad3)) (q (w 0x22ea439c5390a39 0x3c8c0274d7b98a6 0x284c57b4d9f884e 0x130a57bcde10c6e) (w 0x150c6c84da59422 0x16ca6c8c539117a 0x340c0ad4ddb838a 0x37860158cce9a07)))) (q (q (q (w 0x21426f6c06f08d1 0x299a700c0e101b6 0x299a702c257021e 0x281c2614e0b84ae) (w 0x387e3a98c549c33 0x210a724c4730a49 0x1d7429245758aea 0x392e0ba87fc8ebb)) (q (w 0x368600680071b41 0x3322745c6530ced 0x33fc2144cc99bd2 0xba46fd4cff9e6e) (w 0x1d8c2a742f185e2 0x37a4027454f89ca 0x3a861f18b390ec7 0x21ea75ec5b91cf1))) (q (q (w 0x2b7275fc7e30172 0x95c55a4add9912 0x3b5e79c88d29d9b 0x3b965c085a108b9) (w 0x16e477cce7916d5 0x290c2c88b649df7 0x1d744d34f018b8a 0x1ca47724f23823a)) (q (w 0x8ec4e14ee596de 0x37f479ec5e91e6f 0x3cfe5b786551e02 0x1c2f38be710c5) (w 0x2e046e38011001a 0x195479f8aa519e2 0x16e473c8f010b42 0x1482003cb6f0e52))))))) (q (q (q (q (q (q (w 0x1e9440945a188e6 0x2282394c8bd1146 0xa82431ced3153e 0x22f444387ef14c2) (w 0x3cfe29d88349da7 0x16aa7a6c0031eb9 0x22da5b5cb6b0782 0x1cf40f74f4f9d1e)) (q (w 0x10c1f7873d87ba 0xc240ca852503fa 0x1e4c35f875f061a 0x65608e86230f2a) (w 0x184a0fec1111805 0xcf47464f5388aa 0x3d662de86149d1b 0x54a639c29118e5))) (q (q (w 0xb9c74c4f618212 0x19dc5a1867c9d33 0x3d9e34180209687 0x109c21483df1711) (w 0x14ec2914b89889e 0x3db60e382269ed7 0x3dbe3b68e5b0a79 0x27d42b185bb1a6d)) (q (w 0x2e9e0ea8ba69ee3 0xc5c419813513a9 0x22e4114821d0e2e 0x31cc17382891a42) (w 0x3dba4eac1b90362 0x1faa72dce5b1d66 0x19e472d82e913aa 0x16e42d685ab0056)))) (q (q (q (w 0xa5472d47eb922a 0x396e60e842693ab 0x39d45f484af154a 0x234c01087eb13aa) (w 0x16e47b3890d1106 0x1fae31f8911122a 0xc5c6a382511529 0x3db43358e470b6a)) (q (w 0x1c8474689fd12da 0x27841b1880f0e3a 0x90412288b91436 0x1a2448382230452) (w 0x18fc488888311a6 0x203e48b86650042 0x25b433585b51a8d 0x22e450d83630e42))) (q (q (w 0x841148245043a 0x199431f891111a6 0x333c2d382249107 0x34840fa868911a7) (w 0x840f8863f1222 0x18fc2fb88f28c7f 0x36bc487880f1106 0x16447b389130fd6)) (q (w 0x8a42da89708c7f 0x12e23f5c6130c1a 0x1a1c31f480f8ae6 0x1cbc38040218042) (w 0x1a5c2e585228c7f 0x1cbe5578bce8e03 0x220e0c0816f0d79 0x22ea172c2e5146d))))) (q (q (q (q (w 0x137439948f39342 0x1e7c592490789b2 0x2bac569490d8e3a 0x160c5108c52922f) (w 0xc7c798497189c2 0x27560898f6a9343 0x5c10082871509 0xd8c03a80f703a6)) (q (w 0x168a0e9c15701f2 0xd841af822b045e 0x10e421e885a8403 0x10a41e18c18845f) (w 0x31544904287884e 0x168e33f868112a2 0x1d9250dc3a10851 0x89a54ac1270256))) (q (q (w 0x7147894b2583ea 0xadc49d8aef04c2 0x74c1af4daf838a 0xab449d8f1283a7) (w 0x1a1c6d64e479b5e 0x391c0d68daf055a 0xb641708e929b5b 0x6c47234dad9b5a)) (q (w 0x7046e54dad9b5a 0x7c449d82250562 0x293c6d686870b22 0x3943b24dad838a) (w 0x11cc5b140dd81ba 0x253c2a1881881cb 0x130c73b883496c7 0xb0c44b4daf98aa)))) (q (q (q (w 0x354c45d4e47915e 0x23ce47988a09d1b 0x22aa4cec99d1121 0x3c52789c921023a) (w 0x309c6058ae10c16 0x289c5e583069e63 0xdbc5164bcb8e22 0x2f640fe4f678572)) (q (w 0x3dae4f58ef697b3 0x28fa7b7c2571c46 0x281c6fb4f738482 0x2e47bbc4c31eeb) (w 0x25c27bdc4e71ef3 0x228c3f088ad0172 0x160c5554f7d9142 0x1c2c4fe89d70e3a))) (q (q (w 0x12467b815a9557 0x131424c847a9eff 0x107426144998986 0x3e0e4c789129f03) (w 0x39d27c2c31b0345 0xb0c3fc895717d6 0x23a449f82b90582 0x2c40618f829f0f)) (q (w 0x17cc4a54f89927e 0x3e3651084c09f17 0x30526b0c2c31ac1 0xc8a7c7c0c3141a) (w 0x8ec077432392ba 0x3e4e18982269f23 0x143e1b089df0a1d 0x22e2157c2af1f25)))))) (q (q (q (q (q (w 0x2fac07449df9af6 0x16245344d7b97ca 0x3b544964f958852 0x3e6625484929f2f) (w 0x3e6e4628e5706c1 0x3e766218f990cf5 0x24b2741c5031d05 0x338221bc433086e)) (q (w 0xb846f54f9f8b22 0x986157826101de 0x24826f5c2451b15 0x275c4d24fa18ea2) (w 0x6cc7368cf09f47 0xb643278d989cdb 0x3e9e75e88e49f4b 0x13847d4c0b90985))) (q (q (w 0x7c4176836e9f57 0x24627d6c2231b8a 0x1a246674faf8d12 0x3ece18882229f63) (w 0x72450e80910335 0x7260ad8cd9149e 0x293a7dacabd062d 0x377c7ca4fb78092)) (q (w 0xb745774ddf8202 0x8dc01d4fb9837a 0x2d9c5828ddc9f77 0x8f4688cd111412) (w 0x233c16e8a650cca 0x3ef60de8d07011a 0x10cc23b868511e9 0x5840bd883111ee)))) (q (q (q (w 0x2274482835502ee 0xdbc3ab8ebb0cfe 0xb747dd81c51f7a 0xd567dc80b1037a) (w 0x36c2219cd8d1a25 0x66c6ef8de902de 0x89c7ca8029074a 0x19e41e58a5f0202)) (q (w 0x35bc0468b67051e 0x6f416e81c51a0e 0x7146834d6f8486 0x8f411b8d6f1412) (w 0x19947dc83550076 0x10a211ec1bd05ba 0x3e521aac42b07fa 0x5bc41f43fd8b4e))) (q (q (w 0x206c49688ab1662 0x35be7b58b309413 0x379a11ecc790479 0xb745328c0904c2) (w 0xad211ec23d037a 0xb746838261855e 0x30265528428855f 0x31e61d28b7f08fe)) (q (w 0x15fa0cec0ff0339 0x9841584d8d89be 0x36c62e2861484c3 0xf926efc59f1dc1) (w 0x34c74343e58822 0x286e2258a1a9d0f 0x32e2587c2d7161d 0x3af47364ee183e6))))) (q (q (q (q (w 0x316e79c8c5a9cdb 0x3a2a1ebc54307ad 0x1a0c0ed45038a06 0x3a2e75e8ee483b7) (w 0x2ca2191cd8b0645 0x39e45f44b299e76 0x2dae73c8b6a97d3 0x1bda6d0c1b71b41)) (q (w 0xdfc2e146f78326 0x2e9e2ca8ba68b87 0x202772c2c71ef5 0x12ec6d7408186ee) (w 0x3cee120853c9b5f 0x32ea23ac37708e9 0x3af40ed4cbb9d7a 0x258e0d8896283b7))) (q (q (w 0x8263cc00f18f1 0x16e46904f6b96ba 0x3e56066815a9ef7 0x209a7dcc4df12ed) (w 0x743814ab7956e 0x8a41124fbb8072 0x257c62884269f7b 0x18ae31584cc98a3)) (q (w 0x210a7dfc1131025 0x33027e0c8351216 0xabe0de81c5055e 0x34422edc5db17b9) (w 0xad401d8efd046e 0x339c11e84111a0e 0x3c0de82dd0cca 0x6f60e282af0016)))) (q (q (q (w 0x3dea11ec2291a41 0x35ec2e142af95fe 0x1fb216ec00b001e 0x16042708eb90a72) (w 0x3bd22e1c4bb0b06 0x20942904aff955e 0xd940f18a3e904b 0x23d408e889c947f)) (q (w 0x2adc42148319062 0x344672388789a0f 0x223c46282c312a5 0x11841e084649c8f) (w 0xdec30786150bce 0x3bf61618bf09d73 0x53a7bdc5391209 0x32c04b4f619ec2))) (q (q (w 0x201419888b09f87 0x3dec47a4fc594ae 0x3e461208f909ef7 0x37a264ac3211929) (w 0x4cc4284fc788a2 0x2b746344fc9826e 0x31e42c08be50ee2 0x22ec2c881b90a72)) (q (w 0x1341f18f31044e 0x36c570887b10a2 0x22d406880e1135a 0x31a60ad80b11182) (w 0x2a40ae8101101d 0x231c6d08cf70ca2 0x11ac2398abf149e 0xfa428e8ee1009a)))))))) (q (q (q (q (q (q (q (w 0x145c45c88c107a2 0x231c52488c88ca3 0x130c23984d709be 0x1944215839b098a) (w 0x16043b38a1113ca 0x2c434685790a72 0x3fc73a46519172 0x138426f87e31192)) (q (w 0x3c34153480f89ae 0x214263ccadd0d12 0x31e27cacf95195e 0x366c43d8f951976) (w 0xe6c386842b07c6 0x203c2c18b1f0ee2 0x31a445c86511176 0x17cc4628aa5088e))) (q (q (w 0x230445a815b0162 0x2b7c7954651885a 0x4e46668cc0901f 0x3b1c569480f901e) (w 0x11442a888c9084e 0x17cc5e588c50c6e 0x95c19482a90e0e 0x1a1434088c71196)) (q (w 0x230445a8163100e 0x3f24461815b0162 0x27e256fc89710f6 0xaa4214870b0736) (w 0x231c46582570ca2 0x56c05886850d02 0x225c56f88bd09c2 0x22e479581b90d12)))) (q (q (q (w 0x32ac3f188c310f6 0x3f244288f9501b2 0x27e609b880f901e 0x114456fc5f31189) (w 0x230c4658651117a 0x27e44078acd0d02 0xaa450384c4901f 0x38245c68b5a93f3)) (q (w 0x5740b48807117a 0x22e423989f91d7e 0x6e42d385a91816 0x109c113839b085a) (w 0x21ec12b88bb0856 0x94450e4acd918e 0x2e362c6862316b7 0x31aa634c10102b5))) (q (q (w 0x82635c4ad12ba 0x36c2016c02d037a 0x7ec37b4c798482 0xc24183803f1957) (w 0x1f6c16888429977 0x36c60718de4999b 0x302224fc3b7093d 0x8fc68c439f873e)) (q (w 0xca43a142398472 0x14cc3ff8e17047f 0x20bc41d858b193a 0x1a7c59447439052) (w 0x342c4154c098c1a 0x31ac5fd8d189bcb 0x292c7d285b91cda 0x2fb25fdc82f1076))))) (q (q (q (q (w 0x292c5f6c5b918d6 0x20ec41789f517f6 0x1f6c1688de497f7 0x35c5774ec79056) (w 0x163c31f825a9f2b 0x147430e807f0ba2 0x11cc7e08b990a42 0x20ca03fc843106a)) (q (w 0xae4165807f1f2a 0x1ebc3dc89e5053e 0x20ac19888431822 0x1c94763835f037a) (w 0xcc45448c110f6e 0x21143ff81bd1056 0x9946a4407f9086 0x292c15c803b1bce))) (q (q (w 0x279c5fd807f1082 0x20ec4178ae313ea 0x2a5c414425b8a66 0x1a5c2e585cd0d0e) (w 0x96c6f2871f144e 0x2fec03f8841107a 0x14cc0de882b0662 0x27d44228ae3106a)) (q (w 0x20ec41789e70ffe 0x2794513874280ff 0x1a1c26b825b8e1e 0xd745c7871d0e3e) (w 0x20d420584050452 0xcc4525845115c6 0x279c4fa88450ffe 0x1c7a165c83b105e)))) (q (q (q (w 0x2c64343871d04b6 0x341c1658399095a 0x20d42288b951086 0x27d442289e70ffe) (w 0x1fc41e83591496 0x295441d882f15c6 0x29541228dc284b7 0x27d452a84511652)) (q (w 0x96c415883b105e 0x27a4560425b9496 0x102e12b87888597 0x16d412285870c29) (w 0x2a241af866b1056 0x1ed44b687b70e4a 0x210c29988411822 0x2114525825b17da))) (q (q (w 0x12b641d882f13ea 0x209c68382c7159d 0x176453e463f9086 0x1d0e30a86130b6a) (w 0x1d0a3c4c47310a5 0xcc44158587048a 0x210c544863f095a 0x96c4208a4b17da)) (q (w 0x27d4422853300fe 0x20ec41789e70ffe 0x96e1718e5280ff 0x10a2256c4510851) (w 0xae453b444b8896 0x21fc44d87e71dae 0x3abc3418e3118c6 0x6dc405867f0eb2)))))) (q (q (q (q (q (w 0x24007801311ae 0x14cc2b5855513ea 0x93c0bc834c8b0f 0x1a9c1b382910d06) (w 0x93a1a6c1e30ce6 0x16740db84591a1e 0x318c741858b03c6 0x78c2ce8587069a)) (q (w 0x2b20dbc5bf0b72 0x356a1a6c58b088a 0x6cc0d583c90dfa 0x189c35e814086cf) (w 0x2b3444b414195ba 0x3d82222c1690c4e 0x218a22cc1850d7a 0x11640ba81070162))) (q (q (w 0x22ac2f988a888b3 0x2234556894c8b0f 0x1e94462463f9186 0x18fc2f9881b1c8e) (w 0x1e2c38e814102ea 0x292c22c86df0db6 0x139c2d141418b0e 0x1fd222cc7f712a6)) (q (w 0x3e2c446894d1dca 0x1c7450884590be6 0x161c0a08169088a 0x6e401082f5005e) (w 0x8dc7b6839b0842 0x12dc4c685ad16fe 0xe3c2548d630a06 0x6cc0d581b10452)))) (q (q (q (w 0x1a04341820b042a 0xd9c037867f0b22 0x85c353858b069a 0x27ec05641418426) (w 0x271c2c581b30282 0x1644353834d06ce 0x84c10b858b0cfe 0x336423341418476)) (q (w 0xe1c1c48e790c16 0x5062c5806f0282 0x6cc1cc85f311c1 0x159c10b8e8b1ebe) (w 0xd362df81410ac6 0x1a6a1b3c6831151 0x2f5a1a6c141069a 0x6cc79c89f50aaa))) (q (q (w 0x1faa0a0c67f0282 0x17dc40c44458586 0x44470b880488b3 0x54a233cdff1142) (w 0x116440645559736 0x203418f88b68ac7 0x168e2868e748acf 0x3d62339c4e71219)) (q (w 0x2dec560424d849a 0x1e2c36e87111bee 0x17dc6fc469b8dbe 0x202e74088848dfb) (w 0x1f6a46bc5f70f9d 0x17aa4f4c84309ce 0x1c6419982c30ba6 0x73435c86e90f36))))) (q (q (q (q (w 0x37dc154828103d6 0x1e3c3c585cf061a 0x218c36e86df0e22 0x20443468801102a) (w 0x20643ff868108ce 0x201433f881d04ae 0xcce07580968503 0xd7c2c0849f0afd)) (q (w 0x1b5438e876706c2 0x173e18f86dd0db6 0x1ba60b0816b1b09 0x2bd238cc2451635) (w 0x7c465c479b8c32 0x270c2038b1a9003 0x221c5338836902b 0x29f61dd849a94ef))) (q (q (w 0x35606580d510a1 0xf32566cb3902b5 0x17cc46141e783ce 0x47429243cd918a) (w 0x2bd616b8ea2959f 0x1f5a594c4df0979 0x242e3e587d51216 0x333c0148f93056d)) (q (w 0x2dee34480030386 0xad415b81e51b95 0x1a1c2c842b78b3a 0xc5bd8cc0972b) (w 0x2c343fb41c38386 0x25a25ccc83f1e26 0x2f825cdcbf112c2 0xc7994be1800a)))) (q (q (q (w 0x2e0e6ae8b8297f7 0x2ce41f080550ec5 0x1d8e387830680ab 0x2032574c1ad15d1) (w 0x7946cb4b398bee 0x137c3004d498b5a 0x284439289b49abb 0x17cc40c49b58eaa)) (q (w 0x1ba637489789ac7 0x17f62fe860313a5 0x356a4e9c9d917e1 0x302c6138d731e62) (w 0x1f3c11988c29b0b 0xf043158bba9bcb 0x2dbc521886f0732 0x362c40a8be51492))) (q (q (w 0x33ea1e0c5b91d7a 0x10a2315cdcd1b8e 0x290e1d28c0b0c16 0x1426ffc3550731) (w 0x25745624e17984e 0x1460288e17154a 0x17162e28c250cf9 0x2b161d28ced1bfd)) (q (w 0x2f7a612ce091031 0x34ac00280291a86 0x2f8a6a1c5911bba 0x376c69580291a06) (w 0x32245cf4be3838a 0x7d45274b9f9126 0x366e0e28a5f1b36 0x37126ffc1691aa9))))))) (q (q (q (q (q (q (w 0x8341114e1786d6 0x394e4008d209c63 0x362c70b82e51a25 0x88c1888a369cf3) (w 0x20047298e7903ca 0x13b457f41e58d1a 0x1f0c679885895ff 0x1a346c1876b12da)) (q (w 0x8426b8c4499e7 0x1fe431b8fb912ee 0x333a6c1c53915fe 0x1a1c6794e79874a) (w 0x3b3c70b8a370572 0x298c4698e150d1a 0x145c72985b51b16 0xbb20f2c1e50d1a))) (q (q (w 0x385c1118a3703e2 0x1a346c581e51aea 0x1b7c67a892e83cb 0x24c45308c030d0e) (w 0x298641b88870fde 0x1cbc6c185f71d55 0x2bfc3fa87d90fba 0x135c62287c299e7)) (q (w 0x2d42398b0b0042 0x210c3b7895717b2 0x33cc3fd8893103e 0xbb4698868714c2) (w 0x5dc2da8d8b037a 0x7940be8a6302d6 0x1a3428b8e530572 0x35cc70b41e59d66)))) (q (q (q (w 0x1a3472981e5146e 0x2a643f041e59b16 0x2f6655e8a3694c3 0x370a622ce5d0ee1) (w 0x36147bf4cf3885a 0x370c11188d3196e 0x33d6163872e996f 0x36540a780450445)) (q (w 0x10fc2ed8e9c9b07 0x2494649824512a6 0x584498881f0226 0x324e4a688af02de) (w 0x210c649816b0fa9 0x394e2f989529927 0x2c41b08a030551 0x3976113815b0372))) (q (q (w 0x8a472e8a4f1125 0x324c46482231086 0xc0c182810903d2 0x1741a34303915e) (w 0x2542182c15702a6 0x3e2444843478be6 0x1b6c0a980b1143a 0xd842fa871d1202)) (q (w 0x4c43ac4c93918e 0x3a0626f8bce9cbb 0x255a745c3a90eb1 0xb1c5a24e9d858e) (w 0x25625a2c0b51806 0x1a407c4c038d02 0x3abe1988f2080d3 0x244a759c1751039))))) (q (q (q (q (w 0x13b43004ec79d92 0x3bd41cd8a229e67 0x1a247908923199e 0x35b405888591447) (w 0x34d42bc80e11226 0x8941348cda9e43 0x35b40588a2299b7 0x15e469a80db1226)) (q (w 0x288e42c8f210eb2 0x40469ace7512ad 0x33dc46382b90586 0x22447988245054e) (w 0x1dc46cd89510e1a 0x25644918ef50be6 0x1a0c34485911296 0x21641118b250372))) (q (q (w 0x34d2790c1f50162 0x244c67b84df01fe 0x17cc6cd89511e62 0x3c844a5859109ae) (w 0x3c2511c8591446 0x17cc52789511486 0x88c69ac94b0b22 0x288c0fa800b0006)) (q (w 0xd844634a2390b2 0xb0c10f87709b37 0x32448988911b1a 0x255c5e387f90196) (w 0x248c463853916ae 0x1a2418c8eeb12b2 0x3dcc04583170d06 0x3db44a887591996)))) (q (q (q (w 0x252c05888e90be6 0x79612281e4843f 0x2844261839b199d 0x2f1e26f8d8d0ece) (w 0x33ec775c21d1a41 0x244c5e389570b72 0x1a244918e790a72 0x17cc4a8868312b2)) (q (w 0x252c2c880b110b2 0x87e511821f03e2 0x1aac2d7860b12a1 0x252c2c888590be6) (w 0x117e22f80270052 0x2544521816919ed 0x17cc1118d35149e 0x164410f892f10b2))) (q (q (w 0x288e0fa800b1296 0x34d621385a71839 0x16e46c781010a29 0xfa460e839307fe) (w 0x25442288bc3084e 0x24fc42c85f31cf2 0x252c10f892f11d2 0x87e34486831446)) (q (w 0x239c0ab8fbb02a5 0x87e22f821e9447 0x2542790c2c7054d 0x252c68685f31e76) (w 0x8ec6864f5983e2 0x252c2f989511e76 0x24bc2a685809ebf 0x105c02f87d302fe)))))) (q (q (q (q (q (w 0x388c7c487f91202 0x1b8c4eb8b3118be 0x71418588910e2a 0xca4111822503d2) (w 0x256440e8841021e 0x31944a84f61915a 0x9444808c93170a 0x2cc418488911f12)) (q (w 0x7a436d870f149e 0xd641b08c990e3a 0x2406114810f0652 0x914632cf8b12a1) (w 0x3d8448088c71927 0x22b440e884112b2 0x179437d87869203 0xd402985cd03de))) (q (q (w 0x7be0a5869703fe 0x114437dcd350851 0x20744ac854d125e 0x1b5451381ee8f0f) (w 0x88c11483610e3e 0x2bc44974d3583d2 0x1a5c03385d90b02 0x1b5c4eb87af0296)) (q (w 0x268438a870f0452 0x25441948d350616 0x109c6c38f5280cf 0x2686656824708aa) (w 0x244c16184df13dd 0x63c5ff80d112ae 0x2bc61ac881d125e 0x34d62288dc30df1)))) (q (q (q (w 0x2bc40b487f90f06 0x56c05881c51122 0x26843e980670212 0x22b440e81b90f0e) (w 0x19e4a8890112b2 0x24bc216854d13d9 0x8a46608fc71bd2 0x22b40338225044e)) (q (w 0x19e4a8881d12b2 0x1c344e18e9d054d 0x16045ee87710bb2 0x3b1421449a192b2) (w 0x2c405c8f8295e3 0x24fc578842d1342 0x8940dc81bd1122 0x24bc3fc8787048a))) (q (q (w 0x9140b78167044a 0x20744568067118e 0x366a033c9511202 0x1cf2480c229048a) (w 0x148c0ff803500a6 0x1c4451e814b0616 0x3e2c03340358daa 0x19e2738fa880a7)) (q (w 0xa720ffc05310b1 0x1a3c2bf473d85d2 0x5ec4978a8709da 0xbb417589570ff2) (w 0x20740de8a371122 0xc641908329118e 0x1c444b687670616 0x24fc36e86df0db6))))) (q (q (q (q (w 0xbfc0bd81fe85d7 0x2cc54249a18d1a 0x3284115801b00b6 0x1fe43e9815502a6) (w 0x58c0ba81791082 0x24f4473886d03fe 0x20544ab40b385fe 0xec4488f870586)) (q (w 0xd7c0e880b2950b 0x1c5438786e30e3a 0x231c64c83210616 0x54a059c68d1342) (w 0x58442049a19f12 0x270c17c4d9b9342 0x6c41a181730422 0xbac6cd4dc3837a))) (q (q (w 0x89411181bf1b86 0x324c0de889110b2 0xbfc0ff8f8b12a2 0x35644ab42eb8d1a) (w 0x324e10889c3038a 0x3a8444884471f0d 0x35660fb81c5008a 0xfb410285cb176d)) (q (w 0x14e414285810d2e 0x2ede1af81d1166e 0x324c5db8d591245 0x8941118c650bf2) (w 0x275c38e87af06be 0xc2c38a870f0ebe 0x231c64c83210452 0x2cc497885905d6)))) (q (q (q (w 0xd7a059c2ff10da 0x3444c742eb950a 0x137c27689130ff2 0x2104578842d0b06) (w 0x24fc42c89a1044a 0x6f444889d70dc6 0x231c34e8957150b 0x361c21342eb85d6)) (q (w 0x216422882230c26 0x1c7448082eb125e 0xbfc18587150e1e 0x2162175c0b312b2) (w 0x370442c4bb79a6a 0x3cba649c615044a 0x137c698891319ba 0x1044003822312ae))) (q (q (w 0x216464cc4d711d2 0x24bc649842d0b06 0x244a5dbc9d7176e 0x263c3fc8cdd8172) (w 0x210415380b102ba 0x71444889a11f0e 0x216422382250372 0x3cba6acc93f1926)) (q (w 0x1fe448980a71b06 0x1c4ab84ed09be 0x24bc2b6858309ae 0x11442268aa51a62) (w 0x10b44a588590bee 0x324c053c8e9127e 0x1c2c6ac86db0ece 0x2ede18c8a59176e))))))))) (q (q (q (q (q (q (q (q (w 0x10b40538e7d0b01 0x356642c8451125e 0x1fe41538c0b19b9 0x19bc0b381b90b6a) (w 0x268464c8841044a 0x28dc15c81bd1122 0x2a1438587a70b22 0x255c42c8451125e)) (q (w 0x1a044914a858d3a 0x1b6c3b38d591933 0x2edc4638c93150a 0x19643534a858632) (w 0x21642268aa50ada 0x3434474893f0c12 0x2242304c2410476 0xa3c6f38957088a))) (q (q (w 0x1a9c31a82950caa 0x1114563856c888b 0x91446388e9127e 0x1116120823b1a1a) (w 0x24bc1cd8fab0ff1 0x21040b1842902ba 0x1c7436d8a111342 0x22444898f8706c6)) (q (w 0x179c2c889c71816 0x182442c84450c0e 0x8a412288c714b2 0xbfc1758319150a) (w 0x3194059c0b312b2 0xace17182b285d7 0x35a2222ca230549 0x1fe44488aef05be)))) (q (q (q (w 0xb7e05880b70186 0x137c4ab82e91ce9 0x18262bc84d71ada 0x333a32cc2891439) (w 0x3952511c42b009a 0xee45d34a858b72 0x2ede0e28bf8958f 0x2fe669884a10eb1)) (q (w 0x28bc64f8c990f0d 0x231c4898a590c12 0x254411382451486 0x252c42c85f31ebe) (w 0xbfc11481450b22 0x231c66e8a048f0f 0x9140dc88911486 0x17cc4a88227149e))) (q (q (w 0x8a42c8894b10b2 0x2fcc3ad8b369933 0x2cde64c87f88eb7 0x7a43c3881d02ba) (w 0x3a2c66742eb85d6 0x21640ad81390262 0x33da3c3c21f1466 0x44c40e815d1b6a)) (q (w 0xbac084815b1e62 0x21642c88787115a 0x32664a585f312a2 0xf8c2168da90855) (w 0x182464c89231756 0x16443ac8f311226 0x252c2f989511ebe 0x21640ad845f0162))))) (q (q (q (q (w 0x1e1c45682eb0212 0x31c54d8b3688bf 0x4240ad845f0016 0xbae3c388ad05d6) (w 0x44c491868100a5 0x7a417f80b300a7 0x56a22fc81d0446 0x87c5318a9b9cba)) (q (w 0x25640538e72966f 0x1c741af8bf10632 0xa9c38589fd13ae 0x2a9c0b088c70582) (w 0x22b4059845f0212 0x7144a88891166e 0x6e44a585f31a62 0xbac11181e9044a))) (q (q (w 0x2ca053c8590ff2 0x17cc111895103d2 0x1e1c45682eb1296 0x1e1c456885900a6) (w 0x14e053815d103a 0x1340e28ae101e1 0x29e698800b044a 0x157c08080fd079d)) (q (w 0x27c106820f029e 0x248c053875903ee 0x2cc087811d103a 0x23a449f821f115a) (w 0x216469880531082 0x7a44a585f312a2 0x16ec226861681fb 0x4740a789230abe)))) (q (q (q (w 0x2cc1068211041e 0x23a449f88ad03ee 0x30c5e3420f83d2 0x39e44ab85391226) (w 0x256454288911246 0x99c3418a1d0d12 0x210404f820f1eb2 0x252c2f9895100a6)) (q (w 0x2164698875901fa 0x244c0618554841f 0x21044918e790222 0x3a02175c85900a6) (w 0x244c06186091f1a 0x15344ab82eb17f2 0x2564542889108d6 0x2843418a1d012e))) (q (q (w 0x14c4208f5904ce 0x3f44a585f312a2 0x207442c8d310eb2 0x43c05940a1841e) (w 0x83c40e80a1115a 0x17cc4a880531082 0x2c7a050c1e91296 0x244c1cd8f890c12)) (q (w 0x263c216842b1122 0x37a40268b2b038a 0x3f4050800b044a 0x14c42088e9127e) (w 0x252c2f9895110b2 0x10ac78889128143 0x134053898f085a 0x14c420893f1bd2)))))) (q (q (q (q (q (w 0x145c5a940fd90b2 0x7c02d8a230002 0x284444881571a0a 0x1dc43b38ddb0dca) (w 0x160c24b87d30736 0x10b4552845517ee 0x23a449f88e710da 0x17cc4a888590b22)) (q (w 0x14c42080b71296 0x17cc64989508003 0x15e46b680011296 0x1fe407e875900e2) (w 0x2c409f40019a62 0x135c4ab8bf91122 0x3cbc61c8e791bb6 0x3f40008913074a))) (q (q (w 0x164447480a10ff2 0x17cc4a888591a62 0x137c4c040019296 0x600082228143) (w 0x248c4ac86091de9 0x22b409d86831eb2 0x244c11181e90166 0x268436d8767188e)) (q (w 0x22c0488a1d1122 0x4246ca8d310eb2 0x254402988410002 0x642c894b0be6) (w 0x68c4ce805d1935 0x22445218a451226 0x1b941b182b915de 0x28bc3b8832f0e4a)))) (q (q (q (w 0x24f4473886d1dea 0x164411480531082 0x231c7af827910b2 0x254412387d3048a) (w 0x14e4000894b0be6 0x135c3048ec68167 0x25440008f5f10b2 0x160a07ec94b0be6)) (q (w 0x1d9c26181578f1a 0x83e36f86db1416 0x1a0c49180b312b1 0xb7c10781530d12) (w 0x87c07e898f1226 0x21640298841127e 0x2ce0008f5f0362 0x275c2a2822f0b05))) (q (q (w 0x2fcc1908723145e 0x25a418289231806 0x24f4473886d041e 0x91446388590452) (w 0x2cc45682470fa6 0x252c2f989510c12 0x47af81b105be 0x244a029c0531082)) (q (w 0x17cc4a880531486 0x42c8894b10b2 0x244c52188588003 0x17c5af40538b22) (w 0x14e0298c648167 0x10a41a68773036d 0xe94605862509f2 0x2b4c42c40fd8b22))))) (q (q (q (q (w 0x24bc0298f71036f 0x319449f88e90002 0x2bac2c48a4685d7 0x23a449f8c6505d6) (w 0x14c4898001125e 0x10044f9885885d7 0x24fc57585890c26 0x4497805311d2)) (q (w 0x449781b71226 0x134410f81fe836f 0x2f5c1cc89e7094e 0x6dc2a884050646) (w 0x449788e9127e 0x319417580531226 0x216469a895080a7 0x252c000892f0be6))) (q (q (w 0x1b6c5988eb2836f 0x2daa175c001125e 0xd362dc8b1b0df2 0x87e10f8a331535) (w 0x252c0db8245068d 0x2b340e48890868f 0x135c26180b10172 0x27d438e8ad31422)) (q (w 0x87c45681ff1916 0x10a4537839b0742 0x17cc42c895108a2 0x252c02988e9127e) (w 0xd1c46381b70452 0x5a43fc8163103a 0x231a0e4c001125e 0x7fe40e83471d5e)))) (q (q (q (w 0x42c086874b0931 0x10a40a9886b0736 0x1c7402e86db1422 0x20740ff8361139a) (w 0x231c11488e710da 0x44978451068e 0x3d7c0d882df10b2 0x1f4c0e4884100a6)) (q (w 0x252c2f98951048e 0x27f4222410b836e 0xb041b1871d0db6 0x42c0ba87f90e2e) (w 0x8a4000892f05fe 0xb7c13c8347118e 0x14c0db8f5f0362 0x3302085c1c91082))) (q (q (w 0x1c5c0dc82271f8e 0x1c7452c8900821b 0x4343fc82eb02ea 0x4497810b115a) (w 0x21641a388c70452 0xb7c4a585f312a2 0x14c0db8f5f0362 0x1fe2085c1c91082)) (q (w 0x367458782b91e96 0x181c4ab8a530eb2 0x7144e38c3f18e2 0x2544228810b1122) (w 0x24bc2f98f5f10b2 0x252c2c880530002 0x61a388c7036e 0x2722029c9951175))))))) (q (q (q (q (q (q (w 0x230c14f86650be6 0x3d92085c1bd0b22 0x365c086c60b084e 0x894660804d0216) (w 0x16444e381c51e86 0x232a0dbc313037a 0x1a0c34484e700a6 0xb5c45c88c90fc6)) (q (w 0x7d468f87c705b2 0x14e15c81bd116a 0x7dc0d380c915e5 0x13408641c9837a) (w 0x22d46a481c9044a 0xa416a8053138e 0xe6c0db8a1d1bce 0x71400085911bb6))) (q (q (w 0x14e527810b037a 0x379c01d82651f21 0x7040f08ef08217 0x293c1058053049e) (w 0x4360de81c5044a 0x10ac7e3842d1b55 0x2b8445c84e7084e 0x3d9402680b10fc6)) (q (w 0x42c16b8fa51192 0x34741328a1d1182 0x293c105810d0482 0x6f402981c5044a) (w 0x43602981c503ba 0x6f4461824715bd 0x1fda086c03b021a 0x27ec61341b78bea)))) (q (q (q (w 0x1fcc3f387e909e2 0x7763928bf08393 0x3b420ffc6850001 0x44c3d6420b8632) (w 0x87e190854311ba 0x348216ac6870001 0x6f412282191b02 0xbae1c7839e85bf)) (q (w 0x35c41a3c451184d 0xa54770862a873f 0xf3e73a8b6f16ca 0x28aa222c5f30fe9) (w 0x17d43f4439f873e 0x33ac701830688bf 0x125e12b870d0d7e 0x154626b8b431abd))) (q (q (w 0x182629a853710b5 0x220230bc67f0001 0x240a33fc7c100be 0x223a342c7d500be) (w 0x24923acc7f70172 0x131423987ed09ce 0x2e46d347878986 0x265c7d047ad8fde)) (q (w 0x20623e9c92d0eb2 0x266428e47e782f6 0x20762f386a68ff3 0x1f82420c0b5073d) (w 0x2bf44674859816a 0x3aa21bec37b06fa 0x6f40d881ab0c82 0x1a6c0a946418d3a))))) (q (q (q (q (w 0x21b62da8e0e8d37 0x27e2448c16f104d 0x8a428548ad88e6 0x21064208e0c916b) (w 0x6e411082451dfd 0x224c36f878b054e 0x3ba451b48b9837a 0x253472988c79ee6)) (q (w 0x10aa45cc8b90572 0x311c1d2876f0096 0x22e618a88b891cf 0xf4429d8cbd1261) (w 0xb542398e490aaa 0x28f44a685f312a6 0x224c0618b5d0dba 0x24946238a1d122a))) (q (q (w 0x49c09d8843103e 0x42404580910262 0x20c19686b291d3 0xd8415f82bb08e6) (w 0x1c7446482a9098a 0x1b6c45c878b1416 0x30c5ae85710dbe 0x10ac44981b90736)) (q (w 0x2454492881f044e 0x4f4095804b1f6e 0x3c7c3b788e71086 0x42443889411eda) (w 0x20e111822905fe 0x1a5c30d85cb0a39 0x37444f28a270d2a 0xd8419c871d0e3e)))) (q (q (q (w 0x88c55e82291d22 0x249477488c90632 0x253434486870002 0x256c4fe82a9054e) (w 0x368c1b0833b0e3a 0x89c55e82290372 0x3ba446483190446 0x245219dca4f1126)) (q (w 0x6e459a839b115a 0x2540468227199e 0x452788930016 0x249418b82510d0e) (w 0x147245cc33b0d12 0x1884311868f0ba2 0x232448a836108e6 0x17cc4a988c71486))) (q (q (w 0x27f43af878f0e3a 0x8a4154870b0e0e 0x89c11182890372 0x293c44988b91a2e) (w 0x1a1c0008591129a 0x1a0c4ad831704a2 0xcee19d8689124a 0x20a310cde1044d)) (q (w 0x30c041c33b11d2 0x2a94613433b922a 0x2d448a87fb0902 0x17cc4a980830186) (w 0x250c1878de71126 0xc3e4a68abf11da 0x332c04a8b350675 0xc3c6f183171126)))))) (q (q (q (q (q (w 0x2c0028abf11da 0x8dc111430f91d2 0x9ac1338da305ea 0xbd410989f684d7) (w 0xc5c77482911b46 0x23a455f830f04d6 0x56c058808284d7 0x23a455f826b1086)) (q (w 0xc3e310876e84d7 0x16ac214860b1ab5 0x30c51988428677 0x71444980830162) (w 0x88c19d83a5122a 0xc3c1138abf0b22 0x20e344868704d6 0x9ae05d86b70c91))) (q (q (w 0xc3e67884f70c55 0x1b945088f811829 0x120606187710ece 0x13de51e8a270e01) (w 0x379c01d82650471 0x21144d888288473 0x11cc6de46219056 0x47419083088c93)) (q (w 0x95c15d8cba8d0f 0x157c5d6470183a2 0x3dec4bb476f87c6 0x28e418648b98f56) (w 0x9961328000918f 0x2327c64f0001 0x186432d46338c66 0x197e30c865e8cb7)))) (q (q (q (w 0x22c8c6190b21 0x18bc000462d8c5a 0x9ce30c82728c5f 0x2249c6190925) (w 0x120c000447f88fe 0x123630c848c8907 0x1252248c6190921 0x122c00044958c32)) (q (w 0x1a2e30c868a8917 0x197213bc61904ed 0x1864138465d8c32 0x1936326800084e3) (w 0x2b0a136c26d0001 0x18642ae48e78c32 0x23a630c8b008abb 0x2480c6191769))) (q (q (w 0x2e5c00049139492 0x24be30c8bd69247 0x13f249ec61917a9 0x18645ef44fd8c32) (w 0x250e30c8dce927f 0x37c24a3c619128d 0x192c000494b8c32 0x25464c280008c97)) (q (w 0x36da312c6190c49 0x186475d49578c32 0x260630c8ede92b3 0x9d24c2c6191e2d) (w 0x18647a142758c32 0x26866118000933b 0x2c9a3d5c6190f55 0x18644b149c98c32))))) (q (q (q (q (w 0x1e5e30c879692c7 0x30a231ec63d0001 0x186433049cd8c32 0x28e630c8f7c8cc3) (w 0x2523ce990001 0x18647ce4a499f4a 0x2a6e736800094b3 0x3e7a561c6191885)) (q (w 0x18647cc4acd8c32 0x154e2a9800095e7 0x2fb2028c0510001 0x18645f04b018c32) (w 0x2c9e30c8be2961f 0x2243c4870001 0x18646a143c18782 0x2d4e6c98000966f))) (q (q (w 0x14a07ec61901f9 0x42c00040538c32 0x2d9630c8ddc8217 0x23d6c6190f59) (w 0x8e4000430f861e 0x8e630c88b88003 0xd8230cce3f0f89 0x178445541fb83f6)) (q (w 0xabe1578a368bc3 0x1e7245cc69d048a 0x3840028d030056 0x1e7678489308057) (w 0x124c1cb8dd31b99 0x37146918218872f 0x29c25cbc2451b16 0x3eb416f4a718356)))) (q (q (q (w 0x28dc53881671b16 0x1d1a5cbc245172e 0x234c5d5c56503ca 0x298c0b78b970d12) (w 0x2b25cbc683048a 0xb542c88bad8c4a 0x2e5c0564bb5972e 0x29a44c38f34978f)) (q (w 0xe9466b8ced158a 0x16440b58bbd1296 0x56c16a816f01b6 0x1a0c5da8bc719b2) (w 0x3da24a5c02b172e 0xac09a89879e36 0x252e4a58b978262 0xac78d85f710ad))) (q (q (w 0x160a015c02b002a 0x36c0ad4bb593ae 0x2b2015cb970056 0x1eac3354bbd8b72) (w 0x20a3d5c8b71d1e 0x1fa43fb86371872 0x1ff42fb85f30a1e 0x28143fa87ef0fda)) (q (w 0x2b7435d450f8b22 0x231235dc7e31192 0x289c56d8f651872 0x2b7a5e3c8c30e0e) (w 0x2af46e682991b32 0xa9c12882b9062e 0x364435d8bc70552 0x230c45d88cb117a)))))))) (q (q (q (q (q (q (w 0x344058850f1182 0xb542c88abf1466 0x2e5c4d6894b0d06 0x6e453182290d12) (w 0xa6601581f5044e 0x289c5ab8adb111d 0xd8429c871f173e 0x22344428895110e)) (q (w 0x28cc068829910f6 0x26b44a5868305aa 0x298c1148689172e 0x2e2c5a142998056) (w 0x224c51384f915b6 0xd844f085430e3e 0x223444288951006 0x2964266450f90f6))) (q (q (w 0xa9c5a182b90b4e 0x6e42c88bc709f2 0x1aec6c28f648d77 0x281445d88cb1b22) (w 0xa640b1839f0a1e 0x28cc06880b10016 0x1a0c16a8591157e 0x298c11486891296)) (q (w 0x89c0dc8b97135a 0x3d9214cc02b03ea 0x323c43d450f940a 0xe7c5748f310a1e) (w 0x344058816d02c6 0x252c34185911466 0x89c0dc8a630452 0x2c4d68d1705aa)))) (q (q (q (w 0xac0fa82990632 0x3cc463f450f972e 0xcc4401815f15d2 0x252c43d888d112a) (w 0xb542c88a630d06 0x26b414c83191a2e 0xac0fa800b172e 0x1fd46cc84b48d77)) (q (w 0x309a25aca050c4e 0x232c45e8f650ca2 0x27f438e84b51186 0xa2428786bb0552) (w 0xc5c68b8251139a 0x8a40dc82990632 0xb543418a63044e 0x28cc4d680b101a2))) (q (q (w 0x2e5c015800b03ea 0x150c11f402b9296 0x194445e423f8226 0x309c57084510096) (w 0x230c46583cd1eca 0x38044c78f648533 0x56a14cc8c10532 0x5a41cf450f8246)) (q (w 0x15fc1148c448ca3 0x11642b346bb945e 0x95c55a831f08b3 0x17d47d388ec9183) (w 0xe061c088cf027e 0x53c09f8c6d103d 0x1d1c30b83230b22 0xe0466b8045015a))))) (q (q (q (q (w 0x135c26480f70132 0xe06111815b1a76 0x133463682f7072d 0xa740558458872f) (w 0x26dc17b86990732 0xe5c2d383cf0c1e 0x24bc2c88d8b1656 0x2b43a3861704ee)) (q (w 0xe0479c8cd703e6 0xd7c5f887a50632 0x8a4367871d0446 0xa9c502870b13fa) (w 0xb04079802b154e 0xe060df81b91a76 0xe5e5708f151e35 0x2c450282290702))) (q (q (w 0xe0669d81b902b6 0x30f445786370fd5 0x1d1c5de860b0c0e 0xf3e11285ad015a) (w 0x22bc3f08637150d 0x2b43a38a8517e2 0x3f1411181631c2a 0x1e7c1b1835f0452)) (q (w 0x6e415389fd0e3a 0x28141cf43cf879e 0x1bc0dc822908d2 0xe5c79883e3127a) (w 0x2b842148ce106aa 0x2c406883cf074a 0x2c001802b02b6 0x27f46758aa0879f)))) (q (q (q (w 0xd7c0dc84598e3a 0x1247e28ae1044e 0xac1e781230096 0xf3e22c83628247) (w 0x1a0455083811ae1 0x8a46ca815b01a2 0xa7c005802b079e 0x11a21c0c1b90246)) (q (w 0xf8c49e806f01fa 0x10a41aa83971e62 0x2c00183a515c2 0xf3e4fe8df681fb) (w 0xd8c55084598e3a 0x8a4024815b0162 0x3f41c08225044e 0x6da091c02b0246))) (q (q (w 0x1fa40ad80d10582 0xd642c881230582 0x28aa0dbc15b01a2 0x3442648add1cea) (w 0x1f0a1c0c2b9053e 0x2b4656818f1396 0x56c28786510092 0xae416182c10702)) (q (w 0xd6409185ab1816 0x1f7407e845e8703 0x117e06880db0756 0xc1c1b085f31955) (w 0x1c1c4fe87110e3a 0x338402481b688d3 0x11a415481b9044e 0x1fdc22f87fd0642)))))) (q (q (q (q (q (w 0xc41c082570b72 0x2b743ee87e10fe2 0xeac16082bb057e 0xd6406880db0162) (w 0x261a0dbc02b01c6 0x36c1d581b70246 0x20741cc412386b2 0x6de2b680ab0536)) (q (w 0x31fa1c0c049151d 0x12e222fc88d15c2 0x2c22f849504ba 0x11a60e28b3688bf) (w 0x133648c84df1249 0x1e8c29883930921 0x2c10886810be2 0x48c44646518092))) (q (q (w 0x1f762c8815b135a 0x26bc13c80bf04d5 0x9a40dc8b2b0552 0x1e2c3c88b850f9e) (w 0xc3438a87130dc6 0x7a42cf8257015a 0x238447e886511be 0x22a434680310016)) (q (w 0x2d9c6e4426b8d06 0x24fc2648ddf0c0e 0x271c6ed899d044a 0x1fc60058591038a) (w 0x4743f8826b1119 0x22a402487dd107a 0x47413547dd8d06 0x1f74234888d1152)))) (q (q (q (w 0x3fc14e426b8d06 0x20f40ad8cf701f6 0x34ac13b8b2b04d6 0x16442cf87dd08d2) (w 0x124005800311c2 0x3ee34186990d42 0x10d418689830b01 0x24ac46b81130a76)) (q (w 0x5840b7816b1032 0xae47aa426b923e 0x91451b878b044a 0x47418680ad0e26) (w 0x223412b826b107a 0x22a407d810d1186 0x23f40f486830d42 0x7d434540fb923e))) (q (q (w 0x1f1c23440fb81f6 0x28c0a7426b838a 0x16b430382248fbb 0x1a0c2f68591103b) (w 0x235e07d821103ee 0xae41618a371185 0x1a443da896d0cd6 0x16d431b87dd16c6)) (q (w 0x2a146908ddf129a 0x8740df81c70332 0x103c135888d11ae 0x17c43d185ed129e) (w 0x1a0c18a83110626 0x176448f80fb03ee 0x36ea07dc8e10422 0x1afc67583070572))))) (q (q (q (q (w 0x235e54987950e1a 0x89454281b9129a 0x95c4a781e9048a 0x1fd428089c8925f) (w 0x1c745498e250f86 0xc1c389870f0f22 0x95c49788c30642 0x14c43f8846b111a)) (q (w 0x17b44a780490ca2 0x1a040fb88a90be2 0x8440f480fb0d12 0x87454240fb87ce) (w 0xc84550492f99f6 0x17dc7a7493d94f6 0x3bac2d6494b86b2 0x18dc4a5893c930f))) (q (q (w 0x235a49ec7470f86 0x1f0c7b2888104ae 0x24f43a38aa10bee 0x16d430382250372) (w 0x1fc4235892f130e 0x17c42f686510a62 0xf9c0f485d90d16 0x84402480fb0b22)) (q (w 0xc342fb8e6a8ca3 0x95c67587070e22 0xa4c1cc838108be 0x383c51b85bb0572) (w 0x3ec1f381e90b3e 0x1a7c3508681001e 0x3d8c32885e70d32 0x167c0dc8b2b0286)))) (w 0x434005800f01f6 0x7cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6789226064728074108958),(3,1139547611097399374),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948714),(16,14362787926),(17,103375185250551454533009480),(21,14429937823),(22,14362820694),(25,11843327642267988451354),(26,69288159443515200121044408734784372753),(29,1499312),(40,72846193342494398177886322),(41,12281864256),(42,936862535705043083),(44,131956428595296),(49,193138594659002634868287946758),(51,12618117929805699014681),(52,693273021356469244245145993233),(53,72543260780689007853240461),(57,2535548817783202240660741470543901),(58,86448526675474818955157523),(61,19109802615014329022975860717952450594),(63,1013431425616298014),(64,2028471242300489109506482273075206),(65,1117006519592108152),(80,1292599620019085392),(83,7637744774069020188811),(86,1966286),(89,309512515798619631599745228817),(106,7932964726946336424000),(108,100615985512595),(110,8855405529915917942896),(114,86744892187379471762055193),(117,963870386419859607),(119,1026919683100868776),(122,7159938205905548295122350609023005),(125,1067466372861026410),(126,9335070433024211509363),(129,73752481730198266766049433),(133,1085492866871386226),(134,1499200),(143,1825580289944514897476308764278790),(145,68312241624333605075951671),(151,707150362641645626),(159,68311614263863674467983382),(160,9335065929974877135021),(161,113262180786234),(171,1585380874798170183),(172,9150287690829337698363),(202,2332739577330310856690096788619295),(203,203417369329699),(204,873790146729820294),(205,873792345753075846),(206,58639654448774258583748742),(207,124804368777350),(209,14905419600110310195234),(210,74962256271182567629209734),(211,873793445264703622),(212,873797843311214726),(219,5132046385738959460016196683014293),(221,161630893957126),(222,1581239),(224,124257096310953),(225,13893034119),(228,8302012232496138797080),(229,1012672734756945604285275889698),(233,29233222134314316329596799643072931737703702249482),(235,113652309244507547402698824),(237,136905372426409),(238,1950127362490720312),(242,8892339555959957332059),(243,128102769434758),(247,63144090313629804176096663906000519185),(251,102266125508746),(253,1441187618913361963),(254,10551947467966604615705),(255,1794162),(256,960738189015586725194300145681),(257,8855446083207043825808),(259,63140865388219903370051416335550390344),(261,1139540462861721661),(263,10589363396764368560150),(268,1135039612819316912),(269,71636972226331059042861204),(271,596749967690269139898234003485),(278,123616834470152191827386402),(279,117269494288329120636485649),(282,277328793864097631546246447120),(284,41875712444610676883501047702744580152),(286,1135039612819177521),(287,940939013525403961419945697309),(294,132505111371945),(301,1121530462734835865),(302,14564114486),(303,11289920815357093109778),(304,102816686727334),(306,100617462112370),(308,16174596241),(309,62266837871110601623814259),(310,100617327632498),(311,851282596369686674),(312,837769598330101875),(313,819754100241612915),(314,76473265944722270825103475),(315,837769598262722675),(317,52174511276858908223245567086349860904),(320,76471420991075221976088598),(322,14020966716625669070901),(323,1026942225639669967),(332,1135025316483555392),(336,2398346975798534291481),(341,1116998273120755879),(343,9298280541960933933232),(345,1121496924475826326),(347,8597025012095827361942),(357,12802558334100885135386),(359,1441218405574451217),(362,1532018),(365,8265105217604838694970),(366,41377109994084422874921574358238453894),(367,9298276038363923882136),(370,1085473625686319257),(373,8892357582454437519554),(374,9187505475537685840044),(376,9187505471138766872729),(379,1116998273120780440),(381,1116994424628682904),(385,9150422796064212107291),(386,963203791195364248658964037649),(391,75264524628593670385631346),(401,1085489020795371696),(409,4340955645010649875449451178524819),(413,9150602987888465813672),(417,106115221528733),(419,132506252402895),(422,9187564040477468180656),(424,1135012671898730652),(425,76473561164692741804105885),(426,13893214406),(434,15571108009),(435,16979411002),(446,132506252238926),(448,8117414163180929843339),(449,117570471175457090184601610),(450,14794739153262386675778),(459,968387731150487686),(462,1468216364308684806),(463,123709487775768),(467,1026938926433296519),(469,15168364679),(470,963883583378350214),(480,1121528812796248178),(482,12885549120),(486,16107700288),(487,15237528551280588808214),(489,2028466290842674116885172300431366),(491,37782879876059936313393181),(492,14027399334),(493,12765628834200420605963),(494,12175328513094859710474),(498,1966159),(499,4888647560325216511577767025729600),(500,119860459298954),(508,132504104640691),(510,8855486613404666618000),(514,132505983885488),(517,37783396492986988307603485),(518,16107962464),(525,3579082731498452017178),(536,1585333595798102089),(537,1026921332435452076),(539,1080987069696835665),(544,2271877492634163252127011237855298),(545,576930535424586147048366473271),(546,10201473048),(548,8043721782272227156106),(549,123708951306438),(551,8412670175645416308881),(556,11843327641718031310870),(558,8892357587952331268290),(559,40545916541358977372684004877434511414),(560,8892357580805304238225),(563,8043618172539943247899),(564,963883582237270131),(570,2332724718724998253256490438705158),(571,37782510941179011878084630),(572,3394610782212584628246),(573,12470512453668838203410),(575,118211795902578),(576,13023797680640209903647),(577,120410819158130),(579,986407080079573106),(581,118211661160562),(582,981902380739747955),(583,981902380739747986),(584,963886882650996851),(585,981901281160478835),(586,981902380672106611),(587,130872713745144500380434487),(588,846853145309220564801958363154),(589,16617236399593237087901235419493253126),(591,3166841946426044148030950735741819418986127386),(592,986406529786888339),(597,65289853522526062416937096),(598,132506252337350),(601,4612095886679368613917),(602,53174069194956872113651094954128490518),(614,9150593986729276547159),(615,118761685803158),(618,1876081),(631,2434136767347830231678982132613144),(635,126035128862779262621941786),(638,9187460451637516640371),(639,8412692696941886718105),(641,1139547610493493461),(642,8412728726838417309849),(644,9187505493132019597506),(645,132502963167313),(647,87421711728779),(655,29319845736436971480891418),(670,1441961),(679,168796671290074395025922142542957067337753),(680,574471885158684338592804446295),(681,968387731620257906),(682,3394610782210705539094),(684,26106216547),(686,1117027412326383731),(687,8412710713539151020189),(688,36574286156395326885986360),(689,13825703964),(690,14631419994),(691,7600923335263932358715),(692,8855301915236033339451),(694,9335079443521531822237),(695,1878069771875745884),(696,2066283055127776673814),(697,1135030266232520860),(698,9335137963375833579550),(702,3247018808625449869326),(706,1008893738242277400),(707,16107651130),(711,23757406307),(712,1859699),(720,12765664863547799822362),(721,1121528813467402393),(728,127557778923686),(731,1621357445551554600),(737,106394770266968805148909648),(738,1121528812863619241),(739,1117024664621220008),(743,47688082829932397457944366957449158682),(747,13356465085861937627178),(749,37783101309056311880015901),(752,8855301948774091194429),(753,1445724207648178236),(754,13429734148749316948012),(757,921139219441970303187357696050),(758,138554573168812),(759,131957301805228),(760,138554371711148),(766,4612194978517769224241),(768,4464621025927824416824),(772,117269494288334069109948482),(779,2072690),(780,9150449851753615007760),(784,792357794553666578273781809182),(786,9150666048729750560883),(787,11807033199947460124720),(788,9298086840439994327101),(789,9187564041573959565480),(790,15235440754),(791,15235178610),(792,138554639777961),(793,1099002567986659442),(796,13872496542212319518776),(798,1121515067424546930),(799,11807033205447031865392),(800,1139543209829310621),(802,297140974714950986839901093940),(803,62476231120297846563851675032787419202),(804,309520072913274905323253260317),(805,1139547610493157490),(806,136905641074802),(807,136905640812658),(808,76171071320256365630414963),(812,101717107974294),(813,1135043461982617715),(814,1135043461982355571),(815,1117027411990839411),(816,1135041810433212531),(817,401451),(825,124528251687765581784162329),(826,131957033476281),(831,7600878292668978028559),(834,9150512881256066441231),(835,94905288935630121780789279),(837,138553096355955),(845,477898052143236709364611104790),(846,139104932995265),(849,503638508511097502809284319162434658304034),(850,118761685729415),(852,14351864145614343323654),(853,114363102060679),(854,14499438098204019736582),(855,188022327369750),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,29319845722916825407643674),(862,963870386419859479),(863,3547451),(864,123709823778905),(865,4612208486566060294173),(868,3318037),(870,3449113),(871,3514649),(872,3547417),(873,1441831),(874,3416349),(875,3514653),(876,3547421),(877,3383583),(881,3514655),(882,3547423),(883,29319808793399880902377501),(884,4178654271266674228337481227894812),(885,873801143523885190),(886,14499591248083033849922),(887,3187043),(888,6715331001493094449206),(889,3186983),(891,32040223802813787805122570),(892,1085495068646301872),(893,1135039611208851623),(894,98967590600783),(895,3186995),(896,52174531574135881825911143057186021425),(897,282270278373146871828672757766),(898,2892087),(900,2066283061724846407694),(902,3547447),(903,3383611),(904,3416379),(907,2398324453952576544793),(908,136905372598465),(909,711649014735487006),(914,3547457),(915,3187015),(916,96722330575308749361905720),(917,2990435),(918,11584825526706189361181),(919,37783396443450692887576605),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318099),(925,3187019),(926,75264635128894884081246356),(927,3481935),(928,6752071330963258826783),(929,596749969571990183645884940344),(930,3187027),(931,16913121404),(932,101167351980185),(934,119861331779735),(936,34760196396652087829258262),(937,3514711),(939,103916131229862),(940,8855256894083166822423),(941,309514329630111447007919210522),(942,1292583126337929242),(943,3514715),(945,1860019635412680746),(946,1080944184179867760),(950,963869287847886934),(951,564566854351322172346376364171),(953,15906513073),(954,123705729302544),(955,936862534430285990),(956,8892344067256099463334),(957,1499185),(958,1765472633627410472),(960,3383659),(961,6530440166308080459798),(962,14905473674646081077292),(963,846825948315481241548315213846),(964,36574286205931623916429337),(965,3449143),(966,13892198471),(967,3416435),(968,3449203),(971,837770147884507251),(973,9298280541962477576307),(974,9150593986731289845789),(977,138554371571884),(978,1441187618846343197),(981,62478827583191692497053982257784356942),(982,56829040619362911808916063675453464631),(984,37783396492990289057349692),(985,16643981425),(988,3383667),(989,106394622638973023098249308),(990,16643981391),(993,16644685944),(995,64986920965243517267132554),(1001,39881383673095563170576202846341627991),(1006,66497856869814173953056908),(1011,123708011003932),(1013,72846488431799449416114232),(1020,12766079194713517867079),(1024,16174768301),(1029,8043618185727237677083),(1031,986402130733817920),(1034,136905372573872),(1038,132507057799334),(1042,3394610782210705539086),(1048,8043708259925788049435),(1056,1013393482733314071),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1065,4464634531228745654297),(1067,927821796849270862),(1068,6862873374452841963543),(1069,14315123807345938333762),(1071,6752183906659956383770),(1072,1008886590141939808),(1073,10552519497145680912406),(1075,132505849684173),(1077,10551947485560401289245),(1078,139104395731049),(1079,1135039612819472588),(1081,12765709902292852555850),(1083,1135006073687965820),(1089,1013427576856035351),(1096,1013416031244697630),(1103,1338782651207984607975840436797446),(1110,284753715308082447079826571286),(1114,132498198241329),(1116,136905372475576),(1120,34231515500377536120689468782038794266),(1123,1400651923061030938),(1129,1049458573837729930),(1134,4612172457219889520669),(1139,1103499570611110003),(1140,9298280537014675341427),(1144,1134987379708313724),(1145,96722109214379864847237176),(1152,8043753311868605218931),(1155,123314123386405015691821122),(1156,9150404801458388541468),(1157,7505115550092362133623752429551632),(1158,124528251687765581851271193),(1161,1121528812863660146),(1163,596756016009297069663049056450),(1169,1121528813467639922),(1175,1135044011470110891),(1183,6863013045421294633075),(1185,9298239943588489093232),(1187,76171477031524700146016371),(1192,1139547609419415666),(1195,9150688560678224183411),(1196,6973707030560253460595),(1198,1026942225639678146),(1199,13893189833),(1200,2629919),(1201,9187564017384435327091),(1202,11437373169657520209951),(1203,9150666047626010296409),(1204,1288079525166702614),(1205,113813212446865),(1206,3449209),(1207,3088705),(1208,34760196392146288641253398),(1209,8264979067335235330075),(1210,3247018815222519611406),(1211,4464634536726975152184),(1212,4464634536726706651192),(1213,2892063),(1214,3088695),(1215,37782916774043986778587184),(1216,12618536779965616816195),(1217,2892091),(1218,7785363769252576936051),(1219,9298244508218327138475),(1220,3579064711049407315990),(1221,129361814882671981649944602),(1222,9150666049830000328902),(1223,125358755668118),(1224,1026940026280861894),(1225,68916594069877852527411339),(1226,309521584070549424160954171448),(1227,8855419025868775497821),(1228,13892149319),(1229,10551947485560669921311),(1230,1017915782649421939),(1231,13960339527),(1232,972895727683526770),(1233,9298276025712023183453),(1234,1585329197751664657),(1235,1288079525166702606),(1236,123708951281809),(1237,282280554095039643588122443794),(1239,11437526296992653131814),(1240,11806479192865622130736),(1241,1135043461982617785),(1242,103670001262959567227592760),(1244,1288059732078305294),(1245,2629947),(1246,4611978784842518511658),(1247,515045625596097268704669745178),(1248,8154325639884241059904),(1249,136905372827824),(1250,1013416029231218712),(1251,15571108023),(1252,9298280541962477658227),(1253,1121523864993988761),(1254,1103481976277581939),(1255,16174735529),(1256,1589839395187032124),(1257,1589839392301080632),(1258,12765583798203610259485),(1259,3514721),(1260,2892097),(1261,176478126571600),(1262,3579082725447916797974),(1263,846816881224440323224990384150),(1264,37783396492986988710199325),(1265,3121499),(1266,3383643),(1267,8412728729037172129949),(1268,9150296712869919252510),(1269,2580767),(1270,29319845686888028321480733),(1271,4612122915974116999197),(1272,76472970819354333076381890),(1273,118211460325578),(1274,9335079445721964413122),(1275,12282364074),(1276,26297162157928486757777430),(1277,8412728724089973891266),(1278,3383607),(1279,36574286156372784414244886),(1280,4464634531777360658488),(1281,2629943),(1282,2398324453952576495638),(1283,2810167),(1284,708174245141695362744783208470),(1285,3449175),(1286,1292580927314640918),(1287,3247018808625449877526),(1288,3383639),(1289,3088727),(1290,1008905284121591904),(1291,1292563332980850710),(1292,11812577419),(1293,15101190345),(1294,12282380438),(1295,9150593984536427307062),(1296,2892119),(1297,119860660584619),(1298,819754099772031030),(1299,3416445),(1300,1121530462063755417),(1302,9150593972441799458873),(1303,3579082729848245289008),(1304,9187564040476931309774),(1305,102815008735371),(1306,14430003350),(1307,132504104698040),(1308,4543799549295761541004495906357303),(1309,34758831188952051053969430),(1310,3416411),(1311,15167996073),(1312,41875225666765077449196669880588877850),(1313,1085491769440329905),(1314,1441187618577784849),(1315,1121523863517569138),(1316,1121528810648805490),(1317,16107421726),(1318,15570878647),(1319,1499306),(1320,13624598667),(1321,114363102322827),(1322,13825720350),(1323,1134992872366907451),(1325,864793938631483456),(1326,1134992875118403645),(1327,1597606),(1328,460559638259887306202719641638),(1329,12550799499),(1330,16711983288),(1331,3209985700644520189978),(1332,8855446081008020537488),(1333,1135030266030686301),(1334,1080987070167130256),(1335,13960339591),(1336,1135039609665093801),(1337,4612208486566060326968),(1338,37783211917445566571151389),(1339,554652149554246349471216975898),(1340,3039543),(1341,37783396497499936803749944),(1342,136128400686889749762659555718424179056646),(1343,12482895930),(1344,109413756493959),(1345,2028404386284037923462673126735878),(1346,1135044011469701291),(1347,13872496542762679066649),(1348,9298275992726473170974),(1349,3088755),(1350,9150593954294085918775),(1352,1116998267818156087),(1353,13651153631026661179442),(1354,8855279414832968810608),(1355,27808651491857247890653213),(1356,4464580488031405129753),(1357,1121528813467312242),(1358,1116976274834137143),(1359,10552375365460568563734),(1360,13825949754),(1361,6863008486290155315225),(1362,8892357580805304344770),(1363,10671570967),(1364,1288072926217814033),(1365,94002247481121952548454448),(1366,1441218405574565936),(1367,1589837195895308344),(1368,1359915),(1369,352295),(1371,7084369466306188484638),(1372,1116999922856960055),(1373,2398346976349900914710),(1374,1548461),(1375,1392809),(1376,11585073225236054728730),(1377,981904029939548275),(1378,968390482010374338),(1379,33853797130285256305639458),(1380,127558517047335),(1381,132506722107441),(1382,118211392880755),(1383,12765556771658043711519),(1384,986406529854464205),(1385,1085491220020134095),(1386,1693481561116835896),(1387,124255954870343),(1388,1396207697464320022),(1390,1116998272919207993),(1391,131954281111616),(1392,14430101706),(1393,8412728729038447247554),(1394,7084252354570109820987),(1395,8412710711340798935063),(1396,1080969475833340048),(1397,8412728726839155589314),(1398,7084401006900703273116),(1399,12349530262),(1400,1085481873298555047),(1401,1103501769634365555),(1402,68915597837597185557201049),(1403,309521584070549423609117614102),(1404,113643639274792352479641625),(1405,75264487681049130479779979),(1406,1085491219147604166),(1407,37783396443450693088903193),(1408,623997044324460254967786651763),(1409,16107913306),(1410,119310837670039),(1411,170978420654128),(1412,157786428899416),(1413,3579078226246335963158),(1414,1288077324264357913),(1415,837770146072289395),(1416,3394610777814538117142),(1417,1292566082363932698),(1418,26296350451642499535708185),(1419,1121520016703504534),(1420,1441220604597829661),(1421,136905372598448),(1422,188572754444368),(1423,3579064714900986707990),(1424,132505110650929),(1425,113647919311233919278841905),(1426,12550717579),(1427,8338892204898954502259),(1428,12618117935304398225478),(1429,8412589094906788896914),(1430,3579064711049407315982),(1431,29319808829436374502596625),(1432,1288061931101593622),(1433,3579060201952221806617),(1434,118211594543254),(1436,113260167520284),(1437,3579082731499056414794),(1438,3579082731499056414746),(1439,35063091961364546388115530),(1440,262466865186225991416331452422),(1441,75264192533143952200892568),(1442,4464359791307088150553),(1443,2066283061724846440470),(1444,3247018808627060531226),(1445,132506319249577),(1446,4612172457769041363000),(1447,3579060207452397428761),(1448,68009973379528992255787142),(1449,824250001945419890),(1450,65289927304997658451706002),(1451,75264524164657480039145532),(1452,1139547611097473229),(1453,12282150963),(1454,1288077325875011610),(1455,37782289463144991978414094),(1456,2515308503280075497729613917339700),(1457,1134992875118633051),(1458,13288915059),(1459,1121515066753458342),(1460,136904365760681),(1461,1044959372726902990),(1462,15168299143),(1463,136905574195416),(1464,12765561280205473407007),(1465,4464634540575601393744),(1466,1121530461929537689),(1467,73752592536779443454320793),(1468,207262304403512),(1469,113812004331655),(1470,193528073035864),(1471,118761685926095),(1472,136905372827856),(1473,554661820739554943554306932761),(1474,1288072926217846801),(1475,1445687918059560982),(1476,8412701702492075344017),(1478,13651613032275862511698),(1479,72846488431799447537066040),(1480,7047012391),(1481,37782879880561336984756250),(1482,1859771),(1484,708174246064032567532456902743),(1485,37782289463144991978414102),(1486,2398342468350616248334),(1488,34758794281953104282992662),(1489,7600896314770914394139),(1490,277331515939597768003812868140),(1491,33853797089752859659304994),(1492,86749319824808420141703193),(1493,76171218975291343134793915),(1494,1117024664151580787),(1495,12765709898993713274909),(1496,15167463463),(1497,972895731106177177),(1498,235851754438736),(1499,102816619348115),(1500,132506319397062),(1501,132506319511753),(1502,16712016078),(1503,132506990485703),(1504,132506990485680),(1505,138554640179401),(1506,222104033484806),(1508,15168250022),(1509,126035128903319903525101618),(1510,1135043461982617789),(1511,1585335794821431325),(1512,132506989699153),(1513,118761685434503),(1516,132504104665261),(1517,118761685508231),(1518,4612172460518827057181),(1522,9187505488733838868674),(1523,136904365957321),(1524,1044959372928270542),(1525,9187505488733100589209),(1527,1121523865061171353),(1528,1441220604597854264),(1529,1441220604597854256),(1530,16711958697),(1531,3579060207452397232153),(1533,12483747975),(1534,37782510941183410327478320),(1535,75264524164657480039145531),(1536,138554640113865),(1538,1121530462130856089),(1539,1441220608355999797),(1540,132506722214096),(1541,127558517186767),(1542,1080947477815173175),(1543,972895730905047175),(1544,14020088512500852293692),(1545,93696068076206599713513494),(1546,1288077325875011598),(1547,13892198475),(1548,1026942225639629000),(1549,8855378513267701153960),(1550,1135039612819472587),(1551,1121528812796502221),(1552,623997044324460250020454170818),(1554,104577839258251313914986555),(1555,14430109903),(1557,1441249195926757435),(1558,87421510426771),(1559,138554640031945),(1560,708174245916458614943049252976),(1561,1666430276136091730),(1562,5050894460773731803735194545209366),(1563,1585333595798167632),(1564,1121528813534765263),(1565,13893189767),(1566,37783174906860530037088278),(1568,127557241716871),(1571,118211392790675),(1572,981898531844964490),(1573,1117024664151597254),(1574,34760233285634986286137366),(1575,136903694557337),(1576,8744783628215493673154),(1577,12618090910408166268950),(1578,12618090910408166268998),(1579,37783396492985339442855992),(1580,34759975017706601956188174),(1581,972895730300936330),(1582,27808651550416138681237526),(1583,1288061931101593614),(1584,123708951314577),(1585,1139547609419415733),(1587,2066283061724846432270),(1588,119307683184793),(1589,72846340947973834647601346),(1590,136905372745926),(1591,9335137992516986142927),(1592,1121528810648805542),(1593,136904768463029),(1594,37783396492990288788676637),(1595,12765561280206010277917),(1596,136905372598441),(1597,116009685147786),(1598,963857191877664907),(1599,113261912350774),(1600,13825916982),(1601,986399931039309878),(1602,4612122915974116933661),(1603,68008792684306785945231414),(1604,1116992773347090489),(1605,1441187618846277661),(1606,68311614263863674535338006),(1607,9297978754048064987190),(1608,14020088505352482938909),(1610,4612172457769041354800),(1611,123615100291544634567647238),(1614,68917073725758914401157277),(1616,1441187618846318617),(1617,130306088231117),(1618,13651153631026661310546),(1619,16107618358),(1620,3579078226249758760989),(1622,16174629009),(1623,120407194804371),(1624,13872514559911175979096),(1625,981904030141407378),(1626,11585037204685372932122),(1627,5030634339232522523744896724230296),(1628,16174653610),(1630,132506252337354),(1631,2398346977998698528794),(1632,12483608714),(1633,121509995208909),(1634,8412710712440109203650),(1635,131957301805227),(1636,1139525068826968235),(1637,873796744135131270),(1638,9150296712868308394014),(1639,119860660584586),(1640,12483608731),(1641,8080619775119255486618),(1642,873791795997261958),(1643,106662426919046),(1644,1695939),(1645,1085490666639949976),(1647,118211392962699),(1648,124259244040358),(1649,37783175050993312446734358),(1650,111829918476942290041921591),(1651,15369437304),(1652,12550774929),(1653,11437499272096421175334),(1654,15369691343),(1655,711652309847171095),(1656,136905372598445),(1657,128106997612625),(1658,309521583664748076134960439321),(1659,963870386017198219),(1660,8855446076609772437648),(1661,136905372745894),(1662,11585118260682304167978),(1663,9335079445721964478671),(1664,121510666264714),(1666,12617969311018801094687),(1667,9150449851754554531870),(1668,3209985700644520189966),(1669,96719895442927891903873054),(1671,125357279051953),(1672,9150449853955188408377),(1673,1026919682899542184),(1674,34760196396652087829258266),(1675,56826413423925238221193362),(1676,810742502202261534),(1677,963876435344416913),(1678,864790096045736000),(1680,1135039612819210412),(1682,102815008735379),(1683,102815008759955),(1684,16174653606),(1685,1017931177355690118),(1686,995415378779332754),(1687,10201194520),(1688,1441927),(1689,12282314887),(1690,132506252337328),(1691,72846340947976033335263408),(1692,8265123232005697019962),(1694,118209782366343),(1695,4612122917624928157722),(1696,1121530462130987175),(1698,56826413423925238221193367),(1699,127556369473702),(1701,1008923428546789520),(1702,1515689),(1703,72846193360509896266252482),(1704,9335174027362191507637),(1705,34760011924705551143452694),(1706,9150548933144977547322),(1707,9150404799260976144438),(1710,4464621025927757307960),(1711,1117015863091470423),(1712,48060446713487482973331513),(1713,10469908508),(1714,8080547694432385982598),(1715,1117015867252736089),(1717,1008923974476578905),(1719,4611951758295274070038),(1720,13825671192),(1721,1908905),(1722,1135044011469701289),(1723,1121522216330772632),(1724,752181411381821518),(1725,5050884557558932928429125058838662),(1726,34760196392146838867107869),(1727,1008925627905581208),(1730,1117016966831923339),(1731,130305752514731),(1732,86869069742110),(1733,16175112368),(1734,1585333595798208599),(1735,68917073743777711762563266),(1738,11812429963),(1739,1117024664151195814),(1740,136905574195384),(1742,828762948898177171),(1743,4888573282713417055802934101672075),(1744,125356406571176),(1745,1116991675178483832),(1746,1860035030454681622),(1750,131953946189936),(1751,846816880043695580120248672326),(1752,968374535332282392),(1753,1085495617194115249),(1756,6715326496793754263686),(1758,37783211917454912755327005),(1759,8892272009660182266008),(1762,8412584596256037666984),(1763,124806650757288),(1764,1117024664151318696),(1765,8412557571359201657000),(1766,1026919682631073959),(1768,9150566931049000927325),(1769,7859263338288086687922),(1770,9150404784419448447030),(1771,136902151209129),(1772,9150548930945954291766),(1773,15168225463),(1775,130304208887976),(1778,864770300876505137),(1779,12349530290),(1780,114363102224523),(1781,16175112385),(1782,8855446076609772716209),(1783,12953403561),(1785,9187577554575019221164),(1786,118209849516191),(1787,11437499272096421175318),(1788,98967590600810),(1789,1026919682631098536),(1790,927840490828922958),(1791,74961702814812763639717946),(1793,11811512359),(1794,34759827313132582266462237),(1795,123708011003928),(1796,12765583798204147130397),(1797,34759827313132582266462234),(1799,139104396050625),(1800,10551947470167238500377),(1801,1085495067438088337),(1802,15034073184),(1803,1026926830597660840),(1804,1400667868462891030),(1805,102266393952391),(1806,119860592730202),(1807,15827824379233628250182),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,1441187618913443865),(1811,9187311814154826997899),(1812,12282306705),(1813,16711983320),(1814,96723363592932890121797680),(1815,1121530462130839705),(1816,12685017261),(1817,29319808829440772280672285),(1818,12618469225971206258775),(1819,122408351372412926619615298),(1820,1855551770315939888),(1821,123315045737123898500644930),(1822,6863017558368784269427),(1823,9150404794861318774800),(1824,161630893957143),(1825,136355549823142),(1826,123617129618052973334986786),(1827,9150666030035837517881),(1828,12765664862997775466522),(1829,1135030811692597272),(1830,213857696276486),(1831,1585335794821455952),(1832,8265136755452319170704),(1835,9298239962829606625341),(1836,1085497267669303441),(1837,1135039612819472591),(1839,15975398314228970872870),(1840,1121528813467590832),(1841,8855419025868774957083),(1842,10670530583),(1843,123314123386407213708361757),(1844,48059413533649632317866039),(1845,8043708243427744768027),(1847,1396207697397170198),(1848,206716307021912),(1849,132505111486640),(1850,136905372663992),(1851,8043744286519219970071),(1853,11843201539279130247199),(1855,20771215915288153484462613428554760226),(1857,1139547610023633080),(1858,927827291252809756),(1859,824242854582894622),(1860,113643491624268673533354039),(1862,4422040697331161645130067583959062),(1863,9150512902143969075257),(1864,74960116241692341310070841),(1865,1080962878159519856),(1866,111829881506892948957519927),(1867,1135026959979126877),(1869,1085487920612253835),(1871,12618550336945597931607),(1873,1026919682966642856),(1874,106113140604956),(1875,869262905857409130),(1876,1139543209829400749),(1877,9150512885652569923662),(1878,9150566947541339070491),(1880,72846488427326089177825432),(1882,9298275991627162722397),(1883,9298239962829606887517),(1884,5132046386948918432420138231324848),(1886,16712081603),(1887,7084369463005371957271),(1888,34759975017706603835285526),(1889,66499000698579723998519450),(1890,1085481872761684135),(1892,118761685901462),(1893,1026940026482229455),(1894,34758831188952601950732314),(1895,138554639917225),(1897,4543799551110257259754182165364767),(1898,8855401009271242760281),(1899,14497112150),(1900,1080972771884539985),(1901,47152719137436005583945787),(1902,7158160953350030549130),(1904,16174653579),(1905,1562782060006227994),(1906,36574249186331140179812377),(1907,8117553800061904306330),(1910,188030850195478),(1911,963853891262038105),(1913,9298167937122211668057),(1914,1585335794821455960),(1915,11585118260681968443421),(1916,1044959372726878408),(1917,9187564040476729917640),(1918,11806479223652350386231),(1919,16644964472),(1920,1139547611097399465),(1921,74961665921321318558793817),(1922,9150666047630171045977),(1923,9150593984536695742522),(1925,139103254085722),(1926,12483379239),(1927,981871590654828571),(1929,8855419042361449373723),(1932,34760196392146838866862102),(1933,113809252499590),(1934,63475689917244338323857497),(1935,9150427321111833264248),(1936,11437526291493953937430),(1937,3357676757270472679438),(1938,72846193301955953345216706),(1939,1392689),(1940,8117553796213210980506),(1941,14698201226),(1942,14698340487),(1943,7969961827574884679814),(1945,4464621025926280839193),(1947,136905372827821),(1948,14497276099),(1949,1974441),(1950,139104932995245),(1951,8043492038211044360221),(1952,564568668072129022462250311874),(1954,68917073739274662092333259),(1955,118211594543127),(1956,13909362977973501091862),(1958,981898531912073351),(1959,9150512907648506642489),(1960,1121522214183026840),(1961,1085497266461343889),(1963,616566985683652374254644019352),(1965,8855279415932480438384),(1966,981898531912073354),(1970,13825998912),(1971,74961665804228828026634297),(1972,113259496685702),(1973,10552501480541370179610),(1974,1392775),(1975,37783174879836731571675161),(1977,16174629033),(1978,12654984380961251581974),(1979,284752808613717738307371589654),(1980,284752808613717738307371589657),(1981,9298140911124588765262),(1986,1000285777286429109445917474850),(1991,3210102802481504575502),(1995,8855446079355061403737),(1997,96723363809152957745594416),(2001,1932106369059192849),(2003,16711704688),(2005,12618009843414642122777),(2007,123157852455002),(2008,113812742561930),(2009,12685107376),(2010,842270998464381082),(2011,12282192011),(2012,4464634536726975143992),(2014,1359921),(2015,8264843959346414444571),(2016,7505105637502890508614596360028190),(2017,64987511238522682488291475),(2018,1135009371148263485),(2019,1085491219147350155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23023f8c0ab029d 0x17dc4408e8f1cd6 0x2a6401648c186b2 0x2940db87e91776) (w 0x23044408903029e 0x3ec1f381430bee 0x1a8434080450092 0x7140dc86510d3e)) (q (w 0x167c2c8881d1656 0x2daa052c00b001e 0x16e458d8b6f17ca 0x179c40e821d014a) (w 0x1a6400785910b3e 0x2b2052c0ad0ca2 0x23047b241b79c1e 0x179c05641438286))) (q (q (w 0x50c33b8be917ca 0x1a0407d82930702 0x2cac0dc86990d3e 0x6dc005800f0b3e) (w 0x1a842c889c70b5a 0xf9e32880a50b6a 0x2ac0568d371d71 0xf9c33c829d0286)) (q (w 0x6e410e8b2b036e 0x271c2d585ad04ee 0x1a8434c80a50b6a 0x16442cf86510d02) (w 0x7d4005800f01f6 0x3d3c3148a7a814b 0x17dc3e18f650c6e 0x24bc07d85d90e8e)))) (q (q (q (w 0x1f742da831304d6 0xe243038d310336 0x16444c385bd1bbe 0x17c43d1840f0bda) (w 0x7dc18a83110d06 0x1d0a0a1c211014a 0x1f0c31b880d0a86 0xae43a385f70aca)) (q (w 0x1a2407d814306de 0x66c3ee892f080e 0x377c1c486071a62 0x17b42c889870b7a) (w 0x1a0c2f887a3081e 0x2940fb83150622 0xf5c40340a58422 0x2d8a07dc8c3116e))) (q (q (w 0x2d340a1c5431672 0xe0455080fb1f8a 0x377c14885f10526 0x8440fb86171a9a) (w 0x17640f480a505aa 0x31dc742851c81f7 0x1ebc6488562836f 0x18cc23581b713ca)) (q (w 0xb7c0a182250b4a 0x2a8407d824505ca 0xe4c4d985ed0bb2 0xa4c1c082890f46) (w 0xa440fb86170be2 0xb541088d4d1bbe 0x29430b8747014a 0x3ee05281ff0aca))))) (q (q (q (q (w 0x185c2f6859f0215 0x7fc2b2426b8422 0x3d921c0c0a50523 0x1a5c18c8321146e) (w 0x135c2c58e150a72 0x16d455087470cde 0xb542f685f10bb2 0x84430b87a3080e)) (q (w 0x1e7c1c080a501f6 0x26c445b43d78f5e 0x2a8471685f7120a 0x3484114824507cf) (w 0x17b416a871d07ae 0xf5e05282110c2e 0xc844bf851b0615 0x103e11482451eca))) (q (q (w 0xc6419082e51ec9 0x20c405a830b0fd2 0xa9c058815b14aa 0x3c0f481b91656) (w 0x16f655080490016 0x89440e840f0bad 0x17642cf85f70b7a 0x8442f681f703d2)) (q (w 0x1d1c16a8aa103fe 0x20f2207c0a50c2e 0x2d8c08e892b02c6 0xc844bf830b0a72) (w 0x176411482451eca 0x2a8410885ed03d2 0x29430b874705aa 0xc8417288c28b7b)))) (q (q (q (w 0x2d418587f50632 0x2c40ad8a55023a 0x8940dc8b2b054e 0x2a843a3840f0b7a) (w 0x27f438787811902 0x17b40f4859f07ae 0x7dc024800b001e 0x9ac16a86170422)) (q (w 0x3ee1c080a501f6 0x6da1c0c3c51e9d 0x50c235869713c6 0x2a843a3833f0c66) (w 0x2f341128ddf0b4a 0x914126861504de 0xb0c1c08a370632 0x2c2f685d91902))) (q (q (w 0x1e8c203839303ee 0x9ac16a86170422 0x159405280fb0572 0x3ee3e180a503fe) (w 0x1c3c3c0840f0b79 0xae41f3871d13fa 0x2a146cc8df30452 0x3204327892f0b72)) (q (w 0x101c63c8ddf1492 0x8442f680fb0f46 0x159405282d50c2e 0x328a052c0a503fe) (w 0x29410887a3088e 0x1cf44d7892481f7 0x1fb438980a90f16 0xc7c12b8b4f060e)))))) (q (q (q (q (q (w 0x204448c88bb110a 0x3d42c041b79142 0x232440f853b1952 0x22bc4a088711262) (w 0x36345108c54849b 0x3b32135c53b09be 0x22f44438113063e 0x9be13588a31ece)) (q (w 0x137c4d78a0718a9 0x200c409880704ae 0x11cc126826f100a 0x1d5472f8a3884df) (w 0x2fac15c8c5508be 0x1c6cc84d70962 0x9dc3f881b704de 0x2b840e28b2b005a))) (q (q (w 0x1a0430b841103d2 0x179c34c869f0d42 0x3f1c02280490016 0x10b4007859f18a2) (w 0x383c6c3842b0736 0x1dcc11281b90c0a 0x1a0c0fb80a51bd2 0x332207dc21101f6)) (q (w 0x3ec66385ed080e 0x3142052c211014a 0x167c1c983890802 0x6de3408b0281f7) (w 0x9be4988e09103d 0x3ec2f782170445 0x60442040fb814a 0xe061568224842f)))) (q (q (q (w 0x294c3b9895d0d4d 0x2a045828ccb044a 0x297c15a82b112b2 0x1a0c30b85910b66) (w 0x95c55883068563 0xad634185870c2e 0xad418c80fb0d4d 0xac4056825d198a)) (q (w 0xe6c62a87550d7e 0x16b42d98bc90ce2 0xb426b859114be 0x339c30b81b70d06) (w 0x19d42d640fb8cca 0x3ee30b859101f6 0x164407d8ce10159 0x39458640fb8c2e))) (q (q (w 0xac6122881481cb 0xad60b4816f15b9 0x1af2109c213069d 0x32721a7c0b11d92) (w 0x97443f888b1436 0xf166538c8108a2 0x169c3d184010849 0x89422a8e131ea6)) (q (w 0x159429d856287af 0x101e161835e87cf 0x1a9a207c6350cd5 0xd2c1e583c71812) (w 0x6c42ae85e906a6 0x14445738c8c86a7 0x23b455c86a70ad6 0xdfc1bd838b0712))))) (q (q (q (q (w 0x135c1a9855d070e 0x16442f481b30362 0xd4e79e834b0c82 0x297c1bdc5f71af1) (w 0x3c009838791c2 0x2efc5dc40098012 0x6cc004856c8713 0xe2e2f485910712)) (q (w 0x1b8c4b4812314a9 0x3d941618df70e16 0x2a840588b7f0b22 0x13445bf856516fe) (w 0x228c7838978878f 0x1f843f58175085a 0x19a2212c8971a22 0x275c26f858317a2))) (q (q (w 0x117e3dc879f0f26 0x2952258c585106d 0x117c2588ad302c6 0x33943ca86e51336) (w 0x1a0c14f8789084a 0x3cf431a83530c82 0x17a41a5838b0d4e 0x2b4c70e44258976)) (q (w 0x246426f897888bf 0xb0c3f5842d08be 0x1a0421288bb123e 0x1a9c31a83530c82) (w 0x10962f4834b0716 0xa7c21283c70041 0xd4c32086830d02 0x3cf40d8865f0952)))) (q (q (q (w 0x17a41a5838b0d4e 0xd4e77088d28697 0xd2c3e1823b0c1e 0x185c79e85e90d02) (w 0xe6420286a68697 0x2f040d981b10cbe 0x381440f438b8bd2 0x20d21e3c843115e)) (q (w 0x29dc53384df1a2a 0x101614f82571e1e 0x228c16d8e331051 0xa7c01088051142) (w 0x299c79f87fe85b7 0x95c787840514ee 0xa7c01083c705b6 0x1a9c253838a878f))) (q (q (w 0xf1c4ab84cf09a2 0x604082816701fe 0x185c75482b905f2 0x1a741a282490d06) (w 0x17a40d581b1053e 0x1342124c34b0d02 0x1c743d242f98956 0xa9414089fd1eca)) (q (w 0xa0630b82570d06 0x28d423084ff05f1 0x116c55082810162 0x92c7a9861300da) (w 0xd2c2f481b30316 0xbe2125c6830492 0x2a8217ccbd303ce 0x117417c80b10502))))))) (q (q (q (q (q (q (w 0x3ce4309860f068e 0x92c27d81411cb2 0x1a0c1a585e90366 0x6ac14f81b105ea) (w 0x79c08341418492 0x2f6c17c84930112 0x1f0a125c0d11766 0x125c140c7a90cde)) (q (w 0x1a9c22383191542 0x92c26b832309fe 0x6cc309860f0b6a 0xbd434186810bd2) (w 0x255c12481ab053e 0x34451a86170362 0x5060a081650476 0x20a20d5c26f1249))) (q (q (w 0x2a82125ce2119d6 0x1c744798a551336 0x92c38589fd0dc6 0x5a42288d2b0372) (w 0x9be14f80210b22 0x137c675870d0501 0x1f0c5508e150372 0x9bc77088d31a56)) (q (w 0x34c4309860f0b6a 0xd2c34085e90476 0x185c2c886830492 0x50614f81410042) (w 0x183c2fb83531e9d 0xa7c0a08a910476 0x50612486810bd2 0x1e92137ccb71b7d)))) (q (q (q (w 0x20342b38e6b0066 0x183c1378aa11eca 0x17a42fb823b0c26 0x185c341834b0d02) (w 0x92414f814115ba 0x1e9418f803284df 0x206446188a90226 0x2b7413782f5923e)) (q (w 0xd2c340829f0282 0x3cdc30b86830492 0x3efc48c41418bd2 0xbe6089892484df) (w 0xb0c1a2cb790cd5 0xbe617c881e8697 0x1e641ee85d10bd5 0x26c36286c90e76))) (q (q (w 0x1e423882c30582 0x1e941f980370506 0x52c0a48c770a46 0x1b5c3af87910e3a) (w 0xc2438a87130e1e 0xde12b8113063e 0x1e61528e410545 0x75a04dc99f1eed)) (q (w 0x222471b8dd50efe 0x5264b6889310fa 0x12320ebcd731b41 0xa2c1384283894a) (w 0xd4e76a87d28517 0xe2e1c8859d1df1 0x3a521e3c63710a5 0x2daa1f9cceb14f2))))) (q (q (q (q (w 0x129c24644058b22 0x6a455c8848884b 0x22ac654881a88b7 0x385426f87c288bf) (w 0x17841658e0888c3 0x124e455881b111e 0x144475e88150731 0x10b458d8436892f)) (q (w 0x2dbc14a862a886f 0x129e120823b1cea 0x1d4c4eb857f0f59 0x12c67808b428957) (w 0x37f2267c9a31261 0x2b412085118dfa 0x158e0988f688abb 0x4e478f83a9199d))) (q (q (w 0x1d5439286268273 0x11cc37584c51a4e 0x333c492839b0752 0x4e40ad80b119b2) (w 0x232c23983c68273 0x1c9420388bb0fc6 0x333c1cd87870eaa 0x35ac2f98f968ad7)) (q (w 0x1c7450884c30b0b 0x17cc72b45bd86c2 0x3a322ebc5bd14ba 0xf442eb880f14d6) (w 0x5b40af806f084e 0x4e22ebc229049e 0x175c2dc88c90d12 0x4c4693815b0162)))) (q (q (q (w 0x335c11481e30736 0x89c11285ad0b66 0x16445b68cd9164a 0x1d4c34487868273) (w 0x2c456e82a70e16 0x3c7c375815b1a4e 0x78e66c88930106 0x1d543868c0d054d)) (q (w 0x2d0c26b825d0986 0x6fc0dc821d150a 0x31cc7a88dcc8baf 0x2a141e645eb862e) (w 0x332c2f5821d0bae 0x4c4693815b0162 0x16445b68cd90016 0x175e2d3839b037e))) (q (q (w 0x33dc63480ff0cf9 0x175c78d8a33026a 0x2db41cd85a703c6 0x4e609c81b90b22) (w 0x298c305806f15d1 0x17f449541e38852 0x3ec22ebc5f3129e 0x16ac2ce81d703c6)) (q (w 0x1baa09cc5910272 0x293c5928edd176e 0x78e66c81c516f6 0xa742f5c3930cb5) (w 0x109c344831107d2 0x16b4305859d03ae 0x75e2c882251c86 0x1d5438682a7194d)))))) (q (q (q (q (q (w 0x183c1cd87870bdb 0x1a240528ccf11a6 0x75c0dc821d0bdf 0x19946938add05ee) (w 0x2c0028ccb0162 0x4c40ad808519b2 0x22546ec899483af 0xc641cd856b110a)) (q (w 0x88c18b86890676 0x332c2c881d7157e 0x349c0ad8add0162 0x3364002800b0262) (w 0x78c01081390cca 0x15ae2c88b6c83af 0xf8421085a710dd 0x16441278d9f0676))) (q (q (w 0x2afc67b816502ba 0x2c945318a33026a 0x75c2b58f1b0dd6 0x8466c81390cca) (w 0x59c67b413983c6 0x35dc17641d79466 0xdbc0dc82b90bde 0xf860eb8021044a)) (q (w 0x24aa2f6c5ed0985 0x1f4c58185f30ea2 0xc441f082450b0a 0x56c0588d270042) (w 0x5843448a6b0262 0x75c2b58f1b02de 0xc5a1f0c13903c6 0x332c1f0822306d6)))) (q (q (q (w 0x15ac78d813102b6 0x33640f1813903ae 0x75e2b1815a8273 0x2eaa0f1c1390159) (w 0x4e40f1816f0d12 0x16d433541e38d06 0x101c44a43e18c6e 0x50e0a187468ad7)) (q (w 0x116e56e8d2708b5 0x50c2c2c6890ac9 0xd8438f8a271822 0x8a47b287c30e8e) (w 0x4e418c83391f66 0x36845c187f28bdf 0x17c668e89471b46 0x18160df855d0449))) (q (q (w 0xd5c0b1815d0be2 0xd5e09c83190bde 0x36822f7c1390c09 0x4e42f78dc70716) (w 0x161623985848717 0xef45d345ef8c3a 0x1e7c1ae87ab0cda 0x17bc3ca87b90e4a)) (q (w 0x17e47b285df0b92 0x1f0c3a38637015a 0xef62fb8f4f10aa 0x16d4392823d06b9) (w 0x8f63498a7b0f6e 0x2b42fb8f4f077a 0x1f0c3a386371eca 0x2b411e87c2877b))))) (q (q (q (q (w 0x5a4230423d8e8e 0x18dc57c866d0fea 0x1cac2f245f18f86 0xd742f782050b1e) (w 0x1ea43cf87250f72 0x2b42fc83fb0be2 0x2e9a2f2c7c30c6e 0x19b4335820509c6)) (q (w 0x1ed4392896d06ba 0x8f42f28c110f6e 0xef444688651522 0x1d1c7b285f90c6e) (w 0xe2c13c87c3015a 0x5211ec0210272 0xa9c449437b86f6 0xe2e4b6878b0cd6))) (q (q (w 0x3d9470a89ff190d 0x1dac2e187c30e8e 0x171c309842d0716 0x196c1c78ef90b6a) (w 0xa7410e80a50c6a 0x1a2404282f7062e 0x2c41bd8d2704ce 0x840eb845b0ac6)) (q (w 0x71c0dc81ad0b22 0x3854230875083af 0x5740b48a6b0aca 0x28cc67b86890162) (w 0x19aa0ebc02103ae 0x28444b684c515ae 0xdee1b1871d0e42 0xdea1c5cd6115b9)))) (q (q (q (w 0x18a21bdc5910b0a 0xdea1deca5d0bee 0x4940ad838b0162 0x1d1c7b28637077a) (w 0x8940fa82290f86 0x49601081d7044e 0x4940568f3b0a21 0x78c09c8357047a)) (q (w 0x28c43cd41258d06 0x164405681d79df6 0x4963418139024a 0x4e40928591164d) (w 0x2b9446541258d06 0x150c2d041e39f8a 0x1f0c38c80ac847b 0xdee6f5893a86af))) (q (q (w 0xe2e20389d91b19 0x183422885f711f5 0x24ea22dc59f0b3a 0x116e49b845b0be6) (w 0x144615c8a651d21 0x24ea2b1c4d70cd1 0x6e471044d589aa 0x27f42d6876d1a32)) (q (w 0x157438e8c0b0272 0x34742ce822906c6 0x166c0d981b5035e 0x347414f85111b16) (w 0x4e60d981b5035e 0x166c09c89c71115 0x3c0a09cc2d50b3a 0x160c26b8e2b19da)))))))) (q (q (q (q (q (q (q (w 0x11945f9872313ae 0x362c2168229048e 0x16741ca83910c1a 0x116c4948d1d0b3e) (w 0x6d40d981af10ee 0x271a09cc139114e 0x205a288c59d0b36 0x30c41d815d0dce)) (q (w 0x1fcc48e847313f2 0x6e41cd8b4f0d02 0x33b42d685ab0eda 0x229c12b824708ca) (w 0x34741ca83910b36 0x24a40d981b5035e 0x1674306842d08b6 0x4e46c582290b3e))) (q (q (w 0x4e20d7c5111116 0x6bc30b41b38d06 0x357209cc1390366 0x4e426a41af8586) (w 0x24dc2f9837a8273 0x1a2424a41398272 0xb7453641b385aa 0xb8c00081390726)) (q (w 0x2c7a000ce8701a6 0x442180d389be 0x293c2168a230736 0x3a1c41980b114a6) (w 0x23c24a848f106e 0x17cc305883e8003 0x20f40ff85910b5a 0x293c74380011bd2)))) (q (q (q (w 0x3a2000c1c5044a 0x23c00081b58386 0x70e509866e8003 0x23c0da42dd8982) (w 0x293c7e38a4a836b 0x40da8e8706f7 0x303c1bd871a8003 0x6d60478001098e)) (q (w 0xab633d82ad1599 0xab44218ccd1e65 0x20dc6d8882b107e 0x11fc25480d7037a) (w 0xab600084c7036a 0x35c0de81b50319 0x115421441b58002 0xab400084cb036a))) (q (q (w 0xbac4c98f24836b 0x1c6c0da8a4b0272 0x132c04784c7181e 0x1d72000c37f0002) (w 0x335a0dac969023a 0x303c215837f14a2 0x3d72156c08f098e 0xe62175c48f0726)) (q (w 0xd542c883d90906 0x4e42d9837f0d56 0x23c2d9819f05d6 0x228a156cc7b055a) (w 0xab2175c919036a 0x29a156c42b14a2 0x293c4e38dc90c16 0x109c2c88c05133a))))) (q (q (q (q (w 0x26746e440a787c6 0x239c25280a686f7 0x3a40d981ff0922 0xab4265808f0052) (w 0x5c416a8862814f 0xe5616a802c8723 0x13143aa86e50721 0x12541ca846b0736)) (q (w 0x28340ba88628723 0xe5623581b3005a 0x42a1ecca6d14a5 0x71411289cf15ea) (w 0xe5409c83d9149e 0x29c24784950722 0x3a41cd80010162 0xab4265808f0052))) (q (q (w 0x132c0ce80e88003 0xab4014837f0002 0x14b42154001811e 0x404780f10052) (w 0x3a6779895a814f 0x6760f18fc5112d 0x3d320f1cb1d0981 0xe4c00080f10052)) (q (w 0x29e04780a7091e 0xab6175846713b9 0x10aa175c2c11879 0x14b405383918996) (w 0xf665118226872b 0x10a423f8aa51495 0x4e4053837f0996 0x292c521822288b7)))) (q (q (q (w 0x132c22d85911446 0x21e222dc395014e 0x88a26ac885036a 0x14462c88a431446) (w 0xab469c81b51605 0x347138a28855b 0x4e40df8ce90c4a 0x10ac1e88171055a)) (q (w 0x10a4216851114da 0x2c462d802701ce 0x2bcc22d800108d6 0x132c4808591011e) (w 0xab61ca80a7098e 0xab41ca84cb07b1 0x18b460542ad814e 0x11fc1bf8ac50792))) (q (q (w 0xab605382ad184e 0xdfc6678f410851 0x4e415680a70996 0x3fc5148624872b) (w 0x114423f84a90b22 0xc073842913f6 0x29c26582ad072a 0x4e4047837f0002)) (q (w 0x164407e868a8003 0x384015847d19ae 0x41bf89fb011e 0x9c79540a78272) (w 0x40b480ed19ee 0x9e04780a7092a 0x3b467b8029199d 0x9c23f848302d2)))))) (q (q (q (q (q (w 0xdfc4fd8001011e 0x23c5a840278272 0x9c2658428814f 0x3f435580a681fb) (w 0x34b2013c0270002 0x38c047858b0a52 0x7fa053c001004e 0x32cc25280fd8922)) (q (w 0x9c071808f014e 0x6cc01640a78002 0xab600080e3011e 0x93c72187970c59) (w 0x7140f9822515f6 0x129466b81b3149e 0x29c22989fb08a2 0x9c0de80df01c6))) (q (q (w 0x4e4000808f06fe 0x29e07e848e804f 0xe3c1c98ded14a5 0xdfc66b803b014e) (w 0x38c06f8027011e 0x176c46540fd8002 0x22f446188c5112e 0x288425f4395900e)) (q (w 0x37c78d445b8b06 0x359a288c08f0002 0x29341cd845b16de 0x12a4529842d0c16) (w 0x2c401d80a7094a 0xab4067802708d6 0x4071851101fa 0x1dec1b1445b811e)))) (q (q (q (w 0xb443aa85118e4a 0x2dbc6af8931097e 0x109c55284a50952 0xab4235837f0162) (w 0x1fbc0de88bd01fa 0x4013845b019e 0x108452944bf8272 0x37c047845b10c2)) (q (w 0xe6c25f80270002 0xb440ee8754897f 0x2dbc6af89310982 0x12a424a86171266) (w 0x10ac55283e3094a 0x6cc45184bf0852 0x116c45e87ef10c2 0x37c07182ad01fa))) (q (q (w 0xdfc05881bd019e 0x9c000808f08d6 0x6e411340fd8272 0x77629683e88367) (w 0x302c1e48ded072d 0xe4c1ef848e855b 0x23c67b81dd08b7 0x6ac45741dd81fa)) (q (w 0x10a455282ac8357 0x9c047837f06aa 0x4e4265800101c2 0x131c26589010c5a) (w 0xab225fc1dd0a5a 0x309c6058d850b72 0x40708027011e 0xe4c23f83e90b22))))) (q (q (q (q (w 0x7760ee852d097e 0x169c62e886f1605 0x18b419d839b0842 0x11ac30b867b14d6) (w 0x88c55f822707a2 0x3fc25483e9009a 0x8401380b102ba 0x123c24a874d01fa)) (q (w 0x40ee80d108b6 0xf8c78d42ad811e 0x77404780cd055a 0x3cec74840cd8002) (w 0x1c941af8dd31dc2 0xd444078a6d0cf6 0x59407f8755033a 0x335c262815d02ce))) (q (q (w 0x2db4213839b01da 0x124447384a50856 0x11ac1bf80b10042 0x1a0406680270002) (w 0x1a240ff82770b22 0x3341c8808f01fa 0x132c262802083bb 0x9de23580b10736)) (q (w 0x1604156c6171d2d 0x393c496433b9256 0x185c5b789551606 0x148430b8a6a86a3) (w 0x34c48c88a304de 0xd440ae82d50356 0x109c216833b0be6 0x9c000846b0162)))) (q (q (q (w 0x841cd874d019a 0x123c254849501da 0xa4265808f03ba 0x28443b3874f147a) (w 0x33421580fd04ee 0x132427a89908003 0x18dc07440278272 0x1ea066c66b0cde)) (q (w 0x247c46f88651d2e 0x3f609c839881a7 0x13fa0d5c13913e9 0x4e44fd41dd8272) (w 0xcee09c8aea84ef 0x26321a8c1391655 0x4e422e437f8272 0xe6609c89908723))) (q (q (w 0x141222dc1390a11 0x4e4008445d8272 0x3609c800c8023 0x2f92247c1391841) (w 0x4e44ae44918272 0x12fe09c855e8953 0xe9a263c13917d5 0x4e42b643a78272)) (q (w 0x13fe09c898e8993 0x353a077c13901dd 0x4e455245058272 0x14a609c8c188a13) (w 0x344a296c1391a6d 0x4e4687455f8272 0x161609c8dca8adb 0x37ea2cdc1391b89))))))) (q (q (q (q (q (q (w 0x4e4765459d8272 0x176e09c8f248b3f 0x2b8a2f2c1391e89 0x4e44f345ef8272) (w 0xbc609c82f08be3 0xbb2302c1391b41 0x4e414342ed8272 0x181e09c8ea2850f)) (q (w 0x10ca227c139089d 0x4e46e644338272 0x190609c8d7a8c5b 0x2e22328c13918d5) (w 0x4e4028465f8272 0x19c609c8b0080a3 0x363a315c1390c55 0x4e470b46758272))) (q (q (w 0x42e09c810a8cef 0x1dba187c139061d 0x4e467f46998272 0x1a8609c89f08d3f) (w 0x125a355c139122d 0x4e425344978272 0x129e05c8f208273 0x88a364c23f1231)) (q (w 0x221c12482fb150a 0x337c0764249837a 0x386c0058d9502b6 0x3854076c22303ee) (w 0x9140de81670492 0x1b5e12282228493 0x9ba373c69d1509 0xc1c185825703fe)))) (q (q (q (w 0x2a3415387070e22 0x89455381b90dce 0x1b5c0f481f71b2a 0x228c0b081bd110e) (w 0x914124836f0632 0x914124836f1c62 0x24ac34180590493 0x1c4e0f28fae8dfb)) (q (w 0x1bf4499840d0492 0xbb45428cb88493 0x1a74157869d048a 0x7fc36442af848a) (w 0x2b843718f6a8d93 0xc2c0268e150e2a 0x43c11181e903ee 0x2854451833f1026))) (q (q (w 0x20dc4438ecf0cee 0xc640de82450492 0x285219fcbd9146e 0x2f6419f83410a7a) (w 0x3c2a19fc245146e 0x8940dc8571023a 0x285417287ef016a 0x92441b88a31a9a)) (q (w 0xcfc1b482b9048a 0x1a0c0de88870282 0x14f438989328a7b 0x18dc0ff89188dfb) (w 0x2d42b889ff023a 0x16d417281b90fde 0x221c6908a15044a 0x24c40de8249106e))))) (q (q (q (q (w 0x24cc1b482b9055e 0xcfc122853d14e2 0x38521b4c6fd1146 0x38140ff45719d92) (w 0x15c644385710042 0x13dc01086dd1335 0x24645358e151d92 0x204c194810f0ae2)) (q (w 0xbec0b980ff020a 0x24cc37e88a306d2 0x20dc443892b0a7a 0xae40de82af0492) (w 0x24ac02c8249867e 0x30c5c387a480b3 0x3dc53e80f885f7 0xca401a433f87ea))) (q (q (w 0xda62a1823f1e1e 0x14f61bb83791949 0x17640c08a6b0d21 0x183c16f81730d12) (w 0x1ebc15c866b0b6a 0x9142cd8a370f3e 0x3b3c31b853d0f72 0x199416a868311de)) (q (w 0x1bf62fb88cc8ae3 0x235412281e51cc2 0x23ac34e88ef0d12 0x2c7425e45718ae2) (w 0x114447588d909be 0x88c73986e7085a 0x1c4e122837706e6 0x1cae5bf80011d91)))) (q (q (q (w 0x1644248813f11d5 0x235429881ff07be 0x4040da87e51b72 0xdc41ba80b10002) (w 0x135c1d2829f06ee 0x1cf627f882d0e56 0xe5e27f80db072d 0x1cf2397c5b50e5d)) (q (w 0xe5c1b8872b0646 0x34c444c871311a2 0xc8e2b886fd048a 0x307c2b8c4910e55) (w 0x1a3c71287e48e27 0x202446c861d02ea 0x150c29c87250f1e 0x1abc62e87550e9e))) (q (q (w 0xde41ba83730186 0x2004092468f86ee 0x22cc25d868f105a 0x1a0c47782d50646) (w 0x19ba347c68911aa 0x23ac161853d1516 0x302c61c84d70b6a 0x23bc34788d10e56)) (q (w 0x1bf419188b30d06 0x2022347c2d50b22 0x4240ae8ac1063e 0x2e441687e502b6) (w 0x1d4c35780b10186 0x188c3ca87930d7e 0x1cf61bb837904ae 0x135c475842d061d)))))) (q (q (q (q (q (w 0x32a429d84df0a3e 0x359440488d911aa 0x5740b481c7037e 0x56c3f2810919a2) (w 0xdc41ba80b10172 0x22cc44c873d06ee 0x235228fc68f0646 0x334429281c71aca)) (q (w 0xddc1b883750212 0xb0c3d288088e87 0x3fc73a88eb02ba 0x226419188b318d2) (w 0xb0456c474d82b6 0x1d3467b87e51982 0x1c3451e874302b6 0x1abc3aa874f0e4a))) (q (q (w 0xc8c459829f0a3e 0x259228fc4bb0d1e 0xb047128b0d0602 0x2d74180835e8e87) (w 0x125a180c8b312ca 0x12bc60088ef1856 0x168c6cc8e750c96 0xae416188eb0b72)) (q (w 0x1c343a187e50602 0x1abc3aa87250dca 0x1cf428f882d0186 0x226419188b30976) (w 0xd540ee43018d1e 0x125e39583a506e2 0xe9421484550319 0xc04468849702a2)))) (q (q (q (w 0x2bf2257c3230dfa 0x6d446a84af0bca 0xdd424b87e5016a 0xe94347889906ee) (w 0x1bf418088d10e56 0x12be0dc8a04892f 0x2c406885b10fca 0x13fc21482290c16)) (q (w 0x125c41683a7072e 0x22cc18088d1074a 0x2b3a068c6fd0646 0x2602180c37706ea) (w 0x34446f432389ae 0xddc1ba887281a3 0x9141b188b2892f 0x10b42da86150452))) (q (q (w 0x1d9c3cf85830cde 0x12f43aa8a110e4a 0x147e1bb837309be 0x19ea207c5b5081d) (w 0x13e439545a38c9a 0xddc1b98b288bcb 0x1a3e2f988de8c97 0x44c357c1631011)) (q (w 0xdd41808525105a 0x1a3c471452586ee 0x20b2068c0d10d1f 0x1a7c2c546af8d5e) (w 0x1cf608282fc8dfb 0x8fc18086af11b1 0x1c3c4f28a27092e 0x8a41ae871d0e3e))))) (q (q (q (q (w 0x71408582250572 0x22cc16a88990642 0x23bc068887d037a 0x185c46f81ff11aa) (w 0xb8c57743018d1e 0x2c427088eb0fca 0x234477684bd0c96 0x34443e837706e6)) (q (w 0xdce18f872c86bb 0x125e39584a913e5 0xae43c78c331bcd 0x23441ae851f0e9e) (w 0x23342dc8ce111d6 0x271c2f985f711c6 0xc041bb83790b22 0x34443e81c511b2))) (q (q (w 0x1c947de836286bb 0xd761ae88de8a3f 0xe9439584f10731 0x192e2f78ad289e3) (w 0x1d4c1d2832315a5 0x1e4c47188cd0a66 0x14f42f985f7167e 0x23544778ddb0c6e)) (q (w 0x1a2434188df0b22 0xd741bb837906ea 0x34443e830111d6 0x16d42b18ad28647) (w 0x17cc4e388cd11c6 0x14cc46f85910bee 0x1ee43cf87af0d2a 0x22cc31b853d0642)))) (q (q (q (w 0x21f4180835d037a 0x1d7c292437581a2 0xd7434088d50f26 0xbf40ba8aec8a4b) (w 0x28746f387570702 0x188c31a82510d4e 0x372440e85250c3a 0x16445e4899d0356)) (q (w 0xc8c44c837511de 0xde41b888eb038a 0xd7418081bd06ee 0x238a191c0d110fa) (w 0x237c2c88cfb0be6 0x34443e81c50602 0x25ec77a40d18646 0x54c4b0835e8603))) (q (q (w 0xd766d688aa8647 0x19bc336863b174d 0x38406d88f086e3 0xdd6589815281c3) (w 0x2a8c3f04377823a 0x1dc43928bfd06c6 0x14d45b043799dea 0x302a1c0c0d10a6e)) (q (w 0x22ea1e5c72b0796 0x2552292c8bd1a7e 0x5e43e8453d8c2e 0x2c6c6a588e88ac7) (w 0x18ee27085828c3b 0x2b82347c9970afd 0xe9462546959892 0x1cac28086248d5f))))))))) (q (q (q (q (q (q (q (q (w 0x82435a87848e5b 0x1f400d83f1007a 0x2ebc291814b0d2e 0x279436a8a2702a6) (w 0x150c38e871f0db6 0x1284056407d81a2 0x23142f082a08413 0x1d0e340895487e3)) (q (w 0x22ac40d883f1ede 0x23fc25089108e9b 0x5fc3e88b8516ba 0x3bdc49687150dc6) (w 0x21a4340895500e6 0x206c41f808b1272 0x1d343fb88ab04ae 0x424099813b0252))) (q (q (w 0x22c50e888f01a2 0x9ea3abc1ff0122 0x1afc1b0835f03a2 0xc1411741d18e4a) (w 0x25ec6c6422f81a2 0x25944be866c84f7 0x1db61f288fe8ebb 0x5c43b7cd6f1035)) (q (w 0x8223b9c83f04a2 0x1400580131996 0x1dbe3b7883e8ef7 0x2c3c0c1c51981) (w 0x1c5c3b987f68f0b 0x88c0dc8229049e 0x6b40d881f71982 0x1e1444782710186)))) (q (q (q (w 0x7fc462815b107e 0x1400580131996 0x1dec48887571156 0x6b628b81b712aa) (w 0x3eac31d83b10739 0x325c3a989d70e72 0x3054154805d0e16 0x89c10781b9161a)) (q (w 0x1c5e06880c30822 0x1c5a39cc39b16c9 0x5ec3fb892d1f2e 0x1f44061876f02e6) (w 0x21a40ad8243107e 0x6dc4aa89110eae 0xdbc0de888f0a2e 0x9c40d8828903ee))) (q (q (w 0x1dec0d681bd0516 0x9440ff88ab0eda 0x1400580131996 0x9dc2c0892c835b) (w 0x16345644271885a 0x41c31182a903ce 0xe6c26b878f0f16 0x3e3c4ba86dd0dbe)) (q (w 0x7fc00280c3182a 0x1224488808908d6 0x23c3ab815b107e 0x135c33a8f968113) (w 0x34220f3c91112ea 0x4c0f380890572 0x20fc061848508d6 0x2444047875702b6))))) (q (q (q (q (w 0x9c421140898912 0x3e3c36d839b0ece 0x2242998527182a 0x20fc244891108d6) (w 0x121432f808f02b6 0x27e2044c0130eae 0x1a241cd8cc10372 0xf2456441e78856)) (q (w 0xe841ce842913f2 0x79c1ef80fd075e 0x16c35685910e6e 0x197c3e8808900ba) (w 0x21a4038800b0026 0x1214235841103fe 0x1d5c0ad883f0186 0x3442448911011e))) (q (q (w 0x79e04a8a1c8113 0x95c044408f811e 0x23c44781ff1156 0xdb414e40898d12) (w 0xd84462836b0ada 0x88c30f82290c6a 0x23e18381e90ba6 0x3eac31d839b1db1)) (q (w 0xa7c2f08d1b1412 0x2552138c9110162 0x9c434081610ad2 0x1c443c7871d011e) (w 0x27f4371875313ae 0x6e4154870b0e0e 0x31c0468cc10fee 0x56c05880db010a)))) (q (q (q (w 0x95c3ab89490016 0xaa2042c1ff1156 0x95c00587071e1a 0x23e05881ff1156) (w 0x14c41ef84c70cf5 0x2f2c5f38635097e 0xa7c4a482b91c8e 0x1a044aa88c50642)) (q (w 0x95c2c88c3d1156 0x22ac3408955118a 0x9c417587f684e3 0x7fc00980b1011e) (w 0x2243408955118a 0x30f2047c8ab0eae 0x1fdc138c2c1016a 0x23140478097013e))) (q (q (w 0x21441f88ab03fe 0x2243408955035a 0x3e5c07b408f8eae 0x1c2c10486cf02f6) (w 0x23c45581ff1bee 0x27c3fb80b50132 0x1d5c04481ad012e 0x375a04cc085107e)) (q (w 0x254c1a18e93029a 0x1fdc04c82b9058e 0x1d5c04b80a3013e 0x26604781ad0112) (w 0x189425f8f290921 0x5cc07583cb1e5e 0x4c002808f0132 0x1d5c04485910016)))))) (q (q (q (q (q (w 0x226042829f03fe 0x24440618d6f0e85 0x22ac12b85910e5a 0x2243a687f71036) (w 0x2160ff8085107e 0x1a240428785111d 0x2cc44f58372810b 0x23e04280ac8113)) (q (w 0x24b204cc4590f49 0x275c4c5414d82d2 0x22ac4cb8f1d0afe 0x254c0de85e1118a) (w 0x42406382b3029a 0x147ad80930122 0x24e6168121011e 0x48404789970299))) (q (q (w 0x102c27740c7985a 0x11c421e8439006e 0x3d44d085810926 0x248449c886909ae) (w 0x223c40d808f1156 0xde06888c51222 0x1aec01b81650fa1 0x3cc0b388c50bc2)) (q (w 0x147ad88ab0212 0x5a4208892d018e 0xde0498c2d0242 0x1d6a079c4730925) (w 0x109c1e88a970cc6 0x1aec07a8581085a 0x1784079861712aa 0x248449c8869118a)))) (q (q (q (w 0x147ad88ab0212 0x48401b881b011e 0x24c0638169125a 0xde0568167185a) (w 0x2c7a049c1c516a5 0x1912063c9111daa 0x9fc27284db0bba 0xa9426180670d2e)) (q (w 0x1c7c4fe8a11144e 0xb0458c86c30e3a 0x255446285431cae 0x58c30b816f1036) (w 0x24443ac80c7125a 0x2b4667839b074a 0x23c490800b1292 0x24c44780370fee))) (q (q (w 0x3bd429e40f381a2 0x3b547d58a110ece 0x10a41cd83a51222 0x1fdc0478921015a) (w 0x10b4049888f006e 0x1394261414d81e6 0x11b438e84411422 0x150c1608c5d1632)) (q (w 0x206c46283eb0eb2 0x5bc1e883e91222 0x109c1cd83a502c6 0x255405683e5199e) (w 0x10b40a6892d0c2e 0x2c049888f01e6 0x1fdc04789211272 0xd8a079c0d1006e))))) (q (q (q (q (w 0xb0439286d100d2 0x314c4b888c50eaa 0x364058888f02c2 0x1fdc047892102b6) (w 0x3b543e88121006e 0x57c01b80f31222 0x1a40b1892c80d3 0x117c0588d2480d3)) (q (w 0x24b47cb89970ea2 0x2444239803702da 0x1a4047892101e6 0x1f4c0de818e829b) (w 0xdc04789111f2e 0x8261608098835b 0x223c104816f1189 0x4940f88fb48517))) (q (q (w 0xa2c455815b011a 0xdc3fb80d90eb2 0x5340d6881b1222 0xa2a046c0f300d2) (w 0x223a06cc29f0172 0x3d6c45580d9143a 0x6b4046808b0122 0x2444034881b029a)) (q (w 0x3cc01b87f7000a 0xdc06d84fe806f 0x276c5f84037815a 0x8fc4a440698a72) (w 0x23616087a48117 0x22e30b808b12a9 0x2464968f970d1d 0x134206cc68312a9)))) (q (q (q (w 0x2444065848b09f6 0x101c4b08c1481e7 0x2dc2a98910829b 0xc84059832311fe) (w 0xdc41f808f1242 0xb544558f130a7a 0x1fdc01b883f011e 0x1f440bd88c502ea)) (q (w 0xa82059c2b902f2 0x6b64558f130642 0x223c30b895505aa 0x20fc04780b30517) (w 0x23140ba87f7006e 0xc8429e40b382f6 0x9b40598de68567 0x5ec3fb88c50516))) (q (q (w 0xdc41f808f02ea 0x2e1427f88fe8167 0x1b8c2b18037107e 0x231400580dd1316) (w 0xdc41f8f13037a 0x2e62145c8ab011e 0x3c4c4c586e302ea 0xc840478037107e)) (q (w 0x24440de88c51156 0x231445583210516 0x7ec37b42eb837a 0x175416682c90e3a) (w 0x6d43fb86db0086 0x3240a983770646 0x244423982eb0162 0xc8405989390516))))))) (q (q (q (q (q (q (w 0x22ac01b883f1e26 0x23c49081bd118a 0x2c5c17e40439b5a 0x287404a82631a9a) (w 0x2bbc00580dd037a 0x153a04ac00b01ba 0x282c1f784c109b6 0x2dc36f8479036a)) (q (w 0x248449c84731732 0x3443fb88ab107e 0x7ec04a891083f7 0x5142bc8037011e) (w 0x10c4aa86830166 0x1e3c672404382ea 0x17dc39588fe812b 0x3c4c5d041fb9292))) (q (q (w 0x13e45d642639156 0xb0413181fb172a 0x21043fb817b118a 0x2cc021888f02ea) (w 0x7ee0478037107e 0x1c9437286d103a5 0x314c62c875500b6 0xf546a9428b81a2)) (q (w 0x1aa41cd885b0a7e 0x23fc4a4805d199e 0x2c345548c150236 0x24e443480710016) (w 0xdc41f808f1242 0x6e439c42eb81a2 0x282c71084c505fb 0x11cc17586df0f16)))) (q (q (q (w 0xb0414584e509b6 0x5ec46281790fa2 0x2cc021888f1082 0x23c4908037107e) (w 0x5d43fb88691272 0x98c06c81fb1222 0x21040bd88c50582 0x10c44781750fee)) (q (w 0xdc41f808f0166 0x106421588fe8087 0x392426283d10736 0x1b7451e892108e6) (w 0x398c0a986df1416 0xdc41f808f0086 0x36679780ac8167 0x2c009800509f2))) (q (q (w 0x391c0c087f683f7 0x19943418263058e 0xdc41f808f053e 0x7ee0fd89528517) (w 0xa2e05989110516 0x7ea175c5cb1291 0x148c17586911286 0x248414589550a86)) (q (w 0x1b745138a3d1036 0x23c0218e6302a6 0x2cc4888037107e 0x210427d80d88167) (w 0x30c48880130016 0x1401b883f0166 0x36b4047868a800b 0x52a059c005111e))))) (q (q (q (q (w 0xd742f08c8b00ca 0x1fdc0bf87d11b5a 0x1d8405b87250db2 0x20fc2d08555104a) (w 0x11cc0de88c51036 0x22ac2f0885e80cb 0x1444781bd118a 0x2c404780431cc6)) (q (w 0x2cc3418037107e 0x3245c68dda8167 0x162c47f8453030a 0x131426b839b0832) (w 0x1e3c5058e4918a6 0x54c36e86df147a 0x11cc03285330166 0x23c41f8e631242))) (q (q (w 0x10c002888f037a 0x1abc0564065806e 0x244427c85910167 0x79c26840d980ca) (w 0x194488800b01ba 0x19606c8005111e 0x291435940d98c2e 0x1b6c13e832d0e3a)) (q (w 0x21ac17d8b470646 0x3764478e470186 0x391c05685a30ce9 0x223c06183230572) (w 0x32450e414b918a 0x395c0a5818584da 0x3cc0c088c501b2 0x20fc0218e630026)))) (q (q (q (w 0x366032808f006e 0x231449c886901b9 0x5fc3e88181030a 0x36427d850d1222) (w 0x398c40d892100e2 0x23c01b883f0086 0x13dc36e40d980ca 0x12a414380ac81bb)) (q (w 0x8a401d8e468297 0x13dc38f8f9b1632 0x395c4aa881b1292 0x20fc7318921118a) (w 0x614350869e830b 0x23c0098533015a 0x616021803701b2 0xae40f3c0c30645))) (q (q (w 0x7ee12d867b111e 0x19342bb82771985 0x398c72b80ad03f6 0x23140c286170296) (w 0x10c03280d901e6 0x4c0478037107e 0x22c45540d98302 0x289c51e871105aa)) (q (w 0x6f444781fd0dba 0xfc2045c7f71242 0x3ce731888f05aa 0xb3416489ab06e5) (w 0x1b7419181eb0e22 0x244461880b7162a 0xb542a988ab0bc2 0x2b44a480f3053e)))))) (q (q (q (q (q (w 0x3643fb808b118a 0x398c40d893900e2 0x23c01b883f0086 0x391c0f3404380ca) (w 0xe02032c8c5111e 0x19b42bf8ef504fe 0x1b6c1d8896d0ece 0x2d244c48a670dbe)) (q (w 0x391c045c0c316ba 0x3664a9888f1272 0x3bd413f83b90701 0x1d9c336866f0afe) (w 0x2d1c36f86db12da 0x1342079c1531312 0x34435a414b8196 0x79e06886b6830b))) (q (q (w 0x1cc20fdc0d10709 0x34442d425b81a2 0xa1e068873284fb 0x1aa2145c0d10dd9) (w 0x34432242c981a2 0x1ee068807a859b 0x191a175c0d1192d 0x3445d2432d81a2)) (q (w 0xd760688e3a8687 0xe0a039c0d100e5 0x344541436b81a2 0xdce0688e6686db) (w 0x1c0a08fc0d1023d 0x34424d437781a2 0x74e06881d28707 0x18a1c2c0d1120d)))) (q (q (q (w 0x34424f406381a2 0xebe06885ce873b 0xc121e5c0d1113d 0x34473f430581a2) (w 0xfbe068860887ab 0xb2068c0d1067d 0x544233433f85fe 0x102e0de888287e3)) (q (w 0x12aa20cc1bd1e39 0xa7c25a44418976 0x1cac5618b3488b3 0x271c6d9822488cf) (w 0xf8c0ff8591038a 0x7cc12782248917 0x293c0e28e4316d2 0x1e5c1274493837a))) (q (q (w 0x1644249449b837a 0x16f2249c48b03fe 0x2c4114864118d2 0xb449f822516ce) (w 0x7146e481f30b3a 0xe6c5278ae100a6 0x10ac4b58e2918c2 0x6747db85910926)) (q (w 0xf8c005800f0006 0x122e24581ff037a 0x1a6400081c51309 0x7fc1f1800f12be) (w 0x122e34086890916 0x17b2249c3e315c1 0x28345ae449f95ba 0x283c41b44ab8186))))) (q (q (q (q (w 0x12fe74d818a896b 0x2a2441b854d14e5 0x341c41588450ffe 0x12d658f84b489b7) (w 0x161c65380c31475 0x6e426d84bf09cb 0x1a040ce8049044e 0x7fc08484930042)) (q (w 0x122c09e812d026e 0x136e2728a4a897f 0x135c26386bd0969 0x10ac1cd84bf0272) (w 0x365426d8447085a 0x1a04096819d001e 0x7fc02482270372 0x84084813d026e))) (q (q (w 0xf8c213848b0926 0xf8c0ce84db197a 0x4dc09e812d0212 0x124c01081ff0d02) (w 0x12411381b90916 0x95c50b8152825b 0x12d62c38a4b194e 0x12fe52580c3194d)) (q (w 0x4b41228021096a 0x7fc6ca82270372 0x424024813d026e 0x14c2024c4930916) (w 0x2c5368203014e 0x12424983e3084e 0x31c2f98d6a814f 0x5ac0be86bd163e)))) (q (q (q (w 0x10ac1cd8059014e 0x841f18427085a 0x358a063c48b0926 0x1d543728c311662) (w 0x11ac26285871496 0x5bc29886bd02f6 0x257c06385ef0302 0x124344842b0736)) (q (w 0x124c010800f07c6 0x169c69040c78916 0x9141128a19025b 0xf8c340842b018e) (w 0x4b60968224818f 0xd8c3108e2110f5 0x210a09bc7250e1a 0x3a406182571526))) (q (q (w 0x12f42628a1f1e0e 0x5f601087550f2a 0x4dc15c810715b9 0x12940ad89c902fa) (w 0x1a64055846b0002 0x261c2d68d9f0372 0x3409682290c16 0x122c010842b0736)) (q (w 0x7fc2c886890d02 0x3cec01784270a12 0x32f4001895f0926 0xf8c0248e9b018e) (w 0x13a055cee1001e 0x1aa096c1f3042a 0x13e096804f157e 0x306a035c4a91dcd)))))))) (q (q (q (q (q (w 0x8742d68e430b82 0x1644213812d009e 0x31c02483e303fe 0x2d0c24f404f8156) (w 0x5c40af86bd0aa2 0x95c3b1412d8042 0xd7c2c38ca70e3a 0x2a40368106826f)) (q (w 0x3222036c0f10312 0xae433e806d02ca 0x4b40ce8395026e 0xe6c630844f00d6) (w 0x1a243408427085a 0x6e405580c703fe 0x6fc215848b0b4e 0x124c005822506a2))) (q (q (w 0x13c11181e90006 0x1b600783e30092 0x30c4fc82570b0d 0x4653815b1496) (w 0x29c2f7853108d6 0x13c11281b900da 0x12434481ff0156 0x257c1cd84930042)) (q (w 0x122c1f1800f0856 0x22a477e894c8003 0x1264a7888d1186 0x9f2027c2c701a1) (w 0x18e412c806d8592 0x71463840a7854a 0xb0c609866c8153 0x16e409c861c8157)))) (q (q (q (w 0x3c60e28268818f 0xd8a096c71d06c5 0xfc18441378452 0xcc1b0403f860e) (w 0xb0405a82628067 0x6d43888cb482fb 0x2d7423981898dba 0x164439680210186)) (q (w 0x96612b829f1292 0x9a605884ff0059 0x22ac12b826314ce 0x1cb405643099e26) (w 0xb40be87f70b22 0x22ac12b8f1314ce 0xe5602d836a82fb 0x3e403a8017023d))) (q (q (w 0x14dc1c140758072 0x15fc2c183bb002e 0x1b3c4eb80f901ee 0xa945a380390e16) (w 0x34208fc0b518ce 0x15fc2c180170236 0x275c07c81531372 0x5e05a86cf0dc6)) (q (w 0x46c29b861b1679 0x1bfc16481fb04be 0x128c04e86c50d8e 0x3dc1df801900ee) (w 0xdda03bc27f01f2 0x7429b83b9014e 0x26e42bf85830236 0x1b4436d877102a6))))) (q (q (q (w 0xa9c13f80770d96 0x1e9c3858a870cde 0x13b405a811f002e 0x240c16387e880ef) (w 0x29e1418096813b 0x239208fc3870335 0x66e2f985f706fa 0x7420fdc0b10551)) (q (w 0x2ec433741d1840a 0x2844386879f094e 0x4fc1cd84c30eaa 0x97e16380b90b22) (w 0x9fe6fb86891541 0x1e7c33686370e8d 0x4fc1d2827f13fa 0x97c0108681058e))) (w 0x1ba213fc591037a 0x18dc550824918ea 0x2b43a3802b02de 0x37794aa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(2,8855450546118566215735),(3,1139547611097399374),(4,195),(6,98967590600843),(8,98967590600851),(10,80273610948714),(11,71281879755114352782148243267682295833),(16,14362787926),(17,103375185250551454533009480),(19,977399330532171927),(21,14429937823),(22,14362820694),(25,34759015660898587941142554),(26,69288159443515200121044408734784372753),(27,131952066846832),(29,1499312),(31,1414163272303001611),(33,131956496031856),(36,96723363845181756778397802),(39,25577627984503713000143540547558546620623458746374),(40,8892326058906850181234),(41,12281864256),(42,936862535705043083),(44,15033966688),(49,23575307942155871548686342),(50,5030631850959625708466891609333786),(51,12618117929805699014681),(52,37782510941179012280967224),(53,66196695470210570413162650),(54,247613398103517339262421909510),(57,309515236545769524621889232925),(58,26127463994133958726140578879988668452342176333839),(59,164713282907300581937537245383196120678425),(60,11438305414780385902632),(61,2332739577028116335812482997796898),(62,436943330585811472800078864689168600219663),(63,1013431425616298014),(64,2028471242300489109506482273075206),(65,1117006519592108152),(66,1080984320984899696),(68,2398342469450127876118),(69,164715609117155299606560010449384571658266),(70,11806208973589176360985),(71,131956093378672),(72,871582331471207838678326116464),(73,100615985455218),(74,126034796857414182844719159),(76,34759015656393339046174742),(77,4219253739495675928338005091606550),(78,9150512885651294593079),(80,1292599620019085392),(82,1941675),(83,4422102624257213091369524367876211),(84,136905372393653),(85,7626953570371634206016490975977494),(86,1966286),(89,1117024664151597271),(99,623997044324442237820900343923),(102,7626810007714493832351594782195768),(104,3122240456195116118808366857724225041658363910),(105,623987670500229227685098479694),(106,7932964726946336424000),(108,2765619107595204950145381918234197714673066010),(110,86745039725303814443991066),(112,9298127374490807648380),(114,36574249204354882658844697),(116,9298276029016866521177),(117,963870386419859607),(118,62568774173604380492947608),(119,98968060395688),(120,16174735505),(121,164715609117155299606559870837244756705302),(122,7159938205905548295122350609023005),(125,1139547611030298790),(126,116561924391106),(129,73752481730198266766049433),(133,132503500677234),(134,1499200),(143,94018043199622),(145,68312241624333605075951671),(146,963873136138510451),(150,226503757856816),(151,707150362641645626),(155,175933739245624),(156,136905372663985),(159,68311614263863674467983382),(160,139104395567159),(161,1135020366264770651),(164,573076715654437772499558040654487638048822),(165,972895731106128019),(166,36573216069578322816000014),(171,1585380874798170183),(172,9150287690829337698363),(190,4868318102952823195203302299459615),(194,1823976541990764550),(196,5821316502922524411052459508842518),(202,2332739577330310856690096788619295),(203,203417369329699),(204,873790146729820294),(205,15101091947),(206,1135012671697158205),(207,124804368777350),(209,14905419600110310195234),(210,74962256271182567629209734),(211,873793445264703622),(212,873797843311214726),(213,1139534415615557826),(214,4868318102953192130084776423186457),(215,4464621025927757307959),(217,1392679),(218,3357676757270472679446),(219,16980508762),(221,161630893957126),(222,1581239),(224,124257096310953),(225,1544801199621603384),(228,8302012232496138797080),(229,1012672734756945604285275889698),(232,71946777736454542019397130780798230570),(233,3568508561317665567577431767834423411974782986),(235,76171514199762114736406643),(237,136905372426409),(238,977399330331181209),(241,3579064714901121007638),(242,8892339555959957332059),(243,1841990940500246534),(247,63144090313629804176096663906000519185),(251,102266125508746),(253,1396198901304148006),(254,10551947467966604615705),(255,1794162),(256,960738189015586725194300145681),(257,8855446083207043825808),(259,63140865388219903370051416335550390344),(260,34759015656392787545497622),(261,1139540462861721661),(263,10589363396764368560150),(265,9298023808194401697969),(267,1013416022721683479),(268,1135039612819316912),(269,71636972226331059042861204),(271,596749967690269139898234003485),(278,123616834470152191827386402),(279,47521929330456865675567448685990297617),(282,277328793864097631546246447120),(284,41875712444610676883501047702744580152),(286,104576695600647841765367834),(287,940939013525403961419945697309),(292,132506185113696),(293,767579045237236939775961128998),(294,5030592236878516348427212140724304),(300,39881038711179844854012786113645895706),(301,1824012830304206920),(302,14564114486),(303,4464630028179209642009),(304,102816686727334),(305,4868318102952823195198354429829142),(306,100617462112370),(308,113811936428055),(309,36574249231378683204780061),(310,100617327632498),(311,8265123215508995792923),(312,37783174906860529969782809),(313,819754100241612915),(314,76473265944722270825103475),(315,1013426478418354370),(317,1292599620019126359),(318,1747451636638908488),(319,542276072342422994440557895702),(320,15939103885649318182968),(321,981904030141407347),(322,14020966716625669070901),(323,1837523629186318408),(325,1769969634775760968),(328,13825359962),(332,1135025316483555392),(336,2398346975798534291481),(341,1116998273120755879),(342,981847398043885661),(343,16712081601),(344,136905372573889),(345,8854950627315118743611),(346,1117016414861123641),(347,8597025012095827361942),(356,1751918947952836614),(357,12802558334100885135386),(358,36272091640008665385730100),(359,1441218405574451217),(362,1532018),(365,4543799557759496850596632258363447),(366,36573843362474465589395478),(367,9298276038363923882136),(370,1085473625686319257),(373,15089702383366206349318),(374,1121502422503915692),(376,1121498023584948377),(378,539799892430658722247259652151),(379,1116998273120780440),(380,9150566931048664883227),(381,26296534919090934823247901),(382,7718101031),(384,1292601819042373720),(385,9150422796064212107291),(386,117578587760863920896786449),(388,4868318109302303199375209628360735),(391,9187564034978768814194),(401,2398346976348290105366),(406,7626493056676983223126425174900808),(409,4340955645010649875449451178524819),(413,1013429227600052418),(415,14362001467),(417,33853944816845430664527916),(418,4464634540573453680696),(419,132506252402895),(421,4464634540573453680695),(422,9187564040477468180656),(423,7969925785031554564119),(424,873797295233360018),(425,326708295050078089514040086137340563300439),(426,13893214406),(427,114363035295864),(430,15053106169082507141192),(434,15571108009),(435,16979411002),(436,38094624035527350563450348921659253947937195270161),(437,14351814606019314769930),(438,247605841542286926641138581510),(440,62476170258213150084138149229938180130),(441,15052993577442286829597),(442,2213875024314985824278),(443,5111699596603914358717551068250142),(444,3772978842397303845547785587269680),(445,9150666048727804207219),(446,132506252238926),(447,1117024664151457990),(448,2515308503280075556285756197109812),(450,15052993577442018517068),(452,132506990690505),(453,36573585126071831024336951),(456,1085491219483205826),(458,117570065252510226595323919),(459,968387731150594182),(460,119311240388806),(462,386577386038335467288713041540026365878298),(463,123709487775768),(467,118211392823431),(469,15168364679),(470,963883583378350214),(471,5821299173575732107058574642094106),(478,1135020366264541245),(480,1121528812796248178),(482,123707273224246),(483,37783396492984790827851801),(485,143617366974359995321851920390),(486,16107700288),(487,15237528551280588808214),(489,2028466290842674116885172300431366),(490,2535548817784198423395765091368994),(491,9298244494471076348049),(492,119860660584614),(493,12765628834200420605963),(494,12175328513094859710474),(496,13873000950870357991480),(498,1966159),(499,981897978934206557),(500,119860459298954),(503,14315123814493904920648),(504,981886983817388059),(505,284755831075917288663650066470),(508,132504104640691),(510,8855486613404666618000),(514,1044952775321567347),(515,1441218405574606903),(517,123709421002775),(518,16107962464),(519,1693488165703065656),(524,63475468542804654927126617),(525,3579082731498452017178),(530,995415378779332723),(536,1585333595798102089),(537,100617394978988),(539,9187487468285397696593),(544,8701708382996231959396763923308599),(545,576930535424586147048366473271),(546,10201473048),(548,8043721782272227156106),(549,123708951306438),(551,954878033860771985),(556,6490975243523901606472836494704662),(557,1121520016837673154),(558,1013429226861772953),(559,594267439663483219696270639186),(560,1117015866715349079),(563,8043748803866770161779),(564,963883582237270131),(570,2332724718724998253256490438705158),(571,37782510941179011878084630),(572,3394610782212584628246),(573,12470512453668838203410),(575,118211795902578),(576,13023797680640209903647),(577,120410819158130),(579,986407080079573106),(582,981902380739747955),(583,76171514199754417685233858),(584,1121515618656944322),(586,981902380672106611),(587,995413729042055362),(588,846853145309220564801958363154),(589,72542412189929220567335027),(592,986406529786888339),(595,11437526309087280939033),(597,3210102802481504575514),(598,132506252337350),(599,6161505284834560516118),(600,626472924403049027166778343576),(601,4612095886679368613917),(607,1080963976730959895),(611,1121515617918664857),(612,1139532215182966941),(614,9150593986729276547159),(615,9298276029017134923869),(618,539798078894022058797917528086),(632,15101255887),(635,126035128862779262621941786),(638,9187460451637516640371),(639,14430101654),(641,1139547610493493461),(642,8892344074404938547394),(644,1085484072456282306),(645,132502963167313),(647,87421711728779),(648,238056548868152),(655,238055408017464),(658,554663031141132083086733344794),(660,121510599155912),(662,8892375602350840627376),(682,3394610782210705539094),(684,26106216547),(686,113261778706604),(687,98967859069096),(688,36574286156395326885986360),(690,14631419994),(691,7600923335263932358715),(693,96723363547906793613566012),(695,1878069771875745884),(696,1121514518608445634),(697,1135030266232520860),(698,9335137963375833579550),(702,3247018808625449869326),(706,842273747646120104),(707,16107651130),(711,23757406307),(712,1859699),(717,869298644482130088),(718,98967590625448),(719,119311441756367),(720,12765664863547799822362),(728,127557778923686),(731,1621357445551554600),(737,106394770266968805148909648),(738,1121528812863619241),(739,1117024664621220008),(747,9298167881594726481969),(749,8892285520462017511618),(752,8855301948774091194429),(753,1445724207648178236),(754,136904298913999),(757,1135043461982560371),(759,1013431426891710658),(760,1013431425616593053),(766,4612194978517769224241),(768,4464621025927824416824),(770,12081004712),(771,98967926169768),(779,2072690),(780,9150449851753615007760),(786,9150666048729750560883),(787,11807033199947460124720),(788,9298086840439994327101),(789,1121528810447405224),(790,98967590600871),(791,15235178610),(792,138554639777961),(793,1099002567986659442),(796,13872496542212319518776),(797,1585320400987488281),(798,1121515067424546930),(799,11807033205447031865392),(804,309520072913274905323253260317),(805,72846082653021656617386178),(806,136905641074802),(807,136905640812658),(808,8892375600152152965314),(812,101717107974294),(813,1135043461982617715),(814,1135043461982355571),(815,986404880519807121),(816,1135041810433212531),(824,76171514199759365017714803),(825,124528251687765581784162329),(826,8302025743848804311234),(827,106115557187752),(831,7600878292668978028559),(834,9150512881256066441231),(835,94905288935630121780789279),(837,138553096355955),(842,981902930159911050),(845,477898052143236709364611104790),(846,139104932995265),(849,503638508511097502809284319162434658304034),(850,118761685729415),(853,72846082657524706488975554),(855,9150666048729884844239),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(860,15089887040847405711394),(861,29319845722916825407643674),(862,963870386419859479),(863,3547451),(864,123709823778905),(868,63145348291000416570214240597918048285),(870,3449113),(871,3514649),(872,3547417),(873,1441831),(874,3416349),(875,16174817450),(876,3547421),(877,3383583),(881,3514655),(882,3547423),(883,1121528811319853227),(885,873801143523885190),(887,3187043),(888,6715331001493094449206),(889,3186983),(892,1085495068646301872),(893,1135039611208851623),(894,1139534415280079055),(896,52174531574135881825911143057186021425),(898,2892087),(900,2066283061724846407694),(902,3547447),(903,3383611),(904,3416379),(905,1121528812796502210),(908,136905372598465),(909,711649014735487006),(914,3547457),(915,3187015),(916,96722330575308749361905720),(917,14497276111),(918,8855455087107763282035),(919,70424541223559463946354717),(922,3318099),(925,3187019),(926,9150562447244609880232),(927,3481935),(928,6752071330963258826783),(930,3187027),(931,16913121404),(932,101167351980185),(936,34760196396652087829258262),(937,3514711),(940,8855256894083166822423),(942,299616551602849651702133833759),(943,3514715),(946,1080944184179867760),(954,123705729302544),(955,936862534430285990),(956,8892344067256099463334),(958,1765472633627410472),(960,12483747978),(961,6530440166308080459798),(963,846825948315481241548315213846),(964,36574286205931623916429337),(965,3449143),(966,13892198471),(967,3416435),(974,9150593986731289845789),(984,37783396492990289057349692),(985,16643981425),(988,3383667),(989,106394622638973023098249308),(990,16643981391),(993,16644685944),(995,64986920965243517267132554),(1001,39881383673095563170576202846341627991),(1006,66497856869814173953056908),(1011,123708011003932),(1013,72846488431799449416114232),(1016,66498779238556251163148428),(1020,12766079194713517867079),(1029,8043618185727237677083),(1031,986402130733817920),(1034,136905372573872),(1038,132507057799334),(1048,8043708259925788049435),(1056,1013393482733314071),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1067,927821796849270862),(1068,6862873374452841963543),(1071,6752183906659956383770),(1073,10552519497145680912406),(1075,132505849684173),(1077,10551947485560401289245),(1078,139104395731049),(1079,1135039612819472588),(1096,1013416031244697630),(1110,284753715308082447079826571286),(1114,132498198241329),(1116,136905372475576),(1123,1400651923061030938),(1134,4612172457219889520669),(1140,9298280537014675341427),(1156,9150404801458388541468),(1157,7505115550092362133623752429551632),(1158,124528251687765581851271193),(1161,1121528812863660146),(1169,1121528813467639922),(1175,1135044011470110891),(1192,1139547609419415666),(1195,9150688560678224183411),(1201,9187564017384435327091),(1202,11437373169657520209951),(1203,9150666047626010296409),(1204,1288079525166702614),(1205,113813212446865),(1206,3449209),(1207,3088705),(1208,34760196392146288641253398),(1209,8264979067335235330075),(1210,3247018815222519611406),(1211,4464634536726975152184),(1212,4464634536726706651192),(1217,2892091),(1218,7785363769252576936051),(1220,3579064711049407315990),(1227,8855419025868775497821),(1228,13892149319),(1229,10551947485560669921311),(1231,13960339527),(1232,972895727683526770),(1234,1585329197751664657),(1235,1288079525166702606),(1236,123708951281809),(1239,11437526296992653131814),(1242,103670001262959567227592760),(1245,2629947),(1246,4611978784842518511658),(1247,515045625596097268704669745178),(1248,8154325639884241059904),(1249,136905372827824),(1250,1013416029231218712),(1251,15571108023),(1252,9298280541962477658227),(1253,1121523864993988761),(1254,1103481976277581939),(1255,16174735529),(1256,1589839395187032124),(1257,1589839392301080632),(1258,12765583798203610259485),(1259,3514721),(1262,3579082725447916797974),(1263,846816881224440323224990384150),(1264,37783396492986988710199325),(1266,3383643),(1268,9150296712869919252510),(1269,2580767),(1270,29319845686888028321480733),(1271,4612122915974116999197),(1275,12282364074),(1276,26297162157928486757777430),(1278,3383607),(1280,4464634531777360658488),(1281,2629943),(1282,2398324453952576495638),(1283,2810167),(1285,3449175),(1288,3383639),(1292,11812577419),(1293,15101190345),(1294,12282380438),(1295,9150593984536427307062),(1297,119860660584619),(1298,819754099772031030),(1299,3416445),(1302,9150593972441799458873),(1303,3579082729848245289008),(1306,14430003350),(1307,132504104698040),(1310,3416411),(1311,15167996073),(1312,41875225666765077449196669880588877850),(1313,1085491769440329905),(1314,1441187618577784849),(1315,1121523863517569138),(1316,1121528810648805490),(1317,16107421726),(1318,15570878647),(1319,1499306),(1322,13825720350),(1323,1134992872366907451),(1325,864793938631483456),(1327,1597606),(1328,460559638259887306202719641638),(1329,12550799499),(1331,3209985700644520189978),(1332,8855446081008020537488),(1333,1135030266030686301),(1334,1080987070167130256),(1335,13960339591),(1337,4612208486566060326968),(1338,37783211917445566571151389),(1339,554652149554246349471216975898),(1343,12482895930),(1346,1135044011469701291),(1348,9298275992726473170974),(1352,1116998267818156087),(1353,13651153631026661179442),(1354,8855279414832968810608),(1356,4464580488031405129753),(1357,1121528813467312242),(1358,1116976274834137143),(1359,10552375365460568563734),(1360,13825949754),(1364,1288072926217814033),(1365,94002247481121952548454448),(1366,1441218405574565936),(1367,1589837195895308344),(1369,352295),(1371,7084369466306188484638),(1373,2398346976349900914710),(1374,1548461),(1375,1392809),(1376,11585073225236054728730),(1378,968390482010374338),(1379,33853797130285256305639458),(1381,132506722107441),(1384,986406529854464205),(1385,1085491220020134095),(1386,1693481561116835896),(1390,1116998272919207993),(1391,131954281111616),(1392,14430101706),(1396,1080969475833340048),(1399,12349530262),(1400,1085481873298555047),(1403,309521584070549423609117614102),(1404,113643639274792352479641625),(1406,1085491219147604166),(1407,37783396443450693088903193),(1409,16107913306),(1411,170978420654128),(1412,157786428899416),(1413,3579078226246335963158),(1414,1288077324264357913),(1415,837770146072289395),(1416,3394610777814538117142),(1423,3579064714900986707990),(1424,132505110650929),(1425,113647919311233919278841905),(1427,8338892204898954502259),(1430,3579064711049407315982),(1431,29319808829436374502596625),(1432,1288061931101593622),(1433,3579060201952221806617),(1434,118211594543254),(1437,3579082731499056414794),(1440,262466865186225991416331452422),(1441,75264192533143952200892568),(1442,4464359791307088150553),(1443,2066283061724846440470),(1444,3247018808627060531226),(1445,132506319249577),(1450,65289927304997658451706002),(1451,75264524164657480039145532),(1452,1139547611097473229),(1453,12282150963),(1454,1288077325875011610),(1455,37782289463144991978414094),(1458,13288915059),(1462,15168299143),(1463,136905574195416),(1464,12765561280205473407007),(1465,4464634540575601393744),(1466,1121530461929537689),(1467,73752592536779443454320793),(1470,193528073035864),(1472,136905372827856),(1479,72846488431799447537066040),(1480,7047012391),(1481,37782879880561336984756250),(1482,1859771),(1485,37782289463144991978414102),(1486,2398342468350616248334),(1488,34758794281953104282992662),(1489,7600896314770914394139),(1491,33853797089752859659304994),(1492,86749319824808420141703193),(1497,972895731106177177),(1498,235851754438736),(1501,132506319511753),(1502,16712016078),(1505,138554640179401),(1506,222104033484806),(1508,15168250022),(1509,126035128903319903525101618),(1511,1585335794821431325),(1513,118761685434503),(1518,4612172460518827057181),(1523,136904365957321),(1527,1121523865061171353),(1528,1441220604597854264),(1529,1441220604597854256),(1530,16711958697),(1531,3579060207452397232153),(1533,12483747975),(1535,75264524164657480039145531),(1539,1441220608355999797),(1541,127558517186767),(1544,14020088512500852293692),(1546,1288077325875011598),(1547,13892198475),(1550,1135039612819472587),(1554,104577839258251313914986555),(1555,14430109903),(1559,138554640031945),(1562,5050894460773731803735194545209366),(1563,1585333595798167632),(1565,13893189767),(1566,37783174906860530037088278),(1568,127557241716871),(1571,118211392790675),(1574,34760233285634986286137366),(1575,136903694557337),(1577,12618090910408166268950),(1579,37783396492985339442855992),(1581,972895730300936330),(1583,1288061931101593614),(1584,123708951314577),(1585,1139547609419415733),(1590,136905372745926),(1591,9335137992516986142927),(1593,136904768463029),(1594,37783396492990288788676637),(1596,136905372598441),(1598,963857191877664907),(1599,113261912350774),(1600,13825916982),(1601,986399931039309878),(1602,4612122915974116933661),(1604,1116992773347090489),(1606,68311614263863674535338006),(1607,9297978754048064987190),(1610,4612172457769041354800),(1616,1441187618846318617),(1619,16107618358),(1620,3579078226249758760989),(1622,16174629009),(1623,120407194804371),(1624,13872514559911175979096),(1628,16174653610),(1630,132506252337354),(1631,2398346977998698528794),(1632,12483608714),(1637,873796744135131270),(1639,119860660584586),(1640,12483608731),(1641,8080619775119255486618),(1642,873791795997261958),(1643,106662426919046),(1644,1695939),(1645,1085490666639949976),(1648,124259244040358),(1649,37783175050993312446734358),(1652,12550774929),(1653,11437499272096421175334),(1655,711652309847171095),(1656,136905372598445),(1657,128106997612625),(1658,309521583664748076134960439321),(1659,963870386017198219),(1660,8855446076609772437648),(1661,136905372745894),(1662,11585118260682304167978),(1664,121510666264714),(1666,12617969311018801094687),(1667,9150449851754554531870),(1668,3209985700644520189966),(1669,96719895442927891903873054),(1672,9150449853955188408377),(1675,56826413423925238221193362),(1676,810742502202261534),(1680,1135039612819210412),(1684,16174653606),(1685,1017931177355690118),(1687,10201194520),(1688,1441927),(1689,12282314887),(1690,132506252337328),(1692,8265123232005697019962),(1694,118209782366343),(1696,1121530462130987175),(1698,56826413423925238221193367),(1699,127556369473702),(1702,1515689),(1704,9335174027362191507637),(1705,34760011924705551143452694),(1706,9150548933144977547322),(1707,9150404799260976144438),(1711,1117015863091470423),(1713,10469908508),(1714,8080547694432385982598),(1715,1117015867252736089),(1717,1008923974476578905),(1719,4611951758295274070038),(1720,13825671192),(1721,1908905),(1722,1135044011469701289),(1726,34760196392146838867107869),(1727,1008925627905581208),(1732,86869069742110),(1734,1585333595798208599),(1739,1117024664151195814),(1740,136905574195384),(1742,828762948898177171),(1746,1860035030454681622),(1751,846816880043695580120248672326),(1758,37783211917454912755327005),(1764,1117024664151318696),(1768,9150566931049000927325),(1770,9150404784419448447030),(1773,15168225463),(1775,130304208887976),(1778,864770300876505137),(1779,12349530290),(1780,114363102224523),(1783,12953403561),(1786,118209849516191),(1787,11437499272096421175318),(1788,98967590600810),(1790,927840490828922958),(1791,74961702814812763639717946),(1793,11811512359),(1794,34759827313132582266462237),(1795,123708011003928),(1796,12765583798204147130397),(1797,34759827313132582266462234),(1799,139104396050625),(1800,10551947470167238500377),(1802,15034073184),(1804,1400667868462891030),(1807,15827824379233628250182),(1808,11437373169657520111647),(1809,10551803352778528759833),(1815,1121530462130839705),(1817,29319808829440772280672285),(1818,12618469225971206258775),(1820,1855551770315939888),(1822,6863017558368784269427),(1823,9150404794861318774800),(1826,123617129618052973334986786),(1827,9150666030035837517881),(1828,12765664862997775466522),(1829,1135030811692597272),(1830,213857696276486),(1832,8265136755452319170704),(1837,1135039612819472591),(1842,10670530583),(1844,48059413533649632317866039),(1845,8043708243427744768027),(1847,1396207697397170198),(1848,206716307021912),(1849,132505111486640),(1850,136905372663992),(1851,8043744286519219970071),(1853,11843201539279130247199),(1857,1139547610023633080),(1859,824242854582894622),(1860,113643491624268673533354039),(1865,1080962878159519856),(1867,1135026959979126877),(1871,12618550336945597931607),(1874,106113140604956),(1875,869262905857409130),(1877,9150512885652569923662),(1878,9150566947541339070491),(1880,72846488427326089177825432),(1882,9298275991627162722397),(1883,9298239962829606887517),(1886,16712081603),(1887,7084369463005371957271),(1888,34759975017706603835285526),(1889,66499000698579723998519450),(1890,1085481872761684135),(1895,138554639917225),(1897,4543799551110257259754182165364767),(1899,14497112150),(1901,47152719137436005583945787),(1905,1562782060006227994),(1906,36574249186331140179812377),(1911,963853891262038105),(1914,1585335794821455960),(1916,1044959372726878408),(1918,11806479223652350386231),(1919,16644964472),(1920,1139547611097399465),(1922,9150666047630171045977),(1923,9150593984536695742522),(1927,981871590654828571),(1929,8855419042361449373723),(1932,34760196392146838866862102),(1933,113809252499590),(1937,3357676757270472679438),(1939,1392689),(1942,14698340487),(1949,1974441),(1955,118211594543127),(1956,13909362977973501091862),(1959,9150512907648506642489),(1963,616566985683652374254644019352),(1970,13825998912),(1974,1392775),(1977,16174629033),(1978,12654984380961251581974),(1979,284752808613717738307371589654),(1980,284752808613717738307371589657),(1981,9298140911124588765262),(1986,1000285777286429109445917474850),(1995,8855446079355061403737),(2001,1932106369059192849),(2003,16711704688),(2005,12618009843414642122777),(2012,4464634536726975143992),(2016,7505105637502890508614596360028190),(2017,64987511238522682488291475),(2019,1085491219147350155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x467084a10331 0x2c405a8a3506ee 0xb1c2c883ab04fe 0x6f412f80210d02) (w 0x34f4009811e84bf 0x12445b740138f8e 0x258c690427f902a 0x124473a43778b72)) (q (w 0x9fa1c1cebd102a 0xa561c18ebd052a 0xc321c1c65915dd 0x95c1c3c9af1566) (w 0x1c3c0aa86850cfe 0x3d3c09686db13fa 0x95c5a2412d916e 0x2b044dd8406877f))) (q (q (w 0x26bc701830c87c7 0x33aa245c70b0e2a 0x88c0dc81e9118e 0x220412b8f4f044a) (w 0x11c4275806c8927 0x15fc2c083ed007a 0x275c0aa8b711c12 0xf629d86e30ebe)) (q (w 0x88415c81b90545 0xc3418c81e906de 0x95c38587151582 0x5560b9880c80db) (w 0x88645d811d112d 0x16c2186c5391821 0x1fba1f6c2a70372 0x358c40d4471873e)))) (q (q (q (w 0x13fc013872a893f 0xe8e1d180fc804f 0x89411381e10c0d 0x128e26b872a83c3) (w 0x1d92151c2b90545 0x43456e44a9800a 0xea422444b585a2 0xc2a224c00314de)) (q (w 0x2ef225ec11303de 0x136e2808bef0e56 0x1a244a781e5123d 0xf448f44e58d06) (w 0x253c05f80bb0d02 0x1cc01ec06d0d36 0x13944548257021e 0x2b412281731032))) (q (q (w 0x15e449a88650e56 0x59c41e81bd111a 0xf2277c4db129a 0x5cc40c810f18ea) (w 0x223449a8865048a 0x25340b3883d037a 0xf627784d709b6 0x252439685f511f9)) (q (w 0x139445444db8b22 0xf62bc84db007a 0x2b226dc0731d49 0x111c61344ef804e) (w 0x148e470872b03ba 0x23f420d817307cd 0x247c08e84ef0a46 0xf40b3883d03fe))))) (q (q (q (q (w 0xf601e82d51152 0x30c48f8b0b1d49 0x6f4446803d121e 0x15ba277c167107a) (w 0x266c23b86dd0bf6 0xb5445445238186 0x25244a785230a4f 0xab473a89510c6a)) (q (w 0x137c4a682ef0cf6 0x6f444684ef09ae 0xf44878167107a 0x44475242ad923e) (w 0x30c3418e970aaa 0x59c41e81bd111a 0x243c48f82ad08e6 0x14ec75244ef807a))) (q (q (w 0x11cc27788a908f2 0x243c061891f055a 0x20f40de888d007a 0xab6340803d82ce) (w 0x26e216857b0135 0x160c1d8801f0101 0xe40618f771a0a 0x275c3a98a671a12)) (q (w 0xe612b89650e16 0x21940b384db1079 0x22344548257126a 0xab6156894f037a) (w 0xe1426183b10b05 0xf226dc54906ba 0xaa2156c2ad0d12 0x1b6c4fe8c15003a)))) (q (q (q (w 0xab40ff44ef8186 0x36c268403d807a 0x5dc06340db8912 0x1cc40c872b015a) (w 0x253c49a8865107a 0x7fc45482570d02 0x253434481bd111a 0xf46b587f509da)) (q (w 0x2522156c4d70af2 0x23f40b585f5018e 0xab406d80150002 0x7fc34086890d4a) (w 0x135c6b584ed129a 0x36e01e87f50af2 0x252434e80c703fd 0x23f42bc816b0bea))) (q (q (w 0x1a744e442ad8002 0x2d5424385f51292 0xab4073800111fa 0xf400581bd0006) (w 0x1c6420281fe8007 0x23f42fa89490b72 0xe0008003055b 0x2234202c25f03fd)) (q (w 0x253406d803d0fea 0xe0018487837a 0x12442fa82b11291 0xc00088fd11c2) (w 0x41564003890e 0x88a001c003090e 0x18ea158c245125e 0xe6c4eb85ab19e6)))))) (q (q (q (q (q (w 0xae41528f770e16 0x88c0fb820d06de 0x243c05c800301b6 0x95c2c8803d0fea) (w 0x6f444686891152 0x1c347378b64890f 0x269458f87710736 0x121c12187cf087e)) (q (w 0x22a412b82b11292 0x36c15686810d12 0xf43fa890f0172 0x7fc2c881bd111a) (w 0x12246238cd2855b 0x15c400a8ad107be 0x25242fa88fd16da 0x7fc2c8800311c2))) (q (q (w 0x1a042c882b1055a 0x36c202400383fe 0xf43fa8003129a 0x15f2001c1bd111a) (w 0x120431d8415082e 0x15fc38284a681b7 0x58411283e70372 0x16d457f42ad848a)) (q (w 0x20f420882ac882b 0xc2fa894901b6 0x223401e87f5121e 0x58476d42ad837a) (w 0x79421685d91152 0x253475383571386 0x91406d883d055a 0x15e420885f51292)))) (q (q (q (w 0x1fd44878003123e 0x36e0de888d007a 0x7963078ddf0445 0x3a5c2dc8751148e) (w 0x247c122869d1aea 0xf43fa80b90006 0xab64a681bd111a 0x10ac67b804b02b5)) (q (w 0x3844293404b999e 0x3eac1cd804b107a 0x1dc43b386e51422 0x22343468ef501a6) (w 0x247c01e87f5037a 0x34e48788fd0006 0x10ec626855907dd 0x185c4b882570ea2))) (q (q (w 0x34c4a786831152 0x247c49a82ad1292 0x1fd448780b90006 0x34e0de888d007a) (w 0x640ec8e4d07dd 0x129c6c6866f0776 0x1c343b3879f01f2 0x2c7c3aa8a110da2)) (q (w 0x76616380b900ce 0x1c2c6fb811d0115 0x20f4719801700ee 0xb1c0ec839b0096) (w 0x247c49a886501a6 0x1fd448780b90006 0x23f40de888d007a 0xe94511401781b6))))) (q (q (q (q (w 0x34e12282230097 0x1cac1d2817714d1 0x5c001857901a6 0xf4457040db91fa) (w 0x20f401588a913aa 0x1d9c37289e503fa 0x206429d857f0ee2 0x6f444688fd01b6)) (q (w 0xc48f803d0fea 0x16d467a40db802e 0xf044a782df129a 0x15fc4eb806d0c2e) (w 0x223440c83e70226 0x247c01e87f5037a 0x104427288a9048a 0x36c2fa8949002e))) (q (q (w 0x1f3a00bc5790006 0x58441e8177165e 0x252427288a9002e 0x247c2bc80db0bea) (w 0x18f40f240178006 0x35d4272868b0b72 0x2b44a682450d3a 0x135c01e87f509da)) (q (w 0x1cac2bc8003002e 0x15e400b84d71ad6 0x22d43374003807a 0x1c743cf85830c7e) (w 0x37dc38589fd13ae 0x18044a48665053e 0x18fa00bc0031186 0xc38e879f1646)))) (q (q (q (w 0x73c2db403d8cca 0x1dfc34188a919d6 0xee41fa894f04b6 0x19bc31c85830c6e) (w 0x27f44b689d70cda 0x24d438e87210e46 0x1b600188c30c02 0x27f44eb8b7d0079)) (q (w 0x1b4c675403d8e16 0x18044a4803d0452 0xd9c14f80031186 0x3a5c3448048807b) (w 0xa7c036863f007a 0xaa201ec0030cca 0x321448c406d84ae 0x36e40888bb124e))) (q (q (w 0x2e3a0eccc531249 0xc8462b41e5885a 0x22ec11080e483fb 0x135442580768443) (w 0xb7428d811d0b2a 0x11cc3a88f1901ca 0x18ec1fa8038855b 0x37dc38589d70882)) (q (w 0x217448d88851142 0x3dd46294039855a 0x2d7403a8c14855b 0xd9e4e98ef486af) (w 0x1da1e0c96d0cdd 0x229416d8829028a 0x16da0a2c8791096 0x96c196877f0bfe))))))) (q (q (q (q (q (q (w 0x15fc77a846d0a6e 0x282c3b383b10982 0x1b6c599898912da 0x209c4b4811d0dbe) (w 0xb4c444888510f2 0x6402742d3858e 0x1d9c07c82a70afe 0x284408c86d10e1a)) (q (w 0x3eac5a48bf70eaa 0x2844216890c8033 0x51c2bf404f963e 0x1b443b380f700ea) (w 0x643aa8a110dca 0xb1c7d58b490afa 0x1d6110882a8033 0x209c43c8f0f01c9))) (q (q (w 0x1d40de83c5110a 0x16d41e086de80eb 0x282c05584c081ef 0x22c2055c96d0f16) (w 0x11e20a3c8a119c6 0x74a110c4730a72 0x1b441608b0d0236 0x212c45287250dca)) (q (w 0x3b043aa8879112e 0x74a08dc0b718a6 0x46436786e30e3a 0x37dc5a3870b13fa) (w 0x221445082c104ae 0x46c42e891b1176 0x3b0443c40b7816e 0xc495411b904e)))) (q (q (q (w 0x18ac2fa8e9283a7 0x61437a432d9bfa 0x5c440141bb8376 0x105e4b989188783) (w 0x37dc1adc35b0e01 0x1c7427782ea8877 0x95c1168bf30066 0x4442aa422d8642)) (q (w 0x282c05581d88883 0x1eca0ecca0b13be 0x1552236cf0509be 0x11cc08e894107de) (w 0x133426f84dd0186 0x248219fc33f143e 0x10ec5f94479835e 0x10ee392870d0d7e))) (q (q (w 0x3b02036c0c300d9 0x266c45444818186 0x22c2243c91f111a 0x135649388951336) (w 0x200a272c1751031 0xb0c17d451b82e6 0x148e4428811124a 0xb6e43c82db115d)) (q (w 0x3ca293c1e115dd 0x266a079c0c30586 0x14c629c827b84f6 0x160c1d880250101) (w 0x275c2618d05054e 0x26d42a4811913fa 0xe2c191871d0e46 0x14ee16183211dfa))))) (q (q (q (q (w 0x253a29ec17115d1 0x24aa29fc9550be6 0xb8c3a4454f8be6 0x154e4e88d8c8aa3) (w 0x2aa229dc4df0a75 0x3232050c4350142 0x39c44a045558736 0x7141c185268ac7)) (q (w 0x15a618f83e28a4f 0x224c4ad83211581 0x82c335456d9192 0x188c06b8b5a8417) (w 0x13b401685190fea 0x2cbc02f80a1083e 0x1cfc36e878f086a 0x9f4377858f0dc2))) (q (q (w 0x25a436d87670862 0x106c29b89350a6a 0x106202fc5f7023a 0x17c05880a1930a) (w 0xe6c07887cf165e 0x164470a87c30b66 0x17dc45481c50822 0x28606b80a080bf)) (q (w 0x106670a8e970835 0xdac23580611e45 0x13ac1e983ef09a2 0x2ec05f802d09ae) (w 0x2d1c533803d0162 0x106c12b82c30a6a 0x385443289351902 0x3d9408e85f70822)))) (q (q (q (w 0x17c53f84110f7a 0x17e19083e2807b 0x9d2030c20b0645 0x7146f38e3d1b3a) (w 0x147c3d480608417 0xc644ab86a680c3 0x2c3c42f83831a56 0x82c15c80610162)) (q (w 0x2f2440e85b50356 0x297c2c887c3138e 0x4743458061838a 0x17dc20880531152) (w 0x5d43fa420b807a 0x2a441df82f504eb 0x17dc20887c31902 0xf41058a7f023a))) (q (q (w 0x2a843a08746807b 0x185a105c10d0c2e 0x104420c436b807a 0x4741b583d38bee) (w 0x1f4272436b94fe 0xc845cd8b5f1082 0x47430b87470092 0x2a844328c811522)) (q (w 0x17e4105836b1eca 0x159401e85f70822 0x128c016403d8822 0x220477e89048093) (w 0x1f645b889d1206 0x28648180a11d55 0x182c4b48ba90fd1 0x149c01d80b101ae)))))) (q (q (q (q (q (w 0x23dc481889d0142 0x11a4699420b838a 0x7144e3820b1a56 0x18401e88b70b22) (w 0x54445b889d1062 0x182c6f44061807a 0x82e527803b1982 0xdae2c889c7038a)) (q (w 0x10b45058e350845 0x3c8c59686df07a2 0xfbe239811d134e 0x4b2030c36b00c1) (w 0x20c42498229048e 0x4b601e8151113a 0x1f8220cc175153d 0x309c05a844703ba))) (q (q (w 0x1cac1d284d7191a 0x106e43c88af1136 0x10b42da8acb06c5 0x2ac0f182dd0e42) (w 0x30c45788a31e0e 0x10643f041e3805a 0x135c05580b70dbe 0x30c0f184510dfa)) (q (w 0x344420d802d08e6 0x4b444b88af10f2 0x1fea05bc59100c2 0x23b44c481dd016a) (w 0x122a0f1c4d71262 0x7743f787e3176a 0x2c44c442dd89ae 0xefc16e8a3511b6)))) (q (q (q (w 0x10b4228844703c6 0x135c12e8c2704ae 0x78e2c8872b1486 0x266c12b80c30311) (w 0x11cc08e8893129a 0x95c1618a768313 0x10a216eca1f09be 0xc747c24419937e)) (q (w 0xb240c28201059e 0x1f043b8805b0e4a 0x10642168455186e 0x211c05e80c107de) (w 0x120476088871112 0x11cc08e815105ba 0xb2626f84808403 0x624100887b117a))) (q (q (w 0x135c240825c8313 0xb40c484510dfa 0x4b405b811d03c6 0x9a2030c68b00c2) (w 0x1c5437189691336 0x2de08e88930ada 0x2d22096c19919c1 0x2534446892b09be)) (q (w 0x78e03086168313 0x80645b87411209 0x20347bd817511ed 0x289c47e823f09ee) (w 0x1c7c3f4870f13ca 0x220403e82a10e3a 0x20c448283210402 0xf40a888b7113a))))) (q (q (q (q (w 0x288c527407d83c6 0xa8603e8201874a 0xb3e4518f071de9 0xae428887710ef2) (w 0xa8445881c50216 0x1840f1807d112e 0xa2c0d0877c8837 0x14d429b843d0702)) (q (w 0x19b4337857f186e 0x25144ad80e91266 0x1f5c3b887a90ef2 0x43415c87410a22) (w 0x17e407881c50216 0x1f420d82a1005a 0x18420d0c06103c6 0x16d428485db0802))) (q (q (w 0x19bc27a81dd0452 0x1c944b687e106c6 0x27bc3b8876b00ee 0x212c45284d71dea) (w 0x2bf42008b8e8517 0xa2c45184510d56 0x22bc45888791a22 0x24ca145c4d7112e)) (q (w 0x2cd405889891736 0x14240ee847f15ba 0x135c613842d088e 0xa86278811d0e56) (w 0x11ac2168f4713b9 0x22f42928c270a72 0x232c08e872b09ae 0x307407b8e108703)))) (q (q (q (w 0x13ec57e847115ba 0x23241c0857908a2 0x135c14582a110f6 0x18439583a500a2) (w 0x1460d0807d03c6 0x259474481d50d65 0x1c344b6832f06c6 0xe2c08b86430e4a)) (q (w 0x22c7dc87710ed6 0x228c78382cf0a72 0x22bc42588a5005a 0xfc40ce83228117) (w 0x45e508806681ef 0x3dc0ba87e10ce6 0x22c22884ad0736 0x22c443c8d110186))) (q (q (w 0x78c0308897115e 0x22e0d0802d00fa 0x3a449980f31129 0x266a079c95b128a) (w 0x47444984cf01ba 0x3bd427b876883ab 0x47450f88870a72 0xb0c0618b9a8517)) (q (w 0x3cc19081d50516 0x474214839b0312 0x232429888bc8313 0x6260c4887b1196) (w 0x30c3398e4b01ed 0x135444a86db0586 0x2e4c10f40f792b6 0x22341e288030a86)))))))) (q (q (q (q (q (q (q (w 0x5d46e842a18642 0x2a441618c8909ee 0x266c06186dd1736 0x47407b83210542) (w 0xa864cf806681ef 0x8fc40381750fc6 0x1c4451e8a271416 0x230c4cd86dd0dbe)) (q (w 0x3dc43d88cb1192 0x68401681e30312 0x18403e80510116 0x626145888c81ef) (w 0x30c5cd84771459 0x47407983210312 0x30c26f898881e7 0x3cc43d88c9117a))) (q (q (w 0x47407b842d08a2 0x184028802d0116 0x33640d0807d03c6 0xdac47a405180fa) (w 0x18630b803d00a2 0x16d45f9896f0cd1 0x18dc309860d0452 0x2fcc590866880fb)) (q (w 0x1edc3da872512da 0xc8403e85d90d26 0x11ec011407d8c6e 0x8bc3938745017a) (w 0x10e421e854504fa 0x24642668c371b1a 0x1de4492891b10ba 0x1c7436d8201005a)))) (q (q (q (w 0x14441af87550ee2 0x71408587cb0572 0x2284493832101e2 0xf403088f50d16) (w 0x110a011c0511176 0x1cac6708c0b09ae 0x30dc1dc837080c3 0x217448c84cd1d12)) (q (w 0x1fb2045c9250586 0x22c22881750ce6 0x1e7c2038363063a 0x1c2c4fe89d70e3a) (w 0x184016852312ca 0xf447a85f90b22 0x95c45d89250586 0x1444508023110a))) (q (q (w 0x309a078c6170117 0x12b448c8583085a 0x3ce39583a509ae 0x12b43a5839b0931) (w 0x45400e891905d6 0x5345ae8e210a76 0x275c079802d1cee 0x1c8c36d89fd1422)) (q (w 0x249c1908efd0e3a 0x2214161808b01e2 0x228445d89250046 0x14442e891b11ea) (w 0x16441bd4023807a 0x14601180ac807b 0x22e26b872b1e0d 0xb2078c0230b0d))))) (q (q (q (q (w 0x3ce26b84df0e56 0x8c01e40f78c02 0x223c723817c807b 0x228a0a6c03d0046) (w 0x22c4578d110c02 0x269c1ca896882fb 0x1ac435187950dca 0x9a45a3418984ae)) (q (w 0xc6c0c482bf14ce 0x4741198033063a 0x156419f418984ae 0xb42398481032a) (w 0x65644982571262 0x39220d0c7b30299 0x2f429b89e51682 0x1ec3b3805d00b6))) (q (q (w 0x287c61b83ef1d82 0x97421f872b005a 0xb0c5168619108e 0x1ee0be811d0822) (w 0x6bc024c0490c01 0x221a0f1c7c10f9a 0xb416e80c3134a 0x275c4b480b109fe)) (q (w 0xd8c38e87230db6 0x54403d81e30466 0xf0203dc17d023a 0xb450f84731952) (w 0xb0c6448a2d004e 0x9740588ba083c7 0x221a117c72b09fe 0xb416e84810c02)))) (q (q (q (w 0x68403d81e3045e 0x5342f9817d023a 0x1ee01e805102a2 0x22140d782c30091) (w 0x1ec49289211232 0x12601e80510046 0x21c44a085f30311 0x2d1a03dc893115e)) (q (w 0x5fc56e817d9082 0x95c346807b0faa 0x22bc44980b7023a 0x2de1618ca680f7) (w 0x95c0be407b80f6 0x5f6395825d09f6 0xd472485411681 0x1c7438f80bd13ca))) (q (q (w 0xd8c191805d00b6 0x200c119831f173a 0x47442383c50f82 0x1ec0be802d1c16) (w 0x16e08e84110be6 0x1064255817f1aad 0x26a4016839b08e6 0x47402d845309e2)) (q (w 0x144011814d01e2 0x8c5818049007a 0x1b743338094807b 0xb4240899b14ce) (w 0x8c01e83cc8093 0x16e357872a807b 0x161c3a086170a7d 0x8c581803d0046)))))) (q (q (q (q (q (w 0x1a5400580e680f7 0x25622484ff004e 0x18020a6c6b90709 0x29a20bec887143e) (w 0x25639583a5012a 0x3c1406c417f82a2 0x8c496817f005a 0x47403d8051007a)) (q (w 0x18042a740d981e2 0x5fe39584d7016e 0x5f40d0c1af0a9d 0x1ecc0bf802d016e) (w 0x1ec028802301b2 0xb4159806481b3 0x14401e802309e2 0x364078811d00f6))) (q (q (w 0x5e46f28362807b 0x17cc36d849f0e3a 0x2dc653899b05f6 0xf43d984f1005a) (w 0x14401180f101b2 0xf340118b0300f6 0x15242c040238046 0x2e9c2b0403d885e)) (q (w 0x25e4275832b07aa 0x16540f3835c80a3 0x4540c980bf09d6 0x315c1a58a730232) (w 0x18dc02f89bd187a 0x284016405f8642 0x2252032c90309be 0x1ee26f87b10716)))) (q (q (q (w 0x24cc050c0c31879 0x36606180aa816f 0x200c48480a11041 0x27046b788068143) (w 0x3c62bc85170aae 0x26120bec6810045 0x134660417f8996 0x8141a14193949e)) (q (w 0x1a4c01e84310a8a 0x289c4eb8bf31822 0x1ea43d087a70e4a 0xb201ec6370642) (w 0x137c57787f501ae 0x19ac33482b905a2 0x271c2da85f7007a 0x2f2a01ec6370b22))) (q (q (w 0xae43d08de704a2 0x23f403281fd0cd2 0x1d1c1908637007a 0x271c0e286810b6a) (w 0x17e455087c30b22 0x17c3a3403d815a 0x320412b82c30d02 0x1f0c70a8aa1007a)) (q (w 0x18201ecf650046 0x17e395825d0586 0x256a032c0010f01 0x32c3408add187a) (w 0xeac0cc84a10162 0x224c476800119c2 0x6145e2806c8197 0x1c7408c89fd09de))))) (q (q (q (q (w 0x78e12b83610066 0x1a5c1fb85df0299 0x5363db87710b02 0x7e411583d70fa9) (w 0x5342bf42058452 0x1b94505876709b6 0x8d418286df0db6 0x17e410286b90d62)) (q (w 0x30c4a688711282 0xaec15f895b0642 0x4540f142059126 0x21c415f82050066) (w 0x30f44ad83211126 0xb4061868112b6 0x22bc49888930196 0x8c01e80650b22))) (q (q (w 0x77442c8c8c8197 0x2b4444d872b074a 0x38840e584da840b 0xd8c102802d0186) (w 0x26d4392870d13ae 0x25dc3d487a7085a 0x18dc62b866d12f2 0x21e468886811162)) (q (w 0x229442588a30116 0x8c01e80650b22 0x6c62f41cb8196 0x1b6c0d181851662) (w 0x32fc38e81eb03da 0x5a00dc10f06c2 0x24ac44684df0186 0x363404d8c36802f)))) (q (q (q (w 0x61606180d90ed6 0x2dcc3b583b30291 0x1f42168c37163e 0x52626f86370bf2) (w 0xbc117c2410c61 0x41c0b8807d089a 0x212404f81490162 0xc8403d825d0002)) (q (w 0x137c44a8c751006 0x322451682c316da 0x72c02f802d0572 0xf4065802300ca) (w 0x2252017c17d0b22 0x1ee26f81fd030a 0xbc03d80b7110d 0x72c02f802d02fa))) (q (q (w 0xf403285910196 0x2143b2402f8046 0xb0c00b807b8be6 0x161c0168b6d1dfe) (w 0x1940178ca70c4a 0x8c01e80010b22 0x128406a8adc802f 0x21ec464800100c2)) (q (w 0xc947228372805f 0x1c443b38ac11b1a 0x262436e86db0762 0x43c7028b311692) (w 0xc12032c0c309be 0x1ac40b887c5041e 0xb1406184df064e 0x22fc0328807057a))))))) (q (q (q (q (q (q (w 0xee423a4065909e 0x34142618119003e 0x19a45ae8c15186e 0x1b743b4874f0a92) (w 0x95c5e587b10f42 0x27e31b80c309be 0x21ec464806515b9 0x232c31b809f0eba)) (q (w 0xbc01684df0d02 0x21ec12b8b6d10a2 0xf4000859100a6 0x225c45f884f0046) (w 0x5c45e88c31192 0xe1423d8974802f 0x68c35c805d0e6a 0x152c2a3823506da))) (q (q (w 0xafc0f581ed0036 0xdd412a8253075e 0xc7c0448b3105f6 0x7fa00dc0c3021e) (w 0x74200bc023002e 0x154c51787710b9a 0xa9a01ec3211b1a 0x11f41c840538e0a)) (q (w 0x35c2c58ed709a2 0xd1202ec4bb09f6 0x18dc02e839f096a 0x34ac2da85ef0642) (w 0x271c52f8bc90e8e 0x2a840e286811e5a 0x5c01180ad0f86 0x8c0ff8f650b22)))) (q (q (q (w 0x11440e2877680bb 0x16441bd805d002e 0x206202ec02303fe 0x18dc38f810f1796) (w 0x1d1c12b840707c6 0x6743e18aa11902 0x1d1a032c05d02fa 0x21043408aa1187a)) (q (w 0x1941e2817515ba 0x7fc02e80170046 0xd5a032cf650046 0x1ea436f87e10da2) (w 0x19b406c80c302ea 0x18dc016819d0662 0x3444458820518ae 0x164428b884b115e))) (q (q (w 0x2b4c12e84d708a2 0x8c0be8bc30bde 0x5c032841106fa 0x210455d409f80ba) (w 0x43c5a440b795ba 0xb421180a10736 0x2dc22e84fb07be 0x95c26b8451033a)) (q (w 0x17bc569825d013e 0xdf4011817d1786 0x17400b80650822 0x256c48687fc8143) (w 0x21041528c3d13fa 0x95c050817515ba 0x2b4c26b825d013e 0x11441be8bc30bde))))) (q (q (q (q (w 0x19420880170046 0x329a04fc05d02fa 0x161a050c09f00ba 0xb0c3d940b7813e) (w 0x30f429f40cb9c8e 0x28406180b70196 0x164404f8625005a 0x27e0be806500ba)) (q (w 0xc8c2c3810f093d 0x27c0ff40a1833a 0x15547bb409f8046 0x2b4c0ba84d715ba) (w 0x201c56f80c30b22 0xb406180f11ade 0x232c5b68851005e 0x5c2c8825702fa))) (q (q (w 0x225c01180650002 0x27c43d88c31192 0x5e01181ff00ba 0x8e48f8c251255) (w 0xe1a017c6f304f9 0xd7a02ec9fd0e1e 0x27e2ec80658bc6 0x81a03ec6c100f9)) (q (w 0x2de2c0857f076e 0x1a4a06ac3d118c1 0x2c4206bc5990b2e 0x36629c8477182e) (w 0x19e2078c5c5061d 0x3f2083c64f05d2 0x16444e341498ca6 0xafc118836282e3)))) (q (q (q (w 0x124433084d082fb 0x28920c2c81504fe 0x2d0c17489c30bd2 0x9747808e750272) (w 0x27c4e141a38b72 0x4e419082b90c6a 0x97444a8e7516de 0x72e2f98864813f)) (q (w 0x6ee0e681910375 0x20320e8c17b1745 0xe8a0f5c8fd047e 0x7b626884d308fa) (w 0xaa2102c1731745 0x95c6fb81150376 0x81e201814e8377 0x2b12096c19f0259))) (q (q (w 0x8c666c872b09e6 0x1af211ac64d16e9 0xae455742538a36 0x183c51b8c370b6a) (w 0x7dc108820d085a 0x329c12282231ce6 0x224c50f820d837a 0x15e40168001037a)) (q (w 0xfd412d8bc484ab 0x15fc23783b1004a 0x25d42b184c30b06 0x14cc32e8b76804b) (w 0x207c0d884d71abe 0x160c2c084850d02 0x275c08781f7186e 0x1a6c111842d0a12)))))) (q (q (q (q (q (w 0x1b41228e730e16 0x330466b81b9010a 0x164400185f316da 0x336406185790002) (w 0x192a042c02d04aa 0x9746538c6f1786 0x9560de888710fe 0x10a4228817b093d)) (q (w 0x1c2c3a984c30736 0x2cc466081b900da 0x16412a80c30002 0x1b417e84c284b7) (w 0x96c36f878b1416 0x21401682550186 0x207c27387d884b7 0x1b438586e31662))) (q (q (w 0x6040bd8cc10372 0x30c000805904b6 0x7fc016808504aa 0xaa430d8668810b) (w 0x89430a81b90b6a 0x1e2c3b38c37085a 0x25d436f86db12da 0x95626f80c3182a)) (q (w 0x22c42da863716e5 0x84421686810c1e 0x33041118af103ee 0x161c122800109be) (w 0x16d40dc8a608423 0x228c37c82250302 0x21e42c382450422 0x22bc0ff802d037a)))) (q (q (q (w 0x28d40964085810a 0x162096c0010942 0x275c2788af116fa 0x22c2108c72b09ae) (w 0xaa412b88af1962 0x2c410887a70e16 0x16d41d58681025a 0x33846058a430372)) (q (w 0x97426b85910166 0x7fc0de80850e56 0x1eec0688582810b 0x7c0bb86cf13ae) (w 0x27415480190e16 0x8940b981b90fd2 0x17dc47c88551746 0x54400184df04aa))) (q (q (w 0x1a6c08c82570f86 0x6f464080c3048a 0x2712059caa1015a 0x4b616380d18302) (w 0x5de7bb841d03a1 0x34240bb84e701a1 0x43c0598059025a 0x95c06182450d36)) (q (w 0x1f0c0568aa11902 0x21428b8151037a 0x1b40e680248167 0x25b43c58a0b0ece) (w 0x305438486df0db6 0x1c2a012c2570186 0x4640dd80631f46 0x38641544063822a))))) (q (q (q (q (w 0xefa00ec01d003e 0x2cc016401f83a2 0x34604280ac8167 0x552087c1dd03d9) (w 0x1fa4340890518ea 0x6f44408903016a 0x1a6c10287e8822b 0x7fc08a824504be)) (q (w 0x6f444080d102a2 0x79a08ac0851206 0x122414388570062 0x43c5e984d107d6) (w 0x23e405880bb017e 0x1a6a018c855119e 0xc412281731746 0x135c75584eb09d2))) (q (q (w 0x6f44408903022a 0x54404281ff0166 0x17dc001403181a2 0x2ec018889c8177) (w 0x7c2384031810a 0x220448188f70302 0x7fc0598031037a 0x1f9a00fc08502a2)) (q (w 0x95c0c088411ade 0x1a0464080590e8e 0xc40de801f0bee 0x214550808503fe) (w 0xc66548252803f 0x287c44284731d82 0x2162bc8151037a 0x2ce49082c912a5)))) (q (q (q (w 0x2174107806316b9 0x10440128481003a 0x65200ec2570186 0x17cc00e84cd09be) (w 0x6f401680850166 0x189200ec4110af2 0x161c00f801d0b22 0x960de8ca6803b)) (q (w 0x14fc23683011335 0x2c22031c5791606 0x2162bc886314d6 0x1fb400c839b027d) (w 0x3ab408e885d1236 0x185c03140198186 0x7400f802d004a 0x7c0a881bd012a))) (q (q (w 0xc200ec5870af2 0x287c442811b08e6 0x15e40a881bd10f2 0xb1c01c4025805a) (w 0x47426f81730fda 0x91434d8ead07e2 0x940618579037a 0xc6016801f003a)) (q (w 0x10b401cc2451ce5 0x314c50887670b06 0x30c01888a10116 0x15e400f802d004a) (w 0xa8c1b74025803a 0x18b43b883410e1a 0x10b434581410b06 0x33840ef8c270372))))))))) (q (q (q (q (q (q (q (q (w 0x135c2c88c0b1486 0xc60de872b04ba 0x28d42528509184d 0xc2031c72b166a) (w 0x97400e801f04ae 0xc60de80250e56 0x5cc3f082c700ed 0x18c0588b0b100a)) (q (w 0x229442588af1142 0x1cac26b825d0062 0x7400f81bd004a 0x5cc1a78152804b) (w 0xca43b888030dca 0xc44a828b1dea 0x287c442880b0c2e 0x7c0a881bd04ba))) (q (q (w 0x2622018c0250af2 0x1de0618b490f1a 0x1dc00c85a50449 0x7c042817305be) (w 0x9430b82450186 0x5cc0ac4019803a 0x137c6af80e903aa 0x185c0018019099a)) (q (w 0x15e400f81bd0062 0x51200cc02d004a 0x30c0b987e105a6 0x228443c808b05b6) (w 0x6f40168019115e 0x942bc801f02a2 0x6600f801d01a6 0x2b200ec1bd1901)))) (q (q (q (w 0xd0417240258032 0x77c31687e90063 0x5047078225077e 0xc345811d0bee) (w 0x7412285650f86 0x2a84012801f0032 0x27420a40258032 0x134a03bc2df0fd2)) (q (w 0x135c21682251d8a 0x54c2bf85810162 0xca427b86dd0ed2 0xb403b8173101a) (w 0x4742fb853904f6 0x1f0c55080030e8e 0x185c05682450aca 0x7c00c8025003a))) (q (q (w 0x1d40c087de8007 0x224c443872b005a 0x660de835904ba 0x47431282570091) (w 0x2c0c2c885871dfe 0x54400f80030032 0xfc40bd8416804b 0x2462024c0c30d36)) (q (w 0x2c40314075868e 0xb403a811d0d36 0x7c00180190092 0x66012824502a2) (w 0xfc40728c270059 0x11440c0817b0fc2 0x6445788a11146 0x66001801f004a))))) (q (q (q (q (w 0x1f3a012c00300b1 0x150c11f8b1101aa 0x10440a8849f06d2 0x289c51e87111606) (w 0x5ec03ac6dd0093 0x30c581853f1336 0x329c30b802d004a 0x1de00c81bd003e)) (q (w 0x21040e480751c45 0x14fc0bd84fb093e 0x104403b872b00b2 0x7c0018ca70c2e) (w 0x662c38019037a 0x641228d3500b1 0x1d605680198006 0x1a6a00ec0190039))) (q (q (w 0x159408e8245042e 0x6400f8025003a 0x7600c8aa100ea 0x289c51e871103d5) (w 0xc2c0f787ce804b 0x17dc40c83290306 0x1b543888a27004a 0x50c10b89690dba)) (q (w 0x47430b874702f6 0x1642b28aa11902 0x6400e80ad0bf2 0xe0de801f0006) (w 0x16440e98b6d00f5 0x21046b740198002 0x95c0bd849f0302 0x1a042c38ca70a7e)))) (q (q (q (w 0x6605681bd0032 0xaa463181b901f5 0xae411b878b1d26 0x3844131869b0dbe) (w 0x95c12c87f7016a 0x1a2c08e8bf50be6 0x16440e98587194e 0xc0de80191606)) (q (w 0x7e7418674803b 0xe6c631862d0b65 0x12ac26b82b9046e 0x11cc2408a670d36) (w 0x95c5fa811d0186 0x2c0c2c88ca70d16 0x17940168019037a 0x2b42c38003003a))) (q (q (w 0x1a742c882b08033 0x1d675e8712803b 0x66001801d0031 0x12203bc0d900b1) (w 0x266c36e807702f6 0x7fc5818151097e 0x14fc0de8ca70b0e 0x167a00cc0190c2e)) (q (w 0xb403bc72b09e6 0xabc05680030032 0x115473940038006 0xb1c0e180668033) (w 0xb445787e11aaa 0x216163866e80f7 0x241204ac1b9094d 0x8e2012c8f5004a)))))) (q (q (q (q (q (w 0x2ce4818eab013a 0x52a05ac2451a61 0x9444e40bb8912 0x2fe27e8230804b) (w 0x1d92068c0031495 0x1f4c01640d396da 0xb206ac9670c4a 0x406a80bf06a6)) (q (w 0x16442f9803701a6 0x5840b381d3037a 0x2fe056805901a2 0x29aa06ac1ff1021) (w 0x128c04840e583fe 0xca427b8769179e 0x185c24f81130a7e 0x59c0b08b03132e))) (q (q (w 0x2b4525858703fe 0x74c05f80030be6 0x214457409180b2 0x21b454c40858fc2) (w 0x6e42c88061005a 0x295412282250c2e 0x20a40b987db058e 0x2440a080030aea)) (q (w 0x18b40188186817f 0x9141128019037e 0x50400180bf14aa 0x142c2c140318122) (w 0x1c2c38689d70502 0x3b45508eab19d6 0x18b41a08a370572 0x91411281b9037e)))) (q (q (q (w 0xc40b386170bee 0x1a740a081d3037a 0xda441a40318122 0x7fc35f89e5144e) (w 0x31d43b887670ed2 0x210c20887ff179e 0x2bfc2028834817f 0x1f6c16f82c70b6a)) (q (w 0x210c07980bf02e6 0x1efc4148031108a 0xc04882450032 0x170c0dc8052817f) (w 0xae4177822519de 0x22e40ff802d085a 0x2fc00e80750e32 0x29540488031048a))) (q (q (w 0x95c0fd40538006 0x14bc0ff808502b6 0x10ac511870d12da 0x16d42d387710ed6) (w 0x6e46b382df0b06 0x336c1cb8a85085a 0x59c01886d70072 0x14c05a824502c2)) (q (w 0x27439740398122 0x1d1c75582df0f86 0x10dc2ec8bdc810b 0x1d1c40680851386) (w 0x17dc12280391542 0x14c0b3816b02c2 0x92404881d30062 0x19c3fa40318122))))) (q (q (q (q (w 0x5bc4174039929a 0x2160cf81a480a7 0x2462df81490cf5 0x2760de80311119) (w 0x135c270872b0041 0x288c641820c816b 0x1b9c2d388930856 0x91401080a50c1e)) (q (w 0x1cac05a8cdb0dae 0x584443825d194e 0xc41381670fbe 0x27205ac1bd0062) (w 0x6f401880b518fe 0x2765c884a68063 0x291c31540b580ce 0x34205fc5b91536))) (q (q (w 0x20ca068c03102de 0x2b4c54c84010676 0x169c03f87db15fa 0x16d42dd81810372) (w 0x9143098615044a 0xc40018a5508a2 0x5bc001884301a2 0x7405f40e98062)) (q (w 0x344074869d1d9e 0xc400180530062 0x6f400180311122 0x37dc732805c8007) (w 0x137c0f28c36803b 0x26473283e28063 0x14e161882114ae 0x295c53584d70d75)))) (q (q (q (w 0x42409081331342 0x3841d3815b1e36 0x16642c9861e80bb 0x3460ba87da817f) (w 0x3e5c3fb82c106cd 0x27943fc84c481c3 0x22ea074c7671422 0x1a1a076c8bd0442)) (q (w 0x3b207dc99b13d6 0x62076c82b0186 0x2e461e4019848e 0x280c4b2410f8582) (w 0x30c6b7411586be 0x46e407882a8233 0x143a08ec4791249 0x47448c412d99ee))) (q (q (w 0xc7c3018032823b 0x3c1440f82f9049a 0x474239800301e6 0x207a099c29f0042) (w 0x4cc22f8ca9035e 0xa7c010811d08e6 0x204c1378568823b 0xd6a08ec11d1262)) (q (w 0x4ce4f685811306 0x1f8c75f8f4915f1 0xa64010816915ba 0xa9a09fc29f1196) (w 0x5f43514145940e 0x131c048867c8293 0x52e2638e2e8123 0x18aa0a8c53917fd))))))) (q (q (q (q (q (q (w 0x131c73a8c4f05d2 0x140405d41539d7a 0x1fd404688188177 0x56600183cc82ab) (w 0x1bf20b0c3d112d5 0x3f401083551d3e 0x2f9c2f28cd904ee 0x57409641678b22)) (q (w 0x34c000811d02d7 0x3bfc2c381a1006e 0x8400180171496 0xa7c05685910c4a) (w 0x8240b1849e823b 0xa7c01087f50172 0x824096849e82df 0x143fb875901a6))) (q (q (w 0x4740b4816f0be6 0x5c3128a4b0042 0x5642c8829f0006 0x8c2002c587015a) (w 0x4762c880ad17ce 0xc743c7871d0291 0x45438389fd0636 0x1f3a0a4c25712ca)) (q (w 0x11cc0c481b502c2 0x2b434686811606 0x8425f8a4b0cca 0x5642c38005023a) (w 0x17cc4328935053e 0xb0404887f482c3 0x23840a482b902c2 0x1a342f9893510ca)))) (q (q (q (w 0x1408e80210cca 0x292c14f81590b0e 0x120412c8f968123 0x2443408b031e26) (w 0x47401080ad1496 0x52614f8587000a 0xc7c0b0c1130595 0xab2011c49f0046)) (q (w 0x1fd46b582c10172 0x84239802302ba 0x5847044023853e 0x161c001849f0bc2) (w 0xdc069816b02c3 0x11cc01185f3125a 0x16440a481b70d02 0x1408e8021015a))) (q (q (w 0x8e14f81590b0e 0x120415c84d7003d 0x6ac0008b030612 0x292c0488fa70952) (w 0x16440568b6d17ce 0x161c002811d0042 0x140a00fc023053e 0x89451181670b4e)) (q (w 0x1c541148f270ea6 0xc7c0898ac10066 0x58c0db8681093e 0x161c0028023003e) (w 0x160ac829f015a 0x1dc40f184db0bad 0x10ec11680710eaa 0x17cc49a892b002a))))) (q (q (q (q (w 0x45415f82bb0396 0x34a00fc2570642 0x7a011c001011e 0x401185f304ea) (w 0x46407d849f1606 0x4741388021097e 0xa7c525801716da 0x1429f80ad0b22)) (q (w 0xc1e6858704ae 0x4cc2fd8c94803f 0x57424f854d0bfa 0x17cc49a892b0fea) (w 0xce73482c10642 0x574581847302c1 0xcc49687f70046 0x47401082c10b22))) (q (q (w 0x14fc00f8e690196 0xc1e68005015a 0x8a019c29f0b0e 0xcc3458169088a) (w 0xf3400f8e690582 0xc056853f0b0e 0x185c002c0050b22 0xce1bc88a0803f)) (q (w 0x153a038c5010e55 0x2c0a048c7b301ee 0x254c07981ff06ce 0x32c0488955125a) (w 0x161c002829f02b2 0x2460568003003e 0x156c283848316ed 0x14fa069c65f0c9a)))) (q (q (q (w 0x1dc05640f7803e 0x1b6c2fe8e3881f7 0xc8414f84871d2e 0x8400f81ff0be6) (w 0x2440ac80f701f6 0x47614f80050b0e 0x17f464a85fb13d9 0x2812099c3210a9a)) (q (w 0x2e40dc815f1bca 0x5740b587f51982 0x47441e8133093e 0xc2f980fb0042) (w 0x5640488587053e 0xf7c67c40fb81ee 0x30ec0e38a6f01a6 0x400d8765093e))) (q (q (w 0x24e44348517011e 0x1c4010894911ca 0x37200dc29f015a 0x2c0c789899b0a72) (w 0xa7c03880210036 0x3dc1908091000a 0x252405681590b0e 0x7fc0d6401b81f6)) (q (w 0x1400d80718fee 0x6e07d80f702b2 0x40cf81c71981 0x1b640a640238046) (w 0x2fcc15d82bf073a 0x3d438f858117e2 0x3adc08986bb09ee 0x24e443483211036)))))) (q (q (q (q (q (w 0x23c0ae80e0811f 0x1dc01080231606 0x252400d883f006e 0xa7c07b80ad01f6) (w 0x564048801f0b0e 0x7fc45d401b881a 0xe404e866e806f 0xa7c0108eef0fea)) (q (w 0x10c0118b028073 0x5a401c85f3047e 0x289c4b68163093e 0x27f43878a1113ca) (w 0x13c438e871f0e42 0x2b429f8eff1dfa 0xc00b80cb1496 0x56400d8587053e))) (q (q (w 0x66c4704023803e 0x1242f786748073 0x2cc415c86dd046a 0x14340ba849f0142) (w 0x2b450d853f0006 0x7fc58140398072 0x17cc3fa82c11736 0xe429f80710a7e)) (q (w 0x2b42f28021097e 0x7c0118a4b053e 0x142c3801b02b2 0x1c7c01a87748047) (w 0x23201ac11302aa 0x17cc27b87f70e3e 0x44c2a18169006a 0x58c1908b03093e)))) (q (q (q (w 0x8c1f2853f03fe 0x1400f81590b0e 0x33440ad40058036 0x201c6be80208037) (w 0xab200fc15d004e 0x2b7403080211d7e 0x3cc08d88bb003e 0x232444b829f1eca)) (q (w 0x164400180171056 0x185c00fc003117a 0x841cd8ee48047 0x3d9403084510852) (w 0x16440b48add0fc6 0x232444b8005053e 0x8c00180171056 0xe8407e40238c2e))) (q (q (w 0x32bc5b68f1a806b 0x266459d40398002 0x228469c847304d6 0x9c40280210072) (w 0x228c2c8829f02ba 0x18609184fe8093 0x7dc0dc87830445 0x469c40719982)) (q (w 0x1dac038857f02d6 0x18401080b90156 0x2a8404580490fc2 0x140a0829f1146) (w 0x20a445785910046 0x243203bc003002e 0x3554010839b022e 0x5a403084290fc2))))) (q (q (q (q (w 0x20a403b8aa108a2 0xc00b829f115e 0x1de2c880050046 0xec4046c31d174d) (w 0x160c18383630cde 0x1c4438e879f1b5e 0x27f42e9875313ae 0xfcc13c870b0e0e)) (q (w 0x3cec0dc8d190496 0x140a085f9044a 0x20f44118d0704ae 0x164402f802101e6) (w 0xa7c03b88430046 0x5c52a8681106a 0x55c6d7408f8006 0x1c743918a1113ae))) (q (q (w 0x1a04047822906c6 0x295402f80f30042 0xa7c41b8d071086 0x16440118003002e) (w 0x27f400e408f80ee 0x1ca200ec2c304ae 0x7dc216816b186e 0xd8c11482231ce6)) (q (w 0x74010871d0ece 0x50414f800300be 0x2461618591000a 0x17dc2b38e6b07c5) (w 0x1a040ae809d85ea 0x30da050c2c30006 0x1c344eb82810a16 0x8940dc8ceb0e16)))) (q (q (q (w 0x8c1618077000a 0xfd401780788157 0x15fc61b81cf0772 0xa044d780bf0c72) (w 0x27f43dc896d13ae 0x1c7439087230e4a 0x1184055822906c6 0x24470a82c304ae)) (q (w 0xbe0118077011e 0x15c2f384090c25 0x13240d481210fba 0x159a03cc50f02be) (w 0xc6403c81550bee 0x157c4fe871d06be 0x8940dc81bf19d6 0x2eec1d581410006))) (q (q (w 0x16440918a35000a 0xd2420786a680f3 0x14cc1f3881d0b5a 0x275c4d787bb0372) (w 0x1c8439189fd12da 0x91c2ae86270e3a 0x28434080790452 0x24470a802f0042)) (q (w 0x140a0829f0586 0x1dc12b85910046 0x3b8c2d0402f811e 0x1e7449282f9063e) (w 0x16440ae8039103e 0x1c40b5881e80f3 0x2b743fd80b90132 0x1f0c030802100f2)))))))) (q (q (q (q (w 0x50414f8003005e 0x95c2c88023000a 0x2432017c08f00ee 0x11743ed86bd079e) (w 0x1bf426b8b8f0bce 0x8c52a845100be 0xbc03b8591000a 0x20bc421829f1a0e)) (q (w 0x4da02fc003002e 0x74739808f8e3a 0x272048c2c308a2 0x58c34082c30006) (w 0xbc02f80050122 0x3de2048c02300ee 0x1fec010839b09ae 0x18415a84290dfa))) (q (q (w 0x2443e1845102d2 0x16440118005053e 0x185c02f802f00ee 0x33ac15c8d988047) (w 0x16b431581b90caa 0x16e40a0859117ea 0x2e40a28faa805f 0x1fb202fc8a30fc2)) (q (w 0xbc7bc870b1c3e 0x179c248802100be 0xba434086511aa2 0x366426b83c30572) (w 0xe6c315865516de 0x16b42d583650372 0x3e9c0a0829f0b22 0x1401185b90bf2)))) (q (q (q (w 0x54c258402f8c2e 0x3e9c2dc8b5908b6 0x17e414f8003005e 0x8e01180050282) (w 0x612017c13f1191 0x13e414a8f5701fe 0x3e9c1a683770a5a 0xa8203bc5b90bf2)) (q (w 0x843f089b5085a 0x12431b897712f2 0x228c414808b00c2 0x2a8445888af1a22) (w 0xc00b8023053e 0x26a024c01f0b22 0x30dc6c687fd0172 0x74010815d0ece))) (w 0x211403080530586 0xa7c499874712b6 0x1d8b22 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,1581242),(2,16107651127),(3,1139547611097399374),(4,195),(6,98967590600843),(8,98967590600851),(9,7932924208294927843466),(10,80273610948714),(11,136352328269855),(12,16174932113),(13,102265722757270),(14,5111781306084127704350266277421086),(15,9150593969138768019511),(16,14362787926),(17,16980066359),(18,126039814835736222025089102),(19,14430101657),(21,14429937823),(22,14362820694),(23,5111781306388868114633819800690743),(24,871582634144947686614732644408),(25,36225235863981354840474288527415656496),(26,954876934147858626),(27,105560767414336),(28,1017933926201811097),(29,1499312),(30,1393961290517423085942268285764116435016572982),(31,1414163272303001611),(33,131956496031856),(36,9150593969138767970359),(37,119861197529259),(39,56995538679603557308529388907885961238),(40,93547158688905786350829006434148986099348587759861794),(41,5111560932205396000261724220907575),(42,936862535705043083),(44,15033966688),(45,1117024664151580879),(46,343041848601418568836789389026263468351547),(47,4543720310854979530535044374781990),(48,68312241840510785236246583),(49,132505581248662),(50,4612208495362153349176),(51,12618117929805699014681),(52,37782510941179012280967224),(53,66196695470210570413162650),(54,93695994163116321102151711),(56,56221396913574099105816598),(57,309515236545769524621889232925),(58,136905372655823),(59,5111783787105904639729813071200371),(60,337597330568305432534337782653547343994930),(61,614082943879771398753428652087),(62,4888617853996325480650741540986939),(63,1013431425616298014),(64,2028471242300489109506482273075206),(65,1117006519592108152),(66,9150666031132933439622),(68,2398342469450127876118),(69,9150593980688405045306),(70,2271889864780300121884744699224098),(71,226511274123320),(73,100615985455218),(74,11437733493363985276953),(79,76171514199737915480170550),(82,1941675),(83,4422102624257213091369524367876211),(84,136905372393653),(86,1966286),(89,5111781304273764407617087435554871),(90,103374595103369779470589977),(91,63145469517484062153582066820149117012),(93,1121516718168154259),(95,203417369485362),(99,623997044324442237820900343923),(102,7626810007714493832351594782195768),(104,1013396788113293336),(106,85769558114332),(107,208915598712892),(108,62566523287974682772627478),(109,623989487689375270816709279792),(114,1135030261869592669),(116,106695340947418739758481430),(117,963870386419859607),(118,37222805922687972773123801819881365559),(119,98968060395688),(120,1121528812863619186),(121,932347385568043097),(126,116561924391106),(129,73752481730198266766049433),(131,1121523862712033394),(133,132503500677234),(134,1499200),(135,37783175005943020575449113),(138,26296534923594534450774047),(139,15237555588272455344153),(140,37782141862168605111869469),(141,986402130733039646),(143,94018043199622),(145,68312241624333605075951671),(146,963873136138510451),(150,7896026206101581267083),(151,707150362641645626),(156,136905372663985),(161,1135020366264770651),(163,5111707018196643172749321368453142),(165,9187577539179641741465),(166,4817131121846527992575238000453777203944292386),(168,75264524164657479972036667),(181,963870386487009419),(184,15570755699),(191,64987548226604016281632883),(201,111612913967270),(203,203417369329699),(204,873790146729820294),(206,1135012671697158205),(208,8264686342705036927031),(209,9335174030108285911094),(211,873793445264703622),(212,873797843311214726),(217,1392679),(224,124257096310953),(233,15033966698),(235,76171514199762114736406643),(236,69955653855569445169670854628402978838),(237,136905372426409),(238,977399330331181209),(240,12416614566),(254,37783396492985339442847800),(255,1794162),(256,119861197529271),(257,8855446083207043825808),(259,66498484158208914511577236),(261,8892380096053118427302),(265,9298023808194401697969),(268,1135039612819316912),(269,71636972226331059042861204),(271,596749967690269139898234003485),(279,16913408169),(280,136903627759816),(286,104576695600647841765367834),(287,940939013525403961419945697309),(302,14564114486),(304,102816686727334),(306,100617462112370),(310,100617327632498),(312,37783174906860529969782809),(313,819754100241612915),(314,123705595084824),(318,1747451636638908488),(321,981904030141407347),(322,14020966716625669070901),(328,13825359962),(332,1135025316483555392),(341,1116998273120755879),(346,1117016414861123641),(347,8597025012095827361942),(358,36272091640008665385730100),(362,1532018),(370,1085473625686319257),(374,1121502422503915692),(376,1121498023584948377),(379,1116998273120780440),(380,9150566931048664883227),(385,9150422796064212107291),(390,114852565094406982325723196),(406,1121509568993919144),(409,4340955645010649875449451178524819),(424,873797295233360018),(435,37782510941183410327478328),(445,9150666048727804207219),(447,1117024664151457990),(449,12282405014),(450,15052993577442018517068),(452,132506990690505),(453,36573585126071831024336951),(456,1085491219483205826),(459,968387731150594182),(460,119311240388806),(467,118211392823431),(469,15168364679),(470,963883583378350214),(478,1135020366264541245),(482,123707273224246),(483,37783396492984790827851801),(485,143617366974359995321851920390),(486,16107700288),(489,76170591758901411733299226),(492,119860660584614),(493,12765628834200420605963),(494,12175328513094859710474),(496,13873000950870357991480),(500,119860459298954),(502,93700311277771685368356886),(508,132504104640691),(510,8855486613404666618000),(515,1441218405574606903),(517,123709421002775),(530,995415378779332723),(537,100617394978988),(544,3394610782210705563670),(549,123708951306438),(551,954878033860771985),(556,6490975243523901606472836494704662),(557,1121520016837673154),(560,1117015866715349079),(563,8043748803866770161779),(566,74962256262186360202010711),(582,981902380739747955),(583,76171514199754417685233858),(586,981902380672106611),(587,995413729042055362),(589,72542412189929220567335027),(591,16107405340),(595,11437526309087280939033),(598,132506252337350),(599,6161505284834560516118),(601,4612095886679368613917),(606,517281375679174868712554183172882679701521),(607,1080963976730959895),(611,1121515617918664857),(614,9150593986729276547159),(632,15101255887),(639,14430101654),(642,8892344074404938547394),(644,1085484072456282306),(659,1499286),(660,121510599155912),(670,8855301946026721779865),(671,16913399932),(680,136901479882905),(686,113261778706604),(690,14631419994),(693,96723363547906793613566012),(696,1121514518608445634),(697,1135030266232520860),(706,842273747646120104),(712,1859699),(717,869298644482130088),(718,98967590625448),(720,12765664863547799822362),(739,1117024664621220008),(757,1135043461982560371),(760,1013431425616593053),(770,12081004712),(779,2072690),(786,9150666048729750560883),(788,9298086840439994327101),(789,1121528810447405224),(790,98967590600871),(791,15235178610),(793,1099002567986659442),(804,309520072913274905323253260317),(806,136905641074802),(813,1135043461982617715),(814,1135043461982355571),(824,76171514199759365017714803),(827,106115557187752),(837,138553096355955),(846,139104932995265),(860,15089887040847405711394),(861,29319845722916825407643674),(862,963870386419859479),(863,3547451),(868,63145348291000416570214240597918048285),(870,3449113),(871,3514649),(874,3416349),(875,16174817450),(881,3514655),(885,873801143523885190),(888,6715331001493094449206),(893,1135039611208851623),(894,1139534415280079055),(902,3547447),(903,3383611),(909,711649014735487006),(914,3547457),(917,14497276111),(918,8855455087107763282035),(925,3187019),(926,9150562447244609880232),(931,16913121404),(936,34760196396652087829258262),(937,3514711),(946,1080944184179867760),(963,846825948315481241548315213846),(964,36574286205931623916429337),(967,3416435),(988,3383667),(993,16644685944),(1006,66497856869814173953056908),(1013,72846488431799449416114232),(1016,66498779238556251163148428),(1056,1013393482733314071),(1062,837749804301860922),(1075,132505849684173),(1077,10551947485560401289245),(1079,1135039612819472588),(1110,284753715308082447079826571286),(1134,4612172457219889520669),(1140,9298280537014675341427),(1156,9150404801458388541468),(1157,7505115550092362133623752429551632),(1161,1121528812863660146),(1169,1121528813467639922),(1175,1135044011470110891),(1206,3449209),(1211,4464634536726975152184),(1212,4464634536726706651192),(1236,123708951281809),(1249,136905372827824),(1251,15571108023),(1253,1121523864993988761),(1254,1103481976277581939),(1255,16174735529),(1259,3514721),(1264,37783396492986988710199325),(1266,3383643),(1268,9150296712869919252510),(1271,4612122915974116999197),(1275,12282364074),(1276,26297162157928486757777430),(1278,3383607),(1280,4464634531777360658488),(1282,2398324453952576495638),(1288,3383639),(1292,11812577419),(1294,12282380438),(1295,9150593984536427307062),(1297,119860660584619),(1299,3416445),(1302,9150593972441799458873),(1303,3579082729848245289008),(1307,132504104698040),(1310,3416411),(1311,15167996073),(1312,41875225666765077449196669880588877850),(1313,1085491769440329905),(1314,1441187618577784849),(1316,1121528810648805490),(1317,16107421726),(1318,15570878647),(1319,1499306),(1322,13825720350),(1325,864793938631483456),(1329,12550799499),(1333,1135030266030686301),(1334,1080987070167130256),(1335,13960339591),(1337,4612208486566060326968),(1338,37783211917445566571151389),(1346,1135044011469701291),(1348,9298275992726473170974),(1352,1116998267818156087),(1353,13651153631026661179442),(1354,8855279414832968810608),(1356,4464580488031405129753),(1357,1121528813467312242),(1358,1116976274834137143),(1360,13825949754),(1365,94002247481121952548454448),(1366,1441218405574565936),(1371,7084369466306188484638),(1374,1548461),(1375,1392809),(1376,11585073225236054728730),(1379,33853797130285256305639458),(1385,1085491220020134095),(1386,1693481561116835896),(1390,1116998272919207993),(1392,14430101706),(1396,1080969475833340048),(1403,309521584070549423609117614102),(1409,16107913306),(1411,170978420654128),(1427,8338892204898954502259),(1441,75264192533143952200892568),(1445,132506319249577),(1451,75264524164657480039145532),(1454,1288077325875011610),(1462,15168299143),(1463,136905574195416),(1472,136905372827856),(1482,1859771),(1491,33853797089752859659304994),(1497,972895731106177177),(1505,138554640179401),(1508,15168250022),(1518,4612172460518827057181),(1523,136904365957321),(1528,1441220604597854264),(1529,1441220604597854256),(1530,16711958697),(1533,12483747975),(1535,75264524164657480039145531),(1539,1441220608355999797),(1544,14020088512500852293692),(1550,1135039612819472587),(1555,14430109903),(1559,138554640031945),(1562,5050894460773731803735194545209366),(1563,1585333595798167632),(1566,37783174906860530037088278),(1568,127557241716871),(1571,118211392790675),(1581,972895730300936330),(1584,123708951314577),(1590,136905372745926),(1593,136904768463029),(1596,136905372598441),(1598,963857191877664907),(1600,13825916982),(1602,4612122915974116933661),(1606,68311614263863674535338006),(1607,9297978754048064987190),(1616,1441187618846318617),(1619,16107618358),(1620,3579078226249758760989),(1622,16174629009),(1623,120407194804371),(1628,16174653610),(1630,132506252337354),(1632,12483608714),(1637,873796744135131270),(1639,119860660584586),(1640,12483608731),(1642,873791795997261958),(1643,106662426919046),(1644,1695939),(1648,124259244040358),(1649,37783175050993312446734358),(1652,12550774929),(1653,11437499272096421175334),(1656,136905372598445),(1659,963870386017198219),(1661,136905372745894),(1662,11585118260682304167978),(1664,121510666264714),(1667,9150449851754554531870),(1669,96719895442927891903873054),(1672,9150449853955188408377),(1675,56826413423925238221193362),(1680,1135039612819210412),(1684,16174653606),(1685,1017931177355690118),(1687,10201194520),(1688,1441927),(1696,1121530462130987175),(1698,56826413423925238221193367),(1699,127556369473702),(1702,1515689),(1705,34760011924705551143452694),(1714,8080547694432385982598),(1715,1117015867252736089),(1720,13825671192),(1721,1908905),(1722,1135044011469701289),(1727,1008925627905581208),(1732,86869069742110),(1739,1117024664151195814),(1740,136905574195384),(1746,1860035030454681622),(1758,37783211917454912755327005),(1764,1117024664151318696),(1770,9150404784419448447030),(1773,15168225463),(1779,12349530290),(1780,114363102224523),(1783,12953403561),(1786,118209849516191),(1788,98967590600810),(1791,74961702814812763639717946),(1795,123708011003928),(1802,15034073184),(1808,11437373169657520111647),(1823,9150404794861318774800),(1832,8265136755452319170704),(1837,1135039612819472591),(1850,136905372663992),(1853,11843201539279130247199),(1859,824242854582894622),(1865,1080962878159519856),(1877,9150512885652569923662),(1880,72846488427326089177825432),(1882,9298275991627162722397),(1889,66499000698579723998519450),(1895,138554639917225),(1897,4543799551110257259754182165364767),(1914,1585335794821455960),(1916,1044959372726878408),(1918,11806479223652350386231),(1919,16644964472),(1922,9150666047630171045977),(1949,1974441),(1970,13825998912),(1974,1392775),(1977,16174629033),(2003,16711704688),(2005,12618009843414642122777),(2012,4464634536726975143992),(2016,7505105637502890508614596360028190),(2017,64987511238522682488291475),(2019,1085491219147350155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577737 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6e418183e10b59 0x25b46758ac1060e 0x1c7439089fd0e1e 0x1644001801717e2) (w 0x1f0a048c32104ae 0x24468382c300c2 0x16440018017053e 0xfec27180808123)) (q (w 0x30440fe8a9300ca 0x2fc0c883030c6e 0x33ac5608307007e 0x27f438787b9144e) (w 0x30f438e871f018a 0x95c001801717e2 0x1e43e1403f8642 0xfc68382c3153a))) (q (q (w 0xa7c00e80910042 0x7c00180170046 0x330200ec04904ae 0x5740b587e3012a) (w 0x2794513823f100e 0x1d9c3b4870d0d7e 0x22ec0108ef50ee2 0x22f4079811b0532)) (q (w 0x3d9446588c91056 0x8c14f88971186 0xca00fc003002e 0xe9c1cb822903fe) (w 0x57401188b1053e 0x301c5d340339542 0x28144fe83b30e3a 0x7e4253805f1532)))) (q (q (q (w 0x2e466080710372 0x1f84019802102d6 0x22c4f7880502ba 0x22bc68888a31052) (w 0xa7c4258aa11162 0x5c00280230bf2 0xce00f801d0006 0x8a43fe84af044d)) (q (w 0x2b84013804d0162 0x17427f83a7072e 0x3941c540499266 0x24cc001815d033a) (w 0xeec046404d8046 0x3e461b84071942 0x27f436789d70e3a 0x129c54c8a050e16))) (q (q (w 0x330202ec0b90586 0x6e402fc01b19ee 0x8402687fd00ba 0x256c42280f30092) (w 0xa7c43a89330e8e 0x5c00280230bf2 0xcc00f801d0006 0x3cc1b38d888093)) (q (w 0x341c421883714aa 0x740018017053e 0x13600f80330092 0x10b43058aab07d9) (w 0x10a426b822915ba 0xe9c1cb80270162 0xa7c27f83a50e56 0x172c20983dc80bb))))) (q (q (q (q (w 0x1cec290851d0082 0xfdc5d9827d08d6 0x1a5c26b84e909d6 0x159429c8ef500d2) (w 0x10619080d703fe 0x1f0c2768d2f1d55 0x1a61b3829080cb 0x289c4eb804100ca)) (q (w 0x1c7438f872313ca 0x38543e182c31dfa 0x173467e404180ba 0x29cc34b8439059a) (w 0x25343ea8eb50b02 0xc8426f84d909ba 0x1c7c513871d0e1e 0x1765f8872313ae))) (q (q (w 0x1741b389ef01a9 0x177421c8bdc80bb 0x1ae41158bf280e3 0xc840a683850e4a) (w 0x4657811e80f3 0x8a417c82231a62 0x1c403c8c850d76 0x38fc4a088711d6a)) (q (w 0xaec15f8a911212 0x5740b2805d0586 0x56a02ec321053e 0x2c43f6801b1aca) (w 0x29bc1cd84c31f56 0x275c2c1842d0852 0xd9c38e87231422 0x17456e8d6717e2)))) (q (q (q (w 0xcc02480410042 0x14011801d003e 0x13466c829f0006 0x574364881280bb) (w 0x2d433740719256 0x25b40388d670fde 0x1c3c50889e5144e 0x1c7438f872113fa)) (q (w 0x174516893117e2 0x12402680410042 0x1400e801f0066 0x1a202ec29f0006) (w 0x38543e184610586 0x134020802100ba 0xc00f80330092 0x7600e8005053e))) (q (q (w 0x18dc0ce8dff1401 0x3444414806102c6 0x225c55088b1115e 0xc00b8023053e) (w 0x14a00fc591003a 0x232c4ad884502c6 0x7400180170046 0x114403e4033803e)) (q (w 0x210c415807f14aa 0x7c019802f0083 0x5c00e80231786 0xfa017c003000a) (w 0xbc0488021056a 0xa7c00f80330082 0x745e18003002e 0x1ea00fc0050046)))))) (q (q (q (q (q (w 0xe6c0b48c1d0b6a 0x114421484f1197a 0x5c0118aa11052 0xbe002801d0006) (w 0x843ff806701a1 0x289c1cd83a5047e 0x12b43878a1113ca 0x7fc38e871f106a)) (q (w 0x20f44228a5517e2 0xa7c68388431056 0xc00b80050046 0xce017801f003a) (w 0xf4446e85cd0965 0x22ec0b18cbd100e 0xc4618f651196 0x1c7201fc023000a))) (q (q (w 0x1ff4010839b022e 0x13c4214819d0ad6 0x256c228816302d2 0x8c14f80030e8e) (w 0x17a020c005003a 0x10a40b48c1d0b4e 0xa7c22884f1197a 0x126002801d0046)) (q (w 0x17dc40c84bd0f9d 0x5b40b180250286 0xfc19080230bf2 0x1b5400281ff0aca) (w 0x1c7438f870f144e 0x10402487c31dfa 0xbc01981ff007e 0x21ba00ec01d003e)))) (q (q (q (w 0x27e4433846b1d86 0xe6c33888070252 0x1cc00081b90332 0x33ec5b685ab17ce) (w 0x3e9c2c8825701da 0x22fc42785b90bf2 0x20ac06188bd1196 0x7e14f80750042)) (q (w 0xda012c1c71881 0x22f4061801f01b2 0xc44b88cb1056 0xa7c03a80210046) (w 0x3b0a00fc005003a 0x123c437802f890a 0x4097884d10ce 0x19c42dc85ab0a2e))) (q (q (w 0x3e9c011859117ce 0xce00285f9003a 0x11cc6a985d11869 0x51c45084d70a72) (w 0x228c41480c30066 0x8401188a91162 0x33ec0dc829f00ea 0x16e42c885ab0736)) (q (w 0x86a019c005003a 0x12dc4e18d210432 0x135c5b7813911d2 0x1d4c5ae84c30212) (w 0x30c036870b0dc6 0x16ac1cd8cfb0372 0x142201bc5b90b22 0x16e472d402f805e))))) (q (q (q (q (w 0x1c6c094802e807f 0x21140a888350002 0x840198037106e 0x16ac00f802500ea) (w 0x3e9c5f386710b72 0x742c8803f0bf2 0xbe14f80050046 0x228c402854d16ad)) (q (w 0x67400e80051162 0x222019c0030046 0xde42288210186 0x1f6415c84c71ce9) (w 0x17e47d38119022a 0x1ffc2a68bfe8083 0xdc0878041106e 0xbc0ce803304ae))) (q (q (w 0x8c001803f088e 0x1400e80750042 0x35fa00fc01f053e 0x31e4437862b020e) (w 0xbe2dc8cf101e2 0x244c28380030319 0x6400f802f0a12 0x747d3802300ea)) (q (w 0x32b200fc0050bf2 0x2ec17480c706a2 0x75c6b889cb0a02 0x3e9c2c8827119f6) (w 0x1400e85b90bf2 0x3d9452a80230e8e 0x15940ff8aa10006 0x3d9470a8aa102a2)))) (q (q (q (w 0x14001801f0e8e 0x1aa00fc01d0046 0xfc5a185130842 0x33ec2d580391aca) (w 0xa7c00185910d16 0x9403a85f91f4e 0x746178f3b0b72 0x3302012c023000a)) (q (w 0x63a019cccf0b52 0xa243198033025a 0x141c2528d9905e6 0xbc28489130c9a) (w 0x6479d802503fe 0x8c14f800300ea 0x7400285f91f4e 0x3594091815a804b))) (q (q (w 0x164467d81d7038e 0x2a840a8856503fe 0x943a38f651c2a 0x3e9c0118003003e) (w 0x7e002801d0bf2 0x11442dc8c1d1979 0x740028023003e 0x13e409c8076804b)) (q (w 0xb32017c59103ae 0x3e4261849d076a 0x289c36684c10d26 0x1c7438f87211422) (w 0xb0405c832117e6 0x9e42ec80211ae2 0xfac26b84f90a1a 0x8a409c855d1702))))))) (q (q (q (q (q (q (w 0x248c690839101fa 0x3d94550802f1536 0x7c5e180250e8e 0x743328fa70b72) (w 0xa7c00285f90046 0xdec65340058006 0x292a00ec0050b22 0x329a00fc003002e)) (q (w 0x160c4514023800a 0x1c8c38789d7060e 0x94418c83610e3a 0x7840578de7029e) (w 0x63c1018ae914da 0x8a46b3842d00de 0x33c0f480451bd2 0x33440c9822501c6))) (q (q (w 0x24c2938a4f1982 0x7c01181c5021a 0x10ca00ec003003a 0x1bc24d401f9432) (w 0x330411281f31bd2 0x9601181c5149e 0xce2b8838d0461 0x994077862f17e9)) (q (w 0x7cc63e82e31bce 0x8042938a4f1982 0x9401181c503fe 0x84c0a74037803a) (w 0x2ba4101818f015e 0x37a4022806f14da 0x89c1128cc10326 0xdc2a8809319a2)))) (q (q (q (w 0x9401181c50c2e 0xf6200ec003003a 0x379a000ccc10002 0x93c0e08d4d0c5e) (w 0x64c0f98c610936 0x7141138cc1044a 0x7600e80030046 0x1e12e8007013d)) (q (w 0xe6c058804f0989 0x1bc43ef8ccf02b6 0x32a4401815d02d6 0x7f2011c88508e6) (w 0x1a0401c889515ba 0xb44438a1f0046 0x2db4449825d0e56 0x21e40038017104e))) (q (q (w 0xc208801d10f6 0x1a2a003c591000a 0x32f456986fd0a56 0x7412e800708a2) (w 0x9c0104007800a 0x14e41b38add007a 0xc43d888701e6 0x224c44a888910f2)) (q (w 0xf4410f4023800a 0x11441e28cbd1006 0x221c0a88022804b 0x185c4428895004a) (w 0x21e4446800703fe 0x74002800310f6 0x3411d801e800f 0x271a006c01d139e))))) (q (q (q (q (w 0x71400e85910416 0xe6c256401f800e 0x27a477a84c3106e 0x9b450e80b11d0e) (w 0x185c42288350e36 0x149c16b8c7c8047 0x28444eb8023001a 0x21145f8871d0e46)) (q (w 0x42c15c810d1052 0x7fc100802d17f6 0x7c00180170c2e 0x1c72006c007003a) (w 0xe6c6b383631b4a 0x3f1c05880cf0452 0x6c11280011982 0x804016800d044e))) (q (q (w 0xae40e2810d03fe 0x1c00e801f0216 0x405481e08003 0x1c0e2801f0216) (w 0x112c1bf4001803a 0x10a402a8034800f 0x2b2006c00f089e 0x452a400f8002)) (q (w 0x2a8200bc003002e 0x43443d401b8002 0x68a00ec0050006 0x16e4002800302e2) (w 0x5c404f401f801e 0x1400d801d003e 0x5c00dc00f0b72 0x974054862a803f)))) (q (q (q (w 0x1411d81390482 0x2a144fb4023801e 0x1430b80231902 0x5c00f800f0002) (w 0x40028c80802f 0x13441c1873c800b 0x2c9c0718df502fe 0x7142c88b4b0b66)) (q (w 0x5c0008003000a 0x7fc00dc01b001e 0x33c0328366803f 0x159470a87471542) (w 0x42c08685270572 0x3c00d86170002 0x7e00f8017000a 0x2b52011c01702c6))) (q (q (w 0xb44b68a4d09ce 0x38c39083ad1ae2 0x1f0c1af80df019e 0x408582b90a4e) (w 0x67400e801f1786 0x3c00d86170046 0xe0018017000a 0x7141708d290659)) (q (w 0x6c52480010216 0x6002800f0006 0x1a0c000400385fe 0x3e3448000800b) (w 0x200bc2670001 0xce4000401b866a 0x7e09e8000803b 0x2011c13b0001)))))) (q (q (q (q (q (w 0x4ac0004025826a 0xb618a8000804f 0x201ac1310001 0xc5c0004037824e) (w 0xf616a80008073 0x2020c3110001 0x7d4000404583e2 0x13619b80008093)) (q (w 0x2027c3130001 0x298c0004053867a 0x17652d800080ab 0x202fcd450001) (w 0x351c00040619a2e 0x1a62c2800080cf 0x2035c59b0001 0x33a4000406d972a))) (q (q (w 0x1ce0ed800080e3 0x203bca950001 0x19dc000407984c2 0x1f615b800080f7) (w 0x2001c0030795 0x1bac000407f8106 0xae01580008103 0x1812000c1250001)) (q (w 0x1ac51b4083957e 0x1ae1228d7505da 0x22601380370351 0x147400185d10c45) (w 0x2f4060828507b6 0x1c944f287b9144e 0x1dc43b3876901d2 0x1af43c3400388e6)))) (q (q (q (w 0x342c422408b8042 0x2364218ab71056 0x1f22035c69d00d5 0x11b467140919216) (w 0x16425f8b030a7e 0x16443128021000a 0x14e4002853e8127 0x6844968f050ea2)) (q (w 0x3bfc25f8b03079a 0x18940108093194e 0x381a049c00f0b22 0x17cc29f8473078e) (w 0x3c6538eff1606 0x16443128021000a 0x249204ac0930086 0x329c1e6886b080e))) (q (q (w 0x21ec43588ba8133 0x225443589268137 0x23404c809b0662 0x9d424f408d893e) (w 0x14fc31b8dbd15ee 0x17cc1618473000a 0x292c25f8b03079a 0x2540078ca71dfe)) (q (w 0x10c2c886250042 0x35cc2e340938126 0xea421485af0792 0x16440498081038e) (w 0x18b2049c0ad007a 0x292a026c01b009a 0x8438e89fd1c42 0x1fc02d84070586))))) (q (q (q (q (w 0x2b451f8d970372 0x14c00e862c80b7 0x13402d83cc80a7 0xc6451f8ca71b2e) (w 0x16e049803900da 0x338c5814093809e 0x25626f84bf0a7e 0x1d5438682a9194d)) (q (w 0x1c205839b0116 0x94404a80590302 0x365c0dc805b001e 0x1644312802100fe) (w 0x2b404980051bde 0x1f0411989e0800f 0x22e43d8895110a 0x329c25f88ad1605))) (q (q (w 0x341c7837f0736 0x214139805515d2 0x1644312802104a2 0x24b40d08886810b) (w 0x8cc22c4099917a 0x23404883cd02ea 0x27f4371878f0e3a 0x30c154870b0e0e)) (q (w 0x8452580950132 0x200a046c5910c4a 0x10c04683c50116 0x4403880950132) (w 0xaac04280170cba 0x3c51f8d970372 0x1fc3128021000a 0x24c02d82511eda)))) (q (q (q (w 0xf40568591000e 0x125c2128332800f 0x14241f480570fe2 0x11400c8eb1088e) (w 0x10e052800f0092 0x74c64085f70165 0x53a02cc46300b2 0x61c2328e510812)) (q (w 0x1f0c54c8d7080b7 0x162462d80211902 0x8940dc85a700b6 0x34c4040804300b2) (w 0xa4c00780a50c26 0xb941fc85b50b76 0x167403d8d2106de 0x1c0028ecf048a))) (q (q (w 0xd7a021c049008a 0x169c51140599cf6 0x114690805b844a 0x14540828102810b) (w 0x196c3ee818b0a0a 0xfa4201839307fe 0x874033860b084e 0x1041c4804b010a)) (q (w 0x124002800f014a 0x3cec2ce80190086 0x16445b68081008a 0x2db40408017000e) (w 0x1140038f3b0b3a 0x50c60840198b22 0x1c7c51385650e8e 0x1d1a045cf65080e)))))))) (q (q (q (q (q (q (w 0x289c70a8565061a 0x2367b284070e3e 0x1f7414e85eb00ad 0x5e40ba85f105ee) (w 0x23464040918146 0x65c5d3408d8f86 0x25b423583630cd6 0x1dac7e187250f72)) (q (w 0x160403287710ece 0x159429c897909d6 0xcbc3f5842d1c2a 0x167413c85f90c6e) (w 0x2040228005045e 0xb0c3a385910756 0xe240488f65011a 0x28c0248041014a))) (q (q (w 0x204022822f0b3a 0x1644002800f0756 0x1f0c0218019000e 0x22a032c0191902) (w 0x1947b2808d877a 0x10c00c8005001e 0x19600c8c810f86 0x1e9c4eb80311c29)) (q (w 0xc67b282c3019a 0x115c1c880570fe1 0x1d1c31b8f650fd6 0x5d42f88add02f2) (w 0x15c0188c8080af 0x23464040318042 0x16d43e180311eca 0x1041c480651df2)))) (q (q (q (w 0x8bc2ce800f014a 0x1240228007000a 0x13c00c80430b22 0x2c456e8c8c8033) (w 0x134223806303ba 0x338461384d704ba 0x3dcc03f83a50e56 0x14c11340318b22)) (q (w 0x10c0458c808087 0x1ec01887c30632 0x150c22040319ee6 0x232c40388bb00ba) (w 0x6cc02c404d801e 0x13e061804d0586 0x22144018dd50c91 0x3c027887b112a))) (q (q (w 0x2a2453a87fe809f 0x20ac6838835108a 0x13c03f87c280a7 0xc4010804300a6) (w 0xe4007831900f6 0x640038f73000a 0x6436b80068063 0x154665806280af)) (q (w 0x3ba02cc3ab1486 0x2da031cf731972 0x187c34884e90b92 0x289c4eb8977017e) (w 0x1c8c29c86370f72 0x15943a3871d0e3e 0x88c11483631c2a 0x3d9464085f90586))))) (q (q (q (q (w 0x8a45838f6480cb 0x2b744208223054a 0x1f0a03dc175078a 0x1452a807b00ca) (w 0x15c007805904a2 0x1c2c880310032 0x320404687c280cb 0x164032807b9eca)) (q (w 0x15c0078591000a 0xa02cc0070062 0x287c4438ef50a72 0x232c02e8a928007) (w 0x27f43c7871d155a 0x17606182a90e0e 0xe42380030041 0x223444a8885078a))) (q (q (w 0x6e4114805d10f6 0x5c0d4822700aa 0x3db4010825100c6 0x2b1c028405d80fe) (w 0x29143358837065e 0x5d4603840706c6 0x1ee43ed87250f3e 0x1efc7e087890f2a)) (q (w 0x341c41a88451512 0x208c41c88271056 0x8412885f900ba 0x132028ccad00fe) (w 0x88a026c87b0186 0xb0c15289fd011e 0x134647805d8186 0xcc4029404f809e)))) (q (q (q (w 0x13c41588450ffe 0x84128807f00a2 0x295402e8c80809f 0x8402787c31eca) (w 0x94402b800f00b2 0x6400380050062 0x28f411e4007807a 0x2d7436e853f1606)) (q (w 0xc601680068033 0x76451e85a10999 0x2d7406186dd0dbe 0x2214001887a809f) (w 0x29ac027888d112a 0x17cc3b240038042 0xdc0138f6d002a 0x292c00c8ca6809f))) (q (q (w 0x13c0028051893e 0x1c08486250042 0x2b400785910062 0x8c00f8cd4809f) (w 0xc4111401f9eda 0x2a246838fb88047 0x840018a6b106e 0x114437d82268007)) (q (w 0x20c52180890006 0x1401182450476 0x4247b6807f003e 0x1644018804f000e) (w 0x9c7b68cd68007 0x8c122807b006e 0x13c001800f000a 0xe01e8031000e)))))) (q (q (q (q (q (w 0x1b46e481c10075 0x33448a40078006 0xffc3c385150a0a 0xfa4508896d0726) (w 0xd8c213871d0e42 0x3c04282290c16 0x2c469580c90572 0xa40d48de70026)) (q (w 0x1a42da807d0736 0x16b46ed8bc90b3a 0x11402485911696 0x1c00281c5021a) (w 0xf40018a4f0006 0x1e173836e8007 0xa0c04b810101d5 0x5c33c867d0536))) (q (q (w 0x3ac0538b428027 0x16c00982f10526 0x16740208007002e 0x3c025804517ea) (w 0x1232003c5910006 0x5c14e80970cae 0x20400380ac8027 0x3ac0b9853c800f)) (q (w 0xfa2009c0a30026 0x25c2138425040e 0xbc457480eb00de 0x5c051801305ce) (w 0x62009c041001e 0x7e24f80198222 0x3c0108ca71606 0x6452540239496)))) (q (q (q (w 0x666538b03093e 0x1402480130045 0x1145fa859d0102 0x1c00180330b22) (w 0x2db40564007815a 0x1e01680070b22 0x4e233872d01cd 0x2af474985f31bf1)) (q (w 0x1c0368a3f00c2 0x11c29487f08047 0x19ec2d3842b0732 0xe44e682890cf2) (w 0x1b45f38a3f0086 0xff433d4029844e 0x90c01c89cd0cf2 0x6e113801b05ce))) (q (q (w 0x3b4c25c84d7145d 0x36a016c319052e 0x12e426b825d003e 0x1340168039051a) (w 0x842b98a6b1496 0x116c6a0401f8cae 0x195c0a5801f1352 0x6c127800d0726)) (q (w 0x15411482270052 0x125401181b10352 0x140368a3f0026 0x3600780070006) (w 0x8540a78d010405 0x28fc02180710446 0x854111401b8b22 0x21c00d85f1029e))))) (q (q (q (q (w 0x2f9c00880430072 0x1c0018591147e 0x2e006800b001e 0x82008c0330005) (w 0x14008c0110032 0x42005c00f0016 0x2c00b8039003a 0x3c0038005001a)) (q (w 0x17cc00a400b815a 0x2c01b802700ee 0x466238012801b 0x3400880510041) (w 0x4240028591001e 0x1c7b680ad0016 0x32e43154007807a 0xf42c8892f00e6))) (q (q (w 0xa246cc400b800a 0x290406d400d851e 0x1d401f84510042 0x29541e986288023) (w 0x36c5358e15145e 0x224008802f1eca 0x135c00680390212 0x348403582290272)) (q (w 0x71c00581b118e6 0x31b4033892f0736 0xf42dc8591001e 0x160018005000e) (w 0x71403c82d903c1 0x17a001c003000a 0x69a002c15b157a 0xd401280451eda)))) (q (w 0x6c402280050006 0xf4001802b0002 0x40228a4e800b 0xf400280030056) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h71 h80 h87 h115 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577737 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3941,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1299 18),Z2094,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u80 Z598 80),Z4111,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1453,Z2259,Z3559⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3801⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z1985,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,(R Z1362 u31 31),(R u34 Z2135 34),(R u125 Z3212 125)⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,Z1504,(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨(R u18 Z891 18),(R u115 Z1778 115),(R u98 (R u82 Z2587 82) 98),Z3859⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1215 87),Z2032,Z2977⟩,⟨⟨Z530,Z4072,Z530,Z530⟩,Z1400,(R (R Z2193 u47 47) u59 59),Z3341⟩,⟨⟨Z668,Z4149,Z668,Z668⟩,Z1539,Z2338,Z3690⟩,⟨(R u115 Z952 115),(R u98 Z1826 98),(R u115 Z2682 115),Z3901⟩⟩,⟨⟨⟨Z315,Z4000,Z315,Z315⟩,Z1262,Z2056,Z3016⟩,⟨⟨Z556,(R Z4094 u117 117),Z556,Z556⟩,Z1429,Z2230,Z3464⟩,⟨(R u80 Z806 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2365,Z3741⟩,⟨(R u82 Z1007 82),Z1882,Z2767,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1095 18),(R u98 Z1944 98),Z2901⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1316 82),Z2103,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R (R Z1470 u31 31) u61 61),Z2266,Z3575⟩,⟨(R u80 Z826 80),(R u98 Z1731 98),(R u80 Z2479 80),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3965,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u125 Z2945 125)⟩,⟨⟨Z501,(R Z4060 u117 117),Z501,Z501⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2151 98),Z3317⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,Z1510,(R u125 Z2308 125),Z3632⟩,⟨(R u82 Z903 82),(R u115 Z1791 115),(R u115 Z2636 115),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2041,Z2991⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,Z1406,Z2205,Z3418⟩,⟨⟨(R Z694 u16 16),(R Z4158 u117 117),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1545,Z2343,Z3704⟩,⟨(R u115 Z963 115),(R u98 Z1837 98),(R u55 Z2701 55),Z3907⟩⟩,⟨⟨⟨Z372,Z4009,Z372,Z372⟩,Z1271,Z2063,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z560,Z4098,Z560,Z560⟩,Z1436,Z2235,Z3489⟩,⟨(R u80 Z810 80),(R u80 Z1644 80),Z2370,Z3759⟩,⟨Z1023,(R Z1903 u117 117),Z2794,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),Z1958,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1325 82),Z2114,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,(R u125 Z1482 125),Z2270,Z3591⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R Z2539 u117 117),Z3837⟩⟩,⟨⟨⟨Z194,Z3969,Z194,Z194⟩,Z1200,Z2016,(R u125 Z2957 125)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2158 98),Z3323⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,Z1516,(R Z2324 u111 111),Z3639⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,Z1235,Z2045,Z3001⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,Z1413,(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1549,Z2356,Z3719⟩,⟨(R u18 Z981 18),Z1852,(R u55 Z2712 55),Z3914⟩⟩,⟨⟨⟨Z406,Z4013,Z406,Z406⟩,Z1283,Z2070,Z3111⟩,⟨⟨Z564,Z4102,Z564,Z564⟩,Z1440,Z2250,Z3496⟩,⟨(R u80 Z814 80),Z1659,Z2376,Z3764⟩,⟨(R u87 Z1051 87),(R u34 Z1911 34),(R Z2804 u117 117),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3956 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1120 82),(R u55 Z1970 55),Z2912⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,(R u82 Z1332 82),(R u34 Z2119 34),(R u125 Z3208 125)⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,Z1500,Z2281,Z3601⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3973,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1211 87),Z2026,Z2968⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1394,Z2166,Z3328⟩,⟨⟨Z660,Z4145,Z660,Z660⟩,Z1532,Z2332,Z3651⟩,⟨Z917,(R u34 Z1811 34),(R u115 Z2678 115),Z3881⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3995,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1251,Z2052,Z3010⟩,⟨⟨Z550,Z4085,Z550,Z550⟩,Z1424,Z2224,Z3458⟩,⟨⟨(R u80 Z751 80),Z4166,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1606,Z2361,Z3730⟩,⟨(R u18 Z986 18),Z1867,Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4034,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4106,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1444,Z2255,Z3524⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1669 1) 34),Z2435,Z3773⟩,⟨Z1076,(R u34 Z1918 34),Z2859,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),Z2096,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u80 Z604 80),Z4112,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1455,Z2261,Z3560⟩,⟨(R u80 Z823 80),(R u34 Z1719 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2137 34),(R u125 Z3213 125)⟩,⟨⟨Z646,Z4130,Z646,Z646⟩,Z1507,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1780 115),(R u115 Z2623 115),Z3860⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3979,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1216 87),Z2034,Z2978⟩,⟨⟨Z531,(R Z4074 u117 117),Z531,Z531⟩,Z1401,(R (R Z2195 u47 47) u59 59),Z3385⟩,⟨⟨Z669,Z4150,Z669,Z669⟩,Z1540,Z2339,Z3691⟩,⟨(R u87 Z960 87),(R u98 Z1827 98),Z2690,Z3902⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4004,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1264,Z2057,Z3017⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1430,Z2231,Z3465⟩,⟨(R u80 Z807 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2367,Z3745⟩,⟨(R u82 Z1009 82),Z1893,Z2768,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3948,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u98 Z1948 98),Z2904⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1319 82),Z2106,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,(R (R Z1471 u31 31) u61 61),Z2267,Z3578⟩,⟨(R u80 Z827 80),(R u98 Z1732 98),(R (R Z2482 u111 111) u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2946⟩,⟨⟨Z504,Z4061,Z504,Z504⟩,Z1369,(R u98 Z2152 98),Z3318⟩,⟨⟨Z652,(R Z4136 u117 117),Z652,Z652⟩,Z1513,(R u125 Z2310 125),Z3633⟩,⟨(R u82 Z906 82),(R u115 Z1792 115),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2042,Z2992⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,Z1407,Z2211,Z3432⟩,⟨⟨(R Z695 u16 16),(R Z4159 u117 117),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1546,Z2344,Z3706⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u55 Z2703 55),Z3908⟩⟩,⟨⟨⟨Z395,Z4010,Z395,Z395⟩,Z1273,Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z561,Z4099,Z561,Z561⟩,Z1437,Z2240,Z3491⟩,⟨(R u80 Z811 80),(R u80 Z1646 80),Z2371,Z3760⟩,⟨Z1032,Z1905,Z2795,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1113 82),(R u55 Z1961 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1328 82),Z2115,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,(R u125 Z1491 125),Z2271,Z3593⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3840⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3970,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1202,Z2019,(R Z2962 u123 123)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2160 98),Z3324⟩,⟨⟨Z657,Z4140,Z657,Z657⟩,Z1526,Z2329,Z3641⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z262,Z3992,Z262,Z262⟩,Z1236,Z2046,Z3003⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,Z1414,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4163,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1550,Z2357,Z3722⟩,⟨(R u18 Z982 18),Z1854,(R u55 Z2713 55),Z3915⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1285,Z2076,Z3112⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,Z1441,Z2252,Z3498⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1663 1) 34),Z2378,Z3765⟩,⟨(R u87 Z1052 87),(R u34 Z1912 34),(R u63 (R u55 Z2808 55) 63),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),(R u55 Z1974 55),Z2922⟩,⟨⟨(R Z483 u2 2),Z4052,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1334 82),(R u34 Z2122 34),(R u125 Z3209 125)⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1501,Z2285,Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3974,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1212 87),Z2028,Z2969⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,Z1395,Z2170,Z3333⟩,⟨⟨Z663,Z4146,Z663,Z663⟩,Z1533,Z2333,Z3661⟩,⟨(R (R Z940 u23 23) u51 51),(R u34 Z1812 34),(R u115 Z2679 115),Z3895⟩⟩,⟨⟨⟨Z302,Z3996,Z302,Z302⟩,Z1256,Z2053,Z3012⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,Z1425,Z2227,Z3460⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z4167,(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,Z1617,Z2362,Z3733⟩,⟨(R u82 Z997 82),Z1872,Z2755,Z3919⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4035,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z592 80),Z4107,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1445,Z2256,Z3525⟩,⟨(R u80 Z819 80),(R u98 (R u65 Z1689 65) 98),Z2446,Z3774⟩,⟨(R u18 Z1077 18),(R u34 Z1922 34),(R u55 Z2862 55),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u98 Z1942 98),Z2897⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1303 18),Z2097,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u80 Z610 80),Z4113,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1464,Z2262,Z3572⟩,⟨(R u80 Z824 80),(R u34 (R Z1729 u2 2) 34),(R u80 Z2474 80),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R Z2006 u71 71) u111 111),(R u125 Z2943 125)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2145 98),Z3222⟩,⟨⟨Z647,Z4131,Z647,Z647⟩,Z1508,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R u82 Z901 82),(R u115 Z1789 115),(R u115 Z2624 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1217 87),Z2039,Z2989⟩,⟨⟨Z532,Z4075,Z532,Z532⟩,Z1403,(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,Z1541,Z2341,Z3697⟩,⟨(R u115 (R u87 Z961 87) 115),(R u98 Z1828 98),Z2691,Z3903⟩⟩,⟨⟨⟨Z356,(R Z4007 u117 117),Z356,Z356⟩,Z1265,Z2059,Z3071⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,Z1432,Z2232,Z3467⟩,⟨(R u80 Z808 80),(R (R Z1632 u16 16) u64 64),Z2368,Z3756⟩,⟨(R u82 Z1011 82),(R Z1899 u117 117),Z2776,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4045 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1322 82),Z2111,Z3177⟩,⟨⟨Z620,Z4117,Z620,Z620⟩,(R (R Z1473 u31 31) u61 61),Z2268,Z3579⟩,⟨(R u80 Z828 80),(R u98 Z1735 98),Z2488,Z3833⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z1197,Z2011,(R u125 Z2955 125)⟩,⟨⟨(R Z507 u66 66),Z4062,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1375,(R u98 Z2154 98),Z3319⟩,⟨⟨Z653,Z4137,Z653,Z653⟩,Z1514,(R u125 Z2319 125),Z3635⟩,⟨(R u82 Z907 82),Z1794,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1226,Z2043,Z2994⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,Z1411,(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨⟨(R u80 Z709 80),(R Z4160 u117 117),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1547,Z2345,Z3716⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R u55 Z2704 55),Z3909⟩⟩,⟨⟨⟨(R u80 Z397 80),Z4011,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1277,Z2065,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z562,Z4100,Z562,Z562⟩,Z1438,Z2242,Z3493⟩,⟨(R u80 Z812 80),(R u80 Z1649 80),Z2374,Z3762⟩,⟨Z1043,(R u34 Z1906 34),(R Z2801 u117 117),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3953,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1114 82),(R u55 Z1964 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4049,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),Z2116,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z630,Z4122,Z630,Z630⟩,(R u125 Z1493 125),Z2273,Z3595⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3841⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3971,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1205 u23 23),Z2020,Z2965⟩,⟨⟨Z518,Z4066,Z518,Z518⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2161 98),Z3325⟩,⟨⟨Z658,(R Z4143 u117 117),Z658,Z658⟩,Z1527,Z2330,Z3642⟩,⟨(R u82 Z914 82),(R u34 Z1803 34),Z2647,Z3876⟩⟩,⟨⟨⟨Z277,Z3993,Z277,Z277⟩,Z1247,Z2047,Z3004⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,Z1421,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4164,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1551,Z2358,Z3724⟩,⟨(R u18 Z983 18),Z1860,(R u55 Z2716 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1286,Z2080,Z3117⟩,⟨⟨Z581,Z4104,Z581,Z581⟩,Z1442,Z2253,Z3505⟩,⟨(R u80 Z816 80),(R u34 (R u1 Z1666 1) 34),Z2379,Z3769⟩,⟨(R u87 Z1063 87),(R u34 Z1916 34),(R u63 (R u55 Z2814 55) 63),(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1156 87),(R u55 Z1977 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z484 u2 2),Z4053,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,(R u34 Z2125 34),(R u125 Z3210 125)⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1502,(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1769 u51 51),(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3976 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z1213 87),Z2029,Z2971⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1398,(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨⟨Z664,Z4147,Z664,Z664⟩,Z1534,Z2335,Z3670⟩,⟨(R u87 Z948 87),(R u34 Z1813 34),(R u115 Z2680 115),Z3896⟩⟩,⟨⟨⟨Z305,Z3997,Z305,Z305⟩,Z1259,Z2054,Z3013⟩,⟨⟨Z554,Z4090,Z554,Z554⟩,Z1427,Z2228,Z3462⟩,⟨(R u80 Z804 80),(R (R Z1628 u31 31) u64 64),Z2363,Z3735⟩,⟨(R u82 Z998 82),Z1875,Z2761,Z3921⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2091,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z596 80),(R Z4109 u117 117),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1446,Z2257,Z3546⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R u18 Z1081 18),(R u98 Z1932 98),(R u55 Z2863 55),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u98 Z1943 98),Z2898⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1305 18),Z2102,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z615,Z4114,Z615,Z615⟩,(R (R Z1469 u31 31) u61 61),Z2265,Z3574⟩,⟨(R u80 Z825 80),(R u98 Z1730 98),(R u80 Z2476 80),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3964,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u125 Z2944 125)⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨⟨Z650,Z4132,Z650,Z650⟩,Z1509,Z2307,Z3620⟩,⟨(R u82 Z902 82),Z1790,(R u115 Z2630 115),Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3983,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1218 87),Z2040,Z2990⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,Z1404,Z2200,Z3417⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,Z1542,Z2342,Z3703⟩,⟨(R u115 (R u87 Z962 87) 115),(R u98 Z1836 98),Z2699,Z3906⟩⟩,⟨⟨⟨Z369,(R Z4008 u117 117),Z369,Z369⟩,Z1267,Z2060,Z3087⟩,⟨⟨Z559,Z4097,Z559,Z559⟩,Z1433,Z2233,Z3488⟩,⟨(R u80 Z809 80),Z1643,Z2369,Z3758⟩,⟨(R u82 Z1012 82),(R Z1901 u117 117),Z2793,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3950,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1108 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1323 82),Z2112,Z3196⟩,⟨⟨Z621,(R Z4119 u117 117),Z621,Z621⟩,(R u125 Z1480 125),Z2269,Z3589⟩,⟨(R u80 Z829 80),(R u98 Z1736 98),(R Z2511 u51 51),Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3968,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1199,Z2013,(R u125 Z2956 125)⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1381,(R u98 Z2157 98),Z3321⟩,⟨⟨Z654,Z4138,Z654,Z654⟩,Z1515,(R u125 Z2322 125),Z3637⟩,⟨(R u82 Z909 82),Z1799,(R (R u115 Z2643 115) u119 119),Z3873⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3987,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1234,Z2044,Z2995⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,Z1412,(R Z2218 u111 111),Z3437⟩,⟨⟨Z722,(R Z4161 u117 117),Z722,Z722⟩,Z1548,Z2355,Z3718⟩,⟨(R u18 Z974 18),Z1850,Z2710,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4012,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1282,Z2067,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z563,Z4101,Z563,Z563⟩,Z1439,Z2247,Z3495⟩,⟨(R u80 Z813 80),(R (R Z1654 u95 95) u128 128),Z2375,Z3763⟩,⟨(R Z1046 u23 23),(R u34 Z1910 34),(R Z2802 u117 117),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3954,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),(R u55 Z1968 55),(R Z2911 u128 128)⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,(R u82 Z1331 82),Z2117,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z631,Z4123,Z631,Z631⟩,(R Z1494 u95 95),Z2276,Z3596⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3842⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3972,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u87 Z1210 87),Z2021,Z2966⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2163 98),Z3327⟩,⟨⟨Z659,(R Z4144 u117 117),Z659,Z659⟩,Z1528,Z2331,Z3644⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R Z2670 u51 51),Z3879⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3994,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2051,Z3007⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,Z1423,Z2223,Z3456⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4165,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1552,Z2359,Z3726⟩,⟨(R u18 Z985 18),Z1866,(R Z2725 u61 61),Z3917⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4016,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1287,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4105,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1443,Z2254,Z3521⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1668 1) 34),Z2380,Z3771⟩,⟨(R Z1074 u117 117),(R u34 Z1917 34),(R u63 (R u55 Z2820 55) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u87 (R Z1176 u71 71) 87) u95 95),(R Z1980 u47 47),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,Z1341,(R u34 Z2132 34),(R u125 Z3211 125)⟩,⟨⟨Z643,(R Z4128 u117 117),Z643,Z643⟩,Z1503,(R Z2298 u47 47),Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,(R u98 (R u82 Z2586 82) 98),Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1214 87),Z2031,Z2972⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1399,(R Z2192 u47 47),Z3339⟩,⟨⟨Z667,Z4148,Z667,Z667⟩,Z1538,Z2337,Z3684⟩,⟨(R u115 (R u87 Z950 87) 115),(R u34 Z1815 34),(R u115 Z2681 115),Z3897⟩⟩,⟨⟨⟨Z309,Z3998,Z309,Z309⟩,Z1260,Z2055,Z3015⟩,⟨⟨Z555,(R Z4093 u117 117),Z555,Z555⟩,Z1428,Z2229,Z3463⟩,⟨(R u80 Z805 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2364,Z3739⟩,⟨(R u82 Z1000 82),Z1880,Z2762,Z3923⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4037,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2093,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u80 Z597 80),Z4110,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1447,Z2258,Z3553⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1694 65) 98),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨(R u18 Z1082 18),(R u98 Z1936 98),(R u55 Z2865 55),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
