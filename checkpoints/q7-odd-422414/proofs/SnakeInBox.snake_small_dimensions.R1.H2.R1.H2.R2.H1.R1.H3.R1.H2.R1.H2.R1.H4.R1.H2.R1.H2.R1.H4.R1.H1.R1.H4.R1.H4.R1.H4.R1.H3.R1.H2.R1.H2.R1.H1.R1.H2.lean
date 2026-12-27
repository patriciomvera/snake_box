import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2574720 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105562780467216) (lf 90119) (lf 90119)) (lf 7046832169) (lf 7047028745) (lf 139104396091597)) (node (node (lf 43432789811215) (lf 10604027934) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 62128917192781) (lf 8121131065)) (node (node (lf 118207768879251) (lf 16912449590) (lf 118207768879251) (lf 118207768879251)) (lf 3691307031) (lf 14430027926) (lf 3490079)) (node (node (lf 1302671) (lf 136353804124246) (lf 1302671) (lf 1302671)) (lf 1581231) (lf 15101296848) (lf 3277139))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 1543577607) (lf 1543577607)) (lf 58827026554891) (lf 129207314784459) (lf 132506789224625)) (node (node (lf 113811198697611) (lf 13825064995) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 1558296054712582170) (lf 3359023)) (node (node (lf 12953297041) (lf 15704342629) (lf 12953297041) (lf 12953297041)) (lf 12953559225) (lf 15235342503) (lf 3514795))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 5436448781) (lf 133605898215603)) (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 133605361361107) (lf 3326211)) (node (node (lf 85231410240267290920763402) (lf 14630469699) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12550824107) (lf 53332555767837) (lf 3506491)) (node (node (lf 1400995) (lf 136355683172466) (lf 1400995) (lf 1400995)) (lf 1679555) (lf 9150666052578913616040) (lf 3309933))) (node (node (node (lf 11476885643) (lf 131951865233436) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1504246261309030414) (lf 139104933028053)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 3825639445) (lf 7852433429) (lf 3457297)) (node (node (lf 51129237069837) (lf 119860592590926) (lf 51129237069837) (lf 51129237069837)) (lf 68723570810909) (lf 123709890863261) (lf 3293509)) (node (lf 1876149) (lf 14430052551) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 1044949476249747592) (lf 8855504637150434525356)) (node (node (lf 25840603750407) (lf 133051511095326) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 62127843385361) (lf 66528306077785)) (node (node (lf 118208171532423) (lf 113262180548666) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558569) (lf 66526963769431) (lf 3227941)) (node (node (lf 10671595665) (lf 15369715802) (lf 10671595665) (lf 10671595665)) (lf 1433759) (lf 8929278099347788546210) (lf 3211609))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 90068884532266470469812234) (lf 120410416439435) (lf 132506722107568)) (node (node (lf 6420178585566483398790) (lf 14630469667) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 123709085524113) (lf 139104127525053)) (node (node (lf 50029859676187) (lf 123158187999296) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764056) (lf 120960977617098) (lf 3522863)) (node (node (lf 15100747921) (lf 16241279077) (lf 15100747921) (lf 15100747921)) (lf 680003) (lf 15570878630) (lf 3309923))) (node (node (node (lf 1138699) (lf 10469425180) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 14832738507) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 105564793733166) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 133605092909203) (lf 3514795)) (node (node (lf 102814874558611) (lf 1876163) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 123709890978005) (lf 3350935)) (node (lf 434211) (lf 1876169) (lf 1630362445917470762) (lf 3441009))) (node (node (node (lf 9887797121270329483274) (lf 10603487262) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349391) (lf 114363102478534) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 548918) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3211543)) (node (node (lf 14832345243) (lf 128656685744206) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3342663)) (node (lf 30239724199943) (lf 118211393151111) (lf 68726792478797) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 15369109520) (lf 1597575) (lf 1597575)) (lf 15637815465) (lf 58829979639883) (lf 62129722499121)) (node (node (lf 96216999387275) (lf 11678277678) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 132505178595533) (lf 136905574121656)) (node (node (lf 48929945346057) (lf 12483076154) (lf 48929945346057) (lf 48929945346057)) (lf 35737953542169) (lf 53332287234073) (lf 3162407)) (node (node (lf 12953313433) (lf 136354072559706) (lf 12953313433) (lf 12953313433)) (lf 1441187618913452080) (lf 958565) (lf 3473755))) (node (node (node (lf 9597689991) (lf 119856968712216) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 8043708269824413548682) (lf 7852679251)) (node (node (lf 10035389090457605750796) (lf 15704342563) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751733905) (lf 8855378520966094717072) (lf 139104060407996)) (node (node (lf 50029725442059) (lf 131954281152576) (lf 50029725442059) (lf 50029725442059)) (lf 1414163272303001642) (lf 120410617757850) (lf 3473717)) (node (node (lf 1008911880251736216) (lf 16912449637) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1728707) (lf 13282196222757233557544) (lf 3309929))) (node (node (node (lf 2885804043) (lf 13087506460) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 15906513101) (lf 68727597867061)) (node (node (lf 82814444134824463330082835) (lf 117659421818926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837768498751226002) (lf 8929206032956583854226) (lf 3178761)) (node (node (lf 120409073885339) (lf 16107724912) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 139103053766869) (lf 3473729)) (node (lf 1384611) (lf 1026937276964864194) (lf 130307900334251) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 102265185058846) (lf 112711552868493) (lf 112711552868493)) (lf 1360112928808026126) (lf 113813011087502) (lf 991287)) (node (node (lf 47830836387863) (lf 14630469686) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 5973401671) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 138552290541646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3342667)) (node (lf 11745419399) (lf 1646665) (lf 110016382146554406048989228) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 99740291233316286277107722) (lf 1657386792259289136)) (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 114912858284177) (lf 2072701)) (node (node (lf 10268893333) (lf 133053390143546) (lf 10268893333) (lf 10268893333)) (lf 66524816023577) (lf 51133398212635) (lf 3244331)) (node (node (lf 15101075615) (lf 131956428636256) (lf 15101075615) (lf 15101075615)) (lf 175926222979120) (lf 2007269) (lf 3375457))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 5436448843) (lf 7718199347)) (node (node (lf 14027202705) (lf 16241279011) (lf 14027202705) (lf 14027202705)) (lf 7084346957107568115856) (lf 63228026183699) (lf 3195139)) (node (node (lf 32437673615371) (lf 13825065027) (lf 32437673615371) (lf 32437673615371)) (lf 12685107379) (lf 68725987057755) (lf 3211577)) (node (node (lf 352291) (lf 138554169589866) (lf 352291) (lf 352291)) (lf 696387) (lf 16712016073) (lf 3457387))) (node (node (node (lf 5033517067) (lf 123155772080156) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 1695823) (lf 136905641320629)) (node (node (lf 10403111059) (lf 15369355310) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 6241853525) (lf 3178765)) (node (node (lf 120409073868939) (lf 16644595832) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860061) (lf 139103053766813) (lf 3178821)) (node (lf 1482921) (lf 12027664485213765386246) (lf 129758144512170) (lf 3211639))) (node (node (node (lf 17043571204107) (lf 113260301500446) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 53331750412361) (lf 1684412238985347126)) (node (node (lf 30238650327047) (lf 15704342582) (lf 30238650327047) (lf 30238650327047)) (lf 3825655847) (lf 12617969311018801217558) (lf 3359007)) (node (node (lf 157232243359758) (lf 15369683030) (lf 157232243359758) (lf 157232243359758)) (lf 139100905971869) (lf 193520556802128) (lf 3490127)) (node (lf 3825541159) (lf 5973352521) (lf 132507057873069) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 9664225296) (lf 155655) (lf 155655)) (lf 3825541129) (lf 14027399367) (lf 139104396091565)) (node (node (lf 43433863553039) (lf 15369224222) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622125) (lf 53331750395921) (lf 8121032793)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 118211594469526) (lf 3522847)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 1581215) (lf 1859683) (lf 3293523))) (node (node (node (lf 2617319431) (lf 95667712540696) (lf 2617319431) (lf 2617319431)) (lf 58827831861259) (lf 120410282221707) (lf 132506990739664)) (node (node (lf 113810124955783) (lf 13825761358) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 123709085556881) (lf 139104664527069)) (node (node (lf 17044376608787) (lf 113262583201856) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184537) (lf 1558295504352788506) (lf 3408175)) (node (node (lf 15100780689) (lf 15705350250) (lf 15100780689) (lf 15100780689)) (lf 1597507) (lf 15571108038) (lf 3539297))) (node (node (node (lf 9740205152083120300038) (lf 10469269532) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4094009387) (lf 7315628109) (lf 134156727894226)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 32439284424723) (lf 133604958691475) (lf 3350935)) (node (node (lf 87421711769747) (lf 14631329882) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 68725987057741) (lf 3522875)) (node (node (lf 1466531) (lf 138554706460786) (lf 1466531) (lf 1466531)) (lf 1745091) (lf 1925227) (lf 3285391))) (node (node (node (lf 13624369291) (lf 133051376877596) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 1504245711217672206) (lf 139104933028021)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 14832804051) (lf 3490065)) (node (node (lf 10478020865789331144716) (lf 123159127523406) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3342661)) (node (lf 1026919682631073954) (lf 118210990497927) (lf 68727060930667) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 1663051) (lf 9298226494919463764140)) (node (node (lf 43432789794823) (lf 136350046027806) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 62128917192721) (lf 66527500640313)) (node (node (lf 711652314142883974) (lf 117660227125306) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953558553) (lf 53332287348761) (lf 3260709)) (node (node (lf 12953313437) (lf 128657491050586) (lf 12953313437) (lf 12953313437)) (lf 105565599940766) (lf 827491) (lf 3293529))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 129206509461643) (lf 1085497268139327664)) (node (node (lf 7600842271574581174410) (lf 14631067738) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751766673) (lf 132505178546321) (lf 139104597410012)) (node (node (lf 32437539397651) (lf 12885729344) (lf 32437539397651) (lf 32437539397651)) (lf 1116998273120665752) (lf 990912328639266970) (lf 3162419)) (node (node (lf 15101075609) (lf 16242221170) (lf 15101075609) (lf 15101075609)) (lf 811075) (lf 15168225446) (lf 3342691))) (node (node (node (lf 1006739467) (lf 102265050841116) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 15906480331) (lf 133605831098546)) (node (node (lf 3422773267) (lf 11677491246) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 133605361344659) (lf 3547567)) (node (node (lf 120407060603027) (lf 15704342595) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 123709890977997) (lf 3375425)) (node (lf 368681) (lf 1745101) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 9887797121271134789642) (lf 10940039198) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899417126) (lf 936862535504150670) (lf 9298276040562678857908)) (node (node (lf 17044108140563) (lf 1597494) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 1098999269653364884) (lf 3424537)) (node (node (lf 103914386186389) (lf 131955220676686) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3162443)) (node (lf 10846928731713944436742) (lf 13893165191) (lf 68726792478765) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 50033081278475) (lf 1657386792527921232)) (node (node (lf 113809185431691) (lf 442403) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 114912858316945) (lf 16712106168)) (node (node (lf 48932092846103) (lf 15369453626) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023605) (lf 66526963769369) (lf 3211559)) (node (node (lf 15100797081) (lf 138553095848026) (lf 15100797081) (lf 15100797081)) (lf 1441187618913452080) (lf 1876195) (lf 3490139))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 8634004080183119200394) (lf 7852679219)) (node (node (lf 10035389090457605750792) (lf 15704809578) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607913) (lf 8855446076609772716176) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 133053792796736) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 1810525) (lf 3359031)) (node (node (lf 1008911880251736208) (lf 16913309820) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1859779) (lf 16712081641) (lf 3342697))) (node (node (node (lf 5033287691) (lf 113260167282716) (lf 5033287691) (lf 5033287691)) (lf 90673421238059478307651596) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 10134659219) (lf 119858445107246) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 8929206034056095482002) (lf 3211529)) (node (node (lf 120407194820755) (lf 16241279043) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504349) (lf 121510733455517) (lf 3506497)) (node (lf 1417379) (lf 1630279) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 112711552966797) (lf 105563719991326) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 1712209) (lf 942167)) (node (node (lf 47832447000599) (lf 15033172022) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 5973401623) (lf 3391773)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 1843297) (lf 3359055)) (node (lf 783718705347707014) (lf 5436416071) (lf 110016824868412175078228012) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 58827026571307) (lf 120410416455883) (lf 132507057856721)) (node (node (lf 113811198713999) (lf 12885426211) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 132506252353743) (lf 1711436585663037532)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (lf 94300641405253634983526424) (lf 1558296054712647754) (lf 3309867)) (node (node (lf 10537345169) (lf 133055940280416) (lf 10537345169) (lf 10537345169)) (lf 1581245) (lf 15638225095) (lf 3408225))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 6241755211) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 16241680498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 102158438002440724053245970) (lf 3227907)) (node (node (lf 50029859659787) (lf 13826023502) (lf 50029859659787) (lf 50029859659787)) (lf 12685107371) (lf 53332555816989) (lf 3359035)) (node (node (lf 417827) (lf 133057014022256) (lf 417827) (lf 417827)) (lf 696393) (lf 16712016041) (lf 3506539))) (node (node (node (lf 10403045515) (lf 10469810204) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 44535523139599) (lf 139104664576213)) (node (node (lf 12013723795) (lf 128654538260526) (lf 12013723795) (lf 12013723795)) (lf 3557187605) (lf 7852466261) (lf 3244301)) (node (node (lf 6862900449933387776138) (lf 16912449603) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311925) (lf 139103322218709) (lf 3195205)) (node (lf 1876137) (lf 118211393167559) (lf 1062978719843958954) (lf 3252619))) (node (node (node (lf 17043571204103) (lf 117658348077086) (lf 17043571204103) (lf 17043571204103)) (lf 11745452199) (lf 62128917192783) (lf 2039929)) (node (node (lf 47830836371463) (lf 16107044918) (lf 47830836371463) (lf 47830836371463)) (lf 3825655831) (lf 118211661586583) (lf 3408159)) (node (node (lf 157232243326990) (lf 128657222615126) (lf 157232243326990) (lf 157232243326990)) (lf 139100905906333) (lf 193520556769360) (lf 3539279)) (node (lf 2751782921) (lf 7047094345) (lf 139104127639757) (lf 95667175669776))))) (node (node (node (node (node (lf 286727) (lf 13087408144) (lf 286727) (lf 286727)) (lf 7046897705) (lf 15638012103) (lf 132507057627309)) (node (node (lf 25840603750411) (lf 128653464518686) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688749) (lf 62127843418129) (lf 8121032761)) (node (node (lf 118207768879239) (lf 12482797626) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 53332287348821) (lf 3178789)) (node (node (lf 10671546511) (lf 123159932829786) (lf 10671546511) (lf 10671546511)) (lf 1532079) (lf 13060808269526108487714) (lf 3342675))) (node (node (node (lf 1543626759) (lf 10200989720) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 132506990739632)) (node (node (lf 113811198697607) (lf 14362001443) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 132505178579089) (lf 139104664527037)) (node (node (lf 17044376608779) (lf 117660629778496) (lf 17044376608779) (lf 17044376608779)) (lf 136901614182553) (lf 121510733439179) (lf 3457327)) (node (node (lf 15101075613) (lf 16107044965) (lf 15101075613) (lf 15101075613)) (lf 581699) (lf 15571108006) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 10940022812) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3020251149) (lf 6241755149) (lf 134156727894194)) (node (node (lf 1812127763) (lf 11677384750) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 133605361377491) (lf 3449251)) (node (node (lf 87421711769739) (lf 15033172035) (lf 87421711769739) (lf 87421711769739)) (lf 102816351084699) (lf 53332555702301) (lf 3277117)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (lf 1679561) (lf 59930564976683) (lf 3375473))) (node (node (node (lf 13624500363) (lf 136349911810076) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 114912858300615) (lf 136905641074869)) (node (node (lf 29138736029715) (lf 12482723894) (lf 29138736029715) (lf 29138736029715)) (lf 4094074901) (lf 16443416787) (lf 3522833)) (node (node (lf 10478164998020038606868) (lf 13825253454) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 95509714830349899516968988) (lf 139103053717661) (lf 3162439)) (node (lf 1368103) (lf 13490512007) (lf 62129722712141) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 50033081294923) (lf 9298240007367613317292)) (node (node (lf 43433863667727) (lf 138549069316126) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 136905641238713)) (node (node (lf 963857191810515078) (lf 119859250413626) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524816023607) (lf 53332287332377) (lf 3309861)) (node (node (lf 15100797085) (lf 131956025983066) (lf 15100797085) (lf 15100797085)) (lf 1581121) (lf 860261) (lf 3359067))) (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 129207314768011) (lf 1990771)) (node (node (lf 7600842271574581174406) (lf 15033720928) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607917) (lf 132506252353681) (lf 139104597409980)) (node (node (lf 50029725442067) (lf 15369502784) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 120960977617050) (lf 3309875)) (node (node (lf 15101075601) (lf 16643981413) (lf 15101075601) (lf 15101075601)) (lf 1630403) (lf 1908841) (lf 3178857))) (node (node (node (lf 1812045835) (lf 105563585773596) (lf 1812045835) (lf 1812045835)) (lf 7315267629) (lf 13758980237) (lf 2007157)) (node (node (lf 5570256915) (lf 13087653934) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 8043744303020015894674) (lf 3383707)) (node (node (lf 102814874558603) (lf 15705071722) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026797) (lf 139103322218715) (lf 3408193)) (node (lf 434217) (lf 1876173) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 95668115193886) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417102) (lf 114363102478478) (lf 991347)) (node (node (lf 17044108140551) (lf 13825065014) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 1761367) (lf 3522841)) (node (node (lf 14832345229) (lf 133054732320846) (lf 14832345229) (lf 14832345229)) (lf 103916399599773) (lf 9298167940976811344028) (lf 3244363)) (node (lf 11745435815) (lf 14430036103) (lf 68727060930637) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 99739700883462732043010058) (lf 1657386792527921200)) (node (node (lf 96216999387271) (lf 1335350) (lf 96216999387271) (lf 96216999387271)) (lf 62125695672337) (lf 123709085573321) (lf 136905574121656)) (node (node (lf 10330428896601853558792) (lf 128655343566906) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953443865) (lf 103972048106303450790821912) (lf 3309863)) (node (node (lf 12953313425) (lf 15369764960) (lf 12953313425) (lf 12953313425)) (lf 175926223011896) (lf 1908965) (lf 3539291))) (node (node (node (lf 10134610055) (lf 15369175064) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 8634058123378647646346) (lf 64329148424243)) (node (node (lf 9731956873) (lf 16107044899) (lf 9731956873) (lf 9731956873)) (lf 132503030800529) (lf 1728595) (lf 3162371)) (node (node (lf 32437673615379) (lf 136352327729216) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272302936090) (lf 53332555817045) (lf 3424567)) (node (node (lf 1008911880251703440) (lf 131957099724906) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 598083) (lf 16175145161) (lf 3359083))) (node (node (node (lf 2885902347) (lf 117658213859356) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 14832738445) (lf 139104933028083)) (node (node (lf 12013707411) (lf 123156980039726) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 5973385299) (lf 3227913)) (node (node (lf 120407194820747) (lf 16241942642) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860085) (lf 139103053766861) (lf 3522881)) (node (lf 1482915) (lf 47834058006599) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 918828892453732493) (lf 10603749406) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702699) (lf 53331750412365) (lf 942135)) (node (node (lf 30238650327059) (lf 827446) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 5839151127) (lf 3490077)) (node (node (lf 17044242358287) (lf 123159664394326) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472877) (lf 1585320401323098192) (lf 3408207)) (node (lf 1384489) (lf 5973286983) (lf 139104396091627) (lf 85771570872336)))) (node (node (node (node (lf 873787397950750854) (lf 85772107743256) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831877675) (lf 129206509478091) (lf 132507057856689)) (node (node (lf 96217938911371) (lf 12886237248) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446929) (lf 123709085573265) (lf 1711436585663037500)) (node (node (lf 12416393365) (lf 138550948364346) (lf 12416393365) (lf 12416393365)) (lf 136902151184565) (lf 12765561280206010400794) (lf 3326251)) (node (node (lf 12953297049) (lf 136354475212896) (lf 12953297049) (lf 12953297049)) (lf 1581241) (lf 15638225063) (lf 3473761))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 7315497035) (lf 134706483716275)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 120410953392339) (lf 3260675)) (node (node (lf 50031738740763) (lf 14362001475) (lf 50031738740763) (lf 50031738740763)) (lf 12685107355) (lf 68725718605853) (lf 3391803)) (node (node (lf 811043) (lf 136355548954736) (lf 811043) (lf 811043)) (lf 11953940565911115726914) (lf 136905372803273) (lf 3539307))) (node (node (node (lf 11476787339) (lf 15369207836) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 1504246261309063238) (lf 139104664576181)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 5973385237) (lf 3293453)) (node (node (lf 8043618172539877081226) (lf 16913031292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311917) (lf 123709890928797) (lf 3227973)) (node (lf 1482925) (lf 13893181639) (lf 129758144315562) (lf 3342711))) (node (node (node (lf 43431850270727) (lf 119857371365406) (lf 43431850270727) (lf 43431850270727)) (lf 11745419407) (lf 53331750412305) (lf 8121131113)) (node (node (lf 47832447049751) (lf 16241279030) (lf 47832447049751) (lf 47832447049751)) (lf 3691405351) (lf 14430126278) (lf 3440927)) (node (node (lf 1288046537603203086) (lf 131955757547606) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 7084401006900703232156) (lf 1585320401323098192) (lf 3211601)) (node (lf 7046766631) (lf 7047159881) (lf 139104127639725) (lf 9664118800))))) (node (node (node (node (node (lf 548871) (lf 113259361976336) (lf 548871) (lf 548871)) (lf 7046766601) (lf 15638077641) (lf 139104127393965)) (node (node (lf 43432789794827) (lf 131951999451166) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 62128917192777) (lf 8120901689)) (node (node (lf 118208171532435) (lf 13087752250) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 53332287348809) (lf 3195173)) (node (node (lf 10671595673) (lf 14630559834) (lf 10671595673) (lf 10671595673)) (lf 1532063) (lf 16309379299) (lf 3359063))) (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 129207314800843) (lf 132506990543024)) (node (node (lf 113811198828687) (lf 14362632278) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 132506252353737) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 119859653066816) (lf 32437673631771) (lf 32437673631771)) (lf 864792845361676440) (lf 121510733439131) (lf 3506479)) (node (node (lf 12953264273) (lf 16108003440) (lf 12953264273) (lf 12953264273)) (lf 614467) (lf 127558517047462) (lf 3195235))) (node (node (node (lf 756688309946753158) (lf 95667980976156) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315234859) (lf 14027432139) (lf 134156727763122)) (node (node (lf 3422740499) (lf 102266258800686) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 120410953375891) (lf 3482023)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 68725987057693) (lf 3326269)) (node (lf 368675) (lf 1745097) (lf 1630362445917470794) (lf 3408241))) (node (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 114912858267791) (lf 139104664330421)) (node (node (lf 117108525703317) (lf 12885426230) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 14295916693) (lf 3424531)) (node (node (lf 10478164998020038606860) (lf 15369617486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472891) (lf 139103053652125) (lf 3211591)) (node (lf 30239724216359) (lf 14430101703) (lf 62129722712109) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 9664503824) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 58829174317131) (lf 1974385)) (node (node (lf 87420906365067) (lf 11677319203) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688721) (lf 123709085573325) (lf 16712106216)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 66526963769417) (lf 3326245)) (node (node (lf 10671562897) (lf 133055537627226) (lf 10671562897) (lf 10671562897)) (lf 35738222010417) (lf 893029) (lf 3391835))) (node (node (node (lf 79187223900077411688054791) (lf 117657945423896) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 8634058124478226456770) (lf 7852679267)) (node (node (lf 1187857) (lf 1876131) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 8265082710607389065360) (lf 139104597278908)) (node (node (lf 32437539397643) (lf 128655746220096) (lf 32437539397643) (lf 32437539397643)) (lf 33539064422427) (lf 120960977551514) (lf 3326259)) (node (node (lf 864778000343957648) (lf 16644874360) (lf 864778000343957648) (lf 864778000343957648)) (lf 1663171) (lf 66528037642281) (lf 3211625))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 14832771277) (lf 68727597867123)) (node (node (lf 5570453523) (lf 113261375242286) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 8929188018558074372242) (lf 3424519)) (node (node (lf 120407060603019) (lf 16107044931) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026781) (lf 123709890977949) (lf 3440961)) (node (lf 10773348927599370633250) (lf 1876181) (lf 130307900334283) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 10603642910) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 114363102445710) (lf 991319)) (node (node (lf 30238650343447) (lf 14362001462) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 5973401683) (lf 3244315)) (node (node (lf 14832607389) (lf 136353267253326) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3293515)) (node (lf 11342766215) (lf 7896134315035445444742) (lf 68727060930605) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 133050571571216) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 99740291179273090748661770) (lf 1657386792527724592)) (node (node (lf 113809185431687) (lf 12482723875) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 132505178595529) (lf 16712007864)) (node (node (lf 10330573028832560988180) (lf 131953878499386) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524816023593) (lf 1794139) (lf 3326247)) (node (node (lf 15100797073) (lf 128657893703776) (lf 15100797073) (lf 15100797073)) (lf 175926223011888) (lf 1941733) (lf 3318163))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 1679437) (lf 7718330419)) (node (node (lf 14026940559) (lf 16107462768) (lf 14026940559) (lf 14026940559)) (lf 132504104607889) (lf 63228026200147) (lf 3187075)) (node (node (lf 50029859659795) (lf 138551351017536) (lf 50029859659795) (lf 50029859659795)) (lf 1414162721943142426) (lf 53332555817037) (lf 3522871)) (node (node (lf 319523) (lf 136355146301546) (lf 319523) (lf 319523)) (lf 630851) (lf 16175145129) (lf 3391851))) (node (node (node (lf 5033385995) (lf 119857237147676) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 15906480269) (lf 136905641320661)) (node (node (lf 14161191059) (lf 11677769774) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 7852433491) (lf 3326217)) (node (node (lf 120409073868947) (lf 16643981379) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860077) (lf 121510733389981) (lf 3547567)) (node (lf 1417385) (lf 47834057990151) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 62127843434573) (lf 712759)) (node (node (lf 47830836371475) (lf 1876022) (lf 47830836371475) (lf 47830836371475)) (lf 3825655859) (lf 5839052823) (lf 3522845)) (node (node (lf 157232243359766) (lf 14362124374) (lf 157232243359766) (lf 157232243359766)) (lf 139101174472861) (lf 193520556802136) (lf 3457359)) (node (lf 3288670247) (lf 7047028807) (lf 132507057873101) (lf 86871082516496)))) (node (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 113813212455051) (lf 132507057660081)) (node (node (lf 113810124955787) (lf 1597603) (lf 113810124955787) (lf 113810124955787)) (lf 97318524526737) (lf 132505178595473) (lf 1711436585662906428)) (node (node (lf 12416393353) (lf 12885450816) (lf 12416393353) (lf 12416393353)) (lf 136901614280857) (lf 1558296054712647706) (lf 3375405)) (node (node (lf 15100780697) (lf 138553498501216) (lf 15100780697) (lf 15100780697)) (lf 1581233) (lf 15637995687) (lf 3490145))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 7315529805) (lf 134706483585203)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 133605092925651) (lf 3293443)) (node (node (lf 50031738707987) (lf 14362894422) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 68725987057749) (lf 3473723)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 1646787) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 13624270987) (lf 128653330300956) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 1504246261309063182) (lf 134706483601589)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 7852499029) (lf 3326221)) (node (node (lf 33537051025421) (lf 117661569302606) (lf 33537051025421) (lf 33537051025421)) (lf 68723839311901) (lf 139103322218701) (lf 3260741)) (node (lf 1876141) (lf 113812943986823) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 123155906297886) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 62127843434513) (lf 8121131097)) (node (node (lf 84023517546404981246148614) (lf 16643981366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691405335) (lf 14430126230) (lf 3473695)) (node (node (lf 1302679) (lf 133055269191766) (lf 1302679) (lf 1302679)) (lf 1581243) (lf 15101305041) (lf 3162451)) (node (lf 3825606697) (lf 5973286921) (lf 130307900154029) (lf 102264245534736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23524e3c4c509f9 0x23224e4c80d051e 0x20024e5c28f053a 0x27364e587fb051a) (w 0x11b24e7c47b08b9 0x13f24e8c4710806 0x1fc13649d387a6 0x275e3f886f893ab)) (q (w 0x1fc43a549d98e96 0x27764ec839693b7 0x1d524efc13d02ed 0x1b243a949e18d96) (w 0x243a4f1c7010732 0x161c2d149e5827a 0x27a63f8872093cf 0x5ec4f5c9d70f31))) (q (q (w 0x15ea4f7c57b13db 0x1fc439d49f193d6 0x27d619a879913e7 0x27de443848b0fed) (w 0x73c3b087970e19 0x5da4fdc3bd13f3 0x276c39049fd93e2 0x27fe21385288e43)) (q (w 0x28061d783b30bad 0x23e2501c20d0b81 0x13142944a058ce2 0x282601a846e940f) (w 0xf42505c7f10f89 0xf42506c4930932 0x1b2c381441f883e 0x1d743ed87be8e07)))) (q (q (q (w 0x1b8a2f9c3bd0be6 0x1efe3e786e38f42 0xe62507c9e90f89 0x14ec4304a11851a) (w 0x1f3437f4a13931a 0x19bc4de4a158e4a 0x2866337899c942f 0x140250dc48b0af5)) (q (w 0x4f40bc4a1d820a 0x238433788d0943f 0x19bc33b88fe9443 0x260433888ee9447) (w 0x87c1364a259446 0x15ec3458618944f 0x1d2c3cc87c50732 0x70c167801c8d17))) (q (q (w 0x1cae3f0872a9453 0x28ae0e782c90e0a 0x1402516c3510725 0x28540bc4a2f8806) (w 0x28ce077817a9463 0x1d2a51ac2eb05a1 0xe541988a3793e6 0x188a51dc3511473)) (q (w 0x1c941374a3d8bea 0x5ec37f8a3f8d8e 0x290e32a86469483 0x29161cb89d902f5) (w 0x291e3f387e90f35 0xe044364a498af2 0x229c00e4a4b8706 0x1b343f24a4d927e))))) (q (q (q (q (w 0x29463d0879e949f 0x29562bc8a538ea6 0x1f343bb4a57872e 0x1de63d087788eef) (w 0x1b1439a4a598e4e 0x1cd652786f88d8b 0x1d3252dc9eb0af1 0xe5a52ec7e70fd2)) (q (w 0x297e3cf86c90ea6 0x29860a5814f0039 0x1e64531c7f10f19 0x299e364874094cb) (w 0x1bec534c7e90e79 0x299e533879294d7 0x241c44c8a611219 0x250c455801c94c3))) (q (q (w 0x5440a4814d1157 0x298c3f24a6194c2 0x230c4ae801c94db 0x248444e801c9187) (w 0x22b44a3801c913b 0x241c44c801c915b 0x251e24a83d09133 0x251a537c3e708d1)) (q (w 0x156c1e849478a96 0x1b1c3924a718abe 0x28fe51f87508e4b 0x165c2cc837d0d59) (w 0xf42539c1df03c2 0x6c0ad4a75891e 0x22bc00e4a77802e 0xec429448af87a2)))) (q (q (q (w 0x1fc43994a79875e 0x29ee15e83328e67 0x1be23c3c7f10f0d 0x1b2c3e846f99416) (w 0x1d563aa8a7d8c32 0x29fe4b7867111d9 0x2494540c67711cd 0x21bc33b887a9507)) (q (w 0x23ac44a801c950b 0x2a1e3658728912b 0x2494477830d1301 0x2a2633b89009303) (w 0x23fa545c55507a1 0x2a3647988ef0a12 0x1f9a3c3c7870f31 0x1b243804a8f8fd2))) (q (q (w 0x24a4186899c8e03 0x28644ba4a9191e6 0x25e445381e29433 0x2a4e3ac83bc914f) (w 0x2a562cb85990d59 0x2a5e43786711115 0x1b0e0e786c30e1d 0xb861de82e113f1)) (q (w 0x1a4a387c0dd0a59 0x166432249f98caa 0xec42814a998b26 0x1dcc2304a9b875a) (w 0x24d254ec7990d9a 0x2a864738a9f8ce2 0x23cc551c6711339 0x1b243cf8579154b)))))) (q (q (q (q (q (w 0x2a9e33b88f28d93 0x15f2554c199103d 0x19543224aab948e 0x293e5278772955b) (w 0xe5a557c5870bb1 0x1fc43b94ab1947e 0x1e3a55ac7991567 0x19543474ab78fd2)) (q (w 0x2aee3bb86fe9573 0x16cc4be4abd88c2 0x2b063008626957f 0x2b0e0f685b70b51) (w 0x233c562cabd02f5 0x17c0544ac790da 0x14a2564c46f08d2 0xd3c4334acb8852))) (q (q (w 0xd3c48c4acd86a2 0xd7c4714acf90c6 0x278c0bd4ad1908e 0x2244466801c95a7) (w 0x24ec451801c95ab 0x164c2cc86429147 0x8bc2ff85da95af 0xdec0b845db883a)) (q (w 0x8343144ad98ace 0x1b1c3e54adb8412 0x234428488e095bb 0x267c29e89848a13) (w 0x9842ee4adf90b2 0x11443064ae184ae 0xf2c2594ae38b2e 0x1fc43da4ae5878e)))) (q (q (q (w 0x2b9e1f5846e8f6b 0x2ba61ac821f0669 0xca619581d90651 0xe62195c28b0731) (w 0x17843124a3f947e 0x2bb610782b895d7 0x1f92577ca5d0729 0x165c3054af18f6a)) (q (w 0x2bd651b833295e7 0x1f8435a4af7872a 0x73c004870515f3 0x2bf610d822115f7) (w 0x9c257fc2810c4d 0x1c841cb4b01843e 0x1ad40044b0384da 0x144c2be46b58d6e))) (q (q (w 0x2c1654787c68d6f 0x1a72583c03d08dd 0x1fa43914b098c9a 0xc3441e473d8e7a) (w 0x28dc19a4b0b8616 0x2382587c395161b 0xf42588c91b043e 0x1b2c3a14b13892e)) (q (w 0x1d0e2f086a08d97 0x1f9258ac3590d3d 0x151c34d4b1793e6 0x18403185de9633) (w 0x2c7621384709637 0x2c7e02e805f0bbd 0x1762590c30d0731 0x282c3b94b238bea))))) (q (q (q (q (w 0x1f2c36387508ee7 0x1aaa505c3990d8f 0x15445454b258bea 0x2c9e0ab852c9517) (w 0x1aaa594c7cd0f71 0x172a595c6b105ea 0x1fa43db4b2d843e 0x2cbe30f86088f6f)) (q (w 0x2cc61a485e10d61 0x9b2599c5b50c45 0x17843114a0f941e 0xebc1d88530966b) (w 0x1d643f0877e966f 0x1dae3f0876a8eff 0x2ce61de84150eb2 0x16024a3c549128d))) (q (q (w 0x29c56a4b3b8936 0x109c2984b3d8146 0x23741458814967f 0x2d0e133828d1683) (w 0x1a825a0c9cd1681 0x16b43474b458bc6 0xc3e1878934968f 0x14c25a4c3db0a01)) (q (w 0x178c30b4b4b898a 0x2d3e1f38470969b 0xf425a8c3db07a1 0xd644264b538a96) (w 0x2d5e1ed846896ab 0xf425acc1dd0575 0x160428084470806 0x2bfe2f08afe96b7)))) (q (q (q (w 0x19a25aec4e307a1 0x2d7e347869705e6 0x2d4a5b0c2ed06f9 0x19343474b538a92) (w 0x16b434b4b638b5a 0x7cc2d24b65860a 0x29d624a8a7496cf 0x1ca25b4c49b08d1)) (q (w 0x208400e472994fa 0x1f9435048219056 0x2be43ac46cd8d9a 0x2bea53ec3bd0012) (w 0x72161c2bf0586 0x129c1e841d183a2 0x1a3c2cc8b5e95f3 0x2db61a486b096d7))) (q (q (w 0x15ba52fca5f0aed 0x1f3a2b6c56d0796 0x131427f456f8f42 0x1554210852e96df) (w 0x2dce274864296e3 0x11a25bac4c10a5a 0x8543494b77884e 0x1fc3fe42158d1e)) (q (w 0x2ea5bdc8c516f3 0x27ea05dc44f08aa 0x27ac2bb4b7d84a2 0x11242964b7f82ee) (w 0x3c40bb4b818a62 0x2e163f486fa9707 0xd441998a6b02f1 0x10342098a7c970f))))))) (q (q (q (q (q (q (w 0x101c20185a88827 0x2e2e2c386429713 0x2e0c5c6ca6b0669 0x9843554b83824e) (w 0x14a40318432971f 0xd7c1ca4b918a5a 0x16040d184b09727 0x182a5cac3cb078e)) (q (w 0x1b343c6460b88a6 0xacc31246cd8a36 0x2e662f185c6972f 0x15da5cdc5b30c51) (w 0x2e143c74b9d89e6 0x4f429089df0f1f 0x2be62508af8970b 0x2e7e20881290a41))) (q (q (w 0x18a4311825f0c15 0x2e863e687908c17 0x173428d87b98f72 0x27c40bc4ba38822) (w 0x2e9e0938176974b 0xebc1e884bd0861 0x2eae1f385029753 0x2b225d6c5390a41)) (q (w 0x11b25d7c46f006e 0x15da5d8c06300b6 0x2ed628f8bb394ca 0x175a5dbc9cd0731) (w 0x15bc3cf4bb98bf6 0x16bc14c86148adf 0x2eee26288d28b5f 0x2e863e58ba10a45)))) (q (q (q (w 0x2ef62bd8ab508b9 0x16925dfc47b0c25 0x11e42bd4bc18b6e 0x2f1625687fa9787) (w 0x1f9c3f4879b0aed 0x2f1e29c869b0fcf 0x211a5e4c6711189 0x15bc3094bcb86e2)) (q (w 0x1d8c1de4bcd8aee 0x18340f78bc08ec7 0xfc2d24bc183c6 0x2f4608d8326979f) (w 0x5ea5e9ca5d0d41 0x11cc2bc4bd580ee 0x23241a888c697af 0x2f6e11c8a2897b3))) (q (q (w 0x8ea5eec53d108d 0x5da5efc2d10026 0x27845c949eb93d6 0x1d5c39b4be18f46) (w 0x13f401e84fe8e6f 0x2f96239846897c7 0x2f9e236803908d1 0x21b4525838717b1)) (q (w 0x2f865f0857697b3 0x2f9a5f4c3590665 0x1dcc3094beb8936 0x2fbe5e488e097db) (w 0x161c5f8c6430cae 0x2fd623d857897e7 0x2f7a5fbc47b0c2d 0x168c2d2803f17b6))))) (q (q (q (q (w 0xbbc0f1866b0b76 0x161c321864b0bbe 0xf4422585fb0bfe 0x233446c889117e6) (w 0x2fe6532857897bf 0x19345fdca490d35 0x292652486a097fb 0x1f2c3e6879d0af5)) (q (w 0x16025ffc6130f97 0x300e2298c0188a2 0x2322602c4bf07a2 0x1d62603c7fb035a) (w 0x1d661de87a50fc2 0x23443d2c6771189 0x169410586969813 0xd0451a4c0b8b76))) (q (q (w 0x78c32c86450d26 0x177c46c88911816 0x13241e8844b0bfe 0x233446c88d1097e) (w 0x17fe3d2858717be 0x2f1a3aec75d0779 0x2ecc28d4bc78c9a 0x2f1e5e388e29767)) (q (w 0x1fb4606c67d0d35 0x2f342ba879f0f42 0x133453788cf08f6 0x23345e3864501c6) (w 0x14e42c3851711c2 0x2c1434d479f91c6 0xfb40f94bc78c26 0x303e2e085a30b4a)))) (q (q (q (w 0x764448834105a1 0x11ec5fe8645181e 0x14242648a6f119e 0x177c47185390f3e) (w 0xf4422585fb08a2 0x178446688d91122 0x17fc46e858717be 0x169401f83ee8a13)) (q (w 0xfac2d5479f8b46 0x142425f8a2097fb 0x16aa284c5ff17be 0x2882501c5a31406) (w 0x2f7c28488d3098a 0x236460245098bfe 0x23545108bdf119a 0x1a3a284c5ff0a12))) (q (q (w 0x139451085ff8b66 0x14242fb83d1097e 0x14265ef88cd11b2 0x1aaa5efc13d17b1) (w 0x4f419b4c058caa 0x2322608c8c7181f 0x304e0c6819915a2 0x305623f81a30ff5)) (q (w 0xef260bc13d0a41 0x108429447618ec2 0x192c177866a9833 0x1b1c1cb4c1b8c86) (w 0x307e55a8578983b 0x11f40408c2188be 0x231a612c40b1847 0x2f2e09e81291796)))))) (q (q (q (q (q (w 0x15ea3bfc77f0779 0x1e843c94a9d953a 0x30a60ac8530984f 0x30ae463838710d9) (w 0x15e2616c39d0d25 0x276c3c64c2f8a66 0xd04608478d872a 0xcc24edc2bd042e)) (q (w 0xd044ed88c717b2 0x30aa4edc2bd042e 0x13aa5ecc1290266 0x154435540e781ce) (w 0x175c03284308aa3 0x156c3554c118bb2 0x175a618c65b1857 0x17043cf4c338816))) (q (q (w 0x7411d8be303ae 0x10c429680df068a 0x17045b34c3580ca 0xfac514823b03ae) (w 0x13a432b8a03186a 0x19432586430796 0xcfc12b823a96cf 0x37c1a282d0867f)) (q (w 0x233444884310a5a 0x13a45b38b3b00ca 0x233446c88910796 0xd16321864b05de) (w 0x2d9e22484470b01 0x233446c834507a2 0x142455785870bae 0x745f18a20868b)))) (q (q (q (w 0x23344488b7501be 0x10c432186570c96 0x30d61e58065119a 0x1e4c34f8bdf1759) (w 0x1d043f887a10fca 0xd044ed88c70e76 0xf9c27e473b8a72 0x30d43f8ca210f27)) (q (w 0x175c3218aaf0cae 0x238a463c5090b0e 0x2c5c34f473b8e76 0x234c358873a93b7) (w 0x231c1e884210892 0x233446c834511aa 0xcfc20586430c9a 0x161c32585d700ca))) (q (q (w 0xcfe4488509155e 0x5e21a2c5b30c45 0xc2c1cc473b8102 0x20455e81789123) (w 0xb4e0e182d2918f 0x13320f9c1bf03e5 0x166433444cd8762 0x16260e285888cd3)) (q (w 0x13421f7c3ad07dd 0x70411d44d18762 0x8f60e0823c8477 0x133a218c3af0861) (w 0xec426944cf8762 0xb460e182d089a7 0x10d2335c5990cd5 0x165c3044435875e))))) (q (q (q (q (w 0x10ce1d784328c13 0x1702217c3af085d 0x165c30645c18b2a 0x28d60e18a348c1b) (w 0x2cf255ec38d1681 0x6e41134b3d813e 0xf661d283d8844f 0x105a20cc3a70831)) (q (w 0xe9c20a4417874e 0x8a60dc8228882b 0x194a2d8c58d0b61 0x6ec16446538b22) (w 0x17c62c785f08593 0x89225dc3a90975 0x6dc0f542258372 0x16160de858483d7))) (q (q (w 0x2cba039c07315b1 0x6ec5154ad98b2e 0x2cbe2ae8b949457 0x104a57ec1b915f9) (w 0x3c5e04413874e 0x1afe35f80089683 0x22360c6c10011 0x1aec00446b98d72)) (q (w 0x2635e80088d77 0x342017c6cf005d 0x1c140e740d18dce 0x1b3e38381ce8d7b) (w 0x73a373c709039d 0x1c340e747058e16 0x94e38f8252839f 0xef2174c73105d1)))) (q (q (q (w 0x1d7c1de47078eb6 0x1c263ec8678877b 0x1bca33cc7dd0cf1 0x1f7c37546f38fd2) (w 0xbe3ef802e8dd7 0x1b82068c7df01a1 0x1e8437a46e18f9a 0x1b963ab86e48deb)) (q (w 0x1bda376c7570dd9 0x1f843b246f78eae 0x1c363f087108e17 0x1ae2388c7e30f4d) (w 0x1f8c36746b98fc6 0x1c1e3f187068d9f 0x1aea36ac7db0da9 0x1f6c37346bb8fb6))) (q (q (w 0x1c7e3ed875c8dcf 0x1c12004c7c30011 0x1f0c1de47058f86 0x1b763cb86dc877b) (w 0x1e0a398c7970edd 0x1e5c3c547578f2e 0x1afe3cb86be8eb7 0x1b5a3aec7970ec1)) (q (w 0x1d2436f46d78e92 0x1c5e3a487168dbf 0x1cba38ec7490e39 0x1d243a3472f8e92) (w 0x1b063a486c08e8f 0x720dfc1bf0039 0x71400e41d583aa 0x7060e0801c838b)))))))) (q (q (q (q (q (q (q (w 0x720e1c1c30039 0x21ac00e41d383a6 0x1d7e45d801c8e93 0x723b0c8b70039) (w 0x22fc00e4765908a 0x1e0e459801c8edf 0x78a00ec7f90039 0x540f1400f801e)) (q (w 0x6600c81e2802b 0x16120f1c89f03c5 0x16222c2c58b0756 0xecc0e245898b26) (w 0x78e4a481e2838b 0x1d223c5c45115b1 0x25543af474990ee 0x1d864a887608ebf))) (q (q (w 0x1dba3b2c8510ec9 0x25343c1476f92b2 0x76402801c8f07 0x28d23cbc5971681) (w 0xfac50186930682 0x10c40e086451676 0x130427184c309ca 0xb423d0c06507a2)) (q (w 0x38c1a0823b03ba 0x2abc5b387a08f4f 0x175c46688d9067e 0x1dd23d0c5090b0e) (w 0x29a419947c3956e 0x1f660998be88f9b 0x1f6e1998b170d39 0x1f7600a800f0385)))) (q (q (q (w 0x189a3efc34f0729 0x27841cb47e188a6 0xcbe19785ca8fc7 0x1fa61cb86c70c2d) (w 0x1bea3fcc78f02f1 0x138c5b947cd8f9a 0x1914272864a900b 0x214655d8178908b)) (q (w 0x11a4435c05f0869 0x1a3c5f7489f88de 0x1e9446884fd0b36 0x22ce27184e9100a) (w 0x2f8c08c817f0215 0x13ac60480d509fe 0x2f1446e41198c8e 0x21b45638b990102))) (q (q (w 0x11743ba817f0f6e 0x13f427f83d301d2 0x2384239866f11a2 0x196c32b858111c6) (w 0x2e4446984110232 0xf4445988db08b2 0x160c3d088cd11b2 0x18a412f8af2916f)) (q (w 0x22cc08c48bb8c46 0x46646688d907a2 0x233c08c86570fe1 0x233446c83d1116e) (w 0x233446c83d117e2 0x1fc63c785228233 0xf4408c84bf1811 0x182208cc8cd11b2))))) (q (q (q (q (w 0x30ac459c6af04c2 0x22fe1ae86c2916f 0x4cc3508a6d0a41 0x17fa4a4c3590a7a) (w 0xf5453e494d8cae 0x1cd435043d587ae 0x1cd61a88c1c87af 0x2e62563c53d173d)) (q (w 0x2b7430b4ad99652 0x27343f5847f1683 0x304c0cb86a10ff6 0x2f745b9c6990332) (w 0xd7c6034b95831a 0x1f940bc86a10102 0x2e7c3ca8a630e06 0x178c5b9886d0252))) (q (q (w 0x2dce2b088470a66 0x148456887e30f29 0xa041cf8bd91192 0x211c5b988dd0c4e) (w 0x14cc2298561089e 0x272a3f1c4110d32 0x2b1c30b8847034a 0x1dd45598ab70f8a)) (q (w 0x2e54436808108be 0x12843fd88dd0bc6 0x1f8c2c084730946 0x160c2e347e38822) (w 0x236c3f181189397 0x29bc60447a18f42 0x123e24785810892 0x16a23f1c4b51755)))) (q (q (q (w 0x2f4c1cb4b73975e 0x1e8424788ce972b 0x3054423448f8232 0x2eae07184cc8f43) (w 0x1eaa5d7c5830c95 0x8f25e0c5850d82 0x2c1434e4bc580ba 0x104453788ce97b3)) (q (w 0xa041cb4bdd8816 0x640078ad497bf 0x12d43234be9802a 0x16a2603c2bd17e3) (w 0xf4c609c5ad03ca 0x2146428845e982b 0x11fc4284c1d8102 0x12d45d74c2b8102))) (q (q (w 0x30046024baf857a 0x123c471855f17de 0x16cc305448f8232 0x17841408b949803) (w 0x2e562d986230c52 0x14a261ac5e31291 0x152c2c084c5088e 0x123c4698c09186f)) (q (w 0x2a3c34f41198232 0x104e25c8412891f 0x147a61cc9e10729 0x293c22e4c3b94da) (w 0x293e2f184110d36 0x30f62f184110d99 0x234261fc6751189 0x30fc46f4c418ce6)))))) (q (q (q (q (q (w 0x147a621c119187f 0x30ec34f4c458f1e 0x118a61dc3590266 0x18d428f4c478eee) (w 0xe5231ac69f0fb2 0x1aba624c17713b2 0x9643064c4b86e2 0x175c627c5df189b)) (q (w 0x314e074850098a3 0x1f0262ac037037d 0x2b522f8c5f10eba 0x109c29747c180be) (w 0x3640318ad498af 0x13fc5f185290a5a 0x30ea62dc4bd18b3 0x178c3094c3b8a7a))) (q (q (w 0x18c44ed87d898bb 0x1f6231cc53d0c72 0x22cc35549db8d96 0x14ba62fc6611167) (w 0x318e2058c618242 0x3142632c6610d55 0x12d427f4c51884e 0x2f1e3268bc698cf)) (q (w 0x18d629e81330c69 0x147a3aac7550731 0x1ac2634c1290a7a 0xe42814c6b85ea) (w 0x31be22485d698db 0x12ea5f4c8d917d1 0x104428d477f8efe 0x31ce01483d898e3)))) (q (q (q (w 0xf4263ac10309fd 0x1ac463bc5650ace 0x23340948bcb108e 0x102c28d4bcb91b2) (w 0xcfc2c384b50bae 0x31ee4f0877a98f3 0x31f632d84bf01cd 0x13f263fc217155d)) (q (w 0x146c640c3d3096a 0x3742684c83939e 0x168a642c50109fa 0x32261f08c878b6a) (w 0x168a645c4b50a3d 0xf842804c8d87c2 0x32462c38c88991f 0x188a649c0cd0975))) (q (q (w 0x189264ac4050806 0x140264bc627080e 0x1d5c3d44c998206 0x171c06685850976) (w 0x298c3da8bad0a36 0x23223abc69b0fca 0x326e14082b70732 0x324e5d68c930a35)) (q (w 0x31ce22f8c7308b9 0x11f43138c9b0ff5 0x27843bb8c7308e6 0x1e0464987950f22) (w 0x17a438383bd0ece 0x104446588d70eae 0x324e15b8628877b 0x2f0264dc5871835))))) (q (q (q (q (w 0x171c0278029019a 0x2f0622f85210a36 0x31ca64eca510aed 0x1e043b384bb0776) (w 0xa406680090d72 0x117c290851b009e 0x1e645598a6308ba 0x161c2eb40098aea)) (q (w 0x196c25f8642993f 0x328e1f085a89943 0x1b02652c65d0c89 0x118422e8053004a) (w 0xf44260833e994f 0x175a654c8d9119a 0x2b52655c5f70842 0x14a429784c7029e))) (q (q (w 0x11740298418995b 0x11ec2bd4caf88c2 0x31662628c589963 0x32a2659c6c30f65) (w 0xf8427e4ca98842 0x1f9e3f3869e996b 0x32de1ca8a530aed 0x2fce46c8bf31935)) (q (w 0x8ea19fccb5067d 0xf845454cb984ae 0x32f6216852e9977 0x142412c83c50c19) (w 0x32fe2c38c9f0bbe 0x33062d584050b49 0x297a661c33d0d61 0x151c2bb4cc5869e)))) (q (q (q (w 0x327c2248c10998f 0xfb42804c118b0e 0x332e52d81769993 0x333629780e1099d) (w 0x14b4323812114f5 0xa6418b8a2c999f 0x10c400984cc862f 0x334e2f6861299a3)) (q (w 0x33562c084a71885 0x335e1e384031909 0x33661e383e11909 0x336e1e285b51175) (w 0x5da66ec40b0a5d 0x1b0c3eb4c45988a 0x2bae1408aea99bf 0xf42670c3050729))) (q (q (w 0x33962ab8ce38aa6 0x175c2ef84531899 0xc143268690989b 0x278454783950d3e) (w 0x11cc2bc87a30f36 0x1c641134b95972a 0x4246644ce78dce 0x2e562d98b9499d3)) (q (w 0x1dae657876b1525 0x2922657ca470d41 0x7ca524c54706b2 0x18043554ceb807e) (w 0x169467585a299db 0x11ec60088dc99d7 0xe62677c8d908e6 0x302c6754cf1860a))))))) (q (q (q (q (q (q (w 0x33d62fb85d699e7 0x168a67bc5bd07a1 0x16e46464cf98b72 0x33c64f08cf0991b) (w 0x17fc67dc4e916bd 0x16f45af4cfd8b66 0x17dc3114cff878e 0x340e1078be89a03)) (q (w 0x1ac2666cccd0a51 0x1a5a570c5fd15c2 0x16cc6794d058646 0x2cc088817a9a0f) (w 0x342e1a883949a13 0x14b2686c7b10b61 0x2b542638d0f8296 0xe5a688ccad0846))) (q (q (w 0x82c0f94d1386a2 0x1a5c28085a70076 0x2ee268ac3e10b4f 0x17ec6614bb98842) (w 0x101c5af4b7196e2 0x2045694b5f878e 0x345e2d685a29987 0x2b7434d8b630c25)) (q (w 0x34663cd8a8f0f3a 0x17f468dc37b0d61 0x189410786969a3b 0xae268fc5f50b7e) (w 0xf1c6214d2184aa 0x3496533851e9a47 0x232239ac7350c31 0x34642bc4bb7976e)))) (q (q (q (w 0x11ec694c5e31a4f 0xde41bd8be89a57 0x307c5fc8c829a5b 0x320e30386b0983f) (w 0x1e8260fc47b183d 0x12dc20947a18a7a 0x34be1a88a5e8827 0x3402698ca650a41)) (q (w 0x11ec5fc4d0195f2 0x23742848c791a67 0x238c29c85b30b72 0x34de20284fc9a6b) (w 0x30fa69ccbf90a35 0x1a7a69acbef1a6a 0x161c6794d3b95de 0x30fc5f78d351a7b))) (q (q (w 0x16e46548cbe9a6b 0x132c3254ca98b66 0x234c6548d3c997f 0x30fc46a8bef1a6a) (w 0x14246088c049953 0x145c34788cd0b72 0x301269ac65508b2 0x23342848d3f9516)) (q (w 0x16e43474d4191b2 0x34d44698d411a87 0x2fbc61f8ca90caa 0x1e8c67886909953) (w 0xad45f485770cb2 0x18a44648281055e 0x11f446e87fb1926 0x232c004847308f6))))) (q (q (q (q (w 0x2fbc61f862d111e 0x1e361a8878c8013 0x33c630282af0c55 0x211a69ac3511729) (w 0x14cc29d86af1a5a 0x34ae29c8d2a9a5b 0x34ac6a0c5b311b9 0x226a2c8db17de)) (q (w 0x238c29c88db0822 0x1d5c2f083bc8013 0x30fc31685110a1a 0x171a1dec5390822) (w 0x27843da839915d6 0x1fea3abc7a30f32 0x11cc23e88bb19e2 0x23242c187570af2))) (q (q (w 0xc941918ceb17d2 0x104400483bd1046 0xc1432c84ed0a72 0x193469588dd0d2e) (w 0x236c4718d450d1e 0x266048bef187e 0x35041dec411183d 0x2432a868f11b6)) (q (w 0x34b46048bef187e 0x30fc0048655042a 0x2665488d517de 0xeee32983bb0b61) (w 0x14a23abc0ef02ed 0x1612575c4530896 0x178c5e347598eb2 0x16cc2cd88dd0c86)))) (q (q (q (w 0x238c46d85ad19de 0x349a5e3c4fd0a66 0x178c23d8c590a66 0x113c1e84c1f91c6) (w 0x195c1f08c0119df 0x2f1c60f88dd0d1e 0x233462c84c509fa 0x15ea5e3c8db11b2)) (q (w 0x2f1c6044c1f8a16 0x2a2a5e3cbef187e 0x233462c84c51a6e 0x19543478c0911b2) (w 0x32a400488d3178e 0x2646a8bef187e 0x191a5e3c47b18b9 0xe52654c6590596))) (q (q (w 0x17e46814cf186b6 0x1912681c6230c52 0x4625d5c6431756 0x2fbc61f80090b72) (w 0x34ae2c38c8c9a4f 0x34de5f78d3d187d 0x2acc53187b51781 0x1044527869b0fca)) (q (w 0x232c69b88db0bc6 0x1934471862d111e 0x2fbc61f8d270d1e 0x2b4469d4a4f91a6) (w 0xf844e348c99192 0x293c61f81191812 0x6b44644a4f8012 0x293c23f87fb0346)))))) (q (q (q (q (q (w 0xc14347864d11c6 0x2fbc0048d270d2e 0x23260d28bb68ff7 0x1a5c32c8d031175) (w 0x237457c85bd0d1e 0x348c46c88cd0ff6 0x2461f8119078a 0x101c2c047fb97de)) (q (w 0x2461f8119149f 0x160425488c895a3 0x14cc5688d369193 0x27345a04bb78ff6) (w 0x232425481a50ea2 0x2edc46d85e30b02 0x1e845688697060a 0x14f4423853317de))) (q (q (w 0x234c61f80090232 0x30223d0c7fb11c6 0x335446e87a118b2 0x2461f87fb0a66) (w 0x1fee32a8d428f43 0x245f78c3f0232 0x2c08540098f42 0x18d61ac86348f43)) (q (w 0x2ce2464c3e70b45 0x106c6664ad180b2 0x2f0620e83d0976f 0x27ea666c2590475) (w 0x19943494cd583ee 0xfa450485009a07 0x349e04984709413 0x2b5269bc4e507a1)))) (q (q (q (w 0x34e256ac0970126 0x17f43564d398816 0x13a427289fe9a83 0x317e62f83d09a8b) (w 0xf425dbc3cb176d 0x11ba632ca8b18ca 0xf9c5378a090f82 0x351e0bd886c8f83)) (q (w 0x14ba6a4c56f0c2d 0x3742804d4b99ca 0x1f063c983e70f82 0x1dc07481851a8d) (w 0xf1c1ed8c84830b 0x353602e846c9a8f 0x11a26a7c42b0bbe 0x107467a4d5187ba))) (q (q (w 0x354e1e3856a99eb 0x355614982990d85 0x31e26abc0fd02f5 0x28aa63ccd2b0a12) (w 0x31e45dd4d5985ae 0x1f5c1dd433f867e 0x9241ddc6c30f66 0xb9c30986170402)) (q (w 0x31e423987c098f3 0x2b74316888f11ae 0x2a3c34d86a10f3a 0x194a447c5e30f36) (w 0x327a3eac75d0faa 0x328428483d1083a 0x161c46c88cd1a56 0x2446788d79812))))) (q (q (q (q (w 0x6143f1851a98f3 0x1e8c381846f17ba 0x1f8e1f3879914c6 0x12cc43684511795) (w 0x61456a8b3d145e 0x146c28f840b08e2 0x298c3d187030fc6 0x13245dd83e70f32)) (q (w 0x1f020c2c793096a 0xcfc46d44b397ae 0x1e6453188e1111e 0x233c47188dd1812) (w 0x1dc236433f8012 0x233c2598c088fc7 0x194a19fc33f0012 0x136c3ea486d99be))) (q (q (w 0xcfc61f42e785ce 0x195c321433f91aa 0x1a6a46ec4bf111f 0xcfa173c6a105ce) (w 0x28be4708c3f18f2 0x2446781850965 0x236c61f833f11aa 0x2f243d288d1145e)) (q (w 0xcfe2258622830b 0x2322259c4911625 0x16cc2ff87930c76 0x125c2de88ba8f4b) (w 0x1e940c248db87a2 0x61600488cf187e 0x13fa3d2c49716ad 0x16cc69e4a2f8992)))) (q (q (q (w 0x23840c28c0895ab 0x2c4e1078628830b 0xf9c537886b08dd 0x6165e4818490d7) (w 0x22ea59ec2ed05a1 0x16dc5cb433f867e 0x2e5e2248b5c96af 0x2eee238870317a9)) (q (w 0x11c45e4c0351991 0x2f2e2138cad07d2 0x101c01d8d1107a1 0x316c3e085010b56) (w 0x2f2c2c483e71192 0x211c29988d9119a 0x238c29c88d30a8e 0x2446788d5030a))) (q (q (w 0x3162423c8df1882 0x234c4238bcb8a66 0x23540c288e30a72 0x132c68748479812) (w 0x2f561f585a891c7 0xf9c28080dd0f25 0x16ec192869697af 0x31661ee8cf897bb)) (q (w 0xf4262dc20903e5 0x8546964c7988a2 0x30fc4238bef0caa 0x211e46a818511a6) (w 0x211c61f8bcb0309 0x15bc30c41859812 0xf7e1ef846e908f 0x23561ed84c909f9))))))))) (q (q (q (q (q (q (q (q (w 0x16025e5c1a30309 0x351c4684bef94ea 0x2b2261fc62d0ce6 0x2dca656c3db1412) (w 0x32b451083dd0b72 0x348c53a8c43031a 0x236400488cf030a 0x29ba5b9cbcb119a)) (q (w 0x16045b985710892 0x233446c8d2314ea 0x2f2e0c28009119e 0x3102656ca670669) (w 0x149427e4bcb9796 0x348c53a83db08d2 0x233446c8009119e 0x3104621c1851886))) (q (q (w 0x23646918a750b02 0x2f2c00488cf119a 0x15c42c04bcb830a 0x244678d2314ea) (w 0xf145b988cd11b2 0x6145e588df0232 0x348c53a85811886 0x2446788cd11b2)) (q (w 0x13f25b9cc09030a 0x29c25e5c4c507b6 0x29d446f8581187e 0x236400488cf1a46) (w 0x30fe0c28b73119a 0x2dcc00488cf11ae 0x235c3e08a2091af 0x233446c8d2314ea)))) (q (q (q (w 0x1f0600488cf030a 0x1f0444f83db1811 0x29d461f8119078a 0x233c46688d91a46) (w 0x16023e0c1850012 0x29d45b987c10a9a 0x2446781851a46 0x1a4a004c8d9119a)) (q (w 0x13a41e841858cc6 0x233632e86ae8f83 0x1a5a46bc7f9158d 0x352450d48d98642) (w 0x211c2bd4a218916 0x3026099851e96e7 0x6fa501c5871405 0x34ba61fc03b01ba))) (q (q (w 0xf9c5124c418a72 0x110426e82e09887 0x59c0b281ff0496 0x50e0a1889485c3) (w 0x337e23084f10af5 0x297a5f0c54717c1 0x23fa52fc35f0a8e 0x40c4124cf98632)) (q (w 0x34461a783969a1f 0x348e29c8a551a25 0x23fc54685131a1d 0x161c2ef4a8d8ae6) (w 0x34b61af89009a1f 0x1402697c3590d41 0x5140a143e987d2 0x5163638b4c8287))))) (q (q (q (q (w 0x1b026a4c41111e1 0x1a7a6adc1350272 0x35761ad839505c6 0x357e14182870d79) (w 0x35861a88b0d1a25 0x358e09b813b0d7d 0x14762bc8a650a39 0x35962b0855d07a1)) (q (w 0x14ec6624d678b02 0xd2c1888394998b 0x2b062528ac09ad3 0x35ae1418287039d) (w 0x23dc00c80151129 0x157c69688489adb 0x9e462d4d2d8ac2 0x3c6b64279806e))) (q (q (w 0x345e2c18d169adb 0x11c26b7c28b1a45 0xbb43574d718142 0x35ce0d288e685db) (w 0x35d629780e10a51 0x10d26bbc1ed0b49 0x2ad422f4d79888e 0x35b647b8d6c956b)) (q (w 0x35ee12d825f0d61 0x313e64f8587189d 0x23ac44a8a29197d 0xb2c32c8644997f) (w 0x1a26344869a9afb 0x5e26bfc13315d1 0xf741e84d818252 0x2ba458b8b449b07)))) (q (q (q (w 0x2a2c2964b1786b2 0x33ee67d868e9b0b 0x361e27e8c3f0a01 0x283a394c72904dd) (w 0x2bca507cb4d043e 0x111c2574d8984b2 0x2c3658683969b17 0x33ba6c6c0db0385)) (q (w 0x33be298852f09c6 0x190c6c7c2ef05a1 0x35e42374d918c96 0x364e2f5869c9af3) (w 0x192a6cac4c50c95 0x365e262864305de 0x192a6ccc24315f5 0x366e2628d9705a2))) (q (q (w 0x51614e81451a25 0x7ca295c4330a55 0x36762d185ab041a 0x36726cfc73d0669) (w 0x1cf41984da187c2 0x177c66685d68e7b 0x368e1f385aa999b 0x11c4236840319dd)) (q (w 0x369e1f083d09b4b 0x15f26d4c3e71b39 0x15aa2becb4d0ade 0x36ae35786ad08a6) (w 0x18526d6c28f0ffd 0x1a4c2d6864d17b2 0x16544644bd98d2e 0xa344484daf8b26)))))) (q (q (q (q (q (w 0x36c61f385009123 0x1732390c72104d5 0xf9c2d44db38816 0xbc41d083269b6b) (w 0x16aa1d0c693042a 0x133a01cc0370072 0x16cc2d244cf89c6 0xafc1aa83309b6f)) (q (w 0x17f41b786ac857f 0x28d417585950fba 0x38c34982150d1e 0x195432286430762) (w 0x176422585de9b73 0x36f623f88c69b77 0x36fe041808d0fed 0x36fc43c807f100d))) (q (q (w 0x370623f86189b7f 0x15ea5ffc47b17fd 0x2b4a55ac47b156a 0xd7c42c4dc3851a) (w 0x371e33b8abe9b8b 0x17626e4c0ef15a5 0x19dc4b94dcb8bf2 0x2a244c14dcd91e2)) (q (w 0x371e6e388fa9513 0x371c6e68ba10c25 0xe41f5846f08e6 0x102c2d6842b0386) (w 0x2c1f78d9c9743 0xa345054dc78862 0x374654186131b9f 0x2634443812910c1)))) (q (q (q (w 0x11cc2d68ba11ba2 0x70c1f5803908de 0x14240b88dc70856 0xe1c1c2837f0686) (w 0x237440284c109ce 0x372c18284b507a2 0x9842f085df1b76 0x28d411985d904c6)) (q (w 0x85434982eb0fba 0xec4071868f0b2a 0x1a3c2dc86450c86 0x142623d845e89cf) (w 0x11ec5d0c28d1245 0x21ca6e3c6130c2a 0x1c6a6e8c923011a 0x23ca6e9c2250d7e))) (q (q (w 0x3c44c4dd58356 0x117a6ebc913002a 0x646eb4dd98f86 0x149c27184d09baf) (w 0x3c00a87489bb7 0x1dcc22f4ddd9106 0x220c00c8ddc9bbf 0x5400c889c9bbb)) (q (w 0x2bca6f0c92d001e 0x18943148af388a2 0x379666083ee9bc7 0x16926f3c5870b55) (w 0x138c2664de98b0e 0x37b62fe85d89bd7 0x37be23e848b12d5 0x37c629c853b10cd))))) (q (q (q (q (w 0x37ce4c885131061 0x212a6facaf90c51 0x117a6fbc90f0a76 0x17d43124df99566) (w 0x1b0c3d585849bf7 0x37fe208845c9bfb 0x10ca700c41108bd 0x1e42701c5311702)) (q (w 0x311e28d83d3188e 0x264a702c59f0d1d 0x37c66f888570a8e 0x1d0a703c6550d59) (w 0x114c3044743951e 0x382e2d685a49c13 0x15c25f8c64d17e1 0x2b7a706c3c5078e))) (q (q (w 0x160c7054adf9be2 0x382e2f188849be3 0x38263568e090d5d 0x383e27f8be30215) (w 0x384625184a907a1 0x15aa709c2591bb9 0x31dc2278a711516 0x53c2974e1589d2)) (q (w 0x8c0224e17885a 0xf2c257402387fe 0x386e40285809c33 0xf1c1df8af919b5) (w 0x17d46358b2499b7 0x1ab470a86b098d7 0x38762d986249c2b 0x13f2692c1331a49)))) (q (q (q (w 0x18c0ad4e1f8b36 0x198c1b586ac9c43 0x389633a886e9c47 0x2be42c04e279112) (w 0x38ae17886909c53 0x1a42716c67710dd 0x38ac3594e2f8642 0x104443e4e2b8cc6)) (q (w 0x38ce20885209c63 0x14b271ac4ab07a1 0xde43574e3782a2 0x38ee2c384e69c73) (w 0x1cb40f581cd0591 0x9c06586bf0e2a 0x9ac1368331066a 0xe4c3a589e913e6))) (q (q (w 0x13c19a40cb843e 0x38f64f489f304da 0x87c1c980cb0e96 0x38f610f8e3c8197) (w 0x21f271fc21f0b91 0x4c6664e418a72 0x2f6c6ee81ed05a2 0x21dc321864b0cb2)) (q (w 0xf9c5424e438b0e 0x391e6058ddc9c8b 0x5c2724c5bb0b49 0x342664e4b8692) (w 0x13243a44e4d87de 0x10847264e4f87da 0x10b43a44e4d87a2 0x33aa668ccd10996))))))) (q (q (q (q (q (q (w 0x9647234e51870a 0xf946688c9f0bbe 0x195c7228587078a 0x384a1f2ca970cb2) (w 0x1e7c6dd8c9f0b76 0x393c1f283d11c9a 0x39142c3888310ee 0xf9654b86590cae)) (q (w 0x16ec2d2803f1c85 0x161c64f82591bba 0x2f6c11d4e13952e 0x16ec2d2803f03da) (w 0x2a5c2c388771bba 0x21044ed877a9c87 0x35443f8171139e 0xf4c3a4858101be))) (q (q (w 0xb4206ac2bd10f2 0x8cc43880d5001a 0xd144438e4304ae 0x1124225844d10fa) (w 0x384c2058421088e 0x220c43b83d11b76 0x2a5c32c86571c8a 0x2a1206ac5870c96)) (q (w 0x22341f280d507c2 0x5c607182d081ab 0x2a5c2c380d509cd 0xf962c38db881ab) (w 0x16e4226c38519e5 0xb445ed8dbb07a2 0x220c43b86570cb2 0x354009800b0b0e)))) (q (q (q (w 0x161c2738a9707ca 0xf8466849db952e 0x21dc2ef8dbb07a2 0x3540058e451106) (w 0x21143258a9707ca 0x391a668c58713b6 0x191432c8cd1046a 0x2a5c1f280d513b6)) (q (w 0x16d41e840d58b0e 0xf1462742358bee 0x276e32e82350b82 0x161c00582371b39) (w 0x7c43a44cd181aa 0x190c322823b01c6 0x8ea709c6591afa 0x38c165874903e2))) (q (q (w 0x276a721c6430c8a 0x37747098e430cbe 0x220c43b82590ba6 0x279c2c385ab041a) (w 0x2a5a4edccd101aa 0x161c2d581dd1c26 0x3672709ccd101aa 0x13942668e43801a)) (q (w 0x8347098ddd045e 0x161c06a85ab13ce 0x16e41e884211b0e 0x5c432288450cd6) (w 0x327c668888310ee 0x377434c823313b6 0x161c2d5820d1c26 0xb424edc0d513ce))))) (q (q (q (q (w 0x14cc3584cd19c86 0x223432a8a969c87 0x3344322864b13b6 0x384c6ee822f0466) (w 0x279c2c385ab041a 0x237454249db81aa 0x3544f385b907a2 0x220c2c389db1b76)) (q (w 0x11b206aca9710ee 0x101c2e049db884e 0x18fc07182d299a3 0xf2c25842d385de) (w 0x10444dc4e13878e 0x156c30486b29c8b 0xab46ee46b38796 0x16cc54b4e478566))) (q (q (w 0x126c2568dbe9c9b 0x190c06d8d8e9c9f 0x363e42284bf09fe 0x2742729c0d51111) (w 0x378a72ac3c5086a 0x1c0f54e578b7e 0x1eb43d7870d0e0e 0x1eb62c681fd0b62)) (q (w 0x396647d847b11d9 0x177272dc2170bb9 0x2344764e5d88a2 0x1abc33383d09cbf) (w 0x199e0ee8ae308a2 0x1ac252bc34f14ad 0x1be22b806f06fa 0x1e2a2c4c3b30b11)))) (q (q (q (w 0xec461f478b84be 0x30fe0708dda95c7 0x2e5a011c1fb0045 0x196c2a84b978762) (w 0x1f7600c87dc8aa3 0x8d267fc3c919fd 0x29e45c842358b2e 0x306e56b8c1a9723)) (q (w 0x1f523bfc3a90efd 0x2cdc67747d58b22 0x374e0dc8dd299df 0x199a6edc1d71cad) (w 0x1c403746678b2e 0x1c654d8b5a80df 0x2ae055800b0159 0x175c2ec80650861))) (q (q (w 0x1f760f187dc815b 0x18e25adc56518f9 0x15545b8463986b2 0x1be22a806e96e3) (w 0x191263ec9131bad 0x31b26ebc8450cd6 0x340ad4c6d806a 0x2f3c1f74e578016)) (q (w 0x206a5e7c9e70b0e 0x2522730c97108fa 0x165c0564e638822 0x16542cb86249ccb) (w 0x1e6c5478b449ccf 0x39ae2f185c89cd3 0x39b62d28cc10b81 0x39be43f81ad0fed)))))) (q (q (q (q (q (w 0x17642eb80650475 0x19412a823a9ce3 0x16c2739caaf193e 0xbd43484cb39966) (w 0x203423f896285eb 0x29405087489ceb 0x17646dd860c814b 0x5400c876e9cef)) (q (w 0x16aa73cc9af001e 0x10442914de59bca 0x39f620885cc9cf7 0x39fe6348a6d0d3d) (w 0x37e23dcc7b90b99 0x1efc0594e818822 0x5400c81c48f7f 0x6fa741c593001e))) (q (q (w 0x13943344e858032 0x205c23f896c8cd3 0x219429e89909d0f 0x3a2e5238bf49d13) (w 0x2f8a746c4c50c85 0x48c3604e8f898a 0x39a45fa4123824a 0x39a607686c0824b)) (q (w 0x30a2748c1510a5d 0x2c145a64e93885a 0x34645fa4b05968a 0x3a562d68dc09a33) (w 0x176274bc6610d25 0x1fda74cce7704be 0x3643a44e9b851e 0x3a763e28b4c8e93)))) (q (q (q (w 0x2fc628f8bf10d3d 0x3a7e44480d51109 0x1a44717831d1d05 0x3a8627b817a9c5f) (w 0x1e0a5c7cb8f0d5d 0x268c00c8015001e 0x6400781c08f07 0x5400788a29d47)) (q (w 0x1a5a451c9670032 0x49c42b4ea58b66 0x3aa60bc8a1f1d4f 0x2612755c6550d21) (w 0x3a9a756c9630822 0x19d46b64ea7827a 0x64007875f1d5f 0x1f74556875f802a))) (q (q (w 0xc743018e830b2e 0x2e12758cea50642 0x16cc6754eb38822 0x3a0c75bc2671d6b) (w 0x3ae6752831d0642 0xc7475c838117d1 0x2f8a190cea50642 0x23ba5aec01116ba)) (q (w 0x25b25f4c97f0cea 0xab43124eb98106 0x3f4077882e9d77 0x1ab43468eba9d7b) (w 0x3ac419083751d4a 0x239410f88f88643 0x3aee33a88f09d63 0x22b275fc67511e5))))) (q (q (q (q (w 0x3b0600a8019001e 0x3b0e4e0867511fd 0x3b0c336867111f9 0x3b16336883a9d87) (w 0x3b1e099813d1081 0x23ba764c1291095 0x3b2e75e882501e2 0x3b361368a15143d)) (q (w 0x117a4cac9951d81 0x3b3252cc26d14b2 0x1fc50f4ec180fe 0x3b3e10f8ec09d9b) (w 0x271a768c49f0c51 0x100c4e34ed3880a 0x20142cd89c69dab 0x2e0459b8ed307a2))) (q (q (w 0x27b2769c4c50a5a 0x118a4f6cbf5011a 0x49c3ab4ed7811a 0x3b6e6c684fe9db3) (w 0x37b276ec2cb1949 0xa341cb4ded8466 0x3b8618583949dbf 0x16c222bc4570c19)) (q (w 0x16ec46c41fd83fa 0x2c18f810a9dc7 0x2345204ee58026 0x3ba6046817a9dcf) (w 0x3bae145807f15a5 0xb24329872f0fad 0x1564357472f85ba 0x1f5e4c1897310aa)))) (q (q (q (w 0x3bb633a867712fd 0x3bbe2cc85950d1d 0x27365a189cd1261 0x38fa5e9cbd31459) (w 0x4c1684ef18bc6 0xd7c29e8e7e9de7 0x3bd606d84fe9cff 0x5e2656ccad0a41)) (q (w 0x1fc43d4ef780fe 0x3bee29f875c9df3 0x334a45fc35b117d 0x282c30a4cd38902) (w 0x14fc17187d49dfb 0x2d1434e83950a86 0x14fc3b14eff8bc6 0x10b42ef4f018a86))) (q (q (w 0x2f0e2878bc29e07 0x9aa77dc5431df5 0x19446fe473d8e7a 0x7c45fe464f8c9e) (w 0x2ff66aa87aa8ca3 0x7aa6fec19b1011 0x3c16135826d004e 0x14fc31784870eb1)) (q (w 0x2d1434e8b4d0a86 0x1d343a88a8f15ba 0xff42bd462f872e 0x18ba3acc4870c26) (w 0x1a242ba462f8bc6 0x14fc23d8b388d13 0x2d343ac85390a86 0x2a3c56e8a51168a)))))))) (q (q (q (q (q (q (q (w 0xe5c3a687510ea6 0x5245264b398bc6 0x315e0a88c569e0f 0x3c1635e870d1e09) (w 0x2c9a784c5871dd9 0x25c5734b278996 0x31fe2f08c7e812f 0x17ca577caef0d39)) (q (w 0x238c42a45f38886 0x14cc29c854712e6 0x3c3629c85789e17 0x3c3e360876907b1) (w 0x2932788c19510f5 0x8246754f1397ce 0x2f9e2138be69e2b 0x34ec3f686871939))) (q (q (w 0x19fc65b4c9d8d3e 0x173264ecc9d0d02 0x27cc3da833518c6 0x23bc784864498c7) (w 0x4e435a4cb792f6 0x3c5e2d986908273 0x161c724c1ed1c91 0x289432c88a71e33)) (q (w 0x3bb44bd822f196e 0x67c42a422f91de 0x3b8419a882f024e 0x2bfc1cb4cb78d96) (w 0x9646f14aff8d42 0x3c6e4be8abf1c3a 0x3bfa78ec5ff12f9 0x29443e287e50eb2)))) (q (q (q (w 0x1ef43dd87b513c2 0x3c7477fc5e30b92 0x3c6a78fc217127a 0x278465b4f2184ea) (w 0x3c842f185c90f7a 0x28943388f1f12ea 0x1a6447786450b06 0x85c43d892506a2)) (q (w 0x18b4485822f0b86 0xa9415088a6996f 0x3c6e4be8f1b1e3f 0xbdc2c28bfd1459) (w 0x1ed419882bf0b92 0x1fbc3f289e10d96 0x196478d85e30d3a 0x25dc65b864d144a))) (q (q (w 0xd4434c88ef114a 0x8bc2e18217124a 0x23bc776862d1216 0x14bc0a78f12845f) (w 0x14e44b985331e16 0x1a5c4f08ce097fb 0xf4434e85b90fde 0x1764422864d0bc2)) (q (w 0x289478484e71b76 0xd44477893f12f2 0x32de5f4897b124a 0x2ff41a2844b1175) (w 0x151c42a85b30d32 0x2ff44a684b297fb 0x2ff649f8979172a 0x150c29f853915a1))))) (q (q (q (q (w 0x2d145cc8eff0eb2 0x11645fe897d0bc6 0x18b42e18977127a 0x178478f8e1c95a3) (w 0x17fc32686590d3a 0x2f1c5b1869c9dff 0x2d8e77f897d0bc6 0x160c2f18b090c89)) (q (w 0x257c5fe8ad112fa 0x2a3c56e8a5116c6 0x1d343a887530f6a 0xe5451286710e96) (w 0x2c262e188ef12ea 0x277a789c64d15dd 0x19642ff4f1b85fe 0xa9415088a71e3f))) (q (q (w 0x25e42d9894d1bea 0x14cc2c04f21927e 0xe543a68a8f168a 0x2d1c3094f2386a2) (w 0xd441ca875115ba 0x289479184730bc6 0x3c844be85e31e26 0x2c261a88b09144a)) (q (w 0x334c2c284151731 0x32cc3d58771177e 0x1d641498d55009e 0xe5c4ef817b02ee) (w 0x1c0c3da8add14a2 0x1f943f587ed13c2 0x1a4c326869d0fde 0xbec752897d0bc6)))) (q (q (q (w 0xd44452897712ea 0xc2418683050c5a 0x6a44044b47860e 0x2afc2f18bd9053a) (w 0xc2c4178b470d2e 0x23bc58483051302 0x32dc43d892506a2 0x242c477822f1dda)) (q (w 0x2c2614e8dc0845f 0x2d1e32588450999 0x1482117c389045d 0x2be265bc6a10b8a) (w 0x2adc5f84cd3929a 0x69442a4bf1951e 0x6844044dc1824e 0x3c863cc8bf49e27))) (q (q (w 0x10fc1fc84e10fa9 0x1a842bc81650d3e 0x8ba791c5470aee 0x29ac0be422f8702) (w 0x1a4a793c3351e4b 0x3c32794c659063a 0x5a44ff4f0d8916 0x109c2ef8641167e)) (q (w 0xc1c1488afa967f 0xe541cb80f50612 0x1e4380874b02ee 0x2e1c3a089f300f6) (w 0x3a62795c3510666 0x2d8c77f897b1e12 0x18bc4be4b638d32 0x2cfc4bd8bfd15a2)))))) (q (q (q (q (q (w 0x19c45128b6312be 0x23bc4bb893d12ea 0x1d34547874b0f6a 0x1d4c528875115ba) (w 0xaea317c281072e 0xb4c0ec81dd1e2e 0x14b451282d1146a 0x18bc2a781a311c6)) (q (w 0x49c10b897310aa 0xccc1988121027a 0xa041cb874b13e6 0x24941a8822f057a) (w 0x1ad215dc90b10f6 0xb4c78b462f81f2 0x14cc785852d146a 0x3642568c90b1a6a))) (q (q (w 0x139c2bc82d31e16 0x1d4c4bd8a511e12 0xa742458397028a 0x25cc5128ad112fa) (w 0x20247958121027a 0x24f40cf819b12ea 0xaf447788a512ee 0xb4e4858351045e)) (q (w 0x794568c21704fd 0x5ec181833100ee 0x1d2c4eb873313e6 0x20bc765830b1dc2) (w 0x2022399c35111de 0x3c8c4ba81a91e56 0x1f941ca830d060e 0x27cc37a8a510e96)))) (q (q (q (w 0x215409383330e82 0x24f415d873305a6 0xaf447788a512ee 0x21ec4928351045e) (w 0xf42117c90b0c5a 0xbec1ca42bb929a 0x27cc38089df0e96 0x25cc09e83330e82)) (q (w 0x8bc77642d390f6 0x29f2117c38911de 0x138405f802507f2 0x15e434f84410096) (w 0x5940bc81770aee 0x1c0452887e502ce 0xccc3a089f30dea 0x961ac81270a8e))) (q (q (w 0x1cce09e85391995 0x229a117c381045d 0x289259fc37906f6 0x19545124b63980a) (w 0x289274cc6af17fb 0x1e3c5cf4eff9c0e 0x3c8e64b8a8a9e17 0x3cae4eb874b1dc1)) (q (w 0x171c4bd4f2d8eae 0x17842c1840b0b9e 0x4f429789729e5f 0xbfc1994f318242) (w 0x3cbc798817713e6 0xe543a589d70f6a 0x2ff432286ab0692 0x3cbe43d892511de))))) (q (q (q (q (w 0x3cbc18289f91301 0x1c0c78d4f2f82de 0x2ff43234f1b8f2a 0xb4c78d851f096a) (w 0x21ec4b9813d11de 0x350c51242d3924a 0x3cc43518efe9e63 0x25e47978e9918ee)) (q (w 0x8bc4c1890b127e 0x3cbe29d8c089dff 0xdf417886931449 0x260c74c86ab04c2) (w 0x1a945b14f31845e 0x8bc4c18e991e62 0x110453e46a59dfe 0x3d407c804b09ba))) (q (q (w 0x59c0b285790aee 0x1bcc5288ba702f2 0x1d2c3a6875313ae 0x1a4c4c04441824e) (w 0xfc42208395060a 0x24f44ba82d31516 0x24fc452897912ee 0x24941a7887b11de)) (q (w 0x3c6c19942d38a66 0x25cc60487950d96 0x191c25a82d30a9a 0x49c492834f11de) (w 0x1a945fe853310f6 0x3bfc42a822f1306 0x11065f482d39216 0x2cfa26ec1270665)))) (q (q (q (w 0x289432a86af042a 0x1a96117898317d2 0x3014357826116c1 0x1a945f48a250caa) (w 0x110611784411306 0xaf416282d312fd 0x3b62162c8ef1216 0x29f2169c1270f9a)) (q (w 0x14c352c4d50872 0x15dc2bc80f501f2 0x277c50f8c170a3e 0x1d043808c2714a2) (w 0xfc44ba813d0666 0x156463b856312e6 0x22944bc8977127a 0x1f36299887b127e))) (q (q (w 0x1ad253ec12715e9 0x5e407a80f90096 0x92c35e8127174e 0x1d0437a870102ce) (w 0xe5418483070666 0x22944bb893d072e 0x49c299892511de 0x92e2de8df48097)) (q (w 0x1f3442a8a7d0095 0x1a92025c87b11de 0x15e407a80f900a2 0xcdc60b851f0aee) (w 0x298c528817702f2 0x1d2c3a989d713e6 0x299c60b46a5827a 0x1ad40288053066e))))))) (q (q (q (q (q (q (w 0x5dc0bc80f501f2 0x12dc28a4051827a 0x2adc3cc851f0aee 0x25fc02886fb13ae) (w 0x1af40e7875b13f2 0xc144c0830d0612 0x23bc4528977127a 0x249409e83f1021e)) (q (w 0x1af414b8dfc896f 0x22944bb893d00a2 0xa5c208848c80a3 0x73c6aa877d044e) (w 0x1d743b187070e36 0x15e402c84d50872 0xcdc60b851f0aee 0x275c5348ab70f32))) (q (q (w 0x12dc1cc80510df6 0xfc44ba813d0d4a 0x156463b856312e6 0xd341a7834b10aa) (w 0x25e44bb893d0096 0x99c477893f114a 0x12e299887b124a 0x15dc1a684d519a9)) (q (w 0xe6421c851f0606 0x1b143cc8ee11ad2 0x275c3528ccb156e 0x277c5c286fb0dfa) (w 0x25cc1f88975027a 0x24f42ac8c770ac6 0x24fc452897912ee 0xb4a028c30b0a66)))) (q (q (q (w 0x3b2c0288855069e 0xb14220804b105e 0x8bc4c188ef1216 0x12e1c4887b124a) (w 0x1aba028c53b14ad 0xbdc19940598caa 0xdd44534227872a 0x12e1c0804a845f)) (q (w 0xb1613582fd0661 0x37d2169cabf0d2d 0x25e44be8abf129a 0x178471f4441927e) (w 0xb1463f869c891b 0x1d344f489f3151e 0x3bb468983510e96 0xa3455f8cf2896f))) (q (q (w 0x3c24273864d096e 0x23bc46889831dda 0x27a44f982c4896f 0xbdc17c873c8d4b) (w 0xd44352874b145a 0x114425582ba8d8b 0x2afc4048e1d0c52 0xa04146828b12fa)) (q (w 0x12dc4bd821f0d8a 0x24fc4bc8a251dda 0x12c46888ef1216 0x33aa15dc9251306) (w 0x1fc78944b78b5a 0x28cc0ce882e8deb 0xbfc0bd471b8e02 0x1c9c53487010662))))) (q (q (q (q (w 0x3c4c42a473d8e46 0x3c9c55f8127051e 0x9c40f283010b4a 0x1d6e784873d04da) (w 0x333400984cd1b21 0xf44249841d13b6 0x1fc4af880918b2 0x195c3ad8077011a)) (q (w 0x24fc4bc8f0909ce 0xaec02588d11216 0xc8c169475b91de 0x16145198ef1105e) (w 0x1d043d58b290e02 0x3c9c1988d5b0e7e 0x9c40f4830105fa 0x260c452893d0e7a))) (q (q (w 0x2afc76842d38c5a 0x1cc420a473d92fa 0x10ec29c84158f52 0x3bc42e58b450b0a) (w 0x1cfc4f98b290fca 0xa1414482c30662 0x24f4140873d0bc6 0xb0e4af88a512ee)) (q (w 0x111429c84150b09 0x94c3508e3f0b96 0x32ca129c7e50bd6 0x2d3430a82d5090e) (w 0xaac4be88a70bc6 0x22944bb82b70562 0x3bc46f886148563 0x94c158873d0bc6)))) (q (q (q (w 0x7940f3873f1652 0x18b433d826b058a 0x94e35287c512be 0x1eac2c28db31b49) (w 0x48409e8d5b12e6 0x1c8c53487b7066a 0x257c40482c304a6 0x214044808d00fe)) (q (w 0x1d6c4bd82d300ee 0x24fc4528979127a 0x242c4c1804b11a2 0x94e477862d0576) (w 0x4e2158c71b0e4d 0x3c9419b4139826a 0xbf40f386bd0272 0x9c2161c1e90602))) (q (q (w 0x25dc49e82c30562 0xd5c47788d1114a 0x1bd41ac885506aa 0x2344129835910aa) (w 0xaec48589830096 0xf442dc8cf284a7 0x3c2427386571b76 0x85c10f897b0563)) (q (w 0x242c49f897904a6 0x25d402588d111de 0x21ec4778a251dda 0xb0e07a862e84a7) (w 0xa3c13682810881 0xd646cf42c584da 0x69403f8855058a 0x21ec6e081ad1012)))))) (q (q (q (q (q (w 0x24fc4bc82b0858b 0x85c10f897b11de 0x260c4688a25058a 0x242c02582bb04a6) (w 0xaec1c188ef1dda 0xac629c869e84a7 0xaee352874b0725 0xaec162c28d1e39)) (q (w 0x2ab4784897b043e 0xaee32a82bd05ee 0xb4e4778f091b71 0x1cfc39282c504d5) (w 0xb4c4bd821f0662 0xb1632a88ef0576 0xbe44bd821f1471 0x242c16282bb05a6))) (q (q (w 0x94c02588d111de 0x249451288ef1dda 0xb166a18c768577 0x24fc4bc865500b2) (w 0xd3c42a83491dda 0x242c49282bb144a 0x21ea15dc25311de 0x8ba20ac1750706)) (q (w 0x2e24599422f86e6 0x8bc2dd8e2e8883 0x350c1e8422f86ea 0x381c22984e30c5f) (w 0x2ab4323822f0d5e 0x1a9632a893f12f2 0x8bc71f85e11c0d 0x317a117c6550b06)))) (q (q (q (w 0x1bd61e383cb100a 0x16e438dca8b0d5d 0x28d41688eab06e6 0x190c37a80e31756) (w 0xcc439f8b29045e 0xc8449f8979057a 0xf944bd821f0caa 0x12c468890b04a6)) (q (w 0x289412982bb0d4a 0x1afa071c8ef1dda 0x3c44042c089010a 0xa3c1448809039e) (w 0x24f4138826b050a 0xc844be88a512ee 0x190c0ee8170850b 0x1aba144c609155a))) (q (q (w 0x8bc14446f58cb6 0x381c02c897b08a6 0x234448583e50caa 0xc8407183490096) (w 0x8be51282bb04a6 0x65443d81a71d95 0x1054136828f1012 0x18541fd85b08513)) (q (w 0x1056124824f0c2e 0x1cc677682bd0d49 0xb4416f80bd0509 0x77439b86a50606) (w 0x381c02c84530c12 0x1b2c39883370512 0x2a1c169897b043e 0x23bc776822f0f7a))))) (q (q (q (q (w 0x2894129832112fa 0x234415d80e30692 0x1afa142c90b0096 0x1d141b2812f0256) (w 0x21ea144c1cf0e0a 0x21543eb813d0316 0x7a40f3828906a6 0x8fc3988337050a)) (q (w 0x1ef410f86090d96 0x164117897b08a6 0x3bb416986551c0e 0x25dc49e8a250642) (w 0x2344477890b114a 0xe3412986990096 0x12e07183490576 0x21ea071c5f50c4d))) (q (q (w 0x285413641e99d96 0x14e409e8bf0845f 0xa1629c8c9c84a7 0x177c58f80611b49) (w 0x4f453d82528513 0xaee65b833484a7 0x20ba181c411182d 0x1e2428a43658336)) (q (w 0x97c2ee45158e0e 0x2ce42e5460984aa 0x1ed410f85e31c7a 0xd4414683970e96) (w 0x18a43028cf68d4b 0x129471a46058c4e 0xcc2302c6050e63 0xabc4534737843e)))) (q (q (q (w 0x66c42a4745856a 0x1df62088a588eb7 0x1e262da84ab0c51 0x4e23e6c6631c11) (w 0x23450f47d78056 0x242e3db8e3e91a3 0x25ce146873d1011 0x9b24bac4111659)) (q (w 0x26424bfc28b0106 0x35b24c0c9c50a72 0x2c821b4c36906da 0xf4c2d4436d8516) (w 0x28562db8ed093b7 0x35ac3ae843f0d41 0x1fc520443f860e 0x28e64ec8178945b))) (q (q (w 0x2ed42bb84f513d5 0x13bc2798c4493d7 0x3a8423049eb93d6 0x1e8c3cc87031566) (w 0x13cc2788ac494cf 0x2912278ca670af6 0xd7c4294a6780fe 0x123e326848e94fb)) (q (w 0x18fe31f864109cd 0x2b16130825b1c39 0x23ea533c28b14cd 0x11ec40a4af58b66) (w 0x2dfa590cdef100e 0x16ec2d44b2d8252 0x14e423e89609673 0x1df259fc5770af6)))))))))) (q (q (q (q (q (w 0xad4314477d8106 0x21ba5b0c49f0b7e 0x33e44124b639cbe 0xc3c4144b7f9616) (w 0x7944ed430f9616 0x3b2c079881e93b7 0x3c477440f389da 0x2c2e762883c81e3)) (q (w 0x2fa60f180151d45 0x2ff6331831f0d25 0x2f062eb83af1781 0x31fe19582f904dd) (w 0xcaa65bc9e1150e 0x1c043a5817b05f6 0x3356136872713d2 0x33de50886c70c29))) (q (q (w 0x33e615782b50fb9 0x26aa596c53b1659 0x20c5814d4395ae 0xc343fe4d698516) (w 0x2d0437f4d9f9032 0x2fde1468bf69683 0x2fd26d9c42d0bb9 0x2fd26e0cbf70ade)) (q (w 0x2eb2423c47b108e 0x14e44054def8822 0xa344234df19036 0x38d6720888c9bfb) (w 0x1d2c4f4830104dd 0x21841af89be9c7b 0x2184094898c9c83 0x2fd45298a109cbf)))) (q (q (q (w 0x3a66338881894a7 0x3a864c8867111e1 0x3a8e4e286711201 0x14ec755cf0b1b01) (w 0x3b4633888649d8b 0x27aa778c7031b01 0xd7c5ca4eff827a 0x240423e8d6e972b)) (q (w 0xa2c0284d6f8ffa 0x1ce418d405188fa 0x258409988529e13 0x3c4e10882b89e23) (w 0x3c6e29d866f10c9 0x3bfa78ec2d70665 0x1d2c63f4f258a76 0xa2c37f89d70e4a))) (q (q (w 0x1b5636a86da98ff 0x94e534835104a5 0x1af236dced11091 0x168a101c6b50406) (w 0x3c1a768c3b3075a 0x28447204f07829a 0x22fc7804f27872a 0x3cce17787dc9e63)) (q (w 0x3cd6432835f1389 0x239279bc34904c9 0x14e477f4f39827a 0x2c4658889b69e77) (w 0x3b9a20bc057082d 0x3fa79ec2f905f6 0x1d2c1134f3f8dd2 0x89e37d89d714d2))))) (q (q (q (q (w 0x265a50ac2b51429 0x1bbc0a04f419d5a 0x394a0a0c0cd0d76 0x104c28f46bb8cea) (w 0x196434944138a42 0x178c4b546ef863e 0xc344b74f4392d2 0x643b24f4591da)) (q (w 0x1a423b2c015001e 0x3d261928f478b76 0x5400780190ec1 0x22a44a089fa9e97) (w 0x14e44c549fb930e 0x36ec1e84f4d9372 0x3d463f7869e9e9f 0x2f027a9cd8b0689))) (q (q (w 0x1a427aac3d10bf6 0x87c6074f578cb2 0x3d6629d884c981f 0x2e7a7adc6010689) (w 0x1ee460b4f5d8a76 0x9545f447b9843e 0x5e2108c2111ebf 0x3bc43ca4f61824e)) (q (w 0x3d8e0468ec49de3 0x30aa7b2c08d1b01 0x2d1a7b3c4110252 0x201a7b4c7dd0032) (w 0x3a0a766c8791d9a 0xdcc7414f6b855a 0x296c6c04f6d86ea 0x16ec7b64f6f8a76)))) (q (w 0xdd41b98e789ee3 0x3dd60f98e6c9ee7 0x2d1a74dce9b110d 0x35fc4c84f778fba) (w 0x246c4db89c510ca 0x1ef3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,1188999232510689289),(18,2535548817783202240660741470543901),(23,127242025229758921382625287),(28,15167774855),(37,14362820694),(40,240187873598638336204790276113),(44,1139547611231649980),(55,76472122120488911333630093),(56,68917073743777162006716566),(57,9334975834338937225364),(66,122406174417886809864421391),(75,114363102011527),(82,7637740263321761865758),(85,927837191354318991),(86,8707921672962785788108),(93,8154384215269987958920),(101,155186539079191546771280519075977541050402),(104,127242468005662085500534803),(106,133606434652190),(113,1139543212648169648),(115,9003002017000365203609),(120,10551929466763308425241),(121,711652309847171095),(140,1094498417932353582),(145,123615100178952994481725446),(146,37783101309056312685486140),(156,117570471193471488694116358),(160,1683603422718953213516427619811334),(161,716158662817660982),(162,37783101309046965024546833),(184,116010960453811),(194,139104932528309),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(231,14905419600110310195234),(232,873791246241448070),(233,873793445264703622),(234,873797843311214726),(241,107214464712872),(244,963857191877132311),(245,1324087979945549830),(249,95668787273862),(254,1621361843598065703),(257,16616688727486171559200521059907477510),(264,1049464069583937707),(266,16712106153),(274,10994520702001000833034),(275,10588723865274370416666),(276,10994736881380184383498),(279,1292559484488859662),(282,8892398125847945052354),(285,837765199746654346),(286,1053937981860438154),(293,616566985757479882396976824496),(297,1032515439619671655611617468447),(316,11879637135),(322,4612231007314721120316),(324,581900735574761486513669161099),(344,14020088509750865256508),(349,63145348290970494991996903881989120026),(351,11585118260682304167978),(353,117570471175457090184601610),(354,76473745668177670893486237),(356,11289920813158069854226),(360,102266662445202),(361,9335174031210683482198),(368,25942769225122153660684405521167855167062856146970),(371,517249969341432039186687935647780430217282),(372,128150416794022560659816468),(374,1139544860908757171),(378,1121523863249158325),(385,104576031414278396255363103),(391,1116998270905163831),(395,96718677800186443045756969),(400,139104932995265),(404,136352328261784),(405,1441187618644942865),(407,109411771653769707727052827),(415,9298244509318241714379),(418,136905372827856),(434,963856641651556376),(436,851283145185796150),(438,11806461178466844139537),(464,136905573769368),(477,2434178864865653355518960026845218),(478,64983932250385469116473423),(490,16617114724944771795730637837180223498),(491,1292601819780579388),(492,1468220762355195910),(495,936862535436583047),(498,139104933011691),(500,118211392749703),(503,963883583378350214),(521,57491443542417847953778846112267059206),(522,111234457600773036735569960),(523,12175328513094859710491),(524,12175328519691929477130),(527,68916594069877852527411339),(535,1053962173398221003),(536,981897982156300426),(537,1053955576194228362),(538,1053962173263995018),(543,2329486767356351424437063343924869841002446768916767563810),(544,132506990485670),(550,136904768766139),(555,1135039063398908045),(582,13356510121307851415599),(583,1878135743177261116),(601,8892357580805304344770),(603,124256492257385),(605,12470512451469814947858),(614,981902380739747986),(615,1089992620221554834),(616,1089990970819895442),(617,1089990970954113170),(622,11584825526706189361181),(627,1121530463943221474),(632,3579060207453001211918),(644,12322934001327489499150),(650,2434136767347830231678982132613144),(654,29319845736436971480891418),(661,579422437386256546727319519370),(680,1139544312226996437),(694,1135030266232520860),(695,3023201),(702,309519165923789313520106602544),(706,23757471843),(708,16242262243),(723,9187523508080150626478),(727,13577348635934797078569),(728,1621361843598065704),(736,1117024664621220008),(749,8670987641972487217325),(760,2271899778577775247328590166507564),(761,2515288693821595332952751874785324),(767,16712106225),(770,616566985757421325704538464401),(772,129206173704365),(773,76171219020335037466517712),(774,1135039063399170220),(791,9187577552374989422786),(794,940939013525403965817992208413),(796,4612203982417885093917),(799,1121529913650340019),(807,309521584144376938896866738210),(808,124258706907271),(809,13724918087124272185396),(819,594282855829303453448687550645),(820,1135041812513841332),(821,1135043461982617780),(828,1837534626315943990),(836,7708187196958688130282974519984208),(837,124523824041332732282282032),(850,2535581007247792759327058047754287),(857,626471413208890032881357258924),(858,14351864145614343323654),(859,12987052816778924785689),(860,14499438098204019736582),(861,129203219914782),(862,14315123789751604543522),(863,14942159955973048975366),(864,15089733908562725388294),(865,15089887040847405711394),(866,37781330205429361757511722),(867,3023169),(868,1932180594616926288),(869,3547451),(870,37782916774058281973399612),(871,14499591230488700059682),(874,2203913),(875,3350793),(877,16644276252),(878,3318029),(879,3350797),(880,3481873),(881,3514641),(882,3547409),(883,14647165183078376472610),(885,3449113),(886,3547417),(887,136905506594969),(889,3416349),(890,1139544311153205436),(891,3547421),(892,3023135),(896,3514655),(897,3547423),(898,14794739135668052885538),(899,14499591248083033849922),(900,1765477032278016054),(901,3187015),(902,3186983),(903,990912324880752787),(904,3219811),(907,3350823),(909,76473561128674390548431036),(910,3350827),(911,14647165200672710262850),(912,1445681871819456550),(914,3481903),(916,34155991687194967395319822),(917,3186995),(919,36272091640008663909163026),(920,8892357580805304238225),(921,37782510941179011878084630),(922,37783101295536166142435376),(923,11585037196439035723823),(925,1288072926217846801),(926,75263528409816103434190934),(929,1878131345130750012),(930,8892294512816187121750),(931,3350845),(932,5829869268256850755614),(938,4169432579004432842800),(939,1288059732078313497),(940,13578388967448719925321),(941,963854442628300828),(942,14942313105852063088706),(943,1089996466230231208),(944,1080944184179867760),(945,15052993570294320398402),(946,8412526040113757782044),(949,454634856505781752285016908601761049657410),(951,1116972981198831736),(953,3023183),(955,3481935),(956,3514703),(958,264946674421302474197661204497),(959,282280555275775397087943393298),(961,1053941280395296874),(963,2892119),(964,132504641470609),(965,130307833077937),(966,1562817794536857656),(967,2842911),(969,14430126287),(971,76171071410338254386724999),(975,8560307181378587918530),(976,711652314142883979),(978,1085485721589465289),(979,950357939344203914),(982,36271648783038509220282407),(986,3383659),(987,3416427),(988,264948790484262715057731133471),(991,13614057440757258764296),(992,9039931538342447481026),(993,2842959),(997,202866405605456),(998,76473745650166568704188588),(1002,297140974714950986839901093940),(1003,963137300016940955029874106391),(1004,11585118278274758623261),(1005,37783211994004011390222362),(1006,1026919683100868776),(1007,1441187618846343197),(1008,1085489020191482032),(1009,114363102478351),(1011,4612208489316651565116),(1012,4169450593402942357552),(1016,1292583126337929242),(1020,190767348006926),(1021,139104933011657),(1026,133605831188693),(1040,684627416971264024),(1058,133605831123122),(1059,4169432588352093806640),(1064,2951834876848101343246),(1077,8634058129426297249996),(1078,2434178864865468816020628893401122),(1095,1121529913046376658),(1096,11806425149669825175577),(1098,80273610948662),(1100,837749804301860922),(1102,864771402066083904),(1103,8634058125577939419334),(1105,927840490828922958),(1107,963869287847886934),(1109,981864992377716826),(1110,1008886590141939808),(1111,64080595611984007657504902),(1113,9335151511563212128460),(1115,626471413208890032881827225804),(1117,9298244509318241714380),(1119,123617277192009961460531234),(1121,1134987379708313724),(1123,2951834874649078087697),(1124,127558517186767),(1126,1139544311153000629),(1128,10551947481162623344671),(1130,1094492920844198035),(1131,309517351944682982885281710094),(1132,136904768495785),(1133,5111783787106199801156788100366530),(1134,1121529913046393045),(1137,1094495670428213395),(1157,15385071005063971299375),(1187,68917073748282960456048834),(1188,4612172457219889520669),(1190,136905507086549),(1209,5050849892214484884636833319084048),(1210,109411771653779054783848495),(1215,11142189240628413808657),(1216,9298276025712023183453),(1226,1008905284121591904),(1251,133605361377478),(1252,8264925050529462878257),(1253,1630427866926506058),(1254,8855301942176215605295),(1255,12322934001327489499206),(1256,113813011112078),(1257,14430126151),(1258,11142049619144025038865),(1259,3383583),(1260,2629919),(1261,15569838119),(1262,157784281153584),(1263,1288079525166702614),(1264,3547457),(1265,157784281120816),(1266,8264979067335235330075),(1267,133606435258566),(1268,3383599),(1269,3579082731498988888090),(1270,34155733486838173420216342),(1271,3579064711049407283214),(1272,157786428866640),(1273,3383611),(1274,1589803657770385434),(1275,8855148803293056737310),(1276,139104933011640),(1277,539769061058762446553242501160),(1278,3579064711049407315990),(1279,1058466873409683663),(1280,15839617219),(1281,74962367014719950161510598),(1282,15704465514),(1283,1094495670428688586),(1284,118211460325511),(1285,202864257859632),(1286,8412670175645416308881),(1287,309519165923712734181814820878),(1288,1441214007528063023),(1289,8855419025868775497821),(1290,132505044066449),(1291,136355548889175),(1292,136354475982944),(1293,1585329197751664657),(1294,118210788794503),(1295,1288079525166702606),(1296,4169450602750334599185),(1297,2031703),(1298,2031830),(1299,11142315338119512449038),(1300,8965991420966902775942),(1301,282280554095039643588122443794),(1302,1771099121151404851217),(1303,133605092409491),(1304,166578092195854),(1305,1288059732078305294),(1306,102266997989522),(1307,2629947),(1308,176473696845838),(1309,4611978784842518511658),(1310,1139543212648366288),(1311,2398328957552807952398),(1312,1771099121151404851214),(1313,1139547611231568050),(1314,2398346971950243561486),(1315,3121505),(1316,4612172460518827057181),(1317,12952387614),(1318,963850593868234838),(1319,128108205932745),(1320,3514721),(1321,34155733486838174628380719),(1322,176478126571600),(1323,29319845686888028321480733),(1324,24181431311148993462222862),(1325,157786428899408),(1326,3121473),(1327,4612122915974116933661),(1328,707150362641645626),(1329,3383643),(1330,2892123),(1331,2398346971400487747601),(1332,3416379),(1333,2580767),(1334,3121499),(1335,118211460325578),(1336,9335079445721964413122),(1337,1139536612692541596),(1338,8412728724089973891266),(1339,878304192523108507),(1340,14765744323),(1341,1414228693312036890),(1342,7600761188634916823101),(1343,16644685902),(1344,12885614656),(1345,14362869824),(1346,14362591262),(1347,3547439),(1348,16913186940),(1349,9335079443522806939842),(1350,9150301215920327696438),(1351,3416445),(1352,1117015865775882297),(1353,14315123807345938333762),(1354,16980418748),(1355,16644292638),(1356,16309330098),(1357,14430003350),(1358,3579064711052628901902),(1359,136352327270455),(1360,16644571200),(1361,136354475016247),(1362,16644833376),(1363,15033172055),(1364,1013416029231235096),(1365,1715924790516842576),(1366,1139547611231699122),(1367,133606502391978),(1368,2398346971951317434382),(1369,3383631),(1370,4169401058206027431950),(1371,3416411),(1372,139104933011688),(1373,2744607),(1374,1080959577744744497),(1375,1121524414682103894),(1376,1139543210634641553),(1377,132504440135849),(1378,136905372442797),(1379,104576695564619044209549341),(1380,62871780463815627174445190),(1381,990912328639307915),(1382,1134992872366907451),(1383,8929061886975671803965),(1384,792729752825872427),(1385,2398328957551734079502),(1386,1121529914053189806),(1387,16309330130),(1388,15680295474736128606282),(1389,132505111175335),(1390,3481969),(1391,1135030266030686301),(1392,1139539913106604205),(1393,116009685147786),(1394,1080987070167130256),(1395,114363101986951),(1396,94905289007684416478355482),(1397,130306826453197),(1398,7084382987553988771984),(1399,4612208495362153349176),(1400,3121515),(1401,1135037413930442924),(1402,136904834940982),(1403,2398346977999235465242),(1404,8892357587952331268290),(1405,2028404384168011861222355525255174),(1406,2170465435547780508135207559380998),(1407,940931152814725640233459130428),(1408,11142315338119445266446),(1409,2398346971951317467150),(1410,37783101309053563100954672),(1411,936862532081139847),(1412,13577312602188029632529),(1413,136355683434520),(1414,2398346977998698528794),(1415,2398346977999235399706),(1416,9150639005139001606187),(1417,1085495067505270953),(1418,14020088509750529450013),(1419,309519165923766777377276010522),(1420,14020088509751603503133),(1421,129207784136843),(1422,1058466322848465038),(1423,129207784038539),(1424,1080977169931051089),(1425,1139543212648317098),(1426,1139544862318485724),(1427,1094495670428459155),(1428,3481963),(1429,139104060407989),(1430,3579078226246335963158),(1431,1080987619922919581),(1432,139102985756733),(1433,132506990543049),(1434,132506722107501),(1435,14698438810),(1436,136902486597798),(1437,132506252443855),(1438,103916332540050),(1439,106393515834313753963986961),(1440,1292595222710714416),(1441,1080943079768596527),(1442,14020088508102268911676),(1443,8966135553199758000274),(1444,118211393167510),(1445,1094495120404332698),(1446,13577366650333239574576),(1447,118211393175694),(1448,68916704772862492213305538),(1449,8412728729038447247554),(1450,7084252354570109820987),(1451,132506990420137),(1452,8855301946026721869968),(1453,9335146994218279608473),(1454,8412710711340396249223),(1455,9298280542513038762185),(1456,1121528812259319953),(1457,927828388281180175),(1458,16710967353),(1459,15101173963),(1460,1085491219147604166),(1461,1135044011537268948),(1462,139104060407869),(1463,133605361377430),(1464,1139539913039519931),(1465,4169432588351825379376),(1466,1094498968963555482),(1467,1058466322915647686),(1468,648548036309671951),(1469,783705503623798799),(1470,18112759891526742782501742838389424141),(1471,136349642924089),(1472,120410617782426),(1473,26296350451642499535708185),(1474,3394610777814538117142),(1475,37781330205426611837419534),(1476,14027399334),(1477,134156727967954),(1478,1292566082363932698),(1479,139104597278893),(1480,8634067138824709456076),(1481,1441220604597829661),(1482,75264524164657480039145501),(1483,1026942225236975816),(1484,13356005721448725102666),(1485,136905372598448),(1486,1585320401323089943),(1487,104576031414278396255133725),(1488,7600923311624432263215),(1489,32342381650910976496230442),(1490,3579064711049407315982),(1491,1288061931101593622),(1492,564565645462391544464620978314),(1493,9003105606939157643476),(1494,12765709902292852490266),(1495,133597307232307),(1496,114363102093451),(1497,3579082731499056414794),(1498,3579082731499056414746),(1499,8929215044004330725581),(1500,1139539913509396685),(1501,15975812724019299606550),(1502,3579064711052628934726),(1503,13577312604388730871887),(1504,71335294353922738880110792),(1505,1585333595798102089),(1506,1053937981860438159),(1507,111225787599529900205940815),(1508,14429577351),(1509,1094495120404373705),(1510,34156139369260889183813712),(1511,8966176093292985958600),(1512,864792845361676439),(1513,309517654212968340240143417392),(1514,127557241716871),(1515,14430101651),(1516,75262421235841874316984368),(1517,73450914385104509913620614),(1518,16711491737),(1519,175933739245628),(1520,4612122915974116999197),(1521,14430126215),(1522,113813011087441),(1523,1058466322915647623),(1524,1026919682631098536),(1525,1085491219147604103),(1526,1508768004824694864),(1527,8412728728488221728962),(1528,1032515441575152628765896966170),(1529,76171477315286114105671726),(1530,1585329197751697487),(1531,111225344855148633803726895),(1532,190771777732688),(1533,4612208495364301094992),(1534,139104932503705),(1535,4169450606599229603919),(1536,76171514199766513722564816),(1537,15906644173),(1538,1139547611231781084),(1539,134156726722611),(1540,12765561280206010277917),(1541,16711958697),(1542,14020088512500382638172),(1543,94904624852840169098043423),(1544,73450951463258936370118850),(1545,13288415271),(1546,7047012391),(1547,12765561280205473407007),(1548,1058466873409683661),(1549,9298276039463033012434),(1550,2951834876848101343249),(1551,1585320400987488281),(1552,3579082725451138416654),(1553,3579082724901046706193),(1554,7489814993672769626129),(1555,3514715),(1556,986403780672577675),(1557,4169319985712931749905),(1558,16712106177),(1559,193528878342224),(1560,1139544312227045589),(1561,129758144512075),(1562,37783101309053012942479389),(1563,1094498419207758029),(1564,238048629981240),(1565,4612208486017445355549),(1566,309519165923766794971811274812),(1567,133055739748507),(1568,37782510941183410327478320),(1569,16644694215),(1570,3394610782210705539094),(1571,60147454136610015368790030),(1572,2398346976348290105366),(1573,1139544860908806301),(1574,9298240006267967611082),(1575,9298253519816232632522),(1576,76171182131347190535807180),(1577,14430027799),(1578,873790146729861258),(1579,8670960626971927077021),(1580,136904365957321),(1581,97318457368710),(1582,13577366650333239771216),(1583,5132066196407620016681475903127746),(1584,120960977551387),(1585,1022604971449958754996294475818),(1586,626472924218563573681246240962),(1587,14429634643),(1588,12765709898993713274909),(1589,1139543212648267957),(1590,118211594018951),(1591,1062978719844114637),(1592,12765628834750780817487),(1593,100957333602311148436799560),(1594,118211594150041),(1595,9335079443521531822237),(1596,8744783628215627874498),(1597,2744641),(1598,837768498281513018),(1599,10588723862524785729550),(1600,14429085767),(1601,1139531665762648237),(1602,1089990971021230278),(1603,132506319397062),(1604,132506319511753),(1605,1558361475721682970),(1606,136904366022857),(1607,14430052502),(1608,1094507216374522057),(1609,1085495067505336465),(1610,132506990485703),(1611,132506990485680),(1612,118210788843673),(1613,76171477315286115313942738),(1614,4612231007314788229180),(1615,133606502392010),(1616,1139544311555875029),(1617,127557778874534),(1618,1139544311555596466),(1619,8296332496021207130562548075782162),(1620,1121529911972421813),(1621,1085496717980950733),(1622,27808651491857247890653210),(1623,1589839395187032124),(1624,1585329197751664719),(1625,297137347420929252496962289698),(1626,14430126281),(1627,130868618297737561342353422),(1628,851282595832750218),(1629,76472970801338835457859778),(1630,1058466873409224843),(1631,73450582456301171074187318),(1632,15168250022),(1633,23878683266346477934526481),(1634,29319808829428677921341469),(1635,1585335794821431325),(1636,14429634695),(1637,3579082725447916797974),(1638,8670987639222433071242),(1639,777500098112323837167787278395),(1640,1117024664621293736),(1641,75264598474123358590607554),(1642,160948829608218260238466424846),(1643,1089990971021205705),(1644,133055538454729),(1645,9298244509317973418185),(1646,120960977158219),(1647,106397794988025603334725646),(1648,175934276116540),(1649,68916926165314924583600285),(1650,8412710713539151020189),(1651,2150183021712667094620374800023562),(1652,14429708423),(1653,127558516850856),(1654,1139544862318362829),(1655,8412701700842472407194),(1656,1441220604597829685),(1657,136904768766126),(1658,1085496717980852429),(1659,34156139369243294581522479),(1660,8892357563211104788625),(1661,9298280542513307353309),(1662,9298280542513911333085),(1663,1135044011537342665),(1664,596758131887771846590951170242),(1665,136903493353653),(1666,136904768495769),(1667,136905372745902),(1668,5801442612927300169785577878724622),(1669,1441220604597854264),(1670,1819520227202367528),(1671,133606435012778),(1672,1441187618846277661),(1673,1441220604597854256),(1674,9187523508080150651054),(1675,13288415331),(1676,616531922665432936812076728399),(1677,1139540462862180509),(1678,1139539913106366621),(1679,1139547611097555113),(1680,7084346957107501006992),(1681,37782510941179012280967216),(1682,11621863147636018077725),(1683,932356186828841099),(1684,75260244465994681788629072),(1685,1121529913650372809),(1686,8302030241391251529782),(1687,14020088505352482938909),(1688,1589821252104175642),(1689,1562811199614845007),(1690,75264524164657480039145531),(1691,9039931532844889342146),(1692,7489814993673575350352),(1693,4612208486566060326968),(1694,1121529913650512046),(1695,626472924476854024459007885506),(1696,1139544861915447469),(1697,15369650290),(1698,1103511116020621519),(1699,1089990971021189321),(1700,981843547941068854),(1701,68916852301775236653883546),(1702,936862535503929483),(1703,1058470171206344843),(1704,114363102478537),(1705,8265136760399987286172),(1706,123616834470152191827386402),(1707,1288077325875011598),(1708,282280554205729115229634494482),(1709,123615100291544634567647238),(1710,14020966716625669070901),(1711,117269494144196338226946082),(1712,4611978784841981575194),(1713,122407096840658888262115334),(1714,8412728729037172129949),(1715,8412728721890346549405),(1716,2914878330610391531537),(1717,122105197422654854925770786),(1718,98967590600758),(1719,5111523776171343925250159546908719),(1720,932356186829086859),(1721,123705594740790),(1722,120960977551507),(1723,127558516859049),(1724,70730204160228680669446282),(1725,139102986313901),(1726,1121529913046163637),(1727,94905289007702009469853725),(1728,1288079523287638030),(1729,8412670174545703395522),(1730,76472970792326687394119834),(1731,968382784556294282),(1732,1135037413930401963),(1733,8265082710607321956496),(1734,873796744135131270),(1735,1094498968695120058),(1736,1094498968359354514),(1737,14020088509751536091181),(1738,1094498968963571890),(1739,1094498968963571893),(1740,16616688737389691836617105506075492358),(1741,8966135553749580988562),(1742,124258102919302),(1743,1116971876787626000),(1744,1017931726776025222),(1745,124259244040358),(1746,68916852324294334302339214),(1747,8412683688093364576450),(1748,1017931727178678406),(1749,76473561110659443088392348),(1750,6862837375892594237487),(1751,15369691343),(1752,14430101654),(1753,1062978719373934731),(1754,127557778923686),(1755,136905372745894),(1756,1139547611231772898),(1757,129207784546474),(1758,4169319983513908494353),(1759,927828394320977935),(1760,34156139337732942140547119),(1761,34154552733070276163715086),(1762,8264843975289668640829),(1763,911186135677808726171221499951),(1764,19647110851798349423779854),(1765,1085496717980573866),(1766,14631485530),(1767,1661890389269217327),(1768,7600923336362504347663),(1769,163425616307353245215308726278),(1770,106113140523062),(1771,9298276039463032750258),(1772,1562793056464879630),(1773,9298280541963685331113),(1774,810742502202261534),(1775,1661872248267030542),(1776,864790096045736000),(1777,9298244509318241452204),(1778,1017931177355690118),(1779,133606434980006),(1780,133606435258534),(1781,995415378779332754),(1782,1139539913509134509),(1783,104576695564622343550132250),(1784,9298140877039728304144),(1785,9150566928848098377817),(1786,72846340947976033335263408),(1787,8264979100320718872634),(1788,1860030631871332366),(1789,1139543212648366256),(1790,34155991763780352464134191),(1791,12322906976431257542726),(1792,12322906976431257542670),(1793,8634062630277010899082),(1794,136905573851303),(1795,1139547611231781052),(1796,9335151511563211866284),(1797,8633787863964255625246),(1798,1135028616763613340),(1799,968389379210018962),(1800,8412728724089973784721),(1801,1080981022584717456),(1802,76473265980763713637466300),(1803,1058466873409249419),(1804,8265100726655300206736),(1805,1094498969366208720),(1806,136905372827824),(1807,128108340109522),(1808,7490215850328657715346),(1809,1139547610761617589),(1810,10604142622),(1811,16241639454),(1812,8892357587952868163778),(1813,9335174027362191507637),(1814,10603913246),(1815,9187577554575019221164),(1816,8043492043707663343646),(1817,12765628834750780792858),(1818,9298140884736309698590),(1819,990912328639144093),(1820,1139544860908757149),(1821,136905574211819),(1822,11843057419692470886414),(1823,13355929156955920621615),(1824,9298239962829606625341),(1825,139104060145757),(1826,9298212923638247186507),(1827,8892199937224012447774),(1828,136904365695145),(1829,8117274542246028476477),(1830,132506788806686),(1831,8892344068353730928655),(1832,127558516957352),(1833,129203220398110),(1834,8634058125027780444298),(1835,837756402579759239),(1836,1080977166776803382),(1837,129758144315435),(1838,1058460825156141226),(1839,8855419025868774957083),(1840,9298086833846011830353),(1841,37782916841612276182507549),(1842,8671001163217602461900),(1843,16175112368),(1844,1012654900665982928595003260938),(1845,13356005721448725102634),(1846,1117024664151195814),(1847,869281595943796752),(1848,8707921672960638042284),(1849,8966180598540001484974),(1850,8265069165717538734161),(1851,9298240006267967209642),(1852,1116991675178483832),(1853,12765628834200420999194),(1854,13355924648408021327914),(1855,37783211917454912755327005),(1856,15237492540077366697998),(1857,124806650757288),(1858,564559297457987292910505246854),(1859,8929151952371149840465),(1860,9150566931049000927325),(1861,1715933586945441871),(1862,1099011914909573335),(1863,133605361377415),(1864,990912328102273181),(1865,1058466323049701515),(1866,13577853039091116277777),(1867,139104932765880),(1868,136349105971216),(1869,8855148803289835233310),(1870,15200680128819680116784),(1871,86869069873182),(1872,16644784218),(1873,16913465468),(1874,16712081592),(1875,981870484633411611),(1876,10552519480646496935950),(1877,32342160285471891861512206),(1878,8265123242997524987979),(1879,98967590600819),(1880,1053944571010342955),(1881,32342160285471893740576790),(1882,1121528813534429352),(1883,1121528813534380079),(1884,8929151935873978343439),(1885,14630674522),(1886,963853886832238615),(1887,15033327712),(1888,27505239328232134907518993),(1889,2031858),(1890,32342344752912628957028366),(1891,711654509138894875),(1892,6862891406993494630427),(1893,117657944973335),(1894,708163967980767366316370124847),(1895,32342123247851515010080785),(1896,1900739),(1897,8966167083895043580058),(1898,1094495120404390089),(1899,12322780866295170981919),(1900,10551803352778528759833),(1901,7933045814281496510598),(1902,1139544311555645621),(1903,1441214007528095791),(1904,1441187618913443865),(1905,16711688361),(1906,9187311814154826997899),(1907,2914801762269296582678),(1908,1288072927291629590),(1909,2398328957001978265617),(1910,16242098231),(1911,2040037),(1912,1562799100557238286),(1913,102266662445195),(1914,118211594313875),(1915,1288055334031802385),(1916,7895918079570966880271),(1917,122408351372412926619615298),(1918,4169450606597081858096),(1919,3579082731498989117471),(1920,123315045737123898500644930),(1921,1058470171944239243),(1922,50180385215554181418736295569766285346),(1923,7896048723000072126550),(1924,118479157797546218477649944),(1925,86744375574962615928217629),(1926,12987070839973862924305),(1927,212947450041573385342862573574),(1928,8043708243427744768027),(1929,8597047526795563597968),(1930,1044959370243588263),(1931,136905574195384),(1932,1121529913650045097),(1933,9150287675434363215959),(1934,11584825526706659303450),(1935,136905507086517),(1936,1855545175393927247),(1937,626470506366924345523415040176),(1938,3579078225698459213853),(1939,96723363809133160428929071),(1940,136905506693301),(1941,1292568831210217497),(1942,2398346975798534291481),(1943,12765583798204147130397),(1944,20771215915288153484462613428554760226),(1945,1103507265045233832),(1946,9298275991627162460221),(1947,8707655931444491026493),(1948,837719562094108699),(1949,4612122917624860860447),(1950,2914842299064660647967),(1951,118477903405421912725274630),(1952,8634085152673193787467),(1953,8855491110951476633678),(1954,1117005962520567865),(1955,136905573728425),(1956,136905573605529),(1957,8855464075063215849584),(1958,9298212975316300472413),(1959,71032804635587153011163306),(1960,1945623766286172220),(1961,616566986052623280678301663376),(1962,626468692683038006252437831874),(1963,1121529913448792245),(1964,7084252339178893434944),(1965,1139547611097333965),(1966,104576031436796394391986205),(1967,1026919682966642856),(1968,1288061931101593614),(1969,32342344752912630030786589),(1970,10551947481161817907229),(1971,34156102417216046910119953),(1972,601707776203323071159241900200),(1973,8892353066758370107560),(1974,1139535513248047272),(1975,3579078221848289452046),(1976,9335174025712588300477),(1977,9335169500120178032760),(1978,9150666048726998777990),(1979,4929190102657622598936509646438546),(1980,6369300612288459218998474782474287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574720,get4 s2574720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2194445812715d1 0x26d27bdc91b138a 0x283a7bec917043e 0x258c4068e750106) (w 0x3bc67788ac69eff 0x3e06484808d10e1 0x21c44468a0f110d 0x36b66d689169f07)) (q (w 0x21ba3a1c7430c4d 0x19c448d46bb8d76 0x27aa7c3c8e51f0b 0x27ae78d8eff1d92) (w 0x3c6e47d86711379 0x3dde00c8e831eed 0x6400a800f1155 0x3d2e4d38f4a9f13))) (q (q (w 0x3e2e416851312dd 0x3e364c8813d1235 0x246a7c4c9891f11 0x144c3f94f8f8a26) (w 0x15e47c5847d1032 0x1b946844f918aee 0x6244004d098e06 0x20fc28989c49f27)) (q (w 0x3e3e7c788269f2b 0x25c27cbc54710c9 0x5ea7ccc8530a8e 0x14e47304f9b80fe) (w 0x21827cec57b0aee 0x3e527cfc9bf0a8e 0x27127cacf910a72 0x3e547ce4f979f2e)))) (q (q (q (w 0x202477b887a9f2b 0x219c7b289709def 0x3e767a189709ecb 0x1a8250bca1712f9) (w 0x38ca7d0c9711e86 0x2ab27d1c1790f1e 0x14e44f64fa58fba 0x264c6f98b3e9f4f)) (q (w 0x2cfe7c88f951be2 0x37ce48e813d1325 0x1ffa7c8c44f0ad1 0x5dc03f880b027a) (w 0x2c5c4294fa982f6 0x3dee7bd89b69f57 0x3eb64b6847d102d 0x3b364848ecd12c1))) (q (q (w 0x26e255ac08d1569 0x349a7d7c91d043e 0x11ec4f74d278856 0x1c0c77449ef811a) (w 0x1e6423e8df89f63 0x1e4c2728c849bf3 0x8e42ef4fb387ce 0x78c0078e849f6b)) (q (w 0x4f44b041e3802a 0x5ec0bb808d1f02 0xdd61ba8d409d0b 0x24326a0c3e118a5) (w 0x16dc6f14df79bee 0x3ee60eb82b31f6f 0x3aa442581291219 0x19b441e4fbb82f2))))) (q (q (q (q (w 0x27ae4f589909f7b 0x3efe5d389df10ad 0x9b27e0c1c10bbd 0x21743b24a319462) (w 0x20e4285897c8ecb 0x1fd4245886090bb 0x3f165a2898c9f87 0x1f62524c5e31491)) (q (w 0x20c4b74d259a4a 0x3ae440b4fc79032 0x115e13184569d73 0x2732052c0a70149) (w 0x165476940a784ce 0x336e1e48cda939b 0x2892680c3cd1a01 0x156c45b42d385a6))) (q (q (w 0xf261e48b5e916f 0x17c22c6c58d1965 0x6f432745f18b1e 0x92e1e3824a837b) (w 0x352a2f9c58f0be5 0x72c20a464f966e 0x18160ef8604882b 0x22da1e0c3c11a01)) (q (w 0x16440de48b78cb6 0x2d7e1a88bd2837b 0x1812125c3bf0495 0x11f422f43bf855e) (w 0x2f4e1e38e188c0b 0x1022659c25917d1 0x178c4cb4d0187a6 0x3df414788129a97)))) (q (q (q (w 0x4cc4334e19843e 0x243429e884a9da7 0x219c03f8d809f93 0x3f2e446881b1326) (w 0x2c5a507c47f141d 0x1c0c7544b178266 0x3f3e29c85769f9b 0x26627e6cfcd0fdd)) (q (w 0xf4c6294fd19392 0xccc6038c0898a7 0x283a603c9f314c6 0x11fc7c14a0f851e) (w 0x221474d87f710f2 0xd6426e4fd39b7e 0x21f429e8b169fab 0x221c43888851082))) (q (q (w 0x36f60938dbc962f 0xf427e9cfd3110d 0x6b440c4cb5996a 0x3f664028c1a9faf) (w 0x28ac389800303d5 0x38fa001c1bb0d9e 0x7dc001858b0b1e 0xcd4138824905b2)) (q (w 0x6ee10f8a27181e 0x1bfc53487b70e4a 0x303a124c13d0df6 0x1f7432242d9857a) (w 0xdd43568e830b2e 0x162e29d899086eb 0x14ec5fa8a651c65 0x3a9c43e4fdb8266)))))) (q (q (q (q (q (w 0x4cc7194fdd9d8e 0x23412488d09fbf 0x3f860e08e768493 0x35d27f1c4e90c8d) (w 0x11ec6ff4fe5884e 0x1c8639083969fcf 0x1e8c34289e11421 0x2dce146857b16e6)) (q (w 0x1a0c3438dcf0c31 0x63c4164fe9851a 0x3c0e11b8f029fd7 0x249a7f6c4bf0c8d) (w 0x66c40c4f599eb2 0x1f0e3e18dfe9fdf 0x375a6a6c0651a99 0x7040ea81c31646))) (q (q (w 0x102c5f24ff1838a 0x1aa63548f2297cb 0xbb2791c19b100d 0xa0468942ed85de) (w 0x3fd625984689fe7 0x3fde49b85471099 0xdf27e0ca791f81 0x3843254ff985e2)) (q (w 0x38cc43c4ffb81be 0x20142b44ffd910a 0x109c6778b769fff 0x3fb632d8feca003) (w 0x13fa801c05f08dd 0x108c2945005897e 0xeb41d78468a00f 0xec41d684fca013)))) (q (q (q (w 0xf261e484b0a017 0x40362ca85970c45 0x403e21181590a5d 0x2f5c6c381c51b45) (w 0x401c5c8501187ce 0x214c7ea8908a00f 0x10b4294501390f2 0x12fc3c950159722)) (q (w 0x4c06c852aa02f 0x406610f85cc8a57 0x7ca079c0f303d1 0x102456d82770066) (w 0xce2da86290b52 0x23940f4c47f0289 0x240447688f90ffa 0x20c507501b91f6))) (q (q (w 0xf2c2608b90941f 0x28be0838a2ea03b 0x39b27f0c1d31fc1 0x2c1280fc1bf03a2) (w 0x7147f05021853a 0x32f60aa8cbc9fc3 0x369a811c35f1689 0x34ea812c9c72016)) (q (w 0x1a5c34783050c9a 0x212457488e4a04f 0x2c2447d502991f2 0x2472815c8ed0ffa) (w 0x212c48a89172046 0x25f48118982a05b 0x376a817c85512f6 0x3ad42d985a50412))))) (q (q (q (q (w 0x19941938696a063 0x40ce2ff8c0b0b66 0x40d632a83a100b1 0x11c281bc4e30f25) (w 0xd7c8105039886a 0x1ff40a288e4a043 0xec400d8d90a077 0x484199503d8766)) (q (w 0x41062c38d90a07f 0x240447d873511c9 0x41162fa80aca087 0x3c6a823c4510bad) (w 0x3ebc3be5049851a 0x26e440d89711326 0x1f0e3e18e328efb 0x412e4868909122a))) (q (q (w 0x264a187c30f11cd 0x41364dc89711c66 0x10ba769ced31325 0x28147bc442f8892) (w 0x1d2c4f489f3144e 0xe467c38acd0722 0xe42502cfc51315 0x28121c8cb7f0516)) (q (w 0x2a3c55b904d0a3e 0x1e040ff87049ef3 0x344c6ae82410b22 0xe5434f84d70976) (w 0x262c46889688f03 0x35843a5821f13ae 0x178c7314fc5872e 0x24bc49189371cc7)))) (q (q (q (w 0x413e498884d124e 0x214c42b8e3310bd 0x29a455b833506b2 0x41467538fbf0df6) (w 0x22144208e63110d 0x1e02731c87d10f2 0x2b3457f4781819e 0x275c3a586fb151e)) (q (w 0x212c094904a95ff 0x26da825c871121a 0x4f428f50538ce2 0x415e040881aa0ab) (w 0xa74077830b1985 0x68c48188270ffe 0x4152661c1a5033e 0x359282cc9df0f1e))) (q (q (w 0x15fc806860b0b6a 0x2046ec8e32a0b7 0x268c408813d0822 0x12b44c489671106) (w 0x2d7a408c47315f2 0x248c416829d0632 0x3d0c4b5880712de 0x37666ef8b4c96bf)) (q (w 0x2cfc5524ddf88fe 0x4176689875314a2 0xe5414087430e99 0x2a841a88b7f20ba) (w 0x41765e98f908e87 0x20c7e386710ff9 0x146c3ca8a87144e 0x414c47c505f8822))))))) (q (q (q (q (q (q (w 0x25847678806a0a7 0x265a767c87912d2 0x1f0a830ceb30e66 0x3fac40347c3827a) (w 0x29441ca8f0d0616 0x3e843f787ed13c2 0x258449188ed06a2 0x28aa7f5c96312d6)) (q (w 0xb5c17d9063818e 0x277c19981ff0526 0x1c0c3658d13072a 0xd447d087ef13c2) (w 0x25ac4b08923027a 0x2d12832c87912ca 0x21fc1a88c1714da 0x26644c289971d5a))) (q (q (w 0xd4465750679252 0x298c7194caf8bc6 0x241548800a0d3 0x21344398d7f0e76) (w 0x35fe76382811a26 0x1cec00482a91015 0x3a9c1a88aff1f8a 0xa0443e8993124e)) (q (w 0x413c4968d6495ff 0x10447638cac9f8b 0x4cc1ac8caca0d7 0x15b2837c41120db) (w 0x11ec2be50718316 0x21b22becc411262 0x22d44d284d70bd6 0x2d1415886a103fe)))) (q (q (q (w 0xac61a88d5d1a16 0x24c45a285e3065d 0x104428d857d0562 0x298c3d189e11c66) (w 0x1e6c54787990f6a 0xd4450242b18aee 0x62440944d7924e 0x11ec555457d853a)) (q (w 0x25c2502c98d09ae 0xc0c4434aaba0ca 0xcbc7194303931a 0xcbe3da8a630822) (w 0x212c8168a6d158d 0x3002620c91d122a 0x29fc832c94d15f2 0x20142b8507392ce))) (q (q (w 0x41d6608858708a6 0x1b6a839c18d20e6 0x414c208821f20da 0x3a8429983890012) (w 0x41967779064a0ef 0x32b283bd07320ee 0x3b4c7d78411159a 0x41dc4dc8993126e)) (q (w 0xe2400490730a66 0x41ce0cc818d065a 0x41ce839818d20e9 0x34ec3a5864d180d) (w 0x3d1283bc3591a16 0x41e683b83051d4a 0x12d427f80e920a1 0x87c3a08c271812))))) (q (q (q (q (w 0x248c1c0800915d2 0x214c788896920f2 0x30264b8896110f2 0x178431384ad1b3d) (w 0x25246bf873b20ee 0x1b6c4f087030d96 0x10447198795152e 0xc3483b50519d8e)) (q (w 0x414442f89b711f2 0x87c835430d9d8e 0x25344088c00a0a3 0x302418690779dde) (w 0x189a186d0730a66 0x20442b88c031afe 0x1c0c3658aa1129a 0x24bc719879513c2))) (q (q (w 0x41cc6048ec7061a 0x29ac754430d8a66 0x35fe753808d15d2 0x15c457f8c030c4d) (w 0xc34750894d1022 0xc3629990731812 0x9c40fb83010005 0x303c0468a2702fa)) (q (w 0x1c0c365885b1082 0x41b41aa8357150e 0x38cc10f90510f2a 0x18b48298ec70822) (w 0x242998c0920ee 0xe839830d0702 0x21f44c58d7f10ad 0xc341c080090006)))) (q (q (q (w 0xe29990731812 0xaa4305859f04fd 0x3a440d8501095a 0x1cec10b800900ee) (w 0x41ac8288a1f1d66 0x1c0c44689b3159a 0x14cc4dc8e330f2a 0x7de0d68fca82fb)) (q (w 0x5f449b83810012 0x3b4c71987950e06 0x302400189b91326 0xe83a90730a66) (w 0x15fc8068c911ac9 0xc362c98e6482fb 0x416a408ca7b17e1 0x15a2001c00302fa))) (q (q (w 0x1d0a0bec3c5078e 0x61c299900d1802 0xc2b6818920ba 0x17345d7851a94f7) (w 0x27cc208821f0e6e 0x15e257fc7b514c6 0x2ebe23e80831bf2 0x189c31182551e25)) (q (w 0x2e5c2b484530bba 0x2fc6806817d09c6 0x2fc2604ca2f2081 0x138c2b4844f0312) (w 0x15b419683891812 0x15b40c58a7b0006 0xa2c3be4a7b8006 0x6241968e611036)))))) (q (q (q (q (q (w 0x24dc001899f0ada 0x1df653d83890012 0x138c2b484531821 0xc196877d1812) (w 0x1df6001856d0316 0x13fc2cd81011b21 0x3fcc5504a7b89fa 0x1e5422989e10c4e)) (q (w 0x12d427190550ad2 0x2a5c3a18a7b0a66 0xc82e832d0a66 0x40343058c010efa) (w 0x3a823a1c00320ba 0x1d0c4c289271a6a 0x25ba3a1c0030a66 0x305a53dc963193a))) (q (q (w 0x393453182531e82 0x2fc6689874b0e9a 0x342a53dc35114f5 0x258c7a282530e9a) (w 0x1f9483489b69813 0x17843508aa5193a 0x30241408627027a 0x182c6008bf1152e)) (q (w 0x2fc61a88533201a 0x4f419986c90e81 0x25343238a97057a 0x113c2b484e309d2) (w 0xd442998bf108e6 0x2642364c0030efa 0x1b244c28c9d1a6a 0x1b26001853306a2)))) (q (q (q (w 0x178434d867f05cd 0x11d423c82a90c4e 0x15e42bb800908e6 0x1c0c3cc87e511a2) (w 0x4f4719879514c6 0x247c4948873125e 0x1b2449589271246 0xc3be862d0a66)) (q (w 0x114c7ff46c98e86 0x20423a1cc110b0e 0x20463a5874d13e6 0x1a4c495c3051a15) (w 0xccc51b8d0a97e3 0xc3a186c89813 0x11f452d873a8d93 0x1f8622787e09923))) (q (q (w 0x3e426fcc5831fb1 0x2a5c730cc01129a 0x1df63be80031106 0x24719878f11a1) (w 0x29fc09e838120a6 0x3b3c0044e658a66 0x3aa614082b7054e 0x3994767ceef1cc1)) (q (w 0x1b2636480030efa 0x1b223bec3810011 0x3a82364c0030e86 0x1b243a189891cc2) (w 0x398475146c98006 0xc3a18e619366 0xd447d040038d92 0x65c5af46c99246))))) (q (q (q (q (w 0x20625afc8790326 0x406c33889b703d2 0x7a61968aa11e36 0x2d7a65acad71969) (w 0x7a6299800303d2 0x13f42ae85611b4d 0x12d436d8da795ae 0x10442f18c3d1292)) (q (w 0x2a8478d835120a6 0x65c0f44e658a66 0x30f425a8cb483d3 0x22142ae856106a2) (w 0x7a4731888710e6 0x7a6001853316be 0x28ac27482d50cd5 0xaf406784b50c8e))) (q (q (w 0xcd41999055043a 0x27843658a63062e 0xd4433887ef0fca 0x25a4491896f0d92) (w 0x18b4299896512d6 0xc0f48e65027a 0xf4c6ff41e99d42 0x12d43f284fd1566)) (q (w 0xc5e23d8c3d168a 0x2d7e5528f1b20a6 0x14cc53d83510a66 0x1a0c5e34a7b9542) (w 0x262c50287eb15ba 0x25844c684d71322 0x14cc0f48a7b130a 0x69436d41e98006)))) (q (q (q (w 0x178c53f84111292 0x7a400190531e36 0x2f345478c0c940b 0x2c8459f8f8b0f36) (w 0x25ac4b781a1033a 0x163253dc9631e86 0xff41008689117a 0x1f942ba8613169a)) (q (w 0x178c19787990f8a 0x414c1aa835708f6 0x2cfe5af8aa51e36 0x29ea5afcb2912e9) (w 0x14cc502856d167e 0x7a675081e90006 0x1b3625a840b0d99 0x1b32502d07503d1))) (q (q (w 0x304465a8c4f0bc2 0x28142ae85610a66 0x2a82366c00303d2 0x418a366c6cd06a2) (w 0x342c68989df03fe 0x7a43668742940b 0x29ee26482d08d9b 0x1b340f481a520e9)) (q (w 0x7a675081e90e86 0x15742b08eef0c5d 0x25ac7d589688c5f 0x21847be906e8d9b) (w 0x344a59fc32d136a 0x20443668b3f051a 0x2bfc3f24bcd86a2 0x3c4442f8861168a)))))))) (q (q (q (q (q (q (q (w 0x3f141a88bcd0266 0x2bfe2998e0d20ea 0x16e41f0863b0b4d 0x15843178d65196a) (w 0xe240048aff0aba 0x169e0f48eef0006 0xbec16d82451409 0x5940b39013066a)) (q (w 0x1bdc3658fbf1726 0x1b2442987ef0e06 0x3b1c731832d12ca 0xbec47c424586a2) (w 0x298c7df8d3b1c66 0x1a7c3f787e50e06 0x20441228bf10c9a 0x398c7638fc506a2))) (q (q (w 0x18b42998e0d20ea 0x9162d381e90006 0x16e41f0863b0b45 0x18bc6b28cb505b7) (w 0x9142ae85a78ac2 0x1632122c1e91dde 0x11e43ea46c987fa 0x1044158851d09b6)) (q (w 0x26644a78647096a 0xaf416e85e90c9a 0xccc350869f168a 0x1e5453186cb0fca) (w 0xcca28ec62d1c66 0x1b2c7bc83350f02 0x291c5fa87a30f36 0x26d44cb86f797ea)))) (q (q (q (w 0x18b4408851d1162 0x1e0623c877e8a3b 0x298c528851b0af2 0x21b23eac74b0ea6) (w 0x342c6898d5d03fe 0x104415884db0faa 0x1a8434f85e90bd6 0x135423a87808bd3)) (q (w 0x294428d85790f03 0x17a43f287ed14c6 0x2694158c4110562 0x17a62768999116a) (w 0x1ed45cc85831b21 0x2d1461e87e5096a 0xcb431684110bd2 0x15f469145e9945e))) (q (q (w 0x17a44da899708f6 0x4fe276851d027e 0x24c449783171251 0x1b2209fcfeb027e) (w 0x2d342ba8bc70402 0xcbc23d87990f8a 0x24c449789290bc6 0xd541ab889b1246)) (q (w 0x19ec09f832f86a2 0x1b2c0638332827f 0x1e5437d89df0562 0x221c181813d04a6) (w 0x24c431688b5134a 0x1bda129c4ed062e 0x24bc442813d1022 0xac631688b1136a))))) (q (q (q (q (w 0x171c5e383d31a2d 0x2acc3da8add1bfe 0x178c23d87e50fd6 0xac2181c411168a) (w 0x4fc8338aab04a6 0x9142b68743065e 0xc316853309da 0x28d209fc1e90cf6)) (q (w 0x3a482c424581b6 0x2d145368e3284a7 0xc5e5288bf48563 0xcbe3268e8b0d3d) (w 0x4fc8388199027d 0x19347e6869e8a3b 0x24366808d185a 0x398c76385330702))) (q (q (w 0x178c5af87908aeb 0xd6459f885f1c66 0x41d476385750d9a 0x2428e80030a66) (w 0x69409f81e90702 0x166c3214575827e 0x11ec4cb457d8d1e 0x3d0c7199061136a)) (q (w 0x3a42be864d0d36 0x415425a84ff09fa 0x287c37d8ab7151e 0x6847e98dbf027a) (w 0x17a619683810012 0x160c36582d90c89 0x104471987b90f2a 0x3bc4f642d9827a)))) (q (q (q (w 0x15b429985e88d93 0x1b3670588868bd3 0xc2ba87430bd1 0x4fe28e81e9027e) (w 0x190c322831d14f5 0x234004451d8d26 0x23c476c88308aeb 0x202c1c481a910fa)) (q (w 0x344c146829d0012 0x1bde2be84fc8bd3 0x17a23dcc4e309d2 0x135c3f789e10e06) (w 0x2634299885720ea 0xc3dc85a7124e 0x169e09f898903d2 0x26143a18e8b09ad))) (q (q (w 0x26344b085330b4e 0x2c5a2d3c13f0006 0x244c581991afe 0x6941c0885720ea) (w 0x4fc4b08003065a 0x178c68c45a78b4e 0x7a429987431316 0x25842d3898508f6)) (q (w 0x4fe001813f131a 0xccc48082f70729 0x41343ca89e10d96 0x14cc83a8ed3159a) (w 0xb6c31741e9827e 0x15846b28cb51d46 0x4fc4d981e90aba 0xb6e5fc8c1683d3)))))) (q (q (q (q (q (w 0x27841cc830b1201 0x20fc40d87a3053a 0x22340c381890af2 0x11ec4dc841105b6) (w 0x1d0c4c9899f12e2 0x24dc29981e90ada 0x7a6001813f137e 0x1e54381819903ed)) (q (w 0x14cc83a8ed3209a 0x4fc0d283810012 0xef44dc41e983d2 0x14cc0f4899f0e86) (w 0x25c400189bf1326 0xaa41c54003827e 0x7a66a58998827f 0x22120fbc3890011))) (q (q (w 0x11ec4c645a798e2 0x10445cc45e992c2 0x2614468887e8f73 0xc6410f8b0e8fab) (w 0x214c4168969069e 0x1fae491896f1e22 0x403428083e114e1 0xd3c6b4481182fe)) (q (w 0x2be4408800290db 0xcb42b18a730ab6 0x1fac0fb48118006 0x3a8482f90529137) (w 0xe2425a8009014e 0x64c0cb889b196a 0x156c2af85331022 0xca408c0030ac6)))) (q (q (q (w 0x416443c489b87c2 0x3acc54b48b192c2 0x22c44c4cea120a6 0xf8425a850101d2) (w 0x157c2998811196a 0x158c5398a710ab6 0x2872408c003065a 0x309c79743e387c6)) (q (w 0x31d419a84b50e82 0x25a43f5834f043e 0x25844918f1110a6 0x3f7c82947eb92c6) (w 0x26ce5318ea10db6 0x28165508d110db5 0x1f8414089b30e96 0x11cc35b4a1d8a66))) (q (q (w 0x18a4432881d10b2 0xe641ca8281069e 0x31d42cd8aa116fe 0x15ac271880509fa) (w 0x26cc3a58799143a 0xe2400487eb0a66 0xe641408e668d6f 0x1e5464489e107a2)) (q (w 0x10445d1851b0b06 0x2a845bf9053043e 0x165467547eb9d42 0x1faa50ec59303b6) (w 0x287463b83e11932 0x14cc65a84b514fe 0x15942b383890012 0x1ade00188110d6e))))) (q (q (q (q (w 0x1b6c8298fdb1549 0xd3c65647eb9e36 0x3fa45b94a6d8266 0x1fae3f58a7e94e7) (w 0x3c6c82983bd1549 0x2aae53f8533077b 0x1ade35b88111d42 0xa046cf8ac10ad5)) (q (w 0x13fc502839509c6 0x32441a780e90e96 0x1b6c55089891366 0x2a947638533152e) (w 0x20440018ea114fe 0x1fac75049898d6e 0x262640889890fd7 0x26ce44d900d18ed))) (q (q (w 0x13fc6c880db0c95 0x104423982da940b 0x14cc54b90531366 0x1adc4c48a7f154a) (w 0x2bfe75080031022 0x259c4588d4118ed 0x41542d348b18a66 0x12d41de88b08b4f)) (q (w 0xc2b38565196a 0x262435b88110a66 0x1e221decea115fe 0x36841e846b78552) (w 0x165c2298ca10712 0x2046608858719d2 0xf8425a82530a01 0xa129c0d5196a)))) (q (q (q (w 0xf42408c3bd1022 0x165c2298ca104a6 0xc2998c110b0e 0x325a129c3bd1022) (w 0x32842b543bd8bea 0x15ae608858708a6 0x354a129c2531d41 0x11ec4434811878a)) (q (w 0xc4c35e48b190f2 0x26262dc8a708627 0x2bfe32a868f1dde 0x14041788103064d) (w 0x2ab47f6859b1b56 0x85434789f9146a 0x1402587ca2f0caa 0x28d4556859b0236))) (q (q (w 0x27e437b84c90362 0x2bfc58786550d1e 0x28d6196800304a6 0x3bbc51a85b918ed) (w 0xc12986550d1e 0x28443638dc684a7 0x29fc16c8a96946b 0x242998ea120a6)) (q (w 0xb6612983830702 0x164c56b8a7b0c89 0x204253dca7103c2 0xe0c1294b0f8332) (w 0x1e0c7628994967f 0x391c6df87651f12 0x1f8415b8ea9055a 0x16641e88a7116ae))))))) (q (q (q (q (q (q (w 0xb6432e86a30cb6 0x94c00183810012 0x2be444d4765967e 0x16643b288110f07) (w 0x1d9600182d90cb6 0xb642cc8a710fd5 0x2c3c3f5c0030eca 0x184422f481184a6)) (q (w 0x87c4ba808d04da 0x3c6c20883810012 0x2ca48298a7f152e 0x1e543c88a870eee) (w 0x12d47508ec70a3e 0x20443f583c5196a 0x196c12985330eca 0x1422308c00305b2))) (q (q (w 0x3c6c20883810aea 0x1ddc5529053152e 0x29fc75085a70f22 0x12d431d818b1912) (w 0x196c1298533196a 0x184463b85670ac6 0xb6616c85990006 0x157c53d859907a1)) (q (w 0xec6ce45758ab6 0x169e1f08cc10a02 0xe042ba86118b0e 0xc12982d9065a) (w 0x15d600182d90ad6 0x7840ed859906e9 0x1d9630883d086eb 0x159c2b2837706ea)))) (q (q (q (w 0xc12983810aea 0x3d8c54b42d985b2 0x2a9482986db14fe 0x159e2d68bbe86eb) (w 0x166c1e884e309f9 0x3db470384530b72 0x3bbc34782150a3a 0xcb412982d90caa)) (q (w 0xa041c940038006 0xb665bf839884a7 0xa1c9c133180d 0x414a001c32d207a) (w 0xe5c094874b20d2 0x147653f86db152e 0xe1c3f082811542 0xc2b88f870a66))) (q (q (w 0x26dc5cf888a8aeb 0x19c4531896f10ca 0x2dfc1cc8d2d0e96 0xa0455087eb8a66) (w 0x3e1c2ba83870fc2 0x15d62b685710006 0x147469686711e69 0x1f8414088119542)) (q (w 0x15c42ba81930a66 0x20c1c845758ada 0x2448489030ffe 0xe460858389070e) (w 0x1d4131825d0c49 0xd0c1a080ab00ce 0xe4463a904b070a 0x166c45d8473095a))))) (q (q (q (q (w 0x13f46c680db07a6 0x20145ae864709fe 0xf3c1e584e309d2 0x383400185330aea) (w 0x1ee203ac56d085e 0x12d43da8c1b0b06 0xd7c8168c3d0fca 0x24744258903122e)) (q (w 0x147212ec909122a 0xa343f54263a092 0xe1c55082631c82 0x3c2c7b242638a66) (w 0x25c443389b9111a 0x46413185708723 0x14cc001825d070a 0x98e03a8e0d0ada))) (q (q (w 0x3a8a28eca7d12e1 0x14cc408457586be 0x64c1c28119014e 0x98c2b88e0d0352) (w 0x15b403a800304ba 0xac478d425d8a66 0x98e53f8ea320a6 0x2a5c13181290db5)) (q (w 0x1ee4578902284c7 0x24744258903122e 0x1b6a2b8c909122a 0xe1c55082630aea) (w 0x20142c185710a66 0xc299807504ba 0x3e1a03acea120ea 0x98e1bf825d8006)))) (q (q (q (w 0x4a43ab407580ea 0x15d662984628ae3 0x31a443c47eb9dd2 0x31a4442481190a6) (w 0x146c408841110be 0x214c6c088789023 0x1d4832856c9137 0x240c6208870932b)) (q (w 0x29ee1c283891212 0x1ffc53ec47f2041 0x24744258903122e 0x1a3a578c909122a) (w 0x193440989b51d2a 0x2b7428d869f0822 0x1d343a88a63151e 0x2c3e1af83970e96))) (q (q (w 0x2bc60cb838715e1 0x3d0c28e83d71135 0x123c3a643d79246 0xd7c25a83970dee) (w 0x10446ef448f961e 0x217c43087f51137 0x24c47b38800961f 0x2c3c247892f10e6)) (q (w 0xe440538dbf07ae 0x14740948f2c87af 0x214c416887911da 0xc2c47d448f9246) (w 0x3b7c5c98b0f9072 0x193437b4b3f86be 0x2a3c408869f096a 0x2cfc3a5874d14c6)))))) (q (q (q (q (q (w 0xc2c6e1481186be 0x218440e808d01de 0x204640888411092 0x24bc4398dd11de1) (w 0xe442478811109a 0x46457883d70352 0x3834001853314f6 0x1d62b68075132a)) (q (w 0x4641c8ca5d1dbd 0x26341c2835f2046 0x243442b89271316 0xc29980751326) (w 0x1d64ca856d1c1a 0x245c4388f670ffd 0xf5e48489151096 0x26d44438e5f11ad))) (q (q (w 0xf5e1bf83d6891f 0x1b940bc815f0161 0x185c58287d10e06 0x202c2f1847f051e) (w 0x215c4c5898d10fa 0x36fc1eb89611326 0x4660d683810232 0x4620afcf430d35)) (q (w 0x14cc4ca80750332 0x41d42b68e0d0006 0x243c2088bae80eb 0x242448a80090ffe) (w 0xf5e1c483870233 0x6241eb83871219 0x1d482d80030a66 0x15b62088c2287af)))) (q (q (q (w 0x3eda408cef51c1d 0xe147c3485783ae 0x416c76788d78006 0x3624313499580ea) (w 0x332253dcd210fc2 0x19c5148af1820a 0x182c2db8a7b068e 0x6d40558119201a)) (q (w 0x10bc001853320ba 0x416c0b6816902de 0x358a055c3d700ea 0x3a140bc8d6b01da) (w 0x1e8c4f087030732 0x3e3c18c835b0aee 0x243c413891b193a 0x241448188711f02))) (q (q (w 0x393208cc8971222 0x27a41368a7f011a 0x2e416c860b0e96 0x138c7f1416d8502) (w 0x85c0b687e107a2 0x138c408416d868e 0xb2c67c87e107a2 0x5bc50e8aa102da)) (q (w 0x4640cd800902d2 0xc29980ab0336 0x1d482d8ecf02fa 0x3a844ca83d70012) (w 0x398403a905b1d9e 0x502055c07520b6 0x146c719804f00fa 0x1e645598a6308be))))) (q (q (q (q (w 0x13e208847d0af2 0x158466d8a1d07a1 0x1e042bb407d8aba 0x1ddc3cc851b08be) (w 0x1bec37f89d7156e 0x140425a8c468233 0x98c055414189fe 0xe0403e8ece82db)) (q (w 0x1f6055807502da 0x1ee434d85af0379 0x298c56e8b290fca 0x30f428d835d0f22) (w 0x2f1a055c5e30822 0x29443e287e50d12 0x11ec2f187bb0f6a 0x5b46fc87b882db))) (q (q (w 0x2ac25a8da7121e 0x247448189171236 0x5b62998909122a 0x6f63c88b290f71) (w 0x414c208851b1e36 0x14cc2c18a7f1d46 0x2ac4d74319896a 0x2ae4d1892d134e)) (q (w 0x359218cc3191b4d 0x2ac18c83850b4e 0x12d42998a7f1d46 0x2ae2ae83191836) (w 0x2aaa18cc1490389 0x1d403e816d0156 0x11ec4da40ab8006 0x18ec6468d6482db)))) (q (q (q (w 0x15843178cb51dde 0xc5c3dd43d78aba 0x15483487c4862f 0x1c746aa8225169a) (w 0x2e642e585850f56 0x11ec1ae835b062e 0x243c20883030bc6 0x244448e8903122e)) (q (w 0x99c44b8909122a 0x25a47a185c88abb 0x7b459c45a792e2 0x192c5f18a288b5f) (w 0xfb40f885aa8c5f 0x14cc1c2855c8d13 0xf5c03e80030c5a 0x1ee22aec0750156))) (q (q (w 0x247448b890f062e 0xd1a18bc909122a 0x383c0098149047a 0x2f423c0ce8317ba) (w 0x1a5c31e878103ae 0x13f42cd83870dee 0x160c18b8ca909fe 0x1f403a83d70aba)) (q (w 0x1e0605585330006 0x5b218cc14d0631 0x5b623184610822 0x166c7418ee50a01) (w 0x8c434782150d26 0xc640e28347070e 0x1a4c0ee83268f57 0x5a41a3823d042a))))))))) (q (q (q (q (q (q (q (q (w 0x5a60058cc9020a 0x1eaa3dcc1e9133d 0x1324320863b02d2 0x15742c183170f02) (w 0x1f403a80ab07ae 0x1d40b785330006 0x242f18dc082d3 0x24744818917121e)) (q (w 0x57a18bc909122a 0x1f1c3498a8f0c9a 0x16b451a8dc7060a 0x25ac7a1892319e6) (w 0xe445a2415f919e 0x25c40af89628723 0x118a0afc3d70a66 0x16b41e986150ee6))) (q (q (w 0xa340468cf31b3a 0x266443f87b90822 0x1dce00489971252 0x5243b08dfd1139) (w 0x7041a34781829a 0x18be3178a290992 0x24c447d82f90731 0x2784543826f108e)) (q (w 0xa0403b816d0ef6 0x54118826500ce 0x16b41e987810c5e 0x1dcc6798d9d1816) (w 0x35f422a8453070e 0x14cc1eb831702be 0x16aa0afc009079a 0x57c00583ed1b0e)))) (q (q (q (w 0x3bc774415f82de 0x23ec443883902df 0x20140af856884cb 0x2ac1eb855d02d2) (w 0x1f421780750006 0xe146e088d28157 0x178c75083d7130a 0x2434493898b131a)) (q (w 0x14cc05589611326 0x2ae03e80750006 0x1f142b3415f84c6 0x14244138ab31a0a) (w 0x24244388f810d92 0xe0400488e50316 0x245c48784110bc6 0xdfc4848915123a))) (q (q (w 0x21f20b4c3d70a66 0x234c47886c90316 0x26140ce83811062 0xf5c0b48961131a) (w 0xc29980ab02be 0x359203ec07d00ea 0x235c03e830d0c22 0x1f43a180750ac2)) (q (w 0x2ac1eb80748157 0x1d43a1807c80eb 0x1f61858a5280eb 0x1d44728aff1f09) (w 0x17fc48b40ab8006 0x3d74531879917ea 0x3b120afc38910e2 0x5a648488711f02))))) (q (q (q (q (w 0x22131c30b1871 0xc1448b8a5302be 0x14cc42589f90bfe 0x1954481890f121a) (w 0x1d47c38655058a 0x245405589091226 0xe0c0b4415f8006 0x243448a83810012)) (q (w 0x195416280031096 0x244c03a815f04ba 0xe00180ab121e 0x1d400183e504b9) (w 0x28743c18a708007 0x3aac49740ab8ab6 0xe14055415f909a 0x26ba055c0750006))) (q (q (w 0x64c16c41698ce2 0x23479e8ad284bb 0x1e544f0825d1116 0x26f4208828d0a36) (w 0x19c44c889b7126a 0x32d428084b501d2 0x14cc0b48a7107c2 0x2ac53f855b0abe)) (q (w 0x1d400183850012 0x974774886e82d3 0x146c3ca89e10e06 0x32d428084b501d2) (w 0x1044538828d07c2 0x23dc47c88e711f6 0xe14004816911e2 0x156c2af80030a66)))) (q (q (q (w 0x2ae0558a7f00ea 0x5a6040829d15a5 0xdd4338838511c1 0x3a840558003070e) (w 0xb161c288c484bb 0xe1c4378ec5011a 0x23e447888f31092 0x2ac001825d11da)) (q (w 0x165c1c287648157 0x15ac6088ca10abe 0x2ac00180750b0e 0x28cc1f1883c8157) (w 0x1e2415a811903e6 0x2ebc7d18819026e 0x26dc4458411011a 0x2a9433889ad1322))) (q (q (w 0x13b41c385b50b52 0x2453f83e10c5a 0x294a08cc533070a 0x26f4445828d1e7a) (w 0x4641c38aa30ce2 0x31dc2b1853314fe 0x1d40558371152a 0x46600183850012)) (q (w 0x2a5463b84ab1365 0x245d787fd06e2 0x14cc2b188f3070a 0x11ec7f48ab484bb) (w 0x9741c388fb10de 0x23fc47988f90822 0x2408c88f111da 0x2ac0018563070a)))))) (q (q (q (q (q (w 0xe14308411980ea 0xdc454a8c770232 0x2a8403a80ab0006 0x46638187bc8157) (w 0x2ae001837f0155 0xa12ece311109 0x2ac57f81b1070e 0x3a0c7d2430d80ea)) (q (w 0x138c6d5836f062f 0x27e410a831f0dee 0xc57f830d1dde 0xdfc03a80ab0caa) (w 0x1fec63b430d8006 0x2ac1868371152a 0x3b7a001c0750006 0x402c001407593b2))) (q (q (w 0x19c433a89c08007 0xc3625688168157 0x16021baccd91ac9 0x23621e6c9ab19fa) (w 0xc7468143d78b7e 0x3b2c079886e87c7 0x2eac32c8f6881e7 0x2454755884a885f)) (q (w 0x2cda22ac90d1212 0x2d4c2c044ab94ee 0x40245a98b3a8ab7 0x2b2125c24b0936) (w 0x3b222aec4a10c36 0x20222b0c17713be 0x2040bd45679df2 0x4a425e898e8ad7)))) (q (q (q (w 0x12642498ccb07a2 0x1404085809708e6 0x25544d5879317ae 0xf9c41d8e2701de) (w 0x1b243be44939dda 0x218c41d849312da 0x6840d3899b1c4e 0x7da249c1ad032a)) (q (w 0x24c80845b59d72 0x1c0c0bd4611969e 0x186439487d10602 0x16b42d989bb051e) (w 0xf9c46f81f30b52 0x1dc53784731c4e 0x3bb43088817169e 0x30b2317c9550156))) (q (q (w 0x1bde0558eed1f66 0x109c2c48d871b45 0x223a1c3e712aa 0x1d54140828d04fe) (w 0x17542d685b31376 0x16a418584730b12 0x24cc41d846f0b56 0x1bdc08280350076)) (q (w 0x2ac005874307d2 0x270a1f4ceed07ce 0x317c5c2899b0a72 0xe1440b8919093a) (w 0x26ec4aa89ab053a 0x1bde1c289188bab 0x18643e8870313be 0x1404074840b0baa))))) (q (q (q (q (w 0x162446485ad1b3a 0x26ac3c98b97131e 0x3ecc2ff89bb1a8e 0x10ac44f84730156) (w 0xf2c1f489552022 0x175677683e7190a 0x17543a1c3891111 0x10ac2c483e71b3a)) (q (w 0x3bb41f489552022 0x3bb44aa90110852 0xe046ce45d587d2 0x255480847658b12) (w 0x1dcc21587648ee7 0xf9c1f485d51266 0x3b8c31743e99dda 0x35c45a7809f0156))) (q (q (w 0x3bb400583e907ce 0x3bac18286928bab 0x24cc7d9850101d2 0x237c71388170baa) (w 0xf9c6b8809f0126 0x3bb405583e9169e 0x18be5e490108bab 0x2e2414781e51481)) (q (w 0x16247fa90011376 0x237c6d48e27097a 0x27c02d85d5102e 0x18bc07486111ae2) (w 0x1dc3c985011792 0xf9c1f48a6f169e 0xfa677689551356 0xa345088e3d15a5)))) (q (q (q (w 0x2341468f3d0bab 0xc047d887d08c23 0x3a1c14787290c32 0xfa44b6808d102e) (w 0x34142d681a70ecb 0x2ac1918ea51376 0x1dce3be81911c4e 0x2bda3c0c35f0d3d)) (q (w 0x2e9c3c1c2ff05f6 0x218c5678127044e 0x1c0c2b547ab9232 0x1d543e882fb0fc3) (w 0x205c743829d1612 0xe1471387ab0336 0x1a5c4dd85ad0712 0x2ac1f4896d1d4a))) (q (q (w 0x270a3fdc7731266 0x1dec03989e11a16 0xf8425e846107a2 0x263c28084ff07a6) (w 0x25b44aa89ab143e 0x1dcc4998eed07d2 0x20439d81210dee 0x1452039c3e912da)) (q (w 0x15e41fa843b09b2 0x1e64230845f0af6 0x1cc37f89d70eee 0x205c7d68e270102) (w 0x67c0cd81871336 0x19dc33889531352 0x1ce08783e912da 0x24cc3d5c3850f55))))))) (q (q (q (q (q (q (w 0x1d7c03987430ee6 0xc1418f811b023a 0x2ac5ee89ab0ff6 0x118465b877a80e7) (w 0x266c1e9847d0516 0x64c28088171d72 0xfa44b68103031e 0x4763b989331dda)) (q (w 0x2b4c3a1ce3d0731 0x17e470e82810ff7 0xbcc18285890ebe 0x26ec2ff8ea51d6a) (w 0x474713808d0c22 0x26ac5ee807311be 0x24cc05583e912da 0x314c23040738ee6))) (q (q (w 0x3a941798668823b 0x153466b46698bfe 0xdd62a783748ee7 0x1182423c9551356) (w 0x1ddc272888993a6 0x26ec37f85ff1c52 0x205c04081690ad6 0x211c2c081a308e6)) (q (w 0xfa44b689551356 0x1cc41d830b01de 0x1eae3d58eed0156 0xa043148eeb0619) (w 0x2344dd8ad30b66 0x2ac3d588df0c22 0xc2c07783e912da 0x270a186c0731076)))) (q (q (q (w 0x17fc33085111e62 0x11cc1e885790af6 0x38743148ee108a2 0xa1c3a587990f12) (w 0x205c4eb85b30502 0x3bac77489bb15a6 0x25544d58611011a 0x2ac45c89531352)) (q (w 0xc2c07783e912da 0xc344cd80731076 0x7b405b827e8f57 0x19942c483270ba2) (w 0xf442ff8ea52066 0xaa470e862908a2 0x25544d585b30d6e 0x24039838d0156))) (q (q (w 0x45205bce270f56 0x3554360804301ca 0x143428887630dae 0x28cc2bd80870116) (w 0x1d4c4eb86eb14a2 0xc2c077874b0e9e 0x1d8a0f6c29908f6 0x2bea2e8c50d0a22)) (q (w 0x21c04582e50182 0x1c0c3768a33022e 0x3bc4fe857b0f46 0xb961a586f6822f) (w 0x7d468646659aaa 0x1444376c3270eba 0x15ec17984430a1a 0x1a5c347861717ea))))) (q (q (q (q (w 0x1d4c2d68add14a2 0xe341cc87550ea2 0x199477046f788f6 0x2445c81ed0ba2) (w 0xc344cd86f70f56 0x25b4039883b0616 0x254c055867107d2 0x10f45df41ed9352)) (q (w 0x1e745598add18e6 0x31ca21ec47b0f32 0x2fd421d844317da 0x1da43d985b1087a) (w 0xb94770443d88f6 0x10f46aa87ab0012 0x1bdc45c86770532 0xc2c186899b1376))) (q (q (w 0xfa44b680731076 0x26a44a980ab0ce2 0x10c060811485cb 0x5dc043808b0d82) (w 0x1d3c4eb86eb1466 0x10f436b82e50e96 0x19dc45c851103da 0x266c37b829901de)) (q (w 0x1cc41d830b061a 0x2ac33883e912da 0x10e4dd89a912a6 0x15ec08b82630f45) (w 0x1bdc14982990086 0x2bc05b89bb08f6 0x2ac45c89531352 0xc2c1f4896d0ce2)))) (q (q (q (w 0xc344cd80731076 0xbcc19340439c4e 0x17fc75285af016f 0x1bfc3bb846107a6) (w 0x2040b4856b1376 0x2402188171f5a 0xc2c186899b0f56 0xfa44b680ab071a)) (q (w 0x1cc41d8e2701de 0x263c33485288087 0x15e420585330a72 0xfa44b6847d0c0a) (w 0x2222060c9c30156 0x266c1e6866908e6 0x275c3bb87990182 0x2ac040817b0dfe))) (q (q (w 0x3bc1f4896d1dda 0x3ad2060c0731076 0x1d7c2fc85890702 0x387425283d107c6) (w 0x205c15b8c930f12 0x16cc19083d70182 0x30605589551356 0x42c3b3801f07b1)) (q (w 0x14442808d750e0e 0x117c2bd83d30816 0x275c3bb879908c2 0x237c0468ee90dfe) (w 0x150423d898f0702 0x218c29985450a76 0x6b40d084931336 0x19dc77689531352)))))) (q (q (q (q (q (w 0x20ec07783e912da 0x24cc06089bb00e6 0x45640b8e270086 0x45e02183811265) (w 0xa3c3b28c131dcd 0x11841e9811711be 0x11fc0bd86ff0eee 0x26ec08a80af0102)) (q (w 0x25b402189330182 0x20ec71380ef07d2 0x3374639404380e6 0x218c4c78767028e) (w 0x151c2a185390e0e 0x2fd428685110a66 0x254c4d487a30af6 0x10c039883b0cee))) (q (q (w 0x3061f4896d08f6 0x218c14e8189102d 0x20ec1858b930732 0x1df208ac04300e6) (w 0x218c2a384931d72 0x278408a89330316 0x3061f480430182 0x144471586ed0d2d)) (q (w 0x16b45fb857b0bc2 0x15042a28add14a2 0x1d443a987550a66 0xc2c448828d00fa) (w 0x6240ca88631266 0x20ec33889531352 0x25b423d804300e6 0xe2446f80ab07d2)))) (q (q (q (w 0x3044e185b50086 0x7da03ec04307d2 0x10c1f4896d0106 0x3040cb88168183) (w 0x1f6021807d1336 0xe24499889111bd 0x1dec4f080c18706 0x10c039883b00fa)) (q (w 0x104410f8a5880fb 0x11ec0cb899a822b 0x118208bc96d1d0e 0x2acc3aa826f182a) (w 0x1d2c185828d13d2 0xe24060893311be 0x20ec4b6807d0706 0xfa4021811700e6))) (q (q (w 0x51c334852c80fb 0x14e42a3898f10c6 0x3064e18d350a66 0x45e68f85891815) (w 0x24cc1c389190182 0x10c03e89bb0706 0xc9c75241698156 0x3040b4868f0cc6)) (q (w 0xe0c1c389331232 0x26ec2d9804300e6 0x37d2060c0ab00fa 0xc843308327041e) (w 0x5fc27f416985e6 0x17fc75281690cd2 0x26ec2d980c11336 0x3bb4039804300fa))))) (q (q (q (q (w 0x1ce4aa89ab0156 0x1f613789db08c1 0x342a055c4a11eb5 0x1d52060ca1f13b2) (w 0x36020b4c3050b5a 0x28e468841ed93b2 0x24c2374263824e 0xc3608e817a85cb)) (q (w 0xe3626a84ef0efd 0x1f142bc84430c2d 0x34da1e6c4810f32 0xf5e34b86930b7a) (w 0x15e21f1c08d08c1 0x2ca1f4c4750a6e 0x2aec284443d8916 0x124e07586c08887))) (q (q (w 0x1fc117c22f02f5 0x860108202894b 0x15401581f91b31 0x5e4137826d018a) (w 0xb7c3818a8702f6 0xac02a86c08407 0x5e4137826d018a 0x2344eb89e91dd2)) (q (w 0x16d633085fe8a8b 0x97e1a2825f1735 0x16322dec5f91c39 0x80c1cb4205840a) (w 0x23f2101c9e10732 0x7642e0407380e6 0x1b5e23d8a9c8ccb 0x3132375c35f1dbd)))) (q (q (q (w 0xa3c4ea45258a4a 0x55c06e8e028ddb 0x6f60de8ac68def 0xf8a3a7c78f0ead) (w 0xbc4357475787a6 0x1aca3b2c6630d26 0xe8619383a103ba 0x16242ee82751c39)) (q (w 0x1ace2d98ed084eb 0x1da612782470669 0x2062187cb7f061d 0x1dea3c7c1970516) (w 0x402c49f47ab8fc2 0x18042fa8b908f67 0xd142cc8af88fc3 0x20ee768879e902f))) (q (q (w 0x180c68d48478b66 0x16fc55c811690c7 0x4f43f88a1e822f 0x17fc2da88169113) (w 0x1604239845e902f 0x3e8c37f85330eee 0x15e244ec41102f2 0xcac3a98a511c86)) (q (w 0x201c4b182a1119e 0x2b1440b8e1d08e6 0x228c301825f077e 0x16cc76885b51246) (w 0xc142ff8663022e 0x3164457489f9d4a 0x6400a800f0c02 0x12cc12f83451d06)))))))) (q (q (q (q (q (q (w 0x45c2cc8663113e 0x17fc2da85b31da2 0x3efc2b0890c802b 0x17d45008e148033) (w 0x175c22380ac8ac3 0x1e7c20185a2913f 0x1e7e14e86168b47 0x3762451c4f502ed)) (q (w 0x16dc31448af8822 0x11566fb84549173 0x233e4bd867711f1 0x2ac217ac2f105e9) (w 0x159c1458a670602 0xbd44538a151012 0x2afc4be8349158a 0x31fc77b42f590f6))) (q (q (w 0x752469c8090ace 0x25c3a28ca901c2 0x234c39e849f1762 0xe1c4be893f0242) (w 0xe14004837f124a 0x1d162cd868e8e7b 0x8f45e2806508e2 0xe140ee86591afa)) (q (w 0x16ec32b868e91af 0x8c46a68be9141a 0xe6417c826a8463 0x12da46cc9e1150e) (w 0x1f442e486150b06 0x178c14688d90f7a 0x381c70e8a8912fa 0x28940eb825504b2)))) (q (q (q (w 0xdfc49288ef1dda 0xcec10b83850012 0xbec3a142598096 0x159c1458cd48677) (w 0x96411e82311012 0x25e449f821711ae 0x21ec4778eed144a 0x241bf8925070e)) (q (w 0x8c6467804b070a 0x178c4c1836f1c0d 0xa2c4b942598bc2 0x18f468344b78502) (w 0x25f417a83470bfe 0xe1c4778eed144a 0xe14004837f124a 0x3bf217ac2310096))) (q (q (w 0x229c2d6830504b2 0x96610a868f0d26 0x215444883650acd 0x1f441af89e10406) (w 0x16b4346861517b2 0x18f45448cf30bc6 0x22944bb82590caa 0xe1c43d8a25127a)) (q (w 0xe14004837f124a 0x23bc776804b0596 0x159c3ad882e86cb 0x278410188910dd6) (w 0x23bc49e88a512ee 0xdfc492838710f6 0x159e02583850012 0x11b418280770ba9))))) (q (q (q (q (w 0x102c2d684730d22 0x1f445cc8615169a 0x21ec2f185670f7a 0xe1400484b7070e) (w 0x23bc025837f124a 0xd941a345d5944a 0x24941c28009096e 0x233c512804b06fe)) (q (w 0x962118c2f50462 0x3bb4512836b0caa 0x12c1bf892511de 0x19142c185d486cb) (w 0x2a242f1869d0c9a 0x3b7c3a68a8f06ca 0xbd411883490672 0x2425b8eed119e))) (q (q (w 0x12c1bf8925070a 0x1632118ca2511de 0x7d41ad835d07f6 0x32cc34e86150c2e) (w 0x1fbc5e08dbb0bc2 0x193432b83d10fa2 0x139c62c897d0ace 0x161c56a8a891afa)) (q (w 0x25e449f88a505a6 0x2425b8eed0ce2 0x12c1bf8925070a 0x3732169ca2511de) (w 0x55c42a902f0a7a 0x2ec404b8a4d1e0e 0x1f443f78b4d08e6 0x233c25b86990ace)))) (q (q (q (w 0xe14004812111a6 0x183c1c3837f124a 0x289416982310e7a 0xbd602588ef1dda) (w 0x195470481dd04b1 0x1cf430782f51306 0xb4c4678231067a 0x23bc7768a25096e)) (q (w 0xe14004837f124a 0x253439842318096 0xa041458b9b1012 0x1fea12cc979127e) (w 0x25f412c82d39e7a 0x8c44af808d0c22 0xe1443d89250012 0x2894025838706fe))) (q (q (w 0xb4a118c8ef1dda 0xc747ab4259811a 0x1a3c05b869685a7 0x100426c8b7c816f) (w 0x185c2bc80b1040e 0xf3421e8a1b0e52 0x1c9c52886e30916 0xa3c13789e90f8a)) (q (w 0xc7629c8bf485eb 0x11b4237841b1b05 0x122c2bc4365941a 0x12de29d85208803) (w 0x315a2b3c1dd0f99 0x9e4237458d99ca 0x175681588e684f3 0x2e22346c6730461)))))) (q (q (q (q (w 0x1e8c543826f03ca 0x23ec479828f0af2 0x14bc24b84950a66 0x16c46287fd19de) (w 0x11cc47b80a10126 0x1ca6238807708d2 0x14c45c484cb18a9 0x283239ecb3719de)) (q (w 0x37c054864709d2 0x36741d981c502a6 0x11c450e873d0a4e 0xd0c32340a988d2) (w 0x33941e88e5709d2 0x4405180371712 0x11c439e85270152 0xde50e8469089e))) (q (q (w 0x9bc1388e191b59 0x2a633b82308147 0xdc02d87291696 0x141c3b1403788e2) (w 0x51447340df8a0a 0x12de09984b682a7 0x2b4a283c4a716a5 0x1ca6187852781e6)) (q (w 0xe5414882970625 0x1b843ce4313872e 0x14b239ec0b10af6 0x15aa3a1c5291c42) (w 0x15d64eb8ab30aea 0x2d4018811f008d 0x10242d4846f0416 0xc62dc83dd0d2e)))) (q (q (w 0x11e1b5836f1e95 0x2d60a4814d0ec1 0x47e4dc853d10bd 0x245a204cb171119) (w 0x9aa3adc98d027a 0x29ac7ea47cd851a 0xeac2e3894a9013 0xd2c6aa482f874e)) (q (w 0x1b1e3638bf690ab 0x176635882570bb1 0x4f45c28be51995 0x10ac11b85de90f7) (w 0x122c5a08178914b 0x109c14448a780fe 0x1c3e06c870e8513 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496220117393614),(4,1425454),(7,1026919682631073927),(10,1139547611097202766),(12,10552519497145680912406),(14,657604719695413264),(16,16616688727486171559200523809223426057),(17,1188999232510689289),(18,2535548817783202240660741470543901),(23,127242025229758921382625287),(24,136903157997769),(25,132505111437510),(27,73450397988871433390440622),(28,15167774855),(33,133051511095351),(35,9335133469124001595504),(37,14362820694),(39,145656971797817566969107077688709412519953),(40,240187873598638336204790276113),(44,1139547611231649980),(55,76472122120488911333630093),(56,68917073743777162006716566),(57,1982578),(58,1292595219824869423),(62,827035228701664509740657795086),(66,122406174417886809864421391),(75,114363102011527),(81,747788327911460538984306098190),(82,932341339932188702),(83,1080969473349263407),(84,1753143),(85,1139547611097473229),(86,8707921672962785788108),(90,8855279414832968810608),(91,1121523863450353816),(93,8154384215269987958920),(96,37782289463144991978414094),(101,155186539079191546771280519075977541050402),(104,127242468005662085500534803),(106,133606434652190),(111,123314123386405015691821122),(113,1139543212648169648),(115,9003002017000365203609),(120,10551929466763308425241),(121,117658348617751),(138,264946674421302480245042307086),(139,139104932995241),(140,2973983),(142,12323393359143632035854),(143,9298212941231439978587),(145,123615100178952994481725446),(146,37783101309056312685486140),(156,117570471193471488694116358),(159,8892195436922919960721),(160,64985297241889629805297678),(161,716158662817660982),(162,37783101309046965024546833),(169,475406758186895072525885554705),(175,4746559263381078040980319530901518),(180,8597015966407490805808),(182,827016490425324027076103684110),(183,10551893424772149927961),(184,116010960453811),(190,1135030266232520905),(194,139104932528309),(221,4036862325767564787850139144829966806031745038),(222,309519165923793816569373777949),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(231,14905419600110310195234),(232,873791246241448070),(233,873793445264703622),(234,873797843311214726),(241,1026919682631073959),(244,8855491120847081283680),(245,1324087979945549830),(246,1445705510245605390),(249,95668787273862),(251,1302574),(254,1621361843598065703),(257,8782530966338704686193726175043598),(258,36271648728984866989113378),(264,1049464069583937707),(266,16712106153),(274,10994520702001000833034),(275,10588723865274370416666),(276,10994736881380184383498),(279,1771099123350428106766),(280,1753174),(282,8892398125847945052354),(285,837765199746654346),(286,1053937981860438154),(290,102266997989527),(292,282282671080404632232341659679),(293,75264524628598618926473392),(297,1441249191900184632),(300,2914878327861679611935),(302,8634058098081557733406),(303,136905372598445),(305,2398342468350616248334),(306,86447051251253678101356591),(314,75264561580639609352175791),(316,936862535235543207),(322,4612231007314721120316),(324,71032804635591001771622539),(344,309519165923766794971609792538),(349,63145348290970494991996903881989120026),(351,11585118260682304167978),(353,117570471175457090184601610),(354,12549799982),(356,11289920813158069854226),(360,102266662445202),(361,1121529913448865973),(364,1441288230401482800),(365,29319845736435871566487583),(368,25942769225122153660684405521167855167062856146970),(370,936862535235281035),(371,517249969341432039186687935647780430217282),(372,128150416794022560659816468),(374,139102986346675),(378,18777373921602618687869157904683769870),(385,309519165923789313520307920956),(390,100955858443749603603111950),(391,136352327991353),(393,960738189015586725194300145681),(395,76473745663674068514472104),(396,1022419930287661190),(398,12987070839973862924367),(400,139104932995265),(404,136352328261784),(405,1441187618644942865),(407,74051318646374554720133180),(413,2398324453953180459022),(415,9298244509318241714379),(418,136905372827856),(434,68916852346815081218187406),(436,851283145185796150),(438,11806461178466844139537),(442,73148424815414103248486557),(454,34458075608697675058839570),(456,37783101309053562094321711),(457,1022612225890252600466699935773),(464,344407132494860755771806241352043730370712),(477,2434178864865653355518960026845218),(478,1139543212648112304),(479,9187564032778806075537),(480,8892389116998885998797),(484,623997044361407779714067169424),(486,1855545175393804336),(490,16617114724944771795730637837180223498),(491,75264524628590921338339512),(492,1468220762355195910),(495,936862535436583047),(497,12322785372643577421855),(498,139104933011691),(500,1585320401255915597),(503,963883583378350214),(512,1585329197751697425),(516,5111761502069281994995005567393822),(521,57491443542417847953778846112267059206),(522,13578425000094364835885),(523,12175328513094859710491),(524,12175328519691929477130),(527,68916594069877852527411339),(535,5050921699085469258634026959601832),(536,981897982156300426),(537,1053955576194228362),(538,1053962173263995018),(542,82211125134830995513655304),(543,2329486767356351424437063343924869841002446768916767563810),(544,132506990485670),(545,10588940058398791647246),(550,136904768766139),(554,4746638510286148794877766455779342),(555,138554573168781),(582,13356510121307851415599),(583,326709956584934163515319547520536134524942),(585,1012654900665982928595003195398),(594,1771099123350428106769),(597,986395533261389980),(601,8892357580805304344770),(603,12765583798203610259485),(605,12470512451469814947858),(614,981902380739747986),(615,1089992620221554834),(616,1089990970819895442),(617,1089990970954113170),(619,7707909931336695836263705259753531),(622,11584825526706189361181),(627,1121530463943221474),(632,3579060207453001211918),(643,72846193360510446223368386),(644,12322934001327489499150),(650,2434136767347830231678982132613144),(654,9298086840439994327101),(658,76171182131347190670123219),(659,529886094992120498682255892494),(661,579422437386256546727319494803),(674,1022662088029662530512739385375),(680,1139544312226996437),(685,8412728727938197422274),(686,596758131924656327539518218446),(688,76473450479740094089068732),(691,9335174029561348718773),(693,1288072926217814033),(694,32342344757422828875407377),(695,3023201),(696,10551947467966604615705),(698,124829523330987211968618510),(702,1121530463943016647),(706,23757471843),(708,16242262243),(709,9150566911255912357917),(710,581900735316453022437379367069),(721,8560307181378789294274),(723,896344759624742151614636867626),(727,136902486646953),(728,1621361843598065704),(730,139104932995285),(734,1121528814138425517),(736,1117024664621220008),(744,123314123386405014953541657),(746,111230030769548350676860982),(748,9335115480016877224109),(749,8670987641972487217325),(756,8855419053355559501905),(760,277331515939597768003812868140),(761,307042076882487431396084695084),(767,16712106225),(770,12322861933837510909966),(772,129206173704365),(773,76171219020335037466517712),(774,1135039063399170220),(776,4169319980766740209695),(791,968387732358422666),(794,940939013525403965817992208413),(796,4612203982417885093917),(799,1121529913650340019),(807,8412701696994047139994),(808,124258706907271),(809,13724918087124272185396),(818,1117024664621220021),(819,594282855829303453448687550645),(820,1135044011537342675),(821,1135043461982617780),(828,1837534626315943990),(836,124259243778183),(837,124523824041332732282282032),(838,1753203),(850,2535581007247792759327058047754287),(852,626470506071744914045481230512),(857,16712081603),(858,14351864145614343323654),(859,132504641462417),(860,14499438098204019736582),(861,15771877406),(862,14315123789751604543522),(863,14942159955973048975366),(864,15089733908562725388294),(865,15089887040847405711394),(866,37781330205429361757511722),(867,97020466474676741000929327),(868,279803768724178321057532600345),(869,3547451),(870,8855491084563197567006),(871,14499591230488700059682),(874,2203913),(875,4169401058206027399182),(877,16644276252),(878,3318029),(879,3350797),(880,3481873),(881,3514641),(882,3547409),(883,14647165183078376472610),(885,11806479219254303776797),(886,11142342353119804121105),(887,136905506594969),(889,3416349),(890,1139544311153205436),(891,70730241049204429214081162),(892,3023135),(896,3514655),(897,3547423),(898,14794739135668052885538),(899,14499591248083033849922),(900,1765477032278016054),(901,3187015),(902,3186983),(903,120960977133715),(904,3219811),(907,3350823),(909,76473561128674390548431036),(910,3350827),(911,14647165200672710262850),(912,2398346971951317467174),(914,3481903),(916,5030567478076697605108948458004494),(917,3186995),(919,36272091640008663909163026),(920,8892357580805304238225),(921,37782510941179011878084630),(922,37783101295536166142435376),(923,11585037196439035723823),(925,1288072926217846801),(926,29319698112926089977380876),(929,66499000698567076326113426),(930,136905574080711),(931,3350845),(932,5829869268256850755614),(935,1562779309347913753),(938,4169432579004432842800),(939,12323321301549594304543),(940,13578388967448719925321),(941,8855419042361449373723),(942,14942313105852063088706),(943,1089996466230231208),(944,1080944184179867760),(945,15052993570294320398402),(946,139104932823221),(948,1414190210337841178),(949,454634856505781752285016908601761049657410),(951,1116972981198831736),(953,76473487328188397346496713),(955,3481935),(956,3514703),(958,1581102),(959,282280555275775397087943393298),(960,14020088509750529499165),(961,2398346977999168159767),(963,2892119),(964,132504641470609),(965,130307833077937),(966,1562817794536857656),(967,74961702567078493942063151),(969,14430126287),(971,76171071410338254386724999),(975,13577312604387119996945),(976,711652314142883979),(978,1085485721589465289),(979,950357939344203914),(981,1508749307958968337),(982,36271648783038509220282407),(985,1597526),(986,3383659),(987,3416427),(988,9298240005718076661856),(991,13614057440757258764296),(992,9039931538342447481026),(993,264946977058590268120166260767),(997,202866405605456),(998,11142342363015744405542),(1002,708169410360627974136431861807),(1003,963137300016940955029874106391),(1004,11585118278274758623261),(1005,37783211994004011390222362),(1006,1026919683100868776),(1007,1441187618846343197),(1008,76473450488742895968469198),(1009,114363102478351),(1011,4612208489316651565116),(1012,4169450593402942357552),(1013,827030392371192246369360535566),(1016,1292583126337929242),(1020,190767348006926),(1021,19647110851798350497570830),(1026,133605831188693),(1028,10588994080701652656157),(1032,968389380619354264),(1035,9335174030111239053506),(1040,684627416971264024),(1047,199027308986435),(1053,1044959372726878408),(1058,133605831123122),(1059,9187564040476729917640),(1064,2951834876848101343246),(1066,1012669107979486760398422941730),(1067,1135039612953428137),(1070,8855401009271242760281),(1073,1139543211641249949),(1077,8634058129426297249996),(1078,23878683279856727799078929),(1085,512567021671301089449495224342),(1092,3357676757270472679438),(1095,1121529913046376658),(1096,11806425149669825175577),(1098,80273610948662),(1100,837749804301860922),(1101,309519165923762284772831928334),(1102,68006025366425663801868302),(1103,8707921672962785812686),(1105,1288077327754059802),(1106,1058470171138973835),(1107,279807093454510086037289779217),(1109,981864992377716826),(1110,1008886590141939808),(1111,309519165923762285324668370958),(1112,8855364983771751915550),(1113,9335151511563212128460),(1115,76473524289237686672859340),(1116,132505111232681),(1117,9298244509318241714380),(1119,123617277192009961460531234),(1121,1134987379708313724),(1123,2951834874649078087697),(1124,127558517186767),(1126,1139544311153000629),(1127,15705227370),(1128,10551947481162623344671),(1130,1094492920844198035),(1131,75264598442586613776556203),(1132,15975173132048042156074),(1133,5111783787106199801156788100366530),(1134,1121529913046393045),(1137,1094495670428213395),(1157,15385071005063971299375),(1173,1441253593973268539),(1187,68917073748282960456048834),(1188,4612172457219889520669),(1190,136905507086549),(1210,109411771653779054783848495),(1215,11142189240628413808657),(1216,9298276025712023183453),(1220,76473745618638075261067458),(1251,133605361377478),(1252,8264925050529462878257),(1253,1630427866926506058),(1254,1094502817254269082),(1255,12322934001327489499206),(1256,113813011112078),(1259,3383583),(1262,157784281153584),(1263,1288079525166702614),(1264,3547457),(1265,157784281120816),(1266,8264979067335235330075),(1267,133606435258566),(1268,3383599),(1269,614084152805609036579018039327),(1270,34155733486838173420216342),(1271,34155733468823774910734358),(1272,157786428866640),(1273,3383611),(1274,1589803657770385434),(1275,8855148803293056737310),(1276,139104933011640),(1277,539769061058762446553242501160),(1278,3579064711049407315990),(1279,1058466873409683663),(1281,74962367014719950161510598),(1282,1094498968695095482),(1283,1094495670428688586),(1284,118211460325511),(1285,202864257859632),(1286,8412670175645416308881),(1287,37783101309046414865981457),(1288,1441214007528063023),(1289,8855419025868775497821),(1291,136355549724784),(1292,136354475982944),(1293,1585329197751664657),(1294,1876142),(1295,1288079525166702606),(1296,4169450602750334599185),(1297,2031703),(1298,2031830),(1299,11142315338119512449038),(1300,8965991420966902775942),(1301,282280554095039643588122443794),(1302,1771099121151404851217),(1303,133605092483219),(1304,1771099123350428139534),(1305,1288059732078305294),(1307,2629947),(1309,4611978784842518511658),(1310,1139543212648366288),(1311,2398328957552807952398),(1312,1771099121151404851214),(1313,1139547611231568050),(1314,2398346971950243561486),(1315,3121505),(1316,37783101309056311880015901),(1317,12952387614),(1319,128108205932745),(1320,3514721),(1322,176478126571600),(1323,29319845686888028321480733),(1325,157786428899408),(1326,3121473),(1327,4612122915974116933661),(1328,707150362641645626),(1329,3383643),(1330,2892123),(1331,2398346971400487747601),(1332,3416379),(1333,2580767),(1334,27808651491859996669722653),(1335,118211460325578),(1336,9335079445721964413122),(1337,4464621025927287545903),(1338,8412728724089973891266),(1339,878304192523108507),(1340,14765744323),(1342,309519165923766788373600247825),(1343,16644685902),(1344,12885614656),(1345,14362869824),(1346,14362591262),(1347,3547439),(1348,16913186940),(1349,9335079443522806939842),(1350,9150301215920327696438),(1351,3416445),(1352,1117015865775882297),(1353,14315123807345938333762),(1355,16644292638),(1356,16309330098),(1357,14430003350),(1358,3579064711052628901902),(1359,136352327270455),(1360,16644571200),(1362,16644833376),(1363,15033172055),(1364,1013416029231235096),(1366,1139547611231699122),(1367,133606502391978),(1368,2398346971951317434382),(1369,3383631),(1370,34155733468823776722804767),(1371,3416411),(1372,139104933011688),(1373,2744607),(1374,1080959577744744497),(1376,1139543210634641553),(1377,132504440135849),(1378,136905372442797),(1379,104576695564619044209549341),(1380,62871780463815627174445190),(1381,990912328639307915),(1382,1134992872366907451),(1384,792729752825872427),(1385,2398328957551734079502),(1386,1121529914053189806),(1387,16309330130),(1388,15680295474736128606282),(1389,132505111175335),(1390,3481969),(1391,1135030266030686301),(1392,1139539913106604205),(1393,116009685147786),(1394,1080987070167130256),(1395,114363101986951),(1396,94905289007684416478355482),(1397,130306826453197),(1398,7084382987553988771984),(1399,4612208495362153349176),(1400,14429659271),(1401,1135037413930442924),(1402,136904834940982),(1404,8892357587952331268290),(1406,2170465435547780508135207559380998),(1408,11142315338119445266446),(1409,2398346971951317467150),(1410,37783101309053563100954672),(1411,936862532081139847),(1412,13577312602188029632529),(1413,136355683434520),(1414,2398346977998698528794),(1415,1080947480969355321),(1416,9150639005139001606187),(1417,1085495067505270953),(1418,14020088509750529450013),(1420,14020088509751603503133),(1421,129207784136843),(1422,1058466322848465038),(1423,129207784038539),(1424,1080977169931051089),(1425,1139543212648317098),(1426,1139544862318485724),(1427,1094495670428459155),(1428,3481963),(1429,139104060407989),(1430,3579078226246335963158),(1431,1080987619922919581),(1432,139102985756733),(1433,132506990543049),(1434,132506722107501),(1435,14698438810),(1437,132506252443855),(1438,103916332540050),(1441,1080943079768596527),(1442,14020088508102268911676),(1443,8966135553199758000274),(1444,118211393167510),(1445,1094495120404332698),(1446,13577366650333239574576),(1447,118211393175694),(1448,68916704772862492213305538),(1449,8412728729038447247554),(1450,7084252354570109820987),(1451,132506990420137),(1452,8855301946026721869968),(1453,9335146994218279608473),(1456,1121528812259319953),(1457,927828388281180175),(1458,16710967353),(1459,15101173963),(1460,1085491219147604166),(1461,1135044011537268948),(1462,139104060407869),(1463,133605361377430),(1464,1139539913039519931),(1466,1094498968963555482),(1467,1058466322915647686),(1468,648548036309671951),(1469,783705503623798799),(1472,120410617782426),(1473,26296350451642499535708185),(1474,3394610777814538117142),(1475,37781330205426611837419534),(1476,14027399334),(1477,134156727967954),(1478,1292566082363932698),(1479,139104597278893),(1480,8634067138824709456076),(1481,1441220604597829661),(1482,75264524164657480039145501),(1484,13356005721448725102666),(1485,136905372598448),(1486,1585320401323089943),(1488,7600923311624432263215),(1489,32342381650910976496230442),(1490,3579064711049407315982),(1491,1288061931101593622),(1492,564565645462391544464620978314),(1493,9003105606939157643476),(1494,12765709902292852490266),(1495,3579082724901046837265),(1497,3579082731499056414794),(1498,3579082731499056414746),(1499,8929215044004330725581),(1500,1139539913509396685),(1501,15975812724019299606550),(1502,3579064711052628934726),(1503,13577312604388730871887),(1504,71335294353922738880110792),(1505,1585333595798102089),(1508,14429577351),(1509,1094495120404373705),(1511,8966176093292985958600),(1513,1008923428546789520),(1514,127557241716871),(1515,14430101651),(1517,73450914385104509913620614),(1518,16711491737),(1519,175933739245628),(1520,4612122915974116999197),(1521,14430126215),(1523,1058466322915647623),(1525,1085491219147604103),(1527,8412728728488221728962),(1529,76171477315286114105671726),(1530,1585329197751697487),(1531,111225344855148633803726895),(1532,190771777732688),(1533,4612208495364301094992),(1534,139104932503705),(1535,4169450606599229603919),(1536,76171514199766513722564816),(1537,15906644173),(1538,1139547611231781084),(1540,37781330209935160945033242),(1541,16711958697),(1543,94904624852840169098043423),(1544,73450951463258936370118850),(1548,1058466873409683661),(1549,9298276039463033012434),(1550,2951834876848101343249),(1551,1585320400987488281),(1552,3579082725451138416654),(1554,7489814993672769626129),(1556,986403780672577675),(1557,4169319985712931749905),(1559,193528878342224),(1560,1139544312227045589),(1561,129758144512075),(1562,37783101309053012942479389),(1563,1094498419207758029),(1565,4612208486017445355549),(1567,133055739748507),(1569,16644694215),(1570,3394610782210705539094),(1572,2398346976348290105366),(1573,1139544860908806301),(1574,9298240006267967611082),(1575,9298253519816232632522),(1576,76171182131347190535807180),(1577,14428987415),(1580,136904365957321),(1581,97318457368710),(1582,13577366650333239771216),(1583,5132066196407620016681475903127746),(1584,120960977551387),(1585,1022604971449958754996294475818),(1586,626472924218563573681246240962),(1587,14429634643),(1588,12765709898993713274909),(1589,1139543212648267957),(1590,118211594018951),(1591,1062978719844114637),(1594,118211594150041),(1595,9335079443521531822237),(1596,8744783628215627874498),(1597,2744641),(1598,837768498281513018),(1600,14429085767),(1601,1139531665762648237),(1602,1089990971021230278),(1603,132506319397062),(1604,132506319511753),(1605,1558361475721682970),(1606,136904366022857),(1607,14430052502),(1608,3579082724898160984081),(1609,1085495067505336465),(1610,132506990485703),(1613,76171477315286115313942738),(1614,4612231007314788229180),(1615,133606502392010),(1616,1139544311555875029),(1617,127557778874534),(1618,1139544311555596466),(1619,8296332496021207130562548075782162),(1620,1121529911972421813),(1621,1085496717980950733),(1623,106692315775975039995224123),(1624,1585329197751664719),(1625,1067478468093370536),(1628,851282595832750218),(1629,76472970801338835457859778),(1630,1058466873409265803),(1631,73450582456301171074187318),(1632,15168250022),(1633,557129238521819793298523873311),(1634,29319808829428677921341469),(1635,1585335794821431325),(1636,14429634695),(1637,3579082725447916797974),(1638,8670987639222433071242),(1639,777500098112323837167787278395),(1640,1117024664621293736),(1641,75264598474123358590607554),(1643,1089990971021205705),(1644,133055538454729),(1645,1135039612953829577),(1646,120960977158219),(1647,106397794988025603334725646),(1648,175934276116540),(1649,68916926165314924583600285),(1650,8412710713539151020189),(1651,2150183021712667094620374800023562),(1652,14429708423),(1653,127558516850856),(1654,1139544862318362829),(1655,8412701700842472407194),(1656,1441220604597829685),(1657,136904768766126),(1658,1085496717980852429),(1659,34156139369243294581522479),(1661,9298280542513307353309),(1662,9298280542513911333085),(1663,1135044011537342665),(1664,1044949476249239623),(1667,136905372745902),(1668,1072082975572320985181528924174),(1669,1441220604597854264),(1671,133606435012778),(1672,1441187618846277661),(1673,1441220604597854256),(1674,9187523508080150651054),(1678,1139539913106366621),(1679,1139547611097555113),(1681,37782510941179012280967216),(1682,37782326473739374294351901),(1683,1058459725174284427),(1684,75260244465994681788629072),(1685,1121529913650372809),(1687,14020088505352482938909),(1688,1589821252104175642),(1689,1562811199614845007),(1690,75264524164657480039145531),(1692,7489814993673575350352),(1693,4612208486566060326968),(1694,1121529913650512046),(1695,626472924476854024459007885506),(1697,15369650290),(1698,1103511116020621519),(1700,981843547941068854),(1703,1058470171206344843),(1704,114363102478537),(1706,123616834470152191827386402),(1707,1288077325875011598),(1708,282280554205729115229634494482),(1709,123615100291544634567647238),(1710,14020966716625669070901),(1711,117269494144196338226946082),(1712,4611978784841981575194),(1713,122407096840658888262115334),(1714,8412728729037172129949),(1715,8412728721890346549405),(1716,2914878330610391531537),(1718,98967590600758),(1719,5111523776171343925250159546908719),(1720,932356186829086859),(1721,123705594740790),(1722,120960977551507),(1723,127558516859049),(1724,70730204160228680669446282),(1725,139102986313901),(1726,1121529913046163637),(1728,1288079523287638030),(1730,76472970792326687394119834),(1731,968382784556294282),(1733,8265082710607321956496),(1734,873796744135131270),(1735,1094498968695120058),(1736,1094498968359354514),(1737,14020088509751536091181),(1738,1094498968963571890),(1739,1094498968963571893),(1741,8966135553749580988562),(1742,124258102919302),(1745,124259244040358),(1746,68916852324294334302339214),(1748,1017931727178678406),(1751,15369691343),(1752,14430101654),(1753,1062978719373934731),(1754,127557778923686),(1755,136905372745894),(1756,1139547611231772898),(1757,129207784546474),(1758,34155069304961331884171281),(1759,927828394320977935),(1760,34156139337732942140547119),(1762,8264843975289668640829),(1764,19647110851798349423779854),(1765,1085496717980573866),(1766,14631485530),(1767,1661890389269217327),(1768,7600923336362504347663),(1769,163425616307353245215308726278),(1770,106113140523062),(1771,9298276039463032750258),(1773,9298280541963685331113),(1774,810742502202261534),(1776,864790096045736000),(1777,9298244509318241452204),(1778,1017931177355690118),(1779,133606434980006),(1780,133606435258534),(1781,995415378779332754),(1782,1139539913509134509),(1783,104576695564622343550132250),(1784,9298140877039728304144),(1785,9298140900131283918875),(1786,72846340947976033335263408),(1789,1139543212648366256),(1791,12322906976431257542726),(1792,12322906976431257542670),(1793,8634062630277010899082),(1794,136905573851303),(1795,1139547611231781052),(1799,968389379210018962),(1800,8412728724089973784721),(1801,1080981022584717456),(1803,1058466873409249419),(1804,594281947880267333963476230187),(1805,1094498969366208720),(1806,136905372827824),(1807,128108340109522),(1809,1139547610761617589),(1810,10604142622),(1812,8892357587952868163778),(1813,9335174027362191507637),(1814,10603913246),(1815,9187577554575019221164),(1817,12765628834750780792858),(1818,9298140884736309698590),(1819,990912328639144093),(1820,1139544860908757149),(1821,136905574211819),(1823,13355929156955920621615),(1826,9298212923638247186507),(1828,136904365695145),(1829,8117274542246028476477),(1831,8892344068353730928655),(1832,127558516957352),(1833,129203220398110),(1834,8634058125027780444298),(1835,837756402579759239),(1836,1080977166776803382),(1837,129758144315435),(1838,1058460825156141226),(1839,8855419025868774957083),(1843,16175112368),(1844,1012654900665982928595003260938),(1845,13356005721448725102634),(1846,1117024664151195814),(1847,869281595943796752),(1848,8707921672960638042284),(1849,8966180598540001484974),(1850,8265069165717538734161),(1851,9298240006267967209642),(1852,1116991675178483832),(1853,12765628834200420999194),(1854,13355924648408021327914),(1855,37783211917454912755327005),(1856,15237492540077366697998),(1857,124806650757288),(1858,708167596529302829295919685654),(1860,9150566931049000927325),(1862,1099011914909573335),(1863,133605361377415),(1864,990912328102273181),(1865,1058466323049701515),(1867,139104932765880),(1868,136349105971216),(1869,8855148803289835233310),(1870,15200680128819680116784),(1871,86869069873182),(1872,16644784218),(1873,16913465468),(1874,16712081592),(1875,981870484633411611),(1878,8265123242997524987979),(1879,98967590600819),(1880,1053944571010342955),(1882,1121528813534429352),(1883,1121528813534380079),(1885,14630674522),(1886,963853886832238615),(1887,15033327712),(1888,27505239328232134907518993),(1889,2031858),(1890,32342344752912628957028366),(1891,711654509138894875),(1893,117657944973335),(1894,708167596529302829302429630511),(1896,1900739),(1898,1094495120404390089),(1899,12322780866295170981919),(1901,7933045814281496510598),(1902,1139544311555645621),(1903,1441214007528095791),(1904,1441187618913443865),(1905,16711688361),(1907,2914801762269296582678),(1908,1288072927291629590),(1909,2398328957001978265617),(1911,2040037),(1912,37782879876059934434238478),(1913,102266662445195),(1917,122408351372412926619615298),(1919,3579082731498989117471),(1920,123315045737123898500644930),(1921,1058470171944280203),(1922,50180385215554181418736295569766285346),(1924,118479157797546218477649944),(1926,12987070839973862924305),(1927,212947450041573385342862573574),(1930,1044959370243588263),(1931,136905574195384),(1932,1121529913650045097),(1933,16644964464),(1934,11584825526706659303450),(1935,136905507086517),(1936,1855545175393927247),(1937,927827845169397776),(1938,3579078225698459213853),(1939,96723363809133160428929071),(1940,136905506693301),(1941,1292568831210217497),(1942,2398346975798534291481),(1943,12765583798204147130397),(1945,1103507265045233832),(1947,8707655931444491026493),(1948,837719562094108699),(1949,4612122917624860860447),(1951,118477903405421912725274630),(1953,8855491110951476633678),(1955,136905573728425),(1956,136905573605529),(1958,9298212975316300472413),(1959,71032804635587153011163306),(1960,1945623766286172220),(1961,616566986052623280678301663376),(1962,626468692683038006252437831874),(1964,8043645193034236928064),(1965,1139547611097333965),(1967,1026919682966642856),(1968,1288061931101593614),(1971,34156102417216046910119953),(1973,8892353066758370107560),(1975,3579078221848289452046),(1976,9335174025712588300477),(1977,9335169500120178032760),(1978,9150666048726998777990),(1979,73450656238788712510881960),(1981,6369300612288459074867893543829551),(1982,8855491099955487432747),(1983,37222562414920511100912505753277169711),(1985,41875550106091177529371455989481717774),(1986,136351924568119),(1987,16644522042),(1990,9150566947541339070491),(1993,864778550166159376),(1994,871585959134056320822714048603),(1995,9298275991627162722397),(1996,9298086840441269624910),(1997,1288055334031769617),(1998,9298240005716868702286),(1999,9298239962829606887517),(2000,940910601039015841510602686524),(2003,309519165554827403298573901846),(2004,86446239720610822038478870),(2007,9298212957725321977899),(2010,1058470170803527819),(2012,1135039612953567401),(2013,10552519497145680912398),(2014,136349643333656),(2016,581900130890490747562029564038),(2017,8855139796093801996316),(2019,9150512881256066572303),(2020,8043618171438351753274),(2023,1585335794821455960),(2024,8855446057364291846193),(2026,11585118260681968443421),(2027,1117016415599001616),(2028,9298276039463033086162),(2029,34156102444244244965580829),(2030,981871590654828571),(2032,76171182131329593450250374),(2034,1058466873409659027),(2035,100949475383920686996774982),(2038,1139544310817661106),(2039,1116979029519302672),(2040,614091710621479301175191879814),(2042,72846193301955953345216706),(2043,9298023790046486437952),(2044,7084401006901038776476),(2045,133605830647955),(2046,856725236946700783730016108570),(2049,936862535571259531),(2050,133605092925590),(2051,8634067138824709456011),(2053,1761475),(2054,16175112400),(2055,990912328303599755),(2056,968387732358381702),(2058,8117553796213143863435),(2059,133605092925647),(2060,13355924648406880313391),(2062,8966171583096624423118),(2063,74962256271182567629209734),(2065,114852565058373786924490781),(2066,8966144560948835942604),(2067,9187523452546557943868),(2068,777497073694557694128294322202),(2072,9298280541963685740718),(2074,1139547611231649944),(2075,121510465020111),(2076,70730204160229230425260170),(2077,460557220555862572927285731382),(2078,16309051578),(2079,1414215499172503602),(2081,623994322211665750065668341808),(2082,76473450479738995181469900),(2083,1058470171273437386),(2087,5111761502069282085085689812615227),(2089,16644915306),(2091,9297807599670978142223),(2092,3394610782212584628246),(2103,309517351981630540618521722909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8a363c6c71dbd 0xc2c6e448d38406 0x11de23b841891bf 0x23864cf850912e1) (w 0x23be14e89dd0e75 0x1ca247c48f1319 0xa345a648fd8ce6 0x157c1b78c829227)) (q (w 0x24662238e5c8abf 0x1342492c35f0721 0xa3449b44d189ca 0x2e844b5492d937e) (w 0x24fe26886929267 0x3b5a4a9ce3510fd 0x24a24aacee91576 0x39d44cc495f9b8a))) (q (q (w 0x10ac2c4496d9642 0x15b24b9cda3169e 0x24ec1e849778a72 0x259e254849d12ce) (w 0x24b414685e3125d 0x123a496c6190c26 0x26fc4308887011a 0x228c634448f92d6)) (q (w 0x228e53189d70252 0x1a8445180d50d99 0x23f43a5874d151e 0xd7c32685ff0a7a) (w 0x2a3c44588730f02 0x19bc3a5874d1146 0x224c38240d58a7a 0x13842c886530fa6)))) (q (q (q (w 0x1e046ae86a104a2 0x1bc43f2816702ca 0x19dc71681291146 0x7fc29e866f0ce6) (w 0x239c5c9835f072e 0x24a206ac67701aa 0x220b3c92312ee 0x1e8c38183851f36)) (q (w 0xa2c46944e19e1a 0x11cc0048b7b0af2 0x138447d825f070a 0x23d444988e9015e) (w 0x25341df44e18a72 0x178c3b68416877f 0xb9c38f851b0a3e 0x1204243850509de))) (q (q (w 0x1fbc2bc857717ea 0x19bc33987950f46 0x14e433b88f511d2 0xc540cd8824882f) (w 0x3b7c04282df039e 0x4dc1c280091422 0x2784381817702f6 0x1ff41df88fb082e)) (q (w 0x21bc11f88fd09c2 0x224c474866f11fe 0x35442488eb11ea 0x21633b88f31502) (w 0x1af400482870405 0x2a3c35a83851aba 0x1e6c02b817513c2 0x2e745d98bb50f46))))) (q (q (q (q (w 0x3dc27980fb09ea 0x2a044798539010a 0x224c474886f047e 0x97a042c67711ea) (w 0x1182270c1df19a6 0x67c76544ef88fe 0x19dc276886f09eb 0x16461c280088a0b)) (q (w 0x194e1c281a316f5 0xfee30a83fb0409 0x411485e31226 0x1b9c389871903d6) (w 0x29041ad81f90d9e 0xa345088edf045e 0x275c3a586ff15ba 0x194c2c8800182f6))) (q (q (w 0x21427088fb0a0a 0x224c42488f511d6 0x19dc11f886f11fe 0x23f454080d50cde) (w 0xc1418f8526810b 0x3a92114c6591e2e 0xa041148f77041e 0x1a6428b85b31bc6)) (q (w 0x23dc33788ff10de 0x19dc27688fd0b0e 0x86c27a80008453 0x1ef420b8e6b11e6) (w 0x8a447d828d0406 0x23f42c1858711f2 0x224c474866f10de 0x633b88f509da)))) (q (q (q (w 0x46be8c0b1eed 0x23f428b83850012 0x23dc276866f11fe 0x2d8447640018cee) (w 0xe140048b7b011a 0x358c07b81768453 0xd7478281cf15fa 0x2a1c381839706b6)) (q (w 0x68c479435b93c2 0x23e41adc35b082e 0x224c47488fd1bd2 0x19dc47d828d11ea) (w 0x224c474835a882f 0xd6e146867711ea 0xf4422b84531c95 0x2f04390814901ae))) (q (q (w 0x8e40e0864b108a 0x39dc5ed8c59042e 0x7bc1ad88cf0b0e 0xa34476841703ca) (w 0x245bd808d0112 0x16ec11488fb070a 0x23fc47e869903ea 0x23ac47b84ed0cde)) (q (w 0xf2c81c40898cee 0x52418c84cd07d6 0x235c1a340d7829a 0x2404688ed01ae) (w 0x161c65482cb00ee 0x35b41b483851afa 0x23fc42480010112 0x19bc33b84ed10de)))))) (q (q (q (q (q (w 0x35404288fd0a2e 0x633b88e51502 0x23ea042c6b312a1 0x111c23740899d4a) (w 0x290443f40d788e2 0x2e9a0a4c9991392 0x15545db41f59012 0xc660f88cc08453)) (q (w 0xd6e1e386610e35 0xda61e384bd1b09 0x5220bc5bf0c51 0x165c659445788b2) (w 0x196c260864689eb 0x149e1728ac88a0b 0xf02021c6750085 0x195432143c18796))) (q (q (w 0x5619080148b2f 0x372a018c4950061 0x128c4b342338466 0x1b9e1e588b68ca7) (w 0xd6a270c6b309c1 0x402c6c3435b879e 0x1c1656590068de3 0x3862389cacb2029)) (q (w 0x14f48374719865a 0x1bde00986f68e37 0xda238fc6b3102d 0x40343054369879e) (w 0x182e7778cfa879f 0x14aa3b6c1731d09 0x3b442d1452b81ba 0x1f4e0dc8ce68b47)))) (q (q (q (w 0xefa1ebc3b107ad 0x2c29343bf8d66 0x202614788a68a4f 0x10fa2bac0810ae9) (w 0xf0c1ad438f871e 0xa2600b828886b7 0xc0a21fc49b0ab9 0x15b402743038a72)) (q (w 0x6ee09e81ba809f 0x1fc14589dd02f1 0x2e6c1df8af28abb 0xdac74143bf9c3a) (w 0x114c703456d86de 0x110c0bd48178d5e 0x228e2b686ae8887 0x14b2453c0030d5d))) (q (q (w 0x1bc219ec33d0d4e 0x36a46d183e70016 0x274463c846c8d4f 0x234e31d84fc916f) (w 0x23321abc3571b25 0x415c446437386e6 0x23364cf8199035a 0x292246bc0831029)) (q (w 0x4f460e48fd88f6 0x259e22c89851d5a 0x20c44681951035 0x259c4064979811a) (w 0x16c02f8cee92cf 0x260e122864692f7 0x57a2bec6570af9 0x249c49489231eb2))))) (q (q (q (q (w 0x263e17687dc82bf 0x188a3fcc7f90a3d 0x17dc44f86270422 0x82442b42119b76) (w 0x19c4412462383e6 0x34cc28f4857907a 0x258409e89089323 0x4f473d499590f2)) (q (w 0x8ee779823a9337 0x192a0aecb1b02b9 0x289a167c4c9059e 0x104444449a393d2) (w 0x22344c9891d1372 0x259c48749a792e2 0x259e43f8963132e 0x23844d4ce451325))) (q (q (w 0x25d2470c971137e 0x41124bac7371662 0x100c25749ab8422 0x189431486010e62) (w 0x30746f849b3875a 0x34c42bc49bb92a6 0x30124ddc4111376 0x171a130c05904c2)) (q (w 0x3a8453f90530822 0x270e46f88329383 0x20f24e4c3511e59 0x270c47949d38ce2) (w 0x275629c89709387 0x2766443808d12d5 0x1e8c4f083991541 0x277625a8c6893b7)))) (q (q (q (w 0x2b34425835f1239 0x285632e8e389403 0x1aba4eac9d512c1 0x100c1e8865b0672) (w 0x3e7251ac58109fa 0x28e630c861508f6 0x133e29784cf0a61 0x13d62eb84f50bbd)) (q (w 0x16022ebc9f50af1 0xf042ff80310f82 0x24da1e0c5b30936 0x1f062998539164a) (w 0x190a4faccb90bb9 0x11ec49145258a4a 0x11ec48b4a4d9262 0x161c60584f494a7))) (q (q (w 0x105e152841694b3 0x192a53dc65909cd 0x14b46c680d9038a 0x13145f1842d09fe) (w 0x29ec27a4a81940e 0x15ec23c8f00952b 0x93435e4aa38aee 0xe540ff86a11aba)) (q (w 0xd4481341ff872e 0xb861fc82e0849b 0x1a865f1874909fd 0xf6c25990030f49) (w 0xf4430086b08e93 0x400c53747a598ee 0xf9c3c984e314ea 0x11bc2248b509557))))))) (q (q (q (q (q (q (w 0x21dc4418a7508da 0xc555862e8893 0x2afe441887716a6 0x21aa224d0370891) (w 0x2afc1e284951796 0x4092224c4490d76 0x1124001854b0a92 0x23e2224ca851106)) (q (w 0x23ec42487fd1ece 0x2afe0018ec29107 0x13bc2d680411a01 0x1b843bb8b090166) (w 0x10614e847f15ba 0x24340948ec71095 0x180c59944ef9d4e 0x85632a82148dc3))) (q (q (w 0x249a565c6730095 0x23c2566c8310616 0x11fc3cf4acf9e72 0x2bce14686168f3f) (w 0x29bc237805f2021 0xb842bb4a6f9412 0x1e641cb83950af2 0x1bec4eb86f30e96)) (q (w 0x2d2c0014af7869e 0x21940c4881895f7 0x19c45cd881895ff 0x11cc4b68009054e) (w 0x4a477889bb011a 0x203434c84590fee 0x374a4ddc7fd0a2e 0x4c4096824104d2)))) (q (q (q (w 0x38cc2e58b4d0052 0x298c3da8add1bfe 0x2fd43cc879d1566 0x200c40a896d0bc6) (w 0x1044406854708b2 0x4b63168cfe8053 0x203425b83870ffd 0xb9a098c9bb0822)) (q (w 0x16cc2398479166a 0xfa42bb86750ce2 0x1e643f28f950af2 0x203c401813114c6) (w 0x20342a3869908b2 0xa474041318ffa 0x25b45fa8fdb0f32 0x20342a38459102a))) (q (q (w 0x26ec0c881308053 0x1d3c56340298052 0x6ac3fb87f30252 0xa63fe80290332) (w 0x200440c86811725 0xbdc1298e1c8263 0x1f6434f81310ffa 0x20544f086cb0fca)) (q (w 0xac42f0879514c6 0x104409989491c66 0xa4400835f0a7a 0x4c62fe85d88053) (w 0x90670e84511735 0x3f5413782fd11e5 0x1bec37f8a690e4a 0x21fc147807f1ec2))))) (q (q (q (q (w 0x94e4cf899910b2 0x122c3cc8cc7137d 0x49c7b08ba513ae 0x1aec366426980fe) (w 0x3a6c44688871442 0x1b62134c0af04d2 0x1ac137817b0fae 0x2e945438703009a)) (q (w 0x1e8c2f785ed0e7a 0x286c1478a2100fe 0x2104433884f1086 0x94c13488611f86) (w 0xfe42f84269815e 0x8644a784db0906 0x1004697869f0af2 0xd642a38ae9066a))) (q (q (w 0x1bec5478a69024e 0x1fc7b089d70f32 0x15041fe85f28433 0x100430c8a270ed2) (w 0x26fc245828f1012 0x1c943cc821912b6 0x1bfc4eb8a6915ba 0x1fc0938f610df6)) (q (w 0x2c1435d88848433 0x221c1ac85470916 0x2bc10c8e9b111a 0xac09c86d08433) (w 0x5ec0bc843d0046 0x1c0c3728d0904de 0xfe603f828f150e 0x7f417a81cd0b61)))) (q (q (q (w 0x1a0c1fe8efb0f62 0x1e8c3e884010c32 0x210c147807f07f2 0x2104433884f10b6) (w 0x9a410c88611f86 0x7f20e6c0af04a6 0x1efc30c41fd8d06 0xc5a10cc3fd07fe)) (q (w 0x27e410a8eef05e2 0x161c7fd425380b2 0x1a6222806884d3 0x3302178c47b1779) (w 0xbd62c383e10de2 0x12fc1e18edb1089 0x18ec24b88a68787 0x322481284fd0066))) (q (q (w 0xfe63d283c507c2 0xfe4200c5650de9 0xd3c1a88865138a 0x24d41a489af12b2) (w 0x10f6435800287f3 0x3daa108ccab0421 0x87c36244459f72 0x94e13082528907)) (q (w 0x12de2fa8c6f2089 0xf9c26dc42b1ae1 0x158451e4541a022 0x172e09e85228acb) (w 0x1766145807f0405 0x33322f7c655102d 0xd458345f1883a 0xe541408f368da3)))))) (q (q (q (q (q (w 0x2e3c1be46d98732 0x7645ac46f58d5e 0x1d3e7b88e2e8e7b 0x1ce433680ed0635) (w 0x73c3678a2b0d7e 0x387218dc0c705ae 0xb8c47f869d0bc2 0xd4435a86bd0626)) (q (w 0xa04474889311ea 0x12a171c291052e 0xb8c07b83139b62 0x23b43a587e505c7) (w 0xccc040807b13e6 0xcb4111831b170e 0x23a444988f506a2 0x1ce6148829701d2))) (q (q (w 0x23b403c807b05c5 0x1d2c3f2873b02f2 0xcd43a089f30e02 0x3a41a8832d0e72) (w 0xb2433980fe85c7 0x1ae418a872d0dd2 0x31c16b831b0d7e 0x27cc0bc833300f6)) (q (w 0x1d2c111821d13ae 0xd4417183971ac2 0x3fe474889311ea 0x189415082a51ad9) (w 0xb5416e869d0bc2 0x19cc51182c90b66 0x19f439742d58626 0x18cc26f829d0c2a)))) (q (q (q (w 0x23ec2f18b450d3a 0x31c35f872d05aa 0xccc476807900f6 0x2a3c56e873b02f2) (w 0x1d343a889d713e6 0x1574004832d0e96 0x3a4474889306a2 0xa7407f88fa80f3)) (q (w 0xd4403c8d13072a 0x18b47528ec280f3 0xb561828ea481ff 0x22540f88c6d04fd) (w 0x148c47884c50e0a 0x1a7434f85c50a66 0xb5447f8a250d02 0x1cc16480bd019e))) (q (q (w 0x1af447d872b01fe 0xa0414b829d060a 0xe5410b821d05ae 0x1d2c19a83331a26) (w 0x275c5348ab7151e 0x224c03c81770df6 0x157400485c311ea 0x1e0c0bb407986a2)) (q (w 0x1e61a88079044e 0xe5444883f91e35 0x19d403986770462 0x2dba067c671126a) (w 0x1cc33b823102fe 0xe43b740ff8cea 0x25ba164c587163e 0x2a9440c86db00a2))))) (q (q (q (q (w 0x64c0c781871b62 0x3a8433b82310206 0x241c3891b01fe 0x19c41c189350712) (w 0x26dc10b8d0e80a3 0x1814513826d0816 0x1cc40c8fc70516 0xb56338896f0cea)) (q (w 0x13fc25a8f2f15fd 0x2be05783871236 0x9ac75182fd12e9 0x2bc16a426b8906) (w 0x2acc4f489351d42 0xc3c067874b14c6 0x246c1c183890012 0x19c4028883d070e))) (q (q (w 0x2be33b823101fe 0x26dc588878f04d5 0x27a449a80ff1d42 0x33c3a587b513e6) (w 0xe0c1c48009061e 0x14441e83871236 0x33047a7426b8ce2 0x28fc13681e5042e)) (q (w 0x65c40c8fc70516 0x2a9413585871b1e 0x36c44b78003015e 0x19d403986770462) (w 0x24d407f89af12b2 0xc3c067874b13d2 0x246c1c183890012 0x19c4028883d070e)))) (q (q (q (w 0x367427d8d90815f 0x25bc2058b4e84d7 0x26dc5888e7d0b9a 0x41c13585830b0e) (w 0x19dc11880af0212 0x3fc750867500e6 0xc3c067874b0f6a 0x246c1c183890012)) (q (w 0x19c4028883d070e 0x3c6c1fc8330815f 0x289c138828d05fa 0x19dc11889b71622) (w 0x2448d867500e6 0xb2207fc671126a 0x2bc03b80ff145e 0x33c3a589e913e6))) (q (q (w 0x24028883d061e 0xe1c1c483831236 0x19d403986770462 0x19c444580518ce2) (w 0x11cc2c0896c815f 0x2b543118b88819f 0x11441e8825319d2 0x3fe50e86b317a6)) (q (w 0x2e042ff86572049 0x60e2628b6f0306 0x37a41c483ed18b5 0x2b5c0c1426d93ce) (w 0xe2407f4183898a 0x1acc70e8b9b0e62 0x322207fc1830006 0x22ec1e8840311a6)))))))) (q (q (q (q (q (q (q (w 0x18ec63a80b68593 0x2ae478f85ff088a 0x3a9410785b304da 0x40c415081e285ab) (w 0x9b410782d50b4a 0x16cc55c8f1f1d4a 0x12cc07f426d9dde 0x3bbc1368df51736)) (q (w 0x14435985b3129a 0x19d403986770462 0xf4469582c880a3 0x9044a685ff1572) (w 0x3fe2d986b31cce 0x9b60f18e831b6d 0x9b415082ad0715 0x3a9478f8eef041e))) (q (q (w 0xb5678a85a48593 0x19dc11882c901fd 0x144196867500e6 0x187465183d08593) (w 0x3fb432e8b2b19da 0xa9413b898f1cf2 0xb5e6bd89af12b2 0xe2c15983731cf1)) (q (w 0x242a16ecd7b05ae 0x289c35687230bc2 0x206473c807f0cba 0xacc1568f730012) (w 0xb8e1408381056e 0x1e2c2d48cbb0879 0x1d2a189c4530c3a 0xe5c36d8ea10726)))) (q (q (q (w 0x11041a483791516 0x39e432e83130d5a 0xe2c15282a104ee 0xb7429982e3126a) (w 0x222c19686770462 0xa044d7895900a2 0x1cc2c389b70b06 0xb8e33882c90cea)) (q (w 0x2e0429683e119c5 0x219475084c5138e 0x1e40908127027a 0xaa41538819126a) (w 0x14444586770462 0x161c4db89af12b2 0x3a8c338867500e6 0x3a82189c2c905c6))) (q (q (w 0xcc6672831b9d82 0xf1c66d902502f9 0x19dc1188331078a 0x26bc4ac867500e6) (w 0x289c3918a691ef6 0x19c44db888b00fe 0x5f619680510592 0x102c0be8a070635)) (q (w 0x289c39187b70b9a 0x2a8415b881900fe 0xc4c0048b110906 0x161c4db82e31d46) (w 0x1cc33b82310b06 0xb24445832d0cea 0x5f614080510ce2 0x2c446dd8d8f07a1))))) (q (q (q (q (w 0x32244d78959042e 0x3b046cb8ea085c7 0xacc15688191cf2 0xb8c3628aa1056e) (w 0x19dc11882dd1d46 0x222c196867500e6 0xa0402886710592 0x3f62159c00902fa)) (q (w 0xa15bc4c51516 0x1cc15982b70d4e 0xb244d789590cea 0x8c40be8c890ce2) (w 0x188413c42b38cee 0x9e61f388c91b46 0xb5c11383511d45 0x9e44b780030e76))) (q (q (w 0x24d46cb8ea1027a 0xa8415388191cf2 0x5f415982a9054a 0x19d403986770462) (w 0x14433882c91116 0x9e61a8822682fb 0x3022153c1a51549 0x9e44ef82ff05f6)) (q (w 0xe0449a82b386a2 0x19c44458ea1027a 0xade1648ea300a2 0x20641a482270e75) (w 0x24d43008ac10d62 0xadc650838107a2 0x26bc4ac867500e6 0x19dc1188c8902fa)))) (q (q (q (w 0xb244458ea1027a 0x3dca113c0510ce2 0xf4430086b116ae 0x26bc4ac8ca10716) (w 0xa9c74442b79912 0x3a8433887f91302 0x363c60d84b51d46 0x19d403986770462)) (q (w 0x234750813d065a 0x25bc028888b0012 0x287a153c2c90ce2 0x24d4445813d04f2) (w 0xadc75182a70ce2 0x25bc1138009011a 0x19d403986770462 0xb244458ea1065a))) (q (q (w 0x2a92113c0510ce2 0x11cc24d80e90e66 0x144445846f1b62 0x8c41f386710592) (w 0xb24750827d0cee 0xade06b83d0854f 0xa9c7518ca104fa 0x89c1f38da30d4e)) (q (w 0x26bc4ac867500e6 0x8c464486710592 0x3fec29642278cee 0x8c411384c51b36) (w 0xcb433a80730cee 0x14b406c8b6e844f 0x3a3c3b742a7898a 0x8c42628705054e)))))) (q (q (q (q (q (w 0x1cc2c386710cee 0x1e4c11842a78cea 0x36c59e42d78cee 0x260432d8fed0d5e) (w 0x13f427f83d30f86 0x206439884ad154a 0x19dc1188473183a 0x4f44d78959065a)) (q (w 0xb5c4b784111116 0x19d40398587136e 0x89c1538ea10ce2 0x18a216ec2c900a2) (w 0x277c75042e382fa 0xb244458227054e 0x189a189c0510ce2 0x1edc4e0831b8bc2))) (q (q (w 0x140c07483130df6 0xb5c16e82e30b36 0x161c2c186770462 0x89c153867500e6) (w 0xc6a16bc2c902fa 0x2ca440c89c10e62 0x266c44487910102 0x256444584590822)) (q (w 0x161c4db8583135e 0x89c1538ea10ce2 0x12d4164805102fa 0x19dc11882d7097e) (w 0x222216ec67500e6 0x3fd4237840b00ee 0xb744b783e70966 0x3a8416b84b5097e)))) (q (q (q (w 0x19dc1188227054e 0x144445867500e6 0x19c416489af12b2 0xa9e1f38a6e844f) (w 0x405c25942d78006 0x18a216ec00305ae 0xcb44e38a050b36 0x89c16e84c502fa)) (q (w 0x19c41648959135e 0x19d403986770462 0x1b6c0938cca82fb 0x13fc6728aa501d2) (w 0x5f42398ed50a0e 0x131429980511116 0x25644d7822705ba 0x19dc11886710592))) (q (q (w 0x1a4a028c67500e6 0x914324417d9306 0x5f427f42278d26 0xf440bec4bf0cae) (w 0x195c11384fe848b 0x2c4c34b4227897e 0x132459e42c98b7e 0xb8e32a85970c8a)) (q (w 0x712189c0ef13bd 0x2e04084810702aa 0x206a18dc4c516de 0x342c1cc89bf053a) (w 0xcd617180588663 0xade1f38daf056d 0x13f21b9c793097e 0x260c34a43798e8a))))) (q (q (q (q (w 0x12fc70f82268727 0x366c18d8742844f 0x15f427e43e7898a 0x166c50243f987a2) (w 0x166c167443d89fa 0x4e221ec4fd087a 0x1ee0bd817700f6 0x1b4a220c28f0949)) (q (w 0x180c35845078d72 0x14cc61045a586de 0x16fe298852d0816 0x102c3cc8c2f0a51) (w 0x4840bc885113ae 0x4ec01046058b7e 0x2cc6ae835d018a 0xcac1cb817b02f2))) (q (q (w 0x278438186e5151e 0x14e42bc87a30f36 0x3d82010c07f0516 0x158230acfd514d6) (w 0x16cc2d143bd877a 0x124c2e8461d84be 0x38e1de80e28927 0x289a060c0810181)) (q (w 0x27845ef43bd814e 0x14842f087950c4e 0xd4429e89490266 0x188e1e387488c43) (w 0x2e4c2b58aa91051 0xa9a312c9e10e06 0x271c16e46298936 0x32140198b528c93)))) (q (q (q (w 0x160427e84e30c92 0x1cc67e8fbc8c93 0x19241f08b5305ae 0x192641588350b02) (w 0xd7c413837f1051 0x14f43128f5106b2 0x3bac2c888268c4b 0x634414881f0182)) (q (w 0x20b4312881d034a 0x12b43f9882b0c52 0x13fc074883f0c92 0x17fc33483050c9a) (w 0x2082312cb0b1d4a 0x13fc5f187130e1e 0x18944188b53097a 0x129c41a882b15f2))) (q (q (w 0x215a253c6490942 0x192457c84a7129a 0xb72253c82b106a 0x36c16846258a9a) (w 0x12fc17684ff146a 0x160471484a11fda 0x20d425386258c4a 0x36441046499056)) (q (w 0xda438984ff17c6 0x160471484a1097a 0x129c41588350a9a 0x38a42da8fbc8cbb) (w 0x20ac41a8cd914e2 0x192432e8073094e 0x192633a8072894f 0x9ac54a800300e1))))))) (q (q (q (q (q (q (w 0x302c4e682271b52 0x4c0058d3d0b0e 0x94c4c48ab880e3 0x20dc241883f0cbb) (w 0x1cc411828d00e2 0x20d433a8389015e 0x20a425388391056 0x20941c3882702e6)) (q (w 0x19f676a8b5280e3 0x20dc81a8483107d 0x2bc5a78d0f0006 0x1cc1c48823051a) (w 0x55403180610cea 0x5cc414882500e2 0x129c41c8387104e 0x1a065a5864880e3))) (q (q (w 0x45441b8d0f0c91 0x11fc41286811062 0x1fcc4168823157a 0x27c04e805b00ba) (w 0x1c403b805f011e 0x209c41484a71072 0x28bc410405f870e 0x209433a807319d2)) (q (w 0x19d4412405f80be 0x113c16b407180e6 0x89c2dc83d116a6 0x20c2047c533049a) (w 0x30420581211696 0x1fcc3a5857511de 0x2fbc7088395105a 0x1a3c34b8657060a)))) (q (q (q (w 0x17c40f882b106a 0xd44253883900e2 0x2762c08829104e 0x1cd4708829d0fe5) (w 0x11cc04e85ad044e 0x197441f808f0b02 0x209c414882b106a 0x215c253883900e2)) (q (w 0x1d2c76f859080e3 0x2dbc074817713ae 0x207c41484a71072 0xdca047c07100be) (w 0x2aac41e862f0062 0x23c00188250ce2 0x2092047c82b106a 0x30602f809d8086))) (q (q (w 0x25542c8408f811e 0x3a4205882d044f 0x2d4c5a583d307b6 0x4a441889c716de) (w 0x207c4158835103a 0x936090807100be 0x3594001849505ad 0x30412682d78a9e)) (q (w 0x23e4158835011e 0x23c1af82d71039 0x20ac41a883f1052 0x23c1af881d06ea) (w 0x20a44158835107e 0x20ac66c8a70811f 0x306047854d106a 0x2d240858bc907bd))))) (q (q (q (q (w 0x304001849511aa 0x20d40478a710a9a 0x1642047c05f1056 0x29d2060c8250c22) (w 0x20ac41a882d202e 0x207c0608828849b 0x934253883900be 0x274038808f0b02)) (q (w 0x2774418405f80be 0x23e33e800280e3 0x276040811d0ad5 0x1c2060c37f00bd) (w 0xf4c55b84fd138e 0x49c39d88c70df6 0x207441f87f3103e 0x69481a81ad0332))) (q (q (w 0x17c4158835011e 0x11cc41680c1104e 0x14bc72b810a80e3 0x140427e8c8501ba) (w 0x231c60e83d30816 0x1fcc709881f024e 0x6940d68199103a 0x1c423984a7105a)) (q (w 0x23e060882700be 0x113c1e487730961 0x17c038808f035a 0x2bec0214071894e) (w 0x13f406e810b1cae 0x231c20583d30a02 0x11fc040812710a2 0x66440e87f3103e)))) (q (q (q (w 0x1c42c081a5035a 0x20942538839105a 0x10e060882700be 0x1c6021882b054d) (w 0x29d43c984bf0c91 0x20ac41a804300e2 0x10e41289d3104a 0x2a4a038cde700e5)) (q (w 0x1ca047c5350a6e 0x36e403940c18bde 0x155c2a99024823b 0xb5e6ca8072849b) (w 0xf263fe808111d9 0xf6e40c808112dd 0x19dc467821f11c9 0x166479943df8462))) (q (q (w 0x129e0778042892b 0x16cc81882d30b11 0x15d632580728aaf 0xeb41d78b691275) (w 0x17be0cc886e8b33 0xd4e1a982c10665 0x1ca324cc1100e5 0xc602464b9486)) (q (w 0x129e2538ebc8cfb 0x1a0612f8f1f04d9 0x1ab62c3843f179d 0x197e64d865f1715) (w 0x1b4e23e8a5b0ad5 0x25aa374c2fd066d 0x2abc039472b91ae 0x1cbe2c38a7a8e5b)))))) (q (q (q (q (q (w 0x1ca262c4c500e5 0xb3403942cb8596 0x196632c8072859b 0x1ca322c64500e5) (w 0x191c03946438c86 0x161e2c380728c8f 0x162239cca2900e5 0x18f403945898c5a)) (q (w 0x190632080728c7b 0x1ca31dc63b00e5 0x196c03946558caa 0x12fe25f80728cb7) (w 0x1ca260c4c100e5 0x18b426944c38986 0x132e265807289a7 0x1ca264c4c900e5))) (q (q (w 0x2d2c03946578cae 0x1d163168b6a8e83 0x1ca3a4cb7500e5 0x30c40394769980a) (w 0x1b9e37380728ee7 0x1ca3c1cc3700e5 0x18b4642478b9936 0x1efe4a680728f1f)) (q (w 0x1ca3e1cca100e5 0x2d6c03947d793ce 0x1fce5f980728fb3 0x1ca402c80500e5) (w 0x15440394809908a 0x203e46e80728aa3 0x1ca40bc62d19f9 0x2b54039481d9a56)))) (q (q (q (w 0x208e64f80729043 0x1ca415c62d19b1 0x333c0394831938e 0x210e3168cd6906b) (w 0x1ca422cbab00e5 0x238c03948579406 0x216e6cd807290b3 0x1ca435cd9700e5)) (q (w 0x313c03944e789ce 0x229e65f80729117 0x30fa305c62d0c15 0x38ec03948bb8c5a) (w 0x235670d807291a7 0x1ca46bcaad00e5 0x2f3c03948dd9bae 0x242e747807291c7))) (q (q (w 0x1ca49ace8d00e5 0x363c039493b9c0e 0x253665280729293 0x1ca4bacd9100e5) (w 0x273403949839a7e 0x263e76a80729313 0x1ca4d7cb6f00e5 0x16403949bb9dba)) (q (w 0x27064fc807280b3 0x1ca4e3ce7300e5 0xf9403949cd968e 0x274e687807287cb) (w 0x1ca4eecb2700e5 0x18b43af49e79e32 0x27e65c580728ebf 0x1ca501cfed00e5))))) (q (q (q (q (w 0x18b47614a1d9fe2 0xe00180729453 0x1ca502ca0500e5 0x281c0394a35a03a) (w 0x28fe78f8072940f 0x1ca521d02500e5 0x28bc0394aa9a07a 0x18fe31f8072945f)) (q (w 0x19a213ac62d04e9 0x10bc03946698c5a 0x165e2cb8072885f 0x1ca555cab900e5) (w 0x37a40394aad9e52 0xb4e1698072955f 0x1ca01bc03700e5 0x18b449f43bf877e))) (q (q (w 0x13862708072927f 0x1ca114c62d0451 0x18b44b945058a0a 0x2a6654c807292e7) (w 0x1ca268c62d09a1 0x223c039457d8afa 0x133e31684ce911f 0x1ca224c44900e5)) (q (w 0xc5c039426184c2 0x2a065408072862f 0x1ca52cca5900e5 0x29ec0394a15942a) (w 0x85610a807294f7 0x1ca167c2cf00e5 0x2a5403945258a4a 0xb7616e8072952b)))) (q (q (q (w 0x1ca19ac33500e5 0x100403943e787ce 0xbd617a80728803 0x1ca134c26900e5) (w 0xfe403941838306 0x9ae135807287f3 0x1ca1c9c39300e5 0x94c039437386e6)) (q (w 0x5f60be807284a7 0x1ca1e1c3c300e5 0x3fc0394ab9a00a 0xb8e171807281ff) (w 0x1ca18dc31b00e5 0x18b41ba443d887a 0x1896312807286eb 0x1ca316c65d00e5))) (q (q (w 0x9340394245848a 0x197633e8072849b 0x1ca33ec68100e5 0x1ab403946818dde) (w 0x197e32f80728d5b 0x2672039c72f00e5 0x1314701458b8b16 0x14f41ac82ba8ddf)) (q (w 0x131c27f42bb8266 0x2af625a899a8e5f 0x4cc1a7853b0bad 0x21fc4fb86168baf) (w 0x6ac25349f7910e 0xfee1fd861695ab 0x23b256bc67511c9 0x2ba647c88fb1fce))))))))) (q (q (q (q (q (q (q (q (w 0x2bee1f681ef0b51 0x27c257fc38310dd 0x2e42078c0f10a16 0x281c26284471502) (w 0x239c1878d0a888f 0x29bc25f8a7493e3 0x28945148c4309fa 0x452540c8eb11ee)) (q (w 0x2afc5124b058106 0x2c1e0cf80f2957f 0x1a4c347829d02d1 0x18a45f784e511f6) (w 0x11cc47588f70f26 0x2acc04e41698b02 0x16cc2ea462993ae 0x342c4724b0b8b5a))) (q (q (w 0x23ec08b8901070a 0xe64195829d118a 0x2c2c34b80b7060a 0x23b4314874b0f8a) (w 0x11cc473819f02d2 0xdd42c087fd034a 0x28a433982310346 0x63443788eb11ee)) (q (w 0x139c32b8bee86eb 0x11cc0a94b118b0e 0x18b46b381a51202 0xc46b28b1111f2) (w 0xdd447288eb11ee 0x54e47d81a30ffa 0x23c422f854f19b9 0x1d2c090813d1566)))) (q (q (q (w 0x21bc1a88d1311de 0x2c4614e847f031a 0x2c44480856304a5 0x2c460d187fd06ea) (w 0x35ca589c37700b1 0x21bc0d183c91622 0x23ec0a988ed031a 0x83c05b415391ca)) (q (w 0x1efc2d98ea51bea 0x2c4647588f7033e 0x54e0d2815306ea 0x68c1e44b179502) (w 0x6344378a1f1637 0x1ff2590cb1711ca 0x14b4090873b0346 0x6344378231098a))) (q (q (w 0x21ba593c3750a9e 0x2c6e58b818d1636 0x13b458d8b0702f5 0x21bc59088f1164e) (w 0x2c1e58b88ed031a 0x275c3a5819f13e1 0x6944728153160e 0x2c1e0a98a2293e3)) (q (w 0xa0414e80e311f5 0x1d2c1ca82d90692 0x287c44e89d711f2 0x160422388f1027a) (w 0x1ff447688e5061e 0x21bc58b81a30792 0x158c0d288e7031a 0x54c4f8890106ea))))) (q (q (q (q (w 0x2c1c11888f711d6 0x153c55f40e3833e 0x18a43a541539502 0x2314239832b13e3) (w 0x54c51283850b02 0x21bc540830f11da 0x68c3fe80e3031a 0x54e0cf81a511ce)) (q (w 0xdd40a981a51621 0x178c2c688f882a7 0x90c00083fb11e2 0x16446286ed1202) (w 0xc41c28add0e4a 0x2b4c37f834905be 0x23dc449817b148a 0xcb40c6886f11d6))) (q (q (w 0x23ec14e837501c6 0x68c3fe81a511ce 0x3cc0a98a810cf6 0x67c3fe81690462) (w 0xe145bd81a511ce 0x21bc0d180e31502 0xc46b24169831a 0x2a0447588f702d2)) (q (w 0x117c07987aa82d3 0x3a4471b840b098a 0xb644f887288b1b 0xdd40718c4b0caa) (w 0x694473829d033e 0x11fc0c6886f0792 0x54c47d816911da 0xb62394c1a30ffa)))) (q (q (q (w 0x67c0c6886f13e2 0x11fc0d288e7053a 0x54c47d816911da 0x175216cc1a30ffa) (w 0x1d2c3e2839916ca 0x63443782d90c52 0x11fc0d288e7053a 0x54c47d816911da)) (q (w 0x240216cc1a30ffa 0x163447887290002 0x694071832d06ea 0x23b423f886f0792) (w 0x1ff40a988fb02d2 0x63416c82310346 0x15fc02040e3833e 0x15ac07186ff1aca))) (q (q (w 0x23b41e482d901e6 0x239c0a988fb02d2 0x68c3fe81a5033e 0x63443788eb11ee) (w 0x38e1538a248083 0x16920a9c0511f0d 0x54c4ac8c891516 0x19c40ef89350caa)) (q (w 0x5a633b82310cea 0x54c4ac82dd0b49 0x8c433a867103be 0xce417142d98cee) (w 0x5a416c893b11ae 0x19dc11886750c06 0xb6416e826082d3 0x19dc118867503be)))))) (q (q (q (q (q (w 0x1aa216cc1690766 0x77c130893b04b6 0x263c370425b8c06 0x96c0a985a51516) (w 0x8c40b483b305b2 0x5a60ef86750cee 0x75c70e82a11d69 0x96e64a8c8683bf)) (q (w 0xb6616b80db135d 0x2e0452142e390b6 0x229a2bfc8f7098a 0xb8c2c6c1591216) (w 0x1694402857e8b4b 0x15fc2c6852c8aff 0x26ba2bfc4c505c6 0x18c485889501b2))) (q (q (w 0x18e2628a070a5a 0x15fa2c6c4c50f25 0x60c54645a58b0e 0x2e9c5fa886f11f6) (w 0x1fbc3f6870314a2 0x3a4299869f0fce 0x23cc2c688ed135e 0x3394424835916a6)) (q (w 0x20c41f08a8b1202 0x60e475806311ee 0x21bc1c18c9d11cd 0xe4c15e88ff004a) (w 0xd640c1864d0c8e 0x23a444988f511ca 0x166c4d78533098a 0x2d4c4798ce51092)))) (q (q (q (w 0x15fc1f08a8b1202 0x23ac03188f71062 0x102c4aa82c480c7 0x1bdc43788951852) (w 0x13142d28063070e 0x3a441883d31216 0x18e2c688ed135e 0x6a44248dbd0ff9)) (q (w 0x47451241838082 0x1dc420c84371116 0x1184653840b00a6 0x145c4748893139e) (w 0x11ec30785c300c6 0x13cc65840538b0e 0x8c40298ab30f32 0x82c6b6405380c6))) (q (q (w 0x28fc6db861d1d4a 0x154412d83d0823b 0x96e2c38cab0bea 0x18c2c3811d1449) (w 0x3dc02988fb08b2 0x3f52029c0630462 0x1f7c12d89011ab2 0xa4414b8a690e96)) (q (w 0x1cec13186fb13ae 0x6ac3fe83c911ce 0x23dc47588f50352 0x3dc0b980f308b2) (w 0x212409380630462 0x23ea08ec8e50082 0x14c479811d0306 0x18c0b980f311ca))))) (q (q (q (q (w 0x18c27b823080a7 0xaa4120405380a6 0x60e0cd87fc823b 0x52e0a5814f1129) (w 0x3a942ff82f304d9 0x267212dc2a50542 0x2e439e42639302 0xa4609688468173)) (q (w 0xa5e5008b55126d 0x3942150c67511ed 0x76e0ed85950b26 0x78454c81711a85) (w 0xb163a58ce083c3 0x78220cc53317e9 0x29e20edc1db0542 0x3fd20f0ca770a9e))) (q (q (w 0xa860ed8623083e 0x11aa172ca0d05c9 0x1fc220fc093141a 0x1ffc7d4846b827a) (w 0x2e241b9454f9016 0x11ac4ef437392e6 0x2e2426083d088d7 0x2c7436880d70b12)) (q (w 0x76c01a85ab0762 0x2614235890e8aff 0x107e0ed841e8b1b 0x240a2c9cbbb0f45) (w 0x15fa14bc2971402 0x374086803d0076 0x11c403884348aff 0xd401e803b0016)))) (q (q (q (w 0x13341e584d3021a 0x15e2086c0dd0afe 0x34e221ac80d1be2 0xf4368847108e6) (w 0x15fe29c84d3806a 0x4142a085871b39 0x150608684fb0762 0x43427d803b00e1)) (q (w 0x150606e85410216 0x134a2cac3810369 0x134e43f887d1c6a 0x3aec444857f1239) (w 0x3a42c6854f00fe 0x13ec01a84710816 0x43406e810b09a6 0x2b34775454f896a))) (q (q (w 0x1636478880b124e 0x1fc145830b15a5 0x240440d89370b4b 0x16944944623907e) (w 0x15fc479880d1066 0x153c1bf858d0c46 0x2c942ca800909a6 0x3a40858a0915ca)) (q (w 0x138c06e84d1096a 0x43427d85410f1e 0x1f041b6898089a7 0xc141eb8a910af2) (w 0x1f042bc436d83b6 0x8448043d79252 0x23d444988e911e6 0xf5c1458ad306da))))))) (q (q (q (q (q (q (w 0x11cc4eb874b0f32 0x99c03f8ac902f6 0x10ac2c985788043 0x11cc00e880d1be2) (w 0xe140048ac90042 0x1e3c1e584d106fe 0x2b7c277851e803b 0x15e482c890e86db)) (q (w 0x840ce836c87af 0x11cc55b8799086a 0x3ea456486fb13ae 0x8626884b504ce) (w 0x230c44c853910f5 0x8400484db115a 0x3aec3c783cb003a 0x8657282a6803b))) (q (q (w 0x1aec3c783b1003a 0x745928020803b 0xec407484d3020a 0x1e3c27180dd09a2) (w 0x7608684fb0a82 0x7440e981d50ebd 0x3741d881050043 0x7460ed810d0a82)) (q (w 0x15fc0e9c6751201 0x150425a8ebb1d7e 0x75606e81d10216 0x7546d185cf0d55) (w 0x744085803508e2 0x1e3c27180dd09a2 0x2b8c08684fb0a82 0x43427d801d1a4e)))) (q (q (q (w 0x5ec74d89f6803b 0x1e8c3ce870315ba 0x17840f281490af2 0x14bc2ee8b890a66) (w 0x16c02e897b0012 0x2c7403b842709b6 0x5260ed8b7708e6 0x5240e081c50bbd)) (q (w 0x2ddc01a8ff5141a 0x7425e8b1d084e 0x13ec06e83b101d2 0x368a00ec1db021a) (w 0x13142c4814995c6 0x1a9a0e8c10d003a 0x162427d81d11ae2 0x74600e810d098a))) (q (q (w 0x16240e884290291 0x52600e810d098a 0x2b8c3178b89056d 0x7461d884fb14de) (w 0x232431d868f015d 0xec425f82b7080e 0x82c34a80ae83ab 0xd1a15bc1f30b3a)) (q (w 0x22347c18b450692 0x2bc3b48a8f1c6a 0x1864228844f0f8e 0x16a45c485ad07a2) (w 0x3a6c320863b056e 0x29402e80091b52 0x2c0ea807700b6 0x12cc506888703a2))))) (q (q (q (q (w 0x21bc0a480dd097e 0x11cc43f801d110a 0x4341d884fb14de 0x2472052ce2503b6) (w 0x23920eac99308d6 0x102c33a88f108d6 0x16246d48d71070a 0x12d4074803b0de2)) (q (w 0x43427d801d014a 0x4342c48da30292 0x1a5474c42b7803a 0x7cc516820b0ffa) (w 0x3c6a1b6c1e50b3a 0x46c56e8693125a 0x5ec1a386ff06e2 0xdcc2d6807700ba))) (q (q (w 0xdfc053836d0b52 0x246d486410c76 0xa845378473070a 0x42c0a6819b097e) (w 0x29415b80dd0016 0xec408684fb003a 0xec4172414d81d2 0xdfc0d942e583b6)) (q (w 0xadc25f814d05ca 0x3a820a6c10d09f6 0x101c5558f8720b2 0x29bc22783d10ad2) (w 0xec425f84b50a66 0x102c6b841b383b6 0x298c7d4851b0012 0xf5c3d187990e06)))) (q (q (q (w 0xa541aa86bc85cb 0x2d345a2807b0402 0x1c0c56e8a8f18ba 0x1e8c3ce879b1be6) (w 0x3a842bc8ccb04a6 0x2614405890d131a 0x250445489871316 0x29bc2398a0d05ca)) (q (w 0xec425f82a1096a 0x674493407b83b6 0x2b7c4c98df1028a 0x3a845378253141a) (w 0x262c4c2890d131a 0x1ec1d884bf0542 0x374005810b0366 0x52405282b7029a))) (q (q (w 0x3a408684fb003a 0xbf43fe420183b6 0x186438c828f066e 0x26d417e8c0e85cb) (w 0x36d42d682e511f6 0x2d3c03b80a303ca 0x1c946b88009027a 0x1bfc2058a6915ba)) (q (w 0x7964ef846b0df6 0x3e1c29c82531239 0x102c20f42e5921e 0x804172846b03ca) (w 0xec425f82a1096a 0xadc0a681b300f6 0x13ec00e8149014a 0xa9a00ec0e9021a)))))) (q (q (q (q (q (w 0x4341d8801d08e6 0x43415b84bf03a2 0x4341d8862e803b 0x12fc06e802080f7) (w 0xec400e846f14ea 0x76c08684fb00f6 0x6bc33a80408043 0x28a2052c49d073a)) (q (w 0x41405281498d26 0x29d425f84e50042 0x13ec1d8807b08de 0x860ed801d021a) (w 0xec453a8a29097d 0x741d880e303b6 0x13ec293407b821a 0x24fa052c10d0042))) (q (q (w 0x29d425e84bf0236 0x4341d8807b014a 0x84005810b003a 0x52203dc1db01ba) (w 0x29d425f84e50236 0x42c03d80a108de 0x13ec00e80210016 0x76c06e83b1021a)) (q (w 0x292449b401d82fe 0x24a449789311206 0x1e1c27c4021909a 0x29cc47f407b8af6) (w 0x2d342b78f0c814b 0x33ac30d866681c7 0x3ed41688b3d03b2 0x70411b88091a9e)))) (q (q (q (w 0xf1c4e985871046 0x38e24580e2821b 0x23c447287331201 0x84208dc86f11e6) (w 0xf420a4ccf503b6 0x76c538414d83b6 0x6ce0ed8a8a835f 0x2ea20e8c1db14e9)) (q (w 0x76c57c41e583b6 0x8460ed878a8403 0x3a150c1db1801 0x76c46d400f83b6) (w 0xb960ed8816856f 0x317a1aac1db18c9 0x76c672436d83b6 0xf460ed885686e7))) (q (q (w 0x36921ebc1db18ed 0x76c3ee440783b6 0x134e0ed8d84883f 0x251a26dc1db1c21) (w 0x76c25944e583b6 0x13e60ed8df48967 0x193a2a0c1db1305 0x76c521454f83b6)) (q (w 0x15be0ed8b528ad3 0x15822bfc1db0e61 0x76c217456183b6 0x92e0ed824a885f) (w 0x28322c6c1db1ebd 0x76c1b2459383b6 0xa260ed828886cb 0x78a2cac1db1ea9))))) (q (q (q (q (w 0x76c45b41e383b6 0xc5e0ed83168b4b 0x1e922adc1db0ab5 0x76c4d945cf83b6) (w 0xf060ed83c08c37 0xb72311c1db1355 0x76c2b242dd83b6 0xfe60ed83f88acb)) (q (w 0x18b2136c1db04d9 0x76c312462d83b6 0x9160ed82448c4b 0x197a126c1db0499) (w 0x76c33e462f83b6 0x76e0ed825a8c83 0x8c212dc44f079d 0x22fc1ca43cf898a))) (q (q (w 0x1d2c1c787630c9f 0x1aa1c7c2870fca 0x1c04058817902c2 0x7f4137406b8dc6) (w 0x1b7c3d7806b0e4e 0x179c2f287630e0e 0x136430b86190b1e 0x8a0b0c28f0432)) (q (w 0x6dc01580c50a0e 0x9bc0bd81790166 0x2a1c38186e51a12 0x286c2bc81610fa2) (w 0xc040f54161851e 0x3140fd86bf0e2a 0x5e405981b70056 0x1c0c372826f02f6)))) (q (q (q (w 0xa3c0b087a3150e 0x1c9c37180b082c3 0x88451886ed009a 0x1b54022404d851e) (w 0x944103811100d6 0x286c2bc86170c32 0x1f1405880b302f6 0x27a4371870114a2)) (q (w 0x1aa022c28f0e4e 0x15e408880230daa 0x1c04528817b1436 0x284417c87ac8047) (w 0x18641bf891f14e6 0xed41db87530f9e 0x8c059406b8772 0x241410d806b0dc6))) (q (q (w 0x114513826f0dda 0x5841db8007076a 0x1e03b804d051e 0x247c50882fb11d1) (w 0x173410f890506fe 0x1edc380874b02f6 0xe9c391872713d2 0xc0447440238756)) (q (w 0x2b4c17c88e8808b 0x9bc1bf891f008a 0x8e0118a27120a 0x3b5c0748db11271) (w 0x1eec381877902f6 0x19dc49e83a70f7a 0xdfc48f4045874a 0x9b2011c023051a)))))))) (q (q (q (q (q (q (w 0x19c44ab8e23022e 0x253c2f0895b02d2 0x170c022882f0046 0x3a9418287fa809b) (w 0x1112035c67112ae 0x2c68188e1d0aae 0x247c058867112ad 0x253c2f0826700d6)) (q (w 0x170c022882f0046 0x24f2011c04d0d32 0x746d840458cee 0x144482404d8f26) (w 0x234011406b870a 0xe1c07f88750502 0x19dc4828957127a 0x2402886750ce2))) (q (q (w 0x24f2011c93900d6 0x8c059c677009a 0xea41d385ca8047 0x16cc16a80fe8223) (w 0x19dc2c38957127a 0x8c4a586750ce2 0x13449c402380d6 0x253c1c388750c22)) (q (w 0x19dc49e891f0046 0x5860f7807080d7 0x2512035c06b1195 0x273c0418803032e) (w 0xe9476b887508c6 0x15542b44169874e 0x1784355865d0aa2 0x5a43ba87b70b8e)))) (q (q (q (w 0x24e41d583a70caa 0x1ae1bf806a82d3 0xb8c2c390191295 0x2adc3db81111282) (w 0xe9c1d28ed70eea 0x21d20fdc9050756 0x1ac33a81fb0706 0x5a44ad41fb9196)) (q (w 0xa3403589050906 0x5a6011894f1196 0x1b140a682171b75 0x20742c3895b101e) (w 0xa340b4894b07ca 0x19c44ab81fb123e 0x8c4a783a30cea 0x116403589051196))) (q (q (w 0x2cc49c4045808a 0x273c49c4045808a 0x1e4407487771b62 0x241443a811108d6) (w 0xe9c1d283850712 0x114011894f0752 0x256a035c677127a 0x20c45cc859b1556)) (q (w 0x24e44e787750f6e 0xb8c2c3894b009a 0xeac1d383a5070a 0x255c0228023129e) (w 0x24f403589410ce2 0xb8a035c6750cee 0x532059c587070a 0x227c5978a950896))))) (q (q (q (q (w 0x213c2c389e7103a 0x146c5cc853d1296 0x11743ba8ab70f6e 0x2504001858108e6) (w 0xea41d583a7074a 0x24e40228023129e 0x24f4316895b009a 0x19c44ab86750cee)) (q (w 0x8e03589450746 0x20c41c283e10489 0x1ac4a280230f06 0x19c433b8957127a) (w 0x23a41d180450cea 0x116260888e8047 0x1372035c5471729 0x7942964111869e))) (q (q (w 0x195c66841698842 0x17e42188ae703a2 0x107c27a872d1b76 0x15d44ba82ef0682) (w 0x2c3eb820d0c86 0x161c01c8011001a 0x10fc1e8403980e2 0xf1c40488d50c7e)) (q (w 0x1b6a0f2c7d70b0e 0x2a847518ea11cfe 0xe1c0d1864d1ca6 0xe7c4e382b90c8a) (w 0x8d431387a704aa 0x5341e88dbb0942 0x12d40f284cd05ea 0x443eb820d0072)))) (q (q (q (w 0x7c4005800d0b0e 0x2d9c0a641fb80e2 0x139c2dc8a950cae 0x1f5c106858703f6) (w 0x78a0fdc0710022 0xbd409883d118d6 0x794266804d0006 0x340fd83e50072)) (q (w 0x1f5c10685870016 0xc527403980e2 0x2aa46dd804d029a 0x1c41c2827b1292) (w 0xe42c38d9d0fae 0x81e261888e83f7 0x11bc0e8843f19a2 0x86610681bf0862))) (q (q (w 0x4c4ba81e50999 0x2aa44e98dbb0432 0x1c41c2827b04fa 0xe42c38d9d0fae) (w 0x1a8c2c0403983f6 0x794226821083cb 0x211400984cd12ea 0x100c20283e10862)) (q (w 0x274c396814d07ba 0xe41d685871b76 0x7ec32b88d283f7 0x6fc21588e28433) (w 0x75c73685c1007e 0xfe1d685870c1a 0x2cec218800b07dd 0x1cb426184bf007e)))))) (q (q (q (q (q (w 0xf1c01c8dbb13a6 0x8642c381fb100a 0x1ddc76b8a7e807f 0x394c727817b0dfe) (w 0x13fc1c3858101d2 0x35dc1f789750fe6 0x2cec24a87970b6e 0x102c39683d31b96)) (q (w 0xf1c01c8dbb13a6 0x190c0fd8809100a 0x86401f862f0b0e 0x17047288974846b) (w 0x1cb411a860d03ae 0x161c0fd83c71b76 0x235201fc03f0432 0xfc009843108ca))) (q (q (w 0x7ec01c8dbb13a6 0x2cbc1be403f8b0e 0x16041cd833908ca 0x17f432d86af05da) (w 0x2024402803f1646 0x161c39689d303f6 0x196c37a403f8072 0x12c40a681a3035a)) (q (w 0xeb42c082ed0806 0x1a8c001884483f7 0x4320fdc1fb100a 0x6bc32d89f90986) (w 0x7ec1f583dd029a 0xfc2e985870682 0xe41d685fb0bea 0x794201814c821b)))) (q (q (q (w 0x17ec08686451012 0x43601c83ad0b0e 0x16020f2c1d1113d 0x10740a641fb8c92) (w 0x7940fd83ad07ba 0x4343b9882303cb 0x43601c83ad0b0e 0xe41d6858703c9)) (q (w 0x11942c041e59046 0x7941e58805015a 0x79601c85871046 0x25220fdc58711a9) (w 0x2cec0fd86ad0682 0xf2c40488051116 0x174c0868587078e 0x33aa0fdc03f03ca))) (q (q (w 0x866168858703b2 0xe41d68c030299 0x33aa11ac1fb03ca 0x222c27c820904e6) (w 0x161c1e28cc1080a 0x174c0868039075a 0x8d40fd803f03ca 0x21c09d81788073)) (q (w 0x8c0758e68807f 0x43626d858081d7 0x3c3a09dc00304a5 0x31401683f700ae) (w 0x2ad44f786d7174a 0xb6011847b011a 0x2f9a02bc9e302f1 0x7966288427208e))))) (q (q (q (w 0x5ba0fdc4210299 0x2acc3f542359e56 0x532128c08d13ae 0x35d40ad4255897a) (w 0x13240e0415b8a5e 0x9ce5c6817684df 0x9f654d8c8f0299 0x2a6c27f8cc904dd)) (q (w 0x36ec2fd8823084a 0x9be2c387c304fa 0x4c26483c30421 0x199410c42118b0e) (w 0x7647ba421985a2 0x36ec11b821911ba 0x25d425f827d078a 0x2a6c1088fe10b0e))) (w 0x1d99992 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,995415378846400626),(3,354085007338062996816653443089),(4,1425454),(7,98967590600839),(10,139104932995150),(12,10552519497145680912406),(14,14161666199),(16,5111761502069503382960881009295424),(17,67),(18,2535548817783202240660741470543901),(20,356564514194065579107261063184),(22,2292172281940586827728500396671007),(23,127242025229758921382625287),(24,136904298848457),(25,132505111437510),(27,66801232139968733515202674),(28,129207717544050),(31,1288079526508879883),(32,15100780598),(33,123709487775768),(34,1121520566727778418),(35,9335133469124001595504),(37,14362820694),(38,1761487),(39,17780392065163277217908578819422519313),(40,16173719607),(41,581898014015454879361710415895),(43,2398328957551734112270),(44,1139547609687883890),(47,1013428126544494616),(49,120410952581174),(52,9887873682463994781706),(53,9187563984943539822621),(55,76472122120488911333630093),(56,129205905178738),(57,136904969724018),(58,1292595219824869423),(60,37782879758955349006303249),(61,29319698144469983294963734),(62,827035228701664509740657795086),(66,16711704688),(68,136901546606646),(71,117269494288334069109948482),(75,114363102011527),(78,100955858443749603603111953),(81,747788327911460538984306098190),(82,74957570217160815873015855),(83,1080969473349263407),(84,1753143),(85,1139547611097473229),(86,8707921672962785788108),(87,16643448862),(88,76171514199767613636616366),(89,1058466323385147506),(90,8855279414832968810608),(91,1121523863450353816),(92,1080978822420406449),(93,8154384215269987958920),(96,1139547608681250930),(101,155186539079191546771280519075977541050402),(103,1080984870673580113),(104,127242468005662085500534803),(106,7084261361771176714269),(107,113813212414094),(111,123314123386405015691821122),(113,37783101309056312618123281),(115,9003002017000365203609),(117,15089589791725851959306),(120,29319661219454987001913369),(121,117658348617751),(127,1121528812796248178),(134,1013430876666085521),(136,11584848044704326213661),(138,264946674421302480245042307086),(139,139104932995241),(140,2973983),(141,623989487689348250317785317398),(142,1121528812125151377),(143,9298212941231439978587),(145,123615100178952994481725446),(146,37783101309056312685486140),(150,1135044011469906035),(152,1139539913509404845),(156,117570471193471488694116358),(157,9335174017465445892210),(159,8892195436922919960721),(160,64985297241889629805297678),(161,716158662817660982),(162,37783101309046965024546833),(164,1085496717980836020),(165,986374640459890742),(166,116561924391106),(169,136355616604215),(173,66499000662538279307149450),(174,71032730812567764683939986),(175,4746638510286148821899364622655502),(176,1058454775425720434),(179,4543769840547211261093262703976465),(180,4766911016672049768654339180806282),(182,827016490425324027076103684110),(183,10551893424772149927961),(184,116010960453811),(190,1121514519010951282),(193,86321930878992),(194,139104932528309),(215,1139534415615557826),(217,1139532216458084546),(221,492781045625923436016862688577876807376910),(222,309519165923793816569373777949),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(230,623994323613861535828511416337),(231,14905419600110310195234),(232,1013426478418354370),(233,16912449651),(234,623987673119747942697870286870),(236,623996742056143385060990697586),(237,136905372344495),(239,1121528814205943981),(240,8302021228702559617179),(241,98967590600871),(242,76171182131347190535807111),(244,8855491120847081283680),(245,1324087979945549830),(246,1445705510245605390),(249,95668787273862),(250,4611951758295274070038),(251,1302574),(253,8670956119523740680386),(254,1621353596187115559),(255,7870515857365382719099762832277538),(256,1085491219483205826),(257,8782530966338704686193726175043598),(258,36271648728984866989113378),(259,1121520566324584562),(264,76171477279246317742243954),(266,139104932405362),(274,10994520702001000833034),(275,6899438108624562675734),(276,9335038907277064642675),(279,1771099123350428106766),(280,1753174),(281,1085496717980688557),(282,23878683284364725808521241),(285,6862999541770848927915),(286,1053937981860438154),(288,136905372573872),(290,75263565289806649399656562),(292,282282671080404632232341659679),(293,9187564039927309656240),(294,995415928601813106),(296,15237978922239650029599),(297,139104932823154),(298,8080642294216836841666),(300,2914878327861679611935),(301,9298244509318241820877),(302,8634058098081557733406),(303,136905372598445),(304,1139547609687761010),(305,9298276029017134923869),(306,86447051251253678101356591),(308,129203019341938),(309,559613884382768675350587162738),(310,1121528810447405224),(311,1139539912770633842),(313,2213875024314985824278),(314,75264524664628514315952243),(316,10588994084000791715866),(318,118211728736406),(322,4612231007314721120316),(324,1058470171944542347),(328,76171514199762114736406643),(331,1135012671697158205),(336,9298280541963685699792),(339,118211460325570),(344,309519165923766794971609792538),(345,37782289463144991911305242),(347,623997044324487271618218393794),(349,940939013525403961419945697309),(351,11585118260682304167978),(353,117570471175457090184601610),(354,226511810994236),(356,136905372598441),(357,102816485367922),(358,99517816004722),(359,1017931725836279922),(360,102266662445202),(361,1121523863517569138),(363,1017933926738837618),(364,1017933926738583666),(365,29319845736435871566487583),(366,8892326058906850181234),(368,3166841946426044148030950735741819418986127386),(369,1017933926738903154),(370,1135044011470069875),(371,517249969341432039186687935647780430217282),(372,128150416794022560659816468),(376,4169401058206027432006),(385,37783101309056312618377276),(390,100955858443749603603111950),(391,136352327991353),(393,10551947470167238500377),(395,9335173996571838972018),(396,124258304254087),(397,8375808215993789177970),(398,12987070839973862924367),(400,139104932995265),(404,136352328261784),(405,1441187618644942865),(407,74051318646374554720133180),(408,96723363809126563359187000),(410,76473745587108479151587442),(413,2398324453953180459022),(414,9335156003616356540603),(415,9298244509318241714379),(418,136905372827856),(425,11585073224685896048666),(426,76473745632143924931395778),(427,14020088509751536082989),(429,1139547609620979900),(434,8080628781218259935374),(436,9335038907827223019674),(438,626472924366164548418442690754),(441,995415927595483293),(442,123705595158582),(444,1121530462869315794),(454,34458075608697675058839570),(455,308306420481834130652701641179761158935505977727115298),(456,37783101309053562094321711),(457,75264635327069211141005426),(464,344407132494860755771806241352043730370712),(477,2434178864865653355518960026845218),(478,747788326361744865268194467854),(479,76171514199766510232281202),(480,9187564045425270448322),(484,927820691699654671),(486,1855545175393804336),(487,120410684145750),(490,16617114724944771795730637837180223498),(491,1139532215182966941),(492,1468220762355195910),(493,9150512881256066441231),(495,1053959973031501867),(497,12322785372643577421855),(498,139104932946034),(499,544759813907214513786699530354),(500,1585320401255915597),(503,963883583378350214),(508,75263565316830446589853810),(509,7464223873909382364845528995692578),(512,1139527816330846322),(515,8080606260471344087182),(516,5111761502069281994995005567393822),(521,57491443542417847953778846112267059206),(522,13578425000094364835885),(523,1121528812326477993),(524,1585388572453380175),(527,98968060395688),(535,616562451916671906465533198450),(537,1053955576194228362),(538,106394770294026689950908432),(542,1049456924771377266),(544,4169175852932669816849),(545,34155733428288628411514894),(547,66499000721097722068222066),(548,1013431422797365278),(554,4746638510286148794877766455779342),(555,1139547611097325760),(565,3357676757270472679446),(571,817074581993870206836018864138),(577,37782879758955350617096239),(582,13356510121307851415599),(583,5111761502069282085066998115336239),(585,136129065463146919049809389030130734678022),(594,1771099123350428106769),(595,1013393482733314071),(597,986395533261389980),(601,1085484072456282306),(603,76473450479738995382894798),(605,12470512451469814947858),(607,118211795902578),(608,120410819158130),(610,120410953375858),(612,118211661160562),(613,120410684416114),(614,981902380739747986),(615,8080637785666051260531),(616,1103501769634365555),(617,9335038905077571535002),(619,7707909931336695836263705259753531),(621,1013426478418247825),(624,1121528813467312242),(626,8302030249097497796802),(627,1121530463406276722),(631,8043618172539943247899),(632,3579060207453001211918),(634,1058470170803470504),(642,1139531116543623282),(644,12322934001327489499150),(650,2434136767347830231678982132613144),(654,9298086840439994327101),(658,623995533130323776481479319666),(659,7674777888649368551563),(661,70730278001249820706267283),(672,76473745632143924662911090),(674,1022662088029662530512739385375),(679,986399382491603098),(685,1013430326641885378),(686,2398346971400487780369),(687,1139534414541709485),(688,9335137998013873062076),(690,9335137998015416565948),(691,9335174029561348718773),(692,986406530122874994),(693,1288072926217814033),(694,1139535512979595432),(695,1013431426891710658),(696,10551947467966604615705),(698,124258908258418),(702,1121513419298103410),(703,1085484072456175761),(706,23757471843),(707,15772442738),(708,15705333875),(709,9150593986731289845789),(710,98967926169768),(712,1531950),(713,954878033860771985),(714,76473229078270016700874946),(715,1139547610090717298),(716,132506252238926),(721,1044959372726902990),(722,8744711567872341065870),(723,896344759624742151614636867626),(727,136902486646953),(728,1621361843598065704),(730,139104932995285),(734,1121528814138425517),(735,66196436950019579625201678),(743,76473450376141908490027165),(744,123314123386405014953541657),(746,111230030769548350676860982),(747,29319808793399880902328349),(748,1072086299601892661338254336017),(749,8670987641972487217325),(756,8855419053355559501905),(759,123708010577950),(760,71032730763038616022532234),(761,307042076882487431396084695084),(767,16712106225),(770,66196436693305054948745230),(772,129206173704365),(773,1135044010866090099),(774,1135039063399170220),(776,4169319980766740209695),(778,4611951758295274070030),(781,626470506219332373586554446000),(782,9187564040476729917613),(784,596749967690269139898234003485),(785,76473450479738995181469876),(786,9335137992516717527154),(788,15237978922789741256721),(790,1139547610023477362),(794,940939013525403965817992208413),(796,4612203982417885093917),(797,134705409843314),(798,134705409581170),(800,1121528812326420594),(801,134155586912370),(802,134155586650226),(803,134154512908402),(805,1139547609016713330),(807,1012731670813146649329471389730),(808,124258706907271),(809,1013426478417846350),(810,139104933027954),(811,136905641074802),(812,136905640812658),(820,1135044011469987955),(821,1135043461982617780),(828,1837534626315943990),(832,136901345615986),(836,124259243778183),(837,124523824041332732282282032),(838,1753203),(848,7933045794488676597790),(850,2535581007247792759327058047754287),(851,124259244040366),(857,16712081603),(858,14351864145614343323654),(859,132504641462417),(860,14499438098204019736582),(861,15771877406),(862,14315123789751604543522),(863,14942159955973048975366),(864,15089733908562725388294),(865,15089887040847405711394),(867,34156139337725794375401519),(868,279803768724178321057532600345),(869,3547451),(870,8855491084563197567006),(871,14499591230488700059682),(873,3579082724898160951313),(876,96722773211589328304087096),(877,16644276252),(878,3318029),(883,9335133493865563725938),(884,11584821020907001929754),(885,11806479219254303776797),(886,11142342353119804121105),(887,70730241089747271422132338),(888,118210788909194),(889,3416349),(890,76473561092630749182853276),(891,8634062628076712550547),(892,3023135),(896,3514655),(897,3547423),(898,1053963273782313099),(899,14499591248083033849922),(900,1765477032278016054),(901,3187015),(902,3186983),(903,120960977133715),(904,3219811),(905,990912328639283339),(907,3350823),(909,37782879876059936313393181),(910,3350827),(911,1139547611097563361),(912,2398346971951317467174),(914,3481903),(917,8855364976076176875535),(918,129758144053362),(919,120410952876179),(921,37782510941179011878084630),(922,37783101295536166142435376),(923,11585037196439035723823),(924,7158178972145177116786),(925,1288072926217846801),(928,986406529451376754),(929,66499000698567076326113426),(930,1135044010866016371),(931,3350845),(932,1017933926604423282),(935,76473745668177119258583212),(938,4169432579004432842800),(939,12323321301549594304543),(940,13578388967448719925321),(941,8855419042361449373723),(942,14942313105852063088706),(944,1080944184179867760),(945,15052993570294320398402),(946,139104932823221),(948,1139547610761887858),(949,454634856505781752285016908601761049657410),(950,86446239810705904330072086),(951,1116972981198831736),(955,3481935),(956,3514703),(958,1581102),(959,282280555275775397087943393298),(960,14020088509750529499165),(961,1013430327111688306),(964,132504641470609),(966,1562817794536857656),(967,981902930495455347),(975,13577312604387052888081),(976,711652314142883979),(982,36271648783038509220282407),(985,1597526),(986,3383659),(987,3416427),(988,9298240005718076661856),(991,136905372639346),(993,1139534964968824946),(997,202866405605456),(998,11142342363015744405542),(1001,262473513392659557448776220682),(1002,708169410360627974136431861807),(1003,129208187142258),(1004,9335020892325443477618),(1005,37783211994004011390222362),(1007,1441187618846343197),(1008,76473450488742895968469198),(1009,114363102478351),(1012,4169450593402942357552),(1020,3394610782210705539086),(1026,124259646742642),(1028,124259109585010),(1031,1121520566459342962),(1032,968389380619354264),(1038,1121525514261569650),(1040,1121528814138409074),(1041,129758144315506),(1045,119861197480051),(1048,120410953269362),(1050,777500097263769101223275757627),(1053,1044959372726878408),(1057,981902930294153331),(1064,2951834876848101343246),(1066,1012669107979486760398422941730),(1068,990912325082046578),(1070,8855401009271242760281),(1073,1139543211641249949),(1077,1017933926738862194),(1078,23878683279856727799078929),(1089,594281946773462707135102500895),(1096,11806425149669825175577),(1098,80273610948662),(1101,309519165923762284772831928334),(1102,68006025366425663801868302),(1105,9335151504415446753448),(1106,1058470171138973835),(1107,68312389324379838768627766),(1109,981864992377716826),(1111,309519165923762285324668370958),(1112,8855364983771751915550),(1113,9335151511563212128460),(1116,132505111232681),(1117,121510196109427),(1121,1134987379708313724),(1123,2951834874649078087697),(1126,9298028276053860540431),(1127,15705227370),(1128,10551947481162623344671),(1131,1139547610090455154),(1132,15975173132048042156074),(1134,9298276030114096889970),(1135,2398324453952106733582),(1136,6774948801943641015287354764525582),(1137,8671014667418609451122),(1143,34155069282443883503108113),(1150,37783101309056311812907037),(1157,120410952753266),(1161,111225787599529898595065903),(1164,129206643695786),(1170,37783101309053562094215197),(1173,1441253593973268539),(1174,7464550728467797665528642026471471),(1177,8855365002462174257199),(1178,1099002568590942322),(1181,1139547610761625714),(1190,1139534962686836850),(1193,9298167939323516395550),(1194,2914918868504595914774),(1199,8265006121920630620221),(1203,4746638510286148794878871739301968),(1206,1080987069696835665),(1210,1017928976990093426),(1211,37782879903088132489469969),(1212,9298028276052719427599),(1215,11142189240628413808657),(1220,1049459124130234482),(1223,986406529921523826),(1224,34155733486844772839186458),(1226,8043708259925788049435),(1229,104576031409769848825667615),(1233,15237492522483032907790),(1235,5111746641952664570115418902642702),(1236,9298212975317508284491),(1239,120410952876146),(1245,1139534963089514610),(1248,139104932528242),(1249,67705454140998943064186894),(1252,37781330205429360616488985),(1253,1630427866926506058),(1254,8338910223695174844530),(1255,12322934001327489499206),(1256,113813011112078),(1257,129206173646962),(1258,9298140911124588765262),(1259,3383583),(1260,8855364983772758269967),(1261,1589907020788990000),(1262,990912327095312498),(1263,1288079525166702614),(1264,3547457),(1266,8264979067335235330075),(1267,1121525511576952946),(1268,3383599),(1269,614084152805609036579018039327),(1270,34155733486838173420216342),(1273,3383611),(1274,71335294236808805858263178),(1277,539769061058762446553242501160),(1278,3579064711049407315990),(1279,1058466873409683663),(1281,1139528917520367730),(1282,1017931727380103282),(1283,990912328974811250),(1285,202864257859632),(1287,37783101309046414865981457),(1288,1441214007528063023),(1289,8855419025868775497821),(1290,1139531664151781490),(1291,136355549724784),(1292,136354475982944),(1294,614091105937023891002551746674),(1295,1288079525166702606),(1296,4169450602750334599185),(1297,2031703),(1298,2031830),(1300,2031731),(1301,282280554095039643588122443794),(1303,118208171499634),(1305,1288059732078305294),(1306,8634067138824910782578),(1307,2629947),(1308,7464550728467797728579036809797680),(1309,4611978784842518511658),(1310,1139543212648366288),(1311,136905372377202),(1312,1771099121151404851214),(1314,2398346971950243561486),(1315,3121505),(1316,37783101309056311880015901),(1317,12952387614),(1318,8855365002463449587776),(1320,3514721),(1321,8855274878243026100282),(1322,176478126571600),(1323,29319845686888028321480733),(1324,1121525513388982386),(1325,157786428899408),(1326,3121473),(1327,4612122915974116933661),(1328,707150362641645626),(1329,3383643),(1330,2892123),(1331,2398346971400487747601),(1332,3416379),(1333,2580767),(1334,27808651491859996669722653),(1337,4464621025927287545903),(1340,14765744323),(1341,1121525514999603314),(1342,309519165923766788373600247825),(1343,16644685902),(1345,14362869824),(1346,14362591262),(1347,3547439),(1348,16913186940),(1351,3416445),(1353,14315123807345938333762),(1354,9187537018878160076914),(1355,16644292638),(1357,14430003350),(1358,3579064711052628901902),(1359,136352327270455),(1360,16644571200),(1361,1010265462141132823407404638274),(1362,16644833376),(1363,15033172055),(1364,13087752306),(1365,139104932921458),(1366,136902151151730),(1367,129208186880114),(1368,2398346971951317434382),(1369,3383631),(1371,3416411),(1372,118211795402866),(1373,2744607),(1374,104579868404599722252656671),(1375,136354274689230),(1376,1139543210634641553),(1377,132504440135849),(1378,136905372442797),(1379,104576695564619044209549341),(1381,14362820723),(1383,981886976972283931),(1384,792729752825872427),(1385,2398328957551734079502),(1386,1013416022721683479),(1387,12483190842),(1388,15680295474736128606282),(1389,132505111175335),(1390,3481969),(1391,1135030266030686301),(1392,1139539913106604205),(1396,827016490425814922734827257910),(1397,130306826453197),(1398,7084382987553988771984),(1399,4612208495362153349176),(1400,14429659271),(1401,13577312604387119996975),(1402,136904834940982),(1403,47688082829932397457944366957449158682),(1405,127557778612359),(1406,2170465435547780508135207559380998),(1407,12952453150),(1408,11142315338119445266446),(1409,2398346971951317467150),(1410,264946674421302480245042307089),(1411,1013412181276549174),(1412,13577312602188029632529),(1413,111230362932546567190741046),(1414,2398346977998698528794),(1415,1080947480969355321),(1417,9335174018563480723570),(1418,14020088509750529450013),(1420,14020088509751603503133),(1423,129207784038539),(1429,139104060407989),(1430,3579078226246335963158),(1435,14698438810),(1438,103916332540050),(1441,1080943079768596527),(1442,14020088508102268911676),(1446,13577366650333239574576),(1447,118211393175694),(1457,927828388281180175),(1462,139104060407869),(1464,1139539913039519931),(1468,648548036309671951),(1469,783705503623798799),(1472,120410617782426),(1473,26296350451642499535708185),(1474,3394610777814538117142),(1476,14027399334),(1481,1441220604597829661),(1484,13356005721448725102666),(1485,136905372598448),(1486,1585320401323089943),(1489,32342381650910976496230442),(1490,3579064711049407315982),(1491,1288061931101593622),(1494,12765709902292852490266),(1495,3579082724901046837265),(1497,3579082731499056414794),(1500,1139539913509396685),(1503,13577312604388730871887),(1505,1585333595798102089),(1513,1008923428546789520),(1514,127557241716871),(1515,14430101651),(1518,16711491737),(1520,4612122915974116999197),(1521,14430126215),(1523,1058466322915647623),(1525,1085491219147604103),(1530,1585329197751697487),(1531,111225344855148633803726895),(1532,190771777732688),(1533,4612208495364301094992),(1534,139104932503705),(1535,4169450606599229603919),(1541,16711958697),(1543,94904624852840169098043423),(1548,1058466873409683661),(1550,2951834876848101343249),(1551,1585320400987488281),(1554,7489814993672769626129),(1557,4169319985712931749905),(1561,129758144512075),(1562,37783101309053012942479389),(1565,4612208486017445355549),(1569,16644694215),(1570,3394610782210705539094),(1572,2398346976348290105366),(1573,1139544860908806301),(1574,9298240006267967611082),(1577,14428987415),(1580,136904365957321),(1582,13577366650333239771216),(1584,120960977551387),(1585,1022604971449958754996294475818),(1587,14429634643),(1589,1139543212648267957),(1594,118211594150041),(1597,2744641),(1598,837768498281513018),(1600,14429085767),(1604,132506319511753),(1605,1558361475721682970),(1606,136904366022857),(1607,14430052502),(1608,3579082724898160984081),(1609,1085495067505336465),(1614,4612231007314788229180),(1623,106692315775975039995224123),(1624,1585329197751664719),(1630,1058466873409265803),(1632,15168250022),(1633,557129238521819793298523873311),(1634,29319808829428677921341469),(1635,1585335794821431325),(1636,14429634695),(1637,3579082725447916797974),(1638,8670987639222433071242),(1646,120960977158219),(1647,106397794988025603334725646),(1652,14429708423),(1653,127558516850856),(1656,1441220604597829685),(1657,136904768766126),(1658,1085496717980852429),(1659,34156139369243294581522479),(1667,136905372745902),(1669,1441220604597854264),(1672,1441187618846277661),(1673,1441220604597854256),(1674,9187523508080150651054),(1678,1139539913106366621),(1679,1139547611097555113),(1681,37782510941179012280967216),(1682,37782326473739374294351901),(1684,75260244465994681788629072),(1690,75264524164657480039145531),(1693,4612208486566060326968),(1698,1103511116020621519),(1700,981843547941068854),(1704,114363102478537),(1706,123616834470152191827386402),(1707,1288077325875011598),(1709,123615100291544634567647238),(1710,14020966716625669070901),(1711,117269494144196338226946082),(1713,122407096840658888262115334),(1716,2914878330610391531537),(1718,98967590600758),(1719,5111523776171343925250159546908719),(1720,932356186829086859),(1722,120960977551507),(1724,70730204160228680669446282),(1728,1288079523287638030),(1733,8265082710607321956496),(1734,873796744135131270),(1742,124258102919302),(1753,1062978719373934731),(1755,136905372745894),(1757,129207784546474),(1759,927828394320977935),(1760,34156139337732942140547119),(1766,14631485530),(1767,1661890389269217327),(1768,7600923336362504347663),(1770,106113140523062),(1773,9298280541963685331113),(1774,810742502202261534),(1776,864790096045736000),(1778,1017931177355690118),(1781,995415378779332754),(1782,1139539913509134509),(1783,104576695564622343550132250),(1785,9298140900131283918875),(1789,1139543212648366256),(1791,12322906976431257542726),(1792,12322906976431257542670),(1794,136905573851303),(1799,968389379210018962),(1801,1080981022584717456),(1803,1058466873409249419),(1806,136905372827824),(1809,1139547610761617589),(1813,9335174027362191507637),(1817,12765628834750780792858),(1818,9298140884736309698590),(1820,1139544860908757149),(1823,13355929156955920621615),(1828,136904365695145),(1833,129203220398110),(1834,8634058125027780444298),(1836,1080977166776803382),(1837,129758144315435),(1839,8855419025868774957083),(1847,869281595943796752),(1848,8707921672960638042284),(1853,12765628834200420999194),(1857,124806650757288),(1864,990912328102273181),(1865,1058466323049701515),(1867,139104932765880),(1869,8855148803289835233310),(1870,15200680128819680116784),(1871,86869069873182),(1872,16644784218),(1873,16913465468),(1874,16712081592),(1878,8265123242997524987979),(1879,98967590600819),(1880,1053944571010342955),(1882,1121528813534429352),(1883,1121528813534380079),(1885,14630674522),(1887,15033327712),(1890,32342344752912628957028366),(1893,117657944973335),(1894,708167596529302829302429630511),(1896,1900739),(1899,12322780866295170981919),(1903,1441214007528095791),(1904,1441187618913443865),(1905,16711688361),(1907,2914801762269296582678),(1908,1288072927291629590),(1909,2398328957001978265617),(1912,37782879876059934434238478),(1919,3579082731498989117471),(1920,123315045737123898500644930),(1921,1058470171944280203),(1924,118479157797546218477649944),(1933,16644964464),(1934,11584825526706659303450),(1936,1855545175393927247),(1937,927827845169397776),(1938,3579078225698459213853),(1939,96723363809133160428929071),(1942,2398346975798534291481),(1943,12765583798204147130397),(1949,4612122917624860860447),(1951,118477903405421912725274630),(1953,8855491110951476633678),(1955,136905573728425),(1956,136905573605529),(1958,9298212975316300472413),(1961,616566986052623280678301663376),(1965,1139547611097333965),(1968,1288061931101593614),(1975,3579078221848289452046),(1982,8855491099955487432747),(1983,37222562414920511100912505753277169711),(1986,136351924568119),(1987,16644522042),(1990,9150566947541339070491),(1993,864778550166159376),(1995,9298275991627162722397),(1996,9298086840441269624910),(1998,9298240005716868702286),(1999,9298239962829606887517),(2000,940910601039015841510602686524),(2003,309519165554827403298573901846),(2007,9298212957725321977899),(2010,1058470170803527819),(2012,1135039612953567401),(2013,10552519497145680912398),(2016,581900130890490747562029564038),(2020,8043618171438351753274),(2023,1585335794821455960),(2024,8855446057364291846193),(2027,1117016415599001616),(2029,34156102444244244965580829),(2030,981871590654828571),(2032,76171182131329593450250374),(2034,1058466873409659027),(2039,1116979029519302672),(2043,9298023790046486437952),(2044,7084401006901038776476),(2046,856725236946700783730016108570),(2053,1761475),(2055,990912328303599755),(2063,74962256271182567629209734),(2065,114852565058373786924490781),(2068,777497073694557694128294322202),(2072,9298280541963685740718),(2077,460557220555862572927285731382),(2079,1414215499172503602),(2081,623994322211665750065668341808),(2087,5111761502069282085085689812615227),(2089,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76210ccab904f9 0x17dc7f0844b1f6a 0x84410c85871536 0x70403288231992) (w 0x36ec6648a9b0422 0x2962032c5870432 0x161c10c842514f6 0x8ea032c26f00ca)) (q (w 0xb3413d81f303ae 0xb3c21e8575155e 0x2a6c03281c10992 0x161c10c8dbb1992) (w 0x25f433b88fa80cb 0x8664e089be83b3 0x3d3211dc4b718d5 0x337a137c53304a6))) (q (q (w 0x2f4c3a2427b8ef6 0x188a166cb9b04fb 0x8c1ea423b8476 0xec1f6807085ab) (w 0x397c79642ed9992 0xd241b383711262 0xc02c8f1a85df 0xce66bc8b4e85eb)) (q (w 0x20e447d82ef05e9 0xce40848887020a 0xbb400583ed006a 0x1644132896a85df) (w 0x3f3c26a851a84cb 0x1d9c1f485390e0e 0xfcc2c083d91332 0x276476b8e0108e6)))) (q (q (q (w 0x1ddc3cc83850012 0x1bec37f89d7156e 0x104417789bf04ca 0x221c19c896b0006) (w 0x269401a81050212 0x7c005898d09da 0x8c17689b507da 0x4161c388868017)) (q (w 0x2bea005c00b1991 0x5643b042658b76 0x19d447d415782ae 0x19dc4d7897c85df) (w 0x23ec33a88fb01b2 0x161c5eb843285eb 0x132c17187411702 0x23ec33b867512fa))) (q (q (w 0x1bba19cc2f50026 0x23ec33b897d17ae 0x1ce426585750b0e 0x4c00d800d05de) (w 0x28bc4be42f585ea 0xbd419c43418cee 0x221c0fa886085eb 0x2e9c53581108673)) (q (w 0x25ac70089b486fb 0x23ec33a83408737 0xe8e08380648683 0x342a195c30b0655) (w 0x13fa1d2c53914aa 0x25f41d3c1010992 0x1d6c1a48f2c8753 0x158c32a8c4b0d5e))))) (q (q (q (q (w 0x694498819f1072 0x245c3ad89c88757 0x241d589bf070a 0xbd447d84a71dd6) (w 0x67c41c8341110e 0x68c40a81a51262 0x6940cf8329060a 0x8661a882188653)) (q (w 0x20e41858eeb0b21 0x68c40a81a51262 0x221c0cf88fb094e 0x86478d43ab8682) (w 0xeac48b875b1e5a 0x20e4498832911f6 0x221c17a819f034a 0x86647d86750682))) (q (q (w 0x285c06a862d137d 0xd0417a898d0036 0xea4276821910c2 0x26fa194c1ab05de) (w 0x18b44da896b158e 0x3c6c4be8039009a 0x15c437d8ab70cee 0xea641c898d11f6)) (q (w 0xeae0bb803f01d5 0x218400d83290751 0xbd41a088870432 0x40427f421985de) (w 0x2adc21c85208653 0x311466586fb0efe 0x1434288853902ee 0x4043258839137e)))) (q (q (q (w 0x2f427f80e901b6 0xd04443898d134a 0x132427682191332 0x36e78d82f503b2) (w 0xd241bb8f2d1261 0x3f3c29989bf00b2 0x275c43087990aee 0xea60778177165a)) (q (w 0x36c1d483291071 0x23ec0ec84c91e36 0xd0444382f5131a 0x2bf206dc2191332) (w 0x8c35f43a98046 0xede01186c0876b 0x2a4a1dcc0230eb9 0x8c3b143c38046))) (q (q (w 0xf56011870687a3 0x1ae21f6c0230d69 0x8c17343f38046 0x1016011876a85cf) (w 0x356a20ec0231ac5 0x8c06544318046 0x48e01181228197 0x1a92219c0231e01)) (q (w 0x8c01244398046 0xb0e01182c2804b 0x17ca09cc0230271 0x8c027443d8046) (w 0x80e0118202809f 0x151221fc0230ba1 0x8c28a44458046 0x37e01180de8897)))))) (q (q (q (q (q (w 0x2a8a170c02305c1 0x8c57b444d8046 0x119601185d888c7 0x124a047c023011d) (w 0x8c1c7446f8046 0xe541828f468047 0x24c42bb87a313c2 0xdc402383671426)) (q (w 0xa023c6550692 0x16428b81d9009a 0x11e28b89bf008e 0x2420882510209) (w 0xd9e026896a820b 0x4162c389b5020a 0x102c20888231369 0xe1c12886cc871f))) (q (q (w 0x8e439642518012 0x9462f0838f04a2 0x102c2088fb51369 0x1934128869a8927) (w 0x124c5d984b50c86 0x2c353876112d6 0x14e428b8105059e 0x3f3c3cd8a8f0f32)) (q (w 0x11e1c281d9008e 0x4160eb859b016d 0xd1c08285870479 0x14e469d8349070a) (w 0x191c00989bf0c9a 0x383c18585750c96 0xdfc49888fb1022 0x2f8c05a84fd1072)))) (q (q (q (w 0x90c0118224816b 0x2e8c1ca83991bfe 0x298c2c289e10eee 0x1c743d487950f22) (w 0x104421f83b90a36 0x1940a689b5086e 0x269428083d307c2 0x14442868951116a)) (q (w 0x42a011c5390616 0x1d840248023070e 0x23ec25f84c9096a 0x11640018253137e) (w 0x24c441c851710ba 0x2174005832d06fe 0x8e42e83670a2e 0x221c27e83d3044d))) (q (q (w 0x102c214896b070e 0x26bc3b0853101d2 0xbd4262890b02ae 0x1dec4f0832a820b) (w 0x11cc251845d102a 0x10441c280090b02 0x5344b5800311f6 0x1941f0804d136a)) (q (w 0xdfc49889511072 0x14041e98105131a 0x123a0abc4ff097e 0xe1400481d9833e) (w 0x4144a881930c5a 0x1340ab80651e36 0x63c4ec859082af 0x1e443bb8dff019e))))) (q (q (q (q (w 0x26fc29c851b0282 0x266402382530046 0x26d4208800307a6 0x12d4026896b00ca) (w 0x26340ab850109fe 0x38020a0cf1b020a 0x6343958f2718f6 0x20e4085830b032e)) (q (w 0x55e10c896b11f6 0x26d40ab810303b1 0x26342c0803908e6 0x146a0abc00304a6) (w 0xb9c26a85e1071e 0xfa42bc84790896 0x275c55b8a8f0f32 0x40c4438ee90df6))) (q (q (w 0x3a427689a5021e 0x397c06d41d98a72 0x8c443810b016a 0xc12989bf03b2) (w 0x2664023896b0cf6 0x2478d800b02ae 0x24c40a0804d070a 0xe1c082898d06fe)) (q (w 0x8e0b984ee8017 0x24b2023c32108ad 0x5c20340b58c1e 0xf7429340db8852) (w 0x2842148b4e820b 0x55e260857c8283 0x1ff20ecc2310ce6 0x40ec47d4219828a)))) (q (q (q (w 0x19dc54188cf1512 0x86448042258462 0x23ec47c88e711ca 0x7642c982248433) (w 0x50423684731ae2 0x56400b84290142 0x19a429441d98702 0x764259815705ca)) (q (w 0x2842368d71002e 0x8a42a041d98852 0x6cc22b836d08a2 0x11b44e8801703b2) (w 0xe040a084290142 0x240452488f283b3 0x89647c88e51092 0x50411881d91445))) (q (q (w 0x6cc05c86f48283 0x351430f86090c1a 0x168422885a504fe 0xe040a082890bba) (w 0x11b46b889d1002e 0x53c03084290142 0x5c050840702b2 0x139408240618852)) (q (w 0x28603080170ade 0x27c05084290a5d 0x122c00340a181b6 0x1ff40e688e4800f) (w 0xd1400388fa8173 0x1ff447c84531886 0xf7433b814d11e6 0x2400b803708ce))))))) (q (q (q (q (q (q (w 0x28406d809300c2 0x13400984cf0462 0x10a4298852f09c6 0x13406d809f150a) (w 0x17402684cf13a6 0x1e214801301b6 0x12cc0e885410171 0x19dc0ab83650b4a)) (q (w 0x1840048017144a 0x27440aa8159029e 0x2d3c118846d08e2 0x19cc003842900b6) (w 0x1c02d8b4f0462 0x3f947e040078852 0x35d400381c5000e 0x16e262852c806f))) (q (q (w 0x12d426289a903a9 0x91406b897109fa 0x223475185a90b72 0x42401a803d0076) (w 0xbb44ae8cc901d2 0xee26285be806b 0xb3201ec3b90f61 0xda02ec5b303b6)) (q (w 0x25d2030cbe7084e 0x2aa40e040938b0e 0x70433a88ea813f 0x8340f1409f813e) (w 0x367476885ab0456 0x11ec30240a1875a 0x19d416585748173 0x7041d881c50142)))) (q (q (q (w 0x287a04fc895013e 0x2cda050c53914b6 0x156425540d783c2 0x8dc6d940db94f2) (w 0x41e083872e820b 0x32c416f83fd0409 0x1d2c3cc83970732 0x5060ce88528213)) (q (w 0x22e20abc67511d9 0x7241b141c1856a 0x14dc21f846f0e8e 0xf0a0e4c0ed0a72) (w 0x117c1ec840d0e16 0x15e43cc8ab308c2 0xe641ca82930392 0x287c0bd80ed0226))) (q (q (w 0x14344f08703007e 0x72623d8f6f0a22 0xa4c2d8843d177d 0x93c08441cd8532) (w 0x7341cb86190c2e 0xf644eb80050e96 0x146438587af02f2 0x15e41e183d50a72)) (q (w 0x118422f8e0107d2 0x7243bd87a30fa2 0x1623d85110a1a 0x1f446ff843d0c2d) (w 0x277c1b141c98ef6 0xe5c1cc83110226 0x44e0e489e10e06 0x4dc30c86f902ed))))) (q (q (q (q (w 0x72c07583b70b62 0x1ebc1ec8113038e 0x10fc1ea870b0e8e 0x14e429d8537011e) (w 0x21c23d85110a1a 0x104a089c0050116 0x1bf20e3c57914ca 0x2fea068c0e501a2)) (q (w 0x11cc48085e10a72 0x83c16481171c3a 0x17fc75280b70c9a 0x1182072c8fb15ea) (w 0x240a0b6c16d0bd2 0x3cfa0e4c927027a 0x277c04581cb87e6 0x23e20e6c03f143e))) (q (q (w 0x161c67541d19a3a 0x4040d9874283b3 0x131441889af07c2 0x89e1f0814c83c3) (w 0x2372114c4230a9d 0x120a0e1c1c50386 0x2aec1f1422b851a 0x266c4a9851a847b)) (q (w 0x37fc2088775156e 0x18a42a38f20848b 0x69c0ce881310be 0x26e44b489b508f6) (w 0xc8c4e0804d1d4a 0x23e433a88cf20a6 0x18120c8c191110a 0x14cc382424f811a)))) (q (q (q (w 0xa2602688ce84a3 0xfe4166c3c70ad1 0x19d418d85688657 0xc6c12788848637) (w 0x13144da817d08f6 0x245433a805105c6 0x25a447c88cf06fe 0x5f61c080090512)) (q (w 0xe04004826f0d91 0x23e40be828912d2 0x24520bec191106e 0x64647c805106fe) (w 0x26d40be83831109 0x5f647c86750322 0xbcc2ff4191a0a6 0x16e40d9424f9d4a))) (q (q (w 0xe5a137c2531556 0x161c11d4289869a 0x5cc79d8000868b 0x5f60be899686c7) (w 0x26121b3c3b50e29 0x27c2ef438593ca 0x9c200dc01b075e 0x379204fc1b9036e)) (q (w 0x3c94424400f801e 0x19dc6e688f311ca 0x27ac50c41b98096 0x23ea1c7c04b0cde) (w 0x239442488f911fa 0x14c47643ad91da 0x1e6413d405381fa 0x15ac04089d70e06)))))) (q (q (q (q (q (w 0x20633b87fd08fa 0x9ee27984f71539 0x3f43fe83c908fa 0xf2413d8080875f) (w 0x53213dc67711da 0xaa435b8ac11572 0x32445d387fd01d2 0x23d4449853b08c6)) (q (w 0x2a9455086db1f0e 0x23fa1d8c1531552 0x2a945508901193a 0xee60a98adf052e) (w 0x8c1dc83b111e1 0xec60a9838f1452 0x217c4cb853b08c5 0x11540af81bb1342))) (q (q (w 0x1bec3db8a690046 0x3eec37f8725013e 0xd14108826a8377 0x6ec2c3806505da) (w 0x2404688f10012 0x11641c781530762 0x2af427f41bb9452 0x2044501438f91f2)) (q (w 0x2b0c30d84bf0fb2 0x218c6b682a50b6e 0x11645128abf142a 0xd441428aa4854b) (w 0xa1655088ff1d46 0x6ec0b982a51f0e 0xe2a0ddc1531452 0x24520ddc1bb02e6)))) (q (q (q (w 0x3a82152c90f1bde 0x23ac31241bb8376 0x12b431043b1944a 0x10420887fd0db6) (w 0x2a84751905300f2 0x3e1c09e80390762 0x3a840dd8a2902a6 0x3f4032804a8377)) (q (w 0x6ec53f43b181d2 0xee60268a248377 0xa5c62441bb8376 0xfdc10243c38046) (w 0xd341a58add1612 0x231c47786ff00ae 0x206450f829d08fe 0x81645e813d07b6))) (q (q (w 0x3c6a1a6c04d0095 0x42430c43db8376 0x2c7c033410988f6 0x574205806d046e) (w 0x12d4264846b0ede 0x5cc2c382ed140a 0x266c6408dfe80cf 0x1ddc36d8067136e)) (q (w 0x1bec37f853b156e 0x289455289df1996 0x32c2033cf87027a 0x1ddc3cc8dff07ea) (w 0x12ec4cd879114c6 0xb0c1db808f0f0a 0xb6c4288535010e 0x3e407a89b70822))))) (q (q (q (q (w 0x184400480670762 0x26b445e88ff040a 0x29fc552847b1446 0xf42033cf87027a) (w 0x143c3458c4910aa 0x275c29a85370d0e 0x4f44ef8ccb13fa 0x2f0c064838c80db)) (q (w 0x2adc3cc899b1962 0xba2064c6fb13ae 0x35544e7834b0eee 0xf441e980c7017e) (w 0x143c2808755039a 0x1a0c33f86870a26 0x14d403680e90ce2 0x2fe23d82db0a6e))) (q (q (w 0xf4c5318abd0a05 0x2fc65882f10f32 0x104416d85370192 0x1b4074806511f2) (w 0x19c33888f51126 0x28945118f8708f6 0x28a47508aa514fe 0x1f7c432406787b6)) (q (w 0x1d2c0d481a3061e 0x6a441e406d93ae 0x23fc102806d0626 0x1b9c08640bf94fe) (w 0x30d448040c791d6 0x1043fe8849018e 0x4f461580bf0ce2 0x29fc55f8f870822)))) (q (q (q (w 0x19c01c90531d42 0x19e51481bb07b6 0xe5205fc5e10e59 0xee403340c796da) (w 0x150c2bc40679542 0x10fc22640c988ea 0x32418886c301eb 0x385c0b4854e821b)) (q (w 0x5a63e2810882bb 0x28920ddc74b0512 0x28a42c3806705c6 0x13041348092839b) (w 0x3542102c5870e92 0x11a2144c56f09ca 0x952161c3dd0932 0x53e0a7852d0452))) (q (q (w 0x23fa114c36703d5 0x78441e425582a6 0xd3c5248f2d1d46 0x25640b98865024e) (w 0x289423d88ff1236 0x1c145f1876e83c3 0x271216dc4c510b2 0x14cc2ac8bf5195e)) (q (w 0x246c51281e105b6 0x26f44b789b7133a 0x734514806704aa 0x95613c817683c3) (w 0xca0f0c3b903c1 0x18a16dc3e1131e 0x3e40bd42e98ce2 0xba61748a2481f3)))))))) (q (q (q (q (q (q (q (w 0x19342e485830c89 0xbc610e83570bd6 0x54c1a5c0631449 0xf7424b803286af) (w 0x28a417481e08067 0x15a20f0caa100ce 0xd5a1cac5490a96 0x26ba1edc0671452)) (q (w 0x2064036817701d2 0x16c20581211856 0xba478d8395140e 0x78453f8a251f0e) (w 0x2a841ed80671452 0x1b604d836480cf 0x29b2033c3b900cd 0x261c35e409b8a76))) (q (q (w 0x2bba09cc13d0272 0x39ec47641e18bc2 0x26721edc8f111f2 0x147a1f4c9bd0172) (w 0x14e437d8ab718ce 0x1745768ea487e7 0x2c0a02ec25f1736 0xd2410b80091b7e)) (q (w 0x362c2b0891904ea 0x37ec42184af0502 0x8ee2fa823b147a 0x12c11d827d00b9) (w 0x19c2d981730ce6 0x1a3c330857e80bb 0x93c136423b947a 0x46a127c25f0382)))) (q (q (q (w 0x9d633484ff01d2 0x19cc025824f08e6 0x1acc11d81730cea 0x17602e80670b66) (w 0x93e35985b50299 0x82471581df03c5 0x9047ad8601089e 0x36dc2d98c8d049e)) (q (w 0x76c57641df80ce 0x168c30e8b9b1d4a 0x9dc15c42098b66 0x9f412f8b9b15b6) (w 0x36dc2d9820903be 0x77e033805d0b12 0x2e6c0e082a91d69 0x8242da857e8413))) (q (q (w 0xaa4818424f8d66 0x16240ef824f1736 0x9d213bc06700ba 0xa4413b84730cea) (w 0x1742c481df049e 0x78a02ec06702e6 0x5240568c0b0bf2 0x16cc0398587155e)) (q (w 0x77e2d98aaa815b 0x1a4213ac2c90c81 0xe2a13bc659063e 0x6d413b826d082e) (w 0x19c2d9817304be 0x3b3404e8434836b 0x1d4c4eb8ab314a2 0x76c1cc80090e96))))) (q (q (q (q (w 0xc140b980ff0502 0x9ec025409d9d4a 0x11cc4b381df013a 0x1740568173036a) (w 0x4fc5cd409d80ce 0x4fe04e806702e6 0x27409f87bf0afd 0x17603386b300ba)) (q (w 0x1f1204ec6610299 0x2c2c3fe88ed0c52 0x19cc02580670cea 0x23b456788c6827f) (w 0xf4c33a81b58ffa 0x1a3c3308acb0f1e 0x19c02e896d027e 0x2a1c04f8202827f))) (q (q (w 0x26641a888ee813f 0x258c1c2880d133e 0x2844724277921e 0x19d448083c911e2) (w 0x1744b6813f04ee 0x9de33a8e58827f 0x2b3a13dc05d1d7e 0xb1c068427d8cea)) (q (w 0xfb41d58d550972 0x14dc04783d108de 0x21c04581c70226 0x1628880050a1a) (w 0x212420883d703a1 0x2ba2047cf6f10a2 0x112c42483f51a3a 0x14d429b853b0eee)))) (q (q (q (w 0x277c66586ff0a66 0x2254116827e81a3 0x72c28080bd0b3e 0x21c04580d101d2) (w 0x3abc14f808f00ee 0x144128bfd15e2 0x13b433d86751126 0x23d2089c5bb2016)) (q (w 0x30cc29141c78cea 0x14041c784b50b36 0x3a42f08a6309fe 0x27f45ff86750f32) (w 0x71c2d681130af6 0x20ac56b827d1d76 0x13fc05e84d08227 0x2f627680e90396))) (q (q (w 0x22c05e80d113f9 0x3abc087808f010e 0x402c276867b016e 0x224c478868f0cc6) (w 0x2ec06340bd8cea 0x2e943d1807713c2 0x162400285fb0af6 0x39241518213104a)) (q (w 0x23c444980bd064a 0xc14276867b0cea 0x1a3c330814d0d2e 0x9f40e3900b1056) (w 0x9ec177811315ae 0x55c02e8067027e 0x2b2c0b98ebf0716 0x2ee14c8398800b)))))) (q (q (q (q (q (w 0x1e6427f8a631915 0x1ccc025857901d2 0x2f609e8f3b0a72 0x3aea063c3070271) (w 0x9dc56b81d3017a 0x1602e80051d7e 0x12a05eca531211 0x44e09d80d18cee)) (q (w 0x44c472413f91e6 0x3bfc29982528227 0x44c09d804b02af 0x44c09d8dcc8227) (w 0x1e345d64113827e 0x287c4ef845b05f6 0x4f423d89bf04f2 0x3e8452e8d0a8277))) (q (q (w 0x9e44ef83b105f6 0x27544b88351027a 0x39642f480bd0276 0x2ee18480ba8277) (w 0x1ec40e7841503fd 0x4dc6ae841d07da 0x3e604580f8826f 0x4dc15283b11995)) (q (w 0x2a3c01f80bb01f2 0x27843818a6315ba 0x1e8c3cc879d0f36 0x245c47285390af2) (w 0x244444b891d1212 0x12c03288f8807f 0xd4479d85390562 0x240447688fb01d2)))) (q (q (q (w 0x2ee09e81730236 0x4de1d282fb0e65 0x13246dd82371185 0x20744078a05029a) (w 0x117209ec95d0b0e 0x4f44d481d51902 0x18443bb8009006a 0xd609b89df0dfe)) (q (w 0x140425a83d30489 0x3a41d889b909fe 0x2a2409b8173006a 0x4dc4df8971026e) (w 0x4ec33d803f0176 0x13242ba40358226 0x36ec11b88ab1b1a 0x194176880f029a))) (q (q (w 0xfe4a18587103a 0x2ee2bc8a4709ad 0x1d64045802f0f91 0x112c09c83f507fe) (w 0x342c770830705f2 0x10c41e8402f86a2 0x275c56e80f90eb2 0x15ec017874b0ea2)) (q (w 0x342c07c80c6805f 0xbc3d189e10e06 0x2ec2a1853f04aa 0x178c3f482990526) (w 0x1844004803f1316 0x261c45480670cf6 0x13b44868351131a 0x244702827e805f))))) (q (q (q (q (w 0x28ec455864d042e 0xbfc264828115de 0x1fa4004880b05f6 0x51466484ff0a02) (w 0xec44c585e30872 0x261c033802f01d2 0x24341a8898d11e2 0xd44b089931b9a)) (q (w 0x17400281130276 0xacc479402f80ce 0x243c4c28385133e 0x19c0028113005e) (w 0x1e8c381830c800b 0x14ba017c7991566 0x27c3e84035989a 0xa3439a86191362))) (q (q (w 0x36c137403f811a 0x2ee1e282cc80bb 0xaf432681210fb5 0x31e2ba86430a5a) (w 0x10c416a80df00f5 0x21c045813502ea 0x35545348f1c80f7 0x5dc62480df0df6)) (q (w 0xf4c41840df93fa 0x8ec2c4824e81f3 0x35b2089c6b30b66 0x2dc18f8e1d0c06) (w 0x16cc08b8ea503b6 0x4de1c58675026b 0x193409cc1e11c39 0x17fc0ed8351060a)))) (q (q (q (w 0x19d409dc9011d4a 0x19c0b981370716 0x18a40dd413795ae 0x5ac7fc413d853a) (w 0x12f427585fd0d26 0xd54330835b06d2 0x3aba09fc1b3029a 0x35d457081c504ca)) (q (w 0x17ec21081051656 0x5ae2c481b3027e 0x1bc40f185fd0209 0x1a3c2d485af0cc6) (w 0xe2c0b585b907c2 0x4fa082c0db0b12 0x273a09fcbb9191a 0x2acc2e2817718a6))) (q (q (w 0x6ec3f48b0d13ae 0x1b3c21f8f0882d7 0x31244fe82c11aaa 0x5d614c812706fa) (w 0x22c0e782c70769 0x27cc0bc83530222 0xc1436c874b13ae 0x24413f859f0d2e)) (q (w 0x140426388950092 0xa640ba80e909fe 0x95c424812702d6 0x181c358834906f6) (w 0x3abc037823f053e 0x6cc1b684370eca 0x23d47248689191a 0x224c47d813d0ffa))))))) (q (q (q (q (q (q (w 0x41409f88f90cf6 0x19d4033817301b6 0x2344d181ba8093 0x23e40248009051a) (w 0x23ec72c8105027e 0x19ec33a88ed1126 0x1260b980db00ce 0x2b5a037c6631c71)) (q (w 0x2b2c00281370092 0x1c3c38981c48093 0xde427f8be309d2 0x16e40a64091897a) (w 0x246048874501b7 0x48404a8ad104e5 0xdcc0a7854f038a 0x3a406e81751092))) (q (q (w 0x140427e82810526 0x16b42ce859b2086 0xf2c21b84210e8a 0x402c33d8091078a) (w 0xd4447d889311ea 0x1ff42c488e51202 0x224c47d8e59027a 0x25633d88e511da)) (q (w 0x2fd41fe853f0f59 0xbc0168ab10bda 0x23401f828d0d8e 0x6c2016c35109da) (w 0x364080852d06e6 0x3c0c7f084c709fe 0x131c44a403f82e6 0xdcc0a5814f0a5a)))) (q (q (q (w 0x3234344803f044a 0x39640168009012a 0x2394449890111f6 0x4dc002867b11da) (w 0x19d4033900b0092 0x4747a9402d9596 0x96c1c58aeb140e 0x131455485b307f2)) (q (w 0xb8c2c380bb00ba 0x332c29983e6807f 0x2e040908a6101b2 0x166c1c986570ad2) (w 0x26bc485883101d2 0x2f417184c50a2e 0x34ec17b83388093 0xe4c299824d0c9a))) (q (q (w 0x3a40e2859b0e0a 0x13144d7890b1062 0x26fc1a882f50b0e 0x71204ac17300ba) (w 0x48406c8ccb04a2 0xe4c32b85691702 0x26bc41880e90b36 0x3664858587098a)) (q (w 0x40fa04ac09508f6 0x1fbc17b8b810d96 0x195c34e8aef0ad2 0x20c42cd83930c9a) (w 0x3761a884c5135e 0x12404a89711e86 0xb8c02e8587007e 0xb4002817300c6))))) (q (q (q (q (w 0xebc040403f80ce 0x1adc47183be812b 0x23b2080c5b30552 0x40433b8095812a) (w 0xb40b9838b03be 0x40601f804b00ce 0x48406f819b01e5 0x224c47a81730a5a)) (q (w 0x278449586948223 0x32c45ff87a30b5a 0x18ec03d80df09e6 0x14fc2a18111096a) (w 0x178c09287e90a66 0x23d42c388cf075a 0x24041a880951126 0x239455488fb04de))) (q (q (w 0x23b472c804b09e2 0x14cc1978524812b 0x25d4134852c8223 0x5342108a94823b) (w 0x4742658fe10632 0x2aa478182050222 0x2394480835111f6 0xfc441d41119c92)) (q (w 0xedc5ff84330b5a 0x1ec06f80f709e6 0x14fc2a180c7096a 0x178c09287e90a66) (w 0x224c47a8111119e 0x23ec137890106a2 0x21c04588e51552 0x12c2788b630012)))) (q (q (q (w 0x2540b988ed1cb2 0xfc02581010cee 0xb6033802d000a 0xfe0d28ad50031) (w 0x3e3403dcc2b1fad 0x29fc78d8ea10822 0xe40a990530ce2 0x9243be408b9452)) (q (w 0x2394063c8f9012b 0x22c06fc8f111da 0x1ea045ca290072 0x14b429481210816) (w 0x289478d84c5072a 0x28a40a982e914fe 0x22c514834b0116 0x14f43198d2480f7))) (q (q (w 0x33c0da408b9876 0x24040d68321035e 0x140425a83d30116 0x212447888eb09fe) (w 0x2394339804b06ea 0x384c1e9878e81ef 0x6bc0678581036a 0x18d448081ad0642)) (q (w 0x1bec5348ab7151e 0x20ac07b80e90032 0x239442486730096 0x19d41ba88eb11e2) (w 0xa4466401980f6 0x231c3fa880b1026 0x87c42f402988c2 0x269c17e81f5066e)))))) (q (q (q (q (q (w 0xe04004808d0146 0xa41e984fd096a 0x18b456a80390ae6 0x160423981732016) (w 0xc0d681a50046 0x1ddc39286fb14d2 0x19dc025803f0dfe 0xa6028807b0032)) (q (w 0x28e4b482bb10a5 0xe4014896112e2 0x29a40d2900b0c5a 0xfc37d8a8f156e) (w 0x1ec00c86770096 0x2474563884a8053 0xa44868909122a 0x18b40d286fb156e))) (q (q (w 0x19dc025900b007e 0x37c00c803900f6 0xcaa00cc0190072 0x1a72014c4c50f06) (w 0x9cc3268217017e 0xd642c3805309ce 0x2a3c53481272052 0x5cc5b18f610df6)) (q (w 0x240201fc8e51092 0x2c1c01f80538c5a 0x24014804b0cee 0x1ec0b9838101ae) (w 0x2fe33a803f8032 0x102c2e285dd11f1 0x17842c0847310a2 0x1a7c34e82170a66)))) (q (q (q (w 0x18541ac863304e6 0x35e1ba8849024e 0x3ac420585fd1cb5 0x246158eaf0dda) (w 0x15341c088fb0eca 0x1bfc3928ee30642 0x49c0d687fd0e76 0x37e47283751092)) (q (w 0x19a41e980cf08c1 0x1a7c27f85010a66 0xd6406b863301d2 0x12c06f89010c2a) (w 0x1bfc54787770ce6 0x1ff41e4873b0df6 0x239442481ad024e 0xfc05f837511da))) (q (q (w 0x27ea00cc07b0032 0x15ec2bc84d907ea 0x3ab4700840f05e2 0xf4c27e84c905a2) (w 0xe1201fc46108be 0xfc19b8c0f0bd2 0x2c0415f82fd03ce 0x1e64470817d043e)) (q (w 0x1edc54787250eee 0x1bec37f89d714d2 0xe040048ee9011a 0xfe55680510032) (w 0x28141c084fb1b39 0xfc03282ed0b0e 0x15ec7e785e8807f 0x17844118f4280f7))))) (q (q (q (q (w 0x2a3c3cc857705ce 0x121c37d89d70816 0x1ccc29c8b850902 0x258c4b8896b13be) (w 0x6401f896112ca 0x1d3a01fc0510cf6 0x195419a805904c2 0x1de40b687d4817f)) (q (w 0x23458087270e02 0x14041e9877d02e6 0x50206fc17d01d2 0x22844b8882d004a) (w 0xbfc06f896512c6 0xfc1d880ef0602 0xc05f801900a2 0x2f46948916807f))) (q (q (w 0x3b8c63e82ab01fe 0x1ffc0be80bd955a 0x243429c89090da6 0x243c00180bf123a) (w 0x27b400440df8032 0x37c05689170702 0x247448685391212 0x644878003017e)) (q (w 0x25dc05e87fe81bf 0x14e406f83b102fa 0x243c4868909123a 0xfc00180bf0032) (w 0x16b43eb403f81a2 0x38041e9861320a6 0x1ac404683e30bc2 0x1b6c1c083770012)))) (q (q (q (w 0x98c2c58add0eee 0x3a840bb8ccb0dfe 0x1b6a05ecaa508f6 0x26dc41e8fdb033a) (w 0x3e3405e83b101de 0x2afc7c38ea11e36 0x2a940a9867114fe 0x396201fc03f0032)) (q (w 0x23cc08d847304ea 0x2f41f280c6817b 0x239447888ed02e6 0x8441c0826a817b) (w 0x37e2c382ed00ca 0x396400487571b39 0x161c06f83450702 0x289404a819105da))) (q (q (w 0x277c37f8777017a 0x239447688f111e6 0x1ff40d38824812b 0x24041f989770756) (w 0x19433c80bf11f2 0x23b447884ed0006 0x2f633d8893159e 0xc8c05fc9c11201)) (q (w 0x2f402580f31e76 0x239447888f302e6 0x6401f809501d2 0x289403280c6817b) (w 0x6404a80e9017a 0xfc47288ed11e2 0x23ea04ac675007f 0x240433485391322))))))))) (q (q (q (q (q (q (q (q (w 0x8f446840bd896a 0xc8472c83810012 0x13fc28083d3017a 0x1ff205ec8ed11e2) (w 0x396423e85b31926 0x35b2063c8ed08e6 0x24046808f00de 0x14cc29d88490702)) (q (w 0x3a4063811b1996 0x19cc025882b017a 0x2b3c4728a291dc6 0x23cc47588f111da) (w 0x640b9803f012a 0x3b5c0d98cdc807f 0x89a037c3d307c2 0x23e27f8501097a))) (q (q (w 0x14451284c507d1 0x2404682e91f0e 0xfc33a80190702 0x2f60f781e2812b) (w 0x12a04ac09514fd 0x37e07480fd135e 0x38fa07bc675007e 0x406487899f03d2)) (q (w 0x1247be86e91601 0x48405881010172 0x161c5c08aeb02fa 0x17405d83f90b06) (w 0x1edc39284c505c6 0x1bec37f804b14d2 0x23407b817b0cee 0x24554801902e6)))) (q (q (q (w 0x19d404a803f0702 0x5dc08c85a68093 0x5f409080b1043e 0x160c2c38b8115d6) (w 0xb8c02e80bb07f2 0x245548173098a 0x37c06889090702 0x6404a86750092)) (q (w 0x31840bc4049807e 0x1dec2bc87030a66 0x245b183e3005e 0x131c44a84230702) (w 0x23c28084ff07a6 0x23b447581731992 0x3a45658095818e 0x644798a29007e))) (q (q (w 0x7c08540b18092 0x131c3b3810f07b2 0x10ec27e83d50896 0xf8c22f83d307ea) (w 0x15e42bd877709b2 0x2d8c774802f0dfe 0x13b404a83810012 0x23d4476803f02e6)) (q (w 0x23cc51480c70cf6 0x2b2c05880490032 0xfc024834b003f 0x245b184f0812b) (w 0x12c04a80c70702 0x23cc476801f00c6 0x5cc00c803f0092 0x7e0268aca8033))))) (q (q (q (q (w 0xee400c403f8032 0x25632b86928093 0x23ac03b836516f5 0x13cc66380be8163) (w 0x275c3cc8dd51092 0x2c40ce88491ec2 0x12c47280190702 0x5cc0798323012a)) (q (w 0x2fa04ac03f0092 0x23c40d588f31e76 0x12c0798323012a 0x124472803f02e6) (w 0x2c5204ac019009a 0x1a4c480864d0a8e 0x1bec54788eb04de 0xc8c0ce8849174e))) (q (q (w 0xfc4728049012a 0x31e04b87fc817f 0x216447d88950916 0x15dc23985331736) (w 0x3462858007183e 0x48426085530a59 0x1c0c0bd81770162 0x22ca058c0d10f46)) (q (w 0x1840ad86550836 0x15dc66385331202 0x275c23987991736 0x21240938ba713fa) (w 0x2fc412850b0162 0x12c04a88e502e6 0xfc1cf8381000e 0x1102030c0190092)))) (q (q (q (w 0x56c3fe842707be 0x92c2b788fb035a 0x18447981a50062 0x1c1c0839f0012) (w 0x124475801902e6 0x14cc5894061812a 0x3cec77f81b91202 0x23c402588e50ae6)) (q (w 0x23e415d80528163 0x23cc0d280391092 0x29a455b8a8f0162 0x18447889df0df6) (w 0x12447288eb007e 0x19dc00c804d012a 0x15d200cc019069a 0x28a00ec01d1b1a))) (q (q (w 0xfe5478ab714d2 0x126172866913fd 0x6a030c191132d 0x461d98011002e) (w 0x25c200bc88311d9 0x2bfa00dc961007e 0xa3c071403f8032 0x28e2638328812b)) (q (w 0x1eca00dc01b1211 0x6405740b18cee 0x641c186ba817f 0x235c0b8859681a3) (w 0x2fc1ce89c081bf 0xa9c45840e38cea 0x221c43b8a4908e6 0x21e45078a4a81ef)))))) (q (q (q (q (q (w 0x1fdc4468887009a 0x2a1407b88410342 0x3de00c8871111a 0x1340048a0f10a5) (w 0x212c43387f50712 0xeea080c6770096 0x2d1414d829506c2 0x2a3c62e8b4d1632)) (q (w 0x15e43ce879b15ba 0x1ffc2f185470916 0x43e4888897123a 0x25e44c981550075) (w 0x29244b888c31fb6 0x33a4517800912da 0x4040878389009a 0x62c33b804b0cf6))) (q (q (w 0x2fc07180f7032a 0xee33a80d100c2 0x102c4c681550e81 0x1d8410f8baf0e36) (w 0x134674800912d6 0x21844df8f9f0712 0xec1a08917102a 0x6540c586770096)) (q (w 0x18433a80e301ee 0x19dc1a6403b81a2 0x3f44071899f1efe 0x26641c081950012) (w 0x18401d887f121e 0x2ba01dc01901a2 0x18600c803b0642 0xb4c07f82ad04d9)))) (q (q (q (w 0x16cc33b86750096 0x1847dc8019015e 0x56a01dc0d10076 0x109c1448427000e) (w 0x38e0e2901e80c3 0x2207bc26703e5 0x99c1c5410f83e2 0x4662ed80088223)) (q (w 0x33ca08dc2671041 0x99c683411d84ce 0x4f61338ccc826f 0x39c20a0c2671b39) (w 0x279c004414b84ce 0x54e1339030829f 0x220adce490011 0x2294004416b8d12))) (q (q (w 0x5c613386a682db 0x17c20bac26704d5 0x1944004417d84ce 0x2ce05980088317) (w 0x27d20c8c26703b1 0x99c68a419584ce 0x4d609a8008833b 0x2209dc13b0011)) (q (w 0x274349400980da 0x3a0c007406d8b72 0xee01d803e801f 0xfe285804d0461) (w 0x2a1204ecbf91c65 0x66400c81a1809a 0x19d402e41a58076 0x36fc74d811510fa))))) (q (q (q (q (w 0x3444428871017e 0x21e444387f708fe 0x6643be81a50032 0x1df202ec03b035a) (w 0x221c4468e6f141e 0x64438888510f2 0x17406881a50ae6 0x17601d81990076)) (q (w 0x16cc27082d304d9 0x1741908fb90cea 0x17605f803b01a2 0x17ba045c6390115) (w 0x6600c803b00ba 0xda01dc18d052d 0xde21381e5189a 0x17600c81cd015d))) (q (q (w 0xbb403283a302e9 0x1b434b40bf8b0e 0x1ac465e819480db 0x3462fd85550842) (w 0x78c27a8427001d 0x4fc0988c0b0eca 0x3e00880190a9a 0x9b2008c5391a69)) (q (w 0x4567528bdd063e 0x40e081866909fd 0x2a2098c5e107f5 0x4640a6413f809a) (w 0x740328207085e 0x53c0c5816d1fc2 0x762c38c59006e 0x64481802d121d)))) (q (q (q (w 0x249c0598a828233 0x24a449b8a4d0e66 0x19d405980a882db 0xf9400c816d000a) (w 0x4fc08c83b100ba 0x2ce33a85c31d3e 0x1ccc54182e3124d 0x644948937149a)) (q (w 0x2664308896282db 0x464059816d005a 0x6474f83b1027e 0x161c02e83e50b86) (w 0x2fc05440b38cea 0x5b40fb80b282db 0x2a2059c6750166 0x2aa405980390052))) (q (q (w 0x532059c67500ba 0x5b6009820702fa 0xf2c0a5c60d0295 0x273416884cd03ba) (w 0x316400e816d0126 0x2aa42c383e5006e 0x10b40aa80348127 0x6440eb814a806b)) (q (w 0x4f4210814d0b72 0x161c1f28205006a 0x100c13a40359552 0x1f5c0a48657029a) (w 0x2cc2d9807309ce 0x17433a85871552 0x178c1ae83fa80bb 0x4f6395839a8167))))))) (q (q (q (q (q (q (w 0x241c33a862d1f09 0x46602681188293 0x19dc11881f710e2 0x464118414b8292) (w 0x51c02d41198cee 0x151c486884b02ab 0x5b609283030a66 0xa743cf830b1415)) (q (w 0x6240c387ff104e 0x134484816d052e 0x19d4487811910e2 0x24742f180191206) (w 0x17448a89170296 0xac20b6c6770462 0x330c14b80231f92 0x247402e89150032))) (q (q (w 0x3f2453e4023921a 0x65c0c687ff0202 0xa4484802310e2 0x3e1c118816d009a) (w 0x19d40a5891d0cee 0x240c02e8915120e 0x442011c9170032 0x10643b441018032)) (q (w 0x1b1c3a985e114a2 0x17846e041119dbe 0xd2402c893b0a66 0x13448480598222) (w 0x19d47c286770462 0x8c48b80191206 0x5544864111921e 0x370414b85330a72)))) (q (q (q (w 0x8c402689090d8e 0x178c08c88710cee 0x19d44878111123a 0x64481805d122a) (w 0x524088c023122e 0x21c401d87e88233 0x24242c0861108e6 0x8c4014804d0006)) (q (w 0x19c42f1891b0cee 0xa340888119123a 0x245448386750046 0x245c00c890300ba) (w 0x11fc2e2845e8047 0xee4bf879f0106 0x44600c8067015d 0x21e208cc0190059))) (q (q (w 0x21cc43f888700b2 0x94c13780028293 0x4fc33b82310297 0x55608886751552) (w 0x27206cc0d905c5 0x36449381c90a72 0x21cc0268923149a 0x44433a81f71506)) (q (w 0x55449b805d125e 0x39a04ec0191252 0x39e32b85530982 0x374406c80a1124d) (w 0x2a0c0b9804d149a 0x44449b8929013a 0x6433a802302aa 0x283c7c980208143))))) (q (q (q (q (w 0x21cc0268923149a 0x24c40118a830142 0x55449b805d125e 0x8604e80191252) (w 0x223404ec04d0059 0x6404e40a18032 0x36633b82310042 0x254c06ec0dd05c5)) (q (w 0x1b3409f8879024a 0x2841a880d91d3e 0x4440aa867500ba 0x8c401181f70042) (w 0x27444340a18cee 0x7dc33b82310142 0x1204ec0210032 0x7dc43f804d01ba))) (q (q (w 0x1ee44cf8aa70462 0x8c33a8019013a 0x84088805d02aa 0x1f3401e81fc800b) (w 0x17944f483fd09b2 0x2fdc0dd8cb117ea 0x1f4402689711472 0x26c47d788d90f46)) (q (w 0x55401189b91182 0xa3402e81110cf6 0x19dc11880050042 0x3d3407c8404807b) (w 0x32469183fd0a7e 0x28e423d8cb117ea 0x2b74528804d12d2 0x1d443a989a11566)))) (q (q (q (w 0xf468984830e96 0x19d414686770462 0x1401081550046 0x195c1c9403d80ba) (w 0x26bc418831b0b36 0x1c6c4c682e3098a 0x464443818910c2 0x19dc118804d12d6)) (q (w 0x26d47be84831686 0x8c33a803d137e 0x14010811102aa 0x8ac4cf403d80ba) (w 0x1401e8999132e 0x840aa802300ba 0x860738364800b 0x19d401ec62d1541))) (q (q (w 0x27600c8921000a 0x2002050c019153d 0x248c0d184111856 0x13449381c9209e) (w 0x7dc54188730052 0x24c4497809d0142 0x19d402e80191242 0x307204ec0050046)) (q (w 0x22344b8881b1352 0xccc51b83308143 0x221a06cc2ff05f6 0x37644287f7028a) (w 0x28413c80d902ee 0x6a40cf82971fba 0x1740aa809d0032 0xc2c0847303ee)))))) (q (q (q (q (q (w 0x402c0118029009a 0x19d400286770462 0x37cc05040d98222 0x15ac40540a1911a) (w 0x129c7968313132a 0xc2c198874b13ae 0x2841a880d90086 0x134001858108e6)) (q (w 0x19dc118900b0052 0x7dc0888675000a 0x274011805d02aa 0x27402e80a101ba) (w 0x160423981f702aa 0x8c014804d0006 0x1433b82312016 0x383a04ec1110cea))) (q (q (w 0x12fc27584ff01a6 0x36404e84db0cae 0xa402680030b02 0x7dc33b82312016) (w 0x27600286750222 0x413c7ee82791f75 0x67c6df80a10812 0x17404e80190352)) (q (w 0xc2c084730c5a 0x402c0118029009a 0x8c400281110cea 0x374444e40a18cee) (w 0x21cc49381c91246 0xcc2069c019125e 0xf0c4eb81a30e96 0x18b400c84a70eda)))) (q (q (q (w 0xa402680d30616 0x44433a900b0046 0x284021805d013a 0x28633b8231000a) (w 0x221c442822b1119 0x13431680d30142 0x19dc118900b0052 0x1401186750222)) (q (w 0x206a050c05d013a 0x262a01dc9b90076 0xec2418d3b023e 0x2d42d6868f0c9a) (w 0x2b743a58ab313d2 0x263201dc3970ea2 0x2acc00d803b027a 0xe5c185874b0e9a))) (q (q (w 0x6340538297209e 0x64c2398043032e 0xa402680030b02 0x2bc05882310c5a) (w 0x27405081730cee 0x8c33a805d0032 0xf740a64005800a 0x37c17589c08037)) (q (w 0x45c75b402391ae 0x6402889028077 0x7dc4384043800a 0x8c4487804d005a) (w 0x1400c867700a2 0x31d4193409d8086 0x17fc51f820f0c76 0xb443880ff1d4a))))) (q (q (q (q (w 0x144118890f009a 0x162402180190cee 0x554002809d02a6 0x1602021c05d0222) (w 0x19d43df82010542 0x183c042805d02aa 0x1602180050222 0x34d2021c10f17a9)) (q (w 0x6fc6db40518a8e 0xdcc42c805d838a 0x183c04280070066 0x14b2021c5b30086) (w 0x19c43740858982 0x7dc04ec0050032 0x761f2801c8143 0x23c2057c8eb04dd))) (q (q (w 0x13402580af02ae 0x7c00288f311ca 0x2b6439f40b58142 0xdcc29488350816) (w 0x160c15e80251092 0x195c26080450c8e 0x23ac47a8893078e 0x1ff42458218804b)) (q (w 0x34e00288fb0032 0xd8c47880250011 0xd44069804d0096 0x6447380b51202) (w 0x23e447988fb11ca 0x28400f88eb003a 0x7dc4374009800a 0xe2004c0050012)))) (q (q (q (w 0x13402080610d1a 0x7dc00288eb0012 0x23c424e855a803b 0x240403c80d50ffa) (w 0xc4025801f0c5a 0x21bc0338127009a 0x24020884911d6 0x23e4472801911ce)) (q (w 0x260fb8005003a 0x14437845700cd 0x212200ec0090032 0x34d447885470086) (w 0x2400e89010022 0x19c00f88e511ce 0x7600c800510de 0x74479849b04e9))) (q (q (w 0x2400c886f00ce 0x260fb801f000a 0x7603b80990779 0x159a012c04d0125) (w 0x540a94043967a 0x40400440158b12 0x19e173857680c3 0x1e63cc87e5079a)) (q (w 0x94a04cc2df0165 0xcfc23640b39bd6 0xcfc3f18b02816b 0x16cc12084910502) (w 0x1400c88e681a7 0xee400f802481b3 0x10e02182d0804b 0x10c32580af0165)))))))) (q (q (q (q (q (w 0x10e00283b9009a 0x2124412803f1989 0x94a059c189031e 0x122c2eb884907ae) (w 0x23cc47580b30ffa 0x2ce4788e5511f6 0xd243db848d1275 0x1dc00e8b030e46)) (q (w 0x10c00980af0166 0x240400f80230b06 0x3ac447c828d0872 0x239447a88f311f6) (w 0xee4002801911ce 0x4e004802500c2 0x23c200ec0470771 0x240408d80110092))) (q (q (w 0x239c1dc8009003a 0x8e00288e50032 0xadc42481470109 0x34c299854711e2) (w 0xd4400a8d350022 0x8c758801d1202 0x239c47288eb11e6 0x2422c80050032)) (q (w 0x461dc801300c2 0x8a2009c6b300b9 0x4ac09781f9004e 0x2c3458187210196) (w 0xa341a78eb111f2 0x23ec02088490126 0x6447388e51126 0x440268009000a)))) (q (q (q (w 0x2d2004c01f0772 0x1efc0a680ab0302 0x126c2d983c1003e 0x4401880090b32) (w 0x2603083b908b2 0x21bc008c02d11e5 0x24002801911ce 0x762dc819c802b)) (q (w 0x23a00fc1f70029 0x212479788f101a2 0x118404187fd0312 0x140427f83d3096a) (w 0x2447688eb11ca 0x298c559817f000a 0x2447688e50376 0x644738893051a))) (q (q (w 0x32f444a4023800a 0x16b4478860b020e 0x8c48090431a46 0x23fc674828d11ca) (w 0x23ec0048e5914e6 0x5400f801911ce 0x18dc6314023800a 0x295c47887370a66)) (q (w 0x6244248fdb069e 0x3ac447c897f0ffa 0x6ec4f489f30046 0x23b400a889311ca) (w 0x7c72c8a73051a 0x23ec00c88e70012 0x23ca011cacb000a 0x292011c023000a))))) (q (q (w 0x2400280259cb2 0x23c2013c01f01b2 0x10e469188f9006a 0x23b472c80591202) (w 0x2400288e511ea 0x3641468023002a 0x1447d8027003e 0x2c3200ac00511e6)) (q (w 0xd3c4788eb10266 0xa344248063017e 0x23940208a29144a 0x54002801911ce) (w 0x1447d809d0142 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084261361771176714298),(1,995415378846400626),(2,1523767),(3,14698537099),(4,1695930),(5,1080982120619196528),(7,76473745627644175004164282),(8,67707446821770989517848607),(9,1121528808165425286),(10,16107962554),(11,594281948618191186839449550879),(12,1581242),(13,954876934147858626),(14,1121520566459244591),(15,16644964538),(16,5050862271615542141030194352341106),(18,614090802635293012557352583215),(20,9187491979034468302962),(23,13024369633944595062798),(24,136904298848457),(25,16174932169),(27,9298240006267967594703),(28,129207717544050),(29,1139547611097481263),(30,9335065917878705209408),(31,113805963763737),(32,15100780598),(34,1121520566727778418),(37,14362820694),(38,1761487),(39,2170458015767001613509831155744785),(40,75264524164657478227157021),(41,9187491965284465393718),(43,2398328957551734112270),(44,626472919717040038660369031215),(45,990912328974418034),(47,1013428126544494616),(49,120410952581174),(50,129207045898354),(51,517287686287239341286995271216470185050184),(52,9887873682463994781706),(53,9187563984943539822621),(54,1139547608614191288),(55,55500400815932685878829974477045358623),(56,129205905178738),(57,136904969724018),(58,1292595219824869423),(60,560806112307312164021452343855708721709104),(61,106394327545140724812750936),(62,827035228701664509740657795086),(64,5313099190226263466006),(68,136901546606646),(69,563013181447299101),(71,986406529585922198),(72,623997043807910885209006424179),(74,37783101309056312618115089),(75,114363102011527),(76,61147023404446352143169496717835239458),(77,29319808766378283138105373),(78,16644522142),(79,130869909614858717284786190),(81,120410952900755),(83,1080969473349263407),(84,1753143),(86,9187564045424800678002),(88,1597495),(91,1121523863450353816),(92,66196436765371994835509262),(93,120410953293938),(94,98967590592647),(96,1139547608681250930),(99,936862531006677008),(100,1585335794821357645),(103,1080984870673580113),(106,7084261361771176714269),(107,63142893651464094942286518521428099086),(108,1523776),(109,1121524414548639938),(113,9150666031132933439622),(114,75262716505343693115056182),(117,15089589791725851959306),(120,29319661219454987001913369),(121,117658348617751),(122,1010265462141132823406800633881),(123,92370185011247),(127,1121528812796248178),(129,76171514199756063731032179),(130,5132066192478057642049530271875187),(132,68462706006797076431181625850451034146),(134,479138343840596640478417246265181223534617),(137,1139547611096817779),(138,136905372303513),(139,139104932995241),(141,1121528814137917487),(142,136904768765999),(145,15089589791726120427526),(150,1135044011469906035),(152,7464513553994379795596193542012962),(154,9335174030108284862510),(155,136905372745775),(156,616566983838568085982760370232),(157,76171514199673593647251502),(160,124258102591535),(161,716158662817660982),(164,42041886280968200050322748698159079454),(165,9335174015815574372466),(166,116561924391106),(167,1121525511173849134),(169,9298280541963685740591),(173,136904365645870),(174,581898317464849825274986209434),(175,4746638510286148821899364622655502),(176,1058454775425720434),(179,4543769840547211261093262703976465),(180,8356649896469650134215925069873186),(181,124259243450414),(183,10551893424772149927961),(184,124259244040239),(193,86321930878992),(194,139104932528309),(200,1058473467056111663),(208,13892829214),(215,1139534415615557826),(217,1139532216458084546),(222,309519165923793816569373777949),(224,132505111175313),(225,623996740358795194363834056818),(226,124804368777350),(231,14905419600110310195234),(239,139104932995186),(245,1324087979945549830),(246,1445705510245605390),(250,4611951758295274070038),(251,1302574),(253,8670956119523740680386),(256,1085491219483205826),(257,1072086299564922611997169934350),(260,1121528813534707857),(266,139104932405362),(279,1771099123350428106766),(280,1753174),(281,1085496717980688557),(282,23878683284364725808521241),(294,995415928601813106),(300,2914878327861679611935),(302,8634058098081557733406),(303,136905372598445),(304,1139547609687761010),(310,1121528810447405224),(311,1139547609620824178),(313,2213875024314985824278),(314,136905372598386),(322,76171477229694073698738230),(353,113813011112081),(354,226511810994236),(357,102816485367922),(359,1017931725836279922),(363,1017933926738837618),(364,1017933926738583666),(365,1085487921149583474),(366,8892326058906850181234),(368,386577386038335467288713041540026365878298),(370,1135044011470069875),(371,63140865398124028221031242144504447048),(372,136354139676786),(374,129207045775474),(391,136352327991353),(395,9335173996571838972018),(398,12987070839973862924367),(413,2398324453953180459022),(414,9335156003616356540603),(415,9298244509318241714379),(418,9335137998014477090930),(421,136354139619382),(427,1117025213437395058),(429,1139547609620979900),(435,1328580582980009990),(438,626472924366164548418442690754),(444,1121530462869315794),(454,34458075608697675058839570),(456,37783101309053562094321711),(458,1013431426891833458),(464,344407132494860755771806241352043730370712),(467,118207768846450),(468,264949393471234821048244518918),(476,2031823),(487,120410684145750),(488,1837523629186318408),(493,104580717454789893650038810),(497,12322785372643577421855),(498,139104932946034),(503,963883583378350214),(508,75263565316830446589853810),(509,7464223873909382364845528995692578),(512,1139527816330846322),(527,98968060395688),(545,34155733428288628411514894),(546,124836680667673518697365535),(547,66499000721097722068222066),(548,1013431422797365278),(555,1139547611097325760),(562,130869909614858166656557073),(571,817074581993870206836018864138),(594,1771099123350428106769),(595,1013393482733314071),(607,118211795902578),(610,120410953375858),(617,9335038905077571535002),(621,1013426478418247825),(624,1121528813467312242),(627,1121530463406276722),(632,3579060207453001211918),(634,1058470170803470504),(642,1139531116543623282),(644,12322934001327489499150),(654,9298086840439994327101),(661,70730278001249820706267283),(679,986399382491603098),(686,2398346971400487780369),(687,1139534414541709485),(690,9335137998015416565948),(691,9335174029561348718773),(692,986406530122874994),(694,1139535512979595432),(695,1013431426891710658),(703,1085484072456175761),(706,23757471843),(707,15772442738),(708,15705333875),(710,98967926169768),(712,1531950),(714,76473229078270016700874946),(734,1121528814138425517),(743,76473450376141908490027165),(746,111230030769548350676860982),(767,16712106225),(770,66196436693305054948745230),(776,4169319980766740209695),(786,9335137992516717527154),(788,15237978922789741256721),(790,1139547610023477362),(797,134705409843314),(798,134705409581170),(803,134154512908402),(807,1012731670813146649329471389730),(809,1013426478417846350),(810,139104933027954),(811,136905641074802),(820,1135044011469987955),(821,1135043461982617780),(832,136901345615986),(838,1753203),(848,7933045794488676597790),(861,15771877406),(870,8855491084563197567006),(877,16644276252),(878,3318029),(885,11806479219254303776797),(887,70730241089747271422132338),(889,3416349),(890,76473561092630749182853276),(891,8634062628076712550547),(897,3547423),(898,1053963273782313099),(900,1765477032278016054),(902,3186983),(904,3219811),(907,3350823),(911,1139547611097563361),(918,129758144053362),(924,7158178972145177116786),(930,1135044010866016371),(940,13578388967448719925321),(946,139104932823221),(955,3481935),(960,14020088509750529499165),(964,132504641470609),(976,711652314142883979),(986,3383659),(991,136905372639346),(993,1139534964968824946),(997,202866405605456),(1001,262473513392659557448776220682),(1003,129208187142258),(1004,9335020892325443477618),(1008,76473450488742895968469198),(1012,4169450593402942357552),(1020,3394610782210705539086),(1026,124259646742642),(1028,124259109585010),(1038,1121525514261569650),(1045,119861197480051),(1048,120410953269362),(1068,990912325082046578),(1077,1017933926738862194),(1078,23878683279856727799078929),(1096,11806425149669825175577),(1098,80273610948662),(1101,309519165923762284772831928334),(1102,68006025366425663801868302),(1105,9335151504415446753448),(1107,68312389324379838768627766),(1111,309519165923762285324668370958),(1117,121510196109427),(1127,15705227370),(1135,2398324453952106733582),(1143,34155069282443883503108113),(1157,120410952753266),(1161,111225787599529898595065903),(1170,37783101309053562094215197),(1177,8855365002462174257199),(1178,1099002568590942322),(1181,1139547610761625714),(1190,1139534962686836850),(1193,9298167939323516395550),(1194,2914918868504595914774),(1199,8265006121920630620221),(1211,37782879903088132489469969),(1220,1049459124130234482),(1239,120410952876146),(1245,1139534963089514610),(1248,139104932528242),(1249,67705454140998943064186894),(1253,1630427866926506058),(1254,8338910223695174844530),(1258,9298140911124588765262),(1259,3383583),(1260,8855364983772758269967),(1261,1589907020788990000),(1262,990912327095312498),(1264,3547457),(1268,3383599),(1270,34155733486838173420216342),(1288,1441214007528063023),(1294,614091105937023891002551746674),(1296,4169450602750334599185),(1298,2031830),(1300,2031731),(1301,282280554095039643588122443794),(1305,1288059732078305294),(1306,8634067138824910782578),(1312,1771099121151404851214),(1314,2398346971950243561486),(1318,8855365002463449587776),(1320,3514721),(1327,4612122915974116933661),(1329,3383643),(1331,2398346971400487747601),(1332,3416379),(1337,4464621025927287545903),(1343,16644685902),(1345,14362869824),(1346,14362591262),(1348,16913186940),(1351,3416445),(1354,9187537018878160076914),(1355,16644292638),(1360,16644571200),(1362,16644833376),(1363,15033172055),(1365,139104932921458),(1368,2398346971951317434382),(1369,3383631),(1378,136905372442797),(1385,2398328957551734079502),(1390,3481969),(1391,1135030266030686301),(1400,14429659271),(1401,13577312604387119996975),(1409,2398346971951317467150),(1410,264946674421302480245042307089),(1413,111230362932546567190741046),(1415,1080947480969355321),(1446,13577366650333239574576),(1457,927828388281180175),(1464,1139539913039519931),(1468,648548036309671951),(1472,120410617782426),(1473,26296350451642499535708185),(1476,14027399334),(1481,1441220604597829661),(1484,13356005721448725102666),(1486,1585320401323089943),(1491,1288061931101593622),(1513,1008923428546789520),(1518,16711491737),(1520,4612122915974116999197),(1521,14430126215),(1525,1085491219147604103),(1530,1585329197751697487),(1531,111225344855148633803726895),(1541,16711958697),(1548,1058466873409683661),(1554,7489814993672769626129),(1572,2398346976348290105366),(1573,1139544860908806301),(1604,132506319511753),(1606,136904366022857),(1607,14430052502),(1614,4612231007314788229180),(1632,15168250022),(1635,1585335794821431325),(1636,14429634695),(1652,14429708423),(1656,1441220604597829685),(1658,1085496717980852429),(1659,34156139369243294581522479),(1672,1441187618846277661),(1679,1139547611097555113),(1690,75264524164657480039145531),(1700,981843547941068854),(1707,1288077325875011598),(1711,117269494144196338226946082),(1716,2914878330610391531537),(1718,98967590600758),(1719,5111523776171343925250159546908719),(1728,1288079523287638030),(1757,129207784546474),(1759,927828394320977935),(1760,34156139337732942140547119),(1766,14631485530),(1767,1661890389269217327),(1768,7600923336362504347663),(1773,9298280541963685331113),(1774,810742502202261534),(1776,864790096045736000),(1782,1139539913509134509),(1792,12322906976431257542670),(1806,136905372827824),(1809,1139547610761617589),(1818,9298140884736309698590),(1833,129203220398110),(1836,1080977166776803382),(1864,990912328102273181),(1865,1058466323049701515),(1867,139104932765880),(1870,15200680128819680116784),(1872,16644784218),(1873,16913465468),(1874,16712081592),(1879,98967590600819),(1880,1053944571010342955),(1890,32342344752912628957028366),(1893,117657944973335),(1899,12322780866295170981919),(1907,2914801762269296582678),(1908,1288072927291629590),(1909,2398328957001978265617),(1912,37782879876059934434238478),(1933,16644964464),(1937,927827845169397776),(1956,136905573605529),(1968,1288061931101593614),(1995,9298275991627162722397),(1996,9298086840441269624910),(1998,9298240005716868702286),(2003,309519165554827403298573901846),(2010,1058470170803527819),(2023,1585335794821455960),(2032,76171182131329593450250374),(2039,1116979029519302672),(2043,9298023790046486437952),(2046,856725236946700783730016108570),(2055,990912328303599755),(2065,114852565058373786924490781),(2089,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574720 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12c00c8105001d 0x128c2c0400f8ce6 0x8e647808f0ade 0xc5412380870fa5) (w 0x18cc547869d01ae 0x9cc0fa86fb0622 0x8c0748ba71892 0x6a4412800f1202)) (q (w 0xd3c00488ed11ea 0x2124093801911ce 0x14472886f0082 0x3e2e186730096) (w 0x1d9426d86610de9 0x22c48081af0b02 0x6400788f11056 0x14020884911ca))) (q (q (w 0x14aa007c6730096 0x15bc08585810946 0xe82011c1a90046 0x160426d8e970cc2) (w 0x22c48081a9035e 0x5ac646802311e2 0x12c007858902b6 0x7c00480190ce6)) (q (w 0x54020884911ca 0x16e434b400f800a 0x6a41938421029a 0xe4039804509ea) (w 0x592011c587029e 0x28ac061816300d2 0x29a40e783330dba 0x1bec18a83110de6)))) (q (q (q (w 0x2e9c624821d0446 0x12c76588251706 0x23d444980630352 0x49c00c88e7069e) (w 0x1ff447280411092 0x16140de4027800a 0x1c2431687111202 0x104424867b09da)) (q (w 0x12c06a8052805b 0x23e401388f1005a 0x23bc3fe800f0046 0x21bc424834f024e) (w 0x239c472804111da 0x7c00480050032 0x1d47b0400f802a 0x21bc5b18849069e))) (q (q (w 0x6447388e50082 0x540078009000a 0x3c00288fa801f 0x1f2011c1f7001f) (w 0x27a45598add1616 0x20c688874b0ea2 0x23b43fe884908fe 0x1400c88e711ca)) (q (w 0x65c053818d0012 0x3c00a801f0032 0x3ac4436400f8046 0x10447687fd1092) (w 0x1400c88e711ca 0x3c47d40158012 0x3e00288eb000a 0x4d200fc4730b01))))) (q (q (q (q (w 0x8e00780050032 0x42013c0c901e9 0x36400480050032 0x1409d88e48023) (w 0x8e01180d9001e 0x3d8475289d70589 0x1045b18849069e 0x1400c88e711ca)) (q (w 0x44011800f0012 0x46002886f013a 0xfba011c0231451 0x16a45c485650206) (w 0x3dc2c4825f158a 0x245ee811d04da 0x3a942ff82f30b66 0x5741f7402d801e))) (q (q (w 0x4b41728ddb0b52 0x23c408b820f0416 0x3a9401680e5016e 0x2400c81430b66) (w 0x63447980230c1e 0x140078a290022 0x19cc674804a806b 0x240201ac011006a)) (q (w 0x2dc08b820f0272 0x19cc0258ce9005a 0x3a942ff83050c9a 0x239c4728849069e) (w 0x3c2d980050032 0x8c01a8a290022 0x11f41458b048047 0x26c42481890ffa)))) (q (q (q (w 0x7dc47c8eb10822 0xd5c4788285068a 0x239c47288ed11e6 0x4400480050032) (w 0x3a016c00f0046 0x7da01ac02306ae 0xd401c8197002a 0xb601680230022)) (q (w 0x8c016811b03ed 0x3a01ac00f0022 0x10e011802d03be 0x14bc3fe857f067d) (w 0xd442998d69146a 0x16cc02189011a6a 0x51c0fb80351d62 0x8c016800f0022))) (q (q (w 0x23b4472801911ce 0xd600288f30012 0x35ba021c1f70021 0x4400781df0312) (w 0x64473802d0046 0x23cc00488ed11ca 0x10c002803511e2 0xb4011826e806b)) (q (w 0x10c02889008087 0x64473802d001e 0xd442488f311ca 0x240564043800a) (w 0x10c011802d001e 0x26c75881f6808f 0x23c402388f90822 0x23cc01a88490086)))))) (q (q (q (q (q (w 0x239400c88e70022 0x26002800911da 0x65c0fb811b0029 0xb400880090046) (w 0x1efc1004009801e 0x144758008801f 0x12004c32d000b 0xb2c002401186fe)) (q (w 0x661b58004802b 0x12011c2390009 0x564002402d8e72 0x10e0a88004806b) (w 0x12023c3470009 0x1644002404986e2 0x1461c380048097 0x12029c3430009))) (q (q (w 0x2dc4002405d86de 0x1a6453800480c3 0x12039ce230009 0x26ec00240759d26) (w 0x20e4ee800480fb 0x13a042d00f0009 0x3a44002404f8012 0x22e7da8004810f)) (q (w 0x2049c6f70009 0xcf400240018012 0x26e2af80048013 0x1204ec56d0009) (w 0x8cc00240a19bda 0x2ae4518004814b 0x12056c2cf0009 0x2c00240af9896)))) (q (q (q (w 0x102c2998086800b 0x21ac5f181c28017 0x1c12059c4c505b2 0x1314059866b100a) (w 0x5a059c86b126a 0xd7c1cb40178082 0x239c02088491202 0x20040b38926816b)) (q (w 0x373205fc92f126e 0x61188a890002 0xf4c23084771dad 0x15422285010ee2) (w 0x2b4c02b874b01d2 0x11a061c28d1422 0x352476b4047842e 0x12c28083d300de))) (q (q (w 0x162401d8a2880df 0x2141b640cb8096 0x22ec09083db112a 0x13fc03784b501c2) (w 0x7447688f91992 0x1e543bd804b0b12 0x17840d786b080df 0xb7c0b483fb11e6)) (q (w 0x29144eb821b0692 0x3a40bd822f15a6 0xa3410187d100de 0x7433688f51126) (w 0x19cc118804b0b12 0x23e447d88ed1452 0x1bc00888e680df 0x346026868c80df))))) (q (q (q (q (w 0x19d443780cb00de 0x1bc0688b6280df 0x36a037c04b0cea 0xc141a4869706b6) (w 0x23c0748ad3148a 0x26c757406180c2 0x19842dd88f3029a 0x1a4c0c286970212)) (q (w 0x8bc4eb83050486 0x19ec7748ad3148a 0x224c14682030fa2 0x160204dc04b11ea) (w 0x11cc23d88f3035e 0x3a428083d307c6 0x1dec030882b0136 0x44473828d0406))) (q (q (w 0x1a3402588f51126 0x14cc612406191da 0x1ff447986b10bba 0x347c039809d0b1a) (w 0xec70e81130e3e 0x2d8c03088fb0bea 0x21bc037804b11da 0x18651480d10cea)) (q (w 0x2122037c3a904e1 0x151c2058533010e 0x1e8c3bd850917ea 0x7ac062836680e7) (w 0x30c02a802b03f2 0x2c0c5588a4502f2 0x21243a5835f13ae 0x1cc4798041016a)))) (q (q (q (w 0x1dec48088930a2e 0x239c47a828d013e 0x2d40f688488057 0x23c418e88f30082) (w 0x27c11887a30056 0x23d4473828d0ce6 0x23b447d80111202 0x242015c5c30096)) (q (w 0xb9409b86691832 0x12c3398a290462 0x16f41578bd280ab 0x39408a874504be) (w 0x23cc51480110b66 0x1e0447340918c1e 0x1bec3188011151e 0x4a429e8d810ff2))) (q (q (w 0x23c404880411092 0xae480802b00aa 0x22542bc85330109 0x131c664808f005e) (w 0x3ba407486730462 0x396405c80730e06 0x15647d804b11da 0x1ce146835f0fd1)) (q (w 0x1ff414786291d39 0x11cc03988e7035a 0x8c400e856f0b02 0x10442486731452) (w 0x12c476805511e6 0x23e447d85e30b12 0x3964017831c803b 0x8c4424804111e6))))))) (q (q (q (q (q (q (w 0x7447886731de2 0x23e4476890111f6 0x54c514401d8056 0x2d8c0158589003a) (w 0x18433a886f0096 0x642b3401d81a2 0xa1c086864e8033 0x1d2c3cc80270506)) (q (w 0x7ac11082708057 0x156076871701d6 0x357c38681eb00dd 0xc446784061850e) (w 0x9c3d189e100c2 0x314076828700aa 0xac4eb81791dd2 0x9e01589e9011a))) (q (q (w 0x153a02ac42b0115 0x2492030c0430586 0x14400e406f8a8e 0x12c01d8152803b) (w 0x21600e83e48077 0x12c2c383e10281 0x2b4085408f803a 0x74048c58700ca)) (q (w 0x214512801d05da 0x2461768090810b 0x248c4148a4d01e1 0x19dc5b1409b9252) (w 0x3cc118828d15a6 0x2b4c4eb802a813b 0x22d44df88fb1aae 0x26644b58839134a)))) (q (q (q (w 0x3cc118809d13b2 0x2b74098872c813b 0x6dc10b824305be 0x3b9c1178a450dfe) (w 0xa3400e808d1dd2 0xc2c47640b58096 0x2d458740c3905a 0x12c04d809d0186)) (q (w 0x3cc1188e53010a 0x19ec08d801d0122 0x244512801d0096 0x16e40fd4085803a) (w 0x1146058191152a 0xe4022c5870096 0x214512809b803a 0x2122042c01d0122))) (q (q (w 0x24648080411726 0x38041e98831124d 0x27600e804b07c6 0x27423982751499) (w 0x24a400e8aa11506 0x1ddc6e88085125e 0x239c439816f0dfe 0x27602588291246)) (q (w 0x1414680591385 0x12c046801d03be 0x18440128aa480b3 0x74002804b00b2) (w 0x16600e826e804b 0x74012814b14fd 0x1e240d987e0804b 0x11f414086271032))))) (q (q (q (q (w 0x20f430288df08e6 0x23403182e9098a 0x12c00e81df14fe 0x322431d84fc816b) (w 0x2be05785cf07c2 0x3b1436d80490802 0x23405a82dd1d42 0x77c552905314fe)) (q (w 0x9600e804b004a 0x8242bb85330155 0x11cc72c87990382 0x204278850b13ae) (w 0x23b441288f302f6 0x289433b865516c6 0x74012823101e6 0x9604e804b010a))) (q (q (w 0x18c72c88af11e1 0x184447c890111e6 0x23400e8005051a 0x39447840818096) (w 0xa0412c88f300c6 0x183c025801d01fe 0xac4eb8a328157 0x9644d6883d117a)) (q (w 0x3f3a015c08d0ce2 0x9c478851313b6 0x23d4412806311fe 0x414c751802b1126) (w 0x204055830f154a 0x1e82015c04b003a 0x2064d786ef0126 0x2044ea82e700f5)))) (q (q (q (w 0x2d343ac81210902 0x2a3c56e8a5102ee 0x1d343a8875313ae 0x24cc7ce88910e96) (w 0x27400e804b000a 0x25a44b8896312ca 0x19c441680ef010a 0xad405b407b91da)) (q (w 0x201c03d80ff0b66 0x29fc06180ef1dd6 0x12c015882d11da 0x9400e809d010a) (w 0xc5410d810c8057 0x275c569822f0f32 0x2094479817b004e 0x224c47a8b6311da))) (q (q (w 0x3cc54488cf0cee 0x214012802b0462 0x522012c09d0096 0x9e00e804b03be) (w 0x1b340028dcf17ed 0x1a82015c01d0096 0x1ee2628081006a 0x146c28880cd0719)) (q (w 0x254c12e8fcf1ffa 0x2944064807b10fa 0xe643a5875314c6 0x223401580ff0502) (w 0x21400e8a97004e 0xc2c43f88791102 0x9440f809d10de 0xf2012c025150a)))))) (q (q (q (q (q (w 0x12013c025003a 0x7402586110c4a 0x2124094889c8057 0x23e4031804111e2) (w 0x12c00e808d0056 0xac3168a7e8057 0x94042801d004e 0x249c00f8e00804f)) (q (w 0x1bfc01487770006 0x24bc6e88aa102de 0x7402588e71246 0xd7c0d186da803f) (w 0xa0407f8ea31032 0x96411a8eeb000a 0x129c18586710c22 0x2122015c01d0096))) (q (q (w 0x18c02088f11de2 0x23401588f91202 0xfe2015c01d0096 0x194c25484a3097e) (w 0x3bac00188070b02 0x29fc06184a70052 0x9c00f802b11da 0x12c042801d00be)) (q (w 0x74316401f804a 0x1bac1828088804f 0x1d2c0138a890122 0x1040bd884913ae) (w 0x2a0c512867716c6 0x12c00f823101e6 0x373c579401f804a 0x11cc00786cd000a)))) (q (q (q (w 0x18b4001888d0b02 0x7454b8a850052 0x21bc40f830b0096 0x214012801f10e6) (w 0xe5402d401f80a2 0x13400f4025803a 0x330405e81408057 0x2024050859507ba)) (q (w 0x740258587129a 0x107c1f58160807b 0x1f402a80a1005a 0x7c00e8587007a) (w 0x270410a8326807b 0x289401e801d0032 0x289400f84570056 0x161c01b403d8056))) (q (q (w 0x17e3e58912806f 0x2e6429987b500f1 0x1a40e2858310b2 0x17c2398487012e) (w 0x21243fe80610816 0xfc2f18a5f1442 0x23cc47c8901051a 0x2a447a882511f6)) (q (w 0x7401b80070cf6 0xf40158a830096 0x11cc0634079803e 0x178c1af807314ce) (w 0x23e448088951092 0x12c33b88fb0082 0x15bc0418a83150a 0x1c01b80790062))))) (q (q (q (q (w 0xac0798231007a 0xac000801d003e 0xcfc030402b807a 0x2f843fe8849093e) (w 0x2094479803f1dd6 0xc1411886771512 0x46c2d9804d1d4a 0x4a018c01d0096)) (q (w 0x15bc19f808317d6 0x46c01985b30936 0xce003801d0096 0x2a0c01980311509) (w 0xac01e804d01e6 0x7c0268001003e 0x202400d402b807a 0x74025802d0282))) (q (q (w 0x54106841e8037 0xfac4e687d700e2 0xee2006c01b001a 0x56028801f0056) (w 0x5200dc08d0171 0x2e041fc40158022 0x7e00e80bb098a 0xb2015c01d0089)) (q (w 0x131416b82ed00ea 0xb6512801d0b0e 0x3fdc4f6402b8056 0x109454a40319246) (w 0x2b45ee814d1fc2 0x161c00a881d05da 0x139c32b8001003a 0x74015858707ca)))) (q (q (q (w 0x290417c8ad28067 0x5340118dba806f 0x2b43e1808f01c6 0x8e00e858705da) (w 0x3a8a01ec40b12a9 0x8c0748a7f1f4e 0x3c6c7508065009a 0x12c7298a25154a)) (q (w 0x8e019802b003a 0x8c00e811b0095 0xf4c01e808a8067 0x2b40748141143a) (w 0x289453f806505da 0x161c01980230096 0x1540064033803a 0x294019817119ea))) (q (q (w 0xac00e804b0b0e 0x26c006c6bb0046 0xe9c00a4023805a 0x6a400a402b803a) (w 0x740118038805b 0xf3c302400d801a 0x29346e8892301fa 0x24c4025801d0062)) (q (w 0x8c0268a828047 0xd4009402380b2 0x5448580a3003e 0x8c5418013803a) (w 0x74126805a803f 0x7c54180238086 0x26bc118401f9252 0x12a018c0e901fa)))))))) (q (q (q (q (q (q (w 0xe444b8401b8036 0x6c4b4851d1f32 0x7402684c5000a 0x6e05480590096) (w 0x964118804d12c5 0xce4cc828d154e 0x17fa00dc04b0036 0x2a201cc01d0c7a)) (q (w 0x110a009c01b0026 0x2e04689ed0016 0x7c00980230151 0x1dc0104013801a) (w 0x12c5338a450ffa 0x2de200dc015003a 0x7402580770042 0x1f4404c401f802a))) (q (q (w 0x6c00f8ad3013e 0x224c33d800b11da 0x1bc424828d11ea 0x1ef44e5400b8096) (w 0x25c04f840b00d2 0x1ff4003801f00c2 0x17c51084731cb2 0x1bc424800b09e6)) (q (w 0x16414689010bc6 0x12c47c88f511f6 0x1e00e80630462 0x11a005c19b0029) (w 0xa2c53384a50692 0xcfc043401b8096 0x2e742bd853308e6 0x11943d1801b09e6)))) (q (q (q (w 0x2124021800b0ffa 0xe402c890100d6 0x224c003803b0b66 0x8c402588e711ea) (w 0x4c479801d00c6 0xde40544007801a 0x16e40a6880509c6 0x17449d84531556)) (q (w 0x19547a4831704c2 0x4e00e80150032 0x3744491802f0af1 0x4025804d149a) (w 0x24a449389370a72 0x9644b8401b800e 0x1bc4b4401f851a 0xa3400f825910a6))) (q (q (w 0x12c00e804d000a 0x8600680130002 0x257c4cb83911331 0x12c56f8021133e) (w 0x3400380130036 0x25a404a8f228043 0xa3400f825912c2 0x7400a804d000a)) (q (w 0x3400980010096 0x4c00d80210066 0x16003800d0096 0x57a009c01d03bd) (w 0x134000401b9ba2 0x34003801b003f 0x7c05f401b8096 0x14009801b0016))))) (q (q (q (q (w 0xda00dc00d000e 0x15fc27f8dbf01d2 0x17fc13a82810c76 0x12c02680ff0f7e) (w 0x4c00d8001003a 0x1c00680050076 0x4e19d8036800b 0x2aac18285ad19ed)) (q (w 0x24ec06085e100da 0x19547a4831700ba 0xa3400e80150032 0x23b200cc04b11f6) (w 0x370400dc001009a 0x6448085390bc6 0x23e447888e711f6 0x2aaa00cc04b001a))) (q (q (w 0x25dc00d4021803a 0x1ac424800b0ffa 0x642d980211202 0x3447c88f111ce) (w 0x16003800511e6 0x7402581a10291 0x38d46e04007800a 0x2104026802310f2)) (q (w 0x2234366806f150a 0x21cc0258887000e 0x34002888510fe 0x660118a84800f) (w 0x38d4027801f10f1 0x2c3fb801910fa 0x77c446806b1082 0x21cc00e8869000e)))) (q (q (q (w 0x34002888510fe 0x29fa003caa1000b 0x3c6c308800b809a 0x12c0028007144a) (w 0x29cc1dc8e588033 0x239c47988ff11f6 0x6602580050032 0x131402982db09a5)) (q (w 0x1554358401b803a 0x191c00485690c02 0x74262801b0a0a 0x2600c8005144a) (w 0x1243ec87890b9d 0xa0414588651032 0x29fc04682591d8a 0x2a948298ea10ce2))) (q (q (w 0x5400e804b009a 0x1c00c8005001a 0x1e0028a250012 0x212402487d9015d) (w 0x1345b188ed1d8a 0x7400a804b05ba 0x2894478800d11f2 0x1400388f30012)) (q (w 0x178403340078032 0x262402d862b0a66 0x275c3cc86fb151e 0x331c1708b928013) (w 0x10c36d8f9706be 0x1d2c3cc80090242 0x3a8c37d89d70de6 0xa0417488bd135a)))))) (q (q (q (q (q (w 0xc4774400988e6 0x181423a84790012 0x2a9453f8259011a 0x64003804b1542) (w 0x13400e84c5000a 0x741a58005144a 0x3fbc4324009800a 0x12c0468ec512ee)) (q (w 0x3a8c0058671002a 0x1455290531d42 0x289400680070012 0x25dc0c1400b800a) (w 0x23c4026801511da 0x32741af8849144a 0x23fc48088f10a72 0x2c47388f311f2))) (q (q (w 0x1400680070012 0x1602002c005152e 0x153400e804d088e 0x260cf8014800f) (w 0x1401380071449 0x4a444e8922800f 0x2894493807f009a 0x12c4978801109a)) (q (w 0x2400a81a9001a 0x2e0038005004e 0x18946df80a70025 0x6a400e804b009a) (w 0x28940058005002a 0x175200cc005004e 0x28943428625009a 0x119409487d100ae)))) (q (q (q (w 0x212447f88f10516 0x224c47a87fd16f2 0x9c003800b0032 0x540d4801d0096) (w 0x2a5a003c0050012 0x1e0028007004e 0x122424284df07a1 0x244c81181230d3a)) (q (w 0x157447d80fb0bc6 0x13843e887ef14ce 0x24046b6846506be 0x10447c87fd1092) (w 0x2a0c33b889311ea 0x12c01481a90462 0x743408007001a 0x26002801517ba))) (q (q (w 0x248a005c02d0009 0x29c026807f1136 0x24c40058a831002 0x24dc4938de109c2) (w 0x1c006804b125e 0x545ee801d0d02 0x23c200cc009000a 0x3c0538013002e)) (q (w 0x1346df80030b02 0x14006801d0096 0x400480190016 0x712000c0070012) (w 0x2bc40158025006a 0x289400a801d0166 0x40038005001a 0x3bc40cf86da8007))))) (q (q (w 0x414c7508ea314fe 0x12c026800b1b7e 0x1c002800d002a 0x451280030002) (w 0x36fc457887c8003 0x13401480cf10f2 0x13844438a850892 0x743408bdd1bba)) (q (w 0x540d487f70516 0x22144468a970096 0x34003800110e6 0x60088051000a) (w 0x88eb0162 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h91 h95 h108 h115 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2574720 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3903,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R u34 Z1815 34),Z2793⟩,⟨⟨Z309,Z3973,Z309,Z309⟩,Z1182,Z2025,(R u59 Z3075 59)⟩,⟨⟨Z542,(R Z4049 u91 91),Z542,Z542⟩,(R u59 Z1361 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3465⟩,⟨⟨(R u95 (R u80 Z758 80) 95),Z4122,(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,(R u127 (R u95 Z1588 95) 127),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3921,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,Z1886,Z2904⟩,⟨⟨Z342,Z3993,Z342,Z342⟩,Z1212,Z2051,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨⟨(R u80 Z817 80),Z4143,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u80 Z1644 80),(R u115 Z2636 115),Z3763⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R u18 Z1077 18),(R u34 Z1918 34),Z2958⟩,⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,Z2096,Z3327⟩,⟨⟨Z639,Z4083,Z639,Z639⟩,(R u95 Z1484 95),Z2342,Z3595⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4165,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1731 98),Z2699,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3957,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R (R Z1983 u47 47) u55 55),Z3003⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1302 18),(R u34 Z2137 34),Z3395⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,Z1519,Z2370,Z3639⟩,⟨(R u82 Z914 82),(R u115 Z1780 115),Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R Z1850 u108 108),Z2802⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,Z1189,Z2030,Z3085⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,Z1399,Z2229,Z3491⟩,⟨⟨(R u80 Z805 80),Z4126,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u127 (R u95 Z1599 95) 127),Z2539,Z3726⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1048,Z1893,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z347,Z3997,Z347,Z347⟩,Z1218,Z2055,Z3223⟩,⟨⟨Z622,Z4070,Z622,Z622⟩,(R Z1443 u91 91),(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨⟨(R u80 Z821 80),Z4147,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨Z194,(R Z3944 u91 91),Z194,Z194⟩,(R u18 Z1087 18),(R u98 Z1936 98),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4019,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,Z2106,Z3337⟩,⟨⟨Z650,Z4090,Z650,Z650⟩,Z1500,Z2356,Z3613⟩,⟨(R u18 Z887 18),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3961,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1132,(R (R Z2005 u111 111) u119 119),Z3016⟩,⟨⟨Z512,(R Z4036 u91 91),Z512,Z512⟩,Z1311,(R u98 Z2160 98),Z3424⟩,⟨⟨(R u80 Z701 80),Z4109,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1532,Z2376,Z3651⟩,⟨Z934,Z1790,Z2761,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1009 82),Z1866,Z2875⟩,⟨⟨Z329,Z3982,Z329,Z329⟩,Z1196,Z2040,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,Z1406,Z2241,Z3498⟩,⟨⟨(R u80 Z809 80),Z4131,(R u80 Z809 80),(R u80 Z809 80)⟩,(R (R Z1627 u16 16) u31 31),(R u34 (R u18 Z2561 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z1900,(R u59 Z2915 59)⟩,⟨⟨(R Z377 u16 16),Z4007,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1225,Z2060,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z627,Z4075,Z627,Z627⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3568⟩,⟨⟨(R u80 Z826 80),Z4151,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u98 (R u65 Z1694 65) 98),(R Z2671 u51 51),Z3799⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3948,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R u98 Z1943 98),Z2978⟩,⟨⟨Z429,Z4023,Z429,Z429⟩,(R Z1282 u91 91),Z2115,Z3351⟩,⟨⟨Z654,Z4096,Z654,Z654⟩,Z1504,Z2361,Z3617⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2733,Z3832⟩⟩,⟨⟨⟨Z289,Z3965,Z289,Z289⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z519,(R Z4040 u91 91),Z519,Z519⟩,(R u82 Z1325 82),(R u59 Z2178 59),Z3451⟩,⟨⟨Z722,Z4113,Z722,Z722⟩,Z1536,Z2380,Z3670⟩,⟨(R u115 Z962 115),Z1799,Z2776,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,Z1877,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z335,Z3986,Z335,Z335⟩,Z1200,Z2044,Z3177⟩,⟨⟨(R u80 Z592 80),Z4062,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1413,Z2285,Z3521⟩,⟨⟨(R u80 Z813 80),Z4137,(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R u34 Z1906 34),(R u59 Z2928 59)⟩,⟨⟨(R u80 Z399 80),Z4011,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1229,Z2083,Z3319⟩,⟨⟨Z632,Z4079,Z632,Z632⟩,(R u95 Z1474 95),Z2332,Z3582⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4161,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1716 34),(R u115 Z2681 115),Z3806⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3952,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z1958,Z2995⟩,⟨⟨(R u65 Z443 65),Z4027,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R u34 Z2128 34),Z3372⟩,⟨⟨Z664,Z4100,Z664,Z664⟩,Z1510,Z2365,Z3632⟩,⟨(R u82 Z907 82),(R Z1770 u51 51),(R (R Z2748 u119 119) u125 125),Z3852⟩⟩,⟨⟨⟨Z302,Z3969,Z302,Z302⟩,Z1161,Z2016,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z529,(R Z4045 u91 91),Z529,Z529⟩,(R u59 Z1350 59),(R Z2192 u47 47),Z3460⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4117,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1545,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3686⟩,⟨(R u18 Z972 18),(R u34 Z1810 34),Z2783,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3904,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z984 18),(R u98 Z1826 98),Z2794⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,Z1184,Z2026,(R u59 Z3079 59)⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,(R Z1362 u31 31),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨⟨(R u95 Z762 95),Z4123,(R u95 Z762 95),(R u95 Z762 95)⟩,(R u127 (R u95 Z1589 95) 127),Z2488,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1043,Z1887,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z344,Z3994,Z344,Z344⟩,Z1214,Z2052,Z3220⟩,⟨⟨Z619,Z4067,Z619,Z619⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨⟨(R u80 Z818 80),Z4144,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1659,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3941,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4016,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1247,Z2100,Z3328⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,(R u95 Z1485 95),Z2343,Z3596⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4166,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1732 98),Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3958,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R (R Z1984 u47 47) u55 55),Z3004⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),(R u98 Z2148 98),Z3397⟩,⟨⟨(R Z692 u16 16),Z4105,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1525,Z2371,Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),Z1781,Z2755,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z1852,Z2804⟩,⟨⟨Z318,Z3979,Z318,Z318⟩,Z1190,Z2031,Z3091⟩,⟨⟨(R Z559 u91 91),Z4054,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1400,Z2230,Z3493⟩,⟨⟨(R u80 Z806 80),Z4128,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u95 (R Z1600 u91 91) 95),(R u34 (R u18 Z2551 18) 34),Z3730⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1894,(R Z2911 u128 128)⟩,⟨⟨Z350,Z3998,Z350,Z350⟩,Z1222,Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z624,Z4071,Z624,Z624⟩,(R Z1445 u91 91),(R Z2324 u111 111),Z3553⟩,⟨⟨(R u80 Z822 80),Z4148,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u34 (R u1 Z1669 1) 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3945,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4020,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,Z2109,Z3339⟩,⟨⟨Z651,Z4093,Z651,Z651⟩,Z1501,Z2357,Z3614⟩,⟨(R u18 Z890 18),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3962,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R Z2006 u111 111),Z3017⟩,⟨⟨Z513,(R Z4037 u91 91),Z513,Z513⟩,(R u82 Z1316 82),(R Z2166 u108 108),Z3434⟩,⟨⟨Z703,Z4110,Z703,Z703⟩,Z1533,Z2377,Z3661⟩,⟨(R Z941 u51 51),(R u115 Z1791 115),Z2762,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),Z1867,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z330,(R Z3983 u91 91),Z330,Z330⟩,Z1197,Z2041,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,Z1407,Z2242,Z3500⟩,⟨⟨(R u80 Z810 80),Z4132,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z1901,(R u59 Z2916 59)⟩,⟨⟨(R Z378 u16 16),Z4008,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1226,Z2063,(R Z3229 u128 128)⟩,⟨⟨Z628,Z4076,Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3572⟩,⟨⟨(R u80 Z827 80),Z4152,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u98 (R u65 Z1695 65) 98),(R u115 Z2678 115),Z3800⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3949,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1100,(R u98 Z1948 98),Z2989⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,Z2116,Z3352⟩,⟨⟨Z657,Z4097,Z657,Z657⟩,Z1506,Z2362,Z3618⟩,⟨(R u82 Z902 82),Z1746,Z2736,Z3847⟩⟩,⟨⟨⟨Z293,Z3966,Z293,Z293⟩,Z1156,Z2011,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z522,(R Z4041 u91 91),Z522,Z522⟩,(R u82 Z1329 82),(R u59 Z2180 59),Z3452⟩,⟨⟨Z724,Z4114,Z724,Z724⟩,Z1539,Z2435,Z3680⟩,⟨(R Z964 u91 91),(R u34 Z1800 34),Z2778,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,Z1880,Z2897⟩,⟨⟨Z336,Z3987,Z336,Z336⟩,Z1201,Z2045,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4063,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1418,(R (R Z2297 u47 47) u61 61),Z3524⟩,⟨⟨(R u80 Z814 80),Z4138,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u95 (R u80 Z1635 80) 95),(R u115 Z2623 115),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,(R u34 Z1910 34),Z2946⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,Z1234,Z2088,Z3321⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,(R u95 Z1475 95),Z2333,Z3589⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4162,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 Z1720 34),(R u115 Z2682 115),Z3808⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3953,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z1962,Z2997⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1296 18),(R u34 Z2131 34),Z3375⟩,⟨⟨Z665,Z4101,Z665,Z665⟩,Z1513,Z2367,Z3633⟩,⟨(R u82 Z909 82),Z1777,(R Z2749 u119 119),Z3854⟩⟩,⟨⟨⟨Z305,Z3970,Z305,Z305⟩,(R u95 Z1166 95),Z2019,Z3071⟩,⟨⟨Z530,(R Z4046 u91 91),Z530,Z530⟩,(R u59 Z1351 59),Z2211,Z3462⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4119,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1546,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3688⟩,⟨(R u18 Z973 18),(R u34 Z1811 34),Z2787,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3905,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z985 18),(R u98 Z1828 98),Z2795⟩,⟨⟨Z314,Z3976,Z314,Z314⟩,Z1186,Z2027,(R u59 Z3080 59)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,Z1394,Z2224,Z3488⟩,⟨⟨(R u95 Z767 95),Z4124,(R u95 Z767 95),(R u95 Z767 95)⟩,(R u127 (R u95 Z1594 95) 127),(R Z2512 u51 51),Z3706⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3923 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,Z1888,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z345,Z3995,Z345,Z345⟩,Z1215,Z2053,Z3221⟩,⟨⟨Z620,Z4068,Z620,Z620⟩,Z1440,Z2307,Z3540⟩,⟨⟨(R u80 Z819 80),Z4145,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u34 (R u1 Z1663 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3942,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1082 18),(R u34 Z1923 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),(R Z4017 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2102,Z3333⟩,⟨⟨Z646,Z4085,Z646,Z646⟩,Z1490,Z2344,Z3602⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4167,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1735 98),Z2710,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3959,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z1985,Z3007⟩,⟨⟨Z462,(R Z4034 u91 91),Z462,Z462⟩,(R u18 Z1305 18),(R u98 Z2151 98),Z3399⟩,⟨⟨(R Z694 u16 16),Z4106,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1526,Z2374,Z3642⟩,⟨Z917,(R u115 Z1782 115),Z2756,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),Z1854,Z2805⟩,⟨⟨Z320,Z3980,Z320,Z320⟩,Z1191,Z2034,Z3112⟩,⟨⟨(R Z564 u91 91),Z4055,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1401,Z2236,Z3495⟩,⟨⟨(R u80 Z807 80),Z4129,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1606,(R u34 (R u18 Z2557 18) 34),Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,Z1898,Z2912⟩,⟨⟨Z351,Z4000,Z351,Z351⟩,Z1223,Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,Z1447,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨⟨(R u80 Z823 80),Z4149,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u98 (R u65 Z1689 65) 98),Z2647,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3946,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1089 18),(R u98 Z1938 98),Z2965⟩,⟨⟨(R u1 Z424 1),Z4021,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,Z2112,Z3341⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,Z1502,Z2358,Z3615⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z275,Z3963,Z275,Z275⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z517,(R Z4038 u91 91),Z517,Z517⟩,(R u82 Z1319 82),Z2170,Z3439⟩,⟨⟨(R u80 Z712 80),Z4111,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1534,Z2378,Z3665⟩,⟨(R u115 Z950 115),(R u115 Z1792 115),Z2767,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3914,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),Z1874,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z332,(R Z3984 u91 91),Z332,Z332⟩,Z1198,Z2042,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z586 u16 16),Z4060,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1411,Z2247,Z3505⟩,⟨⟨(R u80 Z811 80),Z4134,(R u80 Z811 80),(R u80 Z811 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,Z1903,Z2922⟩,⟨⟨(R u80 Z384 80),Z4009,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1227,Z2064,Z3317⟩,⟨⟨Z630,Z4077,Z630,Z630⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3575⟩,⟨⟨(R u80 Z828 80),Z4158,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u34 Z1714 34),(R u115 Z2679 115),Z3801⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3950,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z1949 98),Z2992⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u34 Z2119 34),Z3353⟩,⟨⟨Z659,Z4098,Z659,Z659⟩,Z1507,Z2363,Z3619⟩,⟨(R u82 Z903 82),Z1751,Z2745,Z3848⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3967,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u95 Z1157 95),Z2013,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z524,(R Z4042 u91 91),Z524,Z524⟩,(R u82 Z1332 82),(R u59 Z2186 59),Z3456⟩,⟨⟨Z735,Z4115,Z735,Z735⟩,Z1541,(R (R Z2456 u47 47) u64 64),Z3682⟩,⟨Z970,(R u34 Z1801 34),Z2781,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3918,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1032,Z1881,Z2898⟩,⟨⟨Z340,Z3988,Z340,Z340⟩,Z1202,Z2046,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u80 Z603 80),Z4064,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1433,(R Z2298 u47 47),Z3525⟩,⟨⟨(R u80 Z815 80),Z4139,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u95 (R u80 Z1638 80) 95),(R u115 Z2624 115),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,(R u34 Z1911 34),Z2947⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1235,Z2091,Z3323⟩,⟨⟨Z634,Z4081,Z634,Z634⟩,(R u95 Z1476 95),Z2339,Z3591⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4163,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2690,Z3809⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3954,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R (R Z1979 u47 47) u55 55),Z2998⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3378⟩,⟨⟨Z670,Z4102,Z670,Z670⟩,Z1515,Z2368,Z3635⟩,⟨(R u82 Z910 82),(R u115 Z1778 115),(R (R Z2750 u119 119) u125 125),Z3857⟩⟩,⟨⟨⟨Z307,Z3971,Z307,Z307⟩,(R u95 Z1172 95),Z2020,(R u59 Z3073 59)⟩,⟨⟨Z531,(R Z4047 u91 91),Z531,Z531⟩,(R u59 Z1356 59),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3463⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4120,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1547,(R (R Z2461 u16 16) u64 64),Z3690⟩,⟨(R u18 Z974 18),(R u34 Z1813 34),Z2788,(R Z3901 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3906,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z986 18),(R u98 Z1837 98),Z2799⟩,⟨⟨Z315,Z3977,Z315,Z315⟩,Z1187,Z2028,(R u59 Z3081 59)⟩,⟨⟨Z551,Z4052,Z551,Z551⟩,Z1395,Z2228,Z3489⟩,⟨⟨(R u80 Z804 80),Z4125,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u127 (R u95 Z1595 95) 127),(R u115 Z2525 115),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,Z1892,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z346,Z3996,Z346,Z346⟩,Z1217,Z2054,Z3222⟩,⟨⟨Z621,Z4069,Z621,Z621⟩,(R Z1441 u91 91),Z2309,Z3542⟩,⟨⟨(R u80 Z820 80),Z4146,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u34 (R u1 Z1666 1) 34),(R (R u115 Z2644 115) u123 123),Z3767⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3943,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4018,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,Z2103,Z3335⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,(R Z1498 u125 125),Z2345,Z3604⟩,⟨(R u18 Z886 18),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨Z244,Z3960,Z244,Z244⟩,Z1129,Z1991,Z3010⟩,⟨⟨Z498,(R Z4035 u91 91),Z498,Z498⟩,(R u18 Z1306 18),(R u98 Z2152 98),Z3405⟩,⟨⟨(R Z695 u16 16),Z4107,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1530,Z2375,Z3644⟩,⟨Z922,(R u115 Z1789 115),Z2757,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),Z1855,Z2859⟩,⟨⟨Z328,Z3981,Z328,Z328⟩,Z1192,Z2039,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,Z1404,Z2240,Z3496⟩,⟨⟨(R u80 Z808 80),Z4130,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1617,(R u34 (R u18 Z2560 18) 34),Z3735⟩⟩,⟨⟨⟨Z113,Z3929,Z113,Z113⟩,Z1053,Z1899,(R u59 Z2914 59)⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,Z1224,Z2059,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z626,Z4074,Z626,Z626⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3561⟩,⟨⟨(R u80 Z824 80),Z4150,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u98 (R u65 Z1692 65) 98),Z2665,Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2966⟩,⟨⟨(R u1 Z426 1),Z4022,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,Z2114,Z3343⟩,⟨⟨Z653,Z4095,Z653,Z653⟩,Z1503,Z2359,Z3616⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2732,Z3831⟩⟩,⟨⟨⟨Z288,(R Z3964 u91 91),Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z518,(R Z4039 u91 91),Z518,Z518⟩,(R u82 Z1323 82),(R u59 Z2173 59),Z3445⟩,⟨⟨(R u80 Z713 80),Z4112,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1535,Z2379,Z3668⟩,⟨(R u115 Z953 115),Z1794,Z2768,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3915,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,Z1875,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z333,Z3985,Z333,Z333⟩,Z1199,Z2043,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4061,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1412,Z2276,Z3506⟩,⟨⟨(R u80 Z812 80),Z4136,(R u80 Z812 80),(R u80 Z812 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z1905,(R u59 Z2927 59)⟩,⟨⟨(R u80 Z388 80),Z4010,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1228,Z2070,Z3318⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3579⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4160,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1715 34),(R u115 Z2680 115),Z3803⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3951,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u98 Z1950 98),Z2994⟩,⟨⟨(R u65 Z441 65),Z4026,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3359⟩,⟨⟨Z663,Z4099,Z663,Z663⟩,Z1509,Z2364,Z3620⟩,⟨(R u82 Z906 82),Z1764,(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨Z300,Z3968,Z300,Z300⟩,(R u95 Z1160 95),Z2014,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z525,(R Z4043 u91 91),Z525,Z525⟩,(R u59 Z1345 59),(R u59 Z2190 59),Z3458⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4116,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1542,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3684⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),Z2782,Z3897⟩⟩⟩,⟨⟨⟨⟨Z88,Z3919,Z88,Z88⟩,Z1038,Z1882,Z2901⟩,⟨⟨Z341,Z3992,Z341,Z341⟩,Z1211,Z2047,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z608 80),Z4065,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1436,(R (R Z2299 u47 47) u61 61),Z3527⟩,⟨⟨(R u80 Z816 80),Z4140,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u95 (R u80 Z1640 80) 95),(R u115 Z2630 115),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u34 Z1917 34),Z2948⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2093,Z3325⟩,⟨⟨Z637,Z4082,Z637,Z637⟩,Z1478,Z2341,Z3594⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4164,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1730 98),Z2691,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3956,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R (R Z1982 u47 47) u55 55),Z3001⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3380⟩,⟨⟨Z679,Z4103,Z679,Z679⟩,Z1516,Z2369,Z3637⟩,⟨(R u82 Z912 82),Z1779,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z308,Z3972,Z308,Z308⟩,(R Z1178 u119 119),Z2021,(R u59 Z3074 59)⟩,⟨⟨Z536,(R Z4048 u91 91),Z536,Z536⟩,(R u59 Z1357 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3464⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z4121,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,(R u127 (R u95 Z1583 95) 127),(R u80 Z2476 80),Z3697⟩,⟨(R u18 Z981 18),(R u34 Z1814 34),Z2789,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
