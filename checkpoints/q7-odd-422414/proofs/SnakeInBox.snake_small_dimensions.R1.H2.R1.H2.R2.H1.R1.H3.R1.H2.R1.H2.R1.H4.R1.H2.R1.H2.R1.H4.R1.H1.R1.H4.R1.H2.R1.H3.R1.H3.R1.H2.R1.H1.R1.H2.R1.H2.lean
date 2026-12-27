import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 835651) (lf 155655) (lf 155655)) (lf 7315267629) (lf 16443416725) (lf 3375389)) (node (node (lf 43432789794827) (lf 133057014022256) (lf 43432789794827) (lf 43432789794827)) (lf 35737953542169) (lf 139103053652125) (lf 3539287)) (node (lf 84628054252200188107194376) (lf 118210990497927) (lf 62129722712141) (lf 133050571571216)) (node (lf 123705863938193) (lf 114363102445710) (lf 9298276040562678857908) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 138552290541646) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417102) (lf 53332287348809) (lf 3211559)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 123709823778976) (lf 3178857)) (node (lf 32437673615371) (lf 14027399305) (lf 139104396091597) (lf 10201382936)) (node (lf 1384611) (lf 114912858316945) (lf 136905641238713) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 131953275011240) (lf 990912328639266970) (lf 3391803)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 2007269) (lf 3539313)) (node (lf 121506840682645) (lf 120410416439435) (lf 132506990739632) (lf 10469818396)) (node (lf 3288670247) (lf 8855446076609772716176) (lf 139104597409980) (lf 16912449582))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 68725987057693) (lf 3260741)) (node (lf 10268893331) (lf 696397) (lf 1117020815994978472) (lf 83572547584016)) (node (lf 53328528793629) (lf 13758980237) (lf 134156727763122) (lf 827422)) (node (lf 15637749897) (lf 1089988771796639890) (lf 3178761) (lf 13825065024)))) (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 5973401671) (lf 3408159)) (node (node (lf 113809185431687) (lf 138554706460786) (lf 113809185431687) (lf 113809185431687)) (lf 66524816023577) (lf 9298167940976811278492) (lf 3359067)) (node (lf 828750302635278484) (lf 1646665) (lf 68727060930637) (lf 10200793112)) (node (lf 123156108083344) (lf 53331750412361) (lf 942183) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 15369683030) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 53332287332377) (lf 3359023)) (node (lf 1812111379) (lf 35738222026781) (lf 123709823778976) (lf 3391851)) (node (lf 120407060603027) (lf 50033081294923) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 1482921) (lf 132506252353743) (lf 136905574121656) (lf 548910))) (node (node (node (lf 2885804043) (lf 15033213024) (lf 2885804043) (lf 2885804043)) (lf 63225878437907) (lf 1810525) (lf 3277117)) (node (lf 99516339658901) (lf 1441187618913452080) (lf 6913024071) (lf 3277175)) (node (lf 8117414157133615939732) (lf 1053955576194228362) (lf 1990771) (lf 136349911810076)) (node (lf 3825606697) (lf 102158438002440724053245970) (lf 3162371) (lf 14362001466))) (node (node (node (lf 9887797121271134789642) (lf 16644874360) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685058227) (lf 123709890977949) (lf 3162443)) (node (lf 14429659287) (lf 1876169) (lf 1630362445917470762) (lf 9664053264)) (node (lf 35736342749201) (lf 14832738445) (lf 68727597867061) (lf 16107044894)) (node (lf 32438747488267) (lf 5973385299) (lf 3244301) (lf 827456)))) (node (node (node (node (lf 1335435) (lf 123159127523406) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 12617969311018801217558) (lf 3522847)) (node (lf 1187857) (lf 16711622825) (lf 53332555800657) (lf 3539291)) (node (lf 17044376608787) (lf 5436416009) (lf 110016824868412175078228012) (lf 10201022488)) (node (lf 1368227) (lf 62128917192781) (lf 2039929) (lf 15704342563))) (node (node (node (lf 13356032135) (lf 133055269191766) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 1794139) (lf 3522863)) (node (lf 3422773267) (lf 68723570860061) (lf 133056209641634) (lf 3244397)) (node (lf 119857237680266) (lf 99740291179273090748661770) (lf 62129722499121) (lf 10469457948)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 1711436585663037500) (lf 15033172014))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 16308920467) (lf 53332555816989) (lf 3440961)) (node (lf 954862087519273109) (lf 581699) (lf 66528037642343) (lf 3219847)) (node (lf 1288047087694594070) (lf 6241755211) (lf 7718330451) (lf 376862)) (node (lf 11879653543) (lf 133605361361107) (lf 3260675) (lf 1876026))) (node (node (node (lf 95118293082253) (lf 16107044966) (lf 95118293082253) (lf 95118293082253)) (lf 16443187381) (lf 121510733389981) (lf 3457359)) (node (lf 1253401) (lf 125358554317000) (lf 130307900334251) (lf 113259361976336)) (node (lf 35736342732825) (lf 1504246261309063182) (lf 136905641320629) (lf 376867)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3522833) (lf 16107044928)))) (node (node (node (node (lf 2617319431) (lf 128656685744206) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 14430126230) (lf 3260709)) (node (lf 97316510998665) (lf 33539064422427) (lf 1585320401054597152) (lf 3473761)) (node (lf 50029725442067) (lf 14027399367) (lf 132507057873069) (lf 119856968712216)) (node (lf 434211) (lf 62128917192721) (lf 8121032793) (lf 16241279011))) (node (node (node (lf 84122371432583) (lf 14630559834) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 1558295504352788506) (lf 3309875)) (node (lf 14161207443) (lf 68723839311917) (lf 958565) (lf 3408241)) (node (lf 85837127663781805736280076) (lf 113813212455051) (lf 1657386792259289136) (lf 117658213859356)) (node (lf 10847144904496058220550) (lf 132505178546321) (lf 139104664527037) (lf 15704342574))) (node (node (node (lf 13624254603) (lf 835685) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 68725987057749) (lf 3547567)) (node (lf 47830836387863) (lf 598083) (lf 136905372803273) (lf 3473789)) (node (lf 1318945) (lf 7315628109) (lf 134706483585203) (lf 13825064990)) (node (lf 11879653513) (lf 133605092909203) (lf 3482023) (lf 16241279034))) (node (node (node (lf 25840603766799) (lf 131957099724906) (lf 25840603766799) (lf 25840603766799)) (lf 1515671) (lf 139103322218701) (lf 3162451)) (node (lf 48932092846089) (lf 47834057990151) (lf 1062978719843958954) (lf 15369109520)) (node (lf 53330676293657) (lf 114912858267791) (lf 139104933028021) (lf 524323)) (node (lf 4094009387) (lf 14832804051) (lf 3424537) (lf 13825065027))))) (node (node (node (node (node (lf 548871) (lf 15704342595) (lf 548871) (lf 548871)) (lf 4094009357) (lf 1098999269653364884) (lf 3391773)) (node (node (lf 25840603750407) (lf 136355548954736) (lf 25840603750407) (lf 25840603750407)) (lf 66524816023605) (lf 9298167940976811344076) (lf 3178841)) (node (lf 101715631349911) (lf 118211393151111) (lf 62129722712109) (lf 136349106503696)) (node (lf 123705863905425) (lf 113813011087502) (lf 991347) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 119861129461846) (lf 10134560903) (lf 10134560903)) (lf 1360113478899384334) (lf 66526963769431) (lf 3309863)) (node (lf 7674638256168252850316) (lf 1548349) (lf 15101296800) (lf 3211625)) (node (lf 50029859659787) (lf 15638012041) (lf 139104396091565) (lf 128653061865496)) (node (lf 1417379) (lf 123709085573321) (lf 16712106216) (lf 16912769148))) (node (node (node (lf 900812294652502150) (lf 133055537627226) (lf 900812294652502150) (lf 900812294652502150)) (lf 131953275011216) (lf 120960977617050) (lf 3473723)) (node (lf 15944596496403) (lf 103915929829532) (lf 7047274595) (lf 3309941)) (node (lf 121506840682637) (lf 129206509461643) (lf 132506990543024) (lf 128653330300956)) (node (lf 3825541159) (lf 1728595) (lf 139104597278908) (lf 524346))) (node (node (node (lf 13624369291) (lf 16241279077) (lf 13624369291) (lf 13624369291)) (lf 4094074901) (lf 123709890978005) (lf 3293509)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 1925227) (lf 85771570872336)) (node (lf 18144022437905) (lf 14832771277) (lf 133605831098546) (lf 1875998)) (node (lf 1400875) (lf 1089990970819895442) (lf 3211529) (lf 14362001472)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 5973401623) (lf 3440927)) (node (node (lf 79174434898054) (lf 138555109113976) (lf 79174434898054) (lf 79174434898054)) (lf 11511308765289616048152) (lf 9298154428528259072156) (lf 3391835)) (node (lf 828746454143238280) (lf 4899528713) (lf 68727060930605) (lf 10200834072)) (node (lf 319523) (lf 62128917192783) (lf 942167) (lf 1335397))) (node (node (node (lf 11208351879) (lf 14362132566) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 53332287234073) (lf 3408175)) (node (lf 1812127763) (lf 68723839311931) (lf 1859683) (lf 3457387)) (node (lf 120407060603019) (lf 58829979623499) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 1876137) (lf 123709085573265) (lf 16712007864) (lf 13825065006))) (node (node (node (lf 5033287691) (lf 15369764960) (lf 5033287691) (lf 5033287691)) (lf 11289920812058490978322) (lf 53332555817045) (lf 3350935)) (node (lf 117108525703317) (lf 1441187618913452064) (lf 6913024039) (lf 3342711)) (node (lf 8117414157133615939724) (lf 1053962173263995018) (lf 7852679251) (lf 138548935098396)) (node (lf 3825541129) (lf 120410953392339) (lf 3187075) (lf 14630469690))) (node (node (node (lf 86321394720907) (lf 16912449637) (lf 86321394720907) (lf 86321394720907)) (lf 16443154611) (lf 139103053766869) (lf 3342667)) (node (lf 14429642899) (lf 1745101) (lf 1630362445917274154) (lf 9664151568)) (node (lf 53328528793617) (lf 8707854109071898132620) (lf 112434528969722038816768052) (lf 16241279006)) (node (lf 58827831894059) (lf 7852433491) (lf 3326221) (lf 1876032)))) (node (node (node (node (lf 1335443) (lf 13825253454) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 118211661586583) (lf 3178789)) (node (lf 82209907429036952849072140) (lf 16711622809) (lf 1585320401323098192) (lf 3318163)) (node (lf 17044376608779) (lf 7047159881) (lf 110016824881924623227781164) (lf 10201071640)) (node (lf 1400995) (lf 53331750395921) (lf 8121131113) (lf 15704809578))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 1558296054712647754) (lf 3162419)) (node (lf 5570453523) (lf 35738221977629) (lf 827491) (lf 3309933)) (node (lf 119857170497674) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 10469507100)) (node (lf 1368103) (lf 132505178579089) (lf 1711436585662906428) (lf 827438))) (node (node (node (lf 9597722763) (lf 133055940280416) (lf 9597722763) (lf 9597722763)) (lf 1089970077883973778) (lf 68725718605909) (lf 3473729)) (node (lf 1237015) (lf 614467) (lf 62129454243913) (lf 3375485)) (node (lf 1288047087694594062) (lf 6241787981) (lf 7718199347) (lf 475166)) (node (lf 11342766217) (lf 133604958691475) (lf 3293443) (lf 835642))) (node (node (node (lf 112710479126669) (lf 16241279078) (lf 112710479126669) (lf 112710479126669)) (lf 16443220149) (lf 139103053766813) (lf 3490127)) (node (lf 31337759301653) (lf 1630279) (lf 129758144512202) (lf 117657408552976)) (node (lf 35736342732817) (lf 1504246261309030414) (lf 139104664576213) (lf 1335342)) (node (lf 94569476931722) (lf 5973385237) (lf 3162391) (lf 16241279040)))) (node (node (node (node (lf 2617368583) (lf 131955220676686) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 14430027926) (lf 3309861)) (node (lf 114910844559497) (lf 1414163272303001642) (lf 12986944727638820388896) (lf 3490145)) (node (lf 50031738724379) (lf 15638012103) (lf 139104127639757) (lf 123155503644696)) (node (lf 434217) (lf 101553901283135817486237712) (lf 8121032761) (lf 16241680498))) (node (node (node (lf 110510650499207) (lf 15369715802) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 121510733439179) (lf 3326259)) (node (lf 12013756563) (lf 68723839311901) (lf 1876195) (lf 3457393)) (node (lf 88521223397525) (lf 129207314784459) (lf 132507057856721) (lf 119857237147676)) (node (lf 11342766215) (lf 132506252353681) (lf 139104664395965) (lf 16107044910))) (node (node (node (lf 10403045515) (lf 1876070) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 53332555767837) (lf 3178821)) (node (lf 47830836371475) (lf 630851) (lf 136905372803241) (lf 3506557)) (node (lf 18144022470681) (lf 14027432139) (lf 133605898215603) (lf 14362001438)) (node (lf 15637815465) (lf 133605361344659) (lf 3514795) (lf 16643981370))) (node (node (node (lf 43432789811215) (lf 133056611369066) (lf 43432789811215) (lf 43432789811215)) (lf 1466519) (lf 123709890863261) (lf 3277139)) (node (lf 84628054144109948558278664) (lf 56630151012359) (lf 129207784521898) (lf 9664512016)) (node (lf 53330676293649) (lf 114363102478534) (lf 136905641074869) (lf 1335360)) (node (lf 7315234859) (lf 16443416787) (lf 3522841) (lf 14362001475))))) (node (node (node (node (node (lf 155659) (lf 16107044931) (lf 155659) (lf 155659)) (lf 7315365933) (lf 1761367) (lf 3522845)) (node (node (lf 43433863667727) (lf 138554572243056) (lf 43433863667727) (lf 43433863667727)) (lf 35737953443865) (lf 8265136760400524181660) (lf 3211609)) (node (lf 6789122479188201341064) (lf 113263121064070) (lf 68726792478797) (lf 138548129792016)) (node (lf 88521156264080) (lf 1712209) (lf 991335) (lf 14630469667))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 53332287348761) (lf 3162411)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 123709823778976) (lf 3342697)) (node (lf 50031738740763) (lf 1044949476249747592) (lf 132507057627309) (lf 131951596797976)) (node (lf 1482915) (lf 132505178595529) (lf 136905574121656) (lf 475182))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 131953274978448) (lf 120960977551514) (lf 3506491)) (node (lf 46730922074131) (lf 138551150149804) (lf 7047274567) (lf 3342709)) (node (lf 121506572181645) (lf 129207314768011) (lf 132506722107568) (lf 131951865233436)) (node (lf 2751782921) (lf 50033483997203) (lf 139104060407996) (lf 548922))) (node (node (node (lf 13624500363) (lf 16242221170) (lf 13624500363) (lf 13624500363)) (lf 7852236853) (lf 123709890977997) (lf 3342661)) (node (lf 10268893319) (lf 1679561) (lf 59930564976683) (lf 9663922192)) (node (lf 35736342749209) (lf 15906513101) (lf 2007157) (lf 835614)) (node (lf 32438747504683) (lf 1089990970954113170) (lf 3227913) (lf 14630469696)))) (node (node (node (node (lf 1335431) (lf 117661569302606) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 5839151127) (lf 3473695)) (node (lf 113259362508938) (lf 16711622837) (lf 9298167940976408625308) (lf 3473755)) (node (lf 828750302635278472) (lf 5973352521) (lf 68726792233005) (lf 10939990040)) (node (lf 352291) (lf 53331750412305) (lf 843863) (lf 835619))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 66526963769369) (lf 3457327)) (node (lf 3422740499) (lf 68723570860085) (lf 63229100089443) (lf 3506539)) (node (lf 85772310036618) (lf 58829979639883) (lf 9298240007367613317292) (lf 10469228572)) (node (lf 1876141) (lf 132505178595473) (lf 2072701) (lf 14362001454))) (node (node (node (lf 2885902347) (lf 15033221216) (lf 2885902347) (lf 2885902347)) (lf 12148170899) (lf 53332555817037) (lf 3375425)) (node (lf 954862087250813074) (lf 1441187618913386528) (lf 6912794663) (lf 3449251)) (node (lf 8117414155484147122316) (lf 1679437) (lf 7852679219) (lf 286750)) (node (lf 7046897705) (lf 133605092925651) (lf 3195139) (lf 15033172026))) (node (node (node (lf 95117487743115) (lf 16913309820) (lf 95117487743115) (lf 95117487743115)) (lf 12685090997) (lf 121510733455517) (lf 3359055)) (node (lf 14429642887) (lf 1876173) (lf 1630361895557480490) (lf 9664200720)) (node (lf 53330676293663) (lf 1695823) (lf 139104933028083) (lf 16643981342)) (node (lf 58827026554891) (lf 5704933397) (lf 3457297) (lf 835648)))) (node (node (node (node (lf 89070240874630) (lf 15369617486) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 14430126278) (lf 3195173)) (node (lf 82209907429036952849072136) (lf 136901614280857) (lf 1585320401323098144) (lf 3375457)) (node (lf 32437673631771) (lf 5973286921) (lf 139104396091627) (lf 10201096216)) (node (lf 1466531) (lf 62128917192777) (lf 8121131097) (lf 16107044899))) (node (node (node (lf 9740205152083120300038) (lf 138552827412566) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446957) (lf 1558296054712647706) (lf 3195187)) (node (lf 10403111059) (lf 68723839311925) (lf 860261) (lf 3285391)) (node (lf 51129237069837) (lf 120410416455883) (lf 1657386792527921200) (lf 10469531676)) (node (lf 56628003282983) (lf 132506252353737) (lf 1711436585126035516) (lf 1876014))) (node (node (node (lf 10403029131) (lf 136354475212896) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 68725718605901) (lf 3506497)) (node (lf 17044108140563) (lf 680003) (lf 62129454243881) (lf 3391869)) (node (lf 1288047087694561294) (lf 7315529805) (lf 134706483716307) (lf 524318)) (node (lf 15637749927) (lf 133605361377491) (lf 3326211) (lf 15704342586))) (node (node (node (lf 112711552868493) (lf 16643981414) (lf 112711552868493) (lf 112711552868493)) (lf 1515699) (lf 139103322218709) (lf 3539279)) (node (lf 48929945346057) (lf 47834058006599) (lf 129758144512170) (lf 119856431841296)) (node (lf 53330676293661) (lf 1504245711217672206) (lf 139104664576181) (lf 475171)) (node (lf 1417261) (lf 6241820693) (lf 3211543) (lf 16643981376)))) (node (node (node (node (lf 2617434119) (lf 133054732320846) (lf 2617434119) (lf 2617434119)) (lf 26941189349391) (lf 118211594469526) (lf 3326245)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 123709890896033) (lf 3514795)) (node (lf 32437673615379) (lf 13490512009) (lf 139104127639725) (lf 10201374744)) (node (lf 434221) (lf 123709085573325) (lf 8120901689) (lf 16643981347))) (node (node (node (lf 110511187370119) (lf 14630568026) (lf 110511187370119) (lf 110511187370119)) (lf 132503030800529) (lf 121510733439131) (lf 3211577)) (node (lf 14161240211) (lf 95509714816837451367415836) (lf 1908965) (lf 3482023)) (node (lf 121506840682651) (lf 120410282221707) (lf 132506789224625) (lf 123155772080156)) (node (lf 92370185240710) (lf 8265082710607389065360) (lf 139104127525053) (lf 16241279022))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 68725987057741) (lf 3195205)) (node (lf 47830836371463) (lf 696387) (lf 136904835670185) (lf 3539325)) (node (lf 18144022470673) (lf 14832738507) (lf 134156727894226) (lf 14630469662)) (node (lf 12416524425) (lf 1089990970954121427) (lf 3547567) (lf 16912449594))) (node (node (node (lf 43433863553039) (lf 136355146301546) (lf 43433863553039) (lf 43433863553039)) (lf 101167016493206) (lf 139103322218653) (lf 3342675)) (node (lf 84628054252200188107210772) (lf 118211393167559) (lf 1941613) (lf 128652524994576)) (node (lf 88521223381137) (lf 936862535504150670) (lf 139104664330421) (lf 1335363)) (node (lf 4094042157) (lf 14295916693) (lf 3244315) (lf 14630469699))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 5973401683) (lf 3359007)) (node (node (lf 113809185431691) (lf 136355683172466) (lf 113809185431691) (lf 113809185431691)) (lf 66524816023593) (lf 9298167940976811344028) (lf 3277145)) (node (lf 720660063086346376) (lf 117661167575174) (lf 68726792478765) (lf 85772107743256)) (node (lf 123156108116120) (lf 53331750412365) (lf 991319) (lf 14631067738))) (node (node (node (lf 13355786375) (lf 14362124374) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 48934106505241) (lf 3244331)) (node (lf 7674638256168252833928) (lf 35738222026797) (lf 15101198496) (lf 3359083)) (node (lf 85232590957988797898440714) (lf 1663051) (lf 139104127393965) (lf 133051108442136)) (node (lf 1417385) (lf 114912858284177) (lf 16712106168) (lf 524334))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 120410617757850) (lf 3522875)) (node (lf 86321931657363) (lf 35738222010417) (lf 7047274535) (lf 3252619)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 7046766631) (lf 50033618214931) (lf 1139544861982818492) (lf 13825065018))) (node (node (node (lf 7453250302387237781643) (lf 16643981413) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622771) (lf 139103322218715) (lf 3408201)) (node (lf 118207768879239) (lf 1745097) (lf 1630362445917470794) (lf 10939924496)) (node (lf 53328528793625) (lf 15906611405) (lf 68727597867093) (lf 15704342558)) (node (lf 58827026571307) (lf 1744981) (lf 3293449) (lf 15033172032)))) (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 5839052823) (lf 3490079)) (node (lf 113259362508934) (lf 12416524441) (lf 1843297) (lf 3490139)) (node (lf 1269787) (lf 7047094345) (lf 110016382146554406048989228) (lf 10200924184)) (node (lf 417827) (lf 62127843434513) (lf 1684412238985478230) (lf 1335398))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 5570224147) (lf 68723570860077) (lf 128658163130530) (lf 3539307)) (node (lf 119857237680274) (lf 99739700883462732043010058) (lf 1974385) (lf 10469359644)) (node (lf 1876149) (lf 132506252353741) (lf 1711436585663037532) (lf 14630469678))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 16308936883) (lf 68725987057755) (lf 3408193)) (node (lf 954862087519248530) (lf 1441187618644951072) (lf 1908841) (lf 3187075)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 64329148424243) (lf 1335326)) (node (lf 7046766601) (lf 118211795902611) (lf 3227907) (lf 827450))) (node (node (node (lf 112709673787531) (lf 15704342630) (lf 112709673787531) (lf 112709673787531)) (lf 12416622741) (lf 139103053766861) (lf 3408207)) (node (lf 963853893275631750) (lf 1876181) (lf 130307900334283) (lf 9664225296)) (node (lf 18143888220177) (lf 1504246261309063238) (lf 136905641320661) (lf 16912449566)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 3490065) (lf 15704342592)))) (node (node (node (node (lf 1543577607) (lf 13825261646) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 118211594469526) (lf 3227941)) (node (lf 97317584773263) (lf 136901614182553) (lf 1585320401323032608) (lf 3408225)) (node (lf 50029859676187) (lf 99135754527527676485877768) (lf 132507057873101) (lf 113259898847256)) (node (lf 1859747) (lf 53331750363153) (lf 8121131065) (lf 16107462768))) (node (node (node (lf 9740205152083657170950) (lf 123159932829786) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446953) (lf 1558296054712582170) (lf 3277107)) (node (lf 12013723795) (lf 35738221912093) (lf 893029) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 1657386792527724592) (lf 113260167282716)) (node (lf 56628003266567) (lf 123709085524113) (lf 139104664527069) (lf 835630))) (node (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 68725718605853) (lf 3522881)) (node (lf 17044108140551) (lf 811075) (lf 108807751456828358694338600) (lf 3416479)) (node (lf 1288046537603203086) (lf 5436448781) (lf 134706483716275) (lf 548894)) (node (lf 12416589993) (lf 120410953375891) (lf 3350935) (lf 16107044922))) (node (node (node (lf 1171471) (lf 16912449638) (lf 1171471) (lf 1171471)) (lf 12416606359) (lf 123709890928797) (lf 3211601)) (node (lf 48932092846103) (lf 56630151028807) (lf 129758144315562) (lf 123154966773776)) (node (lf 35736342700049) (lf 114912858300615) (lf 139104933028053) (lf 1335354)) (node (lf 3288703019) (lf 7852433429) (lf 3277079) (lf 16912449600)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 53332287348821) (lf 3162407)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 15101296848) (lf 3539297)) (node (lf 50029859659795) (lf 15638077641) (lf 130307900154029) (lf 15369175064)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 66527500640313) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 97318323159184) (lf 120960977617098) (lf 3359035)) (node (lf 14161436819) (lf 139100905971869) (lf 1941733) (lf 3506545)) (node (lf 121506572230805) (lf 129207314800843) (lf 132506990739664) (lf 15369207836)) (node (lf 1384489) (lf 8855378520966094717072) (lf 139104597410012) (lf 16643981358))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 3825639445) (lf 53332555702301) (lf 3227973)) (node (lf 10256777027746147745798) (lf 630857) (lf 1080992018976014504) (lf 3383707)) (node (lf 35736342749213) (lf 15906480331) (lf 134156727894194) (lf 15033171998)) (node (lf 15637881001) (lf 981902380739747986) (lf 3383707) (lf 548928))) (node (node (node (lf 25840603750411) (lf 138554169589866) (lf 25840603750411) (lf 25840603750411)) (lf 1515577) (lf 139103053717661) (lf 3424599)) (node (lf 84628054252200188107210760) (lf 113812943986823) (lf 68727060930667) (lf 131951059927056)) (node (lf 123705863938201) (lf 114363102478478) (lf 9298262528114529304756) (lf 13825761358)) (node (lf 3288702989) (lf 16443482325) (lf 3277083) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9a446c3d50829 0x1bb2447c2330472 0x224644786e90462 0x21c2449c38b06dd) (w 0x225e44188958b0a 0x22661c1831906fd 0x882419c58d1065 0x1b7c303489b80f2)) (q (w 0x1c8244fc64d113b 0x1b7c32648a1885a 0x229644f82cc9147 0x5b4453c12502a1) (w 0x22a6422876d0fb6 0x2152455c5850e41 0x22a456c84d0b0a 0xe841bf48af80ba))) (q (q (w 0x22ce2ee86569163 0x228643a88a11099 0x183c16785db0ca9 0x22de09287cc916b) (w 0x126245cc6df0c51 0x4943e948bb82da 0x227434a48bd907a 0x18fe36f863e917f)) (q (w 0xe6437d48c18d2a 0xe6437248c390e2 0x1a4c30d48c58ed2 0xb8c463c19f0cc6) (w 0x232e2c2884c9193 0x10fa466c8a30c51 0xa41c048cf867e 0x234e2c2886e91a3)))) (q (q (q (w 0xbc246ac6df0d6d 0xbc246bc3a1074e 0x177430848d98672 0x185c36386b08c23) (w 0x17ba288c19f0a22 0x236e35f85ef8d3a 0x1ada46ec55509e5 0x8c416748df9172)) (q (w 0x18b435e860c91c3 0x2396154874491c7 0x239e3e985850fb5 0x1fb2474c58d0fa5) (w 0x39c20d48eb8b0a 0x16142c3882a91db 0x23bc419887491df 0x23c609281529067))) (q (q (w 0x7ac11048f382da 0x23de3a8875311eb 0x23e60b681690ded 0xb3c24c859f0a71) (w 0x167e32686950d6e 0x18ca47dc5851079 0x67c12586130d9e 0x23f615582c88c67)) (q (w 0x6f247fc3190835 0xe7c17849018062 0x54a481c319060a 0x18fc326490591c6) (w 0x2426165829b120f 0x88a485c16d0556 0x55430685d90c5a 0x243e2b68560921b))))) (q (q (q (q (w 0x2446166889f02a9 0x244e2ef860702a9 0x245636a86d70d2d 0x168a48bc3a9094d) (w 0x1e0c00a491989b2 0x247634e869a9237 0x248624b891f8caa 0x1af43384923859a)) (q (w 0x177c31482228ce3 0x249616686298c9a 0x249e2ef866d06e5 0x19ca494c3b5094d) (w 0xdcc339c62f0d3a 0x22fc24b492b8446 0x1b5436b864e925b 0xb32498c2cd125f))) (q (q (w 0x24ce34d85db0caa 0x1a5449ac6df0d11 0x24e62ed8644926f 0x182449dc6d70c81) (w 0x24e649c868e927b 0x1b4a3c3c7870029 0x1e8c00a493f926a 0x1dee3bd80149283)) (q (w 0x523c4c7890029 0xe8c17847778eee 0x129c23c84751287 0x11944a149458946) (w 0x11e423a82f09287 0x11bc19a8444928f 0x18b62ec862c9293 0x12fc26082c30b81)))) (q (q (q (w 0x4ba4a5c1ad035e 0xbc2097c131001e 0x1fac3f08131873a 0x253e123829c929b) (w 0x254625f84c10b7d 0x1b0233fc6cd0cfd 0x195e32b85390bba 0xbc2318c5dd0c61)) (q (w 0x1b5c36a446f88de 0x176e2ed860e92a7 0x67c31e86d10c29 0x20a43c181b08c1f) (w 0x255632d82e28f07 0x255e25f84c10b81 0x1e8e43687a30361 0x25663ad85870ed9))) (q (q (w 0x175e0cf85d70c39 0x97e171825f118d 0x1a5230ec56d0b4d 0xf5c20c48c79172) (w 0x25762b6855e92b7 0x1a54336c6df0cd9 0x258636b868a92bf 0x251c17883af093d)) (q (w 0x169c2d5857709b2 0x259617e838092c7 0x18324b3c56d0b45 0x25ae1b989698ce2) (w 0x5524b6c5210a85 0x17c045496f92d6 0x25ce1c0837b12e3 0xe024bac341087d)))))) (q (q (q (q (q (w 0xaa43a54977860e 0xaa43a049798556 0xaa43ec497b8fa6 0xaec3e0497d8e8e) (w 0x22d40aa497f8e5e 0x183e307828a9303 0x1dcc00a498390ce 0x1dfe3bf8014930b)) (q (w 0x261e25d84c10ab9 0x14fa4c4c9030a89 0x262e17889030a4a 0x6f24c6c3cf0831) (w 0x162441841bd8322 0x4543a0498f8b1a 0x16924c8c7d30eca 0x1aea4c9c4bd0982))) (q (q (w 0x265e29c89958bb2 0x2666105821709ed 0xa7a4cdc6df0d4d 0xb3a4cec2b103d6) (w 0x2354353499f845e 0xe02353c4e90a6a 0x75c11f48d58606 0x268e49782ca9343)) (q (w 0x14aa192c1df0649 0x1b3c2e449a5897e 0x67c0038613134f 0x26ae0f582249353) (w 0x26b611088cd0599 0x1a4d7c22f0556 0xc1a2e4c5cb0b92 0x254c35c45cb8632)))) (q (q (q (w 0xe0c2e5837e9363 0x26ce36b862a8b97 0x241c16546418c82 0x26de483829e936b) (w 0x26e63ed81eb0f7d 0x524ddc3a505e1 0x191a4dec029016a 0x13f42da45dd8bba)) (q (w 0x65c25d84b08c8f 0x26fe31f86d28963 0x270602e805f09f5 0x194a4e1c51509e9) (w 0xb3c2ecc6bb0bb2 0x271628a85be8d77 0x10fc237c46b08dd 0x272635e86aa938f))) (q (q (w 0x272e2e282730b7d 0xe024e6c6d70d51 0x237c11049cf874a 0x1aa64d986a891bf) (w 0x19e632d86cf0cf1 0x196c334c6cf0cd1 0x250a197c2e3065e 0xea424f494388c6)) (q (w 0x274619f84469367 0x1bfa4e9c5770b85 0x8c44eac7bb045e 0x275644889d493af) (w 0x168a4ecc4ff0b69 0xbf420d49db899e 0x277e1ea844693bb 0x25324f0c4ff0a6d))))) (q (q (q (q (w 0xbc24a6c7e10746 0x119417849e385fa 0x279e231849e93cb 0xdea4f4c2b10e65) (w 0x76c27049eb85fa 0x10724f6c53f0a86 0x7ac3e149ef8606 0x27ce25884f893e3)) (q (w 0x15fa4fac3f905e1 0x9c62d185ab04e2 0x90a4f2c46313c9 0x168a121c245034e) (w 0x16aa122c4cf0aca 0x77c26f49f7899e 0x4c24fcc5a30b4e 0xea41bd41318746))) (q (q (w 0x1c36386801493f7 0x177e2ef86d30b69 0xb8c00389a70cb5 0x10641fc84a28cb7) (w 0x6860d08014934f 0x128a4fec3b505e1 0x12ba4ffc4a706c6 0x24cc24a44af8976)) (q (w 0x121c17584889267 0x12261cc8498890f 0x1062500c69d0d7d 0xffc2ae4a0387aa) (w 0x281e1e88443140b 0x170a504c33f06f5 0x13742d14a0b88ce 0x168c0ef85a689bb)))) (q (q (q (w 0x3ac076801483bf 0x283e45f8494941b 0x2846223835d0885 0x1822509c0d902a1) (w 0x24f40a94a158dae 0x286649e829e942f 0x16fa50dc1151426 0x18c1a44a1d842e)) (q (w 0xb2a1a4c443087e 0xd9c2954a1f8576 0x10cc2ef86888a57 0x288627f84e68bbf) (w 0x288e013831d0085 0x285434541dd83ba 0x49421b88a70d17 0x27f61d789fc942b))) (q (q (w 0x28961968117086d 0x151429f82130a55 0x1aac35e868c8a57 0x289e45f84988d57) (w 0x4540a84a2982a6 0x1b840ae87069457 0x28c0108042945b 0x113c21b4021814e)) (q (w 0xe040158972945f 0x18c02d837e9463 0x10d449b84949467 0xcdc28d84f2946b) (w 0x1a6e500869a946f 0x280626983950a65 0x1e9a51cc16d0f4d 0x14640d84a3b82ea))))))) (q (q (q (q (q (q (w 0x169c0ef89f904ce 0x28fe5138150947b 0x28f62b78a3d0ac1 0x1eda51dca3b0e5d) (w 0x290e3df8a418b0a 0x1eb20e8c1d10379 0x16143df4a458b1a 0x1eda524c56f148f)) (q (w 0x5e43d34a4b8b1a 0x1ed43b98a3c949b 0x28e651c8750947b 0x291a332c66505c5) (w 0x16d251ec7b7147a 0x5e41658a4f925e 0xe1424b4a518556 0x168a529c37f0d2a))) (q (q (w 0xaac3d24a558a76 0x54252cc7a714af 0xac43974a5b917e 0x1054017841894bb) (w 0xdfc016837a94bf 0xc0c014838294c3 0xac414e4a6393de 0x292e52587ac94cb)) (q (w 0x1052533c3a914c1 0xc1a534ca5f060a 0x54a535c37b14c2 0xe640b58497117e) (w 0x21c3a886e9024a 0xdfc5308077002a 0x291245fc7a50ee6 0x94445f8a6d94d2)))) (q (q (q (w 0x29be22787b70f76 0x29ac20c80eb117d 0x29ce14885aa94e3 0x13443df85710362) (w 0x1eac1c58533099e 0x1b5436b86b914e2 0x29bc2b085650b5e 0xd941af84fd0ee6)) (q (w 0x145c3db87bb0a3e 0xbc428d87c1089e 0x14da28fc7b5147a 0xd9c24f46d58716) (w 0x29c61788a6f86ca 0x147c3d887b5147a 0x147c21f87ae8a3f 0x28f4178836706be))) (q (q (w 0xf6445f451f8f6a 0x24dc24b48bf94d6 0x28f6092816d086a 0x29d63d287510f4e) (w 0x113c45f87ab0716 0xf0c28d83650f82 0x291245fc7bb0a3e 0x29e61788a77879a)) (q (w 0x1edc28f87b5117e 0x145c53c48bf8f62 0x1edc28f87b5117e 0x22fc1af8a78917f) (w 0x22fe3db851f0f6a 0x1ebc53cc3d51489 0x22fe3db851f117e 0x22fc52283cd14e1))))) (q (q (q (q (w 0x147e3db87b50a3e 0x1e9c092816d1469 0x157a45fc7a50ea2 0xb8a538c571049e) (w 0x26c42d7465f8cbe 0xac1c049b18a66 0x29f6092875094f7 0x106253fc56d0b7d)) (q (w 0x1a5424b4a8181d6 0x181c3e086df089e 0xe141b188a714fe 0x1c3c3d2837f02ce) (w 0x2834074805d0ea2 0x34c19b84f70ee6 0x13da303c51f0832 0xb0a36fc1e3064e))) (q (q (w 0x181c5344a839332 0x1062303c7b505e2 0x1dcc1bf8a33137a 0x9fc50f87a6937b) (w 0xd8c4de8a68950b 0x1ebc508833b087e 0x181e3da82f10c0e 0xdfc27b805d1419)) (q (w 0x10645348131066e 0x147c3b986070f62 0xa82303c7b505e2 0xe404f4773824a) (w 0x283619b8a6a937b 0x2912543c2f10262 0x1ba2303c7b70c0e 0x93c2b04a898302)))) (q (q (q (w 0x15942d74a8b8ae2 0x2a3e0928436951b 0xe141c78a890951 0x198e33182e29513) (w 0x15742b1826b0b01 0x1edc3038a469523 0xdc44af84968c0f 0x2a5610485429527)) (q (w 0x106233cc67905c5 0x1a743474a9784f6 0x158454b8a4a8d1f 0x1a22303c6070ade) (w 0x1e92344c2cb1146 0x32c201469d8236 0x1254460829c8807 0xd1a451c16d024a))) (q (q (w 0xd1e27a84f300ca 0x291a460c4750b7d 0xa6a303c7b70c0e 0x251c2df4a99848e) (w 0x2a764df85b29537 0x54a54fc07b02a5 0x12ba4b5c07b12d6 0x65412944af832e)) (q (w 0x15fe260857e84a7 0x16020f9c19303e5 0x12fc29445818982 0x137e25e84de8a53) (w 0x1382296c4bf0a59 0x6340f744e1897a 0x6460c8890083df 0xcc2199c2d30665)))))) (q (q (q (q (q (w 0x6340f8433185a6 0x135e25a84d683e3 0x92a2b5c4b90ad5 0x12dc289424b831e) (w 0x143e25b850e8a27 0x6e21e4c2d50791 0x38c4c641b98316 0x18ce0c786329203)) (q (w 0x258a4c1c79d1305 0x6b44c549639326 0x2a860b188a69317 0x1a2e9c5d3000d) (w 0x173400345d58baa 0x173e2e780068b9b 0x67a003c5d1000d 0x18540cf45d18c26))) (q (q (w 0x185630b819e8c27 0x67a30bc619033d 0x1974171419f8c36 0xb8e33082e28c33) (w 0x163a18bc667062d 0x1b2c2c7461b8d92 0x180e36b86028b1f 0x17b22fcc6cd0bf1)) (q (w 0x19642f845ed8d7a 0x17ee32c85fa8be3 0x17ca302c6590c09 0x1b3c30f45f38d9e) (w 0x189636786248c3f 0x173231ac6d10c69 0x1b4430945cd8da2 0x186636886188c27)))) (q (q (q (w 0x173a2f2c6c70bc9 0x1b1c30a45cf8d8e 0x1966363865e8c2b 0x185a003c6b5000d) (w 0x1ad417146178d6a 0x179e34985e685c7 0x198a2e9c6930ba5 0x192c2f5465d8d26)) (q (w 0x18ee325863a8bd7 0x522eac64b0ba9 0x65c00a41a5834a 0x64e0c98014832f) (w 0x520cac1950029 0x1df400a41a38346 0x197e3c580148c97 0x52330c74f0029))) (q (q (w 0x1e6c00a46638f1e 0x1a4e3cb80148ccf 0x5235ac79f0029 0x1b9c00a46bd8f26) (w 0x3600681b0802b 0x6c2008c0110361 0x56c50d40138026 0xbc41e68a4a8363)) (q (w 0x127a363c7b50c0e 0x2a142d346c986ba 0x1a4445985850f7e 0x129c34e8159086a) (w 0x112423d83630e5e 0xebc4fc8a468d3b 0x1edc3da869d093e 0x147c3da8a9b0f82))))) (q (q (q (q (w 0x1b2e30386c70786 0x13cc364c35b0d91 0x181c363851f0aaa 0xdfc02e89848d8f) (w 0x1ebc36386ca8d9b 0x1b1c1ea8a4a8d8f 0x258433746c78c0e 0x69c27085448d97)) (q (w 0x2992270c9a50426 0x12bc2ae46cf8236 0x292436bc6c70da3 0x29dc3da82f10f6e) (w 0x1b9e3da82f10f6e 0x6523a7c0250379 0x1cba3bec011001a 0x112423d84350236))) (q (q (w 0xebc34e849e8f17 0x127c4a387c10786 0x1edc3da89f9075e 0x1ebc52186d70dce) (w 0x1b5e1b385428d3b 0x1b742ee86cf0f49 0x91c2b687c10f5e 0x1a7452184af0ac6)) (q (w 0xaec3d3478f8d8e 0x11ec397878f0b66 0x15b43e085650892 0x1e3e373869d1486) (w 0x1e3c24f839d14d9 0x16ca3c7c6e70f6e 0x1e4e224847b14ba 0x1e4c36989350f15)))) (q (q (q (w 0x1f041e187af0f4a 0x1e4e14c84ea8f17 0x1e5e16685d90a6d 0x1e943d388910556) (w 0xec41d787bb09fe 0x1f043c5849f070a 0x27fc0ac8a430ada 0x159436387b90dce)) (q (w 0x54a1d7c69d0f1e 0xd6c24f469d8d16 0x1112363c465087e 0x29e4363478b867a) (w 0xebe37383af0f6e 0x27b2363c33514d5 0xfe450246e78a42 0x157c1fd85628f1f))) (q (q (w 0x1e7e4b481528f37 0x17c1a54a0586ea 0x269250dc38106f6 0x291e29f85450426) (w 0x14a2524c68b0871 0x2304294c5c3042e 0x297615c85d69183 0x46c2da893f086d)) (q (w 0xb32532c2b108ae 0x14da536c2ab0bb2 0x2a243974a77932a 0x2a1605f83de94f3) (w 0x158a544c5810ac1 0x285c14f4a9b8956 0xf242ea867c942f 0x4c00689848cfb)))))))) (q (q (q (q (q (q (q (w 0xf0c2b04aa38022 0xdc2553c247154b 0xf0c54d479f8f3e 0x3b44c24a9b848e) (w 0xd6c21f4aa981d6 0x2aae232849f07aa 0x16ba556c9530b65 0xb2a557c6d309fa)) (q (w 0x24fc21a4ab19166 0x2ad649785b29567 0x177e27f832d0bbd 0x1eda55bc68b0869) (w 0x2aee3de8ab98b12 0x2acc2d94abd875e 0x2afe158811b1567 0x25da560c67106e9))) (q (q (w 0xb2a4bbc05f0012 0x2b160a88ac3913e 0x24c615d89310b65 0x14b2563c1510ea1) (w 0x6044484ac9841a 0x2b36069841a9597 0x1aca567c515068d 0x2612568c50f0cba)) (q (w 0x10fc22180b500c6 0x2afa569c41914be 0x14244644abf88ae 0x254c2d845098a16) (w 0x152c54e86ce95ab 0x16fa2a5c4570aa6 0x110a294c5770a52 0x43c2224a9d821e)))) (q (q (q (w 0x15dc2df4ad7864e 0x2b6e1e1841895b3 0x2b7613f85650b4d 0x10d232bc657059d) (w 0x171256fc11708ae 0xd742794ae184e6 0x139c0fd851295c7 0x2a8e3da8aa28a27)) (q (w 0xf22572c1751265 0x247424946798cf2 0x11fc24082f095cf 0x15cc1e684028903) (w 0x2ba61e188be8807 0x10cc17983c30829 0x2e41f14aeb9126 0x10d2576c41b082a))) (q (q (w 0xc6429f4aef8786 0xc7c2a04af18636 0xf342ae4af38a86 0x3a420d4af58ae6) (w 0x93c2ba855e95ef 0x2bee094898495f3 0x2bf628b833b09e5 0x1a92569c3d515a5)) (q (w 0x4ac24646a58bae 0x247c24a4aff93be 0x2ac434f491f8596 0x2bfa581c2ab1603) (w 0x181c1a282e505ce 0x4ac4ef4aff87aa 0x2c1e526870e960b 0x2b92584c5650abd))))) (q (q (q (q (w 0x2bc420a4ae58552 0x2c3649681509617 0xf82585c5151615 0x1292587c445017a) (w 0x8dc1644b1193fa 0x15a42b38509050e 0x2af22b3c5b50b66 0x2bb22b4c49f076a)) (q (w 0x2c22589c2e70632 0x2adc0a844ab8956 0x2c262eb86c4956f 0x35406b80811351) (w 0x54c0fe82b3046e 0x184416582cf02a2 0x9fc16540819166 0x11c423682f08567))) (q (q (w 0x13ec1b38ac8962b 0x189c0f74ac989e6 0xc0420d41ef8c2a 0x189e26c82f08c2b) (w 0x9c258bc3ff04e1 0x14fa58cc2e709b2 0x2b741654b1b8a2e 0x2a8a56ec2ab0b66)) (q (w 0x2c3c21f4b1d83ae 0x2c7e13c841a961f 0x2c8604a80f502a9 0x110a591c2ab0595) (w 0xaac1664b258252 0x2ca60748184964f 0x2cae448807b1301 0x26542d782450a65)))) (q (q (q (w 0x91634b89530d32 0x15ec596c28d0b4d 0x9ce139857e965f 0x2cc628e82c10b89) (w 0x432599c5770b45 0xb9c55e4b35807e 0x2ce649c8434966f 0x15fa536ca6d0a71)) (q (w 0x2a8a59dc4df0352 0x29e259ec2bf0582 0x2b1a53cc44908ae 0xaac4994ac781a6) (w 0x1cbc59e85c2967f 0x1cba5a0c44908a2 0x2d0e22484511662 0x105258dc9fd1635))) (q (q (w 0xf0c5a2c6070636 0x2d261c58b4794ea 0x1ba2596c5711659 0xe141c685430476) (w 0x136c5518b471697 0x2d365968b490f76 0x147c26c8b490f75 0x2aec3e0844f169a)) (q (w 0x2d263db8a451486 0x295c4d1c9a30b65 0xa4c3d3870f02f2 0x168c2d5856504fe) (w 0x290c2278b4914af 0xf545a24b498f82 0x10625a8ca4b169f 0x2b4c1ea8aff1552)))))) (q (q (q (q (q (w 0x2d4e1ed85629553 0x2d243d78aa91495 0x2d325a4cabb0f62 0x2cb4551851d1686) (w 0x15b43d881df0b46 0x2d0e3db858d0f5a 0x168a5a6c46f14fd 0x15b45a187af16a2)) (q (w 0x2d0e5218abb1692 0x1e940bc82ab0d11 0x151a344c7a70866 0x1a2438745478476) (w 0x157413f82930786 0x113c5218abb0b4e 0x19b449a8aea8d13 0x13fc2998aeb8d6e))) (q (q (w 0x2d26227832d0716 0x29d25a8c36d14d1 0x113c5a58b510786 0x1a242b782f10a4a) (w 0x13642578b2d1546 0x1ed45a487bb09b6 0x1ee41968a431576 0x295c5214689899e)) (q (w 0x292c3e08689089e 0xa8c27e85c08d13 0x22cc4ca82cb0a66 0x5e424b869f0d32) (w 0x9fc149870f0f4e 0x28ee59e8a3a94eb 0x133c2d3838b14e9 0x290c55d856d0b46)))) (q (q (q (w 0x29341518ab094eb 0x1c3c3d385c10d22 0xf0c14985210866 0x12bc57a855d05e2) (w 0x1ed453a87bb09b2 0x9fc2d187b9065a 0x2aec344856d0b4e 0x77c5a08a4b1486)) (q (w 0x290c55d86890ada 0x10fa344cb430f62 0x29a253ac36706be 0x10541b68b3d8636) (w 0x2d2e1b182f09693 0x12bc5a8c2770ac5 0xf5420c8b490b56 0x2d5614985a69693))) (q (q (w 0x290c55d8b491495 0x1a265a186890f5e 0x2a8e5518295160d 0x14fc2a285191639) (w 0x2c7629185c0960f 0x2d0e178852114fd 0x1ba25a4c3d108de 0x5640c087511656)) (q (w 0x129c24580d30f4e 0x16343d6849f0836 0x122a595c27f166e 0x2b2e24f84a71596) (w 0x2a162ae8a850abd 0xc6c17284311655 0xebc2d387b7063e 0x2cae5218abb0d12))))) (q (q (q (q (w 0x2d5e3d7888d1489 0xebc3db831b1656 0x122a595cabb0d12 0x2d6624f84a70302) (w 0x10545adc555068d 0x2cac18d82e506da 0x2aec34483af0862 0x13f427f87b9148a)) (q (w 0x1edc26787c11362 0x1ba24d8cb2b0aca 0x10c44d8838f16b2 0xebc18f82e5166e) (w 0xc6c5ab8abb0d12 0x2aec34483af0f6e 0x1ec33a83729363 0x56416787511166))) (q (q (w 0x2b2c5ac84a70dd2 0x1e9c58f82f30632 0x2aec1d782e5166e 0x16ac525827f0d12) (w 0x2cae4d88acb9486 0x25fe3d3897f1345 0x11a418c84a702b2 0x15943e08ad3111a)) (q (w 0xebc2d5827f0b46 0x5644d14b579496 0x2aec4d88b5696b3 0x2cae3448b2b1486) (w 0x129c0ac818112fd 0x2cac1c2838f0dd2 0x9fc2d185650f82 0x290c34489b10b56)))) (q (q (q (w 0x15c45838a4692ff 0x27f426c85a30b56 0x2cdc3da897f0f76 0x1a2455d83af05ca) (w 0xc7c24f497f9486 0x26c63448abb075e 0x1ebc4d88a791595 0x1a244bf84490f82)) (q (w 0x26c45698a4a9363 0x25fc22485690f76 0x1a422b4c6891576 0x1d4408b84350102) (w 0x1dc43d487b30f4e 0x56426c87bb04fe 0x119c3d7847d0e5e 0x106c081870f093e))) (q (q (w 0x168c18f84a70636 0xebc2b4856d0b4e 0xf0c5218abb0d12 0x2aec2b685a3168a) (w 0x1edc52285691486 0x12bc13a855e8103 0x15b42d380810207 0x11245218abb0ad2)) (q (w 0x15b42d1831f093e 0x2aec34483af0ad2 0xcd458740819486 0x83610681f28ad3) (w 0x1a2618188d10835 0x1cbe173857713f1 0x2612468c3fb05e1 0xcc24bfc089010e))))))) (q (q (q (q (q (q (w 0x6f2334c9550cd2 0x14742e049b189b6 0x233a51dcaa31476 0xbc2521c3ff07f6) (w 0xbac2b445298a52 0x11bc56c82f08ad3 0x2a8e58a844494f3 0x2b2e17382fd15d9)) (q (w 0x121256cc05d06fd 0x8dc2eb4b2b85ce 0x95c3194b45846a 0xb2c11b80af16af) (w 0x24cc11a88a71146 0x1e943d387510556 0x22cc2a487b3117e 0x2aa43d7869f0c22))) (q (q (w 0x228e55d87c10f62 0x2d760748ae90831 0x228c3d78a4d0e1e 0x2aec3dd87b11552) (w 0x2d743d748a39496 0xdfa5aec7b11552 0xbf43034b5f864e 0x29345ae870e96c3)) (q (w 0x1ec445184951576 0x29f421a48a39496 0xf0c1ea87af0f4a 0x12bc2c6855d0f5a) (w 0x254c2d785650f6e 0x13fc34a8697126a 0x15aa526c7c10f72 0x1252361c65d0d86)))) (q (q (q (w 0x1ec44518a4d1472 0x1062451c7bb1576 0x22fc09283c3158e 0x29363a887a51472) (w 0x29f62b68b4f0b45 0x291453e8a4d0f5d 0x291634f86110f6e 0x12542d381df1475)) (q (w 0x1eba51dc56d148a 0x15741e183d5117e 0x228c51d856d095e 0x292c3d88abb0f7e) (w 0x2bfc57d848c9147 0x298c22382e505ce 0xf5419f8607119e 0x228e52088a2917f))) (q (q (w 0x15aa51dcb4714ad 0x28ec3e04a459612 0x1efc3db858d0f5a 0x13540fe8a449477) (w 0x14cc29b826507e2 0x1ee427f85b50b5e 0x15243b887b31476 0x1a644ca87b70f82)) (q (w 0x2c9a3b8c69712a6 0x1e942da87a70a62 0x254c34f88b314b2 0x1f0451c87710d2e) (w 0x9941f886c28a63 0x157427f8a8c84cb 0x2aa41ea87b9095e 0x16343d685310f5e))))) (q (q (q (q (w 0x228c3db87c10f76 0x1a5c4a987b11576 0x1dc618d837a8a63 0x26143d3c34306fd) (w 0xf6454048a392fe 0x1a2445186e89477 0x28e424b83850732 0x295e2b7855c949b)) (q (w 0xce44f14a59879a 0x26144bf837f0702 0xe141cc86890dd2 0x28e63da8a39092e) (w 0x9962da82650b5d 0x29342578a591471 0x1eec2c687ad1476 0x10523ddc7b70f7e))) (q (q (w 0xe841784a3996c2 0x1eac29887ba949b 0x14c655d87b10102 0x163418d8b1f0f59) (w 0x169c3da87b713f2 0x2aec298856d0b46 0x22c2298ca410f7e 0xd7c29f47bb866e)) (q (w 0x29f619b837a9163 0x1eba4ddc39f1375 0x1ec445f8a3915d2 0xe9426c8a46917f) (w 0x283c4784a8185e2 0x21c374875102d6 0x277c1bf87af00ee 0x1a244c28a330672)))) (q (q (q (w 0x12bc52c8a81073e 0x1ed451d87a5117e 0x1eac55d85310f62 0x1a2436648bf8102) (w 0x147c17884f7073e 0x28e41ec83cd0f6a 0x1b361d289ea8a3f 0x28324f5c3d90831)) (q (w 0x15c45834a0d85ca 0x1572546c5a30b56 0x22fc5254aa987a2 0x13641a1851e917f) (w 0xf643448a8d130a 0x28e41e689bb1472 0x1394150451f8f6a 0xc3433c82650166))) (q (q (w 0x10d421b849707d2 0x24ec4b089530d2a 0x4944788609113a 0x21c374875102d6) (w 0x277c1bf87af00ee 0x2a045198339069a 0x28ec52c89850f4a 0x15243d487b30f6a)) (q (w 0x147c3dc84af080a 0x1eac34487c10f7e 0x296454046e98102 0x147c25786e9073e) (w 0x1efc04087ab0f6a 0x2aec3d888bf1496 0x2a12374c5310f7e 0xbac50686c7095e)))))) (q (q (q (q (q (w 0x75c2a2475185ca 0x1eac28f81028f4b 0x40e2b685a70102 0x147e4e283f90c0d) (w 0x12bc1a58b490ab9 0x29ac17889770a3e 0xd2e2b687b50ea2 0x29fc28f84af0f1d)) (q (w 0x1ed41cf8a5505e2 0x147e2b685a309b2 0x168c26c81030695 0x2043d5851f0ada) (w 0x14c455d87bf0dd2 0xbf450d41039482 0x138228fc2e50697 0x22c452344e186be))) (q (q (w 0x138627089ec8a63 0x157a303c35d13e9 0x112456946e9848e 0x113c3d78abb0ea3) (w 0x1ece3d881030f82 0x292a3dcc3db1649 0x25fc46a47b38f66 0xd9417847c19146)) (q (w 0x15b40ef8b409147 0x2aec3db85850f7e 0x1ebc3d881030f66 0x2aec3a881028f5f) (w 0x1a6c29c41038f5e 0x1ebe17f83808ea3 0x129a081c1031495 0x1eac59b87b18262)))) (q (q (q (w 0x40c0c087b50102 0xbf41ec84148f67 0x22c6098849e8f6f 0x15242c58acb0f59) (w 0xbf43448972917f 0x4c455e8a4b11ab 0x2043d58103166e 0xa7a3d9c7b30f6a)) (q (w 0x10ec20a49779272 0x4c417e837b130b 0x1ed404087ab166e 0x127a4fac103157a) (w 0x1eac59b81310916 0xb943d987b50102 0x40c55c87bd075e 0x2cdc098849f13ea))) (q (q (w 0x40c04087ab0f6a 0xbf420a47b39496 0x251a51cc3d513eb 0x4c43de849f117e) (w 0x1ed404087ab166e 0x235245fc1030f66 0x292a3e0c7b70f82 0x292a46aca1b05fa)) (q (w 0x1ed459b81310f82 0x2043d588bf075e 0xebc17288d50206 0x1eac59b8131117e) (w 0xebe08187b50102 0x1ecc1d78467093d 0x1eac0818b370262 0x169a040c7b50102))))) (q (q (q (q (w 0x1d4424c41038af2 0x1eae08d8434875f 0x2cfa3d9c3030835 0x11242d947b5889e) (w 0xd5c1f9825e8f83 0x4e409b81c903fe 0xaec230893283ff 0x113c4908b2684bf)) (q (w 0xfce15885b486af 0x278245fca4f164d 0x8042da48d58bb2 0x10b4144891e8403) (w 0x47409085d49483 0xb2c13085b29497 0x8ac2e84a59856a 0x26dc5934a8d8452))) (q (q (w 0x48c2e94ab98556 0x11dc178411f823e 0x2af624f8abb88f6 0xb2a563c45115c9) (w 0x274a569c2a50502 0xecc4b649d388fe 0x8a4115819e92db 0x7740f085aa95cb)) (q (w 0x8bc1ab4a239446 0x2cc3194ae982f6 0x111405e843e95f7 0x257e4af837095ff) (w 0x150a583c3ab0949 0x46c4ce4b09841e 0x2c9608b8152963f 0xc0e18180890701)))) (q (q (q (w 0x168a59bc46f0885 0x2cec4fc4b17962e 0x7ac46f427184e2 0x26dc16648df93c2) (w 0x2cee05b8194936f 0x111c22283f91695 0x2d061ea8562967f 0x2c9a5a3c1f91351)) (q (w 0x1bda46ac23911aa 0x8c41178851075a 0x13ec10684f29693 0x1aa635484ea841b) (w 0xe0c1bf8319167d 0x6dc0da89a89697 0x278434d849a9353 0x17041b384848937))) (q (q (w 0x9ac2d24b4f8b86 0x13f427b4b5d84a6 0x2d8e1b183c096c3 0x87a5b2c631043d) (w 0xc9c2764b67919a 0x2dae18d841a96d3 0xd2a139c5bb04e5 0x2c9a1a5c2e511fe)) (q (w 0x78c5b045bb845e 0xe145af4b618a6e 0xf861fc83e096db 0x2cda4e7c2ff139d) (w 0xe025b7c2f107a2 0x291e1d28a470636 0x2dc625384770261 0x4da5b9c31b060d))))))))) (q (q (q (q (q (q (q (q (w 0x14fa061c1190186 0xd7c27d411989b2 0x16343f64b7589ea 0x21c25bcc7e316ef) (w 0x1b925bdc82f0b1a 0x1bc25bec07d010a 0x2df65be875900f2 0x12625bfc38f0a71)) (q (w 0x1bb24afc38b12be 0x2e063f3875502d6 0x2e0e3ad858d0ec9 0x1cda5c2c9950a69) (w 0x2e1e3e38759022a 0x1f5c3b481150e89 0x2e2e28c84f49713 0x122a35dc2310d75))) (q (q (w 0x4f624f84a7027a 0x20345c6c38b06e1 0x1f840428754971f 0x4400686669723) (w 0x343bb4b9390ca 0xdc25cac7d10022 0x4c5ca4b978d96 0x10f41fc83e2972b)) (q (w 0x3400886609733 0x2e6e3b180130ec6 0x3400880130ef5 0xd944d24b9d8fd6) (w 0xf7a4d2c5410a8a 0xf40834b9f87f2 0xe341cc881a9743 0x2e964fe85449747)))) (q (q (q (w 0x15025d3c66d06e1 0xcb41b74ba98a2a 0xbcc560868c9757 0xf3c1784ac18866) (w 0x128c4ff848a879f 0x2ebe2b685c0975b 0x191a5d8c61f0d41 0x15945524bb392a6)) (q (w 0xb94173848a954b 0x1d9a5dbc4a3176b 0xedc1784bb989fe 0x11bc24243b18762) (w 0xffc2408363128e 0x2ef609584449777 0x6401b4bbf868a 0xbac1de4019862a))) (q (q (w 0x2f061498958877b 0x2f0e04380890cc1 0x127a5e2c38b092d 0x134429a4bc78f1e) (w 0x8ec11e8b9a9793 0x155e2ab84b09797 0x27125e6c041020d 0x1712570c51515c2)) (q (w 0x1d925ddc5c11776 0x46c59c4bcf8b12 0x2f46031812c9673 0x1daa5e9c9fd093d) (w 0xcb43ae4bd5979e 0x2f66196843697af 0xc125edc3b905e1 0x2f761f18aed0016))))) (q (q (q (q (w 0x18e40dc819b0495 0x6c05885d30c46 0x87c110829b053e 0xb2432688b90c7e) (w 0x11c14f419b83d6 0x11e45c863f0442 0x7ac164819b0c9a 0x11e0f580468337)) (q (w 0x1d7231cc1eb09d1 0x18c0994bdf889e 0x2f8e19f837e97c3 0x2f9624082c10b8d) (w 0x156405fc0bf04a5 0x10944064be784d6 0x2cf420a4be98e2e 0x2fae2578562967b))) (q (q (w 0x1d925f6c385093d 0x5ec4d74bef8b0a 0x291e1728a46935f 0x16aa4d2c4db1349) (w 0x168a5f8c4150636 0x6e25f9c4c1097a 0x1a8c30f86190006 0x12d40e384d70d42)) (q (w 0x1b940bd875e97eb 0x146c2e248f991f2 0x2fe62bd82f097ef 0x12625fdc4690945) (w 0x15f41784bfd8716 0xaa40ba89228afb 0x9ce1ff82729247 0x2e025ccc0bd1731)))) (q (q (q (w 0x71400c4b8191f2 0x1df6009877c8033 0x2c625ffc3a50231 0x261c5484b1985d2) (w 0x19e616a86789523 0x1b0a397c2ef0e5d 0xb4c33446c38972 0x97e0ba825e8cd3)) (q (w 0x26925f2c1ad17c9 0xb9436349a5834e 0x142625b85088d8f 0x23a4d4c18b1351) (w 0x100a046c08d0012 0xac42a5408f88fe 0x152e0bc8a408807 0x157a520c7d11729))) (q (q (w 0x4b22c0c79b0b02 0x268a5cac0090016 0x15943ee8c018576 0x168c224846704fe) (w 0x16143ed849f0b56 0x56418d83190fa6 0x1f0c0c0812f0e62 0x301619f8b4a9807)) (q (w 0x1c12603c91d0929 0x2992604c821071a 0x12fc1a34c0b865a 0x12f425f8540981b) (w 0x303e182841a8a83 0x1e2a608c3c30ac5 0x7ca3c5cb6f08de 0x2dbe27a84f300ca)))))) (q (q (q (q (q (w 0x2042352c6a509ad 0x14b2609c6f7071e 0x1ad227ac4f516ea 0x21a400680110026) (w 0x241a185ca982b 0x30661968438982f 0x106260dc32d09d9 0x24fc2d94c1d87f6)) (q (w 0x10a610cadf183f 0x1aac2764c238646 0x309629185c48d57 0x65a46dc8db0129) (w 0x12ec00680110026 0x30a61fd857e984f 0x9c2324c6170c91 0xc7c3b84c2b87fe))) (q (q (w 0xf542ae477189be 0x30be1ea8a5e985b 0x44e08981110ba9 0x14d2618c31f0b55) (w 0x3a43844c3389fa 0x10d455285b2986b 0x30de19f8a6a954b 0x30e61468291184d)) (q (w 0x30ee2bf83fb14bd 0x30f6030806513bd 0xb2261fc0870309 0x103c0aa46298c52) (w 0x287650e85c29883 0x25ac4ca84c516fd 0xe3c47881250c1a 0x23341644c4380f6)))) (q (q (q (w 0x340c948cd8442 0x343bf4c458026 0x311e40a80130022 0x23c4624c1150e75) (w 0x1aa447a4c4b82a6 0x4543a146a983d6 0x24ec14d829d03d6 0x1692626cc4b0c12)) (q (w 0xcb441b4c4f8ada 0x4946244c519022 0x314e06984189893 0x44009800d0f11) (w 0x46c092872c98ab 0x316608b873098af 0x316e11088e311e1 0x198a62ac84b18a9))) (q (q (w 0x216c0088013001a 0x2e4e0098b9298bb 0x19ce110867306e1 0x316a62fc32709d5) (w 0x7ac0b58c6180f2 0x31961d6854498c7 0x2232633c31b1119 0xd0459e4c698632)) (q (w 0x30bc2b080b7032a 0x277c63382f107fe 0xf542218a111406 0x28460428374816f) (w 0x88c10f8049168d 0x31ae11882cc8093 0x135e26381c709ad 0x2602636c0851021))))) (q (q (q (q (w 0x1b12637c22f00f2 0x96c125856b0c76 0x275c44887f08c77 0x23f652788fc98e3) (w 0x28c04f81d90481 0x1c840b2876483b3 0xaec22b8c208483 0x25de4bb8436949f)) (q (w 0x161415282830335 0x2c9c41a419b8b06 0x1a7c39c88b30902 0x20a422484971246) (w 0x31ce03c81529843 0x2c9c3f14c75824a 0x129c113815918ef 0x31e64fd831b0a8a))) (q (q (w 0x19343ad889d11e1 0x1dc2348c791046 0x31e6253815906fe 0x16d436e88b318ed) (w 0x13f463c87390562 0x2f4c224822715e2 0xc6c2a284a702b2 0x20a44fe89fb05e2)) (q (w 0x31e60f58c6098ef 0x297263dc4590cb9 0x2d143624a5d856a 0x117422c8664968b) (w 0x9845a2856a98fb 0x1ba62b286e884c3 0x6e25a2c45d18f5 0x31ee10f82210036)))) (q (q (q (w 0xe5429983130931 0x11641c5832e8a67 0x2784299844f08ba 0x254c4ca891d13b2) (w 0xb3432786530caa 0x187c63d432f89fe 0x1dc4d645338ba2 0x208c3dc87388c3f)) (q (w 0x31ee224844f08c2 0x246a63fc44f092d 0x2b543274c8194c2 0x1b6c2ce8c0695ab) (w 0x247a603c5b31346 0x247e60385970b2a 0x266c14f8ad709d9 0xd041bf4c078c7e))) (q (q (w 0x4842e44c83810e 0x321e19f8a66990b 0xcfc4118125145d 0x4ac6404c89864e) (w 0x208c2248c7b088a 0x1ce41e889bb089e 0x113c23085611046 0x13f42d885b50aca)) (q (w 0x24d44a98c8909ee 0x5b4165864d0c9e 0x31da63dc2ab1052 0x31de1d48a6b05ce) (w 0x145c640c33709ed 0x145c19d84f69917 0x323e1d584a6991b 0x129c25184770761))))))) (q (q (q (q (q (q (w 0x209437987391923 0x5640b6816902be 0x30844674c939052 0x325611c8b7e9843) (w 0x1e6e2b1879b07bd 0x2aca64bc30d0cf1 0x325a559c3c30aca 0x25845524c9787d2)) (q (w 0xe743634aa592a6 0xa7c49e81569933 0x24f61cc8c7e82af 0x2c3264dc3b1094d) (w 0x1e0a64ec125089e 0x19e264fc2bf0582 0x22740a943ed87da 0x49422288229943))) (q (q (w 0x45414e4ca3821e 0x2e9626c8ba4994b 0x170a653c3990a6d 0x2d8c1bf4ca98ada) (w 0x2144d64b639132 0x32b61b382f09957 0x2144068c891695 0x208c087882900ee)) (q (w 0x12ac2d84c89824a 0x2da45a544ab8c72 0x321608e8c8496d3 0x26ea657c52105e1) (w 0xcfc5c74cb18aee 0x1e3c2944b8f864e 0x174a659c2e705d6 0x170a65ac08300fe)))) (q (q (q (w 0x32e61788cb78ae6 0xeec65dc5150a85 0x8c4117882f0de6 0x6045884cbd844e) (w 0x8c4117882f0de6 0x11f439c4b119052 0x32fe15182a91952 0x882660c9470945)) (q (w 0x4945524cc391c6 0x1845a54cc5889e 0x33124e0c4fb1382 0x18fc662c125129e) (w 0x2a3a663c64d0c9e 0xa443c14cc9865a 0xf445454ccb851a 0x136c26c82f10f06))) (q (q (w 0x150c2a285190a2e 0x15bc2d34ccd9052 0x1864342842e999f 0x1b4c49a8a8e8d0b) (w 0x13f453585b5064e 0xeb4632854309b2 0x2c9c2dd82270de6 0x5b4155844f198e)) (q (w 0x82463d4a6b904a 0x31ee3e482751996 0x30de61b84d90b55 0x14f661b853d0b55) (w 0x14f629e827f18f5 0x1dc08784cb16d1 0x23d44158ab9043e 0x266c29e882d03d6))))) (q (q (q (q (w 0x89c166864d1172 0x20940b682ab1052 0x1d6c3d68a6b1046 0x14f63e488351066) (w 0x1bcc1e8822f1841 0xe141d689bb074a 0x20943e48829199a 0x150c50389ba96d3)) (q (w 0xa7c27e810f095e 0x18fc4cd89530956 0x242c326864f048e 0x5b415588290596) (w 0x7ac5358823104a 0x8ac10f4c21905a 0x48408e86331352 0x18fc14d829f04ae))) (q (q (w 0x30de0f582ab1172 0xbc4554c56f1551 0xeb463286c709b2 0x30dc32685bb0de6) (w 0x12bc538878303ea 0x20b44d28c211056 0x29ac411853d16d2 0x1f2441488270ff6)) (q (w 0x5b42a48833106a 0x14f63d688250eb6 0x29ae104821309ed 0x13fc023832f09d5) (w 0xb34326899b03d6 0x23f2023c2ab0462 0x328c27b844909fa 0x2274466815303c6)))) (q (q (q (w 0x5b415582cd0c9a 0xe145b0432f904a 0x1dc6448be31572 0x194c4ca864d126a) (w 0x5b41558231059a 0x156c4e848cd867e 0x43c13f84fb04fa 0xcbc0d981e301a6)) (q (w 0x88c4d6815502a6 0x11c416833f119a 0x331c44e88b91046 0x20bc11882cd0c9a) (w 0xaac41387fb0a7a 0x1d6c0b687c9106a 0x18ea29ec7ad104a 0x10d42d983eb0166))) (q (q (w 0x24ec4b08953053a 0x113c09288f10c12 0xdd4193832e8ab7 0x37c4d484cd0502) (w 0x7400385f70c36 0x19b40a98223023a 0x7a40f2889d1172 0xb344d689110c9a)) (q (w 0x2143c088270ff6 0x5b43d6853d101a 0x20cc2c885490eb6 0x1f2441288350556) (w 0x158413a85a6823b 0xbc40f4c56f07a2 0x333437983b30772 0x20a408e8227045e)))))) (q (q (q (q (q (w 0x2034042855b1046 0x1d6c0b687ad0a7a 0xaac41985910a92 0x4763e48825106a) (w 0x1ce45798b15180d 0x20ac08a84fd0996 0x254c0a982250956 0x193c44e88b91336)) (q (w 0x9fc13a82cb0c9a 0x7ac4d682271052 0x156c411811d105a 0x1eb429e880d010a) (w 0x16442a4875b02da 0x209441a82ab1066 0x1494313432f8f92 0x2f6a255c5430a8a))) (q (q (w 0x186e25585258766 0x12bc5388783199e 0x20cc41489a5065e 0x5b415589ad044e) (w 0x20b40f589af0de6 0x1f244128835023a 0x1d6c29e880d010a 0x1124651411d8f5a)) (q (w 0x24740a98b8f178a 0x1954416889d0cda 0xe2c16688df0c9a 0x208c08e882f0462) (w 0x14f440680850ab6 0x15243ad816d0f5a 0x20d415588330b22 0xa6a08ec7c9104a)))) (q (q (q (w 0x96c568832f83d6 0xd541f886c3033a 0x18fc4a985b50b66 0x1ed4326864f061a) (w 0x113c15582cd06ae 0xa6c0588b568a7b 0x1624415455b853e 0x47608e86279062)) (q (w 0x28a3c0c0d3114d 0x4743f1482780e2 0x23361938ca2823b 0x263a47ec0e11235) (w 0x6cc13e491b975e 0x2d862cd8534935f 0x332c1c2820f1975 0x195448e861d092e))) (q (q (w 0x29fc1518449059a 0x20ac4c78515175e 0x125c13f8b0096d3 0x15dc39c84510b4e) (w 0xbc464f82a31046 0xecc26d8bbb14f2 0x2ea457986f3070a 0x2da4113822f1976)) (q (w 0x2572580c8290a2a 0x19344c7863f1532 0x2c746654a99859a 0xa8c4c7856d0c3a) (w 0x91c13f890896d3 0x263c3e4895d0c3a 0x2da4484c7c903d6 0x20ac580882d095e))))) (q (q (q (q (w 0x1cbc2424b01904a 0x11245e2880d067e 0x14744cc8a7f06ba 0x18741488ccb193e) (w 0x20bc41585891062 0xa8c1668655123a 0x4543ad4b69904a 0x2da25c7c7390f92)) (q (w 0x20cc580882f0462 0x2da608e87ad0fc6 0x332c2c4861d1061 0x147448d4bdb9056) (w 0x20cc5b4882b17b6 0x12bc54c491b823a 0x8c41518a999056 0x2da63e4882d03d6))) (q (q (w 0x32cc65484731509 0xaa439c898f0ada 0x20a441584af1532 0x20b40f5882f0462) (w 0x2c04417891b16d2 0x1f8c3e487ad1066 0x5b43ad411d823a 0x4763f18825023a)) (q (w 0x129a48dc08511e1 0x203454cc3ab0302 0x54c63a80850de6 0x8740a94b01824a) (w 0x1a444598611164e 0x208c0928a8f12ee 0x26cc193833f0892 0xaac1d48a0d18ee)))) (q (q (q (w 0xeec224849e941b 0x263c12386f3154a 0x24ec326829d0b76 0x4944788609113a) (w 0x2034042882b0556 0x23341ba4b69941a 0x88c5c784cd08d2 0x227445c866d02a6)) (q (w 0x1f8c3e48b270c9a 0x1d6c0428835023a 0x279c17848cd8f5a 0x15142a184d90a2e) (w 0x89c11786f30776 0x20345b48823119a 0x1f24414882b141a 0x20cc41a811d0fc6))) (q (q (w 0x2a92506c75b0f5a 0xa7439c824708ae 0x54a5b4c1251602 0x127c03b8469171e) (w 0xf444674bdb97c6 0x2f6c610c9430262 0x23344064c379052 0x263c5b48823186e)) (q (w 0x1d6c155811d1056 0x193431f889d0c9e 0x28344178231164e 0x1f8c3e488350f5a) (w 0x328c63986f2919b 0xcfc5ed89430756 0x328a4a1c7c91052 0x28363e48b8f08d2)))))))) (q (q (q (q (q (q (q (w 0x191a33ec0af0cf9 0xeec39c854308ae 0x1b4c41786f31602 0x89c118822f0bb6) (w 0xa7c55c86450c7e 0x7ac3ad82ab024a 0x1f8c3e488230f5a 0x23344168835023a)) (q (w 0x2c4403c88f49603 0x110c0c083d10de6 0x45439c84690946 0x22e431f829f021e) (w 0x186c3c14b1183d6 0x26942578a71178e 0x8c4379882f0776 0x193459385bb044e))) (q (q (w 0xaac08e88291622 0x20cc3f187c9106a 0x189c3ad88cd105a 0x2d4a417cb010f5a) (w 0x112454748cd84a2 0xeac1bf8327093e 0x21403c880d0de6 0x1d6c47887ad00ee)) (q (w 0x208c49a889d0f92 0xc9c50646f3823a 0xe14042837102a6 0x119c4a1849f101a) (w 0x2c42406c7ad0eb6 0x317c5874943997e 0x282c2e2857709fa 0x12b441549a588ce)))) (q (q (q (w 0x20c44d282a3180e 0x203441681eb1286 0x1bcc233875b0f5a 0x1f2444e866d1336) (w 0x20cc417811d0fc6 0xbc4618849e895b 0x1ce423e89d317ee 0xb3c15182a904fe)) (q (w 0x1eb465e8829059a 0x20bc08e87e30f92 0x20b4484882a8de7 0x1f243138cbf095e) (w 0x1bcc417811d0fc6 0x1eb441984ad0c9a 0x12b62618534823b 0x128a261c4c70445))) (q (q (w 0x324c3ad46278306 0x129a08ec11d0fc6 0xa7a379c47713fa 0x19060f588f50c82) (w 0x1d6e2278a0f18e9 0x1eb6445844f1089 0x49a3e4c5871829 0x8922e7c5cf0bfa)) (q (w 0x18222fec15511c6 0x162443a480d954a 0x20be03c890c9053 0x1992471c22f1359) (w 0x103452d49098726 0x2ada4a1ca35092a 0x250e4a184070816 0x18443368c4106e5))))) (q (q (q (q (w 0x25ba4d2c69f0d2a 0x269424c840b0812 0xaf632482bc8813 0x19262c6858b10e5) (w 0x24424b7c44f0b65 0xd3417849a580f2 0x28362b28aac9417 0x2692507c27f143d)) (q (w 0xe2c37f49a5845e 0x47a52dcba30de2 0x9cc2d34ab78106 0x136c11e854484e7) (w 0xa140cf4b01875a 0x2c460428154961f 0x446224b5381b2 0x2e3e14a85a696d3))) (q (q (w 0x15b45424ba38af2 0x2f6e28d8c80978f 0xa5e01f82970215 0x17125fbc0cf0215) (w 0x305624082f10a42 0x21f261bc5d90a69 0x2e4a622c8830a2a 0x1f44d64b9390ca)) (q (w 0x29dc3064c5f845e 0x1b5611886d494ef 0x2132632c5890cc5 0x1a6c5e24c738b12) (w 0x2f7c3b7469b8daa 0x31de27e8a7697bf 0x117e22f845b0cc9 0x1fd263dc449092d)))) (q (q (q (w 0x18445924c8191d6 0x19340878ca09913 0x250e09289429927 0x21da64fc89f143d) (w 0x163437d4ca18b1a 0x32ce2c6883c9947 0x1cda612c2c11849 0x213265ec80f0236)) (q (w 0x95c3074cbf8b1a 0x331e0ed823e8c1f 0x33122f2c5e50bd1 0xa7a2f4c93b0556) (w 0x1914166821d843a 0x2fbc3b64ccb8caa 0x263c324882a999b 0x17240e585d099a3))) (q (q (w 0x209e11d88268397 0x52a669c34300cd 0x1f243c14cd580e2 0x2400581328f07) (w 0x209e1d688268f93 0x169a5fccbf90b4d 0xb0466a4cd78aee 0x3366065814699ab)) (q (w 0x8bc63c4cdb88da 0x337e227894299bb 0x221a670c9b910f9 0xa3c59a48299052) (w 0x2cd62c28816851f 0x247a2fac5f501bd 0x16144394ce3889e 0x62c1124ce58b06)))))) (q (q (q (q (q (w 0xb045d74ce7831a 0x1ac04f4ce98a3a 0x5d40bd86e299d7 0xa542b885a699db) (w 0x33c6227887699df 0x32ec28a831f1775 0x13fc40d4ba99752 0x32c0844cbb9032)) (q (w 0x33d6225866499e7 0x1d3a67bc04119d5 0x113c41f41d383a6 0x8540a3474f90fe) (w 0x13f434d4cf9858a 0x16243f9469b8892 0x1cca67ec7ed19f7 0x7ac3b94cff82c2))) (q (q (w 0x34062288a248ee7 0x1aae0f586ab151d 0x2da2681c93f0b5d 0x1bc20edc1db0412) (w 0x2c925b4c75918ea 0x1e6a682c451125a 0x2641b5479b8efa 0x7ac43c40998136)) (q (w 0x2143a9409b8fae 0x16244374d078f8e 0x342e0b08a2a9a13 0x1d6a5d9cbb30a85) (w 0x59c389475b82d6 0x5e4384416782da 0x309c3cd417982da 0x343c3479b8026)))) (q (q (q (w 0x289a686c0130022 0x20ec6864a278716 0x18442f88b209a1b 0x343e2c487ec9643) (w 0x1d22081c28d0205 0x282688c88b08c2 0xd407d42198432 0x208e65988229a27)) (q (w 0x1c8241acca11069 0x32ec2da4cb3884a 0x1a2c5ec4cbb9042 0x28cc35a4d1582a6) (w 0x34663be895c9a2f 0x2e1a5b7c51516dd 0x346e0aa8151010a 0x34763ee8125108d))) (q (q (w 0x1baa68fc3630905 0x54403c86f5024a 0x3b40cb4d2182aa 0x4ac2204d2381d6) (w 0x20741c687009a4b 0x257e042895e9a4f 0x34a63ee81eb10fd 0x113c6888bbf1089)) (q (w 0x20a25dfc88b0892 0x1624438482999ca 0x205c2c4881c9a23 0x1a541c68ba69a57) (w 0x34b62c48876974f 0x2146838125101d 0x94a697c15502a2 0x13141b94d3184d6))))) (q (q (q (q (w 0x13341b94d338a72 0x18c433682231a6b 0x2dfc69bc6c10d6e 0xcfc1064b7f8466) (w 0x28ac453873a9a73 0x13ee0c984fa9a77 0x220a482c9050441 0x216a653c703194e)) (q (w 0x16344164d3d8b0a 0x2764420482d90de 0x1d042c687389a7f 0x20f42c288448e73) (w 0x28c19080429a83 0x7846114321813a 0x2de25e80b69847 0x230258dc2ed1635))) (q (q (w 0x12d435248c188ea 0x1a9625b8ad0896b 0x3242568c2e71749 0x5a44d24ba582fa) (w 0x31be0b48c6e934b 0x66a4c4c5411311 0x6b425541998332 0x12ae0d6861a8337)) (q (w 0x230230dc1631641 0x8ec25548c18ae6 0x5860b08d048957 0x1b8a1dec2e70779) (w 0x2a12590c6f508a2 0x3645154d0588ce 0x35160b186e29a87 0x1d1c03c815d1649)))) (q (q (q (w 0x351e3b587011086 0x28aa516ca2d0e11 0x56c6a24d4982b6 0xe3c46f4d45945a) (w 0xbbc682895091bf 0x350c3b24d058982 0x20ac3e987210e82 0x350e2c288769057)) (q (w 0x2322566c2f31599 0xbc2464c4d509a6 0x1eaa6a5ca69079a 0x18fc49a829d154e) (w 0x25ac2668222954f 0x237e11988de92d7 0xec26a6c3d5087d 0xf0c53449a7934e))) (q (q (w 0x1e0630887809a9f 0x18cc31080010371 0x18e2000c18f0c26 0x70400084b3096e) (w 0xa7c11281fd04b2 0x60f588f50ee6 0x183449d89cd0c5a 0x1d9a0c7c1250c12)) (q (w 0x5bc37241c191ee 0x5be6a28a2d0e5a 0x643780011079 0x12ce042818f1235) (w 0x256a27ac19309e9 0x1614331462181d6 0x59c0bc87548c73 0x284035818682f3))))))) (q (q (q (q (q (q (w 0x54466648f7814a 0x256e24a869f0c22 0x110a516c5851141 0x20f43a083d50256) (w 0x152c3da825f0892 0x21c439082ab0462 0x239c2c288770fda 0x35161ff856084bf)) (q (w 0x28ec0bc825f0c71 0x28b441988290102 0x3a4419425f891e 0x354619f8afe8c73) (w 0x21dc3da8a031079 0x23bc473858501d2 0x2fba6a9c8eb0462 0x23ac6a98d5582da))) (q (q (w 0x21c60b4d538102 0x97c6a988289aaf 0x35660958aa29aa7 0x268a6a9cd531129) (w 0x1654155883d089e 0x350c47385850b3a 0x10641ea88eb1aaa 0x354c211811d01d2)) (q (w 0xdf212fc25f1052 0x1114209846f074e 0x16560438341088e 0x1bec3b2828918dd) (w 0x167a6a9c5850e42 0x8c41c580851226 0xbf44a482f08b3f 0x23f607488fc9227)))) (q (q (q (w 0x23824a4cb670599 0x20f414488a7113e 0x239c2c28ccd0e42 0x16542cf881696cf) (w 0x354c2c2885b0eca 0x97c07788eb16ce 0x18e4069800f0102 0x18e645988e08b3f)) (q (w 0x12542ea839519e9 0xe4421680d50932 0x238432a891d1176 0x1d9441e828901ae) (w 0x200442c88a10e42 0x123c5b385850f1a 0x1e9a216c0450102 0x120466a47a7810e))) (q (q (w 0x22ee04f81d90082 0x230c043817d00d6 0x18e25b3c85b070a 0x12641d7869f0b36) (w 0x2d9c40b46398462 0x2b1c3a086390716 0x190267ac0810462 0x25ec437868f1996)) (q (w 0x230c5b387a7086a 0x2d9e3e983850922 0x16642ce86bb0a71 0x2d9c40b459d8462) (w 0x10641e1859d0716 0x49467a8423023a 0x16143e98765107a 0x2044758231085a))))) (q (q (q (q (w 0x24ca35dc25f0b3e 0x2d9e224847312f6 0xc9c1a0895f102d 0x257e1188b67088a) (w 0x244c40b838b0b39 0x47420c841b0796 0x216c3b2895f0846 0x167c35d88eb0b0a)) (q (w 0xbc22cfc08104be 0xe9c1d0848119b2 0x1aee03580871176 0x167c45dcd5511d5) (w 0x31c0be81048b3f 0x23bc51d8ce4820b 0x167e2cf85850cc6 0x2624afccff0ea9))) (q (q (w 0x76424082f10426 0xdf417e80a3013e 0xe2c461881702fa 0x339431c808f070a) (w 0x2b1c3a0842d11de 0x1540318231107a 0x16143e9885b00b6 0x97c040859f11d6)) (q (w 0x23bc1ea8ce480ab 0x8c402a8b67087e 0x167c475858500c6 0x205a02ac25f0102) (w 0x16741c2838b1466 0x23ac040858500aa 0x106447740558b3e 0x108c20c811c811f)))) (q (q (q (w 0x2d405e808e83b3 0x1542cf85850cc6 0x1540b68ccc80ab 0xfac334405591d6) (w 0x1aea047c437086a 0x15444a425f82fa 0x49456d8a3480ab 0x1c844bd854a8847)) (q (w 0x110c074844908e6 0x14e2216c3d51406 0x15822a5c2cf0b36 0x5b4396459b879a) (w 0x1d622cfc95f02ea 0x110a334c7e102da 0x5b43b246bb88e6 0x30643f048958fda))) (q (q (w 0x1982475c7ef0fca 0x1c0a4afc77b02da 0x207c1c283990f4e 0x24745df8bc5092e) (w 0x2c9c023865510fa 0x8c443388091116 0x1e9c670829e958f 0x1934381881f0c7e)) (q (w 0xb341c283990716 0xaa4228811b1246 0x248e3ed87bf0462 0x24ae26284c71255) (w 0x2d943484b6796fe 0xc9c35584370996 0x120417e83a706fa 0x97c066814d0892)))))) (q (q (q (q (q (w 0x316c381807700d6 0x338457a8af918f2 0x21d443484af10fa 0x1fd444187bf0462) (w 0x4944148833001e 0x13f4653425f8fb6 0x18340f1899509ee 0x1aae3818c7518c2)) (q (w 0x18344ca86711a65 0x2d961c5891b010a 0x22643dd84811971 0x97c1a186ab010e) (w 0x248c3a4882910d2 0x1f6c5638b65103e 0x21d43df87f50462 0x1ac669425f9106))) (q (q (w 0x1dc38181e319c2 0x18fc4788c75053e 0xa8c166864d113a 0x4945b2881f04be) (w 0x211449187490eda 0x220c3df87db0462 0x97e02a88750fea 0x1db41c580850ce5)) (q (w 0xd041a2881f19c2 0x20a412f89df064e 0x220c3df82311066 0x20a212fc0550fea) (w 0x1ad4339c8331476 0x294a12fc05504be 0x10d417889350672 0x106c1e183cd05fa)))) (q (q (q (w 0x2db458646ab8832 0x21a435580d3142a 0x21143ed876d024a 0xa9c15288c88d57) (w 0x23264ca82cd0a72 0x24d4491caef0831 0x2f14586869501a6 0x23243064a538716)) (q (w 0x207a464c89d0c9a 0x16c3b686ab14a6 0x43c41988451052 0x294e02a888304be) (w 0x207c51988991499 0x8c46308b650e06 0x21d443487bf19c2 0x1db43ed805b00c6))) (q (q (w 0x222c41484af15ea 0x20cc4228a53089e 0x15444187f504be 0x1b2e3658baa949b) (w 0x23241e68c531151 0x226428d838505e2 0x20243ce84f71466 0x16c031886910ce)) (q (w 0x246a454c7db00c2 0x22a440f838b1192 0x219c404879d0462 0x1efc3b688450fb6) (w 0x113c4458829149a 0x2114529844b089a 0x1fd412f883310ea 0x342a3cec0551106))))) (q (q (q (q (w 0x19341ea889d18a6 0x220c11882cd1052 0x1db43df87490552 0x1f6c419879d0256) (w 0x1e7612f80550fea 0x20cc05a80bd0831 0x1543ce86b51153 0x5b43b6425f84be)) (q (w 0x1543fa825f0f3b 0xf8c1738c0e80ab 0x23260328ad884bf 0xbc212fc25f0831) (w 0xaac48f46e78dce 0x1b9a529c44f149b 0x12cc40b89bb0a3e 0x2bd4437885b199a))) (q (q (w 0x16143f68a5310ee 0x204419851f91ce 0x12bc414854900aa 0x108c3c0869e958f) (w 0x240c3734423892a 0x155458584150f03 0x1d042b98b3116de 0x216c2248451138a)) (q (w 0xf34578878095b3 0x228407481d90836 0x14546668ad90846 0x1fb442d8a5310ee) (w 0x123c47388ef0b0a 0x76602a8ac71052 0x6940ca89c30b01 0x27b2211c1970326)))) (q (q (q (w 0xdec17282ed06be 0x76447d45819436 0x270c1058b6e83b3 0x228618e810a8f03) (w 0x20ca50dc2a9053d 0x764414844307aa 0x1fb45268876958f 0x2c9a526c8e70b0a)) (q (w 0x11245264ad9844e 0x10b43f64ac7958e 0x20a456388ef0b0a 0x26ec1bd442d83b2) (w 0x18c02d85ca958f 0x2286450830695df 0x12bc2a4851f00a9 0x20a447d80811066))) (q (q (w 0x2934678883c8a3f 0x2f42b14a4d8b0a 0x28b44ad40bd8176 0x112420c80d301d2) (w 0x2d040ca8063087e 0x43c247883307aa 0x20a4257851f017a 0x9ec2b040bd885a)) (q (w 0x10fc246841907fe 0x145428b883307aa 0x18c030812b09ee 0x154216848f0846) (w 0x22a40ec8829017a 0x5b45ce40bd885a 0x7662478b811796 0x2f2216c3ad0f4d)))))))))) (q (q (q (w 0x145427b40bd9176 0xd142578a908a3f 0x22a6221844708e6 0x22ee3b1816d0fd5) (w 0x147a4adc3ad1905 0x21f40f1888b0686 0x8bc63c89050a7a 0x219c404852f00f2)) (q (w 0x147e3b6812502da 0x113c1788af51115 0x1aac257833905fa 0x21c216837f0702) (w 0x21a428f8703075a 0x21142a4876d02da 0xe344b5451f8fb6 0x1aae042816d045e))) (q (q (w 0x7f4115825915f5 0x23d414f87730872 0x219c43e8ce1065a 0x1efc04287db024a) (w 0x13dc1938a0483fb 0x88411181e3099a 0x2bcc6a54259810a 0x311412c822712da)) (q (w 0x7f427185e91116 0x258431686ab0e06 0x246c304860d1276 0x1f6c092851f103e) (w 0x15429788451066 0x1db40b6887510d2 0x2f43df86b50fea 0xfec8290a92)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325769998951832218976540553958704496654),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(16,515043509127709532471063355532),(35,20771479611373918284407259527203119136),(36,3367548648892260790728930442054176270729756678),(42,136355549069409),(64,46),(70,13825605775),(71,470970237928200221631537325737655631298570),(76,71334740848004539675189385),(77,1080992560945946667),(91,1094502817254269082),(94,136348435423329),(95,133055068405939),(97,703177750965524787600633831443),(129,16980582581),(130,55616380669045303061651592),(137,123615100178952994481725446),(140,1121528814205796553),(142,1753174),(143,122407096840658888262115334),(151,14631010459),(152,1026944424327389391),(158,76170628652456088264343707),(171,18136064199188363872485390),(176,3579078221848289452046),(179,83569393541151),(183,85772108693537),(188,10201341985),(199,5821333838919515698717910129434638),(200,13356040359),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,299613830707999702000601530415),(205,9187564032779745624237),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(216,26296350451642499535708185),(220,1324114368224616454),(222,11275657350),(224,1360215733547810830),(229,16616688727486171559200521059907477510),(232,11879637126),(233,1368201),(236,72844422256879646534279201),(237,1049464069583937707),(238,109413823348873),(239,16712106153),(244,136905506906325),(247,2150183021712667094620374800023562),(248,10994736881380184383498),(249,11544125578),(254,1117012564154302561),(255,212523165492200682788326650029407069528578917757329434),(256,14020088496554242351149),(262,129207784521866),(268,71636529450430093679771784),(270,94902890714776554564698127),(288,83569729347617),(289,16107577488),(290,106696890622551815101317200),(293,1378164161628233746),(297,133052988022930),(303,73148055835488382084071558),(304,19940793260981850140194676532354359330),(306,517249969341432039186687935647780430217282),(312,76171514204273411884744904),(313,1121529362954821816),(327,761196308224721041),(331,9187239741167089385617),(345,1441253589946695712),(350,2515266397298923014271456770277404),(369,14794739153262386675778),(385,968388282986668167),(395,125732122559049518329413640),(400,435805674616520401644369838214),(402,7674750867052342616200),(407,11585037196439035723823),(408,12175328513094859710474),(409,12175328519691929477130),(419,8707921672962785788108),(420,8634067138824709456076),(421,8634058129426230091926),(427,309514329630138468605683433504),(471,34155991763778153507848224),(472,1026944424327389329),(478,1008923428546789520),(484,12470512451469814947858),(487,8412683687543608770707),(496,1089992620221554834),(502,282280555275770889639756472338),(505,14020088505352482938909),(513,4612203982417885093917),(516,29319661219454985995280398),(529,74962367019223544285446278),(534,1085496716705276043),(559,123314123386407213708361757),(567,1139536064883155144),(576,1139536064882999453),(579,1135030266232520860),(580,12987016787981636993041),(589,2535581007247682056356713288040480),(597,1121528812594897041),(598,13577312604388663779376),(599,1917155),(600,1982691),(601,2312459644815663563120083462258719),(602,297137347494716228791800496162),(609,11142306355109513519118),(619,1621361843598065703),(622,136905573867689),(623,131957033337000),(624,623996742093032376757084840136),(634,623994324019996159026714984582),(637,8670987639219748421766),(644,2535581007851665260734022372622370),(647,13429734148749316948012),(648,2515288693821595256373964144181282),(649,7383693401798483610300883088785451),(658,1085492868750647441),(660,626472924366164552817562976456),(661,76171219020335037466517712),(662,1135039063399170220),(664,9298244509318241714379),(665,50180425894263872336332128754988285986),(670,11419319741546961422224856298497859665496098856992),(672,16175112368),(675,8892393620597372199057),(677,911220587444230069240163860512),(683,16443531443),(685,6368958896100940945220405467365416),(691,4237577169922119083631047376055497164277121058),(692,8929215044004330725581),(693,13724918087124272185396),(702,9335156008563756302517),(703,1135041812513849524),(704,74962293200712710368125126),(711,1837534626316075094),(714,5132014196578408406846446394024075),(717,1099011914171326642),(718,36574175408367542557073440),(719,10469777441),(733,96718677547955175890878481),(740,14351864145614343323654),(741,963884133267914886),(742,14499438098204019736582),(743,1825580289944514897476308764278790),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,3023169),(749,3514655),(750,3547451),(751,309519165923766794971811274812),(754,2203913),(755,3318025),(756,1032515439619671655611617468447),(757,3350797),(758,3481873),(759,3514641),(760,3547409),(761,3186967),(762,14462634676551925514246),(764,3449113),(765,3547417),(766,14206428078128464511811598),(769,3416349),(770,3547421),(771,1026942225236975816),(775,297135834677140163880982691864),(776,3547423),(777,14499591230488700059682),(778,118210990096519),(779,14794739135668052885538),(780,14499591248083033849922),(781,1072082975572320985181528924174),(782,139104933011640),(783,43221496398194944313212960),(784,14698602643),(786,3186987),(787,123709823328401),(788,19647258430254539801411598),(790,3481903),(792,3547439),(793,34458075442046894512341010),(794,3219763),(796,299615645240530850851462701088),(797,4427745561524495081490),(799,3383611),(800,32340979549718945017839630),(803,1711498158918041660),(804,1982551),(805,80273610948675),(811,34155991687204313848217632),(812,14647165200672710262850),(813,2028448957264014187361744988487686),(814,14942313105852063088706),(815,80273610948709),(816,80273610948638),(817,80273610948710),(818,15052993570294320398402),(819,1089951383434608754),(820,113256207859745),(822,3383631),(824,3481935),(825,2031763),(828,282280555275775397087943393298),(830,2312407645893552182416986398081030),(831,3449175),(834,2434136767347830231678982132613144),(836,118211460325511),(837,2842911),(839,3514715),(841,1080944184179867760),(845,586850375942205011821372760096),(846,1562766664964194318),(850,277331515939597768003812868140),(851,34156139382775536758947882),(852,32644945066125572801159182),(858,1116972981198831736),(861,1139531116342124698),(862,1053922586415644778),(865,297140974714950986839901093940),(867,986405980098650317),(868,15101173963),(869,12802522322347705884742),(870,1085485721589465289),(871,11585118278274758623261),(872,134156727959762),(874,111225344855148633803726895),(875,1085489020191482032),(879,129758143275051),(883,76473708761178723988406472),(884,133605830336563),(889,8892357587952934846621),(902,684627416971264024),(919,139104932987093),(924,14362574876),(935,9298212975316300472413),(936,1589832797848731696),(941,309514329630174494103362068497),(952,1080992017566744744),(953,94904624852840169098043423),(955,80273610948666),(957,80273610948672),(958,1026919683100868776),(959,927821796849270862),(960,1139543212648317117),(961,1117010367413059752),(963,981864992377716826),(964,1008886590141939808),(965,76473524235186243129000075),(967,133605831188693),(969,109411771653769707727052827),(971,34156139261156903793066016),(973,73450656238788712510881960),(974,1116958684795641889),(975,24181431311140196295327758),(977,1135006073687965820),(978,1085495067505270953),(979,1058460275534078091),(981,12765561280206010277917),(982,9298276025712023183453),(983,936862535436583047),(984,1026944424327372960),(985,118211392749703),(986,309514329630174497402702397472),(987,1094492920844198035),(988,1094495670428213395),(989,1058459725644046478),(992,1711489362825216060),(996,14631002247),(1030,710651031360953757292124667930),(1041,14631485530),(1043,72845418363038630533013646),(1044,2031858),(1045,10552501466254229159968),(1046,15705227370),(1047,14508844000472858901004305),(1049,2031830),(1050,16913186940),(1094,133605361377478),(1095,7583703057),(1096,9664602161),(1097,12322934001327489499206),(1098,6845898785),(1099,16644964464),(1100,113813011112078),(1101,11142049619144025038865),(1102,3383583),(1103,2629919),(1104,64684873982270451391561862),(1105,1067478470241165512),(1106,1292568831210160160),(1107,10551947470165694996502),(1108,614091709809718987937373438091),(1109,10201538584),(1110,16644833376),(1111,94017909022854),(1112,1026944424864284879),(1113,3547457),(1114,1292568830941724704),(1115,1008859099196284955),(1116,3383599),(1117,15368724513),(1118,119853612785691),(1119,309517654212968340240143351840),(1120,76473524289237686672859340),(1121,1080943082252017745),(1122,1080943081916342302),(1123,2892079),(1124,114363102224523),(1125,15033376864),(1126,133605831172243),(1127,1058466873409683663),(1128,1103507267192979656),(1129,15704465514),(1130,309519165923712737481087778833),(1131,1026937277300465809),(1132,8412670174545636294795),(1133,111526358554691710335696904),(1134,9039999100585275711690),(1135,309519165923708230582120095758),(1136,11806425149669892284448),(1137,19647258389718843613388814),(1138,8855139778499468304443),(1139,2031674),(1140,712762),(1141,104580717454789893650120730),(1142,118210788794503),(1143,1753209),(1144,10551947470165694996494),(1145,86441775180659589822799886),(1146,11142315338119512449038),(1147,554660008236408864685138469000),(1148,123154966519841),(1149,14630723674),(1150,689133765377704022),(1151,118211527385238),(1152,118211795427475),(1153,8892357580805304279174),(1154,14508844018487257410519054),(1155,2629947),(1156,1010189298781407367250458460177),(1157,309514328670813196232205615135),(1158,14508844000472858901004302),(1159,1139547611231568050),(1160,19647258394216945615552526),(1161,626466576730762747728709083290),(1162,3121505),(1163,132506252337312),(1164,136905574195401),(1165,86441553765684210439553055),(1166,3514721),(1167,37783396411922745173442592),(1168,1445708812874547232),(1169,12766115255396441219098),(1170,19647258394225192422604814),(1171,1860030631871299598),(1172,132506252288160),(1173,31738103154494604124217358),(1174,1292586425543950368),(1175,3121473),(1176,37783211921949165393018909),(1177,29319845722916825407553568),(1178,3383643),(1179,2892123),(1180,2842939),(1181,3416379),(1182,106390084321065885076029457),(1183,3121499),(1184,1134987379708313724),(1185,29319845736439718850330655),(1186,1139536065151492256),(1187,1139536065151606984),(1188,19647258394225192691089440),(1189,16980418716),(1190,1013426478417297472),(1191,1414228693312036890),(1192,16980418780),(1193,3416445),(1194,14315123807345938333762),(1195,16980418748),(1196,16644751390),(1197,1085487920612253835),(1198,1139547611231699122),(1199,657601420891791393),(1200,3416411),(1201,1139547611097473208),(1202,968388282987126926),(1203,139104933011688),(1204,2744607),(1207,14020088509750865256508),(1208,111610095067270),(1209,936862535235272838),(1210,990912328639307915),(1211,27808651491857247890653210),(1212,1134992872366907451),(1213,85768752603197),(1214,1089956879381569597),(1215,932325396946477102),(1216,19647110820264355939139598),(1217,74957828291418468139728920),(1218,995415928602190022),(1219,16309330130),(1220,8892375595203142484102),(1221,72846340875904694529400966),(1222,118211795402899),(1223,16242098279),(1224,10469818395),(1225,16711983288),(1226,3481969),(1227,1914091971019407408),(1228,129206173802669),(1229,3383659),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1232,101716705247376),(1233,37783211921949166198521888),(1234,2398346971400487747601),(1235,68917073721255861844885649),(1236,2089335797133173826439968242941962),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,101167016362023),(1240,1121528814004134022),(1241,132506252443855),(1242,1418669620776599584),(1243,19647258443765338347929626),(1244,136347495784491),(1245,1085492868750647503),(1246,62870046267194771252543623),(1247,3121467),(1248,71032804635591001771688075),(1249,1139543212648317098),(1250,1139544862318485724),(1251,9335079442422691348680),(1252,3481963),(1253,139104060407989),(1254,3416427),(1255,1085481323139809415),(1256,1058466323049865370),(1257,1139547609218121885),(1258,131951059542065),(1259,1080943079768596527),(1260,14020088508102268911676),(1261,16712106089),(1262,118211393167510),(1263,1094495120404332698),(1264,13577366650333239574576),(1265,8412683688093565944007),(1266,1026944424931451080),(1267,123709756711120),(1268,702630265642000443),(1269,133605092409491),(1270,9150670557827808493768),(1271,968389382498336903),(1272,58828167438379),(1273,1090000867967975594),(1274,118211594543305),(1275,16711614569),(1276,1121530463741837512),(1277,1085491219147604166),(1278,1085492869623087313),(1279,15101173920),(1280,13577312604388663763017),(1281,133605361377430),(1282,23879015370781403396653070),(1283,1094498968963555482),(1284,1058466322915647686),(1285,125358554284109),(1286,1878135743177261116),(1287,11806749441829015650333),(1288,12322780866295170981919),(1289,10551929440923711389721),(1290,27808651491856696322809878),(1291,18136064199188913963876366),(1292,1292566082363932698),(1293,11584848044703789326362),(1294,139104597278893),(1295,11806479192865420607517),(1296,13356005721448725102666),(1297,136902553567369),(1298,104576031414278396255133725),(1299,10588940058399395668000),(1300,29319698112917294823981070),(1301,10551803340134145040406),(1303,12765709902292852490266),(1304,936862535235461264),(1305,114363102093451),(1306,29319845736440270149648410),(1307,1139539913509298381),(1308,1094495120404373705),(1309,16309215379),(1310,240188176272891670370858786847),(1311,29319698112917294823981078),(1312,98967590600762),(1313,1103511116020621519),(1314,2434178864865468816020628893401122),(1315,9298244509316563935374),(1316,1292583126337929242),(1317,123615100291544634567647238),(1318,9298276025712090292256),(1319,37783211917454912755327005),(1320,309517654397557380915957006361),(1321,37783396411922195417620512),(1322,1121530463809020113),(1323,1121529913046376658),(1324,114859759342597481028821024),(1325,1080977169931051089),(1326,123617277192009961460531234),(1327,14430126215),(1328,114363102478471),(1329,968389382498762887),(1330,4612172457219889520669),(1331,1085491219147604103),(1332,118211594535112),(1333,129206173704365),(1334,309519165813032273038830600224),(1335,15906644173),(1336,136905506963637),(1337,16712007849),(1338,130306826453197),(1339,1292595222710714416),(1340,76473745632148873740386504),(1341,936862535235461255),(1342,1058460275534569670),(1343,1139547611231781084),(1344,623997044324487280414646984908),(1345,1058456975791521948),(1346,9003105606939157643476),(1347,71032804631084653700833480),(1348,76171477315273469722001586),(1349,136905506832565),(1350,117269494144196338226946082),(1351,12765561280205473407007),(1352,9298276039463033012434),(1353,29319845686895725909377038),(1354,1085497266528428203),(1355,14430126259),(1356,123708950945937),(1357,133597307232307),(1358,120960977616923),(1359,10551893412126692425745),(1360,86441553675596823252877329),(1361,8412701696994047139994),(1362,1032515441575152628765896966170),(1363,8377239354492949303023205873852442),(1364,1121529913046425813),(1365,1094498419207758029),(1366,1878069771875614780),(1367,1855613346994094172),(1368,1950094376806318112),(1369,74054491540395679445123098),(1370,1445724207648047164),(1371,1002758937318736161087940681743),(1372,37781330205425513064038426),(1373,1026944424931295389),(1374,1026944424058880157),(1375,4612208486017445355549),(1376,60147454136610015368790030),(1377,1292568831210225696),(1378,19647258430245742634549270),(1379,8892357580805170086086),(1380,9298240006267967611082),(1381,1089990971021189321),(1382,14428987415),(1383,76473450479738995181469900),(1384,9187564041576979701936),(1385,11806208973589042167833),(1386,1445724207648178236),(1387,120960976511003),(1388,11806713413031996907552),(1389,14429634643),(1390,940931153109499728499986358304),(1391,12765709898993713274909),(1392,1139543212648267957),(1393,1062978719844114637),(1394,122105197422654854925770786),(1395,1932097572630626384),(1396,309514329630138468605683425297),(1397,913664732924815989599550169162),(1398,1089990971021230278),(1399,963884130113773702),(1400,132506990485703),(1402,1139544311555875029),(1403,14430027929),(1404,139104530219189),(1406,1085496717980950733),(1407,120960977551507),(1408,1121528812259319953),(1409,13023964301730452537376),(1410,8966104026352293486731),(1411,1013430876330262673),(1412,1085497266528559277),(1413,9335137998014275797193),(1414,29319845686869884500394006),(1415,1000285777286411091199117246489),(1416,10551893420373096783894),(1417,1089990971021205705),(1418,1026942225773822109),(1419,9298280542513307353309),(1420,1135044011537342665),(1421,8892389116998885998797),(1422,1139544862318100653),(1423,94905289007702009469853725),(1424,8043483056850581823504),(1425,11806479192865622130720),(1426,10551947455322220896270),(1427,11806479192865622065184),(1428,968362441040912528),(1429,8265136760399987286172),(1430,16712097973),(1431,16711852213),(1433,139104932921557),(1434,13825417294),(1435,9335079442422691332250),(1436,11621863147636018077725),(1437,98416425255046),(1438,128107534762190),(1439,8412701700842472407194),(1440,1094498968963571890),(1441,626472924476876542457211945160),(1442,122408351372412926619615298),(1443,16616688737389691836617105506075492358),(1444,67707557569739948162424879),(1445,8412701699742960402574),(1446,76473745663678469782593736),(1447,76473561110659443088392348),(1448,1094498968359346327),(1449,86441406191725022686732313),(1450,16712106137),(1451,34458075464564892649193490),(1452,48663876447975390342250552),(1453,606664070201299591987203784908),(1454,9187568547372878684306),(1455,114363101986891),(1456,13577348635934797013040),(1457,72543814313632103021019278),(1459,279805581670185881383974608910),(1460,708163967464019834324151296032),(1461,128107534688406),(1462,113808983597131),(1463,1139543212648317100),(1464,8412728729037641613469),(1465,128107467563142),(1466,129207784546474),(1467,712768),(1468,1753152),(1469,16107880560),(1470,113259361722383),(1471,279805884750195533073965260814),(1472,15033565217),(1473,1753118),(1474,1914091971288039472),(1475,113260167282715),(1476,131951865233435),(1477,1085496717980573866),(1478,12322934001327489499150),(1479,136905573703833),(1480,113253993013263),(1481,1089970077414260850),(1482,10470252679),(1483,1562793056464879630),(1484,133055739748507),(1485,98967590600734),(1486,98967590600768),(1487,995415378779332754),(1488,7416311777694326096007),(1489,139104932503705),(1490,1026944420635943057),(1491,13023838208638473871374),(1492,9335137998015148032176),(1493,12322906976431257542726),(1494,9298172442926768193692),(1495,1139547611231781052),(1496,2957607),(1497,126039408962314107372666940),(1498,1135028616763613340),(1499,9298172442926029996188),(1500,1053911039865626654),(1501,9335115476167445512380),(1502,990912328102027403),(1504,117660160565278),(1505,932325396946477086),(1506,12987016787981905813536),(1507,76473745663672971553325268),(1508,13577348635934797389872),(1509,1085466478122246174),(1510,7416311777694326096017),(1511,942110),(1512,111610900471954),(1513,1085492869623152852),(1514,1982494),(1515,981843547941068830),(1516,12765628834750780792858),(1517,1139539912234213546),(1518,73148055835491684713087176),(1519,1135026959375114270),(1520,119860391796882),(1521,1058466322915647630),(1522,9335151509361906786461),(1523,16443400371),(1524,7896134288640320413774),(1525,133606367969458),(1526,15101296721),(1527,991262),(1528,1121514518809747640),(1529,2040037),(1530,36271648864107700828045351),(1531,524942193886234021699280584840),(1532,9187505481586006491317),(1533,123709756276893),(1534,12987016787981637378080),(1535,1121528814205788361),(1536,37783211921949165929889821),(1537,68009493840745369252798522),(1538,8670996655768945770638),(1539,1022604971449958754996294475818),(1540,9298086833846011830353),(1541,37782916841612276182507549),(1542,8671001163217602461900),(1544,133605830836307),(1545,8265069165717538734161),(1546,76473450448206100000374941),(1547,1058463574068936843),(1548,12765628834200420999194),(1549,13355924648408021327914),(1550,134704604553366),(1551,1562817797959680060),(1552,73450914538247790649811151),(1553,128103306305670),(1554,1139543211641249949),(1555,124806650757288),(1556,1135041812513841332),(1557,623997044472097268399485984968),(1558,1099011914909573335),(1559,133605361377415),(1560,136903225057464),(1561,1657454962584387632),(1562,118207633670168),(1563,1445717610041507888),(1564,136904432885932),(1565,9298262528113656627335),(1566,1094495120404078731),(1567,7637677211827869704331),(1568,10551929462364255281166),(1569,2292167328366708793777896890294289),(1571,927840490828922958),(1572,981870484633411611),(1573,86446239585456102966550542),(1574,38884340828257813667862648739894386702),(1575,1139547611231748280),(1576,8265123242997524987979),(1577,14430126103),(1578,1008905284121591904),(1579,85768014356507),(1580,702611573541429275),(1581,225322920576877649162462814222),(1582,98967590600806),(1583,23878683284360327426474001),(1584,225322920576877649162462814225),(1585,264948488215770193770485899281),(1586,80273610948723),(1587,1094502817254269129),(1588,1094495120404390089),(1589,11806425149670160719904),(1590,8265069139324829949967),(1591,2398328957001978265617),(1592,131951059410991),(1593,15033327712),(1594,86441553675605619815735313),(1595,1292663392767180848),(1597,1585388571379499040),(1598,123315045737123898500644930),(1599,12987070831177367158816),(1600,2031680),(1602,117570471193471488694116358),(1603,8892389113150192607367),(1604,15975290212992829071374),(1605,1085496716705767594),(1606,1085496717511073962),(1607,123708950970513),(1608,1026944420837302417),(1609,1445740694684819470),(1610,13577312602188029632529),(1611,282280555386464868729791021074),(1612,1013430327044595917),(1613,1026944424326987921),(1614,309514329630138465305336471574),(1615,10588994084000590200861),(1616,16912449623),(1617,9664389136),(1618,11584825526706189361181),(1620,1139547611231649980),(1621,195614173465484308626752667679),(1622,1067478470845169864),(1623,9335137999114659856584),(1624,76473745672688417816322255),(1625,684603224963620951),(1626,122406174417886809864421391),(1627,1139544311153205436),(1629,940910601039015841510602686524),(1630,8043708243427744768027),(1631,15033172055),(1632,1139536065151434912),(1633,1292559484488859662),(1634,8458542304514273450104985848602655),(1635,128104984314000),(1636,104576031414278396255363103),(1637,1059696320886729280101571313679),(1638,2031646),(1639,136905506857144),(1640,1982678),(1642,76472675437228434505547921),(1643,139104932765880),(1645,66196547657538609962229900),(1646,264946673867810079443064709137),(1647,37782510941182860168790047),(1648,136355146301483),(1649,37783396411922195417628704),(1650,1982585),(1651,166029410197518),(1652,9335174031210683146397),(1653,62870046285209169762017416),(1654,702640713217089569),(1655,136905506594969),(1657,7859141725703172726934),(1659,515043810768819082324989821067),(1660,623988277693590458920372224148),(1661,16241188928),(1662,1982528),(1664,104576031436796394391986205),(1665,1562817797959811164),(1666,9335147001915733975254),(1667,113253590360079),(1668,15704416362),(1669,10551974491763392094230),(1670,981883686357368922),(1671,942144),(1672,16107069552),(1673,381160117260342301880228378392609048100870),(1674,264946977058585738679398121486),(1675,74961075593972016821092472),(1676,626472924476817994559859818664),(1677,86445796863591736867545110),(1678,1135026961186545691),(1679,9298167940976811344081),(1680,86446239531406310368337942),(1681,124808999395466),(1682,8117553796212875042955),(1683,8929151952371149709393),(1684,1135035757279698987),(1685,16242032718),(1686,16912449651),(1687,86446239810629487265308694),(1688,134706416214162),(1690,12322888955985366671374),(1691,111527207249060129654824974),(1692,1058470171944542346),(1693,86446239585456102966550550),(1694,1876089),(1695,940906973449409311594649436220),(1696,16644784218),(1697,16912449657),(1698,1094496219781808306),(1699,86447125308448151752818735),(1700,10551803339584254976022),(1702,1094495670428688586),(1703,118211326050387),(1704,1058466873409659027),(1707,1058463574068961419),(1708,8412701696994047139979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2426681151409 0x281c04288a90bfa 0x34c2578ce1103e 0x280c19383450682) (w 0x1efc41983d513be 0x20a40fe87db10ea 0x1ad43fa876d02da 0x280a0fec673017a)) (q (w 0x15cc2cd425981d6 0x166e02f83808a3f 0x532339c56f13f1 0xf3420c40cd819a) (w 0x158a3dfc1310d57 0x1062454c25107b2 0x10fa1e7c9dd079e 0xff4083496b867a))) (q (q (w 0x138425e853092db 0x12f425f853e89c3 0xd045198444897b 0x14c64b58348897f) (w 0xea41ce88c10261 0x261c51c82f0873b 0x10ec1be496b87aa 0x261e61589f88877)) (q (w 0xd2246fc07d11bd 0x1c921a4c2eb07a2 0x13d2503c6ff02ee 0xc0420b44f58346) (w 0x13d60cb84f4882f 0x168c13f85651345 0x10ec20a4a2d8b56 0x2bce25e8a808877)))) (q (q (q (w 0x27e257dc3cd14d1 0x1052598cbf307fe 0x9bc0674b658632 0x1cc25dfc107021a) (w 0x2f62607c71102e2 0x2f6442346cb8d96 0xa7a615c87f1042 0x34fc41f49b5936a)) (q (w 0x25846158435188b 0x72430b4c2b92a6 0x29640fb84b90cf6 0x16cc1f583c9164e) (w 0xa420d43c98596 0x246c40c4617805a 0x19340f5889d107e 0x302a33dc2cd1572))) (q (q (w 0x1d9c396876909fe 0xf22605c75d0eb2 0x57c3714c798166 0x49421a46e382d2) (w 0x2cd659a881e9907 0x329e453868b1905 0x34c1e18ccd1a82 0xc6c5b584d9082a)) (q (w 0x127425e852b1576 0x2f6265cc44902b2 0x494196807b172e 0x20543b1885f0df2) (w 0xe144fe83bb1076 0x1be465c84a68df3 0x347a42fc4770892 0x318c37843bd877a))))) (q (q (q (q (w 0x20443ac8819101e 0x19a63348810972f 0x318e427816d0fdd 0x1b2a65cc16d0fc9) (w 0x2b431946cb824a 0x2a3c49f89d899a7 0x213c628875f0556 0x33663f38851106e)) (q (w 0x1d9a65cccb90eb9 0x2c7c0404cf198c6 0x2c7e1138b270e66 0x3124155867b0101) (w 0x89c3ae88470fca 0xcb462b897699eb 0x1c4c0ad875499ff 0x594383415b8e66))) (q (q (w 0x46c15889769a3f 0x126a69fc32d1a67 0x126e3da87f10716 0x21841f585071489) (w 0x25bc2da81c90f2a 0xaac52c8b2313b2 0x276427f879287d7 0x10cc24d83eb0fe2)) (q (w 0x1a7c4598bd9065a 0x254c34a899b126a 0x31121f5c4950d2e 0x1b6a24dc7e50556) (w 0x126c1c5879395ce 0x294c3aa47b59082 0x24d419683eb151e 0xf22573c4950d2a)))) (q (q (q (w 0x320c155829f015e 0x1e443f78125114e 0x24d44a98ae70ece 0x1a5c45986110bba) (w 0xf2624a869f0d2a 0x1da41c5879313b1 0x124a3c9c2ab02da 0x1d541c58a8f126e)) (q (w 0x33c419687930fe2 0xf2624787b50792 0x124e4208cc90ed1 0x317a3c9c8d310f9) (w 0x1f9437a81eb0556 0x159455347b5907e 0xac459189a30c9a 0xf0c2cb8a4e91a7))) (q (q (w 0xa2438b80e90832 0x353c5274937903e 0x9fc49b85a70aca 0x32f43f0815f11a6) (w 0x208440787590e6e 0x24de0f58cfe91a7 0x313448d82471019 0x1d9c3a1808502be)) (q (w 0x2041558c57126e 0x1d0e2248bb511a6 0x5645378b1f0a85 0x2bec37c8bad0916) (w 0x2f6434888b30bba 0x234c62b87430fde 0x150a3a1c449176a 0x1be42458cf514de)))))) (q (q (q (q (q (w 0x1f9439d815f15f6 0x11245da87430eba 0x25e449b80808df3 0x211c3fb844910fe) (w 0x2ed422488d30df2 0x169c1468c268df3 0x150c26d85550412 0x2c6c4f684f309ee)) (q (w 0x12741768a6f06ba 0x29a41fc8bad0916 0x1b9237ccbb50df2 0xaac4bb8c5f024a) (w 0x2a3a3a1c1eb065a 0x1d0c3aa88f10d16 0x8bc33d4743865a 0x1fbc37e81250556))) (q (q (w 0x1ed45be87430ece 0x2da444f85ba8cf7 0x5640c086f10102 0x203c3f08abb1252) (w 0x30323a1c821102a 0x191c08c47b58976 0x16ec3278ccd12a6 0x2a92406c2ab0dca)) (q (w 0x182449d88d3929e 0xaac40681251236 0x158c2788066901b 0x297c13d8af10ef6) (w 0xc9c1e18419082a 0x18244b08a8f1906 0x28ec40687551236 0x254c3238af089e3)))) (q (q (q (w 0x16ec069864f0836 0x1f9437a82ab134a 0x20404684f10eba 0x56423b89fd0892) (w 0x2aec49481430302 0x2a22046c47b0f6a 0x8fc13d81a914e6 0x2cf457889890a32)) (q (w 0xf0c20c841514be 0x2a7c30489611906 0x211c3b78705024a 0x4f42248743011a) (w 0x6040ac847713fa 0x217c3da8abb1252 0x14f2046c6f908f6 0xb9c241413d94a6))) (q (q (w 0x2a6c219414385ca 0xcb40f5832f09da 0x8fe4cd89350c7e 0x8fc42788030279) (w 0x193c4a985b30972 0xaac2a48b270c9a 0x1f45d38496827b 0x824663423f871a)) (q (w 0xd9c27b85430a7e 0x50c1fc86070906 0x8bc5cb44f1897a 0x2e0433d87e10de2) (w 0x191e224808d0102 0x19ee3af8a530ed9 0x2cb4040813d188d 0x27b4113823d0476))))) (q (q (q (q (w 0xbb41b183670a86 0x1124257878f0906 0x191c04681430a5e 0x184466588f0827b) (w 0x49464186910d1e 0x2040f58caa85db 0xd8c1b38543044e 0x203c257878f0906)) (q (w 0xaac09e875d107e 0x246c040413d811a 0x2f6434886110df3 0x1fbc3dac1250e87) (w 0x4f43f287e10eaa 0x7ac040413d8892 0x318c092832d12ee 0x29c45e5480d8892))) (q (q (w 0xd8c1b3854313da 0x1d8c257878f0906 0x19a43238143101a 0x2036155808d027a) (w 0x106c08680270609 0x2cb40ec854290bf 0xd9c25580e9051e 0x161424187f506c6)) (q (w 0x56425787ed0f1e 0x203404687e702f2 0x20da0ecc13d0c8e 0x23409e81d91972) (w 0x89c5d98696827b 0x1b941c68357092e 0x766155875f0eb2 0xffc2ee894f0ac1)))) (q (q (q (w 0x16d424186dd07f2 0xa3e22484fd06ce 0x1934327863f11a5 0x150c1138b270c8f) (w 0xef40ec8125051e 0x2e6a0ecc2ab0892 0x15142a184db0a32 0x169c13f8b22901b)) (q (w 0x120c34f83ff1166 0x20341c28363092e 0x1d7c33d8b2d1796 0x246a0ecc1d90892) (w 0x2c9c040864d113a 0xfe4534467b844e 0xd8c4a7c48311a7 0x50c59a867b0a86))) (q (q (w 0x1fe429e4989811a 0x19ec04088111026 0x2c8a29ec52f044e 0x91c13f829d120e) (w 0xfe41ff85610b4e 0x14f42a183630906 0x49414789890b22 0x23409e854903b2)) (q (w 0x2cb45e541d98556 0x120c1b1880c8a7b 0x14f453483f9165a 0x2e0409e8143199a) (w 0x217a29ec08d03b2 0x215433dc29301d2 0x594426871b0b0a 0x7640ac853d02da))))))) (q (q (q (q (q (q (w 0x320a0ecc08d0286 0x29a430483c312c2 0x112429ec0811236 0x1d5404687e10286) (w 0x19ec3fa480d83b2 0x20340ac81790b0a 0x50c0ec87e70fda 0x13c453441d9811a)) (q (w 0x23409e8143077a 0x8f411d8d0c827b 0x13c61b186d6877b 0x4f459683bd129e) (w 0x32e4155891f108a 0x11240ec88370fca 0x246a09ec08d0286 0x13c20eccbd90d16))) (q (q (w 0x29ca33dc35d14d6 0x5b429e468b89b6 0x215c0a184490fee 0x211c3b78821011a) (w 0xaac65d408d827a 0x1ba42d9413d8fc2 0xaac640453d853a 0x24d42ee86d30a7a)) (q (w 0x33340928c830d22 0x12bc3c78a910786 0x129a36bcd410892 0x165c59146e9876e) (w 0x2fbc459815f149e 0x1fb41e187ab0d22 0x11245da8a690e82 0x90445345978b0a)))) (q (q (q (w 0xf0c20c80d301d2 0x1b4c3088935086a 0x200442c85670dba 0x191c3f681250f1a) (w 0x2aec1848bef024a 0x165c438844910b6 0x1fb2120c08d0b0a 0x9062c282410556)) (q (w 0x142c0e480f31305 0x2c8c09b8b2714b2 0x1b4c0af83f31a76 0x24d43b686110c0a) (w 0xf0c32387ab0d22 0x2ed43a48a690236 0xaac04688830892 0x229a079c2410fea))) (q (q (w 0xa740b286450bb6 0x34c07482470e52 0x165e09284190ac2 0x2c9c45381c919a5) (w 0x2e9439446059646 0x18140b481650e06 0x18442ee829d04b6 0x165c1e18c830d22)) (q (w 0x21a443385490aca 0x112415581250c8e 0xa7c36f84368b2f 0x1b7436985dd126a) (w 0x13f428585970b66 0x142e09282ab0892 0x3a445381650e51 0x10d41e1841901a6))))) (q (q (q (q (w 0x1b743698611126a 0x1db4092850b0b6a 0x220c3fa82ab01e6 0x1b5c04684490482) (w 0x213444a8a4c81e7 0x1a5c5e242418b0a 0x1fd43b685e902da 0x90442a881f1106)) (q (w 0x3504046844901e6 0x9060ac84a681e7 0x142e13f831f1646 0xa722cbc5551591) (w 0x1774615829f18f2 0x24545e2869f0d2e 0xe2433c4605978a 0x247421984970daf))) (q (q (w 0x1b7e3268655126a 0x2c9c52c81c91489 0xfac1f886df1646 0x16cc2828507065a) (w 0xe1c36b45058b6a 0x2474219849707d2 0x141436986db126a 0xa721f5c32d07d6)) (q (w 0x229c1f585dd015a 0x17a40b686910c12 0x21843b48493024a 0x18121f5c5490f2a) (w 0x1d9c092816d0c8e 0x15243c888790fde 0x10cc19385968a0b 0x159460f8c828a0f)))) (q (q (q (w 0x302c53489f90786 0x18165f98449176a 0xa7464182471821 0x1b4c09285dd126a) (w 0x4f609e87590dba 0x24d42ee86d30a79 0x124c092853d8d22 0x2d445f844938ed2)) (q (w 0x177c24946d78832 0x49429e8c828927 0x1b5c1e184930ece 0x12bc3028abb027a) (w 0x3cc5f9808d0892 0xf0c2b28a4e827b 0x2ed439b8a6913f2 0x142c2d1449397e6))) (q (q (w 0x904453450b8b4e 0x106420a80d30632 0x184449a8c830786 0x15942d986dd0da6) (w 0x124c55d850b0a7b 0x1f843ac81250c8e 0x3cc5f9808d0892 0x29a455989f88927)) (q (w 0x2fcc2248bb518ae 0x1da464a86e48bbf 0x129c4ca81250302 0x133c18f86530c8e) (w 0x129a285c5a30a16 0x2fc418c827f16b2 0xf0c2834605882a 0x16cc36989350c0a)))))) (q (q (q (q (q (w 0x2aec224850b0aca 0x564653450797e6 0x34c1e1850b894e 0x18165b58b3d063e) (w 0x1d54302853d0b45 0x124c2ef8abb0a0e 0x2fcc0468449027a 0x340c5ec413d81e6)) (q (w 0xc64285449389fe 0x2d6c20c841501a6 0x9e420c45078eaa 0x141c49a8aae8a17) (w 0x1fbc28583c3086a 0x168c2d585650926 0x49423d8abb0c0a 0x1f843f887550e66))) (q (q (w 0x2fcc09e82ab0562 0x4f6079808d0892 0x28a158c9d5164d 0x1c5c0be8109028a) (w 0x34c07b86f1070a 0x125c13f822700ee 0x23cc4538495127a 0x182434b8b23164e)) (q (w 0xaac09285e90c8e 0x206c3f087590cd2 0x225223dc4491022 0x2f145d584e70992) (w 0x1b4c122866d1336 0xfac4ec84ff0716 0x101466c8505065a 0x165c53442458b22)))) (q (q (q (w 0x50c1ff848306ba 0x121c23d824507d7 0x112404680f3027a 0x139e5f989f8848b) (w 0x4f40a180f3048a 0x24fc5ec4245811a 0x78c27b450793b2 0xd742ee829f0a17)) (q (w 0xffc2d984830dba 0x141427384490aca 0x1f9c092828f0a0e 0x101412287f10eaa) (w 0x11ec0a180f30892 0x916046813d090e 0x120c17b834d0d85 0x1e3c365849307e2))) (q (q (w 0x112425787ef0792 0xe2c3f687df0a92 0x1d5409287e70fe2 0x139c04683ea851f) (w 0x91415582ad051e 0x4f4243814308f6 0x3cc2c8808d080a 0x91649d8cc4827b)) (q (w 0x2ee43b4428f8c12 0xfae11880808793 0x56436e88b3164e 0x19cc2b28bad0b66) (w 0x20ec2248bb509ce 0x1f94155808d1082 0x249a1f8c0f3027a 0x29b423dc64d098a))))) (q (q (q (q (w 0x1ec11c838f164e 0x5640c0875d0dea 0x159455a82c88927 0x1bd42d1827f0472) (w 0x129c1d8831f1862 0xfc423b8abb0926 0x203c41d80f30892 0x1f94155808d1082)) (q (w 0x156a079c13d107a 0x126c11b82350a16 0x17744a98b271646 0x125c34f86971166) (w 0x1f9415588411072 0x124e30b89bc87e3 0x120c1b38cb907e1 0x112453483f90c0e))) (q (q (w 0xe2c0a1883b0a92 0x210440780f3106e 0x202079c08d027a 0x1dbc0ac813d85da) (w 0x29a41e183f9175a 0x211c2248bb512f2 0x222a1f8c0f30fee 0x310a24dc8770b0a)) (q (w 0x5640c087050472 0x8e40b48c42898b 0x131425383b10e0a 0x21b41f884770ede) (w 0x22143fb88471042 0xfc60798877011a 0xe2c1e18a3d0edd 0xfc40a1885714d2)))) (q (q (q (w 0x1fdc41088470892 0x23604680f3110a 0x21a2079c15f1a3d 0x7cc27b43f19a7a) (w 0x203c1c58840898b 0x141e0f18c608a0b 0x142e41b891b0ebd 0x5c414481eb1369)) (q (w 0x1cdc38b88190552 0x14f63f0881f197a 0x25ec15485850e91 0x14f629e80808b2f) (w 0x16144228bd910f9 0x25844e6862d0002 0x312c304860d1276 0x33346248081010a))) (q (q (w 0x1e4c3a18d408003 0x177e59a8ccd1892 0x177c0ac86e902dd 0xedc0c184a68bd3) (w 0x129c07488fe8307 0x11242f485df02b2 0x23423e894b128e 0x17a618088ec8bbf)) (q (w 0x7ac08d82a912ed 0x1816427873d18a2 0xbb22cec59d0c71 0x3a404084190786) (w 0x1d6433482a90a7a 0x202176c7e10e6e 0x42cf87e70c0a 0x15242248d4105da)))))))) (q (q (q (q (q (q (q (w 0x57c3af40018bbe 0xbb62cf87e70e7a 0x33343c9812503b1 0x76659a84490102) (w 0xc04083813f03f9 0x3a4240841b0082 0x2e0445681791176 0x177c04681d902b2)) (q (w 0x22b2000cd410002 0x4fe6668c8102da 0x76606380e3020d 0x14f6666816d1901) (w 0xf0c20d80d3194d 0x30c19483ec8b3f 0x180c21a8437026e 0xb2c326864f126a))) (q (q (w 0x1d044bd87210512 0xfb22efc58510b2 0xca430181370186 0x34c69d8a150c12) (w 0xaa409e83c30832 0x177c43387290e92 0x3a41848549080a 0x4f41e1841914d2)) (q (w 0x33346408b350b2e 0x22b2061c44918ae 0x234061832988fa 0xb9459540c39a82) (w 0x33342cb813c87db 0x29a41e18d411902 0x30c247844907da 0x2c2c578859e827b)))) (q (q (q (w 0x3b430a459f8a2a 0x2f42cf88448bbf 0xfc424085df00aa 0x234224813d199a) (w 0x251a000c0c30002 0x5ba061c8ad1296 0x129c1d888ff01d2 0x30c17382e907da)) (q (w 0xca40008159011a 0x6000853d011a 0x2dac25782770abd 0x2fcc30e89470187) (w 0x1d9a09ec56d0b46 0x31343ae8759126e 0x204107802116fa 0xa8c14982c3030e))) (q (q (w 0x91c133836306d2 0x2bd42af8485169e 0x77c30e8449095e 0x409e83ed0ada) (w 0x409e82ed011a 0x30c2404021811a 0x168c5f9861d0042 0x8604680010ada)) (q (w 0x1d5434882a91561 0x315c65384350e5a 0xaa45618a2a8187 0x30c3f2873b0eba) (w 0x2dac25380d302b2 0x2fcc2248947063e 0x187413f856d0b46 0x181c1368a828187))))) (q (q (q (q (w 0x15b406183ed169e 0xfe41e1861d17e6 0x5be13c8b6a8187 0x8459e80c30902) (w 0x15b42d18bf30c3a 0x1fc2000c08d0002 0x12bc4ae402191ca 0x30e08d8aa6811b)) (q (w 0x3cc38481710e59 0x447340f382b6 0x1d2c0af87f682b7 0x159450785a684cf) (w 0x24d445986d30b66 0xcb415d84330d22 0x1f543ee87310f86 0x29a41e187cb0f8e))) (q (q (w 0x457d8bad02b2 0x2ed4243815b0892 0xca6506864e85d3 0x169a1b4c92f18d5) (w 0x13c42aa8a6b1872 0x2fcc534860709e6 0xba4469848b06ce 0x139a243c15b176a)) (q (w 0x122c1b3848711ba 0xba453488d30c0e 0xba65da815b17e6 0x1bac3e6832d047d) (w 0x8fe3e387d50102 0x2902243c3f91a89 0x2b0229ec23b047a 0x167e20c841b0786)))) (q (q (q (w 0x167c13f80d318dd 0x1d4c68385ab0dd6 0x27f425384d90302 0x1f1c3e884491576) (w 0x29c429e84f08b3f 0x1f343a9816d047e 0x204196859f0906 0x11243e387d50f86)) (q (w 0x12bc3c782e90002 0x8fe00087cb02b6 0x8c41c58aeb13c1 0x1f5c3e68081065a) (w 0x1f1c3ea87dd0f86 0xda61b489d88b3f 0x169c2d1827716d5 0x1b4c2d785650abe))) (q (q (w 0x1b5c1e18433126a 0x167a302c4491576 0xcb427f86050892 0x1f1c3ea87dd0fae) (w 0x8fc0ad84af0fa2 0x43e5800105d2 0x167e0b48980847f 0x16ac0c085191341)) (q (w 0x1364494811915a2 0x2d9a302cbf313fa 0x8c40c086eb071e 0x9fc069859e8c2b) (w 0xec461888ff0dd6 0x1854253459f97e6 0x18143eb82310b3e 0x1f4c3e384770f86)))))) (q (q (q (q (q (w 0x20468387531576 0x56c1748bf3047e 0x155427342e98002 0x2cc4241447794d2) (w 0x2cb4520459f8286 0x14fc53584db0c0b 0xd8c1b3835d09e2 0x56c00088d30906)) (q (w 0x120e11f82e90286 0x5b411088c71789 0x13e43a98d0703c6 0x8c43e3844908ee) (w 0xd743e187d70102 0x1f34241859f06ce 0x8fc0a1815b0002 0x8e44c0414385d2))) (q (q (w 0x17e4328423f80f6 0x1cb40b986e485d3 0x120e3ce885488ef 0x346227ccbd70ecd) (w 0x227c635459f984e 0x22cc159861c8c2b 0xf0c15184330d22 0x12bc469855d169e)) (q (w 0x112439883ed02ea 0x1f5419687c30ada 0x4f43e687c70f96 0x4f6000814302b6) (w 0x2dac257827712b9 0x4f4240861d0b46 0x1f440a1815b0ada 0x341c4c0413d8002)))) (q (q (q (w 0x1f5c06982310ea6 0xa4c26c8b6b181e 0x251c30e85a304fe 0xace3e187d10ada) (w 0x89c68381e31359 0x139c1ae84f109ee 0x2d3c24282a30b7a 0x1f341f6817511a6)) (q (w 0x1f0c2b687310566 0x56c09e80810002 0x137430241758286 0x1f442b68ce90902) (w 0x56c000813d02ea 0x1b8c23b40018286 0x29a44698bdc827b 0x2c4c53441438002))) (q (q (w 0x112442983c3093e 0x45c5128d010872 0x263c421881d065a 0x214040415b90e6) (w 0x1a443088b2502eb 0x2074421815f02b6 0x170c1368b9282b7 0xbc42bb81df0b4e)) (q (w 0xace43285210a46 0x2c641f6c9e50285 0x11de4328831093e 0xb9c2bb82b30b7d) (w 0x13764a88b428567 0x150a2dec4571a65 0x1bb2302c51914d6 0x46c4bb463982c6))))) (q (q (q (q (w 0x168c26c89468237 0x127a323c56d17e6 0x6c43a0465193ca 0x6c639087d30eca) (w 0x3162139c273093d 0x122a334c151114e 0x552365cbd309e2 0x1e40aa46d780f6)) (q (w 0x1b7e11887f28db7 0xdca371c2bb0b65 0x1ac0a346e9959a 0x251c2338b128e87) (w 0x1d2e43284a3094e 0x1e76214842b0cc9 0x219424f8119128d 0x258c1468b930a46))) (q (q (w 0x127415947ab8d16 0x21943a587ab13fa 0x227c59142b399a2 0x1dac03d87d911e2) (w 0x169c0ac87f304fe 0xf2c1fd84a31086 0x29a440e870111a6 0x21941d483bb13fa)) (q (w 0x33441598b191112 0x1a4403b8c888e97 0xf0c3038adf06fe 0xc9c61f837e8f57) (w 0x199c3048961086e 0x34c07580e902a2 0x1dac08b87ab0832 0x27940ac87471086)))) (q (q (q (w 0x129c55e86890892 0x2c643a58477093e 0x33442c682b31112 0x2fda159c86510e6) (w 0x137c1fd81a903c2 0x277420c85a70b56 0x22c0748293001e 0x9c20f0c617030a)) (q (w 0xf3c4c68acb08f2 0x199c24f862101d6 0xacc43280870756 0x78615981e10c2e) (w 0x27e41fd8b290831 0xacc43283a30262 0x21944a38986886f 0xbf421d8aca88ef))) (q (q (w 0x10da21dc49f08ee 0xacc0f0843b0756 0x134c140850883c3 0x14e429b82cf09aa) (w 0x183444e89950c9a 0x10dc55087d8886f 0xddc3338d251086 0x106420a80d301d6)) (q (w 0x15ec1fd88891876 0x12744fc83e70e5e 0x21941c283a30262 0x1c9c0ac8799100e) (w 0x1c043f9823902fe 0x21cc15988810302 0x2af42348aca86ef 0x7841bb8865093e))))))) (q (q (q (q (q (q (w 0x2cc409841e18ed6 0x78425184a70746 0x78666882b310ca 0x97415b82850bad) (w 0x241215bc9111302 0x17541798a0500a2 0x35c06a841b0226 0x14604282b701a6)) (q (w 0xfec5bf83b10e01 0x9cc2678b3d070a 0x220443285a70b56 0x21466888730566) (w 0x44e3b581e1103a 0x139419389f310f5 0x26544d683750a6a 0x82c10b81650cda))) (q (q (w 0x131c266864d0ca6 0x18a41648b930e4e 0x9fc14682910526 0x220404282310226) (w 0x78440e876b0566 0x20415187f310e6 0xbc41b28bba8227 0x82e4328c3104e2)) (q (w 0x22cc139cc6b0101 0x1d1c15d85b30dba 0x2bb423384691112 0x112423b81590636) (w 0xfec105849f094e 0x169c2d58565167a 0x33440f082b31102 0x5bc089c1130fe6)))) (q (q (q (w 0x5be1598cd108ee 0x1d1c0ad834710f5 0x2c5c2db846708fa 0x11dc172816f0b46) (w 0x12c40f082b310ca 0x8fa0adc7f30ed6 0xedc47f870101a6 0xb3c23d865682df)) (q (w 0xec4380807b0472 0x5bc53489f907f6 0x5940ad849f070a 0x44c13f82930e4e) (w 0x20744398cd10fe6 0x2204432876b03c2 0x21c1c041138566 0x19b4374815482b7))) (q (q (w 0x44c414416f913a 0x18fc10e81528227 0x454165864d113a 0x1f643f9874712fa) (w 0xbc20f0c76b0f7a 0x106455183cb06be 0x23c408780d31086 0x2e4a105c15302aa)) (q (w 0x21ec5c5851717f2 0x8fe43281e303d6 0x9f420c8255017d 0x2ac09080d31352) (w 0x8940a981550366 0x190c322862d0bb6 0x9fc163823f0ab6 0x1dac3ec880710c6))))) (q (q (q (q (w 0x8c444082290456 0x82a0d9c7f30f7a 0x274c657420b90ca 0xb2c59182a31112) (w 0x784105889d0c9a 0x1dac3ec88650366 0x1fcc3de82311102 0xa34126827c8367)) (q (w 0x1c43338b9301d6 0x5f451180a111ee 0x30742d341e18226 0x7840c3829301d2) (w 0xc0c1af89b105e2 0x21440e838106fe 0x12c443981b300ee 0x151441484d909b6))) (q (q (w 0x1dac11888810a86 0x44c43287f30f7a 0x8645c941e182b2 0x169c146829303ba) (w 0x77620c841b07f6 0x61a105c0eb1319 0x19e2050c0a100e2 0x14da0c3c3e9080e)) (q (w 0x1a5435b849706b2 0x2ac06f42198722 0x5541118153003a 0x16a414b84de847f) (w 0xbf417883fb07fa 0x1e40428701103a 0x86444e88b9047e 0x1a1c2f982e3069a)))) (q (q (q (w 0x10bc20c841b0d06 0x2194078829301d2 0x1924418880710c6 0x214c3b587f302da) (w 0x8fe2c8852f0226 0x542126c0ed0f65 0x25542e48c8501aa 0x139c1fd82f1069a)) (q (w 0x106420d82fd0fb2 0x1e64403886310ca 0x44c42987f302da 0x207403f80830e4e) (w 0xa5e44e876b010a 0x29b4159c5951111 0x19c0f1821f098e 0x163c03583410722))) (q (q (w 0x292c3a3884312aa 0x21946a488a7190a 0x1dc3cc880710c6 0x207403c87010106) (w 0x5440878831010a 0x214c3f9816d01a6 0x3ac33387d90226 0x14bc44e88b9052e)) (q (w 0x207412687270b22 0xa5e418876b010a 0x67c10289f70a69 0x197413f8281050a) (w 0x1adc10c88e118d6 0x1e6440388630c9a 0xade08988530fe6 0x194c26b8391132d)))))) (q (q (q (q (q (w 0x172416786a112aa 0x35406b80f7009a 0x55411181530442 0xadc44e88b9052e) (w 0x218c2c8823f0e4e 0x5b43248799100e 0x44c429876b0fe6 0x282c17140f79052)) (q (w 0x106426c868707f6 0x3a42d5842f0b4e 0x8fe2c880f10526 0x16ac2d384d911a1) (w 0x10cc1a78496856f 0xe1c0b742e3889a 0xbc417e881d010a 0x247417188430796))) (q (q (w 0xb3c3268655126a 0x21941a682b704fe 0x44c42987f302da 0xb8e20c83c30836) (w 0x12fa1a7c08506e5 0x10641e589bb0892 0x1884126866710ca 0x186c34f43599086)) (q (w 0xd64380849700f2 0x210c310866712b6 0x1c9c42987f302da 0x22044328113047e) (w 0x201c431876b01ee 0x1924418824d1052 0xdce64187d886b3 0x169c13e8579017d)))) (q (q (q (w 0xfec2d0898a817f 0x2e4c29182c10b8e 0x1d1c44480bf051a 0xdcc2248451089e) (w 0x9340de82fd06b2 0x19b449a834f103a 0xf0c345811310a6 0x220420d82f30832)) (q (w 0x19243b5883101ee 0x7d45c940bf9052 0x169c2eb88890af2 0x9fc140828514ba) (w 0x1e6443182cf059a 0x169c5f3827c86b3 0x30a4291853e86e7 0x28721bbc3850b42))) (q (q (w 0xe6c0488d4708de 0x148c5f2874700a2 0x1e64403886310ca 0x1a2c1ac864d113a) (w 0x214c3f9876b02da 0x22042d184d90226 0x35c0f685c880a3 0x1e4637822101aa)) (q (w 0xdd4272822081af 0x143c06b839b010a 0xddc028888904ca 0x9fc1468b9303ea) (w 0x254c248819106e6 0x193c45c866d017e 0x1acc33b83590c9a 0x19744aa86190cca))))) (q (q (q (q (w 0x106420d82f305c6 0x1dac3f9816d0f32 0x1c9c345859110a6 0x3dc4408829047e) (w 0x201c08986491062 0x2e4a028c86510c6 0xce411d82f10af6 0x20741d6837f11ee)) (q (w 0x1dac4328077010a 0x2e4c11d88f6817f 0x2cf42bd83ad010e 0x19941a682b705e2) (w 0x55444e864d06b2 0x201c4318865017e 0x214c3b587f302da 0x169c393868b0226))) (q (q (w 0x242206bc5ab09b2 0x17b4326809506b2 0x55407c860d113a 0x35c380807918de) (w 0x199c13c85ab1846 0x14406980ed01d6 0x214c3b587f302da 0x20a411f87270d16)) (q (w 0x192441880f71102 0x219443188070226 0xe1c226849680a3 0x3b4075866681af) (w 0x3e60548d1281ef 0x54a0f6cb6b09bd 0x3542ea41f5822a 0x1dac0bc8980847f)))) (q (q (q (w 0x44c42980d301d2 0x330c0aa42e38fe6 0x14e21bac07906b3 0x1a5435f829709a6) (w 0x1ef436f858d123a 0x12642158050852f 0x1b7c1f38297852e 0xeb41d0888105e2)) (q (w 0x1c9c4648899070a 0x20a407b80e900ca 0x214c432887319a2 0x207403c87010226) (w 0xdde3b587bd010a 0xe6e004800f01dd 0x15e42bb82a30199 0x22243a381570902))) (q (q (w 0x32740b081250b4e 0xe1441483771086 0x21944648b4b1132 0x78c069811310a6) (w 0x3ac3b587d904f2 0x18402b805d01d2 0x18666880f700ca 0xd3c190838503c1)) (q (w 0x21cc41484cd0d16 0x8bc38082270ed6 0x1ef436f88810fe6 0x183431686710442) (w 0x20740428b110bfa 0x3a402e805700c2 0x1dac66880f701da 0x15e0f180d30f7a))))))))) (q (q (q (q (q (q (q (q (w 0x214c030c16d0ed5 0x15c032c7f30226 0x3365138b1080af 0x20a20f0c1c3043d) (w 0x1b7c1f38873052e 0xe9c1d0888105e2 0x214c4328385075a 0x3a439380650226)) (q (w 0x1ef4042881d19a2 0x10a402842978ed6 0x1ef408988530856 0xa6408882bc8643) (w 0x278412e804903f2 0x265416782cd043e 0x131c26a88b30c62 0x28fc1d7869f0d32))) (q (q (w 0x3e465a40498932 0x1f6207cc0830bce 0x3e40cf8111854e 0xb340a8825d050a) (w 0x22cc30885fb059e 0x1fcc3cc880710c6 0x24403280d30f7a 0x334407487270642)) (q (w 0x12b427440f98ed6 0x210a14cc1e70a06 0x219408f8b450566 0x43c3cc880710c6) (w 0xfd4054865a8567 0x238417480fc8153 0xba41408b0e85d3 0x201c43182b30152)))) (q (q (q (w 0x11406987f30f32 0x21440e808301ee 0xc8407c869f092a 0x3a439387bd0dbe) (w 0x44c429876b19a2 0x31407d40a980ca 0x179c65a865d006a 0xb3c1408285033e)) (q (w 0x182c44e85f90c9a 0x1b0414c80a902a2 0xe541c880f90d5e 0x218c36f83210092) (w 0x44c4298799100e 0x24403280d30fe6 0x21ec04180e90e4e 0x334407b82970f4e))) (q (q (w 0x1dac3de8085103a 0x2fc13c85a68093 0x256c5808acb0086 0x21cc41480491102) (w 0x3a407680f70226 0x1dac3de8085103a 0x98c572404399a2 0xadc440404981fa)) (q (w 0x111440e833d019a 0x4ac35d827f0b2a 0x210c3a380fd1112 0x112c22d83f508b2) (w 0x1c9c07b87bd10ca 0x182c2fc8cd101d2 0x1a5424a84491052 0x34c0218155113a))))) (q (q (q (q (w 0x19408988530ed6 0x24440fc83588153 0xa041428ae5033e 0xb8c02482ca817f) (w 0x1fcc3cc8863017e 0x334407487270f7a 0x2274326860b0bf2 0x194069804302aa)) (q (w 0x15dc44440498ed6 0xce422782f10b4e 0x9fc4ad837f1086 0x207407f8881010e) (w 0xc241c48311072a 0xd4c05480490cba 0x219424c8495070a 0x44c429880710c6))) (q (q (w 0x3344074872701ee 0x227434a860b0bf2 0x194069804302aa 0x16ca024c8290ed6) (w 0xbc42bb888918fa 0x197426c8565069a 0xb1c2d585a70bae 0x219413f8281017e)) (q (w 0x254c3cc880710c6 0x34c02181550c12 0x214c214842b00ca 0x1fcc114822b0226) (w 0x12419086df1102 0x1dac66880e90e4e 0x23da054c8290f7a 0x207404385451846)))) (q (q (q (w 0x44c4298385070e 0xdc44ad881c817f 0x125c22683511086 0x3dc0898853017e) (w 0x1a54306867101da 0x34c0218155113a 0x1b7c440822700ca 0x3a439380490642)) (q (w 0x2fe3de876b19a2 0x2e4c291806d0435 0x175c52e82551112 0xb2c15180bf0f3a) (w 0x8a4440868b0152 0xc8411386df0456 0x227432688290092 0x3a4393804302aa))) (q (q (w 0x201c4318cd101ee 0x1fcc08988530f32 0x15c03280d30f7a 0x244c42140438ed6) (w 0x25cc51983e70896 0xe5c5a286651112 0x126424a83851a4e 0x3b407487270642)) (q (w 0x214c403886501ee 0x9740cf85d70226 0x1e64637890d0386 0x2694117837503f2) (w 0x227434a88630fe6 0x10c380807902aa 0x1dac03280d30f7a 0x14424c404999a2)))))) (q (q (q (q (q (w 0x12416f82e10726 0x1e40aa889d0d2a 0x1dac0218701045e 0x44c42980d300ca) (w 0x72a021c7bd0fe6 0x70c5a34017802e 0x884055804d003a 0x18c40aa81530446)) (q (w 0xa2a024c25d0c22 0x172431e80d519ca 0x201c43185d10c26 0x4443f940518f32) (w 0x21ec25889c280af 0x2c9c0f5888900cb 0x1f640f187bd0fe6 0x18c43de81c3043e))) (q (q (w 0x1b63f988b3059e 0x28fc054cc850fb1 0x15c03680510ba2 0x974024808300fe) (w 0x201c43182cf059a 0x22cc3de87f30f32 0x44c42984990d3e 0xd7c0ee82f0817f)) (q (w 0xdfc1c0854305fa 0x219466888291602 0x1c041d682270086 0x3163f987bd045e) (w 0x199c421862119a1 0x1dc044808711e6 0x44c42987d9018a 0x1fcc3de822f0e02)))) (q (q (q (w 0x4041858034819b 0x37c14082cb04c6 0x1c2f08a8d0bee 0x310400f804f0b92) (w 0xd3c1b881530156 0x33440e80851622 0x19b405f822f0456 0x1a5445986110bf6)) (q (w 0x201c43184990d3e 0x1fcc08988530f32 0x6441b9401f8f7a 0x13e0d98542806b) (w 0x89c66888730962 0xbc205fc4db09b2 0x2fa06fcb93165e 0x15143de881d010a))) (q (q (w 0x7c1c28829044e 0x148c29080de81ef 0x37e26d84d910ca 0x7ac3548ad71209) (w 0x117c22582bd1086 0x44c42985d70cca 0xb3412e85ad0892 0x1e643de87f3059e)) (q (w 0x221a07cc863100e 0xa1c5c987271746 0x3ee3f981bf050a 0xc9c19684451085) (w 0x7e448284eb021e 0x12435780fb01f2 0x201c43182cf059a 0x1ef404287f30f32))))) (q (q (q (q (w 0x112c09340f98892 0x17542ff866508be 0x2ac00e804d000e 0x54c111822111ea) (w 0x193444e88b91622 0x1454291887b01f2 0x214c3cc880710c6 0x13f43de80850226)) (q (w 0x7402685d481f3 0x54c11182210156 0x21444e88b91622 0x3f659387d881f7) (w 0x222463e80fb0c9a 0x1e64403886301f2 0xe1c1c487bd0fe6 0x44c429801f103a))) (q (q (w 0x3f43f940f981ee 0xb3415185c51112 0x19207fc4490fe6 0x112c44485cf11ea) (w 0x2ac00e81e3009a 0x884332845f18fa 0x3ec58881530446 0x3fc326889d1172)) (q (w 0x1e64403886301f2 0xe1c1c487bd010a 0x44c429801f103a 0x124167404d81ee) (w 0x1254499869f1166 0x207404280f7009a 0x214c3cc880710c6 0x1363de87f30226)))) (q (q (q (w 0x1442e880a902a1 0x15c041807f00da 0x24cc167825d0092 0x1a7c4598611019a) (w 0x1e644038863092a 0x1ef43f9811310a6 0x37c2d54051809a 0x222202bc8290b8a)) (q (w 0x9fc151805701fa 0x11243f982cf059a 0x87a032c76b00a2 0x21ec0f58c070996) (w 0x22e43de84bf1a72 0xaac3ec88730962 0x214c22788430fb2 0x1b622487f30226))) (q (q (w 0xdfc193867d0871 0x49403b808300fe 0x227422588f3114e 0x148c5c940a9926a) (w 0x15c2e2828d0522 0x148c58440579052 0x136c4e58b92819b 0x168a07bc0cd0a7e)) (q (w 0x3dc06f80f98b72 0x20a4036888900ae 0xe14032864d0892 0x1dac028804d003e) (w 0x20a405f854480a3 0x14411380c500ee 0x1dac00f8385009a 0x1dc1bc804e803f))))))) (q (q (q (q (q (q (w 0x1c9c1908227018a 0x1a2c0de83730526 0xbf425888731052 0x10c126841b0832) (w 0x13600f86491062 0x1512027c0a10149 0x185c182805189b2 0xa4c5c98a23009e)) (q (w 0x10640c88373051a 0x1a2c02181130836 0x8bc38082271052 0x192441887f30f7a) (w 0xd420c404f809a 0x1c9c14980358836 0x20a4345804f0642 0x7c32488310086))) (q (q (w 0xb340248674803f 0xbcc326834f059e 0x201c431841b02de 0x20c402187f30f32) (w 0x1dac3de80850c92 0x1a5463f8842809f 0x214c20c816f0796 0x1ef404280430226)) (q (w 0x2f940b0874680af 0xa3453c8b931086 0x21942bb85a714aa 0x1a2c1c2811310a6) (w 0x19402b888880cb 0xee41d985251052 0xe14027822f0e02 0x13440e8085003e)))) (q (q (q (w 0x21943b586491062 0x12d200fc7bd0fe6 0x784299404d839a 0xdcc0ea81ec809f) (w 0x1c9a02bc4190b56 0x10c02b82930642 0x1ef400f88810dbe 0xdaa032ccd11052)) (q (w 0x210c2938075066a 0xfec2bf80a905e2 0x1c0427387d90ed6 0x125424483850892) (w 0x193432a891d0932 0xa3414888e11726 0x106417e805704fe 0x1e6440388650836))) (q (q (w 0x1ef43f9811310a6 0x20a400f88810086 0x19466888730b1a 0xb3c02482cc80cb) (w 0x131c29a40499166 0x15e149805680db 0x214024869f0931 0x201c431876b0642)) (q (w 0x1ef436f87f30f32 0x214c032881d0716 0x20a402b87271102 0x44c021801f19a2) (w 0x44c42987f300c2 0x1860438cea803f 0x226a032c2bb18d5 0x113c21940758466))))) (q (q (q (q (w 0x29609287c28143 0x2a61078215014d 0x190205fc4db0f49 0x91c15040c580ee) (w 0x7ec14f40df83d6 0x5945a940f7840a 0x3fe59e85a281fb 0xf72080c9291981)) (q (w 0x43c3cf411197ba 0x44e21f8b37064e 0x49e0928a4911e1 0x19c424f838506e1) (w 0x54c68a860d0892 0x162462e416f865a 0x148c05f85791726 0x259c29f85ab0b46))) (q (q (w 0x25742c48b92817f 0x6ce613877d18ba 0x2fc26d84bd0a46 0x136c25e81b28397) (w 0x25ec48841b3817e 0x34c02185890eca 0x19c03b825304fa 0x12044a38b811466)) (q (w 0x1684178833906d6 0x89c2e08baf0aee 0x8240e882110476 0x6cc06681a30a86) (w 0x12f405f84d90396 0x6cc0668baf19fa 0x22c1bf40438396 0x17142bb82f106ba)))) (q (q (q (w 0x3c26c84bd0b82 0x33405f823b0086 0x10e0e585430366 0x2ebc021868919a1) (w 0x10e0e581b3019a 0x10a05fc46f0b85 0x2a9c67d40438206 0x29424b87c30d2a)) (q (w 0x1fb43f287330fce 0x3361518b810eaa 0x1f34061858910a5 0x125c41b884d0e7a) (w 0xb2c3268655123a 0x15dc1518b81019a 0xe145f989bb14f2 0xeb41d4839f074a))) (q (q (w 0x14ec07c40c38086 0x315449082ca819b 0xe1406182c1173a 0xeb45c080cd0546) (w 0x26ea061c0430752 0x89c2a080cd99ae 0xea45c08b9d059a 0x33207cc2a3075a)) (q (w 0x1a7c45980f9035a 0xeb45c08385092e 0x212c06640f98752 0xea4061827f01f2) (w 0x16243e940c38086 0x26ec29d8b32819b 0x30c1d289571776 0x1f2a061c68b0086)))))) (q (q (q (q (q (w 0x30a07ccd3b0cd2 0x130465840c38206 0x6cc52a85be8367 0x10e02180c30892) (w 0x30e279835b068d 0x168c2df84d908dd 0x247424a8be90286 0x251c40882cb0caa)) (q (w 0x2c742df82a30892 0x2f9438b873702e2 0x169c26c827f0526 0x311c29188150b46) (w 0x34aa0d9c68b0206 0x10c3f081b30ada 0x72e11c85368367 0x12520e6c40d02a1))) (q (q (w 0x22d40a941d1889e 0x7761cc849683ab 0x7863138183128d 0x19920fdc9e50945) (w 0x2792108c41f0842 0x2f442214215876a 0xfb424f421b887e 0x3ac07686928443)) (q (w 0x210409287d684ab 0x59e0b387e684c7 0x7a14bc231043d 0x176436a42998b12) (w 0x11bc52189c48567 0x54a15ec3a51376 0xb0603c839914ee 0x31aa16fc33f1381)))) (q (q (q (w 0xf408542b38566 0xb8e0be8bcc85c3 0x1292174c0791209 0x23f2185c47d02fe) (w 0x5a436d431181ca 0x8e44528a9e8643 0x84c08c8242868f 0x1d7c0b281668487)) (q (w 0x25ba0b3c1790e36 0x4c20bcc2cd125e 0x2f7c3af43538e5e 0x2c444b48a1086d7) (w 0x296c609885086e3 0x1d944d286fa86ef 0xcb43cf43938fda 0xece5f98c9a874b))) (q (q (w 0x2b7a1dbc58d10b5 0x24d444e8117039a 0x16343268765039b 0x81c1fb8a4487bb) (w 0x4dc3718a590b6a 0x73430086d30272 0x1e343b28859022e 0xaec50f82cd0392)) (q (w 0x115c2c3858d0b16 0x4e62c683dd0fda 0x63e092818f02a5 0xcc20e6c2930b55) (w 0x109c272841105ea 0x11542b586650b62 0xf1c641843908a6 0x18cc33586c5000a))))) (q (q (q (q (w 0x2b4c0e481f70bae 0x19fc3268b23164e 0x182c44e896112a6 0x162c06c8a130c12) (w 0xbd615581250b0e 0x2c9c07b81c90c1d 0x254c32685b11646 0x1e342c38609113a)) (q (w 0xcc6155858d10b2 0x34c13e81d30219 0x169c2b28331114e 0xa7c17a87210526) (w 0x20043c684051066 0x1fb4155812510b2 0x18f20e9c2470b1a 0x95c145824b0c6a))) (q (q (w 0x2c8c59380db0392 0x176c32688a71426 0x162c0e986450c7e 0x16343f681250b0e) (w 0xe1418b866483a7 0x43425485d50066 0x114c22a804b099e 0x320c21c81cd0892)) (q (w 0x374206872104fe 0x34c20780db0816 0x23c44538a131646 0x24ec2ed868f0c9a) (w 0x74c14e86450c7e 0x49442c88010f1a 0x10144198cdf109a 0xce2c687ed0556)))) (q (q (q (w 0x24ec14f82f50539 0x5fc3908a130c12 0x4e415587390066 0x49466f884d0fda) (w 0x1d94400878d080a 0x2a1a019c58d10b2 0x21da025c1310f5e 0xce2c688230066)) (q (w 0x36e1c1835b0701 0x34a438283750edd 0x6f40c88a7a8273 0x74e08a82e88323) (w 0xa2e641854f12dd 0x24ec4b08953053a 0x113c47881250c12 0xb8614982e085d3))) (q (q (w 0x2fe1738577017d 0xbd617383cb166d 0x273a18bc5df05e1 0xf5407743318112) (w 0x56c4b943c787b6 0xf9e118809a87bb 0x1bb21f4c6bb05d9 0x4f4399875502ba)) (q (w 0x101e2b6855c87eb 0x2fa206c2eb1181 0x12ec68240bf85de 0x109e4ba85308843) (w 0x2cc2217c4571a7d 0xbbc17a443785ce 0x10ee25e852a85eb 0x2c5a228c4bd13d9)))))))) (q (q (q (q (q (w 0x255c5dd445397e6 0x1166173867288ab 0x7ba22dc2e711a5 0x241ee41ef831a) (w 0x9c65f9827087bb 0x261a22fc38f16fd 0x12e4047447797e6 0xb0611982c0811f)) (q (w 0x2f2089c46f0225 0xbbc22c40bd8b22 0x11660048aee85df 0x117a170c0e505c1) (w 0x3a402b445f80fa 0x8bc452815280af 0x5fc5fd447980f2 0xdd6117837488f7))) (q (q (w 0x2eba067c13b019d 0xdfa09dc5c306ce 0x23a2252c8991146 0x12d608e84ad8066) (w 0x12ee39080d90725 0xe4a25fc58d0cc5 0x56425644e58b1a 0x13ae13b856089d3)) (q (w 0x13ce07680eb0345 0x10d2284c8951099 0xa3c479450f8d3a 0x76c29f428f8556) (w 0x2dd428b80c30a86 0x76e67c81488187 0x1d4c3b783570ea9 0x4943e345278eba)))) (q (q (q (w 0x3062295c759101e 0x16c0994531824a 0x29fc10b877c8267 0xbb2299c95d1952) (w 0x1fd229dc1590296 0x30c56744838906 0x32a410b8a7e8187 0x15064558728842f)) (q (w 0x1d543b482390dc9 0x1d7a293c5270473 0x21440d454f98da 0x38c060455d8ed2) (w 0x1cc415d87dc8ad7 0x4cc0a6457792f2 0xf84223457980a6 0xaac45f43e1888a))) (q (q (w 0x161e6108a088aff 0x223c0aa8c7709ed 0x1d543768b8100ba 0xe1409888d70ef6) (w 0xe0c1bd80770c2e 0xf641e687f10fd6 0x1f8420d80d3082a 0x16561a08d588b1f)) (q (w 0x1f822dbc3a91191 0x2c122dcc7f10716 0x15dc3e145c1868a 0x14744cc8bae8b8f) (w 0x173e1c587d68a3b 0x158a2eac2570bad 0x110c59d80b5032e 0xf5452f83450832))))) (q (q (q (w 0x33c08645d99a9a 0xb840728293007a 0x12641c48c7c807b 0xaac51640cf892a) (w 0x18cc00281ee8bbf 0x1c24144876c800b 0x7fe18681fe83df 0xbf44dd859b0d99)) (q (w 0x26545b082c8861b 0xb2636e86d91166 0x166e2da89bf053d 0x17865f782930ed9) (w 0x1b945c081eb11c5 0x1d5403b8bc30102 0x9441ec8bea8bcf 0x277455d84a08be7))) (w 0x4f40bb8c350f7e 0x8bc2f389ad02b2 0x2f0c04086e503d6 0x250c76300ee)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(2,2312457168329683110406533138440232),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,16616688727486171559200523809223426057),(12,1188999232510689289),(15,1982578),(16,1080949679992578107),(25,9298140915521963909152),(26,1121514517064646806),(30,616558220048960803032609734791),(33,139104932995279),(35,20771479611373918284407259527203119136),(36,71946493676246668789299004826024402958),(37,581900735537845483117227393159),(38,297137347494716231541116469282),(39,50180425894265383641185104880162127906),(40,1121528812326690992),(42,136355549069409),(43,136905305546905),(48,62871780292669494613074056),(50,96718677764131256539545629),(54,13577312604388663361575),(58,11142342353119804121105),(64,46),(70,1139547611231764658),(71,57491484122092335728539755907505143818),(76,71334740848004539675189385),(77,1080992560945946667),(80,12765709902292852555850),(82,50032074285083),(84,7674696810111240904840),(91,1094502817254269082),(94,8993579105),(95,1139547609620979900),(97,626470506330030860124707995828),(98,43223045924703183296651290),(102,942138),(103,8276094665860160089353458796740640),(107,12986944727088460570656),(109,113813212414094),(111,11585361481450729627674),(121,10470228001),(123,1414190210337841178),(124,10552519480644684996630),(125,8377647825138995449960361045000223),(126,86441406191734919298015257),(127,1121530462063968462),(128,1139543212178546848),(129,16980582581),(130,55616380669045303061651592),(136,8929206032956583952584),(137,42041460298368810253023847579014914062),(140,1121528814205796553),(141,27808651491857247890653213),(142,1753174),(143,122407096840658888262115334),(147,27506087995559712257204238),(151,14631010459),(152,1026944424327389391),(153,119857170497679),(156,623992507273499880329457172502),(157,9335174031760976093372),(158,85771571175457),(159,16644833313),(161,995415378846400712),(171,18136064199188363872485390),(173,936862535235281035),(176,3579078221848289452046),(179,15033630753),(183,557105359801759038414996586510),(186,5301854223),(188,309520072249192106574746091552),(193,123708548259985),(195,34458075608697675058839570),(199,2312459644815663473041492838440974),(200,114363102199975),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,299613830707999702000601530415),(205,9187564032779745624237),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(216,5756068754221672398890),(217,139104932995150),(220,1324114368224616454),(222,11275657350),(224,1360215733547810830),(229,13577312604387119996945),(230,16712007833),(232,12987070831177367224352),(233,146091433479693359695507202065),(234,19647110820264355939172366),(236,7932820613957418115208),(237,76170444013849974603464852),(238,12987016787981905428497),(239,16712106153),(240,1139536065151049873),(244,136905506906325),(246,1080992018103337110),(247,1116976274834137118),(248,10994736881380184383498),(249,11544125578),(250,10551803340134145040398),(253,1026944424797077664),(254,136349777707105),(255,25942769225122153660669548427196984680334556897306),(256,14020088496554242351149),(261,14430150803),(262,129207784521866),(264,123314123386405015691821122),(266,8892357587952935330001),(267,1139547611231649965),(268,15200626076826045120544),(269,990912328638890130),(270,94902890714776554564698127),(272,8412728725739174215880),(284,131951059410974),(287,1012654900665982928595003195398),(288,15101198369),(289,9187415407942648045712),(290,1032515439619671655611281924127),(293,1378164161628233746),(294,14430101639),(297,133052988022930),(298,1080982118203474032),(300,133605361377427),(303,73148055835488382084071558),(304,19940793260981850140194676532354359330),(305,1080983764852793371),(306,517249969341432039186687935647780430217282),(307,1134992876326101023),(312,9298280542513844093128),(313,1441214007528095776),(325,517286689366230118061172669833153459150879),(327,601676641603635984366515249166),(331,11142342363015744405542),(332,1982567),(344,96722920654912784741916704),(345,279807093454649707523289243680),(347,9187564041576040202424),(350,76473450479740094760231119),(352,279807093454505574191325200401),(356,115154648939325402485588016),(367,8670996659618042208395),(368,1121506818402713735),(369,7416298266895443984529),(372,2535585955985303143781221217329166),(374,15033663521),(375,136905507078357),(378,1139531116678127770),(385,968388282986668167),(389,1139534414742790297),(390,72846193315469501341966475),(392,84122774093910),(395,1026938926769209479),(400,10551830369978246414353),(402,7674750867052342616200),(404,1445790178949693500),(407,11585037196439035723823),(408,1085481323139833991),(409,12175328519691929477130),(419,279798327561780294207553093649),(420,8966171583096624423118),(421,8634058129426230091926),(423,12322785372643577421855),(425,76473745650163272652562639),(427,309514329630138468605683433504),(428,14508844018487257410486286),(436,309519165923766780676683456544),(437,1135030266030170142),(440,23879015370789649801011222),(441,1121512318041374870),(442,19646778751849431402987537),(443,1080987069696835665),(457,648574425461284886),(461,117657945956491),(462,76473524262212790373720271),(466,264946674421302465400494309390),(471,34155991763778153507848224),(472,1026944424327389329),(473,1121520016501768337),(475,1876055),(478,8892312527214696603738),(483,8966104024149914738822),(484,1080992561818869790),(487,8412683685344585105555),(494,114363102445707),(496,8929210537655118545042),(499,8855491033430806093867),(500,9335061428024181473313),(501,7583834161),(502,8412728729038178861256),(504,2031845),(505,14020088505352482938909),(506,10470162465),(513,4612203982417885093917),(515,1139547611231699154),(516,29319661219454985995280398),(518,9335147007963584798933),(523,968389382095683719),(528,1139544311757283542),(529,74962367019223544285446278),(531,1053963273782313099),(534,1085496716705276043),(535,37782879876059936313393181),(539,136905305596117),(541,9298244509318241820880),(552,1117025214578426056),(553,1135044011537268957),(554,1139540462124204220),(556,117661636976779),(557,121510465020110),(559,4169432591649756012561),(567,1139536064883155144),(571,9298280542513844166856),(572,19647258389713345988214801),(573,123709756252313),(576,1139536064882999453),(577,136354475212833),(579,133605495578802),(580,12987016787981636993041),(585,64987437370481044064665735),(589,16913465468),(592,40379661602582912081408381867371487262),(594,8744783628215493673102),(597,1121528812594897041),(598,1135026967226802208),(599,1917155),(600,1982691),(601,2312459644815663563120083462258719),(602,138553096585248),(605,45944494267064131764215839),(606,16175112400),(607,80273610948695),(609,11142306355109513519118),(610,1062978718233100426),(619,1621361843598065703),(622,76473745663681218024734920),(623,131957033337000),(624,76171477306278364961136840),(626,648566179124076566),(627,136905574187208),(628,1135026967227408471),(629,1099011913835552919),(632,132505983885488),(633,118209111056522),(634,9298240006262598221958),(636,1053962164874338334),(637,8670987639219748421766),(642,8855419053355559501905),(643,423402998674928286149736914961),(644,15033221153),(645,708169410360348741612343779360),(647,27808651527870649867649038),(648,2515288693821595256373964144181282),(649,7383693401798483610300883088785451),(654,9335174031210683383981),(655,1139544310817661106),(658,1085492868750647441),(659,623994323392437524115029753886),(660,626472924366164552817562976456),(661,119860592492571),(662,1135039063399170220),(664,104576031409769848825667615),(665,626472924476817994562544238760),(669,8265132240304329556001),(670,1085466478122246202),(672,16644243480),(675,8892393620597372199057),(677,911220587444230069240163860512),(679,1008919572671488015),(683,16443531443),(685,6368958896100940945220405467365416),(686,1080977167783157775),(691,4237577169922119083631047376055497164277121058),(692,8929215044004330725581),(693,64987511238522682488291475),(699,138548934615101),(700,544759510679419236475584241803),(702,9335156008563756302517),(703,37782916774043986778521632),(704,74962293200712710368125126),(707,73450914538247790649794758),(711,601711403312809790978793259072),(714,8412701699742826209419),(715,1116978473857425467),(717,37782916774041237999403034),(718,36574175444396339576037408),(719,76473745663674068514472104),(731,1085491219147350155),(732,1080977166776803392),(733,96718677547955175890878481),(734,4612095886679368613917),(736,8966176086146227085451),(739,138548934582330),(740,14351864145614343323654),(741,963884133267914886),(742,14499438098204019736582),(743,1080917242319331386),(744,14315123789751604543522),(745,14942159955973048975366),(746,123616354661143794283773986),(747,15089887040847405711394),(748,1094503916833038551),(749,3514655),(750,3547451),(751,75264192123261402676158496),(752,12416393246),(754,2203913),(756,118210990121095),(757,3350797),(758,3481873),(759,3514641),(760,3547409),(761,133606368010387),(762,14462634676551925514246),(769,3416349),(770,1085496716772851885),(771,1026942225236975816),(776,3547423),(778,10588940040805330313248),(779,14429577351),(780,14499591248083033849922),(781,1072082975572320985181528924174),(782,139104933011640),(783,43221496398194944313212960),(784,14698602643),(786,3186987),(787,123709823328401),(790,3481903),(792,3547439),(793,34458075442046894512341010),(796,648553532928286745),(797,4427745561524495081490),(799,3383611),(803,9335174031211086225629),(804,1982551),(805,80273610948675),(808,1026944424797143240),(811,34155991687204313848217632),(812,14647165200672710262850),(814,14942313105852063088706),(815,80273610948709),(816,80273610948638),(817,80273610948710),(818,15052993570294320398402),(822,3383631),(824,3481935),(829,1085496717645291693),(834,2434136767347830231678982132613144),(836,118211460325511),(837,16712081577),(839,3514715),(841,1080944184179867760),(845,586850375942205011821372760096),(850,277331515939597768003812868140),(851,34156139382775536758947882),(853,133605092925590),(858,1116972981198831736),(861,1139531116342124698),(862,1053922586415644778),(865,297140974714950986839901093940),(867,986405980098650317),(868,15101173963),(869,623994625993192167345644503196),(870,1085485721589465289),(871,11585118278274758623261),(872,134156727959762),(875,10551893412126692392977),(881,14020088509750529499165),(883,76473708761178723988406472),(884,12323393359143632035854),(889,8892357587952934846621),(892,10551947481162623221791),(902,684627416971264024),(919,139104932987093),(924,14362574876),(929,66496823744058005491163275),(935,9298212975316300472413),(936,1589832797848731696),(941,309514329630174494103362068497),(952,1080992017566744744),(953,94904624852840169098043423),(955,80273610948666),(957,80273610948672),(959,927821796849270862),(960,1139543212648317117),(961,1117010367413059752),(963,981864992377716826),(964,1008886590141939808),(965,76473524235186243129000075),(967,133605831188693),(969,16644915306),(971,34156139261156903793066016),(973,73450656238788712510881960),(974,123314123386405014953541657),(975,24181431311140196295327758),(977,1135006073687965820),(979,1058460275534078091),(982,9298276025712023183453),(984,1026944424327372960),(986,32342160285471893740584991),(987,1094492920844198035),(988,1094495670428213395),(989,1058459725644046478),(991,73450656270314461604733078),(992,1711489362825216060),(996,14631002247),(1041,14631485530),(1043,72845418363038630533013646),(1044,2031858),(1045,10552501466254229159968),(1046,15705227370),(1047,14508844000472858901004305),(1049,2031830),(1050,16913186940),(1094,133605361377478),(1096,9664602161),(1097,12322934001327489499206),(1099,16644964464),(1100,113813011112078),(1102,3383583),(1103,2629919),(1104,64684873982270451391561862),(1107,10551947470165694996502),(1108,133605831139475),(1111,94017909022854),(1112,1026944424864284879),(1113,3547457),(1115,1008859099196284955),(1116,3383599),(1118,119853612785691),(1121,1080943082252017745),(1122,1080943081916342302),(1124,114363102224523),(1125,15033376864),(1126,133605831172243),(1127,1058466873409683663),(1130,309519165923712737481087778833),(1131,1026937277300465809),(1132,8412670174545636294795),(1133,111526358554691710335696904),(1135,37783101309046414865981457),(1136,11806425149669892284448),(1139,2031674),(1140,712762),(1141,104580717454789893650120730),(1143,1753209),(1144,10551947470165694996494),(1146,11142315338119512449038),(1148,123154966519841),(1149,14630723674),(1151,118211527385238),(1152,118211795427475),(1153,8892357580805304279174),(1154,14508844018487257410519054),(1157,309514328670813196232205615135),(1158,14508844000472858901004302),(1159,1139547611231568050),(1160,19647258394216945615552526),(1161,626466576730762747728709083290),(1163,132506252337312),(1164,136905574195401),(1165,86441553765684210439553055),(1166,3514721),(1168,1445708812874547232),(1169,12766115255396441219098),(1170,19647258394225192422604814),(1171,1860030631871299598),(1172,132506252288160),(1173,31738103154494604124217358),(1174,1292586425543950368),(1176,37783211921949165393018909),(1177,29319845722916825407553568),(1178,3383643),(1180,2842939),(1181,3416379),(1182,106390084321065885076029457),(1184,1134987379708313724),(1185,29319845736439718850330655),(1186,1139536065151492256),(1187,1139536065151606984),(1188,19647258394225192691089440),(1190,1013426478417297472),(1193,3416445),(1194,14315123807345938333762),(1196,16644751390),(1197,1085487920612253835),(1198,1139547611231699122),(1199,657601420891791393),(1200,3416411),(1201,1139547611097473208),(1202,968388282987126926),(1203,139104933011688),(1205,8966104026352964985036),(1206,7859263322892843270280),(1208,111610095067270),(1209,936862535235272838),(1210,990912328639307915),(1211,27808651491857247890653210),(1213,85768752603197),(1215,932325396946477102),(1216,19647110820264355939139598),(1218,995415928602190022),(1224,10469818395),(1225,16711983288),(1226,3481969),(1228,129206173802669),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1232,101716705247376),(1233,37783211921949166198521888),(1234,2398346971400487747601),(1235,68917073721255861844885649),(1236,2089335797133173826439968242941962),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,101167016362023),(1241,132506252443855),(1243,19647258443765338347929626),(1244,136347495784491),(1245,1085492868750647503),(1249,1139543212648317098),(1250,1139544862318485724),(1251,9335079442422691348680),(1252,3481963),(1254,3416427),(1255,1085481323139809415),(1256,1058466323049865370),(1258,131951059542065),(1259,1080943079768596527),(1261,16712106089),(1262,118211393167510),(1263,1094495120404332698),(1265,8412683688093565944007),(1266,1026944424931451080),(1267,123709756711120),(1268,702630265642000443),(1269,133605092409491),(1271,968389382498336903),(1272,58828167438379),(1274,118211594543305),(1277,1085491219147604166),(1278,1085492869623087313),(1279,15101173920),(1280,13577312604388663763017),(1281,133605361377430),(1282,23879015370781403396653070),(1283,8855121781696299016225),(1288,12322780866295170981919),(1290,27808651491856696322809878),(1291,18136064199188913963876366),(1292,1292566082363932698),(1293,11584848044703789326362),(1296,13356005721448725102666),(1300,29319698112917294823981070),(1302,75264192123261402676166688),(1303,12765709902292852490266),(1304,936862535235461264),(1305,114363102093451),(1306,29319845736440270149648410),(1307,1139539913509298381),(1308,1094495120404373705),(1309,16309215379),(1312,98967590600762),(1313,1103511116020621519),(1315,9298244509316563935374),(1316,1292583126337929242),(1317,123615100291544634567647238),(1320,309517654397557380915957006361),(1323,1121529913046376658),(1324,114859759342597481028821024),(1326,123617277192009961460531234),(1327,14430126215),(1328,114363102478471),(1329,968389382498762887),(1330,4612172457219889520669),(1331,1085491219147604103),(1332,118211594535112),(1334,309519165813032273038830600224),(1336,136905506963637),(1338,130306826453197),(1342,1058460275534569670),(1343,1139547611231781084),(1344,623997044324487280414646984908),(1346,9003105606939157643476),(1347,71032804631084653700833480),(1349,136905506832565),(1352,9298276039463033012434),(1353,29319845686895725909377038),(1354,1085497266528428203),(1355,14430126259),(1356,123708950945937),(1358,120960977616923),(1361,8412701696994047139994),(1362,1032515441575152628765896966170),(1364,1121529913046425813),(1365,1094498419207758029),(1366,1878069771875614780),(1371,1002758937318736161087940681743),(1372,37781330205425513064038426),(1373,1026944424931295389),(1374,1026944424058880157),(1375,4612208486017445355549),(1377,1292568831210225696),(1378,19647258430245742634549270),(1379,8892357580805170086086),(1381,1089990971021189321),(1383,76473450479738995181469900),(1385,11806208973589042167833),(1386,1445724207648178236),(1388,11806713413031996907552),(1389,14429634643),(1390,940931153109499728499986358304),(1391,12765709898993713274909),(1392,1139543212648267957),(1393,1062978719844114637),(1394,122105197422654854925770786),(1396,309514329630138468605683425297),(1398,1089990971021230278),(1401,623997044324487271618285527244),(1402,1139544311555875029),(1403,14430027929),(1404,139104530219189),(1405,1094492921246892232),(1406,1085496717980950733),(1407,120960977551507),(1408,1121528812259319953),(1409,13023964301730452537376),(1411,1013430876330262673),(1413,9335137998014275797193),(1414,29319845686869884500394006),(1416,10551893420373096783894),(1417,1089990971021205705),(1418,1026942225773822109),(1420,1135044011537342665),(1424,8043483056850581823504),(1425,11806479192865622130720),(1426,10551947455322220896270),(1427,11806479192865622065184),(1430,16712097973),(1432,1121528263443390664),(1434,16644685902),(1436,11621863147636018077725),(1437,98416425255046),(1438,128107534762190),(1439,8412701700842472407194),(1440,1094498968963571890),(1444,67707557569739948162424879),(1445,8412701699742960402574),(1446,76473745663678469782593736),(1450,16712106137),(1451,34458075464564892649193490),(1454,9187568547372878684306),(1455,114363101986891),(1457,72543814313632103021019278),(1458,118211594559689),(1462,113808983597131),(1463,1139543212648317100),(1464,8412728729037641613469),(1465,128107467563142),(1467,712768),(1468,1753152),(1469,16107880560),(1470,113259361722383),(1472,15033565217),(1473,1753118),(1474,1914091971288039472),(1475,113260167282715),(1476,131951865233435),(1478,12322934001327489499150),(1479,136905573703833),(1480,113253993013263),(1482,10470252679),(1484,133055739748507),(1485,98967590600734),(1487,995415378779332754),(1488,7416311777694326096007),(1489,139104932503705),(1492,9335137998015148032176),(1495,1139547611231781052),(1496,2957607),(1499,9298172442926029996188),(1502,990912328102027403),(1503,64078972100324597892792456),(1504,117660160565278),(1505,932325396946477086),(1506,12987016787981905813536),(1507,76473745663672971553325268),(1508,13577348635934797389872),(1511,942110),(1513,1085492869623152852),(1514,1982494),(1517,1139539912234213546),(1519,1135026959375114270),(1520,119860391796882),(1521,1058466322915647630),(1523,16443400371),(1526,15101296721),(1528,1121514518809747640),(1529,2040037),(1530,36271648864107700828045351),(1533,123709756276893),(1534,12987016787981637378080),(1535,1121528814205788361),(1536,37783211921949165929889821),(1537,68009493840745369252798522),(1538,8670996655768945770638),(1540,9298086833846011830353),(1546,76473450448206100000374941),(1547,1058463574068936843),(1549,13355924648408021327914),(1554,1139543211641249949),(1555,124806650757288),(1558,1099011914909573335),(1559,133605361377415),(1560,136903225057464),(1561,1657454962584387632),(1562,118207633670168),(1563,1445717610041507888),(1564,136904432885932),(1566,1094495120404078731),(1569,2292167328366708793777896890294289),(1572,981870484633411611),(1575,1139547611231748280),(1577,14430126103),(1579,85768014356507),(1581,225322920576877649162462814222),(1582,98967590600806),(1583,23878683284360327426474001),(1586,80273610948723),(1587,1094502817254269129),(1588,1094495120404390089),(1589,11806425149670160719904),(1591,2398328957001978265617),(1592,131951059410991),(1593,15033327712),(1594,86441553675605619815735313),(1597,1585388571379499040),(1600,2031680),(1601,12765561280206010277919),(1603,8892389113150192607367),(1605,1085496716705767594),(1606,1085496717511073962),(1607,123708950970513),(1608,1026944420837302417),(1609,1445740694684819470),(1611,282280555386464868729791021074),(1612,1013430327044595917),(1614,309514329630138465305336471574),(1615,10588994084000590200861),(1616,16912449623),(1617,9664389136),(1618,11584825526706189361181),(1619,27808651527885493341773846),(1620,1139547611231649980),(1622,1067478470845169864),(1625,684603224963620951),(1626,122406174417886809864421391),(1627,1139544311153205436),(1629,940910601039015841510602686524),(1631,15033172055),(1637,1059696320886729280101571313679),(1638,2031646),(1639,136905506857144),(1640,1982678),(1642,76472675437228434505547921),(1645,66196547657538609962229900),(1646,264946673867810079443064709137),(1647,37782510941182860168790047),(1648,136355146301483),(1649,37783396411922195417628704),(1651,166029410197518),(1652,9335174031210683146397),(1654,702640713217089569),(1655,136905506594969),(1657,7859141725703172726934),(1659,515043810768819082324989821067),(1667,113253590360079),(1668,15704416362),(1669,10551974491763392094230),(1670,981883686357368922),(1671,942144),(1672,16107069552),(1675,74961075593972016821092472),(1677,86445796863591736867545110),(1678,1135026961186545691),(1680,86446239531406310368337942),(1681,124808999395466),(1682,8117553796212875042955),(1684,1135035757279698987),(1685,16242032718),(1686,16912449651),(1687,86446239810629487265308694),(1688,134706416214162),(1690,12322888955985366671374),(1691,111527207249060129654824974),(1692,1058470171944542346),(1696,16644784218),(1697,16912449657),(1702,1094495670428688586),(1704,1058466873409659027),(1707,1058463574068961419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc55d8c3513b9 0x179e3728763027a 0x1db42d9808d0edd 0x18dc125819904b6) (w 0xa7c12380b1000e 0x6c31f89530536 0x26b44a4864d0c9e 0x1d5c0f5822f059a)) (q (w 0x2043b385490e9a 0x112402286e50bce 0x1cb45af85bc800f 0x251c55d875d0ede) (w 0x1d9c0f5876313ca 0x46c396408d8ea6 0x1d7425383270302 0xb9c17e896b06fa))) (q (q (w 0x7ac5e1808d05ca 0x11243a987670be6 0x1982046c0810756 0x2343d383031476) (w 0x13dc003408d8756 0x2aec178857706ce 0x1d541ee82fd128e 0x22bc3b181310ea6)) (q (w 0x934330805f1786 0xd744f140079476 0x1d8c098837f0702 0x333421b80068237) (w 0x1d4c2bb84a0800f 0x6663b385f30eaa 0x1c66684370235 0x92e6008754800f)))) (q (q (q (w 0x129c13f856502b2 0x1cb466685ab0b46 0x11a43b78c6918ce 0x1c000846713ca) (w 0x1e5c184490ec6 0x4f60ac8c8f0279 0x61212dc91707d9 0x2e0c2f08001011a)) (q (w 0x1dbc4f287550576 0x1d8c55d872d128e 0x19ec5cd408d97aa 0x15bc2b884db05e2) (w 0x1d8c04685a70b56 0x24c43aa408d97aa 0x159422484f1044e 0x2aec396876f0b4e))) (q (q (w 0x1e3c1788159128e 0x1d8c0468bd5095e 0x9fc2b2824a886f 0x40cc811a8497) (w 0x1e3c21b824b150a 0x11240ac808d095e 0x1cb44a3876f13ca 0x2365ea87631576)) (q (w 0x1d8c046825b1705 0x2365ea8007199a 0x46e39f815f0fd5 0x46c3b14199811a) (w 0x92e14c883c8237 0x96e086826f020d 0x1f2c08b8c570e61 0x15b40ef41179892))))) (q (q (q (q (w 0x9be2c5811c83bf 0xd1a21bc58d0e41 0x77c2cf434782d2 0x125c0ff84948943) (w 0x193434a82cd0596 0xaa4304889d0c06 0x15c64ef800083ff 0x1422dec5491631)) (q (w 0x26ea028c2f11376 0x166426b41e983d2 0xc5446d85388b33 0x131c02643158626) (w 0x2fcc136859e8bc3 0x9b6654861d03be 0x32da2f3c16908f1 0xb0c654447f88fe))) (q (q (w 0x1f0a161caf9042e 0x2c94304895307e6 0x112439987e50eaa 0x26cc55e89e702b2) (w 0x145417884a70fee 0x1fac27b84fd0a2e 0xfce1d4837f00ee 0xf3c0f985171529)) (q (w 0xfcc2db819301d6 0x64e3f583a914ce 0xb4014841b16f1 0x16de0c189e487e7) (w 0x277c02f86210ef5 0x17de5bb87e307e6 0x16c3bd80b51405 0x2ddc3f183f30bee)))) (q (q (q (w 0x17e6075877a8bef 0x1dec1ec841907e6 0x2cc465645fb87e6 0xde42c287f5093e) (w 0x1fb43f581930b1e 0xbf42c7419386da 0x64e1b681930d9a 0x1f943f880a50581)) (q (w 0x163e37680810bee 0x15bc20c84eb0b4d 0x17fe17885fd879a 0x322c3668c810fd6) (w 0x64c3f38b810b1e 0x22bc02f84f709fa 0x64e3aa83f30116 0x64e0c980870bf5))) (q (q (w 0x2b3a136c21704d9 0xec21f9c51515c6 0x1c8437d81831662 0x14bc42d817102e6) (w 0x5ce042876482e3 0x193444e899102a5 0x5643a0887700ca 0x16aa2c7c765094e)) (q (w 0x151428c80971342 0x2bcc26c8bff17c6 0x4c4253858f10e2 0xda443845fb90b6) (w 0x21dc5f1886f148e 0x180c03b85fa8c07 0x112409884a702b2 0x216c23289e508c6)))))) (q (q (q (q (q (w 0x1d0423388770576 0x5cc2c745fb88d2 0x19419485a282e7 0x11240b98171063e) (w 0x1d0423388770576 0x27942fd881708d2 0x564516406590b6 0x194438892909b2)) (q (w 0x279443b87410576 0x112442d846708d2 0x2e5458a88ce80cb 0x5c61738c0507a2) (w 0x1220b9c1250871 0x216415dc22f00f2 0xc7e37d88010f1a 0xca637f80790ed1))) (q (q (w 0x298209dc56d0275 0x1874129458f86ba 0xb122fdc00b1746 0x23e429d80390152) (w 0xd843e484b502b2 0x17ec5bc8a61066a 0x394149827d049e 0x180e5c084b48153)) (q (w 0x328455c8a6d0135 0x15642d288e9099e 0x180c59f843f021e 0x17ec4c98081023a) (w 0x2e041c280e504fa 0x15665bc89d50526 0x7cc2d281a70ee1 0x156410684f70aae)))) (q (q (q (w 0xe841ad89bb06ca 0x264c13e80090152 0xbac172829301ca 0xd8429d84b48153) (w 0xb9426f839f14c2 0x9ac13485a50f92 0x2a412985690352 0x39413e85fb0016)) (q (w 0x110c27440a98526 0xbc4191803d021a 0xdcc13582530ade 0x2c05485ab0b4e) (w 0x9f42fd8993023a 0x163a01ec29301ca 0x50408640a986c6 0xbc4246832305c2))) (q (q (w 0x169c1ff829301ca 0x17ec01e80a90b56 0xa4c072827d1326 0x2a61db811c807b) (w 0x30c42d3840105e1 0x36c054810b8216 0xac14980e50322 0xf401280310376)) (q (w 0x1f4c0238876807b 0x2a64008859109a 0x4745bd882d0b1a 0x16fc4ca8c328283) (w 0x313c224860d099e 0xcc4a188a70ada 0xe4a0d4c6491046 0x2f8c0b882ab11ae))))) (q (q (q (q (w 0x6a430e814110ee 0x2de4297823110b6 0x123c040858d0c92 0x42a0d4c11d01b2) (w 0xc4012819101b6 0x39413e802b0376 0x122a012c2931326 0x129c24f817f06ba)) (q (w 0x101c52b813114c2 0x942ab8be71a62 0x2c14985a71326 0x47427484a6804b) (w 0x15bc2b684c10262 0xac02586d08057 0x12b2018c00b07be 0x127c0ac818508fa))) (q (q (w 0x4c40188089094e 0x1582018c11d004a 0x299c4d9860704ea 0xc417384e70b4e) (w 0x227c453402b8056 0x36413f80319646 0x108441d87a302ca 0x1f4438f89930ec6)) (q (w 0xac0d781ab035a 0x334408e8b79004a 0x11ec3904025849a 0xdd40e980d90e72) (w 0x6c2015c58d02d2 0x1bec3138a9912f6 0x7ac11880650056 0x2dec41687d30102)))) (q (q (q (w 0xae08e858d1706 0x2de40128a61067e 0xb40b8404b849a 0xac42d8587150e) (w 0x12c1d186490b1a 0x934012811d16f2 0x32642318af28057 0x321c1d489b30086)) (q (w 0x9612680250056 0x268413e861d16b9 0xcc41218a310052 0x14417f84d9139e) (w 0x12f40058af305e2 0xae530833f0d8e 0x4740158aa90c91 0xae530833f095e))) (q (q (w 0x59c01580430969 0xae1268025007a 0x1a7c459899f1945 0x4745bc802b075a) (w 0x93401e81670102 0x109421b402d804a 0xe1465f802d0932 0xf40b3811d0056)) (q (w 0x1922016c025049a 0x26ec016827f199e 0xac126811d17e6 0x1a7c18f87648057) (w 0xb601588c30932 0x93408e803d1965 0xb6016804b804a 0xb42c6824d0239))))))) (q (q (q (q (q (q (w 0x1461268cd0805b 0x5040e88be31045 0xe14224821710ee 0x12c48e8499092a) (w 0x23842c6865518ba 0xac0128b7b023a 0xa44146802d0112 0x12e126827f00a2)) (q (w 0x1c843e981a90ec9 0xf45bd811d0b1a 0x2240158025049a 0xa62015c02d0096) (w 0x1634412402d87aa 0x94015884d049a 0x9345bc402b8102 0x93401e402b8056))) (q (q (w 0x96012802b02ce 0x1312015c9bb0b01 0x3b44f7403d9332 0xd0c46484f68097) (w 0x2e405a89d080a3 0x128c0cc89a68113 0xfd40ac8183094e 0x3a405ac2ed01e6)) (q (w 0x904176410b81e6 0x64617683f50756 0xce403788c900cd 0x7ea033c0871466) (w 0x160c3a4406f8306 0x1da446a87548307 0xe1424f83768333 0xcdc30281f28353)))) (q (q (q (w 0x2bea0d5c39f1916 0x2bea0d8c9fd076a 0x2d9453441f385ce 0x83646a86e083f7) (w 0x192c35e80470ef5 0x85e4a086930cbe 0x125a121c4eb0b51 0x604648426b8ea2)) (q (w 0x128c10a84a685c3 0xbfe2e685e2842b 0x2a4a16fc2df1a71 0x111c22183270892) (w 0x1a5463d843e863f 0x54c3cf889d064e 0x5a18fc31f021e 0x296415c80ab0246))) (q (q (w 0xb340aa8153012a 0x18442f88953133e 0x125c34f86971166 0x5e03c822f089e) (w 0x1e72091c3550a21 0x3b42fc423f847e 0xcc62c287288647 0x16c432985931709)) (q (w 0x2f4c1e681fa86ab 0x1c321aec9b3093e 0xc321b0c7b7061a 0xd7414c430d85ce) (w 0x2c421b2c7210e3e 0x1c5c3878713193e 0x1c1c50180d302b2 0x9fc384800108d2))))) (q (q (q (q (w 0x136458c89290b56 0x1cac38f836507da 0xd8458c43658a82 0x6121bbc71f05ce) (w 0x1b2c364837f012e 0x26cc55d891705e2 0xea434483770ca2 0x25e2a0871f06ca)) (q (w 0x10642d38277090d 0x26cc04b83f907fe 0x1c8414c854106ca 0x43448360812f) (w 0x251c2338475093a 0x1c7c04b810106ba 0x40614c8720812f 0x11f45f64097812e))) (q (q (w 0xaa416387070a72 0xa6638980970e4a 0x5a4370871f05c1 0xd8638980f30e12) (w 0x2c4438c80d31405 0x112464143659236 0xeac20c83c3093e 0x31d445386e101a6)) (q (w 0xd8438887090e32 0x5421bbc935113a 0x28e406989e5153a 0x22741bb83d51406) (w 0xd8408087090e3e 0xa64268872886ef 0xb3c395827f0c3a 0x193435b8b2718d6)))) (q (q (q (w 0x1c44389823106ee 0x25c392810106c2 0x16aa14cc0810e42 0xec4106437784ee) (w 0x202106c72b070a 0x227414c871706ca 0x4041b087110e12 0x9b4106849e86cb)) (q (w 0x25c392871f05de 0xd8408087110e26 0x1b82106c7210662 0x1cac1d882ab068e) (w 0x1504177826d093e 0x1c8c2ec8719024a 0x25c392871f041a 0x40438887090e26))) (q (q (w 0x982106c2990e2e 0x45409b856707ee 0x15dc5938b230b66 0x119c234872b0e0e) (w 0x11241f680010612 0x18043698299041a 0x15241b083650c9a 0x1c5438587110202)) (q (w 0x25c392871f0e3a 0xd5204bc7090e26 0x1b5a080c2cd0592 0x255203dc07b0dd2) (w 0x7a09bc44b089a 0x2d0400f413b8276 0x916122801e841b 0x110a0aec15d03a5)))))) (q (q (q (q (q (w 0x28640fa41d388ce 0xa661d4837e84c3 0x2792164c563003d 0x7a198c00118ce) (w 0x27ac00f4355921e 0xd960858b7886c3 0x323c03780010c4d 0xed608589588747)) (q (w 0x12a45e08ccf0761 0x56400383b50746 0x57c1d18738876b 0xfd408d8159076a) (w 0x9021dac2ed01e6 0x9061fa82ed0776 0x9041da83a316f1 0x3cc1fa811b02b2))) (q (q (w 0x5dc0cc411b85da 0x1d543b786e50ea6 0x59437041998e12 0x5a438442418dca) (w 0xa720bbc24102ee 0x3492120c1250556 0x7a1d1c341162a 0x152412943b587aa)) (q (w 0x93e127801e84a7 0x7a1dbc575003d 0x158400f43d58abe 0xfde2aa801e87db) (w 0x7a1f1c54907c5 0x15cc00f44018ada 0xf361e6801e8843 0x7a1e8c3d1003d)))) (q (q (q (w 0x15241f243d387a6 0xf6e1ed801e87cb 0x7a1ecc3d9003d 0x94400f44258ade) (w 0x10de4ef801e84a3 0x7a226c5490961 0x29fc00f44639522 0x11ee545801e88eb)) (q (w 0x7a206c40d003d 0x1524576448b9556 0x12b657a801e893b 0x7a258c78f003d) (w 0x152458944bd911a 0x13a6542801e8983 0x7a275ca3b003d 0x28e400f4511965a))) (q (q (w 0x15062a48aca8a77 0x9c22aac7b9003d 0x152422942718a92 0x155e2a48b9888a7) (w 0x7a2acc95d003d 0x30b400f455f985e 0x158e3c5801e8ac3 0x7a2b3cbaf003d)) (q (w 0x30f400f4569989e 0x15be5a6801e8adb 0x7a05bc0b7003d 0x32a400f45739406) (w 0x161e30e801e8aeb 0x7a2c7ca71003d 0x15244144593954a 0x16a62a48d2a8b4b))))) (q (q (q (q (w 0x7a177c2ef003d 0x233400f45b19152 0x147e28f801e8b67 0x7a211c423003d) (w 0x152412f45bf8f7e 0x96612c801e84bf 0x7a000c001003d 0x353400f43498692)) (q (w 0x17e6674801e8bc7 0x7a23bc54908ed 0x152408845fb8f36 0x18065e3801e8223) (w 0x7a203c407003d 0x191c00f460392ce 0x137626e801e8c17 0x7a1e3c3c7003d))) (q (q (w 0x15241f0460f94ae 0x1e003801e87c3 0x7a28ec51d003d 0x128400f459f8b3e) (w 0x17662ec801e8943 0x7a2b8c571003d 0x152412545338a66 0x77e0ef801e8497)) (q (w 0x7a2a4c5c1003d 0x17cc00f41e983d2 0xa3e147801e8b83 0x7a23fc47f003d) (w 0x6c400f45f38bee 0x90e121801e8363 0x7a136c26d003d 0x1aac00f45f78bfa)))) (q (q (q (w 0xe761ce801e8bfb 0x7a161c2c3003d 0x5c400f41f383e6 0x64e0c9801e82e3) (w 0x7a1aec35d003d 0x17fc00f4487890e 0xcc6198801e8bff 0x7a08dc11b003d)) (q (w 0x16dc313401f99de 0x8601087d68b6f 0x1d543e187730fdd 0x2ce436746138fca) (w 0x170c290857c8c3b 0x1cca0d7c1af0b8a 0x10be3f787e1085e 0xfb2290c4af0b1d))) (q (q (w 0x83c16240bb8176 0xb165b884a2841f 0x15f611384fd0afd 0x1ee44e866d00f5) (w 0xd74314c4690001 0xee61dc85468c6b 0x1204612454789b2 0x6b629181ad0a8e)) (q (w 0x30da0e9c1d307d1 0x24621f4cc6b0462 0x15be28a856f0802 0x1fda31bc7ad10a9) (w 0x2b722bbc57713d2 0x1906459863d8da6 0x2f121f8cbf307e1 0xe640e546438892)))))))) (q (q (q (q (q (q (q (w 0x7861f881e08397 0x21c1ccc95f0f11 0x112413546479702 0x149c301826d099e) (w 0xf345638769118a 0x17c209802d0b12 0x5ec040822f0cc2 0x1db43b287550dca)) (q (w 0xfc401480b9017a 0xc3400340299706 0x4c41f8849f011a 0x2e0c05c824d0cc2) (w 0x5ee3b2858907e2 0x7be13f85a703dd 0x160c32b89db0ed9 0xeac0bb823903de))) (q (q (w 0x26cc3b4849f070a 0x5ec1e683fb07f2 0x5ee5c180e90eaa 0x7be5c18bcf0799) (w 0xfc418688d9158d 0x161c13b85588473 0xfc446b815a84ef 0x154257827682b7)) (q (w 0x56c462819904ef 0xd041a183e30ece 0x8e4074817b0ebe 0x2e4126866103de) (w 0xe0a0adcb830826 0x56c0bd875f0052 0xdf2014cb830826 0xa40bdc08711ae)))) (q (q (q (w 0x104c33081ef02b6 0xfc405c8b83049a 0x25041188b268053 0x1ddc563859f04aa) (w 0x161432683cd0d6a 0x5940aa889d0b12 0x13cc0d2870d0cc6 0x21c4bf81a10ef6)) (q (w 0x2e4069838300ee 0x56e1f880e9049a 0x189429a84ff03e1 0x1f3c3e985d1098e) (w 0x30ca0ccc18b164e 0x4e443b84f7098e 0x13f41c285368273 0x23d43c984f706f6))) (q (q (w 0x66409c858711ce 0x97402281c303f2 0x22c486835904fe 0x275c4708c6b115e) (w 0x1934306862d132a 0x4e603b8155113a 0x64c64e82771a51 0xd643f387e50f86)) (q (w 0xe1409881670272 0x1dc074824d01a6 0x22441bd83f1158e 0x161c44241398102) (w 0x260444b82ab04fe 0x1fc450387d71222 0x1dc07480d30272 0xfc4563808118e2))))) (q (q (q (q (w 0x56c12680e9078e 0x7ac68441398052 0x11342c487d305be 0x70e1ac819987e2) (w 0xfc40ac87b11701 0x31c409c849d0386 0x56c0698ac70102 0x4e61f880770052)) (q (w 0x21144a28adf1115 0x5342d381850e92 0x24444c082a304fe 0x18244b080e90786) (w 0xfc4069802902aa 0x14c2c185890fda 0xff41fd83f900b6 0x1dc014815b0796))) (q (q (w 0x1cca0e1c139079a 0x5863f287e702c2 0x260413f82b70b49 0x6241e0814702c2) (w 0xf3407483850386 0xff41fc805b00a6 0x4e417382eb0796 0x1dc01480d302b6)) (q (w 0xfd20e1c37b07e2 0x125a0f7c159028e 0x5845a4822f1642 0xdec0c48385028e) (w 0x2274638869513f6 0x2040f781550386 0x3a4069805b00a6 0xf2c03b802902b6)))) (q (q (q (w 0x22c09c83f907fa 0xe0c014815b049a 0x22e0928a4880a7 0x4e637a86eb1a42) (w 0x5619380150682 0x34242c488f50fa5 0x14e42a585e082b7 0xbc44dd83090136)) (q (w 0x6341c2815b079a 0x49c3c3415b87e2 0x56c1a1833f0eee 0xc9c1e18375105e) (w 0x18b44ca8c6f04ba 0x24c101889d0c9a 0x1e4190860d0bda 0x544d2822f070a))) (q (q (w 0x49c3e140158786 0x1bb41a080790fca 0xc9c1e180150ef6 0x5dc31c8096802b) (w 0x36c1c080151702 0xa412680e900a6 0x229a00ac0d30172 0x54040408b8116)) (q (w 0x56029824d12e2 0x25e3f2808b0f85 0x1f4a06dc4a702cd 0x34c2c4883d0116) (w 0x235c0b383cd0786 0x3a401483810756 0xd0400a8087064e 0x1e1a00ac3f100a6)))))) (q (q (q (q (q (w 0x5943bb808b005a 0x543bd870d0cc6 0x9340748053064e 0xa405c83c301a6) (w 0x3bc0128832802b 0xc42016c0150172 0x2e401680e5097e 0xdf41d38b3e805b)) (q (w 0x4ac5fd86471702 0x56400483410322 0x18c1c1405387e2 0x191c5c0806b028e) (w 0x39608d81590012 0x51e02c8063028d 0xff40ac84a301c9 0x14c5cf83df07ca))) (q (q (w 0x1cec0f58a1a80a7 0x10e43f2883f0f96 0x45c304893b12c2 0x269404b40e581f2) (w 0x5340be82a30272 0x18c04080e5028e 0x34c193834300b2 0xa41cd80530786)) (q (w 0xb41ef83fd173e 0xe0a029c0b9002a 0xa8c2724059810e 0x47402c83830af2) (w 0x25ec1c940598102 0x21c031c58d0fda 0x20204bc0810706 0x16404b406380c6)))) (q (q (q (w 0xf7c1fe811d00a6 0x5401680d3173e 0xfc40bd40538172 0xf7202cc34100c6) (w 0x165441982931862 0xe6c06983d100b2 0xb40298015023a 0x5408e858b07e2)) (q (w 0x1f4c15b82b0802b 0xfc436388770fda 0x193441982930b0e 0xde40aa889d0b1a) (w 0x2d2c08e8077010e 0xb61f8843d0682 0xc6418e80611701 0x5640c8859508d2))) (q (q (w 0x1112016c3f1005a 0x162c1a0802d08b2 0x3bc01480d3023a 0x5420980b9005e) (w 0xb60be87428053 0xc1a029c9d50599 0xbc01483df05ce 0xa600a84130172)) (q (w 0xbc0778b730399 0x1e0c05c80150826 0xa40d081a3034a 0x2e400a8413005e) (w 0xa62bb85c6802b 0xbe0ac814705d9 0x202cc40109cd 0x136c2d5406387c6))))) (q (q (q (q (w 0x2e61f882f0812f 0x251a072c3f11205 0xfc423740ef87e2 0x4c61f8813081f3) (w 0x4a09cc3f113f9 0xfc4008401387e2 0x361f8800c8023 0x14a20a3c3f11501)) (q (w 0xfc458a414d87e2 0x5861f88abc82b7 0x2cfa0b2c3f10901 0xfc45a5417b87e2) (w 0x6261f889c682fb 0x2f4a0c6c3f10761 0xfc44dd41a187e2 0x6961f886068347))) (q (q (w 0x2dc20e1c3f10ac5 0xfc455141ef87e2 0x7e61f886e683e3 0x16fa101c3f1158d) (w 0xfc41e7423987e2 0xac61f8891284ef 0x149215bc3f11575 0xfc42fd42f187e2)) (q (w 0x44e1f881128613 0x235a110c3f10441 0xfc415e431187e2 0xc861f88352857b) (w 0xc5a1a9c3f10949 0xfc4250431787e2 0xdd61f8865086b3 0x30521bcc3f10a65)))) (q (q (q (w 0xfc4648438387e2 0xe9e1f885948737 0x30120f4c3f103d1 0xfc417043b187e2) (w 0x30e1f880c285c3 0x22c2015c3f10055 0xfc40d843c787e2 0xe761f8839c8363)) (q (w 0x5c216fc3f105bd 0xfc410a417187e2 0xf3e1f885b6842b 0xcc21aec3f106b9) (w 0xfc42ff433187e2 0x1be1f8806e87bb 0x1bca1efc3f11751 0xfc41d143e387e2))) (q (q (w 0xc361f8830c8747 0x18d2162c3f10589 0xfc42b743e587e2 0x1a7c15d87ee87e3) (w 0x200c222844903ba 0x7760b5885d0f22 0x24c0a9813500d1 0x88a034c5ef0bb6)) (q (w 0x1a8c034862f0b32 0x140433286190bd6 0x14dc29c84b70a06 0x4d6119831507de) (w 0x7405582ff0031 0x5540a980950316 0x18442f8861b0446 0x125c09a86c10c62))))))) (q (q (q (q (q (q (w 0x6e209ac2330912 0x7142e98623098e 0x14e40c5801d0156 0x88c0aa8153012a) (w 0x18c430885f1132a 0x8cc09a869f0d32 0x1a42f28036803b 0x14e410381cf01ea)) (q (w 0x55424484970a6e 0x247435b8093012a 0x18bc45c85ef0bb6 0x179403440378466) (w 0x122424b80f50032 0x662ed891d02aa 0x1f7c2ce84c717e9 0xb6416d86bf0a72))) (q (q (w 0x6404a406985ba 0x1d40f380690bde 0xc16c80370446 0xe119801d05b6) (w 0x6616a82d302e5 0x7616a82d30141 0xde20c80d31619 0x5b4377839b0ffd)) (q (w 0x1f7c3ab811b02d2 0x14ec0c4406982b2 0x26da049c3b5067e 0x1f1439a81eb0552) (w 0x1f7c087812b0236 0x11d440540959006 0x2ae2c288088143 0x2fc207ac5851001)))) (q (q (q (w 0x122c20c83dd04f2 0x16343fd4135876a 0x20040558801026a 0x536235814c826b) (w 0x20020b9c3d10c1d 0x1cd20c5c7fb0b1a 0x15243ab87c51a16 0x1ffc20c864b01a6)) (q (w 0x71631083b5026a 0x202a0e7c55f0315 0x200c2578a21080e 0x62c1da82d7038a) (w 0x19bc4e686750c22 0xb4c09a87ff1126 0x7160e782d1100a 0x7140e7c0f51011))) (q (q (w 0x11241c28036838b 0x79e275864a806f 0x1d5c0b680371466 0x233c4e88a63021e) (w 0x4d43ff87df067e 0x7143fc818b076a 0x1ea41188094840f 0x12c3258341086e)) (q (w 0x7143fc82070b82 0x1f7c402818b076a 0x28cc01b8756812b 0xe9c21b8ced021e) (w 0xc344ad834112ea 0x25409a87ff0fbe 0xdc43d44037876a 0x1d5c0b6857301a6))))) (q (q (q (q (w 0x1ffc3ef82d305a2 0xde01b87f9026a 0x13ac01b855f0c95 0x144461340378316) (w 0x204ac6050d16 0x1614404826d0086 0x4d60c58801006e 0x1f7c0b68add0f89)) (q (w 0x1b4c34888b3089e 0xdc3fe801d126a 0x202c07a88090eae 0x190200ec7ff026a) (w 0x245c348893502b2 0xd7422480010866 0x1ff43ef82d505a6 0x202c00e818b006e))) (q (q (w 0x20043e280ab026a 0x1d5c0348126803b 0x2d8c57480a08157 0x4c418887ff0dde) (w 0x1f7c1bf8353070a 0x1f1400e80370ffa 0x1dc05540a18ff2 0xdc3fe82d505a6)) (q (w 0x34c04540ab8f8a 0xf3420c875700d2 0x1ff43e282d505a6 0xd0c0f34069806e) (w 0x1fe401280ab0142 0x1d5a034c18b00d2 0x13b4356868f0032 0xb4c034880303d6)))) (q (q (q (w 0xdc3fe87c505ae 0x127a034c1cf0f52 0x20042c687fb0002 0x224c1b787ff070a) (w 0xb4400c868d0ce2 0x1f1401b87fd05a6 0x74402806906da 0x162440040198eae)) (q (w 0xde1548ca4803b 0x306a00cc01d0031 0x19c44e48a110992 0x1f9a00ec32d0d1a) (w 0x4942178a2f07ca 0x101c64040698eaa 0x12bc0f580690fee 0x10c427188eb0786))) (q (q (w 0x127a034c755024a 0x1f9c376808b831a 0x7cc3fb8a2f11be 0xf0c3f88c81080e) (w 0x2de4475800100d2 0xdb43aa8125003a 0x138c25787ed0862 0x7619681eb1a1e)) (q (w 0x150a034c00104d9 0x5b43fb40a185e2 0x3d61e580b88157 0x542093c3ad0605) (w 0x58c3aa41359432 0x58e0bb87130dda 0x4d20bbc8c50a4d 0x2adc0a8418b824a)))))) (q (q (q (q (q (w 0x2b820e2c01902aa 0x10941f641cf87e6 0x30e0e780c283cf 0x47410685b10329) (w 0x9620e7c58d0b12 0x156a103cb7b1a22 0x177416682cb0392 0x248459142d19166)) (q (w 0x5fc16242d3889e 0xcb42898c1a82ff 0xb5e61c858685ab 0x197216cc0190cb1) (w 0x6433242db8032 0xbfe00c85c885bb 0x99218ac0190b99 0x6436142658032))) (q (q (w 0x47e00c811e86df 0x26a21f2c0191495 0x6435243ef8032 0x11e00c804687e7) (w 0x1221fcc0191969 0x643ce40498032 0x3ee00c80fa87fb 0x842209c0190d09)) (q (w 0x6406742118032 0x7fe00c81fe819f 0xaea00bc019002d 0x6409b42bb8032) (w 0x6600c823e826f 0x128a031c063173d 0x5ac160423f87c6 0xce019811c82d7)))) (q (q (q (w 0x6c2160c3a90641 0x1e400141b18752 0x1bb43f787550fce 0xc861da84588007) (w 0x45415484791945 0x2e0c08e873911d2 0xf8e08e811b16ee 0x177c43b442f8102)) (q (w 0x474474858d1066 0x17cc004820316e6 0x10bc23484730c8e 0x3c004895b02fa) (w 0x112422383d1086e 0x2de2101c341088a 0x33da219c341086e 0x23e40b386470622))) (q (q (w 0x56408d83a708d2 0x5f221cc00f0012 0x504040417d8682 0x1dc42d188328283) (w 0x13dc1fb852d034e 0x5f402e814105be 0x10e4101843708e6 0x111422383d10866)) (q (w 0x10ba0a0c2e50682 0x5040bec17d010e 0x213a0a0c341086e 0xda40e086fd03ba) (w 0x193404d8d291172 0x21c4ea8053135a 0xd04222844900ee 0xc1c1be40538102))))) (q (q (q (q (w 0xa41b3805100a6 0x70c0bd83a70172 0x80c21b80090282 0x111c1e884330872) (w 0x5f2029c341088a 0x111421b805308d2 0xd0444c40538682 0x1f520a0c05300b6)) (q (w 0x1f0c3eb87dd06d2 0x86c1b18a3282f7 0x14c0958321001e 0x12bc54b8c1682fb) (w 0x5f405c84b1090e 0x4ac10d814100b6 0x14e0298321001e 0x1d9c37e84790fdd))) (q (q (w 0x5f62c580528283 0x69e1a086cd074d 0x1d944c885e70101 0x1bec43b82ab034e) (w 0x4742c487d30fda 0x5f64ad805302fa 0x1f9c37b84790ebd 0x7060cc89b6834f)) (q (w 0x43c02987550ea6 0x11e40e086ea8387 0x31c40e1810f00a6 0x21dc1188ab88383) (w 0x162468881990fa6 0x2040be8053021e 0x70e0c880531a1e 0xbb41fa806f01e5)))) (q (q (q (w 0x6644d6406f82b2 0x6640ae41dd80a6 0x7743e186ed0e66 0x2046388bcf00a6) (w 0x5f40298077010e 0x11e20aec02900de 0x162437d87651322 0x14c04080291a1e)) (q (w 0x3c1f0406f80de 0x15463941998682 0xc441e584411662 0x66444c837f0756) (w 0x5f402983410012 0x1be03781c302ba 0xdea0aec9f50745 0xe9c17e817d91fe))) (q (q (w 0x9bc1a0815d002a 0x5f2037c06f00a6 0xbd400a80f90562 0x3c1f08447088a) (w 0x57603780530682 0x3e62ab89f501f1 0xa8c0e080030fe1 0x68c188813108aa)) (q (w 0x28cc44c8353070a 0x10fc00a83cb016a 0x11422682df01f2 0x20403780530682) (w 0x9bc0ae805b0256 0x354427d400380a6 0x2bfc00181970006 0x16e2c6811c80a7))))))))) (q (q (q (q (q (q (q (q (w 0x1be42b80ab0edd 0x215a055c3b50885 0x1fdc133816d05c2 0x5a43fb40b58ede) (w 0x2d63b780b50e0a 0xe7c28b80510355 0x34dc495853881f3 0x7240fb8b5682bb)) (q (w 0xabc07b85b482d3 0x180c0ef81ec81ef 0x5f64f887ee82db 0x23c20ccc38b063d) (w 0x1320d5c44f125a 0xb3c5fe825d0626 0x1363268695059a 0x6be15f8165035d))) (q (q (w 0x238209bc395026d 0x80448841c184fe 0x193452c8a5d033e 0x5543048953113a) (w 0xa341488d0c8387 0x29605287e483bb 0x96a0efc3150be9 0x10620f6c0e70072)) (q (w 0x2e820fbcbbf12da 0xcf40f8420181ce 0x2ee1ec80ba83e3 0x58a101c4af08c5) (w 0xc04192425b85c2 0x1cc03880b9001a 0x1c630b809e801b 0xada039c1590925)))) (q (q (q (w 0x1cc5c084a90bd2 0xec038407382b2 0x59c0b184a9056e 0x36a01dc15900e6) (w 0x514100407182b2 0x32039c4a9056e 0x7b408681070196 0x39c0398b810072)) (q (w 0x360ac803b00e2 0xfd4073803903ed 0x2c0ac800d01e6 0xe612d80f2801b) (w 0x8e01380230835 0x11a415b8063082d 0x2c06581310946 0xe40738107001a))) (q (q (w 0x39c0fb802302b2 0x8c00581590072 0x161414984828017 0x39c086850902ce) (w 0x2c0ac81670046 0xf5c09484408017 0x345de8398801b 0x1422011c2ed0016)) (q (w 0x4ac2b880278b12 0xbb400583990006 0xb8c0ad40398046 0x8c01c80e3018e) (w 0x8e5c082ed02ce 0xf5c09481d30169 0x3a4086403985da 0x44020809d03ae))))) (q (q (q (q (w 0x3240658cd50172 0xbc095805f067a 0x1bc1cc847300d6 0x59c00581590072) (w 0xbe0118b8105da 0xb40a580c9041d 0xc644c2802d80d6 0x2e4020809f013a)) (q (w 0x1ac02f833d19b6 0x2e04176816702b2 0x1040ec40398b5a 0x9a40ed403b82b6) (w 0xf5c2b5803b0292 0x56401c8399018e 0x2e0417681670016 0x4a41cc40398b5a))) (q (q (w 0x8c01780390256 0x128a011c00b05da 0xbe011846902b2 0xbc07983cf07e9) (w 0xc441bf40238046 0x426082b6805f 0x42a01cc2c50946 0x56401c403b85c2)) (q (w 0xe601d83f50046 0xee18c800b0609 0xec01c8af702cd 0xc4407485fc8073) (w 0x162401c8b8102ce 0xf340f3403b8a12 0x58c0bf83f480bf 0xe601c803b0756)))) (q (q (q (w 0x277417e80150829 0x60a031c2b70077 0xadc08d836502be 0x564254803b011a) (w 0x4fa037c13f0072 0x1bc2d280010952 0x1be01c802302b2 0x4441384df0399)) (q (w 0x21c030803f0082 0x2e04176816702b2 0x1ce071836080e3 0x400f80710732) (w 0x56425381670016 0x12ac14a8012813b 0x38c06389010212 0x51c2bd8b8e816b))) (q (q (w 0xe643d3807100ce 0x59423b8b01016a 0x2e04176800b0a82 0x2740ac84a702ce) (w 0x764074825e80e3 0x27403881430082 0x59c5c082ed0016 0x9a038c159094e)) (q (w 0x9e01c8159094e 0x84c06580990171 0xb4008814f17c2 0x28c01f8041041e) (w 0xe64323806b00c2 0x2e04176816702b2 0x27c099802c8023 0x106c182831d014e)))))) (q (q (q (q (q (w 0xe64008806b01d2 0x9c136801f00e6 0xbb4011800b00e2 0xe425381671702) (w 0x2e2005c06f02b2 0x47c572401185fa 0x8e15382cc803f 0x20da013cb0303a1)) (q (w 0x2ae442b402d916e 0x81c3494039805a 0x1862c68508807f 0x1ae3f2891b0fc1) (w 0x1be11283e70445 0x222a038c4490b25 0x147a039c7f5051e 0x26ba04cc3cd152e))) (q (q (w 0x13429c409d81a6 0x63c040404d8716 0xe1c22e8496813f 0x175c1fe80ce8147) (w 0x33a053c0a30502 0x1adc02640b58032 0x1312011c64d0046 0xcfc28a82bd0c0a)) (q (w 0xaac23c404d8006 0x32e37888210193 0x207c43e80851355 0x110c0f880f481b7) (w 0x29c59140e38256 0x33e10880ce81cf 0x124410882db0385 0x150a07ac40b083e)))) (q (q (q (w 0x11240ff410786be 0x1d145c4821b03ea 0xe2c3ca8861040e 0x26da084c085063e) (w 0x65c106410b8462 0x11cc2aa8427032a 0x36c3ed410d876a 0x5fc583816281b7)) (q (w 0x93405e413382b2 0x254c1458240827f 0x1934327863f126a 0x81409141438556) (w 0xa1c1638bc90a72 0x1c2c39084d10506 0x48e14487250e3a 0x51627e8ad50595))) (q (q (w 0x239c0a4c1251a81 0x11cc05588328297 0x454087888b0e92 0x21dc35d8990829f) (w 0x43c4778585076a 0x16940a588e7029e 0x15cc07680bc8297 0x17141fb8780817b)) (q (w 0x2e20a7c515138a 0x1c0a0afc31112ca 0xa8c228847905e2 0x27142e28b0b0842) (w 0x5960408515029e 0x338406d84cb1835 0x273431681650f26 0x448d86090c1a))))) (q (q (q (q (w 0x2044228875103e 0x108c0d18a3281b7 0x13ac126809903fa 0xac17e81f882ff) (w 0xae25784ad0346 0x5fc42a803b01dd 0x20cc06d802b02ca 0x8c4042815c81b7)) (q (w 0x20440f888302cb 0x207c44188750716 0xb842cb8c6a82ff 0x310c44e87030c9a) (w 0x220c43a82311236 0x5fc42a8081103e 0x15612680548307 0x165c23f847d078d))) (q (q (w 0x63e04085e70546 0x3041f683b701a1 0x9441ec80eb0a3e 0xc0c3d3812f0d6a) (w 0x1c0c0f083ab05c2 0x60c02a8855031e 0x1d22060c0db108a 0x129c38182a90302)) (q (w 0x33841ce8cdd136e 0x20411880c110fa 0x21140c1805510aa 0x222c41980db1106) (w 0x156473814b0b4a 0x105401e800901c9 0x108422880b906b6 0x53c4e285c51616)))) (q (q (q (w 0x20f2004c0010a2a 0x161459a87930966 0x30400488328183 0xc3405c40098102) (w 0x13ac12680990846 0x1bea015c02b01f2 0x266426872103c2 0x1694004802b1065)) (q (w 0xe2c185884c8013 0x152c2cb8123070a 0x16141188c6b11c2 0x193459a8081112e) (w 0x138c306889d132a 0x54c0ba8b348057 0x304040402b8056 0x239c02a80090056))) (q (q (w 0x23ba060c5a50296 0x34c13b40d1827e 0x1dc56286630f76 0x7542cb83030f4e) (w 0x1bec14482e10756 0x2134477818f0132 0x225c04082310b0a 0x26dc0c0859681b7)) (q (w 0x33740f584a70df6 0x8c406d8793073a 0x20f4068884d0102 0x242d28585112e) (w 0x3040a588e700aa 0x1142004c0551a86 0x44a02ac5151616 0x1565858055070a))))))) (q (q (q (q (q (q (w 0x12bc3c980df0419 0x54c304893b00aa 0x20cc59a83b5010a 0x65410640558102) (w 0x16cc00183b50096 0x13425788330183 0x119c2ec404d80aa 0xac0bf885480ab)) (q (w 0x2412015c83300aa 0x2046708231010a 0x1d0452f810c80ab 0x83412383b5006e) (w 0x34c2b94037895e 0x19142ed80d182a2 0xac02a8585006e 0x20cc0268897166a))) (q (q (w 0x65c69183608057 0xac001804b0182 0x652015c833076a 0x126a01bc2c9084e) (w 0x52c2d288e70056 0x11242ec40098012 0x5d4039402b978a 0x21142d6835d10aa)) (q (w 0x12025c36d0002 0x31ac12b8235046e 0x24ec3268241164e 0x229c09a8609113a) (w 0x1609282ab0062 0xc644e864d04e5 0xaac02588830df2 0x16943ed88450012)))) (q (q (q (w 0x91c03889b28097 0x24ec122824110aa 0x49415588a70c12 0x2c9c0568168809b) (w 0x1934120829f1646 0xaac304889d1276 0x13ac68b4055824a 0x7f434b8497070a)) (q (w 0x16b442a8637048a 0x69420c4071908a 0xbf403889b30532 0x54c03b824d0836) (w 0x219c02680d300aa 0x1f6c42281250556 0xcdc13b84f4809b 0x8e4039c37f0686))) (q (q (w 0x54c03b824d00e2 0x220c00280d300aa 0x138c025881f009a 0x211409288670b4a) (w 0x242d687db0556 0x242d687db0066 0x239c09288fa8097 0xaac67188ca809b)) (q (w 0xd7406dc8fb00e3 0x37e473836d0002 0x21444b861502a5 0x239c15580df0102) (w 0x1694004804b009a 0x10b4275842281bf 0x161459a86fb024e 0xaac026808108f2))))) (q (q (q (q (w 0x93403940e591ce 0x15411c815300ee 0x2cd442c800501a6 0x16b427188970b0a) (w 0x239c07280db11f6 0x12c004804d01be 0xa62025c8330b4a 0x7f442a404d89c2)) (q (w 0x1ad41a58a33009a 0x207c2e083ad024e 0x225c0a9891b00ee 0x8c406980550e06) (w 0x20455c813508f2 0x16b443388451372 0x1d02039c7930556 0xd1c53286fb05c2))) (q (q (w 0x41ae889709fe 0x20f4155836d065a 0x1dc04f40db8b0a 0xea42c082fd009a) (w 0xfac080404d907a 0x2cd4026889709fe 0x161441e807101b6 0xaac2d6879300e6)) (q (w 0x12c00488e70292 0x80a025c8330b4a 0x1d2435a846d068a 0x21340318628809b) (w 0x13405e85851322 0x15cc21b80ab01da 0x20cc08783b504b2 0x12c2d285ad022a)))) (q (q (q (w 0x1762026c00911ce 0xfb425785650f82 0x254c14e8247041a 0x342038c3b51276) (w 0x20cc15580710c12 0x242d288e7009a 0x258449140098096 0x54a025c44f0c12)) (q (w 0x116c246404d83fe 0x15b42a4821b191a 0x2852007c3b5001e 0x1ce2278c9d16da) (w 0x290c2e580bb0ef5 0xec419f800302e2 0xdb45f1894d0be6 0x11a4399409f8be6))) (q (q (w 0x2ee08781150886 0x20ca004c0091901 0x2600480bd8016 0x3463188ce70091) (w 0x193a06dc5cf0f8d 0x154416a40df848a 0x3964b089cd0a62 0x1ac407286090df1)) (q (w 0x21643da844b05b2 0xe2429785891a12 0x5d43cf40e5870e 0x3940928d09065a) (w 0x16b406180cd0b52 0x5d42d440e5889a 0x33469682ab05d2 0x112413640e581ca)))))) (q (q (q (q (q (w 0x47447480eb9286 0x1444520410180d2 0x1bac255810d8d16 0x12d40f987c7071a) (w 0xbec00f41138202 0x341c1a7804902a6 0x18443e387750f9e 0x19b44a98a590102)) (q (w 0x1a7c34a86971166 0x113c3e98113092e 0x1e8a00fc1010fba 0x3024255868b0a22) (w 0x2b4c572404983e6 0xbdc20982db0446 0xd3c514844b099a 0x1a5406b8049092e))) (q (q (w 0x227431686710c9a 0x204042891b0c1a 0x4942c8858d096a 0x1e8443588771042) (w 0x2b6c64140d78202 0x332c453868f01a6 0xa3c12280810c12 0x47422782ab024a)) (q (w 0x39400f80d719be 0x35e125801f8012 0xf72072c0691045 0x150c2a2851709b2) (w 0x2494127809c8203 0x40411383bd1222 0xe3437a84ab03ba 0x2760408085070a)))) (q (q (q (w 0x34449286751a69 0xbc437a4113810a 0x44c113822f0202 0x20e441e81f3013a) (w 0x39442382ab101e 0x39425a80810f96 0x4561b98418813b 0x3a404bc0970069)) (q (w 0x9fc05387190247 0x2d2093c8390f0a 0x4840db81df07ca 0x34bc0a989ab015a) (w 0x242c326889d1172 0x1a7c05181271646 0x26b4115822905a2 0x1014040808503d6))) (q (q (w 0x203c41c8785107a 0x1f2c07288470556 0x2406b809d107e 0x35c07284b5003e) (w 0x8a00fc009003e 0x1624688878d0462 0x1644040891b113a 0x7c00485a9019a)) (q (w 0x8c40ae409d8496 0x28e3eb87c71a0e 0x2d63e980db0102 0x8a06bc26d1109) (w 0x35c1c5823102ba 0x2274147862d19ce 0x164448d80850c1a 0xaac06f8b2681af))))) (q (q (q (q (w 0x8c4136882101b7 0x404080d71036 0x9b466f883481af 0x35c08e89430892) (w 0x27400f8009016a 0x21040b28080813b 0x27441e8505101e 0xbc4080401f803e)) (q (w 0xaac59381a7044e 0x4740f9806910ae 0x142c44e858d0c9a 0x1f340048c730102) (w 0x7c0168811109a 0x1542858080813b 0x41368857000a 0x21442c4858d023a))) (q (q (w 0x1f3400484e3013a 0x20dc4088849109a 0x1540c54005803e 0xaac040850b03d6) (w 0x21243e6806910ae 0x16c42788371022 0x14639884d0012 0x8241ef4005803e)) (q (w 0x7e3c089c316de 0x1e343a089910099 0x11cc2c4804d90b2 0x2fc1c140558892) (w 0x9f2034c2a312f6 0x198c14880ed0376 0x6b4071825318ba 0x2644130409d835e)))) (q (q (q (w 0x317c37d809d0e82 0x7ac2c4808500d2 0x204226801f1a12 0x25ec62f86fa80d3) (w 0x31742918c250772 0x1a426c868b0206 0x2042c48d0903d6 0x188402a844d003e)) (q (w 0x240408085019a 0xf2c534401f84de 0x134230874080ab 0x11141af80a080d3) (w 0x285c08780b902b6 0x317c4d686fb044e 0x21dc0f582ab00d2 0x2e457e85891a12))) (q (q (w 0x21422685bd00aa 0x7c06680090102 0x33c43b401f800a 0x7c137405590b2) (w 0x1124239804c803f 0x4841a88332809b 0x23d45c6866b178a 0x19b407d869f02a6)) (q (w 0x8c068889d1172 0x1e3404080850462 0x16442c48d1110b2 0x7c06684310012) (w 0xdda00fc5a9000a 0x29a2011c573016e 0x16bc27e810d0a8e 0x11242af8036813b)))))))) (q (q (q (q (q (q (w 0x54c3048953013a 0x15943ee8023021e 0x12bc2b084070592 0xe34375853d0202) (w 0x66418f87d7070a 0x16c1da84eb08f6 0x3fa01bc0850fa6 0x12f204ec3b50802)) (q (w 0xc9c069837105e6 0x2d61da84470ae6 0xe140808ad90091 0xa841558d288093) (w 0x12bc1648247053a 0x1261da809d0092 0xbcc2f183271421 0x2de18b841d08e2))) (q (q (w 0x424095803f04aa 0x24ec338864d0092 0x54c304860d113a 0x66418f80b5021e) (w 0xdc04283b503e6 0xde414885688093 0xb0c26e82bf09b2 0x1342e184af0692)) (q (w 0x3172026c40107e2 0x2fe2a284ab047a 0x1634236815b09b2 0x175402a40cf870a) (w 0x1a540f281c9053a 0x55c56289111276 0x54c2078609113a 0x110c193810f140a)))) (q (q (q (w 0x216423d80cf087e 0xe3437d83870f1a 0xaac2c680850812 0x4642be8544819f) (w 0x35e224815b09b2 0x46405f84ef0b1d 0x111419d80b909b2 0x37420840bf81ae)) (q (w 0x1a7c02a83e505f2 0x8a407a82d10d02 0x21bc0f589ad0456 0x1e3442c810f017e) (w 0x1bec1c48387070a 0x16340428409071a 0x8ac2ea40bf8556 0xb34165805503ca))) (q (q (w 0x193434a829d053e 0x54c304889d1276 0x33c1e183d1017e 0x13441a82ab00d2) (w 0x1e341c5838716f6 0x2142c6840910b2 0x204024811d006e 0xde002801f0012)) (q (w 0x8343bf800f095d 0x13ac2b9802301da 0x40440c4049813a 0xa7c16681eb044e) (w 0x182444e893b0c9a 0x314c0a8404d8f8e 0x1bc4178804d00ab 0xaac024810f08f2))))) (q (q (q (q (w 0x1f1c04e80811042 0x32ea024c3b503e6 0x1dfc304854912a6 0x34c076844902aa) (w 0x43c5c385730156 0x1340188152809b 0x1f1c41082ab1036 0x11c2a488188063)) (q (w 0x15cc07680810efe 0x13ac3e38813170e 0x152026c09d1042 0x1340408ccb0bb6) (w 0x27441082ab0062 0xed427580491036 0x205c02d87c70012 0x7e002801f006e))) (q (q (w 0x27402d403198e6 0x89c080884e806f 0x193414f8b2703d6 0x182444e82f11276) (w 0x2d40878153034e 0xaac2a7881103e6 0x2134040803710ae 0x1f3400480050062)) (q (w 0x7c426805b003e 0x2d46498c6a806f 0x215c15580810a9e 0x214440887cd013a) (w 0xc4426803700b6 0x160028009003e 0x2afc22b854d0c39 0xc621285a6803f)))) (q (q (q (w 0xde00a8b3b0591 0xec20c83cd0171 0xdbc0ce83f28093 0x1f7449e87d6809b) (w 0x130a02ac7cb0dd6 0x1f622f823300fa 0x128c10a8bb70119 0x136421d40ab847e)) (q (w 0x2fe1d48375093e 0x2e2067c00b0239 0x100c00f40dd89b2 0x37e27e81ca803f) (w 0x2071c3bb0df5 0x2e2072c26d013a 0x4ca076c5410e5e 0x18f207ac15903de))) (q (q (w 0x16aa07dc63f0c9a 0x99206ec03101ba 0x1dc039410187e6 0x3bc24f4109851e) (w 0x43607a836481df 0x105208cc2e70299 0x622008c1190022 0x4600882e5066a)) (q (w 0x13f448e864308e9 0x46663582b30caa 0xa8c2ba869b0acd 0x1d7c3b487590232) (w 0x27fc1df41198eaa 0x1b1c0a341219862 0x3332093c1730346 0x540b6412f8012)))))) (q (q (q (q (q (w 0x4d60a18b268267 0x3ba09fc58b019d 0x3be13785410582 0x2e20a4c62104dd) (w 0x79a0a5c5bd0416 0x3ec14f414d87a6 0x3b4137414f889e 0x113416f812f146e)) (q (w 0x21dc227813482ab 0x34442c48231107a 0x31cc040844d05be 0x3346878155179e) (w 0x12142fc8358826b 0x232401e415584da 0xcdc1b1851b0276 0x9b42fb815517b6))) (q (q (w 0x163408e8093007b 0x24e3e9812f0206 0x9400186210eed 0x133c121413b825e) (w 0xf34135841902ab 0xdfc05c8385084a 0x1520abc12f1132 0x1dc04380d10d3e)) (q (w 0x1f0c3eb82310f9e 0x5c37540558102 0xdfc0ab83850742 0x1f3c3ba834300aa) (w 0x2043e187d70462 0x1563ee87cb089e 0x4ec02a84eb0eed 0x1f34049858d023a)))) (q (q (q (w 0x4bc01287d30ea6 0x147416b4055826a 0x24e09782df067e 0x213201ec03d025d) (w 0x2e0c411858d01d6 0x40c049803d023a 0xf602a8135025e 0xdfc0f1810b0be5)) (q (w 0x123453a836309ee 0x274408781290052 0x13d412883db029a 0xc19f8053007e) (w 0x3ae09780250102 0x1eec081c5fd02bd 0x34c0258c750dda 0x1f94019819300e6))) (q (q (w 0x1d543f387f7014a 0x554081404b8102 0xf0421283cd14da 0x22641bf80b9070a) (w 0x1ce0408231025e 0x21c27b80df0de9 0x194c4ca807300ba 0x8c41a18847164e)) (q (w 0x22641ee40df8102 0x13f40b5410b825e 0x17404384f70e0a 0x4941a180810216) (w 0x9427584f501be 0x37c06d812f01d6 0x9427584f501d6 0x1760408231025e))))) (q (q (q (w 0xaac0398087034d 0xd0c02e802d10ae 0x12c01984eb09ea 0x9402a80eb0102) (w 0x17609a803d025e 0x34c03b81030651 0x22144208109051e 0x12c019805d10a2)) (q (w 0x15409a80eb0102 0x2f0c039405d807a 0x1da43af81770ede 0x13ac27a834300ba) (w 0x12c019812f004a 0xf402a813501d6 0x1c1428384f680bb 0xcdc17587bb06a6))) (w 0xe7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,14698537099),(2,1008919570590990367),(3,1080987620459036702),(4,2031647),(5,1761313),(6,8117553798961654112403),(7,5111763978251813530238224314753138),(8,626472924366164547869425156303),(9,98967590600851),(10,14161666199),(11,170157800778035604002375252347094693044241),(12,16617317561419300461217300369379508230),(14,3948013102774939508783),(15,563013181447299101),(16,131951865233469),(17,9187464955235264577650),(18,16711803015),(19,309514329630174497402702463008),(20,16912711741),(21,7139990078500473355283763900833824),(22,1008926169741123611),(23,954876934013198478),(24,136903493353586),(25,1135026967226572832),(26,1121514517064646806),(27,8338860649461973041266),(28,41875225666746941717083905890684502047),(29,14430101705),(30,9335133494415252381728),(31,1080984316354281584),(33,139104932995279),(35,2535581007247792759326507889188896),(36,968387733029568626),(37,5111749119646574686707080384438304),(38,2434178864865911650498078105501768),(39,50180425894265383641185104880162127906),(40,1062978718636040331),(41,8670960626971927199878),(42,8855495624452211163168),(43,136905305546905),(44,1139547611030159474),(45,1753191),(46,8855495624452212359200),(47,1121514519010885746),(48,15033098273),(49,1013431426623332509),(50,75263934301259756441444399),(51,936862535705043083),(52,3164365414010669292494253109534734),(53,708167596528753335715554918431),(54,13577312604388663361575),(55,91282754871937933362118670),(56,1032508189385294014537903071258),(57,2810213794837696834505054093336808043493720095),(58,11142342353119804121105),(61,124829523335493560442282001),(62,11142342383908612857873),(64,46),(68,1058466322848080019),(69,123709823811729),(70,123709890822174),(71,57491484122092335728539755907505143818),(73,1139539913039536242),(74,75264524660124915091456114),(75,1121528812796313750),(76,1139466787260399632),(77,1080992560945946667),(78,9335174018015201706098),(79,8670983144970063331392),(80,1085497266796888209),(81,72543149699350865264459823),(82,119851062648859),(83,3925101312742167678799194081404364583195639833),(84,623989483815176179680884940832),(85,1135039612349317150),(90,542282722651911475217882677279),(91,3724522571235339584268319479018938555523522591),(92,14228750536),(93,68010157973018285940400155),(94,2031649),(95,76171514199766513521221839),(96,1017933926739075186),(97,9335137998015014060238),(98,43223045924703183296651290),(100,309504657042841293923350167569),(101,41874860400153510006591727773377880090),(102,942138),(103,704545),(104,1072086299564922611997035716622),(107,41377109976755680324017817020023660576),(110,1121528812058116210),(113,1085491219281002512),(114,1139547609352487026),(115,32156604310669429878189600942421055399524454105113),(117,5111761502371734959473270295322656),(118,626472924366092488075827052659),(119,9335174021313937924211),(121,10470228001),(122,123708950945825),(123,114859537981668596111482906),(124,132506923425997),(125,95212095336201290183565344),(126,86441406191734919298015257),(127,1121530462063968462),(128,34712057846538332364166607396868133299494366806060),(130,55616380669045303061651592),(131,1085481873164558512),(134,123708950183969),(136,8043735295270669844595),(137,17115838884785441999624115487615746079),(138,1121514517064630422),(139,119857236664347),(140,5132066196407250982662525256204318),(141,10469916705),(142,1753174),(143,14942272545964605792262),(144,616566683415272453403711897744),(145,1121528812796313753),(147,5111783787106199792153437606109298),(151,248),(152,123709286916303),(153,76473745650156124887441522),(154,8855495624452211630112),(155,117269973917192983598030929),(156,132506252378321),(158,1013423726081351713),(159,942113),(160,70727473587163584075661338),(161,6510963002542203947807878729392159),(162,71633467020638500919115808),(163,76171514199766512648708300),(164,14698045555),(165,76171514199756066750881907),(167,41374756910193836085040972300086935578),(174,34155954793723862473629710),(176,123709018407069),(177,10201727009),(178,34155954793723863614480415),(179,15033630753),(182,9335174029560073338994),(183,557105359801759038414996586510),(187,76171182054740908705054750),(188,309520072249192106574746091552),(189,623994323982499126950670753824),(190,128647155802155),(195,34458075608697675058839570),(198,123709286916241),(200,13892812833),(202,98416089710726),(203,124804368777350),(204,542281209981927381692559122446),(205,9187564032779745624237),(207,14905419600110310195234),(208,132506252443860),(209,132505379938511),(211,67705158993091014865190938),(212,1080984870673580113),(213,309514329630138465305336471566),(216,1085491219684532338),(217,139104932995150),(220,1324114368224616454),(222,11275657350),(224,11806749435231946006560),(226,1002817873374779577945752330262),(231,1017933921571094631),(232,12987070831177367224352),(234,19647110820264355939172366),(244,9187564036628103684210),(249,118211795861618),(250,10551803340134145040398),(253,118211594559694),(262,1017933926738837618),(266,132506252435616),(267,41875550224929795667250472380984057888),(268,15200626076826045120544),(270,94902890714776554564698127),(272,1013428127618678984),(287,132506251952285),(290,1032479775902164654429017956383),(296,12013690994),(305,1080983764852793371),(306,63140865398124028221031242144504447048),(309,34155991763780352531103776),(310,139104932823154),(311,1753203),(312,9298280541412453318771),(315,968387733029568659),(327,309519467786282299260091490318),(331,11142342363015744405542),(332,1085491219147604110),(349,1072086299564918101250582765585),(352,1139547610023600335),(356,124258908258418),(361,309514329630138468605683499040),(366,1837523629186318408),(367,129207784661199),(368,15100780689),(372,2535585955985303143781221217329166),(374,15033663521),(375,136905305530482),(383,1751918947952836614),(388,8043744285425212391538),(390,1085485721589457035),(392,116562259992721),(401,118207634554944),(404,1080943082922696719),(407,11585037196439035723823),(408,8597196169775274377330),(419,34155069282443883503108113),(425,1067469673812541582),(426,1139547609016713330),(427,309514329630138468605683433504),(430,1085491220020125810),(437,1135030266030170142),(439,36272091640008665385730100),(442,123709756670152),(457,648574425461284886),(460,1008886590141939745),(461,123705796829329),(466,264946674421302465400494309390),(471,34155991763778153507848224),(473,1121520016501768337),(474,120410953375858),(483,123709823811791),(484,1080992561818869790),(487,123709756219537),(490,134155586650226),(493,120410684416114),(494,1121514518407086194),(497,963856091828863023),(500,34156139369243294849949728),(503,255045873156951779398740230154),(508,14942074387581001416719),(510,15052993577442018426905),(512,139104933027954),(515,1139547610090717298),(516,29319661219454985995280398),(518,9335133493865563725938),(550,1859699),(553,1135044010866090099),(571,9298280541413057298547),(572,19647258389713345988214801),(590,981902930495455347),(597,1121528812594897041),(599,1917155),(602,138553096585248),(605,45944494267064131764215839),(606,120410953269362),(619,1621361843598065703),(627,136905574187208),(628,9003029041347177382002),(629,14429610098),(632,132505983885488),(634,9298240006262598221958),(636,1053962164874338334),(644,15033221153),(647,27808651527870649867649038),(648,16711590002),(656,136904902615154),(661,119860592492571),(672,981902930159935603),(675,9187564045973415370897),(684,1139547610090455154),(685,6368958896100940945220405467365416),(686,1080977167783157775),(687,120410952753266),(697,120410952876146),(698,1139547609687883890),(703,37782916774043986778521632),(707,139104932528242),(717,37782916774041237999403034),(718,36574175444396339576037408),(722,2031731),(724,13825368142),(729,124259511984242),(732,1080977166776803392),(733,96718677547955175890878481),(734,1135044011469906035),(736,128657290059890),(747,15089887040847405711394),(749,3514655),(755,2398346971400487780369),(763,136903627808882),(766,118211795402866),(768,76473745587107379573063794),(769,139104932921458),(773,9335174030110500823154),(777,11585609240453465915439),(778,10588940040805330313248),(783,43221496398194944313212960),(787,123709823328401),(788,8302030246898272804978),(790,3481903),(793,34458075442046894512341010),(797,4427745561524495081490),(799,3383611),(816,80273610948638),(817,80273610948710),(824,3481935),(837,16712081577),(851,34156139382775536758947882),(862,1053922586415644778),(868,15101173963),(881,14020088509750529499165),(919,139104932987093),(924,14362574876),(935,9298212975316300472413),(941,309514329630174494103362068497),(953,94904624852840169098043423),(955,80273610948666),(957,80273610948672),(963,981864992377716826),(971,34156139261156903793066016),(989,1058459725644046478),(1041,14631485530),(1045,10552501466254229159968),(1050,16913186940),(1102,3383583),(1103,2629919),(1104,64684873982270451391561862),(1107,10551947470165694996502),(1113,3547457),(1116,3383599),(1118,119853612785691),(1136,11806425149669892284448),(1144,10551947470165694996494),(1154,14508844018487257410519054),(1160,19647258394216945615552526),(1165,86441553765684210439553055),(1166,3514721),(1170,19647258394225192422604814),(1171,1860030631871299598),(1177,29319845722916825407553568),(1178,3383643),(1180,2842939),(1181,3416379),(1184,1134987379708313724),(1188,19647258394225192691089440),(1193,3416445),(1200,3416411),(1201,1139547611097473208),(1209,936862535235272838),(1211,27808651491857247890653210),(1230,94905289007684416478355482),(1233,37783211921949166198521888),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1243,19647258443765338347929626),(1262,118211393167510),(1280,13577312604388663763017),(1291,18136064199188913963876366),(1303,12765709902292852490266),(1306,29319845736440270149648410),(1320,309517654397557380915957006361),(1342,1058460275534569670),(1366,1878069771875614780),(1372,37781330205425513064038426),(1377,1292568831210225696),(1408,1121528812259319953),(1427,11806479192865622065184),(1438,128107534762190),(1450,16712106137),(1469,16107880560),(1470,113259361722383),(1472,15033565217),(1473,1753118),(1476,131951865233435),(1480,113253993013263),(1485,98967590600734),(1496,2957607),(1505,932325396946477086),(1511,942110),(1519,1135026959375114270),(1535,1121528814205788361),(1537,68009493840745369252798522),(1562,118207633670168),(1581,225322920576877649162462814222),(1586,80273610948723),(1589,11806425149670160719904),(1592,131951059410991),(1601,12765561280206010277919),(1611,282280555386464868729791021074),(1619,27808651527885493341773846),(1646,264946673867810079443064709137),(1657,7859141725703172726934),(1668,15704416362),(1670,981883686357368922),(1671,942144),(1672,16107069552),(1677,86445796863591736867545110),(1678,1135026961186545691),(1680,86446239531406310368337942),(1684,1135035757279698987),(1686,16912449651),(1707,1058463574068961419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18b427e806d0445 0x78c360860d09ee 0x1dc62d80d111e2 0x21dc435884700e6) (w 0x1b611883370ede 0x1bd427b81e300e9 0xcdc17587bb06a6 0x13dc27e83e880e7)) (q (w 0x26b449281e3098e 0x91441e807300ee 0x22e432782ab066e 0x1ce1188b270c9a) (w 0x5dc3dd84eb1785 0x204036803300e6 0x69c03b87ba80e7 0x1d7c41b802d11e2))) (q (q (w 0x2c9c326889d00e6 0x12c118806d0556 0x15401e80eb0102 0xca2016c05d026a) (w 0x210414780770f76 0xb43b48851110a 0xf4075804b00ba 0xb6040813500aa)) (q (w 0x113416f812f01de 0x11e41d586fa807b 0x22f423b82ab093e 0x9bc2c4854110ee) (w 0xf468780cd025e 0xb4040844d05be 0x45c287403d979e 0x1dc1e18b831046)))) (q (q (q (w 0x9e44ee838106aa 0xc6c224847d04ea 0x180c136858700b2 0x4bc01680930582) (w 0x9dc02d404b807a 0x65c23280650112 0xc19f809f00a6 0x4bc012808105be)) (q (w 0x142029c03d005a 0x1ddc028c3dd06ce 0x13ac01d83c70262 0xb401284b505de) (w 0x14c025803d025e 0x4c402884f480ab 0xbbc275803b078e 0x12c02980550066))) (q (q (w 0x4bc0168025007a 0xc4453e80b8805b 0x31c67980411142 0x355c1cc80e1020a) (w 0xbb40058159004a 0x2e0b382931702 0x4f201ec02d025e 0xf4020c10d01ea)) (q (w 0xf5c331402d805a 0x9413785890022 0x46097802d0006 0x2a201ec04710ed) (w 0x44025cd090b12 0xfc01680811a1e 0xfe001812f004a 0xbfc51a81370931))))) (q (q (q (q (w 0x1dcc06a80190aa6 0x227431f891d114e 0x1dca00cc64d0caa 0x18ac1fc893b0492) (w 0x2384142804f033e 0x1fc15282a70032 0x1c841a689b70106 0x213441e88bd18b6)) (q (w 0x15c076878d10b2 0x9bc2c4823103d6 0xb40978d111a12 0xfc68780cd0102) (w 0x12c6884019979e 0x6401680811a1e 0x16cc0e786628033 0xfe09780250006))) (q (q (w 0x12e00c802d095e 0x12bc027c133080d 0x4bc016801900a3 0xfe4116819e80a7) (w 0x1561f789ab043e 0x2b464189390c25 0x15e3f287c3015e 0x1824059893b0c25)) (q (w 0x1f0c02b8151194e 0x61a02bc7e5014a 0x28bc24a8a010656 0x258448e86b7086a) (w 0x154315862f1172 0x166c15782ad00ae 0x14c3fb84ff089e 0x4742e0877b008a)))) (q (q (q (w 0x1f9c05287e50b1a 0x1fc43f687ef02fa 0x943e187790fd2 0x640258081025e) (w 0x14408e4053805a 0x14609787d30b1a 0xa5c26384cb0d4d 0x99424a40598462)) (q (w 0xe4448e895300bb 0x9ac35f86b9072a 0x2bc21a406d8a6a 0xfe444e8935038a) (w 0x172039c083023e 0x17634a86d30432 0x17445c807300dd 0x131c26a84d3033e))) (q (q (w 0x5ec15c82b500da 0x1443ee84ff089e 0x1f4c3e687cb0462 0x1dd43e787d50fae) (w 0x146040812f0b22 0x101c39781330c01 0x6402584af025e 0x24d4047405d805a)) (q (w 0x19340bc83950722 0xaac1ab8045024a 0x1af43a7883f164e 0xba036c84f10fe) (w 0x3a42fe80490672 0x112c1e28c82805f 0xe5430482dd12c2 0xff406a83af02a2)))))) (q (q (q (q (q (w 0x6d42eb802f0e56 0xa5c02a8501098e 0x21ac3d0804500b2 0x8c40f5890500ee) (w 0x6f2017ccdd0e0a 0x9fc13e8633037e 0x238412380d3015a 0x176c32682a1114e)) (q (w 0x18ac31788b91276 0x26dc15282a7005e 0x9468e886b108e 0x2040f58231025e) (w 0x12e40bc8838805f 0x85c01780470556 0x204118812f004a 0x216401e402f8b82))) (q (q (w 0x1b40f58039005e 0x8c402e84b50b82 0x4bc012808106da 0x64025805300a2) (w 0xaac0a7402f805a 0x2dec02788850073 0x214404d884104c6 0x12c0298051005e)) (q (w 0xb4257812f0102 0x5b4300402f8032 0x5412881950006 0x1dbc20385590e5e) (w 0x1da43af8767008e 0xbc3a987610eaa 0x4bc01284af0032 0xd5200cc081005a)))) (q (q (q (w 0xf52017c25107b6 0xc0178197032a 0x3ba017c401004a 0x4600c812f0022) (w 0x94001814918c9 0x2c9c43b403d825e 0x11644e864d0b12 0xeac20c80d31a41)) (q (w 0x9c4273849f07f6 0x4bc040854108ee 0x343c118804504de 0x6404080cd007a) (w 0x139a008cd110022 0x101c274801513ba 0xbc200840d095e 0x12bc008803e805f))) (q (q (w 0xa42cd403d805a 0xbbc1e3844900c6 0x1fdc05284ff096a 0x1f0c3f887ef02fa) (w 0x64008802f0102 0xfe01e812f005a 0x26dc3278aad1a51 0xa408b817b18d6)) (q (w 0x139c22480630aca 0x4bc177803b078e 0xbc25a80810462 0x4bc01680190022) (w 0x1b8a022c03f007a 0x11243a286d30aca 0xf1c170863f09ce 0xbbc37f829f0076))))) (q (q (q (q (w 0x22145bd8cdd0556 0x26c43c82631082 0xf401f80450fae 0x64008802f0102) (w 0x2f3c008c12f005a 0x6e45d884d6807b 0x71c187801b098e 0xfa43cb89ad1292)) (q (w 0xbc3b783c90556 0x1d9c11881eb007a 0x443a987550ed2 0xb409785910032) (w 0x18406740118102 0x64407a80110033 0x10c69640118022 0x2c9a00dc12f0022))) (q (q (w 0xba40a180fb043a 0x22f4426883d089e 0x6c68782ab0b12 0x4bc04082df019a) (w 0x10c008401b889a 0x35c006402d825e 0xcd41bf807700d2 0x1fb4331814b073e)) (q (w 0x9bc3e98877109a 0x4bc01280030b12 0xe2001c02d0022 0x22f4426883d03d6) (w 0x162468487d310ee 0x6c01680031a1e 0x252001c12f0102 0x4bc0f482df067e)))) (q (q (q (w 0xdc20d400d8022 0x13ac18682fd032e 0x4bc008802507ba 0x3401684b50037) (w 0xc008802f81f2 0x12bc0608126806f 0xf62fb81468073 0x5600a827b0591)) (q (w 0x45413a85a107a9 0x13f40de853f002a 0x1b740e882650d16 0xaec00b83970d3e) (w 0xd341cf80670dd6 0x12d42e08777007a 0x1f343ee87cb089e 0x16443ba87cf0f86))) (q (q (w 0xb401c84af004a 0x4bc01b80030102 0x19c38240158022 0x211c4a0887f19ba) (w 0x325c28740178fee 0x1bb403c875b0356 0x1dec227806700ae 0x1fa43f380a50fca)) (q (w 0xe7c00b834d080a 0x5401985c1007a 0xc01680370072 0x20409780250022) (w 0x89c03c89ac807f 0x7ac033819b0dea 0xbac41f87871a1a 0x19c0a04045873e))))))) (q (q (q (q (q (q (w 0x41c1bf40498d7a 0x285c55c8077044e 0xaac1cf804903d6 0x49434580448097) (w 0x5c01f82ab0096 0xcc2e0803d073e 0xdc01c8521002a 0x2040978025005a)) (q (w 0x2f3c001c0030022 0x5e008802f002b 0x1b941bf822f0c3d 0x68c33080670672) (w 0x2e0c02f85c1007a 0xaac07d832f048e 0xb43b7803906d6 0x5c3b381eb002a))) (q (q (w 0x4bc0088081004a 0xe00187550ea6 0xdb41ba81b30b79 0x5843a040158752) (w 0x20f443b85bd003e 0xea402180cd0b12 0x4bc0088003002a 0xc1c11d8972802b)) (q (w 0xc2428c8bff0a86 0x3400d868b0a22 0xea4097802501f2 0x179c375400d8022) (w 0x1ddc014811700ce 0x170401e803b02c2 0xea401287c3096a 0xc097800d017e)))) (q (q (q (w 0x440408015005a 0x89c0628048802f 0x13c401481170532 0xf401d81610d92) (w 0x5c01985c1093e 0x94016800d017e 0xc1d4812f0102 0x232006c0150022)) (q (w 0x345c1849f0076 0xe00180110752 0x19c25580130731 0x162406e80310a42) (w 0xa4c01285090016 0x2e0458083ad02ce 0x104001812f0022 0x145e740038006))) (q (q (w 0x392005cd0f0006 0xed40cc400d8006 0x1fdc0d587e50023 0x24204811d001a) (w 0x1f843f385b91722 0x2043e187f10eaa 0xaa004c00b0006 0xd5c32a875d123a)) (q (w 0x4643b78b83164e 0x1d7c1c58231025e 0x143a987590ed2 0xc040800b0012) (w 0x2941d287e48013 0x472006c0030fc2 0x2e44204800d0022 0x1f843f387ef0b72))))) (q (q (q (q (w 0xc00480050fe2 0x1db2006c0810016 0x11c2ce876f0232 0x1da43af87670716) (w 0x1d4c3b087550eb2 0x240058081001a 0xb8437d40098006 0x7c1558741068e)) (q (w 0xbbc000808a8017 0x19340e085aa801b 0x1bec29c807b099e 0xf2c068818d0d82) (w 0x7ec0428231070a 0x1fb442c8065093e 0x344413785a90eca 0xc00485a50b12))) (q (q (w 0xa455640118102 0x54c09584490c12 0x1fdc1918565093e 0x2d407f81fb0176) (w 0x4741da809d0ae6 0x1f845c887ed0b1a 0x4bc00187c30eaa 0x1bac1c780a28027)) (q (w 0xc3eb87c70fa6 0x163425d40158102 0x15d45aa811d0546 0x11a40018401013a) (w 0x127a00bc12f05c2 0x7e1da801b83f6 0xe4c326840f124d 0x962c682ab164e)))) (q (q (q (w 0x945c1801710ed 0x163440b86fb071e 0x5400f811d16f6 0x11a41708c7116fa) (w 0xc04080110026 0x300c05a40258012 0x47411084a7097a 0x540b2858d070a)) (q (w 0x1f5c3a987c70fa6 0xc04080110026 0x227c68d402b8012 0x15cc01480d318d6) (w 0x20aa016c003013a 0x1ce42c682a90c2a 0xbe097802d023a 0x27430480711109))) (q (q (w 0x1d145bd8b8903ea 0x204001855d0042 0xac012812f0022 0xbc1e783e28043) (w 0x4c0978021005a 0x9400480810022 0x7c5c140218056 0xc0088021000e)) (q (w 0x1ac3aa40078012 0x1bb2008c0030f86 0x474316800d00fa 0x442c4858d0c1a) (w 0x243f887e10fda 0x4bc00380810006 0x2cf418d8110803f 0x9fc39785ab093a)))))) (q (q (q (q (q (w 0x2c04281d510ee 0x1f4c41e88bd0462 0x1624688826f0b52 0x2e00480810006) (w 0x542c6800d0239 0x1c00480030fa6 0x244200ac01f025e 0xaa440b80d9010a)) (q (w 0x1ce42c682310132 0xb8408e8b7b0066 0x123c0018091001a 0x2c00a80810012) (w 0x86003812f003e 0x96001852b0195 0x22f437d80c910ed 0x6a4136802502ba))) (q (q (w 0x7c00580150002 0x2df46388007025e 0x9600180810042 0x1bec2e182a308f1) (w 0x1634092840108fa 0x4bc08e88230066 0x221415581128057 0x9b4430881b10e2)) (q (w 0xc00081a9004a 0x4bc00f800b002a 0x2040108c71000e 0x9401583e2804b) (w 0x2400580150042 0x7c09780070102 0x6a45be815c8017 0x16241188001001a)))) (q (q (q (w 0x1d943ac87691706 0x1c097801f0016 0x1e04080030012 0x640034009817a) (w 0x189c1ff83b28017 0x2c1cd80f316aa 0x2e003800902b2 0x58c25382930241)) (q (w 0x240ac80031702 0x12003c00b000e 0xa4c04b40058006 0x1634091811c8013) (w 0x14005c7ed0526 0x3a401a400d800e 0x2e0058006802b 0x68200ac2930029))) (q (q (w 0x9bc2c680650062 0x258c00a811d096a 0x3400582930d16 0x2e003812f0102) (w 0x11f4006c4d908a5 0xc24f82210c52 0xc8c05b4015800e 0x661da812b0ef6)) (q (w 0x4b44ce800f0fdd 0x24ec33880190e66 0x43c0a986090c1a 0x2e443f087c3016a) (w 0x3943fb84eb03e6 0x1400387ed0b12 0x6609780030102 0xe1c1c484290201))))) (q (q (q (q (w 0x254c34a849501ee 0x7422781ab1276 0x2943f28609113a 0x3943fb80190022) (w 0x1644003852f0b12 0x1f9c3f087e90f86 0x1fb400587131722 0x4bc0018081000a)) (q (w 0x1600287ed00b6 0x68411084670019 0x1c00183cb0272 0x34032801a801b) (w 0x38a006c7ed0006 0x16f443b82210b76 0x2274437864d0186 0x20f445e891b02de))) (q (q (w 0x2143f687d3001a 0xc22685a90b12 0x2b0c68d400d800e 0x16ac069801304fe) (w 0x419880290ae6 0x3940d8835d002a 0x204003812f001a 0x9bc000c0050006)) (q (w 0x1bec2dd8834801b 0x1f4c00682e1002e 0x1c8407e889d0c9a 0x142c687ed102e) (w 0x47400580810006 0xeec24f40118002 0x8540328011030a 0x16343f68007025e)))) (q (q (q (w 0x408e8081000a 0x182c136400b8016 0x4006800b096a 0x60978007000a) (w 0x163848c350011 0x394007855f0cc1 0xc275812f000e 0x8a411580e68013)) (q (w 0x18fc55c891d0c9a 0x8c14d810f0c8a 0x1d9c10681eb048e 0x1d843a68009095e) (w 0xaac04080050eb2 0x1d7c2c480e50ede 0x4bc00380030eca 0x2600087550ea6))) (q (q (w 0x10ac21483870099 0x9c1698a511346 0x14341b7400b8556 0x15fc0bc842b0852) (w 0x3615582291266 0x1b9411384fd0141 0x254c2dd8b270b6a 0x29c34f86971166)) (q (w 0x2c1428281001a 0x1d843a6852f09c6 0x10a431d400b8556 0x3e15580271346) (w 0xa14140800d0ab5 0xcbc4bb80b1001e 0x2c3b384f903d6 0x243ae8bdf01f6)))))))) (q (q (q (w 0x3940f9876f0556 0x1d4c2c8875f0b12 0xc3ac87550ec2 0x404080050eca) (w 0x512004c007025e 0x168c2a3827f0aca 0x2e6c15581850b56 0x1dbc11080150662)) (q (w 0x6c41ae85110156 0x243458bcf01ca 0x1c001800501e2 0x4bc00087550ea6) (w 0x4fc000c0011706 0x46c11f80608007 0x40ac80cf0006 0xe))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h59 h91 h95 h96 h97 h108 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4091 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1089 18),(R u98 Z2163 98),Z3451⟩,⟨⟨Z315,Z4162,Z315,Z315⟩,Z1406,Z2375,Z3724⟩,⟨Z591,Z1781,Z2756,Z3915⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),Z3017,Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4113,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1153 u31 31) u55 55),Z2228,Z3500⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),(R (R Z2483 u108 108) u111 111),Z3793⟩,⟨Z632,(R u98 Z1838 98),Z2793,(R Z3934 u115 115)⟩,⟨(R u82 Z901 82),Z2041,Z3112,Z4015⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R (R Z1230 u87 87) u96 96),(R Z2324 u111 111),Z3591⟩,⟨Z455,Z1546,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z710,Z1893,(R (R Z2907 u119 119) u128 128),(R Z3955 u115 115)⟩,⟨(R u18 Z971 18),Z2063,(R (R Z3225 u125 125) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),Z2345,Z3637⟩,⟨(R u91 Z541 91),(R u34 Z1723 34),(R Z2697 u115 115),Z3895⟩,⟨Z781,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3351,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u59 Z2178 59),Z3462⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,Z1413,Z2379,Z3733⟩,⟨(R Z614 u108 108),Z1799,Z2767,(R Z3919 u79 79)⟩,⟨(R (R Z828 u79 79) u96 96),Z2016,(R u63 (R u59 Z3029 59) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,Z2236,Z3536⟩,⟨(R u1 Z411 1),Z1503,(R (R Z2487 u108 108) u128 128),Z3803⟩,⟨Z651,Z1854,Z2802,Z3938⟩,⟨(R u82 Z907 82),Z2045,(R (R Z3121 u108 108) u123 123),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4133,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1254,Z2329,Z3602⟩,⟨Z497,(R (R Z1628 u31 31) u64 64),(R u59 Z2608 59),Z3855⟩,⟨Z720,(R Z1901 u97 97),Z2912,Z3959⟩,⟨(R u18 Z981 18),Z2088,Z3317,(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4150,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1319 82),Z2359,Z3661⟩,⟨(R u91 Z548 91),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),(R Z3900 u87 87)⟩,⟨Z785,(R u98 Z1949 98),Z2978,(R Z3977 u79 79)⟩,⟨Z1037,(R u34 Z2119 34),Z3375,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4105,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),(R Z2192 u47 47),Z3467⟩,⟨Z353,(R u91 Z1429 91),Z2446,Z3741⟩,⟨Z619,(R u34 Z1812 34),Z2778,(R Z3924 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2025,Z3071,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,Z2276,Z3543⟩,⟨(R u1 Z423 1),Z1510,(R (R Z2538 u97 97) u115 115),Z3813⟩,⟨(R (R Z668 u79 79) u93 93),Z1875,Z2875,(R Z3945 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,(R (R Z3199 u61 61) u64 64),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u91 Z1277 91),Z2333,Z3616⟩,⟨(R Z511 u66 66),(R u34 (R u1 Z1663 1) 34),Z2652,Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1910 34),(R u59 Z2926 59),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u82 Z997 82),Z2096,Z3323,(R Z4058 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z4154 u115 115),Z287,Z287⟩,(R u82 Z1329 82),Z2364,Z3684⟩,⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3906⟩,⟨Z789,(R (R Z1982 u47 47) u55 55),Z2995,(R Z3981 u87 87)⟩,⟨Z1048,(R u34 Z2131 34),Z3399,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4109,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1121 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3493⟩,⟨Z391,Z1455,(R (R Z2460 u47 47) u64 64),Z3761⟩,⟨Z625,(R u98 Z1826 98),Z2783,Z3930⟩,⟨(R u18 Z887 18),Z2031,(R u59 Z3079 59),Z4011⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,Z1202,(R (R Z2302 u47 47) u61 61),Z3560⟩,⟨(R u65 Z447 65),Z1515,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z695,Z1882,(R (R Z2884 u55 55) u64 64),Z3950⟩,⟨(R Z941 u27 27),Z2056,Z3221,(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4141 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),Z2341,Z3620⟩,⟨Z519,(R u34 Z1714 34),Z2690,Z3877⟩,⟨Z777,(R u34 Z1922 34),Z2948,(R Z3969 u79 79)⟩,⟨(R u82 Z1008 82),Z2106,Z3335,(R Z4062 u93 93)⟩⟩,⟨⟨⟨Z308,Z4158,Z308,Z308⟩,(R u95 (R u91 Z1373 91) 95),Z2369,Z3697⟩,⟨Z585,Z1764,(R Z2751 u125 125),Z3911⟩,⟨Z796,Z1991,Z3004,(R Z3987 u96 96)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3434,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1093 18),(R Z2166 u108 108),Z3452⟩,⟨⟨Z317,Z4163,Z317,Z317⟩,Z1407,Z2376,Z3725⟩,⟨Z597,Z1790,Z2757,Z3916⟩,⟨Z821,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63),Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1154 u31 31) u55 55),Z2229,Z3505⟩,⟨Z403,Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3794⟩,⟨Z633,(R u98 Z1841 98),Z2794,Z3935⟩,⟨(R u82 Z902 82),Z2042,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4130,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1232 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z460,(R (R Z1547 u93 93) u96 96),(R u59 Z2596 59),Z3848⟩,⟨Z712,Z1894,(R (R Z2909 u119 119) u128 128),Z3956⟩,⟨(R u18 Z972 18),Z2064,(R (R Z3226 u125 125) u128 128),(R (R Z4050 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4147,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1305 18),Z2356,Z3639⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),Z2700,Z3896⟩,⟨Z782,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R Z3974 u79 79)⟩,⟨Z1023,(R Z2115 u97 97),Z3352,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u59 Z2180 59),Z3463⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4167,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R Z1418 u27 27),Z2380,Z3735⟩,⟨(R Z615 u108 108),(R u34 Z1803 34),Z2768,Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,(R u63 (R u59 Z3030 59) 63),Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,Z2241,Z3538⟩,⟨(R u1 Z417 1),Z1504,Z2488,Z3806⟩,⟨Z653,Z1860,Z2804,Z3939⟩,⟨(R u82 Z909 82),Z2046,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4134,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1259 u27 27),Z2330,Z3613⟩,⟨Z498,(R (R Z1629 u31 31) u64 64),(R u59 Z2609 59),Z3857⟩,⟨Z721,(R Z1903 u97 97),(R u59 Z2915 59),Z3960⟩,⟨(R u18 Z984 18),Z2091,Z3318,(R Z4055 u93 93)⟩⟩,⟨⟨⟨Z275,Z4151,Z275,Z275⟩,(R u82 Z1323 82),Z2361,Z3670⟩,⟨(R u91 Z554 91),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R Z3902 u93 93)⟩,⟨Z786,Z1955,Z2989,(R Z3978 u79 79)⟩,⟨Z1038,(R u34 Z2125 34),Z3380,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),Z2211,Z3488⟩,⟨Z377,(R u91 Z1430 91),(R (R Z2456 u47 47) u64 64),Z3756⟩,⟨Z620,(R u34 Z1813 34),Z2779,(R Z3925 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2026,(R u59 Z3073 59),Z4008⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1192,(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨(R u1 Z426 1),Z1512,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R (R Z670 u79 79) u93 93),Z1877,(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨Z917,Z2053,(R (R Z3200 u61 61) u64 64),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1286 u93 93),Z2335,Z3617⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2653,Z3873⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1916 34),(R u59 Z2928 59),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 Z999 82),Z2100,Z3325,(R (R Z4059 u93 93) u115 115)⟩⟩,⟨⟨⟨Z288,(R Z4155 u115 115),Z288,Z288⟩,(R u82 Z1332 82),Z2365,Z3686⟩,⟨Z568,Z1746,(R (R Z2747 u119 119) u125 125),Z3907⟩,⟨Z791,(R (R Z1983 u47 47) u55 55),Z2997,(R Z3982 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u34 Z2132 34),Z3422,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4110,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨Z398,(R (R Z1469 u31 31) u61 61),(R Z2461 u64 64),Z3762⟩,⟨Z628,(R u98 Z1828 98),Z2787,Z3931⟩,⟨(R u18 Z891 18),Z2034,(R u59 Z3080 59),Z4012⟩⟩,⟨⟨⟨Z174,Z4126,Z174,Z174⟩,Z1224,Z2307,Z3561⟩,⟨(R u65 Z449 65),Z1516,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z698,Z1886,Z2897,Z3951⟩,⟨(R u91 Z951 91),Z2057,Z3222,(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4142 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2342,Z3632⟩,⟨Z525,(R u34 Z1715 34),Z2691,Z3878⟩,⟨Z778,(R u98 Z1932 98),Z2958,(R Z3970 u79 79)⟩,⟨(R u82 Z1009 82),Z2109,Z3337,(R Z4063 u93 93)⟩⟩,⟨⟨⟨Z309,Z4159,Z309,Z309⟩,(R u95 (R u91 Z1379 91) 95),Z2370,Z3703⟩,⟨Z587,Z1765,(R (R Z2752 u119 119) u125 125),(R Z3912 u115 115)⟩,⟨Z797,(R (R Z2005 u111 111) u119 119),Z3007,(R Z3988 u96 96)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3439,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4095,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1094 18),Z2170,Z3458⟩,⟨⟨Z320,Z4164,Z320,Z320⟩,Z1411,Z2377,Z3726⟩,⟨Z612,(R (R Z1795 u97 97) u115 115),Z2761,Z3917⟩,⟨(R (R Z824 u79 79) u96 96),Z2011,(R u63 (R u59 Z3023 59) 63),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),Z2230,Z3517⟩,⟨Z404,Z1501,(R (R Z2485 u111 111) u128 128),Z3800⟩,⟨Z634,(R Z1850 u108 108),Z2795,Z3936⟩,⟨(R u82 Z903 82),Z2043,(R (R Z3119 u123 123) u128 128),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,(R (R Z1233 u87 87) u96 96),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z463,(R (R Z1548 u93 93) u96 96),(R u59 Z2602 59),Z3849⟩,⟨Z715,Z1898,(R (R Z2910 u119 119) u128 128),Z3957⟩,⟨(R u18 Z973 18),Z2071,(R (R Z3227 u125 125) u128 128),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1306 18),Z2357,Z3641⟩,⟨(R u91 Z546 91),(R u98 Z1735 98),Z2710,(R Z3897 u79 79)⟩,⟨Z783,(R u98 Z1943 98),Z2965,(R (R Z3975 u79 79) u115 115)⟩,⟨Z1025,(R Z2116 u97 97),Z3353,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u59 Z2186 59),Z3464⟩,⟨(R (R Z350 u79 79) u87 87),(R u91 Z1424 91),Z2381,Z3738⟩,⟨(R Z616 u108 108),(R u34 Z1810 34),Z2773,Z3921⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,(R u63 (R u59 Z3035 59) 63),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,Z2242,Z3540⟩,⟨(R u1 Z420 1),Z1507,Z2499,Z3808⟩,⟨(R (R Z665 u79 79) u93 93),Z1866,Z2805,(R Z3940 u79 79)⟩,⟨(R u82 Z912 82),Z2047,Z3177,(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4135 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u91 Z1264 91),Z2331,Z3614⟩,⟨(R Z509 u66 66),(R (R Z1630 u31 31) u64 64),(R u59 Z2614 59),Z3861⟩,⟨Z722,Z1905,(R u59 Z2916 59),(R Z3961 u79 79)⟩,⟨(R u18 Z985 18),Z2093,Z3319,(R Z4056 u93 93)⟩⟩,⟨⟨⟨Z276,Z4152,Z276,Z276⟩,(R u82 Z1325 82),Z2362,Z3680⟩,⟨(R u91 Z558 91),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),(R Z3903 u96 96)⟩,⟨Z787,Z1958,Z2992,(R Z3979 u79 79)⟩,⟨Z1039,(R u34 Z2126 34),Z3395,(R (R Z4073 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4107,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3489⟩,⟨Z378,Z1436,(R (R Z2458 u47 47) u64 64),Z3758⟩,⟨Z621,(R u34 Z1814 34),Z2781,Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,(R u59 Z3074 59),Z4009⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4123,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1197,(R (R Z2299 u47 47) u61 61),Z3555⟩,⟨(R u65 Z443 65),Z1513,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z680,Z1880,(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨Z924,Z2054,(R (R Z3201 u61 61) u64 64),(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4139,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,Z2337,Z3618⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),Z2654,Z3874⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1917 34),Z2946,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 Z1000 82),Z2102,Z3327,(R Z4060 u93 93)⟩⟩,⟨⟨⟨Z289,(R Z4156 u115 115),Z289,Z289⟩,(R u95 (R u91 Z1368 91) 95),Z2367,Z3688⟩,⟨Z574,Z1751,(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨Z793,(R (R Z1984 u47 47) u55 55),Z2998,(R Z3985 u93 93)⟩,⟨Z1076,(R u34 Z2135 34),Z3424,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1132,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),Z2476,Z3763⟩,⟨Z630,(R u98 Z1829 98),Z2788,Z3932⟩,⟨(R u18 Z894 18),Z2039,(R u59 Z3081 59),Z4013⟩⟩,⟨⟨⟨Z176,(R Z4127 u115 115),Z176,Z176⟩,Z1227,Z2309,Z3582⟩,⟨(R u65 Z450 65),Z1525,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z701,Z1887,Z2904,Z3952⟩,⟨(R (R Z966 u87 87) u115 115),Z2059,Z3223,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2343,Z3633⟩,⟨Z530,(R u34 Z1716 34),Z2693,Z3879⟩,⟨Z779,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),(R Z3971 u79 79)⟩,⟨(R u82 Z1010 82),(R Z2111 u97 97),Z3339,(R Z4064 u93 93)⟩⟩,⟨⟨⟨Z310,Z4160,Z310,Z310⟩,(R (R u91 Z1391 91) u123 123),Z2371,Z3706⟩,⟨Z588,Z1777,Z2753,Z3913⟩,⟨Z814,(R Z2006 u111 111),Z3010,Z3991⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3445,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),(R u59 Z2173 59),Z3460⟩,⟨⟨Z330,Z4165,Z330,Z330⟩,Z1412,Z2378,Z3729⟩,⟨(R Z613 u108 108),(R (R Z1796 u97 97) u115 115),Z2762,Z3918⟩,⟨(R (R Z826 u79 79) u96 96),Z2013,(R u63 (R u59 Z3024 59) 63),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2232,Z3521⟩,⟨Z405,Z1502,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3801⟩,⟨Z643,Z1852,Z2799,Z3937⟩,⟨(R u82 Z906 82),Z2044,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z486,Z1617,(R u59 Z2603 59),Z3854⟩,⟨Z719,(R Z1900 u97 97),(R Z2911 u128 128),Z3958⟩,⟨(R u18 Z974 18),Z2077,(R Z3229 u128 128),(R Z4053 u93 93)⟩⟩,⟨⟨⟨Z244,Z4149,Z244,Z244⟩,(R u82 Z1316 82),Z2358,Z3653⟩,⟨Z547,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z784,(R u98 Z1948 98),Z2977,(R Z3976 u79 79)⟩,⟨Z1027,Z2117,Z3357,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u59 Z2190 59),Z3465⟩,⟨(R (R Z351 u79 79) u87 87),(R u91 Z1428 91),Z2435,Z3739⟩,⟨Z618,(R u34 Z1811 34),Z2776,(R Z3922 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,(R u59 (R Z3042 u27 27) 59),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,Z2247,Z3542⟩,⟨(R u1 Z421 1),Z1509,(R (R Z2537 u97 97) u115 115),Z3809⟩,⟨(R (R Z667 u79 79) u93 93),Z1874,Z2859,(R Z3943 u87 87)⟩,⟨(R u82 Z914 82),Z2051,(R (R Z3198 u61 61) u64 64),(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u91 Z1265 91),Z2332,Z3615⟩,⟨(R Z510 u66 66),(R (R Z1631 u31 31) u64 64),Z2647,Z3866⟩,⟨Z723,(R u34 Z1906 34),Z2922,(R Z3962 u79 79)⟩,⟨(R u18 Z986 18),Z2094,Z3321,(R Z4057 u93 93)⟩⟩,⟨⟨⟨Z277,(R Z4153 u115 115),Z277,Z277⟩,(R u82 Z1328 82),Z2363,Z3682⟩,⟨(R Z560 u79 79),(R u98 Z1742 98),Z2732,Z3904⟩,⟨Z788,(R (R Z1979 u47 47) u55 55),Z2994,(R Z3980 u79 79)⟩,⟨Z1046,(R u34 Z2128 34),Z3397,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4108 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1120 82),(R (R Z2218 u108 108) u111 111),Z3491⟩,⟨Z387,Z1440,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨Z622,Z1824,Z2782,Z3928⟩,⟨(R u82 (R u65 Z866 65) 82),Z2029,(R u59 Z3075 59),Z4010⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4124,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1200,(R (R Z2300 u47 47) u61 61),Z3559⟩,⟨(R u65 Z446 65),Z1514,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z694,Z1881,(R (R Z2883 u55 55) u64 64),Z3949⟩,⟨Z936,Z2055,Z3220,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),Z2339,Z3619⟩,⟨Z517,(R u34 (R u1 Z1669 1) 34),Z2671,Z3875⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1918 34),Z2947,(R Z3967 u79 79)⟩,⟨(R u82 Z1007 82),Z2103,Z3328,(R Z4061 u93 93)⟩⟩,⟨⟨⟨Z300,(R Z4157 u115 115),Z300,Z300⟩,(R u91 Z1370 91),Z2368,Z3690⟩,⟨Z575,Z1752,(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨Z794,Z1985,Z3003,(R Z3986 u93 93)⟩,⟨(R u18 Z1077 18),(R u34 Z2137 34),Z3427,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),Z2224,Z3498⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3764⟩,⟨Z631,(R u98 Z1837 98),Z2789,Z3933⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,Z3091,Z4014⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R u65 Z452 65),Z1545,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z704,Z1892,(R (R Z2906 u119 119) u128 128),Z3954⟩,⟨Z970,Z2060,(R (R Z3224 u125 125) u128 128),(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1302 18),Z2344,Z3635⟩,⟨(R Z536 u27 27),(R u34 Z1719 34),(R Z2696 u115 115),Z3881⟩,⟨Z780,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),(R Z3972 u79 79)⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3341,(R Z4065 u96 96)⟩⟩,⟨⟨⟨Z314,Z4161,Z314,Z314⟩,Z1394,Z2374,Z3719⟩,⟨Z590,Z1779,Z2755,Z3914⟩,⟨Z816,(R (R Z2008 u111 111) u119 119),Z3016,Z3994⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3446,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
