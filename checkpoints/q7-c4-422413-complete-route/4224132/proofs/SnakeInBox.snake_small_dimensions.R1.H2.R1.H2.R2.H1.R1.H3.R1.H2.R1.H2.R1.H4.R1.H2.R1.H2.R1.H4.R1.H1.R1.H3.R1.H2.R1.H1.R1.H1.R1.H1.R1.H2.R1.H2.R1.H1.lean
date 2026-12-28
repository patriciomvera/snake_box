import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2548191 : Store4 := (node (node (node (node (node (lf 155655) (lf 106114751783057) (lf 1558296054712647706) (lf 3359063)) (node (lf 96216999387271) (lf 1531963) (lf 13282196222757367775272) (lf 119856968712216)) (node (lf 7969822190145161576596) (lf 126457260597382) (lf 16712114419) (lf 7969822190145161576596)) (node (lf 19596148776) (lf 120410819158163) (lf 3326229) (lf 19596148776))) (node (node (lf 9597689991) (lf 12550824083) (lf 1810525) (lf 3539297)) (node (lf 5570207763) (lf 35738222026797) (lf 1941613) (lf 119858445107246)) (node (lf 102814874558603) (lf 15638012041) (lf 16577781943) (lf 102814874558603)) (node (lf 3825541129) (lf 14564368595) (lf 3178789) (lf 3825541129))) (node (node (lf 109960827576454) (lf 31339772796951) (lf 139103053717661) (lf 3391859)) (node (lf 1243039678253408274) (lf 16980123837) (lf 7584194609) (lf 1572928)) (node (lf 103914654638235) (lf 14027432139) (lf 68727329235005) (lf 103914654638235)) (node (lf 3288702989) (lf 122610110881943) (lf 3277107) (lf 3288702989))) (node (node (lf 11476885643) (lf 31339772715033) (lf 16242229475) (lf 3539325)) (node (lf 100615582834835) (lf 106115489988768) (lf 1666395090623021106) (lf 138552827412566)) (node (lf 2214797329) (lf 132505178579089) (lf 3227907) (lf 2214797329)) (node (lf 97318524510351) (lf 8120901717) (lf 3506497) (lf 97318524510351)))) (node (node (node (lf 1204359) (lf 105564995960976) (lf 122610379350219) (lf 3211609)) (node (lf 44533509398541) (lf 1414163272302936090) (lf 136905372803273) (lf 100066027552796)) (node (lf 1946378251) (lf 7047094345) (lf 139104933028053) (lf 1946378251)) (node (lf 10847144907794660253702) (lf 133605361344659) (lf 3522841) (lf 10847144907794660253702))) (node (node (lf 11208351879) (lf 133603213598867) (lf 6241869853) (lf 3178857)) (node (lf 5570256915) (lf 68723570860061) (lf 16980517101) (lf 1490998)) (node (lf 120409073868939) (lf 14698504331) (lf 1693419988130267224) (lf 120409073868939)) (node (lf 32438747504683) (lf 14832836821) (lf 3326245) (lf 32438747504683))) (node (node (lf 1812062219) (lf 1396146124410372118) (lf 1135028616763703452) (lf 3252619)) (node (lf 10537345173) (lf 35738222010417) (lf 62129454063665) (lf 138551351017536)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 1711436585126035516) (lf 8117288054694580748428)) (node (lf 7315234829) (lf 122609976533143) (lf 3424567) (lf 7315234829))) (node (node (lf 42333143965709) (lf 66524816023593) (lf 7047274535) (lf 100065222246416)) (node (lf 118209782161559) (lf 1679561) (lf 1108019665061036242) (lf 138553095848026)) (node (lf 532513) (lf 63227757764691) (lf 3350935) (lf 532513)) (node (lf 96218677297294) (lf 136903762043093) (lf 3195205) (lf 96218677297294)))) (node (node (node (lf 2617319431) (lf 63225878470707) (lf 122610245066955) (lf 3539291)) (node (lf 82209907429036952849055752) (lf 103916399583387) (lf 15906660555) (lf 117658213859356)) (node (lf 3959644179) (lf 7047028745) (lf 16712130803) (lf 3959644179)) (node (lf 127005875298439) (lf 5973385299) (lf 3490077) (lf 127005875298439))) (node (node (lf 13356032135) (lf 2007219) (lf 8389369933) (lf 3309933)) (node (lf 10403111059) (lf 68723570745373) (lf 138554573168844) (lf 136351656640566)) (node (lf 981886983818403978) (lf 6241755211) (lf 136905641238745) (lf 981886983818403978)) (node (lf 11745452171) (lf 14832803989) (lf 3244331) (lf 11745452171))) (node (node (lf 5033385995) (lf 1107986675685277862) (lf 14967062742) (lf 3506553)) (node (lf 3691192343) (lf 1441187618644951072) (lf 132506990739632) (lf 1966192)) (node (lf 1812127759) (lf 15906480269) (lf 139104597409980) (lf 1812127759)) (node (lf 26941189316623) (lf 9076798002144061472918) (lf 3391803) (lf 26941189316623))) (node (node (lf 1171471) (lf 16711622839) (lf 135805324288167) (lf 131951059927056)) (node (lf 1253401) (lf 1630279) (lf 1108019114164240562) (lf 138554572243056)) (node (lf 4362346513) (lf 63228026183699) (lf 3547567) (lf 4362346513)) (node (lf 35737416622097) (lf 136903762043033) (lf 3162439) (lf 35737416622097)))) (node (node (node (lf 4764852231) (lf 1378164162030886930) (lf 999920078253867162) (lf 3440993)) (node (lf 1204243) (lf 103366643826842) (lf 15839543498) (lf 133051376877596)) (node (lf 6107389979) (lf 14564335817) (lf 16577880295) (lf 6107389979)) (node (lf 3825541159) (lf 7852466261) (lf 3440927) (lf 3825541159))) (node (node (lf 9740205152083120300038) (lf 2007229) (lf 121510733455517) (lf 3309935)) (node (lf 14161240211) (lf 12685107357) (lf 201218144911406) (lf 119859250413626)) (node (lf 85835946946058649289785356) (lf 7315529805) (lf 1121531563521802424) (lf 85835946946058649289785356)) (node (lf 4094009387) (lf 1540279456911474710) (lf 3506479) (lf 4094009387))) (node (node (lf 13624254603) (lf 1515577) (lf 193519952724000) (lf 3375485)) (node (lf 5838659603) (lf 106115288670369) (lf 64329148424243) (lf 119861129461846)) (node (lf 1318945) (lf 5436448785) (lf 2015454) (lf 1318945)) (node (lf 3154468879) (lf 5973401673) (lf 3350935) (lf 3154468879))) (node (node (lf 3154239499) (lf 12953526425) (lf 1108013067185733798) (lf 100065759117336)) (node (lf 88520954929289) (lf 1468229558448218118) (lf 68727329415253) (lf 88520954929289)) (node (lf 106113677861009) (lf 120410953392339) (lf 3457297) (lf 106113677861009)) (node (lf 35737416572945) (lf 977398781112287384) (lf 3342667) (lf 35737416572945))))) (node (node (node (node (lf 155659) (lf 132504104607919) (lf 1558296054712582170) (lf 3424599)) (node (lf 79174434898054) (lf 32439015923739) (lf 136905372803303) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 1646665) (lf 139104664576213) (lf 7969822186296669536392)) (node (lf 1368103) (lf 133605361377491) (lf 3375385) (lf 1368103))) (node (node (lf 11208302727) (lf 16308986035) (lf 6241869909) (lf 3162467)) (node (lf 1812127763) (lf 35738222026781) (lf 68727060930637) (lf 126455514972206)) (node (lf 120407060603019) (lf 1663051) (lf 16577650871) (lf 120407060603019)) (node (lf 7046897705) (lf 14832804051) (lf 3195173) (lf 7046897705))) (node (node (lf 1138699) (lf 1396146674501828646) (lf 139103053652125) (lf 3506547)) (node (lf 1243039678521843730) (lf 139101174472861) (lf 7584161873) (lf 117660629778496)) (node (lf 121506840682651) (lf 14832738507) (lf 1711436585663037532) (lf 121506840682651)) (node (lf 7315267629) (lf 119311441649815) (lf 3309875) (lf 7315267629))) (node (node (lf 13624369291) (lf 66524279136297) (lf 1892455) (lf 3383707)) (node (lf 118207768879251) (lf 106115221553312) (lf 135806129692899) (lf 126458467762266)) (node (lf 4362346521) (lf 132505178546321) (lf 3260675) (lf 4362346521)) (node (lf 96768768688294) (lf 8120901705) (lf 3522881) (lf 96768768688294)))) (node (node (node (lf 1204363) (lf 131953275027600) (lf 122610379350171) (lf 3359067)) (node (lf 44533509398537) (lf 1414162721943142426) (lf 131957033582792) (lf 102265050841116)) (node (lf 3959660571) (lf 5436416009) (lf 16980582645) (lf 3959660571)) (node (lf 100617059360903) (lf 981902380739747986) (lf 3244315) (lf 100617059360903))) (node (node (lf 13355835527) (lf 1515699) (lf 68725718605853) (lf 3211625)) (node (lf 5570453523) (lf 35738221912093) (lf 16175177933) (lf 117659958689846)) (node (lf 837755303000948874) (lf 119860459298954) (lf 1693419988130267192) (lf 837755303000948874)) (node (lf 1342097980676988938) (lf 16443449557) (lf 3162407) (lf 1342097980676988938))) (node (node (lf 2885804043) (lf 100617327796375) (lf 1135028616763637916) (lf 3375481)) (node (lf 954848893111279762) (lf 1441187618913452080) (lf 13577312604388730732592) (lf 1753174)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 139104664527069) (lf 8117414157133615939732)) (node (lf 1433647) (lf 9076798002144061571270) (lf 3506487) (lf 1433647))) (node (node (lf 86321394720907) (lf 66524816023577) (lf 6912794663) (lf 105562780467216)) (node (lf 118209782145171) (lf 1745097) (lf 1108019665061036210) (lf 131956831289446)) (node (lf 35736342732817) (lf 63228026200147) (lf 3449251) (lf 35736342732817)) (node (lf 1450033) (lf 119311441764505) (lf 3260741) (lf 1450033)))) (node (node (node (lf 4764803079) (lf 63225610002451) (lf 122610245066907) (lf 3318163)) (node (lf 97317584773257) (lf 102816351084699) (lf 15906660523) (lf 119857237147676)) (node (lf 6107127827) (lf 14027399367) (lf 16712130791) (lf 6107127827)) (node (lf 100067236438150) (lf 6241820755) (lf 3522845) (lf 100067236438150))) (node (node (lf 7305658333200028598407) (lf 1548473) (lf 6241755165) (lf 3342701)) (node (lf 12013723795) (lf 12953559227) (lf 925799) (lf 138550679928886)) (node (lf 981886983751221386) (lf 7315497035) (lf 136904835801273) (lf 981886983751221386)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 3309867) (lf 12550758539))) (node (node (lf 5033517067) (lf 1107986675685277846) (lf 6241853521) (lf 3539321)) (node (lf 5838675991) (lf 106115557171377) (lf 132506990543024) (lf 1982578)) (node (lf 157232310468630) (lf 8707854109071898132620) (lf 139104597278908) (lf 157232310468630)) (node (lf 3288719399) (lf 9076798001593970114710) (lf 3440955) (lf 3288719399))) (node (node (lf 1140973579) (lf 106115288719513) (lf 135805190037671) (lf 136349106503696)) (node (lf 84628054144109948558278664) (lf 56630687899719) (lf 2007157) (lf 136355683172466)) (node (lf 88521223381137) (lf 12470404365078758055954) (lf 3383707) (lf 88521223381137)) (node (lf 62126769446959) (lf 136903762026649) (lf 3211591) (lf 62126769446959)))) (node (node (node (lf 2617434119) (lf 12550856883) (lf 999920078253801626) (lf 3473761)) (node (lf 1543675923) (lf 103366643761306) (lf 15839543466) (lf 136349911810076)) (node (lf 85232590957988797898440714) (lf 15638077641) (lf 16577880279) (lf 85232590957988797898440714)) (node (lf 3825606697) (lf 5973385237) (lf 3473695) (lf 3825606697))) (node (node (lf 84122371432583) (lf 2007189) (lf 139103053766861) (lf 3457393)) (node (lf 14161436819) (lf 16980091067) (lf 1974385) (lf 126456320278586)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 1121531562716496056) (lf 85837127663781805736280084)) (node (lf 3020251149) (lf 1540279456911376406) (lf 3522863) (lf 3020251149))) (node (node (lf 10403045515) (lf 35737953558569) (lf 1859683) (lf 3391869)) (node (lf 3691175943) (lf 869298094524989600) (lf 1666395641519816786) (lf 126458199326806)) (node (lf 2214830105) (lf 7583965257) (lf 3162371) (lf 2214830105)) (node (lf 3154436111) (lf 8120901719) (lf 3375425) (lf 3154436111))) (node (node (lf 3154239495) (lf 16711688377) (lf 1108012517094375590) (lf 105563317338136)) (node (lf 119307817394327) (lf 127008023060679) (lf 68727597867093) (lf 119307817394327)) (node (lf 88521156264080) (lf 133605092925651) (lf 3522833) (lf 88521156264080)) (node (lf 62126769446953) (lf 1117012018828214424) (lf 3162451) (lf 62126769446953))))) (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 1558295504352788506) (lf 3490135)) (node (lf 1187857) (lf 1414163272303001642) (lf 132506789404873) (lf 138548666662936)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 16980549875) (lf 7969822190145161560200)) (node (lf 30239724199943) (lf 120410953375891) (lf 3424537) (lf 30239724199943))) (node (node (lf 13355786375) (lf 102816619585683) (lf 6241869901) (lf 3309923)) (node (lf 5570224147) (lf 68723839311931) (lf 68727060930605) (lf 131953073193006)) (node (lf 120409073885339) (lf 181424519471114) (lf 2039929) (lf 120409073885339)) (node (lf 7046766601) (lf 16443416787) (lf 3227941) (lf 7046766601))) (node (node (lf 1006739467) (lf 1396146674501828630) (lf 1135028616763703500) (lf 3539315)) (node (lf 86321931657363) (lf 16980091037) (lf 7584161841) (lf 133053792796736)) (node (lf 121508719763613) (lf 15906480331) (lf 1711436585663037500) (lf 121508719763613)) (node (lf 4094009357) (lf 122609976631495) (lf 3359031) (lf 4094009357))) (node (node (lf 13624500363) (lf 66524279136281) (lf 7047274595) (lf 83572547584016)) (node (lf 100615582834823) (lf 630857) (lf 134706483716307) (lf 133055537627226)) (node (lf 270361) (lf 114912656949392) (lf 3293443) (lf 270361)) (node (lf 96768768688270) (lf 8120901657) (lf 3547567) (lf 96768768688270)))) (node (node (node (lf 9799024774) (lf 131954281685136) (lf 121510733439131) (lf 3391835)) (node (lf 82209907429036952849072140) (lf 103916399648939) (lf 136355080093896) (lf 105563585773596)) (node (lf 6107144219) (lf 7047159881) (lf 16712114389) (lf 6107144219)) (node (lf 127005875364007) (lf 1089988771796639890) (lf 3375389) (lf 127005875364007))) (node (node (lf 11208417415) (lf 1548467) (lf 8389369941) (lf 3309929)) (node (lf 10403094675) (lf 68723839311917) (lf 16980484301) (lf 119858981978166)) (node (lf 981870491076804746) (lf 1679437) (lf 1693419988130136120) (lf 981870491076804746)) (node (lf 102816082649227) (lf 14564368533) (lf 3211559) (lf 102816082649227))) (node (node (lf 5033287691) (lf 135801968320663) (lf 1135028616360984732) (lf 3424633)) (node (lf 1237015) (lf 1441187618913452064) (lf 132507057856689) (lf 1785946)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 139104127525053) (lf 8117414155484147122316)) (node (lf 26941189349391) (lf 9076798002144061571222) (lf 3522871) (lf 26941189349391))) (node (node (lf 112710479126669) (lf 12953526455) (lf 135805324288227) (lf 1179664)) (node (lf 118209782145159) (lf 1745101) (lf 1108019665060905138) (lf 133056342933606)) (node (lf 4362346525) (lf 63228026216531) (lf 3482023) (lf 4362346525)) (node (lf 35737416622125) (lf 136903762043081) (lf 3293509) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 1378133375436873746) (lf 122610245001371) (lf 3375457)) (node (lf 114910844690577) (lf 846779546229620890) (lf 15906463915) (lf 126454307012636)) (node (lf 3959644171) (lf 14564270279) (lf 16712130775) (lf 3959644171)) (node (lf 126455515504774) (lf 7852433491) (lf 3359007) (lf 126455515504774))) (node (node (lf 13745036271623) (lf 2007225) (lf 8389369885) (lf 3162479)) (node (lf 14161207443) (lf 106115557187741) (lf 925743) (lf 105565599039546)) (node (lf 1286173) (lf 5167996941) (lf 1121531563521933528) (lf 1286173)) (node (lf 102266259726474) (lf 1761367) (lf 3326251) (lf 102266259726474))) (node (node (lf 9597722763) (lf 1107986675685179542) (lf 193520221224992) (lf 3187075)) (node (lf 47832447000599) (lf 106115557171361) (lf 132506722107568) (lf 2031736)) (node (lf 157232310468622) (lf 1712209) (lf 139104060407996) (lf 157232310468622)) (node (lf 3288719375) (lf 1777753) (lf 3506491) (lf 3288719375))) (node (node (lf 1140973575) (lf 136902151184567) (lf 1108013067185963206) (lf 138548129792016)) (node (lf 84628054252200188107210772) (lf 47833655336967) (lf 68727597867123) (lf 138555109113976)) (node (lf 106113677893785) (lf 12470512451469814947858) (lf 3260681) (lf 106113677893785)) (node (lf 35737416605713) (lf 136903761928345) (lf 3342663) (lf 35737416605713)))) (node (node (node (lf 4764917767) (lf 12282388627) (lf 990912328639266970) (lf 3490145)) (node (lf 1812111379) (lf 102816283967642) (lf 15839346858) (lf 138548935098396)) (node (lf 102814874558611) (lf 14027399305) (lf 16577880247) (lf 102814874558611)) (node (lf 3288670217) (lf 6241820693) (lf 3490079) (lf 3288670217))) (node (node (lf 110511187370119) (lf 1098981675520901268) (lf 121510733389981) (lf 3482023)) (node (lf 1220629) (lf 139100906021021) (lf 7584194665) (lf 133053390143546)) (node (lf 85837127663781805736280076) (lf 6241755149) (lf 1121530463204868280) (lf 85837127663781805736280076)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3309873) (lf 7315234859))) (node (node (lf 11476787339) (lf 35737953558553) (lf 23757373539) (lf 3416479)) (node (lf 5838659591) (lf 106115490054320) (lf 1666395641519816754) (lf 133055269191766)) (node (lf 4362346525) (lf 5436416017) (lf 3187075) (lf 4362346525)) (node (lf 11142049619144025096206) (lf 5973401625) (lf 3408193) (lf 11142049619144025096206))) (node (node (lf 9961448974183116652550) (lf 16711622809) (lf 1908841) (lf 1245208)) (node (lf 119307817394313) (lf 127008023044231) (lf 1675405039932162132) (lf 119307817394313)) (node (lf 105563922071696) (lf 118211795902611) (lf 3178773) (lf 105563922071696)) (node (lf 62126769446929) (lf 1794139) (lf 3277139) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 132504104607889) (lf 122610379350227) (lf 3539287)) (node (lf 44533509398543) (lf 1414163272303001626) (lf 136904835915977) (lf 95667980976156)) (node (lf 1269787) (lf 5973352521) (lf 16443662549) (lf 1269787)) (node (lf 56628540203047) (lf 133605092909203) (lf 3490073) (lf 56628540203047))) (node (node (lf 10134610055) (lf 133603213631667) (lf 8389369947) (lf 3342691)) (node (lf 3422773267) (lf 33539064438813) (lf 1639371844329504812) (lf 105565330604086)) (node (lf 120409073868947) (lf 14698520779) (lf 66528306077753) (lf 120409073868947)) (node (lf 1400875) (lf 14295916693) (lf 3309861) (lf 1400875))) (node (node (lf 2885787659) (lf 1396146674501730326) (lf 995415378645057692) (lf 3309941)) (node (lf 10268876947) (lf 1581121) (lf 7583965233) (lf 136352327729216)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 1711436585662906428) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 122609976631447) (lf 3408183) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 35737953443865) (lf 7047274567) (lf 85771570872336)) (node (lf 118207768879239) (lf 178126521466952) (lf 135805995344051) (lf 136354072559706)) (node (lf 270353) (lf 1728595) (lf 3326211) (lf 270353)) (node (lf 96768768655502) (lf 103972048106303450790821912) (lf 3178821) (lf 96768768655502)))) (node (node (node (lf 1006706695) (lf 1466419) (lf 121510733373595) (lf 3490139)) (node (lf 82209907429036952849072136) (lf 103916399648923) (lf 136355549880520) (lf 1277980)) (node (lf 50031738724379) (lf 5973286921) (lf 16980549845) (lf 50031738724379)) (node (lf 127005338427527) (lf 1089990970819895442) (lf 3391773) (lf 127005338427527))) (node (node (lf 13355901063) (lf 1466517) (lf 6241820701) (lf 3342697)) (node (lf 14161191059) (lf 68723839311901) (lf 139104396091597) (lf 133053121708086)) (node (lf 981886983818403986) (lf 5436448843) (lf 1693419987324829752) (lf 981886983818403986)) (node (lf 12550791339) (lf 16443482325) (lf 3309863) (lf 12550791339))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 14967070935) (lf 3449251)) (node (lf 1677910035) (lf 1441187618913386528) (lf 132506990739664) (lf 1884262)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 139104597410012) (lf 8117414157133615890572)) (node (lf 3288719403) (lf 9076770979996205891734) (lf 3359035) (lf 3288719403))) (node (node (lf 112159850864778) (lf 12416639129) (lf 128108608643239) (lf 119856431841296)) (node (lf 963853893275631750) (lf 14228750536) (lf 1099011914909499570) (lf 138553901154406)) (node (lf 4362346521) (lf 63227757748243) (lf 3514795) (lf 4362346521)) (node (lf 35737416622121) (lf 119311441666201) (lf 3342661) (lf 35737416622121)))) (node (node (node (lf 2617368583) (lf 1378164161762451474) (lf 999920078253867210) (lf 3408225)) (node (lf 7674638247921714299016) (lf 103366643826858) (lf 15235375275) (lf 131951865233436)) (node (lf 6107127819) (lf 15638012103) (lf 16712130743) (lf 6107127819)) (node (lf 126456052375686) (lf 5704933397) (lf 3408159) (lf 126456052375686))) (node (node (lf 40133852274697) (lf 1548437) (lf 139103053766869) (lf 3285391)) (node (lf 12013756563) (lf 139101174472891) (lf 843823) (lf 1523770)) (node (lf 51129237069845) (lf 6241787981) (lf 1121531563521933496) (lf 51129237069845)) (node (lf 3288703019) (lf 1540279456911474758) (lf 3359023) (lf 3288703019))) (node (node (lf 10403029131) (lf 1107986125593821334) (lf 193520221159456) (lf 3219847)) (node (lf 3691175955) (lf 106115557105825) (lf 1990771) (lf 2064508)) (node (lf 157232310435854) (lf 7583965261) (lf 2023647) (lf 157232310435854)) (node (lf 3154468903) (lf 5973401685) (lf 3522875) (lf 3154468903))) (node (node (lf 3154255887) (lf 136901614297241) (lf 1108013067185963174) (lf 85772107743256)) (node (lf 84628054252200188107210760) (lf 56630687883271) (lf 66528306159701) (lf 84628054252200188107210760)) (node (lf 106113677893777) (lf 12470512453668838203410) (lf 3244303) (lf 106113677893777)) (node (lf 62126769446957) (lf 1117012018962530504) (lf 3162443) (lf 62126769446957)))) (node (node (node (lf 4765048839) (lf 16308953267) (lf 999919527894007962) (lf 3514795)) (node (lf 3422724115) (lf 1548349) (lf 15168258218) (lf 1425454)) (node (lf 120407060603027) (lf 15638143177) (lf 16577781975) (lf 120407060603027)) (node (lf 7046832169) (lf 7852433429) (lf 3522847) (lf 7046832169))) (node (node (lf 110511187435657) (lf 1499191) (lf 139103053766813) (lf 3359091)) (node (lf 46731190542357) (lf 12953559197) (lf 7584194641) (lf 138550948364346)) (node (lf 88521223397525) (lf 7315496973) (lf 2072701) (lf 88521223397525)) (node (lf 4094042157) (lf 122610110882003) (lf 3162419) (lf 4094042157))) (node (node (lf 13624270987) (lf 66524816023607) (lf 16309346531) (lf 3441021)) (node (lf 5838921751) (lf 106115490054304) (lf 1666395641519685682) (lf 136353804124246)) (node (lf 270365) (lf 7583965201) (lf 3195139) (lf 270365)) (node (lf 97318524510375) (lf 66526426882073) (lf 3440961) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 136902151184537) (lf 13282160193960348811304) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 117661167575174) (lf 139104933028083) (lf 6789122479188201341064)) (node (lf 105563922038928) (lf 133605361361107) (lf 3277077) (lf 105563922038928)) (node (lf 91882494582086001678942224) (lf 1558296054712647754) (lf 3342675) (lf 91882494582086001678942224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba37bc4b30d9d 0x12d435146f98632 0x12dc35246a38dd6 0x1652259c6a30966) (w 0x1a8e2ed85958cc6 0x4640a946a582a6 0x178e2b885e28dd7 0x1674168856f0bc1)) (q (w 0x1bf608382988df7 0x177c37fc64f0c99 0x1c0e168852b0e03 0xbba382c45f08e9) (w 0x198c2db43ef87de 0x193432786188b6f 0x1c1e29684590c9b 0x1852384c16908b1))) (q (q (w 0x1c360ab870b8b2a 0x1852387c6630c95 0x198c2e747118cc6 0x1c3e38785c48b9f) (w 0x94a389c1af052d 0x15c42cf471584b2 0x1c5e0d781e88b3f 0x1c66072818b04a9)) (q (w 0x5520f9c1f305a1 0x1c760b4871b8232 0x16fa114c2290019 0x85c2d085bf8caa) (w 0x97c12142178302 0x1bf614f86fc8e3f 0x1c860b280d102ad 0xa14391c5cf0bb5)))) (q (q (q (w 0x1c960b482a5059a 0x133a393c59902ad 0xfc429d47298952 0xb3c35181568e57) (w 0x196c32e86168e5b 0x1cc624485348e5f 0x1962399c51f0ab1 0x187c30e47358ae6)) (q (w 0x115c39bc5e10c3b 0x15ae2b585c88e73 0x1c2c22b45c9848e 0x196c32e85dc8e77) (w 0x3239fc2cf0e7b 0x182a3a0c11f0246 0x1d0e30a860b8cc6 0x17423a2c56f0ba9))) (q (q (w 0x1d1e2cb85d18cba 0x1ae23a2c7450c1d 0x48400647498e82 0x1d263a4874b823a) (w 0x78a1f7c3eb07dd 0x146c1e5474d831a 0x1cdc167474f8706 0x4c4005812e8ea3)) (q (w 0x4c633185c4825f 0x176a3a9c7010a59 0x148c12947558262 0x1d6610782868eaf) (w 0x180a3adc56f0b95 0x1d762cc86038c9e 0x198c300475f8776 0x16623b0c64b0c03))))) (q (q (q (q (w 0x15c42dd47638ad6 0x1d960c682568b77 0x1ac23b3c43b05dd 0x18523b4c6ab07b6) (w 0x197432d476b8c02 0x15be2b7859c8cb7 0xb9a2cec3f10a71 0x12dc23f476d8bce)) (q (w 0x15a42d4476f896a 0xb9c2f785698302 0x1dc628e85588b53 0x14e23b9c4ff0a71) (w 0xadc14c47758a02 0xa6403082968eef 0x1dee0d6800c8ef3 0x78a3bec3850799))) (q (q (w 0x6bc24e477f835e 0x1e0e10182dc8f03 0x126a3c2c5d10b8d 0x1974306478788be) (w 0x1e2e11682508f13 0x1e2a3c6c75f02ad 0x63423c478b831a 0x1e4637d81568f1f)) (q (w 0xdf61f5837d0799 0x134c268831b0919 0xacc10d829687d7 0x38411282528f27) (w 0xc6418f84d48f2b 0x15b62b6863a8f2f 0x18fa31dc1f105a1 0x1e662ed86638cc6)))) (q (q (q (w 0x18fa3cdc73d0599 0x8cc14c47358e6a 0x1c8c143479d8456 0x19542ad479f859a) (w 0x60400285a10f43 0x13de27b852c8f47 0xa623d2c3e50a59 0x197432047a7853e)) (q (w 0x1ea6331864a8c83 0x83c2b9863f09b9 0x15742ad80048ae7 0x157627a84de8ab7) (w 0x18fe123870f0a5d 0xa223d5c29f0599 0x15c42eb47ad8e46 0x1b2c28a86d48ae3))) (q (q (w 0x1e9613287a48baf 0x1ebe0308063093d 0x1344269831b06c9 0x17402f849e8f63) (w 0x1ed612f82d08f67 0x7a23dbc4a90935 0x7923dcc183034e 0x12a42a747bb835e)) (q (w 0x144c28884608f7b 0x1d9e21b87668f7f 0x153a3e0c4f30aa5 0xa1a3e1c5550472) (w 0x121426747c58422 0x17ee32a85fa8f8f 0x1b5a2fbc6550bed 0xadc2a947c989ea)))))) (q (q (q (q (q (w 0x1f361d482ee8f97 0x14ea246c48d099d 0x14b23e7c535046a 0x122c29a47d187be) (w 0xb8c11982e08fa7 0x143d085e68fab 0xa7c2aa45e785ce 0x1f5e1d5854e8f43)) (q (w 0xbfa3ecc571050d 0x1d4422a47db862a 0x1124176844a8ea3 0x112e1af84588893) (w 0x1f761c1851b0799 0x1dca3efc3af09d1 0xc541e647738a22 0xd3c04b47e187a6))) (q (q (w 0x7242d447e38692 0x1524134839f067e 0xb3409d813d0a8e 0x7262ed858d0cb2) (w 0x54c19fc70b08a9 0x107c1a184188b1b 0x1f9e06981528fcb 0x165a3f4c21d04a5)) (q (w 0x4340e447eb8cba 0xa220aec15d055e 0x42c3f381c98e8e 0x9143b181568fdb) (w 0x1fc615782cc8fdf 0x13523a9c7530599 0x1dac22c47f38906 0x5d416f47f58776)))) (q (q (q (w 0x18363f5860c8fef 0x13523f5c5130a6d 0x14bc3fcc1eb08fa 0xa5a3fdc26b05a2) (w 0x11623fec2310472 0x20060aa87ff8e16 0xcaa401c10b02a5 0x100a402c2ef06f2)) (q (w 0x1d0c22a4807884e 0x17642fc48098802 0x202e00283250ace 0x13c2406c4ad0931) (w 0x13aa278c4e90462 0x1d6c302480f843e 0x204614f829a8eb7 0x54c3b1c7630489))) (q (q (w 0x20563ae81569027 0x1ffc0a948178772 0x37c3af81528fff 0x19e03580668ebf) (w 0x1142035c41d08a1 0xc041e7481987fa 0x206e15a87f6879f 0x17122f7c5ef05cd)) (q (w 0x171612284550e22 0x115a388c73d0a91 0x1cbc2a1481d86aa 0x181630f8604903f) (w 0xf2a410c27905c5 0x1c2c0a948238602 0x18842f187f0904b 0x17362f285cc904f))))) (q (q (q (q (w 0x20a61e5802f0799 0x922413c82708a9 0x20a4411482b8b9a 0x94c01681949047) (w 0x1464278482d84a2 0x37c0a9482f88be 0x186430183b89063 0x203e280880e9067)) (q (w 0x11d423b803105fd 0x20d6241853485ff 0x153a41bc19308f5 0x13cc2a3483989fe) (w 0x140410f84ec9077 0x20fe08c8402907b 0x14a22f6c5ed05cd 0xd8426948418c9a))) (q (q (w 0x21161f488229087 0x107a307c61f0c1d 0x37c12248478252 0x10de21b854e9093) (w 0x126c24c80650655 0x213638082cc9097 0xa7c16e484f8a5e 0x214e15a829890a3)) (q (w 0x133a42ac5190ab1 0xb412848578906 0x9d429c485984a6 0x1e3e290878e90b7) (w 0xdf241ac5131069 0xb4c3c5437d81c6 0x15962b2800485a7 0x122b3c5670009)))) (q (q (q (w 0x1584002455f8abe 0x162b180048ac3 0x6022b1c5a10301 0x16940c045a18b46) (w 0x6062d381808b47 0xb9a2d2c5e905cd 0x18e425c42e78bd6 0x12e631a84b88b4f)) (q (w 0x16122c7c65d0b1d 0x18f42bc45858c9e 0x161e30f85868af3 0x15ea2c8c61f0b21) (w 0x17942c4457b8bca 0x164e2f285928b13 0x17c22f2c6550c45 0x19542d545e98caa))) (q (q (w 0x12e632a84b88b57 0x16822afc6570abd 0x195c2d245a18cae 0x158632485608b4b) (w 0x15d22d1c6490b45 0x18dc00245758c6e 0xb9e31b82e6800b 0x17b22b2c6130ac9)) (q (w 0x17642c045eb8c26 0x16d62ec85b48b03 0xb4a2b3c5d90acd 0x56c3f642d38a42) (w 0x17b61a684d28bb3 0x170a0cac19504ad 0x1d841dc45c38aca 0xe8c3ef45f18a5a))))))) (q (q (q (q (q (q (w 0x37406c85668c27 0xab42b4461f82ae 0x18d638882ce8c47 0xb3a31bc0bb0715) (w 0x1c04297463983d6 0x7ac23e863d85a2 0xb7a324c4d3099e 0xd9c276464f84f2)) (q (w 0x1c5232bc20f0cab 0x7ac31a465d841e 0x120c26784d50942 0x1c5615b85548c6b) (w 0x17c23b0c25910a1 0x183420045f181aa 0xabc39f85468c1b 0x3239fc4f50856))) (q (q (w 0x9942f8478b8052 0x34c0b088168be3 0x12a4425416187be 0x1fb629085588fbf) (w 0x18c625385eb0c61 0x176c3fd41c7838e 0x21462cc85950dfe 0x16a2073c0e70019)) (q (w 0x1512251c4a50946 0x41c0a944a58cb6 0x217e083841890bb 0x20c2284c5090a9d) (w 0x10ac2004861820e 0x83c14c4863821a 0x219e01583d290cb 0x1d42434c3430931)))) (q (q (q (w 0x10843e1486b82da 0x1f0a437c4a910db 0x68c23f48718952 0x110422182ee90e7) (w 0x1f5a43bc55510eb 0x5bc16647d78752 0x21ee13c87f690f3 0xf441e580b5071d)) (q (w 0x21fe118829890fb 0x133a440c20705c1 0x1342441c3170626 0x1262442c4d30636) (w 0xdec274488788be 0x1c12444c51b0a06 0xbec23c47058a32 0xeec05283769117))) (q (q (w 0x21cc29640a5876e 0x124420e48738a52 0x136c05583728923 0xc9c24c437389ba) (w 0x113c2ac488d8956 0x15140e182ce911f 0x81c17141c3855a 0x1ca2449c1771123)) (q (w 0x1cbc22a489588fa 0x115244cc547112f 0x62244dc2cd0e6e 0x103c14c45af8b5e) (w 0x11ec18b8476913b 0x228615b829a913f 0x1152451c5650b5d 0x138c24d48339066))))) (q (q (q (q (w 0x21ae151886a914b 0x212a453c54b09d1 0x22a622f88870686 0x22ae28f82fd07a1) (w 0x22b614e822d0535 0x54a1e5c8830795 0xc7c39448838e76 0x12a41e588af8632)) (q (w 0x139627285508797 0x22c60d981210535 0x1d62272c4e51095 0x212e20c84ed020e) (w 0x21f20aec42b02b9 0x10ae175851f05f6 0x21f628e822704a1 0x10e621e843905dd))) (q (q (w 0x151c12c84f30fd5 0x185c2f1865b059a 0x18d41aa84570c42 0x168c2d881aa8c6b) (w 0x16c624186348b47 0x115c31ac72f0a91 0x11d401881929167 0x8ac12a403188ee)) (q (w 0xf5429c419384ae 0x22de2898558916b 0xdbe1b780d90779 0xef61f683e905dd) (w 0x22e628984830f9d 0x22ee23a831505fd 0x22f61fa83f305dd 0x20c245fc23104a5)))) (q (q (q (w 0x1be242fc36710be 0x1f3a37cc3a90692 0x9fc29d48c18912 0x231615282cc9187) (w 0x14da463c2a5059d 0x2032464c50b04e2 0xaec2a9480d864e 0x16b40c448cb8a16)) (q (w 0x59406987f48b5b 0xc6e18d87ce8feb 0x1434466c2710a71 0x86c14c48cf8aae) (w 0x20d2469c2b911a3 0x30c07948d58a16 0x144428088cc81e7 0x1e6e3cd8546919b))) (q (q (w 0x16c246bc7671071 0x3440a948d9854a 0x237613b853891b7 0x140446fc22309d9) (w 0x154415e844691c3 0x13aa41cc4ff1072 0xbba31bc4e90c6e 0xb9417c48e38956)) (q (w 0x28c2b3880b0bea 0xffc200801d00a2 0xc92051c3b9076e 0xc22fac76d0bee) (w 0xbba2fbc53b04ee 0x187a284c7670a12 0x14f2084c1550212 0x10e420d461f89e6)))))) (q (q (q (q (q (w 0x28e1b680a291cb 0x131629784c505a1 0x7060e080450f45 0x1152473c4f50a8d) (w 0xbac223464d8c9a 0x7dc0fd856891d3 0x23b626c824491d7 0xbba477c0df02ad)) (q (w 0x1f5e25488af0fae 0x28a478c0df0dd5 0x115430a86010c16 0x117c24185f68147) (w 0xf6c22c45f78aae 0x23d61d0838e91e7 0x190a420c84108b1 0x12bc3e148f78c0a))) (q (q (w 0x23ee1b683b891f3 0x1d4a47ec36d076d 0xdb440b48ff89ea 0x1d14144490181a6) (w 0x240e06981568e8b 0x154a482c50b0a71 0x3443f749078a16 0x242e28285529213)) (q (w 0x2436177834d099d 0x12bc2a78531099d 0x243e31a84548a63 0x2262488c5170ab1) (w 0x225c2a14899886a 0xd1e1a3806e9227 0x14ea48ac10f0801 0x2d400649178a2e)))) (q (q (q (w 0x10d44134919805a 0xabc21a8750904f 0x24760d7829c9237 0x152248fc0610019) (w 0x15f406049218552 0x1c4446340c18ab6 0x248e0d881e48e23 0x9ac44d492580fe)) (q (w 0x4542b3489b87ca 0x7bc2b149278222 0x1eb4463492983da 0x45c2b2492b854a) (w 0x10a443541138226 0x7b40f7818090d7 0xeac1d084e8925b 0x24c60d7829a925f))) (q (q (w 0x154a499c461093d 0x1dac3844935845a 0x1e36069878c8ed7 0xa5a49bc15905c1) (w 0xd1419549398446 0x193a49dc49f0936 0xafc16f493d857e 0x25062588886927f)) (q (w 0xa5a4a1c31f05dd 0x11524a2c29b016e 0x4340aa49478c2a 0x252e3b384189293) (w 0x18fa4a6c21109b9 0x11d423d847d0306 0x1ea63d484da88eb 0xb3a4a7c34106c9))))) (q (q (q (q (w 0x23d41e847ad8f5a 0x2546059800c91eb 0xf4c1e683150601 0x25560d688ac92a7) (w 0xb3a4abc18d04a9 0x1ada0b5c2a302d6 0x25661078211053a 0xbba4adc43f0d1d)) (q (w 0xd34223495d85f6 0x90a4afc5530aa2 0xc5c1e849618422 0xac23d4317863e) (w 0x7c446349638052 0xe341d1841a92cb 0xab42d44847908e 0x25a627a86e892cf))) (q (q (w 0x14da471c79711c5 0x15424a1c22b1286 0x14da4b5c4ad045a 0x25ac4a1496d8456) (w 0x144449784ff09d6 0x25be115853892d7 0x144427f84eb12d6 0x126c1a2849e92d7)) (q (w 0x25c603b866c868b 0xee2245c31f0915 0x59c335497381be 0x13ac245896c92eb) (w 0x1f6c41b448b8a22 0x1b2a41bc1b5000e 0x25b630a8601076e 0x25de35b810b0d1d)))) (q (q (q (w 0x25b44bcc43508a9 0x3fc0ac86d70d1e 0x11ec178802f004a 0x20dc0d8800d031e) (w 0x8b4111822f029a 0xd44174853307f2 0x221c4a0849f1176 0x18dc2088413080e)) (q (w 0xd9c4b58855077e 0xf5427584e90176 0x962458511125e 0xefc31b888d1285) (w 0x13a449780250ab2 0x1fba012c51109d6 0x944b740bb81be 0x7a2012c51109d6))) (q (q (w 0x16c04143518362 0x78c02d878a877f 0xa6c4a2841183ca 0x14ce11a84ea8917) (w 0xa5a31bc64d0a59 0xe8c1c5464d8466 0x1936115864c8f17 0x1a7241bc35f0da1)) (q (w 0x1a02497c4270852 0x1a2a4a0c6e707ca 0x12a426849438852 0x25be28d855892db) (w 0x25ee291818b04ad 0x24bc34984350dd1 0x1f263e486d292fb 0x19324bfc2230e25)))))))) (q (q (q (q (q (q (q (w 0x6bc49d4981835e 0x26160d7849e9307 0x1b1232ac4f30ca9 0x260416f498789da) (w 0x10343c549898566 0x1e2e27584ef0a36 0x258e4b1818f03cd 0x2544013802d03cd)) (q (w 0x155c12a82511317 0xd243b38446931b 0x106a4c7c3af10ea 0xd924c8c3290246) (w 0x18414c499385da 0x18611882390ffa 0x15524cac2b705b9 0x13424c7c551131e))) (q (q (w 0x12a42a849978906 0xbba4cdc29f1333 0xaec4cc499d86c6 0xc7c18a8704933f) (w 0x17c61ef85f09343 0x268e255848505dd 0xd161a284b10935 0x1a0a4d2c275122d)) (q (w 0x19fa341c3db07ba 0x1a0e34186df07ca 0x1b7e33e83dd0d95 0x15124d3c23104a1) (w 0x1740f147358e6a 0xeac471405d83ce 0x236a471c53b0a6e 0x16d42fc415b82b6)))) (q (q (q (w 0x236e0d787fc8bf3 0x4124d4c50d05dd 0x13cc11e41058192 0xa1c2a380bd041e) (w 0x163c2e8865b0276 0x143c17740bd8552 0x22f413e81049357 0xba417683f8935b)) (q (w 0x16602c8346935f 0x23221a3c44f0e9d 0x5a44ba474f8a2e 0x24f60ba893c9193) (w 0x10da41ec5171079 0x145c42d44378a06 0x25d6076897a90b7 0x22da3fac3dd0fe9))) (q (q (w 0x148c0ca45f78bee 0x246e0b6891a832b 0x1f20b7c16f1135 0xb7203ec5610aee) (w 0x139c2304577846a 0x9c433489b88e6 0x25ee0c5819290cf 0x4ae00380090255)) (q (w 0xb724d8c4210831 0x60c0f349b384da 0xd0419549b580e2 0xc0618083d08683) (w 0x93a4dbc18d07d5 0x123a4dcc027045a 0x6d244fc477113e 0x126c24c806580ca))))) (q (q (q (q (w 0x1e1c0328886836b 0x2fe05f85a880cb 0x14da443c2390a6d 0x255a45fc517117e) (w 0x6341a849578a42 0x26f60d7848a9377 0x4b24cfc235133d 0x2c414c49bf8162)) (q (w 0x270e07487569383 0x251414d80630259 0x146c1c18828938b 0x271e28e84ec9053) (w 0x7924e4c83b0a71 0x86c14e49cb840a 0xae410d8294939b 0x273e04081e8852b))) (q (q (w 0x89c43e802d04a5 0xf4c18a87cc90fb 0x103c4e243d3879a 0x23de47b84de8f9b) (w 0xa524e8c18b03d1 0x6cc00642958242 0x1d5e075875693a7 0x26c24eac18d04a1)) (q (w 0x86c12949d786ce 0x100432a854693b3 0x115439788e68cab 0x276e09384108e5f) (w 0x18fa4eec51b111d 0x18fe13283df01aa 0x20d24efc2110489 0x14541e0853b046a)))) (q (q (q (w 0x1cd426e49e18906 0x1cf639e88e68e6b 0x16a24b1c55712c5 0x7140d0830f07ae) (w 0xb443848457067a 0x1854046808f059e 0x166c2ca85790bb6 0x23e22786cc811b)) (q (w 0x1a4a0d0c21d04a1 0x55438d81c58216 0xcf62418030861f 0x15e6160850b1331) (w 0x166e28884ff0a6d 0xa5a0e2c1190389 0xadc2a845a9856e 0x60c0d381e28d27))) (q (q (w 0x37c068867e93c7 0x52c02b806e8cff 0x34c35549e5829e 0xb7a33cc67f0cf2) (w 0xf4c20c467f8582 0xf4e22783830fca 0xc4e1898319068d 0x56a1a3c0df048d)) (q (w 0xc9c24e46ab8216 0x279e12e88788fcb 0x2752073c0e301cd 0x270400649e98aae) (w 0x94c016823900c2 0x8c42ab823504a2 0x265c24188e293d7 0x7c403b879093db)))))) (q (q (q (q (q (w 0x115427988b493df 0x80417048b58a8e 0x271e11389c685c3 0x5524f8c59502a5) (w 0x17aa4f9c11900ee 0x9ac43c49f5885a 0x14bc38082ca90f3 0x10c421685ee8597)) (q (w 0x27e6194849e93ef 0x9524fac43113e9 0x6224fdc19101ca 0x98c2b441898036) (w 0x27f6250854484c7 0x1a423d9c7b31245 0x12942ee4923886a 0x28061ae863093ff))) (q (q (w 0x1faa501c1150ab5 0xcbc2f74a058906 0x1f9625587e4940f 0x1952504c1070839) (w 0x14e232ac65b0f12 0x28362808a0b84f6 0x156a507c25d0489 0xc1c2f34a1181b6)) (q (w 0xe7c04d80151427 0x115c2a3833b008a 0x4ec0aa815308aa 0x15bc30e8659027a) (w 0xa1c2ea85cf0b22 0x2856154810b086a 0x285e116822b0f05 0xb4223bc49308ed)))) (q (q (q (w 0x26621afc35f0e72 0x286616287398a0a 0xc76190831d09a9 0x65a50dc8850ecd) (w 0xb1448541978052 0x245621489149217 0x154a3ecc7d90c41 0x173c3e24a1d89fe)) (q (w 0x20742694a1f8bb6 0x2886279894c903b 0x117c03284cd0061 0x1960888a028063) (w 0xb7a501c0d71421 0x109c2a34a1184f6 0x158c2f2845c9447 0x14ac186876e944b))) (q (q (w 0x1dbe331864b0a5a 0x1e2a513c4a909a5 0x1952277c4ef0172 0x94a3c5c4270232) (w 0x1e2a299c51d0a66 0x203a3c5c1190eb2 0x18241f3480f8a2e 0xd844ce43e78b4a)) (q (w 0xa14053821686c3 0x1744c546098512 0x262e0c6895704a2 0x267611a82330aa1) (w 0x14224c6c05d1319 0x3840064509911a 0x287418f88749453 0x1f1a2cdc7730b36))))) (q (q (q (q (w 0xd8c26a4a1d86c6 0x287443b4363890a 0x8b41198250890b 0x28ae3a3871a90ef) (w 0x20b2471c8e309a1 0x145c13a84830406 0x1a6427a869c84eb 0x1a7612f82cc8d33)) (q (w 0x14b22e1c5c30431 0x28b632582cd0a82 0xa6a517c3b508a1 0x1142518c1af0572) (w 0x28c61da8a31024a 0xb3c12d81f50301 0x7e40464a33859a 0x27d451982ad0ad2))) (q (q (w 0x18542ed845713ee 0x5f2156c8ef0b2a 0x7c43da4a319462 0x176c2ca88ee8f6b) (w 0x28cc3da86c09467 0x28d636a86a912e2 0x1cb41ac825b12cd 0xab606f82ad0f22)) (q (w 0x5645188a350d3d 0x28c61b684de92cf 0x9540d3818303b9 0xa7c08380cd0536) (w 0x167c167815502ae 0x16ee2ab85e30b76 0x1cb400e84b705f1 0x14a427a8541014a)))) (q (q (q (w 0x169423e85fd0be6 0x1dec4e6401d85ce 0x155c3ca898d0316 0x7426a45a5824a) (w 0x10b41aa835d106e 0x194c22a84590862 0x7c42dd86070c42 0x761fe85a50d3e)) (q (w 0x79c0f2818b0ef5 0x7403889710d3e 0x1b042ab8795145e 0x62c4c6401d8daa) (w 0x340d682948b4b 0x7600e86d6852b 0xa522f9c5570e31 0x8242f985570f2a))) (q (q (w 0x1442fa401d803a 0xa561ed86d480a3 0x5640be8967003a 0xb342a08454803b) (w 0x176c30a85418a5a 0x17f62cc85950dfe 0x18742ed864b0a81 0xd1a2a0c5cb0262)) (q (w 0x86238cc8ef136a 0x1414f85c111fe 0x5c10780a70532 0xd1c12281070092) (w 0x150406f88ef1062 0xa04334825f0bfa 0xf6c335867502b2 0x7600e866c800b))))))) (q (q (q (q (q (q (w 0x176c3ce859510c1 0x170612c81eb05a2 0x259c002c0050ce5 0x19d614a84548cd7) (w 0x7600e826f0cd5 0x702335c2231239 0x54c09e80dd01b2 0x1abc335810702aa)) (q (w 0x167c2c9865b11ce 0x246c22a86210c2e 0x9a43448435055e 0x1aba0e0c3db04be) (w 0x1a24157866b11fe 0x1c40c187168b27 0x17f42c988ef068e 0x1a2443083db0a82))) (q (q (w 0xf6c0e085fd104e 0x7ac26a86f08383 0x14bc168847d0992 0x16541aa86ff0bb6) (w 0x13260a987ff0b32 0x1eea0e0c1c10dad 0x70436a459380e2 0x19ae00e817302b2)) (q (w 0x46e2b0858b0235 0x15041a381db02ad 0x1aa412f80df0bfa 0x162e36b856187b6) (w 0x19ac34f86af8daa 0x1d42335c1590d82 0xa5c094829f12fa 0x7940f5821b053a)))) (q (q (q (w 0xf6c00681ad00fe 0x1bc62f985570f2a 0x16543bdc0cd10b9 0x86c2ed8253053a) (w 0x1fc0f281eb059e 0x1a6c00682af035a 0x1e542f986f10dea 0x3944e946f18aae)) (q (w 0x1e5410d8253053a 0x159449647bb8aae 0x54c03c807b01b2 0x167c3dd810702aa) (w 0x10d448d84550c42 0xf6c378869f0d1e 0x19542cb485d8dae 0x33409481530dce))) (q (q (w 0x89c43e8253001a 0x25a430c1070aae 0x16c02b85db0c72 0x220c006859506aa) (w 0x33407c80e502a6 0x24ca04bc10702b2 0x340968191082a 0xb3c0ea815481f3)) (q (w 0x218c30885e30b3e 0x3e409486e706da 0x25c12982550526 0x1eec08388610de6) (w 0x1bd434d8435055e 0x564378869f10ba 0x25e2ab879502e6 0xee44738367130d))))) (q (q (q (q (w 0xa640668239053e 0x3e6364855704a6 0xac40d184651449 0x239c29684dd0a52) (w 0x83c11386c509ea 0x185c32d86150cc6 0x10d422a86190dfe 0x94c3bd80f88347)) (q (w 0x18842cf85570346 0x185c32d86150c02 0x1a3421a83db08aa 0x19ac04b86c70d92) (w 0x25e00e817302b2 0x1a2434385c10e31 0x209c2fe85410ac2 0x1b04137825907b6))) (q (q (w 0x1324083879c81f3 0x1b241ed825901be 0x68c13786b28347 0x5cc04b86d501f2) (w 0xa6200ec159003a 0x11406040978572 0x1e6c09e813b09f6 0x1fc42ee858f055e)) (q (w 0x196c2ab88b4808b 0x3062ca86150b2e 0x1a7a07cc1af0d3d 0x1c40c181d103ce) (w 0x29c2e141a383d6 0x7464b880f8814f 0x1aa158c38d0839 0x14e402c83f3071a)))) (q (q (q (w 0x88c1188221029a 0x155c1da82b90192 0x16600e8173012e 0x19ba035c3d5128d) (w 0xc142168427055a 0x18541dd845508b2 0x23bc2cc85950c06 0x8c429c409781be)) (q (w 0xab6208869e8443 0x115422c835d13ed 0x74c0f1869e871b 0x150a232c18303d6) (w 0x27dc2f784570672 0x1d22264c3d907ae 0x109c17880710066 0x3f422a83bb012e))) (q (q (w 0x60c23283d501f6 0xa4c11882490a72 0x5cc2ab8281041e 0x180c2b580df024a) (w 0x20c42ca86150b32 0xb42019c159020e 0x119612d809783f2 0x11942b484c90719)) (q (w 0x12fc31844c98cde 0x150c19783d907ae 0x109c403845508ae 0x8f427981c30992) (w 0x4fc09281730066 0x165c32d87890282 0x20c42ca86150bb6 0x1643548159020e)))))) (q (q (q (q (q (w 0x1d8c4184033803a 0x9f4019405981be 0x32019c6d7003a 0x48410d825301ca) (w 0x234c2ab82770f2a 0x1cb2019c033003a 0xabc347413f80ee 0x70e21a868e8283)) (q (w 0x132635488310182 0x150641881410181 0x150434482af0991 0x41c00e81590386) (w 0x7413e86d70066 0x18840d1882a8993 0x14e41ea84550ea2 0x15062ab820f0462))) (q (q (w 0xf543a881d501f1 0xa7414c82390a72 0xabc06088ef0a82 0x150606f85570d1e) (w 0x273a2e0c1af1159 0x70c2a045c3835e 0x7401984c902b2 0xce00e827d0d52)) (q (w 0x12d436785b10da1 0x120c36741c3896e 0x8b449844c98da2 0x184619f88ee8b63) (w 0x14e2019c0330dad 0xa64129823901f6 0x18c610d82770aae 0x18e614b80e5123d)))) (q (q (q (w 0x19ae2ab879504a6 0x3ec14887fd0a71 0x155c13b82530cd6 0xcc318c6310436) (w 0x41c48e4033803a 0xce01986c08cd7 0x4fa00ec6310039 0x1ac461413f83e2)) (q (w 0x10d447784830b2a 0x1a3c35486cf0da2 0x1b5c2ab84b7096a 0x792035c69f12e2) (w 0x19b2318c29b05ae 0x220c3c18687906e 0xa3e06f8107051e 0x3040f2807111dd))) (q (q (w 0x24c414f82d7051a 0x10d43548159051e 0x5d413f868f02f2 0x5d40ac806b0dae) (w 0x10d433a428d82f2 0x165434786d70c2a 0x25c435488ef051f 0x41c0e886308d8f)) (q (w 0x167c477883100e2 0x1b5a0e8c1590c42 0x19d4318c68f086a 0x1bc40e886a88de3) (w 0x5d40ac86c70d3e 0x1c4a0e8c28d02f2 0x20c2146c0c1053e 0x1b5a335c1590cd6))))) (q (q (q (q (w 0x19ac354428d851a 0x9fc0ac828d0cd7 0x5d40ac806b0c62 0x1a7a035c1d102f2) (w 0x167c335427f8d8e 0x56413f86f10c42 0x5e40ba81d100d6 0x74625b86ce80d7)) (q (w 0x4342c6427f8d3e 0x94c31c8298851b 0x9cc3ca82b30436 0xce019806b0aae) (w 0x14e41ea86110d51 0x16362ab80770462 0x1cc054846b1145 0x9244b983bb00ea))) (q (q (w 0x180423288ef1062 0x18542f1859f0b9a 0x1aa422a80df0c42 0x155c2c6822107aa) (w 0x1b043368421041e 0x3e2232c03302b2 0xd642f3458d946a 0x18e612f86d48c23)) (q (w 0x50c14d81590b19 0x1194019817d028a 0xf6c12f85c48b1b 0x1b2435986f501be) (w 0x11942c680048b8b 0x5642a086c0800b 0x102c21086a902e6 0xcc00281730892)))) (q (q (q (w 0x102c2d844658dae 0xcc00281730892 0x1a7c2b086d4800b 0x11942e286c1000a) (w 0x5640198421041e 0x15840e0869e800b 0x50c14c44658d82 0x1d443604145828a)) (q (w 0x1c43f181eb0a83 0x1154310859f11de 0x1134354842102b2 0x14e41ea83a901fa) (w 0x8e414f817d0aae 0x514224840b0532 0x1b5207ec033000a 0x162c34f444d88ca))) (q (q (w 0x1b0422686f50382 0x140a2815901fa 0x102c3ce40058066 0x1411581450892) (w 0x1aa002c01d0066 0xa6200ec0050436 0x1124205801d0566 0x16019800502ea)) (q (w 0x7622a84270d99 0x14dc1d4831f07f1 0x12d436840338a72 0x3f62ab885880d7) (w 0x155c285827d0a71 0x16ec12c863a828b 0x19c20e0c1f10bc6 0x27ac2a844498952))))))))) (q (q (q (q (q (q (q (q (w 0x9bc129444d8576 0x10a414644658aae 0x13cc2108636851b 0x18422b0c5510aaa) (w 0x115c08b83e107c6 0x165430e815508aa 0x176c2f080db01ae 0x162e03b87b513de)) (q (w 0xf841f183570bcd 0x115422b807901ae 0x165430e894902a6 0x10a40f985db0bc2) (w 0x36c4f84357821a 0x4340f983570bb6 0x5f421f88ca83e7 0x133c04a896c86af))) (q (q (w 0x1ac36784830952 0x102c14c4095896e 0x2541ab458d8aaa 0x1a7c00283b508a2) (w 0x12d425486d0812b 0x16c61aa8a2686af 0x232c0a283f50ecd 0x49443f85528b77)) (q (w 0x1a7a2e2c43f057a 0xaec2b0461186ae 0x1aa436a825f07b6 0x254360861102b2) (w 0xca424e4095800a 0x19ae1ab85548c23 0xaec34f88d10816 0x25451780050ce3)))) (q (q (q (w 0x12d425b84c8812b 0x1b1e22786ca8993 0x21fa379c05b0259 0x132439547138572) (w 0x1c6613e869f0aae 0x1d2604a86c708a2 0x2407180b9079d 0x97c2c543cf825a)) (q (w 0x1b5433684270b17 0x23c36b86a90d82 0x1d8e363815908a2 0x54c03d80d70089) (w 0x1fc42ed859502aa 0x1b54347825f021a 0x23c36b86a90d82 0x5cc365844f12fa))) (q (q (w 0x56407887490ec6 0x265a022c69f012a 0xd5c03586cf0412 0x3c6022869f096e) (w 0x19b42c584210cd5 0x23c35486c10daa 0xaf42e284510b17 0x3c434f815902fa)) (q (w 0xfc40a240f1808a 0x286c2aa466b8d96 0x10cc21785ee8ec7 0x24c0738102885f) (w 0x134c4ce80610476 0x154450e83d5131e 0x12dc1ab86cf0ac2 0x1b4415d86d502b2))))) (q (q (q (q (w 0x1b54347825f03e6 0x56404786a90d82 0x3c433586cb02e6 0x11604a869f008a) (w 0x1b2a049c21b1385 0x117c2994095812a 0x2ac10a40e7844e 0x1b4c27a84dd09b6)) (q (w 0x12dc367845d01ce 0x1b5c36a823f0502 0xd643b685e50b7e 0x7422b83e107c6) (w 0x109c0e086210c8a 0x1b54336808f0dae 0x1a7c0748971089e 0x7ce1ab844c81e3))) (q (q (w 0x56407884338d3e 0x1b0404a8749008a 0x19842cf894881e3 0x1b4c39f88e703aa) (w 0xabc25b86cf01ce 0x1b54047868f0dae 0x3a42b0c44f12fa 0x1d2434f81590866)) (q (w 0x3c40b98045012a 0x37c09f40458d82 0x73c1674095854a 0x16542e885db0512) (w 0x25436b40f18b2e 0x1b2c35486b70cda 0xa7c09f409582b2 0x1aa4336855501be)))) (q (q (q (w 0x11440be843f06ae 0x1a7c04a86cb02b2 0x10d40e14095808a 0x200a219c6d70d1e) (w 0xa8c347897701e2 0x1aa406f86b70d1e 0x5cc3a4c6cb0cd7 0x11434f8159012a)) (q (w 0x3c40aa40958d82 0x245c07d88be8ef7 0x12dc03586cf0906 0x25604a869f04ee) (w 0x824128846f12d9 0x155c2a88231036a 0x76414447bb858a 0x76449547e38b9e))) (q (q (w 0x464078871b03aa 0x249c1c647f1854a 0x3742ca861d02aa 0x259409f85db0bc2) (w 0x10fc438482b854a 0x19b441586d710b3 0x11440ac817d12e2 0x1b541ed806b0d6e)) (q (w 0x11436580950d3e 0x7540ec87ac812b 0x25dc15180f102aa 0x56404a81730d1e) (w 0x256022869f0d6e 0x1b02430ca270da1 0x19044a64095812a 0x116c2cb84f30da6)))))) (q (q (q (q (q (w 0xcf438e88350bee 0x1ac354808f0d9e 0x25c41f88557096e 0x9dc11089c28bef) (w 0x1a7c2ab83f10bee 0x1ed4351871c8443 0x1aa436a808f0cda 0x9643dd45f792e2)) (q (w 0x16541ab85db0c76 0x1b3c3f8871d0dae 0x12dc035808f0cda 0x8842fb87b592e2) (w 0x11434f81590d6e 0x1b5a0bec09502fa 0x1b3c3f888350a16 0x88625b806b011e))) (q (q (w 0x175416781cd0511 0xcec50941cd8bc2 0x115c22a839b0136 0x187409d813d0dd6) (w 0x10a40e685910ade 0x23c0e2868f0546 0x1e6227807b00f2 0x1a3c04dc2a301e1)) (q (w 0x1e62278079061e 0x56435b808f0232 0x5cc04a80450d3e 0x1e9a022c6c102fa) (w 0x176c12482cf041e 0x2562cc85950ad6 0x1ab209dc4830a75 0x11da0bec6d901be)))) (q (q (q (w 0xd5434388570906 0xa6c04686d50d9e 0xa7c12f8183030e 0x23bc09f89ef012a) (w 0x5a42ab86a901be 0x25633681f112e2 0x2540c3c12511a5 0x1a7c22886cb024a)) (q (w 0x17ac1eb8454812b 0x6041ac835d085e 0xaac12d808d0ad2 0x165409f89ef0c2a) (w 0x1aa447781f101be 0x1b2c4b8866d0d1e 0x23604a869f02d2 0x1ac36789eb1409))) (q (q (w 0x4fe34f8277096e 0x176c16783570f41 0xd7421781090b2a 0x1bc41ed84210e12) (w 0x188409f86d50cea 0x19b434781f10382 0x25404686cb12e2 0x71a046c1690d3e)) (q (w 0x2562a185470672 0x16640e9856b068d 0x5a406f88ef0f22 0x4fe3aa83468213) (w 0x51c29c834f1179 0xae42ab87130296 0xb420a3c0c904fa 0x7060b4813f827e))))) (q (q (q (q (w 0x1e442cc81d30b91 0x51a0e3c16902ae 0xabc36b4147824a 0x16ec0e6c68f0866) (w 0x76c0e04147828e 0x1b5412f810903aa 0x1aa43658169028e 0x42634f804508a2)) (q (w 0x4b20e0c55713f5 0x320e9c0070012 0xc3e09482ab824e 0x1a7c0b4814708a1) (w 0x19c442e4147808a 0x1b2c0c381470daa 0x11440b4808d0212 0x20c2046c10904de))) (q (q (w 0x1aa436b82a501e2 0x1b2c34f81690d6e 0x14e2078c107011a 0x26b445e803f1352) (w 0x8e40a541098aae 0x108413e8a050192 0x1b5c36782a50386 0x11425b806b0d6e)) (q (w 0x3c404681690d3e 0x114442c806a81e3 0x3c40e1c69f028f 0xcee036814881e3) (w 0x7420a4c0c90291 0xf5403589170906 0x1a7c4b8866d1056 0xd1e36b86b702d2)))) (q (q (q (w 0x3fa084c2770211 0x34072803b0192 0x1b40a48123023e 0x11441a38109087a) (w 0x9dc04686cb008a 0xee34f814701e2 0x1b2c34f81690cd5 0x732022c03b011a)) (q (w 0x552078c69f02d2 0x1adc4bb868f0136 0x142c502409b82d2 0x3c425b806b0d9e) (w 0x1a7c01d804504ee 0x1a7c0b486ae8077 0x1a7c3a481c30d96 0x1364142404582d2))) (q (q (w 0x14a41dc82c90c12 0x174437f86030a5e 0x5a40ab85970b32 0x5a43bd40f187b6) (w 0x4243f185da8213 0x27da091c169059e 0xeec03d8305124e 0x176c30087510e5a)) (q (w 0xb3c2f0861d0e12 0xa120a3c2a502d2 0x94c10781810352 0x5262ab825904d2) (w 0x27dc0a483090595 0x33406e8565124e 0x173c30e8709028e 0x176c2f081150222))))))) (q (q (q (q (q (q (w 0x5a416787510246 0xeea0a3c2a507b6 0x166423f860305ea 0x18ac06e815701e2) (w 0x5a449685a10aca 0x7b41ed84b7096a 0x4440e781d503de 0x51c0ea8109022a)) (q (w 0x1552078c23f054a 0x51e14f82a312b6 0x1ac0b4886f0ea1 0xb1404d41498d3e) (w 0x5240f581d50ec6 0x3c436b8357028e 0x1ac35b86d507b6 0x11422886cb0d3e))) (q (q (w 0x14201dc08d0076 0xd9c1ff8401065e 0x13d4369845f09d2 0xf8c1f0809509e6) (w 0x155c213845508ae 0x177432d85db0c16 0x14aa022c5e10c3a 0x2874279898f112a)) (q (w 0xaec36a858b0aa2 0x1bfc02286d706ae 0x23c03584b50bbe 0x14636a84b70d9e) (w 0xf842018a0708ad 0x17f43c4861507c6 0x44c0aa85970b2a 0x5a42138623125a)))) (q (q (q (w 0x263c430408d83de 0x36c04686d706ae 0x7543368363038e 0xb4431d829f03d6) (w 0x1aa412f8051059a 0x23c03584b502d2 0x14636a84b70d9e 0x9643ca81c10019)) (q (w 0x1b5c458804505a2 0x12d42ab81f30ac2 0x1b5425b86cf011e 0x1b5a04dc0e90d3e) (w 0xa7c167804503e6 0x23c25a81690136 0x1a7c36a84b70d9e 0x410a84dc8137))) (q (q (w 0x13d4164808d0ede 0x168431589290b7e 0x270a046c1ed03de 0x151c12c86590ae6) (w 0x179422e808d059a 0x114369892909ea 0x7cc36b80e7084e 0x8fc074809b03aa)) (q (w 0x1b3c38c86d500a2 0x1a7c25a84b7011e 0x116140803b02d2 0x1adc36a83f10441) (w 0x11401d81690d3e 0x1ac1ab848480a3 0x1b5c25b808d8d9e 0x17dc08c82a500f2))))) (q (q (q (q (w 0x23c29281690d6e 0x754091409b853e 0x39e35b81190212 0x26e34f808f0136) (w 0x5a425b808d0f69 0xa7c0b480790dae 0xa9434f808f0232 0x114028809b0d6e)) (q (w 0x1a7c04780e70076 0x155201dc03b008a 0x12dc1ab86cf1152 0x14613e8774808b) (w 0x1a3a03cc4ab1085 0x18e4354408d8572 0x155c11584ea8137 0x3c62ab859c81cf))) (q (q (w 0x1b02084c3670839 0xbcc1b7403b8076 0x108c21285f51016 0x48e1b68401080a) (w 0x5520a4c15f0d19 0x27cc33641a98216 0x70e13c867e8383 0x71e214873b1291)) (q (w 0x7360af81670ccd 0x155c116823909d5 0x7b6159864e839f 0x1b3a0f9c1791121) (w 0x84425b86d30062 0x1aa436b868f142a 0x24f40e6869f0d6e 0x70c0f982e30aae)))) (q (q (q (w 0x57c40140318076 0x1a7c018806a842b 0x1b4c51085508063 0x6d422d845f0582) (w 0x2802110c6b70952 0x11541cc8339037a 0x151c2a4828908ae 0x88436b82a9086a)) (q (w 0x1744320865b0c2a 0x1b3c0aa85970b2a 0x1aa434789770cda 0x12d425b806b0d6e) (w 0x5e44b8817502b2 0x9e401d869f0062 0x1ac34f40318076 0x7b60bc81ec8443))) (q (q (w 0x120c24483cf0531 0xfc4159823100c2 0x206c22880f10e56 0x1436540f18aae) (w 0x3c422782b305be 0x167c0aa40f18af2 0xb2c31084548597 0x2704020810307aa)) (q (w 0x74c223812d05d2 0x56414c858d020e 0x184287823b0462 0x15542a882df0842) (w 0x7b44b882b70952 0xec34f80311036 0x13d42fd837480c3 0x17d404a876d0006)))))) (q (q (q (q (q (w 0x201c20084550722 0x16543c4865b0c2a 0x4341ac835d0b2e 0x19b404781c71292) (w 0x25c436a86d70d1e 0x14363845112fa 0x18415982df02b2 0x7b425d881b01e2)) (q (w 0x9e401d869f0062 0xe34f806b0076 0x25c4365828f02ad 0xc649e81cc800b) (w 0x24f411c8a050009 0x33413981f30062 0x8b44e18253105a 0x1a7c13985570582))) (q (q (w 0x1a7c035803b0006 0x12a41188550800b 0x1b5c50a868e80c3 0x18410540958d6e) (w 0x11444e1820f012a 0xb7c0bc81590fee 0xc139800505ba 0x187422b40f18076)) (q (w 0x60c0ee83550b72 0x118412881a70f8e 0x1d9c2828231093a 0x15542a884210812) (w 0x1a7c2ab84a9036a 0xb740f582df02b2 0x10d405e8596825b 0x1b5c347897702ae)))) (q (q (q (w 0x155c12980cd0d6e 0x3c409681590fee 0x1a7c16f817912e2 0xec0018273000a) (w 0x2f41078094817b 0x25c40ac87f7025a 0x9cc00282df02f2 0x3c434f803b0006)) (q (w 0x1142002c69f00d6 0xc3c14c40938126 0x24c04ac21b01fa 0xc13980050566) (w 0xcc2a940038076 0x5a40b2867a800b 0x1de44df82528077 0x24e2ab821b0532))) (q (q (w 0x2f60b2815f0ced 0xb7c16e820702f5 0x19f41f286d481e3 0x9b416080f0825b) (w 0x7b60e5800300d6 0x27ca17ac12d08a9 0x1adc17a86cd0e16 0x1134210843f0cda)) (q (w 0x1b3c4388579090a 0xc25b806b06ae 0xc3e0f682c30396 0x56419cc26d05bd) (w 0x7b4161830f068f 0x9c448241ed8d82 0xd3e21386d6861f 0xdbe34283e50de9))))) (q (q (q (q (w 0xdd60e580030259 0x25021c8c08f0d95 0x1b821ccc683089e 0xe6e4be844f1246) (w 0xf3e33e89770fcd 0x102631083ff8b3e 0x10ce0e580030722 0x1152226c4350d35)) (q (w 0x70435b44778c62 0x11522b0c6210b3e 0x162e2b08573869e 0xdbc2b0842705e9) (w 0x162e0e580030b16 0x216c4d2823104e9 0x9d62b983d500d6 0x19f22b0c58b0ac2))) (q (q (w 0x25c41c8858b9206 0x72c00186210b3e 0x162e2cf858a8b1b 0xbe4000803501e5) (w 0x16642c284b70776 0x34c2c085e902ae 0x19f41c6835d0eda 0xcdc36b842d0cda)) (q (w 0x162c303845908aa 0xc36f81cb0006 0x25c41c883b50396 0x5dc2b0858d026a) (w 0x9b416e82df02b2 0x4078806a8003 0x60e5800304da 0xe441da818708a1)))) (q (q (q (w 0xd60e5800302f6 0xd40bb80950125 0xdba01ac2df0002 0x9d4049c2f5084e) (w 0xd40e580030ae6 0x113437a403585ba 0x24e0498572812b 0x1aa01ac26d0069)) (q (w 0xb2a078c2dd040e 0x25c40bd88d3020e 0xb7c0e5800301e2 0x94c07e80ee81e3) (w 0x188413680f081e7 0x61a38001006a 0xfe417684b10369 0x11bc50284870782))) (q (q (w 0x94c416885b0a6e 0x155c116823910ee 0xd600081cb0006 0x72c001839908ed) (w 0x24bc1ba845481e3 0x1bac35b40f181e2 0x3c431084330b3e 0xafc1168253019a)) (q (w 0xacc01a80010aae 0x2f201ac26d0002 0x72c0018035057e 0x59433240018002) (w 0x4360403582ce 0xcfc375400183da 0x1fb436740f1884e 0x14341fc4187896e)))))))) (q (q (q (q (q (q (q (w 0x1adc07886cc83db 0x9d60bb888081e3 0x61e1638001030d 0x6d219fc0771201) (w 0x1d7437543478952 0x109c051436f91f6 0xdd637186ef0dda 0x24c37489410039)) (q (w 0x1b5c09680f0803b 0x1afc08c86e88127 0xe361a4844481e3 0x10ce07580ed0019) (w 0x70635b81c10d99 0x1adc226c1190d99 0xbc1e187da8ac3 0x1a2c08686b88787))) (q (q (w 0x38607087e88b03 0x20a22c5c2a90e5d 0x9c445f458d889e 0xa601489b88b23) (w 0xf4a2d0c0b31381 0x144c19e43d38a36 0x16e60af8a14867b 0x13a22ddc7cd0535)) (q (w 0x2382274c45f0a32 0x14844c545198a22 0xc6e18c831a8b93 0x209a146c15f0519) (w 0x57c0e3416d82da 0x17d61758992838f 0xae433802b11e9 0x214a2fbc26d0cfd)))) (q (q (q (w 0x89400645fd824a 0x18ae37b86d08c13 0x2cc07746398fda 0x1a7c13687828167) (w 0xacc31dc1870c72 0x18c432d89208c9f 0x11dc30b86b70d1e 0x25448744778dae)) (q (w 0x10d434c40958dea 0x1982333c5490a8a 0x564365866707fe 0x128404a86d70942) (w 0xb5c14f815907d6 0x18e431d864f0d06 0x25631d87ed057e 0x1fb41f584a108ed))) (q (q (w 0x93c0148a2887ff 0x102014c1e700ba 0x9342ac431d863a 0xa40c5831d0206) (w 0x285c11b83ff07aa 0x1a7c04a817902ea 0x18ec16a82d70c9e 0xa631c8159030e)) (q (w 0x1f5431582d30671 0x5d6136893e812b 0xa40c380950d3d 0x93610187d4812b) (w 0x61c01480950d3e 0x2561ed86e08053 0x1562014c7710051 0xa601482d58a46))))) (q (q (q (q (w 0xb5e14582a70355 0xaa418ec10b050d 0x61e0c3869e8673 0x159a1ffc2c11365) (w 0xffa23bc42f00e6 0xa431581870406 0x59c22540298fda 0x18e60ef834482cf)) (q (w 0x211a31dc0eb0ef9 0x3ac0ca464f8652 0x225c5114195844a 0x182414c466b884e) (w 0xd9c21088328c13 0xf3220fc41f0836 0xf541ed86cb0a46 0x19d6058800c8ce3))) (q (q (w 0x13b233bc1b113f1 0x89414e467b86f6 0x1bfc262467f835e 0x131631086190bc6) (w 0x116426384c30c79 0x148c4a944c5898a 0x5260b481488c7b 0x1822342c1690d81)) (q (w 0xe841804609857a 0x2732180c38f05d6 0x1fc4e5468b8366 0x6560ca800c8d37) (w 0x28c30484290d29 0x1b6c37683db06ea 0x1a2c34f8195096e 0x1a5633f800c8c13)))) (q (q (q (w 0x18263b8868b0c12 0x182437184b70d41 0x1b4a304c68b0d2a 0xc044a9468b91f6) (w 0x25e13480968603 0x1adc36981190245 0x182c34580dd06ea 0xf6c2b986150c02)) (q (w 0x24a091c0430d96 0x148c18080cd01d2 0x9fc0d887b70246 0x2c304862b08c2) (w 0xa9433540938ee2 0xc0623385288247 0x186430086ff11fa 0x13d421384550c2a))) (q (q (w 0xf6c35d86bd0d7e 0x1f2409186c086eb 0xdd41ed81238dae 0x15ce30480290d96) (w 0x12a424c88f90655 0xcae1a1832a8c13 0x12a4304c4990c12 0x118431580930ae6)) (q (w 0x24e366877105aa 0xb5633f864f0d29 0x286a2b9c5230c75 0x148c16a454d8a9a) (w 0xb56049827f0ab2 0x106c25084211225 0xc041db463b8932 0x176c2ef86010dfe)))))) (q (q (q (q (q (w 0x19b40b981008603 0x231c0f581f50f2e 0xc0c4fb85690602 0xe0405786cb05de) (w 0x19f40068385016a 0x21ca057c3670c62 0x1894316845d0f52 0xe04177830313ea)) (q (w 0x12ec1b380af001a 0x1adc152872f09ea 0x964134826b1362 0x1adc152872f11fe) (w 0x223427a863b0652 0x1b5c36084610da6 0xa4315809305aa 0x15cc33b800c815f))) (q (q (w 0x2bc1ea83db0d96 0x2be230809304fe 0x2ba05ac2311269 0xa22180c62b10e2) (w 0x1b044bb868f0546 0x15c43db81a70d6e 0x108421f84550c42 0x148c36583db0602)) (q (w 0x118416a80af0ab2 0x1dc4049862b0052 0x1b2421a868c8127 0x1ebc4c18194815f) (w 0x1bb405186da832b 0x1ba2051c4b70dc6 0x128414f84030cce 0x127c24d89450646)))) (q (q (q (w 0x196c051869f035e 0x115430a86170c16 0x41c006811d12fa 0x2522051c4610f5e) (w 0x6bc0f2859500e2 0x1cfc34f81eb02ba 0x1b6c36e8691096e 0xf8c36c874b0d86)) (q (w 0x654051809507b6 0x25604984610052 0x252051c3db0e5d 0x118404987af0556) (w 0x11843d78092812b 0x1b2c091837482bb 0x18f401480950d9a 0x57400680b90162))) (q (q (w 0x2e409941238126 0x57409186750ce2 0x162a091c0950126 0x1b14364868d015e) (w 0xabc44c415d8d6a 0x6dc14441958d1e 0x9a42dc8571042e 0x246c0b686bd0c42)) (q (w 0x1a6427a82af12f2 0x47c0ae86d7032a 0x1ebc083800d0132 0x15cc006409988c2) (w 0x2641ea83db0d96 0x8fc04a81230f5e 0x25623080930052 0x182204cc17f13c9))))) (q (q (q (q (w 0x118404984a90f5e 0x21c208fc62b012a 0x47c2548499081e 0x24c3158461012a) (w 0x184c22240938ee2 0x5a401486c0812b 0xa943c540938126 0x1974143411f8ba2)) (q (w 0x48e2f085d5059a 0x19ea015c0090055 0x15c4144415d8a06 0x85e3cc84da832b) (w 0x22ea134c70f13bd 0x46420042ab8906 0xc062fa838c85ab 0x1a92181c5e3118d))) (q (q (w 0x1d6432a437581a2 0xba41758444870b 0x117c1a6809485d7 0x1d6427640959152) (w 0x19841d183af0ae2 0x12841a68549088a 0x173c1c2438d8842 0x7ac46385db0bba)) (q (w 0xc0408c838d09a6 0x2722180c2a50842 0xd242f6438584b2 0xe3430b881c876f) (w 0x46421082a5023e 0x1b340b48301040a 0x2540e8869f0d82 0x1d1416a411f8a36)))) (q (q (q (w 0xd3424643018232 0x81c3ea438d8692 0x15a650b84ec896f 0xedc22283a3075e) (w 0x2540e8869f0406 0x47e36b811f0a36 0x47c28d80950c55 0x6560ca8660823f)) (q (w 0x165c1dbc5d10f15 0x162e28d8a0a8ae7 0x22122f6c20503cd 0x12a44424609840a) (w 0xd3444484468c27 0x23a2316c8a908be 0x83c3ec463b85d2 0x263c0ae8457053e))) (q (q (w 0xe34246844706aa 0x18ec28d84210952 0x47c31681190c56 0xb54366415d8d9a) (w 0x40c17a86150c16 0xc841b383c7045e 0x1c1427484eb0456 0x22a422f82fb0a96)) (q (w 0x1104177851b0842 0x47c4b7815d0886 0x57450c862a85f7 0x111a0aec2fb023e) (w 0x18ec411838d0746 0xbee28d84a91152 0xbec190c62d0c55 0xb1427242fb823e))))))) (q (q (q (q (q (q (w 0x146c25482ef0796 0x412272c4410886 0x232401d822b007e 0x22a422f854b09d6) (w 0x21d431581590a36 0x47c0ae82fb09ca 0x1396254860885f7 0x117c2a580e70209)) (q (w 0xfc272862b1152 0x1104177803b0006 0xbec46481490886 0xfe08f815d02b2) (w 0x18b43e984a91339 0x146c27f87730c76 0x1224243862a81cf 0x13fc29a80e710ea))) (q (q (w 0xfe08f851b007e 0x12a424682c1131d 0x18ec08f803f0c5a 0xd2073c11f0642) (w 0x41617a815905c2 0x22a422f8367114d 0x1854305862b05aa 0x47c28d8421020a)) (q (w 0x47c1618739127a 0x47c16187390442 0x39e01f80e70d9a 0xb82082c119050d) (w 0x13fc2c5415d82ee 0xfe08f803f01ce 0x111c31d862d0719 0x39e08f803f0752)))) (q (q (q (w 0x47c07384430fad 0x47c19080e7807e 0xb864ab862a82ef 0xfbc1fd89a10c55) (w 0x110c073803f0752 0x1152073c11f02ee 0x195c20041778292 0x18842b88119020a)) (q (w 0x146c0bb86150c16 0xb0414f84ff07aa 0xea4210895f0d9a 0xfc073811f09fe) (w 0xfc07383ed10ea 0x50436b403f823e 0x416111829881cf 0x47e17e818f08f5))) (q (q (w 0x122a01fc03f0d6d 0x50616681eb053e 0x5de1a683430f01 0x11141d183af11bd) (w 0x9fc01f851b02ee 0x146204ac51b012a 0x18b404a42fb8746 0x123415d898e85fb)) (q (w 0xc8604a863b0952 0x18aa0a0c14105a1 0xbf617e803f0642 0x1a7a190c2bd12fd) (w 0xfc15e8321008a 0x257a022c09505fa 0xfc17d84ff0576 0x193217dc095008a))))) (q (q (q (q (w 0xaf42cd896b0926 0xbec22184411072 0xfe04a803f008a 0x1cb2022c7910d81) (w 0x1f2436a4095853e 0x25d4075800c85f7 0x1e7a075c52304ae 0x255c12b8259041e)) (q (w 0x19341294257831a 0x9c0f442fd8436 0x896112824b001a 0x1a7a190c02713a1) (w 0x2ec354438d8406 0x144450640bb8d96 0x78c0cb81e4875f 0xae013802a832f))) (q (q (w 0xfee13889a70a71 0x1106006821d0ead 0x111613889a71409 0x1e003800b01dd) (w 0x2e1c980a90bcd 0x2a61ce809d0bcd 0x33c07a809d02a5 0x33e42f8972813b)) (q (w 0x11ea1cec32101dd 0x9c38b447b8a42 0x13960c6847a804f 0x1622a5c4f50fa1) (w 0xeea2c5c2110216 0x8cc2a9459b8eb6 0x155c28585390c13 0x18ee28b88dc8c5b)))) (q (q (q (w 0x14da31ec75d0771 0x144c155431f863e 0x193e38b869e8557 0xbfe289848305fd) (w 0x142226ac48909a9 0xe041d945098952 0x263a11bc237001a 0x145c18743818952)) (q (w 0x11844ce8772861f 0x14f21d9c8d50952 0xcac284899d0912 0x142c25484990f7a) (w 0x1a7c1d987b70362 0x14e21d9c8d503a2 0x18c19545098c9a 0xcae04d86c080c7))) (q (q (w 0x195e1ef80d30771 0xc9619285f90355 0x10140dc80530662 0x183c145828705aa) (w 0x138432286430ae2 0x84435441b98232 0x1bf40b187e68663 0x58c2f1859f059a)) (q (w 0x8e411684ec880b 0x4340ad45f98aae 0x80c159848a82b7 0x109c22a448b835e) (w 0x197611988868c87 0xb72333c81f0c85 0x6bc0a0467184f6 0x12b419387808283)))))) (q (q (q (q (q (w 0x19ee21484028ceb 0x19fe15d87fd0aa1 0x1c0a345c1af0f6d 0x134c26781eb08fa) (w 0x1a56092841c8d23 0xe2a287c50f0d25 0xe2e1d1840d0172 0x1e0a1d1c9bd0d3d)) (q (w 0xf642f7440d84f2 0x192c3fd469987ae 0x43c33d46a18bb6 0x3c0df87a2821f) (w 0x3dc168809d033a 0x12a43c041bf82ae 0x7d40fc85628cf7 0xd743b646a5859e))) (q (q (w 0x14843b246af86b2 0x6fe0df82cc8d6b 0x1740f4807f0419 0x7a402d82248d77) (w 0x144c09d42258496 0x1af621f817a8277 0x84435587470671 0xe60ce80388673)) (q (w 0x6761dd875b13bd 0x124c2d446bf81aa 0x138e27184e70d26 0x2312361c7d70765) (w 0x40a362c9df0eaa 0x1ff42a9403d807a 0x1b6e3df849a8db3 0x242205bc0b70de5)))) (q (q (q (w 0xd0236ec25d02c6 0x23dc1dc434180be 0xc22780ee8dc3 0x1bb60d7849a8dc7) (w 0xacc0d985a10019 0x155c12980fd0f26 0xfa07ec26d0436 0x1af422841b393ba)) (q (w 0xffc10080e501da 0x94405a85f704aa 0x115a2d0c26d0aae 0xd4403886870e1a) (w 0x8040ac85a1001a 0x95406681a107fe 0x108416087830bee 0x9b42ab8251016a))) (q (q (w 0x1e0c0c6862a8b43 0x1686160826d0b42 0x9cc17182010399 0x5d205ec0bd02b2) (w 0x2f634f80bd02b2 0x3a40baca1705c1 0x1192139c26d1386 0x9cc40c42e1843e)) (q (w 0x3340ba825284e7 0x167c13685570dd6 0x9cc09684550c42 0x16841a7869f017a) (w 0x2f607e86b70d3e 0x5d62ca86150039 0x26cc23085a10c71 0x255c50b822d043e))))) (q (q (q (q (w 0x9b42ab825504a6 0x9ce101862a845b 0x54a232c3db12f1 0x25e434745f792ee) (w 0xf6c2fb85950c2a 0x1b540ac86cb0dae 0xffc16e82bf01fa 0x9b411680cd04e6)) (q (w 0x1b5c31880c08bef 0x216c07d86cb079e 0x56411680fd0bee 0x8e415f829f07fe) (w 0x3ee136827305ba 0x1ba437283990e5d 0x17e442d86d5017a 0xf1c1e080e90736))) (q (q (w 0x8e407d83b5089e 0xffc16e829f057e 0x8b413681cb04e6 0xd3415840bd82b2) (w 0x114424e84b105da 0x16c2d081e100be 0x17cc074800d1376 0x172410181a1045a)) (q (w 0x27a410f818d0aae 0x210202fc26d017a 0x1b5434186870f92 0xa2c35b40fb88fa) (w 0x41c22c86210ae2 0xbb4037814d0d0e 0xcc24383d507f2 0x124c2a880fb10b6)))) (q (w 0xbc0d3878f08f6 0x3f40778007073a 0x83c10181a105a6 0x27a410f822f0462) (w 0x564116805f02f6 0x6342ab85c90402 0x17c26d017a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122607827943471),(1,14966702233),(2,626472924587570509999622258840),(3,117657945956491),(5,28110587807869520008265734),(14,12987642871351694524448),(18,1121530463943147702),(19,842269348727021703),(20,136354341593271),(21,74357867130350348140667015),(23,8228211733309871743137),(24,106113140916257),(25,75264709168094750700929176),(26,10201727009),(28,9740205157030922625030),(29,12886147105),(30,65289410679054060817121415),(31,133605495619799),(34,7083801952274027298830),(40,1121531563454693529),(44,3209985700644520198170),(46,96768768655499),(47,8228117152219601838233),(48,139104395690163),(49,121510666264731),(50,213858971246598),(51,61057026490673648194666635),(53,1966127),(60,132504909906065),(62,1697181528371671154694),(70,12685107228),(71,14967038042),(73,9150621010532305518713),(74,6973162020228416323598),(75,11806461178465904492561),(76,544755279586764154399802687632),(77,136351656190009),(78,86448526675474819022266387),(81,37783396492987539942506528),(82,846853145309220565352855535686),(83,4206118885623523786758),(84,28110329535413350150782982),(87,1135012669683376192),(89,963868736749756550),(90,16980345011),(91,981883135527706767),(93,7896026149469550805006),(94,8486506682738451800225),(95,22972247102004944278069269),(96,710652846410155876389770199072),(103,6937292253254843064848256382459936),(112,1107986675685073043),(115,138548934615101),(117,7932924208295196278922),(120,1135026965348057115),(121,609133904838885837323243815058),(124,12550758446),(130,133603280773274),(132,990912328102002771),(135,1558295503815794717),(137,222657211752454),(141,27202970889757340920266758),(143,9076838540038265757831),(145,8681480432176133911903036615426074),(149,102265051635847),(150,16644243545),(151,119859250954395),(152,3383607),(157,1121528813870317752),(159,26296534905579585715617824),(160,11806758476516061282336),(162,1139547609889439897),(163,9335115471209978372155),(164,12886179873),(173,1288079524898250777),(174,869298093920854161),(176,4464503924086947323918),(179,193521630511121),(181,11806208973588706598929),(182,562998336295469085),(183,544986136809275417),(186,10589566141769452814368),(187,121509793718447),(190,981902378725490711),(192,27112341544),(195,12953510062),(196,10847144907794660253719),(201,135252212498582),(202,1715904447336759322),(203,1035927981665935530),(206,284752808613717738307371589654),(208,1107986675685179539),(209,3288653839),(212,1288061931168702478),(217,16309264599),(218,129757540204718),(220,34760233285631685872205870),(223,53174921293816300060066955865673089034),(224,10552519497144875737120),(225,139101174235289),(226,119857236893723),(227,50033148010510),(228,1292566082363932698),(230,10470162465),(231,133605831205053),(232,1884207),(233,119857237680263),(246,9187582049927437025432),(249,1085473625417654417),(266,157234122432534),(267,1445719259778662482),(272,1966254),(274,56524034381555443589931159),(276,1094477525801844870),(278,1004408832058056854),(283,604181238171991177670350160006),(294,132504104591520),(299,40878446560143557045033308636093612058),(305,1842038771873669164),(308,13909362977973501091862),(313,126456790655151),(314,1085473625686122641),(319,1884334),(326,50033684881430),(327,10589566141765291532320),(330,16643727447),(341,9187564043226314383574),(342,792727003308638254),(357,238046415110158),(361,8523265060698026549423),(362,1558296054712647739),(363,6369414446248334289892341505540106),(368,1094497317279703190),(371,220457719136328),(373,138553297944777),(378,1585403418477559840),(381,138555110080629),(382,1107988324952653974),(383,9187564043226314358984),(384,3394610782212651966506),(385,15975443353523980730400),(391,139104932790455),(393,1094495120404390089),(395,9076847545038497456278),(397,136905708150985),(398,1414163272303001629),(399,9187586568370672705720),(400,824254950485975175),(402,2804242894467625213962),(405,136352328237113),(408,100063276130355),(412,4612203964823819755545),(413,66498483964537087903039633),(414,9187564043226314096814),(415,284753715345052492021656395793),(416,119860794843279),(418,138554573078698),(419,1139543212044009646),(423,16912195675),(424,96218408665227),(427,16980484143),(431,34155548897787602069094417),(432,132505379938449),(433,1085494517279621265),(439,34759975017706603835293718),(441,916177787583101432530488442964),(442,1445685719103389721),(446,9076798001594171072659),(448,1139543210903273660),(450,940909694565930950099722534969),(453,121510397894811),(454,132504104607790),(456,14966014038),(465,103366643810350),(471,136905506881729),(473,139104932995288),(475,126039593587352791597678651),(478,136903762043084),(479,85221816000646),(481,14564253847),(485,76473634974199130816659657),(487,10552375365464662663200),(489,1094495120403939478),(499,36271058496239748084465688),(501,1117025214578606256),(503,119311441690777),(509,1121531561642483878),(514,130873119857255742324539417),(516,13024239071341742579744),(518,1085473625686270105),(520,792729753094414482),(527,549711573584510951508150583318),(533,73148535482366097423524041),(535,224306613780509),(537,118209782145162),(539,1139544312226996437),(540,121510733349021),(544,968375087236464774),(546,9187586566722344640678),(548,1139541007517220880),(549,1585329197147226129),(550,14630215707),(562,12987070844371237863453),(570,4990044759108075033841701747089430),(571,28110181767801028426719238),(578,76473450484245341574242449),(581,132504104689839),(582,9150670557827942711496),(584,8744779129014718185626),(593,4612194985114302218280),(594,1878069771875745852),(601,16108011694),(603,132504104468625),(604,213862528630830),(610,4464621020978478514208),(612,16712015919),(618,1121528812326690992),(625,9335165024010891698363),(626,1040455772025577647),(628,134156727935186),(631,9003105606939358675099),(632,135256239522002),(635,13872496542212319518776),(644,9187586568370605482154),(647,1139540462392582331),(652,136905506832571),(664,76473745654662473696542925),(665,1094498966547349654),(672,7083964103852724453408),(677,113643639274792352479641625),(678,9335137990317962666160),(685,213856219643910),(686,13651153631026661179442),(687,216055242899462),(688,14631256091),(689,26038599720),(690,222652312666118),(691,224851335921670),(692,74357941011914879202238639),(693,3449143),(694,3481969),(695,3514655),(696,3547451),(697,86749504449877343419727931),(698,3285257),(699,134703127953584),(700,139104932995265),(701,3547409),(704,981886983817609243),(706,3449113),(707,3514649),(708,3547417),(709,34759827313132582266470429),(710,1094495120471548039),(711,3416349),(712,136904768413846),(713,102816149790735),(714,3383583),(717,1400667868462891030),(718,9187586568370538348697),(719,3547423),(720,1139533314224742575),(721,207189775000862730),(722,8228076619823022727303),(723,222108865839150),(724,1139516821147631786),(725,3186983),(726,14462706746241732370438),(727,14905428604010761609222),(728,139104395591761),(730,3350827),(731,3383599),(732,68723436568605),(733,8154375214670621786268),(735,3186995),(736,12550791322),(737,842269348726972551),(738,139102919286941),(740,1040432681274704047),(742,3547447),(743,3383611),(744,3416379),(747,16576872534),(748,3210003717241516040217),(753,3547457),(754,3187043),(755,3099395317538511470598),(756,3187015),(757,222656742391880),(758,1085463728604979342),(759,224306009833544),(760,4464634531228745654297),(761,8228076619822955438215),(762,14295900304),(765,3187027),(766,986394433817034909),(768,3383639),(769,3449175),(770,3514711),(772,139104597278905),(773,3383643),(774,1292583676697788442),(775,3514715),(776,129757070311563),(777,139104395796656),(782,3514721),(783,1121523865061097589),(785,1842040971433844776),(789,1966310),(790,1139547609889472728),(792,16912711773),(794,1589839395187032124),(795,4464634533977927385120),(797,1121530462130856089),(798,1292581477406097430),(799,4464580488031405129753),(800,3416435),(801,1585335794418778144),(804,596758433233301074223644999712),(806,12550873258),(807,102815478431790),(810,8458373944670886119360754182750234),(811,1540297598853333017),(813,3416445),(814,136905708339389),(817,3383667),(819,37783211994021605724061728),(821,4612208486017848016928),(824,136902151209136),(826,1139531116006826159),(827,124259512213643),(828,117659959230487),(829,1139543210433405103),(831,139104060137642),(833,136353804386393),(834,1572897),(835,16107307089),(837,1139543212044017839),(840,596758433233301089616807788576),(841,1139544861982597307),(842,8117553796212875288733),(844,224306345467980),(845,1085463728873414795),(846,11806461178467179749408),(848,1020135437826175646525613670425),(849,2629919),(850,14316114588817525309457),(853,1288061932712206361),(855,213310893596689),(858,1040432131183337622),(861,8855301942727717208203),(863,284752808613717738307371589657),(865,139104932995276),(866,309519768837001462063827255318),(867,14967070806),(876,1139531664621789354),(877,136905775481002),(878,292764215704494094),(879,14362542169),(880,35063091916325800731099158),(881,8228234240860500410502),(885,1288079525166710806),(886,129757540212911),(888,12987642871347533242400),(891,1884273),(892,14832836817),(893,1292568830941724704),(895,3449209),(896,3088705),(898,133606233923782),(899,4464634531778367258656),(901,2892063),(903,3088695),(904,309517654212968340240143351840),(906,1139540462862344379),(907,102816082608270),(909,1288079525166710798),(910,1288079525569585166),(911,11437526296992653131814),(912,157233853964302),(913,2629947),(914,4611978784842518511658),(915,230899589496846),(916,139104396050640),(918,2398346971950310670350),(919,37783396492987540009615392),(920,9187586568372283441353),(921,15503966423),(922,37783212025555599678210098),(923,2892097),(926,11843372711803125203004),(927,309521584070549411513952895005),(928,120407060603014),(929,2892123),(931,2580767),(933,102814874558598),(934,1040432131049119914),(935,139104932921527),(936,3394597262067920928800),(937,36574286084320138514333728),(938,2629943),(943,3247018808627060539418),(944,106114683740217),(947,139103053766856),(948,1117010367546597430),(949,188572150399041),(950,213310893555784),(952,16309272759),(953,1139547611231617208),(955,1139516821147631770),(956,103366643826827),(959,102816149790886),(960,129755929600175),(961,1085473625686343855),(962,2580791),(963,133606502359210),(964,3416411),(966,3247018808625516978190),(967,1044962120432017583),(971,132505715417264),(973,37783211921949166198521888),(974,12550873242),(978,1693419988129865753),(981,1441255788969918496),(982,19647258443765338347929626),(983,15167873163),(984,1085497266260017296),(985,124256626532491),(987,139104396001450),(988,96216797241383),(990,139104597450972),(991,16712130787),(992,139102986403957),(993,16980476124),(994,11585073225236054728730),(995,1085497268072218825),(997,1139544860908855483),(999,136905708339416),(1000,13872496542762007986201),(1002,12953452704),(1003,139104395927756),(1006,8966117539351138853014),(1007,1139543212044271820),(1008,9076798001593970139286),(1010,132505849667754),(1011,1288077324331466777),(1013,1121530463204991160),(1014,15503966391),(1015,2066283061724913516558),(1016,4612095881731566329888),(1017,1121528813870252208),(1018,47834125090841),(1020,132505110650929),(1022,16443203754),(1023,396360749821411350),(1024,396360749821411342),(1026,7933050323380293140618),(1028,3394610785512663023642),(1029,342314804574240774),(1030,139103389311181),(1031,136905506963639),(1032,102815746965565),(1033,2066283061724913549334),(1034,188568391827470),(1035,3247018815222586720270),(1040,106114684551321),(1042,194065949999126),(1047,16309346514),(1048,1288077325875019802),(1050,1121530463808970968),(1051,16106790929),(1053,1711502556964552764),(1054,136905506832567),(1055,1558296054712582203),(1058,616568496988527867829474181320),(1060,1396163716999209010),(1061,52177188911508635928551162068634927163),(1062,1697892797673570336),(1063,36573843362462369485094944),(1064,710650428004830577800832614425),(1066,16309346526),(1067,1121528814205984976),(1068,139104395944093),(1074,103366643630131),(1076,129757540491469),(1077,3357703773920434716701),(1078,16980475997),(1079,16980516957),(1080,16980517084),(1082,139103053611165),(1083,135252615291046),(1084,1441218405574606873),(1085,106115489833113),(1088,1085473625686147217),(1089,414375148330893334),(1093,9076843046386672410790),(1094,132506319544525),(1095,16510574807),(1097,1085473625417687185),(1101,135804921208999),(1102,8154447280511064170674),(1103,9150693078025170075814),(1104,1139516821147566234),(1105,30829305680793252013359110),(1106,1112523814444302506),(1109,8523395679932774531207),(1110,12550750362),(1111,139104395927753),(1113,4612172457770047995936),(1115,16711999710),(1116,136905372786904),(1118,136903761952921),(1120,1121531563320475849),(1122,11806479192865622130720),(1123,11806479192865622065184),(1124,12886081569),(1125,139104932823227),(1126,136905506881719),(1127,1121518917259010231),(1131,9335174031210750632136),(1132,616566985867709920896671506464),(1133,16443203759),(1137,9187586566722411757744),(1138,8191340768109532520602),(1139,14020088512500852293692),(1141,224857711714353),(1142,93696068076206599713513494),(1143,1288077325875019790),(1144,10551947485560669921312),(1145,1585333595127021600),(1148,139104395952333),(1149,12618090910408166268950),(1151,309521584070535900715876286496),(1152,34759975017706602023297038),(1154,1139547611432943800),(1155,139104932823228),(1156,2066283061724913541134),(1157,139104530170013),(1158,8892375600151817486536),(1160,16711925943),(1162,1558295504352665629),(1164,116009685147786),(1165,562998336295403549),(1166,102816284008602),(1170,96768768483467),(1171,224854087524358),(1173,37781330205425513064038426),(1174,222105711288367),(1176,103366643802266),(1179,106115489988641),(1180,133603280773290),(1181,124259445063818),(1182,12953297049),(1185,837755298839748666),(1186,103366643761299),(1189,9335052420824927109274),(1191,114912589840528),(1192,98416425255046),(1193,74357424408490929508499590),(1194,102816082509963),(1195,1040432681274695830),(1196,765696606766293043),(1198,1040449725651321031),(1200,11437499272096421175334),(1201,8523413698176957669511),(1204,9298140864396686942298),(1208,9664061455),(1209,1540279456911474743),(1210,968374537145409671),(1211,12483526683),(1212,1585335794216992797),(1213,1107986125392363655),(1214,138553096110173),(1216,12550873263),(1217,1017933375103950986),(1218,124258371461295),(1220,106115422871712),(1224,999920078253432971),(1226,1139516821147680944),(1227,1121528814205984944),(1228,139104597450940),(1229,139104597450813),(1231,139104395681977),(1233,1085497817962438868),(1235,1108020210857074854),(1236,136905641001160),(1237,139104664256712),(1239,119311374590104),(1243,74962293209700666021634215),(1245,1040432130981740683),(1246,103366643810479),(1250,8043694750228364476572),(1251,1099011913835569335),(1253,1085463728873414798),(1258,9076838516946374115503),(1259,999919524135018579),(1260,1107988325019869334),(1261,8080516174183870578843),(1262,16309248215),(1263,11437499272096421175318),(1264,9187564043226113040535),(1265,96768767647783),(1266,66498447197151379519078544),(1267,1441187618913443865),(1268,8523400165938068603055),(1269,134705141211319),(1270,9187586566722344648880),(1274,222659493994568),(1275,224308761436232),(1277,9076838516946373910663),(1278,1711498158918238268),(1279,1445724207648178236),(1281,213858702778378),(1282,1121530463808970936),(1284,990912328639266843),(1287,11437274089915626496022),(1288,136902151209120),(1291,132504104624303),(1294,1085497268072161425),(1295,11843327642267988451354),(1297,1711436585662898236),(1299,139104395854000),(1301,1418683914360455182),(1302,8357145076113027251948350610014240),(1304,13651113095329869389874),(1305,1445703312832987150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2548191,get4 s2548191 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2548191 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c17580550299 0x342d0848f1376 0xf04076878f07f6 0x5ec017844f0792) (w 0x80c100822f00be 0x17244f482d30342 0x155c11680bd031a 0xb4c139402f84da)) (q (w 0x9b401782e305be 0xd202ac187005f 0xfe202fc159096e 0x281409d83ab0f2e) (w 0xf7406a83ba817b 0x2d40a185ba81df 0x3ee15b85a91142 0xa1c16a84d91445))) (q (q (w 0x165c2e887890cb6 0x3f6213871b0232 0x276a0f0c6550bb9 0xf6c22a422d8522) (w 0x9ce28a859c84db 0xa148c4870ecd 0x147c08f42b193d2 0xb4e29089d4823f)) (q (w 0x23e2070c26f01c1 0x145c1fd42eb8876 0xd3628b844485db 0xbf21ccc2b510f5) (w 0xa4c11242fd8aae 0x8de11c8236844b 0x95a049c5250125 0x12447742578a42)))) (q (q (q (w 0x138c27642938236 0xa643e584ef0716 0xf6c31b438b856e 0xe7639b826c8737) (w 0xa21d5c7550e3d 0xbc2ac402980aa 0xa60c380290a2e 0x1e1c4d180b50689)) (q (w 0x47c382800d0362 0xe1c1e2837b09d6 0x146c0d984e908be 0x1561018820805f) (w 0x6c43c389a30689 0xe1c1e2800d0e0a 0x47c2838505105e 0x15402f40b588be))) (q (q (w 0x41202ac1590d0a 0x17e083810d011a 0xa9446383b70bb9 0x47e0f082ce820b) (w 0x124c33e81cf0819 0x1aa40f284d30d56 0x1aa20c3c0290406 0xb3412c824104a6)) (q (w 0x3341aa81870d82 0x1c6c375845700e2 0xedc2ee85970c2e 0x10a42dc82a9041e) (w 0x21c436b418782be 0x61e366818703c3 0x69c4648a2b0511 0x12741b0829f0586))))) (q (q (q (q (w 0x1ef425485030aaa 0x15cc38e42418232 0x24dc22b4345854a 0x16541db8615053e) (w 0x1c6a1e4c4270b2e 0x80c1e483fb80aa 0x90436b83450d82 0x1c436683550682)) (q (w 0xd061fd86cc8483 0x150c1b384f30ad1 0x165c3c4865b05aa 0x80c26984a10682) (w 0x1b3421383450d82 0x786038824103c2 0xd9c360857709d9 0xb5414f82a5041e))) (q (q (w 0x15c430583b70516 0x46431086150c2e 0xebc0964241884e 0x15221a0c3d5127a) (w 0xd0436082a5032a 0x190c1aa84d30942 0x7940d3824108ae 0x1b020cac4270232)) (q (w 0x6540f58203020a 0x78443880550dae 0x146c35b81870d1e 0x41622786cd0366) (w 0x1b0420881eb023d 0x109c14f82b3070e 0x1b5c48e829709da 0x15411187fd00be)))) (q (q (q (w 0x1b340d9851b10e2 0x15608281af089e 0x15431580b5005d 0x99429986a8805f) (w 0x4b42788637078e 0x13cc28082310daa 0xc33e81650a36 0x1b5c21381d108be)) (q (w 0xbc34f806b10e2 0x15622786cd0366 0x88c38289a30369 0x13a427583c506f6) (w 0x117c035851b00aa 0xbe017869f03a2 0x15634080d10d59 0x4cc0978057029d))) (q (q (w 0x4040bc804080af 0x97c46240418206 0x15e02b814a80bf 0xd205ac34f0d99) (w 0xa4431641018062 0x4162ab850b0a6a 0x3208fc2a50e21 0x155c13780e10be6)) (q (w 0x4be24a84d081c3 0x4ce1d486f91219 0x96280880f0049 0x1aea0a5c9730d51) (w 0x6dc2d1414f8362 0x61e1438285009e 0xf541ed858d0d95 0x6ce15e89bc832b)))))) (q (q (q (q (q (w 0xa5a0dac36d0be1 0x160205bc29b016e 0x18340a941c5838a 0x1a3c15186c083c3) (w 0xa461ef86a08483 0x17444ef87610f89 0xa6e2cc856b0b2e 0x30c17c85e90af9)) (q (w 0x3d407b8397006e 0x5842cc80ab0b0a 0x3da01bc3df02ae 0xdc2cc80130b0a) (w 0xf7c068890902ae 0xf54321403784ca 0x9dc29089fa8157 0xbe611a860882c3))) (q (q (w 0xd064cb834b0fe5 0x2a21a2c2eb0fad 0x6c43f2434b8616 0x8a6114891c869f) (w 0xdee25488690fbd 0x1ca21c3c2b31271 0xd2420b43978702 0xc4c1c18365129e)) (q (w 0xd264db81e68627 0x138426e836d12d1 0x231435186ea878b 0xf2648e869e878f) (w 0x20221fdc18f113d 0x178c51643ff92fa 0x25ea206c6070c02 0x11741b9441181ca)))) (q (q (q (w 0x130426388b28877 0x11ee39b88c4888b 0x192247c0d10dd5 0x1960ab815300ea) (w 0x6bc4c280fb1311 0x9e0168026893b 0x14da016c265048d 0x155c0d7864d0ffa)) (q (w 0x129c2da86328983 0x1a419241ab8356 0xa2420181bb008e 0x163c2e88789027a) (w 0x1a62a687bc808f 0x4f651386130701 0x6ee13b851704a5 0x24a129c8db0a71))) (q (q (w 0x1162192c18b031a 0x1d4430e842d0d5e 0x129e46382a50bc2 0x6aa263c18f0b85) (w 0x100c0de80530666 0x231c2ed860b023e 0x6ae266819680a7 0x54a201c0290d81)) (q (w 0xe0c42542938526 0xb4a268c6d309e6 0xe1446244e1841e 0x10943b64385854a) (w 0xedc36944238846 0xe1e0d78386876f 0x4a444d84510ab1 0xa5c498805b06a2))))) (q (q (q (q (w 0x200202dc2b7035e 0x1a1c081c10307aa 0x1c5c038802102f6 0x16c0068027031e) (w 0x2514117849d08c2 0x6bc0838143052e 0xe1c15b87cb1262 0x262416c81590402)) (q (w 0xb7202dc8db0406 0x16e15b805b1302 0x8ac01985130965 0xb662bc850b00b6) (w 0x2b61d880ad0195 0x50c056827b0479 0x142c16c82991422 0x2652056c8cb056e))) (q (q (w 0xe2a065c64d0416 0x9fa0a1c5050446 0xdc3c642d980b6 0xa4354403780ee) (w 0x3ee24a80fa86a3 0x111a1c3c05b0441 0x143c1a18231113a 0xadc07d87150aa2)) (q (w 0x81c4cf82dc81f7 0x1a4a1a1c2b7070e 0x240427980770892 0xdc33741b5836a) (w 0xcfc3734037836a 0x205201bc0370ce6 0x1a0433288fb00ee 0x1dc25a803680ef)))) (q (q (q (w 0x118c36581430da6 0x2b4341815905b2 0xd4434f80290cf2 0xd0c0bd813500b6) (w 0xde1a1817b0b8a 0xb7c02d899f0441 0x126201bc2b7006e 0xb7c1cc84a901f6)) (q (w 0x82c01b82b704f2 0xb7c0bc899500b6 0x1de01b82b704f2 0xb2c1aa862108ad) (w 0x1084105872912e2 0x5644ca869f0e2a 0xadc13c82df02f2 0x32a056c03700b6))) (q (q (w 0x11b405684a90926 0x156403b84e308c2 0x9e416f800302f2 0x41c01b805b056e) (w 0x1ddc0308220806f 0xde15b805b006e 0x54a02dc8550da5 0x37c36540618536)) (q (w 0x121c18a847880ef 0xef448240ad8a26 0x22942a740cb8a2a 0x50e15989bc81f7) (w 0x382028c51100a1 0x1fc435b417b8362 0x1a3a0dac6d70d9a 0x19f435486b70672))))))) (q (q (q (q (q (q (w 0xa94143420b8dae 0x8440c342218232 0x1fc03341878336 0x9622f802480cf) (w 0x1fe17d80b50c6d 0x26620cdc7850515 0x18c431b427989e6 0xe0c369429b85f6)) (q (w 0xb2e28e86d2856f 0x1b4a16cc51b0da5 0x87c36942df8a22 0x88e11186d2843f) (w 0x1b4a18ac5010da5 0x117c369433989da 0xd0e27386d2867f 0x1b4a1c1c4d7071d))) (q (q (w 0xdfc369438789fe 0xe261c486d286ff 0x1182113c2270da5 0x13c4369438b89ae) (w 0xe663b886d2871f 0x1b4a1d8c83d0da5 0x10dc3694447905e 0x10ae26b842a886f)) (q (w 0x1b4a224c8cd0da5 0x1464369445f938e 0x11b646b86d288c3 0x1b4a23cc9dd0da5) (w 0x1dcc36943d387a6 0x73e0e786d2893b 0x1b4a015c4d70055 0x135c17d403f807e)))) (q (q (q (w 0xebe1d786d285f7 0x1b4a259c90b0da5 0x654369402f805e 0x8a611486d2832b) (w 0x1b4a271c7dd0da5 0x3ec36943138626 0x14602886d281f7 0x1b4a170c2e10da5)) (q (w 0x135c03f4025804a 0xa6e26b829a80ff 0x135e2ab8235134d 0x26aa273c20313d9) (w 0x12be2aa8553095e 0x42226ac20509a9 0x21342954109820e 0x13a619586d50d82))) (q (q (w 0x90a275c2030279 0x23220c4c2450312 0x22bc39844ed8202 0x12a416f846d070e) (w 0x13be1028340870f 0x115a14dc29b0da9 0xd0417744f18e86 0x1fcc2fa83f787ee)) (q (w 0x131c00644ff8f2e 0xbfc15588c08a03 0x121c3e742ab8a26 0xe761ce869c85ff) (w 0x1312281c6ed0d3d 0x25ea282c25f07b6 0x1dac1dc40ed81da 0xb606a802c8a0f))))) (q (q (q (q (w 0xcdc07a834b01ed 0xd2e28a888e81ab 0x143e3fe864d0a79 0x9d2288c733006d) (w 0xae44de4275857e 0x139e13d84e68a2f 0x1a740f5829f0279 0x156228cc25f05a2)) (q (w 0x156228dc2d9005e 0x2ac1c2451d85be 0xc76151831c8157 0xe1619388050831) (w 0x1142299c36109a5 0x1a8c1664535805e 0x1bec0aa454382a6 0xb3c11288108a93))) (q (q (w 0x9642ed825104aa 0x7ac0aa85490b2a 0x6bc38b81e300e2 0x896290818d0806) (w 0xe2a128c2bb0279 0x1c5c0068985031e 0x7260e481528a9b 0xd7a213c4270ccd)) (q (w 0xbc02d417182e2 0xd7e1bd8870805f 0x19dc0068389071d 0xdee2ab833f07f6) (w 0xa420182410d49 0x3642f1855b0d52 0x188403a807301be 0xf6c22588010ffe)))) (q (q (q (w 0x25dc33686d50da2 0x73422786cb0d6e 0x11dc136438f8d0e 0x48c2b7861d0352) (w 0x1aa401486c10482 0x33406f80dd01b2 0x1adc22786cb0aae 0x9b2225c9770d1e)) (q (w 0x165430a86f110de 0x7341ae844b02a6 0x1b543368977071e 0x48a1c7c44f0d96) (w 0x1aa401486c10482 0x1ffc30e80cd01be 0x1b541ed838f08b2 0x1b2c2ab86b712ee))) (q (q (w 0x1b021c7c1cd089e 0x6ec014820f063a 0x85441880cd0d52 0x18c20ddc59f0ae2) (w 0x116422b83d50766 0x18ec19884fc8897 0xaa42a385b909e6 0xecc2f586d70c8e)) (q (w 0x14941ea83d708a6 0xaa6336835d06b2 0x10841d985311179 0xaa44bc84550dae) (w 0xaa6347844b06aa 0x1bdc1ea81050c61 0x1a1c368845908ae 0x6ec31086610552)))))) (q (q (q (q (q (w 0x1b2c35b868f12ee 0x4161c781cd089e 0x73422783cf0d95 0xf7422c41bb820a) (w 0x7e405f81388553 0xa8c0b5808903ea 0x16542ed85970b1e 0x2242bc86c08113)) (q (w 0x25e41ac835d0dae 0x1adc4bb82a90d0e 0x113c36586df0cfa 0x165430a8105039a) (w 0xaa2044c68f0376 0x2fe22786cb039a 0x1a1c17a886f0de1 0x2240e686cb017e))) (q (q (w 0x1b2a044c44f020a 0x113c08281cd0812 0x2fc044867c817f 0x2552044c66d020a) (w 0x170205fc9830f5e 0x222a09cc831020e 0x1a5a0b5c51f062e 0x8043ea415f82be)) (q (w 0x7d604481790377 0x9b2032c0650d5d 0x18bc23f41f98e16 0xbd6387852c8547) (w 0x97406881630d89 0xc5e2e0869e82c7 0xcc610a87470639 0x1a7217fc55705fd)))) (q (q (q (w 0x113c271435d9466 0xece28984e6871f 0x255a189c44f0625 0x2202115c6b50456) (w 0xf3e0f981790466 0x352204c2b70831 0x84c2f3444b84ca 0xd32109c24509ee)) (q (w 0x23b42964453831a 0xbfc4d4447784be 0x144c45e827d0a72 0x11fe04085ec85ff) (w 0x1b0435b89770f59 0xa14027828689c7 0xa1e50f82ce809f 0x19e0d880670419))) (q (q (w 0x18741dc89d708a9 0x139e2ed85e10c02 0x2741dd80130525 0x161c2b7860501ee) (w 0xa4e06888490b96 0x3dc04e800f0235 0x1094054409d8092 0x115422c830b001e)) (q (w 0x161c30e80f701ea 0x91440980490b96 0x12606881651212 0x1164007811701a9) (w 0x3dc0a9872108aa 0x5942c3856f0c3a 0x1364404400f81a2 0xb9c10c8117084a))))) (q (q (q (q (w 0x15f42bf85bf0ab6 0x4404f839f0186 0x59407b80f50622 0xc2410980a6813f) (w 0x116408b8017084a 0x18840a9872108aa 0x27c2c185890b2a 0x172c3d2852f048e)) (q (w 0x344024800f0ca2 0xe2007c3e502ca 0x19f201cc30b0116 0x1842024c6d504ca) (w 0x110c065408b8362 0x4f204fc2c5120e 0xef441a40a78582 0xa9436040a98682))) (q (q (w 0x19ac16e80cb8d6e 0xf54279823911b6 0x45e2ab853b0a6e 0xa7c16e89bd0195) (w 0x1dfa065c06b0d3e 0x10208dc0bf08de 0x19f436083f1018e 0x63c0d8800d050e)) (q (w 0x79c0f28445091e 0x1c406686d10d52 0x1adc08c80fd0dd6 0x121c06580c10236) (w 0x1ac34f85c9022e 0x113c29a855713da 0xcbc18383e68083 0xb5422b845506d6)))) (q (q (q (w 0x183c30e848f107e 0x84414585d50ade 0x4640cb86a9034e 0x31c2d28440818f) (w 0x1a7c3d989830d6e 0xed4020838b03a2 0x1b34292844f0a6a 0xef409d4041889e)) (q (w 0x6cc34740c78682 0x19f4247815b0d6e 0x1aa422a86210b3e 0x1ac34f83d507e2) (w 0x1b5c482844f0d9a 0x1a7c2e480410aae 0x18aa063c0c700d6 0x31c1c586d706be))) (q (q (w 0x10622785350082 0x1c9426c83010d99 0x69c35b82a50f36 0x9ec49d89830d82) (w 0xd7c34f86d70f66 0x9641c581d10c56 0x31c11a80a8818f 0x2a622785350082)) (q (w 0x844063c0d11025 0x464065c6a90cfa 0x8cc13e89bd0d6e 0x1ac34f825904e2) (w 0x14d402080a90d9a 0xbe404f4041889e 0x108422780b50d1e 0x27e22786cd0852)))))))) (q (q (q (q (q (q (q (w 0x21c405a40418082 0x115406888248153 0x9cc1ea86a90cfa 0x1934083821b0a72) (w 0x236c0d78931052e 0x1ac34f809f0aae 0x2440d2848081fb 0xb9419983350996)) (q (w 0x156c40588370c52 0x54026837100fa 0x5540a9883f0802 0x167c2bd860b0ada) (w 0x46431086150c36 0x96406540918da2 0x1b5c482830f028a 0xf5410086c1023e))) (q (q (w 0x115c22a8687097e 0x155c08c86d10122 0x18ac23181eb0a4a 0x1502048c06b0d3e) (w 0xa7c159853907aa 0x236c0d780fd0c9a 0x1a7c04f80910d6e 0x14d42ab806b0d9a)) (q (w 0x24602081eb089e 0xb4412e89d90d51 0x115433e86210bc6 0x155c1ea83c107e2) (w 0x1b040f5855704a6 0x27e02080910406 0xb4435483750cf9 0x27c12c827104fa)))) (q (q (q (w 0x1040f582030d82 0xf5428740cb8122 0x185426784550926 0x54c441859506aa) (w 0x164419e86a901a2 0x278434f81d10906 0x1a7c00181d10cfa 0x9fa065c0910196)) (q (w 0xa64118809f140a 0x434048879d011a 0x1b5a04fc0cb020e 0x4cc32e88d9120e) (w 0x80c45c86c107da 0x24424180410aae 0x167c1b081c08197 0x1154255862110ae))) (q (q (w 0x113c1ea83e9077a 0x1adc065869f1172 0x24aa065c09f0122 0x1b5c10186c100a6) (w 0x1adc1af869f0232 0x27c065838b03a2 0x1040f5844f0a6a 0x2a2020c0910976)) (q (w 0x24404780410842 0x9940634041889e 0x3a40ba815280a7 0x23e020844f019a) (w 0x7407883030c41 0x266411580e9011e 0x100c0c6887709ae 0xa04020844f0aae))))) (q (q (q (q (w 0x1c7c3dc828a803b 0x1c436a86a90422 0x165409885cf02aa 0x176c04d82d0811f) (w 0x23e22686c1011e 0x1b5c46382a50e79 0x1b54360835f016a 0x14d4047801d0716)) (q (w 0x7ac1018041089e 0x10a4278810e803b 0x14c33e893d0d1e 0x1a1c36a86a912b2) (w 0x23e3668119041a 0x1aa4168875512c1 0x23c10086c10656 0x24ec24f87af0646))) (q (q (w 0x155c44f818303be 0x23e31581eb0a6a 0x36c145804b00f9 0x6e440985cf06e2) (w 0xb442a482110bb6 0x464360832b0d52 0x7ac29a80850402 0x23c22d86cd0396)) (q (w 0x12e2278041003a 0x15c402385b305ad 0x1cc31086170aca 0x10a40e3845700ea) (w 0x19f41b8893d0d1e 0x1aa410880530372 0x83434386d50cda 0x14d4047845b0096)))) (q (q (q (w 0x1b3408c81cb0082 0x10ca023c44f003a 0xa40c6822b029e 0x7600e862b008e) (w 0x25c4242829f0f59 0xd5c2a4868f03b2 0x1ac0da826b10d6 0x11e140856103a2)) (q (w 0x1aa4025c21100a5 0x1b542b080470806 0xc33e812d0722 0xed40f5801d0d3e) (w 0xa04020844f0a6a 0x7541aa8800803b 0x40da8047144e 0x1b542b0804b0d52))) (q (q (w 0x1ac33e812d0722 0xa0429a869f0006 0x1c741aa8850808f 0x12a41a4408f9002) (w 0x1fc368808f00e2 0x19f4096826b098a 0x23e01486c10daa 0x18aa048c17b03c9)) (q (w 0x4f436b409f8456 0x15bc091829f054a 0x27c04880710e3a 0xe44360808f01d2) (w 0x7402385350aae 0xa41da844f0082 0x23e22782810ac2 0x2463e287230d39)))))) (q (q (q (q (q (w 0xa2a04fca030845 0x172c2ea871f13c6 0x69c0cd89608153 0x1c40f381e50306) (w 0x1b04054856f02aa 0x1aa410886d50656 0xdac1f185e68153 0x115422b832f009a)) (q (w 0x18740aa883f122a 0x136214856f0c1e 0x78c12c81830485 0xa2c14f81a705ba) (w 0x8442e585d50f8a 0x13449e868e818f 0x18406d80d7018e 0x1aa4025867d0152))) (q (q (w 0x23c22683910daa 0x14d41da801d008e 0xa6200ec041089e 0x11e046868f0e96) (w 0x1adc2b7859302a9 0x1a74360404d803a 0x1b544de829f0566 0x178400e86b70082)) (q (w 0x145c347404d809a 0x2361da8391021a 0x6340d6821b01d5 0x1ecc4c1408f8e9a) (w 0x134354808f0716 0x1adc2278535011a 0xb74360404d803a 0x19ac12c826b053e)))) (q (q (q (w 0x94436b82fb00fe 0xc035867d025a 0x1b5435b804d0d3e 0x113c29a83b50722) (w 0x3aa026c01d0082 0xaec14b877903be 0x25d4023873f0dae 0x1adc0f585350436)) (q (w 0x1b54227801d009a 0x11e01486c10082 0x18dc14f827900fd 0x19f4096816f04d6) (w 0x113c29a80470006 0xa436080410daa 0x24c40668094808f 0x1c5c08382fd00e2))) (q (q (w 0x1a7c0c68225035e 0x1b04023862b00d6 0x13435b81eb0052 0xaec36b4047803a) (w 0x1a742ee865b11ce 0x23614f86a90daa 0x23604682b30d81 0x90c26e85270995)) (q (w 0x186c2e686630ada 0x60c25086210c2a 0x1a1c38b878108ae 0x24f410080b7138a) (w 0x2fc22d86d103d6 0xa5c10780530cfa 0x2344988107035e 0x1adc035869f0a6a))))) (q (q (q (q (w 0x1aa4227801d009a 0x14e02086d5008e 0x35c00a804300f9 0x5c42a488130a02) (w 0x14c19586c1041a 0xa5c4a28107041e 0x1a7c0d7808d1262 0x14d4315806b0da2)) (q (w 0x7402686b703d6 0x11c354844f0082 0x169c231838a802b 0xd642f581cb017e) (w 0x115422b83e307c2 0x1b0416885e10c3a 0x814101866d0656 0x13435b81eb0a6a))) (q (q (w 0x10436a844f003a 0x5600a84bb008e 0x124068828d001d 0x54001867d025a) (w 0x10436a80470d52 0x3e22786cd003a 0xd5c34f81af0db1 0x2d434782bd0aaa)) (q (w 0x3c21086cd0852 0x3e227801d0d6e 0x561628875095d 0xc200ec1590fa9) (w 0x1a14001801d0402 0x59433e4031801e 0x3e00780310083 0x3c28f802b005d)))) (q (q (q (w 0xc649e80408057 0x57a020c3cf0081 0x1a7c0188041096a 0x76080801d0402) (w 0xcea018c00f0e65 0xdf41e682ef0172 0x10600780e3018a 0x1a7a021c69b0d3d)) (q (w 0xf5c3704047840a 0x1162024c36909f2 0x27dc34c83bb060a 0x5c124404d8862) (w 0x37c2ca813111de 0x1f1c210849080a7 0x1adc177836111b2 0x26bc4f5850d0162))) (q (q (w 0x64400386e31232 0xd342c8813b0fd6 0x744007800104e2 0x60e5800300d6) (w 0x1a3c149812510c9 0x974362816d0d6e 0x1b2c069816507fa 0x81c3384007801e)) (q (w 0x435480070d82 0x155c012865d0556 0x1b7c36b806b03a2 0x72c001867d02ca) (w 0x155c3e74001801e 0x23e1088248811b 0x1c9c35486b70ad6 0x124c0c18029052e))))))) (q (q (q (q (q (q (w 0xaac05689710412 0x3c34f81d10002 0xc6c267808d0cba 0x108408f40958aae) (w 0x5fc35b808913ca 0x135410184c10d82 0x109c36680d3012a 0x1b2c36b867d02ca)) (q (w 0x2341ea865d001e 0xc6c26784a103d6 0x3c22840a98aae 0x104c3ce85388163) (w 0x2e62ab8461062a 0x142205fc00f0dbd 0x3162ab81af11b6 0x23406284c90d3d))) (q (q (w 0x35e36380b08197 0x178c2cf8589037d 0xaa43ff8621022a 0x9ac254864881c7) (w 0x178c4cd887881d7 0xaa4383862109e6 0x1b5413580eb06aa 0xe42ba857e81d7)) (q (w 0xeec05080c30026 0xb4407a80f70772 0x178c2c48601085a 0x194c32586370e0e) (w 0x1b5c2a584f502da 0x34c36a826b01d6 0x1b5413584c50da2 0x100c009c0bf01ae)))) (q (q (q (w 0x1b5413286a88073 0x35422a40a18072 0x161c30e80190552 0x12c2e587ef022a) (w 0x1aa435f89df0422 0x1b2c36a86790d6e 0x28405f800f0072 0x356245869e8187)) (q (w 0x4d42fe820f0525 0x1aa436080370536 0x2fc06182810026 0xff400780390d96) (w 0x4e0b280a10162 0x11ec32140378a6a 0x13cc1b3845e8073 0x181c32986570fa2))) (q (q (w 0x2861358227080a 0xddc1c983950735 0xeec00c85670bfe 0x180408a81110cae) (w 0x214414887e702ae 0x1adc36880e306aa 0x131406b80d30142 0xff420186d504d6)) (q (w 0xec00980bf006e 0xcfc23a40a18052 0x3ae19f835e8187 0x3c6233846b0c7d) (w 0x91c22a80110895 0x16242e6861501ee 0x1fd43038601022a 0x30a008c0ef0ebe))))) (q (q (q (q (w 0x4e434f40c38aae 0x30c07886ce81ef 0x1152061c26505e2 0x185407a809d026e) (w 0x181c300859f0b12 0x3bc3af878d0022 0x1b5435480c304ca 0xff43658013017e)) (q (w 0x28400780370cf2 0x11dc1dc401382ca 0xde37f856b0c06 0xca009c0130cf9) (w 0x232c285840b0f3a 0x276009800f0aae 0x104c1fc879d063d 0xc5405c84610742))) (q (q (w 0x286009800f0aae 0xb4a05cc1410d3d 0x249a059c22b0166 0x18541dd804d05ee) (w 0x16642ca80c10c06 0x1b02061c013017e 0xe5a077c69f036a 0x283c35440f5915e)) (q (w 0xee41b38339041e 0x2fc2ab856b0c06 0x4ea07ec013062a 0x722080ca0503da) (w 0x69c24b82a51412 0x139419083a10d6e 0x1436b80ad07f2 0xbb41e180b30066)))) (q (q (q (w 0x8ac13884d710ee 0x4c2ab8403031a 0x1c3604033801e 0x1f3c07a86a90dae) (w 0x2fc2ab84830cba 0x1f2003c0b10026 0x45408888370032 0x97402c80e30d7e)) (q (w 0x1adc10886c10dba 0x1c36580d30d52 0x34c05880bf0066 0xce0e5800f0d96) (w 0x404471824b0129 0xd34138874f0b22 0x1b2c0698557000e 0x1a7c0358483001e))) (q (q (w 0x1e00980b10066 0x22b2019c4830981 0x12c40d78781082a 0x82427f40338066) (w 0x1a7c03584830002 0x27406589af0066 0x2c40038013001e 0x3410285a48003)) (q (w 0x9c411e8099043a 0x233c1d683a90a1a 0xbdc03e40078026 0x1ec41aa80850fea) (w 0x1c43b81df09a6 0x44420e8157092a 0x1a3c08380c3022a 0x155c0d385d90392)))))) (q (q (q (q (q (w 0x1a7c33b86cf01a6 0x1b0c36b82a503a2 0x3c365838b111a 0x2c400086c10c56) (w 0x233c1d083a904e2 0x99c0ff40078026 0x7242a185bd036e 0xbcc06180c113ea)) (q (w 0x1e340ab872d010a 0x16940f280710106 0xbbc003849b099a 0x34c37b80bf0912) (w 0x74434f86770d9e 0x223436186d7054a 0x18ac00786cb0716 0x9c405880010d82))) (q (q (w 0x2a41fc40078026 0x13cc118823b0a1a 0x1c04688e30a6e 0x2234361855704e2) (w 0x18ac00780130716 0x58c35480b10002 0x223436186d70d6e 0x18ac36080130716)) (q (w 0x2612003c0b10002 0x1c041c5c1082a 0x41c581d10d3e 0x9400940018162) (w 0xe2407940078002 0x155c1d8821f04e2 0x279a042c013001e 0x21435480fd0bbe)))) (q (q (q (w 0xe1c36b82a501a6 0x18ac009800f0d96 0x21405086b6810b 0x2c400080070d82) (w 0xb0400240018076 0x3c2ab827b0a16 0x9842d640058026 0xba405440078abe)) (q (w 0x2f427982310476 0x3c2418a050202 0xee002801304f6 0x14c12280070491) (w 0x185408a81110b9a 0x1a1c15487ff0c42 0x82c10882bf02ba 0x1a7c01486a90d6e))) (q (q (w 0xcc4d780ca800f 0xec035869f000e 0x1b2c00980bf000a 0x3c058867908c6) (w 0x4c01280010052 0x1e0c15f820a800b 0x80c0cb827b035e 0x18ac0e885790d3e)) (q (w 0x1400080290026 0xfe41bf8338800f 0xebc18a8a170f2e 0x18ac0e8869f0406) (w 0x155c00280070162 0x5940008013001e 0xb240c340018cfa 0x9bc158400593be))))) (q (q (q (q (w 0x1e35b80010436 0x1b5c03882a50e59 0x53c4cc81eb03d2 0x21dc066805d0362) (w 0x411580e109ae 0x1c009c557031a 0x1e00080030806 0x177c0a040338d52)) (q (w 0x37c36a832b006e 0xa54360800f0d96 0x1b2c01980010006 0x1b2a01dc00f000e) (w 0x1f202ec00f052a 0x45416888f3010e 0x177c30c80190222 0x2ec01b819d1026))) (q (q (w 0x1b2c06f86d50656 0x17436080378422 0xc0e5803b0d6e 0x3c00380330002) (w 0x2544229814e800f 0x6340b0895705a6 0x1a52019c00104ee 0x25e41dc868f06ce)) (q (w 0x165436b86030c2a 0x19d40bb83270b32 0xf5435488bd0272 0x3c3658001018a) (w 0x1b2c35b86a901be 0x100a019c00f0066 0x4e00080030026 0x1794251845d0e69)))) (q (q (q (w 0xa94362876d04b6 0x14e436b832d09e6 0x155c13e814505fe 0x1b4410884630002) (w 0x3c36580df1172 0xf541eb83d90077 0x141a02ec00f0d96 0xd6c042c7ff0212)) (q (w 0xc9c21e80490076 0x40a282ff0dae 0x37c10883310d1e 0x1b4402e800f0d96) (w 0x129c36b403b9172 0x12e40f5866d0f86 0x12ec1fb84ef0956 0x3c23180030396))) (q (q (w 0x445e83f307ea 0x176c0298926810f 0x84447588c7050e 0x1b5c02485ef054a) (w 0xd6c0368353095a 0x1b4404283550d0e 0x10e402e8327010e 0x844198868f07ea)) (q (w 0x22f419686cb01be 0x400784510076 0xcc00986c10d52 0x3c22880010006) (w 0x144634007800e 0x162f185cd0ae2 0x2003c685000d 0xce33b801381c2))))))))) (q (q (q (q (q (q (q (q (w 0xee1c580830d6d 0x1b541ed80370d51 0x35c01d80330d82 0xe2c00784510396) (w 0xce0008003000e 0x26a201bc0df011d 0x20a01dc5390912 0xec29d40498716)) (q (w 0x42ab827d117a 0x1144019888d0077 0x18ac003838b001e 0x37c1b74007800e) (w 0x1e34280068067 0xffa029c3cf0001 0x1b2c1b68769014e 0x17600780070052))) (q (q (w 0x37c030894303c1 0x1c365836d00ba 0x1ae202ec1c5001e 0x174356817d00c2) (w 0x14c0a18105038a 0x3c49e83b30406 0x17600380290002 0x1a3c354858b0d6d)) (q (w 0x8040bc82e304b2 0xa43658001020a 0x2036c00f000e 0x840814083927a) (w 0x8bc2a6802700e2 0x10540948687001a 0x8044a28297020e 0x19340a182b3115a)))) (q (q (q (w 0x2c4041806d035e 0x176003800100ba 0x1740ac81bb09d9 0x1760008003000e) (w 0x2c2036c1790fa9 0x1c49e80530112 0x17431540078002 0x1240014007800e)) (q (w 0x17400380b10002 0x1260fc88f0800f 0x1164182801f0015 0x18741dd8973048e) (w 0x103421881150262 0xe742a185db0bc2 0x14e12f82a500be 0x258a02ec2050a65))) (q (q (w 0xe2400683fb040a 0x155c19f84470cee 0x2c40008003000e 0x40588105010f) (w 0x172046c007004a 0x2234037408f886e 0x104c203837b029a 0x111c04381cf0cee)) (q (w 0x2c40018007067e 0x9404680010192 0x8141f54025800e 0xc082862b0952) (w 0x1be01280b10002 0x1bc043c43f0965 0x4a037c0b1000e 0x18ac009c205124a))))) (q (q (q (q (w 0x2c40008003020a 0x18d4136408d804a 0xd9c31e8064812b 0x1084216841d010a) (w 0xa9433683db012a 0x1b2c05886b70daa 0x1b5c46486c1001e 0x334194808b0942)) (q (w 0xb8407085f30e82 0x1bc000800304de 0x19604680b1000e 0x1d0419480671249) (w 0xc13780e10be6 0x19400980b10002 0x4e0008003011a 0x2c400380870111))) (q (q (w 0x19e06f86a880cb 0xc00384a9011d 0x19431580b10002 0xf6c0294065804a) (w 0x3c36586b70daa 0x19c35486c10dae 0x194009800f0d96 0x12b423640138d0a)) (q (w 0x424e83f5117a 0xd3c45e4053800e 0x1c315844901c2 0x9405880010006) (w 0x9f402940658026 0x156a029c0b10002 0x7ac39684a700ea 0x7242698111022a)))) (q (q (q (w 0xa9433681a706aa 0x1adc25587e5010a 0x18ac21c83270d82 0x41ea83f5117a) (w 0x9400980530dae 0x3c365806500ce 0x142007c0b10112 0x4c0078001000e)) (q (w 0x81403c803a801f 0x3c31580010006 0x3e34280250026 0x236c45684130671) (w 0x2c400385570446 0x1e0008003035e 0x7d4001400f801e 0x600780b10002))) (q (q (w 0x1c0008083001d 0xe62001c7ed0003 0x33412b40078002 0x4e0748192801f) (w 0xf1c110825909c1 0x9637585970ba2 0x9201dc2a50121 0x3e08c82a5001e)) (q (w 0x9606f802f0d95 0x1b0436a85190d51 0x1aa402f86d6805f 0x14636086b70daa) (w 0x1562009c0130259 0xc436540538002 0xcac108805900bf 0x16635b85610d52)))))) (q (q (q (q (q (w 0x1a9404b82a10301 0x162032c55b0aca 0x3c34f40598006 0x164075400f8fe2) (w 0x1b0400786d680df 0xcac01283c6801f 0x1adc36b800f0d52 0x3e03780590d82)) (q (w 0x11f446387010a51 0x13d426984cf03d6 0x231c3fc8528804b 0x198432f85e30dfe) (w 0xa9401284a10a8a 0x3c366402589ea 0xe9c02b400f8d0a 0xf3421580410706))) (q (q (w 0x10600081730a3e 0x15240b88073013d 0x21d4020866d03fa 0xf541f180cd0856) (w 0xa7c12086cb0dae 0xec26288130cfa 0x84402580910a0a 0x1b4436a86a90656)) (q (w 0x3c00186b70232 0x1b0434286cd0002 0x106000805a801f 0xe944a5400f801e) (w 0x4f430982ef00d2 0x159202bc00105d6 0x11740ee86250036 0xd9c26f84db0506)))) (q (q (q (w 0x41c08a81110832 0x16dc2ca81550e5a 0x416785db0cc6 0x17fc026843a8037) (w 0xa240a889270c4e 0x10b400d807b03b2 0x196c30e85470842 0x17842e786010cc6)) (q (w 0xff416785db0bba 0x12a40a3401b854a 0x1a3c3e38014809b 0x21b422b401586aa) (w 0x91200ac1a9002a 0x84412f809102a2 0x36c2b240598d52 0x187402c801480b7))) (q (q (w 0x176c2f085950262 0x1b54254804d059e 0x1ec40f586b70006 0x5600782eb0952) (w 0x173c027811100b5 0xec36282a50b4e 0xcac36b85db0422 0x118c36a80510d52)) (q (w 0x5435b80030976 0x1b5c0f8801a80b3 0x5402c866d05f6 0x5600784630d6e) (w 0x12a450e876710e1 0x26441c288e48037 0x10c400540598002 0x45406d855d07c6))))) (q (q (q (q (w 0x1b1433188ff0f36 0x176c10882a50076 0x1aa419582fb0dae 0x1adc00d86d500a2) (w 0x2e0078003002a 0x68400684110cf9 0x1b2a00ac25904d6 0x4e36a83db0026)) (q (w 0x4c262814f0029 0x148436a86d1031a 0x10fc3a080588027 0x33434788ab02d6) (w 0x25844ef831d0306 0x410881310b9e 0x19043e08372802b 0x17ec22e81890b8e))) (q (q (w 0x158c21f85e50b56 0x7dc0fd829f0482 0x542ed82d10d3a 0x131436583d507c2) (w 0x1aa419582110a0a 0x1b54035869f0026 0x3c1fe84630da2 0x1292007c6b70016)) (q (w 0x14427485dd097a 0x1ac152869f0026 0x3c36882fb0dae 0x2e02086b70016) (w 0xf6c397839d0d65 0x1a1400586c0801f 0xa9c131842e8017 0x174430a87c504da)))) (q (q (q (w 0x1ffc2cb8595060a 0x42c2c582150ebe 0x1b2a009c0df07b6 0x4ac11b401587a6) (w 0x4f43d88361081e 0xd142548a2700ae 0x7ac02684e28037 0xd1c045880d0036)) (q (w 0x69c254849906be 0x1adc005838b0f6e 0x2c1c5835f10b2 0x24c29180ec8037) (w 0x2c315403b8002 0x14200dc01b00af 0xf6c2f186cb0076 0x1a7c473872f0cc2))) (q (q (w 0x1b5c15286d503a2 0xc6401e40598d6e 0x39401283650192 0x23fc12c826b0cfa) (w 0x11fc36583db0c62 0x1a7c04983250076 0x1adc36b82a503a2 0x4c438f40258002)) (q (w 0x13a42ed821108d2 0x9402886cf0d52 0xa9402c80b5111a 0x1adc36b86d509ea) (w 0x15c00d800b0716 0x964ff82cc8037 0x95200dc01b0d81 0xee00082cb064a))))))) (q (q (q (q (q (q (w 0x9ac01d80e50cf9 0x37c00a403b84b2 0x87c4ba4015819a 0x15e0398064807b) (w 0x425483cb0919 0x16616c82b70626 0x21c202dc0810d3d 0x1eac4cc403f807e)) (q (w 0x1c1c31084f30bc6 0xcac324835511e6 0x12a401f86cb07b6 0x19a201fc01b000e) (w 0x36406e85e300ae 0x1ffc400862101be 0xf6c324835511e6 0x1b5401f862a80af))) (q (q (w 0x139a01fc6d70016 0xf6c02b8065820e 0xb3402c86cb00ce 0x1a7c21b805d009a) (w 0x744003832b0952 0xfc00586b70daa 0x2c31580010036 0xf4049403f8dae)) (q (w 0x1774028404d8002 0xa9416c804d076e 0x1b3436a801b01de 0xfc29f800b0d6e) (w 0xe401d8092809b 0x1b2c1ce83db0d52 0xa9400d80b5009a 0xfc29f80ef0daa)))) (q (q (q (w 0x435b800b0d9a 0x23cc2fd86ae8073 0x13ec300861d014a 0x1d4c23385db0bc2) (w 0xec336884f118a 0x11fc01e86cb0d9e 0xa940498325032a 0x20ea01dc00107fa)) (q (w 0x83c20483390842 0xb642a18245020e 0x1d4a01ec001056e 0x4ac1ea843909a2) (w 0xf4c1c787e112a6 0xadc354803d019a 0x173c09882a505b2 0x23142ee865b0bb6))) (q (q (w 0x1942a1403d8002 0xf4365806707b6 0xa9401d832b118a 0x1adc01f80390daa) (w 0x9fc000800b0036 0x1b04005862b0016 0x22da00dc6c102d2 0x249c2f740398002)) (q (w 0xf600089108077 0xfe00083791089 0x136254880d0f61 0x70a028c1991145) (w 0xde44ae405782f2 0x428f83cd07a2 0x444028824880b3 0x16ba028c21113be))))) (q (q (q (q (w 0xc1400f83370bd6 0xeec22c845506d2 0xec145401f902e 0x75c0c28305066e) (w 0xdc1dd845904da 0x17442b586030c2a 0x165c2cc859506d2 0x84406f88ef102e)) (q (w 0x1814067403b87b6 0x92421c85cb0ade 0x25c40ed820706c6 0x8441ed868f0076) (w 0x1aa436a801301be 0x4e000802900d6 0x185401b8199003d 0x16642ca856b0c06))) (q (q (w 0x84406f88ef0fde 0x172c30e8166803f 0x44408a805100fa 0x642cd82488077) (w 0xbec2944017802e 0x1a1c26186ff00ae 0x12c3ff85990cfa 0x5c368803b1062)) (q (w 0x37c1088463003e 0x11c4097841e802f 0x1840f381e5020e 0x406f82030ab2) (w 0x6400b86d48033 0x1a7c231801f00e2 0x1b2c1a882950026 0x1bfc3e840138d6e)))) (q (q (q (w 0x205c3f7859909b2 0x5e13280df11de 0x402087330025 0x661f780588027) (w 0x13d413282690f49 0xee39986ca803f 0x4c36683510066 0xa5401d40138002)) (q (w 0x4e35b80010026 0x102019c93d0389 0x4e00088b70026 0x4a01dc93d0cf9) (w 0x763158013803a 0xa400a803300a9 0xec4bb4015820e 0x1e0a01dc0d10067))) (q (q (w 0x7c36a827b057e 0x25dc02680330dae 0x4c1c5803b0406 0xb0c275404b803a) (w 0x1b5c00f86d480a3 0xcc449805104f6 0xec226804b12ee 0x3c4008401f803a)) (q (w 0x1b541ee82650d9e 0xb6436580130066 0x7c2ac80150a3a 0x1b5a008c0010232) (w 0x1343d882fb13fa 0x19f200ac38b111a 0xa7c101801503e6 0x56009834b0f06)))))) (q (q (q (q (q (w 0x1b5c49e85b90d1d 0x541c5835f0cfa 0x15ac32c896104b2 0x60c14585d30b9e) (w 0x1c40f281e7034e 0x3442b786cb02aa 0x84403080c701be 0x44009801d0406)) (q (w 0x105c24a8196802b 0xd54210836709a6 0xf6c479826d0296 0x80c00980290daa) (w 0xb64365851d0002 0x2d200fc0010ab2 0x1b5402488f30b62 0x1664301801f0d9a))) (q (q (w 0x1b2c41885950c2a 0x5428e855905b2 0x400e82030022 0x46009827f06a2) (w 0x4413f81590499 0x4635b8013003a 0x4e36a80b504d9 0xf3200ac0010835)) (q (w 0x4472401d8002 0x60008510803f 0x1a7a014c2010d3d 0x63c34f40338316) (w 0x1260f4869e8077 0x1a7a025c9550d3d 0x272c34f404d9306 0x1564ed869e80a3)))) (q (q (q (w 0x1a7a02bc68b0d3d 0x8b434f40598cf6 0x186114869e80bb 0x1a7a013c0270d3d) (w 0x131c34f40658356 0x1a6280869e80cf 0x187a00dc0110035 0x882037c54500ca)) (q (w 0x2aa039c8f10e8e 0x173c30e85db0cb2 0xfc17740758baa 0xfe28a83bd1182) (w 0x1ba03cc88d0d85 0x69c2d1849b037a 0x231a027c04f050a 0x176c47780370346))) (q (q (w 0x174c2e7856f0ad6 0x198402740378baa 0x8fc33e8005117a 0xa94108838b111a) (w 0xdc362825b04b2 0xfc36580df02c6 0xe2c03c86d7111a 0x6c00886b70d82)) (q (w 0x1600886850c56 0x1d201bc0110d81 0x1b5c03982210bae 0x84401b86cd016a) (w 0xd7c00d85250d6e 0x1a14315838b000a 0xb7c02940058022 0x74400d8005006f))))) (q (q (q (q (w 0xfe210879a800b 0xe400280110015 0x188c1514005800a 0xf400286a88017) (w 0x4611180058036 0x1200dc2b30009 0xae4002403d8576 0x1be07c8004809f)) (q (w 0x12039c1290009 0x4940024075824e 0x1ee090800480f3 0x1203ec2b50009) (w 0xa5c0024081823a 0x21614e80048107 0x12025c04b0009 0x193c002404d809a))) (q (q (w 0x2263268004810f 0x12045c21b0009 0x1d2c002405580aa 0x23e1e48004811b) (w 0x12048c67f0009 0x140c002409381aa 0x15e02b8004812b 0x1204bc3a30009)) (q (w 0x2e4002405980b2 0x17602e80048133 0x1204ec0b70009 0x9c002406180c2) (w 0x19e0338004804f 0x1204fc3170009 0x4002406980d2 0x1607b80048003)))) (q (q (q (w 0x1b0419584f50049 0x1a3c15786d50dae 0x1541c686d70d82 0x15c250809f00f2) (w 0x1bc315838b012a 0xb3c41886a6804b 0x1bc204ac5e30b3e 0x11e436580950c42)) (q (w 0x1740f5838d007a 0x21414f810700f2 0x18ac01280110106 0x1e404f401180de) (w 0x9631580930292 0x1a8c00240118022 0xa7c35486c1059e 0x246c347405d8d96))) (q (q (w 0x14f41ea86d70d82 0x17404480830462 0x1e402a81eb071a 0x9402b8065013e) (w 0x1efc1a5806f0db6 0x46008862b00a6 0x93a012c08b011d 0x22400680270066)) (q (w 0x9403980750116 0x132008c01100de 0x1ebc02640258096 0x9c04480fe8067) (w 0xcc012402780de 0x3ec031808e804b 0x12a402c838b0686 0x12e03780530f6e)))))))) (q (q (q (q (q (w 0x4a012c38b0049 0x1b2c00285950c2a 0x1aa402580250a36 0x9401b80110c56) (w 0x23403040058022 0x2324021805100b6 0x9404980050292 0x16315801100de)) (q (w 0x1400380110049 0x1e12f8098800b 0x21a008c8310d51 0x14a009c0210046) (w 0x1854232402188e6 0xd742ca86c90d1a 0x2bc051402391de 0x10d439740258d92))) (q (q (w 0x1ac435986890ed2 0x25f40078024806f 0x1d4006400f8d96 0x832006c09f00e6) (w 0x27c02a80258002 0x34002806f00ce 0x1b2c1478010801b 0x1e400680438062)) (q (w 0x3604f8107000a 0x1b5436083ab000d 0x83c04381830d52 0x401e8083013a) (w 0x27c037808d001a 0xc40024007800a 0x1b5401180368097 0x84365804900e2)))) (q (q (q (w 0xcc14f801b0096 0x27c037808d001a 0x21a003c007000a 0x1c04e80218042) (w 0xcc0378005011a 0x1b02003c09f001a 0xa7c03e86a906ba 0xbec3208a308047)) (q (w 0x83c0aa85970d9a 0x1b2c01280230106 0x12403886d50056 0x19c01d81d3055a) (w 0x1400680070012 0x1e037809f020e 0x10c004c4a90121 0x1c04f810700f2))) (q (q (w 0x1b52006c00500de 0x25c00d829f001e 0x34018808d0012 0x1404f806f000e) (w 0x11c1df8020801f 0x27c0068033001e 0x42007c007000a 0x83c1e286450b3e)) (q (w 0xac365804f0106 0xec0e980490daa 0xcc22d8009001e 0x1c04f8107001a) (w 0x9a003c00500de 0xd40e6808d0026 0xb6c0418029045e 0x260ac80890036))))) (q (q (q (q (w 0x1ec15680690419 0x52400480050102 0x1c037809f0012 0x11c04082ac8013) (w 0x2404988c90292 0x104037809f000e 0xe40028003000a 0x1e0e88005800a)) (q (w 0x14ac296830d0015 0x97c2ed864b0d3a 0x2e0cf82d08013 0xba004c4f50011) (w 0x360ab85950bb6 0x400680df00bd 0x13cc348400d800e 0xf425489990702))) (q (q (w 0x25c436a832b143a 0x4002800d0d82 0x1c01c84a9000e 0x12000c00500d6) (w 0x4354400d80d6 0x3e1ef80168003 0x185449e84650d1d 0x23bc00785950cfa)) (q (w 0x1b5c36a80310d96 0x1c00080390d82 0x16540f78008801f 0x461638157008a) (w 0x176c004800b0a55 0x262cc85950dfe 0x7c00a80e7007d 0x1b5c00c82e9064e)))) (q (q (q (w 0xd9c10b82d08017 0x1fc1ea801d125a 0x1b34089862508ba 0x118c002851f0016) (w 0x55408386d505f6 0x36c33e800900ee 0x1b5400880cd01a2 0x3c36b809b05f6)) (q (w 0x1c23180050072 0x2600684bb0002 0x4fa005c039000d 0xbd2007c6c10656) (w 0x4601683df04ca 0x81c008806d0cf9 0x75401886cb001e 0xbec36a800d03b6))) (q (q (w 0x25c400080070016 0xc35480050012 0x12dc0e64001800e 0x9d4276400382b2) (w 0x3400086c10006 0xc16386848007 0x380410002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h79 h90 h95 h97 h103 h112 h117 h125 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2548191 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1216,(R (R Z2299 u47 47) u61 61),Z3716⟩,⟨Z332,Z1447,(R Z2671 u50 50),Z3930⟩,⟨Z614,(R (R Z1795 u97 97) u103 103),(R u90 Z2995 90),Z614⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2097,Z3420,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩⟩,⟨⟨(R u65 Z115 65),(R u90 Z1267 90),Z2329,Z3764⟩,⟨(R u1 Z415 1),Z1502,Z2753,Z4024⟩,⟨Z652,(R u98 Z1841 98),(R u127 Z3062 127),Z652⟩,⟨(R u18 Z984 18),(R u98 Z2145 98),Z3488,(R u18 Z984 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1344,Z2374,Z3835⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1539 90),(R u55 Z2863 55),(R (R Z4067 u39 39) u103 103)⟩,⟨Z700,(R u98 Z1932 98),Z3196,Z700⟩,⟨(R u18 Z1088 18),Z2203,Z3559,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1402,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3879⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),(R (R Z2938 u59 59) u61 61),Z4123⟩,⟨(R u15 Z782 15),Z2053,Z3321,(R u15 Z782 15)⟩,⟨Z1158,(R u48 Z2235 48),Z3618,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1229 u84 84) u86 86),Z2304,Z3726⟩,⟨Z369,(R (R Z1471 u31 31) u61 61),Z2690,Z3944⟩,⟨(R u15 Z620 15),(R u34 Z1811 34),Z3003,(R u15 Z620 15)⟩,⟨(R Z940 u17 17),Z2109,Z3439,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R u48 Z2333 48),Z3793⟩,⟨(R u1 Z424 1),Z1510,(R u117 Z2781 117),(R (R Z4038 u39 39) u103 103)⟩,⟨Z664,(R u117 Z1898 117),(R (R Z3092 u59 59) u64 64),Z664⟩,⟨Z1025,(R u98 Z2154 98),Z3496,Z1025⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1367 u31 31) u59 59),(R Z2378 u112 112),Z3854⟩,⟨(R u90 Z497 90),Z1617,Z2878,Z4078⟩,⟨Z719,(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),Z719⟩,⟨(R u18 Z1095 18),Z2214,Z3575,(R u18 Z1095 18)⟩⟩,⟨⟨Z262,Z1412,(R u55 Z2601 55),Z3901⟩,⟨Z548,(R u98 Z1735 98),(R Z2959 u125 125),Z4132⟩,⟨(R u48 (R u15 Z787 15) 48),Z2067,Z3328,(R u48 (R u15 Z787 15) 48)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2252,Z3633,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1248,Z2313,Z3741⟩,⟨Z379,Z1481,(R u117 Z2732 117),Z3950⟩,⟨(R u15 Z630 15),(R u34 Z1815 34),(R u127 Z3045 127),(R u15 Z630 15)⟩,⟨Z963,(R u34 Z2119 34),Z3456,Z963⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1323 82) 90),(R u48 Z2343 48),Z3816⟩,⟨(R u65 Z443 65),Z1520,(R (R Z2805 u86 86) u114 114),Z4048⟩,⟨(R Z668 u79 79),(R u34 Z1910 34),Z3111,(R Z668 u79 79)⟩,⟨(R u117 Z1065 117),(R u98 Z2161 98),Z3521,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1389 u95 95),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3863⟩,⟨(R u15 Z518 15),(R (R Z1631 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),(R (R Z4110 u39 39) u103 103)⟩,⟨(R u15 Z735 15),(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128),(R u15 Z735 15)⟩,⟨Z1135,Z2221,Z3591,Z1135⟩⟩,⟨⟨Z300,(R u90 Z1424 90),Z2629,Z3914⟩,⟨Z565,Z1746,(R Z2964 u125 125),Z4164⟩,⟨(R u48 Z797 48),Z2083,Z3339,(R u48 Z797 48)⟩,⟨Z1190,Z2259,Z3642,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1260 u17 17) u26 26),(R Z2325 u125 125),Z3760⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3958⟩,⟨(R u15 Z634 15),(R u98 Z1836 98),(R u127 Z3055 127),(R u15 Z634 15)⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3463,(R u18 Z972 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u90 (R u82 Z1332 82) 90),Z2362,Z3824⟩,⟨(R u65 Z450 65),(R u90 Z1532 90),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z4055⟩,⟨Z692,(R u34 Z1917 34),(R Z3120 u128 128),Z692⟩,⟨(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3542,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3873⟩,⟨(R u15 Z525 15),Z1649,Z2922,Z4114⟩,⟨Z777,(R u48 Z2026 48),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z777⟩,⟨(R u55 Z1145 55),(R u48 Z2228 48),Z3613,(R u55 Z1145 55)⟩⟩,⟨⟨(R u15 Z314 15),(R u90 Z1432 90),(R Z2645 u119 119),Z3923⟩,⟨Z596,(R (R Z1769 u33 33) u39 39),Z2971,Z596⟩,⟨Z820,Z2091,Z3395,Z820⟩,⟨Z1199,(R Z2271 u112 112),Z3670,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1217,(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨(R (R Z348 u79 79) u103 103),Z1464,Z2678,Z3938⟩,⟨Z615,Z1799,Z2997,Z615⟩,⟨Z917,Z2102,Z3432,Z917⟩⟩,⟨⟨(R u65 Z117 65),(R u90 Z1268 90),(R u48 Z2330 48),Z3765⟩,⟨(R u1 Z417 1),Z1503,Z2767,Z4028⟩,⟨Z653,Z1852,(R u127 Z3063 127),Z653⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3489,(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R (R Z1363 u31 31) u59 59),Z2375,Z3840⟩,⟨(R (R Z484 u2 2) u26 26),Z1542,(R u55 Z2865 55),Z4068⟩,⟨Z701,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z701⟩,⟨(R u18 Z1089 18),Z2205,Z3560,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1403,Z2594,Z3881⟩,⟨Z542,(R (R Z1657 u95 95) u128 128),Z2940,Z4127⟩,⟨(R u15 Z783 15),Z2056,Z3323,(R u15 Z783 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2240 48),Z3619,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1231 u84 84) u86 86),Z2306,Z3733⟩,⟨Z372,(R (R Z1473 u31 31) u61 61),(R (R Z2696 u84 84) u114 114),Z3945⟩,⟨(R u15 Z621 15),(R u34 Z1812 34),(R u90 Z3004 90),(R u15 Z621 15)⟩,⟨Z960,(R Z2112 u97 97),Z3445,Z960⟩⟩,⟨⟨(R u65 Z127 65),(R u90 (R u82 Z1316 82) 90),Z2339,Z3794⟩,⟨(R u1 Z426 1),Z1514,(R u117 Z2782 117),Z4039⟩,⟨(R Z665 u79 79),(R (R Z1900 u97 97) u103 103),(R (R Z3093 u59 59) u64 64),(R Z665 u79 79)⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z2157 98),Z3498,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u1 Z206 1),Z1381,(R Z2379 u112 112),Z3858⟩,⟨(R Z507 u66 66),(R (R Z1628 u31 31) u64 64),(R Z2885 u64 64),(R (R Z4103 u39 39) u103 103)⟩,⟨Z720,(R u98 Z1943 98),Z3220,Z720⟩,⟨Z1129,Z2217,Z3578,Z1129⟩⟩,⟨⟨Z275,Z1413,(R u55 Z2613 55),Z3903⟩,⟨Z554,(R u98 Z1736 98),(R Z2960 u125 125),Z4154⟩,⟨Z791,Z2070,Z3333,Z791⟩,⟨Z1182,Z2253,Z3637,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1251,Z2315,Z3756⟩,⟨Z396,Z1490,(R u117 Z2733 117),Z3951⟩,⟨(R u15 Z631 15),(R u98 Z1826 98),(R u127 Z3049 127),(R u15 Z631 15)⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2122 34),Z3458,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1325 82) 90),(R u48 Z2344 48),Z3817⟩,⟨(R u65 Z446 65),(R u90 Z1527 90),(R u63 (R u55 Z2811 55) 63),Z4049⟩,⟨(R Z670 u79 79),(R u34 Z1911 34),Z3117,(R Z670 u79 79)⟩,⟨(R u117 Z1069 117),Z2166,Z3524,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1390 u95 95),(R u48 Z2446 48),Z3864⟩,⟨(R u15 Z519 15),Z1643,(R (R Z2909 u119 119) u128 128),(R (R Z4111 u39 39) u103 103)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1955,(R (R Z3226 u125 125) u128 128),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u55 Z1136 55),Z2222,Z3593,(R u55 Z1136 55)⟩⟩,⟨⟨(R u15 Z302 15),Z1426,Z2635,Z3916⟩,⟨Z587,Z1754,Z2965,Z4165⟩,⟨Z814,(R Z2086 u33 33),Z3341,Z814⟩,⟨Z1191,Z2265,Z3644,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1262 90),(R Z2326 u125 125),Z3761⟩,⟨(R u1 Z408 1),(R (R Z1497 u95 95) u125 125),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3959⟩,⟨Z643,(R u98 Z1837 98),(R u127 Z3056 127),Z643⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3464,(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1334 82) 90),Z2363,Z3829⟩,⟨(R u65 Z452 65),(R u90 Z1533 90),Z2859,Z4059⟩,⟨Z694,(R u34 Z1918 34),(R Z3122 u128 128),Z694⟩,⟨(R u18 Z1082 18),(R (R Z2195 u47 47) u59 59),Z3543,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1399,Z2488,Z3874⟩,⟨(R u15 Z529 15),(R Z1653 u95 95),(R (R Z2933 u59 59) u61 61),Z4118⟩,⟨(R u15 Z778 15),(R u48 Z2028 48),Z3317,(R u15 Z778 15)⟩,⟨(R u55 Z1148 55),(R u48 Z2229 48),Z3614,(R u55 Z1148 55)⟩⟩,⟨⟨(R u15 Z317 15),(R u90 Z1433 90),(R Z2646 u119 119),Z3925⟩,⟨Z598,Z1780,Z2977,Z598⟩,⟨(R (R Z825 u79 79) u112 112),Z2093,Z3399,(R (R Z825 u79 79) u112 112)⟩,⟨Z1200,(R Z2275 u112 112),Z3697,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨Z353,(R (R Z1469 u31 31) u61 61),Z2679,Z3939⟩,⟨Z617,(R u34 Z1800 34),(R u90 Z2998 90),Z617⟩,⟨Z934,Z2103,Z3434,Z934⟩⟩,⟨⟨(R u65 Z118 65),Z1273,(R u48 Z2331 48),Z3773⟩,⟨(R u1 Z421 1),Z1504,Z2768,Z4030⟩,⟨Z654,(R (R (R Z1875 u33 33) u39 39) u53 53),Z3071,Z654⟩,⟨(R u18 Z986 18),(R u98 Z2151 98),Z3491,(R u18 Z986 18)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1364 u31 31) u59 59),(R Z2376 u112 112),Z3841⟩,⟨Z486,(R u90 Z1545 90),(R u55 Z2866 55),Z4076⟩,⟨Z713,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z713⟩,⟨(R u18 Z1093 18),Z2207,Z3572,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,(R u55 Z2595 55),Z3895⟩,⟨Z546,(R u34 Z1719 34),Z2946,Z4130⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z2059 u103 103) u112 112),Z3325,(R u48 (R u15 Z784 15) 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2242 48),Z3620,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1234 u84 84) u86 86),Z2309,Z3735⟩,⟨Z377,Z1478,(R (R Z2697 u84 84) u114 114),Z3946⟩,⟨(R u15 Z622 15),(R u34 Z1813 34),(R u90 Z3007 90),(R u15 Z622 15)⟩,⟨Z961,(R Z2114 u97 97),Z3451,Z961⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1319 82) 90),(R u48 Z2341 48),Z3799⟩,⟨(R u65 Z437 65),Z1515,(R u117 Z2787 117),Z4040⟩,⟨(R Z666 u79 79),Z1905,(R (R Z3094 u59 59) u64 64),(R Z666 u79 79)⟩,⟨Z1063,(R u98 Z2158 98),Z3500,Z1063⟩⟩,⟨⟨(R u1 Z207 1),Z1387,(R Z2381 u112 112),Z3860⟩,⟨Z512,(R (R Z1629 u31 31) u64 64),Z2898,(R (R Z4104 u39 39) u103 103)⟩,⟨Z722,(R u98 Z1948 98),Z3223,Z722⟩,⟨Z1132,Z2219,Z3579,Z1132⟩⟩,⟨⟨Z288,(R u90 Z1421 90),Z2622,(R (R Z3906 u39 39) u103 103)⟩,⟨Z558,(R u98 Z1739 98),(R Z2961 u125 125),Z4155⟩,⟨(R u48 Z793 48),Z2076,Z3335,(R u48 Z793 48)⟩,⟨Z1184,Z2257,Z3639,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1256 u17 17) u26 26),Z2317,Z3758⟩,⟨Z399,(R Z1494 u95 95),(R u117 Z2736 117),Z3955⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),(R u127 Z3050 127),(R u15 Z632 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2125 34),Z3460,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z146,(R u90 (R u82 Z1329 82) 90),(R u48 Z2345 48),Z3818⟩,⟨(R u65 Z447 65),Z1529,(R u63 (R u55 Z2815 55) 63),Z4050⟩,⟨Z671,(R u34 Z1912 34),(R Z3118 u128 128),Z671⟩,⟨(R (R Z1070 u81 81) u86 86),Z2170,Z3525,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1392 u95 95),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3866⟩,⟨Z522,Z1644,(R (R Z2910 u119 119) u128 128),(R (R Z4112 u39 39) u103 103)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2011,(R (R Z3227 u125 125) u128 128),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u55 Z1139 55),Z2223,Z3595,(R u55 Z1139 55)⟩⟩,⟨⟨(R u15 Z305 15),Z1427,(R Z2641 u119 119),Z3917⟩,⟨Z588,Z1755,Z2966,Z4167⟩,⟨Z815,(R Z2088 u33 33),Z3355,Z815⟩,⟨Z1196,Z2269,Z3651,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 Z1264 90),(R Z2327 u125 125),Z3762⟩,⟨(R u1 Z411 1),(R (R Z1499 u95 95) u125 125),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3960⟩,⟨Z650,(R u98 Z1838 98),(R u127 Z3057 127),Z650⟩,⟨(R u18 Z982 18),(R u34 Z2135 34),Z3465,(R u18 Z982 18)⟩⟩,⟨⟨Z176,(R u90 Z1337 90),Z2364,Z3830⟩,⟨Z459,Z1536,(R u55 Z2860 55),Z4062⟩,⟨Z695,(R u34 Z1923 34),(R Z3123 u128 128),Z695⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3550,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1400,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3875⟩,⟨(R u15 Z530 15),(R (R Z1654 u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z4121⟩,⟨(R u15 Z780 15),(R u48 Z2029 48),Z3318,(R u15 Z780 15)⟩,⟨(R Z1150 u31 31),(R u48 Z2230 48),Z3615,(R Z1150 u31 31)⟩⟩,⟨⟨(R Z323 u39 39),(R u90 Z1436 90),Z2647,(R (R Z3928 u39 39) u103 103)⟩,⟨Z609,Z1792,(R (R Z2989 u26 26) u50 50),Z609⟩,⟨(R (R Z827 u79 79) u112 112),Z2094,Z3412,(R (R Z827 u79 79) u112 112)⟩,⟨Z1202,Z2276,Z3703,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1228,Z2303,Z3724⟩,⟨Z363,(R (R Z1470 u31 31) u61 61),Z2681,Z3943⟩,⟨Z618,(R u34 Z1810 34),(R u90 Z3001 90),Z618⟩,⟨Z935,Z2106,Z3437,Z935⟩⟩,⟨⟨(R u65 Z125 65),Z1274,(R u48 Z2332 48),Z3774⟩,⟨(R u1 Z423 1),Z1508,(R (R Z2776 u50 50) u53 53),Z4035⟩,⟨Z663,(R u117 Z1886 117),Z3086,Z663⟩,⟨Z1023,(R u98 Z2152 98),Z3495,Z1023⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3848⟩,⟨(R u90 Z488 90),Z1606,(R u55 Z2869 55),Z4077⟩,⟨Z718,(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),Z718⟩,⟨(R u18 Z1094 18),Z2209,Z3574,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,Z1411,(R u55 Z2600 55),Z3896⟩,⟨Z547,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2953,Z4131⟩,⟨(R u48 (R u15 Z786 15) 48),Z2064,Z3327,(R u48 (R u15 Z786 15) 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2247,Z3632,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1235,Z2311,Z3739⟩,⟨Z378,Z1479,(R (R Z2699 u84 84) u114 114),(R (R Z3949 u39 39) u103 103)⟩,⟨Z628,(R u34 Z1814 34),(R u90 Z3010 90),Z628⟩,⟨Z962,(R Z2115 u97 97),Z3452,Z962⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1322 82) 90),(R u48 Z2342 48),Z3800⟩,⟨(R u65 Z441 65),Z1516,Z2793,Z4047⟩,⟨(R Z667 u79 79),(R u34 Z1906 34),(R (R Z3096 u59 59) u64 64),(R Z667 u79 79)⟩,⟨(R u117 Z1064 117),(R u98 Z2160 98),Z3505,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),(R u127 Z2420 127),Z3861⟩,⟨(R u15 Z513 15),(R (R Z1630 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),(R (R Z4108 u39 39) u103 103)⟩,⟨Z723,(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z723⟩,⟨(R u55 Z1133 55),Z2220,Z3589,(R u55 Z1133 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1423 90),Z2624,Z3908⟩,⟨(R Z560 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2963 u125 125),Z4157⟩,⟨(R u48 Z796 48),Z2080,Z3337,(R u48 Z796 48)⟩,⟨Z1187,Z2258,Z3641,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1259 u17 17) u26 26),(R Z2323 u125 125),Z3759⟩,⟨Z402,(R (R Z1495 u95 95) u125 125),(R u117 Z2745 117),Z3957⟩,⟨(R u15 Z633 15),(R u98 Z1828 98),(R u127 Z3051 127),(R u15 Z633 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2126 34),Z3462,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z159,(R u90 (R u82 Z1331 82) 90),Z2361,Z3823⟩,⟨(R u65 Z449 65),Z1530,(R u63 (R u55 Z2824 55) 63),(R (R Z4053 u39 39) u103 103)⟩,⟨Z678,(R u34 Z1916 34),(R Z3119 u128 128),Z678⟩,⟨(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3536,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1393 u95 95),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3868⟩,⟨(R u15 Z524 15),Z1646,Z2912,(R (R Z4113 u39 39) u103 103)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u48 Z2025 48),(R u127 Z3258 127),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u55 Z1142 55),(R u48 Z2224 48),Z3596,(R u55 Z1142 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1430,(R Z2642 u119 119),Z3918⟩,⟨Z590,Z1766,Z2968,Z590⟩,⟨Z817,(R Z2089 u33 33),Z3385,Z817⟩,⟨Z1197,(R Z2270 u112 112),Z3661,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 Z1265 90),(R Z2328 u125 125),Z3763⟩,⟨(R u1 Z414 1),Z1500,(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R Z4022 u39 39) u103 103)⟩,⟨Z651,(R u98 Z1839 98),(R u127 Z3061 127),Z651⟩,⟨(R u18 Z983 18),(R u34 Z2137 34),Z3467,(R u18 Z983 18)⟩⟩,⟨⟨Z185,Z1341,Z2365,Z3833⟩,⟨Z472,(R u90 Z1538 90),(R u55 Z2862 55),Z4064⟩,⟨Z698,(R u34 Z1924 34),Z3177,Z698⟩,⟨(R u18 Z1087 18),Z2197,Z3553,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1401,(R u117 Z2525 117),Z3876⟩,⟨(R u15 Z531 15),(R (R Z1655 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),Z4122⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 Z2031 48),Z3319,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1156,Z2233,Z3616,Z1156⟩⟩,⟨⟨Z329,Z1439,(R Z2670 u50 50),Z3929⟩,⟨Z612,(R (R Z1794 u97 97) u103 103),Z2992,Z612⟩,⟨(R (R Z828 u79 79) u112 112),Z2096,Z3417,(R (R Z828 u79 79) u112 112)⟩,⟨Z1205,(R (R Z2297 u47 47) u61 61),Z3706,Z1205⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
