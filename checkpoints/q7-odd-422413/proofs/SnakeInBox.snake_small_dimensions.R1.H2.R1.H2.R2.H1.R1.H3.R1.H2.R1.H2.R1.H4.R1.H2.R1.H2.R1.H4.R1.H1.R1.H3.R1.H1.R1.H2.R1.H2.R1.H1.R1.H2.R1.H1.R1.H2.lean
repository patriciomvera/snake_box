import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16241279077) (lf 548871) (lf 548871)) (lf 15906250925) (lf 16711885013) (lf 3506479)) (node (lf 1220629) (lf 3825655831) (lf 1827035) (lf 3187075)) (node (lf 120409073868947) (lf 175926223011896) (lf 132507057873101) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 942135) (lf 138550948364346))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 131403384971431) (lf 1558296054712647706) (lf 3522881)) (node (lf 87421443301511) (lf 94300641405253634983526424) (lf 1089996469384528034) (lf 13087473688)) (node (lf 103914654638221) (lf 1663171) (lf 16175194287) (lf 16107462768)) (node (lf 56628003266567) (lf 925775) (lf 1711436585663037532) (lf 14630469699))) (node (node (lf 13624369291) (lf 1080969475564863656) (lf 68725987057755) (lf 3473755)) (node (lf 10330573028832560988180) (lf 35738222026797) (lf 66528037642281) (lf 102265050841116)) (node (lf 122606352326811) (lf 13490512007) (lf 7852679219) (lf 131953073193006)) (node (lf 32438747504683) (lf 1744981) (lf 3195139) (lf 16913031292))) (node (node (lf 927828394254614662) (lf 8929061900174174208146) (lf 123709890928797) (lf 3457387)) (node (lf 50029859659787) (lf 139100906021045) (lf 130307900137643) (lf 95668115193886)) (node (lf 123708011454621) (lf 129207314784459) (lf 139104933028083) (lf 133053121708086)) (node (lf 129204361715851) (lf 14967054487) (lf 3408159) (lf 131956025983066)))) (node (node (node (node (lf 1204359) (lf 16913309820) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 15101272217) (lf 3326259)) (node (lf 117108525703317) (lf 12282380454) (lf 1826975) (lf 3416479)) (node (lf 8043618172539944263826) (lf 106115557105825) (lf 130307900154029) (lf 12483584058)) (node (lf 1417385) (lf 183623744045126) (lf 8121131097) (lf 119859653066816))) (node (node (lf 891803995751956615) (lf 1071953480082833550) (lf 122610379350171) (lf 3260741)) (node (lf 12282175639) (lf 1414163272302936090) (lf 1876195) (lf 10201374744)) (node (lf 8117414157133615939732) (lf 1646787) (lf 1080995317913600174) (lf 16912769148)) (node (lf 100617059360903) (lf 925793) (lf 14020088509751603462204) (lf 1876163))) (node (node (lf 112711552966797) (lf 92487031301390908245950482) (lf 68725987057741) (lf 3375457)) (node (lf 972865490711134356) (lf 68723570860077) (lf 132506789159081) (lf 113260167282716)) (node (lf 999887088878043286) (lf 15638012103) (lf 134706483585203) (lf 102266795671606)) (node (lf 58827831894059) (lf 14564368595) (lf 3416479) (lf 15369617486))) (node (node (lf 3422724115) (lf 4094107701) (lf 139103053717661) (lf 3309933)) (node (lf 102815008792731) (lf 106115557138589) (lf 1071986469458690218) (lf 10603749406)) (node (lf 1008911880453079196) (lf 129206509461643) (lf 139104664576181) (lf 12482797626)) (node (lf 8633859947400709554314) (lf 14161600663) (lf 3522847) (lf 15033213024)))) (node (node (node (node (lf 1335435) (lf 16643981414) (lf 1335435) (lf 1335435)) (lf 20267261990) (lf 136904298930389) (lf 3473723)) (node (lf 1237015) (lf 100617260679318) (lf 123710025212121) (lf 3383707)) (node (lf 51131384569883) (lf 106115489988768) (lf 139104127393965) (lf 13825761358)) (node (lf 1876141) (lf 999912930287337614) (lf 8120901689) (lf 12885737536))) (node (node (lf 9597722763) (lf 106114751783081) (lf 999920078253867210) (lf 3342667)) (node (lf 100615985488007) (lf 103916399583387) (lf 7047274595) (lf 131951596797976)) (node (lf 1302559) (lf 1745097) (lf 132507192074417) (lf 11677491246)) (node (lf 3825541159) (lf 16309199059) (lf 139104127525053) (lf 15705071722))) (node (node (lf 96217938911371) (lf 133603213615283) (lf 139103322218715) (lf 3539297)) (node (lf 1269787) (lf 35738221912093) (lf 1925227) (lf 10469818396)) (node (lf 88521357631641) (lf 50033081294923) (lf 134156727763122) (lf 113261912113206)) (node (lf 102816082665643) (lf 16443449557) (lf 3383707) (lf 133054732320846))) (node (node (lf 12013707411) (lf 16443154611) (lf 9298167940976811344028) (lf 3457393)) (node (lf 102814874558603) (lf 139101174472861) (lf 1941613) (lf 123155906297886)) (node (lf 352291) (lf 8634004080183119200394) (lf 9298276040563618513076) (lf 123157785346106)) (node (lf 7315234859) (lf 122060287819926) (lf 3309861) (lf 131956428636256)))) (node (node (node (node (lf 873787397950750854) (lf 136355146301546) (lf 873787397950750854) (lf 873787397950750854)) (lf 131403519221931) (lf 136903761928345) (lf 3375425)) (node (lf 10256632912558071889926) (lf 66524816023605) (lf 123709958095008) (lf 10939990040)) (node (lf 103914654638235) (lf 614467) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 30239724216359) (lf 8781650092016033906830) (lf 16712106200) (lf 136352327729216))) (node (node (lf 10403045515) (lf 132504104607913) (lf 999919527894007962) (lf 3211609)) (node (lf 6715326495144419672198) (lf 103366643761306) (lf 13208337187768711561254) (lf 86871887822876)) (node (lf 19193389082) (lf 1876181) (lf 132507124990128) (lf 123156980039726)) (node (lf 15637749927) (lf 14698569875) (lf 139104060407996) (lf 16241942642))) (node (node (lf 113810124955783) (lf 133602945163411) (lf 139103053766861) (lf 3309929)) (node (lf 50031738724379) (lf 106115557187757) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 123705863954585) (lf 99740291233316286277107722) (lf 68727597867123) (lf 15369420854)) (node (lf 129205167038635) (lf 16443416725) (lf 3391773) (lf 14630559834))) (node (node (lf 12013756563) (lf 1098981675319574676) (lf 15101321435) (lf 3309941)) (node (lf 120407194820755) (lf 9298023808194401697964) (lf 68726792233005) (lf 128653464518686)) (node (lf 1466531) (lf 14832738507) (lf 991347) (lf 128655343566906)) (node (lf 11611234445) (lf 53332287332377) (lf 3309867) (lf 835685))))) (node (node (node (node (node (lf 155659) (lf 16242221170) (lf 155659) (lf 155659)) (lf 12684992653) (lf 14564368537) (lf 3522863)) (node (lf 15944596496403) (lf 3691405351) (lf 14967070927) (lf 3219847)) (node (lf 120409073868939) (lf 175926223011896) (lf 132507057873069) (lf 11678277678)) (node (lf 1384611) (lf 15906480269) (lf 843831) (lf 12885450816))) (node (node (node (lf 11208417415) (lf 136355683172466) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 1558296054712582170) (lf 3547567)) (node (lf 100615985504407) (lf 1531963) (lf 860261) (lf 113259898847256)) (node (lf 121508719763613) (lf 1728707) (lf 16040943823) (lf 16241279011)) (node (lf 88859811120682653817520134) (lf 7584096333) (lf 1711436585663037500) (lf 14631329882))) (node (node (lf 13624500363) (lf 1466419) (lf 53332555816989) (lf 3490139)) (node (lf 119307817394327) (lf 35738222026781) (lf 13282196222757368004648) (lf 105563585773596)) (node (lf 88521357582479) (lf 13893165191) (lf 64329148424243) (lf 133052584837166)) (node (lf 58827026571307) (lf 5973385299) (lf 3293443) (lf 119860592590926))) (node (node (lf 927837190347636870) (lf 1482805) (lf 139103322218701) (lf 3506539)) (node (lf 50031738740763) (lf 103916399599773) (lf 131407411962059) (lf 100066161770526)) (node (lf 123708011454617) (lf 120410282221707) (lf 136905641320661) (lf 136351656640566)) (node (lf 129205167022219) (lf 14564253847) (lf 3440927) (lf 133055537627226)))) (node (node (node (node (lf 1335431) (lf 15704342630) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 16711885001) (lf 3211577)) (node (lf 954862087250813074) (lf 12282380438) (lf 14966972575) (lf 3473789)) (node (lf 8043618172539944263818) (lf 106115489988768) (lf 139104396091597) (lf 12886237248)) (node (lf 1482921) (lf 131405532717255) (lf 8121131065) (lf 123158187999296))) (node (node (lf 204807) (lf 1071952929991475342) (lf 121510733439179) (lf 3293509)) (node (lf 100615985488019) (lf 1414162721943142426) (lf 1908965) (lf 15369175064)) (node (lf 8117414157133615939724) (lf 1679555) (lf 1974385) (lf 100067235512366)) (node (lf 783718705347707014) (lf 1728595) (lf 139104664527069) (lf 835651))) (node (node (lf 112160656171146) (lf 102816619602099) (lf 68725987057693) (lf 3408225)) (node (lf 118757524684948) (lf 68723570860061) (lf 136904835670185) (lf 119857237147676)) (node (lf 999887088878043278) (lf 15638143177) (lf 133605898215603) (lf 105565330604086)) (node (lf 58827026554891) (lf 14832804051) (lf 3482023) (lf 13825261646))) (node (node (lf 1812127763) (lf 7852236853) (lf 139103053652125) (lf 3285391)) (node (lf 120407194837147) (lf 139101174472885) (lf 1071986469458493610) (lf 13087522846)) (node (lf 1008911880453079192) (lf 129207314768011) (lf 139104933028053) (lf 13087752250)) (node (lf 8633913990596238000266) (lf 122060287918278) (lf 3178789) (lf 15369764960)))) (node (node (node (node (lf 1597579) (lf 16912449638) (lf 1597579) (lf 1597579)) (lf 166029410254886) (lf 136904298930377) (lf 3506491)) (node (lf 17044108140563) (lf 35737953558553) (lf 123710025179297) (lf 85772107743256)) (node (lf 51131384569877) (lf 12953452704) (lf 9298240007368016167116) (lf 14630469667)) (node (lf 1876149) (lf 1071970524325265550) (lf 136905641238745) (lf 128655746220096))) (node (node (lf 10403029131) (lf 132503030849705) (lf 999920078253867162) (lf 3359055)) (node (lf 10671546503) (lf 102816351084699) (lf 7047274535) (lf 133051108442136)) (node (lf 157232243359766) (lf 1876169) (lf 132507057856689) (lf 13087653934)) (node (lf 7046766631) (lf 14295916691) (lf 139104597410012) (lf 16107044931))) (node (node (lf 113810124955787) (lf 133602810945683) (lf 123709890977949) (lf 3539303)) (node (lf 32437673631771) (lf 68723839311917) (lf 59930565173323) (lf 128653330300956)) (node (lf 106113677910173) (lf 58829979639883) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 96218878664843) (lf 14564368533) (lf 3211543) (lf 136353267253326))) (node (node (lf 10403111059) (lf 12685058197) (lf 9298167940976811278492) (lf 3482023)) (node (lf 120407060603019) (lf 139100905971869) (lf 68727060930667) (lf 10604027934)) (node (lf 417827) (lf 8634058123378647646346) (lf 9150688575524852891828) (lf 12483076154)) (node (lf 7315365933) (lf 122059885166742) (lf 3326245) (lf 133055940280416)))) (node (node (node (node (lf 2617434119) (lf 138554169589866) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 9150593986187708924056) (lf 3408193)) (node (lf 87421443301523) (lf 35737953443865) (lf 123709958062240) (lf 100065759117336)) (node (lf 121506840682651) (lf 680003) (lf 9298240007367613317292) (lf 835619)) (node (lf 56628003282983) (lf 6510207053) (lf 16712007896) (lf 138551351017536))) (node (node (lf 11476787339) (lf 864788446912544936) (lf 1810525) (lf 3277145)) (node (lf 1253401) (lf 102816283967642) (lf 1908841) (lf 10940022812)) (node (lf 19193389078) (lf 1026937276964864194) (lf 132507124957360) (lf 15369355310)) (node (lf 15637815465) (lf 16309182611) (lf 1958111) (lf 16643981379))) (node (node (lf 113811198697607) (lf 133603213598867) (lf 121510733389981) (lf 3342697)) (node (lf 32437673615379) (lf 106115557187741) (lf 1630362445917274154) (lf 138548935098396)) (node (lf 123708011454623) (lf 120410416455883) (lf 68727597867093) (lf 12214648886)) (node (lf 129204227498123) (lf 14967054547) (lf 3490077) (lf 15369715802))) (node (node (lf 14161240211) (lf 1499191) (lf 1843423) (lf 3342709)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 110016382146554406048989228) (lf 131951999451166)) (node (lf 1859747) (lf 15906480331) (lf 991335) (lf 131953878499386)) (node (lf 15906218155) (lf 66526963769369) (lf 3359023) (lf 1876070))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 15101272265) (lf 3162419)) (node (lf 46731190542357) (lf 3691307031) (lf 14967070879) (lf 3375485)) (node (lf 6862900449933387776138) (lf 21475369020) (lf 139104127639757) (lf 12214255651)) (node (lf 1417379) (lf 1062970472097464460) (lf 2039929) (lf 13087801408))) (node (node (node (lf 13355901063) (lf 138554706460786) (lf 13355901063) (lf 13355901063)) (lf 1071953480082866342) (lf 1558295504352788506) (lf 3178821)) (node (lf 10671562903) (lf 1414163272303001642) (lf 893029) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 1859779) (lf 16040943791) (lf 16241680498)) (node (lf 100617059377319) (lf 794701) (lf 1711436585662906428) (lf 15033172035))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 68725718605853) (lf 3539291)) (node (lf 119307817394325) (lf 68723839311931) (lf 136905372803273) (lf 10469531676)) (node (lf 122606352326807) (lf 927851487757353094) (lf 134706483716307) (lf 136351119769646)) (node (lf 58827831877675) (lf 5704933397) (lf 3326211) (lf 123159127523406))) (node (node (lf 927837191354310794) (lf 3825639475) (lf 123709890863261) (lf 3539307)) (node (lf 87421711769747) (lf 139100906021037) (lf 131407411962027) (lf 102265185058846)) (node (lf 864779649745649816) (lf 129207314800843) (lf 136905641320629) (lf 138550679928886)) (node (lf 6862972516324592599178) (lf 14967005383) (lf 3473695) (lf 136354072559706)))) (node (node (node (node (lf 1597575) (lf 16107044966) (lf 1597575) (lf 1597575)) (lf 166029410254886) (lf 14564270233) (lf 3359035)) (node (lf 954862087519248530) (lf 100617260679318) (lf 1843297) (lf 3506557)) (node (lf 8043618171440365453450) (lf 12953551024) (lf 139104396091565) (lf 1335363)) (node (lf 1876137) (lf 131405532684431) (lf 8121032793) (lf 12885729344))) (node (node (lf 1138699) (lf 106114751783085) (lf 121510733439131) (lf 3342661)) (node (lf 10671546515) (lf 103916399648939) (lf 1941733) (lf 10201382936)) (node (lf 8117414155484147122316) (lf 1745091) (lf 202317723697256) (lf 102266258800686)) (node (lf 819747502366670982) (lf 12470512450370236071954) (lf 139104664527037) (lf 1597542))) (node (node (lf 112161729912970) (lf 100617462112403) (lf 123709890978005) (lf 3490145)) (node (lf 118757994471574) (lf 35738221977629) (lf 1080992018976014504) (lf 123155772080156)) (node (lf 999887088878010510) (lf 127557845983430) (lf 134156727894226) (lf 12214362166)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 3514795) (lf 128656685744206))) (node (node (lf 3422773267) (lf 12685058227) (lf 9298167940976811344076) (lf 3375473)) (node (lf 102814874558611) (lf 106115557073053) (lf 1062978719843958954) (lf 113260301500446)) (node (lf 1008911880453062808) (lf 8634058124478226456770) (lf 139104933028021) (lf 113262180548666)) (node (lf 1417261) (lf 122060287918230) (lf 3195173) (lf 15033221216)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 123709622395033) (lf 3522875)) (node (lf 17044108140551) (lf 66524816023607) (lf 123709890961569) (lf 86871619387416)) (node (lf 10478164998020038606868) (lf 1597507) (lf 9298240007368016167084) (lf 14631067738)) (node (lf 1026919682631073954) (lf 1071978770998050958) (lf 136905574121688) (lf 131954281152576))) (node (node (lf 11476770955) (lf 132504104607919) (lf 999920078253801626) (lf 3457359)) (node (lf 12282224791) (lf 103366643826858) (lf 6913024039) (lf 136349643374616)) (node (lf 157232243359766) (lf 1745101) (lf 132507124990184) (lf 113261375242286)) (node (lf 7046897705) (lf 133605361361107) (lf 139104597409980) (lf 16107724912))) (node (node (lf 113811198697611) (lf 102816619585683) (lf 139103053766869) (lf 3178857)) (node (lf 50029859676187) (lf 68723839311901) (lf 59930564976683) (lf 131951865233436)) (node (lf 123705863954589) (lf 50033081278475) (lf 133605831098546) (lf 123157516910646)) (node (lf 129204361732267) (lf 16443482325) (lf 3424537) (lf 138552290541646))) (node (node (lf 12013723795) (lf 16443220149) (lf 9298154428528259072156) (lf 3506545)) (node (lf 120409073885339) (lf 139100905906333) (lf 68727060930637) (lf 15369224222)) (node (lf 1368227) (lf 1679437) (lf 9298262528114529304756) (lf 15369453626)) (node (lf 11879686315) (lf 1777753) (lf 3162407) (lf 136354475212896)))) (node (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 131403519221927) (lf 1794139) (lf 3473729)) (node (lf 100615582834835) (lf 66524816023593) (lf 1859683) (lf 102264782405656)) (node (lf 121508719730843) (lf 811075) (lf 16175194347) (lf 1335398)) (node (lf 30239724199943) (lf 7584096335) (lf 2072701) (lf 13825065027))) (node (node (lf 13624270987) (lf 1080961229026328744) (lf 53332555817045) (lf 3359067)) (node (lf 48932092846103) (lf 1548349) (lf 66528037642343) (lf 95667980976156)) (node (lf 88521357615255) (lf 1630279) (lf 132506990739632) (lf 11677777966)) (node (lf 127555161366694) (lf 133605361344659) (lf 1949918) (lf 16644595832))) (node (node (lf 113811198828687) (lf 6863008549520194945170) (lf 139103053766813) (lf 3359083)) (node (lf 50029859659795) (lf 139101174472891) (lf 1630361895557480490) (lf 10603487262)) (node (lf 106113677893785) (lf 129206509478091) (lf 68727597867061) (lf 128655075131446)) (node (lf 102816082649227) (lf 14564352199) (lf 3522845) (lf 14630568026))) (node (node (lf 14161436819) (lf 3825655859) (lf 15101321423) (lf 3252619)) (node (lf 120407194820747) (lf 9298023808193998979228) (lf 110016824868412175078228012) (lf 133051511095326)) (node (lf 368681) (lf 13758980237) (lf 991287) (lf 133053390143546)) (node (lf 12685025453) (lf 1549304248486494232) (lf 3408175) (lf 15705350250))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 16711950553) (lf 3309875)) (node (lf 99516339658901) (lf 100617327796375) (lf 1827023) (lf 3391869)) (node (lf 8043492070650799079562) (lf 21475369016) (lf 139104127639725) (lf 12215148598)) (node (lf 1482915) (lf 1695823) (lf 8121131113) (lf 113262583201856))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 1071953480082866318) (lf 122610379350219) (lf 3195205)) (node (lf 10268893319) (lf 1414163272303001626) (lf 958565) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 1459221260487196738) (lf 16040714415) (lf 16644333688)) (node (lf 100616656707719) (lf 925773) (lf 1711436585126035516) (lf 15033983072))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 68725987057749) (lf 3318163)) (node (lf 87971199107220) (lf 68723570860085) (lf 136905372803241) (lf 13087506460)) (node (lf 122606352326799) (lf 14564270279) (lf 134706483716275) (lf 138550143057966)) (node (lf 32438747488267) (lf 7852466261) (lf 3350935) (lf 13825253454))) (node (node (lf 927837191354310790) (lf 7852171315) (lf 139103322218653) (lf 3244397)) (node (lf 87421711769739) (lf 139100906021021) (lf 1071986469458690250) (lf 105563719991326)) (node (lf 1008894837821505688) (lf 120410416439435) (lf 139104664576213) (lf 105565599039546)) (node (lf 8633913991695816810658) (lf 14967005335) (lf 3490079) (lf 138553095848026)))) (node (node (node (node (lf 1204363) (lf 16241279078) (lf 1204363) (lf 1204363)) (lf 20267261994) (lf 16711884953) (lf 3391803)) (node (lf 954862087519273109) (lf 12282282134) (lf 193520556802136) (lf 3539325)) (node (lf 8043618172539877081226) (lf 12953551008) (lf 132507057627309) (lf 1597603)) (node (lf 1482925) (lf 1071978770998051014) (lf 8121032761) (lf 15369502784))) (node (node (lf 2885902347) (lf 132503030849709) (lf 121510733373595) (lf 3162443)) (node (lf 12282159251) (lf 103916399648923) (lf 2007269) (lf 128653061865496)) (node (lf 8117414157133615890572) (lf 1679561) (lf 132507192107185) (lf 105564793733166)) (node (lf 1384489) (lf 14698586323) (lf 139104664395965) (lf 15704342595))) (node (node (lf 112161730035853) (lf 133602945179827) (lf 123709890977997) (lf 3514795)) (node (lf 118757994471572) (lf 68723839311925) (lf 1117020815994978472) (lf 15369207836)) (node (lf 999886538786652302) (lf 1663051) (lf 134156727894194) (lf 13087719478)) (node (lf 90068884532266470469812234) (lf 14832836821) (lf 3547567) (lf 131955220676686))) (node (node (lf 5570256915) (lf 12148170901) (lf 8265136760400524181660) (lf 3408241)) (node (lf 120407060603027) (lf 139101174472877) (lf 1071985919098699946) (lf 119857371365406)) (node (lf 319523) (lf 8043708269824413548682) (lf 136905641074869) (lf 119859250413626)) (node (lf 4094009387) (lf 118761350283414) (lf 3227941) (lf 128657893703776)))) (node (node (node (node (lf 1597587) (lf 133056611369066) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 136904298930329) (lf 3350935)) (node (lf 30238650343447) (lf 35737953542169) (lf 123709958095064) (lf 10200834072)) (node (lf 1279072875734867994) (lf 581699) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 1368103) (lf 1071978770998018190) (lf 16712106216) (lf 133053792796736))) (node (node (lf 13624254603) (lf 132504104607917) (lf 990912328639266970) (lf 3162451)) (node (lf 12282159239) (lf 103366643826842) (lf 6912794663) (lf 138548666662936)) (node (lf 157232243359766) (lf 1876173) (lf 1085498367919587504) (lf 119858445107246)) (node (lf 11879653543) (lf 16309248211) (lf 139104597278908) (lf 16241279043))) (node (node (lf 96217938911367) (lf 133603213631667) (lf 121510733455517) (lf 3211625)) (node (lf 50029725442067) (lf 106115557187765) (lf 1630362445917470794) (lf 133051376877596)) (node (lf 106113677910169) (lf 99740291179273090748661770) (lf 2007157) (lf 12214640694)) (node (lf 102815948431499) (lf 14832803989) (lf 3522841) (lf 123159932829786))) (node (node (lf 14161207443) (lf 16443154581) (lf 9298167940976408625308) (lf 3539313)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 68727060930605) (lf 10604036126)) (node (lf 1400995) (lf 893005) (lf 9298276040562678857908) (lf 12483084346)) (node (lf 12684992683) (lf 66526963769429) (lf 3162411) (lf 138553498501216)))) (node (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 1558296054712647754) (lf 3506497)) (node (lf 10268893331) (lf 66524816023577) (lf 1053967672365564066) (lf 105563317338136)) (node (lf 103914654638229) (lf 1630403) (lf 16175194319) (lf 15704809578)) (node (lf 56628540203047) (lf 794703) (lf 68726792364093) (lf 13826023502))) (node (node (lf 11476885643) (lf 1080969475564880040) (lf 53332555817037) (lf 3391835)) (node (lf 5973155865) (lf 35738222026805) (lf 62129454243881) (lf 100066027552796)) (node (lf 88521357615247) (lf 13893181639) (lf 1990771) (lf 128654538260526)) (node (lf 1400875) (lf 8929206032956583854226) (lf 3162371) (lf 16912449603))) (node (node (lf 783713206178758790) (lf 8929043885775664726162) (lf 139103322218709) (lf 3391851)) (node (lf 32437673615371) (lf 103916399665309) (lf 130307900334251) (lf 10940039198)) (node (lf 123705863938201) (lf 113813212455051) (lf 112434528969722038816768052) (lf 131953610063926)) (node (lf 129205167055019) (lf 14564352151) (lf 3359007) (lf 128657491050586))) (node (node (lf 7748434236364146507923) (lf 3825655847) (lf 15101321375) (lf 3449251)) (node (lf 120409073901723) (lf 1581121) (lf 139104396091627) (lf 136350046027806)) (node (lf 434221) (lf 15906611405) (lf 942183) (lf 136351925076026)) (node (lf 11879686285) (lf 15101272277) (lf 3457327) (lf 16108003440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd4414c39d0fa5 0x1a442ef482b903e 0x4dc417c619105b 0x20ce01d83949063) (w 0x186241ac3fb0d59 0x20bc18248378d22 0x1fc41fd86b09073 0x38c09b483b903e)) (q (w 0x20fe01d805e907b 0x1fb2310c5cf0c41 0x187a41ac811106a 0x21062f383070b9a) (w 0xe5a421c0d1056d 0x38c3b84845803a 0x1036206833a908f 0x1dda424c6910bf5))) (q (q (w 0x1922425c7dd01c6 0x213e09d884d905a 0x2032306c6910c19 0xea437d48518752) (w 0x20de41b85fa90a7 0x139a42ac3650861 0x19b242bc321064a 0xf41cb48598d22)) (q (w 0x21761af833a90b7 0x17a242fc0390729 0x19f433345e98b9e 0x8aa27ec4fd0bde) (w 0x6fc15c45ef83be 0x4e410780d10ccf 0x19f62e885df0bf6 0x218640f83a90fe9)))) (q (q (q (w 0x1b52431c1a9051d 0x83a432c7e10886 0x17922fdc5d10bf6 0x1dea433c5ff0ce6) (w 0x21ae3b888698752 0xa42436c0910515 0x38c09c486f832e 0xc411f820890e3)) (q (w 0x440ca803b00aa 0x15ec2be875a8063 0x1d8c2c18810847f 0x724107423f847e) (w 0x5e412d801890e7 0x21de2bd87dc90eb 0x9242f586810c09 0x2d40a746058302))) (q (q (w 0x21ee162830090f3 0xb1e2ae82c70b45 0x13aa43ec0270355 0x4ea43fc227007a) (w 0x7ec2da4881812e 0x183430c488383ee 0x221e27f8534910b 0x166a444c4790931)) (q (w 0x15842a8488b881e 0x20be417813a911b 0x105424d488f860a 0x1a1c344864a882b) (w 0x224e052814c9123 0x52a44ac0a50291 0x1744342489780ba 0x1936327864c9133))))) (q (q (q (q (w 0x19cc31a489b8c3e 0x227e11c8312913b 0x186a44cc8990bbd 0xc14450c6870d12) (w 0x2296348863c9147 0x173430948a78c92 0x22ae344860e9153 0x22a432148ad8bc2)) (q (w 0x1e8c38a80189153 0x22be45286848e2b 0x22c639487c10031 0x1c2e3c2870b0031) (w 0x1c6638c87a70031 0x1c263b587090031 0x17cc19385c70c59 0x118c22f833a9167))) (q (q (w 0x11641ad8434916b 0x100e201840c916f 0x17fa206c3b707d5 0x22e610885ff8b96) (w 0xbdc2da48bb8c3a 0x6440c984ad095e 0x42c007810885ef 0x1e1c293872e8213)) (q (w 0x4c00b81048217 0xc841918430917b 0x230612182a6917f 0x230e25684af0b65) (w 0x1d422efc8590bbd 0x62462c7d30afa 0x180a463c74f0e0e 0x232610886038b9e)))) (q (q (q (w 0xcea465c22d0621 0x1a2434348cd88b2 0x17362e685e6919f 0x6522f3c40f0b31) (w 0x1a0c2f648d18372 0x52a2f6c1810c16 0x64305c0fb00a6 0x1c1e3a787070ea2)) (q (w 0x16d2469c625064d 0x65246ac4ad095e 0x16f2394c8090e52 0x15f437f480988fe) (w 0x171c2f948d78dc6 0x1440a545c78302 0x3dc04d81488be7 0x23662b085988137))) (q (q (w 0xad246dc47b0b79 0x237616c830d03ea 0x166c257856511a1 0xad2468c1750b32) (w 0xaea46fc2b7007e 0x212432448e18076 0x226c18248e38422 0x239e1dc83ec91cb)) (q (w 0xa42474c0530e15 0x1c52475c17502f2 0x23b607f80fb01ee 0x53a477c1df0449) (w 0x23ce07d88f180a2 0xfca474c8e90f0d 0x13aa47ac31f0646 0x122c0a748f783be)))))) (q (q (q (q (q (w 0x15f43fa48f980ba 0x8d418648fb8eaa 0x13f627e818091fb 0xc1247fc5610a9d) (w 0x11f42de49019176 0x18ce34886329207 0x125a482c6890c7d 0x241e2cd84c5116a)) (q (w 0x24263a382351041 0xe5a485c89d0bc9 0x8dc188490d80aa 0x17a488c2ef121f) (w 0x244e1cb838f007a 0x1b6a48ac3670861 0x1b4248bc2c50586 0x1df248cc7770586))) (q (q (w 0x1d1a48dc6d70586 0x4ea48ec6bd05aa 0x17b415048419082 0x1c0c39980188543) (w 0x23d447580188bdb 0x1e7c38880188e07 0x23ae137808c8e23 0x247e36680d50fad)) (q (w 0x248625484af0a99 0x154491c1dd044d 0x844433813a924b 0x6ae0ba81aa924f) (w 0x8a2494c1b90a75 0x1b42495c1a50462 0x24b63bb86f701a6 0x24be16b824b0569)))) (q (q (q (w 0x24c625584af0b2d 0x274499c2550515 0x24de1a5853a926b 0x1f5a49cc5cb0ce1) (w 0x24ee36687f7088a 0x24f60fb820509d5 0xaa2348c6910cb9 0xc1a49fc2cb0392)) (q (w 0x216432e49419176 0xe5a32ec4d90a5a 0xc841c748598686 0x22841814943863e) (w 0x251e29c8850928b 0xe5a4a4c4ad0a31 0x2214153494b804a 0x16fe34085be929b))) (q (q (w 0x253e0c080050bd6 0x84a0e1c1c30396 0x173409941cb8392 0x25462fe82128267) (w 0xc124a9c6190609 0x20dc182495585aa 0x25661628957841e 0x172630785c912a1)) (q (w 0x7aa4a8c8cf0cdd 0x1a242fe495b83ea 0xb14182460f8c1e 0x257e45185a492bb) (w 0x258614982950d69 0xc32442c8850551 0x259611c896385f6 0x1d124b3c1890316))))) (q (q (q (q (w 0x10ca4b4c77f0392 0x173c30a496b81fe 0x185616585a48b9f 0x12860bd84a90941) (w 0x5324b6c60d0d09 0x104277496f80b2 0xe843f84971807e 0xec01e84ee92e7)) (q (w 0xa5614a830692eb 0x13a24bbc3a90f9d 0x172c30e497989fe 0x25ee1ea846e8b97) (w 0x16ca2e5c5cb0ce1 0xea4358467189fe 0xfc01d814a92fb 0x233622a88cc8297))) (q (q (w 0x25dc3e2497f8862 0x260e19f838e9303 0x10ca4c2c3d10ae5 0x19cc33049878202) (w 0x7dc0fe82269313 0x26360db82269317 0x136a4c7c2eb0b6d 0x1a2432f44db8392)) (q (w 0x26461d4881c8cbf 0x10e24c9c3d50b71 0x18da4cac3210646 0x265e31286378d02) (w 0x169a317c6810c5d 0xcfc1f8499989e6 0x125a4cec4051337 0x1e524cfc3c90796)))) (q (q (q (w 0xedc21c49a18742 0x269629383949347 0xcea4d3c33f0675 0xb2c36149a9889e) (w 0x8c01383f29357 0x26be1e7833a935b 0x26c600f80270721 0x23a63c3805911d1)) (q (w 0x125a4d9c35b0675 0x6ec26749b58856 0xcea4dbc5350a72 0x16f24dcc3ff080a) (w 0xd0c1f949bb8a3e 0x26fe209833a937b 0xcea4e0c1c90ecd 0x11344d449c38796))) (q (q (w 0x271e25d859a938b 0xe5a4e4c1bb0b35 0x147c1c749cb80a6 0x273e2ff820e939b) (w 0x2746293805d0731 0x1a6635086990031 0x169a4e9c4070935 0x18922e8c5d10d0a)) (q (w 0x16fe19380050b7e 0x30404280830056 0x216292849e8057 0x91e1228247129d) (w 0x18962d782750aed 0x1f820c1c1830031 0x95c15d49d58742 0x276616c82b893af))))))) (q (q (q (q (q (q (w 0xc3a459c8b30301 0x16ca4edc31303fa 0x132c2ca49dd87a2 0x127e254849e93bf) (w 0x11ca472c8e5091d 0xa42238c471066a 0xedc1f6447384ae 0x278e1d0874093c3)) (q (w 0x2796291851d0e6a 0x10cc4f3c3d50a99 0x253418249e9876a 0x11fc0ac809a929b) (w 0x148c1b2838e8137 0x132c205859493d7 0x27be1e5833b13db 0x27c61f9834707d9))) (q (q (w 0x4dc4f9c84d091d 0x10e41bc843293eb 0x27e612b855493ef 0x4e24fdc6890bc1) (w 0xd542df49fd915a 0x22b4154435586a2 0x280620383ec93ff 0xdc2501c2050b65)) (q (w 0x281621984310082 0x1462503c2d50605 0x174431e451986fe 0x13cc26b45d1883e) (w 0x28260ae830e8c7b 0x20f44fdc9fb0c7d 0xc1a505c0e30846 0x10444df4a0d853e)))) (q (q (q (w 0xd4c06a8422937f 0x2846298859a941f 0x14ec29a82010a31 0x198433986408a33) (w 0x9c413a82b48cc3 0x285606981369427 0x8aa50bc4410845 0x2866293898d931a)) (q (w 0x286e1cb801f1225 0x123a42fc04110bd 0x287621088a7914e 0x1ce250fc2570a9d) (w 0x160c3954a21873e 0x28960f189d69447 0x6aa316c62d064d 0xbc41874a27836e))) (q (q (w 0xe4e2dd83929453 0x123a515c57b0e89 0x1a1c3448a2d8c96 0x28be515873c8d0f) (w 0x18b2518c2db1411 0x34409b4a338736 0x28de1788a08946b 0x53a51cc5230b79)) (q (w 0x22842d34a3b80a6 0x28fe1628303147b 0x29061e883d5092d 0xe22521c84d026d) (w 0x1af231ac6730c6a 0x941f646738596 0x148c1c74a4587d6 0xe54010838e948f))))) (q (q (q (q (w 0xd0c00e83989493 0xb2c1534399937a 0x293615a872c9497 0xc32527c2bd0596) (w 0xd141f54a518472 0x101c2cc4a53948a 0x295e203849694ab 0xa2c52cc0230355)) (q (w 0x62c52c4a5b8512 0x293252cc2890516 0x1cb2526c2bd058a 0xea439c4a5d8572) (w 0x1dc1454a5f8e82 0x1594127854e94c3 0x18a41d1832694c7 0x19242474a658cd6))) (q (q (w 0x29a6453841e94cf 0x16ca535c275056d 0x20cc2754a6d8ac2 0x29c607182aa94df) (w 0x1cba539c02707dd 0x126c232815b123a 0x13942aa491d892e 0xd84227843094eb)) (q (w 0x29e60dc84cc94ef 0x154253dc5570b49 0x108a53ec565049e 0x2a420d4a7f81c6) (w 0xc9a540c3eb07e6 0xd84218462b8c56 0x155413885769507 0x56c24d4a858a9a)))) (q (q (q (w 0x2a262038a52950f 0x14e2545c51d0b79 0x265c1934a8d83ea 0x190e3278642932f) (w 0x13aa547c1030871 0x14744db4a91951a 0x2a561ff8a529527 0x13a4273804306dd)) (q (w 0x29be1b48a6e952f 0x2a6615681f703c9 0x53254dc47d092d 0x2a762dd81490072) (w 0x1a2454fc5e10271 0xa4c183463f8c7e 0xa2c01182889543 0x128619284a09547))) (q (q (w 0x127a475c07111d5 0x5e4130449f82f6 0x15ce257857284c3 0x97a2bac4af0ae9) (w 0xc8c1df425f82f2 0x7960bb81e4877f 0x7aa0f3c17703cd 0x5dc0f441eb82ee)) (q (w 0xdbe190836e83d3 0xd120d6c1750359 0x12bc2b84345863e 0x9760bc825c8ae3) (w 0xdca2bbc4af0aed 0x12b428b43738642 0xdc619083708a2f 0x13321b6c32106d9)))))) (q (q (q (q (q (w 0x12b428d44cd8956 0x144e25685128a37 0x133a28ac4ad0a29 0x120c45b44cf8956) (w 0x268e24089a2916f 0x256a4c2c4af1309 0x122c4e8495b82ee 0x2160bd808493a3)) (q (w 0x2a1a312c3d50c49 0x11ec52b4a8788fe 0x2a660bc8a98954b 0x21f20e6c1710399) (w 0xc641ac487d82ea 0xd5e18c835686b3 0x130a0e7c171039d 0x129c2af44c38946))) (q (q (w 0x9260b982488abf 0xeb227dc4a509f5 0x5bc0d143ad8636 0x249629389248347) (w 0x26f248ac4831229 0x11ec4ce49bd890e 0x21562418854933b 0x1812553c47d0935)) (q (w 0x5c40e1417382e6 0xd5618c83548387 0x27ba302c931120d 0x170c0024907831a) (w 0x17162e280048b87 0x602002c5c10009 0x17c40c045c18bd6 0x17ae31383268303)))) (q (q (q (w 0x1762193c629064d 0x19fc2ea45d98d12 0x176e32785da8bab 0x17722ebc6230bad) (w 0x1a042fa45dd8c46 0x17d634085f68be3 0x17aa002c6830009 0x19ac19345eb8d06)) (q (w 0x170e32385c2864f 0x18222fbc6470c55 0x185c2e246098c2e 0x5d60ba80188b8b) (w 0x620c3c1870031 0x5dc00c417b82f6 0x5e60bc801882ef 0x620c2c1850031))) (q (q (w 0x1b7c00c46178e1a 0x189e38e80188c47 0x62314c7250031 0x1aec00c462b8e42) (w 0x193e39380188c8f 0x65200cc71f0031 0x440ca400b8016 0x5600a81948023)) (q (w 0x127a0cac70f0329 0x12a4042466b864a 0x18962578624810b 0x185a0bdc32502f5) (w 0x1ea40ca4617862a 0x188e3758622832b 0x18a2313c7ad0c4d 0x1ed431546298f72))))) (q (q (q (q (w 0x191e36386468c57 0x62327c7bd0c9d 0xc8c48340198f62 0x1a064f285bc8cff) (w 0x1a02341c379092d 0x22ac153468188f6 0x624267853a8d13 0x1aee4db89490402)) (q (w 0x1532363c0d91495 0x29043408733093e 0x1b7e399873b0676 0x1b7a386c9390a59) (w 0x1ccc39d833b133e 0x1c3e4b685a28dbf 0x1c76008800b02f1 0x119421080d90d79))) (q (q (w 0x2954517471f8876 0x1c961bf85388e43 0x169434785dd022d 0x119435e82cb01b2) (w 0x288a393c7470876 0x173c363872d04ae 0x1d1c39b873d0d1e 0x127c2aa82430ac2)) (q (w 0x1a043908a2f0e66 0x16f4508830c893f 0xaf416a87410e5e 0x127c2d085a509e6) (w 0x1cfc21d84650d7a 0x28bc2b087470aae 0x125c36f86810e42 0x169224fca2f080e)))) (q (q (q (w 0x19ce21d84650ce6 0x63c39fc03f03d1 0x18942bb82b7056a 0x2a1c17e47a9916a) (w 0x275c15b86e103ee 0x241e35e80d101aa 0x293c15b803f020d 0x1a142d282bd123a)) (q (w 0x241e4838421114a 0xaec15b81f703d1 0x1ea248ec00f00f6 0x1cb23d4c7330e76) (w 0x1ccc45a87a90e4e 0x1a0439b83350e76 0x127c24b85490aae 0x1caa393c6df0e42))) (q (q (w 0x1cdc48e8583120e 0x1af421d87470756 0x229438f46bd88ca 0x1af439686730d0a) (w 0x125c3a383ab0e6e 0x1cf439385650ac2 0x15242ab86810dbe 0x28ba24fc721093e)) (q (w 0x127e24f8673880e 0xaa421184d50b51 0x13564558905119e 0x16a61a9863f0849) (w 0x113c39e8aa51455 0x178224fc6df093e 0x142c4db46818d12 0x1af61e589e68d13)))))))) (q (q (q (q (q (q (q (w 0x1b7e2a783cd0aa9 0x4e231ac6350c81 0x127a38fc3891216 0xf41b9449f88f6) (w 0x2522390c397071e 0x1c9e29a853b0402 0x1cb62db82050a2d 0xe523d4c2d30b8d)) (q (w 0x11145074907869e 0x279e24e855493cb 0x4e24a8c9510b45 0x284630c89ef905a) (w 0x4400a800b0bd9 0x29061d585509447 0x240864a4b8486 0x90c1d589e6949f))) (q (q (w 0x964055828a93cf 0x2aae121828a9553 0x17b2556c2dd0b71 0xa22557c0af016e) (w 0x113c5524ab1836e 0x2ad646785a49567 0x168255bc8af0841 0x190c21048999132)) (q (w 0x1d162bc87449573 0x174627983530ba1 0x1cf255dc9fb0841 0x127c55ec7430afe) (w 0x2ade55b85a4957f 0x169436385430841 0x2b0628185388a87 0x11144afc2d512bd)))) (q (q (q (w 0x2b1617385b69587 0xfc2563c1fb0a35 0x7c0ba4ac98122 0x2b36121886c9597) (w 0x13ee27d85f70cd1 0x11ec24b466983e6 0x2b460698138959f 0x13d627b84f51165)) (q (w 0xc4c18781fd0479 0x8dc16c831089ef 0x2b4e23e8a389167 0x1cb62b5872d0b65) (w 0x150e22280d90a85 0x2b5606a84450841 0xefc530c07d14c1 0x2b6613a85b895af))) (q (q (w 0x288a56dc02107e5 0x265c1d64a238e76 0xd561aa8388932f 0x2b76234846b0675) (w 0x123a4eec3cf13b9 0x13cc2d04adf8c9a 0xfac03b83be95c3 0xd2429a4ae387e2)) (q (w 0x159c1d8854c95cb 0x2b9e2b4854e8acf 0xdc2574c29d0301 0x14744434aeb86f6) (w 0x196e2e3865a910f 0x123a576c6870b49 0x2bc61818aef9136 0x10d2579c0f31345))))) (q (q (q (q (w 0x32a57ac10306d6 0xb940f448eb91d6 0xb7415c4af78576 0x2bee427848e95f3) (w 0x239252cca590aed 0x9d42bb4afd8586 0x2c06225848e95ff 0x97a581c34f0711)) (q (w 0xaec12fc2b904da 0x2c1e57283ea960b 0x2c1c584c34b110d 0x16d2583c51d09fe) (w 0x3c415c4b0b8a8a 0x2a5a587c1e3161b 0x1e41454a979616 0x154406888c09617))) (q (q (w 0x1f448e4b118866 0x13d414e8300923b 0x169c2d2855d0ab6 0x139c0ec851a89eb) (w 0x76415c455b89de 0x11ec24c455d85b2 0x2c5623d849a9627 0x4da58bc2570511)) (q (w 0x115c19d4b199576 0xdfc5634b1b88b6 0xfc2563c4e709de 0x142c2d94b1d8682) (w 0x2c861fa8598963f 0xcea591c4c50675 0x166a592c40b0802 0x15d42cc4b27898a)))) (q (q (q (w 0x141c49e85b89653 0x2cb607784329657 0xa42597c56d0b2d 0x9d42ba4b3184aa) (w 0x141c17a85b89667 0x2afe1988abe966b 0x2a9259bc43b092d 0x62c2ba4b3986f2)) (q (w 0x11ec5714b3b899a 0x2cfe16288e4967b 0x16925a0c5650b31 0x76415a4945928a) (w 0xef42aa4b4384ae 0x2d1e1d58a68968b 0x10c25a4c097026d 0x29b25a5c37f06f6))) (q (q (w 0x2d2c5924b4d88b2 0xada5a7c3b70902 0xd4c1c44b5184ae 0x1594128855096a7) (w 0x2c945a78b4c96ab 0x2d3e28685b4969b 0x296a5abc2d90619 0x2c9c3a04b5984ae)) (q (w 0x2af424f84130742 0x2e23a0ca2f1442 0x14a42de4a21800e 0x2d6e1ae838e945f) (w 0x13322a1c2cb0a85 0x155c2cb4b5d8376 0x2d860fd81e496bf 0x21161a1884507e1)))))) (q (q (q (q (q (w 0xcea5b1c56b0b31 0x18bc1ab4b65879a 0x131c0d5435791a6 0x2d9e28385b48c5f) (w 0x2b8a396c72d0675 0xc4a5b4c331067e 0x15642d24b6b82ce 0x2dbe198846e96db)) (q (w 0x14b2132c26502e5 0x157a5b8c5970976 0x26ba33cc5f70cf2 0xf1c33c4b7386f2) (w 0x16841d1826b84d6 0xda41ca4b758b4e 0xeec05783ec96ef 0x2dee2b1854c96f3))) (q (q (w 0x9ac2d04b7d8762 0x40421c426b8b4e 0x26ec39a4b7f877a 0x1c9a5c0ca5f0e82) (w 0x2e0e28f833b098a 0xfb25c2c9f310e1 0x277419d4b878776 0x9724eec4ff1612)) (q (w 0x94c2a84b0984da 0x270e1bc89c29713 0x2e043a084870e69 0x2e2e121854e9703) (w 0xefa1dec3bd1659 0xb0c1824b2d8792 0x2e3e24185bc971b 0x1cd45c8c4870b79)))) (q (q (q (w 0xcd428b4b938e82 0xcfc1dd83ea972b 0x2e6643a82b6972f 0x1d165c084070e89) (w 0x5225cdc405093d 0x14fc5b44b9d8156 0x2e8645482a8973f 0x223c33f85491499)) (q (w 0x1cbc39d80310076 0x10c5058a5c8cff 0x2abc33f8391069e 0x26741f58b410122) (w 0x1cdc2c1872b067e 0x104c24b843b065e 0x48c370847d093e 0x11d40b081550236))) (q (q (w 0x104c289849b092e 0x11f455e849f065e 0x147c39e8b81157e 0x1d0439a8b930a46) (w 0x144e39e8a2b0e8e 0xfaa33fc6731701 0x19fc370c3b7067e 0x11f42898abd093e)) (q (w 0x144e3a087351702 0x1d0a33fc2430511 0x2e7c45a472f8e8a 0x11f43a1872f092e) (w 0x1ccc39d87410e6a 0x2e6c397cb810a26 0x236428947339702 0x1cf451587330e5e))))) (q (q (q (q (w 0x114433984968e5f 0x2e0423e85130e5e 0x108a289c7410e6a 0x15b42cc4673914a) (w 0x1cce04b8a0a8e5f 0x126c24c84131169 0xcec1bf85348e6f 0x1cf610085b48e77)) (q (w 0x165c3a0c3d10ae9 0x62c0c7823c8e8b 0x28ae1be804c8e8f 0x5d2526c0d90841) (w 0x53a52ec02300ee 0xe7c3a84aaf8166 0xfc255fc755157b 0xea43aa4b818686))) (q (q (w 0x2e6e2208b3e9727 0x1d7a5cfc1dd0571 0x10241f84ba38742 0x2e9e1d08750974b) (w 0x23925d4c39f0ea9 0x1d7a5d5c2d50896 0xa7c3b14b939726 0x2ebe0ef82ba975b)) (q (w 0x169a5d8c03f02ed 0x28f44ae4bb38596 0x2ed60f182ba947b 0x2ede1fd829f15e1) (w 0x4e25dcc837041d 0x37c2e24bbb9072 0x22144ae4bbd81b6 0x3842e14bbf858a)))) (q (q (q (w 0x118419d4bc181ba 0x2f1624b8bc388ca 0x2f1e15f82970605 0x2f2615c826d0575) (w 0x1d6400a8011118d 0x2f3607a82b89797 0x2f2a5e7c4431439 0xf242a64bcb8016)) (q (w 0x8bc1134bd187a2 0x2f56241839497a7 0x286650c81ad0455 0x26a25ebc26d0b6d) (w 0x256c11549a9879e 0x1884506495b8452 0x3ec07b88c6941b 0x13a41bd836e97b3))) (q (q (w 0x1d645e54bdb89de 0x2f76174830e9797 0x16e25efc25b056d 0x6b25f0c1fd0402) (w 0xd2c19d4be38372 0x231c43a8b4497cb 0x15942a74be78e9e 0x841f84be984a2)) (q (w 0x1e415a4beb829a 0xdfc4db4bed8572 0x2fc6301820e97df 0x49c09482030099) (w 0x2fd606c893e97e7 0x2fde039885f118d 0x184a5fcc0d50271 0x149c1cb41338266))))))) (q (q (q (q (q (q (w 0x1bec1d486f097f7 0x24fc4b6899897fb 0x23342194bff8596 0x300e0cb82109803) (w 0x2cee2cd8b3b0b31 0x30161f58a5d07e1 0x84a603c22f0a71 0x22141824c098c06)) (q (w 0x303613682fc9817 0xa1c15d4c0f83fa 0x304e59683f09823 0x97260ac07502f1) (w 0x305e2aa854d04e2 0x3066115803f12b5 0xfb460dc3470689 0x307e1dc8c1d87e6))) (q (q (w 0x1fc4610c3a10f89 0x30961db85549847 0xedc2a682710aa9 0x30a60f7894e984f) (w 0xedc613825d0aa9 0x30b60ee8b049857 0x30be0bb81750455 0x274618f832113a1)) (q (w 0xfc2618ca390fdd 0x30ce1a189bd0792 0x146a61ac51d12e5 0x30d42de4c3786fe) (w 0x30e630782a4986b 0x2d862778b6109cd 0x52245cc8b90c21 0x2b434c4c3b815a)))) (q (q (q (w 0x62c130828a987b 0x253a61fc28f0356 0x217a0cdc1a10336 0x176c08b494f8a3e) (w 0x11ba08bc2a70c26 0x176e2db85b506fe 0x14b25bbc52316ed 0x166425d855712a2)) (q (w 0x24c440349518b36 0x310e13885b49883 0x2d5a41bc8370419 0xd241f84c45846e) (w 0x14743354c478696 0x2cca625c5bd1893 0x8460d4b338b5e 0x13b260dc3f307da))) (q (q (w 0x31361b0843506fe 0xa3a627c2050a35 0x84a628cc3f003e 0x2bdc15b4c399872) (w 0xa940cb867e95ef 0x19fe30185cf041a 0xa3c14480b11829 0x31560cf87ec98a7)) (q (w 0x258e0c481b712c5 0xa2405881ab0316 0x14442dc4c578516 0x35c04181148a23) (w 0x35e5f285968107 0x9b427682ad04b9 0x14142d985b506f2 0x2f9419180d697cb))))) (q (q (q (q (w 0x15842a7854d00fa 0x16642c28c4117a2 0xdec27740d78ac2 0xe843b64be589d2) (w 0x1e2c1ce878698b3 0x31761cf87f098b7 0x1f2a62fc39d0f15 0x255a630c7510b06)) (q (w 0x160c4064c6385aa 0x2a843534c658ebe 0x101c20787550f16 0x83c42486190752) (w 0xab4186851318ca 0x9740dd81bf03be 0x1f41a584cd0316 0x1fb2633c54f0a9a))) (q (q (w 0x31ae3aa8c698b06 0x3184636cc65073a 0x31c61ce879498df 0xe74639cc550ea9) (w 0x2f942918c6e98eb 0xd2c19d8c67080e 0x12ac2a6832317a2 0xd84227843498cf)) (q (w 0x160c3a84c7788f2 0x1d7c1ce875498f3 0x319e633859698f7 0x203263ecc7b0ea1) (w 0x32063f68c7f873a 0x1db437680d30d91 0x1bec06986d49907 0xf6c5454c858ef6)))) (q (q (q (w 0x1bc2633c54d18ce 0x1bec643c6ed073a 0x322e1d4878a9913 0x160c37b4c8d8f2a) (w 0x21443f64c8f8dc6 0x126c08d84749923 0xe743764c93892e 0x319c2cc4c958df6)) (q (w 0x13a462782b898cf 0x2c3144c9797ca 0x2a64cc8030022 0x1c7264dc231045a) (w 0x1c2264ec231045a 0x327e3ba80110016 0x88a650c0ff0575 0xe843bd4ca3835a))) (q (q (w 0x5dc0ba8224994b 0x329e0ca80110016 0x2b2a654c39d0ffd 0x2b2e11382250072) (w 0x327a655c39f0ed9 0xe843884c9f802a 0x32be1d487ea995b 0xae24b7c48b12dd)) (q (w 0x2fb45654cb181f6 0x329e00a8ca69967 0x744659ccb30571 0x10b41e583be996b) (w 0x2c0088622996f 0x32e637a80150dea 0x2c00880150e15 0x14846034cbb8f1e)))))) (q (q (q (q (q (w 0x32fe2908224997b 0x14ea660c39f0f15 0x26840854cc38a42 0x14e2085c20b0a42) (w 0xe7c3c34cc583f6 0xada664c78b198f 0x15ca665c2bb03ee 0x148428b49939326)) (q (w 0x16dc2da81e906fe 0x14840f448839106 0xf542dc81fb0a2e 0x1dc2441c883066a) (w 0xe7c3ea4ccd9956 0x33461cf87d0999f 0x1f4c669c3a1103d 0x335e1cf877099ab))) (q (q (w 0x33660e8898b0571 0x15c266dc3830099 0xe7c4bb45719326 0x110422186da92ef) (w 0x3376042854e9327 0x1f8266fc39d0d91 0x338e3e18ce1873a 0x339636c83fb0d25)) (q (w 0x339e3f283fb0d49 0x1dea674cc47099d 0x147c29d4c5998b2 0x1dc422186c099d7) (w 0x33be27f853699db 0x30ea678c3bb1839 0x304a61dc48901ee 0xdc2679c9ad004e)))) (q (q (q (w 0x53a1b8c43913ee 0x122402bc0b300ae 0x33de1cf87ec99eb 0x18d267cc39f0fdd) (w 0x1f5a31ac41f067a 0x333c3fb4cfb873e 0x33fe05a870299fb 0x25ca680c1a90521)) (q (w 0x34164c08d0392ee 0x306a683c52517b5 0x1c0c02c80211826 0xae2609c0fb01fe) (w 0x18c0a74d0981fe 0x1f0a686cc151a17 0xe743514d0f873e 0xe7c3e94d1187f6))) (q (q (w 0x1f9a688cd111a27 0x344441d4d158896 0x264c68a86ca9a23 0x34561d4881e9327) (w 0xc3a68bc5610b69 0xe843514d1985ae 0x34761bf85169a37 0x65268fc39f0d45)) (q (w 0x77c6834d218462 0x17be29285ee9a0f 0x2902691c1df09dd 0x343c3eb4a418aae) (w 0x1f841d087c29a4b 0x34a61cf879e9a4f 0x34ae197833108e9 0x1f3249dc9931275))))) (q (q (q (q (w 0x13cc37c4993873e 0x16d468e85b69a5b 0xfb452280b89a3b 0x7401182289a5f) (w 0xa3c1448c150b76 0x16641a58a789a63 0x29e42cd4d338b2e 0x34cc2ba83d10662)) (q (w 0x284c01f82b69a6b 0x7aa69bc27104ea 0x14b269cc2290076 0x151c2504d3b897a) (w 0x2f361738bcc9a7b 0x2e9269fc2dd0619 0x2b643384ba588f6 0x131429e4ad989fe))) (q (q (w 0x350e02081049a83 0x1bb26a2c57f0df9 0x131c29d4d47873e 0x352e1f0828e9a93) (w 0x34fa6a6c57f0ded 0x353437e4d4f8472 0x354e2dd853a9aa3 0x1b8a6aac4c70b35)) (q (w 0x28343284d578b06 0xd4c3774a0d891e 0x356e1a984229ab3 0x10ca544c47b1511) (w 0x241a24d5d81ea 0x16da6afc3bf15c6 0x2ee418042f385e6 0x7242fd43018392)))) (q (q (q (w 0x2ee60e484d88bf7 0x1bea6b0c4410ddd 0x180c3224d638742 0x359e020810e9acb) (w 0x13321c8c3930721 0x81429c43938a3e 0x35ae11883129ad3 0x15246b6c07d04c1)) (q (w 0x9c41444d6f84e2 0xfb46b7828a9ae3 0xd245294d738b32 0xbbc1864d7587d6) (w 0xec1124d77845a 0xa2403a82609af3 0x14942de4d7b851e 0x35fe6b482fa9afb))) (q (q (w 0x8a243fc1e110fd 0xcc66d4d799af2 0x336e094812f0b72 0x360611c82371971) (w 0x30ba6c1c57b0ded 0x3dc3814d85815a 0x361e05a887901f6 0x36261f583490b35)) (q (w 0x248a6c5c0ab1265 0x10cc49d492380a2 0x40d14d8d8876 0x195432b85f10bd6) (w 0x625181b30986 0x68e11c82371795 0x126a0d9c56f0675 0x155c13c45f19372))))))))) (q (q (q (q (q (q (q (q (w 0xa9c2d280810486 0x176445588cf022a 0xcc02640818596 0x26a2026c129025e) (w 0xc940424279880a 0x19561918a5c810b 0x32da32bc3d51665 0xdc51549a980f6)) (q (w 0x29762558a789457 0x23da206c4810819 0x122443c48f78a4a 0x29e60ae8bdc90f3) (w 0x270a599c32116e5 0x148c5ad49c38646 0x260e243898296b7 0x28e238ec0150e39))) (q (q (w 0x121c6194b738906 0x32de28e8cee9867 0xe62677c0b71a01 0x121c4224399890e) (w 0x2da62438b68908b 0x2c92370c4870dc1 0x149443f4d018646 0x36262058d8890ff)) (q (w 0x2a12502c8bf1409 0xc6c4cb4a859242 0x19e62538678932f 0x28621abc31906ad) (w 0x24c46994a198a4e 0x66e0b7819a9a67 0x19a6c7c5210b79 0xdba032c065000e)))) (q (q (q (w 0x19e27384e90086 0x27aa53bc47914ed 0x147c4c149eb8906 0x1c760ca871c9307) (w 0x2da25cbc487172d 0x3c6164b698816 0x361e2448d86985b 0x2a5a42cc48710b1)) (q (w 0x10bc1b94a978646 0x1dd464f4d918082 0x1b7c2bb854e993f 0x2b6e00e8ada9b27) (w 0x365600380090209 0x293a6cbc0230299 0x2f52527c14f000e 0x329c5114d9986ca))) (q (q (w 0x14ec29c84ab040a 0x3676175830c9b37 0x7aa6cfc39f0d91 0x36861128d7903f6) (w 0xcdc6d1c4ad00cd 0x9826d3c4a91b4b 0x240d54da980f2 0x12b429b4dab84c2)) (q (w 0xd141f84dad8956 0x32f61028cbc9b5f 0xa3a6d8c5210a71 0x9c46d44db3803a) (w 0xe526d4c14f0516 0x34cc1474db58086 0x36e61d087ca9b6f 0x1fb26ddc3a10fa5))))) (q (q (q (q (w 0x36fe3e58dbd873a 0x2e726e0c3a90fd9 0x792585c0ab1616 0x2e7627484e70086) (w 0x130a015c02d0055 0x6dc6bd465b8cb6 0x37160a98bdc9b87 0x371e62981a902e9)) (q (w 0x188a6e4c2750b2d 0xa2a6e5c05b00aa 0x146a6e6c59704e2 0x189a6e7c4e917ca) (w 0x8b464d8011002a 0x543274c9b8462 0x3746403800b0022 0x374e05a848911e9))) (q (q (w 0x29226eac35309b9 0x143429c4dd786ca 0x376e1e683ec9bb3 0x2e26eec073020d) (w 0x32f447e4ddf80e6 0x2b5445785a4997b 0x378e23c84349bc3 0x366a6f2c11b02cd)) (q (w 0x329a6cdc20b05ae 0xada6f3c2d905ae 0x1cfc15b4de980e6 0xb5c0c7892f0e7f) (w 0x37b66a386f09bd7 0x14e26f7c0a90515 0x198426e4df18a3a 0x37ce24389ba8cc3)))) (q (q (q (w 0x95c6fac66b1b25 0x37e624085bc9bef 0x2d3a6fdc4c90a75 0xad25a7c50d0ae2) (w 0x11944dc4dfd83f6 0x2d640db8b169bff 0x380e1d087d09c03 0x540bd4e05903a)) (q (w 0x381e254800b0022 0x5d2704c24b0e39 0x8b45ab4e0b802a 0x383e1e685749c1b) (w 0x384636c84450fc9 0xc32709c9bf092d 0x1040834e158462 0x2cea70bcbed0572))) (q (q (w 0x15246974e1987aa 0x85e10b83949c37 0x156a481c5271205 0x156e19283210656) (w 0x153270ec4830871 0xedc5224e1f876e 0x388e04a85c49c43 0x37aa712c0f50869)) (q (w 0xdac5474e279c12 0xae41718e089c53 0x12842764e2b8576 0x38be12b82b49c5b) (w 0xa2a718c025051d 0x38ce12b8b170046 0x69c71ace090515 0x15c42da4e378046)))))) (q (q (q (q (q (w 0x23d41a389ae9c73 0x15ca4d7c3ed07e6 0x2e5668e8e39172a 0x385a28bcb4b0a2d) (w 0xf3c2cc4e3b885e 0x38fe6f2830e9c7b 0x36ca720c167061d 0x92c2ba4db3803e)) (q (w 0x14942774e4384ae 0x391e05486949c8b 0x39265ca82011c71 0x392e6e7820109d1) (w 0xa2a726c0730c45 0xab41864e4f815e 0x195453a81e89ca3 0x394e1ef89f894eb))) (q (q (w 0x16f453a81e30cd6 0x166c2cb874107c2 0xa2c0dc81a505ba 0x29d616c82d71972) (w 0x29d472ac57b0dfd 0x29042d24a758dee 0x2bb43784a418842 0x165c1fa84070aae)) (q (w 0x11146c186ff0b36 0x1cc31181030dde 0xaf41458a750576 0xb7438082db0d72) (w 0xb5c65c81b9034e 0x22445b64a7585b2 0x29d41444891891e 0x1d163a2859a94eb)))) (q (q (q (w 0x2dc1474b6d898e 0x396612b8d509caf 0x1be253acc8f14ea 0xf345224e5b8a46) (w 0xada3a0c7410aea 0x29ac50f4e5d85c2 0xfc02189a294d7 0x39860aa849a9cbf)) (q (w 0x1a6261ec0b31879 0x2c3558011002a 0x24742a84e638d56 0x280e50185b69ccb) (w 0x54008800b0031 0x69414747fd8ffa 0x5400581769ccf 0x120424387c29cd3))) (q (q (w 0x4400587109cd7 0x165a736c7c9002a 0x189a737c5b50a66 0x39ce3148e718afe) (w 0x21ca73ac57f0eb5 0x17fc4394e778c06 0x39ee06986ca9cf3 0x1dda73ec13910e2)) (q (w 0x2d40b34e7f8afe 0x39be737830c9d03 0x5d42c082890345 0x2c64c8237032a) (w 0x15b438e80150022 0x294473784af0ac2 0x30e2737c30d046e 0x12ec5af4e838392))))) (q (q (q (q (w 0x23fc2c08c9896bf 0x310400a8e070e3a 0x39bc17582ef0b0a 0x3a141448bca9d0b) (w 0x1c7400a800b02ea 0x6542c28c410022 0x3a1673782eb05de 0x3a1e25584ad0a69)) (q (w 0xa9c0e480d30da5 0x39f42f088ab054a 0x165c2d6853c9d13 0x3a1411c8e6f098e) (w 0x3a162b085969cdf 0x3a2e3e283530fad 0x282a73dc0e31cf5 0xb7415a4e8d86a6))) (q (q (w 0x25e628e89789d1f 0x2f2a748c5830c4d 0xb742da4e938b06 0x3a5e2c1880e9d2b) (w 0x3a663a481c90eb9 0x4400a800b0e31 0x36407186b89d37 0x3a7e06a86c09d3b)) (q (w 0x3a86107886710e1 0x189a74dc7eb1d35 0x3a8e00880150016 0x15e43f94ea58ff6) (w 0xc3a754c7f51d4f 0x5464c4eab85d6 0x3ab60cf89269933 0x15e43f24eaf812e)))) (q (q (q (w 0x7247504eb18fc6 0x3ad640b86fd1d67 0xedc4fb89af0865 0xd2c2064eb78902) (w 0xd9c6ba4eb98692 0x38842a8807502f2 0x3ae419d8b3307aa 0x27dc4ca8eb71346)) (q (w 0x3aee1db84810866 0xc0a75ec467092d 0xbc0e64ebf8526 0x146a0e6c2a5054e) (w 0x249c3784ec18706 0xa240cb87390912 0x1ce6138828b0122 0x15f43f985650fe9))) (q (q (w 0x273c2f24ec38b02 0x3b164fd8ad4939f 0x1ce639c8ec30ea9 0x9242af86090cf5) (w 0x155c590455f84ce 0x1652304c5a5091e 0x202a33dc4af0956 0x844439875d033e)) (q (w 0x2ee62798bb89d87 0xc94191832d1509 0xb640eb8e2e9d8f 0xb542228de09d93) (w 0x3b2e12b85509bc3 0x371a766c07507d9 0x7a2491c9231b16 0x10526c5c08509ca))))))) (q (q (q (q (q (q (w 0x2e842114dc782b2 0x36662918d989743 0x3b3e32285e910e1 0x111c2fb4ed18846) (w 0x1ea616787a89da7 0x18b276ac61912b9 0x2e2a223c449088e 0x11247694b8b8aae)) (q (w 0xfde1fb85f68893 0x255a769c091026d 0x3445df4ed7837e 0x1a342c88ade9db3) (w 0x2bc22c8c5a5128a 0x162e2c8858b0b12 0x16622c8c0e3177d 0xd74275468d882e))) (q (q (w 0x301a76dc50115e3 0xd842754c078a06 0x20b44384edd8a02 0x21c276fc2c512a6) (w 0xa9c770c6130b9a 0x34447c4ee381c6 0xeac2ab8ab69dcb 0x233c4828a40956f)) (q (w 0x4ce09982a89483 0xb2c069844b022d 0x3b9e13688fc822f 0x31a774c3c5132d) (w 0xb0c5dd4eeb84e6 0x283a777c0d31ddb 0x7c5f14a0f93f6 0x119c0af849897c7)))) (q (q (q (w 0x3bce2218a4c9de3 0x10ca77ac0d3054d 0x131429d4ef7946a 0x3bee0718a109df3) (w 0xa9a77ec5610b6d 0xc4a77fc30304fa 0x110c56f4f0182ae 0xa0c1524adf8c26)) (q (w 0x25d45ea4283841a 0xa0a5eac36516c2 0x30e2141c8490c1a 0x186443d827d04fe) (w 0x9f60e482c50506 0x14e449b837f0675 0x17ee2fd86188507 0x71c0ce8199048d))) (q (q (w 0x2b020ccc2110382 0x22e4153419d846e 0x71e4df849a8383 0x71a123c889089e) (w 0x2f52444c49908ca 0x1f412e48b98a46 0x7cc261852c97ab 0x30e627f8df08987)) (q (w 0x2222141c3cf0505 0x38c5204f0382aa 0x300c1474f058882 0x3c1e09d80911807) (w 0x3c1607188c11e09 0xff2784c35314fd 0x168a2f5c5eb0c72 0x804275463996be))))) (q (q (q (q (w 0x17ec1824b5f83ea 0x2c8a785c2c50bf7 0x2c8e29c853b0a1e 0x13ec786c1c90549) (w 0xf1c33c817f04ce 0x233c2d385a506ee 0x2e6c30c861b0c1a 0x99e22082c5060a)) (q (w 0xaa4152806d04c9 0x3c3e048883c84cb 0x34d2788c091111d 0xa9a789cd3304e2) (w 0x183441e8acd959a 0x38c1828619105a 0x2ba657483069e2b 0x2d72698cd791a61))) (q (q (w 0x2d7646c8e850696 0x15b4266834b0b31 0x6ec4434b2f965e 0x2b9e1278ae69e2f) (w 0xa2278cc3f511b1 0x7245df4f1b84da 0x3c7e310895c9e3b 0x20b476a4f218d1e)) (q (w 0x3c9678f86449e47 0x136a4f7c9ef1da9 0x6946bd44db86a6 0x3c9e4c284969dab) (w 0xa3a258c4b10a59 0x84c09d81970122 0x21cc30782a89e53 0x11045c2460f8392)))) (q (q (q (w 0x3cae11a8a5a970b 0x3cb641384410fc9 0x3cbe00681a91a61 0x38aa586c1dd1619) (w 0xe7c7364f3181e2 0xaec0fb82fc9e67 0x219c1094f35856e 0x7ec15c48678276)) (q (w 0x65c4934f37840a 0x3cee1fa88e49e73 0x19242f088cf0c11 0xfd45334609905a) (w 0x111e223848e9e7b 0x169279fc2bd111d 0x14242754f418882 0x3d0e1ba833a8a13))) (q (q (w 0x14227a2c9cf0275 0x241456a4f4783b2 0x3d2e6c088529e93 0x35227a6c5e917f1) (w 0xe7c3e54f4f8472 0x2d5c0fa89d89ea3 0x27d606a89f49ea7 0xa3a7aac3d51c85)) (q (w 0x195c2cc4f5794ba 0x3d6e26389769eb3 0x3d7624784411a1d 0x1a6a7afc39d1029) (w 0x39a24b0c961175a 0x2bc25d6c1950022 0x440834af18a0a 0x2340654e69802a)))))) (q (q (q (q (q (w 0xc1c13f82109ec3 0x26400285d29ec7 0x207c27f8818800b 0x174e1728dfc8133) (w 0x2fe24fac44313e9 0xe8c2df4dfd8b9a 0x1cfe39f82b48b7f 0x10a62dc8429056d)) (q (w 0x13a264cc8031931 0x3d962dd8e07175a 0x207a7b3c4c70a69 0x13845754f69873a) (w 0x5d414444e18086 0x3dae005801115d7 0xcdc19c846f1185 0x3dbe4d087869edb))) (q (q (w 0x1f827b8c3530e3d 0x1c027b9c8210882 0xe7c6304d619ac2 0x212414282109eeb) (w 0xa1618388410c32 0x1f827bbc039020d 0x3dd27bcc6d501aa 0xfba7bdcc6b090e)) (q (w 0x27c03d8f7d868a 0x23127bfc1070012 0x19f430c4f81873e 0x4e42218a0e8cfb) (w 0x1bec7bc87e1102a 0x283c5fc4f798daa 0xaea7c2c4431f07 0xc1a7c3cbad1cd2)))) (q (q (q (w 0x16ec29c467d8cfa 0x103c04480ca9f13 0x21f41f740898152 0x6e404483bf1f17) (w 0x222c0b48257051e 0x12046f7840f0152 0x2267bd89350912 0x1fd449ac57b0fd9)) (q (w 0x3e3e12b8dee9f1b 0x1f4c7c8c5790fa2 0x3e561cf87f49f27 0x3a9a7cbc39f1f25) (w 0x3e4c7ca8f971f1e 0x22624380891ef6 0x2aee0718abb10e1 0xb3416881b10541))) (q (q (w 0x187c18283070422 0x36436442cd8c02 0x6ec11d42d18f86 0x30c317859a8477) (w 0x3a9e14582891546 0xa3c06c81970381 0x3dee2438caa8383 0x20b42ff86191ec5)) (q (w 0x1d4473588710bca 0x3e2a7b1c39f090e 0x16641478d6f0372 0x3d8c0548def1116) (w 0xa527b1c513081e 0x1d443e98e6b1df6 0x3bee1cf8295890e 0x21c42f285ff1805))))) (q (q (q (q (w 0xe7c7c5ce6b1807 0x3dec7b18efb0152 0xa3a77dc0890a26 0x65c6398f8f8152) (w 0x21c42f285ff0422 0x144c77d87710fae 0x1b62044c4810112 0xfda77dc6bf0afa)) (q (w 0xfde53f848f06a2 0xfdc21f843d0bed 0x12242438d4687ef 0x3e4e2438dec887f) (w 0x3322044c4890112 0xa82044c089090e 0x20b45fc42a18eae 0xb327cbc6190d7e))) (q (q (w 0x1d5c38286bf1bfa 0x16941bb8668859b 0x94439f46698b42 0x3e667048a5a9bfb) (w 0x3e6e0038009020d 0x16ec79b81d909d1 0x447048e5c9e6f 0x3e1e38e8f869f3b)) (q (w 0x3e7e08181010e21 0x43a7d0c2710e39 0x16627d1c0070012 0x8ec29a41b38366) (w 0x35ea11dc5bb0a72 0x3e962cd88d90372 0x2baa7b5c71d1ed5 0x16ec6ec4fa782f2)))) (q (q (q (w 0x25a64b488189f53 0x9fe13f8281124d 0x3327d5c48718c1 0x2247d58fad8152) (w 0x9fc1424faf881e 0x34454682b8850b 0x168409c8bcb09e2 0x32446785cd010e)) (q (w 0x2442fe86010ebe 0x249c1088557073a 0xa840d88599035e 0xaf416782d30cfa) (w 0xa1438280bb0b76 0x3741e38354810f 0x8442d284b70342 0x18cc467875b0272))) (q (q (w 0x186430d882d1092 0x1104043830511ca 0x1d5c3828753059a 0x21e28980bb050a) (w 0x1d9446c8e750ec1 0x1204043840f050a 0xd12043c513081e 0x22404340c9800e)) (q (w 0x2242078fad1f5e 0x6862438d12810f 0x6c0024087810e 0xa862438f90800b) (w 0x1d42166c5790fa1 0xe7c243857d0542 0x3740024087810e 0x212409c821101c2)))))))) (q (q (q (q (q (q (q (w 0xc144478619105a 0xa2a002c7050e9a 0x3d8c3b742a184ae 0xd5624087e50902) (w 0x1d2233ec2850a25 0x19f6043867d1ec6 0x144c33e82850ec5 0x22ac30c8efe8cfb)) (q (w 0x345a546c5e1105a 0x33277fc50705ea 0x37ba7b1c0a9081e 0x300c3bf4f91849e) (w 0xd5433e80a91ec6 0xd5604385130112 0x120433ec57d0ea5 0x121c14a876c9807))) (q (q (w 0x15f43a442958b0a 0x1d341fb8ae89f5b 0x19242be87570e0a 0x178441689050c32) (w 0x3eb443882c1057e 0x1214acc03052a 0x2ec60182950afa 0x15ec3bb40058a26)) (q (w 0x144c0548f8a852b 0xd540028295073e 0x21b44474005810e 0x237c5518176810f) (w 0x273c09c4295856a 0xb067218598857f 0x1fcc1aac57f0fd9 0x21b676f87f687ef)))) (q (q (q (w 0x2246358f631f19 0x16ec5ed4005800a 0x273e1ce877a8113 0x204a574cd830dfd) (w 0x5c3134bdb8882 0x13cc3e74c038026 0x381c0444e438f9a 0x3e2e1ce87d49ec7)) (q (w 0x122c5d680111ec5 0x16ec6b44f63890a 0x273e4e7876c9f5b 0x18aa7d7c45d0b71) (w 0x3ec6008800b002a 0x1f7a7d9cd3d1a65 0x49a7dac81b0882 0x3762101c2f90406))) (q (q (w 0x7dc5ce4fb783fa 0x153a7dcc5bb09d2 0x10fa7ddc54d17aa 0xde42dc443f800a) (w 0x3ef67dc806709ce 0x10fc00284890de1 0x10fe2dd8fbc800b 0x1624380051991)) (q (w 0x139c7dc84270b71 0x21c437344278b76 0x39e673c85e49f7b 0x7245384fbf8272) (w 0x3f0622186c294e3 0x29fa62fcc5f0f29 0x10fa330c1c90cc2 0x22bc2d04427884e))))) (q (q (q (q (w 0x3f0e0fa8bac887f 0x160473a4fc58376 0x39d474b87609ceb 0x3f1e11c89769d2f) (w 0x3f263b78e7d0ddd 0x19127e5c2ef169d 0x39bc4b94f4d9e9a 0x62c2664fcd8f8a)) (q (w 0x158474284191f76 0x19ac11f8e6f11b2 0x1be220cc0051d2e 0x1f927e7c77910e2) (w 0xbac6e8467d8cfa 0xbac68e4fd185de 0x34c15f4fd3831e 0x8dc38e873e9fab))) (q (q (w 0x8dc6fe8fd78472 0xb7446a8d3f1bfb 0x106474b89771fb3 0x9b42a74419800a) (w 0x160c7514fdb8aca 0x8e47ed81a31d47 0xc4c187866b046e 0x9d42a741a39262)) (q (w 0x1f927eec26d1fb7 0x206441386d917ea 0x68c11f4bf58efe 0x24fa0d1c0051d2e) (w 0x209c36c86ff01a6 0x19ac7ee4fdf8efe 0x3a8c5e54fdd85f6 0xc342f385650472)))) (q (q (q (w 0x3a8e498815d1fba 0x3f7611b8d690619 0x106474b85bb1d46 0x3f22751c0050346) (w 0x18543a44fe197f2 0x2fd4247857d0b12 0x20b445588cf0c92 0x112c2408fe10bc2)) (q (w 0x3a8c6678d9f11ae 0x140d1815d02ae 0x68e4bb84190a26 0x18563b688730f99) (w 0x1e045fac8710e01 0xcdc25587269d47 0x37f27f2cfd71fc7 0x3ccc6fec19305ae))) (q (q (w 0x1445983130472 0xb5c6fe830c9e67 0x3f9e2408f869bfb 0x16ec6d68d4916ae) (w 0x3fa60ab815d047e 0x37f47f483091fc9 0x3a5c00285bb1e66 0x68e4bb81a30832)) (q (w 0x36437884850fad 0x1b3415e860f01a6 0x8dc74d8a79061e 0x10663b883130472) (w 0x55c3668fd50de1 0x308a6fec1c902ba 0x143b88dfd0832 0x10660d187ef0a26)))))) (q (q (q (q (q (w 0x3464459889f1d35 0x68c3e2800512e6 0x3f646114dfd8832 0x140d184191d2e) (w 0x1f5c7a689e48833 0x1bc420c87f70902 0x37f40ae81570d9a 0x140d187c50fde)) (q (w 0x10667b6871c8347 0x28dc11c84811bde 0xc4c18782ef1d56 0x547b54dfd92ee) (w 0x23ac6f74f33832a 0x6e46a948eb8152 0xbac79980a9051e 0x16ec6d6830d05de))) (q (q (w 0x61a6a9c1a3000a 0xcb41e783cb14e6 0x13c1b6846f008a 0x9c42db85b506fe) (w 0x37bc084828f049a 0x37bc20c84810152 0x8dc11c81e70902 0x19451b8d530612)) (q (w 0x140d18dfd02ae 0x9b46bf404f92ee 0x5742dd804f1bde 0x140d18313061a) (w 0x10662dd8fe286db 0x24405189271a8d 0xc2478d8eeb032e 0x13c20c8f330a26)))) (q (q (q (w 0x68c1b68239046e 0x9c42f34a37800a 0x3ad43be4a739d4e 0x17f44558fdf0af2) (w 0xa3c75881970422 0x29cc24080a91f22 0xc3c0ab85131326 0x10647998a79146e)) (q (w 0x68c1b682370472 0xa3a027c04f000a 0x13c4bb436d836e 0x3f5c125873e809f) (w 0xb7469f88d5046e 0x28de0dc8f8e9327 0xc3429d82d71e66 0x29ce20c85bb16ae))) (q (q (w 0x8e47048deb1e65 0x264c20c8a73046e 0x25dc02780050346 0x10662bf880a809f) (w 0x1bc24c9c4810fb9 0x5740ab86cd15a2 0x28c06986f094e7 0x3a6c53c8eeb0d9a)) (q (w 0xaf40fe82390c1e 0x39e4539830f0626 0xb5c51b8e9a9aa7 0x16ec5ab830d0a76) (w 0x8e47138e9a946f 0x354c3b88a37046e 0x1fbc3f580050a26 0x13e02781a31846))))) (q (q (q (q (w 0x381c0d1c4ad1f71 0x6641534a379ec6 0x179445585ff0552 0x1b3406981390bc2) (w 0x1dc474d86f114f2 0x1fa438b87a50eaa 0x144c11c84891eea 0xc4c18781fd057a)) (q (w 0x308c4bb8199800a 0x16ec56041998332 0x1fa67f086c08e2f 0x31541084ac19cfa) (w 0x29cc2f285ff0eaa 0x144c0cc8f750ee2 0xe844104199800a 0xde44bd4a738faa))) (q (q (w 0x15f43bf497b8b6a 0xb6c0ae831098ab 0x8fc2dd8f4e9aa7 0x354c18682d71fce) (w 0x16ec6d68b571e02 0x3d8c7038da49aa7 0x16ec0ab84851a32 0x13147bf82b69a33)) (q (w 0x103c16b82711a6e 0x28c47c385e71116 0x8dc68c84811262 0x123a6bfcd530472) (w 0x32c1fa8bf10ca2 0xadc21481071bd2 0x34dc13b8271037e 0x3d9421d87391426)))) (q (q (q (w 0x13fc2dc85b511aa 0x8e411b8d1905ba 0x144c0cc8a311aa6 0x3e1a214c005009e) (w 0x34de70385bb1b4a 0xc2ac86370759 0xf0c1ab866911a6 0x192450b8421091e)) (q (w 0x17844168905119e 0x39ac5fc80d5074a 0x1f1c3e987d50d92 0x23ec6a3839f0f3a) (w 0x35fc21484811276 0x346429584d11462 0x6646a98239046e 0x2eb2001c005009e))) (q (q (w 0x381c2dd80891b4a 0x346416c830e8333 0xc682435782ae 0x7f41368a368007) (w 0x28c189830f0516 0x1c5c79943ad82ae 0x1c72214c5bb1b5a 0x10a40fe8e070346)) (q (w 0x13c0018a5b04da 0x68c61189770347 0x3db47d085b48347 0x1b1c372442989fe) (w 0x3f247518d9f1fc2 0x17f430088ab0b9a 0x1a0473e45598422 0x247c3fb86cd0596))))))) (q (q (q (q (q (q (w 0x15662ac87710de2 0x16e2214c2370851 0x8f41008b5f12f6 0x90c0cb85590852) (w 0x16ec0548def051e 0x282402783ad0a26 0x1400181a3061a 0x4ec06986808347)) (q (w 0x12040d143ad8596 0x13a41568a5a8347 0xb647998e07095a 0x2d7a214c5bb05ae) (w 0x92c69b81d91c2e 0xc346fc85bb1bde 0x68c51883570852 0x14001804f0b76))) (q (q (w 0xd5e11c8d048347 0x60a214c15d0626 0x34122acc32106d6 0x13c21482fb1872) (w 0x68c0c58189000a 0x10a600281a306ae 0x68c21483570619 0x14ec6e74357800a)) (q (w 0x128469f830d055a 0xa3c12b81b70372 0x6242dd80a91bde 0x13c00181a306ae) (w 0x1f7a001c487000a 0x3acc3eb40059f9e 0x1fbc3b886f1009f 0xbbc1758f328347)))) (q (q (q (w 0xadc46f810686af 0x18de4268e7c8853 0x3c12334c0c3051d 0x8dc18647179156) (w 0x1a41e2855e91a7 0x1b1c56a85430b4a 0x22ac48288cf022a 0xb2c5fc85e10bb2)) (q (w 0x1d4c438874880d3 0x1d7c2be881e878b 0x1a6c2c186ac8a87 0x4400587148d8f) (w 0x2354799497b802a 0x28de3ff8fb0942f 0x302268cc2371f51 0xe747bc4c09832e))) (q (q (w 0x1a8c1fd87d29a6f 0x39026bfc39f1aa7 0x12341058da58006 0x389e2bd87ca9bfb) (w 0xf9c2a64ea78fa6 0x6e41478d7b0cd6 0x14e429d8c390b5a 0x123c1ce88650472)) (q (w 0x3a9c560882d0c92 0xd5c17582dd0b76 0x12342408f6d1bfa 0x2641fd86ae9d63) (w 0x20ec11c85391872 0x354c6738f85073a 0x37f41ab8eb119ca 0x3db410580030b76))))) (q (q (q (q (w 0x1f4204cc48d0902 0x34dc6fec7cb0afe 0x3a142d68d3d084e 0xa2c14781b91a66) (w 0xbac1ab8fa507c2 0x2647378e4105ba 0x82c00184811eda 0x12346d24099891a)) (q (w 0x32546c08b6a86af 0xc04c835705d6 0x25ea04cc48d0416 0xfec3bf43578fb6) (w 0x25ee68c8976884f 0x3c1a68cc11b0b71 0x285a69bc6030bd2 0x9c452d4a1785e2))) (q (q (w 0x35fc2474d3d8b6e 0x369421d8d3c9b4b 0xc11e8e6f142e 0x19444bd848d0416) (w 0x34dc7e382f1061a 0x351c04c82f1061a 0x3a3a04cc487198e 0x25ee46a8e09175a)) (q (w 0xc3c186814506d9 0x24a6494828e942f 0x209a04cc4890131 0x35fa69ec6b707f6) (w 0x21c45744d7f890e 0x1b92758c6510bd2 0x107475887e98fd2 0x1a7275ac6510bd2)))) (q (q (q (w 0x3ad46d24427884e 0x12341058003090e 0x3ad620e848d1276 0x339a735c39f1cd5) (w 0x12047e44eeb8902 0x3c1e240893a9e03 0x17a47804f63891a 0x3bac7b1848f0ca2)) (q (w 0x3c06246820b0006 0x3dae3288d3715d1 0x123c2208487199d 0x11046d24f799ed6) (w 0x3de469e84871ed6 0x3dae246820b0006 0x3de63288d371a8d 0x11046674f7f890e))) (q (q (w 0x9c47994fa1891e 0x166449882371e56 0x3ea67d083f512ee 0x3ea27d8c24f14b5) (w 0x39ac7b58f7f090e 0x3dac7754fa9861a 0x82c00183f50b36 0xea47b94fc7891a)) (q (w 0x123c4bb84831ee7 0x6ec7e38f7f1f93 0x3dfe7d4830d0472 0x3e846d284411a79) (w 0x3ea624083569f43 0x25da166c2cd0fa5 0x9b452d4fc7890e 0x82c0018b6a9f9f)))))) (q (q (q (q (q (w 0x14e464a4fd7891a 0x7f41768fd6992b 0x24c47e78f331efe 0x3c027e7cf7f0416) (w 0x3ad67bf82e91d6a 0x1ff473c88711f51 0x381c64f84ad1f72 0x39e61058f331972)) (q (w 0x39e417681fd16d5 0x82c0018fcf1d6a 0x200a5b5cf7f091a 0x287c22583fb1122) (w 0x381c25786cf1882 0xb6479987291cc6 0xc5b582d705b6 0x3dfc15e848d0416))) (q (q (w 0x1b3e2bc8c988897 0x3de42dd8f4f1f91 0x3d6c2cd4b6b8896 0x112e2258b6b07ea) (w 0x112c7b584811a1d 0x2c5c3a2444b890e 0x2dae0c581b70376 0x123a73ccbf90db5)) (q (w 0x3cca75ac48d1a22 0xe747364f0185da 0x12242254f5b946e 0x3dae78d8d7a8897) (w 0x3de63ea8e430b4d 0x2642258487198d 0x4ac1eb808a8133 0x15fc3cb4125824a)))) (q (q (q (w 0x298c38e43d78f22 0x1c72225cc4914b6 0x3e2c4104cc79882 0x3e2e63f87ca9eff) (w 0xc341008faf02cd 0x63c7e54fa9861e 0x147427f8b9c9f5f 0x2d0e16c8b429f73)) (q (w 0x2eb46f58e3f15b1 0x3ebc70482b5056e 0x2b6616e88d51cde 0x59c22e85170b71) (w 0x6241878d1d1ade 0x38fe16d81668a2f 0x276c18682ed02cd 0x12bc38e8faf846e))) (q (q (w 0x123452d824f1c3e 0x10c27e4ca8b0cd6 0x9c60e4de59bca 0x3ad27e5c28f07e6) (w 0x34421d8137109a 0x2a127e7c4390862 0x3f244bb4fd797a2 0x82c17f80990176)) (q (w 0x48c1db84329f93 0xc4c18682fb0232 0x3f660c4818b0472 0xd144168f3d0819) (w 0x34421d8d89026e 0x15644d184311f9e 0x3f2c04880b7015e 0x3f644bb4559876e))))) (q (q (q (q (w 0x3f2617f80991f92 0x37961db8de51345 0x37944d9c3211365 0x1c744ed8d8916fa) (w 0x309c1db8921184a 0x10341c584309bcb 0x3f3e1db8bd10d7a 0x19ac7e78de51509)) (q (w 0x123451c83b70b7a 0x62c17d8e409bcb 0x4741874fd98312 0xedc4d184310236) (w 0x2a146c48fd91366 0x16f45b9866b1f9e 0x30524d9c3b71242 0x26cc6f24fcf922a))) (q (q (w 0xbfc04c848d1f92 0x102c26649b38176 0x3f262cc8de58b2e 0x4b27f0c51d12ed) (w 0x59c176830d03fe 0xccc38e89db08da 0x9c1f8841b065e 0x3f8e7d180b7051e)) (q (w 0x1ca464f84411415 0x3f842de4fe586ae 0x3fa617f80991fcf 0x2ec2468faf0895) (w 0x16f429489310b7a 0x1ff41a98fe48897 0x1dba7d7c3571cda 0x17843c086c11e92)))) (q (q (q (w 0xaf41768ac11d12 0x2447d78237061a 0x22c7f181ab051e 0x82c52d8243049e) (w 0xec41dd83ab091a 0x3a262bd87fa9583 0x3d727a4c71d1ba2 0x3d767d087e719ce)) (q (w 0x14a2751cea30fcd 0x112c2de80bb1582 0xbfc04c89b31fd2 0x2f445294ac18416) (w 0x2b043358a850662 0x82c7f4844b1d8e 0x3d72225c2ff0132 0x3e860488ac1909e))) (q (q (w 0x1552560c0bb1581 0x23441ef89771892 0x2642de81890512 0xf7c2cc4faf85fe) (w 0x131c0de4fe59ade 0x3ebc14389770472 0x3ebe6b78596837b 0xa2c1478fcb0372)) (q (w 0x6f617f8099037a 0x238c7ae4fa19f42 0x3e84147819711c7 0x26cc05d844b037a) (w 0x112e7b9848e837b 0x38c3f3484f909e 0xfd44274f738f02 0x3f946c483930b36)))))))))) (q (q (q (q (q (q (w 0x82c4dd85bd14b6 0x3e8617f80990122 0x213c41dc3a91075 0x26ec7f4c0bb091a) (w 0x6f417f80991366 0x2444d981bd1f42 0x21442bd881e9f43 0x123441d4feb8752)) (q (w 0x3f247f1483b8176 0x30cc6b7808b1376 0x93c14781ab137a 0x82c7d0828b04b2) (w 0x2ec17f8099091a 0x26ea7d0c1bd1366 0x112a7f1c2ff0132 0x15ec3bf444b9076))) (q (q (w 0x1473b883b8eee 0x26cc22586510bd2 0x19ac1ef85548897 0x62414488d11cef) (w 0x3fb617f80991472 0x3fbe11c851f1a91 0xe3409081190089 0xc3418981830716)) (q (w 0xfac0dd831f0b7a 0x3fbc42783f50b36 0x28e40f38fed1fca 0x82c0c482ff0132) (w 0xe2e05780b70122 0x3c343c084410edd 0x169c69e484f9f6a 0x14e4278884f091e)))) (q (q (q (w 0x20b445588cf0c92 0xa24121813b0bc2 0xc3429d82bd0372 0x26451c82390a3e) (w 0x2441c58fe905fe 0x3e847ec81bd1366 0x1121c5c48d0176 0xd7c2de83f3071a)) (q (w 0x23446998b251ade 0x4c0c681891fde 0x213c675844a909f 0xc4c18681210232) (w 0x6e40d381b70e06 0xe2c145828f04b2 0x82c51c8fd903ce 0x2ec17f8099091a))) (q (q (w 0x6f67d08189037a 0x37d21c5c3350835 0x28d44eb444b8316 0x27e432884e50bd2) (w 0x2441fa83df091e 0x17a451a484f8b7a 0x3ad40ba8651144a 0x24ec427859b1d8e)) (q (w 0xc340dc80af05b6 0x28e45ac8e010ab2 0x38cc58b8a8b091a 0x156612b828b0122) (w 0x213e05780b702f5 0xa2c3358e530b35 0x2d6414481b91bee 0x6f412b85591bd6))))) (q (q (q (q (w 0x2ec17f80990416 0x26ce174830c837b 0x63c27b823d02ce 0x24479c8288946b) (w 0x82c5458a349beb 0x37de17f8099091a 0x18524f9c43b13e5 0x4ec2f285ff073e)) (q (w 0x3e863678dd09e73 0x3f962de852312ed 0x203e2bc857b101d 0x37da7efcfdf1031) (w 0x6f403a82610176 0x24479c4df79bea 0x28d417f80991376 0x37d403a82611bee))) (q (q (w 0x6f405d848d0416 0x37d64988f12946b 0x1d126fbc28f0516 0x15fc7a84dcd9b9a) (w 0x286c79cccd11e27 0x984136830d0a62 0x82c3178009004e 0x37dc50dc2ff0132)) (q (w 0x3736145828f1b9a 0x2a2a471c0bb11c5 0x10d26fbc2ff0132 0x34421d812d1456) (w 0x173432681391b4a 0x9bc72082110c02 0x264246818f04da 0xa3c0cb828b05fe)))) (q (q (q (w 0xee403c83709457 0x238c5158261001e 0x2ec6e682ff0132 0x28d414781970516) (w 0x238e7f181bd1bee 0x28ae66885791a25 0x1dfc41381170db1 0xea42bc881c9bef)) (q (w 0x6f451a8dcd1a2a 0x72440d48e391c6 0x15fc4084a358f02 0x20a440f4dcd9046) (w 0xa3c0138c3e9053 0xdec21a4e4194c2 0x14ec29e851d1292 0x29847e549499582))) (q (q (w 0x25240488c3f1583 0x62417f80990416 0xc3418981230232 0x123405d8fd90472) (w 0x35ec0dc8745034e 0x33ac0de88e30316 0x6f40c58d7b0372 0x373208cc8e30472)) (q (w 0x34d47f54949901e 0x62c6bd8119031a 0x3e6208cc8e3037a 0x373649888e3988a) (w 0x6f410581191456 0x28ae17f80991376 0x2ca26f5c24b1bd5 0x1d1426683310696)))))) (q (q (q (q (q (w 0x2524594ca5b0496 0x4640de8a2b0416 0x3e660c58b6c9457 0x20747ecc57f1019) (w 0xc3471f83129fd3 0x28ac4a4848d16d6 0x46605d81bd0232 0x204a0dec419102d)) (q (w 0x27cc2dc4a2b8afe 0x3f446e8850d0276 0xbbc46949f39cde 0x234c744871c91a7) (w 0x2444f9820b14b6 0x2642de8c4915ce 0x8dc29e49f385fe 0x1c741454fed8a1a))) (q (q (w 0x33a46248ae71fda 0x11ba674c5bd1cde 0x230c70f85b505e2 0x33a42578337095a) (w 0x312424689f30ace 0x27ce17f80990b7a 0x25a436c80d30551 0x7240994fed8efe)) (q (w 0x15ec3bb880b125a 0x4ec2f088ab1fda 0x20627f6c20b0122 0x202a7f7c77f1d06) (w 0x3fbc2bd87771d06 0xa3c0cb828b0486 0x3fc61db8fca9fdf 0xaf41788fed1fdd)))) (q (q (q (w 0x39bc4f98239061a 0x27ce17f80991516 0x3fb608d842d1f35 0x7a4459850d155a) (w 0xc8c530803f02ee 0xb744fc8e8f056e 0x16f462489f304ae 0xbfc04c8a8b0416)) (q (w 0x6540058e0a93e7 0x39bc4a44e0b8022 0x2b624f9c11913e6 0x2440994ad99a9e) (w 0xbc46728fef01a6 0x374411c830d057a 0x82c4b4842711a6 0x16f46248ae71516))) (q (q (w 0x252473782ff0132 0xeac2d441339cde 0x30942aa80d119ce 0x95c6248d53056e) (w 0xb7456c85bd1376 0xfec54588190266 0x12341058e6f13e6 0x46405d82ff0132)) (q (w 0x16a61778fa88267 0x145c31288bf1f9d 0x24842b085a90e3a 0x28e41db8c251c3e) (w 0x16a639e8d1c8a2f 0x158446c83df0a99 0x1b444fa87dc8e7b 0x19ac39e8fea91a7))))) (q (q (q (q (w 0xbfc04c89771472 0x3fc24f9c1190266 0x2d9a6a7c2ff0132 0x28743f04b6785de) (w 0x389a432cc8510ca 0xbc44148865073a 0x2d9c7ad81b7061a 0x3f2c1d58d6f1a66)) (q (w 0x4cc10585291a9e 0x46417f80990b7a 0x27cc145824f051e 0xfcc1a3841a90cb) (w 0x159c2b08c8587da 0x353e3358e1f076e 0x26c26a9c5611a65 0x301420d832f06e6))) (q (q (w 0x59a4d8c0070686 0x6dc189830d05e2 0x159c6a989b10356 0x28e43358d4f11ea) (w 0x1234105828f10ca 0xbfc04c81330176 0x25da432c9f30232 0x236468849f38266)) (q (w 0xc32713c3f5091a 0x3d6e1448a5b036e 0x29c41548243057a 0x38c41e85e11156) (w 0x206405b851719ce 0x82c46c842712d2 0x2b9c04883f5091a 0x2647138a390cd6)))) (q (q (w 0x3b84538451785fe 0x109c40c824319ce 0x123446c828b1a9e 0x2647138a3907ea) (w 0x21941fd851705fe 0x145e09981190176 0xbbc283857116cd 0x296c004826090cb)) (w 0x15b46bd81b90356 0x982573c59b0b32 0x2d9e52d8fc90ada 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,123160269013145),(2,10552591572333919191146),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(21,381139348316336702776378328410316899295254),(24,39881627086777164891029225775240962187),(38,66498447197157976790245524),(39,67707889160773311794634783),(43,999895335215251591),(50,113261375897743),(51,71939794188743398680805580),(52,2535598333874538718559335266623514),(64,1032498818955813392054854328346),(65,85837127803408787347546131),(66,16040878255),(67,824256592706240543),(68,71032730835103358228185226),(76,1004403328727646255),(77,1013412731167121555),(100,113263121064075),(107,9335174031210683580598),(132,981886983952629915),(133,131404525854784),(139,4612122900030191558685),(140,623980117222848017455126929433),(146,465519862336850895076083253388),(153,596745436358569651407346196505),(165,999893136259145867),(185,282280554095039643588122443794),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(204,581899224122280501407271682186),(205,2089335797133173826439968242941962),(206,1085498367852159149),(208,136354408104033),(209,70730425570687812551573551),(213,95668787273862),(214,100066833784966),(217,75264044959197960802418869),(222,16242262122),(224,453131392454262399038860419101),(225,2170465435547780508135207559380998),(227,75264044999740253321838752),(229,1360145915297783846),(230,777516413555760094553181634604),(231,10994736881380184383498),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(257,41875144472763757057525538908229812372),(267,71939277553795348355735723),(285,8892393615648496140460),(287,2031798),(291,75264044999740254328471712),(292,11289920813158069854226),(302,837769598330101906),(303,73146911988722182323912850),(304,1089973376486105234),(306,52174511276858908223245567086349860904),(307,170161124192878029081595782913235718987823),(309,63140865398124028221031242144504447042),(316,8412728729038447386818),(318,4612167939325604323375),(319,31339772764191),(321,72846562308902719162171568),(322,35737819275295),(330,7158183480145871257746),(336,133603213631638),(351,25841342079002),(352,76171514087164425658622131),(355,14020088512500382261301),(358,136355683876942),(360,8043708243427744768027),(377,1139544860908757149),(379,1139536612692541596),(384,3947895998738931843119),(403,1805998431794724930),(418,113263121064070),(426,15033327712),(427,981883686357368922),(428,12175328519691929477130),(438,100617193595030),(439,981897982156300426),(440,70730351788228314701971594),(441,1053962173263995018),(453,9150593986187239162008),(456,113813011087502),(457,1076488417939357864),(460,1071972173928284295),(470,4611951758295274070038),(478,8966117539901095518355),(479,1089990970819895442),(482,10552519497147425931295),(491,16241918016),(507,16242180192),(513,1026940025743884441),(518,133605361385670),(522,1013431975439237273),(524,15704416362),(531,9150422813660022513722),(532,65893393987040002270527634),(543,1562817797959811164),(547,123323420671525002857349186),(548,14942425704640249831490),(549,9298276039463569604777),(568,1135030266232520860),(569,1094477526070509718),(591,1094498417932353582),(592,1982691),(600,1657386792527913059),(609,911232676665532739478851264552),(614,131957033337000),(615,136355079848104),(618,8458074324795364698291946002014234),(621,109411771653779054783848495),(624,130305953980587),(634,517282369375258677201055587894100954152994),(635,1080970025119318176),(637,277331515939669829996165742636),(638,2515288693821595256373964144181282),(644,8781708637711677890730),(648,1139531665762648237),(649,1425454),(650,1135039063399415980),(651,4929103434764322901838598037037081),(652,76171219038350535756120285),(653,1135039063399170220),(673,136355549462640),(684,343045005923593898563877018844162209619999),(685,9298240007917838819515),(686,1058452027854921882),(687,36272091640008663909163026),(691,139104530219221),(696,9150688575525389566132),(697,1117027414004367540),(698,1135041812513849524),(699,1135043461982617780),(709,4612231007314788229180),(712,4612095881731566288927),(724,9335151511563211866289),(735,2292159902540046309876428223627270),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,173176235835430),(741,3023169),(742,3514655),(743,3547451),(744,309519165923766794971811274812),(745,1139541010403442861),(746,3449113),(747,3547417),(748,3416349),(749,76473561110659443088392348),(750,3547421),(751,3023135),(755,16712106137),(756,3547423),(757,36271464338120168576663576),(758,783706608773414958),(759,1058448728514674830),(760,8412728729587196379296),(761,8191142586633432547467),(762,3186987),(763,1824012830304206914),(765,481920898283561007),(767,3481903),(769,3547439),(770,76473745654665222811222210),(772,10589552563342484930620),(773,8191286716664982528139),(774,3383611),(775,481918149437284378),(778,11142887376095554420783),(779,80273610948675),(784,3547457),(785,711649014735487006),(786,136355885326525),(787,80273610948710),(788,1089951383434608754),(789,1080944184179867760),(790,1837523629186318402),(791,9187564044322335940742),(793,3383631),(794,7342218522535402266698),(795,1589890525698678815),(796,14020646961053199835196),(798,13356005721448725102666),(799,23287029786),(801,3514715),(803,702641815480746012),(806,3514721),(807,1116972981198831736),(810,116009685147786),(811,134706416558269),(813,297137347494842329581366870050),(814,4169450608248966889514),(815,3416427),(816,264948790484262715057731133471),(819,103366643630123),(820,977381735594729625),(821,1917155),(824,1139544862318485724),(825,1860037229746405402),(828,36272091640008665385680948),(829,16711983320),(830,136354073067610),(831,15975704559553589141546),(832,1292566082363998234),(833,1013431976446238923),(835,209463475404888),(836,76473708761184222620262600),(838,136905574064281),(840,3383659),(844,684627416971264024),(861,623996742093050394455471390920),(862,133605831188693),(867,12215058456),(871,1089970077414260857),(879,133605831123122),(880,1094495120471482569),(897,8191178609932020826246),(899,4503157976597392033060930657566774),(900,837749804301860922),(901,864771402066083904),(902,233653805088872),(903,1418702609883955260),(904,927821796849270862),(906,981864992377716826),(907,1032515439619671655611281924127),(908,1008886590141939808),(910,1026919683100868776),(911,355825057190371354),(912,71939720343215909902057670),(914,1085498366912733360),(915,9298244511517399384268),(916,1135006073687965820),(918,5132066196407620016681475903127746),(919,139104932790453),(921,27808651491856697866313753),(923,76473745596118427655225504),(924,9039913525041905909856),(925,596759038582136555363808903362),(926,1139547611231699095),(927,8633923006042299809964),(928,9298262528114126389383),(930,1135044011537268916),(931,131953543487662),(980,123617277192009961460531234),(1012,10552519497145816154170),(1022,1053941280395296874),(1028,15973752991),(1031,1982585),(1044,1117024662808625249),(1045,1117024664017289336),(1046,3383583),(1047,21542199318),(1048,176473696845846),(1049,8781650092016033685643),(1050,1117015863091576921),(1051,176474770718758),(1052,19260776508),(1053,16644522042),(1054,1288079525166702614),(1055,783720354011013254),(1056,35737886253078),(1057,103366643826715),(1058,130856380915847),(1059,8264979067335235330075),(1060,3383599),(1061,981886980193509403),(1062,2892063),(1063,124806851911818),(1064,16106963041),(1065,131951999328286),(1066,1058466873409683663),(1067,130857723322563),(1068,130855776403591),(1069,8781650092016101015691),(1070,68916594069877852527411339),(1071,1071978770997665931),(1072,136355549806712),(1073,100617059221639),(1074,76473708765686170631176365),(1075,211692274780987414),(1076,131953878376506),(1077,131956429242426),(1078,76170591209462256254803999),(1079,100617260548135),(1080,157236270161951),(1081,166033436925999),(1082,8965991420966902775942),(1083,14630723674),(1084,100615985512590),(1085,1441220604597854264),(1086,109413085282471),(1087,1062978716488294539),(1088,157233854013465),(1089,76473376688251951876759690),(1090,1445688469694529562),(1091,139104396075240),(1092,75264044999740252650471581),(1093,16712007833),(1094,1139547611231568050),(1095,35738154688534),(1096,37783396492990289057349692),(1097,999887088878035086),(1098,999887088878043289),(1099,8191286710067912761498),(1100,1292601820317581404),(1101,2892097),(1102,3481935),(1103,132504104542368),(1104,3121473),(1105,25569009724),(1106,3383643),(1107,190771777732696),(1108,2842939),(1109,3416379),(1110,2580767),(1111,3121499),(1112,1134987379708313724),(1113,1085473625619144864),(1114,9335079445721964413122),(1115,1139531116141191322),(1116,8670987648569691291822),(1117,21542330406),(1118,878304192523108507),(1119,122060556427459),(1120,1414228693312036890),(1121,16980418780),(1122,136353267761230),(1123,819735405792378934),(1124,29058523174),(1125,869298093920985248),(1126,9335079443522806939842),(1127,3416445),(1128,1121529912374952103),(1129,65892213012568781613162518),(1130,16980418748),(1131,136351656951838),(1132,139104933011672),(1133,1949921),(1134,106115422896301),(1135,103366643826827),(1136,842270997189091467),(1137,72846193216376564033634472),(1138,436899747295928380),(1139,999919528296235155),(1140,7084265876919165763648),(1141,972894080026771609),(1142,842260551895662682),(1143,8781708627814328426662),(1144,8191142586083341156491),(1145,8191196638075298168971),(1146,14899765398),(1147,1062978718233223343),(1148,932341340804694166),(1149,136354475720800),(1150,132504104698031),(1151,1139547611231699122),(1152,35738154819622),(1153,15101190319),(1154,3416411),(1155,1071978770997559371),(1156,9298028305192797995054),(1157,2744607),(1158,8781650092015765282955),(1159,1085473625686253728),(1160,1139543209829310624),(1161,71939277553793149131014278),(1162,990912328639307915),(1163,1134992872366907451),(1164,837755299443515453),(1165,8929061886975671803965),(1166,1053958323832209555),(1167,8265123215508995563547),(1168,16309330130),(1169,71938244446044782645862559),(1170,932347939015483531),(1171,25841073643542),(1172,8892402600856444543126),(1173,8781519474430888452238),(1174,837756402579324955),(1175,869297544702107818),(1176,2040037),(1177,102816619348115),(1178,15033376864),(1179,1085498366644265136),(1180,3481969),(1181,1135030266030686301),(1182,1071985917487980717),(1183,94905289007684416478355482),(1184,35737886384166),(1185,130856783569091),(1186,4612208486566060326968),(1187,1071986465498251361),(1188,2031858),(1189,8781650092012610896007),(1190,292766965087748122),(1191,1085489569879777419),(1192,9187451394953929654332),(1193,27649384508),(1194,175930249584669),(1195,35738154819626),(1196,562985691509022762),(1197,71939720181062681064751242),(1198,175930249584699),(1199,563013731270271005),(1200,1116992773347090489),(1201,76169447916702587973591196),(1202,623994624701744420907103101084),(1203,9298244486775166017692),(1204,9150639005139001606187),(1205,8191345281055680061599),(1206,3121467),(1207,932333094467453063),(1208,1071985919098314891),(1209,131956428505167),(1210,1071985919098216587),(1211,16107815009),(1212,1139543212648317098),(1213,626455997486016870419141066920),(1214,131951596675096),(1215,626466576841461225469628711106),(1216,131956429406286),(1217,132505044336841),(1218,1117027414004408500),(1219,8191345281055680061587),(1220,3481963),(1221,1071960626908471438),(1222,1071952929991499918),(1223,1139544860908855477),(1224,133057014022241),(1225,14966112346),(1226,122060489121946),(1227,4206308054953573842962),(1228,14020088508102268911676),(1229,999917878425231510),(1230,123708951306390),(1231,123709958037715),(1232,131954280882240),(1233,133605361270938),(1234,999912930287149198),(1235,8412670174545703395522),(1236,133055739748507),(1237,7084252354570109820987),(1238,122059884912775),(1239,8412715218238961189014),(1240,337598992448257127034646451571396338450567),(1241,106115020226717),(1242,8302034752697594962123),(1243,9150670558927857156296),(1244,1026944424662892738),(1245,16175055055),(1246,115462613680263),(1247,9187505493132019597506),(1248,7084387452663326171179),(1249,1026942225236975816),(1250,8412728729038447247554),(1251,16711876713),(1252,136903694622889),(1253,8781650092015765151883),(1254,1085489569880162502),(1255,1080977172749623354),(1256,113812541137055),(1257,136904298971296),(1258,131956025802831),(1259,1094477526070542490),(1260,869297544030929050),(1261,12953428128),(1262,76473450479740094625972418),(1263,1121530462131003561),(1264,1094496769940324502),(1265,131953072922670),(1266,104576695564619044209549341),(1267,133597307232307),(1268,8966135555399117086874),(1269,129207314800838),(1270,136905573867689),(1271,562985691508891674),(1272,122059885191318),(1273,510089633608593032164407500825),(1274,3579078226246335963158),(1275,999919527894032538),(1276,1094498968359362743),(1277,2842911),(1278,21139546138),(1279,1292566082363932698),(1280,1121520017173266582),(1281,139104597278893),(1282,70730351792736862400528588),(1283,1441220604597829661),(1284,106115489833113),(1285,3394610777814538117142),(1286,4464548965585007419417),(1287,86744375574962615928217629),(1288,21542199322),(1289,134702725243050),(1290,1288061931101593622),(1291,8228117154968917844127),(1292,7637771797866612899974),(1293,2776772210595961701913147949084115858124185647),(1294,3579082731499056414746),(1295,1099011914909311159),(1296,6715326495144419672203),(1297,810743601982406702),(1298,8966176068551893532811),(1299,97318457368710),(1300,139101174235293),(1301,16912449651),(1302,228704928890968),(1303,1080992568329224366),(1304,106115422724249),(1305,15052993577441682907202),(1306,9298212957725321977899),(1307,1080962878159519856),(1308,15772401871),(1309,8191286701271417012363),(1310,4612172457769041363003),(1311,4612172457769041354808),(1312,1032515441575152628765896966170),(1313,194065882890262),(1314,122060287918215),(1315,1058467972115939526),(1316,1071978770998050951),(1317,134156726722611),(1318,12765561280206010277917),(1319,549711270762782792877912211591),(1320,132504104698025),(1321,8191327261709099925698),(1322,16712106209),(1323,136904298971356),(1324,76171477324280667164786862),(1325,100617260744872),(1326,131957033336999),(1327,131956429144110),(1328,14161469587),(1329,1121529913046130869),(1330,14794797708855044898882),(1331,226505905635416),(1332,3579082731499056414794),(1333,73450582312183786861117594),(1334,1139547611231781084),(1335,8781713157805322133643),(1336,94904624852840169098043423),(1337,138554572914812),(1338,869298644481982494),(1339,1058469622188753101),(1340,106115020071065),(1341,1711502556964552764),(1342,1121529911972389045),(1343,12765561280205473407007),(1344,614085967522756282893936935095),(1345,8670969634721743126733),(1346,9298276039463033012434),(1347,123709555220639),(1348,9187491974086062047426),(1349,16175161566),(1350,10588723865274370416666),(1351,8191340772507713495179),(1352,8892402629997462372525),(1353,9150670557828278419656),(1354,68010268667073801295036610),(1355,42041764581562445830645806811278049468),(1356,851278747542053002),(1357,123709823844559),(1358,1076448282543308939),(1359,27917541402),(1360,175926222970905),(1361,12282380423),(1362,16711950556),(1363,123709555335328),(1364,133602944999571),(1365,12282150963),(1366,1139540462862344379),(1367,999886538786586759),(1368,100617260769449),(1369,136904298946765),(1370,1878069771875614780),(1371,74054491540395679445123098),(1372,1932094823784398874),(1373,414381199000559647),(1374,113261912268854),(1375,123159128227894),(1376,999912379256062099),(1377,563013731203162141),(1378,1139544860908806301),(1379,76171182144862937690120394),(1380,122060287819799),(1381,71938244396500788295458962),(1382,11585379470010715684887),(1383,15101296856),(1384,157234122448925),(1385,15772426447),(1386,12765709898993713274909),(1387,1089990970819895479),(1388,42041744306576854087562691450535919768),(1389,122059884716167),(1390,9335079443521531822237),(1391,1418687215043280925),(1392,14020088509751939129436),(1393,8929224050653963911366),(1394,1085498367919333575),(1395,76473745659163872220078254),(1396,16644292638),(1397,7158160957197448724614),(1398,4612208489316651565116),(1399,176478126571608),(1400,9335124487214856773802),(1401,1094495119531548811),(1402,8670969634721742938251),(1403,76473192009122789901680778),(1404,1139516821147566234),(1405,436899747295649814),(1406,3579082729848245280797),(1407,1135043461982617789),(1408,1585335794821431325),(1409,183632065585222),(1410,8929066404872709161106),(1411,9335137998014745559241),(1412,851282596369686674),(1413,999899733328912531),(1414,846779546028187787),(1415,1058449279075721355),(1416,6369280803736230665563365718851643),(1417,15101296800),(1418,15101264032),(1419,133603213631654),(1420,3394610782210705539094),(1421,8412710713539151020189),(1422,999917878022160519),(1423,1139544862318362829),(1424,16712106073),(1425,616566986126428274669580058797),(1426,1121521666105114818),(1427,136905372664009),(1428,623997044361407767617895514280),(1429,9335124487215729164461),(1430,1089990971155439762),(1431,1139547611030003880),(1432,842273746773524627),(1433,1026942225639629000),(1434,1139539913106366621),(1435,123709958062173),(1436,136904298832075),(1437,76171514204273411079438536),(1438,8929237561452846022854),(1439,4612122918174683832379),(1440,136905506881717),(1441,8966176071850697089197),(1442,1094498968963268755),(1443,7784962898852928225354),(1444,1288059732078313497),(1445,1067475172176052429),(1446,76473745663674071132086466),(1447,76473708765689468830515373),(1448,1094478076094898330),(1449,1504261105521385542),(1450,1121529911972421813),(1451,106115422879917),(1452,1094477526070575272),(1453,1058467972115964102),(1454,1139547611231813809),(1455,1071985917487882413),(1456,71939757254709658328088714),(1457,139104932790485),(1458,9039931532844889342146),(1459,5132066197012304098246147676897426),(1460,1121529362753642697),(1461,9298280512273448837289),(1462,9298280542513910939817),(1463,8265136760399987286172),(1464,1657461568445489260),(1465,15772377295),(1466,517249969341432040698140394104442390782018),(1467,1058467972115447947),(1468,1094496769738727571),(1469,1121529913046376658),(1470,136905506963669),(1471,8966117539350199099539),(1472,999917878424813703),(1473,5111783787106199801156788100366530),(1474,4612122917624927969311),(1475,1094496769738457235),(1476,1099011913835520147),(1477,133605830336563),(1478,175926223003677),(1479,15973703887),(1480,1949903),(1481,131956429209654),(1482,626472622208523650349258932396),(1483,1094493470600011923),(1484,73449401725068866288173190),(1485,4612122917624928018491),(1486,71939794188743396533059756),(1487,846779546028163211),(1488,27808651491857247890653210),(1489,131953609793590),(1490,123708346933398),(1491,113261912399926),(1492,123157516771382),(1493,563003285641371677),(1494,1026919682631098536),(1495,1058448728716075162),(1496,873792346357121158),(1497,14020088505352482938909),(1498,1058448728715903115),(1499,4464548965583463874585),(1500,109412398870107956040917039),(1501,35738154688538),(1502,123615100291544634567647238),(1503,562985691508981786),(1504,122407096840658888262115334),(1505,8412728729037172129949),(1506,68917073752784910211891357),(1507,1441187618846318617),(1508,102816485294234),(1509,819754099772031030),(1510,1139531114798727325),(1511,3579078226249758515226),(1512,133605831155925),(1513,8892402596458196713614),(1514,950361788171845811),(1515,1139544860908757171),(1516,6899902026121131114550),(1517,1134963187700703323),(1518,106115020095645),(1519,1094478076094660755),(1520,139102986313901),(1521,128105319817359),(1522,1071985919098724522),(1523,601707171482019217629267410998),(1524,1121529913046163637),(1525,8191327234218154705031),(1526,103366643761299),(1527,74962293218732607308144840),(1528,29058523178),(1529,66498447071048940483936394),(1530,10552672604137701728315),(1531,589326561720601409641400811574),(1532,157236269932573),(1533,999912930018713742),(1534,131956429013022),(1535,309519165923766777377276010522),(1536,626466576841461225469494444186),(1537,13087326310),(1538,8191327255111224582282),(1539,1085498367852011693),(1540,238055474978858),(1541,292766965087682586),(1542,9298023808193931870364),(1543,9298023808193931911324),(1544,6899906535768877908119),(1545,4908892825985181242909744606363791),(1546,873796744135131270),(1547,8966135548799832473746),(1548,71939720181062681064857742),(1549,999914579822821519),(1550,999914579822821510),(1551,8191340770305200251014),(1552,123159127662688),(1553,131956429406304),(1554,133605831172274),(1555,133605831172277),(1556,16616688737389691836617105506075492358),(1557,8966135553747634798738),(1558,8929066404873044705419),(1559,71938244391981243870298246),(1560,1008928376214077536),(1561,117111881121927),(1562,1058469072633331791),(1563,1135039063399309484),(1564,139104396075184),(1565,102815075917971),(1566,716155913770188824),(1567,73146875099734884410867846),(1568,1876088),(1569,1139540460714762419),(1570,132504104689837),(1571,128108004450454),(1572,16175194339),(1573,16175096030),(1574,71032730830600308289519770),(1575,1135039063399170237),(1576,73146875099734884410867855),(1577,873798944165191818),(1578,136351924568119),(1579,623980117333641116426813300892),(1580,131955221282874),(1581,1008919579114479680),(1582,131956428636239),(1583,1080987068756779072),(1584,13825917006),(1585,562985690703675421),(1586,16107618416),(1587,9187577560622870315190),(1588,15033172023),(1589,15033876576),(1590,131956429209679),(1591,131956429406390),(1592,1080969470195392576),(1593,1008906378531954727),(1594,8264961062281769508903),(1595,1058469622188712090),(1596,113261912318030),(1597,1080987068085690422),(1598,1080987069697146934),(1599,131948241231951),(1600,131956428554319),(1601,7600896314770914394139),(1602,74961665957367710313808022),(1603,1008919576832778270),(1604,1080987069696950302),(1605,123158188138560),(1606,131956429291584),(1607,12215107614),(1608,16107962470),(1609,623989790068521253647528067227),(1610,71939794058111517668941854),(1611,623994324130717185555184304282),(1612,1089970077414260850),(1613,8412584591307564245094),(1614,564559297937638673671957897362),(1615,837768498281513018),(1616,986391134678106271),(1617,55012618834602977764950150),(1618,131953878229050),(1619,71939498793112749145948328),(1620,131956764057679),(1621,113262180704314),(1622,927821796849270897),(1623,15369764977),(1624,846779545692659851),(1625,71938244450550581296488618),(1626,71938244450550581296488621),(1627,1139543212648366256),(1628,810742502202261534),(1629,864790096045736000),(1630,132504104591533),(1631,1085464278964977830),(1632,123158187860032),(1633,132506721845423),(1634,1085498363892572331),(1635,810746350761476216),(1636,123159128309824),(1637,102816283992218),(1638,123159128260666),(1639,138552290541665),(1640,133054732320865),(1641,136355548954703),(1642,136355549659256),(1643,123157785206842),(1644,8781492448434943377550),(1645,76472675504789026187223188),(1646,9003105614084372316335),(1647,927827292729384988),(1648,1080983763846643791),(1649,1080983771161567322),(1650,9150287705671201398812),(1651,9150566928848098377817),(1652,5132051341429158659056507311947926),(1653,132506722099376),(1654,8264979100320718872634),(1655,100617260753031),(1656,8966117532199883530374),(1657,73148203422930330165854343),(1658,96217939001479),(1659,15033221199),(1660,128657893703759),(1661,123159932780623),(1662,138553499172988),(1663,8191178614879823151238),(1664,1121521666105172172),(1665,131956429406287),(1666,16107962574),(1667,71032730812578761746538634),(1668,986391685037899935),(1669,549707643542602090121847193734),(1670,4503205021946363380191207890174086),(1671,119860592648282),(1672,74962256262181965846552665),(1673,136353267253345),(1674,136355548954721),(1675,1139547611231781052),(1676,9335115454173991379099),(1677,113259899133976),(1678,9335151511563211866284),(1679,113259899002904),(1680,7195099482442733838508),(1681,8781708649256550097071),(1682,123159933730906),(1683,131956026753114),(1684,13826023521),(1685,1135028616763613340),(1686,8633787863964255625246),(1687,67103352927907749632868498),(1688,71939314388726255191449766),(1689,136905574187175),(1690,76171514204273411884482727),(1691,238056548720671),(1692,589330187723269991831885406374),(1693,1657391190910009447),(1694,9298275989428407902297),(1695,139101174456496),(1696,1121528814205739184),(1697,7490215850328657715346),(1698,133051511005214),(1699,113260301656094),(1700,1121528814339752105),(1701,122610110619814),(1702,10604142622),(1704,16241639454),(1705,1139547611231813799),(1706,136905372663977),(1707,100066162171934),(1708,8043492043707663343646),(1709,12765628834750780792858),(1710,8191345281055680061597),(1711,599230082440865975189643051208),(1712,9298140884736309698590),(1713,131951999180830),(1714,2842927),(1715,8043694749126906568850),(1716,1085498364765012141),(1717,106114617516192),(1718,1089987120784113843),(1719,134704335896755),(1720,134702456807590),(1721,9187478466584372502678),(1722,8597182656227277652162),(1723,139101174358189),(1724,1071953480082833547),(1725,1089973376687440038),(1726,15772401839),(1727,1117015313335722073),(1728,8892199937224012447774),(1729,10604191774),(1730,589318098059168901528709841030),(1731,842273746303697030),(1732,136904097546441),(1733,1076485117055426698),(1734,76170591776981236353024093),(1735,16175055023),(1736,1053963822531436699),(1737,9298276039463032750258),(1738,837756402579759239),(1739,8191106557836413485191),(1740,129207314800782),(1741,596759037143114858534882631848),(1742,139101174407344),(1743,113260167438364),(1744,71939831077705953421156518),(1745,71939757268233653497479372),(1746,12987624833859011223644),(1747,1071985919300157646),(1748,606663767453115158639357902990),(1749,73146875086226835918618791),(1750,132507124932784),(1751,8191327259509673607302),(1752,132506990280879),(1753,12282093703),(1754,8781650092013953073291),(1755,1121530463741468822),(1756,13825351782),(1757,136353267253361),(1758,123152886448207),(1759,123159127662694),(1760,15033311334),(1761,8929061901823508881577),(1762,106115020087453),(1763,1013431975439229081),(1764,136904768463029),(1765,7637740263321761865758),(1766,75264524470951738831388840),(1767,76171182144862937689718954),(1768,1116991675178483832),(1769,13087727775),(1770,13355924648408021327914),(1771,8781708647058667856007),(1772,1139543212849234093),(1773,1103503968993714326),(1774,8043492070650799120522),(1775,6715326496793754263686),(1776,37783211917454912755327005),(1777,1013430877135913114),(1778,1121530463741747368),(1779,589328374592853540312551121064),(1780,846779546229465235),(1781,8633945524040772264110),(1782,123159128031262),(1783,12282380441),(1784,132506990764208),(1785,1974479),(1786,9298280542513843822759),(1787,623996740063539188497021026335),(1788,1949915),(1789,1085498365570318505),(1790,16242032718),(1791,8412728729038312980637),(1792,1094477526070599854),(1793,133054732320881),(1794,133057014775922),(1795,124806650757288),(1796,8412557571359201657000),(1797,1026919682631073959),(1798,106115422871725),(1799,1135041812513841332),(1800,9150566931049000927325),(1801,75264044999740254395662530),(1802,106115489980585),(1803,65893947393870761792094364),(1804,623997044472097268399016181960),(1805,4969792058857104750485988338499730),(1806,986403781008244890),(1807,134156727894235),(1808,1094496769940324487),(1809,1012654900665982928595003260938),(1810,8191345281055143190685),(1812,8670969634171383144587),(1813,68915671624569631903293594),(1814,1090000867967975594),(1815,1094478076094898346),(1816,109413689245831),(1817,133603213631623),(1818,8412557571358731862166),(1819,8412557571358731853959),(1820,9335169527061367193780),(1821,547230857286301562250231775387),(1822,136905574031573),(1823,67706967192914830386512024),(1824,73147797509002763210965142),(1825,8855491110951476633678),(1826,1058470170803429546),(1827,824245603361079320),(1828,626472622208523650349258932401),(1829,76171182144862937689759914),(1830,5829869268256850755614),(1831,12282380435),(1832,869297544433631403),(1833,8966135552648190288023),(1834,136350045888542),(1835,12282282119),(1836,842273747646005278),(1837,1076474120999092254),(1838,1139513522210095258),(1839,133605361016971),(1840,1013431976445862045),(1841,810742502202212376),(1842,73753441168057331587858579),(1843,100617059377302),(1844,564566551012904980684949651611),(1845,14966071386),(1846,927840490828922958),(1847,139104932995265),(1848,80273610948723),(1849,133050705985670),(1850,1491059),(1851,1094503366875562135),(1852,10552672603038190100511),(1853,981870484633411611),(1854,1288149350664855583),(1855,12483190842),(1856,8264965592274844188823),(1857,3947873480190435123238),(1858,139104933011688),(1859,16175186149),(1860,1876089),(1861,8265123242997524987979),(1862,32342160285471893740576790),(1863,1139516821147631786),(1864,80273610948663),(1865,819754099772031079),(1866,1139544861982597307),(1867,1982646),(1868,8633913996085943459883),(1869,1008905284121591904),(1870,711654509138894875),(1871,6862891406993494630427),(1872,409860004838195231),(1873,10552672637127211860092),(1874,98967590600806),(1875,16644685902),(1876,136355684024416),(1877,139101174407328),(1878,463901001343295510),(1879,463901001343295513),(1880,1589907018507575355),(1881,481935191867514911),(1882,106394622792125097779667036),(1883,1094500068474699926),(1884,133606300934345),(1885,1094502817858281626),(1886,1139534415682797725),(1887,1441187618913443865),(1888,1135039063398908045),(1889,1360215742540636207),(1890,10588994098295986184221),(1891,138555110088899),(1892,8965986917367544127627),(1893,1099011913835569335),(1894,999917878626377875),(1895,190771374809119),(1896,3394610777814538117146),(1897,157240296464410),(1898,8929061901823508865193),(1899,94012606742575),(1900,698126666081722410),(1901,8892402629445827535018),(1902,8892402629446632841386),(1903,562999985562935327),(1904,173179188764703),(1905,409860555399381023),(1906,932341340804661275),(1907,1085473625216540847),(1908,4206308054403347816466),(1909,9150589446846235230297),(1910,292766413452714010),(1911,35738087579677),(1912,1139534415682314393),(1913,12765583798204147130397),(1914,11584825526706189361181),(1915,86446387447727041670275094),(1916,1121528814339956912),(1917,136351656935452),(1918,1139547611231649980),(1919,9335174031210683146397),(1920,68915893012527261813112989),(1921,75264044999740252650463389),(1922,8458542304514273450104985848602655),(1923,1135030266366230621),(1924,104576031414278396255363103),(1925,563008781655957551),(1926,11585037196439035723823),(1927,1288112512663248927),(1928,83017490464799),(1929,13825368161),(1930,6751918194281941524511),(1931,1139543212647915689),(1932,139104933011545),(1933,103916131229862),(1934,4612167939325604257818),(1935,238052656554043),(1936,209465354231867),(1937,157788307726395),(1938,190773656559675),(1939,74962440810697946293829812),(1940,11143121550622465540127),(1941,8892199938873347154088),(1942,9298276025712023183453),(1943,8781654582419776725127),(1944,68915671624569631903293579),(1945,1026921332435419304),(1946,76169411027718040785748122),(1947,8670987650767372263578),(1948,16242032737),(1949,977334451627892796),(1950,226513958740060),(1951,103908211154966),(1952,14020088509750865256508),(1953,1026937276696379469),(1954,25841342078998),(1955,8781708637711678005421),(1956,1116991675648278696),(1957,7121253957702196666398),(1958,190771374579741),(1959,1121528814339891369),(1960,13825261665),(1961,106115422855322),(1962,9298262516566905512115),(1963,1080992017096827030),(1964,1121529362955043005),(1965,869298094457897134),(1966,106394770402113085169139809),(1967,1080992560543703119),(1968,65289816489410933386559634),(1969,1135029712113639517),(1970,71335294353921087464898728),(1971,1121528814340243625),(1972,1117024657037074511),(1973,1089975026156232870),(1974,1139536614840287388),(1975,131955221332032),(1976,3948013102775341932570),(1977,9298140900131283918875),(1978,13825917025),(1979,8043492070650799079567),(1980,940910601039015841510602686524),(1981,122608029540410),(1982,7969939309027394764934),(1983,1135039061318140001),(1984,136353267761249),(1985,3948017612972643049501),(1986,3948040130970779901981),(1987,564566551271195428713596698780),(1988,132506990665904),(1989,131955220594785),(1990,16644833376),(1991,12282282137),(1992,133602945179801),(1993,123160268881950),(1994,136354475212879),(1995,11843629436221727883295),(1996,1135044011537342633),(1997,981871590655615111),(1998,626466575550026989830371754123),(1999,8080601748622762098766),(2000,1117025760575848616),(2001,981886983952621703),(2002,76473745542053789032677545),(2003,873798942822842502),(2005,14966767694),(2006,1085490118427803821),(2007,1121523864725569715),(2008,1094475326913101992),(2009,1121528263845765287),(2010,9298212975316300472413),(2011,1139543212849340589),(2012,76473450479738993033724076),(2013,9003105606937009897652),(2014,10552402388157844684859),(2015,481917598876033050),(2016,7084252339178893434944),(2017,1026919682966642856),(2018,1049464069583937707),(2019,16107954273),(2021,999914579823091862),(2022,9335174020763376689248),(2024,9335169500120178032760),(2025,9335151511563211907253),(2026,265738219356938269),(2027,9298276039463033053394),(2028,16107069552),(2029,1094498966950027442),(2030,132507124637869),(2031,6369300612288459074867893543829551),(2032,131407411789921),(2033,8892262994766023368751),(2034,131957167734881),(2035,129207516119137),(2036,16242311280),(2037,16644964449),(2038,8154411228622287495303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353e48a88bf02e9 0x15fc3f189f50dad 0xbc432b8d4f11a6 0x35ec69981b7061a) (w 0x2bc1ef8b670316 0x234e5738091016e 0x1b5c56fcadf1e19 0x1f725b3c77d0fc6)) (q (w 0x15fc3bb86d115be 0xaf417881bd16ce 0x6ac45b81b7061a 0x35bc13089bd00f2) (w 0x90c6998b250ada 0x234c145828f11ea 0x2644988ae71472 0x1dba469c20b05fe))) (q (q (w 0x234c4a44adf99da 0xfd4573894891a7 0x15ca469c20b11a6 0x27ca2b9c9851bb6) (w 0x4cc08c851711a6 0x298471981768a2f 0x14a427289f90646 0x38bc12b82b7007e)) (q (w 0x16f410588d385ba 0x5da4c2c2ff0132 0x27ce55683111fda 0x7ec0fa832314c2) (w 0x28e433581e913f2 0x38bc15b803f130a 0xbfc04c820b04ae 0x46428b82dd0266)))) (q (q (q (w 0xa3c0db8e088233 0xb7446a8d3f0516 0x26161d48fe88a2f 0x351c08cc1330232) (w 0x46442941339fc6 0x1cc5d841198266 0x29d415b82b50516 0x4ce37582571c66)) (q (w 0x27ca5b3cf991b99 0xadc0fa81fb00f6 0x95c7648e2f13f2 0x5457549f385ba) (w 0x351e53c8f0099db 0x1dba6a7c2010479 0xbb47d04ddb81aa 0x2822713ca791412))) (q (q (w 0x1a26a3c9311a8e 0x1dfc36c87e501a6 0x9d41864069904e 0x15fc3594ec98e8e) (w 0x351c0dd83129e03 0x3e8653c874502ba 0x3ea64988d351af5 0x3f2635a857b0d59)) (q (w 0xfcc14783430355 0x21427e7c0a91f96 0xec44754fe38af6 0xc4a7f6c0a907da) (w 0x36ac6bd4dc39b86 0x26ec68f4dab94b6 0x46417f809912fa 0x28241768f489a3f))))) (q (q (q (q (w 0x82c6a38a5b049e 0x3d260db8f8e9a8f 0x347c6a3815d0626 0x204c08b86d09a8f) (w 0x35bc2cc4fef8eee 0x26452d840f1f9e 0x3fc61058d1f05fe 0x3fbc7f8857b1bed)) (q (w 0x351c1058a5b0486 0xbec7a4830c9fdf 0x3fbc7a4c18b0312 0x389a6a3cd471a3e) (w 0x62c6e14e279f42 0x351c68f815d1c4e 0x8f450d828e9b87 0x165c186830f0186))) (q (q (w 0x9c40c7826d0b32 0x82c7a48a5b1b56 0x25246e18d471a3e 0x3d2c1894a1b9a8e) (w 0x46434a815d14f2 0x103c7f64d1f9436 0x46434a82ff0132 0x286c68f86f71caa)) (q (w 0x286e50d86f71a8a 0x286c08c8e6f1f91 0x282468fc11912fa 0xc4a504ca1b05e2) (w 0x23645ae8d530cd2 0x2a2c51c88290cd3 0x344a6a2c2ff0132 0x16f47378d138a3e)))) (q (q (q (w 0x17fc2e68f289a8f 0x90c15586110c26 0x82c6a289691bde 0x19a43bf86d901a6) (w 0x282417f80991a8e 0x3d42308ca1b1a3e 0x2642de851f0af6 0x1f2a6a2c61105fe)) (q (w 0x28e47c54d47873a 0x370e2bd82ff0132 0x90c15581970b91 0x2a46f781c9051e) (w 0x370c3bb892d1016 0x15ec6a28d1f1412 0x20f436545c98c22 0x103c5734611942a))) (q (q (w 0x6dc6634a099292 0xc3c18989db05d6 0x286c1058a0895cf 0x19a22e4c5c91a3e) (w 0x347c50d8e551cde 0x347c50485c90dee 0x23422e4c20b1436 0x2374145866b1ca6)) (q (w 0x3c0412b8b170ab2 0x26410586b50d5a 0x15662e4811905fe 0x112c51c851d1051) (w 0x6e418980c30b36 0x2d6470085bd0516 0x2641058257162e 0x19a62e4855905fe)))))) (q (q (q (q (q (w 0x2ca40c58d351f1d 0x1724105893116ce 0x15662ac86691292 0x16f42258a391fc1) (w 0x264105825716b2 0x17242ac858505fe 0x15662ac85851292 0x3e9a334c0d1057d)) (q (w 0x380469f482983c6 0x2ab408d8af89413 0x2b6411e8d4f03ea 0xc3c0b38d3f1412) (w 0x8e44be4a1b85ba 0x464246820b1436 0x4662e485591a7e 0x238e16e88d511c5))) (q (q (w 0x2ab457c89a91f9d 0x238c11e8d4f03ea 0xbfc04c820b1412 0x17242ac81191a7e) (w 0x166c7f28e48847b 0xb7418785170186 0x2c5c0dd81890316 0xbfc04c8119036e)) (q (w 0x172469f823d0472 0x4cc6a841198ab2 0x145a08cc1190b92 0xb74187859b0186) (w 0x1c747448cc68267 0xbb411c8a5b047b 0x54c6e2830f0626 0x43443c45598416)))) (q (q (q (w 0xedc0d580071b66 0x2aa405a8fcb051e 0x2642ac820b1376 0x25922e4c11905fe) (w 0x1c08649658312 0x93c4b285c892fb 0x464105855918ae 0xc841b38fa68ab3)) (q (w 0xc4c11c8daa8b93 0x16f24b2c1531b8a 0xbfc04c85970a62 0x36ac136830d04e2) (w 0x82c4b28c5712ce 0x14c62ac89490232 0x13dc0db80b5051d 0x14c408c81530626))) (q (q (w 0x258c0d545598416 0xa3c6998d6f137a 0x93c2988977016a 0x464105855918ae) (w 0x25962bd881292c7 0x258c7f54a09904e 0x52c0f249638a62 0x1d1c136830c8297)) (q (w 0x15644a48fa918ae 0x464105853112c6 0x156602989768a63 0x1f924b1cdb30e05) (w 0x1b2250dc7dd0af6 0x136e36586d309b6 0x243a556c3b715b5 0x2d4150490f85da))))) (q (q (q (q (w 0x2b6e1bc8d9095b3 0x372a62bc2071d81 0x12047104d1f80ba 0x30f60528c3c9a8b) (w 0x326a6c8c4ab1d75 0x11fc6e34c9b8ff6 0x371e2918eda9b87 0x21926e5c5bb1e5d)) (q (w 0x1d46f44865831e 0x29ae1258a6a9bd3 0x34c2710c4c71e55 0x39bc7cc4d318b76) (w 0x128e251865a9c4f 0x13ea32dc18f169d 0x96c73244a5894a 0x5f60be84c289f7))) (q (q (w 0xae2261c1911645 0x24c469a4b239c76 0x55c2448892969f 0x34d60c58fa49127) (w 0x1c72141cdad0505 0x24bc27482b5095a 0x2b645b389489c77 0x2d9e10581190a62)) (q (w 0x30ec0a48c130299 0x39561c885289827 0x2032414c55b1051 0x3aee40f8e658af6) (w 0x2d6407d8a250895 0x38cc12b8ec71f4e 0x15640ba4ec19552 0xa3c14582551b66)))) (q (q (q (w 0x156643c8dd3016a 0x4fc07f8cf31b0d 0x9542ac813f816a 0x156605a828f0516) (w 0x95438180590a51 0xae42de82b70076 0x1562679c879016a 0x14c408c82ff0132)) (q (w 0xbfc04c8c1316ce 0xa8408c80b50a62 0x14c608c8531016a 0x2f3a2acc1fb1759) (w 0x1d1c1864b6781b2 0x1f3a609c2eb179f 0x26a44d74edb873e 0x16dc1bf8cf31353))) (q (q (w 0x304c05a85731c72 0x14a22b9c2dd11aa 0x3fc07b87031362 0x38bc15b803f1106) (w 0x16f42b9825708e6 0x55c6e980b505ba 0x306c5278c1c8ae7 0x624674865a9107)) (q (w 0x26c616e88d50a2e 0x293e1458d6d1f95 0xc34145852f1885 0x16f44dd8a4f05d6) (w 0x15ec368452f9362 0x1f7a5b3cb670db2 0x2d9e6558b671d06 0x36432285cf054d))))))) (q (q (q (q (q (q (w 0x33942138ce71de6 0x65c2ed82bd16ce 0xa2c14782430a92 0xeac3358567091a) (w 0x159c4dd8c85076e 0x54c246866b0a5e 0x3fac4d88a8b02ae 0x2642988119016a)) (q (w 0x4fc7a9452f85fe 0xa3c145851704aa 0xe342de49b1816a 0x1f443c8d0d07e6) (w 0x984004800f00f2 0x2d41458dd31362 0xa3c6a98e6f1826 0x264105852f1cde))) (q (q (w 0x46405a853105fe 0xe458589628a5f 0x258e05a8149029a 0xbfc04c81190a5e) (w 0x26c627987ee8a5f 0x10cc21882591a85 0x13cc72d4b0b8aaa 0x1c041d0852d0dda)) (q (w 0x310e0e4867e96cf 0x14b2672c3230a99 0x18e429645df8bbe 0x18e633f86770d1e) (w 0x38b4274852306dd 0x339e06c86da8cff 0x3742674c9391a75 0x446764cf385d2)))) (q (q (q (w 0x2dac0ca8cc70016 0x7f4498858505ae 0x62c0dd8744832b 0x9d4710859696d7) (w 0x173473e4ced84da 0x35b62798d3a9a1b 0x373a710c0d917fd 0x7d44bd4e5b840a)) (q (w 0x3aac16e8e2f0622 0x1b4406c87dc8623 0x69429288ee92f7 0x14940ef8e3a91df) (w 0x77c2ad8cb29c77 0x37dc37f4ef38a4a 0x35b464d4df78fea 0x3c062bd8ea49adb))) (q (q (w 0xc4a794c05516ed 0x123a795c513046a 0x35b43fe4f2f8882 0xc3c118822d05d2) (w 0x8b467947fd8626 0x33ce189830f0462 0x296a465c2ed1195 0x16f412b85210896)) (q (w 0x12f45b3444b9516 0x249c37d86ff0dee 0x24428988c90cee 0x2c5c760828b032e) (w 0x12f64a485bd04ae 0x232618f832d1501 0x2b225b3c07b1595 0x24bc6c94d6d867a))))) (q (q (q (q (w 0x16f412b8b170442 0x12f46be866b1292 0x3b060db84f6897b 0x2b527a4c1610935) (w 0x34c5664f4b914a 0x5843f64f8b942a 0xc3c0c086d10892 0x168415e82c90596)) (q (w 0x1c6c2c384c10b46 0xb1c2bd87f90f56 0x13062ab8e1e858f 0x2ecc22285a30fba) (w 0x5846e045878596 0x3e6662185129f1f 0xc3c15e82e91936 0x19dc2c386d11f1e))) (q (q (w 0x15ec3bb82c70a5a 0x24401542c789e6 0x393c35683a70c4e 0x93c7c88cef0516) (w 0xb2c62185131936 0x175c3fc87ab0e36 0x1ff415e8f988057 0xac3688f8f061e)) (q (w 0x24e4296858d0b1e 0x19ac163868f0d16 0x15ec40584f30eee 0x1fb422087dc8057) (w 0x1b442ab81611c3e 0x13cc2c389990b46 0x24b45668a14858f 0x1b443bb815b0dee)))) (q (q (q (w 0x17a42e78f8f1922 0xc3415e82c70d1e 0x1ddc405802b0626 0x12f4335857b1026) (w 0x3842015ce651292 0xb2c5d985a30982 0x58443042c78db2 0x56c7c586fe874f)) (q (w 0x1b641658d150fea 0x1ad2260c77f104e 0x5cc70887e50106 0x98c6138f91038a) (w 0xbec15482a7097e 0x1bfc0fe80d30a5a 0x13044b1830f0626 0xb2c402853f04f6))) (q (q (w 0x173c2ee85e90db2 0xb1c34589390d1e 0x1dfc40f881909e6 0x12c45dc4173904e) (w 0x144c62186650cee 0xe9c1878cf3057a 0x209c40f84f30efe 0xac408881902e6)) (q (w 0xae25e866b1292 0x5ce292821709d5 0x36e20e2c3a90fed 0x292c52642178af6) (w 0x98e30688a5054e 0x39940158a39042d 0xb1e0c58ed4842f 0xbb6176822d0619)))))) (q (q (q (q (q (w 0x4321d3c1611269 0x335225ec149153a 0xae10b802b1472 0x10c2040c0810bc1) (w 0x11145204217876e 0x13061658ef4897f 0x17fc26088730da5 0x4ec2f085e51156)) (q (w 0x1bbc2228e208b0f 0x1bec37286f90d72 0x28d475087e68b1b 0x205475987e08b1f) (w 0x17762f48f0e8baf 0x1a2e289852f1269 0x1ff63b78bf90d81 0x24b43ee8ee1127d))) (q (q (w 0x204c40587770da2 0x56c40fcd830af6 0x2c2c35e8a8490c3 0x56c4308acd876e) (w 0x144c545866b0d16 0xe9c4a4802b0896 0x27f21d3c5130a5e 0x3f7c37f868b81a6)) (q (w 0x1fd40b0815b0db2 0x14bc54583a70efe 0x2524015844b0a26 0x2b3440f8512874f) (w 0x2a2c33583a712c6 0x207e4a4802b0896 0x209c37f8e1100d1 0x9ec4b18acd103e)))) (q (q (q (w 0x25242258a8b0cd6 0x3742034c02b074e 0x243c5ee844b9e02 0xac1d3889f00d2) (w 0x1bc402787ee80d3 0xac6c78068809f 0x1a62ac85388057 0xc444f9815b0ae5)) (q (w 0x7a44fc81890646 0xadc01f8a390cd6 0x16f412b8e2f11a6 0x7a601582dd1292) (w 0x7a416e8a5111c5 0x86449741e98056 0x36ea10cc2dd1c92 0x25dc1fb43118af6))) (q (q (w 0x38ec11888ee874f 0x34fa2b9c2dd10ca 0x12842b985bd0432 0xa2210cc02b03d2) (w 0x16f412b8e2f0442 0xb740f488fd0432 0x114458541e98056 0x15ce5588a5a8433)) (q (w 0x144c4b48fd50db1 0x202c4968fbe903f 0x2ba441d881f0af6 0x14bc7c6816102b6) (w 0x29c2430c1e90a26 0xedc10c48658486 0x238e75987dc8433 0x20ec40f857b1016))))) (q (q (q (q (w 0x335240fc21915d2 0x36e440648ef8af6 0x24be51c88ef91de 0x3c04573486190c2) (w 0x18424edc9db036e 0x17344ed828f0122 0x20ec73d82a70c26 0x3e34121821915d2)) (q (w 0xc4c15e82f10ae6 0x144c2978963061e 0x19ac0158eab03d2 0x86649788611292) (w 0x1c72430cd390449 0xc446dc492f9aee 0x86610c85bd0a4e 0x3aea188c0d91ab5))) (q (q (w 0x14bc7c642198432 0x207c4a449db8a26 0x2a2c335815b02c2 0x7a428982190056) (w 0x244422541e993b6 0xac0f4889f1d56 0x7a610c8d8f0432 0x1df210cc8710de1)) (q (w 0x954727444b8af2 0xa2410a82b4903f 0xca419188c8842b 0x85670482149193) (w 0x393a4edc1a51af1 0x5dc6e749f384b2 0x15441e88c8493fb 0xeec5bc8259015e)))) (q (q (q (w 0x239e05788e694e3 0x364c58b82211425 0x3b1c12b808519ba 0x19ac5358d929427) (w 0x2ba2535c257144a 0x3e9a558c5e9026e 0xb947ce4acd9d8e 0x27446174ae78572)) (q (w 0x39a40d28b169617 0xaec17082e50206 0x2ee612b81dd1c5e 0x2b9e57381d71f39) (w 0x310e19f88b70675 0xae415b825502ed 0x3dc07486469937 0x34e615e890099e7))) (q (q (w 0x33fa41bc8370609 0x23247d34dbb81f2 0x38467e087889193 0x2062710c45d0865) (w 0x14443c4e3b9d66 0x2d1612c8b449c93 0x36ba732c43b11c9 0xf261df83310792)) (q (w 0x3072419c0431065 0x20cc11543c98792 0x39a60b581289b5f 0x23a637388e910f1) (w 0x162a344c6890675 0x3b56220858b858a 0x3fac2de851f1ea1 0x8cc4ed4ee18af6)))))))) (q (q (q (q (q (q (q (w 0x964530855493b7 0xcdc1bd89b684b3 0x1c86390838f065e 0x8cc780c1a50449) (w 0x7dc7dc4f8b8a42 0x2e7c64d4f8f92f2 0x2bde0bc8af6973f 0x2f5a64dca61187d)) (q (w 0x29ac5664bd784e2 0x1e442c5881294d7 0x1322c5c83b0af6 0x3f46dd404d82d6) (w 0x162c5ed87dc959b 0x1ec2aa4bdb8af6 0x356c3764dbb80f2 0x311c4434f998df2))) (q (q (w 0x16f27cec51d0d12 0x344e7708feb1a26 0x3e86684803b10f1 0x3e9645582c51e09) (w 0x13ac7dcc34f0e3d 0x83c10881bf096e 0x18fe31f8d5a9f7f 0x2bc75b4fc181c6)) (q (w 0x184c55582a69f9f 0x3f7e1218f0c9557 0x22160e488851719 0xe42390c51f0e41) (w 0x3f451d4fe180a6 0x149c02e8b0a9fcb 0xa246958a5c9617 0x166a7f6c1610b36)))) (q (q (q (w 0x158c52a4fef8996 0x3fce1dd85549fe3 0x1ddc48c829f0601 0x10c2180c6ad1016) (w 0xc7c1f54ff586c6 0x12ac35d4ff78646 0x2bc60f44ab8e4e 0xd8c08184348d77)) (q (w 0x1c9e1a4834486c7 0x28124c3c3b9130d 0x3ec4704a059fea 0x1db2470cd8704ae) (w 0x307e37686c90982 0x101440387bd0675 0x1b8419d4ff5880e 0x3fe61db89211372))) (q (q (w 0xe427fdc4071fed 0xcfc45a442b8856 0x3ffe4dc8aa69ffb 0x34aa70cce190b31) (w 0x1d7a800c15f11b2 0xb0c3075003974e 0x2e1e0568b868c1f 0x25ba4fec18513f9)) (q (w 0x5ec4fe40a18142 0x401616a899893fb 0x2e0a215c42b07d5 0x40143c04b839d0e) (w 0x401e36087790ef6 0x18aa804c3b11511 0x2952805c0f701f6 0x77450c500d87aa))))) (q (q (q (q (w 0xc8c00b8c16a01f 0x78c0bb5011864a 0x319e2a48c66a027 0x19a80ac0b312dd) (w 0x15f43ae501789fe 0x1afc5ff875ea033 0x1f9a80dc7650eba 0x407640d87d51ab6)) (q (w 0x1dda673cce70fcd 0x1d2a80fc7490b06 0x3ab637387911d5a 0xfc22c7c58f0e01) (w 0x1f7a810c021003a 0x18640e4882d10e2 0x1b4a5dfc305177e 0xb2c36486cb1ab6))) (q (q (w 0x178445589050552 0x39f2811ce7b0c22 0x3a3438a50258bc2 0x2dc31180190e22) (w 0x245c18250278122 0x1082814c82d0c32 0xa4c420502b81c6 0x27ec815502d812e)) (q (w 0x2ba450d902f907a 0x13141f580910756 0x14645e18349188e 0x40ba818c43b1d0e) (w 0x28fa819c0910756 0x160c3c85035853e 0x40841a250378e96 0x40e605a887907e2)))) (q (q (q (w 0x40ee3a985830fb9 0x1bc2768c0e31da1 0x1fbc3538e8b0e66 0x3acc3e147338eaa) (w 0x202a81ec6ed0f9a 0x1f5a81fc75d0b06 0x22bc4cc504192ee 0x3a2c37882c514fe)) (q (w 0x1e2c3f887d70fde 0x41163218aaaa087 0xe7441050478122 0x412e7bf87f6a093) (w 0x40a673d90290271 0x41361a98e9d1741 0x413e06c82cb1741 0x406440c505186a6))) (q (q (w 0x414e76886f0a033 0x1e1c16286871ef1 0x41565cd8c708d0f 0x1e243c98f090dcd) (w 0x192431088a512ba 0x338282bc48f0ca2 0x3c2437d5059a0aa 0x2cc60a4f098fc2)) (q (w 0x41761178512a0b7 0x1b0480388af13c9 0x1dc2457c7810ef2 0x15f4463505f873a) (w 0x19143108b8ca0c3 0x1b2452983ab149a 0x1f0c23d843b1a56 0x11ec7308a870f0e)))))) (q (q (q (q (q (w 0x20642bd880aa0c7 0x419e2908512a0cb 0x3c9452650698b7a 0x4142792cf0b0da6) (w 0x3c943c986c30392 0x1f7c78587889e4b 0x294c1d58f2520d7 0x363c28990630876)) (q (w 0x2e82792cd2b08f6 0x339c51a8353122e 0x3c9440d87e70f36 0x363c28990630876) (w 0x11ec73082a308f6 0x11ec5454f25950e 0x2448114f259e4a 0x190c52683ab07da))) (q (q (w 0x144c49f81c90c26 0x1b2416887cd1b1e 0x11ec3ea87c30dda 0x408e0e4904c85a3) (w 0x39ec49f88ad1cf9 0x21c449f86b8915b 0x19142f485cf000a 0x3a7452983ab0842)) (q (w 0x144c21d8d2b0546 0x16792847b1b1e 0x1bbc3ef88ad0d95 0x11ec6c78513000a) (w 0x17a45fa40059e4a 0x10ec40d8d5b0c8a 0xb4400287e719ce 0x11ec5458f250876)))) (q (q (q (w 0x1e1c0718f1c800b 0x1f543e186ed0f9a 0x3b4437342d18a26 0x2efa456c3531e16) (w 0x1be43c980e3058a 0xb442c7906b115a 0x148424d851302c2 0x11ec151843b2062)) (q (w 0x3afc04b883085a3 0x20c62548da28b1f 0xb42456c8c11481 0x1423d8f251516) (w 0x99e76a8266800b 0xb46197833108d9 0x1f14295853f04cd 0x1f0c3ce87c7000a))) (q (q (w 0x1e1c2448d8f0a26 0x155c79085a49183 0xb142fd8cf8977f 0x13744f3841e97eb) (w 0x18341a981c91e1a 0x99a4f3c691114a 0x129c4f387ef0f5e 0x186430d88cf0b4a)) (q (w 0x99e162853f12ba 0x144c460800517e9 0x99a253c4891b1e 0x129c66042678a56) (w 0x16f2253c8c1000a 0x129c28e88c18912 0x39b41cf8e9a894f 0x54c4878dc5113e))))) (q (q (q (q (w 0x129e0028471094e 0x33f25fac5831025 0x129e2538cf9800a 0x368e7d2861b12b9) (w 0x186430d860d1159 0x38c75fc95d115b 0xb1421d8ded1da3 0x332276ac005094e)) (q (w 0x349276aced5000a 0x356a76aced5000a 0x1fbc47d8e8d208e 0x2d046c04f1d81c6) (w 0x144c2978c8e9b03 0x11b46c087250a42 0x1bc4574866b0d7a 0x3c8676a84a7000a))) (q (q (w 0x3caa767cecf1ab5 0x7a411f4f258a62 0x1f1431f87eea063 0x144a826c0e30876) (w 0x1d4281ec235207a 0x148428985830a5e 0xe7c3e5903d0e4a 0x19ac35e846d209a)) (q (w 0x3b5425380051e42 0x3c861bf8a92894f 0x144c795812311f9 0x3e3411f84710a62) (w 0x1c92826c0051daa 0x3a6c831c37916be 0x166c1ea84c708da 0x129c28e85991682)))) (q (q (q (w 0x39b2253d04d000a 0x166c28984c705da 0x1f2c63c85311682 0x11c482684a7073e) (w 0x381a253c0051daa 0x139c11c82371682 0x31e628e837f0e4a 0x227c4878bdd1d35)) (q (w 0x2403a8f7c97bb 0x3df62c187529dab 0x33e400284a71a49 0x129e1ea8598800b) (w 0x34ac81c897d0689 0x3e9a4bec0b507e2 0x5340a4902101ce 0x11ec05a897d02aa))) (q (q (w 0xa9c5c585a499f3 0x1e642bd87909717 0x41ae1ce8542a09b 0x2fae1a2811b17d5) (w 0x32024b9c39d12e5 0x1fd2640c9810af6 0x32064c08c811ed2 0xfb2836c39d0fad)) (q (w 0x1084787c3ab1e1e 0x1a3c34285e9114a 0x1c6c3d587f909ea 0x38c456879101c6) (w 0x8fc5bc8cf91b06 0x203423d82a30876 0x1e4227ac0050af6 0x13d62bd84f5058a))))))) (q (q (q (q (q (q (w 0x10ec6c1c2c51da1 0x8fc5bc8cf90dfe 0xa8c23d84f50f32 0x15ec5ed87ec89eb) (w 0x1427a882b0546 0x64c2548d9289eb 0x13d423d903097b7 0x33dc2bd8f9489eb)) (q (w 0x126a27ac4f51d4e 0x13d450d4cf782c6 0x33e62448f0289eb 0x22540924ed18cf6) (w 0x317a092c4890aca 0x155c2cc4895858a 0x25f2781c5a518bf 0x1b0a837c47b1cc2))) (q (q (w 0x18844528a4d12ba 0x155c2d2868f0d0a 0x34ac54485990756 0x19ec67c84f50876) (w 0xb1481b4cf989ea 0x2e1c8378cf920e3 0x362267cc47b0546 0x3c3c815506f88f6)) (q (w 0x1a3c34285e9114a 0x1662787c5570b4a 0x34ac74e8a89156e 0x2efc2cc4ab78876) (w 0x40cc6ba4bbf8876 0x1652819c47b188e 0x2efc37390331e1e 0x11ec21d8ab71786)))) (q (q (q (w 0x2efe67c84f50cf6 0x10fe279843f1ab5 0x1b9a787c091205d 0x2f0c83783ab1576) (w 0x2efc16282cb0d86 0x13d421d867b19f2 0x40e45f583f0977f 0x52a5f5c489016a)) (q (w 0x1494244812503ee 0x3232092c545158e 0x1694347862112ba 0x142cc843b0aae) (w 0x41c40a5cbbf09ea 0x2efc168847117d6 0x1e1c6c186ec958f 0x22540a54cf98876))) (q (q (w 0x145df8ac719f2 0x13b244aca870297 0x3441a9903f024a 0x2294210841f18c2) (w 0x15141d582a30876 0x169415e830e824b 0xdfc1c081250d0a 0x294c2ab846d1386)) (q (w 0x54c2cc84a717d6 0x2e1c44a847105a2 0x19ec002843b0912 0x153a092c4f50296) (w 0x191424e85cf10ca 0x38c1a98d5b0cc2 0x219669686fa8cc3 0x1afa44ac1611111))))) (q (q (q (q (w 0x1a4c7f68ac7812e 0xeac6b786b9205e 0x126c52982cb02c6 0xa8c21d8d2b156e) (w 0x52c52a847b024a 0x11ec7a4800509ea 0x272418941258296 0x140928d048297)) (q (w 0x4940028d26824b 0x8fa002c00514e6 0x4961518883016a 0x4941ef83bb0979) (w 0x49620382a30b7a 0xb140928e9d1d7d 0x10ec50d8407209a 0x4960028407092a))) (q (q (w 0x37fc25ece89100d 0x4960028407024a 0x13d61dd81e904b9 0x1420390310249) (w 0x272682c9042824b 0x1bfc516cfa51459 0x39923ccc7990fea 0x1f1255bc78907ea)) (q (w 0x26c43f846878d0e 0x2efe67087d69363 0x1bb267cd0551845 0x7942754a2d945a) (w 0x24d4151858a9a5b 0x173c7ef458b8f32 0x155c32885130a9e 0xb14576848f1b1e)))) (q (q (q (w 0x1e1c3e686870f33 0x22a478646878f8a 0x153c1d58243083e 0x1a142d285570a9a) (w 0x1fbc162835313ce 0x2d1c7e548a98f16 0xd4c2c1874b016a 0x22a413387930f22)) (q (w 0x19ac3438d8f0a26 0xfd421d8b3e84cf 0x1a1c1338cf8926b 0x141fa81250cd6) (w 0x1e645df42678876 0x99c3c487d70fbe 0x4941fa843b0d0e 0x1e1a133c66b000a))) (q (q (w 0x1a1e3e287c3145a 0x1a1c82b88a920d1 0x1f7a454c43b07ea 0x22a43c487d70f32) (w 0x19ac13386871392 0x1409283f50876 0x1f1459f878684cf 0x24042a5886e8f33)) (q (w 0x2d4068814f1836 0x160c4ae8755115a 0x13b22a5c2c50fda 0x35f4289854b1dae) (w 0x152e21d878b058a 0x532437c51d0505 0x22a605a88790236 0x152c49a8a8b18e1)))))) (q (q (q (q (q (w 0x99c21d83f50f32 0x494236837f06f2 0x1f5a133c005079e 0x10ec1338789167e) (w 0x99e002812507ea 0x1f5c3c58d830de1 0x3c7c328454b8876 0x22b67de87888f33)) (q (w 0x123c32885e9126a 0x10ec133854b126b 0x99e002812507ea 0x414c0a98bdd1845) (w 0x1f143f783530876 0x3a922a5c4710fae 0x227c4878f251d26 0x54c6e2897713cf))) (q (q (w 0xc3481e8976945b 0x192c2e78f05057a 0x10ec376848f0ca2 0xe746324b3f87ea) (w 0x28b41cf8b3e97bb 0x3382516c54b08e2 0x279e0a98dc513ce 0x144c2c1852f0789)) (q (w 0x17a46708d8f0fba 0x279c377848f0ca2 0x10ec2a58a2d0f86 0x49423883f50546) (w 0x1f12133c267000a 0x3f9c0928267186a 0x35ac703412584ce 0x99e0ae8a791196)))) (q (q (q (w 0xc133858b1435 0xfd421d841b150a 0xb441ed84710912 0x141e781250922) (w 0x19ac2c9854c84cf 0x272434343c58a6a 0x1f1459f87c28a97 0x1a1e78488148b17)) (q (w 0x162a465c3530c79 0xdfc1e2854b1a06 0x16ec1ed83cf08da 0x1224133843b07ea) (w 0xf1600281250922 0x1f5c3c585910de1 0x12241fa843b126a 0x2ccc1e284eb037e))) (q (q (w 0x16ec16883db1242 0x494248846d06fe 0x1f5a2a5c005079e 0x1734326848f0432) (w 0x8d4289820f0c02 0x8661fa843b10de 0x31bc1478fb30515 0x13ac0df854b0432)) (q (w 0xdfc13383c509ce 0x2484168846d1666 0xf6c248848907c2 0x141e781250b76) (w 0x142038a08824b 0x229c53f4005824a 0x4940028cfc8433 0xfb405a8c16800b))))) (q (q (q (q (w 0xc044084125970e 0x25a4161895684cf 0x144c133857b0db2 0x1b62133d04d0546) (w 0x246416183018af6 0x8fc1518aab078b 0x1084321810b0a97 0x3e9c47880d11436)) (q (w 0x2d41f885bd0682 0x4941d5823f04ce 0x370c5c382a30cd6 0x119c17b88b50876) (w 0x286a085c0050546 0x2ba473d90651d9e 0x119c21d810b1d4e 0xc4480c410b800a))) (q (q (w 0x99e452867d1df6 0xfc2188c961060d 0x40e405a810d0192 0x18d41f840c9847e) (w 0x8fc83280b506a6 0xeac7538a1b0876 0x2e82092c66b024a 0x72406c858b8586)) (q (w 0x16463f786cd1d16 0x1e4a092c2a30249 0xb0c78e467d9d66 0x21be3c586cd0de2) (w 0xfb460b80750aa9 0x2ba47e09064914f 0x49449acea70876 0x1f12085c10b1a4a)))) (q (q (q (w 0x3434555412590de 0xb0c5db86a30152 0x1f4c36486ed118a 0x4941cf84890f0e) (w 0x122474e847b0876 0x19442ee83ee824b 0x38c50e848f0756 0x42c24489348bbb)) (q (w 0x1f0c23d8cfa90df 0x42e085886f126b 0x21be1d58f0f07e1 0x25ea2a5cab90a95) (w 0xeac2a580d90602 0x8fc82680b507da 0xd4477443018876 0x108421181150106))) (q (q (w 0x186430d88a50bb2 0x2464356829f0606 0xa8c2bd87f90da2 0x4540418ee88a97) (w 0x282c2f083510bb2 0xeac1f680910c22 0x1ad436c82c31576 0x20e29f854b100a)) (q (w 0x20a08ac2a30789 0x2aec1d583ed0152 0x8fc574904d1d4e 0x20e21d83011d3a) (w 0x14180c4671f19 0x11ec7c640838106 0x2752041c08306a3 0x1f5c23d87c31516))))))))) (q (q (q (q (q (q (q (q (w 0x2dba041c10b0106 0x2e1c06443c5865e 0x20c24683c50546 0x343c55d8ae88193) (w 0xf1452983ab0192 0x326041848d0876 0x12a4257825d0a9d 0x152e5f58add0326)) (q (w 0x11a405a8f9d1fd5 0x2e1c2a5823f0666 0x324041810b0546 0x2b944374333800a) (w 0x152e27f851d160e 0x1f922ecc0b71639 0x2b747f58ee10a96 0x3241998ae9097a))) (q (q (w 0x20c08580050876 0xcce27f8a928193 0x31fa2a5c48d078a 0x152c35acf690af6) (w 0x12340028f6d1d4e 0x3efc0f085128a97 0x17941a785ff09d6 0x213c41e8a0b106a)) (q (w 0x38c11f80910152 0x40ac15e9044900b 0x20141f783ab152e 0x13fc57280670bba) (w 0x1ad4071823f091a 0x122421d8ea715d2 0x16ec41884690676 0x20c064854b08d6)))) (q (q (q (w 0x20c68780050216 0x1f1433086f08107 0x14b2064c7ef0fae 0x2364041410b8b96) (w 0x13d42a74083800a 0x22d40c984a91242 0x13d64bb88fa88d3 0x172e0cf809710cd)) (q (w 0xcea2eed0310105 0x117c2318469095e 0x23147c288d688d3 0x410447d90191df6) (w 0x1ad683588c48cc3 0x1c94237866b0d79 0x201623d85bb046a 0x219e1e285ab136d))) (q (q (w 0x144c433852f0191 0x12242dd843b100a 0x32623d80051eda 0x322402ce9d054d) (w 0xf140028f6d0666 0x39f47cc40c988f6 0x194432485e9114a 0x399c497828a8667)) (q (w 0x2ba2433c0a91f22 0x219c7c68eb50c6e 0x8fc0648f6d0876 0x1224002847b0106) (w 0x2647c640c98bba 0xbfc06485130c6f 0x177423d8083047e 0x36b46ec8ca68193))))) (q (q (q (q (w 0xbc452882351b3a 0x11ec17f863690df 0x16ec11f886f0a26 0x142ee80830192) (w 0x23642ee847b1902 0x101445a4083800a 0xcce199848e8193 0x19222c8c5910f15)) (q (w 0x99e462848f04ce 0x3a9c2eec353168d 0xcca31bd0651106 0x99c05486371d3a) (w 0x106c1fa843b0b22 0x363c28983cf078a 0x1404182f70192 0xf1479042678546))) (q (q (w 0x1b2c1618ab68667 0xccc13387890fae 0xa8c17b80c908de 0x99e0028083079e) (w 0x306a180c0050602 0x22a48328ea70bba 0xcce1fa843b016a 0x10ec2c8ceb1091d)) (q (w 0xc0411f833307ea 0x2772180c2670106 0x286a199c51d1062 0x99c23583330602) (w 0x322133c083000a 0x193455542f785ee 0xe747534301891e 0x99c64045dd9d76)))) (q (q (q (w 0x20c151800505ee 0x20c675986f08c6f 0x18dc23382671845 0x99c4bb4637800a) (w 0x152c7c642678c6e 0x99c0418491024a 0x3e32092c267126a 0x12241fa843b0b22)) (q (w 0x164604182670922 0x1e243eb8a0d0d49 0x11ac20185910fca 0xf6c2488921024a) (w 0xfd4002843b04ce 0x101423441258106 0x20c1518f8d08f6 0x492133c005024a))) (q (q (w 0x8d41414469a062 0x49423485bb0006 0x20c1e783c50836 0x1982248c267091a) (w 0x40c4244800310ce 0x11bc20d83370922 0x20c1e78005078a 0x106e133848d024a)) (q (w 0x8d42898099047d 0xbfc23485bb126e 0xbc446a8add04ce 0x20c20d8005024a) (w 0xd4c071867288d3 0x41947538ae90c92 0x1ad40f484891d6a 0xbc446a840308d2)))))) (q (q (q (q (q (w 0x20c21d841b08d6 0x4961338005024a 0x106e092854b04cd 0x106c23583331901) (w 0x14133848d024a 0x1082092ca1b0106 0x173c74e88051496 0x99e32488a50ca2)) (q (w 0x1e22199c0d904c5 0x39bc670441b91ca 0x364131895288d3 0x158420386cd0f16) (w 0x23943614263857a 0x98c24786490666 0x98e15e856107ea 0x98c73789771f99))) (q (q (w 0xfd420d4263880e 0x176c13187d7057a 0x10ec0028561079e 0x11a40418125080e) (w 0x176c13187c30fae 0x158420383cf0876 0x98e0418125000a 0xaf417888e50f1d)) (q (w 0x98c56e87eb11aa 0xfd409284070816 0x1621d80050106 0x1e1445582c3054d) (w 0x24450a830f0bc2 0x11ec7fb88f5092a 0x11d423786470b5e 0x34009832b065a)))) (q (q (q (w 0x1bac0718243002e 0x3fea041c7a31ba6 0xcb4763846d08f6 0xfd410c41258656) (w 0xc7c191902707de 0x374c37580170026 0x1e8c3d883530f4e 0x2a042dd84e70f3e)) (q (w 0x4942d5856108ce 0x40442aa854d0106 0xc8c18f832d0642 0xa8c00283250652) (w 0x2b1c34940058876 0x287c12b8a588107 0x1484199c23f04c7 0xdfc19b866b136e))) (q (q (w 0x34ac20dc4751076 0xf2c5294469800a 0x11c423d8d2b08d2 0x11a41e7841a88d3) (w 0x232a20dcd2b000a 0xeac3488a85093a 0xb5480385d10d0a 0x1e0436087670ef6)) (q (w 0x39e2234c76d0ef2 0x1b6c40d8701141e 0x284c13144918faa 0x11ec335823f0b7a) (w 0x1420d846908e2 0xf2c54a441b8876 0x11ec695841b08d3 0x11ec234441b88e2))))) (q (q (q (q (w 0x152e002883a88d3 0x2ac22c8cad9047d 0x108415086450122 0x98c27289d701a2) (w 0x10ec2c8823f0b7a 0xdfc1bc88f708f6 0x294c1d5847108ea 0x11a42a5847b092a)) (q (w 0x2c5469584710836 0xf7c145459188e2 0x95c52c85510b9f 0x152c47b8591047e) (w 0x11a423a837f06f2 0x286c69584710836 0x16467a68ad48837 0x11ec20d802b047d))) (q (q (w 0x3545a4402b88e2 0x22943428f028837 0x1d9c1a982d5083e 0x1db43bc87810d82) (w 0x2d4c81f45d18ede 0x190419e889d18c2 0x34409e842107e2 0x11ec2cc85491e6a)) (q (w 0x19ac5f483ab080e 0x191e5fa87648c6f 0x227409d8d6d0711 0x107c32286410bd2) (w 0x323c630903f06a6 0xeac203849b0c6e 0x18de81d847b1512 0x3cd4150813d02c9)))) (q (q (q (w 0x2fa431b82571bde 0x19ac54483ab0ba2 0x10ec00284070936 0x34ac238847b0056) (w 0x1b9476287e88ba3 0x18de3b787810d82 0x19862cd84c71b99 0x19ce3648ad50dd9)) (q (w 0xd4c3698ad50df1 0x822339c41f0ce6 0x84c65c81bf05b2 0x1b8c29e819f098e) (w 0x4ea109cd810dee 0x17a41098bf90106 0x124433986450c06 0x1a92041c66b17d2))) (q (q (w 0x1f743a986ef1d5e 0x127c31b86610106 0x17446c78a8702c6 0xdfc1c08a890756) (w 0x10ec80484750936 0x101c23d8d2b000a 0x1b92041c02b08e2 0x84e3b68767115e)) (q (w 0xe0605a88e10e05 0x168463284f3207d 0x1a1467786470923 0x10841f888a5068a) (w 0x316479a80d1027a 0x13342cd45d188f6 0xfc15a82fd0312 0x17441098f35020e))))))) (q (q (q (q (q (q (w 0xeac20385990aae 0x159423d8a2f1512 0xeec20385990a92 0x1421d8d271512) (w 0x20c238802b1a56 0x229434284908427 0x40ec53986730923 0x155c2a483ab1fda)) (q (w 0x84c54385991512 0x34ac21d80830936 0x11c4015840708f6 0x84e06a82be8107) (w 0x11c423d8a8b0105 0x1afc2c186d08ba3 0x1ad681b8c630ce7 0x11c423d8ad912f9))) (q (q (w 0x67c45d8aa08f1f 0x1e6c40987650d6e 0x127c0ac878f0d6a 0x3cd20cfcd2b08e2) (w 0x1e0235ac1e3020e 0x1ad4360876712be 0x6fc002843b033e 0x17a45fc8c8e833f)) (q (w 0x349c33985a50d1e 0x1b6c10987008d6b 0xadc15e86b50fce 0x3fb431b81e3020e) (w 0x6fc24f819f150e 0x151427384ed0a4a 0x16642ab85650a92 0x11d424d837f0ba2)))) (q (q (q (w 0x11a41d583bb1386 0x101c33d80831512 0x34ac238847b0056 0x34ba015c0050876) (w 0x2c345cc40839d9a 0x84e23d8d8e833f 0x11a6002876d19ae 0xfb41f883ab0c69)) (q (w 0x174605b8472893f 0x2d4401f80ed02ed 0xb445f746359c5e 0x84c23683370a42) (w 0xcca109c66b0d7a 0x14109883b0cd6 0x30ba109c66b0d7a 0x2c00a801100c2))) (q (q (w 0xcdc3928233045e 0x2fa423d848908da 0x1af429084691b1e 0x2f0a234c2130cd6) (w 0x33343ba8407164e 0x1ad6109802b000a 0x2d445ef8e1b056d 0x324c2ca812302be)) (q (w 0x2f0c73084c50936 0x11ec23284070cf6 0x1e3e1cf8c6a88cb 0x1af423287b198c2) (w 0x84c35a802b0cd6 0x173c6aa8b5888cb 0x1ad4232825713f2 0x84e335821308d2))))) (q (q (q (q (w 0x5ea232c4090935 0xf9c239446981da 0x1db482f877a8d6b 0x20161a98f5e8fd3) (w 0x1f543e68e4309b1 0x3b40bb82b490cf 0x67e586819f10ea 0x1d443518aef1541)) (q (w 0x11a2437c7c50f0e 0x20141c4446981e2 0x220e4d887f6900b 0x1ac2451c8a31331) (w 0xe743af86fb1102 0x95c2e789f89153 0x107c6748640915f 0x1dfc3bb835309e6))) (q (q (w 0x1db43bc87810ef6 0x38cc11f48bb8876 0x2a141d588bb033e 0xac109866b0d7a) (w 0x287c11f48e1800a 0x24d63358625125f 0x22ec49a88e10665 0x19ac35e8a850756)) (q (w 0xcce50d80050426 0x22943428c5f0b41 0x2f0c83783ab083e 0x13cc3f4843b080e) (w 0x1de43c0877b06a6 0x108245dc7750eda 0x152415b80d10922 0x29141d585990aae)))) (q (q (q (w 0x48c444419f833e 0x101c33d843b033e 0x11ec517864708f6 0x84c19980051176) (w 0x7740bb419f8056 0x14a408e89d70923 0x176412c85bd0c6a 0x2f0c0cf88e18cd6)) (q (w 0x22ec23d84070cf6 0xac10980050666 0x3df20cfc2131a0a 0x11ec2038bc311c2) (w 0x1dbc3ed82130fba 0xac1998005033e 0x84c3f087c320da 0x149446d419f833e))) (q (q (w 0xde447b4213833e 0x3b2c11f433386fe 0xccc23683cb07aa 0x84e2a5819f0426) (w 0x29aa3edca8b033d 0x2f0c5bc85d908d2 0x95c5ed82631bfe 0xac23d8461047e)) (q (w 0x294a230c2130a96 0x364a45dc3cb079e 0xadc15d82df09ca 0xcdc19c846c91c3) (w 0x78c42782a0866f 0x47471748f789d6 0xde447b88e109ca 0x22ec236826306fe)))))) (q (q (q (q (q (w 0x95c0cf82d10056 0xf2c1ea8eca84c7 0x23861f3828a87ab 0xf5452c8ecb04c6) (w 0x84c230823f04ae 0x1480f42138a96 0x11862038ed084c7 0xadc2728c671a5d)) (q (w 0x46c0af82b917be 0x11ec2de84070246 0x101c33d847b1112 0x67c109826308c2) (w 0x2c9c65249358056 0xac33d8bc30eda 0x24de0028213080e 0x4744eb8a2502ed))) (q (q (w 0x2de42ec89370c6a 0x101c33d8bc3126a 0x84c0cf802b08f6 0x294c2a28598926b) (w 0x67c5458c6e926f 0x2c942534953926a 0x257e19b833308da 0xafc16f82511085)) (q (w 0x14d464784c71c0e 0x139c2758f47037e 0x129c236837f06f2 0x3d1c1bf823a85bf) (w 0xb7c2dd8b33164a 0xb44015895f0a26 0x16ec244901f066e 0x67c109893512a6)))) (q (q (q (w 0x8ee49a8c6f000a 0x243a16fc37918f1 0x11b22aec55d0236 0xb7e16f8843894e) (w 0xdfc5aa82391ec9 0xb7c59283db0506 0x31bc2dd83370aba 0xac4a9823b04c6)) (q (w 0x8ee0cf89350426 0x210c131c51d20c5 0x145a08d55193e 0x139c2638e0685bf) (w 0xdfc131853514fa 0xb7c5998b2507b6 0xb44109851d0fb6 0x24d411d8337033e))) (q (q (w 0x24d40028771139e 0x1474700872485bf 0x404c27643338666 0xa8449b8b79016e) (w 0x38bc08e89d6866f 0x16f419b88af09ca 0xde41bf82d10056 0x24d411d83d508da)) (q (w 0x20a2015c19f0426 0x16ec2758e33103e 0xdfc1bc83330056 0x24d416f83d508da) (w 0x3152015c23b033e 0x1dd4064874911b2 0x1db45458ca4823b 0x1408e802a833f))))) (q (q (q (q (w 0x476002876d19ae 0x84e3618f830f25 0x199211dc13b0dc5 0x356437c42d18bd2) (w 0xde41bf84e685bf 0x2362199c56708de 0xf3c2534337880e 0x1c742638e8488db)) (q (w 0x21ba2aec66b11fe 0x15842cc83f51a06 0x176c17082e50aba 0x47421d893108da) (w 0xac11f83370ac2 0x11b420788d888db 0x8fa236c02b047e 0x31c22aec02b066e))) (q (q (w 0xfd44378c2311ca 0x103c21d8a8b057a 0xf1445d85db0b32 0xac2b0846d0aba) (w 0x14747b3455d847e 0x1f6e1ed888c8ccb 0xde427582ad0b32 0x15842ed846f0b62)) (q (w 0x157471e847b0b76 0x8fc2b0811d08da 0x2c9446c446d8056 0xb7474a88d506fe) (w 0x8fc2b0811d08da 0x119c682446d8056 0x11ac5928595098a 0xb9c46a8add0ac2)))) (q (q (q (w 0xac08e823f08da 0x38bc2ec8bb0823b 0x189445a80c916a2 0x11b612c8a1f095e) (w 0x152c08e802b0cd6 0xfc71988c88abb 0x287c3128b511c5e 0x16c62de8c4904b2)) (q (w 0x20a65a8803f1c5d 0x287c67786251192 0x16f412b866b0a52 0x4742a5855d0b62) (w 0xeec04e8c1c8b63 0x15742d8800914e2 0x20a4083409d823a 0x96450f862516a2))) (q (q (w 0x152c04e84890cd6 0x38cc31a409d823a 0x152c04e810785ce 0x67c04ec11d0056) (w 0x11ec666419f800a 0x4da0cfc005033e 0x1e1c376854b9072 0x20b409d8ae88abb)) (q (w 0x41342d8c3050c32 0xa8415e83810122 0x3247178b790bb2 0x236c25484e5116a) (w 0x67c04e802b08da 0x3cfc4144381823a 0x3fac464878b0de2 0x29c41508091016e)))))))) (q (q (q (q (q (q (w 0x95c1c08def15b2 0x4740cf809d1516 0xdfc1bc88f68703 0x4741ea833308de) (w 0xcce23d85bb0056 0x2740cf8381020e 0x335a083c11d0056 0x19ac12c438188f6)) (q (w 0x16f454588d287ab 0x11b612b8e8f03be 0xccc31a80b70a2d 0xb7404e8b4308da) (w 0x4740158107033e 0xeac78c8a68813b 0x158421d866b0a9a 0x1db43b7877906a6))) (q (q (w 0xac04e83370ee2 0xbdc46c4107800a 0xaf479d8598833f 0x1dc41e288bb0bb6) (w 0x1d9c2b0843b033e 0x67e015809d000a 0x2c944f68b41193d 0x15842358eff15ba)) (q (w 0xe040cf42f78eea 0x143b6810705ee 0x2362083c02b013a 0x158412b8ecb0b9e) (w 0x213c43f866a833f 0x327c6db82310e7a 0x14bc17582ef0a26 0x2c943b8837f1a2e)))) (q (q (q (w 0x41c73785990192 0x2742b0819f0eea 0xae002802b023a 0x4c00b89f920c1) (w 0x1ef41928323001a 0x1dac092854d0ac2 0x1401583250646 0x294c45d8d5e800b)) (q (w 0x1604411402b800a 0x15e43b1409d8afa 0x5da04ec09d0ec2 0x41e1488cef015e) (w 0x4762dd89470fd9 0x178446784871ef1 0x4962688bf91f0a 0x95c4fc8b670575))) (q (q (w 0x14e4092419f8b76 0x1b5c37e87f30b76 0x24ec08e857f0fc6 0x19ac0cf8205057a) (w 0x32cc17182e509a2 0x2714015411d8b76 0x101c5528b27024b 0x67e3dc880308f6)) (q (w 0xcec17bc32519c9 0x230c53685610a16 0xe061278cc68667 0x38c2236c445209d) (w 0x724236446f804e 0x140c54844e586a6 0x189648289e48afb 0x1dda31ac5630b31))))) (q (q (q (q (w 0x1b923bac6d10596 0x1bb437786f92046 0x1de47c186c09047 0x36aa41cc76f0eda) (w 0x210e6e68a5b04da 0x125a437c8bd1329 0x249c376488d938a 0x6b600f81ac915f)) (q (w 0x166452d82711b55 0x230e2498598917b 0x232665f8be3044d 0x3a7a469cf59092d) (w 0x1c9246ac137107a 0x125c23a802b0a3e 0x3a5a015c47b1fee 0x37e43f148f784f6))) (q (q (w 0xe7c3f9490f8886 0x24de09686d6926b 0x18124a3c3f90c59 0x181620387b908f6) (w 0x2d41f683cb15ad 0x16461d5859092a7 0x5946aa86611179 0x108c1a7839500aa)) (q (w 0x4dc31485e1120a 0xfb404880af0152 0x254c37e80d50b22 0x10ec4e286d70fc6) (w 0x126c5e2851f108a 0x2094593819f154a 0x200c23d84070c0a 0x67e47b87610f72)))) (q (q (q (w 0x13341e6818b1ec1 0x26741f6868d1116 0x59402f80a9001e 0x164623e84072042) (w 0x13340dd88d30619 0x2a92302c59b08fa 0xcc45b4857508a2 0x16442cc8ec90c0a)) (q (w 0x23dc3b08903080e 0x22d470c4575833e 0x2da22c8c7b91006 0x2a942c8833f0856) (w 0x67c2ba840708fa 0x2f142298b688857 0x11f43dc8803154a 0x101c24d842b080e))) (q (q (w 0xb54447442b88fa 0x10ac0cf8e048aeb 0x18166b885988857 0x2a942c8899d1c05) (w 0x67c40e8407016a 0x252421588f70ec2 0x10ae2e68aaa833f 0x126a232c47b08c9)) (q (w 0x2c940d945918506 0x9361268e4e8367 0x1fca330c3c3132d 0x2074346c19f0752) (w 0xff4532863a917b 0x1fcc3db88010176 0x2e024a9c585033e 0x14b24afc487016e)))))) (q (q (q (q (q (w 0x6040f9897d938e 0xc142fb82970536 0x186433683a3060e 0x1e5c39187b71002) (w 0x1fcc47b87610a5e 0xbc2df45f7833e 0x4e41078093012a 0x17dc41688490276)) (q (w 0x1edc40089530d66 0x1fcc37e83f50e46 0xc9a2dfc949033e 0x131431d83cd1e86) (w 0x222c1fe859907da 0xfd405d80a90006 0x13145b243278b0a 0x32621fec59b0b32))) (q (q (w 0x171c412856d03da 0xa5c14d87a90b32 0x1c8c4008307060a 0xfc443e828e8bef) (w 0x20744a483f51aaa 0x23dc3b0820b0b7e 0x24405f88408c77 0x1bf429787970c76)) (q (w 0x252419386b30fe6 0x67c10585bf103a 0x20043db88f70ec2 0x38aa05fc8030f72) (w 0x1b5c3be80d1037e 0x2fe44388139041e 0x1d84401882d1092 0x17dc519463b91ee)))) (q (q (q (w 0x1f443f1863b0c32 0x1acc05f84870902 0x20744a48d55064e 0x82c29787970b7e) (w 0x1edc40087b91006 0x67c3f988f70ec2 0x326205fc6fd07ea 0xa6c3d443279ad2)) (q (w 0x1f440cf89348b7f 0x1e5c0f484870bef 0x3a0231dc8f70ec2 0xba4773828b1bde) (w 0x293a3e8c2350626 0x1f4419349358912 0x8d431d8e27061a 0x144c346881d0a42))) (q (q (w 0x23dc3b087970a5e 0x24d2193c19f0fe6 0x18ee02e8923016a 0x1e5e1f684010985) (w 0x29843cb848700c1 0x47440b4797801e 0x1d843dc84811e6e 0x9846c7819f11ee)) (q (w 0x128414587971596 0x18ec0d28c990352 0x23dc3b08521044e 0x154668411d8f72) (w 0x474057863b82ea 0x6a43dc819f0fe6 0x23dc3b08521044e 0x67c31d87f2823b))))) (q (q (q (q (w 0x148411381a90f72 0x47412688f70ec2 0xc0208ec8f70ec2 0x1b5c48d890f01a6) (w 0xfd45928725025a 0x9b4138826f0b32 0x1d843dc8803050e 0x1fcc193877d11ee)) (q (w 0xf846c74301833e 0x1c9448789368c77 0x209419d82c515da 0x9d42b682770ade) (w 0x166c2cc84c50aae 0x14843dc88030c76 0x67c3f983270efa 0x34c0408a148c77))) (q (q (w 0x1c9409686d7121e 0x9dc2b788250676 0x166426282750ada 0x24431d83f50b36) (w 0x21e437e83010516 0x77401a803f0efa 0x1fcc401824d02ea 0x6a429087b9033e)) (q (w 0x47410f88f70ec2 0x3b5424383ec8103 0x47404080688603 0x23dc3b08803034a) (w 0x2bc31440698a42 0x35e41478db30103 0x1d8429080690452 0x3044111406991ee)))) (q (w 0x264208ec1dd0206 0x1a60cf87f300d2 0x121c02a85271b5d 0x2c9452e859a8453) (w 0xe542e4835f16d2 0x1c29387b91006 0x1d842438055001e 0x56f91ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,123160269013145),(2,133605495619790),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(21,5111763975229277606760318311465116),(24,39881627086777164891029225775240962187),(38,37222846517228019213326998165016215700),(39,70730425570672415227732015),(43,999895335215251591),(50,113261375897743),(51,71939794188743398680805580),(52,1121529359934808178),(64,8929048373429621801074),(65,67103352927907751042203800),(66,16040878255),(67,824256592706240543),(68,71032730835103358228185226),(76,1004403328727646255),(77,1013412731167121555),(78,16644980918),(80,932333094467477639),(95,8928935763094683680815),(100,9335079445721964552386),(107,9335174031210683580598),(131,58639654561377445085495434),(132,981886983952629915),(133,176479200444520),(138,1116978473857425467),(139,4612122900030191558685),(140,869295344000442415),(142,542274261241364605049249054859),(146,564568668182836511250849530050),(153,626472924070831977511016300697),(159,4908892825985181278941840764264594),(165,1121515067424448672),(185,71335294326890695084089519),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,111234457600773039487164461),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,76171513983568989845381297),(204,581899224122280501407271682186),(205,2089335797133173826439968242941962),(206,1085498367852159149),(207,16242188402),(208,136354408104033),(209,70730425570687812551573551),(213,95668787273862),(214,100066833784975),(217,9187505481586006573237),(222,16242262122),(224,453131392454262399038860419101),(225,2170465435547780508135207559380998),(226,138553498501233),(227,75264044999740253321838752),(229,1360145915297783846),(230,777516413555760094553181634604),(231,10994736881380184383498),(242,837765199746654346),(243,1053944579064430763),(244,136354341593271),(245,1053944578930204810),(257,41875144472763757057525538908229812372),(265,579413972580698003049355411487),(266,564557484327561832542917460136),(267,1094496770007457994),(268,29319845736440269612998687),(276,113811198886027),(285,1288129559589732374),(286,98968060395688),(287,2031798),(291,75264044999740254328471712),(292,11289920813158069854226),(294,12282405011),(300,133605830877331),(302,837769598330101906),(303,73146911988722182323912850),(304,1089973376486105234),(305,1085496717645291693),(306,52174511276858908223245567086349860904),(307,7160294778276284340555670570369083),(309,63140865398124028221031242144504447042),(316,8412728729038447386818),(318,4612167939325604323375),(319,31339772764191),(321,8892402621749917139120),(322,35737819275295),(330,7158183480145871257746),(336,133603213631638),(351,25841342079002),(352,76171514087164425658622131),(355,1089973376687399081),(358,136355683876942),(360,2973983),(367,8634058098081557733406),(374,106114617548957),(377,1139544860908757149),(379,16376553667),(384,7969939305727450595475),(392,1441288232415461441),(403,16241279040),(409,76473745663681218024734920),(411,139104933011681),(418,113263121064070),(424,16644825184),(426,15033327712),(427,981883686357368922),(428,12175328519691929477130),(433,8191345281055344517259),(438,100617193595030),(439,981897982156300426),(440,70730351788228314701971594),(441,1053962173263995018),(448,8965941876972485673080),(453,9150593986187239162008),(456,113813011087502),(457,1076488417939357864),(460,1071972173928284295),(467,133057014923470),(470,4611951758295274070038),(478,8966117539901095518355),(479,1089990970819895442),(482,1008927827197239452),(484,73148203422951770642595974),(490,133606367748243),(491,16241918016),(507,16242180192),(510,75264524628593670587252930),(513,1026940025743884441),(518,133605361385670),(522,1013431975439237273),(524,15704416362),(525,10551947467966604615705),(531,9150422813660022513722),(532,65893393987040002270527634),(533,10589255339508490526746),(543,309520072839559989372977274906),(547,123323420671525002857349186),(548,14942425704640249831490),(549,133053390200890),(560,1121520015293800605),(562,15100805273),(564,1022419930287661190),(566,4612095886679368613917),(567,13356163207),(568,1135030266232520860),(569,1094477526070509718),(584,7158178969948368552070),(591,67103352657642289470496842),(592,1982691),(593,36271648864090106494255138),(594,33853944816845430664478764),(595,136904030486741),(597,76171477306280565729231048),(600,1657386792527913059),(606,2031845),(607,1032515441575152628214060523546),(608,11585118260681968443421),(609,75264524673627466696622253),(614,131957033337000),(615,136355079848104),(618,8458074324795364698291946002014234),(621,7342811698354348181614135569932316),(624,130305953980587),(626,37782879876059936313434141),(634,1117024664017289398),(635,1080970025119318176),(637,9003105611335123452051),(638,2515288693821595256373964144181282),(644,8781708637711677890730),(648,1139531665762648237),(649,1425454),(650,1135039063399415980),(651,9334921798841735151766),(652,76171219038350535756120285),(653,1135039063399170220),(663,106115153797167),(664,1135013221251162159),(673,136355549462640),(677,292766963208503318),(684,1067478468093370536),(685,9298240007917838819515),(686,62266763971489333069955094),(687,36272091640008663909163026),(691,139104530219221),(695,616567288431575558686759805042),(696,9150688575525389566132),(697,100617260769454),(698,562985689629827094),(699,1135043461982617780),(702,1085498367852232877),(707,579403091104474697486951505942),(709,227808473021317092718367973402),(710,4868357726708106529163214493966366),(711,2398346975798534291481),(712,596759038323855116732902801568),(724,9335151511563211866289),(728,1116979573369045014),(735,1012672734756945604285812719641),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,8080606261020361638022),(741,3800277003005015089177),(742,3514655),(743,119311173083314),(744,1094477526070509703),(745,1139541010403442861),(746,3449113),(747,72544183234950541930258463),(748,999917878022430855),(749,76473561110659443088392348),(750,136355549659233),(751,157787502772328),(755,16712106137),(756,3547423),(757,36271464338120168576663576),(758,783706608773414958),(759,1058448728514674830),(760,8412728729587196379296),(761,8191142586633432547467),(762,3186987),(763,16242032754),(765,481920898283561007),(767,3481903),(769,3547439),(770,1121515066753458342),(772,10589552563342484930620),(773,8191286716664982528139),(774,3383611),(775,3947895998188370501658),(776,10552519480646496935958),(778,11142887376095554420783),(779,80273610948675),(784,3547457),(785,711649014735487006),(786,126035128862778712060583965),(787,80273610948710),(788,1089951383434608754),(789,1080944184179867760),(790,1837523629186318402),(791,9187564044322335940742),(793,3383631),(794,136905506881749),(795,76170370253894177950154810),(796,5050773115146745698283047782572074),(798,13356005721448725102666),(799,3948017612972643049498),(801,3514715),(803,16912924796),(806,3514721),(807,1116972981198831736),(810,116009685147786),(811,134706416558269),(813,9335169527061702738093),(814,4169450608248966889514),(815,3416427),(816,4206308057702352912402),(818,1121528814206017705),(819,103366643630123),(820,85215305613343),(821,1917155),(824,1139544862318485724),(825,12215091228),(828,36272091640008665385680948),(829,16711983320),(830,70729244407042865610743839),(831,599234314308468964192217809034),(832,1292566082363998234),(833,1013431976446238923),(835,7018308004812538888719964559761467),(836,626472622171621151705660981442),(837,173177041051677),(838,16241279089),(840,3383659),(844,684627416971264024),(858,8966122038550773293222),(861,8191340770307414843526),(862,133605831188693),(867,12215058456),(871,1089970077414260857),(879,133605831123122),(880,1094495120471482569),(897,8191178609932020826246),(899,4503157976597392033060930657566774),(900,837749804301860922),(901,864771402066083904),(902,233653805088872),(903,1418702609883955260),(904,927821796849270862),(906,981864992377716826),(907,1032515439619671655611281924127),(908,1008886590141939808),(910,1026919683100868776),(911,355825057190371354),(912,74962293200714910062469318),(914,1085498366912733360),(915,128106930692230),(916,1135006073687965820),(918,5132066196407620016681475903127746),(919,139104932790453),(921,318541518243955759350364316440427875754043),(923,76473745596118427655225504),(924,9039913525041905909856),(925,596759038582136555363808903362),(926,1139547611231699095),(927,8633923006042299809964),(928,9298262528114126389383),(930,1135044011537268916),(931,131953543487662),(954,837755300987322429),(967,15033876559),(972,194072191443003),(980,123617277192009961460531234),(984,15034073270),(1005,9335174031209878200498),(1012,1080987069697179706),(1022,10552519497145681133599),(1026,100954161428872561898938438),(1028,15973752991),(1031,1982585),(1039,12550856851),(1041,38884340952089902412651269944693350430),(1044,1094478076094898315),(1045,1117024664017289336),(1046,3383583),(1047,21542199318),(1048,67705675551484468796022831),(1049,1071978770997797003),(1050,1117015863091576921),(1051,292766964282376230),(1052,579421832443623279609919258655),(1053,16644522042),(1054,1288079525166702614),(1055,783720354011013254),(1056,35737886253078),(1057,616567288468406004137051144360),(1058,130856380915847),(1059,8264979067335235330075),(1060,3383599),(1061,981886980193509403),(1062,2892063),(1063,124806851911818),(1064,16106963041),(1065,131951999328286),(1066,1058466873409683663),(1067,130857723322563),(1068,130855776403591),(1069,8781650092016101015691),(1070,68916594069877852527411339),(1071,1071978770997665931),(1072,71939720181063231424790694),(1073,100617059221639),(1074,8855491084563197567006),(1075,896344759624742151614636867626),(1076,131953878376506),(1077,131956429242426),(1078,76170591209462256254803999),(1079,8191340764260302307484),(1080,157236270161951),(1081,166033436925999),(1082,8965991420966902775942),(1083,14630723674),(1084,100615985512590),(1085,1441220604597854264),(1086,109413085282471),(1087,1062978716488294539),(1088,157233854013465),(1089,9298240005718076661856),(1090,32341164021669329054703642),(1091,139104396075240),(1092,75264044999740252650471581),(1093,16712007833),(1094,68917073752786560553124034),(1095,35738154688534),(1096,37783396492990289057349692),(1097,106113543643278),(1098,75264044999740252650741917),(1099,8191286710067912761498),(1100,1292601820317581404),(1101,2892097),(1102,3481935),(1103,132504104542368),(1104,3121473),(1105,4612194984015327404092),(1106,3383643),(1107,73450582469827917707165878),(1108,86447051359343370377633871),(1109,3416379),(1110,10552519500444350283835),(1111,7600770169993567715350),(1112,1134987379708313724),(1113,1085473625619144864),(1114,9335079445721964413122),(1115,1139531116141191322),(1116,8670987648569691291822),(1117,8191349781356504219842),(1118,16242311282),(1119,122060556427459),(1120,1949855),(1121,1121530462735163553),(1122,136353267761230),(1123,819735405792378934),(1124,72846562331399274070663338),(1125,109412398870107956041179215),(1126,9335079443522806939842),(1127,3416445),(1128,1121529912374952103),(1129,9187568543527138427069),(1130,10552375365460568563734),(1131,136351656951838),(1132,139104933011672),(1133,1949921),(1134,106115422896301),(1135,103366643826827),(1136,122609707966642),(1137,8043262357376545972255),(1138,436899747295928380),(1139,999919528296505491),(1140,58035191543467790280687646),(1141,972894080026771609),(1142,842260551895662682),(1143,16644964558),(1144,8191142586083341156491),(1145,8191196638075298168971),(1146,14899765398),(1147,1982519),(1148,932341340804694166),(1149,136354475720800),(1150,132504104698031),(1151,1139547611231699122),(1152,35738154819622),(1153,15101190319),(1154,3416411),(1155,1071978770997559371),(1156,9298028305192797995054),(1157,2744607),(1158,8781650092015765282955),(1160,1139543209829310624),(1161,71939277553793149131014278),(1162,990912328639307915),(1163,1134992872366907451),(1164,837755299443515453),(1166,1053958323832209555),(1167,8265123215508995563547),(1168,16309330130),(1170,932347939015483531),(1171,25841073643542),(1172,8892402600856444543126),(1173,8781519474430888452238),(1174,837756402579324955),(1175,1117026864315777211),(1176,2040037),(1177,102816619348115),(1180,3481969),(1181,1135030266030686301),(1182,1071985917487980717),(1183,94905289007684416478355482),(1184,35737886384166),(1185,130856783569091),(1186,4612208486566060326968),(1187,123314123386405014953541657),(1188,2031858),(1189,8781650092012610896007),(1190,292766965087748122),(1191,1085489569879777419),(1192,9187451394953929654332),(1194,175930249584669),(1195,35738154819626),(1196,562985691509022762),(1197,71939720181062681064751242),(1198,175930249584699),(1199,118761148833927),(1200,1116992773347090489),(1201,122058072916127),(1202,16912449657),(1203,9298244486775166017692),(1204,9150639005139001606187),(1205,8191345281055680061599),(1206,3121467),(1207,932333094467453063),(1208,1071985919098314891),(1209,131956428644431),(1210,1071985919098216587),(1211,16107815009),(1212,1139543212648317098),(1213,981870487519322139),(1214,1657461566566441068),(1215,626466576841461225469628711106),(1216,131956429406286),(1217,132505044336841),(1218,16242311265),(1219,999920078253678739),(1220,3481963),(1221,1071960626908471438),(1222,1071952929991499918),(1223,1139544860908855477),(1224,133057014022241),(1225,14966112346),(1226,122060489121946),(1229,999917878425231510),(1230,123708951306390),(1231,123709958037715),(1232,131954280882240),(1233,133605361270938),(1234,999912930287149198),(1235,8412670174545703395522),(1236,73148424801903303627858070),(1237,7084252354570109820987),(1238,122059884912775),(1239,8412715218238961189014),(1241,106115020226717),(1242,8302034752697594962123),(1244,1026944424662892738),(1245,16175055055),(1246,115462613680263),(1247,9187505493132019597506),(1248,7084387452663326171179),(1249,1026942225236975816),(1250,8412728729038447247554),(1253,8781650092015765151883),(1254,1085489569880162502),(1255,1080977172749623354),(1256,113812541137055),(1257,136904298971296),(1259,1094477526070542490),(1260,869297544030929050),(1261,8892402600856377434251),(1262,76473450479740094625972418),(1263,1121530462131003561),(1264,1094496769940324502),(1265,131953072922670),(1268,8966135555399117086874),(1269,129207314800838),(1270,136905573867689),(1271,562985691508891674),(1272,122059885191318),(1273,16308953235),(1274,3579078226246335963158),(1275,999919527894032538),(1276,1094498968359362743),(1277,2842911),(1278,623994324130717167960246534278),(1279,1292566082363932698),(1280,1121520017173266582),(1281,139104597278893),(1282,70730351792736862400528523),(1283,1441220604597829661),(1284,16913465468),(1288,21542199322),(1290,1288061931101593622),(1291,8228117154968917844127),(1292,7637771797866612899974),(1293,16644784218),(1294,3579082731499056414746),(1295,1099011914909311159),(1296,6715326495144419672203),(1297,810743601982406702),(1298,8966176068551893532811),(1299,97318457368710),(1300,139101174235293),(1301,16912449651),(1303,1080992568329224366),(1304,106115422724249),(1306,9298212957725321977899),(1307,1080962878159519856),(1308,15772401871),(1309,8191286701271417012363),(1310,4612172457769041363003),(1311,4612172457769041354808),(1312,1032515441575152628765896966170),(1313,194065882890262),(1314,122060287918215),(1315,1058467972115939526),(1316,1071978770998050951),(1318,12765561280206010277917),(1320,132504104698025),(1321,8191327261709099925698),(1322,16712106209),(1323,136904298971356),(1324,76171477324280667164786862),(1325,100617260744872),(1326,131957033336999),(1327,131956429144110),(1329,1121529913046130869),(1331,226505905635416),(1332,3579082731499056414794),(1334,1139547611231781084),(1335,8781713157805322133643),(1337,138554572914812),(1338,869298644481982494),(1339,1058469622188753101),(1341,1711502556964552764),(1342,1121529911972389045),(1343,12765561280205473407007),(1345,8670969634721743126733),(1346,9298276039463033012434),(1349,16175161566),(1350,10588723865274370416666),(1351,8191340772507713495179),(1353,9150670557828278419656),(1356,851278747542053002),(1357,123709823844559),(1358,1076448282543308939),(1359,27917541402),(1361,12282380423),(1362,16711950556),(1363,123709555335328),(1364,133602944999571),(1365,15791237168294584082458),(1366,1094496769939726471),(1367,999886538786586759),(1369,136904298946765),(1370,1878069771875614780),(1374,113261912268854),(1375,123159128227894),(1376,999912379256062099),(1377,563013731203162141),(1378,1139544860908806301),(1380,122060287819799),(1381,71938244396500788295458962),(1382,8191340757661420576902),(1383,15101296856),(1384,157234122448925),(1385,15772426447),(1386,12765709898993713274909),(1388,133603213631647),(1389,128657693171867),(1390,9335079443521531822237),(1391,8265123232005697019962),(1392,14020088509751939129436),(1393,8929224050653963911366),(1395,76472970648196653763477643),(1396,16644292638),(1397,7158160957197448724614),(1398,4612208489316651565116),(1400,9335124487214856773802),(1401,1094495119531548811),(1402,8670969634721742938251),(1403,5132029044302060292531397067882630),(1404,1139516821147566234),(1405,436899747295649814),(1406,3579082729848245280797),(1407,1135043461982617789),(1408,1585335794821431325),(1409,183632065585222),(1410,8929066404872709161106),(1411,9335137998014745559241),(1412,851282596369686674),(1413,7637740263871517638790),(1415,1058449279075721355),(1416,6369280803736230665563365718851643),(1417,15101296800),(1418,15101264032),(1419,133603213631654),(1420,3394610782210705539094),(1421,8412710713539151020189),(1423,1139544862318362829),(1424,16712106073),(1425,66800641758581733673123996),(1426,1121521666105114818),(1427,136905372664009),(1428,623997044361407767617895514280),(1429,9335124487215729164461),(1430,1089990971155439762),(1431,1139547611030003880),(1432,842273746773524627),(1433,1026942225639629000),(1434,1139539913106366621),(1435,123709958062173),(1436,136904298832075),(1437,76171514204273411079438536),(1438,8929237561452846022854),(1440,136905506881717),(1442,1094498968963309715),(1443,7784962898852928225354),(1444,1288059732078313497),(1445,1067475172176052429),(1446,76473745663674071132086466),(1447,9298280542513843830951),(1448,1094478076094898330),(1450,1121529911972421813),(1451,106115422879917),(1452,1094477526070575272),(1453,1058467972115964102),(1454,1139547611231813809),(1455,1071985917487882413),(1456,71939757254709658328088714),(1457,139104932790485),(1460,1121529362753642697),(1461,1135044011536818345),(1462,9298280542513910939817),(1464,1657461568445489260),(1465,15772377295),(1466,517249969341432040698140394104442390782018),(1467,1058467972115447947),(1468,1094496769738727571),(1469,1121529913046376658),(1470,136905506963669),(1471,8966117539350199099539),(1473,5111783787106347402130975541002434),(1474,4612122917624927969311),(1475,1094496769738530963),(1476,1099011913835520147),(1477,7708093149182888012823166202634266),(1478,175926223003677),(1479,15973703887),(1480,1949903),(1481,131956429209654),(1482,626472622208523650349258932396),(1483,1094493470600011923),(1485,4612122917624928018491),(1486,71939794188743396533059756),(1487,58639839069354977142194310),(1488,27808651491857247890653210),(1489,131953609793590),(1490,123708346933398),(1491,113261912399926),(1492,123157516771382),(1493,563003285641371677),(1494,1026919682631098536),(1495,1058448728716075162),(1497,14020088505352482938909),(1498,1058448728715903115),(1499,4464548965583463874585),(1500,5132051337498636936644635561001099),(1501,35738154688538),(1502,123615100291544634567647238),(1503,1080987070501699663),(1504,122407096840658888262115334),(1505,8412728729037172129949),(1506,68917073752784910211891357),(1507,1441187618846318617),(1508,102816485294234),(1509,819754099772031030),(1510,1139531114798727325),(1511,1080970026058948782),(1512,133605831155925),(1513,8892402596458196713614),(1514,950361788171845811),(1515,139102986346675),(1516,6899902026121131114550),(1518,131953609941071),(1519,1094478076094660755),(1520,139102986313901),(1522,1071985919098724522),(1523,601707171482019217629267410998),(1524,1121529913046163637),(1526,103366643761299),(1528,29058523178),(1529,66498447071048940483936394),(1531,589326561720601409641400811574),(1532,157236269932573),(1533,999912930018713742),(1534,131956429013022),(1535,309519165923766777377276010522),(1536,626466576841461225469494444186),(1537,13087326310),(1538,8191327255111224582282),(1539,1085498367852011693),(1540,238055474978858),(1541,292766965087682586),(1542,9298023808193931870364),(1543,9298023808193931911324),(1545,1139542660073562286),(1546,873796744135131270),(1548,71939720181062681064857742),(1550,999914579822821510),(1551,777488611213829415970521333810),(1552,123159127662688),(1553,131956429406304),(1554,133605831172274),(1555,133605831172277),(1556,16616688737389691836617105506075492358),(1557,8966135553747634798738),(1558,8929066404873044705419),(1560,1008928376214077536),(1561,117111881121927),(1563,1135039063399309484),(1564,139104396075184),(1565,102815075917971),(1566,87421308977176),(1567,73146875099734884410867846),(1568,1876088),(1569,626466576730749234180510990490),(1570,132504104689837),(1571,128108004450454),(1572,16175194339),(1573,16175096030),(1574,71032730830600308289519770),(1575,1135039063399170237),(1576,73146875099734884410867855),(1577,873798944165191818),(1579,138554573168781),(1581,1008919579114479680),(1582,131956428636239),(1584,13825917006),(1586,16107618416),(1588,15033172023),(1589,15033876576),(1590,131956429209679),(1591,131956429406390),(1593,1008906378531954727),(1594,8264961062281769508903),(1595,1058469622188712090),(1597,1080987068085690422),(1598,1080987069697146934),(1600,136355549806798),(1601,7600896314770914394139),(1602,74961665957367710313808022),(1603,1008919576832778270),(1604,1080987069696950302),(1605,123158188138560),(1606,131956429291584),(1607,12215107614),(1608,16107962470),(1610,71939794058111517668941854),(1611,623994324130717185555184304282),(1612,1089970077414260850),(1613,73147797450454318183530630),(1614,564559297937638673671957897362),(1615,837768498281513018),(1616,986391134678106271),(1617,55012618834602977764950150),(1619,71939498793112749145948328),(1620,131956764057679),(1621,113262180704314),(1622,927821796849270897),(1623,15369764977),(1624,846779545692659851),(1626,71938244450550581296488621),(1627,1139543212648366256),(1629,864790096045736000),(1630,132504104591533),(1631,1085464278964977830),(1632,123158187860032),(1633,132506721845423),(1634,1085498363892572331),(1635,810746350761476216),(1636,123159128309824),(1637,102816283992218),(1638,123159128260666),(1639,138552290541665),(1640,133054732320865),(1641,136355548954703),(1642,136355549659256),(1644,8781492448434943377550),(1645,76472675504789026187223188),(1646,9003105614084372316335),(1647,927827292729384988),(1649,1080983771161567322),(1651,9298140883638609731611),(1653,132506722099376),(1654,75264524470952838343073969),(1655,100617260753031),(1656,8966117532199883530374),(1657,6899798441129537486876),(1658,96217939001479),(1659,1013431976446140569),(1663,8191178614879823151238),(1664,1121521666105172172),(1666,16107962574),(1667,71032730812578761746538634),(1668,986391685037899935),(1669,549707643542602090121847193734),(1671,119860592648282),(1672,74962256262181965846552665),(1673,16644816993),(1674,136355548954721),(1675,1139547611231781052),(1676,9335115454173991379099),(1677,113259899133976),(1678,9335151511563211866284),(1679,932341339932188702),(1680,7195099482442733838508),(1681,8781708649256550097071),(1684,13826023521),(1685,1135028616763613340),(1686,589330793994077818007768629386),(1687,67103352927907749632868498),(1688,8228121655819296432294),(1689,136905574187175),(1690,9335174016363987919017),(1691,238056548720671),(1692,103908211286054),(1693,1657391190910009447),(1694,9298275989428407902297),(1695,139101174456496),(1696,1121528814205739184),(1697,7490215850328657715346),(1698,133605361385607),(1699,113257281798241),(1700,1121528814339752105),(1701,122610110619814),(1702,10604142622),(1703,1080994214576505000),(1704,16241639454),(1705,1139547611231813799),(1706,136905372663977),(1707,100066162171934),(1710,8191345281055680061597),(1711,599230082440865975189643051208),(1712,9298140884736309698590),(1713,131951999180830),(1714,2842927),(1715,8043694749126906568850),(1716,1085498364765012141),(1717,106114617516192),(1719,134704335896755),(1721,9187478466584372502678),(1722,8597182656227277652162),(1723,139101174358189),(1724,1071953480082833547),(1725,1089973376687440038),(1726,15772401839),(1727,1117015313335722073),(1730,589318098059168901528709841030),(1731,842273746303697030),(1732,136904097546441),(1733,1076485117055426698),(1734,76170591776981236353024093),(1735,16175055023),(1736,133606300934298),(1737,9298276039463032750258),(1738,837756402579759239),(1739,8191106557836413485191),(1740,129207314800782),(1741,596759037143114858534882631848),(1742,139101174407344),(1743,113260167438364),(1744,71939831077705953421156518),(1745,73446855664506345747865631),(1746,12987624833859011223644),(1747,1071985919300157646),(1748,606663767453115158639357902990),(1749,8929061901823508857000),(1750,132507124932784),(1752,132506990280879),(1753,12282093703),(1754,8781650092013953073291),(1755,1121530463741468822),(1756,13825351782),(1757,133605830647955),(1758,123152886448207),(1759,123159127662694),(1760,15033311334),(1763,1085496716705767594),(1764,136904768463029),(1765,1004403334030155911),(1766,75264524470951738831388840),(1767,76171182144862937689718954),(1768,1116991675178483832),(1769,13087727775),(1770,13355924648408021327914),(1771,8781708647058667856007),(1772,1139543212849234093),(1773,8043618117555973234715),(1774,8043492070650799120522),(1775,6715326496793754263686),(1776,37783211917454912755327005),(1777,1013430877135913114),(1778,1121530463741747368),(1779,589328374592853540312551121064),(1780,103366643605651),(1781,8633945524040772264110),(1782,123159128031262),(1783,12282380441),(1784,132506990764208),(1785,1974479),(1786,9298280542513843822759),(1787,623996741465626866982448988210),(1788,1949915),(1789,1085498365570318505),(1790,16242032718),(1791,8412728729038312980637),(1792,1094477526070599854),(1795,124806650757288),(1796,8412557571359201657000),(1797,1026919682631073959),(1798,106115422871725),(1799,1135041812513841332),(1800,8043645193034236928064),(1801,75264044999740254395662530),(1802,106115489980585),(1803,65893947393870761792094364),(1804,76171514204273411415015624),(1806,986403781008244890),(1807,134156727894235),(1808,9335052420824926757018),(1809,1012654900665982928595003260938),(1810,8191345281055143190685),(1811,1121529364297031849),(1812,8670969634171383144587),(1814,1090000867967975594),(1815,1094478076094898346),(1817,133603213631623),(1818,8412557571358731862166),(1819,8412557571358731853959),(1820,9335169527061367193780),(1821,74962034432815491925270559),(1823,67706967192914830386512024),(1824,73147797509002763210965142),(1825,8855491110951476633678),(1826,1058470170803429546),(1827,824245603361079320),(1828,824254949747802251),(1829,76171182144862937689759914),(1830,5829869268256850755614),(1832,869297544433631403),(1833,8966135552648190288023),(1834,72544367774498360416125070),(1835,12282282119),(1836,842273747646005278),(1837,623994324130726197704858771626),(1838,1139513522210095258),(1839,133605361016971),(1841,810742502202212376),(1843,100617059377302),(1844,4543804502870635771214118203359380),(1845,14966071386),(1846,927840490828922958),(1847,139104932995265),(1848,80273610948723),(1849,133050705985670),(1850,1491059),(1851,1094503366875562135),(1853,981870484633411611),(1854,1288149350664855583),(1855,12483190842),(1857,3947873480190435123238),(1858,139104933011688),(1859,16175186149),(1862,32342160285471893740576790),(1863,1139516821147631786),(1864,80273610948663),(1867,1982646),(1868,8633913996085943459883),(1869,1008905284121591904),(1870,711654509138894875),(1872,409860004838195231),(1873,10552672637127211860092),(1874,98967590600806),(1875,16644685902),(1876,136355684024416),(1877,139101174407328),(1878,7084369466302363197462),(1879,463901001343295513),(1881,481935191867514911),(1882,106394622792125097779667036),(1883,1094500068474699926),(1884,133606300934345),(1885,16644964464),(1886,1139534415682797725),(1888,8855306447427124650144),(1889,1360215742540636207),(1890,10588994098295986184221),(1891,138555110088899),(1897,157240296464410),(1900,698126666081722410),(1901,131955220676705),(1902,8892402629446632841386),(1903,562999985562935327),(1904,136354341003361),(1905,409860555399381023),(1906,932341340804661275),(1907,1085473625216540847),(1909,9150589446846235230297),(1910,292766413452714010),(1911,35738087579677),(1912,1139534415682314393),(1913,76171182131326297667141807),(1914,11584825526706189361181),(1915,86446387447727041670275094),(1916,1121528814339956912),(1918,1139547611231649980),(1920,8781474434586324058281),(1921,14020647011082119643196),(1923,1135030266366230621),(1925,563008781655957551),(1926,11585037196439035723823),(1928,83017490464799),(1929,13825368161),(1930,6751918194281941524511),(1931,1139543212647915689),(1933,103916131229862),(1937,157788307726395),(1939,74962440810697946293829812),(1940,1058467972115718283),(1941,132504104468526),(1942,9298276025712023183453),(1943,1585335794821455960),(1944,68915671624569631903293579),(1945,1026921332435419304),(1946,76169411027718040785748122),(1948,16242032737),(1950,226513958740060),(1951,103908211154966),(1952,14020088509750865256508),(1954,25841342078998),(1957,15237573604870793191453),(1958,190771374579741),(1959,1121528814339891369),(1960,13825261665),(1961,106115422855322),(1962,9298262516566905512115),(1963,1080992017096827030),(1965,869298094457897134),(1966,106394770402113085169139809),(1969,1135029712113639517),(1973,1089975026156232870),(1974,1139536614840287388),(1975,131955221332032),(1976,3948013102775341932570),(1977,9298140900131283918875),(1978,13825917025),(1979,8043492070650799079567),(1981,122608029540410),(1983,1135039061318140001),(1984,136353267761249),(1987,564566551271195428713596698780),(1988,132506990665904),(1989,1085468127255675049),(1990,16644833376),(1991,76473450479738993235148974),(1992,133602945179801),(1993,123160268881950),(1994,136354475212879),(1995,11843629436221727883295),(1996,856725236946700783730016108570),(1997,981871590655615111),(1999,8080601748622762098766),(2000,66195625441946408410366091),(2001,981886983952621703),(2002,1032515439619671655611617468447),(2003,873798942822842502),(2004,76171514204273409065935028),(2005,14966767694),(2006,1085490118427803821),(2007,1121523864725569715),(2008,1094475326913101992),(2010,9298212975316300472413),(2011,1139543212849340589),(2012,914274159763382298),(2013,9003105606937009897652),(2017,1026919682966642856),(2018,1049464069583937707),(2019,16107954273),(2020,16644243480),(2021,999914579823091862),(2023,8966144560946687983763),(2024,9335169500120178032760),(2025,9335151511563211907253),(2026,265738219356938269),(2027,9298276039463033053394),(2028,16107069552),(2029,1094498966950027442),(2030,132507124637869),(2032,932356186828955787),(2033,16107118689),(2034,8191340770855560069259),(2036,16242311280),(2037,16644964449),(2039,136903694819497),(2040,136905506955477),(2041,133605830836371),(2042,1013429227398725752),(2043,14899937475),(2044,73450545562826772181516482),(2046,76472970819354332942098626),(2047,8412728721340859170976),(2048,5050921698178590426483416756396185),(2049,131955221250102),(2050,114852565058373786924490781),(2053,8855279415932480438384),(2054,136904298963157),(2055,62568811067091976142807174),(2056,133603750527158),(2058,113810192195719),(2059,626470506440742849764356899020),(2061,41875550224940676663520618621694238746),(2062,856730678146176996341057290266),(2063,12483739706),(2064,122060287369351),(2066,1873617302223020063),(2068,9298140883634650308639),(2069,12765561280206010277919),(2070,35737819144217),(2071,3394610782212584628246),(2074,37783396461462341074509849),(2075,12886392896),(2077,14631223386),(2079,15704965226),(2080,1080987070502649946),(2083,12802864578875546091543),(2084,1135039055814991951),(2085,1135039062526771324),(2086,16644571200),(2088,309517351981630540618521722909),(2093,873796744672108682),(2094,132503030833198),(2098,16644915306),(2099,16175194158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17241af8b690365 0x23dc3b087b91006 0x6ce1ca800f000e 0x154293822f1932) (w 0x1d8411481a5090e 0x8a42b7806911ee 0x20605b80808453 0x17dc47b87610452)) (q (w 0x334424381b28453 0x8bc64c824d0c52 0x6a40d2819f0fe6 0x1a4147821b043a) (w 0x264447b87610452 0x1332034c19f0fe6 0x120435d41b3988e 0x8a62908bd28437))) (q (q (w 0x1bf2034c0691291 0x15be47b8761016a 0x67c3f983f9017d 0x1f8a05fc0690e86) (w 0x217c1e0843d1886 0x147c31688251226 0x123c6688449090e 0x2dc05486b3017e)) (q (w 0x1edc3dc88030102 0x67c3f988f70ec2 0x9a40c085c70262 0x1c8c42089270362) (w 0xc9c4478f4503de 0x4ec41686491002 0x15bc04880690e86 0x1fcc346881d074a)))) (q (q (q (w 0x6c46144069833e 0x83c035802f0036 0x180c09d81390422 0x1712040c2690bd2) (w 0x83c035801b005e 0x212409d81390422 0x2c942cd401b905a 0x22f46f985f6805f)) (q (w 0x14b40da84a280d7 0xc1c0408304817f 0xd247ab40818c42 0xc20783f10b36) (w 0x6d62cd81e8833f 0x2ed21d2c0510451 0x31404543c181f6 0x4b409583d304de))) (q (q (w 0x3c15c82b7006a 0x55c0a442b781e2 0x11260408676887b 0x10d2251cb231c59) (w 0x110420f456f81fe 0x95403982ba8b8b 0x40403b83708b93 0x6a412a81748bef)) (q (w 0x42314c28f0516 0x18b60ee8cd9131a 0x2b6a04cc0990f15 0x18ee1cb83910a46) (w 0x1224719813f051d 0x328a09fc0b301ee 0x1a366068c0f0312 0x1ace29a81bb0a71))))) (q (q (q (q (w 0x1fba35dc9fb0849 0x1546da46d79062 0x1120f3c1e703d6 0xd9c42f883300aa) (w 0x72412182aa808b 0x1bf6291866a8557 0x1c8e0f981f10551 0xe223a1cd750b29)) (q (w 0x21c23b0c13b1216 0x18fa3bec0e30d76 0x15fc7524797966e 0x23fc2bf8c988f6f) (w 0x1ee6703871d1d4a 0x131c28f8e870a1a 0x3a1c3dc47d18b36 0x1ee628f859b098e))) (q (q (w 0xe541af8b630675 0x3a5a3f9c48b00a6 0x1f443dc8fb71a2e 0x121c42f48018a3e) (w 0x1bdc48c888e902f 0xa3404880690afe 0x2b7440b82b904c2 0x15ac19d835f070a)) (q (w 0x7fc40085b51a2e 0x14e40fa822f144e 0x1ee47db81850fe6 0x3a1c2cd84c50fa2) (w 0x3edc68b83d70a3e 0x1a628f87d10f72 0x289c5f68d171af5 0x407a130c51f0a72)))) (q (q (q (w 0x98474b435f9d86 0x3edc68b822f00d2 0x1f4429c87b903ea 0x1cbc28f88450a3e) (w 0x1a4243894280d3 0x23543b740698a3e 0x247c2c742618c22 0xf5e3c587550d4e)) (q (w 0x15ae290822f1969 0x1a42cc85611bf9 0x1ee67f7833a80d3 0x14423e8c1a51a61) (w 0xc143cd451185ca 0x9d413685508fe7 0x385410a830c9003 0x35e403042159c1a))) (q (q (w 0x372c40bc92b034a 0xb5c10a481d8462 0xd9470e42d78326 0x10545e18498904b) (w 0x22f6048854a9063 0x14b246acadf1071 0xfd45d544498892 0xb4616888ca9217)) (q (w 0x892465c1630005 0x34720d6c227035a 0x20c2487c18f0ada 0x3f6c39f483182be) (w 0x9440c7851d1892 0x248e4dc8a9a9237 0xe541cb83471665 0x10c46a18432926b)))))) (q (q (q (q (q (w 0x2a942038124926f 0x38bc7f4495388f6 0x6943ff8e34931b 0x2646157828a8fff) (w 0x26444cbc9d71fd1 0x3fa23ffc7ff03ee 0x26324c8c7ff16a2 0x1ffc3da8629007e)) (q (w 0x11cc7f446299322 0x284418346298c52 0x2bc05b862a8fff 0x9d469949918c52) (w 0x26c605a86289333 0x265a4dbcb171fd1 0x265e4c881dd0072 0x4dc41086250bc1))) (q (q (w 0x9d436a8a3705ca 0x205406880f10fc2 0x1f3c15d811d1a66 0x24411389250a4a) (w 0x1bec4c881dd1d76 0x26dc0d28629050e 0x28da312c9971362 0x3aec31281fd1332)) (q (w 0x7744c689b7034a 0x29fc36046259322 0x1dea314c6b90d96 0x3a5a4c6c7e101c6) (w 0x78c12f4991876e 0x654189425f8782 0x3b1420d4195861e 0xc7426b87ae8783)))) (q (q (q (w 0x15fc035441b8632 0xda40f08e4489af 0x40448e837086d3 0x3c5c61c491d801e) (w 0x89c0db85ee932f 0x3dda2f7c1df0a4a 0x78c65849b180f2 0xfc45d28002936f)) (q (w 0x36c40e28820938f 0x7f4102831302c6 0xe1459287b8838b 0x18428a8b7d007a) (w 0x35f40428527003a 0x48c3e882250446 0x35ac64e812102a6 0x3e2c17d82f91af6))) (q (q (w 0x1c740d2828f00ea 0x29ca090c7c11262 0x1d140dd82250a4e 0x6947c5812104ae) (w 0x1e42090c9310e3a 0x321c1c2c4d7111e 0x32b228ac091080e 0x145600e851500a2)) (q (w 0x50c061840702cd 0xaf428a8d6b05b6 0x6e414784c70c4a 0x25dc48f45158e8a) (w 0x169434785e9026a 0x249424b8a751b1a 0xcb416d82bd1a62 0xfda16dc03d086e))))) (q (q (q (q (w 0x2a9421bca5f0a62 0x1ee416d81208f73 0xab4157832d182a 0xc3470c8b3b1c1e) (w 0x389c0dd84cb1a7e 0x24412582570312 0x155c2cd801d050e 0x2be459441218b32)) (q (w 0x31140fa805f0072 0x48438e8b571c1a 0x24c400e824b04ae 0x17c01c89d88243) (w 0x1c745ab8e0d03ea 0xb6e498801d0496 0x20fc02f803915f1 0x1ee420384368f73))) (q (q (w 0x7409082db1c4e 0x149c28a443784ae 0x385469f82ad044a 0x48416d84370462) (w 0xa1c125825504ae 0x249428a8b9e8243 0x7412a80130072 0x2e7a16dc2570496)) (q (w 0x6ec3e882db11a6 0x7412582570e8a 0x322216dc0390026 0x2445cf82bd070a) (w 0x48401c8013003a 0x1540ee8f8b00a2 0xd2c160438584ae 0x95c3a284cd0662)))) (q (q (q (w 0x24c438e42c18496 0xe141608cbf045e 0xe160ee82870496 0x3e2c65f822f0e39) (w 0x24c416084378496 0xe1416d828703ba 0xe162928d2285b7 0x145612a82571ce5)) (q (w 0x300a3dcc39d0e31 0x389c6e6492589ae 0x145605b85149393 0x13dc6a78d1902cd) (w 0xb947378f531a7e 0xc144508f4093ab 0x327472882229143 0x27965b582c093b3))) (q (q (w 0x253a288c4630a21 0x1f7431f8dfd090e 0x40c21d84d7037a 0xb9457385b901a2) (w 0x253e49881890a1a 0x16f43f6851f1e71 0x355426b83e1080e 0x92c12b894f0e3a)) (q (w 0x253e72c89310a2a 0x25e221bc1dd086d 0x95c4a781e30942 0x15d4368494f8a2a) (w 0x135c2bac7911026 0x396479889c90122 0x1d14263871d03ae 0x10dc12b824b129e))))))) (q (q (q (q (q (q (w 0x2d414385151262 0x253e242896a886f 0x25ae3f888830a59 0x23342d783df13bd) (w 0xb6c21a8a8f15ce 0x4c5cf8481007a 0x16be28a8103000e 0x165c592865706c5)) (q (w 0x7f438e81bb0b36 0x12045cf85af023a 0x1c12582570206 0x47649885150026) (w 0x95c31289731bf9 0xf341df4363886e 0x16642cd8d750b5f 0x4741b1840708f6))) (q (q (w 0x95428a801304ae 0x1cd421b89e2823b 0x6ec160411d823a 0x1d1416d82230583) (w 0x10dc143824b04ae 0xada16dc51503ba 0x95c1d342b788d6 0x78c2514363886e)) (q (w 0x11ae0eb8208874f 0x1f5409b8e430bbd 0x2a92251c6ed0f9e 0xd8c20385991eaa) (w 0x189655283628bbf 0x16ac1d3852911b5 0x119c45a84130b32 0x95c1b185df0c4a)))) (q (q (q (w 0x2d421b85150026 0x177e08e820b1262 0xdfc1f08e2d145d 0x195c2cc8b2506f2) (w 0x1662312c9310026 0x2a9232bcb2d0b5e 0x82c2ef82ad0c4a 0x95c28a8437023a)) (q (w 0x3584378411d86c6 0x11f420388d286c7 0x297c08c83f68bbf 0x276408e84370bbe) (w 0x4c49880b50242 0x95c12a82870a2a 0xb0418645df8496 0x10dc12b87450bbe))) (q (q (w 0xe4c2de42c18496 0x30c46583c50b36 0x353c08181670b72 0x24c45738fc31e62) (w 0xe4e16e830f1a7e 0x4cc59282b702cd 0xe4c0c481bb0b36 0xc3c69f89310026)) (q (w 0x11445b4413385ba 0x11f42038497116a 0x4844ec82c10266 0xa1c125825504ae) (w 0x2d421b85150026 0x18ea090c931023a 0x132c1a48ae70062 0x234c24b85ab116a))))) (q (q (q (q (w 0x11f452a84070b36 0xfda018c9310026 0x10dc0908031130a 0x145408e82570496) (w 0x1fe427984488063 0x204c37b87ab0e36 0x135c7f481bd0f22 0x144c12587450976)) (q (w 0x28e412b80b50242 0x10dc01882db023a 0x325a018c11d090e 0x4762dd81e312e2) (w 0x262099c031051d 0x37d414741bd88f6 0x92c12b871d16da 0x5047a942b78062))) (q (q (w 0x95c6228b288283 0x3aa2160ce0d0312 0xb0428982db8a62 0x38e2160ce0d04ae) (w 0x95c5ab820113aa 0xc16c81890496 0x50418743939c1a 0x50616c82c10726)) (q (w 0x95c28b81211291 0x95c16d41218282 0x32bc75d42c18242 0x8561608a5f042a) (w 0x8d474d852f1445 0x92c186821514a2 0xb0428942158282 0x8d47c58d9a8583)))) (q (q (q (w 0xb0615685bb0582 0xe4e64c8579198d 0x16ec1c982311e01 0x297a1c9c24b04ae) (w 0xab4160839305b6 0x4840a08257042a 0x161462082b6842b 0x50409082150583)) (q (w 0xb5c0d28f328243 0x161462081ab0283 0x51471f8f5a842b 0x504001828b032a) (w 0xa242c28c4111ba 0x14bc2f642d78242 0xb6e46f8de90e32 0x2a8c0a082d705ba))) (q (q (w 0xa2462088dd0516 0xa2a16bc1210b0a 0xb6e0908aa305b6 0xb7428985311f19) (w 0x237416b814105b6 0x1b3a16dc1210512 0x64c25784a9143e 0xb6c46e8807031a)) (q (w 0x36b2090c2d70242 0x203a0c6c5bb046a 0x120c9c5b50ad2 0xb5e2dd8df91722) (w 0x16d42dc81930ae2 0xb6e11887d08327 0x894698885703d5 0x16ec11881a51af2)))))) (q (q (q (q (q (w 0x3ccc0c68ca883d7 0x120c3e482ef05d6 0xbac0f58f331eda 0x4840c982ef05e2) (w 0xb1c17b8d30831b 0xbac7998231034a 0x64e25682ef0b5a 0x3f1a1c9c00d1249)) (q (w 0x634090819311fa 0x63447e8d14831b 0x3f440c981ea878b 0x6340908d77078a) (w 0xb1c7638d30831b 0x3cca0c9c231034a 0xc9a0f5c193097a 0x25da193c5791f22))) (q (q (w 0xf166f784871dce 0xc9e0d082ff064d 0x244145824f101d 0x123c32885e9107a) (w 0xc9c0d08d7f15d2 0x144c0c681eb0912 0xea448443278242 0x110449d82e9061a)) (q (w 0x6340f5841d064e 0x21a2193c1210a26 0xc9c0f582e911fa 0x10de0908513031a) (w 0x93c145809104c1 0x107421b844b0242 0x123c32885e903d6 0x68419387810882)))) (q (q (q (w 0x10de0908513031a 0xc9c21b84890dc9 0xf1421344378242 0x6340f58327086e) (w 0x262a0f5c1210a26 0x16ec189830d028e 0x4847bd4147845a 0x13c42d08812864f)) (q (w 0x192424785890a72 0x21c42f0882d119e 0x15ec11685bb15d2 0x6340d081471fc6) (w 0x19242438f5c878b 0x24ec751815d105a 0x63409083c50882 0xc9c189841d028e))) (q (q (w 0x57628981eb045a 0x1820f5c57b1325 0x574735432790fe 0x18240e243c58416) (w 0xbb4241893b02ce 0x35dc15e81470626 0x3dfa0e2c22d061a 0x34cc2ab8f630b4a)) (q (w 0xbb42f088cf1f5a 0x7dc1128d77057a 0x71411685bb061a 0x16ec64a41c5878a) (w 0x8140a3822d15a2 0x121c1768d9f1956 0x7141168121061a 0x3c1c53d8d32838b))))) (q (q (q (q (w 0x2b442f088cf0a72 0x8143fb86cd0de2 0xbb40a38d31057a 0x8b42dd830d1aee) (w 0x4840e287710f4e 0x1f120a3c1c51f1a 0x1fc41d081c5890e 0x276c4d98e9a884f)) (q (w 0x308c0a385bb046a 0x2a405b81670e32 0x10de2438145015e 0x3c6c13a8d331f19) (w 0x3a6c1058f2b061e 0x11260a387a705b6 0x10dc145824f07ed 0x1e9c16d8e9b0892))) (q (q (w 0x36dc4a442db828e 0xa2c7738271049e 0xf161e282da886f 0xf141f38a7d09ad) (w 0xb6c11a8851086e 0x16640618166878b 0x1f8c77588908187 0x16640d0815d0fce)) (q (w 0xf840548f631002 0xba413a848107ce 0xf146ce830d057a 0x68621b82db0416) (w 0x3cca1e2c9311e65 0x16ec2c28c41103a 0xd5a21bc4870912 0x10dc0c6815d0326)))) (q (q (q (w 0x51c10581210902 0x1dc20a3c1a105b6 0x109a0aec7ef1d06 0x16ec7a781198232) (w 0x16146208f330a26 0x51c09082fb02a6 0x285c08c418d861a 0x144c0c683090472)) (q (w 0x16146208f33028e 0x6360db8d4a8233 0x3ccc08c814b0626 0x35ea08cc5851882) (w 0x59a0c9c1b716ba 0x51c001828f028a 0x64c18682f10626 0x16146208f331cde))) (q (q (w 0xfda0b3c1190242 0x39bc0b38d530a5e 0x4660a385130232 0x1b320b3c4831845) (w 0x13dc0a981450382 0x59c3eb8ee30de2 0x51c28987710312 0x122c61041a18242)) (q (w 0x151c2cf8b708383 0x16e41448d7b0fee 0x29fc108843b032e 0xd3c48289390bfe) (w 0x2d7c27485e10bca 0x8042dd86d710e2 0x1fc40e086f103ea 0x4840a385130ee2)))))))) (q (q (q (q (q (q (q (w 0x70608c82bd061a 0x59e0e081670fad 0x65c0a389270a25 0x90c14580910512) (w 0x70608c81670342 0x704378814509ed 0x59c0d082430516 0x3f7408c8189028e)) (q (w 0x144c29781190b76 0x14bc3784119828e 0x14bc08c8f8c828b 0x144a08cc1470a26) (w 0x144c0d181678a5e 0x59e0a381668343 0x51c09084890341 0x68e29787388343))) (q (q (w 0xc320e0c18b1f61 0x12844218b9d0a66 0x62c2dd81c10b2e 0x59c39c8ea9031e) (w 0x68409081470232 0x4640c581471f62 0x250c3cf41678902 0x70619e871e8343)) (q (w 0x1b8a0faceb30a25 0x105c2cd42db8272 0x225c039814c85e3 0x652184c05d0916) (w 0x166a0cac30f05ba 0x51c2de4427937e 0x231a21bc5271206 0x3822224c01d00aa)))) (q (q (q (w 0xa3c1458e0d034a 0x35bc21b8c1c8897 0xa3c1458db70352 0xeb4376451583d2) (w 0x90c14382230286 0x184437642238122 0x1a3c2f480b5184a 0xa2469985570b46)) (q (w 0x35f4721866b0446 0x1f5436482bd03ee 0xbb4189830d1f52 0x7a40c7822d1aee) (w 0x88e3b685150122 0x135a176c1611301 0x34cc3e58e6d0aca 0x14c611181e9034a))) (q (q (w 0x327430282711bc9 0x1d43cf89310462 0xbea299c1e90512 0x35f4335873d05da) (w 0xc4c1868f1b1ed6 0x7a411185310a66 0x69443042238a2a 0x10dc11142ed994e)) (q (w 0x145605a86f08447 0x2442898531924e 0x296c0dc81b5080e 0x65c289852f03d2) (w 0x3c346184533850e 0x16a22b8c771057a 0xb2c31c45898ac2 0x54c36687f71106))))) (q (q (q (q (w 0x1fbc0e48f450de2 0x167e29787710fe2 0x24dc165849512a1 0x1bec2c688650d72) (w 0x12cc38645878b0e 0x13cc09d89270bca 0x1dec3bb87790dca 0x3d1438045878b0e)) (q (w 0x35bc52a45a9946a 0x90c04881e90b0e 0x16a40ad816100ea 0x16242cf815b0b0f) (w 0xc343a38d7b1472 0x14cc0f482890122 0x2442c345898a26 0x7a4335873d02b6))) (q (q (w 0x3d1428a45879472 0x161c3b887ef0392 0x14bc2c48f6b1472 0x144c29982890122) (w 0x1fdc441870e8b0f 0xa24121852f0ae2 0x155c2038a39057a 0x3dac0dd85971d0a)) (q (w 0xc3c18984f70296 0x144c0f485330b0e 0x7a42038d728a67 0x161e0b08a288ae3) (w 0x15c22c4cec10625 0xb2c3fb45978a66 0x135c4558d53054a 0x65c0e4820d0bfa)))) (q (q (q (w 0x54c3668c310fda 0xa2c121828f0b12 0x165c3b881e90a66 0xfda152c5130a5e) (w 0x21c406887d71d6e 0x84430085cd0272 0x165c3b882a50de2 0x24c4299828f032e)) (q (w 0xa96289852f03d2 0x35ec5ae8c1f0fa9 0x22ac2ff8211032e 0x1bb456885e10bca) (w 0x7a40b0815b0d92 0xa9429787c50eda 0xbea299c2230a26 0x7f40dd8e85112a))) (q (q (w 0xc3c27b85891ed6 0x1f143cf89310a66 0x88c289852f054a 0x2b420ddc24303d2) (w 0x1b243768c830d02 0xc340b0815b057a 0x6ea27bc76d0626 0x1f1412184f70e8e)) (q (w 0x88c28982a50a5e 0x13de0ad88ae8377 0xa2404881970b12 0xa943e281bb0516) (w 0x6ee11185130a5e 0x3c6a111c4f70f89 0x15b47e942a59332 0x6ea27bcd771cda)))))) (q (q (q (q (q (w 0xb2c3f345339376 0x241415384230c52 0x39ec73e85e11156 0x17942ff86148847) (w 0x56c36486ed15a2 0x144c0dd8a8b02c2 0x39b22c4c5330eda 0x162444f89111d56)) (q (w 0x39b22c4c5330376 0xc3c1898ced046e 0x90c52d4597913e 0x2b442f088ab183e) (w 0x56c36489670dda 0x1f540f4859702c2 0x14cc3b681bb0b12 0x162429787c48b13))) (q (q (w 0x6ec6c785130a66 0x14ce1748bce8377 0x51c289852f0389 0x13da0ddc1bb08f6) (w 0x35f421b81e91c2a 0x7160dd82dd0242 0x14bc1868e0107ed 0x71428981bb05ba)) (q (w 0x3d6c70089e4838b 0x394c0da4437861a 0xa2c14481b9169e 0x10dc16c8e9b056e) (w 0x7a44988deb0cd6 0x144c29781211472 0x714289852f0f8a 0x50414444378376)))) (q (q (q (w 0x10dc70682b70283 0x4840e281e91262 0xc40a041c58376 0x5064988e0d0896) (w 0x71423d81bb03d2 0x112e23d81e8886f 0x4cc14444f7838a 0x3d4c4d485b88267)) (q (w 0x145c69f85110402 0x11ec0188df505ba 0x13dc09981c51262 0xb745a745178376) (w 0x88c51c8deb0e7e 0x145c46e828b0122 0x10dc289847b091a 0x4cc0cb81c5032a))) (q (q (w 0x2342111c1bb09ee 0x88c12b88dd080e 0x6ec0e284f70266 0xa2c6248e52838b) (w 0x23444988e6f056e 0x6ec0e28c450266 0x16f424981208447 0x4cc0ca88d10446)) (q (w 0x88e0dd81c5188a 0x38dc1118e270429 0x6ec4988133188a 0x4820e2c1e9038a) (w 0x6ec0e285bb11b6 0x363c0c48a5a8377 0x173c6aa41c584ae 0x246c0e28e6d1d4e))))) (q (q (q (q (w 0x147c62489f91b1e 0x186a0e2c2570b7a 0x9423942159482 0x7dc6f44025804e) (w 0xc8c4fc42238b92 0x37a421bc17702f6 0x362c4fc44939c5e 0x3c2e480770446)) (q (w 0x13b472a44f78542 0x1f0c7198f9e8a2f 0x1bb409b85e1097e 0x34415e86c90faa) (w 0xb9412b82e31e6a 0x296a25fc1bb031e 0x62404884bf0a4e 0x6aa25fc0b504ae))) (q (q (w 0x9d478d82f719ba 0x28e42ae45898316 0x2ee428b455d8cd6 0x153c1f484af0b5a) (w 0xe417e855d13f2 0x2440dd80f10082 0x2b640e284bf057a 0x34412b85bd0b12)) (q (w 0x188a158c2a10562 0x344158870b0a96 0x2442de84f70376 0xac656c82bd0542) (w 0x14a44fc83e90721 0x10c51281dd0cd6 0xac44eb84370076 0x16f40e282a109ee)))) (q (q (q (w 0x38cc249403b9c66 0xee150803b1052 0xac62dd84511c25 0x300225fc059029d) (w 0x330a1d7c331075e 0x2c942ec4517898e 0x69c099454b8676 0x156625685588abb)) (q (w 0x239a1ffc3ff1fe9 0x3ec67945898902 0x85e24082168b2f 0x15322cfc489170d) (w 0x39bc03445c98ac2 0x1216242856e80d3 0x246a2b7c48b112d 0x12044c345cf8a42))) (q (q (w 0x177e24489628bb3 0x2b322f6c4831fc9 0x2410d46098912 0x18462458a3a8437) (w 0x3b720e9c1d30749 0x20a424943a58a3a 0x12fe24584be8927 0x23a230acff71809)) (q (w 0x245450246258376 0x1a0622290508c73 0x18ea2bec51d0af9 0x3c2fb46cf88fa) (w 0x11629380448bef 0x146219cc339075d 0x3fdc52943af9d0e 0x1c367fb8d748a33))))))) (q (q (q (q (q (q (w 0x310a387c40f11d5 0xcc445d431f863e 0x1cd629088c88e33 0xff203ec07d0601) (w 0x11ec2f843018646 0x17c6003891287fb 0x400239cc0fb1f41 0x3ec3164747882e)) (q (w 0x97e007825e8c5b 0x4923e4c51f1705 0x2c3c1d341259fee 0x1cce39987d6874f) (w 0x1123f1c5851dc1 0x120419c40458906 0x1c6619687188673 0x1f2403c51d202d))) (q (q (w 0x4fc2ef407d80ea 0x177e0578ac0827f 0x67a316c0510c59 0x11ec092419f8152) (w 0x8c61188816824b 0x35121d3c9b7074d 0xd6c6f1480f881e 0x20762288f9a902f)) (q (w 0x16dc17282e11c0d 0x210e2938b9085c3 0xbac28981a30b6d 0x68e0f48119028e) (w 0x4092175c48103d1 0x514754824f1482 0x1f5c06c82cb0912 0x24ec36687f70ee2)))) (q (q (q (w 0x51c52f85330a5e 0x7a40b381210232 0x6ea090c2eb0346 0x304c08c4145873e) (w 0x11c20d1c1e9028e 0x51c29981a30902 0x46609081e90232 0x46608c816703d1)) (q (w 0x48656880d313fd 0x16ca08cc44b0231 0x12bc2568803000a 0x68e1d081ba828f) (w 0x16ec0cc8da70021 0x7a673d8dda8333 0x64e0c581930231 0x35ea175c3c50231))) (q (q (w 0xcde08c8d9d066e 0xf160d181450fe1 0xc4c0fe82a505d5 0x52a152c119061e) (w 0x52e08c82a5080e 0x1b4440983ad0ded 0x34ac75c84d6854b 0x101c0da8aa512a6)) (q (w 0x4642c28c4108f6 0x6ec1c3814b02c2 0x52e0d187b5101a 0x6e40d1c4070b35) (w 0x34fc177833705d6 0x4640a5830d1b3a 0xbac6bb8daa836b 0x4645ae8193165e))))) (q (q (q (q (w 0x289c40e85b88327 0x3f0c6bb820115f2 0x6dc0ad856d05d6 0x4cc0ca82dd1a66) (w 0x161462081b50326 0x52e08c814b0b0e 0xf120c9c22d1a41 0x65c298414b8296)) (q (w 0xadc14580910266 0x31040a58e6f188a 0x4620cac1190b0a 0x14bc0ca41418282) (w 0x52a0a0c1410a26 0x39dc3a241959516 0x8c317859b1b92 0xc340a58e6f0516))) (q (q (w 0x90c0ae40238232 0xc3415e820b0046 0x6540a081970a5e 0xfda011c14b02ce) (w 0x82c2c285730702 0x8c0a582370472 0xe02011c52f0232 0x4642c282370472)) (q (w 0x4ec28a415d8296 0xaf478686130b9a 0xa24121815d061a 0x5043b8828f0122) (w 0x5141fb81450046 0x8c54587ee8047 0x8e0a58167028a 0x144a0a2cd6905d5)))) (q (q (q (w 0x5760a58023197a 0x30e13a80c30515 0x23f473782fb1dce 0x8c28982350626) (w 0x5740a581190282 0xba411882ea82cf 0x6ec1c38db302ce 0x8c28988fd0a42)) (q (w 0x30a0b3c15d0296 0x24ac5d68ee705d2 0x31040ae8167044e 0xc4c47e85210b0a) (w 0x52c0118513046a 0x2d414540c38232 0x89c4c58bad1dce 0x23f429085851882))) (q (q (w 0xc4c061815312ce 0x5040118513046a 0x5760a581191cde 0x50c1458ee70289) (w 0x30c0a9896702ba 0x148411a88fd0626 0x39bc0a080230a26 0x254a011c1190296)) (q (w 0xc4c0ad80610026 0xe1c29082351df2 0x52c2c28c410376 0x18608c8db30046) (w 0xc4c0fe8ced05d5 0x52c08c830f113e 0x52c11a85728187 0xa1c20386048283)))))) (q (q (q (q (q (w 0x8e411b82eb0232 0x5160a0814b0046 0x230c0a282b70ae1 0x8e4175814104e2) (w 0x39bc2c28c41046e 0x52c01180c30232 0x52c03082288283 0x1860a0830d03ee)) (q (w 0x16146208c45056d 0x51608c814b1cde 0x131420381251549 0x161462083870a7a) (w 0x51417d82050376 0xc34737826d02c2 0x52c01180c30282 0x68c01140c38232))) (q (q (w 0x9d452a41458232 0x52c0a284c705d6 0x4640a0830d0046 0x6240308a5a8047) (w 0x3a8a011c0c30046 0x18342e6861912ba 0x1b92030c2a70c26 0xa3c0488061111e)) (q (w 0x49c0688fa30356 0x90c244848102d6 0x8c04c800314b6 0xe6c1ac40618a26) (w 0x2e2c7da87ee8187 0x233c1548a350392 0x46609c85e11156 0x50605b80af0309)))) (q (q (q (w 0x2aaa0a2c8390dc9 0x39f408c85cd109e 0x51448b88231cf6 0x122423d84871276) (w 0x52e2408023037a 0x208c73d866b0231 0x11ec49d8145122e 0x8c28981bd0902)) (q (w 0x1aba08cc4870912 0x72446c8819053e 0x2aac154830307c2 0x136a0a9c023037a) (w 0xaf416185b909e2 0x22ac32f861902a6 0x39f42f0882d0b9a 0x120424388d51cf6))) (q (q (w 0x8c0de847b05ae 0xd4c221858a82a7 0x1ae43728e9d0392 0x1bb437786f10df2) (w 0x5740a9811882bb 0x11ec0118513037a 0x46624384810912 0xb0c36a8cdf0d99)) (q (w 0x54e23d8487060a 0x1e2c3c38e110425 0x18640a9815d8f12 0x322446a8e7d105a) (w 0x11ec0118489090e 0x40a40a241538902 0x91433c85a482c3 0xfec1fc81170596))))) (q (q (q (q (w 0x1a9436587530736 0x1b2208bc7a10f86 0x1c5c16586d30c7e 0x192480e848f022e) (w 0x20b43998905119e 0x57473e80230bc2 0x51473d893b0a7e 0x45e6f6893b02c2)) (q (w 0x516244847b1f25 0x58668389750bdd 0x341a0b3c2150609 0x146c0334195823a) (w 0x25d47258226836b 0x14e47e28534836f 0x15d20ddcbe50a02 0x2440a28df70af6))) (q (q (w 0x4b412e83ef0046 0x1c4b8811d068a 0x315c10281fb0112 0x90c16b84890a36) (w 0xf6423d856716fa 0x120403383b10a9a 0x1f42dd8335090e 0x6f65e883310dbe)) (q (w 0x2442bd82a51075 0x4b41a28df707de 0xdc6b380070427 0x121c2dd84ef0112) (w 0x856240847b0912 0x1c4b880350425 0x121c2dd821503ca 0xd6105847b0912)))) (q (q (q (w 0xd8c37f90350dc9 0x1f42109c6950e02 0xbe401a85130466 0xcb416b802304ae) (w 0xf641218b7d0ace 0x1b7c03e83b10a9a 0x140c0cc8bd10662 0x16ec19a8067037a)) (q (w 0x1d4a01ac481090e 0x8fa03ec6a5012e 0x3ad201acb7d006a 0x2df411f41bd8956) (w 0x11041a98218842b 0x15ec0f588351026 0x6f426a864a8453 0x209c22080e3058a))) (q (q (w 0x419441d82290fca 0x16ec574904d1d4e 0x9c003895a837b 0x2a41f783450042) (w 0x95c7c681bd0006 0x121c2dd82150046 0xcd4198847b0912 0x155c36f8b7d17a2)) (q (w 0x120401a83b10a9a 0xcc09740358ace 0x4a2084c10f0212 0xa7c3bf41bd8406) (w 0x220435342038d3a 0x174c2dc42158de2 0x38c3b6422985ca 0x18da116c6ed0f86))))))))) (q (q (q (q (q (q (q (q (w 0x5ac09742318846 0x46213ac119048b 0x1db2152c47b0006 0xade3e187c51b46) (w 0x3eaa174c441176d 0x1e52175c47b18da 0x20843f0877b1b46 0xe0c1be84e685df)) (q (w 0x2fc432842fb8b76 0x7642ae8bac861f 0x287c044817714b2 0x369c08e855b04ae) (w 0x16847b943138b76 0x83c2fe82bf119e 0x25c4096893b028a 0x79417c82fb09e2))) (q (q (w 0xb5c2dd81b5173a 0xc04580230a26 0xbac12c831308f6 0x6fc2408487006a) (w 0x24140f48628836b 0x51410785fd057e 0x43c096834f1276 0x7dc0ed81f916c2)) (q (w 0xb5c2dd81bf036a 0xc04584890a26 0xbac12c831308f6 0x6d62438481006a) (w 0x247c4c6839d0459 0x4e444c8a7283b7 0x4b449d814503b6 0x25c401b84f1040a)))) (q (q (q (w 0x373c04484ef09d2 0xc0458313036a 0xb5c24084870b76 0xbac12c847b006a) (w 0x168482540378912 0x1ff20dac5e1119e 0x7ac3f241db9cfa 0x5dc0d28e5683d3)) (q (w 0x215c0ea81e10332 0x16ec0da84f109d2 0x76c240848708f6 0x6541758259028a) (w 0x6d62438481006e 0x6d20f0c971021d 0x6d623d84811276 0x6d40f5c16b0379))) (q (q (w 0xd416b847b0116 0x16ec244825903c2 0xdc2438481032a 0x2220dac2eb0046) (w 0x399c0cc81d5036e 0xdc0da80a9036f 0x120424385bb05d6 0x6540db8fba806f)) (q (w 0x36920dac5bb0006 0x16647c681db109a 0x8c0f5893b028a 0x16ec0ca8fbb03c2) (w 0x22c1ed848905ae 0x120423d83e7036a 0x15341dd8035090e 0x8fa0cac0370aae))))) (q (q (q (q (w 0x7560f281b784ae 0x7ac49d830f1d69 0x25c47dd80231f1a 0x6fc2cc81d5023a) (w 0xf6c2a785bb1b9e 0x11ec1f381b50116 0xeec01a84870902 0x155c0ca85130a9a)) (q (w 0x75624482d7006e 0x4740d5828f1f75 0x6542a683e7000e 0x7540c480370aae) (w 0x24ec1188144823b 0x3e8c5b0812d069e 0x2a640c281d903f2 0x6540ea811d0112))) (q (q (w 0xf9c1dd81b50116 0x153c2a682430756 0x16ec01b855705ee 0x11ec2448481090e) (w 0x15da01bc03505ae 0x96450f84370aba 0x2c941a0834c823b 0x131c01a800d0676)) (q (w 0x6ec03385030332 0x121c01b85bb1b4e 0x172c34c41958902 0x6d646386270c46) (w 0x7561dd825b0aa9 0x1943288c090051 0xd041f38c6b1eba 0x340ca833b150a)))) (q (q (q (w 0x6fc08e81d5036a 0x66401a808903ca 0x369c0dd80670a06 0xc24084870b76) (w 0x122401b851308f6 0xf6c1f2834c80cb 0xd4009833b0992 0x6ec03385030332)) (q (w 0xdc24084871b4e 0x2a12044c0650b76 0xcec2648089005e 0x66401a80650026) (w 0x369c0dd80670a06 0x120424380370b76 0x3eec28b857680cb 0x1940b08233006a))) (q (q (w 0x6ec03385030332 0x121c24080371b4e 0x8cc3e880898b76 0x19c281819900ca) (w 0x12042438da70376 0x1e1208ec5bb006e 0x1bac3d387c11b46 0x8c08e876b0f46)) (q (w 0x66403281610112 0xdc0dd80670a06 0x120424385bb1b4e 0x355201bc47b0912) (w 0x1962dd8d49031a 0x2a141f3836d1251 0x128a032c5bb00ca 0xe741774067845a)))))) (q (q (q (q (q (w 0x179449c896b00ce 0x166c25d8c890276 0x2441f083e7150a 0x12042438b17051e) (w 0x194244802308f6 0x39a2033c035006e 0x18042e6813901a2 0xbe464481190422)) (q (w 0x144c00182d7090e 0x226011847b0912 0x2244fc83e70541 0x65c0d280030116) (w 0x1940c4825908f6 0x27e2032c035006e 0x19403340898d6a 0x5ac0de814a80cb))) (q (q (w 0x8c16b847b0912 0x7fc0fe827480cf 0x8c16b847b045e 0x8bc001808b0912) (w 0xe4087411d88f6 0x58601182448297 0x1240b5810f17e5 0x8940304047808e)) (q (w 0x58415e81fd03ee 0xb5c23d85bb008e 0x22424480230902 0x248438e82590116) (w 0xd41f3855500ca 0x45a024c28f0152 0x11ec2448481090e 0xa3c054804900c3)))) (q (q (q (w 0x1552024c0370112 0x182044c28707ce 0x1c3c2bb4061806e 0xf6c065410f806a) (w 0x234030810f0a9a 0x1240448259006a 0x206c1a9877c80c3 0x1f5438087e70f02)) (q (w 0xd4c3be8ae8811b 0x32e6878ea71076 0x1f7c3bc8da30f25 0x3e3404680cb0df2) (w 0x121c2a683ab0bce 0x12240118481006e 0x1c9c1f7408d88f6 0x37bc207888b0a92))) (q (q (w 0xc0d4808d0aee 0x22401a847b090e 0x52c4c5408d8092 0x2482065c12f037a) (w 0x32a087c67b07b6 0x32e011804702d6 0x6ac0038fa300cd 0x43c70580cb0a26)) (q (w 0xdc16b84810b76 0x124032848908f6 0xd4046808b00c2 0x34e4096403784b2) (w 0x144c0d580991f46 0x8c2dd80470196 0xb141744047832e 0x327c1ab8cbb1ba2))))) (q (q (q (q (w 0x3e3402387291cc6 0x184046808b006e 0x120401a82d708f6 0x194244802304b2) (w 0x12404482a10092 0x121c23d8d04806f 0x52a024c56b008f 0x1c47f940619b76)) (q (w 0x11ec3c740658116 0xdc033c48718c2 0x3eec2b0823e806f 0x14e2046c03700e3) (w 0xd42dd850d023a 0x7a2065c259006e 0x37ec38e410f81c6 0x16b417b854f0676))) (q (q (w 0x16ec0658f890a16 0x120401a853f028e 0x46208bc037090e 0x8c16b8489009a) (w 0x142c08b847b0006 0xbb400180651f12 0xdc0a380350b76 0x11ec24084870a7e)) (q (w 0x16c2026c08d0196 0x26408c8cdb057a 0x2a4289816b00ca 0xb5c1b682330122) (w 0x8c2448037006a 0x13479980cb08f6 0x120429f8037028e 0x13604680cb090e)))) (q (q (q (w 0x158419989ed0e39 0x234065804d11fe 0xdc0a3803505ae 0x13624384810a7e) (w 0x26441d85fb20c9 0x3c540f4408d8046 0x8c826883b15d2 0xc0548e668197)) (q (w 0x19a4096411788f6 0x419457481150392 0x8c04c82bd1076 0x413408a883a823b) (w 0x32c15e816b19b6 0x11ec240803705ae 0x1940c484890046 0x34d2065c035022e))) (q (q (w 0x32c2e4811787b6 0x81438e40cb806e 0x4be47f8efd14da 0x23540ed8e7b0855) (w 0xa9464482250112 0xaf417a81fd03ee 0x11ec24084870b76 0x43c555414b8912)) (q (w 0x17344389040821f 0x43e64487e9021e 0x1947d1812d0231 0x16ec11380030356) (w 0x1564244803508f6 0x52c2dc8201040e 0x32c16b8f33009a 0x120429f8037028e))))))) (q (q (q (q (q (q (w 0x4b40a94119890e 0x16e4103803500ca 0xb5c799804d0296 0x14fc01b81470196) (w 0x12042448061090e 0x3a9c7b8906482a7 0xfbc19e904101c6 0x4ac0628def0a92)) (q (w 0x121c2408c89025a 0x4ae244847b05ae 0x54c095811502b9 0x8c0308c890fd2) (w 0x16e4103810f0b6e 0x32c0978f330296 0xdc026853f028e 0x1204244847b05ae))) (q (q (w 0x4641474061890e 0x474046406180c2 0x2240328da10a26 0x81c10080610152) (w 0x4bc799814b0b72 0x11ec24485bb0196 0xdc0a3803505ae 0x13424384810a7e)) (q (w 0x201a01ac03700e2 0x121c2408c810376 0x51c01a847b0b76 0x121c24080370a7e) (w 0x35c08b812e809b 0xb5c01a804d0b92 0x120429f8037028e 0xf6c2cc4035890e)))) (q (q (q (w 0xdc2b085c9009b 0xdc4978034806f 0x1524145806680c3 0x8fa030c3e700c2) (w 0xdc01a806113f2 0xde0458244806b 0xd470383250091 0xdf401b8e168093)) (q (w 0x166459284010a12 0x11ec24484810b76 0x1861d48c6a806f 0xdc0ce806598ca) (w 0x381c25483250b76 0xc0db825704b6 0xd42a3804908f6 0xb4410a403785ae))) (q (q (w 0x1fdc3aa87ef0fe2 0x19aa024c7d70f8a 0x22a201bc035006e 0x375440a40678b9a) (w 0x198c240839d0fc2 0x3cba033c48900ce 0x1a44326868516ea 0x390c43384410cc6)) (q (w 0x1f0c3e387d50f9e 0x121c29f80670f3a 0x13d402485850902 0x7ec7e180031f12) (w 0xdc0df81d903a2 0x127423d8481090e 0x122412b8e070952 0xb5c01a854705c2))))) (q (q (q (q (w 0x16ec29c8046806f 0x151c1708205181e 0xdc16c82e305ae 0xf5a01bc0351c0e) (w 0x103c145814512ee 0x15441a2857707de 0xeec29c832f066a 0x1040bd836f1bba)) (q (w 0x7f4102893d1f36 0xad415e82d905c6 0x120424385bb03b2 0xb5c114847b0912) (w 0xd470380371996 0x1a8a01bc0350cd6 0x1e3a024c7511102 0x318423d80678046))) (q (q (w 0x29b2038c023090e 0x1e1a044cefd040a 0x23637687d5056e 0x32e3b68fa50f0d) (w 0x1204243878f0119 0x122423d8071006e 0x43e81686a681af 0x163a08bc7550f16)) (q (w 0x1db43c386a3058a 0x3e0208cc751045a 0xd47038089090e 0x22447d82d701ae) (w 0x381c16b847b01ae 0x2247c640d7806a 0x1b442218218823b 0x19ac5958b35069e)))) (q (q (q (w 0x4742dd83fb0af6 0x3442095c47b05ae 0x110c0fe82191bb2 0x141c1a786d90b72) (w 0x4ac3358b2b166a 0xb5c08e80890b76 0x22441d848708f6 0x22424081e905ae)) (q (w 0x2247e4814505ae 0x368c35b408985ae 0x1a9c34f86a50d3a 0x4ae6d18cce823b) (w 0x4ac096c9ef0fed 0x224095ccc101c6 0x4da0a3c48708f6 0x192c2478303017a))) (q (q (w 0x1104162861b0bc2 0x1f143ea87870196 0x22408e80e3028e 0x3334243848108f6) (w 0x2402065c48708f6 0x181c12481cd0336 0x4ec04a85c30bf2 0x7b44ae86190c1a)) (q (w 0xe2209bc2c509a2 0x144c48084b70186 0x18643198ce3180e 0x2ef43188137178e) (w 0x37c791813b012a 0x1f7416289ef01b6 0x1f0c3f3876f0f12 0x1f5c38987a10fb2)))))) (q (q (q (q (q (w 0x134413d853f0196 0x11ec044866b023a 0x37b42dd84870902 0x226244847b090e) (w 0x1224046812b177d 0x224001866b180e 0x11ec01b807101ae 0x121c24080351c0e)) (q (w 0x151c6db408d8b76 0x20ea061c0a91bde 0x19ac60380c3011a 0x2242dd847b0006) (w 0x35c703803700e2 0x301c4bb408d806a 0x35c04480030cd6 0x381c23d803700e2))) (q (q (w 0x30e2dd8487006a 0x1224061808d0de1 0xc9c4c5408d88f6 0x151c2dc8cef03fa) (w 0x19ac0468a030a0e 0x1c406b80890006 0x121c2dd8e07006e 0xd416b847b0912)) (q (w 0x14ec26f8734806f 0x1f42038c5bb1be2 0x8cc0388233064a 0x11e01a8037008e) (w 0xa2417c85470ce1 0x1c60c481b9162e 0x275c23481a70ba1 0x14dc17e82f909be)))) (q (q (q (w 0xb5c2dd8071196e 0x1c601b8189006a 0x2267758da31a79 0x131c3328501005d) (w 0x333c1628202811b 0x3e341098841111e 0xc1b68e010122 0x21dc6d188128187)) (q (w 0x2242478f2d0af6 0x4ec41686491076 0xa3c7c682130122 0x14ec03881b91c5e) (w 0x16ec27884df0186 0x265c0018481090e 0x11c289847b0132 0x12a401b808d0912))) (q (q (w 0x1aca038c035064a 0x131c11f40898b76 0x23601b808900e2 0x1c4046802f047d) (w 0x12a419280890a02 0x1d52017c035006e 0x45c3784071821e 0x122423d8fab17ba)) (q (w 0xbc23d80470006 0x3e3424385dc8007 0x16646998d4a808f 0xa241f088d08113) (w 0xd404485470516 0x11a044c0370312 0xbc001808908f6 0xbe22087d48007))))) (q (q (q (q (w 0xe01a80030cd5 0x3d3c01ac023047d 0x341401b80030b76 0x1cba001c48708f6) (w 0xc16b8bd70fb6 0x15940268550806f 0x1361a880478006 0x11ec026824f18d5)) (q (w 0x263c667404d8006 0x13400182d7090e 0x2242b48cce8113 0x2260268003090e) (w 0x2b52046c3ab0781 0x21c480f40998756 0xfd479786510bd2 0x3e045a083db16aa))) (q (q (w 0xc243804d0112 0x226240903b028a 0x30e06383e1019d 0x15441ed83e70199) (w 0xc061827704de 0x224244847b02d2 0xc1dd8b888187 0x11e023823e818f)) (q (w 0x191c81d8717203d 0x16641fa848f0c96 0x514026804704a2 0xdc49d80030aca) (w 0x11e23d8481047e 0x245c36082d50f01 0x32c12884288197 0x12242408047057a)))) (q (q (q (w 0x8fc2b280c7006e 0x2c844fa40378006 0x1e2434f86c3012e 0x8fc01b85650e96) (w 0xc24080c3028a 0xbca01bc089009a 0xe7c02640478ad2 0x4642f388c48187)) (q (w 0x122424084870faa 0xb5c01b80470112 0xde001825104e2 0xda023c1090251) (w 0xde2448c8f0186 0x2312017c02f0f85 0x15441ed839f0b32 0xde243804d006e))) (q (q (w 0xc01b8565047d 0x2262208646806f 0xdc001824f11c1 0x19442f482608187) (w 0x2ba40b58f5d008e 0x27cc14582950122 0x29f413b85691d8e 0x3e4406188010aa2)) (q (w 0x13401b8023049e 0x122423d82d70006 0x363c001c4870902 0x11e4d8863a806f) (w 0x1367fb8ffd07d5 0x13ba061c2c51479 0x1cea063c4e70ab2 0xdac57940cd879e)))))))) (q (q (q (q (q (q (w 0x35e2808664819f 0x3054039817b0aa9 0x29141b583ed0866 0x36e0018217076e) (w 0xf44642884f047d 0xd842018b251372 0x90c612866b01b6 0x2c4402080d1054e)) (q (w 0x1eb43fd82170866 0x351206fc3b70902 0x213c0bc823f164a 0x3adc4fb836b00ea) (w 0x90c15380d11346 0x155c2a685510cd6 0xedc06f843b0b4a 0x22ac3d687fb0902))) (q (q (w 0xa7c37f40df919e 0x2d472341098d2a 0x291472683ec821f 0xcfc42d8982822f) (w 0x25b415441198a3e 0x101c446411d8b4e 0x347c2fd85128253 0x1be2095c2ff0dce)) (q (w 0x240c28941378bf6 0x241a0a3c137028b 0x1ae42c6846d0a3e 0x22d45e186ef0e02) (w 0x72437586f5138a 0x51a0a5c6e50df2 0xcec065837f09d6 0x17c419f88b51786)))) (q (q (q (w 0xec37280230dce 0x20fc37586f5070e 0x257c311803d1a3e 0x1c020a3c00316f2) (w 0x2a4162816508ce 0xe3429183f1026e 0x1b9c68f8513028e 0xe1c01d86e50046)) (q (w 0x1c0209bc00316f2 0x1b94574895d11b2 0x355c001803b0c4a 0xd3c20f86450c42) (w 0x1b3c1d583bb0dde 0xe1c1f5840d0722 0x54e00186f70876 0xcfc0a5803b1aad))) (q (q (w 0x148c28986f702a6 0x52e1c380030a4e 0xe541cb8379134d 0x1bac37a80030296) (w 0x101c80681468297 0x51e2918c8f15d2 0x1b9c37280cb0255 0xc011803b07aa)) (q (w 0x323c095c6f9070e 0x145e188b5028e 0x51e37a86eb138a 0x2ba4203900d0295) (w 0x160c09b86e28297 0xcc420286f707fa 0x1bd40a58147065e 0x166c57441378dd6))))) (q (q (q (q (w 0x144e284051d72 0x4de37586f5026e 0x11ec7fb41479aa2 0x22d41a48b3c8297) (w 0x345c22f81910726 0x2f8422881fd0402 0x3a7436041538b36 0x57673d876f01aa)) (q (w 0x28020b0c1c90f99 0xc45f68a030b5e 0xb942dc81fb056a 0x22fc158416988f6) (w 0x64423d85bd02d2 0x63c23d8f270a22 0x2d402341699406 0x6444d7804d07c6))) (q (q (w 0xad422f83bf0a22 0x7ec1728bed0572 0x11ec0b4846708a2 0x340d58132808f) (w 0x6360c88189137e 0x24cc026c5af0099 0x6340c8816908a2 0x11c71c85b51206)) (q (w 0x144423d82e5031e 0x654111804c832b 0x38e42da8903031a 0x14440c8818f008e) (w 0x11ec0b4845105ca 0x12841d3867e808f 0xb94288850703b2 0x11aa026c16908a2)))) (q (q (q (w 0x4c01989bf02a6 0x65617285110322 0x12c104821d0265 0x14a40e882b9032a) (w 0x63c23d8e390b7a 0x5a423382e50a22 0x36da023c047009a 0x7ec4a482b50062)) (q (w 0xb940b480470b56 0x3fdc6a088b4808f 0x14346c7818d02a6 0x11ec0b480470cb6) (w 0x11e17285110322 0x20a427b8e33086d 0xb9402385bd1c5e 0xfd4797404788f6))) (q (q (w 0x1364d180048097 0x54e004800319e1 0x2fea0b4c0030b79 0x1741158a19004e) (w 0x1204556418d8916 0x65643a8bae8323 0x11342288b730f91 0x2dcc4054199889e)) (q (w 0x10ec0cc880d1146 0x114440982d50f5a 0x6666dc84530da2 0x233c4098a7b0b29) (w 0xb5426283050c36 0x26fc0cc880d1026 0x114c22789c50da2 0x10ec3fd87ad08a2)))))) (q (q (q (w 0x67607184248333 0x69e29184831bad 0x6d640982d50da1 0x6de267834b154d) (w 0x6e628f801d1295 0x1dc20ddc3791491 0x3c2c40941bd8dae 0x101c4af41cd8eee)) (q (w 0x76e28f8b8e83b3 0x24ec31b84230255 0x22c14681270486 0x29b401d8a631f46) (w 0xdec1be8b2d0cd6 0x5ac1a7835b16b6 0xeac4e18059003e 0x2924592840f0816))) (q (w 0xd0c4de8c3310b2 0x3a1c243895f016e 0x8c0068009070e 0x2144045c51f03b2) (w 0x24f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1990879),(2,133605495619790),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,15238852613418722279455),(17,1581239),(18,1094484123408851079),(21,5111763975229277606760318311465116),(23,9298140911124588765262),(24,1121499123834839191),(26,2031809),(27,16309428399),(29,1094496767792570446),(34,986402129592811659),(35,1139534413333717165),(36,10552465451750861160479),(37,1585386374235431003),(38,1094496219311980698),(39,70730425570672415227732015),(43,999895335215251591),(48,15033876593),(50,16107962550),(51,15033966671),(52,1139547611097399374),(53,1982578),(56,8264961083723387248671),(62,8043600154838469697559),(64,130869909619371662761017375),(65,67103352927907751042203800),(66,16040878255),(67,824256592706240543),(68,1135007168165814363),(69,1121528812259434631),(70,63775449080547921094746137),(76,12766097227253968789533),(77,1013412731167121555),(78,16644980918),(80,932333094467477639),(95,7464223873909382567510261274869794),(97,563009333223759931),(99,8781708649256550039720),(100,9335079445721964552386),(101,1135009371148263485),(102,596759038582136555364144447682),(103,1094503916765421707),(107,1121528814138663081),(109,8966176086696251818178),(111,126039482798801959021674555),(131,58639654561377445085495434),(132,9150296712868308394014),(133,176479200444520),(135,100615447625752),(138,1116978473857425467),(139,67103352927894555291893790),(140,1085489569880154251),(142,37782916774041237999403034),(144,270248416054075421),(146,8412728729038245970120),(147,9187410894444596871265),(148,75264044999740254328520898),(150,76170591209447962200760346),(151,626472924476817994562544238760),(153,136901748514982),(155,1094498419341508638),(159,842273746303803527),(160,873798944634888330),(162,15101190190),(163,123709890478110),(165,15101264067),(169,133604488429715),(174,8043618172539943247899),(176,8634004010904221769771),(179,601692660903768064224496418842),(180,1990894),(185,71335294326890695084089519),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,111234457600773039487164461),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(198,8781582524275915833503),(200,133605360787591),(201,878308042290372783),(202,601709890642776143012215996550),(204,9187491980134247612481),(205,2089335797133173826439968242941962),(206,12765556771658043711519),(207,9187559535775510282393),(208,130856783470670),(209,16712007905),(211,129207314800775),(213,95668787273862),(214,8781469930986696687784),(217,1080992018573099158),(218,1134992874849968189),(219,9150634522982065963168),(220,1085489569879744647),(221,8781650099712950902919),(222,70730425426557227152138287),(224,896259761522335770),(225,2170465435547780508135207559380998),(226,8966203109391379914830),(227,75264044999740253321838752),(229,1360145915297783846),(230,9297996741511022649391),(231,10994736881380184383498),(233,1085463729074856075),(234,133605830910099),(236,1121520016166412423),(237,16175030479),(242,837765199746654346),(243,71939720343209861178556587),(250,783685165141942303),(267,133605428519114),(269,120410349166739),(285,1288129559589732374),(286,98968060395688),(287,2031798),(291,75264044999740254328471712),(294,12282405011),(300,133605830877331),(302,837769598330101906),(303,73148682898672905106964619),(305,1085496717645291693),(306,52174511276858908223245567086349860904),(307,7160294778276284340555670570369083),(309,63140865398124028221031242144504447042),(316,8412728729038447386818),(318,4612167939325604323375),(319,31339772764191),(321,8892402621749917139120),(322,35737819275295),(336,133603213631638),(341,11585361481450729627674),(351,25841342079002),(352,9298280512273448853676),(355,1089973376687399081),(358,136355683876942),(365,1288129559589732378),(367,8634058098081557733406),(376,136904768757913),(379,16376553667),(384,9187564041576375804108),(388,932341340871843987),(392,1441288232415461441),(399,76472970792327787375550618),(409,76473745663681218024734920),(412,1139531116543754394),(426,15033327712),(431,1360215742810079279),(433,9298167939323516395550),(436,1058470171138973835),(440,70730351788228314701971594),(441,1053962173263995018),(450,1058470170803527855),(453,9150593986187239162008),(456,113813011087502),(460,1071972173928284295),(466,1085496717511073962),(471,9298244511517399384285),(478,8966117539901095518355),(479,1089990970819895442),(484,73148203422951770642595974),(490,133606367748243),(510,1026944423790395552),(511,123709622419576),(513,1026940025743884441),(518,133605361385670),(522,1013431975439237273),(524,15704416362),(525,199027308986435),(531,9187523509180333392066),(539,73449143448125039587704966),(542,8191223650876633850006),(543,309520072839559989372977274906),(547,123323420671525002857349186),(548,62568626568112847784632374),(560,1121520015293800605),(562,15100805273),(564,1022419930287661190),(567,13356163207),(569,1094477526070509718),(578,990912328102273183),(584,7158178969948368552070),(585,8965964399369407094918),(591,67103352657642289470496842),(592,1982691),(594,33853944816845430664478764),(595,136904030486741),(600,1657386792527913059),(606,2031845),(607,932332544376094855),(608,11585118260681968443421),(609,75264524673627466696622253),(614,131957033337000),(619,1982567),(624,130305953980587),(626,37782879876059936313434141),(635,1094506113641406611),(637,9003105611335123452051),(638,2515288693821595256373964144181282),(649,1425454),(652,999917878626599112),(673,136355549462640),(677,616563056527146654773972230279),(686,1121499123834757255),(687,36272091640008663909163026),(691,139104530219221),(695,932341340871843994),(699,1135043461982617780),(702,132506923385005),(708,120411020255379),(711,2398346975798534291481),(712,596759038323855116732902801568),(715,842260551895662620),(719,133605159592083),(724,76170960549704534508036118),(735,1012672734756945604285812719641),(736,14315123789751604543522),(737,14942159955973048975366),(738,12765709902292852555850),(739,15089887040847405711394),(740,1139547611231699154),(742,3514655),(743,1094507216642728117),(746,3449113),(747,72544183234950541930258463),(748,120960977428627),(749,76473561110659443088392348),(751,122059616608403),(755,16712106137),(756,3547423),(757,36271464338120168576663576),(758,986402128519151755),(760,71939277553793149131014283),(761,8191142586633432547467),(762,3186987),(763,70730351788226114403623059),(765,481920898283561007),(767,3481903),(769,3547439),(772,986388934379659398),(773,8191286716664982528139),(774,3383611),(775,3947895998188370501658),(776,932332544376094859),(778,999917877820973194),(779,80273610948675),(785,711649014735487006),(787,80273610948710),(789,1080944184179867760),(790,71939498824640145560690827),(793,3383631),(794,136905506881749),(796,8634076146574324023435),(797,8191349778057432096910),(798,13356005721448725102666),(801,3514715),(803,16912924796),(806,3514721),(807,1116972981198831736),(810,116009685147786),(811,1121529362753675410),(814,4169450608248966889514),(815,3416427),(816,4206308057702352912402),(819,103366643630123),(821,1917155),(824,1139544862318485724),(825,12215091228),(828,36272091640008665385680948),(830,70729244407042865610743839),(832,37782879876059936313393181),(833,1013431976446238923),(835,7018308004812538888719964559761467),(836,626472622171621151705660981442),(837,173177041051677),(838,41874576557865098696580131602163679366),(844,684627416971264024),(861,1292583126337929242),(862,133605831188693),(867,12215058456),(879,133605831123122),(880,1094495120471482569),(894,16040878287),(897,8191178609932020826246),(899,4503157976597392033060930657566774),(900,837749804301860922),(901,864771402066083904),(902,1049460773465243854),(904,927821796849270862),(906,981864992377716826),(908,122060623487182),(911,355825057190371354),(912,74962293200714910062469318),(913,1414190210337841178),(914,1085498366912733360),(915,128106930692230),(918,5132066196407620016681475903127746),(919,139104932790453),(922,8892380082308551925930),(923,76473745596118427655225504),(924,8080520683831348682891),(926,1139547611231699095),(927,8633923006042299809964),(928,9298262528114126389383),(929,75264635282036515013247170),(931,616567590109691214169331998873),(944,355825057190371350),(954,837755300987322429),(958,409872651033993247),(971,557140121030885110659537952794),(972,194072191443003),(980,123617277192009961460531234),(984,15034073270),(987,98967590600819),(988,8264798946442771046479),(996,623997044324487271618218393794),(1009,14899159137),(1017,1441290432109576252),(1023,35737886253082),(1026,100954161428872561898938438),(1028,15973752991),(1031,1121529912576123015),(1035,8302025745497736192154),(1039,12550856851),(1042,1058466323049865370),(1045,1117024664017289336),(1046,3383583),(1047,21542199318),(1048,8412728729586524987545),(1049,1071978770997797003),(1051,292766964282376230),(1053,16644522042),(1054,1288079525166702614),(1055,783720354011013254),(1056,35737886253078),(1057,1695919),(1058,130856380915847),(1059,8264979067335235330075),(1060,3383599),(1061,981886980193509403),(1063,124806851911818),(1064,16106963041),(1065,131951999328286),(1066,1058466873409683663),(1068,130855776403591),(1070,68916594069877852527411339),(1071,1071978770997665931),(1073,100617059221639),(1077,131956429242426),(1078,76170591209462256254803999),(1079,8191340764260302307484),(1080,157236270161951),(1081,166033436925999),(1082,8965991420966902775942),(1083,14630723674),(1084,100615985512590),(1085,1441220604597854264),(1086,109413085282471),(1090,32341164021669329054703642),(1091,139104396075240),(1092,75264044999740252650471581),(1093,16712007833),(1095,35738154688534),(1097,106113543643278),(1098,75264044999740252650741917),(1101,2892097),(1102,3481935),(1103,132504104542368),(1104,4612208489316584267836),(1105,4612194984015327404092),(1106,3383643),(1107,73450582469827917707165878),(1109,3416379),(1110,10552519500444350283835),(1112,1134987379708313724),(1113,1085473625619144864),(1114,9335079445721964413122),(1115,1139531116141191322),(1116,8670987648569691291822),(1118,680079281887633434),(1119,122060556427459),(1120,1949855),(1123,819735405792378934),(1126,9335079443522806939842),(1127,3416445),(1131,136351656951838),(1132,139104933011672),(1133,1949921),(1137,8043262357376545972255),(1138,436899747295928380),(1142,842260551895662682),(1143,16644964558),(1144,8191142586083341156491),(1145,8191196638075298168971),(1146,14899765398),(1147,1982519),(1148,932341340804694166),(1150,132504104698031),(1151,1139547611231699122),(1152,35738154819622),(1153,15101190319),(1157,977349845126225949),(1158,8781650092015765282955),(1159,9335174029561348718773),(1161,71939277553793149131014278),(1164,837755299443515453),(1166,70730351788226114403811475),(1169,8412728728487886160066),(1171,25841073643542),(1174,837756402579324955),(1176,2040037),(1178,71939498982288675325993102),(1179,549711876443407409131537268882),(1180,3481969),(1182,1071985917487980717),(1183,94905289007684416478355482),(1184,35737886384166),(1186,4612208486566060326968),(1187,123314123386405014953541657),(1188,2031858),(1190,292766965087748122),(1191,990912328639144095),(1193,9187505493131281367234),(1194,175930249584669),(1195,35738154819626),(1196,562985691509022762),(1198,175930249584699),(1199,118761148833927),(1200,1116992773347090489),(1202,16912449657),(1203,9298244486775166017692),(1204,9150639005139001606187),(1207,932333094467453063),(1213,981870487519322139),(1214,1657461566566441068),(1215,626466576841461225469628711106),(1220,3481963),(1224,14698569910),(1226,122060489121946),(1229,999917878425231510),(1230,123708951306390),(1231,123709958037715),(1232,131954280882240),(1233,133605361270938),(1234,999912930287149198),(1237,7084252354570109820987),(1238,122059884912775),(1239,8412715218238961189014),(1242,8302034752697594962123),(1244,1026944424662892738),(1246,115462613680263),(1247,9187505493132019597506),(1248,7084387452663326171179),(1249,1026942225236975816),(1250,8412728729038447247554),(1251,972886382841372822),(1253,8781650092015765151883),(1254,1085489569880162502),(1255,1080977172749623354),(1256,113812541137055),(1257,136904298971296),(1259,1094477526070542490),(1262,76473450479740094625972418),(1264,1094496769940324502),(1268,8966135555399117086874),(1269,129207314800838),(1271,562985691508891674),(1272,122059885191318),(1275,999919527894032538),(1276,1094498968359362743),(1278,623994324130717167960246534278),(1280,1121520017173266582),(1283,1441220604597829661),(1284,16913465468),(1290,1288061931101593622),(1293,16644784218),(1294,3579082731499056414746),(1296,6715326495144419672203),(1301,16912449651),(1304,106115422724249),(1306,9298212957725321977899),(1308,15772401871),(1311,4612172457769041354808),(1313,194065882890262),(1314,122060287918215),(1315,1058467972115939526),(1318,12765561280206010277917),(1322,16712106209),(1323,136904298971356),(1326,131957033336999),(1329,1121529913046130869),(1331,226505905635416),(1332,3579082731499056414794),(1334,1139547611231781084),(1335,8781713157805322133643),(1339,1058469622188753101),(1345,8670969634721743126733),(1346,9298276039463033012434),(1349,16175161566),(1350,10588723865274370416666),(1351,8191340772507713495179),(1353,9150670557828278419656),(1357,123709823844559),(1358,1076448282543308939),(1359,27917541402),(1362,16711950556),(1363,123709555335328),(1364,133602944999571),(1365,15791237168294584082458),(1367,999886538786586759),(1369,136904298946765),(1370,1878069771875614780),(1374,113261912268854),(1375,123159128227894),(1377,563013731203162141),(1378,1139544860908806301),(1380,122060287819799),(1381,71938244396500788295458962),(1383,15101296856),(1385,15772426447),(1390,9335079443521531822237),(1392,14020088509751939129436),(1393,8929224050653963911366),(1396,16644292638),(1397,7158160957197448724614),(1398,4612208489316651565116),(1400,9335124487214856773802),(1402,8670969634721742938251),(1403,5132029044302060292531397067882630),(1404,1139516821147566234),(1405,436899747295649814),(1406,3579082729848245280797),(1407,1135043461982617789),(1408,1585335794821431325),(1409,183632065585222),(1410,8929066404872709161106),(1411,9335137998014745559241),(1412,851282596369686674),(1413,7637740263871517638790),(1417,15101296800),(1418,15101264032),(1419,133603213631654),(1420,3394610782210705539094),(1421,8412710713539151020189),(1423,1139544862318362829),(1426,1121521666105114818),(1427,136905372664009),(1430,1089990971155439762),(1431,1139547611030003880),(1432,842273746773524627),(1433,1026942225639629000),(1435,123709958062173),(1436,136904298832075),(1440,136905506881717),(1442,1094498968963309715),(1443,7784962898852928225354),(1444,1288059732078313497),(1445,1067475172176052429),(1446,76473745663674071132086466),(1448,1094478076094898330),(1452,1094477526070575272),(1453,1058467972115964102),(1457,139104932790485),(1460,1121529362753642697),(1467,1058467972115447947),(1468,1094496769738727571),(1469,1121529913046376658),(1470,136905506963669),(1471,8966117539350199099539),(1474,4612122917624927969311),(1478,175926223003677),(1481,131956429209654),(1482,626472622208523650349258932396),(1483,1094493470600011923),(1485,4612122917624928018491),(1488,27808651491857247890653210),(1489,131953609793590),(1491,113261912399926),(1492,123157516771382),(1494,1026919682631098536),(1497,14020088505352482938909),(1500,5132051337498636936644635561001099),(1501,35738154688538),(1504,122407096840658888262115334),(1505,8412728729037172129949),(1506,68917073752784910211891357),(1508,102816485294234),(1509,819754099772031030),(1510,1139531114798727325),(1512,133605831155925),(1514,950361788171845811),(1516,6899902026121131114550),(1519,1094478076094660755),(1523,601707171482019217629267410998),(1524,1121529913046163637),(1531,589326561720601409641400811574),(1532,157236269932573),(1533,999912930018713742),(1534,131956429013022),(1535,309519165923766777377276010522),(1541,292766965087682586),(1548,71939720181062681064857742),(1550,999914579822821510),(1554,133605831172274),(1555,133605831172277),(1557,8966135553747634798738),(1558,8929066404873044705419),(1561,117111881121927),(1563,1135039063399309484),(1565,102815075917971),(1566,87421308977176),(1567,73146875099734884410867846),(1570,132504104689837),(1572,16175194339),(1573,16175096030),(1574,71032730830600308289519770),(1575,1135039063399170237),(1576,73146875099734884410867855),(1577,873798944165191818),(1581,1008919579114479680),(1582,131956428636239),(1584,13825917006),(1586,16107618416),(1588,15033172023),(1589,15033876576),(1591,131956429406390),(1593,1008906378531954727),(1594,8264961062281769508903),(1595,1058469622188712090),(1597,1080987068085690422),(1598,1080987069697146934),(1602,74961665957367710313808022),(1603,1008919576832778270),(1604,1080987069696950302),(1605,123158188138560),(1606,131956429291584),(1607,12215107614),(1608,16107962470),(1613,73147797450454318183530630),(1616,986391134678106271),(1621,113262180704314),(1632,123158187860032),(1634,1085498363892572331),(1636,123159128309824),(1638,123159128260666),(1639,138552290541665),(1641,136355548954703),(1642,136355549659256),(1649,1080983771161567322),(1651,9298140883638609731611),(1653,132506722099376),(1655,100617260753031),(1658,96217939001479),(1659,1013431976446140569),(1663,8191178614879823151238),(1664,1121521666105172172),(1666,16107962574),(1668,986391685037899935),(1669,549707643542602090121847193734),(1671,119860592648282),(1673,16644816993),(1674,136355548954721),(1675,1139547611231781052),(1677,113259899133976),(1684,13826023521),(1686,589330793994077818007768629386),(1687,67103352927907749632868498),(1691,238056548720671),(1693,1657391190910009447),(1698,133605361385607),(1699,113257281798241),(1700,1121528814339752105),(1702,10604142622),(1706,136905372663977),(1710,8191345281055680061597),(1711,599230082440865975189643051208),(1712,9298140884736309698590),(1713,131951999180830),(1714,2842927),(1719,134704335896755),(1726,15772401839),(1730,589318098059168901528709841030),(1731,842273746303697030),(1732,136904097546441),(1735,16175055023),(1736,133606300934298),(1737,9298276039463032750258),(1738,837756402579759239),(1739,8191106557836413485191),(1740,129207314800782),(1745,73446855664506345747865631),(1748,606663767453115158639357902990),(1750,132507124932784),(1753,12282093703),(1756,13825351782),(1757,133605830647955),(1758,123152886448207),(1759,123159127662694),(1760,15033311334),(1763,1085496716705767594),(1769,13087727775),(1770,13355924648408021327914),(1774,8043492070650799120522),(1775,6715326496793754263686),(1776,37783211917454912755327005),(1779,589328374592853540312551121064),(1783,12282380441),(1785,1974479),(1786,9298280542513843822759),(1788,1949915),(1790,16242032718),(1791,8412728729038312980637),(1795,124806650757288),(1796,8412557571359201657000),(1807,134156727894235),(1808,9335052420824926757018),(1809,1012654900665982928595003260938),(1810,8191345281055143190685),(1812,8670969634171383144587),(1814,1090000867967975594),(1815,1094478076094898346),(1817,133603213631623),(1819,8412557571358731853959),(1821,74962034432815491925270559),(1824,73147797509002763210965142),(1825,8855491110951476633678),(1828,824254949747802251),(1829,76171182144862937689759914),(1837,623994324130726197704858771626),(1838,1139513522210095258),(1839,133605361016971),(1847,139104932995265),(1848,80273610948723),(1850,1491059),(1855,12483190842),(1858,139104933011688),(1862,32342160285471893740576790),(1863,1139516821147631786),(1864,80273610948663),(1868,8633913996085943459883),(1872,409860004838195231),(1874,98967590600806),(1875,16644685902),(1878,7084369466302363197462),(1879,463901001343295513),(1881,481935191867514911),(1883,1094500068474699926),(1885,16644964464),(1886,1139534415682797725),(1891,138555110088899),(1897,157240296464410),(1900,698126666081722410),(1901,131955220676705),(1903,562999985562935327),(1906,932341340804661275),(1910,292766413452714010),(1911,35738087579677),(1912,1139534415682314393),(1913,76171182131326297667141807),(1914,11584825526706189361181),(1915,86446387447727041670275094),(1918,1139547611231649980),(1921,14020647011082119643196),(1925,563008781655957551),(1926,11585037196439035723823),(1928,83017490464799),(1929,13825368161),(1937,157788307726395),(1940,1058467972115718283),(1943,1585335794821455960),(1950,226513958740060),(1951,103908211154966),(1954,25841342078998),(1957,15237573604870793191453),(1958,190771374579741),(1960,13825261665),(1975,131955221332032),(1977,9298140900131283918875),(1978,13825917025),(1987,564566551271195428713596698780),(1990,16644833376),(1991,76473450479738993235148974),(1994,136354475212879),(1995,11843629436221727883295),(1996,856725236946700783730016108570),(2003,873798942822842502),(2007,1121523864725569715),(2012,914274159763382298),(2017,1026919682966642856),(2020,16644243480),(2021,999914579823091862),(2023,8966144560946687983763),(2025,9335151511563211907253),(2026,265738219356938269),(2027,9298276039463033053394),(2028,16107069552),(2032,932356186828955787),(2033,16107118689),(2037,16644964449),(2040,136905506955477),(2044,73450545562826772181516482),(2047,8412728721340859170976),(2049,131955221250102),(2050,114852565058373786924490781),(2053,8855279415932480438384),(2055,62568811067091976142807174),(2056,133603750527158),(2058,113810192195719),(2061,41875550224940676663520618621694238746),(2063,12483739706),(2064,122060287369351),(2069,12765561280206010277919),(2070,35737819144217),(2071,3394610782212584628246),(2075,12886392896),(2077,14631223386),(2079,15704965226),(2083,12802864578875546091543),(2084,1135039055814991951),(2086,16644571200),(2093,873796744672108682),(2094,132503030833198),(2098,16644915306),(2099,16175194158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae1c384870075 0x5ae1458a5d1f5d 0x22c006800718a6 0x102c05b89bd0256) (w 0x5ac14741e192be 0x257c05b89bd0816 0x49c04584d70256 0x149c02d88588117)) (q (w 0x4ac0f081bc80b7 0x22c0048b2d0fae 0x257c02d851303b2 0xe4202dc0b7137a) (w 0x2d6c02d412786b6 0x26f459284d7076e 0x121c4af80b70686 0x22c3f687eb001a))) (q (q (w 0x2dc4de405b83b2 0x4ae2918a6e8117 0x5ae03b80731049 0x6f60038055201d) (w 0x29120ecc87d138d 0x396c27441e19fae 0x2c540648b1283d3 0x7ae13d823e8193)) (q (w 0x10f20fbc89b10f5 0x2a9468240a5814a 0xde01b806a83f3 0x2c6a0fdc2c51519) (w 0x1eb43fd80031b12 0x312c45341fd876e 0x192a0ffc3b70006 0x123c3ba80df81be)))) (q (q (q (w 0x101c5a687ed1026 0xa8c0fe81ff07ea 0x8fc2c187ad0ff6 0x1604035827b0876) (w 0x371c06b8fc283fb 0x158c2b2833b0e4a 0x1e4206bc51f0b32 0x8bc11b851304fa)) (q (w 0x3a9439281ff8b06 0x16642b185650676 0x35c81f83af098e 0xfac034833f1026) (w 0x1428f83870006 0x160c3fd87ad03fa 0x9ec2c0806b047e 0x14c5c286f681af))) (q (q (w 0x7fc752825302f2 0x19ac2e485531026 0x24d41fa903b207e 0x6ec20387ed0506) (w 0x164c2638003164a 0x1428f87ad019a 0x1fec2c0806b03fa 0x8fc06b840b0b06)) (q (w 0x4ac0f241ff84f6 0x7fc6e3826302e6 0x2c94599828306fe 0xa8c00180d70816) (w 0x8fc2c187ad0ff6 0x9ec0fe80050a3e 0x211206bc58100d6 0xd7a0ddc1bb164a))))) (q (q (q (q (w 0x1bdc289902b1aca 0x270c1ca805300aa 0x464419833b1b8e 0xeec1d881bb0c4e) (w 0x1428f80d70756 0xc21d81fd2076 0x1fec151858100d6 0x9ec11f85830f5a)) (q (w 0x14e40b981e481af 0x371c1ae85010afa 0x37cc7a841738a3e 0x2a942c187ed0b06) (w 0x35e13d823f01ae 0xcc420083b10a31 0x351c63241bb8006 0x160c3f6827b01ae))) (q (q (w 0x5ac42f862683fb 0x229c3358523104a 0xedc00189e11a8a 0x1dd406f8b0082d7) (w 0x204c10b8b1b0da2 0x102c5928b4d06b6 0xa8c0fe816b07ea 0x9ec3d687fb047e)) (q (w 0x160c3f6858100d6 0x3fc46c4833a81bf 0xc1db80df1566 0x9ec11f858100d6) (w 0x37e2c187ad0ff6 0x1ac06f80051549 0x36f413d823f0b02 0x160c3e580d718ca)))) (q (q (q (w 0xeec584416b84f6 0x7f62b085c90a9e 0x24d4133805d03c9 0x10ec56e848f0256) (w 0x141449e84eb14da 0x7f4335852306ba 0x40ec1518003057a 0x1ac2b0816b01be)) (q (w 0x2c9420583f50b02 0x8fc2c187ad0ff6 0x2b742ed41e584f6 0x102c20081e51dfa) (w 0x37c2c187ad0ff6 0x8fc2c0806b0ac2 0x15842cc848d04f6 0x9ec11f858100d6))) (q (q (w 0x79452a87ec83cb 0x8fc2c0806b0ac2 0x32420f2c27b0b06 0x9ec11f80d714aa) (w 0x25c41e41fd8b06 0x9ec2cd823e83ff 0x160c06b88508403 0xd740c48d2c8407)) (q (w 0x189c5cb833b099a 0x148c0958d7d108a 0xc27884f3207e 0x1fec06b8c650546) (w 0x794409816b0f5a 0x160403585630b06 0x7f413d823f0402 0x1dd44bd81668403)))))) (q (q (q (q (q (w 0x56c0aa825d0f22 0x37c81d82a30b3e 0x10ec2b281e51026 0x80c3f6849b092e) (w 0xc0fe823f0b06 0x59e2c0806b04f6 0x7ec4a282811079 0x160c0f28813058a)) (q (w 0x40ec07181fd0aae 0x7fa0fdc27b01be 0x1684363868f0bd2 0x7ec3c8820102c6) (w 0x126c21d81670dee 0xc10187ed092e 0x79440980df2076 0x9ec0fe85570b06))) (q (q (w 0x40fa0b3c58100d6 0x192c4678ae11472 0x101c3f68441091e 0x7f42ab816707ea) (w 0x40ec0b581e51026 0x160c632823f01be 0x1604035827b0006 0x3c2c38540d781ae)) (q (w 0x1cd206fc8b10032 0x334a0b3c521198a 0x5a429387d30a42 0x7a47258ef282d7) (w 0x12620f2c1df0a4a 0x7a623c8415138a 0x38920fdc479048d 0x164424c41fd88ba)))) (q (q (q (w 0x8061bb84fc83ff 0x1302101c4e10b71 0x2bc38542078d16 0x16e2104c023016e) (w 0x101c7e44213855e 0x8c2c1869a842b 0x2e5c08c86988433 0x88e5528fc8843b)) (q (w 0x1aac1118b270249 0x592092cfc9042a 0x17a10cc0530432 0x1a642cf8165046a) (w 0xac59c83950432 0x2f0c55386ad0676 0x211459381291536 0x49435082150a3e))) (q (q (w 0x129c7e486ab08f6 0x3f2410a81251536 0x872015c6ad09ae 0x1144002851f108a) (w 0x1aac0158acf116a 0xae10a847b0d42 0xac092c4d70d59 0x4a647c8d1a8057)) (q (w 0xfc210cc3431a35 0x1ab426b86c7004a 0x85423d80f70d32 0x207c3814025987a) (w 0x167c47b421da042 0x940a7821d0d36 0x87623d8215187a 0x874113d0210d31))))) (q (q (q (q (w 0x85423d8025029e 0x14c68d4025987a 0x8746c386c6843b 0xac3588025000e) (w 0x229459b8a4c804b 0x1a943498b8d0c32 0xfb407e80e70756 0x1a7c36380b510f2)) (q (w 0x11ec10a80250d3a 0x87601586b1043a 0x1a6c1f88e4107d9 0x85423d806b0b02) (w 0x82c10e8c3d004a 0x89e2cf8226804b 0x89c01281290a25 0xac358821508f6))) (q (q (w 0x30f40a7821d187a 0x1a62012c47b043a 0xfc41f6807b0432 0x85461e802b0d62) (w 0x96012821d08f6 0x11ec1618ebd0d25 0x125a015c69f042a 0x2444f0407b842a)) (q (w 0x20b4438813b0d4a 0x1a5443886a48253 0x866416869d004a 0x1b8404889c51ded) (w 0x20b410c83b713c2 0x85423d86a10d56 0x86609280250d2a 0x2574182802b0d6d)))) (q (q (q (w 0x1a7434f82190c32 0x8661628f028057 0x1a7401281290d29 0x4a6092847b042a) (w 0x14228895d0d6d 0x4a430c802b0446 0xae34f869d024a 0x85423d88bd13c1)) (q (w 0x4a601286950d3e 0x141c3803b0d8d 0xac23d8129043b 0x114c10e4129824a) (w 0x1a8a015c02b08f6 0xcfc048834f0ec2 0x27844e289a3067a 0x1a4c06a86a5081a))) (q (q (w 0x9434a86a10d56 0xac23d821501a2 0x1a4a094c129024a 0x1a7c09482d50056) (w 0x3ffa015c1250d6e 0x1144092800502ca 0x1aac015846308ce 0x11ec03d80250d42)) (q (w 0x9401186c6804b 0x2c9431a833a804b 0x1ee612806a8057 0x49619283210709) (w 0x1aa094c0970049 0x15a47e942158aaa 0x11ec2038518843b 0x89e19183290447))))))) (q (q (q (q (q (q (w 0x1aa114c00514d9 0xda445c415382a6 0x8b61db806a8457 0x1aa117c24f00d5) (w 0x153403542318a9e 0x8de2a8806a8467 0x1aa122c87500d5 0x14fc1df42478a8a)) (q (w 0x93e2b0806a8493 0x1aa128c3b100d5 0xeec0354253876a 0x9862a4806a84bb) (w 0x1aa12bc25700d5 0x96c03542638ac6 0x99e4d1806a84b7 0x1aa137c53f0941))) (q (q (w 0x27a4035427193f2 0x9de542806a84eb 0x1aa13eca6d00d5 0x14fc571428188e6) (w 0xa1e2b3806a8507 0x1aa146caa900d5 0x1b7c03542958d7a 0xac65be806a854b)) (q (w 0x1aa15bc40d00d5 0x2de403542d1969a 0xb665a0806a85af 0x1aa170cb5900d5) (w 0x2f4403542e396fe 0xba65cb806a85cb 0x2da2175c6e100d5 0xef403542ed8a7e)))) (q (q (q (w 0xbce615806a85df 0x1aa17ac53f187d 0x2fa403542f9984e 0xbfe29f8c2c85f7) (w 0x1aa181c53f18a1 0x2f7c035430f97ce 0xc8647f806a8627 0x1aa193cd9300d5)) (q (w 0x387c035432d9a8a 0xcde719806a866b 0x1aa1a0ce2f00d5 0x345c0354345962e) (w 0xd3629f8da88697 0x1d021a8cec700d5 0x14fc5ca43578a7e 0xd76742806a86b3))) (q (q (w 0x1aa1afce5f00d5 0x3adc03543699b22 0xdbe27d806a86db 0x1aa1bbc53f1c59) (w 0x2364035437b9dfa 0xe0629f8df486fb 0x37f21c1c53f1291 0x14fc16643858a7e)) (q (w 0xb1e29f82c6859b 0x1aa150c2a100d5 0x3fc4035425984b2 0xe4e5a2806a871b) (w 0x326a1d3cff900d5 0x14fc1e443ad8a7e 0xec65dc806a875f 0x1aa1dacfcf00d5))))) (q (q (q (q (w 0x36ec03543b78e8e 0x27629f809c8777 0x1aa002c00500d5 0x40440354217842e) (w 0xefe4eb806a877b 0x1aa1e0c53f1abd 0xbdc03543c58b92 0xf2639e806a85ef)) (q (w 0x1aa199c33300d5 0x173c03543cf96a2 0x97e29f825e87af 0x1aa01dc03b00d5) (w 0x14fc32b41c5838a 0xf6e21b806a87b3 0x2c121f0c49300d5 0x14fc59643e38a7e))) (q (q (w 0xf9e407806a87cb 0x1aa1f7c4f700d5 0x2dec03543f794c6 0x4de09b806a87f7) (w 0x1aa06dc0db00d5 0x4bc035404d809a 0xe001806a825f 0x1aa067c0cf00d5)) (q (w 0x75403543d587aa 0x10366d1806a83ab 0x1aa0b4c16900d5 0x654035416b82d6) (w 0x108e4f0806a832b 0x1aa0f0c1e100d5 0x64403541bb8376 0xae015806a8323)))) (q (q (q (w 0x1aa10ec21d00d5 0x12241f8406b8452 0x149c2908c6e8453 0x101c11f44298352) (w 0x9c30a84290857 0x6a624480070352 0xa3a014c3dd0051 0x9220d4c0b30352)) (q (w 0x6a473a43dd933e 0x140fc823e8853 0x149c29081a90852 0x6a6244805701fe) (w 0x2302014c0291909 0x3a3c0f241a98352 0x2b2c0bc817b046a 0x77c29280f701f6))) (q (q (w 0x9bc0ca4429824a 0x149409284a90c5a 0x4960ef84291792 0x2be40928a8b03c9) (w 0x6a424481df0852 0x379c6a4823e824b 0x148411a8dad0046 0x6f46c241df91fa)) (q (w 0x274402e88f90a4e 0x56c4e941e58352 0xd468284298912 0x77e01181e503be) (w 0x6a4011858117b1 0xd440c341e583be 0x8760bd821d05f6 0x85409e82af0615)))))) (q (q (q (q (q (w 0x5ec191819311ea 0x7942448d8f043a 0x4940ef80f701f6 0x111421f41938352) (w 0x3a3c11888b10aae 0x402c0c9849102f2 0x2c2c38881e51b1e 0x165c476817b0032)) (q (w 0x77c06880f701f6 0x660d48489024a 0x2f62092c48919fd 0x3dc07d81251d22) (w 0x8b41b841938352 0x47c139808e83bf 0xfb403f80c507a6 0x30ec12d831304ba))) (q (q (w 0x189c03fc489015a 0x64c0d485830b02 0x31609288c6811f 0x47e0c98e7500fd) (w 0x954598821f0575 0x314056814f023e 0x64c0d48489011e 0x210c6c78d04811f)) (q (w 0x14400c868d02aa 0x77415c82bb0be6 0x6a40c9808f1c92 0xf2411f40198912) (w 0xbfc2de808500a3 0x64724848911e6 0x23c200cc193011e 0x23c40ba408581ce)))) (q (q (q (w 0x15e244805711ea 0x1e4c3c386810d85 0x15fc6e08fd8811f 0x5d60c58b2e823f) (w 0x168a0c9c0231ce9 0xcbc1c541a989e2 0x87603c823683cb 0x8fa10fc41705b1)) (q (w 0x1d6423f81551112 0x205c3a942558e9e 0x20f2139c0d101c6 0x114c19f87531592) (w 0x101c41684971786 0x1d3c3ac895d0c32 0xb6623e82550dc6 0x2a9217fc47d1129))) (q (q (w 0x1d2c16c876508ce 0x1d243a7875905fe 0x222216cc75f174e 0x114c002430b88f6) (w 0x11ec20384970627 0x2f121c5ce7506e3 0x27bc3b243c9964e 0x104424a833304e6)) (q (w 0x22241e48413137e 0xe2c23e82ff0e96 0x1b8c3a7875905b2 0x8fc3a48e7504aa) (w 0xb6623d8ef084e7 0x8fc3ac874f0615 0x39d41b8823e8617 0x11f420383c88667))))) (q (q (q (q (w 0x1d3c3ac823f0666 0x8fc23e8a568667 0x2b243338f448717 0x1254091811b067e) (w 0x1d3c3ac838b1786 0x11f418582550dc6 0x2e9c13989030e56 0xfaa08dc3330ebe)) (q (w 0x42c18242558902 0x1d8c2bd875a8217 0xeec03a836c84e7 0x8fa03ac2f300f6) (w 0x1d643a782f3964a 0xc2e001822d13ee 0x1d54228842704ed 0xc2c1758751073e))) (q (q (w 0x9d421989f70676 0x8b4001874f06d2 0x27da13ac7590cd6 0x9dc2278b4b0426) (w 0x8b400184071372 0x9ca109c2e500f6 0x2c02172c22d078a 0x1b8c17287651486)) (q (w 0x10cc4a786bf01a2 0xc1f980911aba 0x84c3aa83f5045a 0x1d3c3ac8075056e) (w 0x231c714827485cb 0x1d3c4fb8b25065a 0x1ec12d822d0006 0xb6a12dc75900ea)))) (q (q (q (w 0x123c32480ff105a 0x40c187832d07ea 0x8b413b825b01a2 0xa5421d875900ea) (w 0x26bc2f48ed284eb 0x9d424784590ca2 0xcb41fa82130eaa 0x40c07f830f0dc6)) (q (w 0x1d411680030e9e 0x9ca13ac43b0eb2 0x34413a425b84b6 0x84c55f425b84b6) (w 0x40c187832d0686 0x1d412d843305ca 0x8b400187590e9e 0x9ce38f875084b7))) (q (q (w 0x1d643a7836105e5 0x96c335832d042e 0xcec1ad827284eb 0x8dc19e834707a2) (w 0x1e437183f30846 0x9d446380f900e6 0x10cc1a780d10082 0xc3ac874f042e)) (q (w 0x9e45d44079845a 0x1d4403c874f0eb2 0x244056823a84e7 0x10bc1b3836d02f6) (w 0x123c32885e904b6 0x1d3c3ac82790eaa 0x9cc03c843b07ea 0x3e4371423b8322)))))))) (q (q (q (q (q (q (q (w 0x34442f813902f6 0x24d40c8823b04ce 0x19442f4825b0006 0x1d6413c8755091e) (w 0x1e421d83f50e9e 0x96c13986fd04e6 0x20942918bf68477 0xcb412d822d0cd6)) (q (w 0x9ce001823b0846 0x1d94228888718f5 0x13c42f088cf1766 0x1b8c35f84eb142a) (w 0x3f4067835f0e92 0x10bc03988c71c52 0x24419680790876 0x9cc38687510846))) (q (q (w 0x1ce11680030476 0x5ec05687610dc5 0x1cc133834f06d6 0xadc19e832d04b6) (w 0xc11d84230122 0x96a039c2730ea2 0x2e8a039c0730cd6 0x9cc3a880731892)) (q (w 0x26ac3cd407384b6 0x1a1410c40798196 0x7c60f881ce8477 0x218a12dc9310979) (w 0x27344294273816e 0x121c311803d07d2 0x14b213ac01d00ee 0x51c55242db89e2)))) (q (q (q (w 0xbce5fe82e595d2 0xfa42438275072d 0xbcc28f82e50de2 0x46442e89cc84eb) (w 0x73a08cc25b090e 0x12cc2fa852d09e6 0x25743b987770b82 0x12cc16d42e582de)) (q (w 0x16a4409852309d6 0x21cc523906485b7 0xb9416d837d1076 0x9a401681b103de) (w 0x20fc02f89271e8a 0x24e41058307060a 0x20b430c85e50bfe 0x90411241b18276))) (q (q (w 0x19540bb81830282 0x1dc191852700aa 0x5061ef895f0046 0x7be3c4867d0ecd) (w 0x2441c785230362 0xec289895f0046 0x20820d8c487070e 0x223c75d82c506fa)) (q (w 0x2440d887950ef6 0xe1c01d89cd0046 0x5041ef822d090e 0x6c624389cd04ea) (w 0x1ddc11581c90831 0x4cc112c26f0afe 0x249c7a281970706 0x144c02f81b10506))))) (q (q (q (q (w 0x121c04889cd0282 0x50613a83df12be 0x9441ef85990705 0x5061c88141079a) (w 0x1e440f7857f0075 0x72483241b18046 0xae46b785991076 0x249c15e81970512)) (q (w 0x1aea0f7c88f1e8a 0x7bc0d8422b81c6 0x3e9c1b380430082 0xe1c29385230a26) (w 0x8ac41e40418646 0x50402083968087 0x9d424383df12be 0x3e9a020c09100ee))) (q (q (w 0x1dc1918041007a 0xfa40a083df12be 0x1e406587668083 0x32e0208e7480f3) (w 0xea46394141845a 0x319428981b1924e 0x46413a8091037a 0x10419183e904a2)) (q (w 0x2c6481d41198196 0x407c817903a837b 0x2243aa41ef8756 0x407c81d80d706fa) (w 0x32c08c81ef047e 0x1041ef814104ea 0x35c80f40898122 0x35e74888c68197)))) (q (q (q (w 0x144c0dc81b118c9 0x24406b801d17f6 0xfa4243804100ee 0x1122044c08904ea) (w 0x10403b801d1d22 0x4661f4848717f6 0x6c624389b50721 0x6c41c8868306e5)) (q (w 0x7402f41b9890e 0xfa41ef81190372 0x65438441198112 0x1df402f8ddd0492) (w 0xff424b815f0796 0x2d6c1c78715069e 0xf7c24383ab13d6 0x188c02080b907d2))) (q (q (w 0x22408c8523003a 0xe5c12d832300ee 0xfa424381190a46 0x17e020823e803b) (w 0x6240ae82fd0e7d 0x9840a384cd037a 0x9241db821f06fa 0xf2c2f3859b0282)) (q (w 0x148c28f815f0876 0x2442f8849b092e 0x2e467b83e90756 0x1dc020801d000e) (w 0x17c24383df0112 0x104293890c8083 0x7624383e9003a 0x11d2020c48b0c15)))))) (q (q (q (q (q (w 0x19ac124837900a2 0x50c1e583910362 0xfa424d849702aa 0x74245807707be) (w 0x126c0a1839680a3 0x14429183df07d2 0x7405a801d0916 0x17e05a801c80a3)) (q (w 0x14602f805118d5 0x122c1cb803d1d21 0x7403b80b307d2 0x272c46340898a3e) (w 0x122c03b80b307d2 0x22428f805f003a 0x17c1d48c648113 0x35a028c08900a2))) (q (q (w 0x3f8202fc05f00ee 0x14600e805107d2 0x7402880b300bd 0x1461248004803b) (w 0xcea02fc4c71115 0x96c45a407784b6 0x2e612d84028113 0x26e206bc25b1199)) (q (w 0x96c00a411984b6 0x4612d8010802b 0x2c92005c25b0015 0x96c396414184b6) (w 0x51e12d89dc8287 0x2c6a0afc25b05a1 0x96c39b419584b6 0x6e612d8bc48363)))) (q (q (q (w 0x25fa0dec25b15b9 0x96c68041ef84b6 0x8ae12d8e08843f 0x26ba120c25b1c6d) (w 0x96c1b6424984b6 0xa2612d888884eb 0x1a22168c25b1759 0x96c1da42db84b6)) (q (w 0xbce12d831e85cb 0x2712185c25b1525 0x96c6ff430f84b6 0xcce12d8bc2863f) (w 0xc0219dc25b1f0d 0x96c418430184b6 0xdb612d8952868f 0x4ba1c5c25b0a95))) (q (q (w 0x96c066412f84b6 0x7a612d81e8819b 0x3220fdc25b03f5 0x96c01540c984b6) (w 0x71e12d81c68057 0xbfa1c7c25b0761 0x96c49142ff84b6 0x1d612d8074872f)) (q (w 0x9e2109c25b0425 0x904099425b84b6 0x1e720c7c18f0483 0xc640ce4279873e) (w 0xc642e2419d8636 0x3b9437443b18636 0xc6c18c819d084a 0xede1cf87a4876b))))) (q (q (q (q (w 0x1e921e4c5830f55 0x9ec06543cb873a 0xf363be86e88197 0x1b121e8c0051549) (w 0x40c07987690c1e 0x1d34011878301a2 0x1eaa1e9c7af0792 0x1d8437443e98af6)) (q (w 0xe9c04880b50f3a 0x8b41c68ab31402 0xc6418b83e90f76 0xf243a68479062a) (w 0x50e22a8142871b 0xe9e3d9838d0795 0x4e416b882d1e79 0x1824374885f0c2e))) (q (q (w 0x20941cc843b01a2 0x1d34291836510aa 0xc1c687a50792 0xe661d3879d045a) (w 0xcc02283d30e61 0x22c30b836704ce 0xe9c3ce839907aa 0xe661e4874d045a)) (q (w 0x147c1b3885f04cd 0xeda1ccc0030732 0xe661cc879d071a 0x5041d3c57b0f75) (w 0xc5406d83610f56 0x22c13c4361842e 0xe343d283c90e9a 0xf5430b4279845a)))) (q (q (q (w 0xf243a6836104f2 0x2bf436242798732 0x40407783f50ed2 0x8c3c182d705ca) (w 0xe343d283c90e9a 0x41216bc43b0006 0x9d4140824908b6 0x1d3430b89ad016e)) (q (w 0xe6411680030792 0x92613c82d704f2 0x9d41f9846f0c11 0xc1168249016a) (w 0x502124c3c90e9a 0x9e6127837d163e 0xe1c4528f3d00d1 0x9e421d8005083e))) (q (q (w 0xc5418c857b0f76 0x1eac12487a10636 0xfd410c40698f4a 0xe240e28f2f0ed2) (w 0x8c3c18319062e 0x110400183c90e9a 0x1a143248641113a 0x9243d083b1114a)) (q (w 0x12e0258218838b 0x1efc1f481c50f75 0xe9a034c7a500d2 0xc5428f800504f2) (w 0xc2de87ab0492 0x107c452823a838b 0xc642038acf0876 0x1d3401187830636))))))) (q (q (q (q (q (q (w 0x1a412487a10792 0x1da41d381c50f7e 0x2a9419342198f56 0x19ac1c383d7000a) (w 0x95c545803b0b7a 0xc03481c50432 0x1a612483c90e9a 0xf2c124838707a1)) (q (w 0x16ec01d80690f66 0x7160b483c90e9a 0x1eea10cc47b0075 0x7160e2823b87d2) (w 0xc6c18c80530799 0x7143b482490f42 0x148c0b442d78f3a 0x21e437443158f3a))) (q (q (w 0x190c212819d01a2 0x185c26e82d70cc6 0xc543d783d50392 0x1da418d831d0632) (w 0x16c12487a1038a 0xb5e3ce83c90e9a 0x190c36282c31555 0x39241da808501a2)) (q (w 0x1da40118783016a 0x1e7412487a1038a 0x2161e4874d0006 0x18f4278834b0f7d) (w 0xc7418c87af0836 0xaf479480690f66 0x190c04889891556 0x67407180430c82)))) (q (q (q (w 0xc6c18c80850dd2 0x9243d081c50ed2 0xb5c39880030f3a 0xf52021c3c90e9a) (w 0x185a042c0031afa 0xb5c39880850086 0x1e741e4874d00b6 0x1a43d983a10476)) (q (w 0x1a62bf87aa8087 0x10a042c2c31de9 0x1574168404380d2 0x1424b4069831e) (w 0x10c0498e22833b 0x8ee2bf8790838b 0x4134124c00504f1 0x8ec20e83870f0a))) (q (q (w 0xdc466042799342 0x1e6c0478387209a 0x8ec268838704f2 0xc8c575408f8392) (w 0x3c40768469042a 0x13b2076c33704ae 0x2a2c62682b9189e 0x3d12078c1e306d6)) (q (w 0x3fc55742798122 0xfcc19f81528587 0xd9413342d784ba 0xc5e0488f3e862b) (w 0x39400780091a15 0x29dc08c40ab8156 0x6c2072c22d01b6 0x9640bc41b188f6))))) (q (q (q (q (w 0x15fc2c1807300f6 0xc6e2918af08633 0x18aa18ec4070a85 0x1e521b0c1010206) (w 0x1bec06880231dda 0x1b54080877b01f2 0x7ba077cc6501de 0xb9207cc2d706ca)) (q (w 0x3be0778c651fb2 0xb5e2458a3907a9 0x16f21b8c4071d75 0x8c632438d87de) (w 0xe9e04f83ec8733 0x170a0e1c0430385 0x10c13543b18086 0xed6021867884d7))) (q (q (w 0x66a1dbc0431781 0x10c252419b8086 0x20602180808793 0x6a1e5c043128d) (w 0x10c2f5401b8086 0x10e0218446879b 0xf4e1c3803b18c9 0x2bea076c0ed077d)) (q (w 0x9d421980910876 0xcb41fa822d0006 0x304089848e87ab 0x178c41685d50c92) (w 0xa4c04b858f1692 0x95c05b82908183 0x29c4de8eda8227 0x3d436a80c10d62)))) (q (q (q (w 0xe643ca83d501a2 0x1d7c19683f50fe2 0xc11689ad0226 0x29c16186fa814f) (w 0x3b6a053c0030322 0xd84315843906ce 0x8b400187f1014e 0x1d843e740a781de)) (q (w 0xc3c12a82eb067a 0x10e4219834f04b6 0x8b405380030f6a 0xcb405b831c8183) (w 0x24405380c106c2 0x1bec05a8c648183 0x39433540c18182 0x304211821304b6))) (q (q (w 0x29e00187b5014e 0x3060018371033a 0x155c4108ac30da9 0x150c52a837d0372) (w 0x3041c3899d0432 0x1f841cc87950f6a 0x3060018371014e 0x3414077c00307a5)) (q (w 0x140fc40c18182 0x150c1e88c5c8227 0x29e05380ef0f9e 0x2d41f08f3f0df5) (w 0x30404880a7016e 0xe42053c3990f2a 0x280200fc027003e 0x4c40ae40c188f6)))))) (q (q (q (q (q (w 0x576240842281df 0x77a0dcc22706d9 0x7421c41df8902 0xd9c24180fd0bda) (w 0x84e1b3826683f3 0xd240e382f102c9 0x4c228863b04ee 0x3c07989370046)) (q (w 0xcbc0fc83870076 0x3664241866b0662 0x71e109822d0072 0x11dc1e28feb1f19) (w 0xe5428f866b038e 0xd9c19783311b32 0x3c07989370072 0xe1c01d8213045a))) (q (q (w 0x1de20e3c48303f2 0x1d9c3bd87811146 0x1a142d287f28433 0x864153860d0c32) (w 0x8cc10a85570486 0x4ac42f866b0a3e 0x24dc21d80d11696 0x7bc03c81f9001e)) (q (w 0x4c1168367038e 0x120c1c3803b0046 0x19aa113c21301e6 0x89c03b829516ee) (w 0x3cc49b81c70072 0xec109822d001e 0x4c24181f9070e 0x1bdc4968bba838f)))) (q (q (q (w 0x1e2c5dd86f083f3 0x1e6c5dd87008427 0x1b941128c0a844f 0x3440e380230dce) (w 0x3445dd423381fa 0x13aa12dc23304ab 0x233c2a085230352 0x7242f082070f26)) (q (w 0x1d9c36181210272 0xd9c113823304b6 0x3440118079038e 0x144a07ec0fd007e) (w 0xce01980fd008a 0x1160e3822512ad 0x1d9c36182251fa9 0x35340e38023008a))) (q (q (w 0x71c02980550a26 0x7e2022c02300f2 0x1e411d857f10f2 0xcc02281c70046) (w 0x11600e82f48067 0x3c00384830872 0x269207ec1c706ce 0xd9c02ac48300aa)) (q (w 0x6a407980fc8353 0x228c51540338066 0x6a620c8fd91916 0xae40eb82c10705) (w 0x10ec01181a9057a 0xc3a0d4c01d0516 0x76c0d441d7933a 0x740eb826f01e2))))) (q (q (q (q (w 0x40c1b38435151e 0x4c0e380330906 0xfc40a083828067 0x22dc19c801d05e6) (w 0x4c2418103151e 0x3c601981c706ce 0xcfc31d40fd81fa 0x10c206bc48301ae)) (q (w 0x1c24180d7008a 0x71c1b3800f0026 0x3f401c80f10066 0x10e2019c36700aa) (w 0xcc1b384831322 0x11401c8d98808b 0x15673a80748073 0x11408180390cd6))) (q (q (w 0x8b421940338066 0x1160ea80748073 0x2c9a03ac57f0009 0x5ca015c02b0282) (w 0x209a06bc5010256 0xaf404340f18af6 0x21e011879b04ae 0x95c19b83e10515)) (q (w 0x144a043c08701fb 0xaec0df81dd106e 0x65c45882bd01f6 0xa341a2833701fa) (w 0x1e6c12b80870e02 0x39c03c40878046 0x5640f4412b81f6 0x15ec552882682e7)))) (q (q (q (w 0x209a03ac81300ea 0x35c35b829f0056 0x1ffc03c881b068e 0x240c2898bbb1d66) (w 0x1e6c3e0807508fa 0x3dcc3f387810046 0x20243808765010e 0x1c02015c27b0a3a)) (q (w 0x1f9c04387811d66 0xdc289802b1036 0x1e4673888480eb 0x6a63cd87810db6) (w 0x6a40aa828901e1 0x144c03a847f0f82 0x204c015881b006e 0x3cba015c0870046))) (q (q (w 0x1c8c2d340378796 0x27043c940758592 0x3c66cb8b0a810f 0x231a063ce07018d) (w 0x15fc31383db0b06 0x88c3dc41a98c4e 0x1c44315857b0f7a 0xc8c19485270a42)) (q (w 0x188a0e3c62702ee 0xef46e9870304f2 0x6a40e385130afe 0x189c0bb81bf0b76) (w 0x15ec11187bc8353 0x71e31383230652 0x6a4313857f02d1 0x22fc22e886e8353))))))))) (q (q (q (q (q (q (q (q (w 0x33bc00b81a883af 0xe140014107820e 0x1d9a0edc39f090e 0xa0f4c78901c6) (w 0xe23d81db06aa 0x416a012c0250d4d 0x8e40db41db932a 0x7fc2028407019a)) (q (w 0xc553851f1626 0x33428f81a0819b 0x52a066c003070e 0x8720a5c32b07fe) (w 0x5e419341a184ba 0xf941f941b782f6 0x9da0fcc0030452 0x98c11b41ff8cd6))) (q (q (w 0x741f5420784a2 0xc4ce833f043b 0x89e19f8076844b 0x76e00181db1941) (w 0x9f2119c187036d 0x59c0f3425b8a0a 0x40fa0b3cceb0e6a 0x74428941e78046)) (q (w 0x98e16a8bba83a3 0xfea0fbc1f71e5d 0x8c55e425384a6 0x9de42387d684df) (w 0x5be0b8816f0419 0x40120b8c0231725 0xc6c74279919e 0xa260018d7c84fb)))) (q (q (q (w 0x1afa148c0031471 0xa2428942c19dde 0x15e47ca82cc8513 0x10e1e580428587) (w 0xb261cd82970b8e 0x2062166c0030b79 0x5ec03d41cb8396 0xbbc31c82eb82f2)) (q (w 0xbbe001822d08ba 0xbc600181d706a1 0x5720e5c1cb0efd 0x218c28942f38812) (w 0x34ec0f98200863b 0x1a5c3568299053a 0x7ce14f86b10d52 0x806199831f0449))) (q (q (w 0xa6641d80e31435 0x209c36c845d0071 0xa7600180d301a2 0x8b44098e211259) (w 0xa7400180d10af6 0xe0c09882991076 0xa7600187e28533 0x19c42dc82471f1d)) (q (w 0x46c3aa424789fe 0xc2e583830a863f 0xc123c4ff048e 0x72c25a8dd4864f) (w 0x17fc193906512d2 0x21c42f085e50cbe 0x1f9440887d3000a 0xc68941cb8a26))))) (q (q (q (q (w 0x1c8419f82da8653 0xc28f866b050e 0x1fd4112808885b7 0x35c1938329028e) (w 0x363c3de81cb05b6 0xc6c1cb40d78006 0x3a8408a81bf08ce 0x1ef40a3c5131776)) (q (w 0x335468a87f51206 0x144c71d80d70fca 0x335468a87f51206 0xe0c41380d70fca) (w 0x91a06bc83b0532 0x72e00180051b1e 0x72c2bd88e320c9 0x37cc0018d8f0a26))) (q (q (w 0xb643f641cb8706 0xc1c08a81f3073a 0x3a9c75d857b060a 0x179441689390c32) (w 0x23ba0f9c13909a2 0x89641d80d70396 0x15ec3f687ad028d 0x51c7599064828f)) (q (w 0x3f8c3f689030a26 0x35c0e5857b0fba 0x259411282991076 0x13fc18540d781ae) (w 0xaac03d41478006 0x22ac0a3866b20ca 0x144c11681390bc2 0x1ea0a3c0031b1e)))) (q (q (q (w 0xcc116808b02f2 0x114407241cb8726 0x8940f9882a844b 0x144c4b482be83e7) (w 0x7041f9416b82d6 0xbbc10b80b7069e 0x22ac04286d108ba 0x90c11681390bc2)) (q (w 0x15ec001866b00f6 0xbc475381f302d6 0x3e2042c1470262 0x72c335817b109e) (w 0x8b404280330116 0x216001813105e2 0xc10a863902f1 0x20ec0428a0881f3))) (q (q (w 0x8fc06b82990706 0xcf47dc8216810b 0x36544f883f3032a 0x1dfc76f87e481af) (w 0x38c43b4147810a 0x27bc41d416b9076 0x51e042814702d6 0x193c22b836b03fd)) (q (w 0x804189416b8db2 0xa742bd892d0fda 0x99c01c80b702d6 0xbc411682e504ea) (w 0x1674069800301a2 0x20ec09881470706 0x3c8c09a4039810a 0x9d406b8c1c82d7)))))) (q (q (q (q (q (w 0xbc41c3816b0122 0x35e001822d0262 0x10ec1fa855715d9 0xc5442a815d0342) (w 0x22c335884f0c9e 0x35c3e980330396 0x8b4162813105e2 0x39421d85a48117)) (q (w 0x1ec11b866b0aae 0x22ac46782a70486 0x1fd454f80d7845a 0xb1409882f10116) (w 0x24417980248117 0x178443d8135053e 0xa743f680d70c36 0xb1409882f10af6))) (q (q (w 0xe0c41d80390116 0x9611f8147010a 0xe605c899b00ed 0xa3c11781a50479) (w 0x1c6423b40858516 0xd7c0678937074a 0x22e001822d001e 0x34c21984530d85)) (q (w 0x4132067c00301a2 0x5bc0404025804a 0x9dc09640d38c06 0xbdc12440d78ee2) (w 0x32ac2068ccf049e 0x54a072c0251e26 0x39468740af815e 0xe141ce8fd881cb)))) (q (q (q (w 0x10343ea412d81ca 0x96c0a0837c826b 0xe743da8821028f 0x51c09a4153881a) (w 0x273c00281530f3e 0x4d609680e5004a 0xf140d283df051d 0x3a32097c37d025e)) (q (w 0x4c440a8687208e 0xb14220839d01c6 0x19ac1fb812f2092 0x202a071c005139e) (w 0x84440284b71d66 0x21c42f285ff113a 0x38e4e780e30a26 0x1f540178e430185))) (q (q (w 0x42c25d835c82a7 0x1ac1bd84f1057a 0x1407187cf02a6 0x3940128135139e) (w 0x1ae0728ce3025a 0x15fc002814701ad 0x1ac3f687a7004a 0x14097886c81af)) (q (w 0x3acc28983f70fae 0x35c33587ef06aa 0x9403587710fae 0x1ac6358f7500d7) (w 0x35e2058b2680d7 0xda44fb81410b35 0x1d0a071c003045a 0xc116824f02be))))) (q (q (q (q (w 0x1d8419e82b681cb 0x27dc1a780910282 0xc116843904ea 0xcf458182168217) (w 0x1e7c071412d88b6 0x3943ea82c504aa 0x1652097c76d0f3e 0x4bc01241358e1a)) (q (w 0x4be0358f13073e 0xd520a9c0d10425 0x1e9c072415f825e 0x1e9c0a9810a82d7) (w 0x1fdc16281310f8a 0x94035815f02d6 0x1d52035c12f0ee2 0x2a0a097c02304de))) (q (q (w 0xc7c35f41318006 0xc187849882a7 0x5ae065817082bf 0x8c11a852102cd) (w 0xe7c3a8800302cf 0x5be0b580230196 0x32c02a81f50ea5 0x8c33581e702de)) (q (w 0x31ac001816b1516 0x156011901f0046 0x2e410e80030071 0xe60018077067e) (w 0x64c01180cb00e5 0x5ae56980548173 0x2e40c9842b0339 0xc02a802302d6)))) (q (q (q (w 0x5be1e8823e82d7 0x59e001816b02cd 0x15401180cb0235 0x11145ff814482f3) (w 0x40ec1be86bf0c8e 0x319480f903f0856 0x8c73a823f0196 0x5e4077816b00aa)) (q (w 0x32c801417b8172 0x5ec0cec023032b 0x1d44215879682f7 0x686065875d0ea6) (w 0x48473782cb0c8d 0x1d2435f8e99047e 0x5ac0b385130196 0x6840bc817b0046))) (q (q (w 0x8c05c817901de 0x156001816b00aa 0x17418480f11831 0x17600185270ade) (w 0x2e61da817f0791 0x15bc0c6803f00b9 0x36480d403f8a4e 0x64c0b4405d8d7e)) (q (w 0x36606581710a3e 0x3c600183b9074d 0x842090c0030269 0x36409741358966) (w 0x2f541e240d98196 0xc545412f8642 0x5a600183f082cf 0xfaa0b5c00307e5))))))) (q (q (q (q (q (q (w 0xc0a641718006 0x53e001814e829b 0x5220bcc00307d9 0xc38341498006) (w 0x5fe001891282f7 0x26b20c6c0030e05 0xc14141a18006 0x79e0018af48383)) (q (w 0x2a3a0f9c00305c5 0xc0f741f58006 0x7fe0018d2e83df 0x1c32109c0031839) (w 0xc71442158006 0x8760018d88842f 0xd5a112c0030829 0xc7e5422f8006))) (q (q (w 0x91e00183ae846f 0x20a12ac0030c71 0xc24f40838006 0x99e001902084b7) (w 0x177a0d9c0030365 0xc3cb426f8006 0xa0e00183c084ef 0xd1a14cc0030bed)) (q (w 0xc48e429d8006 0xee001803a853f 0x45a153c0030715 0xc0f041178006) (w 0xaae001834c83c3 0xf72014c0030051 0xc0fe42b78006 0x2ae00180aa83fb)))) (q (q (q (w 0x292165c0030719 0xc0eb40a58006 0x8c4b381ac8007 0x7242898521046a) (w 0x22458941ad837e 0x8d60028b1283af 0x104c0af42d982b6 0x694289415f954e)) (q (w 0x18e1058062834b 0x14a20eec1dd0a25 0x149c28942db8416 0x886110851285c7) (w 0x6aa0bfc20b02fd 0x82c17041ab8416 0xb9610582f485c3 0x144a177c20b0605))) (q (q (w 0x82c1b742f199de 0xbd610583ac85e7 0x144a17bc20b15ed 0x41c289427d84fa) (w 0x67e105819e820f 0xa7a0e9c1d30a25 0x82c0ec429f8416 0xc0e67a851283b3)) (q (w 0x144a184c38f0a25 0x15c289430b8922 0x6600c851280af 0x144a055c20b0155) (w 0x214289420b858e 0xfe01f8512810b 0x2e9a139c2730a25 0x1d7c16685230046))))) (q (q (q (q (w 0xb1e0b380230196 0x1b8c0ad874f0361 0x8c01a80d900aa 0x111402e41b18196) (w 0x6740af803f0ea6 0x1d3c3a481b10eca 0x1b8c0ad811b0d7e 0x36401180550196)) (q (w 0x1d4a01fc2c7006a 0x1d443b281ad0d02 0xfc0668e6f03f6 0x1d2401a82c70eba) (w 0x56c08d86bf0e9e 0x8c02a80cb0dc6 0x156646803f81b2 0x1760a380e50009))) (q (q (w 0x183432686850095 0xf24135404b8c26 0x35e06b81b8819b 0x3dba044c089159d) (w 0xcc40a140d9807e 0x50c11381708287 0xd6c0f741438282 0x3c20a1c143065e)) (q (w 0xb4c05f40f1881e 0x9b448740bf89e6 0x2b3a097c321025e 0x3941244005800a) (w 0x419c82e84c2828f 0x5c617182cc82bf 0x222012c02515d1 0x16140a5840705da)))) (q (q (q (w 0x9601f80248113 0x21a0cec1651629 0xfc8264087807e 0x39c08a8c0a835b) (w 0x2d4062861101a2 0x32c41d81c905ae 0x6b48328383004a 0x6b60b88291047e)) (q (w 0x7940148373003d 0x72c086815102aa 0x12fc4b7895f1866 0x2400680b100b2) (w 0x941c181ad000e 0x1e11f82910cd6 0x1c3358e75025d 0x1d7478580cb0eca))) (q (q (w 0xfc3a4874b0522 0x37cc00fc1710196 0x16601f823a8053 0x15fc0a183b90c4d) (w 0x1c148803300b6 0x15fc0e641438052 0x5c402c81430832 0xc06f40598522)) (q (w 0xcc02c80170ed6 0xa402d8171007e 0x238a02cc291000e 0x5c414884190afe) (w 0x1666a680591cfe 0x189c06f80030631 0xfc01983930e12 0x1c014805b02e2)))))) (q (q (q (q (q (w 0xe02c82910cd6 0x83425984b50cb9 0x50e135848e8053 0x19bc1d1864d119e) (w 0x50a0a8c52d0cea 0x50e32486850746 0xc43583a9009d 0x21ac2eb81710522)) (q (w 0x2ff414881710006 0x2fe13480be809f 0x4720d6c24f14a9 0x2a6c21d820100f2) (w 0x1e6c0f484f3080e 0x1e143ca8793010e 0x6b40b8803f0ece 0x1c148804f00b2))) (q (q (w 0x2ad451a40878006 0x8641828c0b0c36 0x8042ab807901de 0x52c54d85990876) (w 0x1c2c2803f080e 0x13c02c81ad02e2 0x21c00180070522 0x6b44ac87008007)) (q (w 0x1b9c37c81c900b2 0xfc02780030dca 0x37cc0b88291000e 0x3c2c09787648007) (w 0xfc3a587490eba 0x47c00381710196 0x5b2027c2910cd6 0x184454e840f01ce)))) (q (q (q (w 0x96405a80c506fa 0xc065803f059a 0x86202cc00700b6 0x21e43b7812b0882) (w 0x1e0438480530066 0x16c001803f0ee2 0x19ac0278059000e 0x2532043c11f0522)) (q (w 0xa2c068812b0486 0x14c02a80b510f2 0x16404380df0006 0x16c148811f0cd6) (w 0xfc0b88007009e 0xc08f804f051a 0xbd40bc404f9be6 0x39d402d8407016a))) (q (q (w 0x13c001800702e2 0xa2c1308a5480a7 0x14c00f80b50182 0x37cc0278003000e) (w 0x15a003cd050007 0x91c05a821b0c12 0xc13980b5051e 0xc0b0876c803f)) (q (w 0x14e00180d8809f 0xdf202ac0b10639 0xc1e84057882e 0x4341814059800e) (w 0x23ba043cdd31f4e 0xc0ca40d98006 0x1e440cc8aa481bf 0xfc1c1857f01cf))))) (q (q (q (q (w 0x1e455a40ef800e 0x4e4079843b0bc2 0x1e6c1048557154a 0x5740858121019e) (w 0x1e1c203822d01ca 0xc01f87670dce 0x114c55240cf804a 0x3c42086c007004a)) (q (w 0x101c072815d00f2 0x33c0128003007e 0x43400380df01de 0x1e409b8aa480f3) (w 0x1e600380ef004a 0x33e01f88ad0ecd 0x70410a83490505 0x27bc4098b630b36))) (q (q (w 0x15fc3bb884b080e 0x14c02c80070006 0x44a029c079004a 0x9402986f70afe) (w 0x71a029c00300f2 0x14c0068013002e 0xa3a029c0070006 0x9bc0fc8247004e)) (q (w 0xf4202cc003016a 0x15fc20380b502ba 0x3646dc80798006 0xc00380df00a6) (w 0x1c06c8079101a 0x9f4003c05301be 0xc01f806a80a7 0x3660ec828e80d7)))) (q (q (q (w 0x2a406fc40f00be 0x32c01f806b0e96 0x2a406c40e5800e 0xfc3a580d99aaa) (w 0x1d22077c0070196 0x36414e80cb0582 0x14c072841701de 0x332206cc007004a)) (q (w 0x6e2072c03f0006 0x1c00180ef964e 0x4b40b5410d880e 0x3cc3858209054e) (w 0x22c3c940f3845a 0x3cc3618105127e 0x17842f288ab113a 0x1d9c08580d10272))) (q (q (w 0x1d2c05781bb0f0e 0x15fc0a3879b0196 0x1ac01f80070f22 0x3ce012800300a6) (w 0x1d41cd83f90199 0x22ac4678649091e 0x1784416808f0882 0x3cc06781e90f12)) (q (w 0x14ac2bf81470f36 0x1e343b38585000e 0x36434f878b0f0e 0xc029806b0f22) (w 0x39a035c03f004a 0x4340124075807e 0x43c06f406b80d6 0x116c6ca408f8d2a)))))))) (q (q (q (q (q (q (q (w 0x2dc15382750262 0x1c0a3808b0c46 0x1b8c05780250376 0x22e11680030196) (w 0x1be40e48ed901c5 0x51c38080530116 0x1c00186f70afe 0x1ac37386e5004a)) (q (w 0xe6c05c408b807e 0x7dc51f894507f2 0x13e41da40af858a 0x239406188a107f2) (w 0x1e6416440b7858a 0x2bc14d8297016e 0x1bcc36e852b09a2 0x2e61fc855e815f))) (q (q (w 0x30e16281f7128a 0xa6c14b80b704c9 0x3c345d0806d0186 0x2bc37c82df0392) (w 0x22c3778d610096 0x15fc0a38701058a 0x1bcc37285850de2 0xc376803f0dce)) (q (w 0x1b8c029808f0dee 0x1c012806b0196 0x10a012c025021a 0x32c55f40438736) (w 0x57c00a406b8006 0x7c109824d0766 0x1541058003016a 0xe0c003846100d6)))) (q (q (q (w 0x11840354015804a 0xb9200fc383004a 0x7c00180ab016a 0x16202ac015004a) (w 0x2c4177814f01d6 0x5400f80ab00aa 0x204a00ac0250006 0x2aac58f864d1602)) (q (w 0x3441fa81410556 0x68443c8229085a 0xb9414782ef004e 0x1ddc48c86d10fda) (w 0x16405a826f0f22 0x1c001803f0afe 0x39d41c18053002a 0x1d402c4015804a))) (q (q (w 0xe0c01280150afe 0x3c03140159cea 0xc1cf8ea6801f 0x8b411b401f9f1a) (w 0x2d400a8003004f 0x74c0424055804a 0x55405a828d010e 0x540128003046a)) (q (w 0x8fc003801f00aa 0x8d40aa81150bf6 0x4194826883b00aa 0xfc11f801f02ce) (w 0x5401280070006 0x1fdc78587ee803f 0x32c00a8072807f 0x54001816e80ab))))) (q (q (q (q (w 0x9a02ac05500d6 0x5402a8003016a 0xc6664027804a 0x54001814680b3) (w 0x2e2035c007003e 0xaa45cd88a100da 0xbc351804b1e1a 0x32c3e187cd009e)) (q (w 0x1ac66782c50b0a 0x7c0b3802700a6 0x1640018007002a 0x2d406f839f01ca) (w 0x7c0298055004a 0x1c0b3803f000e 0x14c035805901ca 0xbc03c8776805f))) (q (q (w 0xfe02a801f004a 0x1f7440584e50da1 0xac01f80790f96 0x14c02a81670006) (w 0x1184013806b002a 0x1c00f8025005e 0x1e9c0018d28800f 0x3400b81c7000e)) (q (w 0xe00180070026 0x92c00140078546 0x4e0f18002801b 0xa00ac2450005) (w 0x40400140178206 0x9607a8002803f 0xa013c0ff0005 0xacc001402b81f6)))) (q (q (q (w 0xfe1578002805f 0xa025c0e90005 0xad4001404f81ee 0x15615c800280a7) (w 0xa02cc2e70005 0x1c0e7406b8576 0x1d612b800280db 0xa03cc1d10005)) (q (w 0xb74001408583ba 0x22e1568002810f 0xa047c17b0005 0x26c00140ab84e2) (w 0x2be14080028137 0xa05bc1e70005 0xb8400140b99166 0x32e0f980028187))) (q (q (w 0xa066c1f50005 0x342400140cf85f6 0x38e5e6800281b3 0xa072cc3b0005) (w 0x85c00140e78456 0x3ae518800281d3 0xa079c3410005 0x397400140f5868a)) (q (w 0x3ee179800281ef 0xa07fcc450005 0x207c00141018542 0x41617b80028207) (w 0xa085c3bf0005 0xa64001410d8676 0x44e2428002821f 0xa08ac13f0005)))))) (q (q (q (q (q (w 0xa7c001411d879e 0x4861eb8002823f 0xa095c25f0005 0xec001412d8bb2) (w 0x4be09980028077 0xa018c0310005 0x11c001413187c6 0x4ce0ea8002808f)) (q (w 0xa09bcac50005 0x1ce4001413f8612 0x55618580028297 0xa003c00703e1) (w 0x64001407f80fe 0x10602080028033 0xa0afc18f0005 0x904001406980d2))) (q (q (w 0x3b6076800282c3 0xa0b7c1fd0005 0x29c001417b8596 0x3f607e8002814f) (w 0x80a001c1db0005 0x16602c816f08ba 0x6da0b7c1711a09 0x8b402282f903c2)) (q (w 0x15dc14a8254808b 0xbe419a822d008a 0x63e0d2812e808b 0x5520b7c27d02dd) (w 0x38a034c07900d2 0x22c1ac405980b2 0x1afc4aa876481c7 0x8c20aac74b0236)))) (q (q (q (w 0x22e045819595fe 0x88a0cac19500a5 0x5720ccc22d043a 0x7020d0c091080e) (w 0x6e4198859b0692 0x5140cc41b1880e 0x6de0b7823f1cea 0x39d40db814507a1)) (q (w 0x1d20a2c16f047e 0x41a006c00d01c6 0x3407b82d1034a 0x21403c8289028a) (w 0x474152808a801b 0x19ac0a2838300ea 0x42a006c00d0512 0x360a2800d0706))) (q (q (w 0x1e4034824d05a1 0x166a034c145031e 0x1ac01884070366 0xe040974079831e) (w 0x3403480788117 0x3613e814502de 0x5141668221020d 0xbe006802f010a)) (q (w 0xeec09f82f115d5 0x19ac1c1807501da 0xa240a2802f001a 0x1d4152819480f3) (w 0x19ac0a280790706 0x1a4017c02f0512 0x11c0ba87b680d3 0x7c00b862680f3))))) (q (q (q (q (w 0x7c0b881b0803f 0x5140b7857f05e2 0x672006c02f001a 0x3407684071bde) (w 0x514017816f0046 0x11c045400d80d2 0xbc03a818f01ce 0x9f4006814502de)) (q (w 0x1104533400d8032 0x19640be81808033 0xdac0098376803f 0x46c7cb8154805f) (w 0x1541028c3680d3 0x2dc00b8013005e 0xe142bf8dbc8027 0x132c52e402f9fb2))) (q (q (w 0x101c03c859b025e 0x1e6011823a80ab 0x39c40af822f14a9 0x40c02a81b10026) (w 0xbe73a802f0706 0xbc00682db0599 0x240405f8940805f 0x216203897c80ab)) (q (w 0x3d1415e81bf00a5 0xc60488031111e 0x173424781110271 0x16430080bd0da2) (w 0x249c10889411202 0x4bc11b819707b2 0x194401880df0d5a 0x15fc08187ed1a6e)))) (q (q (q (w 0x3473a802f00f2 0x355439780108063 0x15fc08184070c4e 0x39d4018804702c2) (w 0x16fc1824011805e 0x19240218031860e 0x4ec356882d0c32 0x1fe438d80910152)) (q (w 0x6c30c8030808f 0x1ab469b86510086 0x204c3f6804701be 0xe142bf871b0ff2) (w 0x3400880d700f2 0x62008c02f1cea 0xe2412d863307ea 0x441c1401986a6))) (q (q (w 0x6e14880119a9a 0x25404983b1003d 0x240449381af04d2 0x1ab40cb81ab1282) (w 0x1614044819f025e 0xcc016871b0ff2 0x19dc02d81030c4e 0x200fc80d1a6e)) (q (w 0x3cbc1d186ad07f2 0x21429687ed033e 0x7c40984f300aa 0x9ec69b86510cee) (w 0xcc3ee871b0b0a 0x203402d81030c4e 0x3400d841900f2 0x37cc0088e750afe))))))) (q (q (q (q (w 0x66a683830022 0x53a008c1770261 0x340318011015a 0x49200dc0010256) (w 0x7e05a86110206 0x39d4682800100b6 0xac0278124805f 0x341473a805b005e)) (q (w 0x42017c3830002 0xba008c0010256 0x36cc0a7403182ce 0x37c16140438162) (w 0x52c089812302da 0x21e40628149007a 0x10c08f827b016a 0x39d40178001001a))) (q (q (w 0x2d412340318062 0x53c01081f8807b 0x3c01e40218162 0x443c800d001f) (w 0x8201ece750062 0x39d4018803d0012 0x37cc01740098002 0x45406240098012)) (q (w 0x4004804f0056 0x260c98e7504f6 0x4b405b81250021 0x4c0c640118002) (w 0x6c05a858902ce 0x408c801108a2 0x21e2008c00918ee 0x4006801b001e)))) (q (q (w 0x148c404400f8022 0x3e0048001001e 0x6c400682db1bf1 0x2420380ef0012) (w 0x68a007c09d001e 0x2d420381690e4e 0x4004800f0706 0x39d400f8000801f)) (w 0x101c133400f801e 0x2cc0a7809d0023 0x10c00780090002 0x7c001001e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13020414067),(1,8080439603642947002506),(2,1013429777422991474),(3,1342132619454013450),(4,15033974899),(5,98967590600839),(6,1589294),(7,13020381299),(8,136904298324103),(10,873796743262683250),(11,14698111115),(12,371419794665517171152788250694),(14,14161666199),(17,1581239),(18,14698127515),(19,14698143899),(20,91278068831512751589679146),(21,10671579275),(25,14698537099),(26,2031809),(27,1010265462141132823407605940249),(28,954876934147817625),(29,12281856078),(31,12685041819),(32,113810192195723),(34,623996741834741925979390132338),(36,10552465451750861160479),(37,10671595675),(38,995408780903792754),(39,10671579283),(40,8154442781860782784658),(41,12617924778),(43,1139547610023141490),(46,9335174026810690650226),(47,136905372278937),(48,15033876593),(49,927820147581829167),(50,16107962550),(51,15033966671),(52,76170628535345997425328159),(53,11946770586),(54,1342130966025822218),(56,8264961083723387248671),(57,120408737988662),(58,12282388594),(59,116561924391106),(61,124259512238194),(62,8043600154838469697559),(63,87421510377586),(64,15975330763532491046943),(65,7969939295831846011032),(67,16980123837),(70,63775449080547921094746137),(71,55012028466721828599611446),(76,12766097227253968789533),(77,123705729687699),(80,932333094467477639),(82,106113543651481),(83,16107061360),(85,124258908299378),(87,100616455241842),(92,132504104575136),(96,136904298872982),(97,100616589164591),(99,8781708636060934045864),(100,139103321997472),(101,120410080436338),(102,120410617757835),(103,136904365744242),(105,1950113618595274783),(108,120409141100703),(109,8670960626972531114098),(114,10738720915),(116,129207314825355),(117,12953297049),(118,100616723734642),(120,136903895752851),(121,103366375325810),(122,12282282098),(124,4746643462651248569659384772214898),(125,1099006961804787759),(126,12617965682),(127,16174817453),(128,12282151026),(130,626468389196880210121209200687),(132,9150296712868308394014),(134,8043591158639566766236),(135,1053962723153600659),(139,7969939282636095701022),(141,123707273224246),(144,132507191648370),(147,986402131606552718),(148,1013393482733314071),(153,15167807602),(154,166033303068719),(155,139104597278877),(160,136903761952962),(161,8356662277986290514788811562295388),(163,9335174030109225533554),(166,87971601760398),(168,2535598340524442603882913110696028),(169,100062001020956),(170,11807051237988154916918),(174,120411019985010),(179,1974507),(181,14094483606),(185,1013430325702025369),(187,873792345753075846),(188,14497235094),(189,12282126450),(191,8781582533070867709999),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(200,120406120915058),(204,1121520016971907186),(205,255045873156951779398740230154),(206,8302007716252530999448),(208,1121520016971153431),(211,129207314800775),(212,94018043199622),(214,139104932864114),(218,1134992874849968189),(222,1139532215182966941),(225,264949393471234821048244518918),(226,15089589791725851959306),(235,1139534414206222496),(239,8634062628074497851506),(245,2031671),(255,7969939295830436675730),(259,136903493304434),(266,128107601871054),(271,136903762010316),(274,123708548317337),(278,14698569842),(281,76171477094560799264915570),(282,1013429776751526002),(286,98968060395688),(287,2031798),(295,139104933027954),(296,14295916658),(297,1121520566727778418),(301,7969669030370274304074),(302,14161174642),(305,562985689629827098),(309,7707625170669437038700102800842828),(314,120406859235442),(315,68010046828697926813081626),(316,126035128889809106790522909),(319,31339772764191),(322,35737819275295),(323,139103389261938),(328,1925327),(338,124259109585010),(344,136904366006386),(347,1013429777086955635),(351,25841342079002),(358,238),(364,8302016731150715969650),(365,1080995317913600047),(367,8634058098081557733406),(372,972891332455587954),(373,8080547682886104432754),(383,9187491972435989242013),(384,1121528812863643852),(392,1441288232415461441),(395,103913982795807),(406,120411019862130),(410,134155586986098),(421,1139547610761625714),(431,120407999996018),(433,9298167939323516395550),(445,1139547609687883890),(446,139104932790386),(449,2031731),(475,14942272545964605792262),(482,1139547610090717298),(486,4427668986586934640664),(488,1121520016904798322),(499,1121516714007257202),(532,136904298733727),(533,15101272246),(560,1121520015293800605),(562,15100805273),(600,1657386792527913059),(607,932332544376094855),(702,132506923385005),(749,76473561110659443088392348),(767,3481903),(776,932332544376094859),(803,16912924796),(806,3514721),(815,3416427),(816,4206308057702352912402),(821,1917155),(825,12215091228),(867,12215058456),(944,355825057190371350),(980,123617277192009961460531234),(984,15034073270),(996,623997044324487271618218393794),(1023,35737886253082),(1046,3383583),(1047,21542199318),(1056,35737886253078),(1058,130856380915847),(1060,3383599),(1095,35738154688534),(1097,106113543643278),(1103,132504104542368),(1105,4612194984015327404092),(1106,3383643),(1123,819735405792378934),(1131,136351656951838),(1133,1949921),(1138,436899747295928380),(1157,977349845126225949),(1171,25841073643542),(1180,3481969),(1184,35737886384166),(1200,1116992773347090489),(1232,131954280882240),(1278,623994324130717167960246534278),(1283,1441220604597829661),(1294,3579082731499056414746),(1296,6715326495144419672203),(1332,3579082731499056414794),(1362,16711950556),(1363,123709555335328),(1369,136904298946765),(1374,113261912268854),(1383,15101296856),(1385,15772426447),(1396,16644292638),(1443,7784962898852928225354),(1501,35738154688538),(1509,819754099772031030),(1532,157236269932573),(1572,16175194339),(1581,1008919579114479680),(1584,13825917006),(1586,16107618416),(1588,15033172023),(1589,15033876576),(1594,8264961062281769508903),(1598,1080987069697146934),(1603,1008919576832778270),(1604,1080987069696950302),(1607,12215107614),(1666,16107962574),(1677,113259899133976),(1706,136905372663977),(1713,131951999180830),(1759,123159127662694),(1763,1085496716705767594),(1775,6715326496793754263686),(1776,37783211917454912755327005),(1783,12282380441),(1785,1974479),(1848,80273610948723),(1850,1491059),(1878,7084369466302363197462),(1879,463901001343295513),(1943,1585335794821455960),(1954,25841342078998),(1957,15237573604870793191453),(1958,190771374579741),(1975,131955221332032),(1978,13825917025),(1996,856725236946700783730016108570),(2058,113810192195719),(2070,35737819144217),(2075,12886392896),(2077,14631223386),(2079,15704965226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c027802b1ce1 0x440a640138002 0x40098e750162 0xadc06040118012) (w 0x13c0048011027a 0xe0c000800f004e 0x8fc004c05d0003 0x40418b80fc801f)) (q (w 0x24408040118212 0xea009c0010276 0x400781671342 0x20b40098ae88037) (w 0x6c00883070c32 0x26004800f0002 0x20b40248c751281 0x40dc64483070c32))) (q (q (w 0x3e00080a7001a 0x460008c5b014d 0x6e006827f18f9 0x7e34a82930dc5) (w 0x3e00780110036 0x1d2c34f80971d59 0x59c00740118dce 0x1d2c0948eac801f)) (q (w 0x1afa00dc00d0dce 0x863b2811b140e 0xeac35f8f4b0c31 0x30408d80212076) (w 0x210404881290342 0x24000823f0c8e 0x86647800f0036 0x85435f83ab1bc1)))) (q (q (q (w 0x166c81d811b0aae 0x10ac0cc82930b32 0x400486470d8e 0x3c00d802112c2) (w 0x3c00d8021003e 0x6e1ce80a6801f 0xbf410681bf01d9 0x3f40c58189032e)) (q (w 0x3400080c301ea 0x7e00985e50bfe 0x1bec010c3a10075 0x2400f800102ce) (w 0x440064009801e 0x29c1ce8070801f 0x2882008c001028e 0x7e13a81df021e))) (q (q (w 0x3c11f801118c1 0x1d8425b89268023 0xfd45a3816a805f 0x24400c825b067a) (w 0x40ec2208353005e 0x1b1c81680730eb6 0x3481f864718d6 0x240088c610002)) (q (w 0x51c6444011801e 0x400d40198002 0x45c48586b88037 0x8b400f8017004a) (w 0x107c0378660802f 0xd8c16f8f2f1f32 0x19341cd80170dde 0xc1c30c861f114a))))) (q (q (q (q (w 0x446b80190e02 0x1bc437686f30012 0x1a5400786e30526 0xa14006400f8022) (w 0x101c30c83108023 0x3545fc8277105a 0x1cc08d87530d7e 0x318400080110eba)) (q (w 0x323c0078009206e 0x8440cb80f4801f 0x17942ff8001001a 0x9600780178026) (w 0x66012801915d1 0x6e000801b0075 0x29a41fa8d550185 0xeac377836305be))) (q (q (w 0xb3462480ab00f6 0x6c01d8075001a 0x9457480010de2 0x2600780090032) (w 0x14456783df0201 0x3124055807b054a 0x403a82cd02f6 0x6401080a68033)) (q (w 0x2400780198002 0x2cc0d480028013 0x8b403f827501d2 0xd7c0ef4003804e) (w 0x662007c02701b2 0x1ca00dc7b10002 0x6e00d800103d6 0x1ec4010c00107a1)))) (q (q (q (w 0x40200dc23f0036 0x6c0048001016a 0x40da00dc2910013 0x400483870076) (w 0x110c09b8672804b 0x6f42ed402f8876 0xbc47282bd06f6 0x102c0128c6b2076)) (q (w 0xcd40d6837d07ea 0x241c3803b049e 0x400d866b050e 0x241c3803b047e) (w 0x69c4fe40318002 0xcc00083650196 0xf600480310a46 0x5041a18191024d))) (q (q (w 0x4cc03d81ff002a 0x41c3803b045a 0x11e33580438066 0x31a01ec009007a) (w 0x32c0d381870306 0x147c01983650afa 0x2401e80470002 0xec81686c6807b)) (q (w 0xda023c001070e 0x2043d486510746 0xb540a94049911e 0x210414d888f0092) (w 0x40ec02387050eae 0xe1c01d86470d8e 0x83a027c00d0002 0x212429685f9000e)))))) (q (q (q (q (q (w 0x186425980e1076e 0x14618389410ffe 0x1d54203811b0339 0x19dc02880bd1e5e) (w 0x1d5c3ad80810ca2 0x1b1c04a80970e0a 0xec027807d0c8e 0x134401e8031070e)) (q (w 0x9400080a70012 0xe1c01d8c8f001a 0x1d52027c0010012 0xc1c0aa829b0092) (w 0x1d5c382800d105e 0x14b425989408093 0x13cc183861d1272 0x19b425884d880a3))) (q (q (w 0xa42fe88490cbe 0x14414d82970386 0x1d6c02480950126 0x40ec279902d0eae) (w 0xec81f86470d8e 0x340008009070e 0x94053804f191e 0x400483870076)) (q (w 0x20a014c03d0062 0x12612882070802 0x1dc18082e903fd 0x3d140df8dc70282) (w 0xe1c01d8049001a 0xb4c2d3404f8002 0x1d54003806d0882 0x17e4424811b041e)))) (q (q (q (w 0x3541db86190d7e 0x1c143ff830701c2 0x1e3ab80d30d1e 0x101c08d8165154d) (w 0x1c05e8f2f0eaa 0x34c328804f012a 0x1b1c323800d09a2 0xf402387572076)) (q (w 0xec01480250062 0x1e0008009070e 0x55401bc0370ea9 0x20b414d87a90c32) (w 0x1c1409d8841111e 0x46c01b404f8eae 0x38406a81c50d7e 0x70a01bc7570e0a))) (q (q (w 0x1ffc15f82690536 0x25404980371776 0xdd40408651009e 0x1d5c003875d0f92) (w 0x1b1c81d80470e0a 0xf4018800d0c8e 0xec02480250052 0x323c0008009070e)) (q (w 0x2400083870076 0x241c3803b047e 0x12fc08240078002 0x3401380330053) (w 0x3443088028804f 0xfd4635802f143a 0x9c0d6837d2076 0xf1407d83ab003a))))) (q (q (q (q (w 0xe1c01d800d049e 0x19200ec0010cd6 0x246f983870076 0x10ec45140278002) (w 0x9c2308aa5036a 0x9400e86470b06 0x40fc0038df318ca 0x241c3803b0036)) (q (w 0x10ec13c40298002 0x55455286bf0c36 0x40fc01480270236 0x9400e864718ca) (w 0xe1c01d801b1be6 0x8fc00380010012 0x400483870076 0x260b38d04800f))) (q (q (w 0x377c02684e30265 0x57419680db03fe 0x411680070046 0x76757800c8037) (w 0x40b38c87014d 0x9400e8d1a804b 0x40b380a71b7e 0x1c0b3802318fa)) (q (w 0x101c00d8004803b 0x8fc000801d11b6 0x8f2002c0070046 0xfc07f830d0472) (w 0x484011801f00f6 0x19c003401b859a 0xb6c00d8020803b 0x340008007059a)))) (q (q (q (w 0x3184002801d0cd6 0x8c11f80070046 0x87c1be4005800e 0xdec1a583c506fe) (w 0xb34291866b010e 0x1c01a8001000e 0x8c032401b800a 0x7600380051be6)) (q (w 0x1bdc368808d0fb9 0x160c099804303fe 0xbfc32386c70856 0x19ac00d8023003a) (w 0x1c00280010522 0x7fc04c8752803b 0x40998043080e 0x8c08d86bf0dc6))) (q (q (w 0x3d3435f401f800e 0xea43aa811b003e 0x1d943af80430ea6 0xa44335801d0dc6) (w 0x1400380231be6 0x1c011823f0036 0xc5698234800b 0xe003800102b6)) (q (w 0x31ac00380231ee9 0x29a00dc0070046 0x37cc63480010752 0x21c022401b8036) (w 0x3e0118001001e 0x8d200ec429000d 0x19ac000815b001e 0x32480a8232801f))))))) (q (q (q (q (q (w 0x394001800f0082 0x74003815b0002 0x2af2001c0050036 0x1d541d480a71be6) (w 0xc00380230002 0xc03982d8801f 0x8c002800f0002 0x4054047401b800e)) (q (w 0x8c072801b070e 0x1c007815b0006 0x41be4003800a 0x3c407482ea800b) (w 0x400183e7045a 0xc2078004800f 0x6e03080a6801f 0x5c644401d8002))) (q (q (w 0x400e803b070e 0x4481b401782ce 0x1afc06a82628023 0x443a987650236) (w 0x105c0038005206e 0x1611f80170006 0xc12e809f02f1 0x1464740078002)) (q (w 0x2444478f6e800b 0x65c07980af057a 0x17fc1078211037e 0xec1c380130bca) (w 0x59c6b1800d0002 0x1600080050076 0x3e4066837908ed 0x8b4078807b002a)))) (q (q (q (w 0x4129800307ce 0x400880728027 0x50c4248134802f 0x1d9422084f302a2) (w 0x1614000875f001e 0x1d6c00687530eae 0x134c0cd84b8803b 0x108420f82cf01ba)) (q (w 0x9ac1e383c30b4a 0x1a3c25d8f2f079a 0xcf432286510ca6 0x5fc0408535005a) (w 0x21141ba850f118e 0x7b47ba851f0072 0x1c02f82b11796 0x3c3b28441081e))) (q (q (w 0x19ac3ad80cf003a 0x1d2c3aa875d0ea6 0x5c00887050eae 0x1400180bb001a) (w 0x8fc64780010b0a 0x1d46f78002800f 0x15a003c0070002 0x1c11f80030002)) (q (w 0x2acc01c81988023 0x1c00082530006 0x1a2002c0050cd6 0x40dc002903b050a) (w 0x8fc0068011000e 0xe1c00c4005991e 0x1c00280010076 0x1946f987b0800b))))) (q (q (q (w 0x56411281d6800f 0x460018005000e 0x56400081730469 0x5e0018005000e) (w 0x1ac029804b05f9 0x540bb8185030e 0x4400b80a10082 0x1c0ac809b0002)) (q (w 0x402003c003000a 0x400280070146 0x3c11f40058006 0x4a003c0050046) (w 0x19ac003800301d6 0x8c11f80050012 0x17c0864007800a 0xc07580cf01fe))) (q (q (w 0x14682866b000e 0x8c11f80090002 0x2c0314007800a 0x224c166802b0242) (w 0x227c000800d014a 0x1400181570172 0x6a003c0071a0a 0x37cc00280010046)) (q (w 0x58c2324001800e 0x600280010006 0xc8c0004003864a 0x160c055874e800b) (w 0x400180050afe 0x10f5a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h92 h95 h107 h115 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1115 82),(R u107 Z2252 107),Z3542⟩,⟨Z459,(R u59 Z1351 59),(R u127 (R u107 Z2420 107) 127),Z3866⟩,⟨Z663,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2782,Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u63 (R u59 Z3031 59) 63),Z4064⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1168,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z543,Z1418,(R Z2538 u115 115),Z3927⟩,⟨Z711,(R u98 (R u65 Z1692 65) 98),(R u127 Z2841 127),Z4010⟩,⟨Z936,(R u40 (R u8 Z2021 8) 40),(R (R Z3198 u61 61) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u72 72),Z2332,Z3738⟩,⟨(R Z588 u16 16),Z1502,Z2665,Z3945⟩,⟨Z754,(R u107 Z1781 107),(R u59 Z2916 59),Z4030⟩,⟨Z1025,Z2117,Z3319,Z4102⟩⟩,⟨⟨(R Z348 u72 72),Z1286,Z2368,Z3806⟩,⟨Z633,Z1533,Z2736,Z3963⟩,⟨Z819,Z1886,Z2992,Z4047⟩,⟨Z1065,(R u107 Z2203 107),Z3462,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R u107 Z2256 107),Z3561⟩,⟨Z498,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 (R u107 Z2427 107) 127),Z3875⟩,⟨Z667,Z1646,Z2789,Z3986⟩,⟨(R u82 Z906 82),(R (R (R Z1984 u7 7) u47 47) u55 55),(R u59 Z3074 59),Z4069⟩⟩,⟨⟨(R Z139 u68 68),(R Z1180 u95 95),Z2306,Z3637⟩,⟨(R u107 Z548 107),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z720,(R u98 Z1730 98),(R Z2855 u115 115),Z4016⟩,⟨Z960,(R u40 (R u8 Z2031 8) 40),(R Z3202 u61 61),Z4090⟩⟩,⟨⟨Z293,Z1259,Z2343,Z3758⟩,⟨(R Z614 u92 92),Z1509,Z2692,Z3949⟩,⟨(R Z773 u95 95),(R u98 Z1828 98),Z2948,Z4034⟩,⟨Z1038,(R u98 Z2145 98),Z3331,Z4107⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1299 18),Z2374,Z3816⟩,⟨Z647,Z1538,(R Z2748 u125 125),Z3967⟩,⟨(R Z827 u72 72),Z1894,Z2998,Z4051⟩,⟨Z1072,(R u107 Z2211 107),Z3467,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4156 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2261,Z3594⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),Z2462,Z3881⟩,⟨Z681,(R (R Z1656 u95 95) u128 128),Z2799,Z3994⟩,⟨(R u82 Z912 82),(R Z2006 u104 104),(R u59 Z3081 59),(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1213,(R Z2323 u125 125),Z3670⟩,⟨Z555,Z1481,(R u59 Z2596 59),Z3936⟩,⟨Z724,(R u98 Z1736 98),Z2892,Z4020⟩,⟨(R u18 Z972 18),(R u107 Z2093 107),Z3223,Z4094⟩⟩,⟨⟨Z340,Z1268,Z2358,Z3764⟩,⟨Z618,Z1514,Z2700,(R Z3955 u115 115)⟩,⟨Z804,Z1854,(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨Z1051,(R u98 Z2157 98),Z3341,Z4111⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1323 82),Z2378,Z3829⟩,⟨Z652,Z1542,Z2753,Z3972⟩,⟨(R u18 (R u1 Z836 1) 18),Z1901,Z3013,Z4056⟩,⟨(R u18 Z1083 18),(R (R u107 Z2221 107) u123 123),Z3495,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4160,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1159,Z2269,Z3614⟩,⟨(R Z536 u43 43),Z1407,(R (R Z2485 u104 104) u128 128),Z3921⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),Z2804,Z4000⟩,⟨Z922,Z2010,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z231 65),Z1226,(R Z2328 u125 125),Z3726⟩,⟨Z559,(R (R Z1497 u95 95) u125 125),(R Z2617 u55 55),Z3940⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1742 98),(R (R Z2909 u104 104) u128 128),Z4025⟩,⟨(R u82 Z1000 82),(R u107 Z2103 107),(R (R Z3227 u125 125) u128 128),Z4098⟩⟩,⟨⟨Z344,Z1277,Z2363,Z3799⟩,⟨Z628,Z1528,(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨Z810,Z1877,Z2966,Z4043⟩,⟨Z1058,(R u98 Z2163 98),Z3452,Z4125⟩⟩,⟨⟨(R u65 Z449 65),(R Z1337 u92 92),(R u127 Z2411 127),Z3848⟩,⟨Z657,Z1548,Z2773,Z3976⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R u63 (R u59 Z3019 59) 63),Z4060⟩,⟨(R u82 Z1108 82),Z2236,Z3524,(R Z4141 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4148,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1119 82),(R u107 Z2253 107),Z3543⟩,⟨Z460,(R u59 Z1356 59),(R u127 Z2422 127),Z3868⟩,⟨Z664,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2783,Z3982⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R u63 (R u59 Z3036 59) 63),Z4065⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z544,Z1447,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z713,(R u98 (R u65 Z1694 65) 98),(R u127 Z2846 127),Z4011⟩,⟨Z941,(R u40 Z2025 40),(R (R Z3199 u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2333,Z3739⟩,⟨Z598,Z1503,(R Z2671 u36 36),Z3946⟩,⟨Z755,(R u107 Z1790 107),Z2922,Z4031⟩,⟨Z1027,(R u34 Z2119 34),Z3325,Z4104⟩⟩,⟨⟨(R Z349 u72 72),Z1288,Z2369,Z3808⟩,⟨Z634,Z1534,Z2738,Z3964⟩,⟨Z822,Z1887,Z2994,Z4048⟩,⟨Z1069,(R u107 Z2205 107),Z3463,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4153 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u107 Z2257 107),Z3582⟩,⟨(R Z509 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 Z2428 127),Z3877⟩,⟨Z668,(R (R Z1653 u92 92) u95 95),Z2793,Z3988⟩,⟨(R u82 Z907 82),Z1996,(R u59 Z3075 59),Z4070⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R Z1181 u95 95),Z2307,Z3639⟩,⟨Z550,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z721,(R u98 Z1731 98),Z2859,Z4017⟩,⟨(R Z966 u115 115),Z2064,Z3220,(R Z4091 u115 115)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1262,Z2345,Z3759⟩,⟨(R (R Z615 u68 68) u92 92),Z1510,Z2693,Z3951⟩,⟨(R Z774 u95 95),(R u98 Z1839 98),Z2958,Z4035⟩,⟨Z1039,(R u98 Z2148 98),Z3335,(R Z4108 u115 115)⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1306 18),Z2375,Z3823⟩,⟨Z648,Z1539,(R Z2750 u125 125),Z3968⟩,⟨(R Z828 u72 72),Z1898,Z3003,Z4052⟩,⟨Z1074,(R (R u107 Z2217 107) u123 123),Z3488,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4157 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2266,Z3595⟩,⟨Z513,Z1400,Z2468,Z3918⟩,⟨Z690,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2800,Z3997⟩,⟨(R u82 Z914 82),(R Z2007 u104 104),Z3111,Z4074⟩⟩,⟨⟨(R u65 Z225 65),Z1215,(R Z2325 u125 125),Z3680⟩,⟨(R u107 Z556 107),Z1490,(R u59 Z2603 59),Z3937⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1737 98),Z2898,Z4021⟩,⟨(R u18 Z974 18),(R u107 Z2094 107),(R (R Z3224 u125 125) u128 128),Z4095⟩⟩,⟨⟨Z341,Z1271,Z2359,Z3792⟩,⟨Z621,Z1515,Z2706,Z3956⟩,⟨Z806,Z1866,(R Z2962 u123 123),Z4040⟩,⟨Z1052,(R u98 Z2158 98),Z3424,Z4112⟩⟩,⟨⟨(R u65 Z443 65),(R u82 Z1331 82),Z2379,Z3830⟩,⟨Z653,Z1545,Z2755,Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),Z1903,Z3015,Z4057⟩,⟨(R u18 Z1094 18),(R (R u107 Z2222 107) u123 123),Z3496,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,Z2275,Z3615⟩,⟨Z539,Z1411,(R (R Z2486 u104 104) u128 128),Z3923⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),Z2805,(R Z4005 u115 115)⟩,⟨Z924,(R u40 Z2013 40),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z232 65),(R Z1229 u72 72),Z2329,Z3729⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2647,Z3942⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R (R Z2910 u104 104) u128 128),Z4027⟩,⟨(R u82 Z1009 82),(R u107 Z2106 107),(R u127 Z3260 127),Z4099⟩⟩,⟨⟨Z345,Z1280,Z2364,Z3800⟩,⟨Z630,Z1529,(R (R Z2724 u55 55) u61 61),Z3960⟩,⟨Z813,Z1880,Z2977,(R Z4044 u115 115)⟩,⟨Z1059,(R u107 Z2197 107),Z3456,Z4126⟩⟩,⟨⟨(R u65 Z450 65),Z1341,(R u127 (R u107 Z2414 107) 127),Z3849⟩,⟨Z658,Z1551,Z2776,Z3977⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R u63 (R u59 Z3023 59) 63),Z4061⟩,⟨(R u82 Z1109 82),Z2242,Z3536,(R Z4142 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u107 Z2254 107),Z3553⟩,⟨Z472,(R u59 Z1361 59),(R u127 Z2424 127),Z3873⟩,⟨Z665,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2787,Z3983⟩,⟨(R u82 Z902 82),(R Z1955 u104 104),Z3071,Z4066⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1177 u95 95),(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u107 Z545 107),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z718,(R u98 (R u65 Z1695 65) 98),(R u127 Z2847 127),Z4012⟩,⟨Z948,(R u40 (R u8 Z2026 8) 40),(R (R Z3200 u61 61) u64 64),Z4085⟩⟩,⟨⟨Z244,Z1236,Z2339,Z3741⟩,⟨Z604,Z1504,Z2690,Z3947⟩,⟨Z757,(R Z1795 u115 115),Z2946,Z4032⟩,⟨Z1032,(R u34 Z2126 34),Z3327,Z4105⟩⟩,⟨⟨(R Z350 u72 72),(R u18 Z1290 18),Z2370,Z3809⟩,⟨Z645,Z1535,Z2739,Z3965⟩,⟨(R Z824 u72 72),Z1892,Z2995,Z4049⟩,⟨Z1070,(R u107 Z2207 107),Z3464,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4154 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u107 Z2258 107),Z3589⟩,⟨(R Z510 u66 66),(R (R Z1391 u92 92) u123 123),Z2435,Z3878⟩,⟨Z669,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2794,Z3991⟩,⟨(R u82 Z909 82),Z2003,(R u59 Z3079 59),Z4071⟩⟩,⟨⟨Z194,Z1210,Z2309,Z3641⟩,⟨(R u107 Z551 107),Z1478,(R u98 (R u82 Z2586 82) 98),(R Z3934 u115 115)⟩,⟨Z722,(R u98 Z1732 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4018⟩,⟨(R Z967 u115 115),(R Z2088 u43 43),Z3221,(R Z4092 u115 115)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1264,Z2356,Z3762⟩,⟨(R (R Z616 u68 68) u92 92),Z1512,(R Z2696 u115 115),Z3952⟩,⟨(R Z775 u95 95),(R (R Z1850 u68 68) u104 104),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨Z1046,(R u98 Z2151 98),Z3337,Z4109⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1319 82),Z2376,Z3826⟩,⟨Z650,Z1540,(R Z2751 u125 125),Z3969⟩,⟨(R Z829 u72 72),Z1899,Z3004,Z4053⟩,⟨Z1076,(R (R u107 Z2219 107) u123 123),Z3489,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2267,Z3596⟩,⟨Z517,Z1401,Z2474,Z3919⟩,⟨(R Z694 u16 16),Z1659,Z2801,Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2008 u104 104),(R (R Z3118 u123 123) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z226 65),Z1217,(R Z2326 u125 125),Z3684⟩,⟨(R u107 Z557 107),(R (R Z1495 u95 95) u125 125),(R u59 Z2609 59),Z3938⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1739 98),(R (R Z2906 u104 104) u128 128),Z4022⟩,⟨(R u18 Z985 18),Z2096,(R (R Z3225 u125 125) u128 128),Z4096⟩⟩,⟨⟨Z342,Z1273,Z2361,Z3793⟩,⟨Z622,Z1516,Z2710,Z3957⟩,⟨Z807,Z1867,(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨Z1053,(R u98 Z2160 98),Z3434,Z4113⟩⟩,⟨⟨(R u65 Z446 65),(R u82 Z1332 82),Z2380,Z3831⟩,⟨Z654,Z1546,Z2767,Z3974⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3016,Z4058⟩,⟨(R u82 Z1103 82),Z2223,Z3498,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1162,Z2276,Z3617⟩,⟨Z541,Z1412,Z2488,Z3924⟩,⟨Z707,(R u34 (R u1 Z1669 1) 34),(R u127 Z2834 127),(R Z4006 u115 115)⟩,⟨Z934,(R u40 Z2019 40),Z3177,Z4079⟩⟩,⟨⟨(R u65 Z233 65),(R Z1231 u72 72),Z2330,Z3733⟩,⟨Z575,Z1500,Z2652,Z3943⟩,⟨Z751,Z1746,(R (R Z2911 u104 104) u128 128),(R Z4028 u115 115)⟩,⟨(R (R Z1021 u68 68) u92 92),Z2109,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4100⟩⟩,⟨⟨Z346,Z1282,Z2365,Z3801⟩,⟨Z631,Z1530,(R (R Z2726 u55 55) u61 61),Z3961⟩,⟨Z815,Z1881,Z2978,Z4045⟩,⟨Z1063,(R u107 Z2198 107),Z3458,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z452 65),(R u59 Z1345 59),(R u127 Z2416 127),Z3854⟩,⟨Z659,Z1552,Z2778,Z3978⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R u63 (R u59 Z3025 59) 63),Z4062⟩,⟨(R u82 Z1113 82),(R (R Z2247 u36 36) u43 43),Z3538,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R u107 Z2255 107),Z3560⟩,⟨Z497,Z1381,(R u127 (R u107 Z2425 107) 127),Z3874⟩,⟨Z666,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2788,Z3984⟩,⟨(R u82 Z903 82),Z1958,(R u59 Z3073 59),Z4067⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1179 u95 95),Z2304,Z3633⟩,⟨(R u107 Z547 107),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z719,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u127 Z2852 127),Z4014⟩,⟨Z951,(R u40 (R u8 Z2027 8) 40),(R (R Z3201 u61 61) u64 64),Z4086⟩⟩,⟨⟨Z281,Z1247,Z2341,Z3756⟩,⟨(R (R Z612 u68 68) u92 92),Z1507,Z2691,Z3948⟩,⟨Z759,(R u98 Z1827 98),Z2947,Z4033⟩,⟨Z1037,(R u34 Z2131 34),Z3328,Z4106⟩⟩,⟨⟨(R Z351 u72 72),(R u18 Z1297 18),Z2371,Z3813⟩,⟨Z646,Z1536,(R Z2747 u125 125),Z3966⟩,⟨(R Z825 u72 72),Z1893,Z2997,Z4050⟩,⟨Z1071,(R u107 Z2209 107),Z3465,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4155 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u107 Z2259 107),Z3591⟩,⟨(R Z511 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3879⟩,⟨Z670,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2795,Z3992⟩,⟨(R u82 Z910 82),(R Z2005 u104 104),(R u59 Z3080 59),Z4072⟩⟩,⟨⟨(R u1 Z211 1),Z1212,Z2311,Z3661⟩,⟨(R u107 Z554 107),Z1479,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z723,(R u98 Z1735 98),Z2889,Z4019⟩,⟨Z970,(R u107 Z2091 107),Z3222,Z4093⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1265,Z2357,Z3763⟩,⟨(R (R Z617 u68 68) u92 92),Z1513,(R Z2697 u115 115),Z3954⟩,⟨(R Z776 u95 95),Z1852,(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z1048,(R u98 Z2154 98),Z3339,Z4110⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1322 82),Z2377,Z3827⟩,⟨Z651,Z1541,(R Z2752 u125 125),Z3971⟩,⟨(R u18 (R u1 Z833 1) 18),Z1900,Z3007,Z4055⟩,⟨(R u18 Z1081 18),(R (R u107 Z2220 107) u123 123),Z3491,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2268,Z3613⟩,⟨Z518,Z1406,(R (R Z2482 u104 104) u128 128),Z3920⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 (R u1 Z1663 1) 34),Z2802,Z3999⟩,⟨Z917,(R Z2009 u104 104),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z227 65),Z1223,(R Z2327 u125 125),Z3697⟩,⟨(R u107 Z558 107),(R (R Z1496 u95 95) u125 125),(R u59 Z2614 59),Z3939⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1740 98),(R Z2907 u128 128),Z4024⟩,⟨(R u82 Z997 82),(R u107 Z2102 107),(R (R Z3226 u125 125) u128 128),Z4097⟩⟩,⟨⟨Z343,Z1274,Z2362,Z3794⟩,⟨Z625,Z1527,(R (R Z2721 u55 55) u61 61),Z3958⟩,⟨Z809,Z1875,Z2965,Z4042⟩,⟨Z1057,(R u98 Z2161 98),Z3439,Z4124⟩⟩,⟨⟨(R u65 Z447 65),(R u82 Z1334 82),Z2381,Z3832⟩,⟨Z656,Z1547,Z2768,(R Z3975 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1917 34) 40),Z3017,(R Z4059 u115 115)⟩,⟨(R u82 Z1107 82),Z2235,Z3517,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨(R u107 Z542 107),Z1413,(R Z2537 u115 115),Z3925⟩,⟨Z709,(R u98 (R u65 Z1689 65) 98),(R u127 Z2840 127),Z4008⟩,⟨Z935,(R u40 (R u8 Z2020 8) 40),Z3197,Z4080⟩⟩,⟨⟨(R u65 Z237 65),(R Z1233 u72 72),Z2331,Z3735⟩,⟨(R u4 Z585 4),Z1501,Z2654,Z3944⟩,⟨Z752,(R u107 Z1777 107),Z2912,Z4029⟩,⟨Z1023,Z2115,Z3317,Z4101⟩⟩,⟨⟨(R Z347 u72 72),Z1285,Z2367,Z3803⟩,⟨Z632,Z1532,Z2733,Z3962⟩,⟨Z816,Z1882,Z2989,Z4046⟩,⟨Z1064,(R u107 Z2200 107),Z3460,Z4128⟩⟩,⟨⟨Z455,(R u59 Z1350 59),(R u127 Z2418 127),Z3861⟩,⟨Z660,Z1606,Z2781,Z3979⟩,⟨(R u18 Z894 18),(R u98 Z1948 98),(R u63 (R u59 Z3029 59) 63),Z4063⟩,⟨(R u82 Z1114 82),(R u107 Z2250 107),Z3540,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
