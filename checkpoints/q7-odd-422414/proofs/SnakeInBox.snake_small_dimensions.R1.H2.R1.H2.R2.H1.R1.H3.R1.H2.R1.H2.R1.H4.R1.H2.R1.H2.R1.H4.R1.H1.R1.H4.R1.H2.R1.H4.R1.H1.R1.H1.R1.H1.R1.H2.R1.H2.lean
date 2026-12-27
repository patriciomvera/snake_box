import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123158187999296) (lf 141838208024582) (lf 141838208024582)) (lf 12416524455) (lf 13691871370) (lf 132507057856721)) (node (lf 43431850270727) (lf 132503030849709) (lf 8855446076609772716176) (lf 8657969217)) (node (lf 1237015) (lf 35737953558553) (lf 136903762043093) (lf 3162439)) (node (lf 8117414155484147122316) (lf 96718788228421268288176160) (lf 123709555343520) (lf 3539321))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 11678351531) (lf 14027432077) (lf 2007157)) (node (lf 1187857) (lf 8855234388183685070992) (lf 7852433491) (lf 3490065)) (node (lf 963853893275631750) (lf 136902151184567) (lf 8265118743802991411352) (lf 3359067)) (node (lf 106113677893777) (lf 1630279) (lf 66528037642343) (lf 113259361976336))) (node (node (lf 1138699) (lf 1433647) (lf 113813011087502) (lf 13872528070710125068344)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 48934106587159) (lf 3522857)) (node (lf 119309428007063) (lf 3422904347) (lf 53332555702301) (lf 3506535)) (node (lf 12081004712) (lf 118211393151111) (lf 132506789159081) (lf 1277980))) (node (node (lf 15944059559947) (lf 1450033) (lf 123709085573321) (lf 1941725)) (node (lf 14161207443) (lf 30239992635415) (lf 1777753) (lf 3391803)) (node (lf 10470252682) (lf 12685058205) (lf 53332555800657) (lf 3482023)) (node (lf 100617059360903) (lf 13490512009) (lf 16175177933) (lf 2031736)))) (node (node (node (node (lf 9799024774) (lf 123159127523406) (lf 9799024774) (lf 9799024774)) (lf 11879653513) (lf 6241755211) (lf 132506990739664)) (node (lf 96216999387275) (lf 106114751783057) (lf 696403) (lf 3195139)) (node (lf 47832446984211) (lf 35737953542169) (lf 123709622509721) (lf 3408207)) (node (lf 35736342732825) (lf 106115557105825) (lf 57731273252903) (lf 3359103))) (node (node (lf 13356032135) (lf 4094042157) (lf 1695823) (lf 1675405039931916340)) (node (lf 88520417992841) (lf 1466419) (lf 14564368595) (lf 3277079)) (node (lf 48932092911641) (lf 106115288703129) (lf 6241738779) (lf 3490139)) (node (lf 123705863905425) (lf 56630687948871) (lf 66527500754985) (lf 131951059927056))) (node (node (lf 5033385995) (lf 11142112670088899674126) (lf 53331750412361) (lf 136905641238713)) (node (lf 1204243) (lf 12685058227) (lf 12617996333166656897046) (lf 3457327)) (node (lf 6789122479188201341064) (lf 1414164371210584090) (lf 123709890863261) (lf 3359083)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 1117024664621220008) (lf 123155772080156))) (node (node (lf 86321394720907) (lf 35737416622121) (lf 123709085573265) (lf 16443613373)) (node (lf 1220629) (lf 11437260579116744491030) (lf 53332287348761) (lf 3350935)) (node (lf 51131384569877) (lf 4362592303) (lf 106390194929471084095537232) (lf 3391859)) (node (lf 819750800968704134) (lf 15638143177) (lf 131957301805228) (lf 123156980039726)))) (node (node (node (node (lf 4764852231) (lf 123159664394326) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 7315628109) (lf 1085497268139327664)) (node (lf 113811198713999) (lf 132504104607917) (lf 679955) (lf 3326211)) (node (lf 100615582834835) (lf 66524816023577) (lf 136904298930389) (lf 3539279)) (node (lf 53330676293661) (lf 106115489988768) (lf 1612345298024710182) (lf 3473791))) (node (node (lf 92919001325703) (lf 11879686315) (lf 12322848423038629232654) (lf 16443416757)) (node (lf 114910844559503) (lf 417811) (lf 14832836821) (lf 3522845)) (node (lf 84122774184073) (lf 136902151184553) (lf 1558297153620230170) (lf 3473761)) (node (lf 1008894837687255184) (lf 12027736546106405347334) (lf 13282196226605859799080) (lf 100065759117336))) (node (node (lf 13624254603) (lf 97318524510351) (lf 62128917192781) (lf 136905574121656)) (node (lf 5570256915) (lf 12416622741) (lf 119311441649815) (lf 3359031)) (node (lf 7969822190145161576584) (lf 4362575901) (lf 1008927826794610844) (lf 3539307)) (node (lf 56628540137479) (lf 5973286983) (lf 199018853187626) (lf 1425454))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 132505178579089) (lf 1056863)) (node (lf 86321931657363) (lf 101167352135846) (lf 53332287332377) (lf 3506497)) (node (lf 121508719730843) (lf 1581121) (lf 106390194929471083827036192) (lf 3277173)) (node (lf 3288670247) (lf 1663051) (lf 62129722695729) (lf 113261912113206)))) (node (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 3154468875) (lf 15906480331) (lf 203417436569682)) (node (lf 927820697673220230) (lf 132503030800529) (lf 14228807826) (lf 3514795)) (node (lf 118209782161559) (lf 101717107974297) (lf 123709622395033) (lf 3473751)) (node (lf 53330676293649) (lf 1679561) (lf 127558852591782) (lf 85771570872336))) (node (node (lf 110512261243017) (lf 11879686285) (lf 114363102478534) (lf 70926621024313)) (node (lf 114910844559497) (lf 3825639475) (lf 14832803989) (lf 3309861)) (node (lf 101715631349911) (lf 9150449853405433594024) (lf 6510321693) (lf 3359079)) (node (lf 160532187676712) (lf 113812943986823) (lf 136904835915977) (lf 123155503644696))) (node (node (lf 11476885643) (lf 96768768688294) (lf 62128917192721) (lf 1121530463204868280)) (node (lf 12013707411) (lf 16443154581) (lf 118761685926038) (lf 3506487)) (node (lf 237595) (lf 12953559221) (lf 778327) (lf 3285391)) (node (lf 100617059377319) (lf 7047159881) (lf 7584194637) (lf 1753174))) (node (node (lf 918820095555379338) (lf 62126769446953) (lf 132506252353681) (lf 8658034801)) (node (lf 117110136348821) (lf 100617260679318) (lf 66526963769369) (lf 3195205)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 123709622460577) (lf 3424633)) (node (lf 7046832169) (lf 5302214667) (lf 13577380161132188991536) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 11342766217) (lf 13826089098) (lf 132507057856689)) (node (lf 43433863553039) (lf 106114751783081) (lf 1728595) (lf 8657838145)) (node (lf 47830433718291) (lf 66524816023607) (lf 119311441764505) (lf 3211591)) (node (lf 8117414157133615890572) (lf 96718788228421268019740704) (lf 1013430876934635680) (lf 3187075))) (node (node (node (lf 13355835527) (lf 136355548954736) (lf 13355835527) (lf 13355835527)) (lf 11544125578) (lf 15906611405) (lf 8121131093)) (node (lf 82209907429036952849072140) (lf 8855301943827497320592) (lf 6241853525) (lf 3391763)) (node (lf 963870385950048390) (lf 101717107875993) (lf 9150562459341049888920) (lf 3391835)) (node (lf 123705863938193) (lf 47834058006599) (lf 62129454243913) (lf 117657408552976))) (node (node (lf 1812062219) (lf 26941189349415) (lf 1712209) (lf 13872496542763149099064)) (node (lf 7674638256168252850316) (lf 7852236853) (lf 48934106488855) (lf 3359023)) (node (lf 119307280490633) (lf 1414164371881738282) (lf 15101305045) (lf 3539303)) (node (lf 1368103) (lf 127007486173319) (lf 136904835670185) (lf 100066027552796))) (node (node (lf 24740957921293) (lf 35737416622125) (lf 132505178595529) (lf 1941693)) (node (lf 12013756563) (lf 11437260579666835947558) (lf 53332287348821) (lf 3440955)) (node (lf 10403070090) (lf 12684992669) (lf 53332555800609) (lf 3506545)) (node (lf 127005875364007) (lf 14564335817) (lf 16175177901) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 7315497035) (lf 132506990739632)) (node (lf 113809185431691) (lf 132504104607919) (lf 5704933395) (lf 3227907)) (node (lf 47832446984199) (lf 66524816023605) (lf 136903762043081) (lf 3440975)) (node (lf 53328528777241) (lf 106115288670369) (lf 1612345848116297798) (lf 3383707))) (node (node (lf 7305658333200028598407) (lf 3288702989) (lf 12322848423588720623686) (lf 16712114389)) (node (lf 97316511015049) (lf 434227) (lf 14832804051) (lf 3375385)) (node (lf 84626873552489231146975240) (lf 136902151184565) (lf 1558297154291384394) (lf 3539291)) (node (lf 123708011454617) (lf 47834057990151) (lf 66528037642313) (lf 136349106503696))) (node (node (lf 9597722763) (lf 11142112670088899641358) (lf 62128917192783) (lf 136905641107641)) (node (lf 5570207763) (lf 12148170901) (lf 12617996333166656798742) (lf 3506479)) (node (lf 7969714099905612644488) (lf 1548349) (lf 15101304989) (lf 3391851)) (node (lf 30239724199943) (lf 1035945575462789254) (lf 7315677227) (lf 126454307012636))) (node (node (lf 112709673787531) (lf 26941189333009) (lf 132505178595473) (lf 16443482301)) (node (lf 15944596496403) (lf 101717107859607) (lf 48934106505241) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 516151) (lf 106389051217826615441096736) (lf 3424627)) (node (lf 1035927981531660455) (lf 14564270217) (lf 1974385) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 100344827939109294114947084) (lf 7852548179)) (node (lf 113811198697611) (lf 132503030833297) (lf 118211795902611) (lf 3350935)) (node (lf 118207768879251) (lf 66524279021593) (lf 123709622493337) (lf 3359063)) (node (lf 35736342700049) (lf 106115221553312) (lf 128108608413863) (lf 3506559))) (node (node (lf 110511187370119) (lf 12684992683) (lf 114912858300615) (lf 136355885252788)) (node (lf 97317584773261) (lf 100617462112403) (lf 16443449557) (lf 3178789)) (node (lf 101715094462613) (lf 136902151184537) (lf 1810525) (lf 3490145)) (node (lf 1008911880453062800) (lf 12027736550504451858438) (lf 136905372803303) (lf 105563317338136))) (node (node (lf 10403045515) (lf 97318524477583) (lf 62127843418129) (lf 136905573990584)) (node (lf 82814444134824463330082835) (lf 16443187381) (lf 118211661586583) (lf 3408183)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 794719) (lf 3178861)) (node (lf 10846928735012546469894) (lf 7047028807) (lf 199018852991018) (lf 1490998))) (node (node (lf 112710479126669) (lf 35737416605713) (lf 132506252353737) (lf 1056831)) (node (lf 99516339658901) (lf 101167352135830) (lf 66526426865689) (lf 3522881)) (node (lf 103914386137229) (lf 35738222010417) (lf 123709890961617) (lf 3342709)) (node (lf 3825541159) (lf 5302231115) (lf 70926084153393) (lf 117659958689846)))) (node (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 385067) (lf 13758980237) (lf 203417436569650)) (node (lf 927837190414786698) (lf 132504104607889) (lf 14363025554) (lf 3547567)) (node (lf 118209782145171) (lf 136901614297269) (lf 136904298930329) (lf 3490135)) (node (lf 88521223381137) (lf 1745097) (lf 127558852591782) (lf 1179664))) (node (node (lf 756688309946753158) (lf 15906250925) (lf 936862535504150670) (lf 66527500640313)) (node (lf 114910844690577) (lf 4094074931) (lf 16443416725) (lf 3326245)) (node (lf 119307817394327) (lf 9150418326558640242840) (lf 6241820701) (lf 3408231)) (node (lf 1417385) (lf 127008023060679) (lf 136904835915945) (lf 126454038577176))) (node (node (lf 13624369291) (lf 96768768688270) (lf 123709085573325) (lf 2007277)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3522871)) (node (lf 221203) (lf 106115557073053) (lf 778319) (lf 3375473)) (node (lf 127005338443943) (lf 14027399367) (lf 7584194605) (lf 1835104))) (node (node (lf 918828891648401546) (lf 62126769446929) (lf 8855446076609906966728) (lf 8658034785)) (node (lf 954848893111279762) (lf 1515577) (lf 66526426767385) (lf 3227973)) (node (lf 8117288054694580748428) (lf 96716463925156082222497824) (lf 123709823844560) (lf 3449251)) (node (lf 7046897705) (lf 5302214667) (lf 13577312604388730732592) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 1679437) (lf 132507057660081)) (node (lf 43433863536651) (lf 97318524493969) (lf 5839167571) (lf 3162371)) (node (lf 47830433718279) (lf 31339772715033) (lf 123709622509769) (lf 3490125)) (node (lf 1318945) (lf 106115557171377) (lf 843875) (lf 3219847))) (node (node (lf 11208417415) (lf 1417261) (lf 15906480269) (lf 8121131061)) (node (lf 82209907429036952849072136) (lf 8855301943827497287824) (lf 5973385237) (lf 3277077)) (node (lf 1253401) (lf 136901614297257) (lf 6241804363) (lf 3440987)) (node (lf 123708011454621) (lf 56630151028807) (lf 62129454243881) (lf 123154966773776))) (node (node (lf 5033287691) (lf 26941189316623) (lf 53331750412365) (lf 13872528070709319761976)) (node (lf 7674638256168252850312) (lf 93091568025198314593337364) (lf 47834326425623) (lf 3408175)) (node (lf 101715631349897) (lf 1414164371881738266) (lf 123709890928797) (lf 3309929)) (node (lf 30239724216359) (lf 127008023044231) (lf 1080992019110232232) (lf 105563585773596))) (node (node (lf 42333143965709) (lf 26941189365777) (lf 114912858284177) (lf 1810621)) (node (lf 14161240211) (lf 11437260579666835947542) (lf 53332287348809) (lf 3473723)) (node (lf 1286173) (lf 532543) (lf 53332555735073) (lf 3539313)) (node (lf 127005338427527) (lf 15638077641) (lf 132507057627309) (lf 105564793733166)))) (node (node (node (node (lf 1543626759) (lf 131955220676686) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 6241787981) (lf 132506990543024)) (node (lf 96216999387271) (lf 132503030849681) (lf 712787) (lf 3260675)) (node (lf 10256632912558071889926) (lf 66524279119897) (lf 119311441666201) (lf 3457359)) (node (lf 35736342732817) (lf 106115490054320) (lf 1612345848116297766) (lf 3408255))) (node (node (lf 22541666230281) (lf 7315267629) (lf 12322848423588720623630) (lf 16712114357)) (node (lf 97317584773263) (lf 3557187603) (lf 16443416787) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 1558297154291384346) (lf 3318163)) (node (lf 123708011454609) (lf 56630151012359) (lf 66528037642281) (lf 85772107743256))) (node (node (lf 10403029131) (lf 11142112669538808283150) (lf 53331750412305) (lf 136904835801273)) (node (lf 1812127763) (lf 16443154611) (lf 12617996332616565440534) (lf 3522863)) (node (lf 7969822190145161576596) (lf 4362575925) (lf 14832803997) (lf 3441003)) (node (lf 56628540203047) (lf 1646665) (lf 6644391979) (lf 131951865233436))) (node (node (lf 95118293049483) (lf 35737416622097) (lf 132506252353741) (lf 15906611389)) (node (lf 29139004497941) (lf 100617327796375) (lf 66526426882073) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 516143) (lf 106390194929471084095537184) (lf 3506547)) (node (lf 1035923583082487942) (lf 15638012041) (lf 70926084186217) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 14027432139) (lf 7852417075)) (node (lf 113811198697607) (lf 106114751733905) (lf 14363033811) (lf 3449251)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3408215)) (node (lf 53328528744465) (lf 869298094524989600) (lf 15571148998) (lf 3539327))) (node (node (lf 92919001391241) (lf 15906218155) (lf 114912858267791) (lf 2039929)) (node (lf 114910844559501) (lf 12081062034) (lf 14564368533) (lf 3195173)) (node (lf 119307280507029) (lf 136901614182553) (lf 6510321749) (lf 3514795)) (node (lf 1008911880453030032) (lf 118211393167559) (lf 132506789404873) (lf 113259898847256))) (node (node (lf 11476787339) (lf 96218744414351) (lf 62128917192777) (lf 1121530463204868280)) (node (lf 10134659219) (lf 12685058197) (lf 118761685926086) (lf 3424567)) (node (lf 1269787) (lf 4094009373) (lf 6510338135) (lf 3244397)) (node (lf 10847144907794660253702) (lf 4899528713) (lf 199018181902378) (lf 1572928))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 123709085524113) (lf 778303)) (node (lf 117108525703317) (lf 828762948696850582) (lf 66526963769417) (lf 3547567)) (node (lf 121506572181645) (lf 35738222010401) (lf 123709890961569) (lf 3252619)) (node (lf 2751782921) (lf 630859) (lf 62129454063665) (lf 123157516910646)))) (node (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 352267) (lf 14832771277) (lf 203417436438578)) (node (lf 927837190414786694) (lf 7084346957107568115856) (lf 1744981) (lf 3383707)) (node (lf 118209782145159) (lf 106115288719529) (lf 136903761928345) (lf 3539287)) (node (lf 106113677893785) (lf 1745101) (lf 15503769766) (lf 95667175669776))) (node (node (lf 900812294115631238) (lf 15906349229) (lf 114363102478478) (lf 13872528070710125199448)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 9003002018649834406036) (lf 3162407)) (node (lf 101715094462601) (lf 4094058539) (lf 6241755165) (lf 3424615)) (node (lf 1482921) (lf 118210990497927) (lf 136905372803273) (lf 131951596797976))) (node (node (lf 13624500363) (lf 96768768655502) (lf 132505178595533) (lf 2007261)) (node (lf 10403111059) (lf 1499191) (lf 118761685827734) (lf 3211577)) (node (lf 221195) (lf 12953559213) (lf 6376054863) (lf 3441009)) (node (lf 100616656707719) (lf 14564270279) (lf 62129722466349) (lf 1884262))) (node (node (lf 1171471) (lf 106114751783085) (lf 8265082710607389065360) (lf 8658034753)) (node (lf 954862087250813074) (lf 35737953558581) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 8117414157133615939732) (lf 96718788228421268288241712) (lf 123709823844512) (lf 3473785)) (node (lf 89464347826477860678582280) (lf 614411) (lf 13577380161132188794928) (lf 113262583201856))))) (node (node (node (node (node (lf 1204363) (lf 136352327729216) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 5436448843) (lf 132506789224625)) (node (lf 9961593089371192508422) (lf 132503030849705) (lf 5839167571) (lf 3187075)) (node (lf 47832447000599) (lf 66524279136281) (lf 136904298930391) (lf 3359055)) (node (lf 18143888220177) (lf 106115557171361) (lf 1892455) (lf 3416479))) (node (node (lf 13355901063) (lf 4094009387) (lf 8707854109071898132620) (lf 7852433461)) (node (lf 97316511015053) (lf 8855301943827363070096) (lf 7852499029) (lf 3162391)) (node (lf 48932092846101) (lf 136901614297241) (lf 6241804315) (lf 3473755)) (node (lf 106113677861009) (lf 56630687899719) (lf 66527500755017) (lf 126453501706256))) (node (node (lf 2885902347) (lf 11142112670088899674150) (lf 44535523155985) (lf 136905641238745)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 12617996333166656897094) (lf 3440943)) (node (lf 119309428072601) (lf 1414164371881672730) (lf 15101305037) (lf 3342697)) (node (lf 56628003282983) (lf 963883583378350214) (lf 1117020816129196200) (lf 113260167282716))) (node (node (lf 42334217707533) (lf 62125695688749) (lf 132506252353743) (lf 16443613405)) (node (lf 14161436819) (lf 11437260579666835849238) (lf 66526963769431) (lf 3522875)) (node (lf 33537319477275) (lf 4362592311) (lf 53332287299617) (lf 3359091)) (node (lf 127005875298439) (lf 14027399305) (lf 15906480301) (lf 113261375242286)))) (node (node (node (node (lf 2617368583) (lf 136353267253326) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 7315529805) (lf 132506722107568)) (node (lf 113809185431687) (lf 106114751766673) (lf 5839151123) (lf 3293443)) (node (lf 10256777027746147745798) (lf 66524816023593) (lf 136903762043033) (lf 3490127)) (node (lf 53328528777233) (lf 106115490054304) (lf 1612345848116068390) (lf 3441023))) (node (node (lf 84122371432583) (lf 7315365933) (lf 12322848423588720590862) (lf 136905641074869)) (node (lf 114909770817679) (lf 450611) (lf 14295916693) (lf 3522841)) (node (lf 84628054252200188107210760) (lf 106115288604825) (lf 1558297154291318810) (lf 3375457)) (node (lf 864779649611399312) (lf 12027664488512367419398) (lf 13282196222757367775272) (lf 1245208))) (node (node (lf 11476770955) (lf 97318524510375) (lf 62127843434513) (lf 136905574121688)) (node (lf 5570224147) (lf 12685090997) (lf 119311441748119) (lf 3391797)) (node (lf 7969822186296669536392) (lf 4362575917) (lf 14832738461) (lf 3457387)) (node (lf 56628003266567) (lf 5436416071) (lf 199018853187658) (lf 136349911810076))) (node (node (lf 112710479093899) (lf 62126769446959) (lf 123709085556881) (lf 134156258083004)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 66526963769429) (lf 3473729)) (node (lf 103914386186389) (lf 4228309039) (lf 106390194929471084095471648) (lf 3539315)) (node (lf 1035927981128999046) (lf 8560262142083443769480) (lf 62129722695761) (lf 105565330604086)))) (node (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 3154485291) (lf 14832738507) (lf 6644457523)) (node (lf 783705509597364358) (lf 132504104607913) (lf 117661972979858) (lf 3482023)) (node (lf 118207768879239) (lf 106115288719541) (lf 136904298930377) (lf 3424599)) (node (lf 53330676293657) (lf 178126521466952) (lf 15571148966) (lf 83572547584016))) (node (node (lf 110511187435657) (lf 12685025453) (lf 113813078204559) (lf 66528306077753)) (node (lf 114909770817673) (lf 1482805) (lf 16443482325) (lf 3260709)) (node (lf 88520954929289) (lf 7084382990303170461848) (lf 6510321741) (lf 3539297)) (node (lf 8265006124671490523280) (lf 127007486189767) (lf 132506789404841) (lf 117657945423896))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 62127843385361) (lf 136904768684216)) (node (lf 10403094675) (lf 16443220149) (lf 972895731106496662) (lf 3473719)) (node (lf 1946378259) (lf 106115557138589) (lf 6510338127) (lf 3342701)) (node (lf 10847144912192706764806) (lf 7047094345) (lf 1941613) (lf 1687630))) (node (node (lf 774704907479523466) (lf 35737416572945) (lf 132505178546321) (lf 210015311609918)) (node (lf 117110136316053) (lf 101167352037526) (lf 53332287234073) (lf 3178821)) (node (lf 121508719730837) (lf 35738221944865) (lf 123709890896033) (lf 3375481)) (node (lf 3825606697) (lf 647243) (lf 13577380161132188991568) (lf 126456051843126)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 15906513101) (lf 203416228479026)) (node (lf 927837190347636870) (lf 8855301943827497320616) (lf 5973385299) (lf 3244303)) (node (lf 819738705199775878) (lf 106115288719513) (lf 9150593986187843240136) (lf 3211609)) (node (lf 123705863938201) (lf 14228750536) (lf 1908841) (lf 105562780467216))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 114363102445710) (lf 13872528070710125199416)) (node (lf 7674566190327676371080) (lf 3825639445) (lf 1761367) (lf 3211559)) (node (lf 119307280507017) (lf 4228210715) (lf 53332555767837) (lf 3457383)) (node (lf 1482925) (lf 127008023109831) (lf 136905372803241) (lf 136349643374616))) (node (node (lf 7453250302387237781643) (lf 96218677297294) (lf 114912858316945) (lf 2007229)) (node (lf 12013723795) (lf 31339772796967) (lf 118211594469526) (lf 3359035)) (node (lf 10470252690) (lf 12953559197) (lf 1843297) (lf 3457393)) (node (lf 127005875314855) (lf 15638012103) (lf 1639371844329504812) (lf 1966192))) (node (node (lf 25839664226315) (lf 97318524526737) (lf 8855378520966094717072) (lf 8657969249)) (node (lf 954862087519248530) (lf 35737953558569) (lf 123709622509781) (lf 3342661)) (node (lf 8117414157133615939724) (lf 96718788228421268288241696) (lf 123709823778976) (lf 3506553)) (node (lf 11879653543) (lf 113813212455051) (lf 13577380161131920359472) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20963d282710fd1 0x209e138827b0fc9 0x209c3ce826f0f3d 0x112c2ab842a8f3b) (w 0x20a61f1839e904f 0x20ae22083db0879 0x1ce2416c1170011 0x1dec363482f8f16)) (q (w 0x2072419c73d1063 0x1eea41ac8190b42 0x1e2c375483789f2 0x206c27c87bc9073) (w 0x1a6c379483b9046 0x1eba41ec3830de7 0x21063f0883f89f2 0x20de41088371031))) (q (q (w 0x1bb43bcc77b0ef1 0x210e286839e8ddb 0x1f8a361c78b0d85 0x18f23f1c36906ce) (w 0x1e2433b48458b42 0x1e2c3bb469d8d3a 0x21263c58788908f 0x15c4425c6770e5e)) (q (w 0x213e4178776909b 0x21462d088450b16 0x1e9a36fc78b0dbd 0x1e6a3d3c81f08b2) (w 0x1ae2429c7df08b2 0xe5c0dc86fd0e5a 0x215e34b873e90ab 0x21243bb48598b22)))) (q (q (q (w 0x216e42286771093 0xbca423c8470da1 0xf942e4485d85f6 0x218610285c890bf) (w 0x22431c01f087d 0x1054414486580ae 0x1d6a434c43f10cf 0x21b63c4886b8f16)) (q (w 0x21be22f8465073d 0x91a350c7350d41 0x9bc1c14871839a 0x21d63c9867690e7) (w 0xbca43bc3a1087d 0x6542b848798202 0x45c26e487b88b2 0x21a6434844090fb))) (q (q (w 0x92243fc5530fb5 0x220e3e888818436 0xe0c2b8863b0bfd 0x2216375872f0eb6) (w 0x171a443c30305c5 0x10e2444c3df0b26 0x107c305488b87fe 0xf8c26e488d8c1e)) (q (w 0x21ac39c488f87b6 0xf2422e839e8e73 0x12a4433489187b6 0x224e0f1859690cf) (w 0x1f943f788030b66 0x195a44ac807100a 0xca40e048978a1e 0x226e23385809133))))) (q (q (q (q (w 0xe0244ec3230291 0xd7c3ea489f86ca 0x228e39a87329143 0x1d8438648a58de2) (w 0x229e14b83928e1b 0x1f52454c4730b01 0x1c3a455c7db0d06 0x22be36588ad8e6a)) (q (w 0x1c8234ac6950da9 0x22c639787218f16 0x1ada459c7870dc1 0x3bc0dc86a50eb2) (w 0x1a962b787da81df 0x151c2a18461073d 0x10e245ac57d0b02 0x1e3c33b48b7877e))) (q (q (w 0x151c22d857e8f1f 0x22d428c8513073e 0x151c2a1839e9173 0x22f619788989177) (w 0x1f4a421c5031085 0x1a5c36448bf855e 0x584003815e9183 0x58617387ee82bf)) (q (w 0x1f62461c45b073d 0x1b42462c7d70aba 0x1a6436c46d18f16 0x1c5e3bd8716918f) (w 0x1d92389c78b0e25 0x1f523b2c5ff0d36 0x1d843c848c986ca 0x1b32364c6770d92)))) (q (q (q (w 0x87c12d48cb8d36 0x233e13e8390919b 0x78c17c48d186ba 0x2356389872e91a7) (w 0x207246bc50f0ca5 0x23663fa88010606 0x6e436e87850d69 0x1a64399856e8dbb)) (q (w 0x237614181c091b7 0xe5a46fc27d0381 0xcbc0e048e18dee 0x6e434986ba91c7) (w 0x1aee1b387d28d27 0xe0246fc28311bd 0xdbc3f248e5914a 0x239e145838c8fcb))) (q (q (w 0x1c1a474c8b30da5 0x11cc45d48eb8f16 0x23be3c3872291db 0x23b43ef48f18e2a) (w 0x1f5433e87e091e7 0xe7c236857a91eb 0x195c31585bd1176 0xefc21f48f78ca6)) (q (w 0x23ee246852c91f3 0x23f633c8681100d 0x1f8247fc42f0fad 0x2072480c7db0cf6) (w 0x201a481c6790cfe 0x2072482c8010cf6 0x241648286830cfa 0x241e3fa867b0ff5)))))) (q (q (q (q (q (w 0x10fa484c8570e31 0x20c436a490b8126 0xb5c10581c08dab 0x20c611b86530cae) (w 0xd74486c2910721 0xe4c28d8830921f 0x20c618f81ab071e 0xb5425c817701fd)) (q (w 0x1a6438788fe9223 0x15c04b46998d96 0xbc2387c43f0872 0x35448848ff8592) (w 0x244e1b687d09223 0x23fe0f188ff11bd 0x166a48ac5590fb1 0x78c12f491783c6))) (q (q (w 0x10f41e5805d1233 0x1e2248dc093087e 0x1e2633b83811072 0x20e63ea83690fa1) (w 0xa04306823504b1 0x16842c7491d88ce 0x24863ee87df123f 0x168449087390bfd)) (q (w 0xc52490c7dd0fbe 0xb2c07f43158dba 0x248649087e08dbb 0x248e40c867b1041) (w 0x602448c8910c1d 0x1362492c54f06c6 0x171a493c5030926 0x24a6306860b07ca)))) (q (q (q (w 0x972495c2cd0569 0x1e4a496c1d90506 0x19ec41147938e6a 0x183a481c9031036) (w 0x1202497c3e307d2 0x10fc22083e3082a 0x24ce34b875e9263 0x12061cd839d0901)) (q (w 0x10fa49ac78b0e91 0x9b41c149378786 0x1dae3bd876a9273 0x21ac3a4493b8dc6) (w 0x1d9e3c587668e93 0x1dba3c5c5d70c15 0x8040f5476f8d36 0x24f61e0802a83d7))) (q (q (w 0x23c49fc08b0011 0x250e3c386d29283 0x19124a2c20f07dd 0x110c21f49478eee) (w 0x252e11881c09293 0x1a124a6c2070381 0x4359894f8f06 0x188c32049518372)) (q (w 0x25563c3876892a7 0x24abc21b0499 0xf2a342c6870d0a 0x9c21f468787b6) (w 0x1104343843c92b3 0x256e11882228d0f 0x1b844aec7870d89 0x97c4ad825c8dc3))))) (q (q (q (q (w 0xc0418187be92bf 0x1fb610d87ec92c3 0x1b9a4b1c463073d 0x7342c8469b8d36) (w 0x259634b86d68dcf 0x17fa4b3c3030705 0x19124b4c45904e2 0x21ac383496b8b42)) (q (w 0x1d7c34b86ee8e0f 0x168422c85fe8d2f 0x1d7e47482e28ddf 0x702435c3030fa9) (w 0x18ca474c359052a 0x44c26b496d8966 0xa2c3ef496f9086 0x1da64ae876892e3))) (q (q (w 0x1b944b9c7610e9d 0x8cc11b825a92eb 0x25e60ff825a92ef 0x164417189650e7d) (w 0xabc1a2473f8cea 0x25ee10d85d292cb 0x1d2a4bac975068d 0x25fe369897d8f0e)) (q (w 0x10fa0dbc46b036d 0x18142f4498188c6 0x260e2c285d48c0b 0x18224c2c69b0685) (w 0x25743a549878b6a 0x2576130860e8e97 0x9724c4c4670af5 0x9b43d4498b84c2)))) (q (q (q (w 0x25aa3f5c79d0fd6 0xc1c403496b8ce2 0xed427f839e931b 0x13724c7c4df09b2) (w 0x13724c8c505076a 0x12a4255857b0866 0x10ce4c8898f073e 0x110239ec77b0e79)) (q (w 0x12c41cf477b877e 0x84014843a931f 0x1b6c3b7861e9327 0x26560df82a68edf) (w 0x171a433c86709b9 0x265e304860d0416 0xe7a4ccc4b3073d 0x137a4cdc4ff0a0a))) (q (q (w 0x145c1cf499d8782 0x1c8e4a18722933f 0x16324a1c2a905f1 0xe7a4d0c96b109e) (w 0x262c2ff49a38956 0xa940dd82a29317 0x194c10785c48547 0x25cc2e942a58c9e)) (q (w 0x269e23088c2934b 0x1b324d4c8c10491 0x8040f646cd8eca 0xe423b2c2f905e6) (w 0x1bda4d5c393059e 0x1bde1cb8001129e 0x1b6036835b02f1 0x15f24a7c473073d))))))) (q (q (q (q (q (q (w 0x148c4d6c581083a 0xe3a4d7c399073a 0x15f24d8c393046e 0x1d6a4d9c57f07c6) (w 0x170c32749b58dbe 0x26de1ee83c68b87 0x15c2472c8e50ad9 0x1cd43b149b988b2)) (q (w 0x21f6421887c9377 0x26f6327820f0ca5 0xbca4dfc31711bd 0x237c4df89c18566) (w 0x6b4237857e937f 0x19dc42486409387 0x2126425856c8c83 0x14ac425c8ef0f19))) (q (q (w 0x1c8c17249c58cee 0xdac24682af0a5a 0xfcc1fc86f68e47 0xfe628384d887e7) (w 0x15ec2be81a308fd 0x187a4e3c39d0736 0x182a1a0c5d50682 0x16cc30749c9852e)) (q (w 0x132c46a85709397 0x273e0ce838e939b 0x121624784850ded 0x123e28c8513073d) (w 0x1914130859f0c1d 0x267a4e8c3110706 0x11b44a7499f8a22 0x1d3c3b08726929f)))) (q (q (q (w 0x1d3e1fb85d50a56 0x76c004821f0381 0x17941cf476183ca 0x137a4e9c92f0c16) (w 0x25e412f49d5877e 0x10fc010870e92f3 0x16c029843c93af 0x14b4458856c93b3)) (q (w 0x1cce4dd873293b7 0xb94463c8c70e35 0x277619881c09377 0x15c24efc44b0bed) (w 0xa541c949e18892 0x27960ff81ec93c7 0x1c6a4f3c35f071d 0x19da3c9c6770f26))) (q (q (w 0x1bfc1cb478d8f1a 0x27a61af89ce8dff 0x16842c5884f0c89 0x27ae0d588b8909f) (w 0x162a4f6c6010c9d 0x27be2fb87398e72 0x1e5238dc7350e35 0x19dc1a489f18d36)) (q (w 0x1b6e37a86da93e7 0x27d633b82e50f2a 0x13624fbc107060e 0x21224fcc4d5004e) (w 0x8c21c49fb832e 0xbec1c949fd887a 0x280623389fc93ff 0x1352501c1ab071d))))) (q (q (q (q (w 0xf2a502c9f90792 0x17f2503c43913fa 0x141c1524a098896 0x2836283857a9417) (w 0xbc4179802503d9 0x28464f6857a941f 0x162a436c86d0ced 0x3841794a138b42)) (q (w 0x165c1008656942b 0x77c2cb4a178b76 0x1bee37d83969433 0xf1a50dc32d0381) (w 0x28762ca85970052 0x15c21e1c3c30b39 0x21842ce4a1f830a 0x16cc32748618b2a))) (q (q (w 0x288e010843e9443 0x1712512c3a109b5 0x23542b44a27840a 0x1bf41cb4a298996) (w 0x28ae2df81c08dfb 0x19da394c7350e51 0x167c2c549f193e2 0x28be07a84bc945b)) (q (w 0x14b24f8c9f10689 0x1602425c6771096 0xe32518c57f0962 0xea42154a33841e) (w 0x28de06f8008946b 0x182251cc3bf09a9 0xc041c14a3b8b66 0x28fe1908652947b)))) (q (q (q (w 0x1faa36ec0d90db9 0x19e442247eb86e2 0x249e0898926908b 0x21ea492c0751249) (w 0x19e4428487b8cfe 0x221e1b3888690a3 0x23fa4dcc67f1371 0x15144e348ff870a)) (q (w 0x220e4898882938f 0x23924e6c5551399 0x155451448e58d06 0x276e2a989da9453) (w 0x2442c67d1109 0x1a44000468f8d1e 0x1a2634480008d23 0x2345c68b0001))) (q (q (w 0x1a8c06940018d1a 0x1a3635981b881a7 0x6e2351c6b50371 0x1ae40dc46b38d6e) (w 0x7f636081fc8373 0xe5a162c6cf0589 0x1c1420943978df2 0x1ad63ca86768827)) (q (w 0x34a33bc7910ced 0x1e1c16240d38f0e 0x1ab639a86ac858b 0x1aba209c7350825) (w 0x1bd435846af8dea 0x7f637a81fc8d63 0x1a9a35bc7830e01 0x1e0c35e46a78f06)))))) (q (q (q (q (q (w 0x1a263c286888d73 0xe5a351c7850d45 0x1dd434543978f0a 0x1af63ba86fa8d17) (w 0x1aca000c7590001 0x1cb434746b38eb2 0x1b0639686fc8d1f 0x2222348c6e90d21)) (q (w 0x107c30246cf840a 0x1ba6001891a8c0b 0x70237ac5590e45 0xfdc51a46f985b6) (w 0x1bf647787088df7 0xdfa380c2370381 0x108c306470586a2 0x169c2d488548e47))) (q (q (w 0x1407087648b4f 0x1cd634e86ea8e5b 0x1d6614882970381 0x14c23bac5e1132d) (w 0x15c200478391e2 0x1e1e21f84390f0b 0x1bda3c8c9730ced 0xe4237bc3ab0746)) (q (w 0x38424b479586b6 0x22260d1857e892f 0xe0a48dc54908de 0x1bb43224a358e6a) (w 0x9842cf86ed8706 0x166a520c60d0c12 0x7fc1784a438386 0x2041d6842e948b)))) (q (q (q (w 0xeb624883f28103 0xdfa1f9c6fd0a55 0x1ca43a04a478de6 0xfdc1d4858b0a56) (w 0x277619589dc9493 0x10fa525c70d0861 0x293602b80030796 0x29465038a4f8802)) (q (w 0x1322529c2d31299 0x840044a55820e 0x2966310861894af 0x1c623a2c6c10e89) (w 0x161426385cf12e6 0x296e24683f70752 0x17fa52ec3570381 0xbec31b839304c2))) (q (q (w 0xe3c11b82a094bf 0x297c3224a618726 0x1ddc31e875b0eee 0x298e16781c094bf) (w 0x1a5e1c186970bfd 0x1c92396c0e70e59 0xc7c4e74a658ed6 0x5fc06b80fc94cf)) (q (w 0x8c26f40fd8306 0x29ae2cf860894d3 0x2712472c19111c9 0x441d949c587ee) (w 0x29b60e185968767 0x29be2a6854f073d 0x702538c6930ead 0x14c2539c2990526))))) (q (q (q (q (w 0x65c1bf4a758682 0xe8424184d494ef 0x29ee070849894f3 0x165253ec4dd09aa) (w 0xa6c1c84a7f8b6a 0x2a0e1dd85949503 0x2a161ef83db0c11 0x2a1e30683e50c15)) (q (w 0xece21683b30855 0x10aa544c11909b9 0x1a42545c40d0812 0x10bc2158045001a) (w 0x2a3e1b081c0951b 0x2fa548c11709bd 0xe8426e4a938836 0x104420485ce952b))) (q (q (w 0x2a663498746952f 0x165a109c0350425 0x162a54dc59d07be 0xd444724a6b94d6) (w 0x2a761e284dc91cb 0x2254fc6eb0705 0x253c2bf4aa18226 0x2a961d484c69547)) (q (w 0xe3c0a8891102a5 0x2a8c27f857c9223 0xe6c1ed8a7c954f 0xe6c1dd8a7c9553) (w 0x54c06a80fe9557 0x9843c54aad82a2 0x236e46d88748f17 0x7a2557c3210719)))) (q (q (q (w 0x2ac62cb85950052 0xbe417b82c70569 0x2ad627086529567 0x16f41cf4ab785f6) (w 0x142c280839e9573 0x2af62dc85949577 0x2a72541c5b91505 0xf7450e4abf823a)) (q (w 0x14541cf4ac18b2a 0x10744144ac38a3a 0xcd40e048298962 0x2b1e1998656958b) (w 0x2b2626e859305ed 0x2b2e316831b0ca1 0x2b363c7876b0c31 0x195a567c59f0b29))) (q (q (w 0xd40a84ad1864a 0x2b5631681c095a7 0x2b5e20a84171419 0x2b661b083630381) (w 0x183a1d6c4890759 0x123455244898886 0x1e3a3c9c793154b 0xa4c3084adb8ed6)) (q (w 0x29761ad8a5c95bb 0x171256fc0710179 0xefc2ca4ae18416 0x10e41ee8a0695c7) (w 0xf0443184dc95cb 0xe6c31582a490c7 0x2ba6315839e95cf 0x2b1252ac4e914a9)))))))) (q (q (q (q (q (q (q (w 0x541d84ac5865a 0x29f2575c4c9098e 0xeba576c39b076a 0x16341cb80170e06) (w 0x2bc61cb870295df 0x23a2579c3590381 0x23a61c9838f051e 0x23a257ac35d15e5)) (q (w 0x9e434948e9834e 0x7242c6427584ea 0xfc421e45a98b52 0x2be601081e895ef) (w 0xe3a57dc1a1071d 0x105c4c74afd8642 0x21d4394852e95ff 0x2c0e1ef84389603))) (q (q (w 0x258a582c11b09b1 0x20f439b496388ba 0x2c1e103860e907b 0xefc45b8785087d) (w 0xe641ce851e8f0b 0x2c2e1da87869613 0x218c21f88650871 0x2c36164870090cb)) (q (w 0x15c24d1c4171345 0x2b8a587c5f70e66 0x8742ea4b118b66 0xf0e0f383c2843b) (w 0x28e2589c4a90931 0x2c561df84dd01c2 0x2c5e07280dd13a9 0x2c662ca83e910c1)))) (q (q (q (w 0x1db258dc2d30381 0x178c0e0476d8e36 0x16ec19a8656963b 0x2af61db8abc866b) (w 0xe7a58fc1ff03d1 0xe742f44b21883e 0x19142fa83829647 0x228c3bc86eb0ae2)) (q (w 0x17d643a878f0d3a 0x131a592c48d0991 0x16842ff4b27891a 0x2cae1ee87869653) (w 0x2caa596c2a905e1 0x2bd41c74b2f8732 0x2cce31686529663 0x15aa59ac6690719))) (q (q (w 0x145c45d456b9162 0x1bea59bc5810afe 0xd1a1f9c3f707e6 0x108c3044b398d36) (w 0x41c37a4b3b873e 0x2cfe2f189dc967b 0x18225a0c45b133d 0xa3c0e04b438c8e)) (q (w 0x106c03d4b45852a 0x2d1e0ac852c8837 0x2d2601280e10011 0x3ba5a5c3c109b9) (w 0x49c25282bf0196 0x5ac29681f70456 0x1c841bf889f02da 0x1cdc39786f30d62))))) (q (q (q (q (w 0x142426e40cb86a2 0x49e18887fa81df 0xf0426e84a910d1 0x15141cf416b933a) (w 0x7de2bd816d8a92 0x8ae1a6830906fd 0xafe0108253163d 0x972184c53913b5)) (q (w 0xa0412d44a5811a 0x1c8604984408d63 0x2c7e4bc81ef04bd 0x100224bc4a9092d) (w 0x1e0c5524b4d882a 0x23c42634783891a 0x11a42bf4b4f8a62 0x2d4e194838e96a3))) (q (q (w 0xa3c3ca4b5586ae 0x2d5e1ab838e8f2b 0x1bb613785a10dd9 0x2d660bf80d70305) (w 0x18325adc20503dd 0x12b43194b5d846e 0x236428787b896bf 0x70c12f4b618602)) (q (w 0x2d964af87d096c7 0x10ea5b3c18f0f81 0x29aa5b4c3c1011e 0x23c21f4a6b90ae) (w 0x9743e84b6b8782 0x24c04a800896db 0x1f4a5b8c7d116df 0x2d2426e4b73839a)))) (q (q (q (w 0x25d42ea4b4989aa 0x6ec140892892eb 0x1b36366824a96eb 0x10fa5bbcb1309b9) (w 0x219c21f4b4d969a 0x13641ee83c890cf 0x78c17b4b7989be 0x167410281e896f7)) (q (w 0x2d843fa41e98b2a 0x267425484dc96c3 0x11ac3d24b7d8782 0x2dfe137826d1036) (w 0x174a3afc75f0689 0xefc2ce474b8e96 0x2e0e1f0814a9703 0x187a0f4c3bf03d1))) (q (q (w 0xad41794b858906 0x2acc0f681bd0402 0x73c0e38950970f 0x2e26157861c839f) (w 0x1872578caf1075d 0x232c1234b8b92aa 0x2e3e15782e2971b 0x275251ec26f1479)) (q (w 0x219e1df877b10ce 0x13725c8c3bf0b35 0x1cea5c9c3e907be 0x2e562c885d512fa) (w 0xcda5cbc0830495 0x194c4de82cf070e 0x2e1c0108ab29733 0x2a562708a949737)))))) (q (q (q (q (q (w 0x2e7601080230b39 0x223e1cc888f1615 0x91c1a181c31659 0x2602585c8cb0d36) (w 0x16cc2cb49818772 0x2e7e0e18246965b 0x269a5d0c4b30ca1 0x22ea5d1c5810a8a)) (q (w 0x70c4a14ba5876e 0x2e9e20b84009287 0xf2a516ca2d0c9d 0xf741e54ba987be) (w 0x18403189509757 0x2eb62de860880c7 0x1e6a5d7c59d0b89 0x2ece3eb8bb18106))) (q (q (w 0x231643f85071189 0x17fa5dac26f0fa9 0x1f943f74bb7889e 0x112c58747e38fc6) (w 0x26ec52a47e58cfe 0x2ee61038650961f 0x2eee3ea81910f81 0x19524efc67f13bd)) (q (w 0x1ad25dec3e307ca 0xdac3e94985930a 0x14bc37e842c977f 0x1bf61fb844f0cea) (w 0x96c12c805314ad 0x2f0618f8bbe94af 0x126235dc6bb0fa9 0x2f044644bc38956)))) (q (q (q (w 0xf1e54d83c69783 0x2f16103820104b1 0x52a5e3c3a10b39 0x178c5ba40338066) (w 0x113422c880c9793 0x2e4e5c985c69797 0x10aa5e6c94f0c1d 0x10840c14bcf87ee)) (q (w 0x1c9a5e8c5490afe 0x1c9e29583a11496 0x702525c1e105f1 0x2f5618e8bd3862e) (w 0xe4a5ebc5850fed 0x27e408f4bd98662 0x79412e4bdb89b2 0x2240044bdd973a))) (q (q (w 0x11d41cf4bdf811a 0x9412e4be188de 0x8d40e04be3803e 0xa1c14081c097cb) (w 0x194c1f48a2697cf 0xe7423e4be98ca2 0x2fae225856e88fb 0x2f1412e80550445)) (q (w 0x2f1610382010376 0x9bc5f6c5a10bf1 0x2fc601b814a97df 0x182a5f9c6b70d19) (w 0x12343ec4bf58b66 0x21d4456842c97ef 0x187a5fcc55b07ee 0x2fee341878f0ed6))))) (q (q (q (q (w 0x1a0c0cb883d0ad9 0xcac3d787d50d76 0x2b2c2708ac305f6 0x157c43f864f0ca2) (w 0x184241ec5330c5a 0x170c32b8667040e 0x17ac45d88f30a2e 0x16fc58345c38b7e)) (q (w 0x21325fec829160f 0x253c2bd4bff8d06 0x161456d861a9803 0x165c3e987dd055e) (w 0x16fc32b8201064a 0xcc459a4adb8c42 0x1a0c3ea89c9052e 0x16fc5688bbf15b6))) (q (q (w 0x2b6e4de855f10fe 0x26f234cc6990495 0x170e2e18c010c56 0x1f6a59ac62b1801) (w 0x193a2e1cadb0b86 0x28443374adb8c5a 0x2e1425e4a119176 0x16141cf876b055e)) (q (w 0x2e1633785e10f1e 0xdfc37586df12c9 0x29bc3e0835102b2 0x1f6c3418197170a) (w 0x1ebc3e98a1110fe 0xcb418d87d51192 0xbec16782d10656 0x16f43168a210fba)))) (q (q (q (w 0x7043168adb0ca6 0xfc44ba45c38b86 0x2cc3e884270436 0x6bc4648159051a) (w 0xd64551860d0f82 0x19bc2c2834b06c2 0x144445d846d0bc2 0x2122059c99f0a36)) (q (w 0x1f5429c86830322 0x19bc1b083590f82 0xaa42468bfa92eb 0x16141c682db0faa) (w 0xe7c3ec84b50cc6 0x25d42f086031576 0x1f6c43f864d09c2 0x1f7432385bd0166))) (q (q (w 0xd6447349758b66 0x1f5a56dc9131192 0x1f64572848d1492 0xa6c1c781b10a1e) (w 0x161413088e50faa 0x21fc3ee84e10c1a 0x105c33287c10fb6 0x20a4258839f0bc2)) (q (w 0x2b6c4ba853314de 0x19340e087dd0166 0x16fc2de85b30c8e 0x1942059c5c30b3e) (w 0x98441e4665859e 0x17844cf87db0c1e 0x20f641486091052 0x7045fe865d0ca1))))))) (q (q (q (q (q (q (w 0x20f605985c3107a 0x1824307865b1771 0x1f6c0cc8bfe91cb 0x18ac4b1894f118a) (w 0x1e6c48987d50ca2 0x29cc5f38297040e 0x2316472844309c2 0x1f5434181971099)) (q (w 0x19445e283311226 0x1ebc43f87db0c56 0x1784561899f073e 0x110c27088c50c16) (w 0x170c0e088e507c6 0x199433748c58166 0xabc58746658c5a 0x2efc17d848d020e))) (q (q (w 0x18b456586510fa6 0x1f643d787db10fe 0x178455d8ac3133e 0x2cc41e88c50cca) (w 0xc5c56d45c38b86 0x16143ee483d977e 0x23961fb852e918b 0x28da4bac477073d)) (q (w 0xbc417b8093012a 0x12b44d34b0f84ba 0x29f400283c8970b 0xfa42e44bb98932) (w 0x17425fdc64d041e 0x16ec2cb4bfd8436 0x300e0d587d497ff 0x58a602c5b9073d)))) (q (q (q (w 0x24421e4c0780b6 0x28da605c4691813 0x97417b82f1011a 0x303e32b87e0981b) (w 0x281c1e584170f0d 0x29bc1b1866e9823 0x1a0c1808a349827 0x216433b4c15832e)) (q (w 0x56458048598b0a 0x2f040a64b0186da 0x30662468b46982f 0x70260dc0291691) (w 0xe4418b8c1d86ba 0xd641c74c1f8726 0x704611c3171843 0x307e60f827d184b))) (q (q (w 0x2efa613c3210cad 0x13b43dc4c1f983e 0x13a440e4c2989ce 0x1eda615cc290f7e) (w 0xe4a616c81109f2 0x30c61418c2f863a 0x307e4648bbf183e 0x30ce16680e70569)) (q (w 0xf942e2860704b5 0xe6c1ce847e986b 0x30ac6168816986f 0x30ae144879a902f) (w 0x2261cc2cd05e1 0x13644fc8c3b8236 0x13541ef8a04987b 0x310646f838c987f))))) (q (q (q (q (w 0x9f4621c35d0719 0x962623c1c1188b 0x24b46068c4980aa 0xd740d881c103b2) (w 0x18b462083891142 0x13e43f08a3f0642 0x30363d784e10fb6 0x2ce059835d11cd)) (q (w 0xbdc17880df0569 0x31040ec8c469883 0x313651f862d1897 0x313e4648bbf09c2) (w 0x3104628c1d90381 0x1974221857a98a7 0xe840e181e31242 0xe3453e82f104c2))) (q (q (w 0x2b6c16b8631059a 0x3156622867318a6 0x150c62bc5e90cdd 0x18143374c59873a) (w 0x1ce45db4c5b8af6 0x1f743eb85a10b0a 0x316c45d83bb076a 0x1f7c62c8a7d0742)) (q (w 0x2b6c1ac838d04c2 0x19cc6228c551896 0x78c49443bb8fc2 0x6ec119823d04b2) (w 0x13b41dd87d88e73 0x1ebc2708c4f0fc2 0x2efc60681ad0f36 0xeee4648c1f06ca)))) (q (q (q (w 0x96448e821f0131 0x2f2455f81e304ba 0x120c3948b46957f 0xbac2c684d90e82) (w 0x19ba3a0c6750386 0x87c11a8c3d16be 0x137421a83c895b7 0x96c12c802105d6)) (q (w 0x2b6e2bd8aa915b6 0x9743eb807d0df9 0x14cc45d874115da 0x1f742d0858515b6) (w 0x165a37ec7e102b2 0x1bf40f18aab0b92 0x14c237ec7df0382 0x2afc37e474194f2))) (q (q (w 0x1f840e084ed0fb2 0xe2c1c38317063a 0x1e6c3e083bb0642 0x1ebc60681ad034a) (w 0xd942708c1f1192 0x16021ddc913177e 0x54c08a803d07ce 0xa240e082d5182e)) (q (w 0xe3c1c9828304fa 0x1f8237ecbc10356 0x1f641f684e7184e 0x54c08a8119007a) (w 0xa240e082d5182e 0xe3c1c9828304fa 0x138437e87db1782 0x139c26e87d885ab)))))) (q (q (q (q (q (w 0xfb41f08c270fc2 0x4dc27086fd0fb6 0xd943ea891305aa 0x1f6253cc3bb177e) (w 0x78401e4abf89ce 0x4dc53c82f703b2 0x244c16a81a71782 0x2efc1dd83650faa)) (q (w 0x139c26c87d8826f 0x12ec51f87e114f3 0xbcc0a786dd095e 0x6ec6294adb89c2) (w 0x31343f04b5f837a 0x2b6c08c87d909ce 0x1f6c16a819d026e 0xeec5e084e10dfa))) (q (q (w 0x244c1b287d5177e 0xb5608c87d8826f 0x22a21ddcc4904b9 0x2eca56dc399091e) (w 0x187a606c46708f2 0x1db62468b250eda 0x305e105820504b9 0x307e5d48c35087d)) (q (w 0x30f61cc84011055 0xf2624c3331405 0x6643ed4c4d87c2 0x13fc4d34c4f8f36) (w 0x266c2c04c558afe 0x181611d860498bb 0x2f0a24bc4cf092d 0x14420d4bc381ca)))) (q (q (q (w 0x317e62787d48837 0x30b25aac19d16a9 0x118c5d64c299852 0x31862ac8b24985b) (w 0x1bea525c11d1495 0xf8c55446fb8ab6 0x2a962ad8aa49553 0x8aa597c3e3165d)) (q (w 0xdc45b0422b86ca 0x1f962ab87e496c3 0x2fba5f5c67f17d5 0x1a0c53b4bef8cf2) (w 0x1e4e2ad879294ef 0x216a51ec3671479 0x156c3a7485b8cf2 0x1e0e2ad87828e9f))) (q (q (w 0x30525a7c559169d 0xda43764c1586ce 0x27ee34189fa8ddb 0x297a524c55d1491) (w 0x19f45204a5f8cf2 0x2c2e1b68b0a9483 0x32a4e8c67d13a1 0xc04e40cb826e)) (q (w 0x155452a409b8136 0x15562ac8b26813b 0x2faa52ac50b15d9 0x1a0451e4b278aae) (w 0x27162ad89c4947b 0x296a1f9c55d07e5 0x1a043764a5b8aba 0x25e64bc8c1e8ddb))))) (q (q (q (q (w 0x1e22065c1590195 0x8d42f44beb86a2 0x29a600f8a68983f 0x2efc631c1e11565) (w 0x319e117885498cb 0x2152634c5850b19 0xd641c64c6b8bb2 0x704637c31718db)) (q (w 0x31ce11a822298e3 0xeec6394c7580ba 0xc5c1c64c7384b2 0x20f46288c7298ef) (w 0x2efc489860d0bc6 0x31e6464844318a3 0x8d44bb8aaf1251 0x9740f1892d04b6))) (q (q (w 0xad400281ec925b 0x31f61648c7b9882 0x70c39e85850b21 0x24a42178c730e16) (w 0x31e433a85870752 0x2f54496807d063a 0x31fe5df88c91226 0x2641c880af0c19)) (q (w 0x9641dd8233046a 0x31fc3ee8c8183c6 0x244c5ea892d0fae 0x167263fcbbf1192) (w 0x8d43068c83886a 0x2f24642c1e304b2 0x2f5449687d918fe 0x31fe5df88c91226)))) (q (q (q (w 0x258c26f84a91691 0x2e4c3078c73086a 0x32160498c851252 0x2f52643c3c909b9) (w 0x2efc46489131792 0xc7463f8c851902 0x23244898bd5125a 0x15c43ed4c7f977e)) (q (w 0x31fc0028c649903 0x228c6404c659226 0x191404c877f123a 0x18340c2859f015e) (w 0x8cc11a83910c16 0x7c17582590776 0xbec5ea892d18ca 0x2efc09b86750ce6))) (q (q (w 0x1f8448988c918f2 0x78c0ec89288eff 0x9745878098923b 0x7c17b492d8776) (w 0x974057892d161f 0xe4c639860d123a 0x2efc46489130efe 0x76441e81c0925b)) (q (w 0x1dfc1c68739125a 0x1ce648988c9177e 0x244c2bc80b30cad 0x2efc39c83210726) (w 0x167c63440b39192 0x70c0f1860b0fba 0x244c6298c41047a 0x15c4397882f071a))))))))) (q (q (q (q (q (q (q (q (w 0x19cc09b80b30fb6 0xe4c0c2867518f2 0x23245df87390642 0x70c63487dc8eff) (w 0x1944178859f0b66 0x20bc3bf82d70592 0x2cc3ed85710e5e 0x31e409b86750ce6)) (q (w 0xc841c98185071a 0x2ce4648bbf0e72 0x2ce0598c511191 0x2ef417881e3144d) (w 0x1ce616b82c90ca2 0xbdc1788b0f146d 0x20f612e83bb0eff 0x3072496c1e317d1))) (q (q (w 0x20f449681d905ae 0x23241908aaf1226 0xbda41ecbbf0166 0x62c3e24bbd925a) (w 0x165c54d85c898a3 0xbdc629c31d0b93 0x2efc464883d0166 0x28dc62982f098cb)) (q (w 0x9741dd8c65003e 0x232441e80b3177e 0x1324243839698a7 0x46c0e987d90d7e) (w 0x4bc00481f507aa 0xdb433a8101003e 0x5c5df836b026e 0x187c26f8bf6825f)))) (q (q (q (w 0xbe455982a901ce 0x102c1c88185025e 0x1d9c2c685d50ba2 0x1abc389882f126a) (w 0x19141d087810eee 0x1f742c285a1109e 0x19cc3ef87e10f5e 0x20f40598bbf026e)) (q (w 0x8cc5e082fb1192 0x85412e83bb18a6 0x23245df8bd504b2 0xeec12e8bbf0efe) (w 0x1f6c0d6879a825f 0x121e225844f03eb 0xe32357caff0afd 0x1dfe17d8c4515e6))) (q (q (w 0xe74255847f0af5 0x78c462484f8736 0x7643bf88c89783 0x16323bfcbbf025e) (w 0x19143bb882f1782 0x1f843ee85a10efe 0x4bc0e181e30fbe 0x2cc5df81370ce6)) (q (w 0x188c37f40b3907a 0x2ce0598912825f 0x31022d7ca990b5d 0xacc177477f83fe) (w 0x116461588c8907b 0x194254cc9130166 0x113c4044bc185ae 0x12345a74bf78f4a))))) (q (q (q (q (w 0x4845b789369857 0xbdc1c782b30356 0xc5c0f188ff05e2 0x23fe141827d0382) (w 0xb6a49bc09512b1 0xe2415980d50cba 0x1bf42c0857b0242 0x70418b83cb07ba)) (q (w 0x2cc489828304fa 0xbc237ec8c9177e 0x10fc1298093146e 0x70418b89370dfa) (w 0x232447f828304fa 0x1bf65df80b31226 0x30ac2c2833f1729 0x10fc21e83a107e2))) (q (q (w 0x1bf417b81c304a6 0x4dc25f88ff0fba 0x9f40e083170886 0x113c3eb8bbf0506) (w 0x2cc46482890f36 0xcfe54c87db1226 0x2421e83ff0865 0xbdc4df825303c2)) (q (w 0xa0c13e81c1062e 0xe7c2a1857a8867 0x10f41ff83b509a2 0x24dc5b78009087e) (w 0xcfc3ec84330236 0xa243cd844f0fae 0x110c54c88c90fb6 0xcfe48980b3177e)))) (q (q (q (w 0x309c02e8b631241 0xefc26880090b8a 0x2efc339811b076a 0xa0c19f85eb04c2) (w 0xe8448980b31192 0x10fc21e86fd0867 0xbc237ec913126e 0x94c5b788ff8566)) (q (w 0x70418b86fd137f 0x2cc489828304fa 0x26fa37ec8c9177e 0xa0c13e81c1062e) (w 0x23245df80b31226 0x29740798182937f 0x65429987c10f5e 0x27345148185031e))) (q (q (w 0xe8420d84330fb2 0x1f6c4df843f087a 0x19cc08089370dfa 0xa243cd833f026e) (w 0x2324141827d0382 0x2482219c9130166 0xbcc0e182cd17d2 0x17ac130867305ee)) (q (w 0x70418b8b7b067e 0x2324059828304fa 0xe8437ecbbf1226 0x2dba49bc433087e) (w 0x10cc49b8253107a 0xa0c13e81c1062e 0x23245df80b31226 0x1f0452e838e8867)))))) (q (q (q (q (q (w 0x15a42b88539030a 0xc5c09b86750ce6 0x244c141827d0382 0x20f64648bbf0166) (w 0xe841d489170fb9 0x132c08086fc926f 0x17fc2cf89370dfb 0x1cbc39887131266)) (q (w 0x4dc33a8673107a 0x244c0598261177e 0x287c1c74937867e 0x168456587e0937f) (w 0x167c48b89cd8fba 0x21ec39889330bfe 0x19d433981190f5e 0x1e6c19f8261026e))) (q (q (w 0xa0c13e81c10512 0x2efc46480b31226 0x168432887e0922f 0x228c41e4a1f8b3e) (w 0x287c41ec5ff0ec6 0x2dec17987dd059a 0xc5c19f82610ce6 0x244c141827d0382)) (q (w 0x287e5df88c90166 0x1f842d088930fb9 0x24cc2ff859f184e 0x1ebc268887b0e62) (w 0x1f6450f8119122e 0x4dc33a8673126e 0xa243cd833f04c2 0x23245df80b31226)))) (q (q (q (w 0x2efc4498912926f 0xa0c13e81c1139a 0x23245df80b31226 0x16142c549cd8b3e) (w 0x14f42ee8412943f 0x1a8c1cb83ad00ce 0xaa435f87c10c3e 0xe3c17881d3034a)) (q (w 0x16341ac81c303e6 0x287c1d285850c46 0xdb43f088450c8a 0xc5c15b836b026e) (w 0x2efc141827d0382 0x20bc3b189370fb6 0x2043ae87790ece 0x27342ff875b11d6))) (q (q (w 0x1e6c33a867304c2 0x244c05988c90512 0x19e19f84330fae 0x171431783df14f9) (w 0x2062838c27147e 0x2043ec83a90df9 0x4dc33a858700ce 0x9f40e085eb177e)) (q (w 0x1f6c48988c90506 0x1c4c21987d7126e 0x9844e685ff0eb6 0x19e339833f0166) (w 0x28fc2838c610fb1 0xbc416685c90202 0x19c3ee81e316f6 0x27342ff875b0e26))))) (q (q (q (q (w 0x10cc3eb89370fb6 0x17ac13081370ce6 0x9f40e08317067e 0x2efc05989130506) (w 0x78c2e440679192 0xa0c2f58bbf0103 0xdae46480b31226 0xe3c2bc857718b5)) (q (w 0x1de431e862106b2 0x1f742d085ff0eba 0x98409b867306d6 0x9f40e08317067e) (w 0x2efc05989130506 0xdae3f080671192 0x13242c686130c79 0x1d74389882f0ef2))) (q (q (w 0x245c2ff87d90eb6 0x24843ee83a10b42 0x19d433981c303c6 0x2cc1308bbf026e) (w 0x1f8419f85eb1226 0x19cc4df436d8202 0xc5c19f81370cea 0x2efc141827d0382)) (q (w 0x244c05988c90fb6 0x16842e487dc826f 0x4dc39889330bfe 0x19cc1b682f10592) (w 0x70418b833f04c2 0xa0c3f08bbf04fa 0x2cc464836b0fb6 0x20f21b6c9130bd6)))) (q (q (q (w 0xdb45bd87dd0b42 0xc5c19f82610ce6 0x2efc141827d0382 0x23241b587db0fc2) (w 0x245a1b5c9130166 0x4ec3ed852109a2 0x18bc613857907c6 0x78c127892d186a)) (q (w 0xe3c17982f104a6 0x17ac1b580670e72 0xa0c13e81c1062e 0x23245df80b31226) (w 0x17fc399813686db 0x194451f859f0af2 0x1ce41c7836d059a 0x17ac130867306d6))) (q (q (w 0x9f40e08317067e 0x2efc05989130506 0x1672033c0671192 0x31844084137878e) (w 0xdae1fb8530867f 0x23221b6c3f70ba9 0x2cc489806712e2 0x2ce21a809880cf)) (q (w 0x2621d2c4ad09b1 0xeb612e83bb003e 0xf1e23584670361 0xbca209c0910181) (w 0xb543d744338232 0x177618e81c085ab 0xe32309c0270241 0x2c0a317c3310506))))))) (q (q (q (q (q (q (w 0x18fa37ec5c507ca 0x6b43ed47138b42 0x1cce4ee838c8e63 0xbda39cc28d04b5) (w 0x9d437f475d804e 0x1d9e26881208ec7 0x20f606f8be30011 0x136426f83dd131d)) (q (w 0x23ae2bd87da9193 0x186a48bca4b1875 0x845874921918a 0xf941f18656926f) (w 0x141c28d812092e3 0x26fe0f0825e931f 0x1e6a4e6c1190f5d 0x12345244a2984e2))) (q (q (w 0x292e2eb89969493 0x10f254cc11b05e5 0x1632581c05500ba 0x183a587c5850b42) (w 0xfdc3eb4b9588ce 0x30ae1d487d697c7 0x1fc2629c2af05c9 0x73a62dc80b039a)) (q (w 0x16145244c6586aa 0xe3414885c29493 0x86c3a5888098f3 0x16cc558474b80ce) (w 0x186c3b4824698ff 0x31e41ae85c28ed3 0x32061fb880898f3 0x15f259fcb3f18f1)))) (q (q (q (w 0x16f43268c859176 0x31e41c283870c16 0x16f43268a109913 0x15cc3044c8b8c92) (w 0x15f2646c64f0cde 0x192c32e860b0716 0x31e46448c8b191a 0x18ac3338c009913)) (q (w 0x32242f0899f0c9e 0x22ec1c385829917 0x19242de86011422 0x32242f0899f1916) (w 0x25fc1714a1198f2 0xdbc2c281cd17fa 0x12843a2497f855e 0xf4c0fc85b10816))) (q (q (w 0x16442ea861f0c36 0x86c4bf82470b1a 0x25cc42b88c10b0a 0xb8c36989550dae) (w 0x1b4e1b781cd055e 0x6c23a2c9dd18f1 0x7bc609825d015e 0x7bc1dd4c89800a)) (q (w 0x2cf44094c8b8012 0x5642558c8b13f2 0x1fdc29987cb0aa2 0x1f22646c7bb1826) (w 0x1b640ac871b013a 0x41c2468c530dea 0x323e3ec809d80ce 0x564274856b0a59))))) (q (q (q (q (w 0x1f0c3f987f5091a 0x187a2b5c87f191e 0x16140ac852d14ca 0x1eb43db848d055e) (w 0x27e443f856b0f62 0x322c609839f0956 0x14cc2218a87191a 0x614644860d083a)) (q (w 0x193433787d10722 0x2a1c30686490b66 0xccc19082fb0c16 0xa445088c790662) (w 0x15ae59f874506ba 0x1eea644c6d31025 0x276644809d0da6 0x1fcc3f8848d07e5))) (q (q (w 0x12ac502809d0fee 0x17ac0d0846b0aa2 0x6c420e84430a66 0xe442d9864d1826) (w 0x19743058a870c1a 0xccc19082fb0c6a 0xd741488a1118f2 0x2762b58b3f0e8a)) (q (w 0x27433786490c15 0x2cfc3a2829106ba 0xa4458d409d98f2 0xfce4e4860b0cde) (w 0x20822a8c67b11b5 0x2ac42b5c7fb0da6 0xbec2f581c1062e 0x2ff448387908e8b)))) (q (q (q (w 0x1e462c2887f12fe 0x206441b89231091 0x2264033879110fe 0x2f4c3e882fb1562) (w 0x241e3c887ca8fe7 0x2062491c0670a72 0x2ac449187f512fe 0x1f4417d81c1062e)) (q (w 0x61c44c87b89247 0x1e5a508c7a50f92 0x19c483818f0316 0x70419483171562) (w 0xbec49187f31422 0x13403d49078fa2 0x70203dc18302fa 0x15fc483807b05a2))) (q (q (w 0xe2c14d828b0c0a 0x2132483c5d7040e 0x1e4440c4a118cf6 0x2c6e4bf87b08f23) (w 0x1e44508883709f2 0x19c0e083171562 0x1fcc3a28923033a 0x21fc3e8818505f6)) (q (w 0x13e436987fa8fe7 0x15aa491c8371636 0x165c3c889231422 0xcbc18e820100ce) (w 0xbec2f587d10fe6 0x2e3a2b5c87f030a 0x2efc42647f380ce 0x1f8433d887f030a)))))) (q (q (q (q (q (w 0x1fcc36d86b49247 0x19ec27c87b100ce 0xe845e7880e9637 0x306a59fc59515c6) (w 0x2cfc0f78b8f8006 0x1fec3f986d70e1a 0x248c27088171636 0x1fee0e1887f05f6)) (q (w 0xe844048c810855 0x7bc491c59515c6 0x21fc2708817171e 0x248e43f89229637) (w 0x8459fc22304b5 0x15544084b8f8006 0x7bc2ca89230742 0x1c3438d8b1b171e))) (q (q (w 0x1fd43f986d70db2 0x7040e183290ff6 0x15ac5ea8bc518e6 0x1f022b5c5d705f6) (w 0x156c3eb46d782b2 0x1fec5e787d68ff7 0x1fec5f185309247 0x248c38488ef0dae)) (q (w 0xe7c16884bd0906 0x165410083a10676 0x2e3c0f744bd8b2e 0x1f720f5c20103d6) (w 0x31cc3e887d312fe 0x175c17d84bd03d6 0x2f5423984670886 0x15ac0d581a50af2)))) (q (q (q (w 0x241c30783910886 0xfcc2f185e10cb6 0x198c30541eb813a 0x15a225ec38507e7) (w 0x2f522b4c4f90cf6 0x7ac330860b0522 0x1a54385456b897a 0x248e0e687f2920f)) (q (w 0x228c2b487b10f76 0x19ec35a88750db6 0x21fc3e880670e8a 0x1fca2b4c2fb0abe) (w 0x1b560e682470daa 0x19c3fa88190436 0x15a447687e90e8b 0x15ac55881c10652))) (q (q (w 0x98414582910886 0x19844e4860b0c12 0xbec25e81eb0a66 0x1e2c3a241eb813a) (w 0xe3225ec0670f22 0x16321f9c1eb07e6 0x230439e86770c72 0x12f412385698d8e)) (q (w 0x21fc40c8585039a 0x86c033881d0fea 0x12f63e882411562 0x182418385d712fd) (w 0x1f4c4f584670f5e 0x2743ee87fb0fc2 0xa5c14587d11562 0x6ac610456b87e6))))) (q (q (q (q (w 0x86c12346398382 0x15a60e685690e8b 0x22cc0d286d70691 0x91c1ac86c5071e) (w 0x15a43f681c1055e 0xe3a2b4c1cd0b0a 0x18e43dd478b95e6 0x15a62b48821060e)) (q (w 0x18e610d86d50fb9 0x1b5612488af0859 0xa2c3e885690c71 0xfcc13082970522) (w 0x15ac3e9809d03d6 0x27455884bd00ce 0xfcc145829704c2 0x175c1f885d2897b))) (q (q (w 0x30345d98609087a 0x23044b9888100fa 0x86c36b83490dca 0xa2c3e8829b04c2) (w 0x31f41c781a507e6 0xa5c1458a0f0552 0xd222b4c1eb07e6 0x1d1436288b30436)) (q (w 0x165c0e181a50dae 0xfcc130828b0fa2 0xfcc14b82910f16 0xa44579456b83d6) (w 0x1a6231cc3f3052e 0x110c2338c0d0ff6 0x148c25a86f88d33 0x196c2bd83dd09a2)))) (q (q (q (w 0x6ac34c86090cc2 0xaa41798639071e 0x16540e183a10ad6 0x98404e85690b2e) (w 0xa5c14587d10522 0x1f6c03381eb07e6 0x2e3435a44bd897a 0x27cc068861e8ad3)) (q (w 0xbc411782a9039e 0x16143e98bfd1616 0x165c15b87dd039a 0x91c03f81c30eb2) (w 0x1dac130821b1102 0x232c3c6897d0f1e 0x157c43f80670d6a 0x1f8433d829b0f36))) (q (q (w 0xfcc14584bd0fa2 0x183a068c09d03d6 0x19c4f843f388d6 0x15ae19082f0897b) (w 0x2ad231cc48d1711 0x19f441146998c42 0x82414f46e58d02 0x28d214fc0c3017e)) (q (w 0xa241c846f98606 0x1e4614783908f17 0x29da3f4c3a9085d 0xa140e047ed8622) (w 0x13d44f048af84fe 0x272608a82f692ff 0x16ac37f49e183ce 0x16be0fd85ae8b57)))))))) (q (q (q (q (q (q (q (w 0x91c124800f03ad 0x27c600981d483af 0x28d62cb8c170b91 0x75a53bc06902f1) (w 0x2bda0ebc68d0d72 0x25cc2e84ab580fa 0x2bde049825a95e7 0x194258dcb9d026d)) (q (w 0x146c3294b898b66 0x2f4e0ed8bfe977f 0x1ad25eac4790c19 0x11a42c04b399672) (w 0x265c1ef860897ff 0x306e13d8bb6982f 0x238a377c6ef0f45 0x70c12b48e386b6))) (q (q (w 0x31f65f085809843 0x1d8a640c45b091d 0x13bc37f4c8988a2 0x2d6e0108b5a9917) (w 0x2d1a646c9a70af5 0x12843144c8f8a72 0x18a635c868c8943 0x324655185110af9)) (q (w 0x324e43f88170c81 0x259264ac4b50305 0x144c5f0496580ce 0x193a64bc57d0afe) (w 0xca45014c998cce 0x15fc302866e9407 0x327633c87129937 0x327e033853911b5)))) (q (q (q (w 0x16342c883d30b61 0x24bc211839e8b63 0xa6c1f944238c1a 0x3286195838e87e7) (w 0x86c4c24ca38382 0x19c3af498580ce 0x269c4cf85808ebf 0x267a652c5450a92)) (q (w 0x329e2bf85810a92 0x187a654c62b12c5 0x2222250c61b0942 0x6b45a8488988f2) (w 0x32b625884229957 0x13f2657c21b03ad 0x2ae21cbc3970e3e 0x13f6306860f0bca))) (q (q (w 0x13f42f2c47112e9 0x25d610d83428e3f 0x2dec17883bb1079 0x161430f483d83c6) (w 0xeec11182589573 0x17141f486529963 0x2862659cacb0c5a 0x11dc4c3420f841e)) (q (w 0x29c653885de996b 0x183a65bc40b0bbd 0x128265cc5b508ee 0x1a4c1588cbb8ee6) (w 0x1a7c0434cbd839e 0x147432b40878d16 0x175228ec3270b72 0x1a2e2c2878d12fa))))) (q (q (q (q (w 0x1a7e16482cf05e1 0x15fc51884230b01 0x32fe033869c8847 0x25ea660c5c1073d) (w 0x2e7c2cb497b87ee 0x267c2be4b9f8436 0x331623a88ba9987 0xd1a64bc1a9192d)) (q (w 0x1b8610d88810dc2 0x331e0e08af50f21 0x259a664c3030f85 0x9145b6496784da) (w 0x916130807d0386 0x2fd2665c04f0301 0x1c7a666c23d046e 0xfb401e471f8526))) (q (q (w 0x1e8422587a887db 0xfa42904bcb9796 0x333e32986510962 0x11ac2df82990c1d) (w 0x258409387b099a3 0x25844c687b2824f 0x258608387ae8f63 0x194a4c6c26f0f11)) (q (w 0x1f7a196c62d065a 0x21b42ff4cd384de 0x335e0ff8ab099ab 0x1cda66cc3190381) (w 0x12225c6c1c3171a 0x9bc50444898b3e 0x1ff437d88029413 0x150429f86fe99b7)))) (q (q (q (w 0x204434187fe8a7f 0x204617d86568fff 0x1f1a66ec6830fb5 0x77c6204cdf82b2) (w 0x338e2d9865699c3 0x236c47784070a5d 0x5fa672c5370f1a 0x140b14ce780e2)) (q (w 0xd2c11f4ce98006 0x33b6039817a99d7 0x339a677c62b0ca5 0x3d40bd4ce786c6) (w 0x33ce079814899e3 0x5f267ac2051881 0x2b4a67bc0f306c2 0x9bc37c4ad38646))) (q (q (w 0xfac5374cf98cfa 0x2fa1f5c14d0292 0x1a044c64cfb80d2 0x33f615784bc931b) (w 0x1e6267fc59b0fb9 0x1912680c1910332 0x340e341830309ce 0x203a664ccc90f9d)) (q (w 0x187a682c7f10606 0x2faa683c2af091a 0x30a684c6830322 0x1a3a685c26100fa) (w 0x277a686c15b02ba 0x2f1a567c3a1159e 0x24ec1a44bc78386 0x1f1249dc6730c3e)))))) (q (q (q (q (q (w 0x178451d4d0f8a72 0x344e0e68c689a23 0xe4268ac67f0fbd 0x220a60ecc1d0eb2) (w 0x28a43ef4d179766 0x346646588829453 0x7045a9c35916a5 0x6f40df82a09a37)) (q (w 0x2d9e5b3879a9a3b 0x1f0268fc44b0fbd 0xca44714d218a72 0x348e465824891c7) (w 0x2ff2692c45d0c19 0x29744e74d278b0a 0x34ae148838c9a53 0x2132696c1970f5d))) (q (q (w 0x1f02697c79b08b2 0x21220c5c7af0316 0xc6c5994d318a72 0x34d627487ae9a67) (w 0x2f621e3c3c70c19 0x1eba5ecc2950342 0x34de3cd8195832a 0x310269cc31d114d)) (q (w 0xd7c57d4d3b8d3e 0x34f6225884c95f7 0x167220bc41700bd 0x183269fc2eb09a6) (w 0x35063c288b70832 0x31da3cac1a10f29 0x298415081b106ae 0x2aac4304d43837e)))) (q (q (q (w 0x2e1a6a2c3bf1632 0x351e3968ab30052 0xc74670c1bd19c1 0x352e2c98a7c9a93) (w 0xefc51c84ad14f9 0x353e1df84dc9a9b 0x251a695c35d1a55 0x180c06849478d3a)) (q (w 0x31dc166866f1aa3 0x16844a34d5386b2 0x283c0ff838c9aab 0xefc4344d5785e2) (w 0x6fc1ac8c569ab3 0x283c00282b498af 0x18b4620820503da 0x18ca6adcc270ca6))) (q (q (w 0x5f21d2c96d074a 0x2f6452e4d5d8342 0x6543cd81a115fa 0x28a468b4d5f8316) (w 0x2e346204d618482 0x28a43cd8d4310f6 0x494033855f0482 0x34c43e0487b8fbe)) (q (w 0x357c033887b15f6 0x494670821b18f2 0x352c6204b8d8642 0x194c3ec862d0c56) (w 0x2e3427084e9184e 0x2bec6904b8d8642 0x212422c879b1a87 0x2e346ad84e1109a))))) (q (q (q (q (w 0xc8463c8d5f0fbe 0x2e3609280670482 0x279e0c289e70315 0x62c0ca87950f35) (w 0x180c310866e832b 0x167c1ac8c770c7a 0x31e669580d10382 0x14cc63c8d4310f5)) (q (w 0x1ddc10d84f91092 0x19c5c687e10d3a 0x21ee09289e719c2 0x6e42f185ad0fbd) (w 0x14cc20686c10cde 0x228c2b8884907ae 0xd740ca822510ea 0x19040e086210c4a))) (q (q (w 0xc5c18e8953128e 0x1a743bb887b05f6 0x1f8427c812500ce 0x354c5074195971a) (w 0x18421ebcd2b0382 0xf5c0de829719ea 0x9042c28bfd0bae 0xd5458543d78fba)) (q (w 0x6e43e0821704ce 0x1e6c18986c115f6 0x11544a386230c4a 0x1f7c2d0885b1372) (w 0x110c299840d07ae 0x1ad427c8a111092 0x1e344be869d0e5e 0x1f840ca87dd00ce)))) (q (q (q (w 0x85e09289e7171a 0x167c2d081eb0fbd 0x1f7410b82fb128e 0x2e343f084f9032a) (w 0x13444db419580ce 0x8ec15041eb804e 0x99e38d8c60842f 0x2aba1ebc1111381)) (q (w 0x1b7243dcd1d05ae 0x10cc26c814d095e 0x21b45db46dd8232 0x16844b4427184e2) (w 0x254e01481ec90db 0x283a4b4c5a119a9 0x2b2444b49b798f6 0x279e28789c18232))) (q (q (w 0x1eba564c5bf141d 0x299e0ca835f14ce 0x260a0cac1950f5d 0x1b5c47d49838436) (w 0x1f6443a87290a72 0x65418f806713ce 0x1f6247dca670f82 0xfc424687d7116e)) (q (w 0x2c04296860711ca 0xd641c685390dae 0xc7c69581c101a2 0x1ca453387c1032a) (w 0x1f624f3c06710ea 0x284427084e70dba 0x1f5c6b0844b034e 0x1b763ef831f00ce))))))) (q (q (q (q (q (q (w 0x2c0412684431569 0x17240e18539193e 0x1ad446589e70dba 0x86c47d87e119c2) (w 0x1f040ca831f00ce 0x138469846dd94ce 0x319247dc31f1ab6 0xd1c248858d06a6)) (q (w 0x1b5c29683fd0b3e 0x1f0403380d10a72 0x161410d85d50436 0x1ad434d88750e52) (w 0x1e3c39e878d12fa 0x19c53386dd0fba 0x1d6c43687e08923 0x1f743ef869d11f6))) (q (q (w 0x1e6c5b386dd0922 0x65418f87c111d2 0x656033824114ce 0x12460ef820b0b2d) (w 0x53a36ec1a713c5 0x2c2c35a486d895e 0x1e6422c87cc91f7 0x24361ad890c8f33)) (q (w 0xd1a1a2c0670689 0x19c1a4434780ce 0xd0e03383428693 0x1fa24f3c0671101) (w 0x156c5e7455d8aba 0x299e3408c1a8fd3 0x21ca2a9c553191d 0x155c4bf48738d02)))) (q (q (q (w 0x25fe33c8bec8aaf 0x24e2370c0670dc1 0x12a4427493986d2 0x259e1b48966909f) (w 0x27ca55ac36f19f1 0xd9c37c49f380ce 0x2c060338b388df3 0x314a585c06717d5)) (q (w 0xda44394b3980ce 0x155e33d855690e7 0x25d22adc55b11c9 0x1a0450448e580ce) (w 0x259e33e896692eb 0x1be23b6c5590ed9 0x6ac3ed46f98cfa 0x11f61cd847c9413))) (q (q (w 0x29a6534802316ed 0x212442685390f31 0xc260ac83088f33 0x18325bbc62310a9) (w 0x347463b4b8d8bc6 0xa546174bcf86b2 0x6f418e8cf497d7 0x6e25f6c0d11726)) (q (w 0xc4c31186c10bb6 0x18f42298457061a 0x1de42fc85ff128e 0x18f633b89330f1e) (w 0x984221859f0c21 0xea44f3855d0b16 0x6543ed4c1b8106 0x314e27687ae985f))))) (q (q (q (q (w 0x30ac3ee4c658fb2 0x31e613388749857 0x306c3eb4c7b80ce 0x1e6c1308a29078e) (w 0x2b341d3812e878f 0x1fc348848d0aaa 0x175c20583c70492 0x1e6c2c2868b17fa)) (q (w 0x22b43ec87af09da 0x1ad446588750e36 0x19c33b897310ae 0xc4c0fe407f8436) (w 0x167c0e183d504d6 0x1a3c34886ff0372 0xd541a985950b3a 0x1f741fe83f50a76))) (q (q (w 0x14c45a38b010742 0x1b5c2aa821b00fe 0x31ec0818105091a 0x21d435a871b0e52) (w 0x1e6c0d287c100ce 0x6ac3d784ed035a 0x1f643f081950fb6 0x70c10d856880ff)) (q (w 0x2f3c0338a291882 0x2741908241035a 0x23ea03fcc2f00fe 0x4160338a290436) (w 0x4be2c08a310a45 0x7f62a28c950af9 0x2a8a1d3c48f0b01 0xf562be83c78a26)))) (q (q (q (w 0x144e1c9877f0381 0x15160338bb31101 0xe3c289c35d0a25 0x32ba347c07f1846) (w 0x189446085ad0b42 0x8946498677128e 0x206c0e0881700ce 0x9044894881903a)) (q (w 0x15f44b68c9a91f7 0x22d44d38b2a9463 0x1514551c5431176 0x23ec33b88c1135e) (w 0x220451881c1051e 0x65417d831f04c2 0x1a3c18e839105ba 0xc7457a807f1846))) (q (q (w 0x34e40e045458d1e 0x1fc6118545121e 0xc842898afc8a8b 0x1fe03f8c230a8a) (w 0x26bc2c08b2b025d 0x30a441a8946825f 0x15160ac87ca8a27 0x1f6a347c83d0fa1)) (q (w 0x115c360488196ce 0x233e1ad88ce91f7 0x1f724d7c2051961 0x70c595c7df161e) (w 0x30a661787d09837 0x30be62081ff136d 0x31ee2ec81c710a9 0x114e0dc845311f5)))))) (q (q (q (q (q (w 0x2d5a47dcd1d185d 0x23e45d94b57862e 0x275a47cc07d181a 0x275e1df8b8108ce) (w 0x262647c31d16bd 0x1cc447d4b9d973a 0x23ee3e881950716 0xa3c68b85471545)) (q (w 0x232c3ed8a310382 0x244c18e83850d6a 0x98447d8c23185e 0x31ea47dc7d1032a) (w 0x13ec5fe858d0c4a 0x35542c2863f09e6 0x20743dc8225106a 0x25f40e0881b1032))) (q (q (w 0x1e3c39e87790f1a 0x13ec2ec8af08c7f 0x2ff4509800f09e6 0x2cac5148d551106) (w 0x1f7c3f087af0b0a 0x25f435a88cb0fa2 0x1f743c7873d0f1a 0x6b46b084bf0852)) (q (w 0x244c35a88cb0c7e 0x31dc17d831f063a 0x1f4403f8195071a 0x20d463444f391f6) (w 0x41227dc81b1032 0x70c39e84fb035a 0xe1c4898d3b0f1e 0x1f440ca84f30696)))) (q (q (q (w 0xe4c1ae85dc820b 0x23ec08283911846 0x13ce5228a0e820b 0x1ebc3e081870f35) (w 0x114e2ed8452830f 0x25fc18985ff0c46 0x144c3d2883510b6 0x34bc40c881d0f72)) (q (w 0x1f7c40b86771266 0x6c41af838d04c2 0x31145af81c1056e 0x144e082818500ce) (w 0x144c1ac82890719 0x4146228b5f0382 0x115e22b88548a27 0x17fc31181f308a5))) (q (q (w 0x20d442d8d5512fe 0x207440c86771266 0x1e6427d87a51036 0xadc1ac838d04c2) (w 0x2d7c3c7873d0382 0x204a229c105188a 0x139c40a84e70dde 0xe3413087db0fc2)) (q (w 0x67422981c106b2 0x24cc0c28513034e 0x31145af80670cee 0x1c6c5924453820a) (w 0x40460d82f68a27 0x176c22b45138a26 0xc4c28987a30c46 0xb0620782c10fbe))))) (q (q (q (q (w 0xb043db8c190f59 0x17fc2eb866f0a66 0x1ca4130838912fe 0x1f7c3ee85a1035a) (w 0x355431081ab034a 0x1e3c39e8779108a 0x1f7c5af8af5071a 0x21d43ee86771266)) (q (w 0x114c0d587e118ca 0x1f72160c067020a 0x31943ef87e11aaa 0xb0417d831f0fc2) (w 0x314c3f042c180ce 0x115e141839288a7 0x2344289cc310381 0xb061608c23020a))) (q (q (w 0x144e4688c230a25 0x7046aa82fb1889 0x18945bb45dd9032 0xbec4a386410b5a) (w 0x11540e08225188a 0x1774424884d081a 0x68429c87ce8bbb 0x207442489b90f56)) (q (w 0x18fe43a88a3030a 0x18f227dc1c309f5 0x34bc3dc87a5106a 0x1774637828904c2) (w 0x61464780670c7e 0x34bc27d463d820a 0xa2431e811905ee 0x323c2ee831718de)))) (q (q (q (w 0x19c31f878f0e7a 0x1f7c08282c1030a 0x287a27dc1050a26 0x70c48f45dd8742) (w 0x137417b863d8742 0x13843d78119063e 0x19c3c7873d09f2 0x1e9c64f87ca8c7f)) (q (w 0x18fc41b81a7033a 0x1f6c160818509f6 0x187c4a185908c7f 0x136426e84830742) (w 0x18fe31f87e08b23 0x14e459388b10ab5 0x70c42c46ef82b2 0xc7c26e82f70742))) (q (q (w 0x207c41d80670232 0x18fc289431f89c2 0x41416084fb063e 0x13ee2d08a1e863f) (w 0x19bc1d0857514f9 0x9844bf85d709f6 0x7041ac8c6f18b2 0x24cc17d8621188a)) (q (w 0x19dc6aa885b0e7a 0x1f7464780670f1e 0x1f8408282c1063e 0x110402e825e89f7) (w 0x46c1d0800916de 0x16440e18a13023a 0x1e344aa8b2b0b0a 0x1646033878f0e7a)))))))))) (q (q (q (w 0x1b5c1fb87411425 0x1cf42c885850fae 0x19c43a878f0e52 0x13ec270831f034a) (w 0x1f743f081050582 0x4163ef81050a26 0x34e4160cc231839 0x1c3c2cf85dc863f)) (q (w 0x13ee0d6846701a2 0xd4c18680ed0589 0x102c53886250556 0x9ac10d8bfd0baa) (w 0x1ebc3cd858504ca 0x13ec5d988830f82 0x6ac0d287d10bd6 0x1f743f0897d035a))) (w 0x1e3c08e88cb0e7a 0x1fc5f686b50f1a 0x30a408280670fa2 0x76c105063e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(25,65289410570967669760229511),(49,15717511525130361974661126),(51,63),(54,58337054090517623562469515),(61,544755279439118145865691332752),(63,7896075758889675243567),(64,9150666051476381884584),(67,2877773149089082458118),(77,113261375783055),(78,16712081601),(89,7711635318310874202246),(101,874024356830108408168115863581),(104,16175136961),(105,126033542186047456325828627),(118,74961887187676260299964510),(119,1013428126947156118),(126,544757697290793403921059741836),(130,74962256289196418865823838),(147,1116992773347090489),(151,74961702814824861489430680),(155,1040449175492542598),(175,1278107),(176,767580859511180379932890284054),(181,968387729405624455),(182,123709890822301),(195,85772108693537),(197,85772108308513),(202,7121267441558950232111),(219,596754806493123085232541761688),(220,222104838832168),(231,31131758528153741401669642),(235,50180425800181033961131493015947657256),(244,8523364149785366216838),(245,119310837670039),(250,106113677393936),(251,1013428677374443677),(254,8301994203254759858316),(263,127006009647273),(265,70124486732194071539032209),(267,8855504605810728960144),(270,199018181902347),(277,11806492703664101392409),(290,3288653839),(307,235851150450710),(312,316946806048807612779791245329),(314,1842034374364004401),(335,4868293345967603203088656224075916),(337,1080969475564880016),(338,9187577558973267247304),(351,100067437764751),(352,1085473625350668448),(362,100615448084504),(388,4722803380417514962973),(394,36269877760486248263516184),(406,136903694655641),(410,1121523315305160857),(415,12618581870388051640342),(416,13652220971491749609499),(417,172627352502314),(418,172627352502298),(419,172627352436762),(420,172626681348122),(437,1558297153620271130),(438,199018181943338),(459,36271058496239748084465688),(466,1117027412192166038),(467,1013424279059169433),(470,7600851288121161212048),(473,6775131975356348764950071230414920),(477,96768768655499),(481,127007486042247),(483,8892344074405005230233),(490,1085491220019675289),(491,828762948898070675),(501,66799940656189649328455828),(502,1049431081818857606),(505,1085495067438227601),(508,1121520016703504534),(521,62871780364736984255660168),(523,66800715464475091397607563),(525,111611974123661),(529,1085491219214500000),(537,968375087236792473),(553,136349643120727),(555,869295894897696928),(574,1008923428546789520),(576,1080987070167130256),(578,3210107309380807507974),(579,869283246352506959),(580,132502963167313),(583,123709622419609),(584,127005875380393),(587,14564352151),(592,13726043988679308247090),(594,792729752825897095),(606,576512433376870426),(633,8486331036855090684078),(638,9187564032779745624237),(654,1121523314298642585),(671,1837521980522823709),(674,126454307012635),(680,36573585135081780064796704),(681,190222021836829),(682,188022394642502),(683,12987052816778052313120),(685,190221686267930),(686,12322888959833724805134),(692,38689094494803559316799526),(693,1121502422369714342),(723,36573880323514957748928556),(724,13208413748962376736809),(725,15053088161831360036940),(727,36271648864101102483046444),(728,891425031574052344718489354278),(737,16712081580),(740,1117024664486740134),(754,132505379938449),(762,21270102383924464616588045829473239072),(770,15906513073),(777,963879731866034322),(788,162181455118376),(791,1121502422705234089),(796,203417436479543),(798,13208765064919227703399),(800,38690090862203211029659704),(818,1121526065158389941),(827,233105055793214),(834,213856219643910),(835,8486466158039661658246),(836,216055242899462),(837,4722830405313277444138),(838,213308745809960),(839,1040432681274703918),(840,224851335921670),(841,224853617901608),(842,3449143),(843,2596428235151315392007591835336736),(844,136901546647641),(845,3547451),(846,227057741840446),(847,103916131229862),(848,3514641),(849,216057524879400),(850,106393736843944824777867296),(851,3186967),(854,3514649),(855,8302012228651271651488),(856,1085463729074946190),(857,220455571390504),(858,237503102304318),(859,3187015),(860,3186983),(861,12886392895),(862,218258695880776),(864,222656742391880),(865,3383599),(868,166584602312766),(870,2596428235151315378489095767769102),(871,136355079839911),(872,3383607),(873,4427723037477165260847),(874,1906744597028558015456429025345550),(875,1277979),(877,3547447),(878,869295894494912657),(879,3383611),(880,270242369075625998),(882,136355549028417),(883,13208332681418425950255),(884,64685206127272410331078795),(886,299615645461891771489036132384),(887,508960089508675613),(889,3547457),(890,3394592753520155508758),(891,26297235985448724523532298),(892,4464535439940503601184),(893,1504258906229702735),(894,8855486620551492485288),(895,224306009833544),(896,103915929870504),(898,96718788228421268019609629),(899,3023183),(902,3481935),(903,7674777888649368436870),(905,113643749955257346237980728),(907,3449175),(909,3514711),(911,1121528812594897041),(912,932356186829086859),(913,1085489020191482032),(915,60147527928089909834366990),(916,3514715),(918,1035943925054292115),(920,106113677795424),(921,1121502422705242284),(922,176480206962750),(924,1085463728873414798),(926,3449191),(927,255045270280565551812747608102),(930,1360121175547961382),(932,3023211),(933,486429444907851790),(935,441403346520760362),(940,132504104632497),(942,896317493198766215),(943,2213861520664204460058),(944,8523206506205483950226),(945,34155253799430815851380785),(946,8486326530506415587462),(947,8006783227888810475654),(948,287231710084410253704163573798),(949,3449203),(950,441401147832811542),(951,170980635459634),(954,9150670554527931408584),(956,3449209),(957,1040449725315760270),(959,828762948831158441),(961,3800425643785434251290),(962,1040449725382910156),(963,114363102494918),(964,38689094508322055652769824),(965,869298093920878737),(966,228707009282110),(967,230906032537662),(968,869298093786661009),(969,4722830402015615115326),(970,106114483200145),(974,864786795631353905),(984,1116998270905163831),(1009,105565331505215),(1010,34156139369260888915304480),(1012,183623811194950),(1013,1080959577744744497),(1014,96718530118121073832067097),(1017,170428060852262),(1021,1687647),(1023,1008923977161121878),(1032,136904768684089),(1035,1117015867252736089),(1042,8264925050529462878257),(1043,12322934001327489499206),(1044,14832836817),(1045,113813011112078),(1046,968358042658816138),(1047,3383655),(1048,1121520015226888345),(1049,2941231),(1051,9150621011629736509529),(1052,12886327359),(1054,1040432681274704047),(1055,83571004678233),(1056,136349643186265),(1057,119311441690777),(1059,3088695),(1060,38689205319407381657403424),(1061,4722789871817656352794),(1062,38689205319405182097276960),(1063,8855450582408893153424),(1064,36574286196931022469922886),(1065,131951059804241),(1066,3099395317540793450536),(1067,3481959),(1068,4722830405313009008678),(1069,36574286196931022201487422),(1070,100617260548153),(1071,1117024664621293736),(1072,1117024664487002310),(1073,972895730972352647),(1074,7969961828125513400466),(1075,1040449725315334286),(1076,977397681265098894),(1077,105561236906039),(1078,65289853522526062416937096),(1079,116562259992721),(1080,91277699689437103546294314),(1081,11806425149669892284448),(1082,235304079048766),(1083,114363101986887),(1084,101167352135703),(1085,616568195125877223662843969680),(1086,968386083359498375),(1087,1835103),(1088,123155772473377),(1089,166037933129742),(1090,68457696234288978104637167672406442016),(1091,11437526296992653131814),(1092,1085491220019650705),(1093,936862535705477259),(1094,132506722082992),(1095,118211393167510),(1096,72846340956976084891861126),(1097,127558852468911),(1098,58032867064539128332206126),(1099,1121523864993988761),(1100,869296444452176025),(1101,1085491219751624864),(1102,55314591967526261657600136),(1103,11806492703664571285536),(1104,12684861504),(1105,3514721),(1106,2892097),(1107,1085473625417785504),(1108,1085491219751575712),(1109,15033958529),(1110,3514703),(1111,98967926202513),(1112,2892123),(1113,3416379),(1114,123709555335328),(1115,1040449725382910154),(1116,123708950970521),(1117,15101305032),(1118,106115288629401),(1119,1490995),(1120,3481903),(1121,1013426478418354376),(1122,1884259),(1123,2810167),(1124,995413729243398294),(1125,3547439),(1126,792729753295634571),(1127,869290946961080477),(1128,106114617548960),(1129,1040432131183337622),(1130,2892119),(1131,1121530462063755417),(1132,9150593972441799458873),(1133,38689205319407381120532512),(1134,869293696008708268),(1135,106114953126063),(1136,213310893555784),(1137,869298644347756697),(1138,172627352502319),(1139,1085473625686343855),(1140,106115221364881),(1141,120960776274016),(1142,132506252452049),(1143,3416411),(1144,2842967),(1145,123709890895984),(1146,16644571265),(1147,1121528813467664568),(1148,72846304040971584911302671),(1150,136352327802993),(1151,828762948898177171),(1152,16644833409),(1153,136355549806721),(1154,136354475802753),(1155,2744631),(1156,2941271),(1157,936862535235526795),(1158,1085473624679514269),(1159,132504104575136),(1160,66801121396443998319747208),(1161,1425471),(1162,1753183),(1163,7932924208295196156042),(1164,1040432130981970062),(1165,123708816728209),(1166,74962293209700666021634215),(1167,13208413754460270542886),(1168,203425087127602),(1169,1396172513092231215),(1170,923333041904107668),(1171,118211795427475),(1172,9150670557827942449320),(1173,16443138194),(1174,75264635363083714307678375),(1175,132505715417264),(1176,72543814295617704243101838),(1177,3481969),(1178,3383659),(1179,101167351849095),(1180,96718788228417968880746513),(1181,4759701368863879151642),(1182,64987400504012844940984455),(1183,932325396946477190),(1184,113809252556943),(1186,65289669010057027776749704),(1187,38690090808160015501213752),(1188,113812742193233),(1189,98967926169768),(1190,101716906614956),(1191,132506252378321),(1192,1918659564040838266886),(1193,1035937327380496551),(1194,3416435),(1195,1360121175480778766),(1196,936862532081139847),(1197,11879669898),(1198,132506722107441),(1199,96218408665226),(1200,83568722632727),(1201,132505379938511),(1202,172627352543258),(1203,96718529974000387191210001),(1204,316949224232528776009104212016),(1205,113643491664804369251631160),(1206,136355885293748),(1207,7933045819780329840787),(1208,136903225057464),(1209,3481963),(1210,111225344855148633803726895),(1211,103915594293390),(1212,576949579437753854169768378502),(1213,199018853031983),(1214,3416427),(1215,13577348635934797389872),(1216,1085481323139809415),(1217,199018517446703),(1218,576512433376870447),(1219,1085497268072218825),(1220,1085491220020134095),(1221,911176765543606636347134902352),(1222,34155622684767196247613472),(1223,9187491977930661314694),(1224,1013428127551529110),(1225,936862535503896711),(1226,8855301946026721869968),(1227,9150670557827942711496),(1228,134704738697416),(1229,123709622509772),(1230,968389382498336903),(1231,136904298930380),(1232,2454451367926602397904283508342822),(1233,121510196502728),(1234,233653469265962),(1235,123709286916303),(1236,15680011712221449371662),(1237,106115020226720),(1238,123709555318944),(1239,1049435481946030249),(1240,106115221528736),(1241,123709823721632),(1242,3023163),(1243,8486331036855224877224),(1244,106389641527148872540094481),(1245,12654745688531666354198),(1246,136905573990569),(1247,824254950485901447),(1248,75264155639668449299849369),(1249,1013430876196315281),(1250,576511335341875262),(1251,8855450584058294812829),(1252,828762947891437703),(1253,1121528813870252208),(1254,118209782145048),(1255,869298094524833945),(1256,62480206769714182103696266515259326489),(1257,8892375597952793968813),(1258,1040449725517127830),(1259,72846304040971589140201616),(1260,114363102093451),(1261,38689205310397982976507930),(1262,136902151184556),(1263,13577312604388730871887),(1264,1040432681274515591),(1265,869295894494970001),(1266,1035925232752582790),(1267,166029477404686),(1268,106115221397657),(1269,123708951240857),(1270,9187577559523492823249),(1271,316946806196426614562297086022),(1272,10847144907794660253719),(1273,576512432705716250),(1274,38689094494807957900247062),(1275,316949223531480426020239458329),(1276,118761685926023),(1277,29319919527920163474620441),(1278,114363102478471),(1279,106114684551225),(1280,1085491219147604103),(1281,1013416031648391321),(1282,8486475169637500305608),(1283,8486466158589753508040),(1284,106113677860960),(1285,75264635363109005894017224),(1286,1121520017039089872),(1288,36573585135079581041541152),(1289,13208413754460270772294),(1290,950360688727310483),(1291,136904701575337),(1292,127558852468905),(1293,1121498023584923801),(1294,1044962121505947848),(1295,196819561537606),(1296,1121530463808970968),(1297,936862535235461255),(1298,972895731106103367),(1299,1080992019110232231),(1300,131951059410991),(1301,1121528814004240556),(1302,108208048433055081740124230),(1303,73752592536779443454320793),(1304,74961702841835462325575840),(1305,1049444828667314345),(1306,9150666051475844939918),(1307,98416425255046),(1308,1040450275608510671),(1309,1121528814205984976),(1310,96718234826095207838384153),(1311,1121530462130938039),(1312,4888645085047202400040100240490528),(1313,127558852591655),(1315,130870942632534542473691168),(1316,468430992270090319),(1317,9150670554527931367533),(1318,69521130771167260804972683),(1319,69521130771167260872106184),(1320,8486466158589753524424),(1321,134702590992556),(1322,136903627759817),(1323,792729753094414482),(1324,203426093613138),(1325,486445390511136847),(1326,106115557032093),(1327,1020120928945452853645913292880),(1328,72542670448848202592682128),(1329,103916265373864),(1330,3039579),(1331,13577312602188029632529),(1332,968356393055805575),(1333,128457260727661745998151750),(1334,15571148839),(1335,14832697501),(1336,4132561606655254822952),(1337,132503232192657),(1338,111838995315361917824548938),(1339,56825417187140972093513867),(1340,7969939278235767152729),(1341,14228807831),(1342,118761685942470),(1343,132506654941382),(1344,1085473625686147217),(1345,136904701567177),(1346,132506990485703),(1347,132506990485680),(1348,972895730301067417),(1349,12322848430735546228806),(1350,1012735900909727103666564030482),(1351,103915392925853),(1352,968389381894381703),(1353,62871706699349633019265160),(1354,118207567044679),(1355,199018182058061),(1356,968375087236792467),(1357,15503794342),(1358,1040450275608019079),(1359,124524082079557739037982752),(1360,968358042658750598),(1362,1540287703315832911),(1363,1085491220020125856),(1364,14430118089),(1365,127008090284233),(1366,534854176828936409132123234440),(1367,1121502422705299632),(1368,1044962119358202024),(1369,100616455241874),(1370,36574175430877293685628960),(1371,136905572950073),(1372,203416564023346),(1373,136903762043084),(1374,136904701501641),(1375,117655865139289),(1376,1044962121707339982),(1377,136903761952921),(1378,136901614207129),(1379,1121523865061171353),(1380,616566985941969825737838313646),(1381,136904768413877),(1382,4722888954308798857278),(1383,111229698309274075916787783),(1384,1121523865061089449),(1385,65288746528717261354746001),(1386,136905640738984),(1387,1121520016703463627),(1388,12684951709),(1389,1085491218744606873),(1390,8892393620597372199057),(1391,53199119357155448965939336),(1392,1080992019110232241),(1393,127558852731087),(1394,8486479672687237652682),(1395,1121528264047395029),(1396,136905641001160),(1397,6937391252185562137352696987500616),(1398,118761685901513),(1399,59485062437019035034756677438475403335),(1401,233653469462570),(1402,12953559208),(1403,932341891634380939),(1404,819750800968704143),(1405,106115221397649),(1406,1121502422705299616),(1407,121510599155912),(1408,576512433376804890),(1409,114363102224523),(1410,972895731106373779),(1411,1121528812326559913),(1412,1117015867454570701),(1413,4722789856971967430685),(1414,103915862761640),(1415,1612355194636263462),(1416,1121528813870309583),(1417,14564352146),(1418,1040450275608486035),(1419,1040449725315375251),(1420,1117024664487141574),(1421,1040449175492542607),(1422,132507057422504),(1423,8486322025257252274310),(1424,130306356682952),(1425,131957301878956),(1427,12987016787981905813536),(1428,111225898316026437949849648),(1430,136905372786854),(1431,14564319433),(1432,106115221487776),(1433,136903694680245),(1434,9187582063122314920152),(1435,136904298856608),(1436,170428060852246),(1437,8892375600151817486536),(1438,3394592753520155508761),(1439,792729753228525706),(1440,1121520016837714127),(1441,9187582063123053093072),(1442,106114953126033),(1443,1558297154291384349),(1444,972895730300936330),(1445,972895730904776839),(1446,932356736584630410),(1447,3247018815225405685786),(1448,1013430876330262673),(1449,106115020095641),(1450,106115020071065),(1451,869295345544462493),(1452,8117414157133615882380),(1453,1049465169229701263),(1454,1085497266528559277),(1455,101167352111273),(1456,67707852753721205614714937),(1457,96218677100583),(1458,91268995694638),(1459,85771571437601),(1460,7933036814230610911367),(1461,968388282986668167),(1462,96768164479022),(1463,113811198722191),(1464,113809252540462),(1465,100062470725671),(1466,9150670557827942441133),(1468,8486470663288824971398),(1469,1040432681274695830),(1470,968391031765778567),(1471,67707557569739948162424879),(1472,127008023109798),(1473,65289410746611903719719060),(1474,1103505617925578959),(1475,8486326528305781686406),(1476,1121530463808970936),(1477,229255959691314),(1478,132505111232685),(1479,792729753228730503),(1480,1044962121573064870),(1481,9150634525731381903510),(1482,1085495068646301872),(1483,91276814245717717129936913),(1484,75264635255000071962632344),(1485,8486326528305781686415),(1486,1040444773285093514),(1487,11142878382631873282095),(1488,1121523865128444088),(1489,8302030247448095752349),(1490,1040455223813464263),(1491,14832722058),(1492,1049465171377447046),(1493,1035947225669755014),(1494,1121528814205796553),(1495,8855486604058213810342),(1496,79170139185167),(1497,113259361722383),(1498,105560699969583),(1499,111225898279992691517685777),(1500,69521204589671502350762184),(1501,105563586043937),(1502,75264635363083714307678358),(1503,1121530462734844057),(1504,1121523863249158325),(1505,14832787611),(1506,12416573609),(1507,15502729255),(1508,1117025214175502509),(1509,1080977169931051089),(1510,1085495068646342832),(1511,8855306450726129352848),(1512,8301958174457740894356),(1513,136904701239465),(1514,1085497267669303441),(1515,126456051818550),(1516,1121502421430018193),(1517,7969961829223346929810),(1518,127005405601927),(1519,96217066512527),(1520,123709286916241),(1521,1687627),(1522,130304208887976),(1523,132503232192687),(1524,9187577558973266985127),(1525,869295344739156113),(1527,111225640025577860217970735),(1528,65289410570967669760229521),(1529,179773641162792),(1530,1121528814205984944),(1531,8265069165717538734161),(1532,576504738070642702),(1533,131957033476281),(1534,199018853187631),(1535,1013428677307007121),(1536,1085491220020134100),(1537,123705863905344),(1538,1121524415823773900),(1539,13624369298),(1540,936862535503962257),(1541,1013423729169260689),(1542,1085491219280551951),(1543,127557845844088),(1544,69521389052606440527167622),(1545,1099008064873668765),(1546,3579091724402445123609),(1547,9150670557827942711495),(1551,131957301805227),(1552,792729753094307879),(1553,106115154485408),(1554,869295344940548256),(1555,1121523865061171383),(1556,8265010640366953562206),(1557,126457662332999),(1558,1121528814205788361),(1561,16443400371),(1562,70428415436174596618125454),(1563,1080981022584717456),(1564,1103483076057931942),(1565,968374535333167238),(1566,113812943519882),(1567,8597218685024632193230),(1568,101167352152230),(1569,106115221553325),(1570,106115221545133),(1571,869295895233290408),(1572,1121520015226929305),(1573,869295895434657967),(1574,896308694488260742),(1575,123154966519841),(1576,7084252339176946802713),(1578,8302025744398761451680),(1579,9003092092840800952501),(1580,9003092095590183960748),(1581,8486430115490425069607),(1582,1013428127618662560),(1583,123158188392481),(1584,188022394642454),(1585,824254949143756935),(1587,32946327979816186408239144),(1588,196819561537574),(1589,34156176172663297475444776),(1590,106115221594288),(1591,106115154485424),(1592,869295345209016488),(1593,130303940485286),(1594,15906463915),(1596,4722789869618968641558),(1598,1013428677642551441),(1599,9187564043223361241256),(1600,1013429227197423769),(1601,1040446426780582031),(1602,123709555277984),(1603,69521204589668203077222534),(1604,279803768429039432424491483185),(1605,15053088153034193207368),(1606,1013430876934668495),(1607,106115154436265),(1608,1121528813467697312),(1611,123709823328401),(1612,1121526614914212056),(1613,9003024538845316522144),(1614,13872496542763753201720),(1615,4722803383715915628573),(1616,1121502422705283232),(1617,9187347846801076322464),(1618,9187491980133442781341),(1619,1121520016233332893),(1620,1121531013564604623),(1621,1013430876330533009),(1622,1085489020795486384),(1624,96768768704678),(1625,75264487744095128357609640),(1626,1085497268072161425),(1627,1639371844329496620),(1628,1085494517279621265),(1629,15054209561986395963442),(1630,61479228949250066016293922292340416522),(1631,27717009502),(1632,1085495617529675945),(1633,1121520017038999712),(1634,123709890896017),(1635,869293695404605585),(1636,9150404801458388541468),(1637,66497856824778177679360139),(1638,1121528813870096557),(1639,75264635291046463315312792),(1640,1121528812259319953),(1641,131945757810735),(1643,8560329681782592356519),(1644,833266547921584281),(1645,100953792367942524675424320),(1646,15033442369),(1647,113260167282715),(1648,127005942538409),(1649,1121528813870317752),(1650,38689205319399133575118874),(1651,8117346603139205382289),(1652,1269895),(1653,8707655931444491026493),(1654,66498483964537087903039633),(1655,136903694917816),(1656,66498779112442267255906444),(1657,55617266144289887205113992),(1659,8117382631936224346265),(1661,62870046285209169762017416),(1662,576512433376911386),(1663,127556637737062),(1664,702640713217089569),(1665,113643491624268673533354039),(1666,9150512902143969075257),(1667,203416228519991),(1668,3579091724402914885661),(1669,7674566190327541407759),(1670,27179311110),(1671,864776896872423488),(1672,1121528813870252237),(1673,1612345848115945519),(1674,16107184225),(1676,238055944749070),(1677,869289297358094489),(1679,131947905556559),(1680,10469777501),(1681,15975159617400802197518),(1682,1085497266461581488),(1683,199018853228591),(1684,869295894427836569),(1685,132504104665261),(1686,83569393803297),(1689,136903694672053),(1690,83569393999959),(1691,83572548182049),(1692,1085473625350676640),(1693,103916198355110),(1694,316946805790553200696800821280),(1695,8523364151984590872727),(1696,8892371093253386789040),(1698,1117024664487125199),(1699,8486452642841458229398),(1700,127006546518185),(1702,1103508916796055759),(1703,1040450275608486038),(1704,132507057529009),(1706,316949224232528776009641082936),(1707,69520355917831526730317998),(1708,8523373161384681005198),(1710,66498041368780108440174737),(1712,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f246378c8f0381 0x3b608280ed0516 0x1f4448986c91ac1 0x6b40768d45020b) (w 0xb163e8807f1852 0x152c1af8a310721 0xc7e1ae8790861b 0x35246a281c1020a)) (q (w 0xb143e8807f1846 0x323c040410581da 0x25ea082c0ed020a 0x994155897d14e2) (w 0x27cc3c6844704d6 0x5645fc86b51a46 0x86c3e087d70f36 0x23e44eb80670bd6))) (q (q (w 0x1fc61481a5035a 0xb0407681050fa2 0x1fe07681051a92 0x2e3401180af0165) (w 0x16741dd825d121e 0xa2c0f18c6f0382 0x3b40828d4900fe 0x2be225855c80ff)) (q (w 0x7b2059cd2d0fa9 0x2ed412340ed8406 0xbe40738ab2820b 0x9964b487dc8407) (w 0x1f52135c26f0ace 0xc443d742c180fe 0xb043e887dd0dda 0x31e43ec42c5907e)))) (q (q (q (w 0x1f6427dc4e7088f 0x19c08082c50232 0xc3c1858c66858b 0x22144398bef08a2) (w 0x1a744c686eb0eb6 0x29bc673451384de 0x2fc14f80370b23 0x1c1628b868bbb)) (q (w 0x29bc678839e858b 0x22c2ee846508be 0x112c13245dd80d2 0x317c3e085dd0fae) (w 0x1f5413781910166 0xb140c287d10abe 0x5f2132c06700fe 0xdc5378ce7151e))) (q (q (w 0x188c42d42c5806a 0x25a422a851309de 0x66c0a4451384de 0x144c3e845dd81e2) (w 0x144e03382c10fba 0x4442ee80f10589 0x240598c5f0f82 0x6142af894705f6)) (q (w 0x1f744b485670b42 0xb0413785130322 0x19c3e8807f04ca 0x279407680c084cb) (w 0x3b62708a788183 0x2c02135c26b0fa1 0x1f746aa83750436 0x144c3e8815504d6))))) (q (q (q (q (w 0x1fc03382650faa 0x8bc4bf42658fbe 0x1bfc13a86930f12 0x216c187830b094e) (w 0x8be34e875b1aaa 0x212422884550fba 0x70c559426b9422 0x13741d087dd123e)) (q (w 0x139c27c87d9139a 0x1cf4003826b09c2 0x19c03f87d50f1e 0x114422a822e84d7) (w 0x257a117ca111092 0x10fc1d0891f0386 0x110c3fe879f0122 0x1cbc5088d3d1372))) (q (q (w 0x11463c7873d0d3a 0x3b426e863d0405 0x139c3ec85138236 0x1cf4004845109c2) (w 0x144c00444518f1e 0x8bc27084e70fb2 0x1f743c7873d08a2 0x9ac132806700fe)) (q (w 0x61453b8bba845f 0x9ae15a82c90596 0xbec135887909f5 0x317c3ec84e71aaa) (w 0x2a546aa44518abe 0xbcc0e182fb0b1e 0x1cf42d0826b1566 0x16440e045138f1e)))) (q (q (q (w 0xe8426e85918a1a 0x6140e181d90b1e 0x4645dd855f18be 0x464289463d8166) (w 0x157c62f80b308a2 0x1772228c0090fba 0x139c6aa82fb058a 0xbda289c0f10fb2)) (q (w 0x2cc08883d70c7a 0x18f410180ec8c7f 0x18fc17d83191aaa 0x16843c7873d0a26) (w 0x4445dd855f18be 0x1f7403f81850166 0x994033807f08a2 0x40427d4451845e))) (q (q (w 0xfac0c145138fb2 0xbcc15a82c90596 0x2eec0598007030a 0x139c6aa82fb0a26) (w 0xdac3fe43eb8fb2 0xdac1ba84bc86d7 0xe8426f84410906 0xbdc15481c30b1e)) (q (w 0x2cc08c82fb0866 0x984610858e86d7 0x159c26e85ff0742 0x4641b58d5509c2) (w 0x1d6c394873d07d6 0x168434e88750f1e 0x14c02c87dd0166 0xdae0aa805b009a)))))) (q (q (q (q (q (w 0x3b43ee885d1aa9 0x2407180dd01ca 0x19c03f845106d6 0x169a117c22f04ca) (w 0x1fb41158947069e 0x99634e86eb0622 0x8be3f0822f0fbd 0x115424f82b90ec5)) (q (w 0xdfc4248ce5097a 0x34240ac8c9f0aa6 0x1a7437583510a72 0xae603388750e52) (w 0xdae1b487351271 0x12641cd84a9190d 0x1146044873887d7 0x200a24fc48d1571))) (q (q (w 0x98444844a990b2 0x12f625487350706 0x2e1a289caa50fad 0x1c6c0038c610202) (w 0x19c3ec84e710ea 0x1f5413287ae8aa7 0x212429b85350232 0x1fc0038b8704cb)) (q (w 0x27345c3463d8fba 0x1c2a9863d09f2 0x1c5c3455380ce 0xfae1f58b788c7b) (w 0xfac132c2650fb9 0x144c1d0890a8c7f 0x2c0c12f46ed90b2 0x1bb428981c30126)))) (q (q (q (w 0x1f7422188750e36 0x1bb63ec84e71422 0xb2c0c088590f95 0xd2c17d82f3056a) (w 0x98425487890706 0x10fc12d80510742 0x24c58181c3087a 0x110c13283eb1566)) (q (w 0x212450885330a72 0x1a7437586ed000e 0x70c42c87dc84cb 0x273426e8ab30742) (w 0x1c13284e109f2 0x154c03f80670dda 0xb2e3ba839e84cb 0xff43454553911e))) (q (q (w 0xf3c47086850436 0x3246308555002a 0x15c42238101170e 0x1cbc2b685370a6a) (w 0x21d438d87d90d3a 0x1552223c8390fa2 0x111a376c7870742 0xfec298444780fe)) (q (w 0x1adc3428aeb02ba 0x155400a83cf11c2 0x2424680c918c2 0x1ca438d87d9088e) (w 0x14d42b8826510ea 0x1a74397856d0a6e 0xb2a223c07f1072 0x1f5239ac7af124e))))) (q (q (q (q (w 0x2de4597873513a2 0x2408d872d09b2 0x9943bb86eb088e 0x1cbc2b88443045e) (w 0x111e03f88390d3a 0x273426e8d4701d9 0x138427384f90fb2 0x10644cb4447888e)) (q (w 0x1d063c384390732 0x144c40189d10219 0xf3c47086a70e82 0x31842aa83a1002a) (w 0x24064844305ba 0x1ddc38d85350a6e 0x21d4424884d0dd6 0x139c033822f0d3a))) (q (q (w 0x5603f82650fb2 0x32608d888f0e69 0x2e4c39ac95d0705 0x80c54c81d905f6) (w 0x27440648b7901ce 0x110c16080670236 0x1a7442686eb0eee 0x54117800900ce)) (q (w 0xb2a064c265088e 0x12f2160c39d08ba 0x70c36782fb00ce 0x39c10183a11532) (w 0x138407684dd0926 0x54004811b0192 0x56117826500fe 0xad416682c90cdd)))) (q (q (q (w 0xa1c0ec82588193 0x111e0738a1484cb 0x144c29883f71015 0x1f6434384bd891a) (w 0x58c0298c0702aa 0x21d4394871b002a 0x10f431f451380ce 0x540b18053180e)) (q (w 0x1fc033884d0886 0xd8433745138a26 0x295c0e086050c7f 0x2acc5c381d91792) (w 0x12644ec84ad00b2 0xb5407683eb1786 0x57c27387d909f2 0x8bc00a851302c6))) (q (q (w 0xf2c1cc86ec85ab 0x1ca438d84bd0e82 0x554426844310ea 0x37403380e501da) (w 0x1f64117801505aa 0x1b3c39a84a8897b 0x2a6417c82fb0386 0x213437584430742)) (q (w 0x3b4071822f0d3a 0x37426f807f00ce 0x5416a80e5097a 0x16c0298686802b) (w 0xb562ad87d681db 0x1d0405f83e10795 0x1f5a254c46b0116 0x12a425ec7dd0f26))))))) (q (q (q (q (q (q (w 0x157c62f8bbb00d2 0x139c00a822f030a 0x2403f88390fb2 0xf2c1ee8b828953) (w 0x139c25e846b0e82 0x20e43ec811101e2 0x12a40598c5f1776 0x614117855f00fe)) (q (w 0x29cc62f44a9802a 0x9ac17a45138abe 0x30c06085130632 0xfac034846b0116) (w 0x157c62f81850012 0x30605981191776 0x52c18c83230b21 0x3c408c82c50bba))) (q (q (w 0x317c5dd84a90182 0x8bc2af807f0166 0x52a060c015030a 0xf2c1ee83e101ae) (w 0x11ac07687410012 0x13ec27384bd0202 0x317c05981850fb2 0x276206bc8390abe)) (q (w 0x317c00483eb08d6 0x3b605981190abe 0x46407680e30ec9 0x1fc06080b301ae) (w 0x154a060c015045e 0xdb43eb40d788d6 0x11ac3c6897d0b0a 0x22410a80c300ce)))) (q (q (q (w 0x2eec0c2845100d2 0x1fc62f828d0fba 0x11ac43b40ed8abe 0x2afc25e85550122) (w 0x19c2af8c5f0fb2 0xfdc2418a7484d7 0x35c2c287d716f2 0x23bc4be826b124e)) (q (w 0x1e3c3c687170ed6 0x24088855f18be 0x1f7407680670166 0x1fc11780150182) (w 0x1f140c7879e802b 0x2544af40d79a02 0x12644ce409583c2 0x4743fd8b7d000a))) (q (q (w 0x1453440ed922a 0x63e18886968223 0x9ae46f88cd0381 0x1f4451486d70dc1) (w 0x114645d857a858b 0x141457644a990fe 0x2b9c4d384a8897b 0xbec4d044fb90fe)) (q (w 0x39c10182f30386 0x13842d084970932 0x137a24bc87f09fe 0x2454076888b1876) (w 0x86c3e845138ff6 0x19bc10a838904b6 0xfc420c84370baa 0x312c04b44378ff6))))) (q (q (q (q (w 0x154e17980090566 0x10f42a980930c79 0xc443ea8cab086e 0x25f43bb896b05f6) (w 0x284c310873b105e 0x144c1d084d110a2 0x3b44cd89a70afe 0x1ebc27f84e10ff6)) (q (w 0x161424b887f0a12 0xd1a21bc9150fba 0x1d0c34d86d70436 0x355c0e1834b0b1a) (w 0x1f443ee85851882 0x173c3a485f6892f 0x96c24b45138ce2 0x69415a83870712))) (q (q (w 0x1faa24bc87f18ae 0xc4434b826104b6 0x175c33784970faa 0xfc402b805d0a26) (w 0x110c2d086750ce2 0x15f40c2845b08d2 0x135425687dd0b0a 0x21fc3fd857b134e)) (q (w 0x1ebc076811b0012 0x1f7c21b84dd0232 0x24d45fe4497922a 0x19bc2eb85f70eb6) (w 0x1f7c33882c50696 0x1e740c742c58fa2 0x1f416281a50faa 0x1ebc24b87210882)))) (q (q (q (w 0x46c08c84ad0012 0x19d433884dd09aa 0x11a422185a1122a 0x3b43fd857b134e) (w 0x1f7c21b857d030a 0x63e3ee858510fe 0x7644bb8a6305e5 0x351c10180c90cde)) (q (w 0x245424984d3095a 0x18c431f81ae858b 0x76410f81c118de 0x28a43e883bb04b6) (w 0x136408d81190012 0x1d6c2ff8261058a 0x284c4f7882f0bae 0x16140c783a1086a))) (q (q (w 0x1f742d089150ce2 0x15ec4d384690886 0x10dc2be80ed0ff6 0x12f445d887f0fbe) (w 0x63e43f89150ff6 0x63c3f0850709f5 0x21fc48a87fb097a 0x13fc28282ca831f)) (q (w 0x12a2162c4670a0e 0x21fc23382c515da 0x63e3fd8915031e 0x1f421e4c3df0791) (w 0x2c54004443783c6 0x350405689d68927 0x21845538b8103c6 0x124c283850515fe)))))) (q (q (q (q (q (w 0x22dc1df843f00ae 0x24540c780ed10fe 0x119c3fd40ed8ff6 0x194a24bc0ed10fe) (w 0x12a651c8d451a7e 0xefc4cd84dd1a9a 0x1fec22d8497031e 0x3b648a887f01da)) (q (w 0x1f4a0c7c20f19c1 0x300c3d7420f81da 0x83c43f83070606 0x106415f860c892f) (w 0x22dc5c08d590f0a 0x154e1e888548a27 0x47a13dc27b0f35 0x137432980250272))) (q (q (w 0xefc6a68b151702 0x21fc28387fb01da 0x144c6a2455b922a 0x1646162887e8a27) (w 0x1c0c0e082b70d45 0x1f541d7827d0506 0x9842ff8383079e 0x17542ed821504b2)) (q (w 0x1f4421c83f10b9e 0x70c0e681d10742 0x24cc2c68a130b52 0x1df4379882f126a) (w 0x25ac2d087810eee 0x1f742c285910fbe 0x13fc0c284970a26 0x19c42bd857f09c2)))) (q (q (q (w 0x24542ac80ed0cea 0x21fc10787fb0852 0x245443f8a0d0fc2 0x1d6c4c587d081db) (w 0x1cfc41781c3039a 0x19c41d084351426 0x1f7c2d08443041e 0x7463fd887f08ce)) (q (w 0x404241876f05c9 0xabc0e884dd09aa 0x22d424b820f0cea 0x21fc48a845b1336) (w 0x35143ee85850ff6 0x3b423387e1122a 0x13ea0e8c7fb10fe 0x266c45a81d10ab6))) (q (q (w 0x3b4233846108b6 0x3b643f87fb122a 0x1f420e8c9610fb1 0x12f445d420f84b2) (w 0x2454076887f075f 0xed445d40ed8ff6 0x13ee0018400892f 0x2b0226bc3bd09ad)) (q (w 0x5b42be45138b66 0x156e1ed84d48ab3 0x18322c8c7b10fdd 0x7c26e45dd98e6) (w 0x64c3d7463d8046 0x19d669b87da8ce3 0x20243fe81990f41 0x1b3e1ab8ca08d2f))))) (q (q (q (q (w 0x3b40e686c90499 0x1c0e20e87228ddb 0x2b42367c6cf0381 0xc9c21947238b7e) (w 0x115e19784568867 0x6745aa88cf0382 0x1cee23a85808e6b 0x1cfe23a81a90b01)) (q (w 0x1d0e3fe867d101d 0x1b9647e86e51009 0x9723a4cbbb0fb5 0x44c0a54763851a) (w 0x347c3eb476f81e2 0x1df6185868c8eeb 0x1e1633f86831009 0xd22059c0b30fb5))) (q (q (w 0x1e46395869b0436 0x1f7a3a7c21b0e9d 0x1cea3ccc7e10cf2 0x1e2c33a473b835a) (w 0x1b5c1a247a3830a 0x1ec628288ba8f4f 0xb523dbc1270705 0x6243e047eb8dae)) (q (w 0x1b223f6c7d50f5e 0x79425246c981da 0x12962418a2483cb 0x136426e84830e4d) (w 0x14242c0472781da 0x203e0ce833a8ff7 0x204e25584b11409 0x13be27a84ef10a9)))) (q (q (q (w 0x20563e0818d0f35 0x1a92417c0ed1095 0x204c5dc46a581da 0x245c17c4835940a) (w 0x131e07684c69073 0x15b22b8c0ed0ae1 0x3b4297456d81da 0x14b6076852c8a5f)) (q (w 0x15ba295c0ed0a55 0x3b4265456f81da 0x133607684cc8997 0x14c2264c0ed0991) (w 0x3b4442453181da 0x10b6076842c9077 0x10aa217c0ed085d 0x3b4218442b81da))) (q (q (w 0x20fe07688488863 0x27d2422c0ed1371 0x3b44fb484981da 0x1a76076869c9097) (w 0x1ad2320c0ed0c81 0x3b43c746b581da 0x1e36076878c8f1f 0x19da428c0ed10e9)) (q (w 0x3b41d9467781da 0x21560768a8c8767 0x2a2a42dc0ed13e5 0x3b4065485d81da) (w 0x21860768cbe8197 0x213243ac0ed15d5 0x3b45a3484d81da 0x2166076885890ef)))))))) (q (q (q (q (q (q (q (w 0x27ea43fc0ed1599 0x3b460a488581da 0x22460768b0a911f 0x1b52466c0ed11b5) (w 0x3b437c46d581da 0x236e0768a108df3 0x26122a8c0ed0aa1 0x3b43c448f981da)) (q (w 0x23ee0768c9e8f13 0x15a2345c0ed0d15 0x3b4580456981da 0x242e0768d0891fb) (w 0x2632489c0ed1569 0x3b467e491581da 0x6560768194926b 0x9c24a1c0ed1aa9))) (q (q (w 0x3b44a3427181da 0x1fe076807e928f 0x52060c0ed0181 0x3b41b5401581da) (w 0x8be076822e86d7 0x17d24aec0ed1a79 0x3b44b445f581da 0x3b607682b892d3)) (q (w 0x293a15cc01f137d 0x119c3068a070832 0x25fe38d84ca92d7 0x1f4a4c2cb730fb9) (w 0x26ec26441d183a2 0xa2c3e8498b8ce6 0x10fc014875c931b 0x281c0018ba68ebb)))) (q (q (q (w 0x840f7499d9822 0xeec04c825c9343 0x2d6c12d41ef83de 0xb409549b984b2) (w 0x7c088412b860a 0xc1631e84928223 0x1bfa4ddc06902f5 0xcda278c4f109ee)) (q (w 0x86c36a49bf85a6 0x22942b849d787ee 0x27be2368d10914b 0x27ce17d82610d1d) (w 0x27d618d8c390ca5 0x79613f81e5026d 0x2a624fbc08b087d 0x4745a542b38566))) (q (q (w 0x111429b856e93f7 0x28461038b5e941f 0x482118c2311299 0x91a4a6c003000e) (w 0x178c5ae4a1583e6 0x16dc1918212944b 0x18ac510421383be 0x28ec11d89ca9463)) (q (w 0x22964528938948b 0x54a50aca1503ad 0x60a52bc17b1052 0x309c03f40b5816a) (w 0x29d60458cfa94d3 0x216a48ac3691229 0x2e841cf4a778436 0x16ec2cb8abd0402))))) (q (q (q (q (w 0xae615c812094f3 0x1672545cb4d0881 0x119c5224a8d83c6 0x20be246882e9533) (w 0x1f7a551c48d0a61 0x1f8255ac7d50d02 0x92c3e84ab98b86 0x2b3619381ae957f)) (q (w 0xebe45583af1311 0x135426e80e110c9 0x206c340880090cb 0x269c43247858f0a) (w 0x269c2bd84970f0a 0x316224bc3af0f0a 0x12a419b8b99037e 0x18ac3298139137a))) (q (q (w 0x2b9c6a78785116a 0xebe24b83af0dca 0xebc3ea850719b9 0x12a6512829c892f) (w 0x19ba432c2530b39 0xa740df8a2512da 0x183430485b710ca 0xe7c1df8d590bc2)) (q (w 0x13fc28282cb1176 0x125c48286e508ce 0x18ac327429d875e 0x20643418802875f) (w 0x178c119866e892f 0x26f65d2878690cb 0x183c2f085bd14a1 0x298a528c60d1396)))) (q (q (q (w 0x26743374aeb944a 0x16f42d986030c92 0x16f464c499d94a2 0x22ac4c488bb185a) (w 0x16142e84aed91ea 0x2ad2578c21b092e 0x2c1c5754aed95da 0x2cbc5764aeb920a)) (q (w 0x281c4f7839e9603 0x1652585c4670a22 0x1a0c44a4b158b66 0x31fc3f982410fea) (w 0x161c31a85eb0636 0x3334337489585f6 0x1b6c44a81c10bc6 0x165c2aa81c30e3a))) (q (q (w 0x2e2458a83a114f2 0xa743ff84e10b66 0x258c259845d1052 0x2c2c455489595da) (w 0xa745768b0111ea 0x12a43374a79956a 0x294430486470b7e 0x2bb414e845d0bc2)) (q (w 0x6bc323863e8953 0xa0414386090382 0x119c1608a4e8c7f 0x2c0414e89050dca) (w 0x18fc25446e594f2 0x2bfc14e851b14a2 0x267c20c8b371602 0x1f7c53c86e515da)))))) (q (q (q (q (q (w 0x144446187d50d02 0x22ac3728b0115da 0x123436b8b4e8953 0xe845c48aeb0302) (w 0x1e1c02d84b3096a 0x178420d8401073e 0x225451d8a4515fe 0xa7448287850ffe)) (q (w 0xfc45808aed09c2 0x2d3a14ec4a914f2 0x2ad220dc48d02b2 0x2bb431fc99f13de) (w 0xa7614e88f50952 0x12a647a863f0af5 0xa7423584690f09 0x2ac44b98af08c7f))) (q (q (w 0x180c38c87d11596 0x1ffc5288555051a 0x7043c38abb0742 0x18fc2eb85e30bc2) (w 0x24146688aed09c2 0x2b92372cab5053a 0x1e1c55d8bab09f6 0x1f41d0886889f7)) (q (w 0x232c39e89e70b16 0x10f23a6c7510e9a 0x17541f88427014e 0x86c27d839d0e9a) (w 0x167c24b87d10b0a 0x182451d8261051a 0xa7448286e50c1a 0x29e5768ab50c7e)))) (q (q (q (w 0x293420085c30581 0xb144b58ae50526 0x18fc55a8aed165e 0x29c254829d014e) (w 0x170c48240a78c7e 0x29c65688bb0526 0x18fc55a8aed165e 0x1a0c40440a7853a)) (q (w 0x1c6214ec0a70ffa 0x296c55285d714d6 0x1da2160c5850752 0x125e33981cd055e) (w 0x12a633786471119 0x23d4455846d133d 0x1ecc08387ee8c7f 0x164609385908dcb))) (q (q (w 0x1c66455899f11e9 0x1eec3fb830106f5 0x21e4630437b9006 0x1c94379871706f6) (w 0xb242a285310e56 0x70424683f706c2 0xd2c05386731016 0x16344848c6086f7)) (q (w 0x1a7c17981c30202 0xabc4c542c98592 0x1fc408383010e4b 0x1ed424685850592) (w 0x70405382c10ffa 0x19343378a2506f6 0x9842cf820b0c8e 0x2cdc3068609030a))))) (q (q (q (q (w 0x1c6428985470bc2 0x23d4283851b0fb2 0x18fc45584e1014e 0xabc3af42c1956a) (w 0x1ff4340880c8593 0x68c2be437b814e 0xabc17445138a96 0x1c663248c408c7f)) (q (w 0x32123a6cc3f0c9d 0x2ee424a47519152 0x1da64a78a3a892b 0x15ec33389871175) (w 0x22ec2f18bac8f0b 0x18d455a85771572 0x219461a47ff91ea 0x6ec3158a31075e))) (q (q (w 0x11b431a8ab9073e 0x15ec60687d108e6 0x23d403e82c10ffe 0x23cc2be446d956a) (w 0x17ac160846d0b02 0x1842236c8ab156a 0x18ac38f47ff9932 0x1d3a404c5e31826)) (q (w 0x1f743ec8585091a 0x1f4432b81390e4e 0x152c1498281035e 0x30043ff8a450a66) (w 0xe6c2de84731152 0x23d4455846d0582 0x1f72393c3f7156a 0x26e43e8874f9306)))) (q (q (q (w 0x193c32981af064e 0xd8c66682370466 0x11e42be88f50cbe 0x10b4384897d156a) (w 0xb04455857b0886 0x19ba236c46d07ee 0x23d4160846d166a 0x22ec55a85e31156)) (q (w 0x1da2236c8ab0e4e 0x11b42e147279462 0x19ba236cab511ea 0xb3c47b476993da) (w 0x2036316857b0ed2 0x1fc44dc86d30fa1 0x219417d8acd1016 0x181c0e088f71826))) (q (q (w 0x1a0433e83af0b7e 0x11cc40687510ffa 0x28c4315857b08f2 0x1d0c14e82c11802) (w 0x27b4236837b014e 0x1d0c2bd8c010c56 0x11b41bd829d014e 0x2b140d744738582)) (q (w 0xa045d686670cb2 0x15dc3ff854b051a 0x1d4423988bb0b7a 0x29c3a1829d0582) (w 0x1b4a32cc46d06f6 0x19643e888f705f6 0x1ff4340867d0fe2 0xdec160829d0e86))))))) (q (q (q (q (q (q (w 0x1966053846d1016 0x7041938293035d 0x19643918acb0cae 0x1d442bb87ff0a96) (w 0x11cc14e88bb0b7a 0x11b41bd80a70e86 0x1e1451046598582 0x1d4423985770cb2)) (q (w 0x11b43a1829d06f6 0x2e7a053c0a70582 0xda449c86eb0d86 0x1a5c13082810fce) (w 0x1c7c3938bf50f42 0x29c3fe81c10bc6 0x18b450b85b31462 0xa7667182fb1442))) (q (q (w 0xa744b18a450381 0x28845188a170c5a 0xb0634e8a9e853b 0x193c2f18b0715a9) (w 0x2c721bdc6090cae 0xdea236c37b0b7e 0x317c16044739456 0xbec324866f1176)) (q (w 0x109a32cc5bd014e 0x18ac1cf83ff0cba 0x199c32c86528ccf 0x19c11c829304c2) (w 0x11cc51280090c1a 0x1f541bd85bd08da 0x1cb4582899c8cb3 0x199e30689e51882)))) (q (q (q (w 0x268c21e807d13cd 0x2674337811309b2 0x16fc2de8649066e 0x19dc460860d04c2) (w 0xabc3fb45bf814e 0x186430e867d8b0a 0x1f52340c4d90906 0x24943e087db1216)) (q (w 0x2ea434080dd01aa 0x1884315839f087e 0x16f42df865311ee 0x279c03e878f0ed6) (w 0x1f8c3e886771182 0xdec14086590cce 0x18341308473144a 0x1f7206ec0a708da))) (q (q (w 0x1f421f83a1143e 0x19dc39e88c113ce 0x29c3f187d10f1e 0xa04130837b0b3e) (w 0x16fe23684730c1a 0xa04512899d09e5 0x16fc15a860d10c6 0x11b423980dd000a)) (q (w 0x6fc2e140dd86f6 0x123426640dd81ba 0x37614e80dc86f7 0xdfc37888a30d49) (w 0x19c62f80a70faa 0x2184375429d8696 0x119c221829c88db 0x258a14ec0dd08d6))))) (q (q (q (q (w 0x37414e82fb19de 0x200438287c8853b 0xbec4668473814e 0x258c315865308da) (w 0x119c62f8443014e 0x1da2236c06708d6 0x118c4b18a6f0c56 0xa7606e829d08da)) (q (w 0x2ae43ed83631a41 0x32a43b484670c6a 0x14e43ed446d8a66 0x11b414e45bf8f82) (w 0x64c1b540dd81ba 0xa7606e87d68327 0x11b650e83db0b29 0x1ff232cc9330ced))) (q (q (w 0xfdc21646679a0a 0x1a5e5c5878c8d03 0x1ad2352c46b0c19 0x269433b46c3948e) (w 0x2b6c0b683d48de3 0xc408a889c87ab 0x1c8e2db860e8e3f 0x3fa393c0f102f5)) (q (w 0x1bbc3ef40ff8972 0x12e63e087d70fb6 0x195a377c2cf1781 0x19da396c64f137e) (w 0x268412c474392e6 0x11642b7476984b6 0x22ec28c873e88b3 0x15c23c2cc970e7f)))) (q (q (q (w 0x167c53347a18896 0x1f9e29c852e8fc7 0x97430784350b31 0x150c2da8bcc8b33) (w 0x67c1ea45b59176 0xb7e16f85b087ab 0x10fa2d8c8ad10a1 0xfdc37847ff857e)) (q (w 0x12341fb85308de3 0x139437f480d8fae 0x16c437d44e389c6 0x1bac3bb89d08df7) (w 0xe44118838e90cb 0x15c446a8c6090f3 0x5643f3488d89d2 0xd4405387888fcf))) (q (q (w 0x15fa44ac371031a 0x25fc428489d995a 0x1df2455c3a91153 0xe041bf827304ee) (w 0x10fc1ee8afe84e7 0x26c40534277887a 0x640a2803a8703 0x166c21f82010152)) (q (w 0xedc2c0865707de 0x1e3200cc5170b72 0x2ffa01dc0a700ce 0x11a404880a984ee) (w 0x8063a185d4828b 0x19c05382c10fa9 0x11a428c86ae87bb 0x1b2412543ef97fe)))))) (q (q (q (q (q (w 0x1abe14087d08b37 0x1d0e0dd85e31251 0x1df617d838d11b1 0x91a42dc2af10b5) (w 0x28a4124424784de 0x231c59c48c39196 0x236627681070996 0x2fc2479c4151525)) (q (w 0x271c23d48f58336 0x152c0cf857e88f7 0x2d605d80b4920b 0x32b2063c1a7018d) (w 0x2efc09049099052 0x1f943ed490b8a0e 0x24960ca87da8fcb 0x1f7c4b5c67f0fb5))) (q (q (w 0xec4aa892092ff 0x1f7c5db879a9243 0x261e2c288189307 0x330a4c5cd150329) (w 0x26760b6891b0346 0x268645a8b41166d 0x26964d38b4115cd 0x1f524dfc5470801)) (q (w 0x15e449849c786d2 0x271c4284931887e 0x14e446649d1814e 0x27be256849893db) (w 0x194a3f2c7e50fbd 0x33ba50bcb1313de 0x242c3294a1d8a22 0x2f2c5fb881a9217)))) (q (q (q (w 0x61405e8c5e944b 0x28ee227842e9457 0x6b4523c2890725 0x132e08384ca949f) (w 0x1d9e09d87671261 0x2ef40ec82cd188d 0x1fc19082f705e6 0x7040ec8cb094b7)) (q (w 0x34ec32f892c94d7 0x29e603f8321071a 0x1d9e49880270ecd 0x17142ce8b810c25) (w 0x27d4565813b07d2 0x34ec62080df15fa 0x184e03f83210ad6 0x184c496862d11bd))) (q (q (w 0x29e4141807f0642 0x10fa309ca5b0fae 0x24c220ac441082a 0xc8451f86510b26) (w 0x22a43ec48df80fe 0x12cc4988d590742 0x1f7a454c10109c2 0x24c634e875b0bfe)) (q (w 0x167c2c9843f0886 0x2bf446f88a914d2 0x7fc0e08237051e 0x1fc190826109e6) (w 0x310c0e044f385da 0x1fc19084f303be 0x296e32f8be89153 0xc84279838d1152))))) (q (q (q (q (w 0x237c53044f380fe 0x6f403f832110f6 0x196632c85fe90f7 0x167c2c9843f0886) (w 0x2bf44d586ef04c2 0x22a60ca873100fe 0x6b423480a91955 0x7b443d88a91036)) (q (w 0x1f440ca84f3037a 0x296c6ab40a9804a 0x28e2176c2ed0642 0x242c4a688b7170a) (w 0x15c3ed8831131e 0x941908097000e 0xbb63e8819505da 0x13ce55780ad15f9))) (q (q (w 0x21ee050819503e9 0x10e457f857f0fb5 0x164c43d89ab0162 0xb5c3778a3f07d2) (w 0x1f440ca81bd03da 0x2a417684f3004a 0x1c041c940b180fe 0x2c40fa82d797d6)) (q (w 0x2a417680a109e6 0x1f440ca807f0642 0x24dc01388688153 0x24ac51f890b0a22) (w 0x15ac06f8321124a 0x2a63e880a900fe 0x1d1436288b311c9 0xd7c57e40b19452)))) (q (q (q (w 0x1b243a242ed834a 0xd2c557826109e7 0xaa40e187d10162 0xc8405482f705e6) (w 0xc7c61240a980fe 0x2982058c1ad17d6 0x2a2364c39303fe 0x2fac58640a98162)) (q (w 0x1c061908afd0726 0x1f440ca80a90fb5 0x2a603386130fae 0x2bf2309c15502f5) (w 0xb5e1908c2305ae 0xb6c25a80d501f5 0x35631683591666 0x7643e8898b03e9))) (q (q (w 0x2d141c6835d0382 0x2bec16b81a701aa 0x284190856b05e6 0x3ee058890281ab) (w 0xb6e1ae828f155d 0x1c043ef867f03e9 0x2a405080fb01aa 0x77c52d838c81ab)) (q (w 0x3ee18e82f703fe 0x15ae362897d0e9d 0xfc42b58a290e89 0x253403b899f084e) (w 0x4ec0dd85070af2 0x19ac334813b0362 0xe345f48ad106be 0x77c10287d10d92))))))))) (q (q (q (q (q (q (q (q (w 0x19c0e181d903fe 0x310407d831d01aa 0x2a43cc831d037a 0x6945ab830c80ef) (w 0x15cc3d8812e81f7 0x22e4611896d1936 0x2a2097c391116a 0x94415c41df8f32)) (q (w 0x23fc2e287671702 0x2ef449683e90276 0x18b45658c6f1666 0x4ee1908bcf1846) (w 0x19bc57f88290871 0x32343ed41ff8c8e 0x7fc51f865d0c56 0xc845e78c410b26))) (q (q (w 0x185c26341ff957a 0x175436b83490fb2 0x22cc4be87170436 0x109c36286c707e2) (w 0x13841768b410e8a 0x18ac1d0839f0fb6 0x309c57185950cba 0x85c11c81ff0ca2)) (q (w 0x7041ae8aaf04c2 0x31044db81c3157a 0x1f5c1908bcf0fa2 0x77c03b80d500ce) (w 0x2a605487df0cfe 0x24b41f481eb175d 0x18b45658b33177a 0xc8462281c103ff)))) (q (q (q (w 0x78c09d8c4084a3 0x32cc0e0413b8642 0x2a462282510276 0x77c190807701aa) (w 0x484268870e80ef 0x7b44a98a228153 0x4ee480807e81ab 0x18320efc077013a)) (q (w 0xc7418b8467163a 0xe2c1c2812e83db 0x22ea097c09d03da 0x119c45a857f165e) (w 0xacc08e80a883db 0x25b4166852305e6 0x344301866f0966 0x1832054c09d0712))) (q (q (w 0x2624054838d0cc6 0x4bc23389eb1176 0x14b2054c1ed035a 0x123468c86d70e56) (w 0xae603e82518fb2 0xfc436b87910a5d 0xbbc15482b9087a 0xae623387d10242)) (q (w 0xae400380971879 0xed430789e504c2 0x1e1c1ef83b70772 0xe6459789890a66) (w 0x4bc0f681ad0152 0x77c23380fb13d6 0x25e3eb8077013a 0x2e340f18c8304b9))))) (q (q (q (q (w 0xc8418e81c10e86 0x31c2054c28b062e 0x2a614580a9188a 0x2a40de81bb14d5) (w 0x1dc04b87d70516 0x25e3cc807e80ef 0x2f32054c593144d 0x24bc60040fb9982)) (q (w 0x139c2b6412f873e 0x77419182ee83bf 0x2aec06e42b9822a 0x27dc38742cd8852) (w 0xbbe0ee80d485db 0xc5e14a832f0729 0xa7218ec8150fa9 0x118400c4323813a))) (q (q (w 0xc5e0d383168033 0x84a1c2c31907ad 0xdbc43842138532 0xf5e33f8458876f) (w 0x5221cc67f0f41 0x14441d740158cf6 0x11660d488b8875f 0x91a259c0670e09)) (q (w 0x2934503424786d2 0x30633d80c086d3 0x275a288c39b1025 0x39c26c456b80ce) (w 0x15b6033889481cf 0xbb22eac30711b1 0x19c69142ed8006 0x19ae33c89688cd3)))) (q (q (q (w 0x12a2082c9c70209 0xe6c23d44a98bc2 0x17d634185f488f7 0x3b2186c1a50619) (w 0x16ec50c40ed8322 0x5631a80148d93 0x30233cc6791285 0xdbc37640c18c6a)) (q (w 0x37e06f80e686df 0x2572073c31b1965 0xe7423d46ed8cfe 0x3b634180ec88f7) (w 0x2daa341c86b0fa5 0x2c8421e470190de 0x6942be47059056 0x2f3c3988c228e8b))) (q (q (w 0x1d9e53587d08e9f 0x1e0453883130c85 0x1b84334874b06aa 0xadc31080830436) (w 0xa2c3ac866f0fa2 0x178430682610712 0x157c0fa839f080a 0x1f842f581ab0f5e)) (q (w 0x56403b83f70b3e 0x15e427081a50f82 0xade09d80d107d2 0x78c3e8808312ad) (w 0xe84465859d0386 0x1e0c20d872b0fba 0xadc27f87d9101a 0x157c0fa842909c2)))))) (q (q (q (q (q (w 0x56403b83f700ce 0xade09d81a50f82 0xd24298861706d9 0x1c2434d88ef12fa) (w 0x20c10d842d0e22 0x2e7412e431387ee 0x323c48e89290776 0x180430383130fa2)) (q (w 0x56415b857b0886 0x6b403b842901a2 0x6943e0855f03ea 0x29f412842b78276) (w 0x1f440418661150a 0x69403b82610516 0x15d4299855f03ea 0x4ec15b85431176))) (q (q (w 0x198407d892884a3 0x9442da85470a86 0x25e04b813b056e 0x3ee29e853b0d81) (w 0xe4209dc6b10fa1 0x243a128c27d12ee 0x34e461242b7812e 0x1f7204bc097056e)) (q (w 0x25c3cc42b78cd6 0x31144db407f80fe 0xc840df81bb012f 0x1da189c58700fe) (w 0x39c0e04355890e 0x1dfa1c4c58700fe 0x106e0de807f0642 0x1fc29dc3211881)))) (q (q (q (w 0x1f442f9824a8a7b 0x14f40e181d90b1e 0x232c39e8389037a 0xd542ae87110e16) (w 0xd5603b83a90ce6 0xe4c611841b0381 0x1fc19083550713 0x7643e843138626)) (q (w 0x7046a487dc83b3 0x1484591866e86ab 0xc840d681a7199e 0x7ac2ce452180fe) (w 0x2f3c5de892d0af3 0xd6407385b90a42 0x6f43168acb1666 0xc8403b842906aa))) (q (q (w 0xc841c484bf00fe 0x6c2189c31300fe 0x18720d8c67f1412 0x18c37f82ab0c4e) (w 0x18e03080650d22 0x55c07582b101a5 0x18424280630206 0xeac1d1802d00ca)) (q (w 0x7d421780a50146 0x6c441887af090e 0x1b2c4aa86a1115a 0x31040e1824b0d8a) (w 0x31141c687d104c2 0x19cc03b82db06ba 0x6140df867f02ca 0x1fc19083130702))))) (q (q (q (q (w 0x29f41ef80a8805b 0x141c32b8d331882 0x1f6403f8321143a 0x14ea016c96b005a) (w 0x1f42030c07f18de 0x1dc62282db1762 0x762031c07f0642 0x10a40d680611766)) (q (w 0x1f42032c41b00ee 0x1945d981c103fe 0xc8403b8429035a 0x18e03187db00fe) (w 0xe0403f83210711 0x1fc190806300cb 0x312a016c02d0cfe 0x1f7a031c07f0642))) (q (q (w 0xc84032402d805a 0x6943e0406580fe 0x19fc3ed8065005a 0x6fc620402d8fbe) (w 0x39a032c07f0642 0x10a40de8b330af2 0x1fc19082f700ee 0x2abc52d80608147)) (q (w 0x702030c07f0642 0xc8420d80e7012e 0x186030809780fe 0x6b40338bb30b35) (w 0x1f44130802d0852 0xb5c53040a580ee 0x1fc19081c3014a 0x2c415040a58836)))) (q (q (q (w 0x19620d80a500ca 0x31140f180a30381 0xc8420d80650147 0x702032c06100fe) (w 0x2abc637835d1a92 0x18603f806100ca 0x1cc43d28825172d 0x206c03386771182)) (q (w 0x1f4429e81950386 0x31bc0308393005a 0x18c03b807f0642 0xc84051406198de) (w 0x18404b841b00fe 0x1f440ca874e80c7 0x13ca032c02d00c6 0x19c032853d0386))) (q (q (w 0x98401680630fa2 0x18603f809d00c2 0x1a5a031c6810fad 0x2ecc0314065891a) (w 0x1843e94063915a 0x57c026818280ef 0x2f141c9407f82c6 0xc1c32040978382)) (q (w 0x29602981628147 0x262054c0570805 0x1d22058c005000e 0x1f82069c18502fe) (w 0x9ec3ef40eb8d06 0x1dba0abc7d50207 0x2940c0415f9086 0x1fc0be41658096))))))) (q (q (q (q (q (q (w 0x6561d484c680ff 0x19d40d8cb551101 0x7fe2338b0283b3 0x9ee144832b18d9) (w 0x2cea01cc0391559 0x1e9216bc4b11052 0x35c3e48801031a 0xb6e4cf865681af)) (q (w 0xc4e3d783110fc1 0xc863e083510f4d 0x1f640e884ed1155 0x329c23a899c86ab) (w 0xe261f78c0a8703 0xe8e046802f15bd 0xd563d7806706a9 0xeae5f0847908f5))) (q (q (w 0x152c28989b31331 0x266c23483aa87df 0x19ba1d5c91b18ba 0x198430444039686) (w 0x10be08187888837 0x2ffa1c4c3890fd9 0x61440a87ed0a36 0x131e1938bbe88f7)) (q (w 0x16842ae87070bfd 0x148645c818689e7 0x1f820a2c54b028a 0x293c4ee879906aa) (w 0x152c3c287ed00c2 0x151c2a18be118ba 0x1fb20a2c1450fae 0x1f740a288d10f0a)))) (q (q (q (w 0xd6450141458a96 0xc7446884570382 0x5162a58145030e 0xcbc24780391175) (w 0x151c2a1854b037a 0x14ee5548c5c8073 0x1f8229ec8bb0a8e 0x1f743ef879909e6)) (q (w 0x1602279cbb30fae 0x28a4279455d8886 0xccc29e87d90aba 0x1f4401c848f14c2) (w 0x152c0c38521063a 0x17120a2c1450a8e 0x1f02279c3e50c0e 0x148605387d51122))) (q (q (w 0xf7229ec18504c2 0x984279865705f6 0x78c38c88928abb 0xe7431981bb0aba) (w 0x24c22aec2a3037e 0x67c2ae872d0b3e 0x6ec13080670a7a 0xe7431981850886)) (q (w 0x157605d80a7037e 0x19dc160870d19b5 0x15f22bcc7d900ce 0x8ec2bd866f0aba) (w 0x15ac3eb455d846e 0x157413e87d11766 0x2ec221826108b6 0x217a22dc57b0afa))))) (q (q (q (q (w 0x15760dd83e515d2 0x16443db81d102c1 0x67c2904161814e 0x1b6c0c281610a43) (w 0x9f405386b50de6 0x165c5588a390386 0xebc25681bb04c2 0x19c337845b0aba)) (q (w 0x15ec2be80bb186e 0x1f820b0c2370476 0x9840b087df056e 0x116c2ae83af0886) (w 0x8ec2bd80670cde 0x148419b4161846e 0x58431982db0716 0x6140dd81bf04c2))) (q (q (w 0x15ec22d855d0afa 0x58611b823b0cde 0xb6c55482fb0af1 0x6fc319839f134e) (w 0x201a16dc0a70886 0xb0440288030e26 0xcde053869d0eee 0x20144018b29100d)) (q (w 0x168c635438b814e 0x14862ff85fd0b4a 0xc443e6819f0f79 0x15e63d488230ada) (w 0x208434985d90b55 0x17fc2fe852103f6 0xe2c3c482bd0af2 0x19c33b8933066e)))) (q (q (q (w 0x224c16d849d075e 0x58403080a70546 0x894130845b0aba 0x614221866f0c42) (w 0x8ec2bd857d0176 0x18c4e84161846e 0xa0414884670fa2 0x15f405d844302c2)) (q (w 0x150c60240638af6 0x337a0b0c0630a8e 0x8ee033882f0f0e 0x1b5c10d88bf1275) (w 0x29c016827d0fa2 0x14cc462848d0476 0xb603185470a96 0x167c0168a490fb9))) (q (q (w 0x22ec1ef85bd09e6 0x18c0dd853302c2 0xb453e87d8805b 0x18c2a188bb07be) (w 0x5862a587c0805b 0xb4031865d0c9d 0x1b5c39582d4805b 0x1f442998bb31a32)) (q (w 0x152c13088bb097a 0x8ee031827d051e 0x2aa42c0854b0a79 0x18e031823b1176) (w 0x52a11dc3510f81 0x2192151c15105a2 0x299424f42d589da 0x30ac1bd42db901a)))))) (q (q (q (q (q (w 0x29c21787d4866f 0x15c249437b80ce 0xe2e43188b7087e 0x27821d7caef0b15) (w 0x23c443b442f864e 0x207222dc48d18c2 0x6443df87ab0f0a 0x23f20c6c189031a)) (q (w 0x173a249c15906a2 0x1632203c407081e 0x31420fdc1fb03e6 0x6443d9440f910a) (w 0x343a25ec7ad0f72 0x1f22207c40f032e 0x12f420788010312 0x12f6273884c881f))) (q (q (w 0x10c2279c21b076d 0x8441f64521915a 0xfb619389c88423 0x2ca29ec0610fa9) (w 0x264c17b455d80c2 0x10ee21d80270af3 0x317a2c6c2610581 0x2d042be458f80c2)) (q (w 0x15e22cdcca7194a 0x1f7221dc43b003e 0x168e3ec8579893e 0xada2d2c6710f35) (w 0xade3ef87e104de 0x2522d5ccd30581 0x12ec1cf40958006 0x2b0c0a789710ca6)))) (q (q (q (w 0xc9c08a80d5082a 0x7740f38021012a 0x6e1f6801b0052 0x1f4403080a70b55) (w 0x1d72014c2fb0043 0x29c033884d0886 0x1f6469a893700c2 0x24543ef414f8036)) (q (w 0xa40a787da87db 0xa603380950a7a 0x178c32589090cdd 0x9843ef81c101ba) (w 0x1b0c16088730696 0x14f417d831b064a 0x1ad437980950fa2 0x10a40338061014e))) (q (q (w 0x53c235843a829f 0x2424254879b0802 0x10a4001806101ba 0x24e4130834b0fbe) (w 0x29c439838306fe 0x2543e8853d00c2 0x1c6c264414f80ce 0xc9c08a82f28877)) (q (w 0x141938bbf1256 0x16ae0028c628953 0x10fc2dac4671349 0x9e1e1801f004e) (w 0x182406482fb1591 0x2bfc13085e10706 0x3745288517133e 0x10a40338a0108ce))))) (q (q (q (q (w 0x14f41e18061014e 0xbca2f9c095000a 0x267c57f84190192 0x15ea064c0050a2e) (w 0xd444fe80c902c2 0x841f689a505f6 0x29c35a86f30be6 0x1f4429e83c300c2)) (q (w 0x860138067012a 0x840c2859b0fd9 0x27ea010c4a900c2 0x2562010c0210a0e) (w 0x3545594027803e 0x25400283c3064a 0xbbc17b40c9804e 0x2541e180270192))) (q (q (w 0x117455d89fa804f 0xdac3d240c9804e 0x1cdc379814e81ab 0x53e010801b0aba) (w 0x15c4274836b0f2d 0x18405380d5029e 0x14f4013846b0886 0x157404a87d10fb2)) (q (w 0x32601080c90036 0x18421484e10539 0x19bc300865081ab 0x1f241a58a6f1952) (w 0x1e945bf856d0f12 0x2134231846b00ce 0x157406482fb01aa 0x14f404a801b0fa2)))) (q (q (q (w 0x29c03380270886 0x214c013c02100c2 0x1840538067109a 0x8401489fb09c2) (w 0x8401440c9804e 0x4740b54027804e 0xdfc1308cea8053 0x2df438040d58706)) (q (w 0x1f6c0648027023a 0x6c2ae40278042 0x2da200dc021004e 0xf0443e886f11e6) (w 0x2df40c2802f011e 0xc646794021822a 0x52c25880b4804f 0x8dc05f886f01ea))) (q (q (w 0x147a05acadf00e2 0xac07a80c98772 0x7040ee871f15a6 0x843a48027016a) (w 0x6142c7808f005e 0x8608a801b00c2 0x157205ac9630e81 0x2c0c02f40218042)) (q (w 0x22c4ec83ff00d6 0x22e13782c080d7 0x16aa0a7c1bd1329 0x32042be4161822a) (w 0x123439241dd8afe 0x2e0430387fe853b 0x5aa177c3bf15c6 0x2e040f48af9004a)))))))) (q (q (q (q (q (q (q (w 0xbce20a839e82d7 0x28121dcc5070b01 0xefc17943c18ab6 0xf0e458852a85e7) (w 0xfb61198ccd1371 0x2e041df82551515 0xeae0d183aa84ab 0xfbc0fe807118b1)) (q (w 0x152c2bf891b17c2 0x15f44e1899e83fb 0x1066650887887df 0x1bfa231cacb0381) (w 0x20fc42685350892 0x21444518a0f09e2 0xc4427c88a48893 0x227444d44a9832e))) (q (q (w 0x145e27c85f489e3 0x16dc0ed82870b31 0xa1e18382e683b7 0x772265c4ed0995) (w 0x9dc2c044ed8356 0x156e0dd89ae8a3f 0x234a2aec46d0c1d 0x6444f642c7858e)) (q (w 0x110402e8a8a8323 0x163e0ae86908adb 0x16660f081e30029 0xe9a2cdc4350b29) (w 0x122c30f43a78356 0x1d5434286bd055a 0x17c42ef8a710ea6 0x114008822d03f2)))) (q (q (q (w 0x31a4126856907a6 0x19dc42b86b51196 0x804205878d12aa 0x94c3e840458b0a) (w 0xab62d887e8845b 0x2f6a1e9c54b0af9 0x1304296440b8932 0x1594297448b8ac6)) (q (w 0x14dc47044c18856 0x9bc279452d8a6a 0x14de69687b88a5f 0x15965ec87950d9d) (w 0x1f6a2d8c06711b5 0x177e3f0806711b6 0x15c22f8c83f0fb5 0x1f943eb45718cf6))) (q (q (w 0x1ee4083833e8be7 0x1d443d88aa6867f 0x1d4445d83c68c2f 0xfa420d43c795b6) (w 0x189e36886aa8c3b 0x344a03bc077014d 0x1942334c3b71066 0x2402338c6690b3e)) (q (w 0x1784337467b813a 0x30cc26c467f8a8e 0x13c623384f08d03 0x2a12342c4670879) (w 0x151c45d87870cc2 0x29a348c8ed0fae 0x16dc0b5469d81a2 0x26240538061058a))))) (q (q (q (q (w 0x1f842ea87ae82d7 0x1843c383a10fa6 0x148c1ce80a7013a 0x26241f4816b0fb2) (w 0x1a743eb89eb08ce 0x29c04e82410d22 0x34ac407890e82d7 0x27403081bf0376)) (q (w 0x29c331838c858b 0x175633d80a68a47 0xf7c05a416b82d6 0xcea05ac5c70736) (w 0x1841c8838d0356 0xa743e943df814e 0x29c03087d903a2 0x15ec270899b053b))) (q (q (w 0x148c501860105f6 0x29c58e80d10cc2 0x29c6a885e10baa 0x29c0d68a808a47) (w 0x1a46169866e8cf7 0xe341c883df0aee 0x29c04e80d10c0e 0x1faa34ec5d50a46)) (q (w 0x2ecc12486c511de 0x5ac214821b0ce6 0x19ec2ea854b0a66 0x1a742ea860d04c2) (w 0xc1c32146a18a46 0x1b1c3bc80770fc2 0x13843d78bb30492 0x15fc2bd86210356)))) (q (q (q (w 0x167c13086a10cde 0x19ec34e80d10c1a 0x27410d86730a46 0x17540b58429014e) (w 0x1842291c0a715ea 0x19b445d894f0b82 0x148c14b85d50a86 0x7d42bf45c1814e)) (q (w 0x157c0538083181a 0x22cc36b83468c87 0x261412643478d8a 0x3442db8643068e) (w 0x5ac10d80610ce6 0xd7c1a585230baa 0x3420b5c5c1014e 0x5ac05382971466))) (q (q (w 0x9364bf816b8a46 0x19c214bc9a11765 0x1b4c24b82fb0c42 0x1b144be85d10bda) (w 0x18d41db85850cd2 0xede66b8596868f 0x191c1c785750cdd 0x85c150802d0c9a)) (q (w 0x29c03083b70b76 0x86c1a387dc8543 0x5ac12682a104c2 0xa5465142a18482) (w 0x93415081ad051e 0x26d42fd42a1814e 0x5642eb84430692 0x1f7c45d866f0af6)))))) (q (q (q (q (q (w 0x167c157816b0436 0x29c03082411562 0x193432487c11452 0x9040308ab10b72) (w 0xede053833102d6 0x86c3ee8a29068d 0xe341db834782d6 0xa841c881a5035a)) (q (w 0xa860b5897f014e 0x6b459b8cc507dd 0x18415087d2876f 0xfdc36a42a1814e) (w 0x110c51482970fae 0x86c33989a1166e 0x197c328429782d6 0x7041a385bb07df))) (q (q (w 0xa841ac835d070e 0x93414b8077014e 0x1dc1db80a680ef 0x1de0b58799049a) (w 0x1f441c68bc507bd 0x5ae48080a700ee 0x1b643ec81d104cd 0x13843e987f31336)) (q (w 0x19fc06886010af6 0x19bc63981c30f32 0xbec030816b05a6 0x1f441c881ab071a) (w 0x5ae48080a700ee 0xe442bb86610c19 0x1e64480816b014e 0x5ac145879882d7)))) (q (q (q (w 0x5ae05380770fa2 0x3232126c32b1665 0x193a14bc65d0c56 0x15dc4de89bf0dfa) (w 0x2f9433785470aea 0x5ac04e862f043e 0xa8603b87d1014e 0x29c0b5809d12fd)) (q (w 0x1420587d885a7 0x1843ee81ef05b6 0x7be05380770fa2 0xe843f989070fd1) (w 0x7bc2cb85950386 0xa5c2bd87d70886 0x18bc31586490cba 0x6b413e816b1892))) (q (q (w 0x1843e982af05f6 0x23440d28c450dae 0xb4c05380770fa2 0x5a409581b8852f) (w 0x1bd427586ad01f6 0x74414e86d906a6 0xc143f9875f0fb2 0x11fc12d81c315ee)) (q (w 0x15ec2f3823518e6 0x2742dc88bb0cde 0x6b40c2827d044a 0x1ebc2af81f505f6) (w 0x1f4c15787c11892 0x69462286d700c2 0x29c03b87d111a2 0x5ac14b864f05a6))))) (q (q (q (q (w 0x2b9c15081ee81f7 0x18bc14b80fb0ed2 0x6fc0b58c49013a 0x1f4c15781ad04fa) (w 0x23440d286d700c2 0xb4c05380770fa2 0x15d42f3866e81f7 0x311407d899f0c96)) (q (w 0x1dc3e880a711a2 0x2a8a07dc2d302d6 0x1a6c47783490b9a 0x31843b6871d0e2a) (w 0x1b5c3ec81d1055e 0x9340d284e10a0e 0x27743e981c1071e 0xb4c624862f00c2))) (q (q (w 0x29c03b87d102d6 0x23743e840fb81f6 0x3ec1ac835d00ee 0x2bd407d412b814e) (w 0x156c1f74169814e 0x4ac0b4833101f6 0x3ee05380770fa2 0x1dc3e8855b01a1)) (q (w 0x1e64053812b02d2 0x40c1ee407781f6 0x3ee07580a78faa 0x325a081c5471379) (w 0x1b92095cadb1176 0x19d20b4c1070a6e 0x157c0c2818b0aca 0x6b604487d082d7)))) (q (q (q (w 0x19620f7c07710a1 0x2a343e841f580ee 0xa7603b8382852f 0x1912150c07706f9) (w 0x1dc2fe42d380ee 0xc1603b85f685b7 0x15ba1a3c0770bf1 0x1dc1bf434980ee)) (q (w 0xdf603b85fe86a7 0x20fa1bfc077113d 0x1dc424438380ee 0xf7e03b884a870f) (w 0x1902205c07713b5 0x1dc35a447f80ee 0x13ae03b878e892f 0x19da291c0770f19))) (q (q (w 0x1dc4e2453780ee 0x15d603b87928adf 0x2182065c0770195 0x1dc115457780ee) (w 0x16de03b884c8457 0x21622e0c07717f1 0x1dc43f45cd80ee 0x17b603b88cc8bab)) (q (w 0x1e222fbc07711f1 0x1dc47d45f980ee 0x17f603b868a8bf7 0x23f22b4c0770ad1) (w 0x1dc49a45ff80ee 0x9c603b82708c5f 0x251a184c0770611 0x1dc1b5464180ee))))))) (q (q (q (w 0x8be03b822e86d7 0x1b321b7c07706dd 0x1dc160464380ee 0x64e03b81928583) (w 0x12ca322c07710b5 0x1dc44644b380ee 0x9ce03b82728c93 0x80232cc0771155)) (q (w 0x1dc378420180ee 0x197e03b86fa8cbb 0x260a0efc07703bd 0x1dc34b466980ee) (w 0x124e03b84928cdb 0xd52338c0770d85 0x1dc53b435580ee 0x28e03b80a28ce7))) (q (w 0x12a22c6c0770b19 0x1dc04544a980ee 0x19603b80648117 0x352224c0770891) (w 0x1dc0c840d580ee 0x12f603b84bc8323 0xab2022c0770089 0x2ad80ee))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(10,1035928528602734689),(12,1121523315909451977),(13,136903090692231),(16,1008920128266493985),(19,55315034689386229911437448),(20,968387731620216967),(22,1121520016770343085),(25,65289410570967669760229511),(28,8302030234801161896089),(29,3408064),(34,32947028933567490736603174),(48,1581239),(49,1013428677844017325),(50,63777513390130),(51,63),(53,936862535705043083),(54,58337054090517623562469515),(59,129),(61,544755279439118145865691332752),(63,8117414157133615890578),(64,9150666051476381884584),(67,2877773149089082458118),(69,4169256928722756689952),(74,113811735830663),(75,7121253957153582317728),(77,113261375783055),(78,16712081601),(81,4464634531777159290905),(82,10403070095),(83,1080969473349320736),(84,13826089103),(87,100949475365906288218857486),(88,113259563843727),(89,123158188458017),(90,9150670556178675261608),(96,8486326528304707739745),(99,62871263855890825760309384),(100,614085967338297850456077557895),(101,13023815696137291300893),(104,16175136961),(105,67707963330606158870315041),(106,6490955433159391457010331972730912),(107,1008911880117420065),(110,9187564034978701901902),(111,118761685672083),(115,9187559539074045223080),(117,136352328237113),(118,62128917061661),(119,1013428126947156118),(125,9150666030035837780000),(126,544757697290793403921059741836),(127,995394484165582994),(129,1040455223813472463),(130,11142698173774585741350),(136,14429577351),(147,1116992773347090489),(149,1085491215993086097),(151,8892344074404670046384),(155,1040449175492542598),(157,1085462629361762350),(162,72544035692583079807942689),(167,1080969475833340048),(171,131954281414705),(175,64987289796530653948436616),(176,100617059246215),(178,66497856761722834556936331),(180,554655172754491303161277718551),(181,1121502420288675873),(182,123709890822301),(195,85772108693537),(197,85772108308513),(198,1116958682647896093),(199,15503646889),(200,436893148682633245),(201,292764765258981393),(202,12618036865563303231567),(214,79724190720046),(216,8265010639266032779297),(219,596754806493123085232541761688),(220,222104838832168),(231,31131758528153741401669642),(232,117659959230487),(235,50180425800181033961131493015947657256),(236,1008912431550955553),(237,1085494517682266281),(238,1013430876330262681),(239,12987052816778924843040),(242,69823362217046124644319377),(244,8523364149785366216838),(245,119310837670039),(246,132506252337312),(247,3506238),(250,508963937866727472),(251,1013428677374443677),(253,1612345298024603689),(254,8855450568661574852753),(255,1085491219147350155),(256,53881036324906),(257,116010759012502),(263,96768433111086),(264,128102769434758),(265,8892371075658583056529),(267,8855504605810728960144),(270,199018181902347),(277,1441187618443493401),(278,97317987409966),(279,9150666050926625734753),(280,101716906614955),(285,10469515325),(290,3288653839),(291,11142342363015744405542),(294,136903694753973),(296,869290946961080462),(298,8523364149784896430218),(306,1085468127255675049),(307,235851150450710),(309,7121253956603356496011),(312,4169432578454475628561),(313,960738189015429097558074720273),(314,1842034374364004401),(315,995414828620832910),(317,1121502422235472017),(323,93696215411453014768295958),(331,127006882062382),(334,11806208975238511067168),(335,4868293345967603203088656224075916),(336,11806208975238779568176),(337,7969808679346279465096),(338,9187577558973267247304),(342,43985767284798),(345,968375087236817043),(347,74962256289134288539467823),(348,824256599686324359),(351,100067437764751),(352,292768064398032928),(354,132504104575133),(355,8523229028602338467990),(356,270246767659106330),(357,9150670554528199868616),(358,9187564034428946186432),(361,1693419987324829752),(362,8356949506672030891834229574074393),(363,1085495068377948360),(365,1657386792527724592),(367,59822521210098784730594229708680224808),(374,936862535235518603),(375,8892371093253319475377),(377,8523364152535823220878),(386,1657386792527921232),(388,436897547869749277),(390,1117016415599493277),(393,136349642924089),(394,36269877760486248263516184),(395,869298093518168209),(398,105563586428961),(399,106114483224721),(400,172633795076146),(401,136905372663886),(406,136903694655641),(410,1121523315305160857),(411,1540357530223042582),(415,846818694612989590738297348151),(416,13652220971491749609499),(417,172627352502314),(418,172627352502298),(419,1657386792527921200),(420,1585320401323032608),(425,11806208975238779568160),(426,7896026202250874249295),(436,8486466158589753491595),(437,292764765259038737),(438,199018181943338),(439,463901001343385614),(445,1080969473349353504),(446,1657386792259289136),(447,1441187618913386528),(448,1121520013012082833),(449,436899747295903776),(450,100617461899411),(451,279253966913945622),(452,557135586673924122975054995489),(453,8523368657784785199302),(459,36271058496239748084465688),(465,435807790716356108556700885127),(466,1117027412192166038),(467,1013424279059439769),(469,123709487816849),(470,7600851288121161212048),(471,7261360160768925175141195976376392),(473,827042477460455760500823244872),(475,136904298733713),(476,1121520016703488160),(477,96768768655499),(480,8486475169637500330190),(481,194069976989770),(483,132506251952281),(484,1049465170840576134),(489,123709554950301),(490,132506251927705),(491,12987016787981905428497),(494,105556874756128),(495,4464503913093844582425),(501,8486470661086043586694),(502,616566985941785177053134708909),(503,136904768463032),(505,1085495067438227601),(508,1121520016703504534),(513,75264524664624667032158396),(515,199018181959757),(517,3579082729849385910298),(519,67706930150788648910962721),(521,62871780364736984255660168),(522,113813212414094),(523,66800715464475091397607563),(524,1121502422705201312),(525,132506722214096),(529,1085491219214500000),(533,1504246261309063238),(534,1504246261309063182),(535,1121523313090437255),(536,1504245711217672206),(537,1121514516997619865),(539,127005875298350),(540,12987016787981637378080),(541,1932092624492707862),(547,116010826260627),(548,15052980056745719365657),(552,123709555343560),(553,136349643120727),(555,869290946692645017),(556,123708950913169),(557,414379550068416534),(561,1121523862846406824),(566,1044962121505972430),(569,792349332072794133796280008736),(573,75263934238194521875161121),(574,1008923428546789520),(575,544999332492329016),(576,1080987070167130256),(578,3210107309380807507974),(579,869283246352506959),(580,132502963167313),(581,104575662465883921071685655),(583,123709622419609),(584,127005875380393),(585,4362420253),(586,8486475167988299972808),(587,3539006),(591,203416564064306),(592,13726043988679308247090),(594,972895727079022663),(596,36573585072016539659739153),(601,1441187618644819997),(604,1080987069696933920),(606,4464548962835691454496),(608,856755456070445147123125329946),(611,1121530462734835865),(612,1540279456911474710),(613,12618117929805699014681),(614,1540278906820018198),(619,7969961829224621981831),(625,1837521980254511180),(629,3440702),(630,1013430876330533017),(631,36573585112554983955726376),(632,1085491219147391136),(633,1360143716006101039),(637,9187514495932623872204),(638,9187564032779745624237),(648,1035949424760234190),(649,123709554925713),(651,299615645240427258163824427033),(654,1121523314298642585),(655,8302030243050049241230),(656,1932087675817869326),(657,3407934),(661,190221686292554),(662,213311766110280),(663,11142342383907673399343),(664,190221015138330),(667,3473470),(669,1013428127350202528),(670,1499200),(671,1837521980522823709),(674,126454307012635),(680,4464548965584470523936),(681,26901698881742490174849064),(682,188022394642502),(683,12987052816778052313120),(684,1013428676837245085),(685,128104917229737),(686,8892375605649509826736),(690,1121502420826038417),(692,279249568330498086),(693,360331404120547342),(694,113812742430862),(695,50583038451774),(696,12987052816778656350240),(698,463919145969901630),(699,413),(700,203425086890034),(710,797172872333688864),(711,224851939966982),(712,1116998272919207993),(716,824254950284402785),(717,1044962121170411663),(721,203425087930418),(722,83572547919905),(723,36573880323514957748928556),(724,13208413748962376736809),(725,100617059221639),(727,36271648864101102483046444),(728,544988887132012576),(730,1121522766153654479),(731,436897547735777312),(735,15033663581),(736,43985767219214),(737,16712081580),(740,1117024664486740134),(742,56629546958886),(746,63778251751486),(750,1085481871218172070),(751,1117015858796429344),(754,132505379938449),(758,436899746759032864),(760,8264717856357623513120),(761,72543814246023676207759392),(762,299615645240530842604924239904),(763,4026941487),(764,292768064666468384),(765,53331682918429),(766,56629815394346),(767,4026875930),(770,15906513073),(777,8117288054694178029595),(779,132506252402848),(782,1085489020795486409),(787,2547993),(788,162181455118376),(791,4026982426),(796,203417436479543),(798,118761685377159),(799,1396149973036613654),(800,544992735422562360),(801,279805883901564223847603159054),(802,3691331610),(804,3579060207449847046166),(812,3800425643785434152982),(814,59378930008106),(815,463918595744325694),(818,1121526065158389941),(819,9150512907648506642489),(820,13577884581332616077360),(821,4464621029225822404656),(822,63777177845810),(824,292768064666533920),(825,3355828250),(826,123155504037921),(828,4464621029226359275576),(830,126456051818547),(832,1103500670391443606),(833,105565331071033),(834,1085491219147604110),(835,8486466158039661658246),(836,216055242899462),(838,213308745809960),(839,1040432681274703918),(840,1062970470956474549),(841,224853617901608),(842,3449143),(844,136901546647641),(845,3547451),(847,103916131229862),(849,216057524879400),(850,1085497266461343889),(851,3186967),(855,132503030833198),(857,220455571390504),(859,3187015),(860,3186983),(861,12886392895),(868,136904701305001),(875,1277979),(877,3547447),(878,869295894494912657),(879,3383611),(883,13208332681418425950255),(884,64685206127272410331078795),(886,4169401058206027333664),(887,136904768463029),(889,3547457),(891,26297235985448724523532298),(892,544971292731113504),(894,8855486620551492485288),(895,224306009833544),(897,132505983885488),(898,1067469673812541582),(902,3481935),(903,7674777888649368436870),(907,3449175),(909,3514711),(912,932356186829086859),(913,1085494517749383337),(915,66496823744058005826723980),(916,3514715),(921,1121502422705242284),(922,106114617417881),(924,1085463728873414798),(925,1013428676904624273),(926,3449191),(927,123709890437265),(928,9150670554527931424966),(929,1117025214175510701),(930,1013430876934512797),(932,123158188490785),(934,75264635318065312367788238),(936,132506252411040),(940,132504104632497),(943,2213861520664204460058),(944,8523206506205483950226),(945,1085463728604979342),(946,8486326530506415587462),(947,824257699667869742),(948,8486322025807343861928),(949,3449203),(951,65289927079803932852248712),(954,131955220553809),(957,1040449725315760270),(958,74961665804228828026634297),(962,15100747921),(963,114363102494918),(965,869298093920878737),(970,106114483200145),(974,864786795631353905),(977,8265010643115799937057),(1009,13577853039091116417041),(1011,190222021771293),(1012,183623811194950),(1013,190229337309276),(1014,105563586494497),(1017,170428060852262),(1021,1013428127618302105),(1028,9187564026180326891665),(1030,190229336743962),(1032,136904768684089),(1034,85771571175457),(1035,1117015867252736089),(1043,12322934001327489499206),(1044,14832836817),(1046,968358042658816138),(1050,8486497688185728516296),(1051,9150621011629736509529),(1052,7932924208295196278922),(1053,8356652372349728709480075435048992),(1054,1040432681274704047),(1056,136349643186265),(1057,119311441690777),(1058,12987016787981636993041),(1059,3088695),(1063,8855450582408893153424),(1065,131951059804241),(1066,123624987840968476690931730),(1067,3481959),(1070,1504253408134668358),(1075,1040449725315334286),(1076,977397681265098894),(1078,65289853522526062416937096),(1079,116562259992721),(1081,11806425149669892284448),(1082,846849518089030855946956030024),(1088,123155772473377),(1089,166037933129742),(1090,3579082729848245305369),(1091,11437526296992653131814),(1092,1085491220019650705),(1093,936862535705477259),(1095,436884901674221593),(1096,576496489652813853),(1097,127558852468911),(1099,1121523864993988761),(1100,869296444452176025),(1101,1085491219751624864),(1104,12684861504),(1105,3514721),(1107,1085473625417785504),(1110,3514703),(1111,98967926202513),(1113,3416379),(1114,123709555335328),(1115,1040449725382910154),(1116,123708950970521),(1117,15101305032),(1118,106115288629401),(1120,3481903),(1121,130875075058991423102992398),(1122,1884259),(1123,2810167),(1124,995413729243398294),(1125,3547439),(1127,869290946961080477),(1128,106114617548960),(1129,1040432131183337622),(1130,2892119),(1131,1121530462063755417),(1137,869298644347756697),(1138,172627352502319),(1139,1085473625686343855),(1140,106115221364881),(1141,120960776274016),(1142,132506252452049),(1146,65289410557456870878118033),(1147,1121528813467664568),(1151,828762948898177171),(1154,123709018054809),(1157,75264635295529717749399686),(1158,1085473624679514269),(1159,132504104575136),(1160,66801121396443998319747208),(1161,4464621008333423632416),(1162,508942496047685664),(1163,7932924208295196156042),(1164,1040432130981970062),(1165,123708816728209),(1166,74962293209700666021634215),(1167,13208413754460270542886),(1168,126456723046450),(1169,1396172513092231215),(1171,118211795427475),(1173,16443138194),(1174,75264635363083714307678375),(1177,3481969),(1182,64987400504012844940984455),(1183,932325396946477190),(1184,113809252556943),(1186,65289669010057027776749704),(1188,113812742193233),(1189,98967926169768),(1190,117657945956491),(1191,132506252378321),(1192,1918659564040838266886),(1194,3416435),(1195,1360121175480778766),(1197,11879669898),(1199,96218408665226),(1200,83568722632727),(1201,132505379938511),(1202,172627352543258),(1203,96718529974000387191210001),(1206,136355885293748),(1207,7933045819780329840787),(1208,136903225057464),(1209,3481963),(1210,111225344855148633803726895),(1212,576949579437753854169768378502),(1213,199018853031983),(1214,3416427),(1216,1085481323139809415),(1219,126458870390880),(1220,1085491220020134095),(1222,132504104607790),(1224,1013428127551529110),(1227,9150670557827942711496),(1229,123709622509772),(1231,136904298930380),(1232,136904298848416),(1233,121510196502728),(1235,123709286916303),(1236,15680011712221449371662),(1237,106115020226720),(1238,123709555318944),(1240,106115221528736),(1245,66496823744058005491163275),(1248,75264155639668449299849369),(1249,1013430876196315281),(1253,1121528813870252208),(1254,118209782145048),(1255,869298094524833945),(1256,28724166703),(1257,8892375597952793968813),(1258,1040449725517127830),(1262,136902151184556),(1263,13577312604388730871887),(1265,869295894494970001),(1266,1035925232752582790),(1267,166029477404686),(1268,106115221397657),(1269,123708951240857),(1271,16443400338),(1272,10847144907794660253719),(1273,1040432123062132782),(1274,1121515066753458342),(1275,936862535235281035),(1276,118761685926023),(1277,972895730905047175),(1278,114363102478471),(1279,106114684551225),(1282,8486475169637500305608),(1283,8486466158589753508040),(1285,75264635363109005894017224),(1286,1121520017039089872),(1288,100617193644201),(1289,13208413754460270772294),(1290,50180425800181940729301195231133532202),(1291,136903359135890),(1293,1121498023584923801),(1294,136904298897592),(1295,196819561537606),(1296,1121530463808970968),(1298,1080987069696835665),(1300,131951059410991),(1301,67706930240855147390500897),(1302,108208048433055081740124230),(1303,73752592536779443454320793),(1304,1121528813870317781),(1306,9150666051475844939918),(1307,98416425255046),(1308,1040450275608510671),(1309,12322933991431280402446),(1310,96718234826095207838384153),(1312,4888645085047202400040100240490528),(1313,127558852591655),(1314,1121528813870252205),(1315,869295894897623185),(1317,9150670554527931367533),(1320,9187564033879257505968),(1321,134702590992556),(1322,136903627759817),(1323,4239479217460481894408915371786376),(1324,203426093613138),(1326,106115557032093),(1327,1020120928945452853645913292880),(1329,103916265373864),(1331,13577312602188029632529),(1333,824257699667894444),(1334,15571148839),(1335,14832697501),(1337,132503232192657),(1338,62871780292669494613074056),(1341,14228807831),(1342,118761685942470),(1343,132506654941382),(1344,1085473625686147217),(1345,136904701567177),(1346,132506990485703),(1347,132506990485680),(1348,972895730301067417),(1349,113812742193290),(1350,127006882062511),(1351,103915392925853),(1352,968389381894381703),(1354,118207567044679),(1355,199018182058061),(1356,9187564043226247192749),(1357,15503794342),(1358,1040450275608019079),(1360,968358042658750598),(1361,190221350682650),(1363,1085491220020125856),(1364,14430118089),(1365,127008090284233),(1366,534854176828936409132123234440),(1368,1044962119358202024),(1369,100616455241874),(1371,136905572950073),(1372,16174645368),(1373,136903762043084),(1374,136904701501641),(1375,11142617080943813640206),(1376,1044962121707339982),(1377,136903761952921),(1379,1121523865061171353),(1381,136904768413877),(1383,111229698309274075916787783),(1385,65288746528717261354746001),(1387,1121520016703463627),(1388,12684951709),(1390,8892393620597372199057),(1391,53199119357155448965939336),(1392,1080992019110232241),(1393,127558852731087),(1395,1121528264047395029),(1396,136905641001160),(1401,233653469462570),(1403,932341891634380939),(1405,106115221397649),(1407,121510599155912),(1409,114363102224523),(1412,1117015867454570701),(1415,1612355194636263462),(1416,1121528813870309583),(1417,14564352146),(1419,1040449725315375251),(1420,1117024664487141574),(1421,1040449175492542607),(1423,8486322025257252274310),(1427,12987016787981905813536),(1430,136905372786854),(1431,14564319433),(1432,106115221487776),(1435,136904298856608),(1436,170428060852246),(1438,3394592753520155508761),(1439,792729753228525706),(1444,972895730300936330),(1448,1013430876330262673),(1449,106115020095641),(1450,106115020071065),(1452,8117414157133615882380),(1455,101167352111273),(1456,67707852753721205614714937),(1457,96218677100583),(1458,91268995694638),(1459,85771571437601),(1462,96768164479022),(1463,113811198722191),(1464,113809252540462),(1466,9150670557827942441133),(1468,8486470663288824971398),(1469,1040432681274695830),(1472,127008023109798),(1476,1121530463808970936),(1478,132505111232685),(1479,792729753228730503),(1480,1044962121573064870),(1482,1085495068646301872),(1485,8486326528305781686415),(1489,8302030247448095752349),(1493,1035947225669755014),(1494,1121528814205796553),(1496,79170139185167),(1497,113259361722383),(1506,12416573609),(1507,15502729255),(1508,1117025214175502509),(1512,8301958174457740894356),(1513,136904701239465),(1514,1085497267669303441),(1515,126456051818550),(1517,7969961829223346929810),(1518,127005405601927),(1519,96217066512527),(1521,1687627),(1522,130304208887976),(1523,132503232192687),(1529,179773641162792),(1530,1121528814205984944),(1533,131957033476281),(1534,199018853187631),(1536,1085491220020134100),(1540,936862535503962257),(1543,127557845844088),(1545,1099008064873668765),(1547,9150670557827942711495),(1551,131957301805227),(1557,126457662332999),(1558,1121528814205788361),(1563,1080981022584717456),(1566,113812943519882),(1567,8597218685024632193230),(1568,101167352152230),(1574,896308694488260742),(1575,123154966519841),(1578,8302025744398761451680),(1581,8486430115490425069607),(1582,1013428127618662560),(1583,123158188392481),(1584,188022394642454),(1588,196819561537574),(1593,130303940485286),(1594,15906463915),(1598,1013428677642551441),(1599,9187564043223361241256),(1602,123709555277984),(1604,279803768429039432424491483185),(1605,15053088153034193207368),(1606,1013430876934668495),(1608,1121528813467697312),(1611,123709823328401),(1614,13872496542763753201720),(1618,9187491980133442781341),(1619,1121520016233332893),(1620,1121531013564604623),(1624,96768768704678),(1626,1085497268072161425),(1627,1639371844329496620),(1628,1085494517279621265),(1629,15054209561986395963442),(1630,61479228949250066016293922292340416522),(1635,869293695404605585),(1636,9150404801458388541468),(1637,66497856824778177679360139),(1638,1121528813870096557),(1640,1121528812259319953),(1644,833266547921584281),(1649,1121528813870317752),(1652,1269895),(1654,66498483964537087903039633),(1659,8117382631936224346265),(1663,127556637737062),(1665,113643491624268673533354039),(1666,9150512902143969075257),(1667,203416228519991),(1669,7674566190327541407759),(1670,27179311110),(1673,1612345848115945519),(1677,869289297358094489),(1682,1085497266461581488),(1683,199018853228591),(1684,869295894427836569),(1685,132504104665261),(1689,136903694672053),(1693,103916198355110),(1698,1117024664487125199),(1702,1103508916796055759),(1703,1040450275608486038),(1710,66498041368780108440174737),(1712,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c233bc0771121 0x1e7455f407780ee 0x1f6c07687de8be3 0x1a0233dc7d50f82) (w 0x235c21981190a1e 0x213c24c4433864e 0xd9e1b387d48cff 0x19521b6c58506d9)) (q (w 0x1b6c24b465589c2 0x49c16046818fe6 0x1a2e02c8cca824f 0x1a5e29b858515e5) (w 0x197234ec0671016 0x1a7410a85d700ce 0x281234ec5d7042a 0x27d404046a1892a))) (q (q (w 0x2acc2688be50c06 0x224c546818f04ba 0x88402a800703c6 0x1a043e946ab846a) (w 0x8d411088e705f6 0x1ff2356c0670cc6 0x70c03386ad0cba 0x1ab629e82150bae)) (q (w 0x180e63986030b2d 0x1a02358c0f90301 0xd9432e87f11a0a 0x70c10a85d70d5a) (w 0x8d4110860303c6 0x2aec23643658d3a 0xd942d989cb1442 0x1a742f08603049e)))) (q (q (q (w 0xd9632d82350442 0x174a356c65d0fe1 0x1ad629b897317c6 0x93c35a87330d75) (w 0x1a7410a85d703c6 0x1ad633182350442 0x61427085b70fb5 0x9ec20c824d144a)) (q (w 0x107c3308a0d0cc6 0x4dc0338365183e 0x2f4c5f280030d6a 0x93611a82210d3a) (w 0x17cc270832d17b5 0x1aac506824d01a6 0x2f4c5f286b5026e 0x164001869d0bae))) (q (q (w 0x198c11a8221009e 0xe7424c841f0cc2 0x9360038365183e 0x19743f886670fe5) (w 0xbec3f986ac84f7 0x125c36d827b071a 0x78c127806704f7 0xd941268a350386)) (q (w 0x15434e82150bae 0x93633182350442 0x175c1c689dd04f5 0x70c4498663042a) (w 0x88434e8597049e 0x34c25c4365846a 0x2b042838abb0bc2 0xb44345827b0c9e))))) (q (q (q (q (w 0x198402782150bae 0x1c3b081c30cb6 0x165c127806706ca 0x884331869d1126) (w 0x9342cf8059046a 0xd94328827a86cb 0x165c0e1824f00ce 0x196c126859f1126)) (q (w 0x8542eb82210cc6 0x7ba126c69d046a 0x934111424f80ce 0x32c1a4424d846a) (w 0x201c3e785390612 0x23542aa40cb903a 0x9ee29c84e703be 0x1fd40ac83510591))) (q (q (w 0x9ee13d877d1002 0x139c44388c70aa9 0x1f0c3e487c5055e 0x32e24680cb04f6) (w 0x1f4c38e86db0fe5 0x2e2427082fb0aaa 0x1ac406b80cb0646 0x1dec0f187610fb2)) (q (w 0x196c33086630852 0x7fc0278059000e 0xe8423584430e0a 0x34463a80550882) (w 0x18141dd81c30c02 0x884111824d1606 0x124c3e440cb846a 0x6442e687ca84f7)))) (q (q (q (w 0x4b213dc7d504f6 0x1eec41b82e70c4e 0x164408085cd0fee 0x12bc07a818509b2) (w 0x5fc53580e9096a 0xb3413d86b10302 0xeec0e180cb0d0e 0x180430283a101a2)) (q (w 0x7fc22087050886 0x16402780551606 0x88c1108c750006 0x85433186610bc2) (w 0x1561268067046a 0x307c20f8b030445 0x15611a824d00aa 0x1f7c3ed885305b5))) (q (q (w 0x3a669387dc8197 0x4b65ac816302fd 0x1f620b1c20b0ab5 0x120c1d084c509be) (w 0x9d465d41818202 0x7fe033829d0456 0x19ba105c1bd01cd 0x1c6c12742359052)) (q (w 0x13842ce83a10aaa 0x58c2e2424d8fb2 0x19f4032416387d2 0x18b462080670baa) (w 0x252213dc48d0c42 0xb264f381f500fa 0x2f5c16dc2af0af1 0xc263ec84eb0ed6)))))) (q (q (q (q (q (w 0x17f42ed83fd039d 0xac41558c6917fa 0x187c3fc87f70436 0x1cf424683091a0e) (w 0x13ac3b5853712e6 0x6f462080670fb2 0xfa40b185c50fa2 0x93413d86510b3e)) (q (w 0x1dac16d41cf8fb2 0x9363e987d909d6 0x40417c82a90af1 0x1dac126848d0992) (w 0x13840f784eb0e36 0x73c5fd85970fb2 0x115464441cf80ce 0x16dc115824d8a6a))) (q (q (w 0x1bcc0cb8885111e 0x103c239427b892e 0x304a155c4970de6 0x14bc3fa42b18bce) (w 0xbe65e283250fa2 0xabc0c1818503fd 0xb4433287f5084a 0xbe40e080e7059e)) (q (w 0xe7c1558a6f0562 0x18d440d89870f72 0x1bcc275876b05f6 0x39e1b884971196) (w 0x175c6398d270fa1 0x9841a585330cde 0xb04338838312e6 0x142c27080e70a6e)))) (q (q (q (w 0x192c5fd82fb0a02 0x141c1b880b300ce 0x932073c1cf0a1e 0x19c42db8383069a) (w 0x39c3ee41ff8582 0x214c3ca87c081cf 0x16dc1c185390382 0x19c198832b0fb6)) (q (w 0x141c07384e10faa 0xc7c4ee40e7839e 0x39c0c280b30cea 0x39e0e785070a1e) (w 0xe3c1c98ae107dd 0xaae68987ee849b 0x142c0c2824d0165 0x1da126c5070a1e))) (q (q (w 0x19c31085d50a4a 0x207c13d87f680ef 0x82c620427b8f76 0xbe615789208563) (w 0x1bb422a85ef075d 0x2f5c3fc80770b9e 0x14d43ea827b05f2 0x1f6c2db8383081a)) (q (w 0x143c25f84e10c42 0x1cf40e7824d0a0e 0x1aec29b897309d6 0x200a03bc0e70562) (w 0x1cf468942ab8556 0x2062184c4eb05f3 0xb2462d427b84f6 0x31a4376826f0742))))) (q (q (q (q (w 0xc243fc87f5143e 0x58c3e882ab04f6 0x232c03b86510b3e 0x1aec27584970e7a) (w 0x934283850f09c2 0x1de07382b1039e 0x14e43e08afb10a5 0x58e3ed85b70706)) (q (w 0x93403b806709c2 0x1de0e7850701ce 0x2cc2073c06702c5 0x16da073c0e7030a) (w 0x2cc3ed86bb0eea 0x2fec0f582f701ce 0x165c2ce8b810b76 0x73c287850700ee))) (q (q (w 0xabc1c3407789c2 0x58e157867281cf 0x9d20e7c5471611 0x1c5c27541eb8456) (w 0x50c05f424d98c2 0x9ee13089e68287 0x298a155c4250bd1 0xb3c19c4207840e)) (q (w 0x69462a87448593 0x15242308c5c8613 0xc260d2830902da 0x5b218fcba30af9) (w 0xbec06a432b8a32 0x252c11c86570f3e 0x110c22686110526 0x16f40dd81bf0bda)))) (q (q (q (w 0x163206ac4970de6 0x16f42f186111022 0xd9623b8adc8663 0xd9c0a6810101cd) (w 0x6ec16e81bf0672 0x2ce413386d8871b 0x6141c6881702d2 0x1d4448782dd0fb2)) (q (w 0xa4c62f4169830a 0x243c2f18a8704cf 0xa4c306438d830a 0xe7c60980d708e2) (w 0x243c2f181bf0c66 0x6343e740d7830a 0x304c3a4418d900e 0x5a41c680d70976))) (q (q (w 0x6143a8890f0bc6 0xf8c20d866e82d3 0x178c609836307d2 0xe7a1c6c1bf12da) (w 0x20a425881cf0c3a 0x182c2cf8640839f 0x6340e7866f046e 0x5a4270896d071a)) (q (w 0x243c1b385e3037e 0xd8c3a44169830a 0x6360c2861706ba 0x73e0b481850c2d) (w 0x1fa1f1ca8514f9 0x11f43a4807116b2 0x19bc4b684bb1a9a 0x1d221f4c185037e))))))) (q (q (q (q (q (q (w 0x1d0c06b83e90a9a 0x178c1338b8d150e 0x5a40c681cf121e 0x61448780eb030a) (w 0x23b459b40d785ba 0x1d220b4c1851922 0xd920c6c0d7013a 0x317c2f188090b7a)) (q (w 0x5a406b809d031a 0x100c60040d781ae 0x152c337862b129e 0x20620b4c3630bc6) (w 0x125c2db88cb09e6 0x98414087d11562 0x191c20189d30886 0x35c0dd82dd09c2))) (q (q (w 0x19bc315809d06ce 0x2aa4350418d8bc6 0x99e1578064839f 0x73e21481cf0fb2) (w 0x6ec5fa828118fd 0x1a8431c87d886cb 0x73c2758bad0ed6 0x634191842906ca)) (q (w 0xb7433786210c56 0xd8c2f1809d06ce 0x354400418d82d2 0xc8c04e85e30662) (w 0x2741b380d714de 0x3560c6853302d2 0x110c29985ed0fb5 0x2741b380d701aa)))) (q (q (q (w 0xcfa06ac18d02d2 0x1f6427583830e2e 0x3542708abb1586 0x5a40c685330a9e) (w 0x35606b809d06ce 0x2a1453f4169871a 0xe1a0c6c5e314de 0xabc1b382dd0d06)) (q (w 0x99a0e7c4d90202 0x19bc31082c506ce 0x99e2f18363031a 0xb1413381cf0fb1) (w 0x6fc31984ad02d2 0xd8c0c6866f01aa 0x5a606a87e10bc6 0x200a0c6c4f31041))) (q (q (w 0x232c0c686f909e6 0x1d0c3e88261092e 0xb141b381691792 0x19ba06ac0d501ae) (w 0x6fc319839f0e06 0x102a0b4c5e3150e 0x1b5c3ed84e7091a 0x6363ec87e10b7e)) (q (w 0x136433784ab02d1 0x51c09c818d074a 0x243c695833b0356 0xb7404e835d0522) (w 0x35c2f181bb037e 0x21b426c414781aa 0xabc1b3838682d3 0x17944218168839f))))) (q (q (q (q (w 0x2dc23881cf0202 0x178c0d982930c1a 0x5a205bc14701aa 0x73a0b4ca9d0422) (w 0x182c4a781690202 0x18c5ea87430c1a 0xce42f180b70a12 0x51c0dd82dd037e)) (q (w 0x2de36b816280c7 0x1a020b4c7d101aa 0xd9c23381370386 0x2dd45ee860d031a) (w 0x35406b85e30502 0x3ac0b48063028e 0x19c2031c2dd028e 0x5a63fe87c706a2))) (q (q (w 0x1f443e2815902c5 0xb741308281024e 0xe84156412786ce 0x16443f981c30b3a) (w 0xd9c24b86db05ba 0x119c0db41b38886 0x1d0c30681b302d2 0x35406b85e3024e)) (q (w 0xb74031859106ce 0x1b5c4b24063828e 0x1f02093c0d50476 0x49c36f86eb0966) (w 0x3540a382dd0b22 0x49e0a387d501ae 0x1b6c3f982450b81 0xd9c24b82c102d2)))) (q (q (q (w 0xf1c2fd880082d3 0x64440e41b38f8a 0x5a41818cc9078e 0x35406b82dd0366) (w 0x49c031814706ce 0xa0405b87d080c7 0x8fc12a818c816f 0x87c57b407980f2)) (q (w 0x1a5407587f2824f 0x259412c86e30386 0x49c03c834b0466 0x117436b81630fa2) (w 0x110c03186a508ce 0xb7405b87430c1a 0x51c06a80d70bc6 0x25cc1b6854480c7))) (q (q (w 0x1e61b385370c8a 0x1e419186470469 0x6ec3b483ed042a 0x18c1b2814701aa) (w 0x178c305860d05ba 0x13ac17c854480f3 0x167c03c87d102c6 0x51c1b380d50c16)) (q (w 0xb742f1806306ca 0x15140e6856880f3 0xa043e881630436 0xd9c06a807904c2) (w 0x178c0318365028e 0xb7c250406385ba 0x1acc34987710e8e 0xb8a03cc2fd05fe)))))) (q (q (q (q (q (w 0x349205bc2e513e2 0x1a7c34840d58bc2 0x10d43068be711fe 0x2dbc0f18a8d0c06) (w 0x138427388ea81af 0x1f5434186071482 0x94c14587d90b2e 0x1a0c3af414785de)) (q (w 0xd2c1b083590dae 0x258c0e186310cde 0xabc0a3860d1962 0x18c55c81db0382) (w 0x18042cd41478fa6 0x1e1c2c9860e82d3 0x178430182bf02d2 0x6360ec8c5e82d3))) (q (q (w 0x5a40a3818503da 0x35c3e980630382 0x35e03381db0122 0x1f6430f84831191) (w 0x2a6c3ee85790b0a 0xb8c1c381c30202 0xe7c15786db0ed6 0xe3c17d849709d6)) (q (w 0x1843e98067030a 0x51e1af854f0a9a 0x2ca0b4c15502f1 0x1fb40c8c54b028e) (w 0x2cf4094845a8367 0x31743ec8159020e 0x1ebc0c387c108ea 0x14cc0c285471176)))) (q (q (q (w 0x6cc03087d30322 0x5660c587da8253 0x1fca094c1910252 0x125c17d86db1486) (w 0xf941ed83e7155a 0x22ec24783a7028a 0x4a40c281bf121e 0x19c44085470a86)) (q (w 0x51618e80610fa6 0xe41f388991221 0x51418e8129030a 0x22ec1d388810ae6) (w 0x4a44408547063a 0xe439f81288073 0x51619488e88073 0x14b435b848d10e9))) (q (q (w 0xc601881488323 0x704079836102f1 0xd4a027c04f043e 0x1bcc15041b38606) (w 0x25400a41b7892e 0x47608e85aa8377 0x1e6c29b826d1351 0x1f403389410faa)) (q (w 0x73e49f8c5e837f 0x1e6c0c982fb142d 0x1f444e680610faa 0x3845b780c10fc2) (w 0x71c18a4193803e 0x89c46082bd0496 0x49429b836b0bf2 0x3040c98121037e))))) (q (q (q (q (w 0x7c16e807d0fba 0x3845b787d104da 0x1f543cd819900ce 0x7cc5f940c180c2) (w 0x139400b83b1044e 0x132426682490496 0x17e438b88c1057a 0x19c275853706d6)) (q (w 0x1e6c241819904da 0x1f642c380610faa 0x5e3e8807d0202 0x70c3ef859f0c85) (w 0x19c5c08b1115c6 0x110c4e684a90fc2 0x5c0048057116e 0x1f5413680c1003e))) (q (q (w 0x2dbc3e8879b00c2 0x5e03e842901c2 0xc4a060c0e10935 0xb02090c2fb1216) (w 0x1841ee419380ce 0x11a42d281570242 0x12b425589890af6 0x46403087d514f6)) (q (w 0x38406084cf13f6 0x2e0417586528243 0xc4c28b4199854a 0x19c3ef81990fc2) (w 0x2cc3ed89cd0faa 0xe6c256811900c2 0x66606084cf0242 0x1f0429c83c30691)))) (q (q (q (w 0x14402d844302f6 0x6d4220843f07e2 0x242698483002e 0x1f6c07084cf13f6) (w 0x46403081210166 0x5e06084ab095e 0x134c00b846b13ed 0x30426789fb0012)) (q (w 0x38424c819901c2 0x4862cf837c802f 0x12c0c2817b0639 0x16c0bd404b80a6) (w 0x26ea028c19f00a2 0x6740bd41998336 0x2400f8a8a837f 0x7e06084d301c2))) (q (q (w 0x7663e8856d04bd 0x120c2c282af0c3d 0x1f4c3ee84eb0ed6 0x19ea0edc067002e) (w 0x1204196819904d6 0xbbc57b41f39a8a 0x1c842b6805b03e6 0x81408f81e916de)) (q (w 0x2e042ca8b49004a 0xe2c53e84af0956 0x133c00b80e103b6 0x269a012c0c109a6) (w 0x6ac27685810956 0x1f54075808a83b7 0x15f40c281e98fbe 0x1f444d384670956)))))))) (q (q (q (q (q (q (q (w 0x76c26982ed00ce 0x5c00f8003023e 0x304267802501c2 0x7c26982ec83b7) (w 0x4e42be41f38182 0x7cc4d384ab142e 0x9406084cf03b6 0x5c00f8003023e)) (q (w 0x14422041db81c2 0x3ea025c04b063a 0x12c2be813911ae 0x268c25784ad09da) (w 0x118423489a708ce 0x76c0498721087e 0x9400f8003023e 0x5c06084cf09a6))) (q (q (w 0x115c027401781c2 0x18451c8b1f00b2 0x24c00b819d0006 0x13442818868803f) (w 0x7e049801f004b 0x18fa025c01709a9 0x1a543ee87d3039a 0x19c030804f89d6)) (q (w 0x7c3e881011472 0xc0918017023e 0x295c445401f80c2 0x92028c06f033a) (w 0x4fc421805100a6 0x7c26881350282 0x184001811f0246 0x5c41af807e803f)))) (q (q (q (w 0x230a012c19d139e 0x2ecc02f8497042a 0x115c03387d10136 0x7040df850d15fe) (w 0x6740bc835706b6 0x31a028c84300de 0xd6c0e08051052a 0x940bc8a5706ae)) (q (w 0x50409f884300de 0x47c0ce8123026a 0x9600f80610006 0x54c028c2090725) (w 0x30612b87d080a7 0x47c09e819d00a1 0x4f469480610006 0x31e0308003023e))) (q (q (w 0x31c0a9806d1179 0x184001811f033a 0x2aac027406d804a 0x31e0ce89b0809f) (w 0x1be037841702fd 0x854037804f073d 0x18424b88cb0492 0x26c5d9819d0202)) (q (w 0xc5c14180670fa2 0xe5413080c70382 0x9400f819d0246 0x1b407a80f30266) (w 0x13e0308003023e 0x7bc456842d0fad 0x26c110805f07e2 0x289403387d11766))))) (q (q (q (q (w 0x115c1ad819d0afa 0x47c012801f033a 0x5dc52e80610006 0x1b74036804f02e6) (w 0x1b4099804f14ba 0x7e0308003023e 0x29740b788bd00a5 0x39a027c19d06b6)) (q (w 0x273c033810105f6 0x47c012801f009e 0x1843e980610006 0x9619788a6803f) (w 0x243445e404f833a 0x67400f804f1a52 0x7e0308003023e 0x19c2b74053905a))) (q (q (w 0x1b6079817880bf 0x25a037c107050d 0x167c67f40979356 0x19040e183a10b12) (w 0x1ebc183806f0996 0x7bc38d84970db6 0x744324406f80ce 0x1ba04dc7af0fb2)) (q (w 0x1be31a87d908a6 0x353a063c8cf012d 0x141c08fca39002e 0x40e081857a8247) (w 0xe1c1268621156d 0x129430f41338cda 0x4a41c141398b16 0x1f5209ec5331082)))) (q (q (q (w 0x55c33441418b4a 0x5c60c484b282df 0x5ce15d82c300c9 0x15c20bbc06709d5) (w 0x12f43f0418989ce 0xf4415641bf80ce 0x76e03385610a5a 0x35120f7c8ff1881)) (q (w 0x5320f9c11f0a1e 0x14240cf876f041a 0xd2c1a1420581e2 0xc7c19581dc841b) (w 0x151c2bf41dd833e 0x19c125422198ba 0x8d60338248844f 0xa8211dc0670539))) (q (q (w 0x19c173423f80ce 0x926033883a848b 0xe0a125c06705d1 0x19c1c3424d80ce) (w 0x95603383de84a7 0x125a12bc06708fd 0x19c291425980ce 0xa06033853684cf)) (q (w 0x15d2143c0671481 0x19c2db429180ce 0xa5603385cc8527 0x154214ec0670bd9) (w 0x19c2fc42a180ce 0xafe03385fc8577 0x19e2160c0670ad1 0x19c0eb42c380ce)))))) (q (q (q (q (q (w 0x9c6033827083af 0x1bb2162c0670c81 0x19c2fa42df80ce 0xb96033866a85c7) (w 0x9ca173c0671429 0x19c32c427380ce 0x806033820085d3 0x19b2175c0670cbd)) (q (w 0x19c33842ed80ce 0x28e03380a285df 0x22a15bc067056d 0x19c224408b80ce) (w 0x7d603381f485f3 0xab2022c0670089 0x19c2f842ad80ce 0xc5603384bc85ff))) (q (q (w 0x7a216ac06705a9 0x19c0d941e980ce 0x39e03380e68367 0x255a18bc0670d2d) (w 0x19c0db431f80ce 0x2de03380b6836f 0x4ca0ffc06703fd 0x19c09e413380ce)) (q (w 0x1960338064827b 0x7a033c06702e5 0x274166401f800e 0xb365c78cb082e7) (w 0x220a0b2c00702c9 0x1f443ea879b04da 0x18450882a68647 0x1d241c4831c854f)))) (q (q (q (w 0x2a5448f4329830a 0x20c11a432b8586 0x215c140408384da 0x2174271432d98d2) (w 0xcc608484c310aa 0x94c12786150875 0x41e18381070146 0x1f6219cc4530585)) (q (w 0x2343b14337866e 0x8761fd821c811b 0x11e1a180470689 0xcee03883630305) (w 0x1a6c59c83750685 0xabc0bb82590d2a 0xea4290824e867f 0x13842cf8c0e868b))) (q (q (w 0xb7c0fa824905f6 0x16ba124c5770326 0x8ec21c82bd07b2 0xd4e375872f06fe) (w 0xa72163c2c716f5 0x22b4222842d0812 0xa643914357849e 0x9fc13e8c5e8533)) (q (w 0xa2439a8b6686b3 0xa8a1aec1850722 0x25ea1b0c117005e 0x188433783658bae) (w 0x1f4414080a312e6 0xdc445081290f46 0x1843e9818b0abe 0x28e3eb87e11082))))) (q (q (q (q (w 0x36c09e88a11ab9 0xb0c3ee89d5162e 0xb142cf83f30fbe 0x21042af867506e2) (w 0x28c0c587e1060e 0x1f7a06dc0610fa6 0xb14161859f07e6 0x250443387dd0253)) (q (w 0x21042af867501b6 0x1f4c05187e1060e 0x70c5c840db80c2 0x1b6c2cf87dd048a) (w 0x40412c82c50252 0x21042af867501b6 0x1f4c05187e1060e 0x291c3e840a380c2))) (q (q (w 0x1ebc0b580a281b7 0x11d44cd8c848147 0x4a60c2822108de 0xb445e8854b00f5) (w 0xe441c782830382 0x4a40c388a1119e 0x28c3ed8371030a 0xeac05187da80f7)) (q (w 0x266c45d89c28147 0x1cec45d416b8a0a 0x5640b5c16b0afa 0x14ea051c1850146) (w 0x61c0c2816d0a92 0x1f720acc0a30cea 0xb0c11383a11486 0x1f7c51487d71476)))) (q (q (q (w 0x167c45688cb0f36 0x2ecc162824f04b2 0x138428387e1060e 0xc240ac857d154e) (w 0x1f4405181870cea 0x1f4c0c287af00f6 0x7c004407b80c2 0x19fc02984da803f)) (q (w 0x5b41ed83e70ede 0x15f42c0830907aa 0xe42be40a38a12 0x1ec05185090073) (w 0x28e0c2816b030a 0x566078833b0381 0x73419581010489 0x6141978cc6830f))) (q (q (w 0xa3c1c9418b80f6 0x702113c18b030a 0x62c113818513c6 0x1f6a0a2c07b028a) (w 0x44c00f418b8146 0x28c0a281b0803f 0xc40e041b180f6 0x1ea018c117117a)) (q (w 0x28c0a28881003e 0x89e4718880803f 0xcbc0a482090729 0x57c626896e8413) (w 0x39410481c100ea 0x134674801f0012 0x1ec0c2817d0306 0x6c405181451102))))))) (q (q (q (q (q (q (w 0x1461978050809b 0x514440804d14ba 0x5f60c2807b0146 0x7c0be82270291) (w 0x614026835b0062 0x28c0a2888100f6 0x45c01940318362 0xf8426e40338a1a)) (q (w 0x14401e404d8a1a 0x51403d8185009a 0x1434537403d803e 0x61400f803d0296) (w 0x28c0a2888100f6 0xcc537401f8062 0x5144408031030a 0x7e03d801f0146))) (q (q (w 0x6141c8804f14b9 0x28c0a2888100f6 0x842018c1b10eb2 0x14c0a884dd003a) (w 0x6142878333158e 0x220403d801f01e2 0x19ba00ec0a3028a 0xcbc10b81470c66)) (q (w 0x6c40c2838f0722 0x74018801f01ea 0x22041af818b06ba 0x7603d80a3028a) (w 0x7e00086a9021d 0xc606284210179 0x251201ec3ab0281 0x1c41cf81c1077a)))) (q (q (q (w 0x18f405f404d80e6 0x317a027c185005e 0x740c2804f0b02 0x1462c080b2809f) (w 0x13e00e8185009e 0x14600e818500a1 0x160c0b681750065 0x52c07a804c8067)) (q (w 0x317c017836102a2 0x13c02881170066 0x1d22019c01d030a 0x740c280330b02) (w 0xbc08880be8067 0x1d244218073030a 0xcc284801d18be 0xf601e87ec8067))) (q (q (w 0x74019804d8166 0xc7428485588067 0x740c2814118be 0x1fb2027c03307ce) (w 0xbc028c0b30756 0xf2027c01d009e 0x8c412f403d803a 0x126426b405384ba)) (q (w 0x1407a857d02da 0xf428481170296 0x15f203dc04f030a 0xa8c0a5807b01fe) (w 0x61401e81170a12 0x126201ec04f000a 0x52c07a89f9000a 0x1d24059804f022e))))) (q (q (q (q (w 0x1ee01e8185003a 0xa143e882b70fa9 0x6140a480f30382 0x81c62f87490166) (w 0x8c1e28031046e 0x45c0278443030a 0x140c2f288430a1e 0xf462f80b300f6)) (q (w 0x2ca011c01d0066 0x2c4c00e803d1522 0x4b403d80050046 0x1ec41488430842) (w 0xcc01e80b30e92 0x8e00e81850006 0x5b2018c4e1023d 0xb22019c57d1552))) (q (q (w 0xf60a6814b006a 0x13e317837501cd 0xca03dc6f304b1 0x50418e8509030a) (w 0x1262019c01d0252 0xe7420e84210e4e 0x2f607a81988147 0x28e05180e50931)) (q (w 0x1f5c22183a10559 0x61405184de81ff 0x2cc42185030e92 0x98451540a3803a) (w 0xc0c1a580a5036e 0x4d43e9807f02f6 0x28c09f81190226 0x1f8407f8749030a)))) (q (q (q (w 0x210c21088290a1e 0x28e00e80330166 0x4042558613009d 0x3d40c284dd09aa) (w 0x3fc0518a7c8223 0x8c00480690222 0x2a243e98c5f0e92 0xcc05980ff0146)) (q (w 0x44c26e4111803a 0x2cc07f80a30222 0x743ea801d0066 0x3fe00e87d48147) (w 0x19bc51780170079 0x32742eb862114de 0x15dc3ad8777060a 0x1f8411780eb0b42))) (q (q (w 0x2cc07a8c5f030a 0x2b9c3ee87df0e92 0x1f6c00e811f0046 0x11ac232886f1086) (w 0x740598c5f08be 0x5e01980a30886 0xce4c883b50095 0x6140a087fb18bd)) (q (w 0x6142c0403d803a 0x2443e8404b802e 0x265c63a87388147 0x2c0c4ad41118122) (w 0xf4048825d04be 0x1f7c48f81c3002e 0x10f421f83a10222 0xf40bb873d0122)))))) (q (q (q (q (q (w 0x4463ee87e1002e 0x1d9208bc0150fb5 0x61c3e940df81be 0x171c30787df01be) (w 0x53401a80ab05f6 0x73c08980f10ede 0x1b6c3a48023030a 0xf40bb873d04b2)) (q (w 0x1f4400e87dd0fc2 0x1f4c17d89228157 0x44c07880df029a 0x37e3e88023030a) (w 0x98427981170fa5 0x37c00480690186 0x1b6c08887d10156 0x8c0c282591196))) (q (q (w 0x1f843a48017007a 0x2ae00e804b0fba 0xdc53a815f0011 0x12c3a480ab0732) (w 0xf4011801d030a 0x8c08b40ab802e 0x37e05585090fc2 0x7342798d0b063d)) (q (w 0x96446580df0fa6 0x1cc3ee81850fa2 0xf42868503073e 0x142400e8749002e) (w 0x2a3c09640df8156 0x30c13b803506b2 0x1ac06f8091017e 0x140c1cf8073030a)))) (q (q (q (w 0x1d2400b803d0a1a 0x14400e80ab0a12 0xf600b801d007a 0x1f42028c01d0099) (w 0x6143fd406b97be 0xf8a055c051002e 0x2d8a061c9970736 0x1f7c2138b0f0152)) (q (w 0x210c1658a6f00e6 0x2a82054c5030a1a 0xe8412f84dd0112 0x1f7c5878a130386) (w 0x175c3e880a90186 0xdb42e782150436 0x1d24011858507ee 0xec4be87e118be))) (q (q (w 0x1f5c3ee81770e7a 0xf400b80ab003a 0x2954537403d80a2 0x740c283b90e92) (w 0xbec07387d280a3 0xfac32b81010232 0xdc53e815f0792 0x14441a85110732)) (q (w 0x143c62f87490046 0x740c283b90166 0x285c61f8896806f 0x4643e980e705f6) (w 0x143c01183eb0202 0x2de447a849480a3 0x14408980f1124e 0x143c62f87490046))))) (q (q (q (q (w 0x33b2028c01d0166 0x249c26c839f01ca 0x28b2054c11301e2 0x136426e89ef0742) (w 0x30e56c807e8157 0x5dc39e80ab0262 0x2453a80350b0a 0x8c0288a550152)) (q (w 0x143c3ee8c5f0e92 0x6141dc80370166 0xde00b803d003a 0xa7a01ec50d11e9) (w 0x1f4c469809f0bc2 0x8c0c2823d0c5e 0x1f6a028c01d0696 0x93c45687290982))) (q (q (w 0xe84028842707e2 0x38c58b84df0fae 0x60c284815501ca 0x29bc03980a902f6) (w 0x5c0c2803d073e 0xdc4938113000e 0x31343b7400781e2 0x317c284820501de)) (q (w 0x8c00e8185000e 0x22ec2c140078226 0x1c3a485091556 0xdc00b801d030a) (w 0xdc5558a6e800f 0xf600e804b0e92 0x1f42028c3271381 0x3d424c409f915e)))) (q (q (q (w 0xd2c080818309b2 0x13e0c2862f009e 0x13c0aa8ad902fd 0xcd402887d301fe) (w 0x1c0048069030a 0xf462f87490046 0xde01b801d0096 0x2ce40ad8013003d)) (q (w 0xabc181804f110e 0x49425f87d301fe 0x1c00480690082 0xf462f87490046) (w 0x7402582590db6 0x126407a80c2803f 0x61408c8ad309b2 0x1c0258c5f0e92))) (q (q (w 0x1f8201ec03d003a 0x7e01e8037003e 0x50a01bc28d0fa1 0x6140698183014a) (w 0x5c5378c5f0e92 0x1c00480690a1a 0x142462f87490046 0x1d2201ec01d003e)) (q (w 0xd94213404194de 0x1a401d897d0082 0x1f5c3e88c5f0e92 0x5c0e780570112) (w 0x24281850d073e 0x142462f8023000e 0x2b62020c01d003e 0xf402080bf006a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2462f800900d2 0x614003801f0a12 0x13400b8023003a 0xb7c3de4007803a) (w 0x225c2708b610f6a 0x5e17d80070cae 0xb1200ec1630fa1 0xc1c00fc2930912)) (q (w 0x3c00882948047 0x461a782e6801f 0x64201ec34f06fd 0xa4c38d8555079e) (w 0x1f5a020c24f049a 0x12e3ec87dd0522 0x158c27183f50a55 0x13e0c78080809b))) (q (q (w 0x167c16988470fe5 0x15e130801e80a3 0x1f8407582e30fbd 0x115414940818faa) (w 0x2960298b7a8113 0x292054c629016d 0x5c2052c1e3058e 0xeac3ec40ab8622)) (q (w 0x2c60588ab2816f 0x84c41e81e519b1 0x1f6205fc28d03c6 0x1f418f40318062) (w 0x30e2ce843f0386 0x2b8c27081c300a1 0x1f62028c11f1702 0x34e27084e7023e)))) (q (q (q (w 0x37e225835306f9 0x1b2072c0a50fa1 0x164034894d0d3e 0x257c48c80a5115e) (w 0x16604881e304ba 0x292036c54b16a1 0x37a052c1e30162 0x13c3e840b18eb6)) (q (w 0xd3413c80a8809f 0xf405840df869e 0x134c101403d8dd6 0x1044567885c8163) (w 0x37e06f81b281cf 0x78c078c1ef0011 0x7745a8814081ff 0xa400a4111830a))) (q (q (w 0x44e08e80148053 0x111c0e182fb0655 0x4745bc83eb0406 0x44e08987d08253) (w 0x1be4181891301bd 0x1bac40f87f7055e 0x37e0bb86950aee 0x802096c1bb0fa1)) (q (w 0x128419e85d1196e 0xd3c34987570ee6 0x4c60bb876b069a 0x4c40fc81f10659) (w 0x4c62c282ef0326 0x74c31d801305d1 0x16141d482950b16 0x11e40b28098826b))))) (q (q (q (q (w 0x1543078b9504b6 0x4bc1cd80f90b8e 0x1562f081bd0a96 0xc1204cc1a303f9) (w 0x1f4207cc4070bb2 0xde41be4095812a 0x15fc27084430586 0x16840c2854b07a6)) (q (w 0xa345658c7e825f 0x29144e582990382 0x1404518413f8b66 0x16cc09f85e508da) (w 0x34cc0f18052827f 0x2c6c0298c408287 0xaca0a2cd3303c6 0x2c42ce41498636))) (q (q (w 0x52e1928b5e8163 0x2814152848314b1 0x47c28082f2829b 0x31e0d280c682bf) (w 0xa2413e818d0381 0x5960c283930506 0x984121820d0729 0x22627a808882db)) (q (w 0x5c623c829b0845 0x21a0bac35f0f15 0x94459f400d801a 0x320bdc0910512) (w 0x912006c043019a 0xdbc130800d13fe 0x1f4410d81cd09e6 0x232c3ee86d702ea)))) (q (q (q (w 0x10a405082590db6 0x94c17d816c82fb 0x1f620b6c2590d36 0x8a40dc80671702) (w 0x72c1708d0d11ca 0x220c18f81f10386 0x1a6c4658429001a 0x5b2006c7d104b2)) (q (w 0x232c441831f055e 0x92a033c7d104b2 0x19c04381cb055e 0x5740ba87d1001a) (w 0x1b6c0be86d702b6 0x3621480a104b2 0x1e2c5e282cf04d5 0x1f4406d809102f6))) (q (q (w 0xc2006c00d02c6 0x93c451824d03be 0xa4c5a988408063 0xa0c42989dd0382) (w 0xe441c7828b04fa 0x58c31787d10696 0x21e2eb866e80cf 0x277452980cb027a)) (q (w 0xe441c782610516 0x233c39a87db06be 0x11437340918fa2 0x1f740748585039a) (w 0x99c4be81770e7a 0x188404340458436 0x149c29482ed0ba6 0x21e133897d0a66)))))) (q (q (q (q (q (w 0xc4429809d0fc1 0x86c0228087053a 0x1a6c15788e50696 0x19c36b809104b2) (w 0x343ed85770eb6 0x6fa006c0610fa6 0x21e3ec80678eea 0x92c563816d0241)) (q (w 0x22b427483310f5e 0x1d6c12c86db049e 0x1a4a050c4e10aee 0x277c37f86250bb6) (w 0x16a454b861b0946 0xb7c59385a10112 0x1f7c3f082af0b0a 0x93c45187d70fba))) (q (q (w 0x1dac39e85770eb6 0x32e133897d02ee 0x3c24240db801a 0x1d343ec80af09ca) (w 0x186c30f86210906 0x1614270821d152e 0x1f7c15782df164e 0x228c45687d70fba)) (q (w 0x25f40bb876b049e 0x3406d800f84ce 0x32e00780ca815f 0xeca057c0af0fb5) (w 0x22b41fb81db0d6e 0x2c9c04480db849e 0x1f7c3ba87e105be 0x161c12788a30fae)))) (q (q (q (w 0x21c00680af097e 0xf443f44087801a 0x1dd416f8b2701b6 0x228c45687d70fbe) (w 0x242074c587049e 0x2c9c25c80a10aca 0x1f7c3ba80e905be 0x228c04382af0fae)) (q (w 0x342bb875b049e 0x25a043c7db015e 0x25e3e880918516 0x2a041c88bb304f5) (w 0x2443e888e50696 0x96403188cb0d36 0x36043800d055e 0x1f741aa80251a35))) (q (q (w 0x27403087d70fc2 0x18400687d2804b 0x16142d083ae801b 0x13843ec811f0fba) (w 0x21140c484a30a82 0x1e6c42987c107ae 0x228c21481a7033a 0x2240bb873d049e)) (q (w 0x35143ee40878fbe 0xc1c12a82c30fb2 0x1f8404387af1082 0x3022043c2af0fbe) (w 0x1f9c00e844307e2 0x6843e086d70bf6 0x186a00ec24f0e52 0xa943ee86210b0a))))) (q (q (q (q (w 0x5dc3b58a55023e 0x1f040ce809b0123 0x214c42285fb09c2 0x1f7c030801d0f36) (w 0x21c12788a3055e 0x12e200ec00d0fb6 0x21e00e800d033a 0x1ebc27484f701b5)) (q (w 0xb7c0658587010e 0x1dd414e87d70fbe 0x1fca00ec01d0fb6 0x32c40e18c690c6e) (w 0xabc3e8861b0516 0x1b6c3ee80450b0a 0x5dc3b5873d04b2 0x74043c0631572))) (q (q (w 0xb142cf80d08137 0x1ebc183809d1082 0x340318ab9033a 0x14e401840a1803a) (w 0x36c1a440319572 0x1e6c22685df037e 0x1f5c12788a30b0e 0x1ebc4208022815f)) (q (w 0x155c057829b034e 0x93c45180310fae 0x2ae404e809b001a 0x2843e0801d00c6) (w 0x176c2a9400d8fb6 0x884221830514be 0x15e431186250fb2 0x72450980f90c36)))) (q (q (q (w 0x16845878585055e 0x1dac39e85770eb6 0x1f74133897d02ee 0x2ce40808138803b) (w 0x96436d8585055e 0x8e0bb876b0e7a 0xb0c27084530fb2 0x740d587af060e)) (q (w 0x1f7c3ee87e10b42 0x3232018c00d003b 0x141c0198ae71176 0x1f642c28d068067) (w 0x5dc3b587dd0066 0x1354070867e8067 0x1f641d0850709ba 0x1f5c22782eb0fd2))) (q (q (w 0x1f741db879b0066 0xce12788ad0fbe 0xc6043800d0062 0x1bc27f89a70441) (w 0x29f2043c9eb116a 0x30dc15683a11632 0x1f5c110816b0886 0x1ebc5aa830c8137)) (q (w 0xabc40682550dae 0x1f6412787290fc2 0x21e3f080870136 0x26e3f08d4500dd) (w 0xe842418b1909a9 0x121c215853100de 0x1b5c04d87d707ee 0x1ca404381ab034a))))))) (q (q (q (q (q (q (w 0x1f7c3f0824f115a 0x2860f087d08137 0x1f42049c0930fa1 0x87c3e840af84fe) (w 0x346120870e8197 0x2e6a06dc6e90fa1 0x2f243e840e18482 0x3e65f387d081d3)) (q (w 0x1f42090c3bb0fa1 0x104c3e84139923a 0x56e48c87d0827b 0x1f420b5c92d0fa1) (w 0x224c3e8416d92f2 0x5ee16687d082eb 0x1f420bec9170fa1 0x23443e8418784ca))) (q (q (w 0x62e12089e48313 0x1f420c6c5dd0fa1 0x115c3e8418f9072 0x6661d187d08323) (w 0xbfa0b0c1610fa1 0x16643e8419d8482 0x35e06b87d08343 0x1f42093c1270fa1)) (q (w 0x32c43e841a78c06 0x6e615387d08363 0xc8a0ddc3290fa1 0x14c3e841bd8482) (w 0x23604687d080a7 0x1f4202ac0550fa1 0x52c3e840a5814a 0x5160a287d08297)))) (q (q (q (w 0x1f420a1c1430fa1 0x31c3e841298252 0x6fe1d687d0818f 0x1f4207fc0ff0fa1) (w 0x4743e840bf817e 0x5960b287d0823b 0x1f6202cc0590fa1 0x123409941cd800e)) (q (w 0x6240c88d1a8267 0x614157825312c2 0x340b282fb039a 0x16e4574865282cb) (w 0x1d6411c82aa8313 0x33dc0bf866f0722 0x1f0403281470c42 0x5543d7834b02ce))) (q (q (w 0xabc0b181070bee 0x1f6c3f084e7030a 0x1960068165039a 0x1b5c4b0833313d1) (w 0x73415781630266 0x1f4c032800d02ca 0x744099400d80c2 0x1ba032c1230fb2)) (q (w 0x1943f0830700a2 0x1844f587af055e 0x72028c00d0062 0x344d081ed010e) (w 0x32028c051030a 0x18c012401d803a 0x1c0c28051003a 0x26c006401d8062))))) (q (q (q (q (w 0x2f1c2184025803a 0x25c1fb8bb1063e 0x232c12788ad02e2 0x18c00e800d04b2) (w 0x7602887d7004a 0x58c0e1898d0361 0x1ebc18386d70fe6 0x1f8400e81a50356)) (q (w 0x18c00682590db6 0x2304140401d804a 0x14c2012c0511ac2 0x9840c080c70dae) (w 0x167c0e186690496 0x1b6c1d085950b3a 0x9643ad82ad0e52 0x15dc15783f7049e))) (q (q (w 0x1f7c3cd844f004a 0xcc00680510fae 0x27400e800d076e 0x3603087d3003a) (w 0xd4427085130f81 0x1f7c17782c3014e 0xf4c01c401d8faa 0x147c2bf4025830a)) (q (w 0xce00687d48063 0x295455d8ae7073d 0x67c28d857c8073 0xd443e087af0a96) (w 0x50448d87ec80a3 0x186012851b133e 0x442032c1a30701 0x170a043c185194a)))) (q (q (q (w 0x139c040409780c6 0x1f6a04dc7e10fb6 0x7c405440818102 0x64c3f9834f069a) (w 0xabc12c86db05de 0x1a8c1a78046813b 0x1fcc0ea86bf0d12 0x42c08485ad0c4a)) (q (w 0xb1412b88b30db6 0x3401d825904a6 0x2a62738047855e 0x73402384e10049) (w 0x343ea82dd0d06 0x42c0e5824a804b 0x2b0c0c48656808f 0x41e1378346818f))) (q (q (w 0x286a088c27509c5 0x48e5618ce3066a 0x8a0a3c0870375 0x1f7c3ec84e10b42) (w 0x1f74075809b0102 0x8e16e800d0fc2 0x3e011800f0fb5 0x1eba040c2fb014d)) (q (w 0x138428781ff0602 0x1f7c2bc87d90122 0x8c00687db0faa 0x3c0bb876b055e) (w 0x8e16d81cc801f 0x3e0bb876b001e 0x282a048c0df1041 0x127c31087d914aa)))))) (q (q (q (q (q (w 0x68c036409b8c36 0x3407d832100db 0x1f742c2809b05ba 0x1dac12c869b0066) (w 0x26e157800f02ee 0x7206fc5070e99 0xb7400687e101d6 0x1dac15785a2803b)) (q (w 0x7404840fb82ee 0x37c07d401d85ba 0x186c2418621003a 0x1dac15788c50c3e) (w 0x3c04d87d502ee 0xd2c04c400f801a 0x1bac0d987e0803b 0x1dac01140918aee))) (q (q (w 0x3aa007c00f02ee 0x161c04e82dd001a 0x28c42287968047 0x57c2708b610f7a) (w 0x266541811f03e6 0xf41b985cb0685 0x186c3ef875b13be 0x1f6c3d788d70c42)) (q (w 0x26400b859f0fae 0x1a6c2bb872f05ba 0xabc0bb876b04b2 0x274180830305f6) (w 0x3c01980230b0e 0x18e434c8040802f 0x1f640bb876b0852 0x10e4088803c8133)))) (q (q (q (w 0x31c20280990fae 0x1f643ed87df0f5e 0xbec2bb872f002e 0x27418082fd0606) (w 0x3c01980230b0e 0x40c28d87ae802f 0x1f8c3cd409b934e 0x1f5c28d87850cae)) (q (w 0x1d6c04d87df0f5e 0x5c50e83010aee 0xcc04e82fb0046 0x1f7a00bc00f0b0e) (w 0x1f8407587db0152 0x3c2c382dd001a 0x26e00b81cd0066 0x734026858f0915))) (q (q (w 0x16c05e886e809b 0xe84220843f1516 0x4243ed804d0aaa 0x29bc24681330216) (w 0x2cc051809b157a 0x3c0068c4f0e92 0x1ca438d81cd0066 0x13600b82af049e)) (q (w 0x963ef80250fc1 0x161c006804d028e 0x1bda026c017001e 0x1f6c0ae882701ce) (w 0x17c0848aa3094e 0x123431c813307ee 0x3c04d87d70fbe 0x22b42bb875b039a))))) (q (q (q (q (w 0x5c157824f0e52 0x13602681770ed6 0x3402680610049 0x5e00b800f0b0e) (w 0x262012c00d03d1 0x161c3ed87af03e6 0x28f416e800f004a 0x15dc375887305f6)) (q (w 0x1f5a026c033002e 0x9bc02687db007a 0x18d401985770b0e 0xb740078017004a) (w 0x28f4028400f8fbe 0x1f7c2bb86eb122a 0xcc00782dd004a 0x7144a8400f802e))) (q (q (w 0x91c1a6834f0212 0x58c2fb8043067e 0x11c46589e70436 0x73412c86db055e) (w 0x5c01987df04de 0x129c2d3400f801e 0x1a9c273810e802f 0xd3c130868d003e)) (q (w 0x221c00980910df2 0xabc12982590db6 0x15e40e64013801e 0x72430f80cf0026) (w 0x24843ee86250b0a 0xb7407582530fb6 0x1b6c44381770ed6 0xcc00687e104b2)))) (q (q (q (w 0xdc0d84025855e 0x221c0e1802318be 0x1f8400782590db6 0x15a01ec2af001a) (w 0x940cb888f09f2 0x3c0198063007a 0x1f8416e80eb0fb6 0x9840d84025801a)) (q (w 0xf644386f90386 0x20842c280790261 0x17ac048834f007a 0x96436d803300c6) (w 0x1dac133897d0e7a 0x8c00782af02ee 0xf5419040238066 0x1c12c806f0d36))) (q (q (w 0x3c01987e10046 0x4a011c025055e 0x2ce4066801f09f2 0x96436d87e102c6) (w 0x9a413082ef069a 0x3c16e80eb0326 0x4e0198023001a 0x1b6c0228a6d0fe5)) (q (w 0x734681859f04b2 0x3ac01987db0026 0x15dc3bb87e105ba 0x2222009c00d0046) (w 0x1e6c3e080258a96 0x10e4b384b3007b 0x1f5c24980830079 0x4c021818503da)))))))) (q (q (q (q (q (q (w 0x15dc12c86eb1196 0xb7407587e10436 0x8c019800f001a 0x4c04b800e8027) (w 0x4e28388f6801f 0x108a011c6af09f9 0xc7201ec479006e 0x4b43ed404387aa)) (q (w 0x11600787d30fc2 0x11e007804f0fa5 0x3c3e9404d808a 0x21bc057813c80a3) (w 0x29bc03a80fd036a 0xe4219803f073a 0x52c00d800d14aa 0x2a8a01cc3630416))) (q (q (w 0x1dac12787290682 0x1234133897d02ee 0x28c0408650807f 0xfc1f886870dfa) (w 0x1f6424686190c42 0x161407687c10072 0x1f7c3ee87db0382 0x340bb876b0066)) (q (w 0x134105814b0036 0x49c3b3403980a2 0x50c05180a680af 0x1dc6998c4105f6) (w 0x14421b804d001a 0x14540a940398072 0xc9c07b80b90176 0x25344a581b910de)))) (q (q (q (w 0x2d945b680cb1606 0x2e040a580e502b6 0xfc401f404d886e 0x1f7405185850d0e) (w 0x734010800718be 0xe43e9800d00b7 0x1643a4405f801e 0x1f4c003818518be)) (q (w 0x17c02cc00d001e 0x7743e040398072 0xdec05383510626 0x70c1d081d90146) (w 0x161439e8c690b16 0x1f743ef81770b42 0xe400687e10faa 0x1004016805680bf))) (q (q (w 0x2b5c1e5402d933e 0x10fc21e802d0732 0xe410585b50382 0x1142016c14b012a) (w 0x15e2838a550b6a 0x18640f7862102d5 0x29c5b8858505f6 0x12340bb876b0fba)) (q (w 0xe400680570fb2 0x14402f802d0146 0x2a2c61e83ca805b 0x1f54097831c80bf) (w 0x28c01840638fbe 0x15dc3ad806308d2 0x6140a387e10fba 0xb601c800d005a))))) (q (q (q (q (w 0x6bc2c04063808e 0x3fc193864d03ee 0x5d40518093086a 0x254006804d052e) (w 0xe4031801900a2 0x175c60b4019805a 0x1a1421f83f10b9e 0x18dc490402d88ce)) (q (w 0xdfc11d8317067a 0x18242c582610bae 0x1d0405a83a1172a 0x1f840748223030e) (w 0x15dc37584670faa 0xb404981770e7a 0x1f742c2826712fa 0x3400c8051008a))) (q (q (w 0x4ec0b68462805b 0x254343805f00ba 0x52400440398032 0x8c21e81c107fe) (w 0xe40b9850108ba 0x1f6a011c0950032 0x138427d84430526 0x10a400c800d01ba)) (q (w 0x19340784039805a 0x1174026c609045a 0x24c01c85e101aa 0x1440a580950046) (w 0xb400c800d01ba 0x178402640398852 0x13ec0118a5106d2 0x2cbc01c846700ae)))) (q (q (q (w 0x254214800d01ba 0x144016814b0032 0x22ec1c288168047 0x69c06b80f9050e) (w 0x2e0429e8019031a 0x10d43f084371536 0xbec0118051052e 0x2545b280ff0012)) (q (w 0xb60118051086e 0xe6090860701b5 0x5d45c08a9b005a 0x14401184370032) (w 0x8c21b8019165a 0x119c018402380a2 0x860108116805b 0x15fc2d285191175))) (q (q (w 0x1f54233803d1136 0x8c0c28019008a 0x22ec2bf4031801a 0xe45b2843500b2) (w 0x10dc14b81751536 0x1c0c280190062 0xc600780230fa6 0xc4006814700b5)) (q (w 0x8e00780230fa6 0xc401184371659 0x6600787d30032 0xac0a8849d0191) (w 0x45449e819b0dfe 0x8bc4298089005e 0x1764482807d0fb6 0x1f0434981c313ce)))))) (q (q (w 0x1d6c46581070886 0xbec189830f0582 0xb9433b834d069e 0x86c2bb82590b42) (w 0x1f7413789150116 0x343ef87e10faa 0x1fb2011c0510032 0x1f74010812f1172)) (w 0x6143ef87e10faa 0x14401185770eb6 0x23801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,193),(7,55),(8,50180425807610790001522565350305423402),(9,1121528813467656376),(10,1035928528602734689),(11,299616854461565931801964609580),(12,1695790),(13,136903090692231),(14,1080987616164323389),(15,72844274430684240670031904),(16,8486511194034660122657),(17,136355549855951),(18,132506251927697),(19,55315034689386229911437448),(20,69521167660138610362884193),(22,1085491219147260046),(25,64),(27,132503030603822),(29,3408064),(30,1085491215993020462),(31,6577381450),(32,3763572688584954200096),(33,8892344059007547342881),(35,136355549863982),(37,126458200178776),(39,1117024664486862894),(40,182),(41,833264898251276334),(42,337600155786444572838870147504863146197038),(43,1121522766153703631),(48,136904298725409),(50,136904298438801),(51,9150666037726714454048),(53,80274080784430),(54,123708950945937),(59,136905305563302),(61,321),(63,8117414157133615890578),(67,9187491972435854729249),(69,508942495779250208),(70,1085458779393286190),(79,98967925956654),(80,100616522227758),(82,8523323604192432619566),(83,1080969473349320736),(85,1441218405574352921),(88,1040449725584040102),(89,123158188458017),(91,123705595404374),(95,596756922297770343022726357038),(96,792727004046802990),(97,11142873866397594206255),(104,7674777888647355088943),(105,1040445321497026649),(106,132505044361392),(110,9187564034978701901902),(112,8486326515111373692975),(116,1117025214175485998),(119,1013428126947156118),(130,11142698173774585741350),(137,8486470648439713308718),(142,118209782013998),(144,96768164454446),(145,9187564043224837619865),(148,59487618297960308521250482874301079598),(149,1085491215993086097),(152,109412214398161418080157728),(154,59488916139411081460556394201990152232),(155,1040449175492542598),(156,74962293209700666021568558),(159,1121528813870235793),(160,105563317993505),(162,75264155639667901020430382),(166,7505108120034717828284770453880930),(167,1080969475833340048),(171,131954281414705),(172,544748025146276650297196699793),(176,100615582703662),(180,6936696433976766726171),(183,13577884607723579703375),(186,127558852468782),(189,96768567074862),(190,7932924208293585436718),(197,1035925232282550319),(199,7932924208294592069678),(201,35737886392352),(202,12618036865563303231567),(204,435807185773817442327222870062),(206,91280983579209279060885518),(208,824250549150687278),(214,79724190720046),(216,96768567328814),(219,35738154893360),(222,1360192650246217742),(223,7600851283172352196654),(230,704545),(235,6125540256393235927987932551790632),(245,123624471480745502536106009),(246,132506252337312),(247,101167352037523),(250,62129386946608),(253,1612345298024603689),(256,6577274922),(257,116010759012502),(261,1121528264047124661),(263,96768433111086),(265,8892371075658583056529),(277,1441187618443493401),(279,9150666050926625734753),(282,1360113478899417102),(285,1441187618644951072),(287,1441187618913452080),(291,11142342363015744405542),(292,34155733432794979099869216),(294,53332488683552),(295,428),(299,66528238829624),(300,432),(312,508963937799495697),(313,117277610963797497126060049),(317,166038134448142),(320,424),(329,53332220182560),(330,6912786470),(334,53332488618016),(336,544988887400448032),(344,9187559539074112348326),(347,9150666050919712956463),(348,824256599686324359),(349,35738154827808),(351,6912819242),(352,26391433527334),(354,66527433523256),(362,1020135437826175645975857856537),(363,1085495068377948360),(367,508960090113040416),(372,463919145969901590),(375,35738154893344),(380,1837521979582971929),(393,136349642924089),(394,544988887064903712),(395,7248601130),(398,105563586428961),(411,1540357530760888342),(412,74959009171303100767199288),(418,463918595677175822),(427,436892599731879950),(437,292764765259038737),(447,1441187618913386528),(448,1121520013012082833),(450,100617461899411),(459,36271058496239748084465688),(469,123709487816849),(480,8486475169637500330190),(490,132506251927705),(508,1121520016703504534),(522,113813212414094),(535,1121523313090437255),(537,136903627563161),(539,127005875298350),(553,136349643120727),(556,123708950913169),(573,75263934238194521875161121),(584,127005875380393),(611,1121530462734835865),(631,36573585112554983955726376),(632,1085491219147391136),(637,9187514495932623872204),(654,1121523314298642585),(670,1499200),(671,1837521980522823709),(682,188022394642502),(683,12987052816778052313120),(686,8892375605649509826736),(693,360331404120547342),(699,413),(728,544988887132012576),(737,16712081580),(740,1117024664486740134),(751,1117015858796429344),(767,4026875930),(810,1121530463204606041),(820,13577884581332616077360),(825,3355828250),(839,1040432681274703918),(841,224853617901608),(860,3186983),(868,136904701305001),(875,1277979),(887,136904768463029),(895,224306009833544),(902,3481935),(909,3514711),(916,3514715),(929,1117025214175510701),(932,123158188490785),(947,824257699667869742),(954,131955220553809),(962,15100747921),(1013,190229337309276),(1014,105563586494497),(1030,190229336743962),(1034,85771571175457),(1056,136349643186265),(1067,3481959),(1092,1085491220019650705),(1105,3514721),(1116,123708950970521),(1120,3481903),(1125,3547439),(1162,508942496047685664),(1173,16443138194),(1177,3481969),(1194,3416435),(1208,136903225057464),(1210,111225344855148633803726895),(1213,199018853031983),(1214,3416427),(1216,1085481323139809415),(1231,136904298930380),(1238,123709555318944),(1254,118209782145048),(1256,28724166703),(1267,166029477404686),(1273,1040432123062132782),(1274,1121515066753458342),(1278,114363102478471),(1283,8486466158589753508040),(1286,1121520017039089872),(1307,98416425255046),(1309,12322933991431280402446),(1314,1121528813870252205),(1317,9150670554527931367533),(1320,9187564033879257505968),(1331,13577312602188029632529),(1335,14832697501),(1337,132503232192657),(1355,199018182058061),(1356,9187564043226247192749),(1381,136904768413877),(1388,12684951709),(1391,53199119357155448965939336),(1395,1121528264047395029),(1431,14564319433),(1462,96768164479022),(1476,1121530463808970936),(1493,1035947225669755014),(1497,113259361722383),(1557,126457662332999),(1558,1121528814205788361),(1563,1080981022584717456),(1568,101167352152230),(1583,123158188392481),(1598,1013428677642551441),(1605,15053088153034193207368),(1611,123709823328401),(1619,1121520016233332893),(1620,1121531013564604623),(1626,1085497268072161425),(1628,1085494517279621265),(1630,61479228949250066016293922292340416522),(1638,1121528813870096557),(1640,1121528812259319953),(1649,1121528813870317752),(1689,136903694672053),(1693,103916198355110),(1712,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xdac16a80b70f35 0x1f841ea83130f5e 0xae2bb800d0faa 0x1ebc13684590f35) (w 0x1f041a880ab06fe 0x1f8400c84670056 0x342bb86eb0faa 0xfc452585d28057)) (q (w 0x1f6418a844313fa 0xec4be80291302 0x8c01587db002a 0x86c00787d30fc2) (w 0x6f2014c00d0032 0x54014807d011e 0x964465802b0fb6 0x6400787d30fc2))) (q (q (w 0x9ea014c023001a 0x8401684f100fa 0x232c0c280230fc2 0xa43e9801904b2) (w 0xd340084021801e 0x96448a808b1196 0x161c3ef801184de 0xefc06140238436)) (q (w 0x161c21480408053 0x232c22180290fb2 0x34c00c82590b62 0x1f6a014c7e10042) (w 0x6401180290056 0x343ea800f0042 0x50403687ec8047 0x7d2014c1851172)))) (q (q (q (w 0xd42cf80c50886 0x317c2e485970922 0x70c13781850166 0x86c3ef824700fa) (w 0xa412c88cb0faa 0x843ef826f13ce 0x6412c88cb0faa 0x3400787d30046)) (q (w 0x15541d080c28053 0x93c38d81cd0057 0x317c23582591196 0x1f8401087db01a6) (w 0xa400680230032 0x8c0c2802903da 0x8e043847a8043 0xff465e40298066))) (q (q (w 0xaf41a781c712aa 0xaec160803b0402 0x1614137821b0326 0x3401987df0fba) (w 0xb600c80210c6a 0x3c01685870021 0x86c3ef800d0faa 0xc9c158402d8032)) (q (w 0xb040e180510166 0x9bc010802d0436 0x6400687d50fbe 0x110c2b3802a8063) (w 0xc42cb859f03ea 0xb0438d88cb0386 0xb40e6824f04b2 0x343ea87df04de))))) (q (q (q (q (w 0x8c3ed80190436 0x84006802d0faa 0x191c69d866e8047 0x17840c586090c9a) (w 0x14cc22184fb01aa 0x14400d824d0526 0x3406e84e10032 0xae21480210046)) (q (w 0x29146668ca90cdd 0xb5c36481c10bc6 0x10a406e8acb165e 0xac3ed402d8b66) (w 0x144010800d005a 0x2b4068402b8046 0x29444cf8bab082a 0x10a406e81ed00ae))) (q (q (w 0x3400c801b08ce 0x84028802b0046 0x6c54c85c28037 0x6e01180210056) (w 0x175c1f88c2d140d 0x1f7410d8317057e 0xae62f846b000e 0xb6403986ef0305)) (q (w 0x2e2416b81230382 0x16cc522851d19c6 0xc9c2358cd10056 0x34059874918be) (w 0x84011801900a2 0x6c014801b030a 0xb0200cc021001a 0x9bc124401b8386)))) (q (q (q (w 0x13c08987d88043 0x8e00c87e100ce 0xf341cb81eb0dfd 0x1f742c28a97029a) (w 0x1bac25f86350fbe 0xa625184e10aee 0xae26c8a3702f9 0xa421b80b10242)) (q (w 0x25f44aa84e104c2 0xec16f829d0492 0x643eb844b001a 0x1f6c08e80230fbe) (w 0x3102014c0510066 0xc9c14a802d8386 0x5143d787dd1856 0xb7c27084e91a66))) (q (q (w 0x1f7c3eb80290fb2 0x14400c87db0046 0x474058802a8047 0x840114029886e) (w 0x1f5c3ef87db0896 0x114a010c0190066 0x4a43ec804b0f0a 0x14414088570042)) (q (w 0x1f842d08a670f36 0x1f742bb875b0fae 0x343ea87df0032 0x2ac1d587c08047) (w 0x8c0808337139a 0x1d6c38d8a670f36 0x15dc12785a10dd6 0x1f843ea87d70fbe)))))) (q (q (q (q (q (w 0x3400c80210fba 0x70c14a402380a2 0xfe426e82030742 0x8401180510a0e) (w 0x14cc2a587ea8057 0x2b9c24c83c1141a 0x93c394802b0236 0x8c283801900a2)) (q (w 0xb2015c7dd0042 0x30ac14a820b05f6 0xb600c800d014e 0x8403286d71019) (w 0xac12787290fb2 0x14401680230032 0x1f74011802b0fb2 0x1f8418983388047))) (q (q (w 0x1e143cd402b8f0a 0x168404582710626 0x1f743ea87d70fbe 0x8400c800d0fc2) (w 0x162451d402d8046 0x2ecc3cd8669033a 0x24541a887c100ca 0x1f743eb87df04de)) (q (w 0x24cc460870d0066 0x84006802d0502 0x11c010c0230032 0xa40d680528047) (w 0x1dc4fa81451882 0xa601084370032 0x53c0c982fb1881 0x3405281bf04c2)))) (q (q (q (w 0x14429e84370032 0x8c02880290042 0x161c10d80108047 0x8c006800f0faa) (w 0x302008c7df0042 0x27c0d081990446 0x9c002800300d6 0x3c3e98115005e)) (q (w 0x1dd411782b7030a 0x1f6c059874918be 0x1f54008800f0fa6 0xe00687e10032) (w 0x1f743ea802b0399 0xe0018011001a 0x15dc001875b02dd 0x1f742d080190fae))) (q (q (w 0x6da001c00d0fc2 0x16b40eb830b069a 0x25d410d81f50bb6 0x24cc460804704de) (w 0x3c3ed87750502 0x343eb87d50fc2 0x8600185870032 0x1fb4189801d047d)) (q (w 0x442bb86eb0faa 0x11c1378785001a 0xc00687d50042 0x167c6b08174803b) (w 0x113c14081f51182 0xc00e81570f36 0x3c3e980190fae 0xba2001c7df001a))))) (q (q (q (q (w 0x167c080892b0caa 0x162c17b82f103de 0xc9c14a85850386 0x215c3eb83a90166) (w 0x73400687dd0502 0x443e980030032 0x28417b401d801e 0x12dc63e4021822a)) (q (w 0x1fb428d84c7192e 0x3400e80238702 0x443e98003030a 0x26b41cf401d801e) (w 0x146c1938c3712e2 0x317c18e8141194e 0xc0c28019001a 0xa600780110fa6))) (q (q (w 0x6421b8021026d 0xc9c014801d000e 0x443e9800d0166 0x19ca010c003001e) (w 0x24154806902d2 0x310417881ef01e6 0x86c08281c31a76 0xa400e8185085e)) (q (w 0x1f4c05983270e92 0xa044608021001e 0xc00680110fbe 0xbd401382b48013) (w 0x140f38115005e 0x7600787d3030a 0x3401480230011 0x443e98003030a)))) (q (q (q (w 0x6840464003801e 0x7040708ade8013 0xad40018a730572 0xbc08a8027000a) (w 0x54004800f0fa6 0xf543ed800f0fa6 0x5e2002c7e10006 0x1ac03880e301b2)) (q (w 0xc640e08233031e 0x83c05f8b6d0242 0x640d080370d1e 0x3c3e982130fc2) (w 0x3d431940118006 0x2b6403f866f01e6 0x841c281588043 0x25ec2eb8cb514de))) (q (q (w 0x1f4c10980190fae 0xf543ed8011001e 0x1401d897d0006 0x940014005801a) (w 0xd3422280168023 0x93412b82c504c6 0x1f840c982ef0bbe 0x5e00a80090fb6)) (q (w 0x1f7400887db1082 0x3c3e987e10006 0x1418980190fae 0x7a008c00d0faa) (w 0x29bc44487db1082 0x1f840c982611972 0x14008801f8626 0x1600687d50006))))))) (q (q (q (q (q (w 0x1f8400180170fb9 0x643eb800f0fa6 0x1f6c42087d50626 0x140cd800d0346) (w 0xc002819b003e 0x52002c00d0faa 0x3c3e987db02c2 0xc1ea80118fc2)) (q (w 0x4e402a87da802f 0x5ec0d88767002a 0xbbc130834b0e86 0xc00b83130326) (w 0x1f5400787d30fc2 0xd3c2774017801a 0x177c00fc30b061e 0x1f841b583570576))) (q (q (w 0x1f5c3ed844d04da 0x1f5400c879b1766 0xc4c1b54021801a 0x5c01083d50047) (w 0x143cd87d50006 0x4640524017801a 0x8600787d30032 0x113401083150fb1)) (q (w 0x1f5c3f083d50fb6 0xc002879b0032 0x6fc0524021802e 0x1f5400c823b04c2) (w 0x3c3e98437001a 0x1f54010831300f6 0x5e0068017000a 0x64c1ab801f0575)))) (q (q (q (w 0x11343ed87e10bbe 0x1f5c00183d50fb6 0x5c13680191766 0x34002879b0faa) (w 0x143cd80170046 0x52002c00d0faa 0x6a409540098012 0x2600487db002f)) (q (w 0xa5408c83a101dd 0x6c409a81c30fb2 0x215c3ee87d701d2 0xaec130830f0502) (w 0x243cd82730d72 0x1f84001800f0fa6 0xc4c00885770dd6 0x343ea801905de))) (q (q (w 0x4600687d506a2 0xd4417789f30575 0x143e080110faa 0x46007800d0fa6) (w 0xa8412684451915 0x5c3ed85570a7e 0x9b4131879b0d26 0xaec451830b061e)) (q (w 0x1f8400189d105de 0x343eb87d506a2 0xd4417783130032 0x443ea80050f82) (w 0x10c62f4005801a 0x1f8400180090023 0x14007800d0fa6 0x2cc01e81408013))))) (q (q (q (q (w 0x7e0c28003001a 0x440018019017d 0x1f4c001801f0012 0x14003800f001a) (w 0xddc02485fe8013 0x8640428235068a 0x33c08686a90002 0xba438d88cb032a)) (q (w 0x3c00689d104b2 0x54273800b039a 0x3c3e987e10fb6 0x73400c87d70faa) (w 0x343ee8009000a 0x5c40a4001824a 0xc000800b87aa 0x6002800d0faa))) (q (q (w 0x2cc0a080250fd9 0x1400180010023 0x9842ae4001801a 0x64162823f0b3e) (w 0x15dc37580030faa 0x5600687e109ce 0x6410d801b026d 0xde400e8017800e)) (q (w 0x7343ea801505f6 0x317c3ed8749000e 0x79c2cb4007801a 0xdd4162859f002e) (w 0x1f4c3ea800706ee 0x7343ed84e7001e 0xc005800d0fc2 0x24002800d0faa)))) (q (q (q (w 0x3400280110002 0x7ec34940018006 0x170c2c282250262 0x215c31a85eb05f2) (w 0x15dc375822b0502 0x343ea803b12fa 0x1ebc3ee80190fae 0x3c3e980030866)) (q (w 0xbec09840058002 0xc31a85eb0026 0x143ed87dd0faa 0x4006803b12fa) (w 0x16141fb803e800b 0x1f7400c80078fae 0x1f72002c0050fb2 0x5d40284007800e))) (q (q (w 0x15aa004c0030b66 0x1e6c5d9844304da 0xc2e1813f148a 0x643eb800d0faa) (w 0x1600080050012 0x6400280070399 0x400c813e800f 0x317a001c003000e)) (w 0x14001800d00c2 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h55 h59 h79 h95 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z998 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2897⟩,⟨Z307,Z1212,Z2063,(R u63 Z3273 63)⟩,⟨Z512,Z1400,Z2252,Z3642⟩,⟨Z722,Z1630,(R (R Z2486 u111 111) u128 128),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1071 u81 81) u93 93) u117 117),(R u98 Z1944 98),Z2965⟩,⟨Z353,Z1231,(R u34 Z2125 34),Z3397⟩,⟨(R Z560 u79 79),Z1427,Z2271,Z3733⟩,⟨Z817,Z1746,Z2652,Z3906⟩⟩,⟨⟨Z194,Z1129,(R (R Z2010 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨Z402,(R u18 Z1303 18),Z2174,Z3515⟩,⟨Z601,(R u29 Z1464 29),Z2344,Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1790,Z2692,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z249,Z1182,Z2042,(R u126 (R u125 Z3211 125) 126)⟩,⟨(R u65 Z447 65),Z1355,Z2223,Z3591⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u126 Z1545 126),Z2446,Z3830⟩,⟨Z960,(R u98 Z1829 98),(R u126 Z2793 126),(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4105,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1008 82),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128)⟩,⟨Z329,Z1216,(R u57 (R u45 Z2070 45) 57),Z3319⟩,⟨Z528,Z1406,Z2256,Z3682⟩,⟨Z789,Z1646,Z2604,Z3880⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z1958,(R (R Z2991 u50 50) u62 62)⟩,⟨Z384,Z1235,(R u98 Z2145 98),Z3427⟩,⟨Z584,Z1432,(R u45 Z2285 45),Z3739⟩,⟨Z821,Z1763,Z2656,Z3914⟩⟩,⟨⟨(R u1 Z212 1),(R Z1153 u55 55),Z2016,Z3112⟩,⟨Z406,(R u82 Z1319 82),(R Z2193 u59 59),Z3540⟩,⟨Z612,(R (R u29 Z1473 29) u61 61),Z2370,Z3801⟩,⟨Z926,(R Z1795 u97 97),(R Z2699 u114 114),Z3952⟩⟩,⟨⟨Z275,Z1187,Z2046,(R u126 Z3221 126)⟩,⟨Z459,(R Z1367 u59 59),Z2230,Z3613⟩,⟨Z690,(R u63 Z1562 63),Z2456,Z3835⟩,⟨(R Z964 u81 81),(R u98 Z1839 98),(R (R Z2802 u114 114) u117 117),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4115,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R Z2911 u128 128)⟩,⟨Z336,Z1223,(R u57 (R u45 Z2083 45) 57),Z3327⟩,⟨Z541,Z1413,Z2261,Z3688⟩,⟨Z793,(R (R Z1656 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3884⟩⟩,⟨⟨Z175,(R u82 Z1103 82),(R Z1984 u55 55),(R u126 Z3010 126)⟩,⟨Z389,(R u57 (R u29 Z1254 29) 57),(R u98 Z2154 98),Z3458⟩,⟨Z593,Z1438,(R (R u45 Z2302 45) u61 61),Z3761⟩,⟨(R Z825 u79 79),(R Z1769 u33 33),(R Z2673 u50 50),Z3923⟩⟩,⟨⟨(R u65 Z227 65),Z1158,Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),Z2205,Z3572⟩,⟨Z616,(R u29 Z1503 29),(R Z2377 u109 109),Z3809⟩,⟨Z937,(R u34 Z1801 34),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z287,Z1192,Z2053,(R u63 Z3235 63)⟩,⟨Z486,(R (R Z1389 u95 95) u123 123),Z2236,Z3618⟩,⟨Z707,Z1606,Z2460,Z3847⟩,⟨(R u18 Z971 18),Z1852,Z2872,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1037 29),(R u98 Z1937 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨(R Z348 u79 79),Z1227,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3337⟩,⟨Z548,Z1423,Z2267,Z3721⟩,⟨Z797,(R u98 Z1735 98),(R (R Z2643 u113 113) u119 119),Z3896⟩⟩,⟨⟨Z187,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z3089⟩,⟨Z398,(R u18 Z1290 18),(R u98 Z2161 98),Z3495⟩,⟨Z597,Z1442,(R u45 Z2333 45),Z3784⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1779,Z2681,Z3931⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1177 u95 95) u119 119),Z2031,(R Z3123 u128 128)⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨(R u45 (R u29 Z628 29) 45),(R u126 Z1539 126),(R u63 (R u45 Z2394 45) 63),Z3823⟩,⟨Z948,(R u34 Z1813 34),(R u53 Z2756 53),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R Z295 u66 66),Z1200,Z2057,(R u63 Z3269 63)⟩,⟨Z504,(R (R Z1393 u95 95) u123 123),Z2242,Z3633⟩,⟨Z718,Z1623,Z2479,Z3860⟩,⟨(R u18 Z983 18),(R u45 Z1867 45),(R Z2881 u55 55),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z999 82),(R (R (R Z1904 u97 97) u109 109) u117 117),Z2898⟩,⟨Z310,Z1213,Z2064,(R u63 Z3274 63)⟩,⟨Z516,Z1401,Z2253,Z3644⟩,⟨Z723,Z1631,(R Z2487 u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1074 u81 81) u93 93) u117 117),(R u98 Z1948 98),(R u57 Z2968 57)⟩,⟨Z377,Z1232,(R u34 Z2128 34),Z3403⟩,⟨(R Z564 u79 79),Z1428,Z2273,Z3735⟩,⟨Z818,Z1751,Z2653,Z3907⟩⟩,⟨⟨(R u1 Z205 1),Z1130,Z2011,(R Z3095 u59 59)⟩,⟨Z403,(R u18 Z1306 18),Z2179,Z3536⟩,⟨Z606,(R (R u29 Z1469 29) u61 61),(R u126 Z2367 126),Z3792⟩,⟨Z917,Z1791,Z2693,Z3944⟩⟩,⟨⟨Z261,Z1184,Z2043,(R u126 (R u125 Z3212 125) 126)⟩,⟨(R u65 Z449 65),(R Z1363 u59 59),Z2224,Z3593⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u126 Z1546 126),Z2448,Z3831⟩,⟨Z961,(R u98 Z1836 98),(R u126 Z2794 126),Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128)⟩,⟨Z330,Z1217,(R u57 Z2074 57),Z3321⟩,⟨Z532,Z1407,Z2257,Z3683⟩,⟨Z790,Z1649,(R (R Z2615 u55 55) u59 59),Z3881⟩⟩,⟨⟨Z139,(R u18 Z1088 18),(R Z1979 u55 55),(R u126 Z3003 126)⟩,⟨Z385,(R u57 (R u29 Z1242 29) 57),(R u98 Z2148 98),Z3432⟩,⟨Z586,Z1433,(R (R u45 Z2297 45) u61 61),Z3741⟩,⟨Z822,Z1764,Z2664,Z3916⟩⟩,⟨⟨(R u65 Z221 65),(R Z1154 u55 55),Z2019,Z3113⟩,⟨(R u1 Z415 1),(R u82 Z1322 82),(R Z2195 u59 59),Z3542⟩,⟨Z613,Z1500,(R u126 Z2371 126),Z3803⟩,⟨Z934,(R Z1796 u97 97),(R u53 Z2707 53),Z3955⟩⟩,⟨⟨Z277,Z1188,Z2047,(R u126 Z3222 126)⟩,⟨Z460,Z1375,Z2232,Z3614⟩,⟨Z694,(R u63 (R u29 Z1566 29) 63),Z2457,Z3837⟩,⟨(R Z965 u81 81),(R u98 Z1840 98),Z2859,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z1929,(R u57 Z2920 57)⟩,⟨Z342,Z1224,Z2094,Z3328⟩,⟨Z542,Z1414,Z2262,Z3716⟩,⟨Z794,(R (R Z1657 u95 95) u128 128),Z2630,Z3885⟩⟩,⟨⟨Z176,(R u82 Z1107 82),Z1985,(R (R Z3015 u114 114) u121 121)⟩,⟨Z393,Z1264,(R u98 Z2157 98),Z3488⟩,⟨Z594,Z1439,Z2329,Z3762⟩,⟨(R Z827 u79 79),(R Z1770 u33 33),Z2678,Z3925⟩⟩,⟨⟨(R u65 Z231 65),Z1161,Z2027,(R (R Z3120 u123 123) u128 128)⟩,⟨Z429,(R u82 Z1329 82),Z2211,Z3574⟩,⟨Z617,(R u29 Z1506 29),(R u63 (R u45 Z2385 45) 63),Z3810⟩,⟨(R Z938 u17 17),(R u34 Z1802 34),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z288,Z1196,Z2054,(R u63 Z3236 63)⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),Z2239,Z3619⟩,⟨Z714,Z1617,Z2472,Z3849⟩,⟨(R u18 Z972 18),(R u45 Z1854 45),Z2877,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u53 (R u29 Z1038 29) 53),(R u98 Z1938 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨(R Z350 u79 79),Z1228,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3339⟩,⟨Z554,Z1424,Z2268,Z3722⟩,⟨Z814,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1115 82),(R Z2006 u111 111),Z3091⟩,⟨Z399,(R u18 Z1293 18),(R u98 Z2163 98),Z3496⟩,⟨Z598,Z1444,(R u45 Z2336 45),Z3786⟩,⟨(R u82 Z906 82),Z1780,Z2682,Z3934⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1179 u95 95) u119 119),Z2039,(R u126 (R u125 Z3208 125) 126)⟩,⟨(R u65 Z441 65),Z1337,(R Z2220 u123 123),Z3579⟩,⟨(R u45 (R u29 Z637 29) 45),Z1540,(R u63 (R u45 Z2396 45) 63),Z3826⟩,⟨Z950,(R u98 Z1826 98),(R u53 Z2757 53),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R Z296 u66 66),Z1202,Z2058,(R u63 Z3270 63)⟩,⟨(R Z507 u66 66),Z1394,Z2243,Z3635⟩,⟨Z719,Z1627,(R (R Z2482 u111 111) u128 128),Z3861⟩,⟨(R u18 Z985 18),(R u53 Z1868 53),(R Z2882 u55 55),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),Z1905,Z2901⟩,⟨Z316,Z1214,(R u45 Z2065 45),Z3317⟩,⟨Z521,Z1402,Z2254,Z3677⟩,⟨Z777,Z1643,(R u57 (R u53 Z2499 53) 57),Z3868⟩⟩,⟨⟨(R u65 Z128 65),Z1076,(R u98 Z1950 98),(R u57 Z2969 57)⟩,⟨Z378,Z1233,(R u34 Z2132 34),Z3417⟩,⟨Z565,Z1429,(R u45 Z2281 45),Z3737⟩,⟨Z819,Z1752,Z2654,Z3909⟩⟩,⟨⟨(R u1 Z207 1),Z1135,Z2013,(R Z3096 u59 59)⟩,⟨Z404,Z1311,Z2185,Z3538⟩,⟨Z608,(R (R u29 Z1470 29) u61 61),Z2368,Z3799⟩,⟨Z922,Z1792,(R Z2696 u114 114),Z3946⟩⟩,⟨⟨Z262,Z1185,Z2044,(R u126 (R u125 Z3213 125) 126)⟩,⟨(R u65 Z450 65),(R Z1364 u59 59),Z2228,Z3594⟩,⟨Z671,(R u63 (R u29 Z1557 29) 63),Z2450,Z3832⟩,⟨Z962,(R u98 Z1837 98),Z2795,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4110,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z332,Z1218,(R u57 (R u45 Z2076 45) 57),Z3323⟩,⟨(R Z533 u15 15),Z1410,Z2258,Z3684⟩,⟨Z791,(R (R Z1654 u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3882⟩⟩,⟨⟨Z158,(R u18 Z1089 18),(R Z1982 u55 55),(R u126 Z3004 126)⟩,⟨Z387,(R u57 Z1245 57),(R u98 Z2151 98),Z3437⟩,⟨Z588,Z1436,(R (R u45 Z2299 45) u61 61),Z3756⟩,⟨Z823,Z1765,Z2665,Z3918⟩⟩,⟨⟨(R u65 Z225 65),(R Z1155 u55 55),Z2020,Z3117⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R Z2196 u59 59),Z3543⟩,⟨Z614,(R u29 Z1501 29),(R u126 Z2374 126),Z3805⟩,⟨Z935,Z1799,(R u53 Z2719 53),Z3957⟩⟩,⟨⟨Z281,Z1190,Z2051,(R u126 Z3223 126)⟩,⟨Z471,Z1381,Z2233,Z3616⟩,⟨Z695,(R u63 (R u29 Z1568 29) 63),Z2458,Z3840⟩,⟨(R Z966 u81 81),(R u98 Z1841 98),Z2870,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u98 Z1932 98),(R u57 Z2922 57)⟩,⟨Z345,Z1225,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3333⟩,⟨Z546,Z1418,Z2265,Z3718⟩,⟨Z795,(R Z1658 u128 128),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3886⟩⟩,⟨⟨Z184,(R u82 Z1109 82),Z1991,Z3071⟩,⟨Z395,(R (R (R Z1286 u81 81) u93 93) u121 121),(R u98 Z2158 98),Z3489⟩,⟨Z595,Z1440,(R u45 Z2330 45),Z3763⟩,⟨(R Z828 u79 79),Z1777,Z2679,Z3928⟩⟩,⟨⟨(R u65 Z232 65),Z1167,Z2028,(R Z3121 u123 123)⟩,⟨(R u65 Z434 65),(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z618,(R u29 Z1508 29),(R u63 Z2388 63),Z3813⟩,⟨(R Z940 u17 17),(R u34 Z1803 34),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z293,Z1197,Z2055,(R u63 Z3246 63)⟩,⟨Z498,(R Z1391 u123 123),Z2240,Z3620⟩,⟨Z715,Z1618,Z2474,Z3854⟩,⟨(R u18 Z973 18),(R u53 (R u45 Z1860 45) 53),Z2878,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u53 (R u29 Z1043 29) 53),(R u98 Z1942 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨(R Z351 u79 79),Z1229,Z2117,Z3341⟩,⟨Z558,Z1425,Z2269,Z3724⟩,⟨Z815,(R u98 Z1739 98),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3900⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨Z400,(R u18 Z1299 18),Z2166,Z3498⟩,⟨Z599,(R u29 Z1452 29),(R u45 Z2338 45),Z3787⟩,⟨(R u82 Z907 82),Z1781,Z2690,Z3936⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1180 u95 95) u119 119),Z2040,(R u126 (R u125 Z3209 125) 126)⟩,⟨(R u65 Z443 65),Z1341,(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨(R u45 (R u29 Z638 29) 45),(R u126 Z1541 126),(R u63 Z2399 63),Z3828⟩,⟨Z951,(R u98 Z1827 98),Z2769,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z300,Z1210,Z2059,(R u63 Z3271 63)⟩,⟨(R Z509 u66 66),Z1395,Z2247,Z3639⟩,⟨Z720,Z1628,(R (R Z2484 u111 111) u128 128),Z3862⟩,⟨Z995,(R u53 (R u45 Z1872 45) 53),(R Z2883 u55 55),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4077,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),(R u34 Z1906 34),Z2904⟩,⟨(R Z322 u15 15),Z1215,(R u57 Z2067 57),Z3318⟩,⟨Z522,Z1404,Z2255,Z3680⟩,⟨Z788,Z1644,Z2594,Z3875⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),Z1955,(R u57 Z2975 57)⟩,⟨Z382,Z1234,(R u34 Z2134 34),Z3422⟩,⟨Z581,Z1430,(R u45 Z2283 45),Z3738⟩,⟨Z820,Z1754,Z2655,Z3912⟩⟩,⟨⟨(R u1 Z211 1),(R Z1151 u55 55),Z2015,Z3111⟩,⟨Z405,(R u82 Z1316 82),(R Z2191 u59 59),Z3539⟩,⟨Z610,(R (R u29 Z1471 29) u61 61),(R u126 Z2369 126),Z3800⟩,⟨Z924,(R Z1794 u97 97),(R Z2697 u114 114),Z3949⟩⟩,⟨⟨Z263,Z1186,Z2045,(R u126 Z3220 126)⟩,⟨(R u65 Z452 65),(R Z1366 u59 59),Z2229,Z3596⟩,⟨Z674,(R u63 Z1560 63),Z2453,Z3833⟩,⟨Z963,(R u98 Z1838 98),(R u126 Z2799 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4112,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128)⟩,⟨Z333,Z1222,(R u45 Z2077 45),Z3325⟩,⟨(R Z534 u15 15),Z1412,Z2259,Z3686⟩,⟨Z792,(R (R Z1655 u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3883⟩⟩,⟨⟨Z172,(R u18 Z1094 18),(R Z1983 u55 55),Z3007⟩,⟨Z388,(R u57 (R u29 Z1248 29) 57),(R u98 Z2152 98),Z3439⟩,⟨Z590,Z1437,(R (R u45 Z2300 45) u61 61),Z3758⟩,⟨(R Z824 u79 79),(R Z1768 u33 33),(R Z2671 u50 50),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),Z1156,Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),Z2200,Z3564⟩,⟨Z615,(R u29 Z1502 29),(R u126 Z2375 126),Z3806⟩,⟨Z936,(R u34 Z1800 34),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3959⟩⟩,⟨⟨Z282,Z1191,Z2052,(R (R u126 Z3229 126) u128 128)⟩,⟨(R Z483 u2 2),(R Z1388 u95 95),Z2235,Z3617⟩,⟨Z703,(R u63 Z1571 63),Z2459,Z3841⟩,⟨(R Z967 u81 81),Z1850,Z2871,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1025 29),(R u98 Z1936 98),(R u57 Z2932 57)⟩,⟨(R Z347 u79 79),Z1226,(R (R Z2112 u97 97) u109 109),Z3335⟩,⟨Z547,Z1421,Z2266,Z3719⟩,⟨Z796,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3895⟩⟩,⟨⟨Z185,(R u82 Z1113 82),Z1997,Z3086⟩,⟨Z397,Z1288,(R u98 Z2160 98),Z3493⟩,⟨Z596,Z1441,(R u45 Z2331 45),Z3764⟩,⟨Z829,Z1778,Z2680,Z3929⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),Z2030,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R Z2218 u111 111),Z3577⟩,⟨(R u29 Z624 29),Z1538,(R u63 Z2390 63),Z3817⟩,⟨(R Z941 u17 17),(R u34 Z1811 34),Z2753,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R Z294 u66 66),Z1199,Z2056,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z501,(R (R Z1392 u95 95) u123 123),Z2241,Z3632⟩,⟨Z716,Z1620,Z2476,Z3858⟩,⟨(R u18 Z981 18),(R u53 (R u45 Z1866 45) 53),(R Z2880 u55 55),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u98 Z1943 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨(R Z352 u79 79),Z1230,(R u34 Z2119 34),Z3385⟩,⟨(R Z559 u79 79),Z1426,Z2270,Z3726⟩,⟨Z816,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3903⟩⟩,⟨⟨(R Z191 u66 66),Z1126,(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨Z401,(R u18 Z1302 18),Z2170,Z3500⟩,⟨Z600,(R u29 Z1461 29),Z2342,Z3789⟩,⟨(R u82 Z910 82),Z1789,Z2691,Z3938⟩⟩,⟨⟨Z244,(R (R Z1181 u95 95) u119 119),Z2041,(R u126 (R u125 Z3210 125) 126)⟩,⟨(R u65 Z446 65),Z1343,(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u126 Z1542 126),Z2435,Z3829⟩,⟨Z952,(R u98 Z1828 98),(R (R Z2779 u50 50) u62 62),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z303,Z1211,Z2060,(R u63 Z3272 63)⟩,⟨(R Z510 u66 66),Z1399,Z2250,Z3641⟩,⟨Z721,Z1629,(R (R Z2485 u111 111) u128 128),Z3863⟩,⟨(R u82 Z997 82),Z1882,(R Z2884 u55 55),Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
