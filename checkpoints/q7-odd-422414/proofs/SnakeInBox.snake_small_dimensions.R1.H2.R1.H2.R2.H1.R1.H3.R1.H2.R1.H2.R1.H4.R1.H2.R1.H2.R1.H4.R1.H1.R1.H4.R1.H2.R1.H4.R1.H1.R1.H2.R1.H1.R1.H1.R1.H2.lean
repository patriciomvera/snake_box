import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 17314234374) (lf 133053390143546) (lf 17314234374) (lf 17314234374)) (lf 11289920813158069854226) (lf 133605361361107) (lf 1693419988130267224)) (node (lf 47832446984211) (lf 1531963) (lf 123709622509721) (lf 3359023)) (node (lf 123156108116120) (lf 47834058006599) (lf 123709890961617) (lf 3539297)) (node (lf 3288703019) (lf 15906611405) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 1663117) (lf 126458467762266) (lf 1663117) (lf 1663117)) (lf 12416622771) (lf 16443416787) (lf 208914994790460)) (node (lf 119307280490633) (lf 103366643761306) (lf 121510733439179) (lf 3211577)) (node (lf 56628540137479) (lf 5436416071) (lf 16242262243) (lf 3506539)) (node (lf 1433647) (lf 936862535504150670) (lf 1974385) (lf 128653061865496))) (node (node (lf 43431850270727) (lf 11437260579116744491030) (lf 12617996333166656897094) (lf 3326211)) (node (lf 14698373275) (lf 103916332548268) (lf 6510321741) (lf 3227973)) (node (lf 7046897705) (lf 1663051) (lf 1908841) (lf 3506547)) (node (lf 1450033) (lf 132505178595533) (lf 64329148555347) (lf 1490998))) (node (node (lf 7674638247921714299016) (lf 66524279136297) (lf 66526963769431) (lf 3244321)) (node (lf 1318945) (lf 4094107681) (lf 1008927826794610844) (lf 3424599)) (node (lf 58827831894059) (lf 1053962173398221003) (lf 136904835670185) (lf 3441021)) (node (lf 132503030849681) (lf 8265082710607389065360) (lf 8121131123) (lf 128654538260526)))) (node (node (node (node (lf 2617434119) (lf 123159127523406) (lf 2617434119) (lf 2617434119)) (lf 133603213615283) (lf 133055538430163) (lf 16712114409)) (node (lf 12215058583) (lf 32439015923739) (lf 123709622493337) (lf 3506479)) (node (lf 160532187676712) (lf 56630151012359) (lf 15101272273) (lf 3408231)) (node (lf 3288702989) (lf 1695823) (lf 7315742797) (lf 128652524994576))) (node (node (node (lf 1400987) (lf 136354072559706) (lf 1400987) (lf 1400987)) (lf 12685090997) (lf 16443482325) (lf 25636356158)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 120960977617050) (lf 3506491)) (node (lf 100617059377319) (lf 7047094345) (lf 1612345848116297798) (lf 3285391)) (node (lf 11142112670088899674126) (lf 1712209) (lf 1657386792527921200) (lf 1277980))) (node (node (lf 11745239183) (lf 100617327796375) (lf 119311441748167) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 516155) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 15637749927) (lf 1486246156383649867) (lf 66527500755017) (lf 3252619)) (node (lf 3288719377) (lf 114912858284177) (lf 1666395641519816754) (lf 1785946))) (node (node (lf 3422740499) (lf 3825541145) (lf 66526963769429) (lf 3195173)) (node (lf 2214830097) (lf 1441185969646010400) (lf 6376087639) (lf 3359067)) (node (lf 102816082665643) (lf 7315497035) (lf 1117024664621220008) (lf 3359103)) (node (lf 1080961229026328720) (lf 8855446076609772716176) (lf 8121131061) (lf 113261912113206)))) (node (node (node (node (lf 110511187435657) (lf 133054732320846) (lf 110511187435657) (lf 110511187435657)) (lf 133053390684339) (lf 6241820755) (lf 16712016089)) (node (lf 48932092846103) (lf 11584834533905444192282) (lf 9150593986187708924056) (lf 3277107)) (node (lf 12081004712) (lf 118211393167559) (lf 1859683) (lf 3539303)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 13429734148749316948012) (lf 1245208))) (node (node (node (lf 10537279629) (lf 136354475212896) (lf 10537279629) (lf 10537279629)) (lf 16443220149) (lf 1761367) (lf 16644964576)) (node (lf 50029725442067) (lf 4094124085) (lf 53332555817045) (lf 3408193)) (node (lf 100067236446375) (lf 15638012103) (lf 128108608643271) (lf 3457393)) (node (lf 97318524477583) (lf 62127843434569) (lf 16175177937) (lf 119857237147676))) (node (node (lf 113261375783055) (lf 101167352037526) (lf 118761685926086) (lf 3244303)) (node (lf 121508719730837) (lf 4228341807) (lf 121510733455517) (lf 3440975)) (node (lf 12416524425) (lf 13893214411) (lf 13282160193960348811304) (lf 3449251)) (node (lf 7583703085) (lf 132506252353741) (lf 134706483585203) (lf 1966192))) (node (node (lf 99516339658901) (lf 101717107974297) (lf 53332287234073) (lf 3326245)) (node (lf 53328528744465) (lf 630857) (lf 53332555800609) (lf 3244381)) (node (lf 129205167038635) (lf 7315628109) (lf 1630362445917274154) (lf 3473791)) (node (lf 32439284441139) (lf 63228026200147) (lf 134706483601589) (lf 136351656640566)))) (node (node (node (node (lf 109962438312073) (lf 131955757547606) (lf 109962438312073) (lf 109962438312073)) (lf 4094107701) (lf 5973385237) (lf 7852630077)) (node (lf 119307280507029) (lf 102816351084699) (lf 12765570287955625001034) (lf 3424567)) (node (lf 56628540153895) (lf 117661570236615) (lf 194621209395299) (lf 3359083)) (node (lf 12684992653) (lf 114912858300615) (lf 131957302051020) (lf 117657945423896))) (node (node (node (lf 13758603405) (lf 131957099724906) (lf 13758603405) (lf 13758603405)) (lf 31339772796951) (lf 52232775720983) (lf 3227907)) (node (lf 1270064574820999186) (lf 499757) (lf 6241869909) (lf 3522881)) (node (lf 3825541159) (lf 14027399305) (lf 127558852821158) (lf 3359091)) (node (lf 792729753094504590) (lf 62128917192781) (lf 132506789224625) (lf 131951865233436))) (node (node (lf 97317584773263) (lf 66524279136309) (lf 1777753) (lf 3277083)) (node (lf 8117414157133615939732) (lf 4228358177) (lf 1008927827197329612) (lf 3162451)) (node (lf 1400875) (lf 129207314800843) (lf 132506789404873) (lf 3219847)) (node (lf 97318524526737) (lf 123709085524113) (lf 134156727763122) (lf 102266258800686))) (node (node (lf 1237015) (lf 136901614297241) (lf 136903762043093) (lf 3162411)) (node (lf 88521223381137) (lf 1745097) (lf 12986944728738600517664) (lf 3440993)) (node (lf 15772016811) (lf 15906480331) (lf 129758144512170) (lf 1179664)) (node (lf 63225878470707) (lf 12470512451469814947858) (lf 66528306077785) (lf 123157785346106))))) (node (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 11289920815357093109778) (lf 133605361377491) (lf 1693419988130267192)) (node (lf 47832446984199) (lf 33539064487979) (lf 136903762043081) (lf 3408175)) (node (lf 123156108116112) (lf 56630151028807) (lf 15101305049) (lf 3309923)) (node (lf 4094009387) (lf 14832738445) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 1269903) (lf 128657491050586) (lf 1269903) (lf 1269903)) (lf 12685058227) (lf 14295916693) (lf 208914994659388)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 121510733439131) (lf 3359035)) (node (lf 10846928735012546469894) (lf 5973286983) (lf 1892455) (lf 3539307)) (node (lf 26941189349415) (lf 114363102478478) (lf 62129722695729) (lf 131951596797976))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 12617996333166656897046) (lf 3350935)) (node (lf 119859250954395) (lf 103916332548252) (lf 6510321693) (lf 3293509)) (node (lf 11879653543) (lf 50033081294923) (lf 66528037642343) (lf 3539315)) (node (lf 3288719405) (lf 114912858316945) (lf 64329148555315) (lf 1523770))) (node (node (lf 7674638256168252850316) (lf 66524279136281) (lf 53332287348761) (lf 3293473)) (node (lf 18143888220177) (lf 4094042145) (lf 6510338139) (lf 3490135)) (node (lf 1342104577880981547) (lf 1679437) (lf 1117024664621465800) (lf 3473789)) (node (lf 132503030833297) (lf 8855378520966094717072) (lf 7852679253) (lf 131953073193006)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 133603213631667) (lf 133055538446547) (lf 16712114393)) (node (lf 14362542231) (lf 11584834534455804051498) (lf 136903762026649) (lf 3522863)) (node (lf 1417385) (lf 56630687883271) (lf 15101272225) (lf 3424615)) (node (lf 7315267629) (lf 44535523139655) (lf 7315742765) (lf 131951059927056))) (node (node (node (lf 1663131) (lf 126458870415456) (lf 1663131) (lf 1663131)) (lf 12416622741) (lf 14832803989) (lf 2040049)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 120960977551514) (lf 3522875)) (node (lf 127005338443943) (lf 7047159881) (lf 1612345848116297766) (lf 3375473)) (node (lf 11142112670088899641358) (lf 53331750412365) (lf 1657386792527724592) (lf 100066027552796))) (node (node (lf 13892722831) (lf 101167352135846) (lf 119311441748119) (lf 3514795)) (node (lf 121506840682651) (lf 516151) (lf 123709890978005) (lf 3342667)) (node (lf 12416589993) (lf 1486246157188956235) (lf 66527500754985) (lf 3375481)) (node (lf 7583703087) (lf 132506252353743) (lf 1666395641519685682) (lf 1835104))) (node (node (lf 5570224147) (lf 8120639529) (lf 53332287332377) (lf 3227941)) (node (lf 53328528777233) (lf 1441185969645944864) (lf 6376087631) (lf 3391835)) (node (lf 11745468587) (lf 6241787981) (lf 1925227) (lf 3383707)) (node (lf 1080961229026295952) (lf 1728595) (lf 13724918087124272185396) (lf 119858981978166)))) (node (node (node (node (lf 110512261243017) (lf 136353267253326) (lf 110512261243017) (lf 110512261243017)) (lf 3825639475) (lf 7852433491) (lf 16712016057)) (node (lf 48932092911641) (lf 103916399648939) (lf 1794139) (lf 3309875)) (node (lf 1368103) (lf 127007486189767) (lf 63229100089443) (lf 3211625)) (node (lf 15906218155) (lf 12322848423588720623630) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 11611021453) (lf 128658296356966) (lf 11611021453) (lf 11611021453)) (lf 9002857885867424759956) (lf 52232775721043) (lf 3162371)) (node (lf 50031738724379) (lf 4094124077) (lf 53332555817037) (lf 3440961)) (node (lf 126455515512999) (lf 13490512009) (lf 128108608413863) (lf 3482023)) (node (lf 96218744414351) (lf 62128917192783) (lf 16175177905) (lf 123155772080156))) (node (node (lf 1187857) (lf 100617260679318) (lf 118761685926038) (lf 3490065)) (node (lf 121508719730829) (lf 4228309039) (lf 121510733389981) (lf 3457359)) (node (lf 15637881001) (lf 129207314784459) (lf 13282196222757367775272) (lf 3473785)) (node (lf 7583703081) (lf 123709085556881) (lf 133605898215603) (lf 1982578))) (node (node (lf 117108525703317) (lf 136901614297269) (lf 66526963769369) (lf 3162407)) (node (lf 6509830169) (lf 696397) (lf 53332555735073) (lf 3318163)) (node (lf 15772000427) (lf 6241755149) (lf 1630361895557480490) (lf 3506559)) (node (lf 63225610018867) (lf 63228026216531) (lf 134706416484532) (lf 113262180548666)))) (node (node (node (node (lf 1171597) (lf 133055269191766) (lf 1171597) (lf 1171597)) (lf 3825639445) (lf 7852499029) (lf 7852499005)) (node (lf 88520954929289) (lf 846779546229620890) (lf 12765570287955625000986) (lf 3473719)) (node (lf 30239724199943) (lf 126457663258823) (lf 133606435250403) (lf 3391851)) (node (lf 15906349229) (lf 114912858267791) (lf 131957302050988) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 11437260579666835947558) (lf 52232641470535) (lf 3260675)) (node (lf 12550643867) (lf 499741) (lf 6241869901) (lf 3547567)) (node (lf 7046766631) (lf 15638143177) (lf 1044962122311188646) (lf 3391859)) (node (lf 96768768688270) (lf 62128917192777) (lf 16174948529) (lf 133051376877596))) (node (node (lf 114910844559497) (lf 3825655849) (lf 53332287348821) (lf 3293467)) (node (lf 8117414157133615939724) (lf 4228325425) (lf 1008927827197329564) (lf 3293523)) (node (lf 32438747504683) (lf 14698537163) (lf 132506789404841) (lf 3375485)) (node (lf 132503030849709) (lf 132505178546321) (lf 1099011914909499570) (lf 117659421818926))) (node (node (lf 30238247673875) (lf 136901614280857) (lf 119311441764505) (lf 3244331)) (node (lf 123705863938201) (lf 1745101) (lf 12986944728738600452128) (lf 3473761)) (node (lf 15772115115) (lf 14832771277) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 63225610002451) (lf 12470512453668838203410) (lf 66528306077753) (lf 126456320278586))))) (node (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 102816619602099) (lf 119861130461395) (lf 1693419988130136120)) (node (lf 10256632912558071889926) (lf 33539064487963) (lf 119311441666201) (lf 3440943)) (node (lf 123156108083344) (lf 56629748359175) (lf 15101305041) (lf 3342691)) (node (lf 7315234859) (lf 15906480269) (lf 7584194667) (lf 123154966773776))) (node (node (node (lf 1400975) (lf 131956025983066) (lf 1400975) (lf 1400975)) (lf 12148170901) (lf 14832836821) (lf 208914457788476)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 120960977617098) (lf 3391803)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 57731273482279) (lf 3244397)) (node (lf 26941189349391) (lf 114363102445710) (lf 62129722499121) (lf 133051108442136))) (node (node (lf 43433863536647) (lf 101717107957911) (lf 12617996333166656798742) (lf 3416479)) (node (lf 1286173) (lf 103916332482716) (lf 6241820701) (lf 3342661)) (node (lf 12416524455) (lf 58829979623499) (lf 62129454243913) (lf 3309941)) (node (lf 3288719401) (lf 123709085573321) (lf 63228563054643) (lf 1687630))) (node (node (lf 7674638256168252833928) (lf 3825639449) (lf 66526426882121) (lf 3326241)) (node (lf 2214830105) (lf 3825606689) (lf 6510338135) (lf 3539287)) (node (lf 1342130966160048171) (lf 5436448843) (lf 1080992019110232232) (lf 3506557)) (node (lf 132503030800529) (lf 8855446076609906966672) (lf 7852679221) (lf 133052584837166)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 102266796671155) (lf 1744981) (lf 16712114361)) (node (lf 14362787991) (lf 11584834534455804051482) (lf 123709622395033) (lf 3211569)) (node (lf 1482921) (lf 12027664488512367419398) (lf 15101206689) (lf 3457383)) (node (lf 7315365933) (lf 44535523106831) (lf 7584194637) (lf 133050571571216))) (node (node (node (lf 1663147) (lf 128657893703776) (lf 1663147) (lf 1663147)) (lf 16443187381) (lf 16443416725) (lf 2040033)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 120410617757850) (lf 3350935)) (node (lf 127005875314855) (lf 14027399367) (lf 1612345848116068390) (lf 3408241)) (node (lf 11142112669538808283150) (lf 62127843434573) (lf 1657386792259289136) (lf 102265050841116))) (node (node (lf 113811198713999) (lf 101167352135830) (lf 119311441649815) (lf 3547567)) (node (lf 121508719730843) (lf 516143) (lf 123709890977997) (lf 3359055)) (node (lf 11879653513) (lf 120410416455883) (lf 66528037642313) (lf 3408249)) (node (lf 62125695688721) (lf 123709085573265) (lf 1666395090623021106) (lf 1884262))) (node (node (lf 3422773267) (lf 8120639513) (lf 66526426865689) (lf 3260709)) (node (lf 6509830173) (lf 1441185969377509408) (lf 6376054863) (lf 3473755)) (node (lf 129204361732267) (lf 7315529805) (lf 1630362445917470794) (lf 3408255)) (node (lf 1080961228892078224) (lf 50033618231379) (lf 136905641320661) (lf 123157516910646)))) (node (node (node (node (lf 109961364504713) (lf 123159664394326) (lf 109961364504713) (lf 109961364504713)) (lf 4094074931) (lf 6241853525) (lf 1121530463204868280)) (node (lf 48932092846089) (lf 103916399648923) (lf 51133398278171) (lf 3359031)) (node (lf 30239724216359) (lf 127008023060679) (lf 194620672491619) (lf 3309929)) (node (lf 12685025453) (lf 12322848423588720590862) (lf 132507057873069) (lf 102264782405656))) (node (node (node (lf 13758505101) (lf 131956831289446) (lf 13758505101) (lf 13758505101)) (lf 1499191) (lf 48934106587159) (lf 3187075)) (node (lf 50031738707987) (lf 4094124061) (lf 6510321755) (lf 3473729)) (node (lf 126456052383911) (lf 14564335817) (lf 127008828350631) (lf 3506545)) (node (lf 792729753094504590) (lf 53331750412305) (lf 132507057660081) (lf 126454307012636))) (node (node (lf 82209907429036952849055752) (lf 1515577) (lf 118761685827734) (lf 3211543)) (node (lf 6936696433977169445004) (lf 4228358201) (lf 123709890928797) (lf 3490127)) (node (lf 15637749897) (lf 14698520779) (lf 13282196226605859799080) (lf 3539321)) (node (lf 7583703057) (lf 132505178579089) (lf 134156727894226) (lf 2031736))) (node (node (lf 116560313385109) (lf 101717107875993) (lf 103972048106303450790821912) (lf 3211559)) (node (lf 6509830161) (lf 178126521466952) (lf 53332287299617) (lf 3375457)) (node (lf 12550791339) (lf 14027432139) (lf 129207851638955) (lf 3539327)) (node (lf 63225878454323) (lf 50033618214931) (lf 136355885252788) (lf 117660227125306)))) (node (node (node (node (lf 1269901) (lf 136353804124246) (lf 1269901) (lf 1269901)) (lf 7852204085) (lf 14564368595) (lf 7315628093)) (node (lf 101715094462601) (lf 103366643826858) (lf 12765570287955624935450) (lf 3506487)) (node (lf 56628540203047) (lf 126458200129735) (lf 15705358563) (lf 3441003)) (node (lf 15906218125) (lf 113813078204559) (lf 130307833036972) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 11437260579666835947542) (lf 52232641470487) (lf 3285391)) (node (lf 14698127515) (lf 103916399665309) (lf 6241869853) (lf 3178821)) (node (lf 3825606697) (lf 15638012041) (lf 127558852591782) (lf 3424627)) (node (lf 96768768655502) (lf 62128917192721) (lf 1085497268139327664) (lf 136349911810076))) (node (node (lf 6493974569610265067656) (lf 3825655833) (lf 66526426882133) (lf 3490077)) (node (lf 8117414155484147122316) (lf 4228259873) (lf 1008927827197264028) (lf 3342675)) (node (lf 58827026571307) (lf 15772278987) (lf 136904835915977) (lf 3391869)) (node (lf 97318524493969) (lf 132506252353681) (lf 133605831098546) (lf 119858445107246))) (node (node (lf 30238247673863) (lf 136901614182553) (lf 123709622509769) (lf 3309867)) (node (lf 123705863938193) (lf 14228750536) (lf 12986944728738332016672) (lf 3490145)) (node (lf 1053944579064430763) (lf 15906513101) (lf 129758144315562) (lf 100065222246416)) (node (lf 63225878437907) (lf 120410953392339) (lf 66528305946681) (lf 128655343566906))))) (node (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 133602945179827) (lf 133055269994707) (lf 1693419987324829752)) (node (lf 118209782161559) (lf 33539064422427) (lf 136903762043033) (lf 3457327)) (node (lf 434217) (lf 56630687948871) (lf 15101304993) (lf 3359079)) (node (lf 4094042157) (lf 8707854109071898132620) (lf 62129722712109) (lf 126453501706256))) (node (node (node (lf 1663119) (lf 133055537627226) (lf 1663119) (lf 1663119)) (lf 16443154611) (lf 16443449557) (lf 778303)) (node (lf 7969822190145161576596) (lf 1548349) (lf 990912328639266970) (lf 3473723)) (node (lf 10847144912192706764806) (lf 5973352521) (lf 57731273252903) (lf 3309933)) (node (lf 11142112670088899674150) (lf 113813011087502) (lf 1657386792527921232) (lf 136349643374616))) (node (node (lf 1216014781417381894) (lf 101717107859607) (lf 12617996332616565440534) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 103915929829532) (lf 6241755165) (lf 3162439)) (node (lf 11342766217) (lf 58829979639883) (lf 62129454243881) (lf 3342709)) (node (lf 62125695688745) (lf 132505178595529) (lf 1666395641519816786) (lf 1753174))) (node (node (lf 1812127763) (lf 8120639541) (lf 66526426882073) (lf 3178789)) (node (lf 53328528777241) (lf 1441185969646010416) (lf 6510338127) (lf 3211609)) (node (lf 1342130966965354539) (lf 6241755211) (lf 1117020816129196200) (lf 3539325)) (node (lf 1080961229026328744) (lf 8855446076609906933904) (lf 8121131093) (lf 102266795671606)))) (node (node (node (node (lf 92919001391241) (lf 131955220676686) (lf 92919001391241) (lf 92919001391241)) (lf 133053122248883) (lf 5973385299) (lf 136905641107641)) (node (lf 1253401) (lf 11584834534455803985946) (lf 136903761928345) (lf 3162419)) (node (lf 1482925) (lf 12027736546106405347334) (lf 1013430876934635680) (lf 3506535)) (node (lf 11879686315) (lf 43435743043599) (lf 7584194605) (lf 136349106503696))) (node (node (node (lf 909820593553129612) (lf 131956428636256) (lf 909820593553129612) (lf 909820593553129612)) (lf 12685058197) (lf 9003002018649834406036) (lf 1974497)) (node (lf 1269787) (lf 499771) (lf 1810525) (lf 3375425)) (node (lf 127005875364007) (lf 14564270279) (lf 1612345298024710182) (lf 3441009)) (node (lf 97318524510375) (lf 53331750412361) (lf 16175177961) (lf 113260167282716))) (node (node (lf 13892968591) (lf 828762948696850582) (lf 118211661586583) (lf 3383707)) (node (lf 121508719763613) (lf 4228341815) (lf 123709890977949) (lf 3408207)) (node (lf 15637815465) (lf 129206509478091) (lf 66528037642281) (lf 3424633)) (node (lf 3288702993) (lf 132505178595473) (lf 134706483716275) (lf 1917034))) (node (node (lf 5570256915) (lf 94300641405253634983526424) (lf 66526963769417) (lf 3309861)) (node (lf 2214797329) (lf 1441184869865881632) (lf 1843297) (lf 3490139)) (node (lf 12550774955) (lf 5436448781) (lf 1630362445917470762) (lf 3441023)) (node (lf 1466419) (lf 63227757764691) (lf 136905641320629) (lf 128655075131446)))) (node (node (node (node (lf 109962438246537) (lf 126458199326806) (lf 109962438246537) (lf 109962438246537)) (lf 7852171315) (lf 7852466261) (lf 7852630109)) (node (lf 84122774184073) (lf 103916399583387) (lf 50033349713947) (lf 3408183)) (node (lf 56628003282983) (lf 127008023109831) (lf 194621209362531) (lf 3342697)) (node (lf 15906250925) (lf 12322848423038629232654) (lf 132507057627309) (lf 113259898847256))) (node (node (node (lf 11611119757) (lf 133056342933606) (lf 11611119757) (lf 11611119757)) (lf 31339772796967) (lf 52232775721031) (lf 3195139)) (node (lf 1270046982634954770) (lf 499765) (lf 53332555816989) (lf 3506497)) (node (lf 3288670247) (lf 15638077641) (lf 127558852821190) (lf 3539313)) (node (lf 96768768688294) (lf 62127843434513) (lf 16175145169) (lf 128653330300956))) (node (node (lf 88520417992841) (lf 3825655861) (lf 118211594469526) (lf 3244315)) (node (lf 8117288054694580748428) (lf 4228358193) (lf 123709890863261) (lf 3539279)) (node (lf 8560118009301034123400) (lf 15772262603) (lf 136905372803303) (lf 3187075)) (node (lf 91882494582086001678942224) (lf 132506252353737) (lf 134156727894194) (lf 100067235512366))) (node (node (lf 116560313417877) (lf 136901614297257) (lf 123709622509781) (lf 3309863)) (node (lf 10625756950164750401552) (lf 1679561) (lf 12986944728738600517712) (lf 3408225)) (node (lf 129205167055019) (lf 14832738507) (lf 129758144512202) (lf 85771570872336)) (node (lf 32439284424723) (lf 63227757748243) (lf 2039929) (lf 119859250413626)))) (node (node (node (node (lf 1400973) (lf 123159932829786) (lf 1400973) (lf 1400973)) (lf 7852236853) (lf 14832804051) (lf 208914994790492)) (node (lf 119307280507017) (lf 103366643826842) (lf 12765570287405265141786) (lf 3522871)) (node (lf 56628003266567) (lf 1646665) (lf 16242229475) (lf 3457387)) (node (lf 8707709976289488486540) (lf 114363102478534) (lf 131957301805228) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 11437260579666835849238) (lf 47834326425623) (lf 3293443)) (node (lf 120409073885339) (lf 103916399599773) (lf 6510321749) (lf 3195205)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 127008761233574) (lf 3473779)) (node (lf 96218677297294) (lf 123709085573325) (lf 1990771) (lf 1425454))) (node (node (lf 7674566190327676371080) (lf 8120639543) (lf 53332287348809) (lf 3178785)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 995415378645057692) (lf 3359063)) (node (lf 58827831877675) (lf 15772377291) (lf 136904835915945) (lf 3416479)) (node (lf 132503030849705) (lf 8855446076609906966728) (lf 2007157) (lf 126455514972206))) (node (node (lf 47832447000599) (lf 1116994424494424216) (lf 136904298930391) (lf 3326251)) (node (lf 123705863905425) (lf 1630279) (lf 12986944727638820388896) (lf 3514795)) (node (lf 1417261) (lf 14027432077) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 11289668611578937106450) (lf 133605092925651) (lf 66527500640313) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dea420c40308a1 0xe423bdc1d50396 0x114a421c3b309ce 0xbf2422c24d0ba2) (w 0xcb41d14847866a 0x1dec2d64849874e 0x21363b587069097 0x1aba342c7510d09)) (q (w 0xf0c1d1484f8ed6 0x193435c4851809a 0x214e23987908d73 0x2bc14f48558faa) (w 0x21663a8874e90af 0x1d44397485b8d66 0x754176485d8e9e 0x218628d853690bf))) (q (q (w 0x1a02431c48505f9 0xb2c3eb48658ed6 0x1d4437c47d7859a 0x150c300474f8e9e) (w 0x193c3b4862890cf 0x1d2a435c74b10d3 0x1dac37a486d8ed6 0x1bd43b5876890df)) (q (w 0x21ce27e88718c52 0x14a443ac84d0e95 0x1a8a43bc54310ce 0xef43bc48798ed6) (w 0x1bcc337487b8fa2 0xbd443ec1090d86 0x2206324870c90ff 0x21ac43348838a5e)))) (q (q (q (w 0x1a064278680910b 0x1292436c86d0d29 0xcdc2b4488786b2 0x222e0a485689113) (w 0x22361d28375108d 0x1da4447c76b0e55 0xf0c1e482fc9123 0x22561c382fc9127)) (q (w 0xc7244bc35105f9 0x194a44cc3a71092 0x5dc0df46538dfe 0x227608e81a69137) (w 0xa7244fc8650e55 0x72c17648a18416 0x22963b986289147 0x1f0a435c86b0c09))) (q (q (w 0xe9a453c7bf02ee 0x8c255488d911a 0x212a454c35b074e 0x138c3e4484b8a86) (w 0x5840d448ab8f96 0x22be3df87c3115b 0x1f6616682c90fb1 0xe92458c5ff0b59)) (q (w 0x1d5c34748b3879a 0x42410086670d1f 0x22de12f823a916b 0x17d245cc2af05cd) (w 0xac4310422d845a 0x153c2d448bb8bd2 0xcd422a48bd838e 0x223c38348bf865a))))) (q (q (q (q (w 0x181c42e85a88e0f 0xbf2460c5850a86 0x230e196831b0782 0x16540dd80270af9) (w 0x215a462c16d03b6 0x1d243604857854e 0x132626482f50de2 0x1bda378c12f0a71)) (q (w 0x1d6a463c75d0ebe 0xb2417548c98c9e 0x233637f86fc9197 0x234627d88cf8d6e) (w 0x1b52369c7330da5 0x1a2634486d58dfe 0x1ac2323c6470d31 0x1f22469c75d0ebe))) (q (q (w 0x1dac37448d589d2 0x1aa246cc6f511af 0x1d7c35246a98c96 0x1aa635486ee91b7) (w 0xbf246ec8d70eb5 0xc5c1cf48df878a 0x237e26688de91c3 0x218a3b7c76f0c51)) (q (w 0x1924343486388f6 0x2396432875a91c7 0x1f1a473c3bf05f9 0x1a52474c7c509da) (w 0x216c30246958ed6 0x23ae34a86ae90b7 0x7bc14648ed847e 0x1a76325869c91df)))) (q (q (q (w 0x1b7a370c7510dc1 0x193439b46df8ed6 0x1ccc3b848f18b5a 0x6ac343c6290d0e) (w 0x23d6326868a91e7 0x94a47bc16b0375 0x1b7c37a48f9825e 0x23f63af875c91f7)) (q (w 0x23fe3f6825f1061 0x42435087590cd1 0x192c37e84fa8d43 0x80c31e86908c97) (w 0x1af417a463d8cda 0x42432186708cdb 0xbd410d887c8c87 0x19c602781be8437))) (q (q (w 0x8c0df469182ea 0x5a4150829d0486 0x240616587c090fb 0xa72481c4e50f95) (w 0x1bd2482c29f0052 0xbaa483c1ab10ca 0x5dc2be4909919e 0x243628d85789217)) (q (w 0x1bd4487c76b0d99 0x1baa489c3951223 0x13c1d246eb8ebe 0x1a163428698922b) (w 0x8bc21580d100ed 0x245e013839e8d33 0x23543e34919874a 0x246e1ad84a491ab)))))) (q (q (q (q (q (w 0x6fa48ec12f0a79 0xc74016891f825e 0x248602783a50746 0x248e41b83f31041) (w 0x1da2492c20b0f85 0x249e31482eb109e 0x1a443e149298576 0x24ae16687be8d23)) (q (w 0x9ba496c5430a59 0x240c3e3426f8d42 0x240e28987ce8d43 0x89403b492f8fa6) (w 0x13c0ba81ba9263 0xf042cb85bc9267 0x1dce37f87728b2f 0x1cc249ac2050539))) (q (q (w 0x15f429049378c92 0x12f440f49398056 0x66c2be493b8f66 0xdf42cf493d8322) (w 0xbe417d83e8927f 0x250e3b587189283 0x58414749458e96 0x7241764947856a)) (q (w 0x252e107829c9293 0x1cf24a6c89f0b51 0x9402e473d8ea2 0x223c38c494f803e) (w 0x1dae3b5873892a3 0x213c38c49538d5e 0x213e46982e88e33 0x250c3ad49558c46)))) (q (q (q (w 0x1caa4acc56d12af 0xff417e495b8ed6 0x1cec3af869692bb 0x2326464873892bf) (w 0xa7a4b0c74b0c0d 0x1d324b1c2210452 0x2596301861f11fa 0x18ca4b3c14b0221)) (q (w 0x433389698eae 0x25b60ae896b8212 0xa7a4b7c5e10fa9 0x1d7c39d4971854e) (w 0x25d63b5874a92e7 0x257c11e49778b92 0x8f24afc6270b92 0x1d2c34b86050872))) (q (q (w 0x1ce439d864f0c8a 0x21b430246978c4e 0x172c21e8433047a 0x6b221ec6270d2e) (w 0x44c297469782c2 0x1cec3af87088e73 0x6a434082ea8e13 0x18d431980008e77)) (q (w 0x18d647e872c8c67 0x1a0a436c5e10b95 0x25ee35289798ebe 0x1e9a4bec41f09c1) (w 0x1efa4bfc25d04be 0x16143e84981837e 0x26161e382fc9307 0x188a326c64d0d55))))) (q (q (q (q (w 0x14ba355c4c3056a 0x21e43ad4987823a 0x1a6a4c5c28d1313 0xac2c0498d8c92) (w 0xe9a4c8c029131f 0x9c2c0499386b2 0x178421e4995804a 0x26662a18606932f)) (q (w 0x1ad2366c88f0d99 0x139c3e2488f8c92 0x22ac1ac899b8f96 0x1cc64478730933b) (w 0xef42d6488f85da 0xba4475823c933f 0x26862a0833e91d7 0x1a9c399c7330e3d))) (q (q (w 0x6440ca81ba9347 0x269e0a181ba934b 0x15c2386c98d0e19 0x268c147498d82c2) (w 0x1d7c38d49a38ae2 0x26ae326828a9353 0x1c6a44fc89f0351 0x1d5c36c471b92f2)) (q (w 0x1b224bcc6bd0db3 0x132c46f46c98eae 0x217e313885e91bf 0x1f8e3f181c90f15) (w 0x1f8a4d6c1a10396 0x161431247e38ef6 0xc4423b82fc935f 0x11524d8c45708a6)))) (q (q (q (w 0x12b24d9c47d0622 0x16142d549b58806 0x1c2e3a8870a936f 0xe9a3a8c94d0355) (w 0xc4417e494d862e 0x26ee26682fc9373 0x114c4dec42505f9 0xe7a4dfc37b117e)) (q (w 0x43c0f649c18622 0x11dc23e82fc9387 0x8fc34281a6938b 0x271e0f782528d0b) (w 0xbf24e4c10b04fd 0x14942b749cb883e 0x1a0c38f85a9034e 0x193c32286490e56))) (q (q (w 0xa3c35186a50d4e 0x58431382b50b0a 0x191626589ba8a4b 0x7a2324c4670c09) (w 0x11420f4c1eb0216 0x1a5439541eb8732 0x14b4386823e8d47 0x1a9e4ac86248d4b)) (q (w 0x239a386c7330ae1 0x2394312471f878a 0x189c0b085850352 0x239e47181a891cb) (w 0x4ca345c8f10d15 0x256612688f1828a 0x1d6c31249bb84a6 0x25a435e464f8c9e))))))) (q (q (q (q (q (q (w 0x25aa35ec2f50002 0x17d24b4c1f103ee 0xf5c17e49cd8462 0x274628885d6939f) (w 0xa924e9c20b04a5 0xcbc18c49d58416 0x242648484f893af 0x136e26d82fb09b9)) (q (w 0x1cd226ec3bd09f9 0x10a42ea49d98dfe 0x27761ac839e93b7 0x18231ec63d0211) (w 0x1f8a4efc37b0706 0x17724f0c1c10376 0x14d428f49e38416 0x279e2f0886a93cb))) (q (q (w 0x1db2438c87109f1 0x18a424c89e98dd6 0x27b627184b513d7 0x14f24f7c3430d79) (w 0x12924f8c337065a 0xba24f9c4a90056 0xe042ce485b90b6 0x15cc14485cc8b3b)) (q (w 0x193e32786e893eb 0x113421746e98932 0x16142b649f7889e 0x111447d84fc93f3) (w 0xfd41f686bc93f7 0x123424482fc87db 0x12261e889ce87eb 0x123611382310539)))) (q (q (q (w 0x1924e7c37b0955 0xc5c22b49fd8032 0x280625a849c93ff 0xe8a4d3c9a7037d) (w 0x13e2501c02b0046 0x1bf2502c49b11b2 0x74c2d446fd93b2 0x281e10585d693b3)) (q (w 0x28262a283bb0b4d 0x17624ecc54f13b1 0x1a743714a0b83de 0x282e2ef8a0a8d3b) (w 0x2752506c031005d 0xebc27e4a0f82f6 0x284e23984f89423 0x1b8a50ac1430265))) (q (q (w 0x18a23b9c6290ee6 0x130c4384a178eda 0x286e25a88709433 0x18a43ae875f0ed9) (w 0xbd23afc61f0ebb 0x1d6c31046c58d8a 0x287646986248edb 0x287e2cf81930b01)) (q (w 0x1da63b4886f09ed 0x21be2d387070a51 0x1dd2371c6ff0dc5 0x18a41488a218c9a) (w 0x288e4c486248523 0x1dd434fc6bb0d3d 0x98c35dc629047a 0x3cc4384a2580fe))))) (q (q (q (q (w 0x28a618d8450944f 0xe7a515c45908a1 0xecc2d54a2d863a 0x28c6099824a945f) (w 0x28ce125810d0265 0x288e1578a230515 0x442448c8910c51 0x150c2944a3584ee)) (q (w 0x28e60a58250946f 0x1be637c86e10885 0x157c51dc12d0a71 0x17bc10385d6947b) (w 0x1b0636082f4947f 0x14fa520c3190a6d 0x932445c5371116 0x1334252460f8c1e))) (q (q (w 0x5242b24a4386a6 0x291e2888528948b 0x23ee22288fb09ed 0x1752361c6c305e9) (w 0x89c2fa4a498a22 0x17d2525c5d50bba 0x18a2519c22d1466 0x25e417a47698ed2)) (q (w 0x293648984fc92f3 0x12b2377c6ff0ddd 0x28843144a4f8182 0x10be039842e9443) (w 0x15da528c4771451 0xa32529c579005a 0x2bc24d4a219442 0x18a44f4849a94ab)))) (q (q (q (w 0x295e265888693d3 0x114252cc3071085 0x9741764a5b862e 0x297e0a3801894bb) (w 0x2802530c4291399 0xb2445c4a0189c6 0x22de16588b69173 0x27ea457c7d9115d)) (q (w 0x138c50d49fb89ca 0x23ee27288fa94c7 0x2502c4e31409 0x1904000463f8c7e) (w 0x18de31b80008c83 0x231cc6390001 0x199c08440018c76 0x199e33481088c77))) (q (q (w 0x422334c66b0211 0x1afc17a41098cde 0x19ae3ba862885eb 0x1972314c7710c51) (w 0x1d5c363465d8dfe 0x19ce3ab86728cdf 0x18da33cc7570cf1 0x1d6433346378eb2)) (q (w 0xbd63ac82f48ccf 0x19a231cc7490c71 0x1d2436046698e92 0x639480008d7f) (w 0x198a32dc6f30cb5 0x1bcc36d46638de6 0x18fe379863e8d83 0x1992361c6f30d85)))))) (q (q (q (q (q (w 0x1ab433f46658d5a 0x190635686408cff 0x24e2356c2d1128d 0x117436146c78052) (w 0xbfc1cf46db88ca 0x1bfe193887e8de7 0x1ca62a4854b10fd 0x16aa3a4c8690d5d)) (q (w 0x1cc42d547579122 0x1dc631f86928eb3 0x276a3bac34d1459 0x10842ee4939883e) (w 0xae432149478bae 0x299646e849c93b7 0xad425e80b30c4a 0x29261f58a4894cf))) (q (q (w 0xbaa534c6410e09 0x18d431047598eb2 0x1d241764a6b8b56 0x29be1f585d894db) (w 0x2742538c15f10fd 0x16143ab49d183de 0xe4c39e86d08eaf 0x1ae417446d18b92)) (q (w 0x237646e849a94e7 0x1ba253ac75b0c45 0xba2374c585068e 0xc741d24a778e92) (w 0x64c2cf4a79804e 0x29f650f857694f7 0x114452d83990a3e 0x1c56361871494ff)))) (q (q (q (w 0x1c9e2c886c30e4d 0x1c4c2a84a81831a 0xd6425547138cce 0x219c4a289f89507) (w 0x21fa4a2c5e10a26 0x222a542c58f0b1a 0xabc42d4a878a42 0x22442d34a8984da)) (q (w 0x2a362c285a69517 0x2a3e1f583410949 0x114a53ec35914f9 0x1cc42d64a9187d6) (w 0x25e41fc4a9385da 0x27ae1a389ea87f3 0x1da254ac8cd09ed 0x14442e647698766))) (q (q (w 0x7940f18110952f 0x2a6e07982e89533 0x187a54ec8fd0c3d 0xfac2284a9f8b0a) (w 0x2a86421849905fe 0x1642551c40908a1 0xc5429b45918e4a 0x2a9628d85768e4b)) (q (w 0x14f2553c08708a9 0xd9c1c84aa9862a 0xc3204aab86d6 0x1ac1fd4aad872a) (w 0x1b72557c441088a 0x111403583fb155a 0x8e40ff46dd8882 0xd2e1a5839083ff))))) (q (q (q (q (w 0x2ab61b883670ad9 0x1142558c6430e2d 0x231c27c4ab3862a 0x13e255bc623156b) (w 0x24e45254ab9919e 0x2af62f08a9e9577 0x30455fc35f0955 0x2b0e00781569583)) (q (w 0x14e2054c9310151 0x13e2562c53f0662 0x146c52946f98df2 0xa84111820e958f) (w 0x1abc176420f854a 0x2b2e05d82a09593 0x2bc4774acd82f6 0x22e2477c4a90bb2))) (q (q (w 0x232a567c1d304d6 0x1102568c2af0e92 0xfac2204ad3860e 0x2b5e2fe862295ab) (w 0x2a1413581d305cd 0x189431185e90bce 0x2b6e2c685a695b3 0xc545514add875a)) (q (w 0x82c1254adf85f2 0x134c26882fc95c3 0x16041c08a7a95c7 0x19ec0b24a7b8aee) (w 0x1b243364ae58cd2 0x192c4524ae78696 0x1c5638a85528c97 0x1892574c6cd0b55)))) (q (q (q (w 0xad427d88c7918e 0x4c429c4aeb8986 0x944110821095db 0x9541764aef84a6) (w 0x120c23c82fc95e3 0x1c962ae872495e7 0x2bd625f845b09ed 0x2bde247848b05f9)) (q (w 0x211e212837b108d 0x44257cc4070949 0xabc1744afb84fa 0x2bfe15788ca95fb) (w 0x2c0631d867902c5 0x2c0e3b7873d0b8d 0x17ca582c5410a6d 0x3c0554b078462))) (q (q (w 0x15e2585c27d1613 0xd042bf4b0d8a22 0x2c461028110961f 0x1dcc569c3f315a5) (w 0x183e30785d69627 0x2a8648788d71541 0x2c561c083790949 0xbf258bc8cd09f9)) (q (w 0x82c14f4b1986f6 0x2a361d98a8c9637 0x2c762f782090bb1 0x1c9258fc20b1461) (w 0x65c0304b218a36 0x1bce1a086f29647 0x1b7c46b84410932 0x29ec17d8af8964b)))))))) (q (q (q (q (q (q (q (w 0xc5c29b4af994fa 0xe7c1978a2c964f 0x2cae20e88869653 0x75e0eb86670d19) (w 0xd22346c04b074d 0x221a1a4c66d0d92 0x13ea364c4290842 0x1852075c3bd01d6)) (q (w 0x2be2596c5df04aa 0x8c414f4af986b2 0x2bee13d8afa965f 0x12aa598c6fd0b55) (w 0x7cc2e44b3395c6 0x2c1874b358bca 0x2a8a59bc4430882 0xe8a59cc2f90622))) (q (q (w 0x2cee1ae8581004a 0x188a595c4251655 0x1d3c27c4b3d8bc2 0x7440e986428e9f) (w 0x152c08c852a967f 0x2d0e11b86029683 0x22d2592c3f31649 0x112c30a4b458426)) (q (w 0x1b0c3a285ea968f 0x2d261bb89bc8e8b 0x1d125a5c5410a79 0x283a5a6c21f082e) (w 0xd741d14b4f8182 0xffc2f685d496a3 0x18945a6861e96a7 0x2d561a7839e969b)))) (q (q (q (w 0x27024c2c3c11309 0x9c1d243c7878e 0xc5c5abc8e11383 0x2d6e2c185bc96b3) (w 0x17324e5c3771395 0x155c5934b5d83de 0x2d7e19485288aaf 0x1022475c1f911d5)) (q (w 0xcec4454b61883a 0x1b8c3a04b638a6e 0x2d9e0a1813096cb 0x190a5b4c37d05f9) (w 0x1bf42d64b6b8306 0x2dbe1f9844296db 0x216a5b8c3f30881 0xc44228485b8bc2))) (q (q (w 0x2dd60f7824a96e7 0xa3a5bbc68f0405 0x231c27c4b798c9a 0x2cc426e48c78986) (w 0x130c55b44dd877a 0x2dee0ac856e9663 0x2df62f485e71509 0x59a5bfc0b30935)) (q (w 0x6ea5c0c63b0cf2 0xa825c1c57d0b66 0x106410d4b8582ea 0x31c09e818906de) (w 0x120422a40c78192 0x62613687f08193 0x115c22c82ff1499 0xa9210dc4e708a6))))) (q (q (q (q (w 0x234457f436f82ee 0x146c2c04419896a 0x234615a86248fe3 0x29362a6854f1509) (w 0xe8a5c3c731136d 0xe8a5c4c04b079e 0xaf40884b8b809e 0xba25c7c2bf171b)) (q (w 0x188a5c8c267056e 0x2e4e15b82e9043a 0x2e560e181c50c75 0x2e5e26b84d505f9) (w 0x2e66154826505d1 0x2e6e0e181c50211 0xa92428c34f10a1 0x1eaa5cec2a10446))) (q (q (w 0x2d9a3d5c4d70576 0x12dc50241b18362 0x2c162888b04940b 0x6ea5b3c1770541) (w 0x13c1d34b9f8b6a 0x2e8e20e84049743 0x2e964d38135037d 0x14e25d3c5bf13c9)) (q (w 0x236424c4ba98256 0x24441c94bab89f2 0x181c43a852c9223 0x2a9428d8a1e90eb) (w 0x8242f785d6943f 0x17e62fc861e975b 0x6da524ca4913f1 0xc4c17e4baf8256)))) (q (q (q (w 0x113c01184ac9763 0x266c1ce86a11156 0x1dac2e687d29767 0x18ac3f182e70d5e) (w 0x42c00b80a504fe 0xa841538103058e 0x8840f789310422 0x24bc128825304aa)) (q (w 0x112408e85810f82 0x147c20f8ae307d6 0x26d425584ad0f7e 0x940258023009e) (w 0xc4408988ab0c4e 0x266c18b87cd073a 0x1e7213fcbb30d42 0xe7612e88ff090e))) (q (q (w 0x1a8418b8023074d 0x14943d44bb39336 0x2bc06080bd0f86 0xdec2bb84ab0f9e) (w 0x1a8445f83e906fa 0x147c02985a11156 0x6aa292c5bf0a46 0x26dc39b88f504fe)) (q (w 0xe8c01f8b3b0f9e 0x148c28f8525073e 0x1f2c1de899b0c4e 0x273c1f445258b7e) (w 0x1a844708bb3117e 0x280a4e7c8ab1336 0x26fe25284ad137e 0x26fc20185250fa5)))))) (q (q (q (q (q (w 0x1a8402989cf0f9a 0x14962d088ab1336 0x176431281ef1315 0x15f453f85831317) (w 0x44c0e081b8937f 0x1ab429789b70f7e 0x24bc43c884d126e 0x26bc49c875b0ec6)) (q (w 0xad44df87cf0a3a 0xe6c06080290f86 0x11443d487cd05fe 0x10a457180af1766) (w 0x129425684af084a 0xff43e883a90c4e 0x1a844cd88ab05fa 0xf3c455899b06b6))) (q (q (w 0x6e64cd83c30792 0xad43568989135d 0x262602583a28793 0x22aa0dcc1b91336) (w 0x17743e949bf895a 0x266c1ad81b8939f 0x8c25341b99156 0xd6c1cf83a7108e)) (q (w 0x1144455899b14ff 0x19343564bb58d42 0x6ec35587bf0ece 0x1f4c31585bb12de) (w 0x1f0c17e83e91272 0x304014802306f6 0x1ea44df80af1406 0x6e43e588ab15c6)))) (q (q (q (w 0xc44291851d0f9e 0x246c350899b176a 0x22ac1ad88ab1336 0x6f43df46ab9336) (w 0x26fe4ad85a68d5b 0x1f544b785430b8e 0x17942f1887e976b 0x1dac2b785c702be)) (q (w 0x13c3df4bb79286 0x2eee38485c69773 0x18ac13f896f0a5e 0x100c49787d307d6) (w 0x148c46183a305fe 0xff418882fd06a2 0x266c45586a10d56 0x230e1ad839e84ff))) (q (q (w 0x9fc4c2899b1156 0x22ac35583fd1336 0x2cb42e3427f8d42 0x1cac35c876b10be) (w 0x3d40ea89b70e6e 0xef417e8af3066e 0x22ac454899a965b 0x1de43e58b2d06f6)) (q (w 0x1f4c1fe83eb0372 0x1f4435088ab0806 0xef45da899b1186 0x16143e581b90ef2) (w 0x24bc13f87d10f9e 0x1a8445584030fa6 0x1a42596c6ab07d6 0x21345db852f0226))))) (q (q (q (q (w 0x14944db87bf0e56 0x15141a8836303aa 0x113c43782fd0a8e 0x161459682ff0622) (w 0x24bc13f87d1077a 0xfac20183fd0fa6 0x266c35087cf0d56 0x6e43bc87cb1156)) (q (w 0x14961be8b3a84ff 0x15dc350831105fa 0xbf2355c99d1336 0x27741be893f078e) (w 0x15dc2c081930d56 0x1a8420183fd0a3e 0x1aae4ce88ab1336 0x221c4ee884708a1))) (q (q (w 0x160c15a898a965b 0x16042be87c30a3e 0xbf436480290182 0x2bc257862706f6) (w 0x2b8c3d4899d095a 0x221c3508b2d0622 0x12b450188ab1336 0x266c13f899d0d56)) (q (w 0x16aa13fc5231156 0x15f439586ab8b06 0x7340d5852110ca 0x22aa364c7d1164e) (w 0x13824c5c99b06b6 0x12ac1fe838115c6 0x14fc2908b2d0afa 0x2ecc4da88e113e2)))) (q (q (q (w 0x262c1d380251156 0x9fc3e686a1062e 0xcdc364499d9336 0x12ac1bd82fd078e) (w 0xe9c01f88e10752 0x1de431389b5062e 0x944558bb30372 0x262c1d3804f0f7e)) (q (w 0x9fc3e686a1062e 0x6e64ce81131336 0x6e41fe8a7f14b5 0x1a8413f87cd062e) (w 0x17220dcc8ab1336 0x68c2b7427f8e12 0x1ccc2d4852b0d43 0x6aa364c9371102))) (q (q (w 0x58444f468b8d16 0x88c1634709936e 0xbb2455c195113f 0x107c58c48ed91da) (w 0x8324c5c4ad0956 0x266e2ee85d5044e 0xc6a4cec58b0c41 0x2c6622b8453065e)) (q (w 0x1772596c4030bb9 0x2ece20185d5044e 0x100c5d9820d0bb9 0x2ed60ba820e9767) (w 0x2e1e0ea8b8715fd 0x2e925dbc12f04a1 0xe941d18317005a 0x23b612e88ec977b))))))) (q (q (q (q (q (q (w 0x14dc29f81490261 0xe761ce87ec977f 0x167a342c6270d09 0x25ec1454bc18702) (w 0x1c6c2b8497b8352 0x2f0e18b853e8e37 0xe9c1d1832d1315 0x2f1e18a82fc978b)) (q (w 0x9325e4c11313e1 0x4cc08681450422 0x45c4b54bcb95de 0x1bf427f4bcd823e) (w 0x144c2e344ff936e 0x2f462c1857c979f 0x19e431d4bd38682 0x2f5e1bd83e897ab))) (q (q (w 0x69a5ecc9730b95 0x7e411d4bdb91ea 0x29760e58a5c97bb 0x223620e84491119) (w 0x1852340c681034d 0x6740174bdf8aca 0x66c2cf4be18326 0x25ee313897a97c7)) (q (w 0x12aa5e8c15917a1 0x2f965278407083e 0x2dd24cbc1f9132d 0x19340d3828b0226) (w 0x107c2034b7591ea 0x20ae08e882a97cf 0xb3c0f882b10515 0xb3e08989c68563)))) (q (q (q (w 0x17224e3c32f0639 0xde42c04be98a26 0x10c3bc43798af2 0x16b25f6c7c517d7) (w 0x20ac3f64bef876e 0x1ece15d87b28fdb 0x20ae1a984cd0955 0x13e25f8c4b50f91)) (q (w 0x16542bc4bf38986 0x2fd61d983928b2b 0x263a5fbc0ed0f51 0x2f8c1504bf98532) (w 0x19aa5f1c3790af2 0x2fee15789ab9356 0x210a5fccbf917c5 0x15e41a0858315d2))) (q (q (w 0x19f2574c3b30b02 0x2ffe0b18bfd8c7e 0xa84600c0230375 0x444602c1691807) (w 0x118422987c6980f 0x30041524c0988b2 0x4440c881b70486 0x9d4138892b180e)) (q (w 0x302e48082c90f86 0x1f0a606c41f0811 0x240443ec2c910fa 0x302c08881951256) (w 0x302e480827504e2 0x26ba607c1690221 0x2996313834714ca 0x1f4a4bbc9770c05))))) (q (q (q (q (w 0x251c1164c118bae 0x1d3c302422d8bae 0x304e56283188e9f 0x15f428883410da1) (w 0xa72368c6270af2 0x5140db4c158452 0x107c2024c178296 0x5a44d282a09833)) (q (w 0x30561108c149837 0x30761da83bd101d 0x307e41484730f35 0x145a610c90f0725) (w 0x30963218c238e0a 0x442613c3470721 0x1dac2e54c2983b2 0x12d426187b09857))) (q (q (w 0x30b62f088108f63 0x1d3a617c5e10f19 0x189c37c4c318c4e 0x30ce01389b48df3) (w 0x442537c5df14dd 0xbe426f4c35982e 0x160c4854c3785ee 0x24ee3d8893a9873)) (q (w 0x1f3a61ccc390f9d 0xef43e54c3b8b0a 0x30fe0448452987b 0x31060ba80490375) (w 0x30e42d54c4383ba 0xf6417e4c39936e 0x64c0884c4587a6 0x31260ed8110988f)))) (q (q (q (w 0x65c6024c4b83be 0x6546004c058336 0x82c626c29d054a 0x8641b586fe989f) (w 0x187c2d38187027a 0x12aa37fc5a90c42 0x314e1af8c51817a 0x12d426187c90f52)) (q (w 0xbdc1f34c55895e 0xbec1f043e587ca 0xf9e15389ae87c3 0x7543df8c410ef1) (w 0xecc27d4c578396 0x316e2a185a898b3 0x1a40ff4c5d8396 0x19bc31d41ff8426))) (q (q (w 0x6e41658a2698bf 0x17543e94a2789de 0x1b9647a86e498c3 0x1f32631c3470f91) (w 0xd1c24e4c65925e 0xf6e1ed82fc98cf 0x14a2634c0bf0951 0x16145454bbb9776)) (q (w 0x49c08382009517 0x1b431f86770d26 0x6a4145828f000a 0x1abc4328879034e) (w 0x15ba083c16105ce 0xf045aa420182c2 0x1a4e096820c8783 0xd74552851b0a49)))))) (q (q (q (q (q (w 0x31ae51e81108a4b 0x372636c55f0a71 0xa2c637c7a9054e 0x285c14888db0166) (w 0xa400f87c30fb2 0x16040ac817b02f2 0x108c3e488d506ba 0x251c0f789390802)) (q (w 0x1a4c29c4c718a36 0x64c0bd81110ab6 0x146c5528581143e 0x4442ad85bc8d27) (w 0x66c06e87a898e7 0x160c2cf8a67033a 0x17c41ae869294cf 0xbf44a38c710baa))) (q (q (w 0x146c18b83130a4a 0x31c60a982508a4b 0x6aa63ac35f0809 0x72c5744c778d12) (w 0x31d45254ae98f96 0x31e628d82f9062a 0x1f0c602820b15d9 0x4442ca856914ce)) (q (w 0xbf44a389390af2 0x31ba63dc51b06f2 0x1d6c30f8621097a 0x4b409587d710d2) (w 0x42c2cf855b0a72 0x177c2f8842d18f6 0xac18c83ff0baa 0xd7c3e484eb0042)))) (q (q (q (w 0x160c63c82fd1272 0xd04016857906f2 0x31be29287c50a36 0xffc2ea85f10d25) (w 0x17c628d82fb128e 0x81c2eb822d1089 0x1a4e086856915da 0x8340968c710a71)) (q (w 0x1a4c2fa81110bae 0x164c525844f0892 0x5ec18c85f105fa 0x2a940c9852502f2) (w 0x17c628d8c6f0b02 0x69c5f681c100c1 0x18bc3e54693835a 0xed4638c7d1108b))) (q (q (w 0x1de45f58395076e 0x1a1c3494beb80c2 0x5ec00f87bf0fb2 0x16040ac899502f2) (w 0x23a4199832d18de 0x2b1408983150a4a 0x2ba22f8c51b0be2 0xbfc0dd87bf0c5a)) (q (w 0x15e40cb89950f8a 0x17c40b985950fa2 0x444574c5250a36 0x146c2f88207147a) (w 0x5ec51187c298df 0x160c1bc8c5502b2 0x294c2cf87cb1202 0x31bc574862b0c5a))))) (q (q (q (q (w 0x288e2f8851b03de 0x51c5f586890d25 0x24fc3df87d90286 0x5e40bd801f0222) (w 0x44c3e281590326 0xbf418a8c748d13 0x251c2ee858106f2 0x6e2349c51b1446)) (q (w 0xbfc3448ae98c5a 0xb455289950a4a 0x5cc088855f0a72 0x288c2eb85ef0d26) (w 0x17c4315851b0be2 0x164c2ac82fc8a4b 0x15a417b8a1e8be3 0x175c4a385ef0be2))) (q (q (w 0x2a945df8111040e 0x524016817902e6 0x1494430851b0a7e 0x4bc602820c8be3) (w 0x7343a84689821e 0xd74030877917da 0x21842a087d9132a 0x1604292853f0226)) (q (w 0x146c2f885790b06 0x82c5df46938f7e 0x17d42eb86890d26 0x15a417c8337067a) (w 0x1494430853f0292 0x6740cb810f0fa2 0x17c42bc83790b3e 0x27b43e5433d8a36)))) (q (q (q (w 0x16041a087d70c5a 0x175420087c907d6 0x21842ae82fd0bda 0x146c2f883790a4a) (w 0x1f0c0158a668d27 0x23543e486930416 0x175434484010846 0x17b449c894716a6)) (q (w 0x167c19e855d05fa 0x15e4292853f10c2 0x17c42c0834106f2 0x149443085af0a36) (w 0xcf628d85f10af2 0xe8a292c3590745 0xb122d7c3cd009a 0x29b2161c2c3021e))) (q (q (w 0x18a2162c0f304ba 0x1e722f8c5131106 0x20c2344c46108ce 0x118e34487a708c6) (w 0x1a2640a84730f31 0x1a4e17c82fb07c5 0x118e23186891039 0x1882344c72b0b4d)) (q (w 0x6da3a8c5c71192 0x8441254799804a 0x205604387c68f3b 0x6f240ec04f1779) (w 0xcf43e947998f32 0x2dbc5b285cc9063 0x16ec0dd486187e6 0x1c52441ca030052))))))))) (q (q (q (q (q (q (q (q (w 0x249412543018602 0xccc00b47158fa6 0x1f2a464c4550156 0x1232492c77901ea) (w 0x1c40564a2382ee 0x2d962258ba294cf 0x2dba583c429160d 0x139457a4b6f89d2)) (q (w 0x2b4e2758ad289cb 0x2c4a57ac2c91731 0xb2c52e4b1389d6 0xc06183830094bb) (w 0x10623bac2f70ee9 0xb3439d441989c6 0x2b461648ad08e77 0x2fea476c2cb11d9))) (q (q (w 0xb2c1624b998592 0xb461688b74858b 0x2fd25b8c4e916e1 0x139c62c4b7589ce) (w 0x1da62738768977b 0x2c924f5c4eb13d5 0xab44934b2589d2 0x251c2fa85d697d7)) (q (w 0x2fee289852a97eb 0x231a62ac3591789 0xed43d748c78c4e 0xb0c1194c598eee) (w 0x31be183852c8587 0x115263ac2230499 0x29943e74c798636 0x2cc63138b3094cb)))) (q (q (q (w 0x31ee37b88fd135d 0x15a263ec0291801 0x147a2b4c539158a 0xd1c3e74c7f8ba6) (w 0x48e33a81229903 0x20222a9cab10aa5 0x1f22641c785076e 0x24743e64c8596e2)) (q (w 0x148248ec2ff060e 0xde42cf4c87840e 0x304c29f4c898af2 0x322e1ae88989827) (w 0x12b2355c9370d55 0x1372646c5210ba6 0x178440d4c8f8b0a 0x324e1a385729923))) (q (q (w 0x300a2edc5df0bb5 0x21c1264c9582ee 0x205640a8790992f 0x147264cc20b0459) (w 0x82c5708bf5025a 0x327626b89c49937 0x327e58f814315c1 0x16a2650c4210be5)) (q (w 0x144c2a185c912b6 0x1f141db86d092b7 0xa82368c7790fa6 0x150c3014ca38056) (w 0x329e10487d2994b 0x2ef2000c0010cb1 0x2fc255465998f6 0x32a615d89ae98f7))))) (q (q (q (q (w 0x3aa655c6f711fa 0x3b427d40eb8c4e 0x30a46204cad8c4e 0x93412882050252) (w 0x32be50182a49853 0x30a434881750492 0xea41d987c51256 0x32ac0758779195a)) (q (w 0x302c16487c31202 0x8c49f8b5081d7 0x15f414e82a5127a 0x24aa655c17b06ba) (w 0x240465582490d22 0x24aa655c2c90f86 0xd742c0851f025e 0x5ec16487c30416))) (q (q (w 0x2404655824d04a2 0x32ae16487c31816 0x3014097851f0af1 0x32b616487c31256) (w 0x2c44644812d0a3d 0x82c0bd8cad0416 0x168448082c90f86 0x24dc61c4cad8f9e)) (q (w 0x13ec0e080270df6 0x24ac07681b7037e 0x1f0c3138cad02f6 0x32ac3e283b30592) (w 0x1e442d080eb0f9e 0x288c5ef46fb8f96 0xb1c094812f05ee 0x15f449e892b0b3e)))) (q (q (q (w 0xa940158a239202 0x11840bd87d5053a 0x1bec1258c970f8e 0x314605890108b2) (w 0x1e4407587cf0b42 0x1bee16487c30f96 0xfcc655c5d90fa5 0x19540424cad87d6)) (q (w 0x2c400580858c6e 0x1b7c50286f90882 0x2c631384f90dea 0x2cc4153817b0539) (w 0x8d40588cad0bbe 0x325c3e382c90f86 0x3b448087911816 0x5ec15280c10f92))) (q (q (w 0x1f0c3c880eb0f9e 0xd7c52746558592 0x27941bc88628dbf 0x21c22b825108a6) (w 0x1f241f987c706f3 0x5ec3e983eb0dbe 0x8d407680b08df3 0x27945fc40b19202)) (q (w 0x944204841d08aa 0x2c43e3808706f2 0x168437c817b0926 0x3ac3e786550416) (w 0xb243e187911816 0x2f042be40b19202 0x2b04150893d06f3 0x2c43e480c106be)))))) (q (q (q (q (q (w 0x3ac3e785a102f6 0x1bec16487c30f22 0xac48540b18f96 0x175c09782a50a3a) (w 0x25bc3e987150416 0x231c59885830bbe 0x24043c88c0b02ea 0x2322075c2c90f86)) (q (w 0x94461481290206 0x116423087c7010e 0xaec31587d501d6 0x2c43e8892b01da) (w 0xb243e18901018a 0x2c63c88c0b0f96 0xecc075c9131779 0xfc3e387d1123a))) (q (q (w 0x21c3e28c4b029e 0x94434881b7037e 0x81415f8b110252 0x302c31382a50542) (w 0xb243e181750176 0x18d44db46559202 0x7840dd4635935e 0x283c28f8be28df3)) (q (w 0x1be43e886350f9e 0xb7416c8049123e 0x5d432a84f5124a 0x2ec3c887cb1202) (w 0x2c43d482c90f86 0x247c28f42d99256 0x283c5f182dd804e 0x13fc2c187cf1216)))) (q (q (q (w 0x24941de81d509ba 0x1f2c48086270ef2 0xb243e1892b02ea 0xafc58844dd8fa2) (w 0x310c27fc2a50542 0xa6a32ac1750176 0x13fa14dc2bd040a 0x137462581b70252)) (q (w 0x2ec49581750536 0x195448082c90f86 0x1f0c48082d91256 0xb6605887a90592) (w 0x1f0a26ec8a10fa5 0x195649582c902ea 0xb243e18c15180d 0x1c5637e89b68df7))) (q (q (w 0x7643bc83bd09f6 0xbba464c6270382 0xf9c3b386b918ae 0x44446486fb054e) (w 0x95416487c3182a 0x1f2c3e78655182e 0x24445de43e79256 0xfc02787c50766)) (q (w 0xd04627851f123e 0x444602890b0af2 0xf9c0bb8c15182e 0xb243e189010c4e) (w 0xb721f3c92b0f96 0x30144858579189e 0xb7616487c302ee 0x17642258a230c61))))) (q (q (q (q (w 0x22c15e851f0056 0x93414e82a5025e 0x444588848d0496 0xb7464482d9011e) (w 0xb243e181771202 0xef407542d99256 0x14f43bc87c505fe 0x53c0ee803f009e)) (q (w 0x2b840db81bf0a3e 0xb7464482d90252 0x1f0c480862702ee 0x168449587cb0592) (w 0x2cfc36240eb87ce 0x2c44139824a85b3 0x18b43e543e78222 0x232631587d08df7))) (q (q (w 0x6fc488c0230541 0xb243e1819502d2 0x1f0c4958169036e 0x12f43d449138592) (w 0x115c19789bc923b 0x2fc3d449bd88a6 0x7bc153829c93cb 0x1cf43ad85c90c42)) (q (w 0x144c2b7871d1286 0x1f0c01182a48e3b 0x1f0c49581690592 0x26940db82430592) (w 0x8a40888169032a 0x90e49582c90f86 0x21f6121887d1255 0xb243e181750539)))) (q (q (q (w 0x90c43e8b111256 0x6da121c2c90f86 0x24ac0a581450caa 0x1722121c9010486) (w 0x249458b487d98ca 0xecc61c80490e6a 0x1e640df81c1004e 0x1f0c31386910f8a)) (q (w 0x1f4449587cb0592 0x1a4622c862b0c5a 0x1cd610582050be5 0x39c0758c3b118d) (w 0x2ec3d4893b0162 0x241415282a70182 0x1f443e582c90f86 0x75464740b18c56))) (q (q (w 0xb743bc89250f9e 0x2c41248b111852 0x18b43e5862b0fa2 0x189c348892b0252) (w 0x240412182c90f86 0x312c0db40b188b2 0xa6e05d829a81d7 0x1f4c497827f0a55)) (q (w 0x1b0a13fc1ef0416 0x28244fc861f06ce 0x19f449b87330eb6 0x17240b1873f0ed6) (w 0x1bc43e6892f0e3a 0x1cd43e98521081a 0x31343e581ef0416 0xb243e186090c5a))))))) (q (q (q (q (q (q (w 0x1f3c2c2817f0342 0x18ac3e8890105ba 0x313413f87cc8c13 0x244c2a08113025e) (w 0xb243e186090c2a 0x240412182dd0162 0x1cac0ea899e84ff 0x14ac614884d0ef2)) (q (w 0x1f341058249125e 0x44c0978c4d0f96 0x1854489862d0a82 0x1f0c16e827f0bbe) (w 0x1f4448082430592 0x1f1213fc0b10c56 0x167c3e4857d14ca 0x3040158a030986))) (q (q (w 0xa9c17b8337015e 0x24142b282a50f96 0x1f4412186150c5a 0x44414d87a91622) (w 0x123416487c31202 0x9fc08883e7025e 0x240416487c30c56 0x1b4461d427f8162)) (q (w 0xbec153859f14d6 0x177c2f983b70542 0x1f1430a87790046 0x13c0e0814f03ba) (w 0x2c40df81b7007e 0xb243e18ae10216 0x1f44121824b03de 0x434480812901d6)))) (q (q (q (w 0x2cf2058c92b04fe 0xfcc31384bd11ba 0xb2405d87c284ff 0x126c2c1864e87cf) (w 0x176428e83eb1216 0x39417745658bae 0x325c35c879104da 0x9fc59e87c70ece)) (q (w 0x70424685650fa6 0x12f46268c010222 0xa9c05887d50c4e 0xac1f387a9015e) (w 0x1f0c15280c10f92 0x24ac09781290592 0x90e12189010496 0x6d413fc0490ef1))) (q (q (w 0x1e42177c1c103aa 0x15f43e743e7810e 0xedc53585830b0a 0xbbc01380490ef2) (w 0x25bc153804f0f8a 0x1f44058820b0fa6 0x2404121820501d6 0x256a177c2c90f86)) (q (w 0x1f340e087cf0b0a 0xbbc48f81b51136 0x7bc3ea80eb0fa2 0x82c3e9896f040a) (w 0xb243e189010486 0x130c63840eb8162 0x1d6c2958b3d0a86 0x172439f876b1102))))) (q (q (q (q (w 0x1f3416e87a9125e 0x4a40978b1109fe 0x1f544b780eb0226 0xa540f782a70162) (w 0x2404121820b0fa6 0x3ae49582c90f86 0xb243e18c4b1805 0x1f0a121c92b01d6)) (q (w 0x3ac48082c9126a 0x150c3e882438486 0xa7216ec0b10faa 0xbbe16487c301d6) (w 0x159664481970af1 0x1f0c2f9c98f0541 0x48a304c0eb0592 0x28dc2c3800d0cce))) (q (q (w 0x9ac440895b0a56 0x25dc39f82db04ce 0x18243e7892f0b92 0x1f4417781ef059a) (w 0x148c28f82dd0486 0x1f4c05887d5046a 0x1f0c48080eb1142 0x8c48f41238592)) (q (w 0x1f34150892b1202 0xb243e180eb0246 0x2c445087d312de 0xb243e1890101d6) (w 0x3ae25687c88163 0x2c2091c12f0495 0xb41d140b18caa 0x1d7459e4243804a)))) (q (q (q (w 0x126c537862285b7 0x21a4377875b05bb 0x2ebc3df42ef914a 0x193e18387c48c13) (w 0x29d232ac3070db9 0xcf43e7466790d2 0x1802368c7d30d23 0x1b765428a4d08ca)) (q (w 0x30d238ec1f90479 0x9cc51a48c7982a 0x244e5978a0691bb 0x26d249ac62f0371) (w 0x22b24adc029005a 0x1c6e16481610e36 0x25de16481611345 0x1e624c7c3d505f9))) (q (q (w 0x5640db499f826a 0x47435249a38226 0x1e5423988708d4b 0x2f724d2c1b90ff2) (w 0x2cc3d44a058592 0x28d627587c49447 0x15c2532c9a90ae1 0x2f6c3354a6b8682)) (q (w 0xcc419d884094df 0xcb419a88408677 0x2c5e164862894eb 0x2882597c1c905d5) (w 0x4743df4a218592 0x160463f82a49663 0x2f6e52780c102f6 0x223e0e5888f18b9)))))) (q (q (q (q (q (w 0x22dc29585df13a1 0x2164323870b0c06 0x32643068a0693a3 0x2fe60e582ea97bb) (w 0x15962bc85b30ac9 0xa2a603c1f70481 0x167a0b2c2c902ca 0x9cc0444385870a)) (q (w 0xf426c4c0b84f6 0x20ca614c0d901aa 0x6ac45687ef023a 0x287650e88b8986b) (w 0x79a61cc14b03cd 0x30ee031805f029a 0x1762536c25f14d9 0xc1c1ca4c4f8416))) (q (q (w 0x272608789c898af 0x18a632c3b70ead 0x36a638c19d032e 0x62c3104c7f895e) (w 0x326625f86c2991f 0x276a54dc26d1535 0xc9c54249db856e 0x32c62f383f8995b)) (q (w 0x29aa56dc3b915b5 0x1340dd83a302b2 0x32ce59f874694d7 0x32d60ec81dd0221) (w 0x32de26084bf0d89 0x32ce10e8cb30bd5 0x69a65cc35f0b01 0x5ec2464cbb82ce)))) (q (q (q (w 0x32f6503820b17ea 0x3262508c46f1421 0x16fc3ce4c998982 0x17842f48c24997f) (w 0x33060978798984b 0x49a661c1410aa5 0x49e0d381a9000a 0x4bc2b4814f1981)) (q (w 0x240924cc58de2 0x17e62fc84f6998f 0xac2626c1751899 0x1bc1fc4cc982b2) (w 0x16a42fd86209997 0x333e01880d4999b 0x16a2541c0bf1505 0x49a668c6030c32))) (q (q (w 0x442669c63b0ce6 0x5e40dd4cd584ea 0x23da66cc99519af 0x1ccc2b748f78092) (w 0x337625a84fa99b7 0x5e466fc04f0375 0x2f6e1af8bda99c3 0x21a43ad8ad710e1)) (q (w 0xba45088643196e 0x1abc43486f51722 0x16540884ad790d2 0x12c1ad83a28b2b) (w 0x31b60958c6c99c7 0x19aa2c8c6690b21 0xd6446a466996f2 0x7545f74b7991d2))))) (q (q (q (q (w 0x17744a3840499cb 0x23f437582dc99cf 0x1dd61df877485bb 0x3372674cc990211) (w 0xee416c4cdd877a 0x2dfe25b8b7e85b3 0xe8a339c6730c75 0x8ea5ebc84917ae)) (q (w 0x13da675c261022a 0x5844d54ced88de 0x1abc17349ab8592 0x317435188b699df) (w 0x56c0d346a3823a 0x33ce116824c99e3 0x2f1267ac51b1825 0x33de2c089950052))) (q (q (w 0x11d267ccc991735 0x69a17ac2f50dce 0x11d645a8bcd038a 0x1b9e0c781970af9) (w 0xa2a1edc3d507b5 0x1b45a24bcd82c2 0x2d16164828f0516 0x17320b2c1f502c9)) (q (w 0x54c51d4cfb8a26 0x28ee1a083a082a7 0x11e31c8651008d 0x194611182290495) (w 0x2b42181c3030a51 0xd1c4c64cfd8396 0x33fe03882c0931b 0xa92680c1751595)))) (q (q (q (w 0x30043df4d0382ea 0x341e25a86229a0b 0x261a684c2bb0f5d 0xecc3c54d0b860e) (w 0x14f260ecc1d0f02 0x10a439a4d0d8abe 0x12d41da88069a1f 0xbf2688c4f909fa)) (q (w 0x12d43334d138ac2 0x5a40ec81ba8ccf 0x25fc0c4879282d3 0x1e4e03f87908313) (w 0x25fe0ee81290379 0x16b268ac1cb124d 0x47447948919122 0x345e17f8b7091e7))) (q (q (w 0x34660e480430e75 0x2ef2517c1cb145d 0x2ef268dca2f0dfa 0x1e0a5b6c3b316da) (w 0xaec3dc4d1d896a 0x348613589da9a3f 0x31de08e8c7718ad 0x1e72691c1ef1441)) (q (w 0xc845574d25825a 0x44c12a82509a4f 0x29da694c1ab05da 0x34ae3ea87c104be) (w 0x187c311836d1501 0x34b64ed8cb69503 0x35a3dec2bb0f79 0x33fc06b4d2f807a)))))))) (q (q (q (q (q (q (q (w 0xac1c34cff81b6 0x34ce03980d69a63 0x1c40514d3589a2 0x34e60a382509a6f) (w 0x325a584c2751611 0x29a69dc271040e 0xca43a24d3d80e2 0x35060e58a6c9a7f)) (q (w 0x17a6a1ca4d0b59 0x167c2be4d458062 0x35262c18c5c9a8f 0x36a6a5c1450a71) (w 0x7e45104d319a62 0x20c04080469a9b 0x18e432b80b69a9f 0x1dda31cc06f016f))) (q (q (w 0x14ba32bc0ed01ea 0x82c3e947778a22 0x33b61d78cec9aa3 0x181a637c11d18dd) (w 0x203a303c25f08c2 0xb9a6a9c80d0b0a 0x1cc0534d558d72 0xebc4394d578916)) (q (w 0xfcc2e64d5988be 0x446a24d5b83f2 0x357e0a381329abb 0x1f4a6b0c4b51045) (w 0xc402e4d63928e 0x34e669c80aa9acb 0xfc1d04d6784ea 0x35ae1f786bc9ad3)))) (q (q (q (w 0x1114220806b0109 0x21608e8bfa80d7 0x35b60fc896f0b91 0x20cc41c8ca51079) (w 0x1ffc65288029adf 0x22bc3e74d718ff6 0x1ffc0b088389ae7 0x21c0548c969aeb)) (q (w 0x35de04d81568153 0x35e63e187090fa1 0x14f26bdc3b30fa1 0x35fe2a08d7d8226) (w 0x1e426c0c0f30f45 0xc1c41a4d8381e6 0x1e5c23988129b0b 0x361e23988029027))) (q (q (w 0x2a926c4c2ff0a79 0x1e520c9c7f10326 0x130c3d74aa59b0e 0x1de407887909b0f) (w 0x1e5c07387ae81e3 0x1e8c07387b89b17 0x1e76328879c81cf 0x1d26c6cd530c49)) (q (w 0x363e06a80db0856 0x1f3a6c8ca0f0a39 0x364e31289839306 0x32f26cac9951915) (w 0x174c53d4cbd8a36 0x21ca6cbc4ab095a 0xddc0174d998766 0x367629a84569b37))))) (q (q (q (q (w 0x129a6cfc37b09b1 0xed43c644a7817a 0xd743464da19022 0x2b7c1ad88e08d1b) (w 0x2c9c5b1888b1112 0x4346924889862e 0x349649f857c96c7 0x308637a83b51841)) (q (w 0x16026d1c31708a9 0x21a44b04da582f6 0x8426d3c54312c3 0x185c3444da9844e) (w 0x150c442876910d2 0x100c3e946898766 0x36b622689d69b57 0xb6a6a1cd430b55))) (q (q (w 0x108c4984daf896a 0x21c64b8453014e 0x36c60438bca9263 0x26da448c5431121) (w 0x16143af4db3877a 0x4b40a785389b6b 0x21cc2618c589b6f 0x26bc4124c5990e2)) (q (w 0x16641be8c709b73 0x1da46c54dbb8b36 0x5a073c87101ce 0x6269cc0ab1a72) (w 0xce602e80630672 0x23da0cec19d0709 0xb24146438583b2 0xa3e164828e851b)))) (q (q (q (w 0x22b2145c2c90515 0x13b462b48ad8592 0x309e2758c2691ef 0x21a25bfc4e316fd) (w 0x8144894c578592 0x28462738a109227 0x252266ec4e319b9 0x8a463a4949859a)) (q (w 0x1c26164870898eb 0x3502479c2d311e5 0xb241484d4185a6 0x30d61648c348523) (w 0x29b2352c2d30d49 0xb243344a6d8596 0x2fae1648bea8cd3 0x267a64dc10d1935))) (q (q (w 0x2c46bc499f8216 0x23be16488ee9af3 0x41a695c0b11a55 0x13c4414107859a) (w 0x1c76164871c9107 0x33aa451c2cd1145 0x139c6764ceb85a6 0x13ae2758c6689cf)) (q (w 0x28725e6c2c91799 0x13a44304a1d855e 0x2186166888e89d3 0x31da271c4e30ccd) (w 0x13b432a466785a6 0x19560138be489db 0x20b21f0c2f907c1 0x119c3c8488f8b0a)))))) (q (q (q (q (q (w 0x193e32787cc98cf 0x23da274c51309d1 0x2cc1e44c77876e 0x33b60cd8c888793) (w 0x217662d885d10cd 0x1fe22b4c12f0ad1 0x1f4a3fac7f508c2 0x15a43df4d8b8bc2)) (q (w 0x36fe66087be9b7b 0x322a32bc6570f95 0x28643d64dc1809e 0x2a1437f4dc38ff2) (w 0x2f0c0a488888dff 0x100c2524149964e 0x1f141db8d789113 0x2fb43e789ad0ef2))) (q (q (w 0x1f2425e83c89af3 0xf263e187cf0f52 0x23d44564dc58fa2 0x35e66bc87d0915b) (w 0x2a42559cab305f9 0x2aec4f94a9188b2 0x38c3bc4dc78806 0x20ba071c7910f52)) (q (w 0x206641f881908c2 0x1f523fac7f51005 0xb3c2974c6798ce 0x11541f582ff0b9a) (w 0x55c08842cf88a6 0x372e51187c89b93 0x34961ae8d2516a1 0x1e626e6c02d0375)))) (q (q (q (w 0x30046194dcf8252 0x335a619c95b0376 0x72c0d34cd78092 0x374e07987949ba3) (w 0x375628e891317e9 0x274a6ebc20b141e 0x24fa4acc20b12b2 0x6ec2be83a3032e)) (q (w 0x37660bc835d009e 0x32644ed8b9b124d 0x375a6edc871196e 0x3b43d48ddd8176) (w 0x12d455a8d069bbf 0xba415788009bc3 0x322a6f1c5fd0bc2 0x2f45994de58096))) (q (q (w 0x37a601880629bcf 0x18c26f5c0f90092 0xa9c39d4ded89de 0x37be152829f02b2) (w 0xbaa6f8c0bb0f51 0x1ae445146818d02 0x2d460258b509be7 0x37d650a8d5f00c1)) (q (w 0x32e26fbc1c10f31 0x3e406a4cb982f2 0x3846678bf69bf3 0x333e1088223044a) (w 0x2bd44b082ab0e51 0x21a4357826d1536 0x37ee008805e95eb 0x1bbc4388a910935))))) (q (q (q (q (w 0xd6444c4a91914a 0x37fe21680dc9bfb 0x1d2616687491291 0x1f1c2308bf110e1) (w 0x107463c4e018162 0x172a63cc40905f2 0x114c0f783eb12de 0x11cc3c880871376)) (q (w 0x1dbc438873d08b2 0xb3a701c7d30162 0x1cf422c847307ce 0x24bc3b788710e16) (w 0x3362167c7d30162 0x5d416785790b66 0x147c3e68ded1c06 0x16ce7008bf1059f))) (q (q (w 0x1abc0438a9b0f21 0x5d4153886912b2 0x16cc10582a5053e 0x1be2700ce010162) (w 0xfcc67d46f98092 0xa940bb8dd499f7 0x15246ed4dd58416 0x279c5c8860104d6)) (q (w 0x1abc3b788590bc2 0x2b4c3e24e0390d2 0x1e4457a87c295a7 0x21c425984b1010e) (w 0x38161f38bca95eb 0xc841f64e0788e6 0x20dc22284430616 0x1e45e543ed96de)))) (q (q (q (w 0x1b8c25983ed1c13 0x1184452887110e6 0x31e458c43ed8f8e 0x2bd657a87cc98f3) (w 0x2c41f68e0714c5 0xbfc48a43ed9c02 0x1f3c3e985f115a6 0x13c12181be922b)) (q (w 0x1f4c48a8ad30226 0x1f341d488a50dc6 0x24563e3846110e6 0x1edc3dd85f10f69) (w 0x934108822501ba 0x249c17682a704aa 0x6ec01082ff0382 0x90c08983a3074a))) (q (q (w 0x2bd463c8aef009e 0x21cc25784b70752 0x21a4357891510e2 0x1c2c497852e844b) (w 0xbfc08987cd0ede 0x11cc1f3845515de 0x2c448a822508b2 0x286a112c3ed1c02)) (q (w 0x15ea3dac7c708c2 0xd7402783a3173e 0xabc6d747bb82f2 0x298c55284730f4a) (w 0x1ed43dd8c79010e 0x147c05883ed044a 0x298a112ce011bda 0x1f1c23083ed8fb2))))))) (q (q (q (q (q (q (w 0x1eee70083ec8f6b 0x2e6c4938d2105d9 0x27b41a286c50d86 0x1ff443486af1722) (w 0x2e621a2c46f08d2 0x1f3a48ac7cf02c2 0xd12569c7c513d6 0x26ec1f581ef122a)) (q (w 0x1ed423983e71812 0x1eec70087d90f7e 0xd045c587f2868b 0x114c1f589ed13d6) (w 0x11643fa80870752 0x2c453189a50c96 0x1ed627787fd096a 0x11843ddc2c914c5))) (q (q (w 0x2b4c1a08b8a8feb 0xf9c60483eb13da 0x11cc164864b0752 0x1fd43e387bb096a) (w 0xd1670083450f6a 0x1b0c2fe8b9b05d9 0x27b432583651502 0x1d6c35784b51722)) (q (w 0xfac237846910d2 0x15ac2d083e71812 0x11843e384731bda 0x1efc3ec834514c6) (w 0x16d42be47b59c02 0x5e41ae8ce11716 0xed4058864a8b6b 0x1be43bf87f3096a)))) (q (q (q (w 0x286a2dac5b502f2 0x77c6e747bb8592 0x5e42b28cd88feb 0x1f1c69d87908acb) (w 0x16d43dd846108e6 0x1ed43fa88c50222 0x38046f68225068a 0x378416a8c30844b)) (q (w 0xb2440085e1096a 0xd160588a6285ab 0x4a40db45b588c2 0x8943e447b583be) (w 0xb6c2378cf8844b 0xabc7018ad11722 0x1eee16488690d5e 0x2e6c6ed86c11a4d))) (q (q (w 0x2b4425f8b91038a 0x1abc230887310e2 0xb2445286e310d2 0x24562df87f7118b) (w 0x21fc4d2c3210a59 0x37ac3c14af58e52 0x1e640898af5039e 0x9ac3cd81c10752)) (q (w 0x12fc5c882e91536 0x1abc385893b0982 0x1dbc438887315a2 0xabc16484ef10d2) (w 0x1f1c23089150f7e 0x188a0e7c7f71042 0xba45cd85fd1932 0x1abc1578ad11722))))) (q (q (q (q (w 0x11bc16488690eb6 0x24560168be48f37 0x110c40b8e031035 0x2bd656b8c2c902f) (w 0x2bd430083291bb5 0x7140e1874b10e6 0x1abc1748267124e 0xb415082a710d2)) (q (w 0x21c425784ab06b6 0x2c441524af58f7e 0x9c01687f51836 0x18842a08b5a973f) (w 0x24541504b5b8c02 0x2c457a8224922b 0x30b660d811095eb 0x12aa618c5e1156d))) (q (q (w 0x2bd443884af173e 0x2bd61128ded0162 0xa9c3118cf9124d 0x118448a8c911722) (w 0x21a43ad86af08de 0x12ac25782ce973f 0x2bd45cf82a1005a 0x2b5c4084b9f844a)) (q (w 0xb415281ef0b96 0x12a425583eb06b6 0x1cf43ad8623095e 0x7142fe88690ede) (w 0xa9c49382e90386 0x1efc43486af173e 0x2b5e57a82251256 0x12bc32582db1b41)))) (q (q (q (w 0x30b402780270956 0x5d415286f9040a 0x2e1415380b10fea 0x2b5e1128ded15ae) (w 0x22943718e09102d 0x21aa40bc3eb0f7e 0x21c41368a9b0c36 0x1e9257ac8690d5e)) (q (w 0x2bd43ca879f0f76 0x1efc40b8bcb010e 0x33e23cacad70fb2 0x1e7e3fd8aff1722) (w 0x21c425787950951 0x1e561128ad70fb2 0x1fec4008bcf0ff9 0x1e966f18623055e))) (q (q (w 0x12b425583eb095e 0x1cf4434875b0d5e 0x1eec3fe48178ede 0x20023ddc5c70a26) (w 0x1eec3cf479b8f36 0x11bc6f187a50f36 0x1cf4434875b0d5e 0xabc55247a58ede)) (q (w 0x3024257808705b6 0x1e6c3d283eb0952 0x187a3cdc4610f8e 0x12bc3ad86af1bc6) (w 0x21a42bb84ab0b06 0x147c3ca879b06be 0x89456b87d90f7e 0x190c64789268f2b)))))) (q (q (q (q (q (w 0x18041948cb713b6 0x1d2c3ad826704d6 0x21a4438887313ce 0x32623cdc0b10bc2) (w 0x6dc0848113134a 0xd042b8815902be 0x12ac13586170bf6 0xea45c882e916b6)) (q (w 0x1d6c38589a9095e 0x21cc0e086af0e96 0x21a43b78a1710e2 0x20dc41d82af15a2) (w 0x1e6e058879b1002 0x2c443884af157d 0x89456b87950f36 0x2b443e1479b9bda))) (q (q (w 0x9c01681bb0382 0x147c2b288168f77 0x1e543cd87bb0162 0x30223cac22515ae) (w 0x11843e3847307ce 0x1f1c183879e8f37 0xd6c46287f28f3f 0x1b8c22083210f3e)) (q (w 0x229443888730d5e 0x1f1c230849310d2 0x1eea400c7d90f7e 0x100c6eb88011bae) (w 0x16fc25484ab07d6 0x114a3ddc2250f2a 0x11cc3e3840307ce 0x1e54438845908c2)))) (q (q (q (w 0x2c43dd84af044a 0x1e564c2839e844b 0x24ac3d8879b10e1 0xb3c205479b8176) (w 0x89405d879b0f62 0x20847018826859f 0x38143e3479b94c6 0x1efc3cd846108e6)) (q (w 0x1fda167c2cf0fb2 0x1f2216ac2c905aa 0x16cc16a879b94c6 0x220c1f38c7885ab) (w 0xb5423084730f8e 0xb3e6f682cf044a 0x19a40b08a190f6d 0xb562778dc3055e))) (q (q (w 0x21cc62c83a91405 0x2c416a87bf0df2 0xb560578029017a 0x2bc449845b38182) (w 0x1be460081030382 0xfac42987a50f7e 0x21a440a86af1812 0x11843e3847308b2)) (q (w 0x2f4058802909de 0x37b416780c10b66 0x26441124103844a 0x2262081c1030a3e) (w 0x2fd2167c02b0046 0x12365038029091a 0x147408182250416 0x11840588a1a8b67))))) (q (q (q (q (w 0x16cc08181cf0f8e 0x16cc1f687c8839f 0x1e9625a8a9087db 0x8943ddc0af07ce) (w 0x16cc3e487d9039e 0x34421f6c3ed08e6 0x1bd41d48d1d1406 0x2006434887310e2)) (q (w 0xf9c3d28ad10fed 0x704058880108e6 0x8c01486f90376 0xfb40e78225015e) (w 0xb520e7c5b31bda 0x73c2d987c708c2 0x73c6e38ded044a 0x2c7a0e7c1030a3a))) (q (q (w 0x24f4163810d182a 0xac01480bb120a 0x11843cd42d58416 0x89416a87d90f8e) (w 0x1eea1f6c103039e 0x1f643e48a6308e6 0x40c0e783ed05aa 0xa45c143ed844a)) (q (w 0xfb42d9c02b0046 0xfb60e78ded044a 0x12946ac879f15a9 0x1b8435c84af1b0e) (w 0x11843b7866b10e2 0x14923cdcc8b0f8e 0xbe42128a290b62 0x1e6c20184a509c2)))) (q (q (q (w 0xa405e857d0b26 0x1f643df802b0046 0x37b411284ef05aa 0x16cc1f68103039e) (w 0x40e6f68225039e 0x73e3e784eb0f89 0x1f12112c7c917e2 0x1f243e687d31626)) (q (w 0xfcc4b78b0285ab 0x1f243e687d3125e 0x138a1f6c92b0f8e 0x1f4c3e1896f055e) (w 0x379416a44e18f92 0x24941f687c708c2 0xb56081892b09de 0xfb62778a991249))) (q (q (w 0xa6c1388ccf049d 0x12c0318df507da 0x31e401883cf0486 0x2fdc277892501c2) (w 0x37b416a8d83010e 0x2ec5fb424f8206 0x93c49584e10537 0x9ac4b0424f8206)) (q (w 0x19a40368729116a 0xabc0b089ab0b16 0x47c0e18cf085ab 0xc1c273806b0e4e) (w 0xb543e78de50f8a 0x18942f485e706da 0x2fc427b82af09c6 0x1b84434875b0dea)))))))))) (q (q (q (q (w 0x118433588f50ede 0x8d43e387c30f92 0x13bc49285bf0b42 0xb563e68d83011e) (w 0xd041f58b891631 0xfb625a8a010936 0x11d2270c3cf16a1 0xabc0b089ab0b16)) (q (w 0xc243bb857688eb 0x12644f78341023e 0x2c643e283eb09ce 0x160c23a87cf09c2) (w 0x189405a85e90bce 0x2fc415783ed09c6 0x21a43ad86f50b7e 0x19ac47a876f0e16))) (q (q (w 0x1f0c3e48a170dd6 0x37b411a82d5010e 0x1f3427789251b06 0x24ac3df8ddf0206) (w 0x2cca127c24f0206 0x121443182d586aa 0x4440b784fe87db 0x26ec10283ed1612)) (q (w 0x12bc16d43ed810e 0x101c48a8c69054e 0x34d449583ed0fa6 0x360c27789250062) (w 0x230a1f6cbf701c2 0xbfc18387c5079e 0xb942e0860488eb 0xc08f81ab0a5e)))) (q (q (q (w 0x11d4222844100d6 0x21c4dd406b88c2 0x1c2c47a806b0f8e 0x1dbc335874b0dc2) (w 0x333c3e987c318ae 0x24946f6823507da 0x1f346c1808f09de 0x40c127892b0f7e)) (q (w 0xd7c28e8a4a80d7 0x1dcc220411f895a 0x100c3e3846108ea 0xc469a811f07d6) (w 0x13bc4928d8301c2 0x37b403587cd17ee 0x2f4081824f1256 0x1ae081824f17ee))) (q (q (w 0x1f3c4978c930f89 0x24e426c411f8f92 0x26a408f8cff049f 0x2c41ea83cf142e) (w 0x5ac0ba80630a3a 0xc40248cd702b2 0x2fdc6c180e10df2 0x13bc49281e10f9a)) (w 0x47e6f6806b0206 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18991955974),(35,351290667613413382),(53,74961887142635312666910814),(66,108203104088588605979025455),(84,534855084556336815274632355976),(88,63),(91,261224173362364422),(99,386576056749472643801173466243810168381466),(100,1013428126947156118),(113,85772108693537),(115,4868288383326301690490391341236286),(117,115462278168666),(120,83572548182049),(129,74961887142606173998137376),(131,2312459644814519774913872125100079),(132,222104838832168),(143,614087780763781117067200831582),(145,1040432681274720431),(147,6126015639875800311292665824362536),(164,74962330121229603585056975),(169,1040455771153162409),(178,6369414462570566893675908771987500),(180,842269349196734606),(196,136351656902713),(201,1094503917571096749),(206,16108069005),(216,100067437764751),(220,1835103),(231,12766200854575686836250),(235,33851841631294956146851856),(244,131953275027600),(245,7969961829225159319755),(255,1378133375638200343),(256,13355929156955920621615),(263,1089973926376063130),(269,532377691032703401500782886926),(274,12766200861180407062554),(278,1117026313418776754),(289,13960339627),(295,8966135556498762973388),(311,36269877760486248263516184),(319,11745222672),(325,1414163272303001642),(326,1414163272303001626),(327,1414163272302936090),(328,423370803921633306),(333,102814739865633),(344,1414162722278776874),(353,73751338014049648795418772),(354,436900844592824345),(359,126458200187035),(360,1072111691360620170398830813226),(362,986401031759044762),(364,34155733450810477590773809),(365,4464630031478080127036),(366,1032515441575013017177448480794),(375,601692659760069931654302892058),(378,36271058496239748084465688),(384,297137346941367964621597106216),(385,13208337187768711635017),(412,53198934889711963091353740),(413,1094502817254269129),(414,16309379303),(418,53332421574688),(420,3911088088881178435656),(421,6775141880085588885621298107613254),(439,1058448728716075162),(444,8855495622802609111210),(450,11745468561),(462,8265118744350733107257),(480,1085496716705767622),(483,1085485721589465289),(484,8634058113479888216111),(493,132505379938449),(496,1008923428546789520),(498,1080987069898670224),(499,118209782145048),(506,123709622419609),(508,34457559077345613054541842),(524,3579078221850168655904),(535,73752592536779443454320793),(542,299616552599009877521965965362),(561,1117015867252736089),(580,132506252378321),(582,74962366951643164079177883),(595,990912328639266973),(612,29017651170518961222123548),(621,123160135155868),(622,846779546565165170),(624,132506923425937),(625,522470889196339260),(626,1585320400987529296),(627,12987052816778924777545),(628,284758551601751309691830812694),(629,12765628834750780792858),(630,56831271426894235342291427456484769871),(639,6899906535768945041562),(658,1058466322915647630),(681,36271648864101102147436584),(683,9187564043226314367183),(690,15772434607),(692,74962256293718160435437736),(712,33853944816841031007174696),(714,8892389113697330872488),(715,8892375592454766067885),(718,130307833176236),(727,1013423729169260689),(730,544988887333396512),(749,1094498968359288949),(760,34760565381074805980643366),(761,1058470169864003754),(764,7708187195749282681807231766986832),(771,13872496536165609562167),(772,1040428282355720238),(775,75264598406563314047271062),(788,28454928446),(793,26105495558),(794,4169446096401391386672),(795,26373931014),(796,373830656788226054),(797,213308745809960),(798,34456525915544702910005266),(799,27179237382),(800,27447672838),(801,224853617901608),(802,123709890977992),(803,3449143),(804,13872496542762007986201),(805,3579091739247529934880),(806,3547451),(807,126457662332999),(808,103916131229862),(809,3514641),(810,8929210537654111912079),(811,123155772473377),(812,34156102444244794721402912),(813,3318043),(814,3514653),(817,3318049),(818,3350817),(819,2089320948200596116642836349575182),(820,423371354281426970),(821,28991799358),(822,213310893555784),(823,3187015),(824,113811198918822),(825,162181455118376),(828,3186987),(831,3350827),(832,18740564029514220810059808),(834,235225534455054903770786086934),(835,20334755902),(836,299615645461932319830748815422),(837,279805883901564223847603159054),(838,129206509420689),(839,3186995),(840,16309346410),(841,1080981022584717456),(842,3383607),(843,91277847263391892178780174),(844,14832607381),(846,2810167),(847,3547447),(848,109411771653782901061181479),(849,36574175493948579189768239),(850,31435871654542306642878486),(851,3984978658963636174908),(852,2842939),(853,1914160141344309296),(854,96768164479022),(860,3547457),(861,3468267139824309649430),(862,378344154972962822),(863,218258695880776),(864,3318099),(865,222656742391880),(866,224306009833544),(867,133056746512539),(868,1052283189531956009201350492207),(870,3023183),(872,15503081578),(873,3481935),(874,3514703),(876,3187027),(877,1824024375511933004),(878,7626485627525553365355790273511464),(879,129207314825403),(880,3449175),(881,3514711),(882,2810159),(883,129206173704365),(884,279806791112572900514021892156),(885,3416411),(887,3514715),(888,1044962122311065775),(889,114363101438023),(892,132502896590993),(893,2039904),(894,3023201),(895,517290344560671890502310452308502714417192),(899,3023207),(900,34156102367665457033764878),(901,3449191),(902,1914089222441615402),(905,33853797224871843798024232),(906,1589832798050058288),(908,2974017),(909,32644945066125572801159182),(910,11437499272096421175318),(911,123709286916303),(914,1121523315976626377),(915,33853944816845430664527916),(916,36573880323514957748928556),(920,3023169),(921,3481963),(922,1103498469489172659),(924,1612380482732572742),(925,2213825487468602064910),(926,3449203),(930,36272091640008665385730100),(932,423369154452783121),(935,299616551934922590019721297952),(936,4280162598437968822332),(939,4169446097500903030832),(940,34156139261155254525624352),(942,25569247294),(943,522476936711864382),(948,4169401060405654708286),(949,3383667),(950,226507180834876),(951,28186492990),(952,20602568710),(954,8486515704233438339277),(957,95667176218673),(969,83568722632727),(970,1085484072322023622),(972,11812593830),(974,8929075414271926919334),(981,8302030241399103266870),(984,119857237205085),(985,123155772080189),(986,1085468127255675049),(990,136349911810109),(1003,12215238719),(1009,131953073455153),(1014,8486511180284925698087),(1016,1094503917571096746),(1018,132503433502889),(1033,9150512885652569923662),(1036,9150666047630171045977),(1038,968388282986971311),(1045,1058469622188712090),(1048,15772475506),(1056,1094495120471548102),(1057,12322934001327489499206),(1058,1974368),(1059,14832836817),(1060,113813011112078),(1061,111227595520068409375907920),(1062,3383655),(1063,1715905546915610656),(1064,1058459725644292241),(1066,136349643186265),(1067,102816283074587),(1068,3449209),(1069,36574249190830341827788832),(1070,36574286196933771584536624),(1071,11806425166162566578193),(1072,36574175493948579256852512),(1073,119311441690777),(1074,3383599),(1075,13872496542763753201752),(1076,27716730942),(1077,4464634535077439062072),(1078,1666398390298755122),(1079,34156139369264188121284678),(1080,3579091739248066805792),(1081,3579091737048506679328),(1082,36573843430029008950460454),(1083,36574286196931022469922886),(1084,3383611),(1085,131951059804241),(1086,111834567592453638510764082),(1087,3099395317540793450536),(1088,3481959),(1089,132505044115611),(1090,36574286196931022201487422),(1091,1058466873409683663),(1092,1094495670428688586),(1093,9150666051479267770566),(1094,977399330801049742),(1095,1053965465691201632),(1096,36574175471425634928410672),(1097,116562259992721),(1098,71334740879533037279838348),(1099,116562125742280),(1100,1035945575932575886),(1101,1058448728514674830),(1102,91277699689437103546294314),(1103,103915862720668),(1104,1094478076094898346),(1105,1441214006924009504),(1106,28723363902),(1107,129204092354606),(1108,120960977592518),(1109,103915862761628),(1110,15975362285431414972430),(1111,11142671185715952746510),(1112,111225640025567413313937456),(1113,1013423728900579470),(1114,34456378341592113233592338),(1115,1396182408629731366),(1116,175925820325936),(1117,1711434386102509621),(1118,13577348635934796931113),(1119,118211527385238),(1120,36574175489444981777039408),(1123,842274846889312426),(1124,2039920),(1125,1441184870067208224),(1126,3514721),(1127,2892097),(1128,1711427238203187229),(1129,3121473),(1130,14631485535),(1131,3383643),(1132,2892123),(1133,3416379),(1134,136901614297260),(1135,1013431426891784399),(1136,1040449725382910154),(1137,3481903),(1138,2292177233096428516290289721532430),(1139,15680011712221449371662),(1140,14362984543),(1141,284744949599716521992184397846),(1142,2029358041783033077782),(1143,777500098112323837167787278395),(1144,126456253759655),(1145,3800452647788931833870),(1146,3547439),(1147,12322888959833724805134),(1148,1040432131183337622),(1149,29319845722928921377816598),(1150,3416445),(1151,1117015865104793657),(1152,1491007),(1153,128650578813027),(1154,12617998514),(1155,13023680565607273906190),(1156,240188780772721977534689181728),(1157,1062978718233223343),(1158,1094504467595583658),(1159,3383631),(1160,103366643761295),(1161,8966135536155247419546),(1162,8929210537654179291290),(1163,114363102445711),(1164,13960339654),(1165,120960977617103),(1166,10469744731),(1167,1040432130981970062),(1168,7896143326083057901743),(1169,8929260079443331440723),(1170,15033565217),(1171,423372453860212768),(1172,423372453054775325),(1173,1425471),(1174,13208413754460270542886),(1175,133056611278947),(1176,65289927187904618030137497),(1177,113812004274351),(1178,1974367),(1179,3481969),(1180,133605831188693),(1181,123159933321309),(1182,129206173802669),(1183,131957301846188),(1184,1080987070167130256),(1185,3383659),(1186,36574249303445074409619530),(1187,133605831123122),(1188,1441182670238515217),(1189,8929070911221921120426),(1190,1040449725315760270),(1191,792727553399988360),(1192,3023211),(1193,3039553),(1194,4280058990355221512224),(1195,3121515),(1196,8966153550553756844182),(1197,133605361377451),(1198,986406530055766216),(1199,287236849347511855567058911254),(1200,4464580491881910616120),(1201,102816753819802),(1202,4464634542775094444088),(1203,101716906614956),(1204,2176963526717732093958),(1205,234211372563578886),(1206,32340684347767820887670790),(1207,16643956851),(1208,102816283836477),(1209,3416435),(1210,3088755),(1211,32644945066126123295170586),(1212,186372858675272),(1213,235226743528457478738983337998),(1214,1008927826727501980),(1215,824254950418817166),(1216,93469629595694),(1217,16108044397),(1218,132505379938511),(1219,13208332681418425950255),(1220,114363102478481),(1221,986403230916870298),(1222,109411771653779054783848495),(1223,1085484072456224913),(1224,15772434587),(1225,1058466322848465038),(1226,15772434575),(1227,36574249222369283047620663),(1228,13872496541113814548536),(1229,1094498968359354550),(1230,1711431637256339501),(1231,1035927981665935533),(1232,7969930299079226622057),(1233,96768767647783),(1235,96218677321870),(1236,3416427),(1237,3948026603128125538351),(1238,131951059410991),(1239,1711429987989159996),(1240,8302003222551797006486),(1241,1013428127551529110),(1242,1094495120404332698),(1243,1657386792460615728),(1244,968390482010407111),(1245,1035928531555958934),(1246,995413729243398294),(1247,1670897591410032720),(1248,114363102486726),(1249,1080963428250878096),(1250,123709622509772),(1251,126458401571015),(1252,136351858401432),(1253,121510196502728),(1254,136355885252797),(1255,124258908258418),(1256,1042418959786412277014991396902),(1257,1094477526070509718),(1258,1094477526070542490),(1259,119311374598343),(1260,1657391190910009385),(1261,27448025128),(1262,1058466322915647686),(1263,8154384215269987958920),(1264,1080957378722119729),(1265,1094498968359362743),(1266,120409073868828),(1267,4464630031477811691576),(1268,3468402267056396288026),(1269,3948017612972844769342),(1270,436899197137535038),(1271,27506161805062804009533446),(1272,127007620407462),(1273,14765744338),(1274,7505387856700126030729720984199195),(1275,73752592532275843088703636),(1276,1630365194696540234),(1277,29319698144468883111936022),(1278,515043509127709532471063355532),(1279,1040449725517127830),(1281,13960339611),(1282,11437499272096421175334),(1283,1099011914909311159),(1284,13577312604388663763017),(1285,133604756594739),(1286,7453250304037310570638),(1287,1094503914618151066),(1288,12987052816778052313120),(1289,106389936675054052161355801),(1290,126455716888743),(1291,27918057534),(1292,3579091737047298474013),(1294,486439341250773040),(1295,8966198612941531087050),(1296,423371354281492506),(1297,85768014356507),(1298,36573474423075646063656985),(1299,436899747295846425),(1300,8486475169637500305608),(1301,118211594469465),(1302,8486466158589753508040),(1303,13577312604388260962351),(1304,8486331036855090659496),(1305,74962440756647601322213550),(1306,13825204315),(1307,13208413754460270772294),(1308,824256049930616982),(1309,936862535235256395),(1310,1121523315976364201),(1311,1121529913046130869),(1312,8560329705974331457736),(1313,1058469622188753101),(1314,1080992019110232231),(1315,1612413468148555846),(1316,109416789780668749611425866),(1317,1117026313418997970),(1318,4464621032526035189812),(1319,120410617757883),(1320,69521536631065378811396296),(1321,15839617250),(1322,12765845008632473411666),(1323,8670983144970466771151),(1324,100949475365906288218857546),(1325,1040450275608510671),(1326,11806425144171730042905),(1327,109962371203209),(1328,136355885326525),(1329,436899197540089888),(1330,1878060425422651434),(1331,65288783476248604570755208),(1332,23823794182),(1333,896331460222980056011221336171),(1334,544987235649716256),(1335,3468267135425726201894),(1336,264944558653512676857186967592),(1337,1950092727538876448),(1338,1094495120404390089),(1339,423372453860278304),(1340,8486466158589753516232),(1341,1080993118353596618),(1342,8855495625552529318092),(1343,986407629500309702),(1344,940869492838205937824014409800),(1345,8670960626971927077021),(1346,4169455099202062680104),(1347,74962330121231253187920070),(1348,36574286084318489179586585),(1349,4169446102999400841278),(1350,13577312603838975057999),(1351,120960976576587),(1353,34155991687202664580775968),(1354,15827743316089871466576),(1355,1666456664415027250),(1357,11806461196059500052505),(1358,229255959904348),(1359,1711431637659377756),(1360,68625776815219043325679982822327705674),(1361,8929206035155875692742),(1363,972895730301067417),(1364,1044962121573015718),(1365,12322848430735546228806),(1366,1630361895557636173),(1367,6937420966373282454330931436748870),(1368,198465338834984),(1369,8523368657785053659340),(1370,14056855885013754511392),(1371,35062427860563494133268512),(1372,11843246596168608317472),(1373,1117026313419071698),(1374,14020070494803673833564),(1376,129207382007995),(1377,70124486732194071539032209),(1378,127008761258150),(1379,133606502392039),(1380,1855517135095595040),(1381,103366643761309),(1382,129205234262173),(1383,1441218408795824169),(1384,51681006321696),(1385,8634004018602950934590),(1388,940931148387079202435282485308),(1389,1657386792259428429),(1390,1657386792259280973),(1391,8929264583050610270409),(1392,1094477526137757862),(1393,121510733349021),(1394,3910943956098768789544),(1395,55497418992198156086805039802011418694),(1396,2039903),(1397,32644576221327636767703069),(1398,8560329705972183711912),(1399,1089973376687325334),(1401,136903762043084),(1403,136903761952921),(1404,73148867582310617599099087),(1405,136901614207129),(1406,1441185969578901536),(1407,175925820260384),(1408,2140056525022651834408),(1409,4280162592940142247998),(1410,127006881423459),(1411,134706416558269),(1412,65288746528717261354746001),(1413,75263602025646816876478609),(1414,129758144053347),(1415,1062978719843696715),(1416,842273747646120104),(1417,34760417753075723381891134),(1418,130306826453197),(1419,28454928443),(1420,1035946125889749142),(1421,1094478076094898330),(1422,1121529911972421813),(1423,73450729886136926427529384),(1424,9187573052624927908041),(1425,71636529436903901433528456),(1426,1022601344229814078840305811543),(1427,1044962122311327951),(1428,8486479672687237652682),(1429,1058466323519676623),(1430,1094498968963571890),(1431,11806195463339513217041),(1432,95664424280103),(1433,986399382491603098),(1434,1666395090622799925),(1435,6937391252185562137352696987500616),(1436,8929206035155875651785),(1437,129207784571087),(1438,1711434386572542012),(1439,224857711607857),(1440,13208413748962376736809),(1441,113643491678315715204898855),(1442,6368958884011645846577117779017768),(1443,75264635327071961598066839),(1444,121510599155912),(1445,127006881923177),(1446,940870701837821535947617566792),(1447,1094503916765667511),(1448,129206576603281),(1449,1121529913046393045),(1450,1058460275534569670),(1451,1040449725382910150),(1452,127008023118031),(1454,1666430276136091730),(1455,13208332681419164295238),(1456,133055538471123),(1457,8929264565456276480169),(1458,119861331779735),(1459,1058449279075868826),(1460,130306356682952),(1461,1842005786189193256),(1462,34155991763780352463994912),(1463,12618090910408166268950),(1464,12618090910408166268998),(1465,972895731106570441),(1466,12322934001327489499150),(1467,14352080331592878678034),(1468,129206979223647),(1469,1630397080600928354),(1470,4464639049123836264488),(1471,12765583798204147130397),(1472,3910970980995067895848),(1474,103366643802266),(1475,4169446089802912104465),(1477,114363102478511),(1478,851283145454321821),(1479,103916399558813),(1480,1441218405373222944),(1481,14020966698481713848352),(1482,213308745850927),(1483,123709890822301),(1484,51681006338090),(1485,222104838873135),(1486,102816485294234),(1488,113813011087535),(1489,119861331804371),(1490,1035927981598785678),(1491,124807925784691),(1492,1044962122311000233),(1493,240188780772735502628699062304),(1494,1121529913046163637),(1495,1040428282691272873),(1496,1040448076048335047),(1497,8966135553749580988598),(1498,1089973926376104090),(1499,1040432681274695830),(1500,13892706350),(1501,35063091988392191936053318),(1502,12987016787981905813536),(1503,1040455772025569454),(1504,131957301944492),(1505,1040455773166624934),(1506,986402131404865678),(1507,1040449725651321031),(1508,127007620407335),(1509,8929260061856581927062),(1510,11585037196439035723823),(1511,13651113095330943262802),(1512,129206173147179),(1513,129204025663563),(1514,164380478373928),(1515,72543814313632103021019278),(1516,1878064824006098994),(1517,129208053096635),(1518,1094498966815842487),(1519,616567892894588971334980010152),(1520,1067464173972308110),(1521,8855495625550381531290),(1522,8929210537655118815386),(1523,133055739773139),(1524,13651113095330943262770),(1525,423370803787333661),(1526,113259361722383),(1527,13577312602188029493265),(1528,14630527069),(1529,12986944728738331623453),(1530,1117026313418735794),(1531,10469777441),(1532,11806425148020893278240),(1533,13208386729564038815782),(1534,20065697798),(1535,2140029502325308669958),(1536,96768768688283),(1537,846779546095444138),(1538,130304678682797),(1539,93694038682141518159069203),(1541,136901614280855),(1542,133055739805907),(1543,842272098110234792),(1544,134155586650226),(1545,1040455773099507878),(1547,101716571013289),(1548,121510666354899),(1549,842269349196808334),(1550,1080977169931051089),(1551,9150566928848098377817),(1552,106691282672723124969152526),(1553,224308023312483),(1554,4464639043075850993704),(1555,12322906976431257542726),(1556,4543799557155107736773363735101585),(1557,1860050425496617010),(1558,6899893027718841974926),(1559,1089950282781990928),(1560,299616249703467686362427654176),(1561,1094495120404119727),(1562,747786514375139103323181146126),(1563,121510666248348),(1564,1080965627274182828),(1565,594274089419844137426158207116),(1566,123152886276113),(1567,972895731106365592),(1568,102816149790865),(1569,102816082632849),(1570,123709286916241),(1571,130304208887976),(1572,1085466478122492072),(1573,132503232192687),(1574,102816284008621),(1575,1099011913835569335),(1576,120960977551517),(1577,129207382007965),(1578,1058466322848104590),(1579,27716730939),(1581,13577348635934797389872),(1582,13577348635934797389871),(1583,179773641162792),(1584,134155586912370),(1585,119853948723275),(1586,34156102430726847872761873),(1587,136349643120727),(1588,990912328639144093),(1589,9187519004478375624876),(1590,1121523315976298665),(1591,108202698242195238399959087),(1592,8744693534779314937998),(1593,72846488535430073897320620),(1594,103916131229846),(1595,100949475365900790123339790),(1596,8929260079450915717270),(1597,990912328102273181),(1598,11812593819),(1599,6936696433977169379421),(1600,128648968003659),(1601,8265069165717538734161),(1602,12618554794363924963398),(1603,1053967119656853683),(1604,1080993118353195178),(1605,1058472370632253582),(1606,8634098664021563957402),(1609,13355924648408021327914),(1610,1058449279075877039),(1611,968375087236792473),(1612,222657614946376),(1613,74962366987671961165291689),(1614,1013431426757615773),(1615,73450729886136926427553966),(1616,134706416476340),(1617,111613048217770),(1618,13872496542763753201720),(1619,102816485367922),(1620,1711429987989159965),(1621,134154512908402),(1622,34156176195187894628286504),(1623,936862534497353898),(1624,299616854793530758437513265170),(1625,36272091640024608841080881),(1626,98967926202513),(1627,224306882388040),(1628,129207784661167),(1629,6126025544605040431963892701560870),(1630,9150679564477508575415),(1631,6863017558368784269427),(1632,127005875372207),(1633,36271648864101102483046444),(1634,9150666051479267631279),(1635,10847144907794660253719),(1636,1414224295198384181),(1637,34457559077345613054541851),(1638,940945655496914586780666634288),(1640,931042135182631542382517485616),(1641,50180425800181033961131493015947657256),(1642,833266548458487961),(1645,1914089222441812010),(1646,12987016787981838319633),(1647,113811266068650),(1649,120410483581073),(1650,1657386792259280913),(1651,1094498968896454834),(1652,3579087224650907090984),(1653,11437526291494759424041),(1654,8855504637700055998634),(1655,1855517135364096048),(1656,91276187042908412123127846),(1657,9150679559526484951190),(1658,8966176092743230144678),(1659,1058470171944542410),(1660,3579087224650907131951),(1661,111829881547431942942285874),(1662,508958438899179552),(1664,103366643802269),(1665,102816284008602),(1666,96768433020974),(1667,1711431636585504828),(1668,113260167282749),(1669,108202661326189092844003375),(1670,1121523314097201318),(1671,1103503417291497651),(1673,1121524414548639913),(1674,4169387533112218869792),(1675,12618469225971206258775),(1676,2914855805465093472273),(1677,34156139337732942140399648),(1679,131951865233469),(1681,806196014372839450),(1682,8855495615104014434446),(1684,6491118844266153455190125421264910),(1685,1116992769454735392),(1686,436900295977967656),(1687,66498483964537087903039633),(1688,584374197137547170308611612812),(1689,66498779112442267255906444),(1690,66196547657538609962229900),(1691,55617266144289887205113992),(1692,534850550051491076043279876240),(1693,1094492919233421465),(1694,65288783476248604570755222),(1695,297140974715045566830726447156),(1696,4464621024276342235168),(1697,111225640025564664534827056),(1698,7674566196924947480712),(1699,8855495613456760275114),(1700,13577871057889954422831),(1701,1044962122311082153),(1702,4243174508307478405146),(1703,3210084779834510278671),(1704,102816619585650),(1705,1080992567254687822),(1706,1950092727538876464),(1707,75263491412736369298186390),(1709,111829881506892948957519927),(1710,62871558931740610635374734),(1711,126455515504777),(1712,1053962166686457949),(1713,124259109585010),(1714,6493974576207536177288),(1715,7969817691493806317718),(1716,936862535504150543),(1717,34759827421229969580376070),(1718,13651707570481151828023),(1719,931005871798913197877985361976),(1720,931005871798895159290219675704),(1721,11142887365099632590862),(1722,8855491099955487432747),(1723,574459795310133834048288792727),(1724,8855491110955570561071),(1725,131947905556559),(1726,127558852591655),(1727,127006881423399),(1728,1080947480969617441),(1729,10201341985),(1730,8855473044873370263623),(1732,127558852329543),(1733,16241336437),(1734,114856808354500720858873916),(1735,56826155070416369027842188),(1736,8966153572544257908890),(1737,1711499815500349500),(1738,1058472371437617359),(1739,73451099037210425460940954),(1740,34155733495850322625019936),(1741,8154384211972057055372),(1742,8523418197380820164758),(1743,1008927827197329617),(1745,1040450275608486038),(1746,129207784521915),(1747,36574175471425635465281592),(1748,134706416271539),(1749,120410953375858),(1750,119310837670039),(1752,73148498557335158211854489),(1753,13577312603838504894481),(1754,4280153590688689913918),(1755,1040455771018895529),(1756,114856808282388700995469372),(1757,8855504637145870639246),(1758,74962256293718160435380270),(1759,127005875372078),(1760,1058472370632253615),(1762,8855491117552640426031),(1763,1117026313419055319),(1764,70124486750212318741971080),(1765,119857236893723),(1766,111612242813070),(1767,100617126535337),(1768,11142342361366476963878),(1769,837753100084658209),(1770,74962366969657562588635290),(1771,9150679561725776683162),(1772,131957167612079),(1774,9150679561725776683165),(1778,1058472370632253585),(1779,120410080870557),(1780,7674638256169058181262),(1782,16644964449),(1783,56523849801454888566390798),(1784,12550627356),(1785,1950120764816875552),(1787,11745411121),(1788,56825306493165181198278796),(1789,62871558931738411075223692),(1790,8671005662968670707854),(1791,74054823978158554413744268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c49281e118f9 0x37b4035810309de 0x18c008898e823f 0xc4024894f1a6a) (w 0x3846f681e10df2 0x13bc4928d8300d6 0x2f4081811f17ee 0x40e081811f17ee)) (q (w 0x338a08fc3f71ad5 0x40c3ea43ed879e 0x13c4da889888eb 0x100438f45b386b6) (w 0xd644c589dc8b83 0x1dde51a87c88ee7 0x1e6e0b082af12f5 0x10ce21984371775))) (q (q (w 0x6e221bc4770be9 0xaec42d479f938a 0x1eb23d2c7d30f52 0x254c43647bb8576) (w 0x12bc15788e48fb3 0x12c4d687d10f86 0xb3c44c84ab007e 0x8b2400cae106b6)) (q (w 0x2fd240ac279048a 0x4cc124810d0c5a 0x6e404588151002 0xb3c2d941338f7e) (w 0x14743e781330b67 0x1f8c3cd87c28267 0x1efc44c803f0096 0x25644dd81ef06b6)))) (q (q (q (w 0x23a409987cf0b66 0x26b450e87c28267 0x12bc3df8a3104aa 0x15f42c1859f0216) (w 0x9425684ab0ba6 0xb3c5078d951bca 0x1dd41ac8dfd009e 0x26ea099c1b90266)) (q (w 0x4cc47447758ba6 0x1e6e3168a4a8267 0x20060dc862d1b8d 0x2ba42fa810f1a8d) (w 0x1294265895b0bb2 0x200428e8a4306be 0x17d609984030372 0x1f343e88d490af9))) (q (q (w 0x28dc426872b1302 0x92412286150faa 0xbfc28885f50b9e 0xcec4da802312b6) (w 0x132c17e87d10f9a 0x114c420835f094a 0x200428e8a43138a 0x4ce09984030372)) (q (w 0x113419dc71f073d 0x292a2fac1b908ee 0x200623f847716ca 0xffc227871f1231) (w 0x99c65648158372 0x180c30085ad022e 0x216449b892d0c42 0x1acc35a884d11fa))))) (q (q (q (q (w 0x189c17586af0d62 0x67a359c1cb0a86 0x1acc08882a7006e 0x3f400a81e902ae) (w 0x1f440dc87bf0792 0x90c2cc867101c2 0x1ddc0dc850f1676 0x16b46fb884a806f)) (q (w 0xf343018753126e 0xdc2a1826d0752 0x10345a987d50ac6 0x177c17f831105f6) (w 0x1e6c1038249048a 0x17744f185d508a2 0x1f340dc8801102a 0x21c3c887d10eee))) (q (q (w 0xcea01bc13311aa 0x6e41ff8157889e 0x1d2c66882e6833f 0x1c4442686b90e56) (w 0x150c1368a370677 0x18b43df87d50396 0x1f340dc86271bb2 0x2a4a2b1c7d10eee)) (q (w 0x158a2ccc54304da 0x17d40cf845105fe 0x17d6288851d06ba 0x21c3c88777006e) (w 0x67a01bc13311aa 0x24e438f844f1382 0x23540dc8777006e 0x6e449c879b0266)))) (q (q (q (w 0x1e443bb85f5006e 0xde09988d5010e 0xe7a0cfc6270b31 0xffc17e83510892) (w 0x235401b81b91366 0x1d406e45998266 0xe1c07d859b0336 0x6e43e885070792)) (q (w 0x143c26b83c881bb 0x1efc103801b01ba 0x26ec50183a312b2 0xbf41a885991716) (w 0x1f440dc89b307fe 0x37609988d5006e 0x114c103847f086d 0x2cec06e85dd0baa))) (q (q (w 0x4cc46a80370372 0x1c7c1ff89b081bb 0x158c3c843c9877e 0x13c3ba84530902) (w 0xd741cf83a305fe 0xf2406e85110a3a 0x6e409988d5006e 0x1f4201bc1330eee)) (q (w 0x3763e687d3128a 0x2f3a099c58510c1 0x21dc3a5843b0ed6 0x24bc4b7843310ce) (w 0x10ce3ea85430fa6 0xdc0dc862d0f8e 0x2be43e787d10f9a 0x23a446a80370a3e)))))) (q (q (q (q (q (w 0x10ee0608be4886f 0x55a219c4330f9d 0x55e0dc84a507fa 0x180417f83eb1455) (w 0x1dac42c8a37179e 0x144c3ad8761109a 0x7ac25245638a86 0x29ac289878c83d7)) (q (w 0x21344a187bf146e 0x1d2c0e081cb03aa 0xe7c4cc88c105fe 0x3743c8834104da) (w 0x1ddc3e684590902 0x16660dc87d10b0a 0x2e2a2eac62d0fa9 0x3040ab8bcb0e3e))) (q (q (w 0x6e448d84ab07fa 0x55e1ad8437006e 0x12b22eec5631579 0x1414501839f089e) (w 0x55c1ad84370372 0x17d44d982fc8beb 0x6e40ab84cd0996 0xd542524157886e)) (q (w 0x17d60dc844b138a 0x1cac4a1892f13f1 0x2f3a359c5850b4e 0x1cac252876b07d6) (w 0x178435985a70682 0x1f4c3e785850a86 0x70408987988d67 0x1b24176852b0f7e)))) (q (q (q (w 0x1d4c07086b9109a 0x180c28787550e96 0x1784359826d0752 0x1e4431687d50a86) (w 0x6e431380870bea 0x144c3e88585086e 0x1f343e780370fa6 0x2f3c4ba88668beb)) (q (w 0x116423f87d50bc2 0x17845dd447f8372 0xbfc31687d50a86 0x2c641f5847f08aa) (w 0x1f4421b81b90bea 0x1f3c01b87d30a26 0x17720abc1570f9a 0x12bc2ea847f8bc2))) (q (q (w 0x1f443e787d302ae 0x10dc01b81b90f9a 0x147c4c884aa82af 0x29ec0ab803706be) (w 0xdc28f815706be 0x177623e8b3882af 0x6e423b871f0b31 0x1f3c3bb8437006e)) (q (w 0x36c22ccc1570faa 0x9b415387910542 0x90c070886105d6 0x6e4313850f1406) (w 0x1cdc35c81cb0eee 0x17d63e687bf18ba 0x67c30180ef185d 0x2920cfc54304da))))) (q (q (q (q (w 0x9d44d880170846 0x1b263c880871a72 0xefc38f850d033e 0x21642fa83a9079a) (w 0x1efc0e58c5d0e5e 0x6e43bb85dd0f9a 0x24b43838c5a8beb 0x6ec17f81130382)) (q (w 0x13c12183a5037e 0x180c0ea8c2e8e0f 0x1b242a1826d033e 0x14342d3872f10b2) (w 0xea41e683bf0e3e 0x17742cc85f50e0e 0x6e401b84370eee 0x16143e687d50a86))) (q (q (w 0x67e0ab87cf0fa2 0x1f540cf84af08fd 0x1f4c3e887cd086e 0x6e431687cf006e) (w 0xefc5f0859e833f 0x2cec4ca89910aee 0x55c3bb819f06ba 0xde01b851f0372)) (q (w 0x169a0abc1bb0f7d 0x2f3a0cfc56d12a2 0x15f221bc585137e 0x2054228450d8d56) (w 0xde49a80368b33 0x17761aa80c10955 0x17d6313826d0f49 0x1b261ad8a030955)))) (q (q (q (w 0x1efa383c2af0f85 0x1b2446a4775825e 0x72c0d5478d91d2 0x2b1447a87bf0226) (w 0x18942888767198a 0x18b43d482bb0d4e 0x1f3c1a0803f0b0a 0xc4c4ee839f074a)) (q (w 0x133426584cf05fa 0x189c3e8878d095e 0xdc47488d50372 0xda3c6c1b90c5e) (w 0x2a1a3cdc78d16b2 0x37ca3d2c4030892 0x16a43c8873704da 0x14dc22a8541010e))) (q (q (w 0x20060e5878d006e 0x3fc2cd8a5f1645 0x8c00e8d79070e 0x17741aa8aef0956) (w 0x200418a844f05fa 0xff42908cc50f7e 0x38428589f30806 0x16143ea878d006e)) (q (w 0x1e6c0dc87d10f9e 0x11f43d289f28a17 0xdc285850f0f4b 0xbaa285c1b90f1a) (w 0x72c35c8aff0f76 0x17842e387bf0e86 0xa43e98511123e 0x100c4c880bd0046))))))) (q (q (q (q (q (q (w 0x2b0425284ab07d6 0xdc31380e106be 0x17c07147bb8f1a 0x8c00e8a5f0bea) (w 0x112c2018aef017a 0x1e442ee882b1486 0x1164240847d138a 0x6e428587bb0a1e)) (q (w 0x142e3ea87d10f1a 0x24dc2fac1cb0b51 0x14dc3b187bf0a82 0x14842c28abd198a) (w 0x1f543e880370f9e 0xadc52647bb8fa6 0x180c30f862308da 0x1dac3a5875b0c0a))) (q (q (w 0x1eec53d85110b8e 0x12843c885e104da 0x114404387d307d6 0xbf418a84551082) (w 0x12bc26684cb138a 0x6e43e887d50a16 0x6e4316878d006e 0x2a22236c79b0eee)) (q (w 0x18bc236450b8c4e 0xff44f9446d8372 0x23a43bb82fd0996 0x6e41e583d707a2) (w 0x2f241f143d188da 0x1f0c47a85dd0356 0x2fb42d587090e6e 0xff43df8c45135a)))) (q (q (q (w 0x14844f98585198a 0xea401b86270f9e 0x11b431683d10fa2 0xf5e3bb88e90372) (w 0x15f428885830ea1 0xfac0148991055e 0x2b0425284ab0f86 0x1f542f083d706be)) (q (w 0x1f4c3bb81b90c5a 0x1c2620189f287af 0x14143bb88e907ae 0x1c7a1ebc46d0372) (w 0x35fc2d6475187fa 0x1cfc47a89370356 0xea401b86270e86 0xfc3df877b08da))) (q (q (w 0xd742e3894d1742 0x1f5428885210bc2 0xc5c1e6862d0292 0xfac3e983d10fa2) (w 0x11b41df89c514b6 0x1e3601b83d70372 0x1884157843b0f85 0x222c396839911fa)) (q (w 0x1f3c2908585136e 0x23541e280370752 0xf5c1e6877903aa 0x17841e887d108da) (w 0x6e431687d50fa6 0x1b1c355873e8e5b 0x12ac1f585110b8e 0x1cb45bc888714fa))))) (q (q (q (q (w 0x1de43e981d50bc2 0xf341d4862d0faa 0x6e423683d7077e 0x1e341e887d111aa) (w 0x296c46f8c0c87a3 0x11b40dc8501006e 0x1aac46f88d48d57 0xf441eb846d0372)) (q (w 0x27141ff8a5a87a3 0xf5c1df80370e3e 0xde1e881b908da 0x1c7c46f84011235) (w 0xf5c1e8803711aa 0x2d8a01bc46d0372 0xdc3e0415382a6 0xf5e31388ea87a3))) (q (q (w 0x11b647487a50371 0x14ee2a081130a75 0x1aae313884f0c41 0xc540608b85177d) (w 0x27cc1fe85dd05fa 0x1aac15382af0f86 0xdc236850f01c2 0x18b43ea825f0bc2)) (q (w 0x16141e888e90372 0x27ca236c7d10f9e 0x1d2c3b58bcf07d6 0x11b43e685430c06) (w 0x18bc3e887cf0a42 0x1f5412f87d30bc2 0x11b61e881b90c5a 0x290c3a583eb1855)))) (q (q (q (w 0x6e422c89c50c0a 0x1dac1f5886c8d57 0xba403c86af08a6 0x1aac28780e107ae) (w 0x6e431381f9055e 0x171a1ebc25f0bc2 0x2b043e146ab92a6 0x1f5423683d70e5b)) (q (w 0x1f4c47481b90c5a 0xcdc29b43d787a2 0x23a42ee82fd062a 0x1f0c35c88b888db) (w 0x1f344db846d0e6e 0x1f54359825f03aa 0x31143e887790c5a 0x14844f983fd0912))) (q (q (w 0xf4447481b90f9e 0xf42236c3d70752 0x1f6445c448984be 0x754396825f03f2) (w 0xfac1fe8c450ef2 0x18bc3ea87d113e6 0x1f4c47481b90c5a 0xf5e23683d707a2)) (q (w 0xf5a236c25f132d 0x279414f46b38d92 0x67a396c2a70576 0x7aa0cfc5850a26) (w 0x6e435983bf0f3e 0x6e4359875107ae 0xe6421d41eb87ae 0x1e6e1ad843a8f1b)))))) (q (q (q (q (q (w 0x14841e2878d1115 0x7ac0dc86b30796 0x2a3c21b478d87ae 0x10cc2a1881b033e) (w 0x1acc1e587d10752 0x1f546c583d70372 0x1f4a0cfc1eb0f9e 0x1e343e387c308da)) (q (w 0x1f541e8819f0f9a 0x2f442d5419f83d6 0x1cfc47a89370352 0x3552219c6270e86) (w 0x7bc3e187430e5a 0x10f44cb85c703aa 0x1f1c12f87d30ef2 0x221c57c83eb0a22))) (q (q (w 0x189c3ea8d8b033e 0xf2c3e883d1079a 0x7ac1eb81b90d66 0x21da0cfc1b90c5a) (w 0x17843bb80dd0de6 0x1f4c3e685130fa2 0x2ab4191887e81bb 0x21344a185291682)) (q (w 0xadc15c86030e96 0x158c20a862104be 0x150c28980dd08fe 0x1f440a485850f9a) (w 0xf443bb88d5126a 0x1f3c3e987d50bc2 0x2fa206ec521033e 0x1dac42c852b1686)))) (q (q (q (w 0x169c395872f109a 0x16143e685430a26 0xea41e587d10292 0x6e43e7852101ba) (w 0x17841e8877711aa 0x3760cf87d30faa 0x23820f5c34f1389 0x217c3bf434f86ba)) (q (w 0x217431082e30a16 0x15dc2c0858302ee 0x24b408e87bf10a2 0x1ae442688fd138a) (w 0x1d2c3a6826305fe 0x219c3c8839f0eaa 0x6e422c848103d6 0xf5e3bb83d111aa))) (q (q (w 0xa9c1578c950f85 0x228c17481c10f7e 0x180c3aa86b905da 0xf5c28780e104be) (w 0xd3c3e6851f0a86 0x6e4313862f0fa2 0x17841e8877711aa 0x67c06e87d30faa)) (q (w 0x10de3cf88d487af 0x1efc01f89ad0865 0x171c1ae8ba1129a 0xc5c52d851107d6) (w 0x1ddc3e988d50292 0x10ce0cf84370fa2 0x1de221eca050f85 0x24dc2d6846d83aa))))) (q (q (q (q (w 0x150c12f86030ea6 0xefc3e884330f9a 0xf5c1d483cb079a 0x6e43ea85e101ba) (w 0x67c1e887d30eee 0x1a6c0ac850c81bb 0x4744d6823f0d0a 0x1f343e883d10c4e)) (q (w 0x6e431680dc833f 0xf5e31787d081bb 0x23a2219c70901b9 0x1e4c3e3450b8d92) (w 0x1f0c63487a88a1b 0x1ae442f88b901d2 0x10040ea89b70e6e 0xea41e6871f0ef2))) (q (q (w 0x18bc3e8825f0a16 0x23a41e887cf0faa 0x18b406e81b90866 0x170428545638372) (w 0x158c21988e9110e 0x2382219c0dd0372 0x142e0dc89c506a2 0x292c22489171119)) (q (w 0x1ddc23b850b0a3a 0x23540dc862d01ba 0x20743df450b8866 0x2d643e681330ac7) (w 0x143c3e880e10912 0x18b43ea850b0c5e 0x23543bb80370372 0x176a099c4330f9e)))) (q (q (q (w 0x189c11e860303de 0x1cbc34f885904be 0x1f542a185a70e6e 0x1f3428e862d0b0a) (w 0x27141ff807914b6 0xefc38f83c90fa2 0x1f3c09983a90796 0x23541e887770372)) (q (w 0x292a099c0dd0866 0x1d2c4268a370a22 0x1f3417f84491332 0x1e44470839f04c6) (w 0x1164240847703d6 0x1f443ea80dd07a2 0x1ddc31681330c5e 0x7ae21981b911aa))) (q (q (w 0x15f43df858310c1 0x1f4401b8243103a 0x143c24480e10c5e 0x1f340dc862d0faa) (w 0x1ddc09981eb069e 0x4cc1ae843311aa 0x1f520f5c4330eee 0x11260dc862d0912)) (q (w 0x67c285cdd90f7d 0x114452d83990892 0xf2421b83ff00f2 0xf2c1e683bf0e3e) (w 0x1ddc09981eb0752 0x6e406e843311aa 0x8fc29d860281bb 0x1d9c3b0869f10b2)))))))) (q (q (q (q (q (q (q (w 0x1f4422a8abd00f2 0x6e4313862f062a 0x1f3c1e880dd095e 0x11fc3e641338bc2) (w 0x1f543e88133033f 0x1f3c224862d0c5e 0x27143e984af0a42 0x37426584cd05fa)) (q (w 0x25c459e41338372 0x7bc0fc875b0f86 0x14442e3895f0ed6 0x1284251807914f6) (w 0x12bc228845507d6 0x178426689c507a2 0x1efa0f5c0dd0372 0xd7c53d443386de))) (q (q (w 0x1f540f583150a3e 0x4cc224862d0c5e 0x132c26687d305fa 0x180a099c1b901ba) (w 0x1a7c3a5823d1416 0x14442948711109a 0x292c3e8825f0a86 0x1f34316862f0faa)) (q (w 0xbf442082ff062a 0x132c31383d1138a 0x6e426689bd00f2 0x4ce099840301ba) (w 0x3740dc84cf0f51 0x1d342c28a9c83d7 0x150c57c86030f9e 0x23a425787cd0a3e)))) (q (q (q (w 0x4cc3e880dd1b16 0x16142a08964886f 0x277429087cf0a6e 0x1f4424484370626) (w 0x237c2578d8b126a 0x132c26682fd11d2 0x175409981b901ba 0x6dc3df44378372)) (q (w 0x144415d86a68893 0xe7c1a084a11496 0x23a446f84af0626 0x7ac26584cd05fa) (w 0x24d43e88585086e 0x7ae06e81b90266 0x1a9443a84390f8d 0xbfc2d987bf023a))) (q (q (w 0x122421b88e907a2 0x4cc3e887cd0a86 0x292c250839f0873 0x132c3e781eb0a3a) (w 0x6e447480dd11be 0x4cc49a87d5086e 0x11fe121857c83d7 0xd644ee8a1f0871)) (q (w 0x237c266893503d6 0x10dc0dc88e901ba 0x6e431681330faa 0x1f440a4819e8267) (w 0x12bc3e78521126a 0x23543bb87d30faa 0x2cea0cfc13301ba 0x1ddc0cf834f0a3e))))) (q (q (q (q (w 0x6e4282813311aa 0x7bc351419f81ba 0x20742ef87bf0bae 0x14742a1825f12ca) (w 0xdc2c28b590f9a 0xf443bb80dd095e 0x1f3c46a819f0faa 0x141409989350fa2)) (q (w 0x29ea0f5c0dd0372 0xd3e49c8a4b1396 0x4740e5833b0a55 0x158c12f85430c4e) (w 0xd3c288851b0f9a 0xdc0dc862f0fa2 0x23543ea83d101ba 0x4cc3bb81eb033e))) (q (q (w 0xc442cc89b2806f 0x67c0dc803708fa 0xde099877711aa 0x15f412081791661) (w 0x21bc38885830d3e 0xe640f78543146e 0x11442ec87cd05fe 0x10a403c85110a36)) (q (w 0xf243e8834f07fe 0x14041e583c50e3e 0x67c0f580370752 0x3740dc86270faa) (w 0x4cc1e8877711aa 0x1ffa01bc1b90c5a 0x3763d687fd1952 0xb9a099c1751749)))) (q (q (q (w 0x8ac03b419f8e62 0xd8203bc0a50156 0x36e441140a586ee 0x23f4375849b0373) (w 0xdc69541eb806e 0xcee56987c88457 0x3bc3c8439987d6 0xf461f08d9e8793)) (q (w 0x2bf2078c0f10f95 0xa1c4d743e18592 0x1bbc3ad857109d6 0x2c5c45288690e66) (w 0xa1e01b85850592 0x1d920dcc2af0371 0x1f441d989af152a 0x10de3e78037055e))) (q (q (w 0xdc1648d2305dd 0xe0449c84de8873 0x1362244cac70a36 0x13ea251c2f705f2) (w 0xdc1da80431842 0x47434381ac8997 0x16241fc44cd806e 0xe04127450189ce)) (q (w 0x1892127cac70a36 0x233405a85e70a02 0xcec21c84e311fa 0xb242df8a17114a) (w 0x1f2c3ea80370f9e 0x12bc3e282af0862 0x22e229dc62b0a03 0xc240c585290bf6)))))) (q (q (q (q (q (w 0x189427389ef0e4e 0x233438580b50bce 0x138c4f686b911fa 0x285c452876f0872) (w 0x1f143ea87cd0cd6 0xdc16482af0f96 0xddc2bb85110ac7 0x107c26c83630702)) (q (w 0x15ac1278a2907d6 0x128c2d084af0a76 0x14ee3e4862b0c5e 0x36322ccc5111575) (w 0xd1c14345b3855e 0x17063e887cf050f 0x309a2edc0370dd1 0x1d6c228890f05fe))) (q (q (w 0xecc2ed89af07d6 0xad405984388c4f 0x12bc2e087c48167 0x14ec3e845c18a76) (w 0xabc51184388d0b 0xc7c54246a3895e 0x17a42f38acf172e 0x1ae425786250c46)) (q (w 0xb2450b88fd0cd6 0x1a1435182af006e 0x139c5be46858faa 0x1f4456787c50f96) (w 0x19ac35c86250c46 0x22944668a1711fa 0x1a8e15780370592 0x1f52353c6f71779)))) (q (q (q (w 0x14ec25786850d46 0x2e5c12746858f92 0x1a142e08b210912 0x1d1419583028d47) (w 0x14440ac828b042e 0x138c20b85770afa 0xd0c1c082af0ed2 0x1f343e887cb0682)) (q (w 0xfac20f849909b2 0xdc2fb82c9095e 0x18b425187c51452 0x1934375870b0b82) (w 0x1a8c3358a170ede 0x1a1429d82c90b7e 0xbfc5824303806e 0x24dc613856d151a))) (q (q (w 0x1d6c3b1890f1286 0xd1c4d785850766 0xc0e18187c88a77 0x170601b82c90c95) (w 0xc0a342c0371541 0x1d6c68346a38a06 0x10de21b87ca8d67 0x1f24351824f0a01)) (q (w 0x16cc0798ab48a03 0x16ce01b88090f2e 0x16ca374c88f105d 0x1404243862b086e) (w 0xc0c22c84af049e 0xb2419d45018d46 0x16ce28e8a4b07d6 0x179c27383f90ac5))))) (q (q (q (q (w 0x10e427188cd016a 0xb242df87cb114a 0x144421882af006e 0x1f542b585a10aee) (w 0x1f3434487d0816b 0x1f5416480b50f96 0x116425787c5006e 0x1f241bb838106c6)) (q (w 0x109426c84af0b66 0x2d628086a30606 0x12bc3e2862b086d 0xc0c05a86a308b2) (w 0x16441d985c087f3 0x2e4c312813d0316 0xb241578aff07c2 0x1c0435c856b06c6))) (q (q (w 0x116427c86f711fa 0x1f2c6c18037095e 0x2d424383f90f8a 0xc0c21286a309b2) (w 0xc0e2c2898c816b 0x27e21fcc7690fa1 0x284c3d04437868e 0x27ac466882d107a)) (q (w 0x21c221cc037114a 0x140601b881f183e 0x158e5de86850de9 0x1f122d9cbf70f95) (w 0x72c17345c19af6 0x1a8e6c187ca8d13 0x1f32379c315177d 0x288c1464709946e)))) (q (q (q (w 0x1fa451387968e5b 0x281c1058a328e5f 0x1eac53687d48e7f 0x18bc26d474d806e) (w 0x292c28884368ea7 0x176c3ad83eb1286 0x1eb43ff82bb01ba 0x29da06ec7f30ffa)) (q (w 0x1ef23b0c0370312 0xdc68f87ab1a82 0x1ac447e8d928ec7 0x1d963e881cb05d6) (w 0x3963c880e50f51 0x285a3b3c9010675 0x1edc1a3858514ca 0x300c0ac8d090576))) (q (q (w 0x347c15381c10f7e 0x24043b0874d0ec6 0x1944163474d806e 0x1d86482812f189a) (w 0x1d843df892b0ec9 0x1d341058905054e 0x2d43a980dd09be 0x375a3b0c4db095e)) (q (w 0x14743a6820b091a 0x1d4c06e84df0ec2 0x39426d84af016a 0xdc3ae8d8c891b) (w 0x1f443ae8ca88e9b 0x29223aec0370f9e 0x36d44f589a90bbe 0x1ee43b0c347142e))))))) (q (q (q (q (q (q (w 0x24043ae87af0f6e 0x14d418d475d806e 0x21c129845519e6 0x1234240875d0416) (w 0x30dc05a84af01ba 0x32a206ec75309b6 0x1eb43ff843712ae 0x1d72246c7f30ffa)) (q (w 0x24e4288848d189e 0x1d4c06e841f0852 0x1f0a06ec0b5095e 0x107c528448d816a) (w 0x1d7634381a88ea7 0x12343b1c17b0af9 0x1d4c26f838106ee 0x37461b84db0912))) (q (q (w 0xb345fc40dd8f92 0x137e01b87608913 0x1df23a9c8d30911 0x3723b0c787023a) (w 0x132a06ec4db0c5a 0x1efc3bf87f9068e 0x1242265c7f30ffa 0x124625184250c56)) (q (w 0x1f0a3bbc209181d 0x37406780b51a02 0x2024409872e8efb 0xdc32587ca8e5f) (w 0x1efc0e0875c8eff 0x1674639475d806e 0x564104875d02de 0x2fb426582a1053e)))) (q (q (q (w 0x38405a84af07a2 0x37431780cb019e 0x10e21e8c92b0f7e 0x82c61f872f07d6) (w 0xf4407c87c3053e 0x33c07080b5095e 0x374317862b0196 0x1e0a1e8c77d1256)) (q (w 0x140412f80f90e92 0x1fdc4148b1b0fd6 0x1df449587bf07a2 0x38405a84af0c56) (w 0x37431780cb019e 0xdc34343d1806e 0x72453187848873 0x10e415081590352))) (q (q (w 0x1efc22c84af0996 0x132c438881e8997 0x1df449587bf17da 0xf4422c849101f2) (w 0x33c07080b5095e 0xdc06e862f0196 0x13ac02086388197 0x243c46b83930932)) (q (w 0xd1c1da84fb0dea 0x1063e78779006e 0xa7a1e8c7cb0f8a 0xf42248c2a10eee) (w 0x37431780c5095e 0x5d446343d1816a 0x94c57080871392 0x332a265c20b025e))))) (q (q (q (q (w 0xcec112850188d2 0x1e62112c6eb0faa 0xafc15e81110256 0xf442cec1e11a02) (w 0x24921e8c0dd091a 0x18bc24683d10b3a 0x285a1e8c7c901ba 0xeac1d78871044a)) (q (w 0x10c43e280370efe 0x18bc49587cb0b7e 0x2c6a112c4af07a2 0x8922cec8a10052) (w 0x1405b42258c56 0x1e417f823f072e 0x18e601b845308a2 0x218c43583631961))) (q (q (w 0x139c037863908b2 0x191c36983eb09d6 0x18a44f586eb0dea 0x97c50b88690ede) (w 0x1f3c3ea87c1068e 0x211401b8d830862 0x3142df84af0fae 0xf4411280b50f8a)) (q (w 0x5444a743d181ba 0x44464d814b124a 0x33415e82bf054a 0x1f0c1e8820b0b3a) (w 0x37431782250196 0x32e31587c9016a 0x3752112c0b113d5 0x12bc3e187670176)))) (q (q (q (w 0x292c1f580dd016a 0xf46065851d1272 0x24ac28e83991495 0x147449c84af07a2) (w 0xe6451440cb8196 0xf465b2860e8733 0x3092065c62b0195 0x1d6c21b861f13b2)) (q (w 0x1bb446b89370e66 0xd1c2ed84990572 0x2aca275c0370b0a 0x183e26a84d7193a) (w 0x1cac3ad85f91519 0x16143908943119a 0x10da2fcc0370766 0x183c3fc85f90b32))) (q (q (w 0x1ffc40184eb07d6 0x148c25787f30ffa 0xa7c3758a5489d7 0xdc3a682a7142e) (w 0x126c42b8ad88b33 0x21a437588fd0d5e 0x27ac41e8839142e 0x174c5cb831f0b32)) (q (w 0x166601b83eb095e 0x4ac2fccb8f1a01 0x2acc2cc8b97158a 0x135426585031202) (w 0x1f5c2cc44cb89ae 0x6a44328cee8b33 0x5444a789ad17da 0x56464d82551872)))))) (q (q (q (q (q (w 0x33c3df82a50222 0x2ec15382bd057e 0x174c2cc859d1256 0x2e5a0a8c4cb0c1e) (w 0x132e0a884cb0de6 0x132c5038a610b39 0x32c275863102a2 0x20e20a8c0b501ba)) (q (w 0xb8c4db44cb8766 0x250c466872b177a 0x58a275c3b30e42 0x15c428b87050cfe) (w 0x161415c84eb13f2 0x1ffc3fc83470a76 0x68429187f30ffa 0x10dc4ab89ae8b33))) (q (q (w 0x1f42307c82d105e 0x2b22b1cc810ac6 0x360c31cc27d001e 0x4443078563124a) (w 0xa9c06882bf019e 0x18b42578b1d1a02 0x33468145638a22 0x1bce2e98d010d0f)) (q (w 0x166437985630f89 0x158e25785bf0c5a 0x15bc15c81d31601 0x23f45c982e905da) (w 0x1bd437b86b91286 0x3cc12e84f90e02 0x203c3f487970596 0xdc404880d1aa6)))) (q (q (q (w 0xfc60e821a8e43 0x2246c1802f03ba 0x334088860f175e 0x340415382bf0526) (w 0x182c1c185d90e42 0x158c22c848715e6 0x1bcc58e85110342 0x12bc2df862d0b32)) (q (w 0x4bc3068ae08437 0x1664379821b189e 0x86e25785bf0c5a 0x4422b1c12b1a19) (w 0x2eb468082bf18da 0x16fc25785990436 0x18b406580a5016a 0x18d210dc0dd02a2))) (q (q (w 0x10dc0e583b309d6 0x1ff43ff87f90f7e 0x9f461f44eb8fe6 0x44448285cf0c2a) (w 0x1674565816f163a 0x144427584510a62 0x32c06e862d0436 0x16660a884af016a)) (q (w 0x1e5c0798ab914b9 0xdc404880f0fd2 0x10dc38c88a28c17 0x10de416882f073a) (w 0x1fbc41c8a5d0f41 0x1bd435c89431926 0x38421b84f90e02 0x2ec1508d8f02b2))))) (q (q (q (q (w 0x10de01b84590a22 0xe5c1ca83470995 0x260c68d4397806e 0x1efc21b860a8997) (w 0x2c7431684af0b3a 0x2bcc1c1848708b2 0x86c28884eb0b32 0x32c06e81510c5a)) (q (w 0x241221bc4af016a 0x144427584370ba6 0x32c0a8862d0436 0x1cea21bc4af016a) (w 0x9461d89ad17da 0x1364152837b02b2 0x13ac61f841f0ba6 0x183c6c187bf016a))) (q (q (w 0x37ba2ccc4af0a22 0x3c4d6892517da 0x9f430a80ad0b9e 0x1f142af87bf0b32) (w 0x12bc28880b509d6 0x2374096824a84fb 0x13ac13e85998416 0x9f625780b50a22)) (q (w 0xdc2ec85df156d 0xfc17f83968c1b 0xa4c044802f08ae 0x1bd448782a70c1a) (w 0x20e21cbc03709f2 0xfac5d583470912 0x13e438086b9072e 0x183c01b82a71b06)))) (q (q (q (w 0x9f422c84870c16 0x34c06682a7014a 0x16643df80cf01a2 0x10dc15f82bd0222) (w 0x374316851109d6 0x54425780b50196 0x2494020427d8436 0x374c24386848083)) (q (w 0x16144db8d1b0e56 0x1efc1a381cb0766 0x1fcc3fe87ff0ff2 0x10de3a989ae872f) (w 0x30fc2e88d4b0c29 0x277c02044eb8abe 0x157c29c8143028e 0xa84012816f0222))) (q (q (w 0x18b406284af0176 0x72c5b64041975a 0x1f1402087ca8b33 0x106257862d072e) (w 0xfac4928639187d 0x20bc08885db086e 0x1e222e8c7bf105a 0x346461d878b0c4e)) (q (w 0x142306c159004a 0xa9401784eb0c72 0x30ec492860c89d7 0x174408884eb004a) (w 0xafc15387bf175a 0x33c15f8bad18d6 0x1f1402080cd01a2 0x18b41cb838306f6))))))))) (q (q (q (q (q (q (q (q (w 0xfe43e54041895e 0x11643eb87bf0c16 0x18b425784870b3a 0x1ae424487d089d7) (w 0x1f2c6c184f90e02 0xdc24384590f7e 0x82c1e889e28ba3 0x13ac15385d087a3)) (q (w 0x24e426c83970082 0x544316821b04fa 0x29406e80b5095e 0x316a020c7c90196) (w 0x1264376893705ae 0xd1c2c285db13d6 0x1ff43ff88030ff6 0x29601b84af0fe6))) (q (q (w 0x34040668dd70ecd 0x292c1f580a5095e 0x24e405a80dd0196 0xcea0a8c0410a3a) (w 0x12bc0a8873f0fae 0x24e452583eb014a 0x2d406580410a3a 0x54631680a58f92)) (q (w 0x23344178d8109f1 0x240401b88a509be 0xfe4416421b88b2 0x240422c84870436) (w 0x1f1425189010732 0x32c02080a502a2 0x1a1c2ce421b895e 0x18343e5427d8416)))) (q (q (q (w 0x19415287c5124a 0x42c05d82a7019e 0x327c58f859d1abe 0x82c2578bdd15c2) (w 0xf4428e827d0f7e 0x32c05287c30436 0xe0c1bd80b501ba 0x147449c815109b2)) (q (w 0x300a020c7c90082 0x29617481c1054e 0x174c61f80130159 0xa9408888c704fa) (w 0xaf406882bf17c6 0xbf42838d01019a 0x135426b862f138a 0x4e020817701ba))) (q (q (w 0x2d61c083771215 0x32e20f84251451 0x128c12780b509b2 0x4e24680410026) (w 0x97c17382a71599 0x21a4357804101ba 0x1f443e080370396 0x4c31787bf091a)) (q (w 0x4e00987d70faa 0x3772067c25f13a1 0x10406e8013197a 0xddc3b14013891a) (w 0x123406584d90702 0x4c12784a301bb 0x2fb40d440138082 0x107c2148c4e82a3))))) (q (q (q (q (w 0x4e31680128437 0x128c020824f01b9 0x11a443f40138026 0x3a43bc404188de) (w 0x29417640dd8f52 0x3a601b89e8814b 0x1022127cc630f9d 0x9f60098a290196)) (q (w 0xb5e5cb8c9d15bd 0x11021c1c0370e9d 0xdc27e4397806e 0xf4601b84f88733) (w 0x126a1fcc0370939 0xdc24c4425806e 0x123601b84fa8883 0x111224cc03709ed))) (q (q (w 0xdc2234445806e 0x110e01b8442888f 0xe4a24dc037093d 0xdc1ca4393806e) (w 0xe4601b8390872b 0x21c224ec0371251 0xdc484449f806e 0x13ae01b89e689bf)) (q (w 0x289227bc0370d75 0xdc43444f9806e 0x13f601b886a89f7 0x1dba283c0370cd5) (w 0xdc50b45d1806e 0x183601b88a48c17 0xd2a307c0370c51 0xdc148434b806e)))) (q (q (q (w 0x189e01b8aae8523 0x2baa314c0371555 0xdc5734639806e 0x1a1601b8c568cd7) (w 0x2b42343c037166d 0xdc43946bb806e 0x1bce01b8b988ddb 0x17c238cc0371515)) (q (w 0xdc58145f1806e 0xb1601b82c48e43 0x192a397c03717d5 0xdc442464b806e) (w 0x1cfe01b875e8e77 0x288216dc03705b5 0xdc177474d806e 0x1d3e01b8a6c85df))) (q (q (w 0x2c5a3a9c03718c9 0xdc4d5475d806e 0x1d5e01b87568ebf 0x249a3b1c03719f9) (w 0xdc16e4767806e 0x1dbe01b8a6e85bb 0x199a3bbc03711e5 0xdc3344667806e)) (q (w 0x1df601b8d408cd3 0x35323bfc0371a29 0xdc6d34787806e 0x1e3601b8db48f17) (w 0x25823c9c03717e5 0xdc50c4797806e 0x39e01b80e68f3f 0x1aa3d2c0371861)))))) (q (q (q (q (q (w 0xdc081406b806e 0x1d2601b87488207 0x22423d5c0371b31 0xdc23a47ad806e) (w 0x11d6377860c806f 0x11123d7c64504f9 0x14343e047bb8dc6 0x1c6e1a3871a8a1b)) (q (w 0x35a2f9c1770be5 0x133c16b47bd8062 0x11ac23886c485af 0x11c6467839888d7) (w 0x12243ebc1c11b7d 0x5b429047d985d6 0x5b60ec81b71826 0x16aa3f4c04b0749))) (q (q (w 0x1bd4395848d06e2 0x12cc24647eb8772 0x89c65047ef8756 0xf7a113c24d08a6) (w 0x12bc4d7480186ea 0x202605f84fe9007 0x69a409c18f12cd 0x9d456141a78272)) (q (w 0x25222adc12d0ab6 0x69c669481588e2 0x1ae447a8d28834f 0x89e1138614902f) (w 0x42412b82a905cd 0x45408d815b0c7e 0x1ae447a81ab0352 0x233424c42cb8596)))) (q (q (q (w 0x2b240dc4610c1a 0x42240fc0d7108e 0xdf42be46638cc6 0x1ae43ad8ad8904f) (w 0xb24157850709f6 0x20de0258d449057 0x1d5a41dc8fd0c15 0x66c06f483d8162)) (q (w 0x192420c59f033a 0x212e01e80d70142 0x1dfa426c4fb19dd 0x584148477f859a) (w 0x214e15d8488909f 0x1bda26fc1cb09bd 0xa9c401485785ba 0x1b3636683929007))) (q (q (w 0x3a2324c5e10c91 0xfcc24d485b87e6 0x1b96372844690bb 0x28ea42fc1ab0f7d) (w 0x13c0174861807e 0x21a61ad8a030486 0xa3a435c02d0875 0x1efa147c18d030a)) (q (w 0x21ac0be486f9136 0x21c64d48b7a90d7 0x1f9a439c4fb1591 0x1f9e61a87fb0eee) (w 0x1d2243ac3f3088d 0x5dc052487781de 0x2904196853690ff 0x221e49b860e910b))))) (q (q (q (q (w 0x22c2445c1d50b55 0x22363078873126e 0xb72059c4bd0165 0x1b8c22342dd897a) (w 0x22465ec860a911f 0x183a450ca730a0d 0x135c697470d8e1a 0x229625a83d089af)) (q (w 0xf5601e83d500c9 0x79e086810f03cd 0x1db2458c7330c1d 0x2ec23b6c58509f6) (w 0x224c1d183a5069a 0x23061de848c869b 0xe62461c0690c79 0x7546d948c58766))) (q (q (w 0x1c4e09f871291ab 0x2a0a46bc6d50c19 0xd1c38648dd95c6 0x239647a87e68e1b) (w 0x1b12474c83b0c49 0x1b12475c45b08be 0x192a1d6c3b1075a 0x1eec30648f38986)) (q (w 0x23a2484c3070f77 0x178439f48e9855e 0xe941978b48921f 0x1240f6432f8746) (w 0xb6a0f6c799037e 0x2c430549178162 0x2e5c00888369237 0x1c426b83f50a1e)))) (q (q (q (w 0x30da493c3cd0222 0xa94161492986b6 0x92440e808c8587 0x1102161c0a70586) (w 0x1f4c3e483f308ea 0x88440e85d90f8e 0xb40df82c304e2 0xbf4214842b0222)) (q (w 0xcbc49486451396 0x16bc1a084af06ee 0x249c05883cd009a 0xcbe371860c8587) (w 0xd441fa4377872e 0xf342d782c30a1e 0x11d645885728587 0xb0e16183cd1405))) (q (q (w 0x20763e0874f0fa9 0xb0a458c0b110e5 0x141a161c1dd03b2 0x10e40d548e591ca) (w 0x328c6e244398226 0x2e5c3df8c3b032a 0xfd4008862f0a1e 0x841a8835d00be)) (q (w 0xb0c1e68027005a 0xf344c442c386b6 0x76c3df42c38586 0x249e2f085c883b7) (w 0xa42494c1590de5 0x26b40d4492b83f2 0x77c5d7492f91ea 0xcd619a83e883bf))))))) (q (q (q (q (q (q (w 0x1114223840f07f5 0x188420d85ea87f7 0x13ec3ad82af11d2 0x17ae3988a2e881f) (w 0x16aa398c35919ed 0x17ac24446cd8d9a 0x11c62388a9a8bd7 0x5dc0dd81431135)) (q (w 0x24d62a186a48377 0x250e255897d0959 0x7045c282a70ecd 0x8c12487990162) (w 0x6da4a2c049124a 0x1ed610287b51892 0x1d5a4a2c62d1289 0x25cc43e49498766))) (q (q (w 0x54243ec7d31236 0x1de20a8c0b1135a 0x20124a8c7d117de 0x2044406880b19f6) (w 0x234c6834805900e 0x2a343e8480785d6 0x26da405c7cf0f8a 0x260c2d4480d8396)) (q (w 0x25443e248118fa2 0x209e1ba882691a7 0x25465798af70115 0x254e6878dff0e69) (w 0x1f843ef84e90fb9 0x110a274c7e50fb6 0x20143e389091246 0xb342e886e10e7a)))) (q (q (q (w 0xb3430644e989d2 0x20bc37485f48fb7 0x1f7e21084088fbb 0x30448a844b149d) (w 0x1f9668f82ea8fc3 0x1f2a402c3570af9 0x2fc43e887c50b32 0x1ae417545998f96)) (q (w 0x2fc43e549158162 0x1f240e588069247 0x201e05887d10f96 0x27cc31685df054e) (w 0x82c68782051942 0xaec40349578c56 0x256605d88078f52 0x27cc4ac89570541))) (q (q (w 0x177c1028ca11a1e 0x255e105862b0c5a 0x7c4a9c953100d 0x177c4ac89570526) (w 0x32844f9862b0c5a 0x255e1058d0f040a 0x16cc49280bb0f79 0x25140df495981c2)) (q (w 0x16624a2c24902ea 0x254430a895b8a82 0x1646e4495f85f6 0x21c03a80d700ae) (w 0x14f428f8be309d2 0x256c30a84591b5a 0x1efc03c84ab12be 0x15e15082bf00a2))))) (q (q (q (q (w 0x2c43e884df0f95 0x256c30a845900b3 0x257e15082a709bf 0x112c30a8d1309fd) (w 0x134c527843b09a2 0x1efc02b84af12be 0x15e00d8023004e 0xdec043810113f9)) (q (w 0x136c4a1843b05ee 0x12ac49d84de89b7 0x22ac44f810b09b6 0x82c0f7895700ae) (w 0x18ac1248245040a 0x6c01387bf0c5a 0xa84153894500a2 0x1cd430a40578046))) (q (q (w 0x136e12280730132 0x1d421684790c29 0x91410284db0116 0x1b5447b87cc89b7) (w 0xbec55187c70fb6 0xc6c03283a907be 0x15842af8155029e 0x256426d861109fe)) (q (w 0x18ac3df820b0956 0x6c0118027007e 0x16cc070894500a2 0x14631680570f8a) (w 0x2ccc056827d0115 0x13fc2b0855f02aa 0x137e15086990c22 0x1956011865509d1)))) (q (q (q (w 0x2f8c32a80870d45 0x11646d6853d0a3e 0x14458384df0c2a 0xa8402b80e10b66) (w 0x82c0f780270046 0x18ac124824500f2 0xba028c9450c5a 0x16cc4ac80d31692)) (q (w 0x12bc254892280af 0xa84153805700b2 0x39c3d9405788b2 0x2ec49d85b300b2) (w 0x11e403a80570182 0x18b4043844b0906 0x13a202bc4590162 0x16628f80c11322))) (q (q (w 0x13a42548b49149d 0x123c203805917c6 0x147c02b808b0916 0x1e422c8dad0a7a) (w 0x10b44ac40578f7e 0x18b4687873512ae 0x17202cc9450f7e 0x13fc0188155029e)) (q (w 0x3842d989250176 0x39e4d6876681a7 0x841aa83df00c2 0x15840aa814f1666) (w 0x2c43df84ff12b6 0xa84153862d01a6 0x3074641882e880f 0x1f1448a86d70726)))))) (q (q (q (q (q (w 0x2002216c9ad17da 0x26c08044df866e 0x10b426f806300c2 0x227c0cc802f0682) (w 0xa8415384071156 0x34c4a287bf0c56 0x166204dc62d00a2 0x1504069809b0182)) (q (w 0x18ac4a287bf0c5a 0x15c30a409b80a2 0x82c0f780510136 0x18ac1248245040a) (w 0x3722028c059128a 0x132a00ac1e9002a 0x1f443e287cb1246 0x38461485b280af))) (q (q (w 0x11e403a801500ae 0x1f8427480870906 0x1e430a853908b2 0x249200ac5210f7e) (w 0x192a02bc0e100ba 0x22c3e580f90f62 0x262c1ef82fb1546 0x944a780610752)) (q (w 0x26e18d802d003e 0x2fb4497873711a5 0x53c02b809b135a 0x4442b0855f02aa) (w 0xb400a85410c22 0xa640b7817b003e 0x1440ac80250526 0x2c44a287bf00b2)))) (q (q (q (w 0x81410581ef0c5a 0x563158249048a 0x14624681cb0e29 0x1f2c02cc9230c95) (w 0xb41218bc50752 0x18b400a80250532 0x1443e7409b8162 0x1f72028c7d10f96)) (q (w 0x55627d864b0e56 0x1d9214cc83b135d 0xea450182a1054e 0x5562a080b102aa) (w 0x101e06080bb1275 0x20943dc835b18f5 0x12bc25a84c30efe 0x10b43bf882e885b))) (q (q (w 0x55420382a1054e 0xa820aac7bf0c5a 0xe9c08880230336 0x369428f85310abe) (w 0x26c0aa835d0afa 0x5431582050416 0x177c403409b928a 0x280c41389510c2a)) (q (w 0x5560bd82a1159a 0xe040f48d7701ad 0x4442cf804b09b6 0xa5449e802f058e) (w 0xc5c045843b02aa 0x36940ce851f0a7a 0x82c0bd835d0afa 0x18ac1248245040a))))) (q (q (q (q (w 0x25143df862d002a 0x12c07341558136 0xc41f440e78162 0x21241d1802f0072) (w 0x7a63df862d01ce 0x227c0cc80e7005d 0x25143df801503d2 0x66614a82a70c56)) (q (w 0x293c21d8ca1168d 0x12d42c2882483d3 0x188c31086e91ac2 0x254430a85df1076) (w 0xa9c0cc835b06a2 0x55404d862d048a 0x66631580150162 0x280c20383a900a1))) (q (q (w 0x18542ef895280a3 0xe9c44c81e9089a 0xa84012801f005a 0x148429c8245040a) (w 0x1efc0aa80510136 0x18ac00a862d128a 0x662028c20b0492 0x1852028c0510526)) (q (w 0x136c4ac8b07108e 0xa4c15f80d31876 0x251431582450416 0xc400a804b01c2) (w 0x18b402885b3124a 0x10ac43584d88137 0x5bc121837b010e 0x2b3406d8d8f01aa)))) (q (q (q (w 0x2ec018809b0542 0x14407085b3124a 0x814105862d128a 0xd742904015802a) (w 0x2f8a028cbc3129a 0xcc19c409b9322 0x5560bb857881a7 0x66613b812d15c1)) (q (w 0x4420f4c3291985 0x1112102c14512c6 0x247c167424580fe 0x373c08842958052) (w 0xe9c1ba83a48673 0x10ae05780d687d3 0x942216c5331489 0x27043ca4015802a))) (q (q (w 0xc5c52d83ff130a 0x44462689ba8877 0x34ec64b808704ea 0x82c21d81030f4e) (w 0x20a442b848c889b 0x101c060829b0752 0x3352241c0af1406 0x251c29a8ae10ca2)) (q (w 0x940168985074e 0x120c4ea82430322 0x118401b859d054e 0x116422687c708c6) (w 0x27ea226c62b0416 0x1e4088827501e2 0x1f1c4e98ae10ca2 0x25344a382ff0a6a)))))))) (q (q (q (q (q (q (w 0xea41e78985074e 0x90c0c88025005a 0x23ea078c59d0416 0xbfc29a89d300f2) (w 0x25341d389470f8e 0xac01183a9130a 0x3c41528a03080e 0x18ac01b844d0416)) (q (w 0x90c65740f18f96 0x109c20e8c4e889b 0x82c226843b130a 0xa9c1d48470884f) (w 0x3cc105859d089a 0x1ae4597447188e6 0x1e3c49987010f7e 0xea41e785bb0732))) (q (q (w 0x11c42ce844d054e 0x118c315820b01e6 0x3c4047862b084e 0x36444a340f18f96) (w 0x113415389850906 0x1f2c07881030b3a 0x18bc3e2862b0416 0x253404540f18162)) (q (w 0x33545708bdd0a3a 0x6440bd8025005a 0x109e2ce865115c2 0x1f44231c7570d21) (w 0xf3404389ad063a 0x11c61d485b301ca 0x1ac46f882dd0f91 0x167415380c11146)))) (q (q (q (w 0x8c0df87bf015e 0x2b8412a820b054a 0x6fc3df84710fa2 0xac01183a71092) (w 0x113421382a50176 0x118c18e44278416 0xf3464b87d113c2 0x118e1d485b301ca)) (q (w 0x1efa238c2dd0d61 0x12240e0848398fa 0x37c43e4847105d6 0xa9c10584630fa2) (w 0x2ec01480af0b3a 0x8c01588490182 0x11340158023074e 0x113621382470416))) (q (q (w 0x226428e844f13c5 0x244c0884463874e 0xe9c231812d0a6a 0x283c0c88025005a) (w 0x1674213844d13aa 0x27540c88204884f 0x44462688f08323 0x8c1d38bdd0a6a)) (q (w 0x51411481910056 0x16742138253049a 0x3c405887c50416 0x94c0c88b1a81e3) (w 0x30020a2c20b049a 0x11841e84191852e 0x5600a824a840b 0x2cb42018d9d0a39))))) (q (q (q (q (w 0x94e0e58d748417 0x227214bc1e50ab5 0x3f426b440385a6 0xb0e07f82c281fb) (w 0x552213c2cd1ba1 0x42c0694155980a 0x113653c8a2c81a7 0x23a2065c2f90195)) (q (w 0x8c14a44638592 0x11c61668680852b 0x212a19dc0b10675 0x2c449744cb81f2) (w 0x136e166881689af 0x1aa081c5f70205 0xb4c266406b8bee 0x133625a853a85a7))) (q (q (w 0x111a26fc3411085 0x30468144e985fe 0x14e612f87c08a67 0x81229dc1c30e25) (w 0x156e3e582e9119e 0xe8a0a8c1510f7d 0x26722b0c84916d2 0x193c49642b38566)) (q (w 0x1f1c3ea87d10f9a 0x1f541f9886c8b33 0x2bc63f45bb8f92 0x1f32308c49b0882) (w 0x4a43df46558f5a 0xcc6198842c8253 0xd82216c8d718ed 0x8c069436186ea)))) (q (q (q (w 0x8c013898a8d03 0x1b5e2cf8a528d33 0x30e061801d01bd 0x1ba65d4814f175d) (w 0x10663e484190f85 0x2252380c1431471 0x240402c433f867e 0x1c56058876680b3)) (q (w 0x1cd607080db0b65 0x1f523b2c1d51119 0x32943ea478f8a72 0x97c1f047a78f9a) (w 0x11b623687d08f63 0x1643e544198832 0x1ece0ea876680b3 0xe5a061c0c301b1))) (q (q (w 0x2f9c25640d9860e 0x5e433847b98956 0x311c2c047dd825e 0xd6c6f345818aee) (w 0x90434e84468fc3 0x201e6c2880e9003 0x1ffa407c3eb0885 0xd7c44448178766)) (q (w 0xe441b3866a904b 0x7b60bc81ec9053 0x32da425c7e30ecd 0xf461e88399075e) (w 0x606145818115c9 0x215e3c8826d0fa9 0x31a435c255192e 0x27041e340c7864e)))))) (q (q (q (q (w 0x3102193c311130a 0x15ba44ac2bd196a 0x2254072489d984a 0x1a7c28348959a02) (w 0x225644a80e4919f 0x176c16d83eb1955 0xa62469c0b1097a 0x21c430548e98162)) (q (w 0x8242eb829d0a22 0x18842ef896f0fa6 0x260c058862d1076 0x25ba2ebc2bb0f9e) (w 0x182c4b985c90c5a 0x14440f782090fa6 0x175c4538c89053a 0x78414080b10342))) (q (q (w 0x2132104ccb503b2 0x6bc31686510f1e 0x6be15381c10162 0x234c2ebc0c10f91) (w 0xa943e7862d0faa 0xb0c3e287d1035e 0x32d41188223054e 0x2f6c3e441af83c2)) (q (w 0xb6c3e9833d05de 0xbbe1b780af0162 0x1f5417784bd0bad 0x88c0d7836f0c5a) (w 0x310465a8209054e 0x6be44a87a90b66 0x8260d78c430bf1 0x18bc111c46d0ecd)))) (q (w 0x1efc02682bb01ba 0xbbe5cb87a90162 0x1f4465488fd1235 0xdbe5cb87a9095e) (w 0x330409182071895 0xbaf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18991955974),(9,1094496220117393614),(10,1121499123901980838),(27,136354878382177),(32,36573585112554983955726376),(35,351290667613413382),(40,8929264581400738447502),(43,8264934056631018258465),(44,1008926175512887328),(53,1035928531287089249),(59,65289816399338940839149704),(66,108203104088588605979025455),(77,1080993118353318058),(82,96720965439677298788204576),(84,534855084556336815274632355976),(88,63),(89,133596770164765),(90,1058467422225785007),(91,261224173362364422),(97,66498963705999737239085204),(99,47189460052425859396275059923991371802),(100,1013428126947156118),(101,1035949424760234190),(103,127248408177052279909048358),(105,6494033124652429222030),(108,12618036865563303231567),(110,10470162465),(113,85772108693537),(114,10470228001),(115,8855369479122558771232),(116,414381199000584218),(117,115462278168666),(120,133603213631566),(126,8301958157414907936913),(129,126456119107681),(131,2312459644814519774913872125100079),(132,222104838832168),(143,4243142995755611521030),(145,1040432681274720431),(147,6126015639875800311292665824362536),(148,100616656707630),(153,1035930730847658126),(162,1094477526070411414),(164,74962330121229603585056975),(168,11142914397692513878058),(169,8929264587446643253417),(170,1058470169796796589),(171,96768432914478),(178,6369414462570566893675908771987500),(180,842269349196734606),(182,599232802376341099175820443793),(192,6368939076971017257972522568499240),(196,136351656902713),(200,851283145722814619),(201,1094503917571096749),(204,9187573050422951600297),(206,16108069005),(207,1661862351387164720),(211,50180425800181940729301195231133532202),(215,842269348055883809),(216,100067437764751),(220,114856808354507317928738875),(221,1058448728514699406),(231,12766200854575686836250),(235,33851841631294956146851856),(237,132503030833198),(239,1085494515534741673),(243,131953543487662),(244,36271648864106050285371436),(245,1032514536947242088814227193882),(246,8855495597511828373670),(255,1378133375638200343),(256,13355929156955920621615),(258,12987052816778924843040),(260,102816082436129),(261,73450877604221746274427030),(263,1089973926376063130),(269,1094496219781619895),(273,1080943079567360032),(274,481935743771099215),(275,616567288136468207895427080342),(277,136351656149024),(278,1117026313418776754),(289,13960339627),(290,12617969311017995788313),(295,128657490829387),(297,8855491099951259574315),(311,36269877760486248263516184),(318,69521389070625237620080840),(319,11745222672),(323,4169446096402129739835),(325,1414163272303001642),(326,1414163272303001626),(327,1414190210337841178),(328,32438948806682),(330,963884131993116827),(331,8892371075658583056529),(332,508965587939475516),(333,102814739865633),(344,1414162722278776874),(345,1711431637256331309),(353,1013423727491358865),(354,53330005327897),(357,130868396936808676827742222),(359,126458200187035),(360,1072111691360620170398830813226),(361,463901001343385614),(362,986401031759044762),(363,8929264586899236511901),(364,34155733450810477590773809),(365,544998783004950588),(366,126039482614135679782985754),(375,8302030242499823525934),(378,36271058496239748084465688),(384,297137346941367964621597106216),(385,109411956121219791879364655),(403,1085485721925050569),(407,2809918),(408,131957033328807),(410,8855446081008154804368),(412,824257699667894444),(413,1053962173397303378),(414,16309379303),(415,39216931939441972540383522010923368584),(418,53332421574688),(420,3911088088881178435656),(421,827043686533867342118183862342),(422,8523382166934332252302),(423,74962367014719950027464904),(432,1053962173599563979),(439,1080987620459741291),(443,396364601467912254),(444,8855495622802609111210),(449,36574286124867380446691360),(450,11745468561),(456,1504246261309063238),(457,1504246261309063182),(458,1504246261309030414),(459,1540279456911474758),(460,1585320401054597152),(462,8265118744350733107257),(470,1837530776011939919),(480,1085496716705767622),(483,1085485721589465289),(484,10200817681),(488,15054128484548048707616),(490,72845344589573134576918664),(491,1843312),(493,132505379938449),(496,175925820325920),(498,1080987069898670224),(499,118209782145048),(500,113813212414094),(502,132505849684113),(506,123709622419609),(508,1558296054712582170),(509,846853145309220564801958363154),(513,11142297321521979711530),(515,123157852938333),(519,112434528956207938849431604),(524,72543592795042589885202464),(530,1558296054712647706),(531,1360149213027319846),(533,8117288054694178029595),(534,34155954825249060804501518),(535,73752592536779443454320793),(537,1058448728715903022),(539,4169446096400049102880),(540,752135225852944398),(541,8966203114341128659151),(542,11437819058456290058278),(544,1558296054712647754),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(548,96768433111086),(550,1035945575999725768),(561,7248511035),(565,1837521980254421017),(566,16107307057),(568,2213825487468602114080),(570,481939041164967978),(575,1062978718636040394),(577,11812429870),(580,1441214007192444960),(582,1585320401323032608),(584,8965964399368870363290),(588,1585320401323098192),(589,1558295504352788506),(590,34088081948701),(591,436899747295903776),(593,123160135155913),(595,990912328639266973),(612,29017651170518961222123548),(613,4462667441652123926058495919726737),(614,69819635528843985748090940),(619,15975961310911032279054),(621,130872972157180921396854798),(622,846779546565165170),(623,12323339334091253866566),(624,132506923425937),(625,522470889196339260),(626,1585320400987529296),(627,12987052816778924777545),(628,1540340479806816278),(629,544998782736515128),(630,56831271426894235342291427456484769871),(635,279253966913945622),(636,4464503913093844582425),(637,3383358),(638,544999332492329016),(639,6899906535768945041562),(640,2454453841690544221455374980022299),(643,3539006),(645,131957167611950),(646,117659959230487),(658,1058466322915647630),(665,120409074057391),(668,12214804537),(669,33853797224871843798065199),(681,36271648864101102147436584),(683,9187564043226314367183),(685,554633711000486462506368696352),(688,1067469673812541582),(689,1121523314097250473),(690,15772434607),(692,74962256293718160435437736),(704,1058470170803470504),(712,33853944816841031007174696),(714,8892389113697330872488),(715,8892375592454766067885),(716,108208011521560239842902054),(718,133603280773303),(727,1013423729169260689),(729,15033663521),(730,544988887333396512),(733,13651707627107141738546),(736,131955220553809),(744,3440702),(746,1843320),(747,8966203114338980913327),(749,34156102421726247030218812),(750,120960977576123),(757,34156139337725794039750688),(760,4243233078742872473638),(761,1058470169864003759),(762,1657386792527921199),(771,13872496536165609562167),(772,1040428282355720238),(773,3407934),(774,3506238),(775,3473470),(776,856711332602670283501880361034),(787,846853145309220565352855535686),(788,1504253408134668358),(793,26105495558),(794,4169446096401391386672),(795,26373931014),(796,3984933613069542883357),(797,213308745809960),(798,34456525915544702910005266),(799,27179237382),(800,27447672838),(801,224853617901608),(802,123709890977992),(803,3449143),(804,13872496542212252172313),(805,436899746759032864),(806,3547451),(807,126457662332999),(808,103916131229862),(809,3514641),(810,8486047271589081759792),(811,123155772473377),(812,34156102444244794721402912),(813,3318043),(814,3514653),(817,158882920235048),(818,3350817),(819,255041945181199821217651351566),(820,32989308600346),(821,6774587278111916776881606179225670),(822,213310893555784),(823,3187015),(824,113811198918822),(825,162181455118376),(828,3186987),(831,3350827),(832,6494033124652630605969),(834,3383355),(835,846849518089030855946956030024),(836,11806425148020893351983),(837,279805883901564223847603159054),(838,129206509420689),(839,3186995),(840,16309346410),(841,1080981022584717456),(842,3383607),(843,91277847263391892178780174),(844,120410550632591),(846,2810167),(847,3547447),(848,109411771653782901061181479),(849,15033630753),(850,31435871654542306642878486),(851,15348200029416728420384),(852,2842939),(853,1445719259778662482),(854,96768164479022),(857,1855546824661360700),(860,3547457),(861,3959816224),(862,378344154972962822),(863,218258695880776),(864,3318099),(865,222656742391880),(866,224306009833544),(867,133056746512539),(868,120960977600719),(870,34156139261164601313984526),(872,15503081578),(873,3481935),(874,3514703),(875,1080993118353457324),(876,3187027),(877,1824024375511933004),(878,7626485627525553365355790273511464),(879,129207314825403),(880,3449175),(881,3514711),(882,1364638521352568854),(883,129206173704365),(884,1040455770481967273),(885,3416411),(886,436897547735777312),(887,3514715),(888,1044962122311065775),(889,3959832618),(892,132502896590993),(893,2039904),(894,3023201),(895,517290344560671890502310452308502714417192),(896,100617193595030),(899,1523773),(900,13208904651218371756102),(901,3449191),(902,3984978655114472964138),(905,33853797224871843798065196),(906,4026925088),(908,508965588744929342),(909,267427390608980068933149515790),(910,11437499272096421175318),(911,123709286916303),(912,522480785270915134),(914,1121523315976626377),(915,33853944816845430664527916),(916,36573880323514957748928556),(918,11585257889863274291250),(919,32438814507037),(920,129207784661199),(921,3481963),(922,8265132240304329556001),(924,1612380482732572742),(925,4464634545523806371902),(926,3449203),(927,63778922922046),(930,36272091640008665385730100),(932,30789479956497),(934,32989308665882),(935,66524144861216),(936,8302021239699354034383),(937,4169446089253357748241),(939,508965587134169136),(940,34156139261155254525624352),(942,3473467),(943,481918149437308975),(944,8486322008206566809616),(945,62126366777376),(946,36574175408367542355623953),(947,34088887386144),(948,4169401060405654708286),(949,3383667),(950,522479686363103292),(951,279249568330498086),(952,20602568710),(953,8670956116774760267930),(954,127005875298350),(955,463901001410535438),(957,95667176218673),(958,544997681010171936),(959,62126433886240),(963,517946946456313882),(965,4464621029226359275576),(966,522479686363349054),(967,16644489273),(969,1585320401054203933),(970,1085484072322023622),(971,544992735422562360),(972,11812593830),(973,1089991520709894331),(974,8929075414271926919334),(975,436897546527571997),(978,36574249231379233027620896),(979,13873068562588793446456),(981,4169401058206027333664),(982,4464621029225822404656),(983,69521536658088626178605256),(984,1441218405171912736),(985,508940846780121105),(986,72844680538322124993282214),(988,1089991520709853338),(989,396364600662540310),(990,8117288054694580748433),(1003,127005874331694),(1004,96722588789153246166351904),(1005,3506223),(1006,1058472919918108847),(1007,134706416533715),(1008,120410416414877),(1009,131953073455153),(1010,96722920708948833243365408),(1011,747786514375157185341655736334),(1012,114363102445713),(1013,15200626076826045120544),(1014,8486511180284925698087),(1015,12986944727088460570656),(1016,1094503917571096746),(1018,132503433502889),(1024,215426352397781691466688806934),(1025,1711489367120158827),(1026,129758144340138),(1027,8855473096552094556231),(1028,8080516178031825715357),(1029,13577884630817484636257),(1030,1657386792460615727),(1031,1540347076943732758),(1032,1657456619972001840),(1033,101716906614955),(1034,29319698112930490037305361),(1035,8855274878243026100282),(1036,9150666047630171045977),(1037,4464548965584940433470),(1038,136351656050720),(1039,4239479217460481894408915371786376),(1042,1094503916833038551),(1043,129206643695786),(1044,6774587279018832520536411041497158),(1045,544997683493404731),(1048,15772475506),(1051,7674777867757506666632),(1053,3121214),(1054,62129588273200),(1056,72544293924472767756083348),(1057,12322934001327489499206),(1058,1974368),(1059,14832836817),(1060,113813011112078),(1061,8855220860884745682976),(1062,34088887451696),(1063,481917599077490714),(1064,1058459725644292241),(1065,1441214006319906845),(1066,136349643186265),(1067,16644243513),(1068,3449209),(1069,4243165518152533000218),(1070,12765664862997775466522),(1071,11142617080943813640206),(1072,936862535234707471),(1073,119311441690777),(1074,3383599),(1075,13872496542763753201752),(1076,986402681496395916),(1077,1117010917370249273),(1078,1666398390298755122),(1079,1058448727910498350),(1081,34088618950688),(1082,12618090910408099020822),(1083,30789479899153),(1084,3383611),(1085,131951059804241),(1086,1089999768120098866),(1087,96722736381154319212675104),(1088,3481959),(1089,132505044115611),(1090,8560329705974331482318),(1091,3022910),(1092,1094495670428688586),(1093,1657386792527724561),(1094,36574175408367542355755040),(1095,1932092074401251350),(1096,522480784197009458),(1097,116562259992721),(1099,116562125742280),(1100,1035945575932575886),(1101,1058448728514674830),(1102,7342531893376476957884493351698472),(1103,103915862720668),(1104,34088887451680),(1105,1441214006924009504),(1106,1585320401255989280),(1108,120960977592518),(1109,103915862761628),(1110,15975362285431414972430),(1111,11142671185715952746510),(1112,3758489632),(1113,1013423728900579470),(1114,34456378341592113233592338),(1115,1396182408629731366),(1116,175925820325936),(1117,1711434386102509621),(1118,13577348635934796931113),(1119,118211527385238),(1120,12987016787981905428497),(1121,34456525915544702910005271),(1122,12987016787981637378080),(1123,842274846889312426),(1124,2039920),(1125,1441184870067208224),(1126,3514721),(1127,2547774),(1128,1711427238203187229),(1130,1657386792460754961),(1131,2744382),(1132,2892123),(1133,3416379),(1134,8670956116774760177821),(1135,1013431426891784399),(1136,1040449725382910154),(1137,3481903),(1138,579425458483194294470552444942),(1139,15680011712221449371662),(1140,62129588371516),(1141,1837521980254511180),(1142,2029358041783033077782),(1143,777500098112323837167787278395),(1145,436893148481060893),(1146,3547439),(1148,1040432131183337622),(1149,29319845722928921377816598),(1150,3416445),(1151,1117015865104793657),(1153,128650578813027),(1154,12617998514),(1155,13023680565607273906190),(1156,3800425643785434152982),(1157,1062978718233223343),(1158,1094504467595583658),(1159,544998784078938174),(1160,103366643761295),(1163,66528171753532),(1164,13960339654),(1165,416),(1166,10469744731),(1167,1040432130981970062),(1168,7896143326083057901743),(1169,15034171485),(1170,15033565217),(1171,1666398390298886194),(1172,11476099122),(1173,517946396431958042),(1174,13208413754460270542886),(1176,65289927187904618030137497),(1177,113812004274351),(1178,299615645461810701747874029590),(1179,3481969),(1180,133605831188693),(1181,123159933321309),(1183,131957301846188),(1184,1080987070167130256),(1185,8265127745504016564378),(1188,4169446099150103363632),(1189,8929070911221921120426),(1190,1040449725315760270),(1191,792727553399988360),(1194,4280058990355221512224),(1196,1008927275360616481),(1198,986406530055766216),(1204,2176963526717732093958),(1205,234211372563578886),(1206,32340684347767820887670790),(1207,16643956851),(1209,3416435),(1211,32644945066126123295170586),(1212,186372858675272),(1215,824254950418817166),(1216,93469629595694),(1217,16108044397),(1218,132505379938511),(1219,13208332681418425950255),(1221,986403230916870298),(1224,15772434587),(1225,1058466322848465038),(1226,15772434575),(1229,1094498968359354550),(1231,1035927981665935533),(1232,7969930299079226622057),(1233,96768767647783),(1235,96218677321870),(1236,3416427),(1238,131951059410991),(1239,1711429987989159996),(1241,1013428127551529110),(1242,1094495120404332698),(1243,1657386792460615728),(1244,968390482010407111),(1245,1035928531555958934),(1246,995413729243398294),(1249,1080963428250878096),(1250,123709622509772),(1251,126458401571015),(1254,136355885252797),(1255,124258908258418),(1257,1094477526070509718),(1258,1094477526070542490),(1259,119311374598343),(1261,27448025128),(1262,1058466322915647686),(1264,1080957378722119729),(1265,1094498968359362743),(1269,3948017612972844769342),(1270,436899197137535038),(1271,27506161805062804009533446),(1272,127007620407462),(1273,14765744338),(1274,7505387856700126030729720984199195),(1275,73752592532275843088703636),(1276,1630365194696540234),(1279,1040449725517127830),(1281,13960339611),(1282,11437499272096421175334),(1283,1099011914909311159),(1284,13577312604388663763017),(1286,7453250304037310570638),(1287,1094503914618151066),(1288,12987052816778052313120),(1290,126455716888743),(1295,8966198612941531087050),(1297,85768014356507),(1300,8486475169637500305608),(1303,13577312604388260962351),(1307,13208413754460270772294),(1310,1121523315976364201),(1311,1121529913046130869),(1312,8560329705974331457736),(1313,1058469622188753101),(1315,1612413468148555846),(1318,4464621032526035189812),(1319,120410617757883),(1321,15839617250),(1323,8670983144970466771151),(1324,100949475365906288218857546),(1325,1040450275608510671),(1331,65288783476248604570755208),(1332,23823794182),(1333,896331460222980056011221336171),(1336,264944558653512676857186967592),(1338,1094495120404390089),(1341,1080993118353596618),(1343,986407629500309702),(1344,940869492838205937824014409800),(1346,4169455099202062680104),(1355,1666456664415027250),(1359,1711431637659377756),(1361,8929206035155875692742),(1363,972895730301067417),(1364,1044962121573015718),(1366,1630361895557636173),(1368,198465338834984),(1374,14020070494803673833564),(1378,127008761258150),(1382,129205234262173),(1383,1441218408795824169),(1388,940931148387079202435282485308),(1389,1657386792259428429),(1390,1657386792259280973),(1391,8929264583050610270409),(1392,1094477526137757862),(1393,121510733349021),(1394,3910943956098768789544),(1398,8560329705972183711912),(1399,1089973376687325334),(1401,136903762043084),(1403,136903761952921),(1405,136901614207129),(1412,65288746528717261354746001),(1413,75263602025646816876478609),(1414,129758144053347),(1415,1062978719843696715),(1416,842273747646120104),(1417,34760417753075723381891134),(1418,130306826453197),(1420,1035946125889749142),(1421,1094478076094898330),(1422,1121529911972421813),(1423,73450729886136926427529384),(1426,1022601344229814078840305811543),(1427,1044962122311327951),(1428,8486479672687237652682),(1429,1058466323519676623),(1434,1666395090622799925),(1438,1711434386572542012),(1439,224857711607857),(1440,13208413748962376736809),(1442,6368958884011645846577117779017768),(1444,121510599155912),(1445,127006881923177),(1446,940870701837821535947617566792),(1447,1094503916765667511),(1448,129206576603281),(1449,1121529913046393045),(1450,1058460275534569670),(1451,1040449725382910150),(1454,1666430276136091730),(1455,13208332681419164295238),(1456,133055538471123),(1459,1058449279075868826),(1461,1842005786189193256),(1463,12618090910408166268950),(1464,12618090910408166268998),(1465,972895731106570441),(1466,12322934001327489499150),(1467,14352080331592878678034),(1470,4464639049123836264488),(1471,12765583798204147130397),(1472,3910970980995067895848),(1474,103366643802266),(1475,4169446089802912104465),(1478,851283145454321821),(1479,103916399558813),(1480,1441218405373222944),(1481,14020966698481713848352),(1482,213308745850927),(1483,123709890822301),(1485,222104838873135),(1486,102816485294234),(1488,113813011087535),(1489,119861331804371),(1490,1035927981598785678),(1491,124807925784691),(1497,8966135553749580988598),(1498,1089973926376104090),(1499,1040432681274695830),(1500,13892706350),(1502,12987016787981905813536),(1503,1040455772025569454),(1504,131957301944492),(1505,1040455773166624934),(1506,986402131404865678),(1507,1040449725651321031),(1509,8929260061856581927062),(1510,11585037196439035723823),(1513,129204025663563),(1514,164380478373928),(1515,72543814313632103021019278),(1517,129208053096635),(1518,1094498966815842487),(1519,616567892894588971334980010152),(1521,8855495625550381531290),(1526,113259361722383),(1528,14630527069),(1531,10469777441),(1533,13208386729564038815782),(1534,20065697798),(1535,2140029502325308669958),(1537,846779546095444138),(1539,93694038682141518159069203),(1541,136901614280855),(1544,134155586650226),(1545,1040455773099507878),(1547,101716571013289),(1548,121510666354899),(1549,842269349196808334),(1553,224308023312483),(1554,4464639043075850993704),(1555,12322906976431257542726),(1558,6899893027718841974926),(1561,1094495120404119727),(1563,121510666248348),(1565,594274089419844137426158207116),(1566,123152886276113),(1567,972895731106365592),(1568,102816149790865),(1570,123709286916241),(1573,132503232192687),(1575,1099011913835569335),(1576,120960977551517),(1577,129207382007965),(1578,1058466322848104590),(1581,13577348635934797389872),(1583,179773641162792),(1584,134155586912370),(1587,136349643120727),(1588,990912328639144093),(1590,1121523315976298665),(1591,108202698242195238399959087),(1592,8744693534779314937998),(1594,103916131229846),(1596,8929260079450915717270),(1597,990912328102273181),(1598,11812593819),(1602,12618554794363924963398),(1603,1053967119656853683),(1604,1080993118353195178),(1605,1058472370632253582),(1606,8634098664021563957402),(1609,13355924648408021327914),(1611,968375087236792473),(1612,222657614946376),(1613,74962366987671961165291689),(1614,1013431426757615773),(1617,111613048217770),(1619,102816485367922),(1621,134154512908402),(1625,36272091640024608841080881),(1626,98967926202513),(1627,224306882388040),(1628,129207784661167),(1629,6126025544605040431963892701560870),(1631,6863017558368784269427),(1632,127005875372207),(1633,36271648864101102483046444),(1634,9150666051479267631279),(1635,10847144907794660253719),(1636,1414224295198384181),(1638,940945655496914586780666634288),(1641,50180425800181033961131493015947657256),(1645,1914089222441812010),(1646,12987016787981838319633),(1647,113811266068650),(1650,1657386792259280913),(1651,1094498968896454834),(1652,3579087224650907090984),(1653,11437526291494759424041),(1654,8855504637700055998634),(1656,91276187042908412123127846),(1658,8966176092743230144678),(1660,3579087224650907131951),(1661,111829881547431942942285874),(1666,96768433020974),(1669,108202661326189092844003375),(1675,12618469225971206258775),(1677,34156139337732942140399648),(1682,8855495615104014434446),(1686,436900295977967656),(1688,584374197137547170308611612812),(1689,66498779112442267255906444),(1690,66196547657538609962229900),(1691,55617266144289887205113992),(1692,534850550051491076043279876240),(1694,65288783476248604570755222),(1695,297140974715045566830726447156),(1697,111225640025564664534827056),(1698,7674566196924947480712),(1703,3210084779834510278671),(1704,102816619585650),(1705,1080992567254687822),(1707,75263491412736369298186390),(1709,111829881506892948957519927),(1710,62871558931740610635374734),(1711,126455515504777),(1712,1053962166686457949),(1713,124259109585010),(1714,6493974576207536177288),(1715,7969817691493806317718),(1716,936862535504150543),(1718,13651707570481151828023),(1719,931005871798913197877985361976),(1720,931005871798895159290219675704),(1721,11142887365099632590862),(1726,127558852591655),(1732,127558852329543),(1739,73451099037210425460940954),(1741,8154384211972057055372),(1745,1040450275608486038),(1746,129207784521915),(1748,134706416271539),(1749,120410953375858),(1750,119310837670039),(1755,1040455771018895529),(1757,8855504637145870639246),(1758,74962256293718160435380270),(1759,127005875372078),(1760,1058472370632253615),(1765,119857236893723),(1766,111612242813070),(1778,1058472370632253585),(1779,120410080870557),(1780,7674638256169058181262),(1782,16644964449),(1784,12550627356),(1788,56825306493165181198278796),(1789,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e6348862f06dd 0x18b43ea82bb05b5 0x2e5c3d484af0162 0x17e4438c7d30d23) (w 0x17ce2f987be8bf3 0x188a44ac0b30f85 0x1ea425785df0576 0x2c427d875b172e)) (q (w 0x47417783a4914f 0x1f0451b852b05fe 0x1f0c07885430a22 0x2cc1c487d5069e) (w 0x19143e480130c5a 0x17e43e68b970f52 0x2c43e8860f1102 0x1752177c8710c5e))) (q (q (w 0x17e4226434f925a 0x4741a7444d85de 0x313c10d84048bab 0x1f242ea87c1112a) (w 0x1f345cb87a90c8a 0x1f4430788810bf2 0x21c4453862f0162 0x2d410d82fc8bab)) (q (w 0x9fa05ac0b30f86 0x2c444d803f085a 0x234414789688437 0x1f0c15a8a230e5a) (w 0x44c08c81210436 0x1efc05a87c1069e 0x11343e2864f0baa 0x1f2425782ef0f8e)))) (q (q (q (w 0x1f345cb87a90c8a 0x193427d875b0bf2 0x1f4430788810a0e 0x2d6438862f0162) (w 0x18bc05a836f0f9d 0x144c51b40b58a0a 0x5843344119860e 0x9fe01383868437)) (q (w 0x1f243e9864f10e9 0x88e058822285df 0x1f443ea864f0e11 0x67e0cf85aa869f) (w 0x4a1b7c1cb0b55 0x33c431d444d936a 0x175612b825b172a 0x15b22fcc081180d))) (q (q (w 0x14aa1b2c36506da 0x114a334c1410272 0x22e2384c3ff08f6 0x1d7c3b786af046e) (w 0x1cb6157816109f6 0x21c63fe85130ff5 0x26b243ac4610dd9 0x2e8244ac3cd0796)) (q (w 0x12d440d489b86ba 0x234611780da914f 0x16b2469c03100ea 0x184c00a4887910e) (w 0x1f444b787a68c27 0x23de316892491e3 0x1f343e48cfb0f9d 0xf261e487789203))))) (q (q (q (q (w 0x1f443ea81cb0ca9 0x244e3bf87d08cab 0x221c3e84915855e 0x24be1388d36925b) (w 0x4ca23fc35d08fd 0xb6c3ea4133809e 0x384058893104f2 0x39424087a90576)) (q (w 0x1f4c3d484bd0b66 0xbf41fe87090f92 0x114c06e83d907a6 0x3942d98481010e) (w 0xd4121802e8e13 0xd60258a0306a2 0x1aec32585a508c5 0x24c631685b28487))) (q (q (w 0x24f60e081cb02ad 0x270a4a2c1cb10e5 0x22343764947821a 0x1c1a166c1cb059a) (w 0x187a446c2a70b3a 0x1b142f384fd082a 0x1d6c35782e713b6 0x1cac2d4854d09f6)) (q (w 0x2c44aa495189f6 0xb9c2d1862092a7 0x9ac2ff86fe92ab 0x33b42bc45ff84ce) (w 0x5560aa8c888dff 0x1f424abc7190fa1 0x7543c4495b970e 0xfa61f482fc92bf)))) (q (q (q (w 0xfa24b0c62b0fa9 0x236422043e9862e 0x296c1ff83e891b3 0x2596377844092c7) (w 0x103a4b3c20719cd 0x2cfc2e1840f8e8e 0x1614158856f0de6 0x141c326875d0e66)) (q (w 0x1d1e16482af0eda 0x103e1648b3f081d 0x1d1c2e18d3f0b51 0x24dc158856f0de6) (w 0x141c326875d0e66 0xb24157876d0836 0x170e2c2846306d6 0xdac2e1832914e1))) (q (q (w 0x22e43ab85a904b6 0x141c35c875d126e 0xb24157876d0836 0x1efa164c58508c6) (w 0x5dc0aa45c394d6 0x1d1e230879282ab 0x7360e689071181 0x9a60e2826910e5)) (q (w 0x254235837300a9 0x1834329864b0dda 0x9b4239881480ab 0x1974063409581e6) (w 0x18343cf88f31142 0x98c11f40c78986 0xdce1d988f281e7 0x8ca122c4670489)))))) (q (q (q (q (q (w 0x23e2119c07104f6 0xb41d342218442 0x1db410e88a088cf 0x228210ecb3f13b6) (w 0x14f2239c9db04be 0x2d520a1c14f0286 0x231a1dfc9c5077e 0x17ec4504653832a)) (q (w 0x48c329829c8cbb 0xa820dbc12f036e 0xd040ac84ab1006 0x194e2c289f90ade) (w 0x1db239dc0b10e75 0x326c58f47938bc2 0xc9e17c83269007 0x1766214841f0bb1))) (q (q (w 0x16b240ac8d7184d 0x16a246bc60305ca 0x1ad431089370cba 0x1d3232ec2eb1076) (w 0x125444842b5856a 0x17840fc82db0f0e 0x28144d1828a85b7 0x12560fc869f0c9a)) (q (w 0x1ad627884350849 0x12c625884b30cd9 0x7e450281a30515 0x19b62c184628967) (w 0x1f2a41dc0b10dd9 0xe8a376c0b10dda 0xfac37248f98796 0x241e4b4828a8dcb)))) (q (q (q (w 0xfac28885c5139d 0x27ac30b87208b8b 0x2c430787330ada 0x2d7c40a4971868e) (w 0x2ffc33d83090d7e 0x1c2c1a3847502c6 0x6ec61641638ba2 0x22c20bbc177173a)) (q (w 0x1e5a184c78f08da 0x15341d885ad05ca 0x333233dc4fb0e56 0xb9c133826b150a) (w 0xfac327837692eb 0xcf452183531652 0xfd428484590162 0x3942d984810f8e))) (q (q (w 0x1b1459f897486ef 0x1e5c17288108a13 0x1cac3ad85090a9a 0x13ec2f385e90d5e) (w 0xd8c1bb87cf0eda 0x394058845907ea 0xaec49887d50fa2 0x169a1b1c7a90b66)) (q (w 0x143c28483a90a9a 0x1d6c4d784af098e 0x179c2f486af0e56 0x1f3c4c1876d09f6) (w 0x19ea1bbc2bb0fa2 0xf343e387c508ca 0xc7c322850f104a 0x17a446b43f581c2))))) (q (q (q (q (w 0x131428785090752 0xfd456c84af098e 0x2164357872b0eb6 0xaec07085d109f6) (w 0xddc19e87cd0a86 0x37407080b106c6 0x16cc49887d50fa2 0x3c43c7433d8f52)) (q (w 0x72c44382e70762 0x6bc56c87bf0a9a 0x13ec3e186af0eb6 0xcf43e484bd0166) (w 0x1ea43e887d50576 0x18bc06e80b11262 0x81c65a40b38b66 0x34ca0d7c1231982))) (q (q (w 0x81e0108c450056 0x1f0a173c0490f7d 0x3bc4ad433d9172 0x3be3c887790f86) (w 0xd8e25d858d0e7d 0x4f40fc82570301 0xec60248a0c86ef 0xfd61ad8ae3094d)) (q (w 0xd6c36487510949 0x237c1888918894f 0x1f4a253c4a70c8a 0x16fc10844bb921a) (w 0x131e2f787d28423 0x148228dc51b0fa5 0x173c3e945218b7e 0x174e2e987d28b9f)))) (q (q (q (w 0x1f4a204c5bf0811 0x10043e943ff87fe 0x102e2df840a8803 0x1b1a2f6c5ed0fa5) (w 0x26d43e945ef8b7e 0x147e2df851e8d8f 0x1f4a364c9e30fa5 0x274c3e94751941e)) (q (w 0x235e2df8aa290b3 0x1f4a486c9390fa5 0x16fc56f493996a6 0x23be47787d292f7) (w 0x1f4a4becb1f0fa5 0x16fc57749899766 0x263e50f87d2931b 0x1f4a4cbc5bf1769))) (q (q (w 0x281c3e9422d845a 0x267657087d29333 0x1f4a4d1cc9b0fa5 0x266c3e949a5963a) (w 0x26ae53a87d29337 0x1f4a4d8cbdd0fa5 0x339c3e949b5947e 0x1fc63f887d2937f)) (q (w 0x5220c9c1930fa5 0x16fc3ce41498b7e 0x27066cb87d28f3b 0x31e24e1c5bf1795) (w 0x30cc3e949c98b7e 0x54e2df81529397 0x1f4a3cdc5bf0f35 0x22243e940138026))))))) (q (q (q (q (q (q (w 0x16762ce87d29113 0x1f4a248c4910fa5 0x27543e940cf819e 0x89e2df8226939f) (w 0x5b24a5c5bf1295 0x2c6c3e9416d8b7e 0x3c607887d293a3 0x1f4a0ccc1990fa5)) (q (w 0xb743e9443b8876 0x5160a287d285bb 0x2d82107c5bf041d 0x82c3e949d38b7e) (w 0x21f62df887c8417 0x1f7a028c5bf00a1 0x16fc3dc47df8b7e 0x209641287d28f73))) (q (q (w 0xbba226c44d0fa5 0x22343e942ef8b7e 0x259e4b387d2911b 0x1f4a4b1c9630fa5) (w 0x16fc6d449d5969e 0xb5e2df82d693b3 0x1f4a2dfc5d70fa5 0x200c3e945d799ea)) (q (w 0x17662ec87d29007 0x1f4a059c0b30fa5 0x1dec42f41af835e 0x1f4e2898c928ef7) (w 0x185242fc25d1141 0x144c66d49df88b2 0x2c438649e38c1e 0x2796058860c8e1b)))) (q (q (q (w 0x16a24f3c54317f5 0x1c820f4c5ab03d2 0xeec16c49e98162 0x27ae0fc84f685b3) (w 0x13f24fdc1f9109d 0x17a4feccab0bbe 0x31142874a018142 0x282e0ca82c0940f)) (q (w 0x1b362c283470d99 0x31ea506c4cf0025 0x146c0aa4a0f86a6 0x285e25a864a9427) (w 0x127c1dd85fd1699 0x13ec3ad864b0e7e 0xca40a08d2c8e7f 0x1fac2d4873f0b56))) (q (q (w 0x13ec395876710e6 0x1fae12f87d48e7f 0x8ea50cc16b19bd 0x19211ec23d198e) (w 0x1e2a01dc1e30076 0x2f1c5df41e388c2 0xfbc20d87209437 0x19bc1f98686943b)) (q (w 0x233c120466f8962 0x233e12f82e88d0f 0xe6250fc3f31121 0x16144f14a21876a) (w 0x288e0c2816693c7 0x222a512c4cf18d1 0x724473488b877a 0x2c402587790c1e))))) (q (q (q (q (w 0x12c49248e7807e 0x1545b584d6944f 0x39c134887b04ca 0xff43ca88770a0e) (w 0x724013803f0162 0x184a02ac77901ea 0x6ac30a87c30226 0x238c12a87a916fe)) (q (w 0x183c43b80d70dd6 0x1f7c211841f0c16 0x1de40e483eb0812 0x21ec20c40e78f92) (w 0x3c41ff879509af 0xf9c082805501ce 0xfc225844f010e 0x1efc013801b0046))) (q (q (w 0x3d427783890162 0x13c03587d50ef2 0x6ac08b826e80ab 0x1d9c0c188e30432) (w 0x239c047860f0e92 0x1f3403580550116 0x1efc0e48235007e 0x1de407a80b1009e)) (q (w 0x60c09c8c5e80ab 0x6ac22f800d061e 0x86422184470352 0x1d243b386e111c6) (w 0x72405885d10c1e 0x148c3bc83eb01ea 0x1efc01f80790f8e 0x12bc08981cc801b)))) (q (q (q (w 0x235c3b984ab13e2 0xfc31587d11282 0xc5c07a84ef0046 0x1de41f380950faa) (w 0x1efc01388e10752 0xe24006844b0162 0x1a2a035c04f00aa 0x2c9c08987d10a82)) (q (w 0x39e0588bc30aae 0x1f54073806b0a41 0x23841d483e7012a 0x72402a800d004e) (w 0xe2402787bf0ef2 0x10ec20c406b807e 0xea40358dab01e2 0x154006844b11c2))) (q (q (w 0xe24013877901ea 0x160c2d4400d809e 0x6ac3e8857d0a4e 0x238c31787cf088e) (w 0x183c0b0872b0dc2 0x72447384fb0ba2 0x1de43df8025004e 0x2c401f804b009e)) (q (w 0x1f1c3e683eb00f2 0x1f44236875680ab 0x2c41d283a90796 0x1e6c205406b8f9e) (w 0x1aa04ac38901e2 0x1744370844705fe 0xfac3e380b11916 0x111c17f88b300f2)))))) (q (q (q (q (q (w 0x1f1c05885d10dc2 0x255a035c07907d6 0x224c21086150a82 0xbfc3f483a9079e) (w 0x1b84221844708b2 0x2c46f287cf0ba2 0x2502073c7c707d6 0x26144ad41178c56)) (q (w 0x24943bc83a9022e 0x1b8422382ff074a 0x3464587cf0ba2 0x40c3ea827901ce) (w 0xfac03c80b10f96 0x39e04a87c30f8e 0x1f0c073805500d5 0xcbc2214055812a))) (q (q (w 0x15602a808a80d7 0x39e13c81af022d 0x1f54230892311f5 0xea423382ff01ce) (w 0x1f1c03c8921123e 0x102c20282f90f96 0x118403540e780aa 0x1cda035c7c70faa)) (q (w 0xabc0e585a905a2 0x18543e885410b0a 0x58403582790c56 0x39a035c6d10f7e) (w 0x102c210806b009e 0x1e40588ba3080a 0x2543e1805507d6 0x2254496406b8f96)))) (q (q (q (w 0x1efc48c83a90796 0x1b8427440958162 0x247c01685d1074e 0x2b2073c0b1009e) (w 0x91c3b2801701c2 0x1f443bc87d5025a 0xf34316853d0846 0xea41e2871f0796)) (q (w 0xbfc04a89190a82 0x1b84221844708b2 0x22c07380b10ba2 0x1e41f587c700aa) (w 0xe9c025800c802f 0x1744370844705fe 0x5c3e5806b06b6 0x1f1c1f580790162))) (q (q (w 0x12bc41540178116 0x18b442b887280ab 0x256316885680d7 0xf2423680b100d5) (w 0x113c3178919079a 0x1f3a035c017010e 0x2c41d3835d0eae 0x39c1d487e881cf)) (q (w 0x39a08bc04b0fa2 0x1f4408b800d10f6 0x5c03587cb089e 0x12dc46c848c81cf) (w 0xac1d480d70f52 0xe9c1d283410042 0x113c1f5800d020a 0x21c03586a30f96))))) (q (q (q (q (w 0xff43e4841f0846 0xf3c3f44105802e 0x41600b844f020a 0x12c3df8dcd1741) (w 0x39c0e0846d0396 0x5c22781050fa2 0x41644987e881cf 0x45e19388970f29)) (q (w 0x273c082887b01dd 0xb401584090f9e 0x1ac3e5835b06ba 0x113c0738117010e) (w 0x341d340ef802e 0x113c077806b0f96 0x224c1d0400d802e 0x3bc006806b8096))) (q (q (w 0x3600b844f01ce 0x5e07080d701b9 0x14602889f112c5 0x22a2073c9450ffd) (w 0x6c00b40ef899e 0xac06b40178046 0x9244df41058042 0x3ee07d81048273)) (q (w 0x1ef20d7c88f0c19 0x3fc28740f981f2 0x1f8c17540ff879a 0x1f2c4c1873e839b) (w 0x1d943c242478fa2 0x30f44ab424988c2 0xb463e787790fa2 0x285a187c00d0119)))) (q (q (q (w 0x1f241ae839f0752 0x113c49280b10f96 0xc3c227868d061e 0x4c4085893e864f) (w 0x1a6428f857d13e2 0xd64398889b004a 0xd643ca89dd1326 0x341938dab07fa)) (q (w 0x1d5a193c30f089e 0x1f2c3e8887b135a 0x1ac5d087bf0f9e 0xff422780b10f2a) (w 0xcbe1ad8327061e 0x1e9a1e2cbf10f19 0x1f42202c7d50a72 0x102e05887cf078a))) (q (q (w 0x4743df8467037d 0x10660f782410226 0xc9c197840b0f95 0x2c420c8c108817) (w 0x102c2ef87c100f2 0x141c34f851d089e 0x2c4193800d0f9a 0x26b43bb440b861e)) (q (w 0x13c02587bf0833 0x18543ea4421807e 0x279c2a0843b84aa 0x1efc08e8085047e) (w 0x17340fc87c30266 0x108420587df1206 0x112c1f580790fa2 0x1c2c283869f0f9e)))))))) (q (q (q (q (q (q (q (w 0x1f043e685d10e7a 0xc9c187832f001a 0x17ec21d440b8162 0x474042823f0a82) (w 0xd041d3804f0f7e 0x1f7c481872113da 0x1a7c3e487cf07d6 0x2c42e8870b0a0e)) (q (w 0x10841ff81168843 0x112c03c87cd0816 0xcbc193830f089e 0x102e3e5800d0f82) (w 0x12c4109828916ed 0x110411f824100da 0x11d4377869f0936 0x2c9c288860d0a0e))) (q (q (w 0x44c1a0831f066e 0x2c4028894d07d2 0xffc3e487cb07d6 0x84e21c87be80a3) (w 0x84c29e8541110d 0xfc02787bf135a 0x261444987d100a2 0xcbc03c80b107fe)) (q (w 0xc9c3e7800d0f82 0x113c2258b570752 0x255a028c30f0816 0xea43e782138162) (w 0x148429b85410b6e 0x113c2058b5700a2 0x16ca028c327061e 0xbf2082c0e1020a)))) (q (q (q (w 0x1ac1a880211bf6 0x1c52193c8930096 0xf34184432f8e0e 0x147c4ca43518796) (w 0x1f443c789448817 0x37407d83a68843 0x14142118351002e 0x18b448c83cd0e3e)) (q (w 0x224028830f089e 0xd6c5e24051801a 0x26dc37e8cdc861f 0x10e60f78c1086a3) (w 0x2dca1a8c3bd06a1 0x1e1c3e143bd80a2 0x112e3cc87be8877 0x2392258c4090025))) (q (q (w 0x12de3df85211436 0xe601c8d9b01b5 0x10663e084190f99 0x352274c1f90f85) (w 0x1fc079452780e2 0x1d9c20d8cb280ff 0x3ce3b682991142 0x232a14cc0830889)) (q (w 0x824492455788da 0x296c0288da28b6f 0x1e52306caf30c17 0xd6430583171656) (w 0x1a360c18b808d17 0x1bf6305884711c1 0x143a390cb8d0921 0x32c254473f899e))))) (q (q (q (q (w 0xff4503474987fa 0x136420f89bc8eaf 0x1d9e4ae89bc8ecb 0x1f2a3b9c8d301f9) (w 0x7743df44d789ae 0x1e16022863283bb 0x152429483230c01 0x174605885d08f1b)) (q (w 0x27bc22086290d79 0x1af61f9846508ba 0xcd23cac89316a1 0xe7c228804b138a) (w 0x121c0a44335874e 0x5c44a541498c16 0xac5f147bd857e 0x1f7e0bd87f10a36))) (q (q (w 0x2d1204dc17b0135 0x193446582e9027a 0x15423f4c0b10d72 0x70403245518e2e) (w 0x2c442f47178752 0x2c408e807e90bf 0x6ae05881aa90e7 0x6b20d4c0b10351)) (q (w 0x2c417641ad8162 0xbae05882ea85db 0xba211fc0b1047d 0x2c411d42e98162) (w 0x90605882408477 0x127a24ec0b10939 0x2c44f6449f8162 0x13ae05884ea90ef)))) (q (q (q (w 0x13e227bc0b109ed 0x2c427d44f98162 0x13f605884fc89f7 0x141a3b4c0b10ed1) (w 0x2c430745078162 0x223e0588b128c1f 0x2e4244ac0b11725 0x2c438c48978162)) (q (w 0x17c605885f08e33 0x32ea325c0b10c95 0x2c4093489b8162 0x1d4e0588752824f) (w 0x138a3b7c0b10edd 0x2c43c544e38162 0x22a60588cd28f17 0x1e7a3cbc0b10f2d))) (q (q (w 0x2c43d5479f8162 0x1eb605887ac8f57 0x3a2052c0b10149 0x2c442d40e98162) (w 0x69e05881a690b7 0x206a3ecc0b10fb1 0x2c4487481b8162 0x236605889089197)) (q (w 0x11d23b6c0b10ed9 0x2c443f44758162 0x238605888f290ff 0x156a3ddc0b10f75) (w 0x2c4448455b8162 0x10b6058842c9123 0x212a3f2c0b10fc9 0x2c43d9484b8162)))))) (q (q (q (q (q (w 0x228605888a08f67 0x20023acc0b10eb1 0x2c42fc48018162 0x67e058819e8bf3) (w 0x9a22eac0b10ba9 0x2c432a42698162 0x239605889448cab 0x229a121c0b10485)) (q (w 0x2c444348a78162 0x239e0588954910f 0x1cb2479c0b112a1 0x2c4063472d8162) (w 0xdce0588372818f 0xb6a47dc0b11291 0x2c41b142db8162 0x58e058816286c7))) (q (q (w 0x142210ec0b10439 0x2c44ba45098162 0x205605888149213 0x21d23bdc0b10ef5) (w 0x2c432e48758162 0x1e4e05887928cbb 0x19ea344c0b10d11 0x2c4239467b8162)) (q (w 0x1086058842088e7 0x922168c0b105a1 0x2c446742498162 0x78e05881e2919f) (w 0x278a25bc0b1096d 0x2c41e2490f8162 0x6be05881ae878b 0x91a496c0b113d5)))) (q (q (q (w 0x2c450b42478162 0x251605889fc9283 0x1a1a34bc0b10d2d 0x2c40e646878162) (w 0x2136058884c839b 0x287211ec0b10479 0x2c407349498162 0x1fe058807e81cf)) (q (w 0x287a079c0b101e5 0x2ec4e740b18162 0x12c62588c189297 0x27fa3dec10f0f79) (w 0x9ba4a8c60b13a6 0x8640488141031a 0x16ac472877f0492 0x26b42238397110e))) (q (q (w 0xd3417f83a90e3e 0x8d41ad83a70746 0x1cac01187c707d6 0x1f442e886e109f6) (w 0x1efc20080bd0166 0x36ac1678dab052a 0x2444c283a28123 0x246200835b0046)) (q (w 0x1f0c3d481c90e5d 0x6363df80b30ef2 0x1f0c124c1c90d75 0xe2407887bf0ef2) (w 0x13c0c684cf144e 0xe2407883ed178a 0x3572137c35b0956 0x24943518a271126))))) (q (q (q (q (w 0x38405987e1099e 0x1840c7817c8e5f 0xc4199802f10d2 0x12c449879500d6) (w 0x1f8c123406186b6 0x263c4e089ba80d7 0x184187804f00d6 0x9bc006838901e2)) (q (w 0x12ac25684010e5e 0x632006c2f706b6 0xe240788061809e 0x36006830f0096) (w 0x73435788651ae5 0x2f1401f804b0fc6 0x2484383838108fe 0x3c4006898b05fa))) (q (q (w 0x1cbc13786c70712 0xd6c25584ad0802 0x1ae1898918801b 0x133c187804b00c1) (w 0x3c41ad84ab001a 0xd6c424400d8712 0x1ff2030c00d0046 0x280a0bec7ff086e)) (q (w 0x3404889f306f6 0x2f5c3738680831b 0x21c08085b11a4a 0x322c292857d137a) (w 0x63417e890d0a3a 0x19141ad80230052 0x24405e89f300c2 0x1abc3ec4101801a)))) (q (q (q (w 0x1f440be828d10f2 0x1c1c25780b3015e 0xa448f87bf0fe2 0xbf42148cab03de) (w 0x8c08083a306f6 0x2f44f9806106b6 0x34048838901e2 0x213c43a87f882fb)) (q (w 0x5f431587d50f9e 0xbf42148cab03de 0x1efc3e383a906f6 0x1fc448f894d0746) (w 0x2cc03086450202 0x2f4011809113e6 0x3c400680af0052 0xe8a006c35b0712))) (q (q (w 0x13c37887990b72 0x24941244061825e 0x2461f6835b11f2 0x1a5c0898bc30f71) (w 0x34048803f0046 0x18428388f50f7e 0x3429087cf06b6 0xfb43bc40618f86)) (q (w 0x107453f406180c2 0x24618b860b022e 0x34048879b00c1 0x40632587ca80c3) (w 0xd6c21882cf0f71 0x7246b94117801a 0x141c47a87bf0ef2 0x5f61f6803f009e))))))) (q (q (q (q (q (q (w 0x1f2c32584af0949 0xff41fa865707fa 0x23e41d183a9130a 0x45c3e383c707da) (w 0x45e0be835b00c2 0x22ac08585670b2d 0x1d9c15082a5113e 0x2f140288ae3004a)) (q (w 0x293c31584ab078e 0x18408b879b0182 0x1ea2030c00d06b6 0x160c3e587c30c72) (w 0x17bc06e88f90752 0x1ee405e80231406 0x1cc428f80910f36 0x341ad83ed00c2))) (q (q (w 0x2460e0871480c3 0x184489411798fa 0x45e38381170f7e 0x3941e682c300c5) (w 0x45c07085b301ba 0x1f5200ec023003a 0x16cc3e7862d0f26 0x5f662a81178fa2)) (q (w 0x340be804b01b9 0x1c1c489417d80c2 0x18402787bf031b 0xc3c383801d02fa) (w 0xd6c44c401d803a 0x7366f687ca82fb 0xd6c123c04f1789 0xcd2124c01d017a)))) (q (q (q (w 0xd6c1fa82f70622 0x9bc02889c284df 0x26b46b9426f801a 0x141c01f804b11ea) (w 0x147c398826f02fa 0x1ee20bec7bf001a 0x7405e800d06b6 0x9bc37e84aa84df)) (q (w 0x7405e824902fa 0x212a00ec06106b6 0x9451382a1054e 0x1845e284a70096) (w 0x3041ad800d0f36 0x740608247003a 0x16cc197400d86b6 0x31f40e080bd0182))) (q (q (w 0x1c1c06e8222803b 0xd6c441801d0b5e 0x1f5200ec0c1017a 0x2f12030c78f0ab6) (w 0x761ad804f003a 0x1f2a0bec8530f51 0x1f444f288cd1182 0x9261ad84aa848f)) (q (w 0x38a137ca27061d 0x9ba03bc0e100ee 0xbe419980770e7e 0x12c1cd831d138e) (w 0xc3c006808d01c2 0x12c06e826f01de 0x237c0354077861e 0xd6c255806b8c8a))))) (q (q (q (q (w 0x1de1878077144e 0x1de03b84a704dd 0x1efc006862f0831 0x1ac025803f003a) (w 0x1a62035c30f0492 0xd6c028839f117e 0x1d843bd4051861e 0x1ae44d682470fca)) (q (w 0xfc3df850711ea 0x1ac03b830f0096 0x245a071c00d003a 0x12bc31587d50e0e) (w 0xc443f080e3041e 0x12ac25786fd00a2 0x1b1c1878025001a 0x1461ad84ad06b6))) (q (q (w 0x21ea071c54105a1 0x127c325846112c2 0x1dc187804b0f96 0x12bc02887c700d6) (w 0x402028c35b0956 0x43c49f83ed0cae 0x295c2ec84af041a 0x15841d488891b56)) (q (w 0x15f42928c8b0a3e 0xa4006835b0e62 0x1440608023017a 0x1f2c47087a880d7) (w 0x195c1d183a900ef 0x2f41ad83ed11f2 0xfea077c0510046 0x25a436c830b0006)))) (q (q (q (w 0x1b8c0e387c70c76 0x262410a81f7030e 0x86c4f282d30ede 0x58408e89fb0522) (w 0x1f3c3e687c30fa2 0x3bc28e84930f82 0x743df800d00d6 0x1ae02880c1015e)) (q (w 0x3be02880bd0165 0x1ea43e181f90569 0x2f405787c101de 0x3be00680510182) (w 0x1f2a080c9731235 0x17341f58a570c72 0x14442c185610202 0x7e43e787310afa))) (q (q (w 0x2bc00e87bf13f6 0x3bc1d183a90052 0x8c1ad800d0f82 0x3043e180bd0f52) (w 0xab410d400d80a2 0x1ea43e1800d0da2 0x2f4057801d0f7e 0x36028806b0182)) (q (w 0x183a00ecdab0951 0x1e2a028cbfb1102 0x11b419e406b98ce 0x40617787c681df) (w 0x15942888739037d 0x1c46fc41c782f2 0x146c4cd420d996a 0x2fdc0708de8842b)))))) (q (q (q (q (q (w 0x91e27789250092 0x1b8c3c784eb09d9 0x118445389e50daa 0x24941ed82468493) (w 0xb84145424789de 0x141c323864d0e3a 0x216a137c1f90ba2 0x234055428d89e2)) (q (w 0x28c240808c8523 0x1c52046c07114ce 0x17c2051c2bb018e 0x201c12240c78226) (w 0x21c42b42ad8f46 0xb0e19582f4856b 0x864167c32b1985 0x1bd417582ed118a))) (q (q (w 0x8845db42d18d5e 0xe4c1b3864a8443 0xbbe4f286d50756 0x6aa17cc4b51195) (w 0x764492430b8226 0x91e0f08246861f 0x35c00780710221 0x1240708c7d00ae)) (q (w 0xc462d989250062 0xe52189c6470ba1 0x221c36a85411b12 0x247448b432f93ca) (w 0xd9e3f68686866b 0x262c1c0c923122d 0x218c01e806506ea 0x1f2a1c9c00f090a)))) (q (q (q (w 0x100c3e6439b8932 0x1fe44568506878f 0x234407e43ed905a 0x1e4c3e740fd807a) (w 0x204c0df43f58fa2 0x20f43e843fb837a 0x1e2c17288868833 0x31442d9441d8a86)) (q (w 0x1f342ac8aa8886f 0xfc0e081b10eee 0x91c02f80650f7e 0x16cc01880e107b6) (w 0x8d449286a30022 0x16b417f89a08363 0x19401f81c1072a 0x35f43e6424780be))) (q (q (w 0x141c47a87770356 0xfc494802e894f 0x16cc01881cb094e 0xa9c10644a7924a) (w 0xec40ac894f0516 0xcdc19684a70f7e 0x6c43e883b3048e 0x141c39586d50c9a)) (q (w 0x7e43e5868513ca 0x16cc01887c301c2 0x1f1449286a30022 0x37b41f687be8363) (w 0xfc02481c10afa 0x1940c781970076 0x22fc088827900be 0x21c4978b090156))))) (q (q (q (q (w 0x134407081b10f82 0x4401884d310c6 0x113449286a315c6 0x16cc05e8437001a) (w 0x36c0388a0a8077 0x11420c7c03101f2 0x174196818f0942 0x218c17e801100be)) (q (w 0xc401383551a6a 0x24942d986a301c2 0xee2d9803b017a 0x27843df8bed096d) (w 0xb0429b8087133e 0xcdc19688bf1416 0x311403883e301b6 0xdd40168021004e))) (q (q (w 0x27cc25583fd01f6 0x7429084810a1e 0x314c070862f017a 0x8601d800d099e) (w 0x35c469842313e5 0x2f401083c90062 0x8601d80e1099e 0xd7c25787570949)) (q (w 0x18b43ea8117122e 0x18bc06e80b301c2 0x1c1c016c0e50902 0x6aa010c03b0042) (w 0x1b5447a83950e2e 0x6201dc9e50a0e 0x6602f8063029a 0x10ea07dc1cb0e59)))) (q (q (q (w 0x30c06b82a7015e 0x1f0461f83ff0846 0x45e072802101c2 0x15fc0d8c3f50fa9) (w 0x30c42082a70bde 0x39407083ff0846 0x83601480210056 0x1f4415781cb1099)) (q (w 0x91e3df88570f86 0xa41068a29123e 0xb0450580d2841b 0x83406d80d7045e) (w 0x34e072803101c2 0x45c0698049048d 0x39426a862d0062 0x271462283d907ba))) (q (q (w 0x86c3e140d387a6 0x247c3df87cf015e 0xa9c04384550636 0x135407080730186) (w 0x86c3e741178042 0x8a4046420d8f86 0xe1463e82c100b6 0x311426a807301f2)) (q (w 0x23410687be811b 0x8c014857d022e 0x3e442082a7015e 0x135403982070186) (w 0xf641ee802101c2 0x34c1e989c5188a 0x1f0c6e58786811b 0x2cc38387090f82))))))))) (q (q (q (q (q (q (q (q (w 0x1e22046c021011a 0xc6c20488151062 0xea4064845305fe 0x34e45f86930902) (w 0x45e3c382e11259 0x3bc103c6b90a0d 0x18bc106c62d0f1e 0x67a117c235011a)) (q (w 0x1f0c157858508da 0x102469c82550da2 0x22fc22a84530636 0x1f4411787c1010e) (w 0xf24240862f0d26 0xea401080e1011a 0x1bac4918440811b 0x67e61383470d9e))) (q (q (w 0x1f52117c2fb0811 0xbec1ef862b0702 0x67c3e788310812 0x1f243e183a9055e) (w 0xc6c17f87c50042 0x67e1f5808d065a 0x843e483a91029 0x2632123c2ff0f8a)) (q (w 0x2422160ca530a6a 0xcde17282fb8972 0x91c3e782c11061 0x67c229886306fa) (w 0xc6c04686a3010e 0xb6c418419f865a 0x121c3ea88150f9e 0xbfc3e286a30752)))) (q (q (q (w 0x2cf2123c32d0636 0x172c3b5875b1246 0x20c41f581f90bc2 0xb6a160c2af08a6) (w 0xb042278215055e 0x1f0401087c90f86 0xdf431583de8583 0x9404b805686ab)) (q (w 0xdec41380f9031e 0x294c2f7862b07be 0x16cc01886a301c2 0xd542278215124a) (w 0xabc12382c10faa 0x843e4819f0f82 0x234196831b0f86 0x18ac11783de842b))) (q (q (w 0x1f5410a84531062 0x91c196831b0582 0x1f240cf87c1055e 0x67e04687c30042) (w 0xea40cf88150f9d 0xbfc3e280210f92 0x1f3c49185da833f 0x1f341f587c91062)) (q (w 0x116415787d1083a 0x8bc35184870faa 0x24941ed83a908ae 0x856351886308f6) (w 0x8c42681c100ad 0x30c06b825f054e 0x27c04380990f82 0x16cc01080e1042a))))) (q (q (q (q (w 0x1f540cf87c50f86 0x218c1bf8847090e 0x114204cc08d0d46 0x10ac08b421587fe) (w 0x11542288079083e 0x45e039821501c2 0x1a8c55387c107b6 0x8be49285b30062)) (q (w 0x32d402d8c0b14cd 0x4d425d87ce80b7 0xa424d81b5068e 0xf7c06b837d015e) (w 0x1740078011012e 0x1a8c070804900b6 0x24942d980310f8a 0x163420b82c280b7))) (q (q (w 0x138c0e588870736 0x1f2c3e88923145e 0x17dc157805b0f7e 0x1bd439586ef0c62) (w 0xea421884fb13ca 0x2a9c04787c50f92 0x11543e1822f0d46 0x114425888d707d6)) (q (w 0x840cf808d0132 0x24942d98031022e 0x26455387c10f86 0x16e04686a3033e) (w 0x15141918a4714a5 0x260c2c6849905ea 0x118c466870b0b06 0x2fc42fb89e50ba2)))) (q (q (q (w 0x23c21887d11bda 0x1a8c30587cd081a 0xf3c44988630f96 0x1a8c49287c30786) (w 0x23602d83a90042 0x2663e687ad0fa9 0x182c3e883a908da 0xf2431683cb0902)) (q (w 0x16e046805b079a 0x2e5c046c3bd1365 0x37424081178a1e 0x67e07083c9124a) (w 0x384287808d0169 0x289c6f441b580b6 0x67c070884d0382 0x325c47f422f8b66))) (q (q (w 0x1343df424784aa 0x1e3c157822e8583 0x1f0c02d87cb0206 0x1f2a0dac1b50faa) (w 0xd417e422f8206 0x16c0cf848508f6 0x271408b41b5836a 0x6d435180e5006a)) (q (w 0x45e02d80e1033e 0x1f420cfc26d09d5 0x35bc25781b9050e 0x1164049850f1ae2) (w 0x13ec47e874b033e 0x18bc07085e11236 0x35c07e80748127 0x271401e80190046)))))) (q (q (q (q (q (w 0x4c287847708fa 0x1f14010809300eb 0x394070805b0f22 0x1f5408b86a30792) (w 0x8c46980d68127 0x1d200cc03d0032 0x38402d81170042 0xf635183c901ca)) (q (w 0x294c25785831195 0x147c0cf84590a1e 0x1e443ea8093007a 0xf602d80e10d46) (w 0x29ec36b802718e1 0xb9a03ac50f14a6 0xc403281c10fce 0x23d403a8d45007e))) (q (q (w 0x2724043820d0a0e 0xbdc61b88d70666 0x143c31787af0196 0x16c01080e10902) (w 0x1d628f803d022e 0x24e2f082af0c41 0x24c2c1851f14a5 0x1f0c3ea84fb0eb6)) (q (w 0x138c12386028197 0x7bc0fa82830e52 0x1f4c4b885c907e2 0x1f3c28985890b16) (w 0x178448d89731352 0x1d6c04980cb0faa 0x1f3427d874b0faa 0x843e481170f8a)))) (q (q (q (w 0x1d601e80750f86 0x1e2c065c2e518b5 0xe1c2c185930fa2 0x1f5427d872b06ae) (w 0x1e3c0e0884c81fb 0xa9c05781030996 0xd1c308849b0f96 0x116443180fd0f9e)) (q (w 0x1f344f286ef01c2 0x3f649280310faa 0x19402f8023031d 0x115418d8333033f) (w 0x38458c83eb01fa 0x843e4801300b6 0x45c01e80310f8a 0x3f649280750166))) (q (q (w 0x32d401f87770f7d 0x25c032805f0382 0x3a20dac03100e2 0x3a63e483eb1246) (w 0x44074809f1451 0x35c057802300be 0x3f404387c1036a 0x38449287cd0062)) (q (w 0x8400980b300b6 0x27e08b803d00ea 0x4c04f84810a1d 0x38408b803d00ea) (w 0x18a01ec05b0042 0x30c07c8a0b0046 0x6d43e040758062 0x67a04fc0e1010e))))) (q (q (q (q (w 0x27c22a40e98062 0x289c011831b01ae 0x4401884870f9a 0x249435185b301d2) (w 0x38402d803d0c5a 0x6fc0f38074813f 0x2a9c22a8135012e 0x63c50180290636)) (q (w 0x3c008809f00c6 0x1a8c243802101d2 0x24942d980310c56 0x38402d803d0c5a) (w 0x10a404e8bde813f 0x20dc17e8765001e 0x27c251827d006a 0x121c49285b30042))) (q (q (w 0x38402d862d0d46 0x245a01ac03d0c56 0x23f4049403d855e 0x2d2049c5831236) (w 0x384287801312f6 0xd4305805b0042 0x27e37c87be813b 0x9e411383311319)) (q (w 0x2d63e08087154e 0xbd41a083231085 0x163436a85e30afa 0x138c3b481590b06) (w 0x7e4379846313ca 0x1f3c05a82af122e 0x1f5431587d1099a 0x23c15787cb122e)))) (q (q (q (w 0x12bc3e287c90f86 0x10c4010860b0026 0x1d205ac09d006a 0x1cc05380c30452) (w 0x38404384530812 0x24942d9805b0042 0x1e1a03ac0b5013a 0x35c06180af054e)) (q (w 0x25e04b80e881fb 0x384039840908a6 0x27449285b300b6 0x1f0407e8021016a) (w 0x1f0c01080e100ea 0x27449285b30062 0x27dc10a4075816a 0x3f60f087be81d3))) (q (q (w 0x160c6dd811792ee 0x29c07482fd070e 0x4441a382310452 0x3c00881950f9e) (w 0xa9c02f80630fe2 0x30c05780230052 0x16c07080d7020a 0x1f1401087c90f86)) (q (w 0x16cc01880350c16 0x1d405a809d124a 0x16c070809680eb 0x16cc03a80b5124a) (w 0x52c0554097813a 0x18a053c00f00ca 0x444505819b04fe 0x115418a82fd014e))))))) (q (q (q (q (q (q (w 0xd402d80e1012e 0x1c405a89250062 0x2742d9807500e6 0xbf40cb8d30812f) (w 0x18c00780110222 0x25c39a802300be 0x2d403a807100e6 0x2742d989250062)) (q (w 0x280203ac05b01c2 0x38439a80df0046 0x4a04bc9250b66 0x12bc5a486fd007a) (w 0x121401a805b012e 0x121c3ea80210f86 0x120449285b30062 0x12bc59e403d80ea))) (q (q (w 0x25c0c784ca812f 0x16cc070891b11fa 0x70438d4097924a 0xe1c26587cf0b06) (w 0x1efc04b80130fe2 0x9402480230f8a 0x16c01f8a27004e 0x843e487c3006a)) (q (w 0x1f5423d848505fa 0x24942d98031090e 0xf415380750902 0x160c08b859a8093) (w 0x1f3c0578387068e 0x4c41880f9020a 0x24942d980310f92 0x4141c340a78f8a)))) (q (q (q (w 0x2ae49285b30062 0x24c05580cd012d 0x18c0508195014e 0xa9c02483e900be) (w 0xbf43ea8031007a 0x121c2d989250f86 0x1d4240847b090a 0xd402d802101c2)) (q (w 0x11f464e80188043 0xf2404e89c508ee 0x16c01086a301ca 0x9c6a2401981c2) (w 0x1b1c57180111356 0x1a8c07080bf003a 0x7600c89250b66 0x1e54018801301b5))) (q (q (w 0x8600c80e10176 0x16cc05d817b0549 0xb9411d40358032 0x4743bb85070d3e) (w 0x1fc43df803f0f9a 0x16cc01883b1005e 0xfac43b403d924a 0x1e43ef845106ce)) (q (w 0x1efc45f83db065a 0x218c17e81bb00be 0xf41a08357004e 0x444007803503de) (w 0x38401082bf057a 0xc400e87c90d46 0x1d443e0817b124a 0x8600c85b30176))))) (q (q (q (q (w 0xafc1ae84e106f1 0x1cc4ac80d50026 0x1a8c070817b0042 0xc400c80bb003a) (w 0x1f32010c9250b66 0xbf43bb833f062a 0xe1c0e0814f10c6 0x252c3e080e100ca)) (q (w 0x1cc01f83b10f7e 0xaf4088800f12b2 0x289c0098735057e 0xc405d801d005e) (w 0x249435180190b66 0xea40e586cc806b 0x1f243e8859b006a 0xec43df80210f9e))) (q (q (w 0x1cd415f87c5007e 0x740178a270026 0x6449280310176 0x79403240358b66) (w 0x444007803507b6 0x256415f82bd00e6 0xbc51380130e6a 0x2ec00e86a301c2)) (q (w 0x24942d980310032 0x1c415e80d4805f 0xa9c4918634806b 0x1cc44980130e6a) (w 0x52c1d487d1103e 0x253c02f81c103ca 0x5bc0128111001e 0xd401087cf003a)))) (q (q (q (w 0x16cc05d89250062 0xf607080190d46 0x52c4498073103d 0x3c02f805d06c2) (w 0x1cc4dc83268093 0x36c06a80390026 0x9c0248111057e 0x8401a803d005e)) (q (w 0x38400e80bb0062 0x24942d986a30032 0x2ec0b782a0803b 0x862d98019057e) (w 0xe4a017c2a10031 0x249407080870e02 0x121c3ea85b3054e 0xf5201cc01d0d46))) (q (q (w 0xe74275403d83ca 0x1f242c1845905f2 0x1e4c3e782d5100a 0x1f5401c803d0fa2) (w 0x384242848710c6 0x44400780bb003a 0xa9c49286a30042 0x7201cc5b30032)) (q (w 0x642d980bb041e 0x740438b08803b 0x1a8c49280210222 0xd4017803901c2) (w 0x6435185b30176 0xea420c401d81c2 0x1f3c02f81c103ca 0x740bd8025129e)))))) (q (q (q (q (q (w 0x2ec01a8111001e 0x16cc351801901c2 0x24940188021124a 0x12bc48b400f8b66) (w 0x864738602803b 0x143c06b84231889 0x135404684b0805f 0xbe0178b97099e)) (q (w 0x3e428780731889 0x4c012820e8073 0x2e5c008808d00be 0x114c04380390a0a) (w 0x2ec018802f144a 0x3c240801901c2 0x7c4f08098805f 0x1f44039801701ae))) (q (q (w 0xea41e6871f0792 0x18b40708b970a1e 0x37434880fe802f 0x23400b80b301ca) (w 0xf2200bc00f0c16 0x140c4e280e50ee6 0x38400b848108ee 0xf3406e4017801e)) (q (w 0x6400b80bb1406 0x5e007862f001e 0xa940ac817502a1 0x141c27b88f503de) (w 0xe63e0878f003f 0xcb445f8aa700f2 0xf24240862d0032 0xf600b800f0c5e)))) (q (q (q (w 0x213403c81d501a5 0x18b43e0878f003e 0x1f243e887c50792 0x1a4c01e82fd0bba) (w 0x3c28280170c5e 0x21c6b3401f8032 0xa9c15f8111003e 0xbf41bf803501b6)) (q (w 0x3842828693007a 0x6405d862f002e 0x7e00783c90902 0x272403c80870071) (w 0x1cfc287801305ae 0x3841e48481003e 0x3c316862f002e 0x260a009c0190176))) (q (q (w 0x232c16b851f0136 0x213200fc4af141a 0x72c00f80db054e 0x9b410487d10f7e) (w 0xbc01887910faa 0x6407080bb0026 0x3c316862f002e 0xb419a87c88027)) (q (w 0x2cc3d482bb0faa 0x3e007862d0026 0x42427981870c49 0x2df436185a70b52) (w 0x169a009c5e715b6 0x4c1dd881b0c2e 0x1d2c13082590c02 0x13ec3cb88fd0e56))))) (q (q (q (q (w 0xa2a009c4611236 0x18ec2ea815b046e 0x95c17082cb0f0a 0x5e47a82e504b6) (w 0x23ac22283210731 0x17c200cc4c1196e 0x1efa002c005000e 0x158c3df40079836)) (q (w 0xb6157885e803f 0x342c12081ef0b89 0xaac0d3402f823a 0xe605287be806b) (w 0x124201ec1770f7d 0x1f0a024c721057e 0x284c3df405b90fe 0x2dc4190866e80bb))) (q (q (w 0x279424f883b0dc6 0x1f1444787c880bf 0x189a031c7c70f9a 0x18a425f83af12f2) (w 0x127c41d86e10da6 0xdda032c5d10c1e 0x9ec69e407385be 0x2360a9856880eb)) (q (w 0x24e3ea878f03c5 0x25c204bc41713dd 0x240c3e487cf07e6 0x1cc1f040998f8e) (w 0x236c27d86af0d76 0x26e3b180739236 0x2eda02dc7b100b5 0xabc079409d87f6)))) (q (q (q (w 0x2962a180128143 0x29e49182af11d1 0x1da055c9230485 0xabc11540778b82) (w 0x30e339823c816b 0x1462066c1c30fd1 0x7bc11d40d394d2 0x6b412981aa81af)) (q (w 0x4bc110809c81b7 0x3960f08cc0813b 0xd744b381930221 0x119c48f40e98a36) (w 0xfc34b404f809e 0x3e629f83a50226 0x1aea027c317009d 0x247a066c507019a))) (q (q (w 0x23402685210aea 0x182c3e340ff8b5e 0xefa082c45908c2 0x16b208bc60b062e) (w 0x1efa09ac3b305a2 0x146c662414b813a 0x1944293414f8f7e 0x32d401480310116)) (q (w 0x4bc0de891f013a 0x123204ec04d0053 0xf42097c3ab0982 0x994321815188d6) (w 0x2343df4153825e 0x2b8c18f882a811b 0x1b720adc5b3095e 0x17842e4894903ea)))))))) (q (q (q (q (q (q (w 0x174439e86850e96 0x206c3ad8a8082ef 0xbcc26085e10d0a 0x11a41e8418785e2) (w 0x63e0978a110d8a 0x902072c0e50f7d 0x1341a641938512 0x65e43a87c6809b)) (q (w 0x2a020cfcc5f0619 0x25041a2846908de 0x6b627d875b096a 0x6d60af858b0add) (w 0xfac142801d0951 0x1cf42f089e90b92 0x209200ec0af0ba2 0x1c520dccbbd095e))) (q (q (w 0x11742ff41bb8572 0x18920dfc465037b 0x169a0f0c3f917a6 0x185c06541e386d6) (w 0x1f3a065c8670f16 0x19ea0f0c8e903c2 0x79600787c708ca 0x8613385e90041)) (q (w 0x20ac26484150195 0x1d2c39581e515ba 0x1cea065c54309f6 0x74c17641bd837a) (w 0x7d64a087f683cf 0x79a106c8170fe5 0xe1419c41e784b6 0xd7c2c04227996a)))) (q (q (q (w 0x8a628d8a3d136a 0x114c22a83fd178d 0x182c23c83e8847b 0x44c5a58796848f) (w 0x44c2a08d8884a7 0x3c05287c684b3 0x11e0018046814b 0x12c4c9406780ce)) (q (w 0x1de466e87d08097 0xc1c41442658f92 0x117c22d83b3177a 0x7d610681f484f7) (w 0x8362e089230c95 0x12ac1f58a971321 0x1f1a13ec35f094a 0x6ba13fc1b904f6))) (q (q (w 0x17e40698083005e 0x15ac08e83071a16 0x174438585070d3e 0x1c0c28b84748507) (w 0x19464c838b060e 0x284443a8461040a 0x1732032c9e5119a 0x150c3d142858a2a)) (q (w 0x240c6b6428790e6 0x2c3a144c7c30f9a 0x68409842c38b06 0xb2e0d088ae8263) (w 0x1efa0bcc1790f7d 0x6cc3df417582ea 0x4ae09587be8367 0x1efa0ecc1d90f7d))))) (q (q (q (q (w 0x24cc3df416b82d6 0xb5649087be85a3 0x2bb216bc9a70f7d 0x6844be42df8342) (w 0xbce48587be85e3 0x1efa17ac8510f7d 0x6845df42f9932e 0xc8660187be861b)) (q (w 0x1efa193cc4b0f7d 0x1bc43df432d982e 0xcd60d08c3a8663 0x1efa19fc8c70f7d) (w 0x25fc3df43479882 0x5a60b487be869b 0x1efa1aac9cb0f7d 0x37043df4361970a))) (q (q (w 0xdd63fa87be86cf 0x1efa1bbccb90f7d 0x68450a43798aca 0xdf60d08d5e86f7) (w 0x1efa1bfc4910f7d 0x2d9c3df438198da 0x5b60b687be870b 0x1efa0efc1df0f7d)) (q (w 0xa543df43938a66 0x6460c887be852b 0x1efa19cc3390f7d 0x1ed43df41238246) (w 0x82610487be8733 0x1efa1cdc7dd0f7d 0x7b43df439d8ce2 0xeae37487be83db)))) (q (q (q (w 0x1efa099c1330f7d 0x6dc3df415582aa 0xebe24a87be836f 0x200a1d8c5bf0f7d) (w 0x28643df41a18342 0xefe2db87be877b 0x1efa024c0490f7d 0xfec3df405b80b6)) (q (w 0xc3e18787be8787 0x1efa0e3c1c70f7d 0xc443df42218442 0xf2e5d287be8623) (w 0x1efa07fc0ff0f7d 0x1343df404f809e 0x89e11387be809b 0x1efa04ec09d0f7d))) (q (q (w 0x3c3e340298052 0x14540fc892687a3 0x145a1e9c5230da2 0x4240da82b312de) (w 0x1c0c1e985851176 0x153c3ad873d1932 0x13ec2e887330a9a 0x1f143b4875d0026)) (q (w 0x1f5423087d10a46 0x356c28d401387a2 0xbfc12942b38a22 0xabc05288a084a7) (w 0xb6c3e440a58f86 0x2d43e142db855e 0x15241b6872687a7 0x1e5c231818b0bce)))))) (q (q (q (q (q (w 0xabc42684e3114e 0x248c05a83d108c2 0x1f2c2b5800d0f92 0x1f0c3c787cd0faa) (w 0x13cc33685bc816b 0x13f420982490752 0x181c23080d90a82 0x1d2c37183d10382)) (q (w 0x13ec4f288a1109a 0x2943e880b50f8a 0x1f543e6878f055e 0x29611a87c30f96) (w 0x20d4143869d0559 0xae40e1884c816b 0x62e11a83d281b3 0x845be81e30a11))) (q (q (w 0x1d2c0e9882b0f4e 0x119449b88fd0d5e 0x246c27d884d08ba 0x1f342a1878b0eba) (w 0x1e3c1eb81e3855e 0x2940c583d1046a 0x44c4c040a58f86 0x29605287d48493)) (q (w 0xa1e03a8b0b0221 0xab63fd868d0805 0x60c0b3806917f9 0x281411d823f0006) (w 0x1a2408e87770806 0x95c15640038396 0x39c0e5877f03ce 0x23d427d86af0ffe)))) (q (q (q (w 0x15ac03940e78a0e 0x39a1b6c7c3055b 0x39e2b5836d122a 0x21dc23181590585) (w 0xfcc3e589230de6 0xb0e0fc83d10f92 0x67423184af0e69 0x2bc2bc86ff0b06)) (q (w 0xabc379878702b2 0x39c28f87c303f2 0x1c141fb828481cf 0x676321863b0c66) (w 0x39e052862d01cd 0x9042fc80830c65 0x2ac3e542858baa 0x2ae3e1800d0fa2))) (q (q (w 0x90c0dc80190f8d 0x1f443e587c5167e 0x4f412b81810472 0x15ac15786bb07c2) (w 0x193427d86f50d5e 0x664f286e30a0e 0x6409ec20d0f95 0x6343e180e70156)) (q (w 0xd9a00cc0a50c5a 0x6e600c8181801e 0x117c231858d0cd5 0x170427284ed09e2) (w 0x1f2c1e883070fa2 0x13ec37a856b0926 0x1f344f286e30daa 0x33243a242398f8a))))) (q (q (q (q (w 0xd0c2c1845f0afa 0x118c3b484e50682 0x2fc42e084e314b2 0x13ec37a83d10fa2) (w 0x279436a85070c9a 0x8e43e487cb055e 0x17dc3e687c30f8a 0x6e4052801901ce)) (q (w 0x11c0c981e08373 0x72c213877702b2 0x249402987d117e2 0x1f241e8811d0bf2) (w 0x1f1400687cb055e 0x39c3e687c30506 0x13ec3ad801907a2 0x1bbc283869f11ea))) (q (q (w 0x29431681b913ca 0x11e22f83488033 0x66052862b0031 0x20404180010171) (w 0x10ba000c4f70e9a 0x17b4200848b0bb2 0x17e230805e814b 0x15ac3e8809b0f85)) (q (w 0xaa409b80c28137 0x22844588a050556 0x30e0fc85070d3e 0x10f409286370ce9) (w 0x1a7c04180810a9e 0x7e428384f70f2e 0x49616d87d481cf 0x39c4b9843510d9)))) (q (q (q (w 0x14e41e8891b09ee 0x1f443e181f9046a 0x26c00c85230faa 0x1dac257827c81cf) (w 0x1ec415786af12a6 0x1f5429c896f024a 0x13aa092c1f9046a 0xebc3aa413788c2)) (q (w 0x3f44b782af0c0a 0x4941e8892508c2 0x8d43ea85390f96 0x39e07387c30c5e) (w 0xaac1548ceb12d5 0x213434f80830102 0x7e428384f707a2 0x1f443e188e50396))) (q (q (w 0x3f611a87d50a72 0x1a7c32684b31171 0x39a092c2af0d72 0x46c12040e781fa) (w 0x4dc3e540fd8106 0x62c3ea83d104be 0x6e609285068327 0x20c4073862f0325)) (q (w 0x7e437940e78032 0x18ac64481590f86 0xabc145419381ce 0x2bc1f584ac83c3) (w 0x1cf40fc892b0b9a 0x9f63e182398ba2 0xa0e28881590aea 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222855503421820099679570247708),(1,53175408126124311449108911534423597103),(2,517972787932028935),(3,842268248410013742),(6,1794255),(7,1761313),(9,614090803558049051007772975137),(10,1121499123901980838),(11,8783060808604306422306838868664338),(12,129208052826167),(14,8080218903068191186971),(15,1121523314097201198),(16,114861826256151609975734325),(20,571992982433424062903712071726),(22,32439284269081),(23,7261870192064704909931283600498710),(26,50180425797706665224329715836525076522),(27,136354878382177),(28,11806758473766678151200),(29,3245544581513081584834207688212494),(30,1058448727105191982),(32,36573585112554983955726376),(35,262472608063538577508705861707),(36,6899838974626769027118),(37,1058466322848465041),(38,8523382166934332252206),(39,1040449725315604526),(40,517972787999858726),(42,995362045686251579),(43,8264934056631018258465),(44,1008926175512887328),(45,96722736083851322394525728),(46,8855495628299160141870),(47,299616249887948637348582506528),(48,74961665777157746266177568),(49,8486484176286730051672),(50,2454453844713153936413725003431968),(51,351295615885508623),(53,74959009171303100767199288),(57,4243228550952982528032),(58,75263602079690012673384598),(59,8855446074957283205152),(63,11437526309087280939033),(66,108203104088588605979025455),(70,614090803558139171936909811758),(72,11878760480),(73,9150404777821439008855),(74,15100739641),(75,289705475539051487867500118022),(76,8634058128870299459663),(77,8855495603555316195360),(78,571992983318971362883272843310),(79,132502560841774),(80,4427732050177400725536),(81,53328461668378),(82,75263712904279538611200114),(83,1008926170882596923),(84,534855084556336815274632355976),(85,1080987069764288544),(88,522480784801194034),(89,10469916705),(90,39881505337833555902650275569460502575),(91,261224173362364422),(97,34760380715454793553133600),(99,752164366870962246),(100,1013428126947156118),(101,2454451367624112652545999222611996),(102,34456599734047844608589856),(103,127243907139973097386860582),(105,513468638280433670),(107,1396214294534086694),(108,3758481453),(109,91282754872004453815599118),(110,10470162465),(113,1080992569067569296),(114,1085494516071407662),(115,136355213951031),(116,581901641973955774306785230962),(117,115462278168666),(119,1441283834637320248),(120,102816619053134),(121,4427732050177400733728),(124,6125859696912937899834266526113839),(125,508965585724825647),(126,11437373169107428827143),(127,41210936219633576325908592764962889774),(128,103371644061227081167429654),(129,126456119107681),(130,1040445321497026649),(131,2312459644814519774913872125100079),(132,222104838832168),(139,1058472921126330575),(140,886401642377635721902182555727),(143,4243142995755611521030),(145,1040432681274720302),(146,15975398314228970872879),(147,747804643539490373091471999016),(148,100616656707630),(149,127004935774254),(151,1585320400450592800),(152,100066833784879),(153,1035941726299537454),(154,68462706006797076615730139077420613664),(155,544998783340699704),(156,68312352552513622515048562),(158,1080987070502649888),(161,127006882013353),(162,842273745968218226),(164,72544072590571531473723507),(165,1040432129304018990),(167,74962256311735307723489326),(168,123323420545412667009138713),(169,871539107022875661303279779865),(170,1080993118353317934),(171,96768432914478),(173,67708000345654659836764193),(177,145657968840508864789558749029879553294354),(178,6369414462570566893675908771987500),(180,842268247806033966),(181,11611234350),(182,571992983282032842037309366318),(186,12550758446),(187,2454456322407063994486083683835944),(188,15771983918),(190,1441237650249211936),(192,1058472370161172513),(195,299616250256924054517954748475),(196,136351656902713),(197,136351924543520),(198,131953877966880),(199,15054128497742792220704),(200,851283145722650670),(201,8670987630425400041527),(203,963836847220981792),(204,9187518983037898793074),(206,61479127544630898210768305291262230534),(207,212949263467218823329530314758),(208,614088990132340620360749563951),(211,6125540257300004097690147737665578),(212,1360113478899417102),(213,1360113478899384334),(214,36574286192429072042909728),(215,47834259308566),(216,1117024664687632444),(217,94019452526638),(218,1630361895557357613),(219,8523238035801391841326),(220,517946396499173423),(221,3221594144),(222,7708226809830834997913302975709241),(223,940945655496928100330274218041),(227,13208927180760709382190),(230,16644964576),(231,12766200854575686836250),(235,33851841631294956146851856),(236,97318390079534),(237,132503030833198),(238,97318121644078),(239,1085494515199189038),(240,172627285393450),(241,74961886863378598383280184),(242,544997682620997665),(243,1441214006856851488),(244,7464223873909382567510261274902572),(245,1032514536947242088814227193882),(246,8855495595862292480046),(250,72543592885137672176615456),(255,1378133375638200343),(256,13355929156955920621615),(258,12987052816778924843040),(259,321),(260,102814068359201),(261,70730241089731879131857010),(262,8855446081557708415008),(263,842273197286178931),(264,102266662445171),(265,131948576833616),(266,972895731307823218),(269,481918149437284378),(270,15089945617879466836000),(272,1040432131384459310),(273,131951059501088),(274,481935743771099215),(275,100617394724910),(276,9187537021628080119922),(277,136351656149024),(278,1117016964818419826),(279,126458871079033),(281,75264635128894884081279129),(284,66196141626474563151257642),(285,1396146674501828646),(286,8523382169133892862102),(287,1396146674501730326),(288,1396146124410372118),(289,508960090381312032),(290,12618117929805699014681),(291,9187518998432672448654),(292,93468018196519),(295,128657490829387),(297,8522940745992001486887),(300,127000640020519),(306,12987588811658525155360),(308,25841274978329),(311,4243016879570600337430),(317,479173070185680136428511368532915827367968),(318,66196141946239485160644650),(319,32156760565629833649086971817806241650558305427488),(321,71032767710559512602501175),(322,6288294719212059750263987932356646),(323,616559427904779190493594697873),(324,111834788953382527723003959),(325,1414163272303001642),(326,34760196392147388622708762),(327,1414190210337841178),(328,65289890294415920855195784),(330,963884131992952878),(331,8892371075658583056529),(332,12617969311017995788295),(333,102814739865633),(342,8670487661039921250336),(344,1414162722278776874),(345,916146661986501892092209881143),(346,1117010917370028089),(352,113809185431598),(353,581900131038060148717483647009),(354,53330005327897),(356,36271944034517133012926512),(357,11142671148878353784846),(358,4464621025927287398432),(359,36271648864110448331882540),(360,113812004274222),(361,463901001343385614),(362,7896143326083057901614),(363,93469830922286),(364,4169401056007138213937),(366,126037084249175721389563930),(367,8560329705972183662639),(371,9731956782),(372,175925887434784),(373,175925887369248),(374,175925618933792),(375,436892599731879950),(376,69520134538887692943245359),(377,1062978718233223214),(378,1058459725644046382),(380,842273196212117550),(381,63145794518835847095716611876079501360),(384,297137346941367964621597106216),(385,109411956121219791879364655),(388,1117024661198209056),(389,1360178899908419598),(390,1040455772025569327),(391,1008903634920259617),(392,67707963258539768671485985),(393,311),(400,846779546095403054),(403,132503232192558),(406,101716235460654),(407,69821590910728050070388750),(408,1044962122311065646),(410,594274089346003109689253003311),(411,517290348698303259408110484488843275214881),(412,824257699667869742),(413,1053962173397303378),(414,175934343151664),(415,842274846687969326),(418,53332421574688),(419,102816149545006),(420,3911088088881178435656),(421,827043686533867342118183862342),(422,824251650273296430),(423,108208011521560239305146455),(424,34156102444244242884984849),(426,986406527706218542),(432,103366643630126),(433,63779258458189),(434,1630361895557537869),(439,1657386792527724591),(441,508960089508675613),(442,132503433453614),(443,129207784661038),(444,15772434478),(445,126455716831279),(446,126455045496879),(447,6936818037214422122542),(448,1121523315976249390),(449,36574286124867380446691360),(450,1058449279075696686),(456,1504246261309063238),(457,120409074057262),(458,1504246261309030414),(459,1540279456911474758),(460,72844680538322124657705006),(461,1058472919918108718),(462,113810863341614),(469,1040455770146414638),(470,1837530776011939919),(472,8892371076209278074926),(478,113811266052142),(479,123157852045345),(480,1085496716705767622),(481,833264898251276334),(482,981848498025357409),(483,11142869278674655764522),(484,10201727009),(485,1035927981263011886),(488,704545),(491,1843312),(496,175925820325920),(498,1080987069898670224),(499,118209782145048),(512,120410819158130),(513,11142297321521979711530),(514,13873068562593222656113),(515,123157852938333),(517,129208052473971),(519,36271980955053816499568689),(528,1117024661197414432),(530,1558296054712647706),(531,1360149213027319846),(534,4169428079254035374094),(535,73752592536779443454320793),(537,1058448728715903022),(540,134155586125875),(544,1558296054712647754),(545,1540279456911474710),(547,1540278906820018198),(548,96768433111086),(549,11812519982),(550,8154429267762761384050),(561,7248511035),(566,16107307057),(568,2213825487468602114080),(569,1842038771739328544),(575,129758144364751),(577,11812429870),(580,1441214007192444960),(582,1585320401323032608),(588,1585320401323098192),(589,1558295504352788506),(590,3221487645),(591,53332488683552),(611,136905640812658),(619,8855446081556366622752),(621,130872972157180921396854798),(622,846779546565165170),(623,12323339334091253866566),(625,63778184716348),(626,1585320400987529296),(627,12987052816778924777545),(628,102262299353139),(629,66528171720760),(636,544983387359035417),(637,413),(638,66528238829624),(639,6899906535768945041562),(640,2454453841690544221455374980022299),(643,432),(645,131957167611950),(646,117659959230487),(653,129208120270962),(655,15436898419),(656,15705333875),(668,12214804537),(669,33853797224871843798065199),(680,15053047625036465766440),(681,36271648864101102147436584),(683,11806997150253546168352),(704,1058470170803470504),(712,33853944816841031007174696),(714,8892389113697330872488),(716,108208011521560239842902054),(718,103366643867762),(729,15033663521),(730,544988887333396512),(733,13651707627107141738546),(736,131955220553809),(737,896331460222980039516063883310),(743,134705409581170),(744,420),(745,124808731189362),(747,8671010163818981802098),(757,34156139337725794039750688),(758,136905641074802),(760,517972787932479526),(761,1058470169864003630),(762,1657386792527921199),(771,13872496536165609562167),(772,1040428282355720238),(773,127008090284239),(774,1121523315238363340),(775,424),(777,1121524412870746278),(787,846853145309220565352855535686),(797,213308745809960),(798,34456525915544702910005266),(799,27179237382),(800,27447672838),(801,224853617901608),(803,3449143),(804,13872496542212252172313),(805,53332488618016),(806,3547451),(807,126457662332999),(809,940943845724080294948726726754),(810,1117024664418910255),(812,34156102444244794721402912),(813,3318043),(814,4464621031973259182112),(817,158882920235048),(818,3350817),(819,255041945181199821217651351566),(820,1612345298024603689),(828,3186987),(831,3350827),(834,3383355),(836,1441214007192518703),(837,8892389116448727556303),(839,3186995),(842,3383607),(847,3547447),(848,109411771653782901061181479),(849,15033630753),(850,31435871654542306642878486),(851,15348200029416728420384),(852,2842939),(853,1445719259778662482),(854,96768164479022),(857,1855546824661360700),(858,856683826994317094600625569815),(860,3547457),(861,3959816224),(862,471006293541859169428238257925715126272006),(863,218258695880776),(864,3318099),(866,224306009833544),(868,1017928977057505394),(872,15503081578),(873,3481935),(874,3514703),(877,1824024375511933004),(878,7626485627525553365355790273511464),(879,129207314825403),(880,3449175),(881,3514711),(882,1364706691409035286),(885,3416411),(886,123151208546336),(887,3514715),(889,3959832618),(893,2039904),(895,1080993118353334442),(896,100617193595030),(901,3449191),(902,486447589735653418),(905,33853797224871843798065196),(906,4026925088),(908,62129588469840),(910,11437499272096421175318),(914,1121523315976626377),(918,481917599413043247),(921,3481963),(922,8265132240304329556001),(925,544999334170386520),(926,3449203),(931,12987052816778588848157),(932,8486488680436583743642),(934,32989308665882),(935,66524144861216),(937,508965587066945553),(940,4169450593402606714912),(942,3473467),(943,481918149437308975),(945,62126366777376),(950,63779258589244),(951,26391433527334),(952,20602568710),(954,127005875298350),(955,463901001410535438),(958,544997681010171936),(959,62126433886240),(966,113652235457531251960594505),(967,16644489273),(971,66527433523256),(974,6973707030560253460595),(975,53332219789341),(978,36574249231379233027620896),(981,508960090113040416),(982,544997684231667760),(985,62126433763345),(988,986405979695562867),(989,48384350666774),(990,8670811987840976789619),(1001,109412029908202684592807978),(1003,127005874331694),(1004,11806956639300933353504),(1005,3506223),(1012,1072090530620873365907048841248),(1013,16643465271),(1015,12986944727088460570656),(1024,26297162157928486757777430),(1028,8080516178031825715357),(1029,13577884630817484636257),(1030,1657386792460615727),(1031,1540347076943732758),(1032,1657456619972001840),(1036,9150666047630171045977),(1037,544988887400505424),(1038,136351656050720),(1043,129206643695786),(1045,544997683493404731),(1048,15772475506),(1053,53332220182560),(1054,62129588273200),(1057,12322934001327489499206),(1058,1974368),(1059,14832836817),(1060,113813011112078),(1062,4026990640),(1066,136349643186265),(1067,16644243513),(1068,842273746773524594),(1069,517964540790104090),(1070,12765664862997775466522),(1072,936862535234707471),(1073,119311441690777),(1077,1117010917370249273),(1078,1666398390298755122),(1079,1058448727910498350),(1080,8634112156672665083962),(1081,93696215596118192817561625),(1083,53332421525578),(1085,131951059804241),(1086,1053968764427460658),(1088,3481959),(1090,8560329705974331482318),(1091,62129386946608),(1093,1657386792527863825),(1094,12281856061),(1096,63779392602162),(1098,1711543786435682336),(1099,175929981050912),(1100,1035945575932575886),(1101,747805852612901954708832616486),(1102,7342531893376476957884493351698472),(1104,4026990624),(1105,1441214006924009504),(1106,1585320401255989280),(1107,544988887333396560),(1108,6125540256393235927987932551790632),(1109,103915862761628),(1112,3758489632),(1113,1013423728900579470),(1114,34456378341592113233592338),(1115,1396182408629731366),(1116,175925820325936),(1118,13577348635934796931113),(1120,12987016787981905428497),(1121,34456525915544702910005271),(1122,12987016787981637378080),(1124,2039920),(1125,66528171884636),(1126,3514721),(1127,1441218405239021600),(1130,1657386792460754961),(1132,463919145969901590),(1133,3416379),(1134,8670956116774760177821),(1137,3481903),(1138,62126165450784),(1140,62129588371516),(1142,2029358041783033077782),(1143,777500097263769101223275757627),(1144,13873068568094002012216),(1145,36574175493933735849885736),(1146,3547439),(1147,16711286817),(1149,508965588275159088),(1150,3416445),(1152,111834272426527463511351346),(1153,128650578813027),(1154,12617998514),(1155,777444480735476554943577784326),(1156,7708226869975078991171395145662512),(1159,517976086736068650),(1160,103366643761295),(1162,131945355141152),(1163,66528171753532),(1164,13960339654),(1165,416),(1169,15034171485),(1170,15033565217),(1176,16711385121),(1178,299615645461810701747874029590),(1179,3481969),(1180,1121520566459342962),(1181,123159933321309),(1182,93468018745393),(1183,131957301846188),(1184,53332421509152),(1185,8265127745504016564378),(1186,7748434218219788238904),(1187,131953543487632),(1189,842273747042017394),(1192,8523377664983972364403),(1199,1053921485226065969),(1200,1974392),(1202,1932094823784398922),(1205,234211372563578886),(1206,32340684347767820887670790),(1207,16643956851),(1209,3416435),(1216,93469629595694),(1217,16108044397),(1219,13208332681418425950255),(1222,837770147146154099),(1224,15772434587),(1228,1099002566443196530),(1230,842274297670320242),(1233,74962034734607802572284018),(1234,1121511768487010418),(1236,3416427),(1239,1711429987989159996),(1240,1017916332539568242),(1242,1121520564311597170),(1251,126458401571015),(1252,8486484176836486152307),(1254,136355885252797),(1255,842273747041992818),(1256,846779546565034098),(1258,1058466321506164850),(1259,119311374598343),(1260,134702658117747),(1261,27448025128),(1263,1121530463204606041),(1266,428),(1274,7505387856700126030729720984199195),(1276,1630365194696540234),(1284,13577312604388663763017),(1287,8670960626971792859293),(1288,12987052816778052313120),(1296,12986944725439192760337),(1297,1342132619454136363),(1299,123159195017249),(1303,13577312604388260962351),(1307,13208413754460270772294),(1310,1121523315976364201),(1312,8560329705974331457736),(1318,4464621032526035189812),(1321,15839617250),(1324,100949475365906288218857546),(1346,4169455099202062680104),(1359,1711431637659377756),(1366,1630361895557636173),(1368,198465338834984),(1374,14020070494803673833564),(1378,127008761258150),(1382,129205234262173),(1383,1441218408795824169),(1394,3910943956098768789544),(1401,136903762043084),(1403,136903761952921),(1405,136901614207129),(1414,129758144053347),(1416,842273747646120104),(1418,130306826453197),(1426,1022601344229814078840305811543),(1427,1044962122311327951),(1434,1666395090622799925),(1438,1711434386572542012),(1439,224857711607857),(1440,13208413748962376736809),(1446,940870701837821535947617566792),(1454,1666430276136091730),(1463,12618090910408166268950),(1464,12618090910408166268998),(1466,12322934001327489499150),(1479,103916399558813),(1485,222104838873135),(1486,102816485294234),(1491,124807925784691),(1500,13892706350),(1502,12987016787981905813536),(1504,131957301944492),(1505,1040455773166624934),(1510,11585037196439035723823),(1514,164380478373928),(1517,129208053096635),(1521,8855495625550381531290),(1526,113259361722383),(1528,14630527069),(1544,134155586650226),(1545,1040455773099507878),(1553,224308023312483),(1554,4464639043075850993704),(1578,1058466322848104590),(1581,13577348635934797389872),(1584,134155586912370),(1587,136349643120727),(1588,990912328639144093),(1591,108202698242195238399959087),(1594,103916131229846),(1602,12618554794363924963398),(1603,1053967119656853683),(1606,8634098664021563957402),(1611,968375087236792473),(1612,222657614946376),(1617,111613048217770),(1619,102816485367922),(1627,224306882388040),(1631,6863017558368784269427),(1638,940945655496914586780666634288),(1650,1657386792259280913),(1652,3579087224650907090984),(1653,11437526291494759424041),(1660,3579087224650907131951),(1666,96768433020974),(1669,108202661326189092844003375),(1675,12618469225971206258775),(1677,34156139337732942140399648),(1682,8855495615104014434446),(1686,436900295977967656),(1697,111225640025564664534827056),(1703,3210084779834510278671),(1704,102816619585650),(1705,1080992567254687822),(1707,75263491412736369298186390),(1709,111829881506892948957519927),(1712,1053962166686457949),(1713,124259109585010),(1714,6493974576207536177288),(1716,936862535504150543),(1732,127558852329543),(1746,129207784521915),(1749,120410953375858),(1750,119310837670039),(1755,1040455771018895529),(1758,74962256293718160435380270),(1759,127005875372078),(1778,1058472370632253585),(1779,120410080870557),(1782,16644964449),(1784,12550627356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac30a853108a1 0x17242e682550bbe 0x1a7c28881f90e3a 0x1f0c2e8873d0a0e) (w 0x2bcc11e80790326 0x9f211ec01901ce 0x9f61ac857d02b2 0x14440ac85750471)) (q (w 0xfc12482408473 0x1f444218b75087e 0x8e42be83410f96 0x1f0c0fc85cd0f8a) (w 0x279436a85070d3e 0x144413e85d10e7a 0x1f1400b81248473 0x7e42e683f7122a))) (q (q (w 0x141c32685110f86 0x8e400685d10e7a 0x167c11e87c70326 0x15f200bc0e70c56) (w 0x5c1a981930506 0x1cf427485cc8473 0x8e458a83eb0ba2 0x5e00b81930a22)) (q (w 0x64e16182b30f91 0xabc22086a90515 0x8e61f981f91246 0xacc3a0892312c9) (w 0xfcc11c81590af2 0x5c1a087c30f92 0x78211cc7c70032 0x1f2415987430c9a)))) (q (q (q (w 0x15f40ac87c303f2 0x18343e382390aee 0x167c00b801901ce 0xab40fa87f883c3) (w 0x7860f0801703eb 0x174439e819307a1 0x1f0c00b81938032 0xbd426b41e183c2)) (q (w 0xbd4492801703c2 0x64c3e141e183c2 0x5c0f081f50327 0x7840c9818c83c3) (w 0x18ac0734017802e 0xc8c1a54017802e 0x26a0f0c6cb0d8a 0x2b9204dc0e70c56))) (q (q (w 0x1bcc000825704b6 0x124c1e8856b055e 0x3f40ce41f581da 0x1a7c39e825704b6) (w 0x7d428385d10372 0x1f2c0fc83d10ad6 0x5c0bf85230f86 0x26a00bc0190136)) (q (w 0x362200bc0170326 0x9641ca409b8226 0x18b400b41938356 0x5e00c883101ce) (w 0x17940da8a0919d1 0x240c43e89830486 0x1cc0f387cd0f96 0x13ec39586af0fa2))))) (q (q (q (q (w 0x1f0c0fc891b1352 0xd041d14019802e 0x1ce4fc82c10752 0xabc16482e50001) (w 0x356c2f085e50fa2 0x174439e85130b92 0x16cc06283d103f2 0x643e787cd0f86)) (q (w 0x7441674019802e 0x676157855681cf 0xa220dcc4110759 0x1cf400c80170c5a) (w 0xe843f940198ba2 0xd041c783a9007e 0x27e440680db05fe 0x1ff43ff811d130e))) (q (q (w 0x13ec39587fb10e2 0x1744385850711ea 0x6400b891b1352 0x5c3b1883881b7) (w 0x1bca0fac0db0032 0xf4211cc1f902c2 0x7d4092811d050a 0x36c0fc82391066)) (q (w 0x141c47a869f0032 0x1fac0614019802e 0xcac65b40db8a46 0x202c07388c4824b) (w 0x1f2c3e887c50d76 0x1cac37a80190a46 0x95c12f801709f6 0xb040ac893c81cf)))) (q (q (q (w 0x6743e886bb0de6 0x7e427d86af01ce 0x643e185230186 0x643e180db0c5a) (w 0xabc00b81b08033 0x124c05340c38f86 0x179416482e50002 0x16cc06283d10eda)) (q (w 0x17dc3e881f9055e 0x1f0c00b87cf0186 0x18b406140198032 0x30e0c680198032) (w 0x36e2c282b903d1 0xaac040811512d5 0x1d7c13784270552 0x3f447a87cf02c2))) (q (q (w 0x5c283869f03f2 0x643e187d107a2 0x1cac0f440198186 0x1dfc27d82570572) (w 0x30e3be81cb11ca 0x1d6c6968b4d093d 0x13ec1dd83b904b6 0x72c41e88e50efe)) (q (w 0x23ca073c5850efa 0x24c3e640fd8772 0x8d43e883d10f96 0x100447740938316) (w 0x2494157815b009a 0x177c283864d014e 0x1f3c1e884610c0a 0x1f543f584fb0e96)))))) (q (q (q (q (q (w 0x643e1818b0126 0x56e3e587d1002e 0x24c0ad80130f95 0x3ec009c18b0f86) (w 0x56e3e180170f9e 0x1c4c31f83250531 0x181c0e18b9b03ee 0x206439682b10de6)) (q (w 0xf44007815b107e 0x1d2c3ed86e302c2 0x13ec04985230c9a 0x141c3e1818b0f9e) (w 0x20ba049c013002e 0x1f3c009809301f6 0x10ba009c0170f86 0x17b4268848b0802))) (q (q (w 0xc14296404d809a 0x2a142d188330242 0x28425f8ae5120e 0x193412181d1081e) (w 0x1aec2e8870b0a0e 0xf8412d8257055e 0x643e884fb0d5e 0x4c2fb80170f86)) (q (w 0x1340f08d528127 0x1edc3d087891076 0x12d426085a51ac2 0x2cfc05084c3097e) (w 0x17dc12187b3081e 0xabc4f286d50d76 0xabc45082570fa2 0xb400c80130126)))) (q (q (q (w 0x6343e580170f86 0x103c0f88000805b 0x13cc25a883d05ca 0xabc076858511d2) (w 0x1f2c3e787d107a2 0x643e180130bee 0x8fa000c02d002e 0x94c12240138236)) (q (w 0x4316818a8033 0x1b142a68796805b 0x106c6128aad0db6 0x7443b68b3f0212) (w 0xabc01089af0a46 0x1f3c0f1833d159e 0x8d43c787d50fa2 0x246c47e89a90f86))) (q (q (w 0xf4427d874b0d5e 0x43168017005a 0x4e04180128003 0x100a016cab10aa9) (w 0x230a026c15d0386 0x8ec11f82b7038a 0x13ec35782e91162 0x10e2049c5070d3e)) (q (w 0x57c0da86f30a22 0x18142ef85e903ae 0x181c230813f09d6 0x13ec3a585a101ea) (w 0x21141e8891b1352 0x1e3c3ea87cf067a 0x13ec35782350f86 0x2860c580170002))))) (q (q (q (q (w 0x4543cb813f0edd 0x6403f40fb84c2 0x1b8c283869f04c6 0xc94313401993ca) (w 0x70c5cd87130d82 0x4264ed855080ff 0x70c0e28013120d 0x1f0c0b0872d055e)) (q (w 0x141c326869f04be 0x5c3e780a107a2 0x431587d50316 0x4e11787d48003) (w 0x217200bc0010f81 0x1cf44f286ef13ea 0xfcc48d89a90ba2 0x46e1de83388143))) (q (q (w 0x48641188d50f05 0x91a0adc39b002d 0x1fa20afc60d05ee 0x604055418b82b2) (w 0x2841ad87c88303 0xb0428988990682 0xf4400789250f9a 0x44418783bc8143)) (q (w 0xb041a680a1136a 0x1f3c0e6851d124a 0x2ac3e087c30302 0x2742d940a18002) (w 0x1f0400780e1124a 0x28605580a10002 0xea42e140ab8c5a 0x1c644d482230382)))) (q (q (q (w 0x150c15786bb1306 0x1f3c3e687d11236 0x2ac28587d50f86 0x150c23688108157) (w 0x15428741818fa2 0x22cc18e89c7063e 0x1cac0c083cd0582 0x1f543e687d109f6)) (q (w 0x38400787c30c5a 0x156050850b0156 0x1f240ce83f30d55 0x25bc3e180ff0a22) (w 0x1f1c0a7808d001a 0x15400b80a1022e 0x232055c0a10c5a 0xb0435640ff8a42))) (q (q (w 0xabc32e81c108da 0x1f543e187d11306 0x2ac02a80170eea 0x152055c0a10c5a) (w 0x11b4666414f82b6 0x2740778983055e 0x2cc35c872b0eb6 0x3fc28384fb0fa2)) (q (w 0x2843e1862d0faa 0x2ac3e0800f01c2 0x1560a780550002 0x21143ea8103002d) (w 0x1543158055013b 0x4440ed811a8143 0x282055c05506ea 0xb52077c0170736))))))) (q (q (q (q (q (q (w 0x2f0c562844b0b72 0x15407785210662 0x3be00b80a10eea 0x2ac0a582710115) (w 0x3bc02783b11772 0x13e050801700aa 0x1f5402ac62f045d 0x2ae0c6804e8143)) (q (w 0x1eb42c183a908fd 0x1f543e681cb18b6 0x13c27d872b0fa2 0x72c2a1881081df) (w 0x1cac3e887d50f9a 0x27402780ef09f6 0x1f0c3b183d6813b 0x345f840ef809e))) (q (q (w 0x1f2c08282af0f4a 0x1f5404e883101de 0xaa401a40ef8f86 0x141c3bf88e511ea) (w 0xea448c40358396 0x40e18b87d1059a 0x58429180350fa1 0x196c05c40358f9e)) (q (w 0x225c10d8b9b00da 0x1aec37988a50f3e 0x13ec46686af055e 0x3bc3e7816113ca) (w 0x274082804f0f86 0x3bc01a88450faa 0x1f0c000809d009e 0x245c25c86dc806b)))) (q (q (q (w 0xabc0108acf0c42 0x1d6c00687c912de 0x1f5427d86af0e96 0x20c401a83d10f86) (w 0x2c9435940b9813a 0x1f245f8896f055e 0x1f2c1e7800d020a 0xf443e187d5124a)) (q (w 0x1f4404e8831006a 0x2e43e8862f0172 0xabc2fd876c8173 0x1f440e58811067a) (w 0x1cac35787c30faa 0x13c05c87cf09f6 0x2dc417f80f881df 0x1f0c00687c90a42))) (q (q (w 0x23d44f286e307a2 0x13c05c87cf0a0e 0x3bc01a8925079e 0x1f5404e87cb020a) (w 0x9ac0e2833c806b 0x118c10b858b116a 0x343e48bf109c6 0x1bcc10d806d006a)) (q (w 0x5843ea87cb055e 0x1f3c27d86af0f86 0x18bc000804f0172 0x3c6f2403581de) (w 0x117c24c404f924a 0xda446683490776 0x21dc23189e50bc6 0x1f443e58bf109c6))))) (q (q (q (q (w 0x15ac1c483f3055e 0x343e487c307a2 0x28f4074409d8156 0x13c006809d0a36) (w 0x2ac0078035002e 0x36a027c0350c5a 0x29c3e8409d8432 0x1f0c027800d0f9e)) (q (w 0xd431580350c5a 0x13e15780cc806b 0x592053c1130edd 0x7440f086430cfe) (w 0x236c20a84c103a6 0x192c35d89410da6 0xecc3ae891b1076 0x1f143e887cb055e))) (q (q (w 0x2ae2b580350f86 0x1eac36986f504fd 0x124c2b5875d09f6 0x1f4401a87c50f86) (w 0x1f2c10688310f9a 0xe52055c0ab006a 0x2aa04dc1ab0136 0x87409240ab831a)) (q (w 0x74c1d987ab0426 0xabc32c87590fa2 0xecc3e787c31306 0x2ac3e887cb0f8a) (w 0x4e42eb40ab806a 0xdda05cc51b0452 0x44c4c640cd8a3e 0x150c06687cf00a2)))) (q (q (q (w 0x5c3e887cd0faa 0x1af40fe85ba80a3 0x16640318009060e 0x1f244e481010f8e) (w 0x246c4b986eb00a2 0x1b8c30788810da6 0x1f343e287d513ca 0x23c2004c0350f86)) (q (w 0x1f1c028c3e704da 0x1f5406687cf0232 0x1a143a587d10f8a 0x183c44087c30f9a) (w 0x3360048035002e 0x1e406680510201 0x27943a586e30012 0xd43ea87c30d0a))) (q (q (w 0x18b40554009802e 0x62c49e40098012 0xb9c15786bb03a2 0x5e28387c30002) (w 0x1463ea885700d5 0x24dc67280170ef1 0x1f143e8860f0a86 0x18b400480350faa)) (q (w 0x260c687cd0156 0x1a1435782af0fb1 0x43e087d10f86 0x147c1bc40098012) (w 0x23f43578336802f 0x78c157882b126e 0x183c48d84fb03ca 0xf4405980c50196)))))) (q (q (q (q (q (w 0xd43e287c30faa 0x5c035c4ef0f9a 0x1aa055c009039a 0x1f3c30788810232) (w 0x243ea83d10156 0x7343e680350f8a 0x25bc0de88f080d7 0x794395874b0eb6)) (q (w 0x243ea83d10d0a 0x1f3401a87c50f86 0x23f435782fa8157 0x32c157882b126e) (w 0x183c48d84fb03ca 0x1f5405580b3018a 0xd43e287c30012 0x72c0e684ef0f9a))) (q (q (w 0x7740f6406b80d6 0xd43ba816d0622 0x1a8c00087c1001e 0x5da055c8310012) (w 0xe5c17f85370a22 0x153c04d8045023e 0x28bc44383710a82 0x1b8c25780ab0396)) (q (w 0x206c39588e30da6 0x1a1430789e503ca 0x17043e287c31062 0xf443e58461006a) (w 0xb9c01440ab8012 0x43e080e10053 0x2132065c009001e 0x153c45482670552)))) (q (q (q (w 0x28bc0b088870b0e 0x24dc47180cb0396 0x170405587cf0c1e 0x1f5400087cb0b66) (w 0xd43e287c30012 0x1f02055c06b0a46 0x2422065c0010fae 0x25bc2e382af07de)) (q (w 0xf4404685110196 0x1f540f280010f82 0x1d6c39586af0f8a 0x174439e87c30d0a) (w 0x2401a806b1062 0x3dc2c78662811b 0x24241368ccd098a 0xabc4158acf0042))) (q (q (w 0x1d6c04681cb067a 0x794357872b0e96 0x1f0c00487d50d0a 0x13bc02980350f8a) (w 0xa405940218156 0x43e080e101fe 0x3332014c009001e 0x72c19e8983055e)) (q (w 0x24dc47e86af0052 0x84307891b09f6 0x8603587c30faa 0x183c19788e30615) (w 0x11b4035808d17da 0x1f140108779076e 0x1d4c3e74029806a 0x8423687790052))))) (q (q (q (q (w 0x863e880350f8a 0xc1c014c2e7038d 0x22043e283d10f9a 0x1ae00480350c1e) (w 0x1e44ec89df11b1 0x14a4128824b0a82 0x1f3c2f885130226 0xc1c351827900d6)) (q (w 0x1f3430788810f8a 0x1f04010803507a2 0x89a035c0010012 0x2204014851d136a) (w 0xf443e283070c1e 0x43e080350f9a 0xa6010806b0012 0x15e1be837b00ad))) (q (q (w 0xdf402b803f0075 0x1f3418380e10226 0x29643e5403b87a2 0x2bc24b80ea80af) (w 0x6bc1f582af0e9a 0x944125807903de 0xf4418386a304f2 0x160c517406b8682)) (q (w 0x14443e587cf0af6 0x109c297815902c2 0xd43e283070f86 0x44c035408d87a2) (w 0xa402b8341011a 0x24dc47186d31102 0x1f143e187cd0c1e 0x400487c107a2)))) (q (q (q (w 0x8431680350042 0x2447b80208053 0x4440f68c8680af 0x48c609830f03ba) (w 0x3c01a87751b7e 0x9e402b87d10052 0x400487c10d46 0x2f43e4406b8042)) (q (w 0x173401880d507e6 0x92c288807103de 0xd4609879d197e 0x9e42d9800f01c2) (w 0x43e086a307a2 0x211c0118334811b 0x1c403a80d501be 0x934108810f18ea))) (q (q (w 0x243e0827901c2 0x1c601880210002 0x6bc3dd845f023d 0x221c2c681410602) (w 0x1142e08a2f09ca 0x72c45c81ab0f96 0x16cc2fb807100f2 0x1a1439586f50d5e)) (q (w 0x1cf404681130d46 0x238c02b80290ba2 0x1f443e283d10c1e 0x1f0c03580350042) (w 0x14445ae40718012 0x1bfc26c873480eb 0xcc0b983571aae 0x4442c080b91322)))))))) (q (q (q (q (q (q (q (w 0x8a428d812d136a 0x3c07080350bae 0x1a8c2d9807104f2 0x1f0402b87d10052) (w 0xce01080010012 0x1c8c32682af1799 0x1f0c3e785110402 0x3c1258c1303de)) (q (w 0x16140358279006a 0x1f4401480330f9e 0x43e086a300ae 0x2a7a038c0090042) (w 0x123c25786150bbe 0x2f46f384ab0aba 0xc0c2b887c90682 0x109c34189a911fa))) (q (q (w 0x5842c280710226 0x1f143e180330f9e 0x16cc0358279006a 0x1a8c02b87d10052) (w 0x2401080010f82 0x2cf2004c0210c5a 0x1aec44b82af19f2 0x1f5402a80088043)) (q (w 0x1f02014c0010f82 0xce004800101ca 0x1abc3ad8a110041 0xcc3ed8685119a) (w 0xd43e287c30faa 0x24014862f0f96 0x1f0c000804e8043 0x8436880e502c2)))) (q (q (q (w 0x43e080290f86 0xaac02040218012 0x112a019c26704d6 0x240438221064e) (w 0x65c00087c10eea 0x1f5431787cb076a 0x843bc80350f8a 0x1f0a020c0290012)) (q (w 0x2154510404f87c2 0x13c35b88cd108a 0x1f14004804110ae 0x1060108779006a) (w 0x22c417780330e29 0xed43e587d50dda 0x1f0c004862f0f96 0x72401a8bed0f8a))) (q (q (w 0x8601087790082 0x2492019c0e50011 0x2401480330c5e 0xce01080010f82) (w 0x1f54230896f09f9 0x5840538c128083 0x3c01a87cf0a42 0x294c288801c809f)) (q (w 0x248c2c88583051e 0x25bc48b81870c42 0x99c135804f0ad6 0x1f542d0804105ca) (w 0x13ec3ad83d10f86 0x243e585070c9a 0x741708136803b 0x763ea83d10f96))))) (q (q (q (q (w 0x1b40e181c51169 0x1d7c10d8107042e 0x22a409d876e8083 0x10415582a905c6) (w 0x141c47a84fd0f2e 0x1b431f404182c2 0x1d7c10d80450cee 0xb8413582cb024e)) (q (w 0x1b440b0804105ca 0x43e58461003a 0x148c1e887c30faa 0xd43e2850711ea) (w 0xcc01080090c5e 0x4bc0a840018052 0x243158000803b 0x2004c2810003))) (q (q (w 0x2f6c00040218266 0xce17c80008053 0x1c54460861d1115 0x1cac37a895f0f12) (w 0x243c3e6403589f6 0x13e3e780418fa2 0x202acca70001 0x5c40004057857a)) (q (w 0x1b60bd800080d7 0x2038c0c10001 0x2ec000408d817e 0x2ae14e8000814f) (w 0x205cc2a10001 0xa7c00040bb8546 0x2fe1528000817b 0x80a060c00902cd)))) (q (q (q (w 0x354400040cb8012 0x3560ba8000819b 0x206dc2930001 0xafc00040df82de) (w 0x3a6168800081cb 0x2075c6c90001 0x216400040ef920a 0x3fe566800081f3)) (q (w 0x2080c2f10001 0x2f8c000410585e6 0x43e1908000820f 0x208cc00903fd) (w 0x1c000411b90de 0x47e6348000800f 0x2092cb110001 0x1b7c000412789fe))) (q (q (w 0x4e64cc80008267 0x209dcca30001 0x2674000414189ba 0x53e4d180008297) (w 0x20adc0091135 0x26c40004161934a 0x59e19f800082cb 0x20b6c3470001)) (q (w 0x2405b416982d2 0x5be5c78000816f 0x20b8c3610001 0xa6c00041739be2) (w 0x5de2ce800082eb 0x201cc0390001 0x3694000417b86fe 0x62e4e78000830f)))))) (q (q (q (q (q (w 0x20c6c5f30001 0x10cc0004197870a 0x6be4048000833b 0x20d8c8dd0001) (w 0x3c400041b593a2 0x6f61c9800081e3 0x20ccc1990001 0x5400041918322)) (q (w 0x71e1cc8000802b 0x20a2c1450001 0x2431e41c9841e 0x74e203800083a3) (w 0x20ebc2090001 0x275400041e19222 0x5560aa800083c7 0x20f4c6130001))) (q (q (w 0x6dc00041ed8ca6 0x7c65ce8000836f 0x20b1c00902c5 0x2451141a18342) (w 0x7de507800083eb 0x20fcc3bf0001 0x124000405d80ba 0x7f64a580008093)) (q (w 0x201ec03d0001 0x2404940018f7a 0x10401487ce8013 0xb5c088404182b2) (w 0x7fe16082228127 0xf2a003c0070125 0x1f3c46a87790582 0x13ec39587d10f96)))) (q (q (q (w 0x1f2a020c0290082 0xcc100c08d00ee 0x144c0f640418082 0x1f3c2d987cd011a) (w 0x1d6c39980410fa2 0x10601484fb0c1e 0x1f5405c82a7119d 0x1f0410084fb0d5e)) (q (w 0x1f4407987ce83db 0x17dc05c82a701e7 0x80404680768403 0x35400681ed0f96) (w 0xa60fc80410052 0x10613b81290029 0x5b43d483730f01 0xa9c0ca82eb03aa))) (q (q (w 0x340d787d10172 0x13ec3578041024a 0x7340de80d500e2 0x6ba03bc7cb0052) (w 0x16cc318804101aa 0x8aa014c02900ee 0x28c3d44077854e 0x6f6057808d0f96)) (q (w 0x24615380910321 0x7220c8c0ab017e 0x1820dec0d5037a 0x9c3e384ab095e) (w 0x43c0ab82a706aa 0x64402a83271a0a 0x7e401480d5037a 0x184315802880c3))))) (q (q (q (q (w 0xa4315801280c3 0xa9c055402980c2 0x43e0f780bc80c3 0x1f020c8c2a70171) (w 0x9ec46241bd8e9e 0x842e080588393 0x1663e581f90052 0x1f543c7820700b5)) (q (w 0x164315805b8f82 0x73404f8924839b 0x1b1204fc05902f2 0x2d043c6846908e6) (w 0x240c452861f0b12 0x1f3c3e48bf112de 0x1d6c44087cd0faa 0x13ec30786f50e96))) (q (q (w 0x7363e08029013e 0x81427387ef0a01 0x1f1419d81cf093e 0x7343ea87c917e2) (w 0x13ec4f286f50dde 0x1f2c04f80210052 0x1660fc80590c56 0xbfc06340138026)) (q (w 0x31e3158154813f 0x5641d3809f1301 0x27e448782c10682 0x208441185130242) (w 0x151c4ed8714813f 0xfc429686c505b2 0xbfc00a88770226 0xe8c1d282730682)))) (q (q (q (w 0xea41dc83bb0222 0x192c44a82c102d2 0x1044198d61006a 0x22043ad85070d72) (w 0x1cac3078733013e 0x147c06387d109f6 0x35414a80be806b 0x1041608169024a)) (q (w 0x2fc4039848c813f 0x1ccc3e6890304ca 0x13ec30780350dea 0xd628f80c70fa2) (w 0x1ce007809f1249 0x6cc08882730029 0xd204fc04102d6 0x16400980730c56))) (q (q (w 0x58a01ac7cb0052 0x8940c2806f07e2 0x1f4c3f7856d039e 0x1f14481824f17e2) (w 0x1bd43e687cf0f92 0x1ccc4f286ef09f6 0xa428f80c70c1e 0x7e43e580350026)) (q (w 0x1bdc16e87c8806b 0x2bc153893b177a 0x6740a081fd0f52 0x1f4406680f102f2) (w 0x7ac353406f8c56 0x7f405782a71276 0xfac06a818b0282 0xa4037851d01d6))))))) (q (q (q (q (q (q (w 0xd431587d101e2 0xa63e580590026 0xa42d980a70091 0x1640098041006a) (w 0xa629c88f08027 0x3042003c1f1000d 0x18bc0aa4035939a 0x56402740498a3e)) (q (w 0xd2024c0130092 0x260c386404f81b6 0x1663e787c50f92 0x1be06a80770171) (w 0x13ec3a580290fa9 0x1ce009862f0053 0x1de0a681470891 0x14e43d482bb1141))) (q (q (w 0x31e037808d0faa 0x101201ac0350155 0x126c1f58c610bbe 0x1f443e287c9049e) (w 0x147403980130c5e 0x13ec3a589e50dde 0x16c03780af018e 0x10b43e8405b8042)) (q (w 0x1f343e281d70ef2 0xf4010803f0c5e 0x8602d83d10026 0x5c01080a70165) (w 0x75c06e401780b6 0x602037c08d0043 0x1ce3e687d503ae 0x18bc063c4fb0e56)))) (q (q (q (w 0x5e00b805b0026 0x16e3e680990f89 0x5a04cc62d0025 0x62a00bc0130c5a) (w 0x5e400b803d0816 0x5040598090807b 0x5c4c8851f014e 0x3a201ec03d02f2)) (q (w 0x5c415387150382 0x24431680c68123 0x4c317803d0026 0xccc0b780a88123) (w 0x324128831b0252 0x9b43c880870902 0x2e415388a104aa 0x3c3a480d50faa))) (q (q (w 0x1a054c0170026 0x3540c587b9004e 0x2a600b80910152 0x3340da8d63009d) (w 0xf428e80170092 0x1e4404389c88093 0x644450404f84da 0x62c3ea800f009e)) (q (w 0x7740ec8124809f 0x62c027805a818f 0xf404880a90092 0x18bc009862d002e) (w 0x70468240498026 0x35405582a70e2a 0x126024806f0092 0x1c540e081ff02ad))))) (q (q (q (q (w 0x1cac03980d500c2 0x16a027c03d09f6 0x141c35c82e910d6 0x12402780d500c2) (w 0x1cac0398017007a 0x21f2024c03d09f6 0xf402481ef12de 0x3346b180348093)) (q (w 0xf428e80170092 0x264009862f01aa 0x5e06a80be8027 0xc2201ac1dd0c11) (w 0x35405c819502da 0x18240ee8308807b 0x5c02a803d0222 0xf606a80130066))) (q (q (w 0x50c1e489d70521 0xcb403b839d03ba 0x394088812b0c12 0xf4070800f0166) (w 0x35401980550172 0x8aa00bc013002e 0xa9c08880e50166 0x3540ef80b903e2)) (q (w 0x5e00980170066 0xf63e484bd10b5 0x4ec1ce8ba7074d 0x3492024c18d03c2) (w 0x13e68281950046 0x1ae406a878f0071 0x29c01040398a0e 0x36fa00bc039002e)))) (q (q (q (w 0x1c52010cdbd1b6e 0x24fc5e0850f01c2 0x36b401381050c62 0x65408887010286) (w 0x251c0e080b9054e 0x6dc1ce8449018e 0x84290811b02f2 0x8c00980170eea)) (q (w 0x843ba85210236 0x6da010c013002e 0x5c01080cd01aa 0x59c09140218026) (w 0x35422481c703b6 0x4c00b80210eea 0x8601e87c6802f 0xe64a881490111))) (q (q (w 0x1f3c3e483510ef1 0xf63e8846d0f96 0x1ea202dc16f0171 0x122010c0390042) (w 0xe601980d5009e 0x1c401c85210041 0xcc0578013014e 0x1ea425e81ce8043)) (q (w 0x18b409e40398f92 0x5c019802100e2 0x401a81108043 0x631685b3124a) (w 0x14841d5805b1261 0x5c06a80210002 0x29c49840018026 0x4010c0170042)))))) (q (q (q (q (q (w 0x35401081f08003 0x17dc07940018002 0x2bcc22683868043 0xcb42e7861513ae) (w 0x166c1c0801f0abe 0x9c05c80e502de 0x18b417383e50036 0x4c00380bf1772)) (q (w 0xbf42e98724803f 0x2bcc009821508a2 0xc5449c82fc8067 0x11341c380330a6a) (w 0x38c52040338026 0x4f4646894305ee 0x22ac0cd84490066 0x6c1f2801f058e))) (q (q (w 0x18b45dc82e7004e 0x2e405f805d002e 0x400980d5000e 0x6e0118092800f) (w 0x34140ec80710079 0x17400b862d0036 0x406a80070026 0x1e00b862d03f2)) (q (w 0x5ec153805d0041 0x400b8007021a 0x1ac4175401b8026 0x74c0e082a703d6) (w 0x18b4038848301de 0x58405783eb00aa 0x17400b80070036 0x8ca00dc0130002)))) (q (q (q (w 0x6c05986a300ae 0x18b40038055098e 0x5c31580170002 0x65c09388aa8003) (w 0x7a41984007833a 0x10422480070a42 0x9cc1e1809f0316 0x4c00b8775002a)) (q (w 0x9cc1e180230002 0x43ba8017002a 0x72c1e340018026 0x4e0f780ba800f) (w 0x5e0c18bd502b5 0x6e0c28bd503e9 0xadc31d86790181 0x1dfc0f384270572))) (q (q (w 0x238c3e687c1023a 0x15ac27d860f0d5e 0x866b487c4803f 0xea41c581ab0682) (w 0x20340e589f905fe 0x1f3c08e89030be2 0x1cac47187cd0f82 0x246c27d860f1352)) (q (w 0x95c11d401f803e 0x7c3e8402383e6 0x13cc37d401f8002 0x96c00d836f0c4a) (w 0xc011842705c2 0x1f042b587cd023a 0x1abc48d88fd0fa2 0x183c47184fb0e56))))) (q (q (q (q (w 0xe00085d10c8e 0xbfc32783a910c1 0x20340e589f90356 0x1f3c481811d0be2) (w 0x1cac47180030f9a 0x246c27d860f1352 0x1f443e083d10002 0x4a001c029003e)) (q (w 0xcac084401382b2 0x1d2c46786030c0a 0x22da00fc25f0d5e 0x17441538647021e) (w 0x1f5429c811d1142 0x8e3e080010f9a 0xb4c09f815d0059 0x18ac01140278eee))) (q (q (w 0x4dc42240238006 0x18ac1e887d50a72 0x109a001c0030046 0x1dfc451825b002e) (w 0x238c0d440178396 0x178400f40238c1e 0x147c4c880028053 0xbe0178446805b)) (q (w 0xce36a88cd0391 0x2d042e481fb12d9 0x2cd416980270bc2 0x17c419285d10e7a) (w 0x183c4408085023a 0x14e4005823e806b 0x2cd43238027006a 0x17c419285d10e7a)))) (q (q (q (w 0x183c4408085023a 0x9e01583a68017 0x15cc0d2862b1039 0xfc01387c5071e) (w 0x240c39985a10016 0x1f3c2f882ff0c1e 0x82005c7cd023a 0x1ddc1a0838f0752)) (q (w 0x1f440e589f9101a 0x4742f882ff0016 0xc3e687cf1206 0x183c39984fb0e56) (w 0x2e3e08001005a 0x861af806d0af9 0x8dc0ac8b0d0b91 0x160c30c80230356))) (q (q (w 0x30c0e588e50efe 0x174439e850711ea 0x20740e280288047 0x1f2a013c7d509f6) (w 0x72c31682b9026a 0x1f1429185f70912 0x1f44210872b0002 0x427d85070d72)) (q (w 0x9c31580298016 0x148c00080290b42 0x260c06140298016 0xae00585230fa2) (w 0x9e2d0862b004d 0x20ec3e4804b10f5 0x182c3e58459068a 0x2122016c117062e))))))))) (q (q (q (q (q (q (q (w 0x5f401181b1007e 0x428386b90a46 0x1f4401483590016 0x5c11b80b08047) (w 0x122447282b70c32 0x141c47a86b90186 0xb43e380230f92 0xa429180010fa2)) (q (w 0xa2011c56b0016 0x1e3c1c1402d801a 0x248c22c896f0faa 0x45c305862b0f96) (w 0xb401180290016 0x1f2c2da89608053 0x1f2401487c70046 0xac011862f005a))) (q (q (w 0x148c00080270002 0xaec3ac400b8016 0x2c3e040238396 0x9dc09680148017) (w 0x1ea415380fe804f 0x1f440e5849d0efe 0x276c0a840298002 0x1dfc395809c8057)) (q (w 0x69a016c4fb11ca 0x23d40d788a302b2 0xadc15c87a90d72 0x17ac01187371246) (w 0x9c2c2880d1a36 0x1f2c2e082cd0faa 0xa43e787c5046a 0x43e8800b0396)))) (q (q (q (w 0x21b2011c62d0a46 0x2af441e89db0372 0x9ac15380ef03de 0x23943bf875b0e7a) (w 0x8c3ea84fb0ba2 0x72c01487cf0f8a 0x1bea011c0010fa2 0xd600081cb11f6)) (q (w 0x1f1c1c6808709b5 0x215c1a78a370f5a 0x239438580350faa 0x1f3428985070ba2) (w 0x1f443e781cb0046 0x2c00080290f8a 0x54c01588a08047 0xa64f288cd025e))) (q (q (w 0x7140a989db05d1 0x1abc37a801d0386 0xd631580228057 0xf6321818f1089) (w 0xf2020c1c3038a 0x1c5445882b904d6 0x233435c88970082 0x1f1401189e50a0e)) (q (w 0x8e01a87d50002 0x183448c8025104d 0x96011831702be 0x180201ac35d030d) (w 0x116427d874b0bc2 0x40c3e5403d8c16 0x8c01281170faa 0x1d401a40258002))))) (q (q (q (q (w 0xa9c3e480ef07e6 0x17443bf800d0e7a 0x43e880250f8e 0x215c1c140258046) (w 0xf0422c892310c6 0x1f5418b860b0d16 0x343e440498f96 0x1243e385b50097)) (q (w 0x18bc3ea896f0f96 0x9601180250c56 0x8c012851f0069 0x72c2fb802c804b) (w 0x153425c86c4805b 0x204455e89db06c6 0xb43ea826b12de 0x1cac3ad800d0f92))) (q (q (w 0x72c27d88e50efe 0x148c00087cf0fa2 0xf2016c0250046 0x18ac59387d50a82) (w 0xb401285210046 0xf6315802c806b 0x343e4805f1089 0xd43e3803d0faa)) (q (w 0x8c1c48523005a 0x574002819e805b 0x14bc21381ab0a8a 0x942002c1cb0a56) (w 0x140898015056a 0x1633482550862 0x3448081ef01dd 0x86415380050f8e)))) (q (q (q (w 0xe243e888e50efe 0x1c2c28388f51206 0xb43e685d10e7a 0x8c00080250f9e) (w 0x18ac05040058016 0x16005802d000a 0x492005c2790029 0x5bc0d780bd01be)) (q (w 0x16cc351808d052e 0x39405d40158c5e 0x160c010402380d6 0x13ec3e7872b145e) (w 0x40e587cb11f6 0xc7c0fd80968043 0x171c2e683970722 0x14f428882ff0632))) (q (q (w 0x1b541f9813105be 0x174439e89e50dc6 0x40188334804b 0x248c42d402d81c2) (w 0x14442e681fb016e 0x1f241f9800f110a 0x141e885d10e7a 0x94085802c806b)) (q (w 0x1f242d98925001e 0x26c0228035007e 0x279436a850711ea 0x72c1e888870a82) (w 0x1f043e285c10042 0x1f2c07680010fa2 0x20f43e74021800a 0x16cc013816f01fe)))))) (q (q (q (q (q (w 0x18c4012c0010396 0x17043e880050042 0xa3403140218f96 0x3c057808d0f92) (w 0x1b4083402787a2 0x2c08985f10f9e 0xb600187cd0a3e 0x139424c858d008d)) (q (w 0x345c1cf40358b56 0xd0401a83a909ea 0x1f2c2b5892310ee 0x279446686e30396) (w 0xe2400084fb0e56 0xf4400687c907e6 0x2dc35a4035800a 0x111c64280810106))) (q (q (w 0xd4290830d05fe 0x1b8c3e580ed0f82 0xfcc00089e50dde 0x141e8800d0f92) (w 0x2dbc03381aa806b 0x248c27a8113084a 0xfcc01a80250016 0x3d4351800d0f92)) (q (w 0x1bbc37181cb0f96 0x428388f513ca 0x961c4800507a2 0x18c201ac78f09d5) (w 0x863e88021004a 0x193c013802d0ca9 0x16cc3e583d10b82 0x8400080050d46)))) (q (q (q (w 0x1f2c0ba8002804b 0x3592001c021000a 0x2c1be837b144e 0x1a8c2d9892501c2) (w 0x8401280031bda 0xe3e580050002 0x543e4896f09c5 0x1184275853905c2)) (q (w 0x1f2c1e8862b0faa 0x560018005124a 0xd2001c62b0005 0xc3ea8461045e) (w 0x141e887cb002a 0x242200ac62d0007 0x25bc15d8623098a 0x141c35c81cb0f52))) (q (q (w 0x427d875b0e56 0x215c32440218faa 0x16aa012c7d50f22 0x198435f83ad0b1a) (w 0x46422140278cca 0x11741f784eb1122 0x1b8c32f868f004e 0x9e27d872b13ca)) (q (w 0x10c1db819319c9 0x94047802701ee 0x79401080c512de 0x13bc3e280150faa) (w 0x279436a81cb0006 0x1d2c395850711ea 0xf4400087d109f6 0xdac4654015800a))))) (q (q (q (q (w 0x293432186c51a86 0xae4232845d0a9e 0x1a242758603056e 0x12e402540218396) (w 0xb8466689170dba 0x1f54010826704d6 0xc00a862d12de 0x1cac28386b90396)) (q (w 0x1f4427d875b0e96 0x5600283d10002 0x23c43ea81bf0e75 0x543e6862d12de) (w 0x13ec395874b0eb6 0xc00283d10fa2 0xba001c0030c5e 0xc4184005860e))) (q (q (w 0x1e4412e87c0802b 0x8fc34a802a8043 0x714014402591da 0x72013c0010386) (w 0xbb435b88cd0c82 0x9403d807d004e 0x1f2c3e087cd023a 0x8400087910f8a)) (q (w 0x2200ec0150d46 0x9e45880258386 0xc3e087cd023a 0x8601080150002) (w 0x1a9449a862f0169 0x6243ea87cd060e 0x1f043e2850d0c5a 0x74010800f07a2)))) (q (q (q (w 0x1bfa00ec001002a 0x1b409682310b2a 0x4e40b2814b02ee 0x7f2010c0030a36) (w 0x2394000402d82b2 0x1f443158036805f 0xd63e58021005e 0x72c0fe815908e1)) (q (w 0x44c15387d1058e 0x5dc315810d0216 0x95442b81010296 0x400186a3006a) (w 0x1f4201ac01d0042 0x254017c62f005e 0x1443e84037806a 0xdc1e8862d0f9a))) (q (q (w 0x7401080350c5e 0x13ec01582c4803b 0x1f2c3e286a30002 0xba010c7910f82) (w 0xbe3e0879104ba 0x7bc371880f1289 0x1f5463384f913ca 0x3c1e8850d0c5a)) (q (w 0x1e443e0825d005e 0xa2010c0030042 0x1f2c134802b0376 0x3c400084fb0f22) (w 0xa635180210006 0x1f44316886b11c9 0x334000800f0c5e 0x3e01480210006))))))) (q (q (q (q (q (q (w 0xa6001808b0289 0x1bbc05380710071 0x3c01480af13ca 0x2132007c01d0042) (w 0x974472401d8212 0x43c887c10fa2 0xc007838901e2 0x309435040218c56)) (q (w 0x7c4d480090c32 0x13ec3be891b0386 0x1f5440e822b04d2 0x148c3c887c10da2) (w 0x3c401081890002 0x26001800f0712 0xc00080250379 0x1f5408e80258f82))) (q (q (w 0x243e080298f9a 0x3c400080210312 0x26001800f0712 0x643e6831310e5) (w 0x18b43ea879118ce 0x241e886a30f82 0x3c1c480f10002 0x1400040098006)) (q (w 0xc6d58132800b 0x66019870e801f 0x5a010c4d303ed 0x5e47186af04ae) (w 0x276c68d81f508e1 0x1c0c3828c990cfe 0x31bc28c85450a8e 0x47400c8d0b0396)))) (q (q (q (w 0x1f2c3e687d10f8a 0x3c3e380150f82 0x4249856b0006 0x1e3c014400f801a) (w 0x18ac00080150f82 0x3e00181e3001e 0x183c472811d002d 0x1f043e687d109f6)) (q (w 0x562b58001002a 0x5407883890279 0x18ac00ac00f0006 0x1e3c4188028802f) (w 0xc00080170f82 0x17f402082ec802f 0x127c35786f50bd2 0x1f543e484fb035a))) (q (q (w 0x3c431587cb17e2 0x3c00a85a1002e 0x3e2b580030002 0x474013862d0f1d) (w 0x43e088310f9a 0x1c5200ac00f0006 0x1f4400bc1cb111a 0x400780150c5e)) (q (w 0x289c62a400f8006 0x3c00180b3011a 0x47c3728006802b 0x2f405f80d102b2) (w 0x29417e8011015a 0x8457b808d0002 0xc418864f0012 0x1b4c26f84ac800f))))) (q (q (q (q (w 0x904400869b07d6 0x8c57d80068023 0x474004801103de 0x193c04680010f9a) (w 0x56a003c0031062 0x342c33e871111ea 0xa1c069863f02fe 0x11400380790102)) (q (w 0x1f442e081cb0cce 0x4741e880e10ad6 0x43e088310f9a 0x3c059802115ee) (w 0x1f1431580090006 0x1f2c0078925002a 0x11404080d2800f 0xc00080051a16))) (q (q (w 0xb8400d8624800b 0x8fa008c25b04ae 0x1ddc00280111a9e 0x4741e881cb084e) (w 0x1c2c47188c90002 0x183c47e86470dc2 0x1c491891b0ba2 0x1f0449280530ad6)) (q (w 0xc41887cd001e 0x1a406c81d0800b 0x152c2f488b7047e 0x17443cb84fd0c8e) (w 0x143ea878f08c2 0x20c43e587cd023a 0xf4400180010f82 0x1b40fe4005801e)))) (q (q (q (w 0x18b400240078006 0xc00780b3000e 0x150c06785d08023 0x1f343e887d5023a) (w 0x1431780111062 0x3c05980070f82 0x1f42002c0030002 0x1f04001800101ce)) (q (w 0x18ac00287cf0f96 0x7c30c889c800f 0x4740d181c31352 0x246c27d88e5022a) (w 0x401281bd0456 0x1f3c3ea878f0f82 0x3e2003c007000a 0x33400480870416))) (q (q (w 0x2234174400f8006 0x3340048c9704aa 0x72c46440118006 0x44c000815908e2) (w 0x28c0b94015854e 0x5dc00a818b015e 0x2e00180090016 0x1d1c032802d0f51)) (q (w 0x3c3e384fb0dea 0x1f3c00180f10926 0x443e3400f8faa 0x13ec1a286af08c2) (w 0x2c00787c90faa 0x1e00280070f96 0x1f44406800d0b81 0x13ec39587cb0c56)))))) (q (q (q (q (q (w 0x2e00080050f9e 0xa9c17080d70175 0x109c279815911d2 0x427d872b101a) (w 0x154c08a800d82ea 0x17d410f83bb0572 0x260c1e2880d11d2 0x17dc291862b0fa2)) (q (w 0x191c3e784fb0e56 0x430788e30ba2 0x1f040058bf1000a 0x1f3a005c7cb000e) (w 0x238c2e88647001a 0x47400280070c1e 0x2c3e688c90002 0xd92005c7c10f96))) (q (q (w 0x3647989db1846 0x72c406854f01f9 0x11843cb87d11306 0x13ec39583d10f96) (w 0x4c07d400f8f9e 0x206c194810919d6 0x1fc42682a70c36 0xc0008493011a)) (q (w 0x174437086470f2e 0x118427e85e90bce 0x32c04187708023 0x454675823f00d2) (w 0x174432380030002 0xca429d801c8027 0x2cc00887c9114e 0x3c2d087970006)))) (q (q (q (w 0x118427e85e90026 0x2c3ea878f0f96 0xf4400280010f82 0x1a40e8400f800e) (w 0x47402688b7047e 0x238c2f48013001e 0x174430784fd0c8e 0x1f543e5878f08c2)) (q (w 0xf4400187c10016 0x1400080070f9e 0x66413a814e8017 0x5da007c0090006) (w 0xec0a540118006 0x3c40048275001e 0x14000800b0062 0x1c49280030166))) (q (q (w 0x240b780108013 0xc00380b30016 0x22f4006884c800f 0x18b43ea878f0a86) (w 0x20f44d4872b1022 0x260c0e5891b09f6 0x431787cf0fa2 0x2600380050006)) (q (w 0x2e046816f0369 0x3600180170001 0x3c0ac800b00b1 0x1f4400680b303fa) (w 0xc07883890c5e 0x2e00280070012 0x2c28e822d0341 0x1c00480cd0c5a))))) (w 0x18001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h55 h59 h61 h69 h79 h96 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z4062,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,(R Z1259 u17 17),Z2096,(R (R Z3092 u59 59) u64 64)⟩,⟨Z528,Z1447,Z2256,Z3536⟩,⟨(R (R Z826 u79 79) u96 96),Z1751,Z2472,Z3764⟩,⟨(R u18 Z1077 18),(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4127,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1316 82),(R u98 Z2151 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z606,(R (R Z1497 u95 95) u125 125),Z2307,Z3582⟩,⟨Z937,(R u34 Z1800 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨Z1129,(R Z2006 u111 111),Z2859,Z3935⟩⟩,⟨⟨Z307,(R Z1367 u59 59),(R Z2191 u59 59),Z3327⟩,⟨(R u69 Z664 69),(R (R Z1548 u96 96) u126 126),(R u62 Z2343 62),Z3635⟩,⟨(R u18 Z985 18),Z1852,Z2647,Z3840⟩,⟨Z1182,Z2040,Z2920,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z402,Z1403,Z2229,Z3471⟩,⟨Z777,(R u32 Z1618 32),(R Z2381 u126 126),Z3719⟩,⟨Z1038,(R Z1899 u97 97),Z2693,Z3876⟩,⟨Z1218,Z2059,(R u62 Z2966 62),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1268,(R (R Z2115 u73 73) u97 97),(R u128 Z3108 128)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1464,Z2262,Z3542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1765,(R u128 Z2478 128),Z3786⟩,⟨(R u18 Z1088 18),Z1958,(R u62 Z2761 62),Z3913⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4131,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1325 82),(R u98 Z2160 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z615,(R u32 Z1501 32),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z948,(R u34 Z1811 34),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R Z1153 u55 55),Z2011,(R (R Z2881 u55 55) u64 64),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u69 Z329 69),Z1381,Z2198,Z3335⟩,⟨Z695,(R u63 (R u32 Z1557 32) 63),Z2351,Z3661⟩,⟨(R u82 Z1000 82),(R (R Z1875 u5 5) u33 33),Z2655,Z3854⟩,⟨(R u32 Z1190 32),Z2044,(R (R Z2934 u59 59) u61 61),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1411 32),Z2235,Z3489⟩,⟨(R u32 Z791 32),(R (R u32 Z1629 32) u64 64),(R u63 Z2394 63),Z3733⟩,⟨Z1051,(R u34 Z1911 34),(R Z2699 u114 114),Z3880⟩,⟨(R Z1232 u96 96),Z2063,(R u62 Z2978 62),Z4038⟩⟩⟩,⟨⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R (R Z1286 u73 73) u81 81),(R u34 Z2122 34),(R u128 Z3114 128)⟩,⟨Z575,(R Z1473 u61 61),Z2275,Z3559⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1777,Z2488,Z3792⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),(R Z2776 u50 50),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4139,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1332 82),Z2170,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z625,(R u62 Z1507 62),Z2330,Z3615⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1828 98),Z2623,Z3829⟩,⟨Z1161,Z2017,(R u128 Z2899 128),Z3951⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R (R Z1392 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3385⟩,⟨Z716,(R u63 Z1568 63),Z2362,Z3683⟩,⟨(R u82 Z1010 82),(R u69 Z1882 69),(R Z2670 u50 50),Z3861⟩,⟨(R u32 Z1197 32),Z2051,Z2948,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z497,Z1423,Z2241,Z3496⟩,⟨Z795,(R u34 Z1719 34),Z2448,Z3745⟩,⟨Z1058,(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨Z1236,Z2070,Z3001,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4120,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1299 18),(R u34 Z2132 34),(R u62 Z3195 62)⟩,⟨Z595,Z1490,(R Z2297 u61 61),Z3575⟩,⟨Z926,(R (R Z1794 u67 67) u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨(R u82 Z1119 82),Z1985,(R (R Z2800 u114 114) u126 126),Z3929⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4158,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1344,Z2177,Z3321⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 (R u32 Z1515 32) 62),(R u62 Z2335 62),Z3619⟩,⟨(R u18 Z972 18),(R u98 Z1838 98),(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨(R Z1178 u119 119),Z2025,Z2904,Z3957⟩⟩,⟨⟨Z387,Z1398,Z2223,Z3446⟩,⟨Z720,(R u32 Z1609 32),(R Z2376 u126 126),Z3697⟩,⟨Z1023,Z1892,Z2679,Z3868⟩,⟨Z1211,Z2055,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩,⟨⟨Z512,Z1430,Z2252,Z3517⟩,⟨Z814,(R u98 Z1736 98),(R Z2458 u64 64),Z3760⟩,⟨(R u69 Z1065 69),(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1248,(R Z2088 u33 33),Z3085,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1260 u17 17),Z2102,(R (R Z3093 u59 59) u64 64)⟩,⟨Z532,Z1452,Z2257,Z3538⟩,⟨(R (R Z827 u79 79) u96 96),Z1752,(R u128 Z2473 128),Z3773⟩,⟨(R u18 Z1081 18),(R u98 Z1949 98),Z2753,Z3908⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4128,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1319 82),(R u98 Z2152 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z612,(R Z1498 u125 125),Z2309,Z3589⟩,⟨(R Z938 u17 17),(R u34 Z1801 34),Z2594,Z3809⟩,⟨Z1130,(R (R Z2008 u111 111) u119 119),Z2872,Z3936⟩⟩,⟨⟨Z310,Z1369,(R Z2193 u59 59),Z3328⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1549 u96 96) u126 126),(R u62 Z2345 62),Z3639⟩,⟨(R u82 Z997 82),Z1854,Z2652,Z3841⟩,⟨(R u32 Z1184 32),Z2041,Z2921,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z403,Z1404,Z2230,Z3473⟩,⟨Z788,(R u32 Z1620 32),(R u63 Z2385 63),Z3722⟩,⟨(R (R Z1044 u5 5) u17 17),Z1905,(R Z2694 u114 114),Z3877⟩,⟨Z1224,Z2060,(R u62 Z2971 62),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1274,(R (R Z2116 u73 73) u97 97),(R u128 Z3109 128)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R Z1469 u61 61),Z2265,Z3543⟩,⟨(R u82 Z906 82),Z1766,(R u128 Z2480 128),Z3787⟩,⟨(R u18 Z1089 18),Z1959,(R u62 Z2762 62),Z3914⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4135,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1328 82),(R u98 Z2161 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z616,(R u32 Z1502 32),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z950,(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R Z1154 u55 55),Z2013,(R (R Z2883 u55 55) u64 64),Z3944⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1389 u95 95) u123 123),Z2200,Z3337⟩,⟨Z701,(R u63 (R u32 Z1560 32) 63),Z2356,Z3670⟩,⟨(R u82 Z1007 82),(R (R Z1877 u5 5) u33 33),Z2656,Z3858⟩,⟨(R u32 Z1191 32),Z2045,(R (R Z2935 u59 59) u61 61),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1412 32),Z2236,Z3491⟩,⟨Z792,(R (R u32 Z1630 32) u64 64),(R u63 Z2396 63),Z3735⟩,⟨(R u69 Z1052 69),(R u34 Z1916 34),Z2700,Z3881⟩,⟨(R Z1233 u96 96),Z2064,(R Z2989 u50 50),Z4040⟩⟩⟩,⟨⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R u128 Z3115 128)⟩,⟨Z584,Z1478,Z2276,Z3560⟩,⟨Z917,Z1778,Z2499,Z3794⟩,⟨(R u82 Z1109 82),(R Z1982 u55 55),Z2782,Z3923⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4153,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1337,Z2171,Z3317⟩,⟨Z628,(R u62 Z1509 62),Z2331,Z3616⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1829 98),Z2630,Z3830⟩,⟨Z1167,Z2019,(R u128 Z2900 128),Z3952⟩⟩,⟨⟨Z353,(R (R Z1393 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨Z717,(R u63 Z1571 63),Z2364,Z3684⟩,⟨(R u82 Z1011 82),Z1886,(R Z2671 u50 50),Z3862⟩,⟨(R u32 Z1200 32),Z2052,Z2958,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z498,Z1424,Z2242,Z3498⟩,⟨(R u32 Z796 32),(R u34 Z1723 34),Z2450,Z3756⟩,⟨(R u69 Z1059 69),(R u34 Z1923 34),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z1239,Z2076,(R (R Z3016 u114 114) u126 126),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4121,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1302 18),(R u34 Z2134 34),(R u62 Z3196 62)⟩,⟨Z596,(R Z1494 u95 95),(R Z2299 u61 61),Z3577⟩,⟨Z934,(R (R Z1795 u67 67) u97 97),Z2525,Z3803⟩,⟨(R u82 Z1120 82),Z1991,(R (R Z2801 u114 114) u126 126),Z3930⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R Z1363 u59 59),Z2181,Z3323⟩,⟨(R u69 Z652 69),(R u62 (R u32 Z1516 32) 62),(R u62 Z2337 62),Z3620⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),(R Z2644 u123 123),Z3835⟩,⟨(R (R Z1179 u95 95) u119 119),Z2028,(R u128 Z2905 128),Z3958⟩⟩,⟨⟨Z398,(R u32 Z1399 32),Z2224,Z3447⟩,⟨Z721,(R u32 Z1611 32),(R Z2378 u126 126),Z3704⟩,⟨Z1025,(R u69 Z1893 69),Z2680,Z3873⟩,⟨Z1212,Z2056,(R Z2962 u123 123),Z4023⟩⟩,⟨⟨Z515,Z1436,Z2253,Z3521⟩,⟨Z816,(R u98 Z1739 98),(R Z2459 u64 64),Z3761⟩,⟨(R u69 Z1069 69),(R u98 Z1942 98),(R Z2749 u119 119),Z3900⟩,⟨Z1251,(R Z2089 u33 33),Z3086,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1262,(R (R Z2112 u73 73) u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z533 u15 15),Z1453,Z2258,Z3539⟩,⟨(R (R Z828 u79 79) u96 96),Z1756,(R u128 Z2475 128),Z3774⟩,⟨(R u18 Z1083 18),(R u98 Z1950 98),(R u62 Z2755 62),Z3909⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4129,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1322 82),(R u98 Z2154 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),Z2598,Z3813⟩,⟨Z1132,(R (R Z2009 u111 111) u119 119),Z2875,Z3937⟩⟩,⟨⟨Z319,Z1370,(R Z2195 u59 59),Z3331⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R u62 Z2348 62),Z3641⟩,⟨(R u82 Z998 82),Z1860,Z2653,Z3848⟩,⟨(R u32 Z1187 32),Z2042,Z2932,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z405,(R u32 Z1406 32),Z2231,Z3475⟩,⟨(R u32 Z789 32),(R u32 Z1623 32),(R u63 Z2388 63),Z3724⟩,⟨(R (R Z1046 u5 5) u17 17),(R u34 Z1906 34),(R Z2696 u114 114),Z3878⟩,⟨Z1227,Z2061,(R u62 Z2972 62),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1282 u73 73) u81 81),Z2117,(R u128 Z3110 128)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z1470 u61 61),Z2267,Z3546⟩,⟨(R u82 Z907 82),(R Z1768 u33 33),(R u128 Z2481 128),Z3789⟩,⟨(R u18 Z1094 18),Z1965,(R u62 Z2767 62),Z3915⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4136,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1329 82),(R u98 Z2163 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z617,(R u32 Z1503 32),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z952,(R u98 Z1826 98),(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨(R Z1155 u55 55),Z2014,(R (R Z2884 u55 55) u64 64),Z3945⟩⟩,⟨⟨Z336,(R (R Z1390 u95 95) u123 123),Z2205,Z3339⟩,⟨Z707,(R u63 (R u32 Z1562 32) 63),Z2357,Z3680⟩,⟨(R u82 Z1008 82),Z1880,Z2664,Z3859⟩,⟨Z1192,Z2046,(R (R Z2938 u59 59) u61 61),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1413 32),Z2239,Z3493⟩,⟨(R u32 Z793 32),(R (R u32 Z1631 32) u64 64),(R u63 Z2399 63),Z3738⟩,⟨Z1053,(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R Z1234 u96 96),Z2065,Z2994,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4115,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u18 Z1293 18),(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z585,Z1479,Z2283,Z3572⟩,⟨Z922,Z1780,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨(R u82 Z1113 82),(R Z1983 u55 55),Z2783,Z3924⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4154,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1341,Z2174,Z3318⟩,⟨Z637,(R u62 Z1510 62),(R u62 Z2332 62),Z3617⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1836 98),Z2636,Z3831⟩,⟨(R Z1176 u95 95),Z2020,Z2901,Z3955⟩⟩,⟨⟨Z379,Z1394,(R (R Z2221 u111 111) u123 123),Z3424⟩,⟨Z718,(R u32 Z1607 32),Z2368,Z3686⟩,⟨(R u82 Z1012 82),(R u69 Z1887 69),(R Z2673 u50 50),Z3864⟩,⟨(R u32 Z1202 32),Z2053,(R (R Z2959 u123 123) u125 125),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1428,Z2247,Z3500⟩,⟨(R u32 Z797 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2453,Z3758⟩,⟨(R u69 Z1063 69),(R u98 Z1932 98),Z2745,Z3886⟩,⟨Z1242,Z2077,(R (R Z3017 u114 114) u126 126),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4122,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1303 18),(R u98 Z2145 98),(R u62 Z3197 62)⟩,⟨Z599,(R (R Z1495 u95 95) u125 125),(R Z2300 u61 61),Z3578⟩,⟨Z935,(R (R Z1796 u67 67) u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨(R u82 Z1121 82),Z1997,(R (R Z2804 u114 114) u126 126),Z3931⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R Z1364 u59 59),Z2183,Z3324⟩,⟨(R u69 Z653 69),Z1532,(R u62 Z2339 62),Z3632⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨(R (R Z1180 u95 95) u119 119),Z2031,(R Z2908 u119 119),Z3959⟩⟩,⟨⟨Z400,(R u32 Z1400 32),Z2226,Z3456⟩,⟨Z722,(R u32 Z1614 32),(R Z2379 u126 126),Z3706⟩,⟨Z1027,(R u69 Z1894 69),Z2681,Z3874⟩,⟨Z1214,Z2057,(R (R Z2964 u123 123) u125 125),Z4024⟩⟩,⟨⟨Z520,Z1440,Z2254,Z3524⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2460 u64 64),Z3762⟩,⟨(R Z1071 u81 81),(R u98 Z1943 98),(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨Z1254,Z2091,Z3087,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1265,(R (R Z2114 u73 73) u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨Z548,Z1455,Z2259,Z3540⟩,⟨(R u18 Z891 18),Z1763,(R u128 Z2477 128),Z3784⟩,⟨(R u18 Z1087 18),Z1955,Z2757,Z3912⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4130,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1323 82),(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨Z614,Z1500,(R Z2324 u111 111),Z3594⟩,⟨(R Z941 u17 17),(R u34 Z1810 34),Z2604,Z3816⟩,⟨(R Z1151 u55 55),(R (R Z2010 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z3938⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1375,(R Z2196 u59 59),Z3333⟩,⟨Z694,(R (R Z1552 u96 96) u126 126),(R u62 Z2349 62),Z3642⟩,⟨(R u82 Z999 82),Z1866,Z2654,Z3849⟩,⟨Z1189,Z2043,(R (R Z2933 u59 59) u61 61),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1407 32),Z2233,Z3488⟩,⟨Z790,(R (R u32 Z1628 32) u64 64),(R u63 Z2390 63),Z3726⟩,⟨(R (R Z1048 u5 5) u17 17),(R u34 Z1910 34),(R Z2697 u114 114),Z3879⟩,⟨(R Z1230 u96 96),Z2062,(R u62 Z2977 62),Z4034⟩⟩⟩,⟨⟨⟨⟨Z184,Z4110,Z184,Z184⟩,(R (R Z1285 u73 73) u81 81),(R u34 Z2119 34),Z3113⟩,⟨Z565,(R Z1471 u61 61),Z2269,Z3553⟩,⟨(R u82 Z910 82),(R Z1769 u33 33),(R Z2483 u111 111),Z3791⟩,⟨(R u82 Z1103 82),Z1971,(R u62 Z2768 62),Z3916⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4137,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1331 82),Z2166,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z618,(R u62 (R u32 Z1504 32) 62),Z2329,Z3614⟩,⟨Z961,(R u98 Z1827 98),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨Z1156,Z2016,(R u128 Z2896 128),Z3949⟩⟩,⟨⟨(R u69 Z342 69),(R Z1391 u123 123),Z2211,Z3341⟩,⟨Z713,(R u63 Z1566 63),Z2359,Z3682⟩,⟨(R u82 Z1009 82),Z1881,Z2665,Z3860⟩,⟨(R u32 Z1196 32),Z2047,Z2947,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z424 1),Z1418,Z2240,Z3495⟩,⟨(R u32 Z794 32),(R (R u32 Z1632 32) u64 64),Z2435,Z3739⟩,⟨(R u69 Z1057 69),(R u34 Z1918 34),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z1235,Z2067,Z2995,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4118,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u62 Z3194 62)⟩,⟨Z593,Z1481,Z2294,Z3574⟩,⟨Z924,Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨(R u82 Z1115 82),(R Z1984 u55 55),Z2795,Z3928⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4155,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1343,Z2175,Z3319⟩,⟨(R (R Z639 u5 5) u15 15),(R u62 (R u32 Z1513 32) 62),Z2333,Z3618⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R (R Z1177 u95 95) u119 119),Z2021,(R u128 Z2902 128),Z3956⟩⟩,⟨⟨Z384,(R u32 Z1395 32),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z719,(R u32 Z1608 32),Z2370,Z3688⟩,⟨Z1021,(R u69 Z1888 69),Z2678,Z3866⟩,⟨Z1205,Z2054,(R (R Z2960 u123 123) u125 125),Z4017⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1429,Z2250,Z3505⟩,⟨(R Z799 u15 15),(R u98 Z1735 98),(R Z2456 u64 64),Z3759⟩,⟨Z1064,(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨Z1247,Z2080,Z3071,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4124,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1306 18),(R u98 Z2148 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z600,(R (R Z1496 u95 95) u125 125),(R Z2302 u61 61),Z3579⟩,⟨Z936,Z1799,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨Z1126,(R (R Z2005 u111 111) u119 119),(R (R Z2805 u114 114) u126 126),Z3934⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R Z1366 u59 59),Z2185,Z3325⟩,⟨Z654,Z1534,(R u62 Z2341 62),Z3633⟩,⟨(R u18 Z983 18),Z1850,(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨(R (R Z1181 u95 95) u119 119),Z2039,Z2912,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z401,(R u32 Z1401 32),Z2228,Z3469⟩,⟨Z723,(R u32 Z1617 32),(R Z2380 u126 126),Z3716⟩,⟨Z1032,(R u69 Z1898 69),Z2682,Z3875⟩,⟨Z1215,Z2058,Z2965,Z4028⟩⟩,⟨⟨Z522,(R Z1446 u96 96),Z2255,Z3525⟩,⟨Z821,Z1746,(R Z2461 u64 64),Z3763⟩,⟨Z1076,(R u98 Z1944 98),(R Z2751 u125 125),Z3902⟩,⟨(R Z1256 u17 17),Z2093,Z3091,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
