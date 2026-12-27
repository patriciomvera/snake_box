import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128657893703776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695749628042) (lf 16443416725) (lf 3375457)) (node (lf 936845490254913672) (lf 1482901) (lf 1859683) (lf 10201096216)) (node (lf 17044376608779) (lf 1597507) (lf 132506990739632) (lf 737315)) (node (lf 123708011454617) (lf 15906611405) (lf 3293443) (lf 117660629778496))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 11812593830) (lf 66526963769417) (lf 3285391)) (node (lf 12013756563) (lf 66524279136297) (lf 1612345848116297766) (lf 95667980976156)) (node (lf 10478164982626875818004) (lf 1876169) (lf 112434676543674628493180980) (lf 105564793733166)) (node (lf 1417379) (lf 62127843434513) (lf 3440927) (lf 1597530))) (node (node (lf 352267) (lf 97318524493969) (lf 6241869851) (lf 3539321)) (node (lf 47832447000599) (lf 12550824107) (lf 136905372803241) (lf 138548935098396)) (node (lf 18144022437905) (lf 5436416071) (lf 1117025763931635894) (lf 105565330604086)) (node (lf 127005338443943) (lf 123709085556881) (lf 3359031) (lf 117661569302606))) (node (node (lf 5301985297) (lf 32439284424723) (lf 123709890863261) (lf 9664413712)) (node (lf 118209782210711) (lf 12953428125) (lf 132507057873101) (lf 131951999451166)) (node (lf 88521357631641) (lf 99740291233316286277107722) (lf 942171) (lf 12482797626)) (node (lf 15637815465) (lf 1744981) (lf 3342661) (lf 131955757547606)))) (node (node (node (node (lf 1597575) (lf 138553498501216) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 48934106587159) (lf 3514795)) (node (lf 3422724115) (lf 1396146674501828646) (lf 8929260084949279064226) (lf 10201284632)) (node (lf 50031738740763) (lf 811075) (lf 7852679251) (lf 15436374118)) (node (lf 319523) (lf 114912858300615) (lf 3482023) (lf 15369502784))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 136904298930391) (lf 3482023)) (node (lf 86321931657363) (lf 106115288719513) (lf 15504007367) (lf 10469531676)) (node (lf 1302559) (lf 1026937276964864194) (lf 139104933028053) (lf 117659421818926)) (node (lf 1876137) (lf 62127843385361) (lf 3260709) (lf 15435874371))) (node (node (lf 13624369291) (lf 132503030849681) (lf 1810525) (lf 83572547584016)) (node (lf 47832447049751) (lf 102816283967642) (lf 1925227) (lf 100066161770526)) (node (lf 53328528793617) (lf 14027399367) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 127005338427527) (lf 132505178546321) (lf 3522871) (lf 126457662455886))) (node (node (lf 3154370567) (lf 133603213631667) (lf 1135028616360984732) (lf 128652524994576)) (node (lf 84628054252200188107210772) (lf 16979959965) (lf 139104396091597) (lf 11677319203)) (node (lf 88521357598865) (lf 1053954476615417994) (lf 745531) (lf 12482986042)) (node (lf 1400875) (lf 6241853525) (lf 3359055) (lf 15033172058)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 1540278906820018198) (lf 3342691)) (node (lf 3422773267) (lf 101717107957911) (lf 958565) (lf 126454038577176)) (node (lf 102815008792731) (lf 1859779) (lf 16443662563) (lf 16241279011)) (node (lf 1368227) (lf 13893189830) (lf 3326217) (lf 133053792796736))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 136904298930377) (lf 3309941)) (node (lf 954862087519248530) (lf 106115288604825) (lf 66528037642343) (lf 10469720092)) (node (lf 10738720922) (lf 118211393167559) (lf 2040023) (lf 15369355310)) (node (lf 1368103) (lf 114912858316945) (lf 3162411) (lf 16107044931))) (node (node (lf 86321394720907) (lf 132504104607913) (lf 53332555816989) (lf 95667175669776)) (node (lf 87421443301511) (lf 16980123835) (lf 129207851638955) (lf 13087522846)) (node (lf 53328528777241) (lf 15638077641) (lf 16712114393) (lf 15369420854)) (node (lf 3825606697) (lf 1728595) (lf 3440961) (lf 136353267253326))) (node (node (lf 9961593097067841011718) (lf 3825639475) (lf 1585320401323032608) (lf 138548129792016)) (node (lf 101715631349909) (lf 175926222979120) (lf 9298240007367613317292) (lf 12483584058)) (node (lf 123705863954577) (lf 5436448781) (lf 16980549853) (lf 128655343566906)) (node (lf 102815948431499) (lf 7852433429) (lf 3342675) (lf 15704342618)))) (node (node (node (node (lf 188423) (lf 16644874360) (lf 188423) (lf 188423)) (lf 1433647) (lf 53332287348761) (lf 3506535)) (node (lf 10403094675) (lf 35737953558581) (lf 2007269) (lf 136349643374616)) (node (lf 102815008776331) (lf 1679555) (lf 16309313715) (lf 16912449571)) (node (lf 434217) (lf 53331750412361) (lf 3522841) (lf 13826023502))) (node (node (node (lf 110511187435657) (lf 138554706460786) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 9150593986187843240136) (lf 3424633)) (node (lf 30238650343447) (lf 9150418326558640242840) (lf 136905372803303) (lf 128653330300956)) (node (lf 18144022470681) (lf 118211393151111) (lf 1990839) (lf 133052584837166)) (node (lf 88858040197222780681601030) (lf 132506252353743) (lf 3522863) (lf 16643981379))) (node (node (lf 3154255883) (lf 8855301943827497320616) (lf 68725987057693) (lf 9664225296)) (node (lf 100615985488019) (lf 16980074669) (lf 129207784521898) (lf 123155906297886)) (node (lf 35736342700049) (lf 1663051) (lf 1024107) (lf 133053121708086)) (node (lf 11342766217) (lf 50033618214931) (lf 3547567) (lf 14362124374))) (node (node (lf 792721505079361672) (lf 7852171285) (lf 123709823844560) (lf 95667712540696)) (node (lf 7969822190145161576584) (lf 1441187618644951072) (lf 1657386792527724592) (lf 1597603)) (node (lf 123705863938201) (lf 15906480331) (lf 3187075) (lf 138550948364346)) (node (lf 129204361715851) (lf 14295916693) (lf 3490135) (lf 16912449626))))) (node (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 9003002018649834406036) (lf 3440993)) (node (lf 7674638256168252833928) (lf 2007221) (lf 106994141370980030466244642) (lf 13087473688)) (node (lf 32437673631771) (lf 581699) (lf 132506990543024) (lf 1335386)) (node (lf 123708011454609) (lf 15906480269) (lf 3326211) (lf 12885639232))) (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 11745444006) (lf 66526963769369) (lf 3375473)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 10478164982626875817996) (lf 1745101) (lf 139104933028083) (lf 11677491246)) (node (lf 1482915) (lf 62128917192781) (lf 3490079) (lf 15033172035))) (node (node (lf 614411) (lf 132503030849705) (lf 6107586635) (lf 3187075)) (node (lf 30238650327059) (lf 12550824091) (lf 132506789159081) (lf 10603487262)) (node (lf 35736342749209) (lf 5973352521) (lf 2039929) (lf 12214362166)) (node (lf 100616656707719) (lf 132505178579089) (lf 3424567) (lf 13825163342))) (node (node (lf 3154370571) (lf 92487031319405306755432466) (lf 139103322218653) (lf 123154966773776)) (node (lf 7896026202252887867526) (lf 16980123821) (lf 132507057873069) (lf 133051511095326)) (node (lf 88521357631633) (lf 129206509478091) (lf 942139) (lf 13087752250)) (node (lf 12416524425) (lf 5973385299) (lf 3293511) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 1417387) (lf 1540279456911474758) (lf 3539297)) (node (lf 5570207763) (lf 1396146674501828630) (lf 827491) (lf 123155503644696)) (node (lf 85232590957988797898440714) (lf 1630403) (lf 7852679219) (lf 15704809578)) (node (lf 352291) (lf 114363102478534) (lf 3514795) (lf 126456722931776))) (node (node (node (lf 891803995751907463) (lf 133056611369066) (lf 891803995751907463) (lf 891803995751907463)) (lf 35737416622097) (lf 136904298930389) (lf 3506545)) (node (lf 99516339658901) (lf 101717107875993) (lf 15504007335) (lf 13087506460)) (node (lf 1288047087694594070) (lf 1630279) (lf 9150688575524852891828) (lf 11677679662)) (node (lf 1876141) (lf 62128917192721) (lf 3326245) (lf 15436636262))) (node (node (lf 13624500363) (lf 106114751766673) (lf 53332555817045) (lf 85771570872336)) (node (lf 47832446984199) (lf 12953542837) (lf 7315742819) (lf 102265185058846)) (node (lf 53330676293663) (lf 14564270279) (lf 1693419988130136120) (lf 12214550582)) (node (lf 8486322021408760414342) (lf 132506252353681) (lf 3350935) (lf 128656685744206))) (node (node (lf 5301854215) (lf 133603213598867) (lf 1843297) (lf 131951059927056)) (node (lf 84628054252200188107210760) (lf 1135009372759752860) (lf 139104396091565) (lf 11678277678)) (node (lf 106113677910169) (lf 1679437) (lf 2072701) (lf 123157785346106)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3440975) (lf 827482)))) (node (node (node (node (lf 1597587) (lf 16241279077) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 1777753) (lf 3359079)) (node (lf 5570256915) (lf 12282388631) (lf 1876195) (lf 128653061865496)) (node (lf 102814874558611) (lf 696397) (lf 16443662547) (lf 16241680498)) (node (lf 1400995) (lf 1712209) (lf 3244303) (lf 136352327729216))) (node (node (node (lf 92918464454791) (lf 136355548954736) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 123709622395033) (lf 3342709)) (node (lf 1237015) (lf 136902151184553) (lf 62129454243913) (lf 123155772080156)) (node (lf 10738720918) (lf 127007486189767) (lf 2039991) (lf 126455514972206)) (node (lf 30239724216359) (lf 123709085573321) (lf 3244331) (lf 16107724912))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 68725718605853) (lf 100065222246416)) (node (lf 100615985504407) (lf 12550840477) (lf 129758144512202) (lf 113260301500446)) (node (lf 35736342732817) (lf 15638143177) (lf 16712016057) (lf 126456051843126)) (node (lf 7046897705) (lf 50033618231379) (lf 3473729) (lf 138552290541646))) (node (node (lf 1187857) (lf 3557187605) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 175926222979104) (lf 1974385) (lf 12885426211)) (node (lf 123708011454623) (lf 7315628109) (lf 16980484317) (lf 131953878499386)) (node (lf 129205167038635) (lf 14564368595) (lf 3359063) (lf 16107044954)))) (node (node (node (node (lf 319495) (lf 16912449637) (lf 319495) (lf 319495)) (lf 1360113478899417126) (lf 66526426882121) (lf 3539303)) (node (lf 10403111059) (lf 66524279136309) (lf 1892455) (lf 138548666662936)) (node (lf 711654513434574986) (lf 1745091) (lf 1099011914909499570) (lf 16912769148)) (node (lf 434221) (lf 62127843434569) (lf 3244315) (lf 14362001475))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526737) (lf 9150562459341049888920) (lf 3449251)) (node (lf 47830836387863) (lf 1531963) (lf 132506789404873) (lf 131951865233436)) (node (lf 18144022470673) (lf 127007486173319) (lf 1892567) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 3277107) (lf 16644595832))) (node (node (lf 3154255879) (lf 8855301943827497320592) (lf 139103322218709) (lf 13087408144)) (node (lf 118208171532435) (lf 16980074653) (lf 1941613) (lf 15369224222)) (node (lf 53328528744465) (lf 50033081294923) (lf 1024091) (lf 136351656640566)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3178821) (lf 15369683030))) (node (node (lf 936836693155217544) (lf 12416622771) (lf 123709823844512) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 12953526449) (lf 1657386792259289136) (lf 13825761358)) (node (lf 123705863938193) (lf 13758980237) (lf 3227907) (lf 12885450816)) (node (lf 129205167022219) (lf 14832836821) (lf 3539287) (lf 15033213024))))) (node (node (node (node (node (lf 1204359) (lf 133055940280416) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 1761367) (lf 3473761)) (node (lf 1543675923) (lf 16443154581) (lf 133606435250403) (lf 113259898847256)) (node (lf 50029859676187) (lf 614467) (lf 132506722107568) (lf 15033172003)) (node (lf 7084274890716363292816) (lf 1695823) (lf 3350935) (lf 123158187999296))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 123709622509781) (lf 3441009)) (node (lf 15944596496403) (lf 66524816023577) (lf 1612345298024710182) (lf 102265050841116)) (node (lf 10805813403) (lf 1876173) (lf 139104664576213) (lf 13087653934)) (node (lf 1417385) (lf 62127843418129) (lf 3522847) (lf 15033983072))) (node (node (lf 13624254603) (lf 106114751783057) (lf 6107586587) (lf 3416479)) (node (lf 47832446984211) (lf 12550758555) (lf 9150666052579048063176) (lf 10940039198)) (node (lf 53328528793625) (lf 7047094345) (lf 66528306077753) (lf 13087719478)) (node (lf 100617059360903) (lf 132506252353737) (lf 3473719) (lf 123159127523406))) (node (node (lf 5301854219) (lf 133603213615283) (lf 139103053717661) (lf 15369109520)) (node (lf 7896026205551422750854) (lf 16980123805) (lf 139104127639757) (lf 136350046027806)) (node (lf 106113677910173) (lf 129206509461643) (lf 876635) (lf 113262180548666)) (node (lf 15637881001) (lf 7852433491) (lf 3244363) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 1540279456911474710) (lf 3162467)) (node (lf 3422740499) (lf 1396146674501730326) (lf 860261) (lf 10201374744)) (node (lf 87421711769747) (lf 1663171) (lf 7718330419) (lf 16107044899)) (node (lf 417827) (lf 13960339658) (lf 3547567) (lf 128655746220096))) (node (node (node (lf 9740205152083120300038) (lf 136355146301546) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446959) (lf 123709622493337) (lf 3539313)) (node (lf 117108525703317) (lf 106115288703129) (lf 1044962122311188646) (lf 113260167282716)) (node (lf 87971601793174) (lf 56630687948871) (lf 2040051) (lf 123156980039726)) (node (lf 1876149) (lf 123709085573325) (lf 3309863) (lf 15704342595))) (node (node (lf 15944059559947) (lf 132503030833297) (lf 53332555817037) (lf 86871082516496)) (node (lf 87421443301523) (lf 12953542829) (lf 130307900334283) (lf 105563719991326)) (node (lf 18143888220177) (lf 15638012103) (lf 1693419987324829752) (lf 123157516910646)) (node (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 3375425) (lf 131955220676686))) (node (node (lf 5301985287) (lf 6863008549520194945170) (lf 1585320401323098192) (lf 133050571571216)) (node (lf 101715094462613) (lf 1135012671294636188) (lf 8855504637150434525356) (lf 12214255651)) (node (lf 123705863954585) (lf 7315497035) (lf 8389566557) (lf 15369453626)) (node (lf 102816082665643) (lf 5973385237) (lf 3457359) (lf 1876058)))) (node (node (node (node (lf 873787397950750854) (lf 16242221170) (lf 873787397950750854) (lf 873787397950750854)) (lf 1941677) (lf 66526426882133) (lf 3424615)) (node (lf 5570453523) (lf 828762948696850582) (lf 1908965) (lf 131951596797976)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 134706483716307) (lf 16643981347)) (node (lf 1466531) (lf 53331750412365) (lf 3457297) (lf 138551351017536))) (node (node (node (lf 92919001325703) (lf 138554572243056) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446953) (lf 136904298930329) (lf 3252619)) (node (lf 17044108140563) (lf 136901614182553) (lf 66527500755017) (lf 15369207836)) (node (lf 10671571094) (lf 113812943986823) (lf 1990887) (lf 128654538260526)) (node (lf 30239724199943) (lf 132505178595529) (lf 3309867) (lf 16241279043))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 53332555767837) (lf 102264245534736)) (node (lf 118208171548823) (lf 16980074677) (lf 129758144512170) (lf 117658348077086)) (node (lf 53328528777233) (lf 14564270217) (lf 1121530463204868280) (lf 128655075131446)) (node (lf 11879653543) (lf 47834460741651) (lf 3506497) (lf 14362034262))) (node (node (lf 82209907429036952849055752) (lf 7852171315) (lf 123709890961617) (lf 86871619387416)) (node (lf 7969714099905612644488) (lf 175926222913568) (lf 1657386792527921232) (lf 12886237248)) (node (lf 88521223381137) (lf 14027432139) (lf 139104597410012) (lf 133053390143546)) (node (lf 102816082649227) (lf 14832804051) (lf 3424599) (lf 16241279066)))) (node (node (node (node (lf 2617434119) (lf 16913309820) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 66526426882073) (lf 3244397)) (node (lf 12013723795) (lf 35737953558553) (lf 57731273252903) (lf 86871887822876)) (node (lf 837755303000948874) (lf 1679561) (lf 2007157) (lf 100067235512366)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 3391773) (lf 14362894422))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 6241869907) (lf 3473785)) (node (lf 30238247673863) (lf 3959840811) (lf 132506789404841) (lf 133051376877596)) (node (lf 35736342749213) (lf 8486466154191170060422) (lf 1892535) (lf 138550143057966)) (node (lf 100617059377319) (lf 132505178595473) (lf 3309875) (lf 16912449603))) (node (node (lf 3154370577) (lf 8855301943827363070096) (lf 123709890928797) (lf 113259361976336)) (node (lf 100615985488007) (lf 12953493661) (lf 110016824868412175078228012) (lf 126454441230366)) (node (lf 53330676293657) (lf 58829979639883) (lf 1024059) (lf 138550679928886)) (node (lf 12416589993) (lf 133604958691475) (lf 3227973) (lf 126458199326806))) (node (node (lf 936845489248239752) (lf 1482931) (lf 123709823778976) (lf 102264782405656)) (node (lf 1269787) (lf 12953460897) (lf 132507057856689) (lf 14362001443)) (node (lf 106113677861009) (lf 14832771277) (lf 3260675) (lf 13087801408)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 3359067) (lf 15369764960))))) (node (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 48934106587207) (lf 3490145)) (node (lf 1812111379) (lf 1499191) (lf 8634112179769926238370) (lf 117657945423896)) (node (lf 50031738724379) (lf 680003) (lf 1990771) (lf 15033720928)) (node (lf 8265006124671490523280) (lf 1504246261309063238) (lf 3449251) (lf 12885729344))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 26941189365777) (lf 123709622509769) (lf 3457393)) (node (lf 46731190542357) (lf 101717107974297) (lf 128108608413863) (lf 105563585773596)) (node (lf 10537361557) (lf 1876181) (lf 139104664576181) (lf 113261375242286)) (node (lf 1482921) (lf 62128917192777) (lf 3178789) (lf 1876163))) (node (node (lf 11476885643) (lf 132504104607919) (lf 12765561280206010400794) (lf 3383707)) (node (lf 30238650327047) (lf 102816351084699) (lf 9150634525732254580904) (lf 95668115193886)) (node (lf 35736342749201) (lf 7047159881) (lf 1693419988130267224) (lf 113261912113206)) (node (lf 127005875364007) (lf 123709085524113) (lf 3506487) (lf 15369617486))) (node (node (lf 5301985291) (lf 102816619585683) (lf 1008927826794610844) (lf 126453501706256)) (node (lf 1253401) (lf 16980025501) (lf 139104127639725) (lf 138549069316126)) (node (lf 123705863954589) (lf 927853687049044106) (lf 876603) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 5704933397) (lf 3342667) (lf 138552827412566)))) (node (node (node (node (lf 1597579) (lf 16107044965) (lf 1597579) (lf 1597579)) (lf 1450157) (lf 1540279456911376406) (lf 3309923)) (node (lf 5570224147) (lf 1396146124410372118) (lf 893029) (lf 15369175064)) (node (lf 87421711769739) (lf 1728707) (lf 7718199347) (lf 16107462768)) (node (lf 811043) (lf 13960339654) (lf 3260681) (lf 131954281152576))) (node (node (node (lf 9740205152083657170950) (lf 138554169589866) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62125695688721) (lf 136903762026649) (lf 3178869)) (node (lf 117110136316053) (lf 136902151184565) (lf 1908841) (lf 117658213859356)) (node (lf 87971601793174) (lf 98531217785703672605851654) (lf 2040039) (lf 11677769774)) (node (lf 1026919682631073954) (lf 132505178595533) (lf 3326247) (lf 15705071722))) (node (node (lf 24740957921293) (lf 106114751733905) (lf 68725987057755) (lf 10939924496)) (node (lf 100615582834835) (lf 12953542813) (lf 130307900137643) (lf 10603749406)) (node (lf 35736342732825) (lf 14564335817) (lf 16712114409) (lf 12214640694)) (node (lf 1384489) (lf 8855378520966094717072) (lf 3408193) (lf 133054732320846))) (node (node (lf 5301985311) (lf 8929043885775664726162) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 88520954912905) (lf 1581121) (lf 9298226494919463764140) (lf 12215148598)) (node (lf 106113677910161) (lf 7315529805) (lf 16980549869) (lf 126456320278586)) (node (lf 129204361732267) (lf 7852499029) (lf 3490127) (lf 15435874394)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 66526963769431) (lf 3457383)) (node (lf 10134659219) (lf 1515577) (lf 1941733) (lf 133051108442136)) (node (lf 102815008776339) (lf 1646787) (lf 16309313747) (lf 16644333688)) (node (lf 1859747) (lf 62127843434573) (lf 3424537) (lf 13825065027))) (node (node (node (lf 92919001391241) (lf 136355683172466) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 136903761928345) (lf 3375481)) (node (lf 30238247673875) (lf 9150449853405433594024) (lf 66528037642313) (lf 126454307012636)) (node (lf 1318945) (lf 127008023109831) (lf 1990871) (lf 131953073193006)) (node (lf 56628540203047) (lf 114912858284177) (lf 3359023) (lf 16241942642))) (node (node (lf 918828892453707914) (lf 7084346957107568115856) (lf 53332555702301) (lf 105562780467216)) (node (lf 100615582834823) (lf 12550774941) (lf 129758144315562) (lf 10603937822)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 1024115) (lf 131953610063926)) (node (lf 12416524455) (lf 63228026216531) (lf 3522881) (lf 123159664394326))) (node (node (lf 114910844690577) (lf 7852204085) (lf 123709890896033) (lf 10939990040)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 1657386792527921200) (lf 1335363)) (node (lf 106113677893785) (lf 14832738507) (lf 3162371) (lf 136351925076026)) (node (lf 129205167055019) (lf 16443416787) (lf 3473751) (lf 16643981402)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 11812593834) (lf 66526963769429) (lf 3342701)) (node (lf 14161207443) (lf 66524816023607) (lf 1612345848116297798) (lf 10940022812)) (node (lf 1286173) (lf 1745097) (lf 68727597867093) (lf 102266258800686)) (node (lf 1384611) (lf 53331750412305) (lf 3359007) (lf 737347))) (node (node (lf 221195) (lf 106114751783081) (lf 6241869899) (lf 3506553)) (node (lf 47830433718279) (lf 3959840795) (lf 136905372803273) (lf 136349911810076)) (node (lf 53328528793629) (lf 1646665) (lf 1761463) (lf 102266795671606)) (node (lf 96218610196615) (lf 132506252353741) (lf 3326259) (lf 16913031292))) (node (node (lf 5301854225) (lf 1466419) (lf 139103322218701) (lf 117657408552976)) (node (lf 118208171532423) (lf 16980123829) (lf 139104396091627) (lf 128653464518686)) (node (lf 53330676293649) (lf 50033081278475) (lf 942187) (lf 105565599039546)) (node (lf 11879653513) (lf 963886882651390098) (lf 3293509) (lf 128657222615126))) (node (node (lf 936845490254913676) (lf 1515701) (lf 123709555343520) (lf 105563317338136)) (node (lf 17044376608787) (lf 106115221553312) (lf 132506990739664) (lf 14362632278)) (node (lf 123705863905425) (lf 15906513101) (lf 3285391) (lf 113262583201856)) (node (lf 8633859947400709554314) (lf 14832803989) (lf 3318163) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8241ec48f09b9 0x195a41fc22f046e 0x20fe41f8651045a 0xca2420c39d070d) (w 0xd241c64843869e 0x20fc27d48458722 0x21263238612908f 0x191c2cf484b8b9a)) (q (w 0x4ac426c5cd0b3f 0x1ffc2588806909f 0x214e211869090a3 0x191c2e648558962) (w 0x200c211869490af 0x42409548599066 0x21761d8838c90b7 0xbdc2ebc58d0bad))) (q (q (w 0x209442987fe90bf 0x218631d863890a7 0x21962a488638ba2 0x18ec312486785ee) (w 0x16da435c63910d3 0x167c31b486d8c8e 0x18e431d860290df 0x11ca439c47310e3)) (q (w 0x12c42a348758296 0x21e62cf860090ef 0x180243dc6470c6d 0x212431b487d8c8e) (w 0x20841d5866690ff 0x220e2c486169103 0x17022dbc8570b6d 0x13441c8485790f6)))) (q (q (q (w 0xc3418884d290f7 0xe3c1ba8842910b 0x221e32386229087 0xede1d883b70651) (w 0x1872444c58d0b49 0xc5426e85dd0c6a 0x17760fb822289bb 0xe3a30ec1b70435)) (q (w 0x8b417b488b8726 0x1fcc22886ba911b 0x2246195838e911f 0x224e099809b0261) (w 0x1da244ac0d10265 0xe4244bc5650ace 0x12c442348439086 0x52c0a38662908f))) (q (q (w 0x11440b086ae9133 0x105c21187d50d0e 0x226e09b847308e2 0x22760ca826b0029) (w 0x227e3ea83370fdd 0x4ca450c3bb071d 0x38409a48a382e2 0x229614f828881c3)) (q (w 0x221e27a88870c25 0x9b2453c23d043d 0x5cc099427b84f6 0x22ae26f84fe9153) (w 0x6ba456c4df09a5 0x10cc23f48af855a 0x22ce1dc847e9163 0x5245ac0d50265))))) (q (q (q (q (w 0x181a45bc79d0dfe 0x22ee2ea88b98c12 0x18a42f648bd88e2 0x22fe1e2847e8bdb) (w 0x170a2f7c6090bdd 0x191c2fe45c38b0e 0x156c3bc45fd8c02 0x1c0c00a48c18ed2)) (q (w 0x22f417a47038f42 0x1c6c3df8014917b 0x1df437a80149187 0x1c1c3d280148deb) (w 0x1d8c37880148e0f 0x116c1d983288de3 0x1e9623d847f08be 0xca422f83ad08f9))) (q (q (w 0x23163d28433085a 0x231e22f845b0651 0x1f0a457c2b1115d 0x23263d087ed118a) (w 0x1702465c3ad0651 0x218c2a548cd8c8e 0x234646685cc919f 0x162c2e348d3851a)) (q (w 0x168e2d1828d0b17 0x235624b84990ae9 0x168446bc63b0be9 0x17ca46dc40f11b3) (w 0x237e31b88dd8c8e 0x170c2d048e1881e 0x1d1437780148b87 0x16362c685b88ddf)))) (q (q (q (w 0x1e043a4829f0fc9 0x1d2420b875a8b73 0x237430048e38e9a 0x1e1414f880691cb) (w 0x8fc0d748e78e9a 0x1f6c37f87290596 0x4c2474c20f0ece 0x15fc2dd48eb8232)) (q (w 0x6ba2bfc5a904c6 0xc522d4c7db0dfe 0x1c6c0d746ff8bb6 0x16142d5471b903a) (w 0x3340974585833a 0x22ec17a45ab822e 0x46408b870291db 0x23c608c813491df))) (q (q (w 0x23ce08c81170029 0x17a247ac1f709ad 0x23e630088f78c8e 0x128a198c331071d) (w 0xcf22c3c5870c2a 0x15a43f848fb8616 0x88a44bc8970ee2 0x12c425141c7838e)) (q (w 0x1bac392801491fb 0x1e6437d801491ff 0x14041a884c68df7 0xd4c28249018a06) (w 0x16243134903869e 0x1ca420b873a920b 0x202422987e8920f 0xdfc27844538d66)))))) (q (q (q (q (q (w 0x21ac2a64909892e 0x8ac17b486b89ea 0x24360ee82569217 0x1d2c487c1b70fdd) (w 0x13be24b84ee9223 0x87a489c5350fc5 0x190c2bb491583da 0x67400085a7122f)) (q (w 0x246e25785489233 0x247629685310fc5 0x247441b85370fc9 0x1d2429c87e2923f) (w 0x14fc29b87589243 0x15dc00049219242 0xd2447d45778af2 0x248e0b281308af3))) (q (q (w 0x1532492c027071d 0xe32493c28d10ae 0x88a2bcc3910af2 0x1a62494c1910326) (w 0x1c82495c29d053e 0xca2496c71d053e 0xa8c2a5492f876a 0x24ce0db84a49263)) (q (w 0x24d60cb84930911 0x13622e2c5890b89 0x135249bc0470092 0xa7c17b493989b6) (w 0x24f6258854c9277 0x174a49fc4df09a9 0x14742ba45898b12 0x250e0fb821e9283)))) (q (q (q (w 0xbdc2c4c5890c4d 0x251e26f8574928b 0x12224a4c29f0d99 0x12224a5c52f0a5a) (w 0xa2a4a6c5390a7a 0x2546179894f91a2 0x87a4a0c4db1281 0x87a4a9c20b041e)) (q (w 0x940e5495583aa 0x255e10f822303aa 0x9b22e2c5c50c2d 0x14e428d861784fa) (w 0x256e127807892b3 0x4ba4aec3b5071d 0xee423c495f82e6 0x1cdc115866a92c3))) (q (q (w 0x259610c822d12c7 0x188a4b1c83f12c5 0xa8c3c9496791ba 0xcce199838e92d3) (w 0xca24b5c63b0c29 0x1843bf496d87f6 0x140c0f084c692df 0x109c194497189fe)) (q (w 0x59c23e4973884a 0x25de218832892eb 0x152a4bcc3f50651 0x97c164497b883a) (w 0x128c2e2828c92fb 0x25fe1a5838e8b8b 0x24221d9c3b31195 0x19dc00a48cb842a))))) (q (q (q (q (w 0x9fc17f46778d06 0x448b85da8d07 0xb3c2344909862a 0x67c00a491785a2) (w 0x26061e28328833f 0x11ea4c1c3510651 0xc8c21d847f06fa 0x26c4544985863a)) (q (w 0xd3c23d49878262 0xff42ba498988fa 0x26360b881309317 0x11ba243c493090d) (w 0xeac239498f91da 0x18ae304862a9323 0x1cea4c9c0b30269 0x54c4a8829f0a5a))) (q (q (w 0xb6c38e87210d42 0x194412f826905a2 0x1ce40fd898d0592 0x1cf42b287350ac2) (w 0x16aa4c9c9930ab6 0x1064237499582da 0x234646882f6932f 0x1c8439d892d0516)) (q (w 0x17432949998e3a 0x142c2bf819c9337 0x15a43f9457f84ea 0x267e2b287f2933b) (w 0x236609588d90819 0x4aa4d0c87908dd 0xf0423e49a38176 0x14ec24449a58306)))) (q (q (q (w 0xd7c48444898a6e 0x233c179435b86b6 0x26a61288500934f 0x11ca25cc4b90a09) (w 0x24224d5c40f11ca 0xca24d6c3d907a6 0x14124d7c433085a 0xbdc2a68225095e)) (q (w 0x10ac4bb49b1854a 0x26061df898092ef 0x153243cc87908e5 0x21ce258842310e6) (w 0x26ce324813b0ce5 0x4ca4aac9550445 0x18ac30349b582d2 0x57c4c888470c57))) (q (q (w 0x26de39086510756 0x26e625983a709e9 0x1caa4ddc1110261 0x15a438f49bd8ab6) (w 0x27062ad873c937f 0x5a409649c38a4a 0x23e647c8386938b 0x162c2fc49c788e6)) (q (w 0x19422c5c40f0516 0xa2a4e4c17f00be 0x272e09585c38b86 0x273639b84df0e79) (w 0x17cc09584450819 0x18042ec86470b4a 0x21e409549cf8c16 0x12c41ce84f490f3))))))) (q (q (q (q (q (q (w 0x236e46d812a93a3 0x12c44e649d38192 0x273630c849f0ab6 0x11ca4eac45b1381) (w 0x93c17f43998732 0x183c241849e93af 0x276e26f89c093b3 0x14944eec9bd0e79)) (q (w 0x1cf416d86a093bf 0x3da4f0c44f08a2 0x178418a40af815e 0x278e15287208bc3) (w 0x12c424f887f0a99 0x17024f2c7330e6e 0xe4c23845c190fa 0x279e0c088c490fb))) (q (q (w 0x127a4f4c3b90719 0xcf41c84887910e 0x21aa19ec7250a6e 0x221a435c4b1073a) (w 0x17e24f5c4b1073a 0x103c4e689ed8c12 0x15ac29049cd8192 0x18f4278862f10ee)) (q (w 0x1834314820d0c86 0x1204241862709b2 0x21ac4f584f50536 0x1c8c39b84b1073a) (w 0x1324398872f0dd2 0x276c1f0832309b6 0x141c48385390e3a 0x27be39d8729065a)))) (q (q (q (w 0x19444f8c17f08fd 0x188c27a83930742 0x12c424f86130c8e 0x2c0fe49f38826) (w 0x83413e82c104da 0x232a136c51b09b2 0x10b423f847b0ae6 0xa8c496867902e6)) (q (w 0x12044e689e50d8e 0x1c7439986eb04da 0x4d40b680e29197 0x276c46549f58262) (w 0x1cb439d832d1386 0x14dc394852d13de 0x1ccc395833d0e4e 0x17c36349c38a72))) (q (q (w 0x5fc0b6865113ef 0x27ee393847b13f3 0x1cdc136848113e5 0xbfa4f9c4db0dd6) (w 0x27544fd48af915e 0x270c209841d0cf2 0x14b439d89ef0e5a 0xcf439385370e52)) (q (w 0x1c7a19ec7330e56 0x4dc09849c385a2 0xb44496886a93ab 0x1c7c44e83650e4e) (w 0x1cf426f87370ad2 0x136c392872d137a 0x14b439d85390e66 0x13344ef851b0e56))))) (q (q (q (q (w 0x17642e4486b867a 0x32409e89508b93 0x1c8449686a10d8e 0xb4416182db1326) (w 0x1cf42b4871f113a 0x14e438e886b0ab6 0x14b439d87250e52 0x146c12f85370e56)) (q (w 0x21ae19e84cd13be 0x5fc0d7825b03cd 0x9f407780f10302 0x139c201847b098a) (w 0x156c39e88c709be 0x241c20e872d0cf2 0x277c28d886b0826 0xcf426687310e56))) (q (q (w 0x1ca43758539039a 0x14b439d87250a6e 0x1cb44fd867881df 0x3c62098907083a) (w 0xe4c1c8832b110d 0x27aa12dc4b1071a 0x1cdc12d8727065a 0xe34393433d8e5a)) (q (w 0x13d4315846c8807 0xe4c1ce8402898b 0x8340fe89e1098a 0xcf4258848109b2) (w 0x1ccc26d86eb0e6e 0x1ca44ed872d0006 0x241c39580ef0e76 0xcf629b852d0e5a)))) (q (q (q (w 0x1b1c201c16f0265 0x120c4f289cd125a 0x17fc19580270c1e 0x194418a85df071e) (w 0xe4c1d383ab0746 0x132439786e90e46 0x183e39b871d0e66 0x21ae37589e112b1)) (q (w 0x1cdc30784b10989 0xbfa307c73309b6 0x944282895983ca 0x21ac4ed860e9327) (w 0x241c19e84cd06ce 0xc8c28387250e5a 0x14e4002800307c2 0x277c296873b0e52))) (q (q (w 0xcf629b872b01de 0xcac19683910e4d 0x1ca429c87331196 0x1cac4ef852d0e76) (w 0x1cac4ed833d0a6e 0x1c9c19689f290d7 0x1cdc136848104b6 0x14e439984db0dd6)) (q (w 0x107433c833d13be 0x1cec29b872910d6 0x96e39589db0a5a 0x258c1c9803300f9) (w 0x189417884f5044a 0x153431c863b0ba2 0xb6c390892d00ae 0x1cf427381af05a2)))))) (q (q (q (q (q (w 0x1cc43758265137a 0x185c39b800309b6 0x1ccc37587370962 0x14e419189db000a) (w 0x996395852d0e76 0x2662136c16d1129 0x6040bf872112c6 0x23144e04617826e)) (q (w 0x276c39287310c2e 0x19e413686c70192 0x146c12f8265083a 0xcf412d84cd06ce) (w 0xc19187250e56 0x14dc39485390e3a 0x3bc4ef852d0e76 0x13944e040ef8a6a))) (q (q (w 0x1cc439280ef0652 0x259c20540ef8e56 0x96e1ce832d09ea 0x12c412d860f0e4d) (w 0x99626d87330e6e 0x176a19ec0c90255 0x120c18a860d0c86 0x21dc24f839b0a3e)) (q (w 0x188c31b861909ea 0x17cc2fc86470c12 0xe6e19684b10816 0x14842ef85ff0c61) (w 0xe8c13b84cd862a 0x26e427a85470a9a 0x147e25886230c6e 0x13d22edc4b1093d)))) (q (q (q (w 0x102c1cb85f510d2 0xe6e258832d0736 0x194433c8255115d 0x52c0a481450e42) (w 0x17d639886eb026e 0xe322fcc4df13b9 0x3c41cd461786ca 0xdfc1c6873d0e4e)) (q (w 0x1c8c1bc84e50702 0x136c264872f0dd2 0x1cdc39d87290e66 0x113c132801481e3) (w 0x139c26c873d06ca 0x99639286eb041a 0x183c4db88f31389 0x1b1c38f89e105a2))) (q (q (w 0x30406485690cf2 0x191c2f9840d0166 0x994278856b0a3e 0x1c8c483825b0e4e) (w 0x1c94398872f0dd6 0x12c4394871d09b6 0x96e399873b0e6e 0x24b415181810cf1)) (q (w 0x5fc41f42658e3a 0x19e40c0872105ee 0x18f4132854d083a 0x13d431386290ba6) (w 0x11ec23c81370726 0xfd4395825b0e5a 0xca41f083dd07e6 0x1cc439b84b101e2))))) (q (q (q (q (w 0xf4426d85070e4a 0x14d439980ef0a2e 0x1cec29b87290a72 0xe32077c5f90a5a) (w 0xca41d980f186c6 0x12cc2ff89d884b7 0x6400089ad0b02 0x102c207835f07b2)) (q (w 0x18642f485f31082 0x181c30086090c8e 0xd7e1ce832d08da 0xe6e20780bb0cf1) (w 0xf7620788e508d9 0x1caa18ac5df0629 0x10fc42043f5889e 0x18ec30085eb08da))) (q (q (w 0xe7430986150c8e 0x147e10284dc8967 0xbca2efc8710a8d 0xebc1c645f9925a) (w 0xd6a307c32906c6 0x12d400e83d907a6 0x127c25283870816 0x191c30c85e90be6)) (q (w 0xf7430386010c12 0x194200ec32d08da 0x52c0a4872104aa 0xf66064828a86b7) (w 0xd9a25ac5f90e41 0x17a626a84d30096 0xbca2fcc0d30265 0x15d2309c54d10c6)))) (q (q (q (w 0x189e292861588b6 0x21a639586151381 0x112422785750e79 0x1ba4391801d10d7) (w 0x232e39588af8e5e 0x17d41ad81a51201 0x3bc434435b8e62 0x21a61c984fa8beb)) (q (w 0x23ce23e83fb08fd 0x24b24b3c481115d 0xb040fe49999386 0x134c28d804b0416) (w 0x55c30949ad89aa 0x26fa4dbc721125a 0x119435089b705a2 0x12c42ad873d0aea))) (q (q (w 0x14e439980ef0e6e 0x17d439689070e76 0x17a2232c5370a5a 0x259e392872712ce) (w 0x3f438f887b0591 0x103c43c885b0656 0x14021adc0c906b6 0xbdc2a68225095e)) (q (w 0x216e390892d02be 0x15340b582a30cf1 0x94425781e505fe 0xb7c36381af1352) (w 0x17cc42d835b05c6 0x191c2ea863f0b4a 0x182c30086090bb2 0x112428c846d0c0e)))))))) (q (q (q (q (q (q (q (w 0x156c39e8575135a 0xe4c4b383bd0ca2 0x1cc4375846512e2 0x14e438e873301de) (w 0x241c191873b0e52 0x14dc29685f50e5a 0x231c2ba41e58e56 0x3bc232c9dd06b7)) (q (w 0x27022d2c7310e4a 0xd8c1c6837d0aea 0x1c8c435835f0e4e 0x1ca4264872f0dd2) (w 0x1cac399873706d6 0x134c24088ca86bf 0xe4c1d783750e4e 0x1cb4483835f12e2))) (q (q (w 0x1cc40f283290b4a 0x1ccc07785070e4a 0x14b439d85370e52 0x11e44fc843a83cb) (w 0xddc1ba872708fa 0x1cc44ef832904b6 0x1444269852d0e4a 0xd7e077853703ca)) (q (w 0xca22d2c32d1081 0x1c9c1b185f393be 0x18e431d85eb0b4a 0x1474392873110ee) (w 0xdd42f945f586b2 0x241c2fa873712e2 0x1444269835f0e5a 0x3bc392873103ca)))) (q (q (q (w 0x14b439d87290e66 0xbda0f2c5350a6e 0xc4449a435f853a 0x121e0cb84868be7) (w 0xf7a0e6c1910399 0x1264295430f861e 0x9be0ca826e87bf 0x7fa0fec19303f9)) (q (w 0xc341b341ff8326 0x72e0c881ca86cf 0xda2100c1930401 0x125c2764369861a) (w 0x13c624b84f089db 0x9ea263c495098d 0xbbc4b1427b832a 0x17d60cb894a8a57))) (q (q (w 0x1222303c1971299 0x12442904489832e 0xd8618283608a43 0x98a0f5c18b03d5) (w 0x6240dc4263831a 0xf6e18383da8373 0xcba0ddc1890375 0x63c241432f8606)) (q (w 0x182649489568907 0x722bfc4910afd 0x1604000401d882e 0x160e2c180008b03) (w 0x22bdc57b0001 0x169c0ce40018afa 0x15f6322859c833b 0x16522cbc63b0b2d))))) (q (q (q (q (w 0x17642cc45958c52 0x1676321860c8b33 0x15ea2d3c6430b61 0x18842c7457b8c6a) (w 0x631080008b1f 0x16022d8c5ff0bc5 0x17fc18a45818bfe 0x16462e58590862b)) (q (w 0x16fa2d7c5cb0b5d 0x172c2c145bf8b96 0x6460c880148b07 0x520d1c1a30029) (w 0x64c00a4197832e 0x6560ca80148327 0x520d0c1a10029 0x1b1400a45cb8dee))) (q (q (w 0x178e38480148bb3 0x522ffc7130029 0x1a7c00a460d8e1e 0x18a638b80148c43) (w 0x5231ac70b0029 0x1c0d740158c9e 0x3600681ae800f 0x6ba008c011035d)) (q (w 0xc2424141af8df2 0xc442fa44838916 0x17d618886068917 0x65a244c3110911) (w 0xc042e541978622 0x6be3d381ae8b97 0x178a2ecc6d10bb1 0x1edc2ff45e38f56)))) (q (q (q (w 0x181e3d9860c8bff 0x18a2306c6ab0c41 0x1ebc31a46218f76 0x5632d80148c53) (w 0x11922bfc18d0afd 0x3bc39887250a26 0x1594395446583ca 0x119623286358e6a)) (q (w 0x141231cc5650e69 0x13bc10981a5098e 0xa46148827a8c77 0x190e00680070329) (w 0x1916164820b03fd 0x16f2323c58909f1 0x1724145464f8b02 0x1a7e082833c8cb7))) (q (q (w 0x13ba362c4e912e1 0x13be27f85050426 0x185410ac21509d9 0x1bae013813289db) (w 0x11f237bc10f0261 0x1be623083c102f6 0x1532384c0df0265 0x1c3e17b870b90c6)) (q (w 0x140c27f8225095e 0x4400388fe8e27 0x1408e4717801a 0x1eae08289a28f4f) (w 0x1caa42dc5d705e5 0x1194431c7390ac2 0xc47d838e90d7 0x232e1c6836910f7)))))) (q (q (q (q (q (w 0x4ca47fc4db09e9 0x216c2fd49298166 0x252e0f08958926b 0x151417f822509f5) (w 0x188c31b854d052e 0x15d22a2c6370a8e 0x3f419e4215842a 0xbdc2c484fa929b)) (q (w 0x15d414183de8b13 0x52c172872092af 0x259e1bb84d292c7 0x1ccc4b88393115d) (w 0x1cc424084850a2a 0x22be0f280ef0e76 0x263a38bc7310e2d 0x83c38b49a982ae))) (q (q (w 0x12f42938716935b 0x7cc4b884ff128e 0x134c26a837506ee 0x3bc39887250bd2) (w 0x26e6472840a936f 0x954257892d0a99 0x262e1fd898a937b 0x258e09f89630d41)) (q (w 0x26fe1a6834909fd 0x270628183510a01 0x14824e1c48509a5 0x27362a3854d04ee) (w 0xe1c02180190b05 0x23c1ed85f113b3 0x1c5a047c40b081e 0xbfa4edc2df049e)))) (q (q (q (w 0x10c1b049df84aa 0xdcc28f4361870e 0x147e25884f509f6 0xbcc4f5c8bb08dd) (w 0x102c284887693df 0xd844ec85e693e7 0x1426284840c8bcf 0x276616482d903fd)) (q (w 0x13524fcc0c912a1 0x130c4d649fb8a22 0x251c45589c10a4e 0xe4c1ce873709be) (w 0x27f626184fe935b 0x7439949ff92e2 0x26b42f485350902 0x1cbc39284df13c2))) (q (q (w 0x1cac1c286e90e46 0x21c44e649ad863a 0x158421e83d308da 0x278423643d38ab6) (w 0xf4c20588d70c06 0x127c241859d0c5e 0x1ccc19684b10966 0x26b439b839d0a6a)) (q (w 0x1ce42b4871f03ca 0x1cd42ad873d0ac2 0x26da1e9c72b0aca 0x1cec1c289ad115e) (w 0x15a438f89070e52 0x156c39e85610e72 0x12ce39585650e6a 0x180c1c3843f08d9))))) (q (q (q (q (w 0x102c2fb88d70bda 0x158429a87388c5f 0xcb439948af8e56 0x1cdc1ce862f115e) (w 0x1cec1e983d10966 0xf4e39589070e52 0xc7418f82db08cd 0x15a438f846b03ca)) (q (w 0x156c39e85610e72 0xf4c39585650e6a 0x270c1bb85e88967 0x18dc4de48af890a) (w 0x237445585030ca2 0x18bc2058393073e 0x14e44578733065a 0x1ce41c2872509be))) (q (q (w 0x1cd42ad873d0ac2 0x1cca457c72b0aca 0x26de19689ad8a6a 0x22bc39b839d0c5e) (w 0x1ca439d84b307a2 0x1cac2b08739120e 0x9f413743d387a6 0x2732259c2c904df)) (q (w 0x187c319883d0626 0x8140e882770b0a 0x218427d88770a9a 0x13143028603120a) (w 0x22aa0e8c4b108da 0x21ca102c34f06a6 0x21844e642778546 0x147c18a86250c62)))) (q (q (q (w 0x12c40e8844d0896 0x147e43282f2898b 0x1cac2b085370e71 0x260423e43d387a6) (w 0x104c219839a8c3f 0x1896196840a8737 0x304399832d081d 0x18be29c871d0a6a)) (q (w 0x17ca41ec205117d 0x22ac2f484bb8976 0x20f431c45e989be 0x1cb443184650e56) (w 0x24b2457c9dd07a6 0x18b42eb82f70a72 0x1c84423883f02a6 0x14dc39448478ca2))) (q (q (w 0x1ccc48b8846937b 0xc741c983c70a6a 0x262423186a1063e 0x6e2423c73708ca) (w 0x16bc11a80c1017e 0x184417b840f0946 0x120c2eb88dd1092 0x15344f286410c6e)) (q (w 0x1ccc258814f054a 0x245c39040bf8e6e 0x14d4399832d017e 0x109c21987290cf2) (w 0x1c7c423847f0826 0x141c39d85690aca 0x118c350831f063a 0x218c23289890e56))))))) (q (q (q (q (q (q (w 0x22bc4ee83d30e5a 0x3ec04b80b08373 0x107405f409781f2 0x149c16c8716817f) (w 0x1cd445589470986 0x1cac2b485650e3e 0x218c23283c513ba 0x1c82293c3d30e5a)) (q (w 0x5cc3508679017e 0xcb44fb816702da 0x1cec26485350e66 0x194429381b90a0e) (w 0x1cb44318465078e 0x159439a847907a6 0x26f41e9872d0e56 0x250427c40bf90c6))) (q (q (w 0x174c43089050a96 0xe8415282f70ba2 0x5cc3288721107e 0x278a2d7c13702e2) (w 0x18dc328854d0306 0xcb41cd88dd00be 0x104c2d786c70962 0x27740dc85270e6e)) (q (w 0x19e421387290e76 0x218c23280bf0866 0x218c4d683d30e5a 0xe6e26f8712817f) (w 0xbdc2e688dd0c5d 0x218c20e839b0a56 0x159439a8477026e 0x5c44ee80bf0e56)))) (q (q (q (w 0x1cec0b98721054a 0x1cb40dc816d0cf2 0xe6e43189bd07a6 0xe6c36389c90371) (w 0x103a293c3d30e5a 0x268c2d088d7136e 0x149c33c841d0176 0x6e409b88630e76)) (q (w 0x1a841cd86c7020a 0x1cb405f872b08c6 0x218c4de89dd07a6 0x6e60b18130817f) (w 0xe6e21b842f0651 0x95a1e9c4e109fd 0xc7c435442f8412 0x149e4c088aa886f))) (q (q (w 0x14ae17382e90e2d 0x16be22882e90d41 0xf4a317c3930a09 0x22ec23943d39302) (w 0x2fc29688628e2f 0x83610681fc817f 0x1cd619484e512ad 0x137c102898b0871)) (q (w 0x211e438846e8873 0x21ae17f824b13b5 0x21aa438c31f08cd 0x21ae14b892d02fa) (w 0x25b2457c34d071d 0x258c363491786ee 0x24b609b80b30266 0x13fa42ec36310b9))))) (q (q (q (q (w 0xebc497496386f2 0x8144c58328875f 0x217c305492f89be 0x210e1a5884292db) (w 0x13ba31dc3790c75 0x18ec4b8496392c6 0x268e13582c88c77 0x13be1c7834d09dd)) (q (w 0x15d4269837712f1 0x79407785130a2e 0x19e2077c7310e4a 0x145e38e82a310d6) (w 0xe3c496832b081d 0x18fc46e88b908de 0x194428b854d0c6e 0x2fc39383930756))) (q (q (w 0x14dc48387290a72 0x14d439987370962 0x1532435c52d0e76 0x180c43085671332) (w 0x12c443581d108da 0x141c374872f0e6e 0x241c29a87330a72 0x15ac296873b0a6e)) (q (w 0x3bc4df895c83a3 0xb4425a486b89be 0x7444358634896b 0x218c4ee80bf0e4e) (w 0xc5431841d18e5a 0x21ae31584728c6b 0x222a496c41708e5 0x222e20784730656)))) (q (q (q (w 0x1cf219dc33b071d 0xfd60e8872d07ea 0x134c26a836503f9 0x16be26f85af13c2) (w 0x255a2efc5df08e5 0x22aa39ec32309d2 0x14ac0f284c3076a 0x11242d789470a2a)) (q (w 0x27920f2c4510d42 0x194424185171122 0x1bfc1c983ab0b3a 0x1ccc39d833f098a) (w 0x14e429a852d01de 0x1cbc26481e50e6e 0x2fc39386e90e46 0xfd443185070ad6))) (q (q (w 0x744395844b089a 0x3be39586390e5a 0x3bc29b852d120d 0xe3a077c8630e5a) (w 0x18ac27d41d1866a 0xcfe1d5899103cb 0x13ea1ebc3d70819 0x36409743f58962)) (q (w 0x10dc1d9897e898b 0x1c9439880bf0e4e 0x304146451588ca 0x14ae46387348a2f) (w 0x218a2cec8af0a4d 0x12d228ac0ef0a2a 0x1b1c34f859f0b9a 0x12d638e86a10e56)))))) (q (q (q (q (q (w 0x1c8441f841d0e1d 0x5b40b981710cf2 0x14d439984b1096a 0x14e4296873b04ca) (w 0xcc439485690e3e 0x1cdc43184650e56 0x11e4231847f026e 0x1cc421b83b30a2a)) (q (w 0x3bc05f87270e4a 0x218c232859d13ba 0x1c9439884370766 0x277407780bf0e4e) (w 0x231a05fc72b0c72 0x3be23f847d0862 0x25da132c5510ae9 0xb6c3514331875a))) (q (q (w 0x10de22784510eba 0x1bba232c5650ea9 0x11644c744b5821a 0x1546152875a8a2b) (w 0x64a2cec1f70591 0x43c25a45af808e 0x18ae0fd82c8896b 0x27ba31cc06f0e8d)) (q (w 0x1d52328c423054a 0x17f422346798ab2 0x1174194444788e2 0x9f416445fd88c2) (w 0x4400686ee8d43 0x87a363c0070ea2 0x33409a46e98492 0xc3e1f9830e8e3f)))) (q (q (q (w 0x1c964aa81cb0445 0x4c2393c0290445 0x1502395c11102ce 0xda2243c4870a36) (w 0x45c377472d86ea 0xde41b3472f8232 0x2732398c4d909aa 0x1d4436346358c6a)) (q (w 0x1cce1dd847c8d8f 0x1cd612782b105fd 0x1cde3a585690e7d 0x1c3e11684b10e1d) (w 0x1cee2a6887f0945 0x76c0e548638962 0x22460b782fe90ff 0x1b1a0e0c1c10439))) (q (q (w 0x140a483c2cd0596 0xac4363495d841e 0xfdc1ef4979855a 0x157429043df8a26) (w 0x9d42de863104c6 0xe1c1b684f487ef 0x188c30c85ef072e 0x55434e436d9092)) (q (w 0x69411e8900872f 0x234e46982f68a27 0xe3a4c8c09d0329 0x12ca396c3910e5a) (w 0x64411144b383ea 0xc341c849998326 0xa74469430b8616 0x37c06d870291a7))))) (q (q (q (q (w 0x26de0ae8688935b 0x8ac40183bd0cc5 0x83426949bd845a 0x36c097420d89b2) (w 0xa3c0f4897c9387 0xe4c30b49c98436 0x6762d3819c93b7 0xd7a2d3c22d11a5)) (q (w 0x16dc10d435f845a 0x1734466828893bb 0x278e030866293c3 0x2796001800b01c5) (w 0x13ba4fbc1b70ffd 0x34438144ef876a 0xcc40774a01819a 0x280e1a688fa8663))) (q (q (w 0x136026804f1231 0x1362027c4bf09fd 0x19aa48cc4d506f2 0x1932502c7cd00c2) (w 0x1972503c06100de 0x282650386d300ba 0x1f4c505c55b0f85 0x283e1d084fa941b)) (q (w 0x284641a855b0fe5 0x10324fbc9f70e99 0x52432b4a138192 0x1fa250ac7850d9a) (w 0x1d7250bc8090ab6 0x286e3a58a198ab6 0x28763f7855b104d 0x287e3ca855b0f05)))) (q (q (q (w 0xcb42d285870bd5 0x1dfc03786cc8b0f 0x3400385fe8bd7 0x8e40034a21902a) (w 0x1c3784a23847e 0x872512c76d001a 0x3400381930322 0x445124a27835e)) (q (w 0x289e0088a26944b 0x1b6c003800d0bb1 0x1bd2514c6db0022 0x7d40038a2b8022) (w 0x28aa516c78903da 0x28ae3c48007001a 0x28be06681170269 0x28c608b81190de9))) (q (q (w 0x28ce3c5832d0f01 0x87251ac5350a6e 0x135251bc1dd03ae 0xeac3e644e789ce) (w 0x11443604a39873e 0x45c3834a3b889e 0x4ca51ec76b0232 0xeac4394a3f82da)) (q (w 0x290e03087649483 0x1a92520c15b1481 0x1402522c76b08a2 0x4344e14a4789be) (w 0x292603086529387 0x28ec35884590ff1 0x198403087c29477 0x29360df82209497))))))))) (q (q (q (q (q (q (q (q (w 0x1cc2527c1c90445 0x7dc26c4a5183ee 0x295601285dc94a7 0x11a252bc535090d) (w 0x114a52cc31d063e 0x29644c444539476 0x296e15982fe9477 0xf061e083c70651)) (q (w 0x140252ec0250441 0xe742384a5f83ba 0x1b9c2ad86d694c3 0x13de25884f694c7) (w 0x158436b4a65845a 0xa0c4a34a678dc6 0x1b2c2b486d68507 0x1b5c2b286de94d3))) (q (q (w 0x29b62b186e294d7 0x217a1e4c3c90651 0xeec1c64a6f844a 0x29ce11c821e94e3) (w 0x29d63bb841d0cf9 0x29de3ad841d0cf5 0x29e620b841d0d15 0x29e434c8419100d)) (q (w 0x1f5c211868694f3 0x201253cca790fca 0x87a53dc6970832 0x7e410f41ef83de) (w 0xc744d788be94fb 0xee41e58a0894ff 0x2a0629a86e29413 0x2a0e0f081db0441)))) (q (q (q (w 0x2112277c31d09dd 0x1bea422c31d06d2 0x1b62542c1910616 0x226644c864d02be) (w 0x1b1a022c04500ad 0x11ca125c24b049e 0x55c45e4a87873a 0x33406886ee9513)) (q (w 0x122e249848a9517 0x12222fac4930be9 0xaa44bc44898926 0x226644c8a148553) (w 0x245a39ac17d0e69 0x34c5454917861a 0x190e008864292f3 0x13a1fbc50b07ed))) (q (q (w 0x3444da404f876a 0x1eae09c87aa876b 0x14524bfc34f12fd 0xc5c2f4451582ae) (w 0x135402583668bd3 0x6bc3214a1589a6 0x144e0d585128c87 0x17a2259c00b0965)) (q (w 0x57432845e9863a 0x28963b68a248ca3 0x21fa3d3c0030f4d 0x19c2253c029094e) (w 0x128a43fc7d3073e 0xdd41b34a8b865a 0x125424b8500951b 0x1f4c1968826951f))))) (q (q (q (q (w 0x1cb442288fa9523 0x2a5602585789527 0x11f254bc1510d4d 0x12c441d4a99922e) (w 0x34c0974a9b904e 0x134c02581fc953b 0xe843e241fd89aa 0x24642784a9f8cc6)) (q (w 0x12c441b44f189aa 0x444cc4aa19046 0x6bc5118aa3801a 0x1882511c239047e) (w 0x2064003800d0022 0xc1b28578954b 0x2a9e123894286cb 0x46a453c1ed114d))) (q (q (w 0xe0c02b4aa98136 0x3400881968707 0x642555c493000e 0xe843e741918022) (w 0x29dc3a44aad8cda 0x15262588548955f 0x2ac608080ff0b05 0x13520e1c1c30529)) (q (w 0x1b7a109c4f10426 0x8fc0e044f18ab2 0x1b7e19686d28383 0x702047c32d011d) (w 0x60417f41c183ee 0x107406089269567 0x28dc5554ab58546 0x4433b4ab784fe)))) (q (q (q (w 0x1a3c003868f001a 0x3400386288d1f 0x64a55cc80d0022 0x1bea55dc011000e) (w 0x1f1c008800d000e 0x1f240db87468f8f 0x1bee03086fa957b 0x2892081c1030d61)) (q (w 0x2afe51082d10ac6 0x2b0617182df0a5a 0x155427f847508cd 0xc9c24a849711aa) (w 0x2b040088499064a 0xc9e16f82e505c6 0x119e2b385631055 0x119c3b8855f0ee9))) (q (q (w 0x14b452382d108cf 0xc9e19382510982 0x40a23aca430ca9 0x4455f41038212) (w 0xacc157849709d6 0x1402157c52d064e 0xc9c2a982af05f6 0x19b403087ce855f)) (q (w 0x32405c86868567 0xc9e0db85c485f7 0x3400880070e0d 0x5540a886488aa7) (w 0x41c084869c8b8b 0x19ec05d8748820f 0x3400a42fb85f6 0x154e3fe85528ee3)))))) (q (q (q (q (q (w 0x3400880070bc5 0x44510480b9016 0x290e02e86d69443 0x2afe3ad81b71049) (w 0x1412521ca430cc1 0x3241464ac1877a 0x8b44a28a649587 0x2b160fb8954928b)) (q (w 0x1f12273c1f309cd 0x8b417a49e393c6 0x2b260688134958f 0xa3a565c0c111a5) (w 0x15a43f4426184c2 0x16fe2df8632959b 0x20fe4b2883f0f1d 0x1fc03d81df04b1))) (q (q (w 0xa744a7835e83bf 0x22c60b688b084b3 0x2fa4a7c5690fa9 0x5cc0984965843e) (w 0x197c02e86d4959f 0x22da569c72915a3 0x1f5256ac131021e 0x1040f54ad78ac2)) (q (w 0x10841cc4ad98436 0xa8414d85848733 0x6e608881b88537 0x11c2150c37309b9) (w 0x4444914373889e 0x90c11e85a889bb 0x16164df838e847b 0x1384491c36309ad)))) (q (q (q (w 0x2b6e112821e937f 0xf0256ec3bb08fd 0x26bc23f847b08ba 0x197c3578adf8df2) (w 0x52c0a3813d0fae 0x1a1c3ce87db026e 0x120449c4ae18286 0x2b96014872c95c7)) (q (w 0x2b9e11187250006 0x4b2507c237141d 0x16a2096c0cd021a 0xb7417f82e10562) (w 0x8e42d44ae982ee 0x2ba657482dd047e 0x16e21b9c3ab06e5 0x31c2bb4aeb8a5a))) (q (q (w 0x2bb61d689ae818f 0x1d9a577c4bd148d 0xafc095494f929e 0x225456a4af18b3e) (w 0x4ca579c161025a 0x10b41e04af582ce 0x21ca57bc47b08fa 0xe4c47f4af9873a)) (q (w 0x104c28e84790aea 0x2bee03787c091ff 0x140c48183810651 0x246e430891a9207) (w 0x11fa063c0c3018d 0x117423083b312ee 0x11fc230897695fb 0x14a41d7446188fa))))) (q (q (q (q (w 0x1a4031858095ff 0x2c0e17286ae9603 0x11f2582c4df0a05 0x1b52583c1710796) (w 0x60c3994b0985f6 0x240e1fd89029617 0x11ea586c0610cbd 0x2c343e04b0f918e)) (q (w 0x17e609b85f8961b 0x16a21e4c3c30791 0x1f52588c253049a 0x130c1944b1388a2) (w 0x2c564bb847a8987 0x2bda58bc3c7118d 0x156441d4af782fe 0x15643f84b19905a))) (q (q (w 0xa7c1794b1b8ab6 0x20ec2ad87f6963b 0x156c2ab87f4963f 0x1fe42b088388aaf) (w 0x193c1314b218aae 0x20ec22787f68c9f 0x19e633c875c9647 0x20b2592c56d134d)) (q (w 0x8ac49d4b278ab2 0x19824f5c9eb1277 0x2452594c6710ab6 0x166c08549158476) (w 0x1bc3e9410b8af6 0x2cae2ac88008b37 0x1042017c02f00e9 0x2fa03ac303060e)))) (q (q (q (w 0x88405f4b2d83ee 0x634048864e965f 0x2cc602e86608c9f 0x170e06485c30679) (w 0x2fa46cc43d11b1 0xcb44994b3380de 0x2cde4a980be966b 0x19aa59cc05d0ce1)) (q (w 0x28e651c865d073a 0x254259dc06f0fa1 0x1fe259ec29d0182 0x20be58d882f0aca) (w 0x1b2258dc0550651 0x154433d46398c72 0x25a433f45519256 0x30433a492b9256))) (q (q (w 0x1a6a4b4c40505f6 0x195a59fc6890ab6 0x3455d496f92de 0x157c3fa4abb835e) (w 0x17432b47f18fe2 0x248e27289229683 0x268634f84511341 0x2d0e008800d0235)) (q (w 0x20ae2b085651055 0x1fc25a2c5610f21 0xb542a947f19056 0x156c3f3482b85b2) (w 0x1bfa5a4c7d5168f 0x2d360318b4b818e 0x1f8a5a7c5650fbd 0x2d143c14b518ac2))))))) (q (q (q (q (q (q (w 0x2d4e1de8712968b 0x2ae25aac2750c9d 0x15944004ab98aca 0x288640a8a209003) (w 0x15843f94b578abe 0x15843e74b599062 0x15943e547cf8f86 0x15943c647cb8f86)) (q (w 0xa7c3294b5b8f06 0x22ec49d4b5d8cde 0xbcc1158b5c96bf 0x1bc3704b6185ea) (w 0x2d962af883096c7 0x2c25b3c55f1051 0x198204cc0990802 0xf325b4c671089e))) (q (q (w 0x22ec44643cd86fa 0x2d0c1644b6b94c2 0x11542f04b439576 0x15943d64b6d88ae) (w 0x15743fc4b6f8f3e 0x1daa460c8c10ad2 0x1ab25b8c7e90ad2 0x15a43304b7380c2)) (q (w 0x105c14f89ee96eb 0x25604a857e96ef 0x2de63af85690f05 0x292a5bdcb730c95) (w 0x12342a34b7d8ad2 0x3243a5448d8922 0x79423844918faa 0x151e22088d883cb)))) (q (q (q (w 0xe6c1d8805500f5 0x236616a8b428763 0x151e4e7854708dd 0x1af24e7c3bd1609) (w 0x2b5c3f14b7f88a2 0xc002811a9703 0x2e1616a800c9707 0x1dc25a1c6431685)) (q (w 0x1fb23b8c0070022 0x1bc25c3c76d0ad2 0x230a5c4c7030ad2 0x42439f4b8b8ab6) (w 0xe601c807a971b 0x4c004800f1711 0x2e462b487f8971f 0x1c1a5c9c5690fed))) (q (q (w 0x192a5cac1150226 0x1b9a5cbc15702be 0x33c2ec44f189e2 0x23dc46e808e9733) (w 0x2a2e0db8a8a811f 0x2e6e41a85591051 0x2e7614f84170a99 0x1d2a4cfc99f1051)) (q (w 0x2d3c3ea4b9f88ca 0x2e8616985a8969f 0x2e8e3a3829f0fa1 0x2e96363829f1549) (w 0x3400380110c19 0x2ea62ad87ec974f 0xb9c512471b8e36 0x43c4e242e985d2))))) (q (q (q (q (w 0x2eae0ab86ac938b 0xc44007830d0419 0x2ebe2ad8808975b 0x1a9a400c8010fd1) (w 0x11443534bb1827e 0x2ed608a86f49767 0x2ede0f082091575 0x2ee617182df1555)) (q (w 0x5243254bbb84a2 0x2d8c3e64bbd827e 0x20b42b287f696c7 0x207c2b287ee905b) (w 0x5f60be89de977f 0xe5e5de83970c99 0x1b9a4efcb750ca9 0x2ef63388b7580be))) (q (q (w 0x26825e0c13b0d65 0x17459449a1827e 0x15842b487749787 0x52c0a2867e8eeb) (w 0x1a242b4867c978b 0x1da42b187f4978f 0x57433a4bc98eea 0x158434b4bcb8296)) (q (w 0x10642a34bcd8d12 0x1c38140bb8176 0x1fba2a3c011001a 0x1a4a5e7c76f0ad2) (w 0x19ca5e8c6890aca 0x1a725e9c145027e 0x2f4e5e9867502a2 0x1f425eac32d1041)))) (q (q (q (w 0x1b2a5ebc6850846 0x1fb42a34a6d94da 0x2f6621187768a8f 0x197a5edc16f13ad) (w 0x1dc25eec68702b6 0x15a451247718cca 0x56c3254bdf8a8e 0x2e9a2e2c5c50ce6)) (q (w 0x19f25f0c68f02a2 0x10643f34bd997b2 0x1bc3e14be38d36 0x2f942ad859a97cb) (w 0x2f5c1ce88588b37 0x2166235846f08e2 0x2f9634a81510d75 0x2f8434781510d69))) (q (q (w 0x2f8616e8a208d1f 0x2f220fec4df03f9 0x14e45904be78a72 0x2fae5f382d117d3) (w 0x2fb63b1855d0f7d 0x151a5f7c5690f85 0x1c0c84ab99572 0x1d920c8c00d035e)) (q (w 0x26743b94bef97de 0x2fc62b18766933b 0x2482522ca450ed1 0x2fc6143853f17e2) (w 0x2fce29c853f1701 0x13ea4adc03712b5 0x2fd625883ab045e 0x29b2117c22f067d)))))) (q (q (q (q (q (w 0x1564349433f8a72 0x29b635a8ba68ab3 0x15e25d3c1650ded 0x15a43584bf78092) (w 0x85e10b838297f3 0x20fa04cc2850131 0xa1c4b442858432 0x20fe16d82e88707)) (q (w 0x1bda4b4c1610259 0xc941e946f782c6 0x29fe18b8a7e87a7 0xa82480ca8f1201) (w 0x5d456f42a1891e 0x12362468634891f 0xf4a31ac173130d 0xc8453f43d38632))) (q (q (w 0x13b629284ec8643 0x64a481ca8f1205 0x19da06cc0dd01b2 0x1fda4c3c60d02a2) (w 0x192a53fc7f309ee 0x7fa56fc66108a2 0x2df423a4bfb8412 0x1b7e36f86dc88eb)) (q (w 0x2df623f88f30875 0x1d9a1e7c985079e 0x15842a34bfd94ea 0x30060a0864a97ff) (w 0x1b024d9c9b30ce9 0x2a92601c6e70272 0x3002602c2cd0596 0x187a600c9b30272)))) (q (q (q (w 0x1fba603c47b085a 0xf5e20783d7065a 0x2c84604c2d11791 0x2ffe5ff8a209817) (w 0x2fa03ac0750f35 0x105c3b54c0d847e 0x107434847678ece 0x2f0436c4c0f8fba)) (q (w 0xc525e0c3970cc6 0x105c3f343a98752 0x4e43594c119012 0xe961d283a89827) (w 0x20220f7c23903dd 0x53432643a99656 0x26ce60089b30d3a 0x20cc3f084171005))) (q (q (w 0x30063b387769657 0x1fda60ac23f05fd 0x7b455d4c1788a2 0x306e152870e9833) (w 0x30765e28bcb0d99 0x131260fc15b0cad 0x57433b44c5822e 0x4dc09881191462)) (q (w 0x4dc60e84c5183a 0x1d7c0ae867c898b 0x308e0b485aa9843 0x2e12612c56d131d) (w 0xc2c4cc4b8585b2 0x30a62fc84c4984f 0x2ed2615c5391689 0x1b3409f86a70226))))) (q (q (q (q (w 0x2fac6154bb59462 0x1fbc2b088229857 0x2f34152870f185b 0x30be61580bf0a72) (w 0x30bc29c84231799 0x30744dd8672985f 0x30bc09b815702ba 0x2992617cc2b17d6)) (q (w 0x218448288771282 0x263c2e885d30892 0x2fc616822d05ea 0x21de6158be90a72) (w 0x17cc02484d90fe1 0x2fca4a0c539008e 0x1a7243bc877082e 0x30bc5f48a9d05b6))) (q (q (w 0x21dc0a58157026e 0x45434e4a659856 0x34c5cc4a9d8232 0x45c088860c9733) (w 0x1a7408985d88c1b 0x52c5328a9d0c1a 0x21de615887702ae 0x21de43b853916b1)) (q (w 0x13ea4eec9dd05e9 0x276c44b486b90d6 0x29960378bee93b7 0x19fa54ec41717e1) (w 0x21dc5f34b59983e 0x34c0a8867e90ef 0x4dc08781330d4e 0x2ec65d886cc97e3)))) (q (q (q (w 0x19de04d8b990ced 0x1f54357845114c1 0x6f424b8b849733 0x2e160fa85dd09aa) (w 0xb2413485f30fe2 0x14e43c84bf383ea 0x2fba60fc75f0ac6 0x29f24edc39d13b6)) (q (w 0x181448284fb044a 0x2f3c25889db08e6 0x2fa45f98a9d112e 0xb224edc94110ee) (w 0x17fa53ec1f704ce 0x2a7638185610a72 0x29f45f9c5390fe1 0x276c43b8a9d17ce))) (q (q (w 0x2ece5d987829857 0x440de8a370529 0x135416a82d9092e 0x14e42f987f103ee) (w 0x2f9c0dec09b0142 0x2fa44ed8c2b153a 0x52c34e49db90ee 0xb6c51bcbb102ae)) (q (w 0x1b4a262c4c50bf2 0x1b7254ec77f0296 0x19ca5d8c78b0296 0x2fc4087815702ba) (w 0x26c09945f98bf2 0x44c0a585d897e3 0x2f9a615ca37176a 0x52c19f4be79852)))))))) (q (q (q (q (q (q (q (w 0x2de219fc4c5183e 0x2f9c19f44c58296 0xcfe5f48beb13b6 0x17cc4188b8516cd) (w 0x276e0fa82c904d2 0x1dcc2b185391061 0x2d924edc9db0ac7 0x181c53e88290a72)) (q (w 0x21dc5f489db0ac6 0x6f43034829867e 0x2fa441485631282 0x20da0dec33f10ee) (w 0x6f43fb85610a72 0xcfe5c98776837b 0x158e08b81190c41 0xca2414c44d0bc1))) (q (q (w 0x138c28946c58d8a 0x291c0ed829489c7 0x2f3411280cf0556 0x11440edc651131e) (w 0x99c16a86bd1442 0x7ec0c9841705b6 0x1edc16c893f1242 0x1dd459087f10f22)) (q (w 0x14e42b082870be6 0x2c8214ac1bd17d6 0x2f2413387f103b6 0xa940678bcc83b7) (w 0xf7c20089a70146 0x11244a389570a3a 0x1f542a3841703b6 0x1c0c29f826705aa)))) (q (q (q (w 0x24fc16c84df03f6 0x17cc5e48b210fe2 0x82c0fe40a38f06 0x14e405140cf927e) (w 0x28e0de8beb052a 0x24fa0edca330efd 0x6f43f885f3058a 0x14e45e48b210146)) (q (w 0x57c0ae86488147 0x299c0a58b44837b 0x7ee5f580a313aa 0x1832133c14b1455) (w 0xa565da811902ae 0x1bd40ae86770265 0x2fc42fc8129026e 0x7ec5f580a3026e))) (q (q (w 0x28dc08a8c2a87bf 0x7ec1ef8bc90803 0x29a2051c0a317d6 0x14e405141fb898a) (w 0xf7e20081fa8147 0x2e5c35381550cad 0x88c0ee8c18898b 0x175c17845138442)) (q (w 0x12544b145f98c36 0x7dc12b460d8c76 0x125424b84fe8c77 0x19de11b8588892b) (w 0x2c22213c4270a55 0x13b41d943838706 0x521d6c3b9075a 0x54c32446f58df6))))) (q (q (q (q (w 0x35606a89b48df7 0x192a43bc41d0d09 0x19ca4a0c14f02b2 0x279409a46fb8df6) (w 0x846108805692c7 0xbfa421c84308f1 0x82431d49db83ae 0x140c26a84ff03c2)) (q (w 0x45c08c86068413 0x28ce0fa87248c77 0x1ece40887b30651 0x250a53ec1191319) (w 0x2852109c1f70426 0x250437d4b0989be 0xae634182b88df7 0x192a495c92b0e81))) (q (q (w 0x1f124a0c147027a 0x52c3c14a9d953a 0x1dfc0af865c96cb 0x2d9436b4b678f8a) (w 0x2e16124865696cb 0x2e4e344814f0d61 0x2ed636b813d0d61 0x1a9c33f81390d99)) (q (w 0x2fa60a1867297cf 0x198a4dbc9b70f05 0x6f60de868b02b2 0x151a5f8cb650fd1) (w 0x25c2126c253049a 0x14021bec37d0702 0x274148438192b2 0x2fa609e8be88523)))) (q (q (q (w 0x30663e1839d0fe5 0x27c260ac2b11829 0x51c32e49f1878e 0x1b62369c77f0da6) (w 0x28dc3c286b3027a 0x168e2d1812a946f 0x1982438c31d10e1 0x55c3584c1f82a6)) (q (w 0x8b41784c298f06 0x6f45ac87849857 0x196e578865a837b 0x2032578cbab0efd) (w 0x154417b4b598aca 0x19d40a7869c9757 0x1e525f3cbe717d2 0x194a5f4c6c1027a))) (q (q (w 0x2932616c667036e 0x1c5514c2f8486 0x45408981969547 0x30c60fa81928227) (w 0x30ce41081b70ead 0x207a5accb590fd9 0x5c423f4c358aca 0x132c27b4c37878e)) (q (w 0x30e62cb85d08997 0x159435c81570f19 0x1a740a9864c9877 0x2b6e56d82f6987b) (w 0x1b92578caf10f89 0x1b2261fc8070296 0x30f2620c74d0296 0xe0c36449419282)))))) (q (q (q (q (q (w 0x124c4c042fb85f6 0x1ac32743838622 0x1e6403786d0987b 0x240e481847e9887) (w 0xe561ca844d08e1 0x30e64468c3901d1 0x242a4aec4eb12b9 0x58c0974c458e2e)) (q (w 0x21c0954c478222 0x17fa043c0b501d2 0x27141da812f021a 0x55c35e815f0cda) (w 0x52c371815d0d2e 0x1bdc2ff40b5826e 0x19b405a80cd01a2 0x57c37186970d7a))) (q (q (w 0x2d60a5815d02ae 0x271606880cd0bfd 0x4dc09881111791 0x1fd408c87749893) (w 0x1a5c3bac9c50262 0x4dc62486bd02a2 0xac41568a20938b 0x312602982ff055b)) (q (w 0x14c624824f17c1 0x256c51040538d7a 0x1af402982e105ba 0x52409f86970cda) (w 0x4dc4e286e3028a 0x2882029c0b50f22 0xb8415680ab13ae 0x3cc01b8be092b7)))) (q (q (q (w 0xb84156895b138b 0x52409f866d0d7a 0x1e4409b812f0dc6 0x27124adc053016a) (w 0x1af41708127055a 0x4dc0a4813f0cda 0x256c02980b50f22 0xab609986e2816b)) (q (w 0x2d60298137016a 0x2d434b81450559 0x20e2029c13700a6 0x18aa05ac5571812) (w 0xecc15942ad8232 0x54c4f8866c8c57 0x118c46386bd0866 0x14c40287b7102a))) (q (q (w 0x20e659080b50f22 0x20143db881515ed 0x1b8a41cc83900a6 0x20e4336814713aa) (w 0x17fa4adc0b50f22 0x256c086810f112a 0x1b8c09b81530d7a 0x1e4441c866d028e)) (q (w 0xb6c5e4410f816a 0x1af441ccb210bff 0x1e440878697029e 0x2b1405f40b5816a) (w 0x1c5e1ce8716821f 0x167c4adc5cd05e5 0x1fd24ebc2a5138b 0x175445c846f08a2))))) (q (q (q (q (w 0x1af434b82a5111a 0x2d4099816302d2 0x3026318852097c3 0xfbc13c83a30999) (w 0x11cc23784b7184a 0x218445c854d0a96 0x223461c85d10baa 0x1dd213cc22d054a)) (q (w 0x2cc13c869702d2 0x2d43da881317c2 0x1a5a13cc8370e72 0x105c21187e301aa) (w 0x109a13cc83704f2 0x10943db88150852 0x14842df826287df 0x30e4139808b084b))) (q (q (w 0x1d640608b3d081a 0x24d441185690a7a 0x2d4152870f134e 0x10b43f188370d2e) (w 0x15ac20989730856 0xc8c497883107c2 0x22e3fa87b7102a 0x104c4c7883916fd)) (q (w 0x14e02987f5045a 0x14c402808b0429 0xff41fd832309e6 0x20c44a387f080a7) (w 0x14e1fd83fd00a6 0x2884045caef0be5 0xef416a82d9142a 0x20c426f8b050786)))) (q (q (q (w 0x894115822d0cda 0x8565e487f11642 0x1ce21fdc2db0d79 0xb440fb879100a6) (w 0x20541a783291792 0x134c272838d0f6e 0xd3e29785f309b2 0x294447882930559)) (q (w 0x237c4bd42938bea 0x10a629a878a884f 0xefc1e984bd0d89 0x149a1dfc31d0646) (w 0x2e1439043d38986 0x12f61bb83668857 0x130e0ff80031529 0x232a027c04f0c1d))) (q (q (w 0x12e428284e9097e 0x2fa25ccb050a06 0x17d452b44e98446 0x154449544f38a36) (w 0x16fe22f873c8aa3 0x183e0b883c108f9 0x1a5e0b88c37161d 0x1c86231816708f5)) (q (w 0x2c3a39ec5290aa9 0x14a430a4775917e 0x231c23b85e88c2b 0x18a42968b5688ef) (w 0x340038abb127e 0x2f222f4caab0022 0xda449f8abb05aa 0x15d443d837712ba))))))) (q (q (q (q (q (q (w 0x13042a784fd071a 0x122c2968495097e 0x1fc21bbc5310972 0x14bc29683771156) (w 0x12e64158b7086ef 0x2f2225fc52d0fe1 0x2bfa27ec2d50a5a 0x89445e44998932)) (q (w 0x1994547844902be 0x153e3c488d50ffa 0x19962608a5f0aa9 0xee42a784fd0bd1) (w 0x15c43328393077a 0x24fc23344fd8ae6 0xb64105852d0be6 0x12644a3420b89fa))) (q (q (w 0x82c25f84df110a 0x2852105c52f06ee 0x1f3a1bac4d306ea 0x234a105c20b0a5a) (w 0x10421bbc0b90286 0x31c09544678a1e 0x12f224cc13d00c6 0x2e8c3bf40498092)) (q (w 0x13f62b287ae897b 0x2fa2a7c3bd0a05 0x14e457545719286 0x199623887d68bd3) (w 0x1e46357872b0da9 0xed437b8c23116d 0xed453e88b69057 0x21ee3eb86d5132a)))) (q (q (q (w 0x52c343882b0da9 0x253a415c7d702ba 0x2b3c36a48858596 0x1abc0a887d70272) (w 0xbfc1588687059e 0xb3444285a9049e 0x1e245fc137129e 0x261445f811900ae)) (q (w 0x54409c87d70daa 0xac40f186af0d0e 0x93c52d82ff059e 0x253c16688850b52) (w 0x21ec34341e3826e 0x253c0a78157027a 0x253a43dc1e30f02 0x21ec35788858e56))) (q (q (w 0x22fc57086d4917f 0x1abc41581e30f02 0x78c4a7878110f6 0x4dc4b48ad483c7) (w 0x55435781490daa 0x78c3eb8bdd0cbe 0x2f740a486d5112a 0x78c32f81370fae)) (q (w 0x21ee09b88949057 0x51c3c08ae915a5 0x78c32f887b0daa 0x4ec44a86d490f7) (w 0x197c09b887b0d5e 0x221436a487b83c6 0x1a1c0a681410d5e 0x20ac0f1865f10f6))))) (q (q (q (q (w 0x221647588b690f7 0x53436a86870b56 0x253c16786af0276 0x21ec0f1865f026e) (w 0xc842fe8c0690f7 0x54c0a38790917f 0x20ac43d894f0f02 0x11ba0f1c1e30cbe)) (q (w 0x293405f4791889e 0x21ee16b8ba09057 0x232e3ed879d091d 0x20a495c3571635) (w 0x1f9a041c0550786 0x21842a5856d05b6 0x1f942dc82f70ba2 0xe4c03d80550736))) (q (q (w 0x1f6c3ce847308de 0x232c3eb817503c6 0x253c1678781006e 0xec43e0456d844a) (w 0x175c446806f0b72 0x1f6c3ce856d0c16 0x1e0401b817503c6 0x1ca436a894f059e)) (q (w 0x78c56343b18482 0x24ac03d456d8f02 0x175445c84730726 0x2a407280270ada) (w 0xec407d80f9015a 0x9040ee81e10e52 0x5d40f187db0f3a 0xb3c01b88cb0fae)))) (q (q (q (w 0x3b40f343b1929e 0xd441a481bf0056 0x2b40548329033e 0x3ec14b82f286a3) (w 0x1e742b680bf06a2 0x182c2eb81e30fb6 0xb3c3c0839310ea 0x16e41794351929e)) (q (w 0x175c1a8856d8736 0x14402a88750c16 0xec404080790726 0x5d40f187db0f3a) (w 0x1e0401b88cb0fae 0xd4636a894f059e 0x78c3ed879d0ad9 0x144c05f43b18f02))) (q (q (w 0xec407d81d700de 0x2b43e0860b0bae 0xe4c1e483bd10ea 0x1f8458880830102) (w 0x5d43ed879d06a2 0xdc0d388cb0fae 0x1b544a782cf0f02 0x42c2c188288107)) (q (w 0x11c400d803f0122 0x22e4095828b051a 0x17342ea859f119a 0x108420f839305e6) (w 0x77405987e50102 0x3ec07a8297056a 0x78c3cd86fd0fb2 0x5d408f82bb0e92)))))) (q (q (q (q (q (w 0x1e0401b88cb0fae 0x104c36a894f059e 0xd2401540f58106 0x14402a819f0652) (w 0x3b40ee81d700f2 0x2a4056803702ea 0x79c02a898281db 0xedc57d40fb80f2)) (q (w 0x9407d82410e52 0x1e7407680f901ca 0x1b5401b81750fb6 0x2a405680830826) (w 0x9c1ab40e581ea 0x15407c819f0652 0x1ec0ee81e100a2 0x2b405480e50102))) (q (q (w 0x1e74041841301ea 0x2bcc01b81750fb6 0x2c2028c94f10f6 0x258c0ff405587fe) (w 0x2a60f68a728107 0x2b616582cd0b51 0x2d1a072c22d06ed 0x2f6c05640ed85a2)) (q (w 0x164c5b58070815b 0x1f54039857b08a2 0x4440c380410d5e 0x21b409a81330436) (w 0x173405980bd016e 0x1a1c1af829d11a6 0x11ac0f1879b0dfa 0x2f611682ef0252)))) (q (q (q (w 0x28bc0b483b51109 0x175c2f4888c81eb 0x11445a884710c16 0xeac3ea82ef03c6) (w 0x2bcc35780f50cbe 0x1ca43a481b7017a 0x17244e440bd929e 0x114458140f98b1a)) (q (w 0x78c1b984710fce 0x14b43f240fb8756 0x24142b08bf50fc6 0x197a07dc0fb0c0a) (w 0x1e043ea80fb015a 0x2b6394894f017a 0x98a05ec0ed129d 0x233456c82890336))) (q (q (w 0x8b444685cd10da 0x16241b78b4a81f7 0x2514210841f0b46 0x1f942dc870f0962) (w 0x4142b087e30a5a 0x39434380510d5e 0x1f6405e8781045a 0x6dc0f1879b0dfa)) (q (w 0x1b540318ad10e92 0x1463ea8729015a 0x2312056c0ed0fa9 0x16f407d40bd82da) (w 0x15942c080ed8b6a 0xa7446980b70ac2 0x2d243ea80bd0d0e 0x18402c805b0f82))))) (q (q (q (q (w 0x1e7437e865f15a2 0xaec3ed81e30f36 0x234a05bc781045a 0x3d409986870166) (w 0x1c3a07dc1e302e2 0x104c21a87e50b72 0x1a1c1dd817f08fe 0x1b5403780e50f82)) (q (w 0x1e0411680b701f6 0x253c02887d7015a 0x1ca43a481b703c6 0x1f7429a8b8080a3) (w 0x11c2028c051015b 0x6dc05b410b8756 0x1d245c085350fba 0x2de4a7872905de))) (q (q (w 0x42c16d8b130d5d 0x253c32f80b70fae 0xa5c44685d51172 0x2de0f1872900a2) (w 0x164c16d8b9900e1 0x10400c808d0af6 0x6dc10d828d0512 0x1d243cd86fd015a)) (q (w 0x1734466886d045a 0xa5c44685d51172 0x1cc0f1872900a2 0x664a78129016e) (w 0x14d43ee81b701f5 0x1d2400c87d71702 0x2dc394822d129e 0x10621989f08033)))) (q (q (q (w 0x3b2038caf7118e 0x1f5458085610aca 0x1bf40db828d0186 0x253c15d87490f36) (w 0xa5c44685cd119a 0x1460f1872900a2 0x1443ee85611225 0x663ea80190daa)) (q (w 0x253c00c82d10f01 0x15fc28f40199692 0x1282028c2350462 0x174c42489050996) (w 0x12c402882f70b9a 0x78c046852d0fca 0x2b63ee87df0fc6 0x1442508ae309ed))) (q (q (w 0x174c2588849120a 0x7dc56d891f0b9a 0xa24146808d015a 0x1460f182bb0fba) (w 0x2d3c056c1f715b5 0x78c02888cd0b9a 0x1d243f185350bd2 0x2b5c3c0894f0032)) (q (w 0xaec474821e80a3 0x645a781f70432 0x62028c94f00a2 0x1440d8894f0bba) (w 0xe6c2aa4019969e 0x2de0bc88be80a3 0x13fc11284af10cd 0x246c2e840c38a06)))))))))) (q (q (q (q (w 0x3ee168894e81db 0x1f840bac947169d 0xd6c33241878032 0x15cc28189c10726) (w 0x175445c81870892 0x1e7429685b905e6 0x1e045c087db03c6 0x253c16a823d01f6)) (q (w 0xbca0c3c0190fc2 0x1f942dc850101da 0x61c28e85230ade 0x78c4a782d5047a) (w 0x1e045c080190fc2 0xf2458640ed81f6 0x1e742b780c3075e 0x16e428e87db03c6))) (q (q (w 0x1f8429185250fca 0x3ec3c08b810032 0x27f2061c0ed0e52 0x27fa076c35b078a) (w 0x1f5c23885350726 0x1e74224857301da 0x5d42a187db03c6 0x2e0417985d51172)) (q (w 0x1e040f180190fc2 0x2e04283891f01f6 0x2e042d480c315d6 0xb644a782d501f6) (w 0x1d6200ccb49129e 0x176c3c540c38abe 0x3ee254838e81db 0x5d63ad893d0ea5)))) (q (q (w 0x61e2e686371361 0x17742ce80251321 0x8c61688a1a83af 0x37c06d84b30ddd) (w 0x14d430440db8a6e 0x2a4a06fc1f50966 0x36c06182358a6a 0x4d406f81d70eaa)) (w 0x61c7450e5e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,14362787926),(14,1349335297463611990350640413746811213680492578),(23,370271081356612996638333846223948859146246),(28,7674750846159474008204),(32,123708548259985),(34,918845935957803149),(36,121509860958363),(38,16616688715103144019930474951534026758),(39,616566986052672832369434681538),(40,616567892599432052358900023449),(41,76473487292155195501846575),(42,995394484165582994),(56,9335079445720152088721),(58,188030850195478),(65,4746613740603850056077746822660248),(67,708186330525489717430808944659),(69,76473487400253688770855081),(71,562165413741641321675455296180960576946210),(74,4316911943906366947368),(75,534854176828936409132123234440),(76,134700644655253),(81,9150620989088540336225),(84,106115422871725),(86,96722736381154319414001696),(87,65289853400927223210492040),(90,16241279009),(91,8892357587951122882713),(93,3579078225696647274521),(94,76472970819346635487961241),(95,1425454),(97,62568811067091977283616822),(99,117570471175457090184601610),(103,9335137998015013798062),(106,118208171548817),(108,7158160953350030549130),(111,6899902034917157167243),(112,118209782210714),(114,34154552728566677006180377),(118,886434588447054839993682411584),(119,76473745596118426715701408),(120,129206576603341),(122,7896048724099449626710),(124,1072112596985051201050039861270),(125,127008828424399),(129,85765866643483),(131,711654509138894875),(133,12987016787981905428497),(135,129205167005742),(137,1022419930287661190),(150,720663362091032723),(186,931005871429744064899861381174),(190,1085473625417654417),(195,1020135437826175646525613670425),(200,1026919682631073959),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(206,11031603344631304355874),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(215,107214464712872),(220,102815008792721),(221,10847144907794660253702),(222,1008911879848984609),(224,8671010152272834715817),(225,6789226075724801294471),(227,127005875364010),(229,1035927981128999046),(230,1035927981531652230),(232,114363102470279),(235,71031550081329411241730186),(237,8486466157489234174016),(239,594274090083935937877033230476),(241,14362001441),(242,34155991763780352531103776),(245,10994736881380184383498),(247,129205569708205),(253,864793393640513569),(254,76473450479738993033724076),(255,1053937981860438154),(256,1053944579064422538),(258,1139543212648243401),(260,596758434229898198144056254608),(261,9335174030109896605774),(262,8670987639222433071242),(264,918831641232777354),(265,9298240006267967332527),(266,1089933786348920879),(267,130302598029450),(279,34155991763778151293124625),(280,106115422928950),(282,8966171579797283618950),(293,7121262966551994310710),(294,1085466478122246234),(300,279794095952431733781381193750),(301,71032804631083553853604034),(304,11437247068317056942099),(305,11289920815357093109778),(306,1139547610761887961),(307,58035080944080237218766879),(310,123705729687687),(311,133053122240658),(315,299615645461932312131952443417),(316,5030636797278768260128403947790401),(317,837771247731761298),(321,1139543212648267957),(322,1080969473349263407),(328,102266997989527),(329,8670897558983347134623),(330,58035339139943329654644769),(333,123617129618052973334986786),(336,307042076882487431396084695084),(340,869296444452053046),(342,1058448728715944075),(343,139104932995265),(345,1089984369185931311),(348,614076596982460081380659560600),(372,1139512971581694010),(381,963870386419859479),(389,1695939),(391,119311374639250),(394,14942313105852063088706),(400,1085491218744606873),(403,31435871654542306642878486),(407,12027736546106405347334),(408,626472923923402156603700953248),(409,127007553347785),(413,127007553347719),(414,10551929453568162258970),(415,16644522104),(423,626472924439956026663842168946),(431,96718234826095207838384153),(432,827043686533867342118183862342),(434,1058472370632253579),(435,113263389532298),(436,128656552321162),(438,13245271208861257801798),(442,1062978719844016334),(443,2398324453952576544793),(446,74962293182703810289180872),(448,8892393599154747941024),(449,1085492319867273425),(458,12986944727088460570656),(459,711654512695975969),(460,12987052816778052313120),(461,9187505488733100589209),(466,122407908650548009959440401),(468,138554170409056),(470,626471110756047178741516460226),(471,8892357580805304344770),(473,8412728724089973891266),(474,87421443252359),(475,8412670175645416308881),(479,5132063720829809794315479663788201),(480,8412728724089973784721),(486,8265136755452319170704),(487,5030631860934444735308793803636880),(489,5132046387855612801634709605466281),(491,103371643597287042329468950),(492,11437373169657520209951),(493,12470512453668838203410),(494,29319845722928921377816598),(495,7084261378266736893985),(503,76473487373226592777724018),(506,13577348635934461657136),(507,1819518576525467666),(509,1139543759181987868),(512,58035339135439730027274273),(513,106113543618705),(530,307044495029234019142147137554),(531,12655011433897177579545),(532,133603548512320),(533,8892195431967533416464),(535,7084346957107501006992),(539,6899901992032109551670),(540,76473708761182573084483798),(547,240188176272891670371462545434),(553,138553498763357),(560,75264044999732556069077149),(562,128655075008566),(563,12618090908207934758934),(570,113262181089327),(571,42041744306580179925009874519143760033),(577,194621209395299),(579,5030641767175432444328564204421298),(580,1859799),(581,2040035),(582,62476231120297846563851675032787419202),(583,8412728714190879137937),(584,963870381855465495),(586,16175112400),(588,64639512227615910957281337215088304154),(595,128106460790951),(602,6715331001493094449206),(604,139103254675552),(605,1090003616613032137),(606,9150512907648506642489),(607,2040042),(609,70730646913613844503167147),(610,864776900026572833),(611,1117020816129196200),(614,2515308503280075497729613917339700),(622,106115422740637),(625,9150670557278186627245),(627,1139539913509134509),(628,11409866798),(630,76473524289237686672859340),(631,1135039612953682121),(632,138554169868318),(633,614092012926716688527108096178),(635,13577348635934797389872),(638,15705071707),(644,12618099930801560543254),(650,4612122915974116933661),(651,11437373169657520111641),(656,13724936101522781667380),(659,626470506330048875623198916802),(661,5132063721132041249219137427275970),(674,1020120928945452853645913292880),(675,98967590600794),(676,13872496542763753201720),(679,1085497266461343889),(680,1116998272919207993),(681,1008905284121591904),(683,1982589),(684,128653062021144),(689,9150427321111833264248),(696,129205167063086),(699,14351864145614343323654),(700,1035945575932575878),(701,14647012050793696149510),(702,3416349),(703,4316799350066922192914),(704,14942159955973048975366),(705,15089733908562725388294),(706,1085497266528706761),(707,279805884750272098667825020966),(708,34155991687204313848217632),(709,26599578080273431238426646),(710,3547439),(711,3285257),(712,3350793),(714,3481873),(715,3449113),(716,3547417),(717,138552289910815),(718,1058448728716075162),(719,3383583),(721,16926990787607296603275286),(722,100949475365906288218857546),(723,279794095952418218034696757270),(724,963869287847886934),(725,842261101920067731),(727,873792346357121158),(728,3318087),(731,2629935),(735,9335169527061703041229),(736,2892087),(737,26296202859679909463449626),(738,702645114417979425),(740,3547447),(741,80273610948675),(747,3547457),(748,711649014735487006),(749,13208413754460270772294),(750,129205167055014),(751,36574286156395326617550880),(752,15052993570294320398402),(753,1035908187906162790),(755,454634856302932895936409607748017654521874),(757,927847086958313519),(758,3481935),(759,3514703),(761,16242229475),(762,1859767),(764,197366699720752),(766,8412728729037172129949),(767,16980525213),(771,1080944184179867760),(772,1035927981598785687),(774,623996742093032377856596467912),(775,68917073743775511530954897),(777,4464580488581832179744),(778,1139547610761928917),(779,129206576603275),(782,11142297321521979711530),(783,72846193360509895997669536),(784,1116972981198831736),(786,12618036865563303231567),(787,1139544312227045589),(788,1053922586415644778),(789,4908907692751518090169717151907887),(791,132506721845329),(794,123708011438227),(796,927841589400092719),(797,8855279415932480438384),(801,1026919683100868776),(802,8633918497494601515146),(803,1445717610041311280),(807,282270278373146871828672757766),(808,544988887400325145),(813,1072180897788982561040507330582),(827,34155991687204313848086545),(828,138554170064950),(833,106115020226720),(839,54408008319310178454085665),(843,76472970819351583290286225),(847,86441553801710807428620317),(848,102816485294234),(866,5132063720829625326867595944067266),(867,819754099772031030),(873,7600923336367873310753),(879,8486430102296889712670),(884,132502896590993),(885,109412145684615),(887,819735405792378934),(888,837749804301860922),(890,7600716163088030679087),(891,87421711687819),(892,123708816728209),(893,702645114417717281),(895,14315123807345938333762),(897,80273610948698),(899,1008886590141939808),(900,118208238706823),(901,1445722007819452472),(903,299615645461891771489036132384),(905,596758433233301074223644999712),(907,11843318655411645177888),(909,1135033012259750056),(911,87421510426771),(912,1139534415279677597),(914,1035927981598785670),(915,109413152407687),(917,123707608785053),(918,128656753606794),(919,6899902026121131114550),(920,1058470171071824010),(921,1013430876330262673),(922,106114214731921),(923,12483739702),(925,36573843430029008950460454),(926,9335174025162094452920),(947,8265105217604838694970),(952,810742502202146832),(954,76473450448213247899746464),(968,12987070831177367224352),(978,76472970819351584162988192),(979,102265051635847),(981,10551947485558790660121),(985,1080980472493310064),(995,927840490828922958),(997,15705161806),(999,16242032718),(1016,1982698),(1024,15705309280),(1029,1035926881885814886),(1045,96768365748270),(1046,16644915320),(1047,2064618),(1052,1982621),(1054,9335137998014946812064),(1055,139099496489018),(1056,12322934001327489499206),(1057,564568668109008998161385595074),(1058,128656753631370),(1059,1697910392007360544),(1060,3383655),(1061,2941249),(1062,2629919),(1063,1445673074652561430),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,69518842983037269615321177),(1067,3088695),(1068,871584749913088801011032358944),(1069,238048629948448),(1070,129206509478033),(1071,1950094376537817120),(1072,3449209),(1073,36574175471422335722389542),(1074,1445722008624889912),(1076,1657439569421598768),(1077,34155991763778153507848224),(1078,3383599),(1079,3088671),(1080,123160135016604),(1081,299615645461932312132019552281),(1083,7600743172038122463310),(1084,29319698112917294823981078),(1086,1585381974309830688),(1087,9298086833846011830353),(1088,8855473062466563088465),(1089,3481959),(1091,34156139369264188121284678),(1092,3547423),(1093,871613158451873708387380494358),(1094,11806425149669892284448),(1095,1080949679992873053),(1096,869295894964723857),(1097,10738720915),(1098,87971601784967),(1099,1917114),(1100,1008911880251637793),(1101,106393368057717874364260432),(1102,8965991420966902775942),(1103,932354531118497878),(1104,123708951281809),(1105,123705729663121),(1106,11437526296992653131814),(1107,132503701938349),(1108,123708011438230),(1109,1139543212648366288),(1110,1139543212648317130),(1111,128107064975561),(1112,1013424278857834649),(1113,1085491219751624864),(1114,118208238706841),(1115,963850593868234838),(1116,3514721),(1117,2892097),(1118,3579082725450198679584),(1120,2064570),(1121,1134987379708313724),(1122,76472970819346635487969433),(1123,9335079445721964413122),(1124,9335065899184390094926),(1126,3383607),(1127,1445722008624758840),(1128,1400655221998616608),(1129,19647073926779507122053142),(1130,16980418780),(1131,3449175),(1132,626466575550004471832234934428),(1133,26599578080260235488083990),(1134,3383639),(1135,3088727),(1136,1697905443869343766),(1137,9150593984536427307062),(1138,2892119),(1139,9150593972441799458873),(1141,102815075917963),(1142,194068164771872),(1143,842260551895662682),(1144,102815008735371),(1145,123709354016928),(1146,1062978718233223343),(1147,3383631),(1148,1589814654229102662),(1149,1035945575462789254),(1150,13208413754460270542886),(1151,911200341774156197037389709401),(1152,9150670557827942449320),(1153,72846082662024456953004192),(1154,3481969),(1155,869297544634892342),(1156,2028448957264014187361744988487686),(1157,11806208971939372072977),(1158,7084382987553988771984),(1159,1035877396009836583),(1160,1035927975893524519),(1162,102816082665617),(1163,1026942225639629000),(1164,129207784546474),(1166,16711041110),(1168,7651115062),(1169,1139539912234213546),(1170,114363102060679),(1171,36573843362457421347078166),(1172,10738720791),(1174,12987052816778589241376),(1175,76473450479740094625972418),(1176,13872496542762075086873),(1177,13208332681418425950255),(1178,188570606698528),(1179,129207784136843),(1180,129207784259693),(1181,96718529974000387191210001),(1183,1139543212648317098),(1184,711654512695713825),(1185,129205167063215),(1186,299615645646426766220542205984),(1187,1139544862318485724),(1188,7084261359569871495198),(1189,128106058031264),(1190,10552235715936553009183),(1191,14362820694),(1192,2398328961401299927062),(1193,1433773),(1194,11745444009),(1195,9335169527061367455956),(1196,1049444827861950624),(1197,226503757856800),(1199,1013416029702013078),(1200,1085491220020134095),(1202,11812552750),(1203,1062978719844114637),(1204,87421711753363),(1205,3449191),(1206,1589806406348177440),(1207,927847086018789423),(1208,74962293209726508034818248),(1209,8412728726839155589314),(1210,1013430876397363357),(1211,9187505493132019597506),(1212,716156463526002742),(1213,13872496542762007986201),(1214,102815746965555),(1215,14564319433),(1216,8892357587952331268290),(1218,9150598488137598763160),(1219,47153715432770366409023521),(1220,123709823721632),(1221,139104060383445),(1222,123705729695889),(1223,3579082729848245190688),(1225,1085481872358973600),(1227,12986944727638752886809),(1228,873794544776331398),(1229,819734300642893855),(1230,16107651184),(1231,16108044400),(1232,29319808829440772280672285),(1233,1094477525197996179),(1234,1013430876196315281),(1235,4464634531777360625696),(1236,3579082729848245190685),(1237,29319698144468883111936022),(1238,968361341193633882),(1239,8412728726838417309849),(1241,711654513233231905),(1242,87421443293329),(1243,864774697849143329),(1244,1589819052812550214),(1245,102815075917981),(1246,67707557569739948162424879),(1247,1085496716705767594),(1249,968361891486474387),(1250,157784281120800),(1251,29319698112943136233275424),(1253,16926990841650492131721238),(1254,931043344219167655751412547668),(1255,9335137998013738647697),(1256,111225640025577860218232911),(1257,26599578080272879938953242),(1258,10671570977),(1259,1292599617871151129),(1260,76473192009122789901680778),(1261,869291496448516256),(1262,2398292928205697630240),(1263,12483428368),(1264,1445686270402904102),(1265,1008919575893114927),(1266,963870386017198219),(1267,76472970819346635488239769),(1268,132506252337354),(1269,2454411750218014255928607238258705),(1270,3514711),(1271,3579082729848245256224),(1273,7627032798534148582955071864234054),(1274,68009973379528992457113734),(1275,8486511180284925698087),(1276,26296534905579585849786399),(1277,1103515515208163498),(1280,716156463526002778),(1281,1049465171377447046),(1282,1080977169931173935),(1283,86871082917935),(1284,1085491219281461295),(1285,13825450062),(1286,16913121358),(1287,13577312602188029632529),(1288,16913399920),(1289,12617969311018801094687),(1290,1062978719843991756),(1291,16913268832),(1292,138550679658550),(1293,16912924726),(1294,16913317990),(1295,16913006656),(1296,1089970077414260850),(1297,1026926829993599151),(1298,837768498281513018),(1299,8412526042313250930856),(1300,810742502202261534),(1301,864790096045736000),(1302,58035339234529919429312576),(1303,102815008759955),(1304,7084391984856363483200),(1305,8486344547104015343750),(1306,1094480267869478976),(1307,1008911880251736097),(1308,1080977169931051089),(1309,1135030814645682332),(1310,8264857502583775559738),(1311,123705729687702),(1312,36574175471427282584936465),(1313,86871083008047),(1314,1008908581582118970),(1315,1139543212648366256),(1316,819734302320672815),(1317,113259362074671),(1319,127005338452103),(1320,8670987641421523443850),(1321,1058470170803527855),(1322,1058448728514551943),(1324,138553297805468),(1326,96768768532615),(1328,12987016787981905813536),(1329,16912728094),(1330,113262180294687),(1331,16241639454),(1332,12483543070),(1333,15704768542),(1334,810742502202245148),(1335,1950155949793017888),(1336,123708951314577),(1338,9150422813659485626426),(1339,9150404799260976144438),(1340,1117015867252736089),(1341,8929233021562488823895),(1343,111230326070529735120338992),(1344,127004197142558),(1345,15637799081),(1346,752181411381821518),(1347,12987016787981637378080),(1348,3579082725450198679581),(1349,108202698242195238399959087),(1350,114912791191690),(1352,9298194954321929101383),(1353,8634112172072002207878),(1355,7084252339176946802713),(1356,68917073730262514229903520),(1357,9298276032309361516649),(1358,8265069192108837552161),(1359,8265069165717538734161),(1360,9150675058121249792105),(1361,8412589094907057373352),(1362,1116991675178483832),(1363,1085496715766096047),(1364,711654513434615946),(1365,124806650757288),(1366,8929151952371149840465),(1367,9150548930945954291766),(1368,123615100178952994481725446),(1369,1013416031379914905),(1370,4464580488031405129753),(1371,1022418831984132266),(1372,128654941454504),(1373,1026919682631098536),(1374,8486430115490425069607),(1375,9150620988537844391975),(1376,1085495067438088337),(1377,11437373169657520111647),(1378,129205167055017),(1379,1441214007527989280),(1380,87421510426759),(1381,26296534901072137126412313),(1382,15033172027),(1383,123708011438234),(1389,11806704430571753766944),(1390,1013428677307007121),(1391,702640713217318928),(1394,1053956123466481799),(1395,8634112168222034092202),(1398,68917073730263064254103705),(1399,9335137998015349260457),(1400,8265069192108703334433),(1402,123705729720470),(1403,8412728728487013326993),(1404,299615645461932311582263738393),(1406,616563056637867653262143127709),(1408,14942159963120948469778),(1410,1139543212648169648),(1411,1085491220019667089),(1412,9335137998015013961932),(1413,1013430876330533009),(1418,75264044999739153810210976),(1419,76472970819354333076275345),(1420,138555110015096),(1422,1441218405574565920),(1423,16913465464),(1424,2064626),(1425,1135043453593067613),(1426,37783396393906147640672288),(1427,136355146342520),(1428,16912613392),(1429,9150666047630171045977),(1430,129205167022126),(1431,11812519982),(1432,79170877382687),(1433,11677589535),(1434,108202661326189092844003375),(1435,1417262),(1436,1134986279256449055),(1437,1117005965338992671),(1438,3210026233041166532633),(1439,16912678936),(1440,864770297587687455),(1441,68915671611059932532818076),(1442,16241918016),(1446,16617053857906804222962006482395324439),(1449,4888645084745856537483413293563936),(1450,289712426013869455805281026054),(1452,1917157),(1453,15705047104),(1454,9150404794861318774800),(1455,106692167985821077882535953),(1456,96723215973965195295186976),(1457,1080977170870698031),(1458,864777996384026657),(1459,8265069192107898028065),(1460,1134986277444886544),(1462,123314123386407213708361757),(1463,1916995),(1464,15033909344),(1465,927827288299634705),(1466,1134993975838105617),(1467,36573585126071831024295968),(1468,12886425664),(1469,927827294809350172),(1470,74961702814824861019668632),(1472,16242098262),(1473,86871888846983),(1475,1876154),(1476,102264380407942),(1477,1134987379708313691),(1478,6863008500583537827867),(1479,1597626),(1480,16912449595),(1481,702645110793838625),(1482,8264983604474263158880),(1483,702640713217089569),(1485,138554573144176),(1486,113643491624268673533354039),(1487,15704965174),(1490,74960116241692341310070841),(1491,106113543676043),(1492,1876093),(1493,96723215973969593341706272),(1494,129205704016046),(1495,138553498271835),(1496,8486367051903113371681),(1497,864776896872423488),(1498,711654509071835169),(1499,1049464069583937707),(1500,139103456207016),(1501,1139543212111175857),(1502,1134993977180651599),(1503,15705358438),(1504,1008893188419747873),(1505,138548129161247),(1506,864774697848676383),(1507,12483493912),(1508,1982650),(1509,711652310518341665),(1510,16241590296),(1511,15436562534),(1512,15704719384),(1513,711654513232846881),(1514,8855473044873370263623),(1515,9150512885652569923662),(1516,9150422813660022513722),(1519,102266662387880),(1521,9298122867041077305433),(1522,8855139800492855271457),(1523,864778000343957537),(1524,9298023790048297885727),(1525,1581239),(1526,16913031354),(1527,13825949774),(1528,1008911880251195425),(1529,1917111),(1531,8486466158036507517062),(1532,10469466140),(1533,1053939631262097546),(1534,9150548933144977547322),(1535,133052987965608),(1536,9150593984536695742522),(1537,9297870667660967288857),(1538,1116998823010697336),(1540,14905527722240192970804),(1541,1982657),(1542,106114751733806),(1543,8486466127797655748697),(1544,9298167937122211668057),(1545,8264843959342521901081),(1546,869290946692645017),(1547,1116958684795871261),(1548,1080977166776877137),(1549,299615645461891771488432029721),(1550,864778000075071521),(1551,648567828726947869),(1552,7084387477404552478753),(1553,842260551761551505),(1555,932341339932147846),(1556,864776896872398881),(1557,1441214007528063023),(1558,8486322008206566809616),(1559,132502896582791),(1560,7158178969948368552070),(1561,8855473083357954695207),(1562,128658296324187),(1563,1013428676904345745),(1564,2292130182306663800595177550299156),(1565,8633941003392942563361),(1566,2312390309291913598582572649242634),(1567,9150593953745940783137),(1568,8264961087019841667105),(1569,113262785183791),(1570,240186966941167111731060932625),(1571,842260552030011537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7a06dc41908e5 0x1cdc09a874503ae 0x7dc39b423d8006 0x9411180030e5a) (w 0x49408e4289804e 0x4cc11e80050006 0x472092c5dd0512 0x140018165120e)) (q (w 0x114445e4165837e 0x1d2c1c981370e9a 0x44435181650e82 0xe3c4a18225047a) (w 0xa2409981250052 0xee44a9825c8693 0x6fc4a180770692 0x494014838f02ca))) (q (q (w 0x1cdc11e82890266 0x30c39b4077973e 0x1474213407780ee 0x2abc2a88487081e) (w 0x6433d87450eb6 0x4d40eb84648187 0x1d143a587370e5e 0x37c47841258016)) (q (w 0x49437787370e5e 0x2e7a092c23d01bf 0x14001811d0bba 0x59606f8025024a) (w 0x49609287a701bd 0xbe20ebc94308c9 0x6419684a51096 0x120424584890aa2)))) (q (q (q (w 0x75c112846514a2 0x1d1c0d881c90ea6 0x1d2c3a081370006 0x7242ee84648393) (w 0x22a451f81250e96 0x1dc06f81650266 0x37c395873681bf 0x4962b0874a81bf)) (q (w 0x30a0b2c4b5025d 0x4d40598231013e 0x268c13581f7145e 0xcb429b852d022e) (w 0x1d1c3ac85350ea6 0x30e092892100ee 0x1f4623831d00ad 0x6fc0108025098e))) (q (q (w 0x7d411085050dde 0x1d5c48a86e90492 0xe4c1cf839d0ca6 0x37c3a680770e8e) (w 0x4943ac852d0a6a 0x1204528407d8186 0xd742288755003a 0x4dc08889c70d46)) (q (w 0x1d0c3a78133026a 0x238c3ad874d0dda 0xcb406f85370a5a 0x1d1c3ac85350ea6) (w 0x1f4092892100ee 0x26ec35140c38e96 0xf744d58451026e 0x2cc47880c28393))))) (q (q (q (q (w 0x238c3a6874b0392 0xcb406f85370a5a 0x1d1c3ac85350ea6 0x1f4092892100ee) (w 0xf542f340778e6e 0x2374047840b0626 0x18042b4856711ee 0x23d203ec32d08e6)) (q (w 0xd2c48b40c389be 0xbca06fc38d071e 0x2ed43c14125909e 0x1ddc14f875e8393) (w 0x10cc48b873283af 0x1dca118ca7115ba 0x1e12084c7f30212 0x167405f423d978a))) (q (q (w 0xa2613782ac84d7 0x240217cc97d07b1 0x86a0d2c1a509d6 0x24bc1054313845a) (w 0x10441f183da8417 0x13840274349881e 0x231c23b883c809f 0x22aa1a8c8150f6e)) (q (w 0x26221abcb0503c2 0x12ec49f435b82ce 0x1edc463845b0a4e 0x15cc26a435d902a) (w 0x1fc459085f306e7 0xec407d83728763 0x208a07dc7f11642 0x210a199c61d0666)))) (q (q (q (w 0xecc19981e901f6 0x1d6440a87b7063e 0xd7c2e6886d042a 0x205429388310eb2) (w 0x2c843f887b7063e 0x1ec08c821081f7 0x1cac1aa80810262 0xacc3718c3702e2)) (q (w 0x1f3c5e4831d00de 0x9921aac5610667 0x14c194852b09ca 0x1fc41aa88c708f2) (w 0x158459087b7102a 0x1b8c30782b284cb 0xb445a2805300de 0x20545e488c708f2))) (q (q (w 0xd563e78b210f6e 0x241427c838f1559 0x19b411b82f70ba6 0x136c3d586e30c1e) (w 0x20e44ab89d70d7a 0x2d43fa87b7102a 0xfbc3f1834b063e 0x2c843f882051062)) (q (w 0x20dc2198bcd054a 0x3ec132431f8862 0x1fd460d88230a7a 0x20dc1a98413016a) (w 0x20c42198bcd0862 0x99659087f1040a 0x9d405280a70849 0x1d64060828b01d2)))))) (q (q (q (q (q (w 0x152c371838f0526 0x233443085970f56 0x2b42e685d10b3e 0x118c35e82650e72) (w 0x2f343f182a5063e 0x10cc1a583ef106e 0x1fc42ab84130862 0x2c843fa8bc90576)) (q (w 0xd8c1a740a5816a 0x14c1aa83290a56 0x20543f88b21014a 0xccc46340a58f6e) (w 0x29e40a87b71642 0xa943ac8533106d 0x99605a888d06be 0x20dc149c41d1835))) (q (q (w 0x14f429989211046 0x2c1218fc0b5050e 0xcce1ae8357085e 0x20c418f88af01f5) (w 0x86405a81710666 0x11e4463847f0fe2 0x1edc5908b45014a 0xc7c07d4333902a)) (q (w 0x1c41c78bcd069a 0x174037866d0f9e 0x1edc4638831016a 0x2c840528479102a) (w 0x2f3419980a681f7 0x231c07d86e31162 0x1edc40a80a508f2 0x18aa053cb451642)))) (q (q (q (w 0x1edc40a845b0782 0x1b8a07dc0a71642 0xf0403780530d2e 0x1edc40a87cf0566) (w 0x25ec5c043339642 0x20dc550851d0a76 0x13e426d86150aea 0xa7443089050b12)) (q (w 0x9943ac85d10ba6 0x2d40b68bcd063e 0x14c3d28393042a 0x2c8440a87b70766) (w 0x14c02e8a6680a7 0x3ec19983bb0cda 0x14e5a28831014e 0x29e1dc83cb0565))) (q (q (w 0x11e4463858506a1 0x14c26f80a7014a 0x1edc40a87f1168a 0x2c845e482d11642) (w 0x14c562873880a7 0xb5416c8a210fe2 0x1fc2029cbc91642 0x2ffa052cbc9158a)) (q (w 0x29616c80a505aa 0x29e14f88d11149 0x29659080a51791 0x3ee5e482d51641) (w 0x1af422888ed0215 0x996336815f0bfe 0x29402982791009 0x1d640db89dc84f3))))) (q (q (q (q (w 0x2d429788230a66 0x2d605280bf042a 0x2c8405a827904c9 0x85402988050fea) (w 0x7a437180a5017e 0x1af42288a88816b 0x9961ab839305b6 0x7cc55d80b51062)) (q (w 0x20543f88b211792 0x85402988050fea 0x2d607d80a5017e 0x2f2416c82651441) (w 0x20143fa87f11642 0x29405f821500a6 0x2fc10a88ec83e7 0x5a453d4265814a))) (q (q (w 0x15c48e846f03be 0x17fc35e82d908a2 0x19b430b892304f2 0xe4c1ce83ab0f9e) (w 0x20143fa87f11642 0x1b8c05282ef00a6 0x7cc41880b51792 0x994238826501f6)) (q (w 0xb6c35e845102ae 0x20143fa8b211792 0x85445e40b580a6 0x1fd405280bf08a2) (w 0x14c40280b50296 0xfb4042890881f7 0x484031806906e2 0x167c2be812b0246)))) (q (q (q (w 0x263c2e685cf0686 0x414228814b05ea 0x204c3da871101f6 0x29405f82150fea) (w 0xfec0298805016a 0x2d12029cbc91642 0x2c845e4805305a2 0x21603887e880a7)) (q (w 0x1462b7805114fd 0x2f2416a82d917fd 0x291c3f940b59642 0x77e46287e881f7) (w 0x53c3f4872b0d61 0xd5c3f941f3936e 0x1d2c2998a7e842b 0x1fbc26a81b709b6))) (q (q (w 0x9961ab833b0be6 0x8b43f9808b127d 0x11cc3f4408b844a 0x14bc29d83b914f2) (w 0x135c2f98393151a 0x2c8426f893f06ae 0x9e602985610fe2 0x1f544bd850b1679)) (q (w 0x14ec3fb874b0aa2 0x21842b0852f0bea 0x2fc04582f50ba2 0x2f340f987f1014a) (w 0xb1459082d1168a 0x2f240298561016a 0x1ec4c282108567 0x5c4077853b0102))))))) (q (q (q (q (q (q (w 0x292c1ce80330fd2 0x1fb41c9833b0f9e 0x2fc02985610f42 0x2f2459082db014a) (w 0xacc49c4033816a 0x2414477803309f2 0x22e413c87f30ba6 0x2fc04582f50baa)) (q (w 0x2f340f987f1014a 0xb1459082d1168a 0x14c2b08bc9016a 0x241449c84f88067) (w 0x22e413c87f30ba6 0x2fc04582f50baa 0x2f340f987f1014a 0xb1459082d1168a))) (q (q (w 0xcc2f98bc9016a 0x1fc203dc0530ac2 0x2b2c3ea421189aa 0x99429983390e96) (w 0x29fc26c8367071e 0xe4c10884db09ca 0xcc2f987ef00f6 0x175448288b904f2)) (q (w 0x2f340f982f50ba6 0x2d14162808b11de 0x2fc05a8bc905a2 0x1fc40298561014a) (w 0xeac10a40339642 0x12ac015407b8726 0x135c2f98a8d0712 0xae26f893f06ae)))) (q (q (q (w 0x2db41038591005d 0x13e427d83470542 0x11c41f4802b0fe6 0x165445c807b08e6) (w 0xbd42e985d5120a 0x1fa41da81370cc2 0x280451f80350266 0x5c045803301ce)) (q (w 0x13242ab88ef058a 0x2fc3cf87eb0fe2 0x158416d86b1014a 0x2f241688b4500a6) (w 0x5e05a81cf1642 0x1fda015ca010269 0x1fbc4bd802f8a5e 0x2cf414e81b70a16))) (q (q (w 0x26b406c87d50e96 0x27742b087a1026a 0xbd42e8886103d2 0x150203dc22d0067) (w 0x8945778a470982 0x4d401989ad01b2 0x2f340f9807b0fe6 0xab400b82c90056)) (q (w 0x14c2b087a10fe2 0x2d1405a80a5017e 0x5e5908bc905a2 0xf5c20e85330fed) (w 0x1f543f883650f9e 0x25ea019c0530ac2 0x1fdc152841d0a12 0x1c0c3ea80330a5e))))) (q (q (q (q (w 0x27413780dd01c2 0x237416181350166 0xbd42e888610b9a 0xb040458bcd03e6) (w 0x29405f80b5002e 0x2d143f880530ac2 0xce5908bc905a2 0x28bc09a80d30511)) (q (w 0x5c16180330056 0x2f2402985610fe2 0xaac1538546802f 0xce26783908057) (w 0x2cca03dc4b1064d 0x22e00b8a67014a 0xa3c53f85310921 0x24fc26a850d09b6))) (q (q (w 0x18742f984a503d2 0x29405f849b036e 0x2334436874b14ce 0x174c48285cd1092) (w 0x2c8416d8bb505ea 0x5c02985611792 0x1fc46058b45044a 0xbe14f802e813b)) (q (w 0x324208850f07b2 0xcac04e87ef113e 0x2374466874b14ce 0xb6c5da82f50b9a) (w 0x14c2b08bc91642 0x302c5a28225002e 0xbe204ec08b0f9e 0x134419e829f01fa)))) (q (q (q (w 0x14bc1c887d50fee 0x142069c4ad0a76 0x248c49f84d509b6 0x18741bb81e9179a) (w 0x34c2f987ef036e 0x241404587cf013a 0x174c2cf886d119a 0x7840ea82f50b9a)) (q (w 0xb6c05a8bb503ba 0x1fc45908bc9044a 0x29405f87a10fda 0x302c5a2801714ce) (w 0x14602985610e96 0xad40f380371661 0x4dc5b281de806f 0x1cf2045c7a10fda))) (q (q (w 0xe3c42e83b70736 0x22244a680f8813b 0x14c431687d50922 0x82c3f9822d09f6) (w 0xe441c783630726 0x1d2c0db87a10fda 0x2fc0458385095e 0x34e14e828c8117)) (q (w 0xb5404e82b50a8d 0x174045866109ce 0x2c845e4806f0f9e 0x15843d087ed0fe2) (w 0x299c05280bf00a6 0x17cc6058b45002e 0x1bc464408b8936 0x1fcc4e787ce81b3)))))) (q (q (q (q (q (w 0x2f34072806f01bb 0x2c8402e86610116 0x2d1400b8a670fe2 0x2fc0db80511816) (w 0x14c2b0874b014a 0x1bc44680dc8117 0x17433087f11642 0x5c53380a5017e)) (q (w 0x14c2b08c0b168a 0x37416d81c881bb 0x2f2414688cd0b9a 0x6dc02880171642) (w 0x2d1414f80a5017e 0x14c2b0874b1816 0x2d94042866081bb 0x2163d087ed028e))) (q (q (w 0x1e843f680711661 0x12bc25880fa81c3 0xf0c2a78a1481f3 0x2d3207dc4df160a) (w 0x1624210841f06de 0x1fcc116870f128a 0x1fac07087e901f6 0x17433087010f3e)) (q (w 0x2f3404280f9053e 0x22c3fb80dd0172 0x1fc4590849b0be6 0x5c53380a5017e) (w 0x15843a58c0b168a 0x1262045c05100a6 0x115c03486ff1562 0xd1c2cf86b116da)))) (q (q (q (w 0x22342c485cd05b6 0x8b4380879f0fd6 0x2c845e4802f07d2 0x2d1453380a5017e) (w 0x1584605801716ca 0x175c56340b980a6 0x3ee238860b01bb 0x2fc5a287ef0172)) (q (w 0x302c00b8b65014a 0x1f3a05cc0530ac2 0x7561c9839d071e 0x19843e7809d0fed) (w 0x1bc14b829f179a 0x175c17b835f00ba 0x11cc435860b095e 0x2c845b281d50172))) (q (q (w 0x299c3d087ed0fe2 0x302c5a2822d002e 0x1d2c04580a5017e 0x1f3a04ec0530ac2) (w 0x17403786611142 0x29405f801714ce 0x14c2b0809d0fd2 0x1fcc57780b4813b)) (q (w 0x2c8404587ef013a 0x14402985610fe2 0xdd41c484d28117 0x2c1405a8aef0be6) (w 0x1443f88b2109be 0xad42aa409d8116 0x1fdc1cd83290a52 0x128c47e8923095e))))) (q (q (q (q (w 0x1bc0f488490f9e 0x2ed456389dd0b9a 0x2c845e482db016a 0xcac3d087ed0fe2) (w 0x3945e6822d0116 0x299c05280bf036e 0x2d1404e87f3002e 0x14c2b0874b1816)) (q (w 0x2e602985610fde 0x217a0eac2d90a8d 0xa7c47e861b010a 0x8b4045832b1642) (w 0x2fc0db80e5179a 0x1fcc00b8a67014a 0x1d2c6058b45013a 0x752042c0530ac2))) (q (q (w 0xcd416a81cd006e 0x1445908bc9069a 0x1fdc0728bcd0116 0x6dc03787cf010a) (w 0x2743f9874b0fde 0x302c5a280530ac2 0x5c53380a5017e 0x119c1ec40378172)) (q (w 0x1f3c19b889f0922 0x173446688dd00de 0x1d2c00b8a6705ee 0x1fcc116808b0656) (w 0x2d140298561013a 0x126c05280bf1816 0x3643f44051806e 0x4dc0a18b65179a)))) (q (q (q (w 0x299c05280bf1642 0x15846058b45002e 0xbc028408580a6 0x1d2c6058b45010a) (w 0xbe01b80530ac2 0x17d401740378a66 0x21629e802e80a3 0x22cc1dc817f0411)) (q (w 0x22e26f85bf1612 0xbc05a82c10385 0x1fa405180d71792 0xdc16c802b0fee) (w 0x24fc0298561005e 0x1fc45e48b2100a2 0x26bc045402b810a 0x2f24028802b0b7e))) (q (q (w 0x1e843f687f11642 0xdc60580530ac2 0x29407080be8057 0x14c2b0801714ce) (w 0x19044f940519642 0xe3c19580dd0bf6 0x1f5420b886b0726 0x12c403787cf0a7e)) (q (w 0x1fa45b2853d0fde 0x1fdc00b8a6700a2 0x1fcc116802f006e 0x2d1402985610056) (w 0xae05280bf1816 0x1fdc3f782930fa9 0x1584299853d0a7e 0xbc05280bf00a6)))))))) (q (q (q (q (q (q (q (w 0x299c0158bcd0286 0xae6058b45002e 0x1f3c2a782d50499 0x2f2402e806f0cc2) (w 0x5c53380a5017e 0x158401587f309be 0x5e59087f100a6 0x1a2c36c81430479)) (q (w 0x5ec58a402b983a 0x112017c5fd0df2 0xcc43d2403786f6 0x28e454f8802808b) (w 0x14e0fb84d480a3 0x1064042c0c1081d 0x2c00282348117 0xecc0e8825a813b))) (q (q (w 0x11c0e38bf6814b 0x11f44bf88c6816b 0x2e61dc84950f4a 0x223206bc3b90929) (w 0x278444640d990ca 0x39620b846e81c3 0x67a0e1c2490a09 0x71e09a8a2f01a2)) (q (w 0x1b5c3c181c90249 0x74619688fc839b 0x1a9c366813b0cad 0x30ec61441d59282) (w 0x19a20efc89705b6 0x225a0f0c69300e2 0x54c0f041e785b6 0x1e340f386b9029e)))) (q (q (q (w 0x77c400880d0f5e 0x79e038866083c3 0x1ac40a7815317a2 0xb6c3c187ed0f42) (w 0x77c40081e10aca 0x20bc44b82d1112e 0x78619184ec83bf 0x8c20f9c46312e9)) (q (w 0x35407a420782fe 0x82624a897081eb 0xf4a108c31d06f9 0xc941df42158352) (w 0x6be0d78aa28463 0x2ea105c2af0415 0xef42c240bb828a 0x29600480a4846b))) (q (q (w 0x842051c5430145 0xc641184211864a 0x2d600180b48463 0x25620680950a95) (w 0x2d5211ec51d09e5 0x2b0c1ec854b0036 0x12c322424d807e 0x12c4214425b8592)) (q (w 0x1e4c121854d0f1e 0x175c31b82f3145a 0x99620685fb11ba 0x13cc28e89a716b5) (w 0x1074110826507a2 0x240128bd1105a 0xb5420281df01c6 0x1fc4164852d0aa2))))) (q (q (q (q (w 0x2cc41782d117e6 0x28d44704265826a 0x20b420e854b134e 0x147404e87cb17a2) (w 0x994009809f09e6 0x10140ef81350166 0x2fcc3f8852d0aa2 0x109204ec82f05a2)) (q (w 0xa2c13a83f10112 0x304151893101d2 0x17ec2e48599083a 0x207a04fc8dd0c6e) (w 0x1fba074c7f10a6a 0xcb407485650a6a 0x103c195872d0f96 0x14b4416841d013e))) (q (q (w 0x20bc2b581df0a0e 0x3043f881190576 0x18a2074cbf3173e 0x3a45e842658aca) (w 0x20a04ec09d01d3 0x3a44ec82c903e2 0x274202882f17e6 0x45c13288ee8107)) (q (w 0x3a61628134813b 0x33450080d104c9 0x3a604181f501d2 0xb6416a89551571) (w 0x18bc4cf41f1905e 0x2e745438473095e 0x17442ea88611172 0x9be14f841705e6)))) (q (q (q (w 0x2002074c0e903e1 0x2c4fa87cb04de 0x7fc2618b5b0006 0x20b416c82c505a2) (w 0x77c3f885350a5a 0x2fcc5cf8405105e 0x6dc61a41f181d2 0x14d44ee85791496)) (q (w 0x4c4168816916b6 0x2fec00180470096 0x20bc0ef87f1044a 0x2fc5f98b9f080a) (w 0x11e0f4808301d2 0x7c2025c2d5105d 0xde41b44047808e 0x1474224838d0aea))) (q (q (w 0xe4c4d3846f0f96 0x200444d841704de 0xa7c2028a3f0266 0xc3c11e89a683e3) (w 0x22e40f841ff8826 0x14b44168b610baa 0x2fcc5cf81df0fe2 0x20bc1688b5b017e)) (q (w 0x46404e83b501a2 0x20c07480470592 0x77c0ff87f083e3 0xfe427941ff905a) (w 0x7fc07b80b10132 0x243412b829f006a 0xed429681f1105a 0x2d6c16c800901a2)))))) (q (q (q (q (q (w 0xb4408c8117013a 0x3a402580470592 0x1fc416d8083173e 0x11e202882f17e6) (w 0x225a041c9350819 0x12c455a4047808e 0x225a058c1b70133 0x1e82074c82f05a2)) (q (w 0xb5455541f189fa 0x12fc41641ff85b2 0x9be4a486c8847b 0x10442d6832d0375) (w 0x23742c081991586 0x634048864f119a 0x1ac17989510b9a 0xaec037833d007e))) (q (q (w 0x127419740918192 0x666437833c831b 0x6ee34f829f1389 0x77c0dd82db0d71) (w 0x2fcc5cf8897105e 0x29ac11e80e916b6 0x7320ddc565008e 0x9e614f811f0192)) (q (w 0x1a24400805f03cd 0x15fc04a897b082e 0x17ec3d087ed0192 0xaec14f885b0c82) (w 0x256064829f12a2 0x198405f891511b1 0x20bc0e782330452 0x11c0748b5b112e)))) (q (q (q (w 0x25420f3c1bb0fda 0x404064819b187a 0x24420383488203 0x167c46685f1049a) (w 0xbdc03585cd1562 0x216c32085fb0192 0x1ae07f82bb053e 0x40403581e70129)) (q (w 0x141c08f827901fe 0xaec41781df0fe2 0x2fcc5cf829f112e 0x29ac11e80e916b6) (w 0x6ec3cf8701008e 0x24616d86b080d7 0x6ec44b882f00d6 0x225c048882e80d7))) (q (q (w 0x24b440040918376 0xe2a04ac3930776 0xd24195809504b6 0x1a43308ab10be2) (w 0x1c04064821900ba 0x182c2fd806b0f96 0xa7c0dd879f10b6 0x2d6c5f98b9f047a)) (q (w 0x141c0ef889701d2 0x24407f80fd0fe2 0xca204ac04714d6 0x90c1b581e1108a) (w 0x88455885e11002 0x6c20a84170836 0x2334561824d0362 0x151c0fa82f30b9a))))) (q (q (q (q (w 0x2fc16a82c912a6 0x1c043f6882f012a 0x1ac3e587a10fd6 0x1e7c048885b0c82) (w 0x2e7c11e829f0376 0x29ac0748b5b17e6 0x77c44b82bb008e 0x73407e87f10a0e)) (q (w 0x3240dd8091023e 0x2e7c5ad829f14d6 0x2fcc02380e9047a 0x19a42b286608037) (w 0x1ae42b286b0808f 0x6c29b801880d7 0x23f2048c7f117e6 0x1b9437086dd0dbe))) (q (q (w 0x30843b540958daa 0x2f4c609868a81ff 0x140c5db84fe8203 0x47e48c84e106ea) (w 0x1a6a0ddc915017d 0x156c2a341cd8ab2 0x78661f879283bf 0x1cfa0f3c26f0dc9)) (q (w 0xa7c41941d783ae 0x2c220fac7570f1e 0xa94439411f823e 0x19fc57c878e8453) (w 0x1e143bf878b0f26 0x8f61518a408467 0x1a143e88bd71835 0x2fba126c7c90f9a)))) (q (q (q (w 0xa8c57c425b9666 0x6dc50c891084df 0x14dc00b4279943a 0xa4e05989508513) (w 0x2e7c0db8c351221 0x225c00b809104d2 0xa7c466895a84d3 0xb745e042a7914a)) (q (w 0x29c454c8adc8557 0x1e52156ca3b0776 0xace224844f128e 0x177408b80291509) (w 0xb165ea87cc856b 0x2fa01dc03b012d 0x54c3314097837e 0x6fe26286b30f0a))) (q (q (w 0xbe63c7839d0efd 0x1dca187c9b908d9 0x2b3407f4319873a 0xc765bc8bc702ba) (w 0x1f4218fc52d002d 0x13e41ce87c909ee 0x2a1c47286248653 0xcc618f833e865f)) (q (w 0xcce11d82411451 0xcd616882db17cd 0xba19bc94314d5 0x245a017c461078e) (w 0x29c456e8af70082 0xccc16a8a628083 0x129c1c74337866e 0xcee21a8adc8673))))))) (q (q (q (q (q (q (w 0xac44d7803b118d 0x116c23181a70352 0x2abc0ba403b88be 0x1e2c1fa879282eb) (w 0x41c35241a78f1e 0x40e0818769020a 0x5a083c25f0121 0x10740c3433f8a0e)) (q (w 0x137c3138214830f 0x1d040a38652842b 0xd265c6874a8687 0xe4c1bf84f50f65) (w 0x107433a434b89b6 0x1c4403434f8dca 0x54c0ab86990cde 0xd4640c87bb029e))) (q (q (w 0x13a130c0c504c1 0x55c33f404f8646 0x1aca191c6730d16 0x3342d74353829e) (w 0x26d409886e9112a 0x2c141ab825686ab 0x137c4b38b0886bb 0xd0e1a186c886bf)) (q (w 0x1ffa1b3c539002d 0xda63ee8825125a 0x2fa1b5c535002d 0x8b4435437192aa) (w 0x1074385888c86e7 0x29bc1104379854a 0x28ca1bdc0bf0c82 0x4f435a437d8006)))) (q (q (q (w 0x2fa21bfc7890db6 0x28dc35580710ab6 0xbbc4a08be706fe 0xe2617781c90d3a) (w 0x840ec80a30395 0x76638b888c8147 0xe2e23e8aed08f5 0x72a1c6c2e11449)) (q (w 0x9140b7822113b6 0x288a1cdc00517d6 0x201a1d8c9430596 0xede3a6868b156a) (w 0xefe23d89a512ed 0x31121e0c0df08fd 0xf0e0ae82a50846 0x103a1e2c90308f9))) (q (q (w 0xd721e3c32d082e 0xa321aecb05041e 0x107404243c98546 0xf460c0838a810b) (w 0x8821e9c1771829 0x222a110c5050672 0x16842cf88d70c02 0xf56231847a8673)) (q (w 0x137c102898b0875 0x112c22686fe840b 0xf6e47c846c87af 0x2f2c09b89bb0639) (w 0xc8e17783230d16 0xf8e188830d14a5 0x1ffc40184b1076d 0x26aa1dbc80713ee))))) (q (q (q (q (w 0x38a1f6c32d073e 0x2b3c3d388a90136 0xa2417d40e397d6 0x9ec050895e87df) (w 0x168a050cbeb0522 0x2c5c1df4105820a 0x2b3a077c18301de 0x153a0c1c635023a)) (q (w 0x954448427b84aa 0xefe28880168523 0x20721f8c9fb0ae9 0x92c52443f59752) (w 0x30121fccbeb0e8e 0xb4441d8b270382 0x201c020866e8383 0x4e409f813b0d32))) (q (q (w 0x1afc3dd8819026e 0x141b387248083 0xdac41243fb8936 0xbd43c943fb87f6) (w 0xcf42cf81c10b9a 0x2d43f280410eb6 0x188429d86e5022a 0x89407e8a4f0ac6)) (q (w 0xd9c1be4041843e 0x156c41f883a816b 0x255415d81290236 0x10602080b50fee) (w 0x201c45c845310f9 0x5b42ea82d5071e 0x225417a8ba50052 0x83c2b181110446)))) (q (q (q (w 0x4ac10f86e5044a 0x30142a8879301fa 0x167c466828d0592 0x2a9417a827d0b9a) (w 0x88c4a982250362 0x1d6c6028793043e 0x254c55240b586ce 0x10208ac9550d42)) (q (w 0x263a020c11507f6 0x1e4c22884470812 0x1a6451f816b100e 0xe4c09b80b50182) (w 0x1f94099875b06b2 0x1afc1c8838f0fee 0xa240128029038a 0x1b942b181110446))) (q (q (w 0x3f410f82250082 0x1fc2012c955022a 0x2c0028091113a 0x1064d180168017) (w 0x1c45f4855b0391 0x7545f3837f0efa 0x4f41c440b5946e 0x1c453140b5816a)) (q (w 0x7545f3837f0da2 0x19fa05ac0b5146e 0x99c199411b8646 0x192209ec23b0482) (w 0x19d20e0c64d0286 0x7060e08159028e 0x1e3a0e2c5390031 0x146c00b40ed81da)))))) (q (q (q (q (q (w 0x87e24280168393 0x5a111c89d002d 0x149400b423b8a32 0x9f6313801684cf) (w 0x5a10ac215002d 0xfc400b4333875a 0x5e0e2801686b3 0xcc20e2cb5d0cad)) (q (w 0x18721bfc737053e 0x4340df43898406 0xeb660b8806821b 0xe00181f90e49) (w 0x7e63f484170fed 0x5921f8c39d138d 0x59637b83b512f2 0x194a1fdc0ad017d))) (q (q (w 0xb6c39b43ff80e2 0x101e0a884058d46 0x53c3a082d10e6d 0x101c3a684630d46) (w 0xb7c12544078cf6 0x102617182a91122 0xec16f82e30d8d 0x102432981550e9a)) (q (w 0xee20381370e8a 0x54c1ffc3ff0e99 0x10663a2875102ae 0x1d4409f813b07fd) (w 0xec36443ff8e8a 0x101c20c874107fe 0xb943a0403b880a 0x1d440388c41080f)))) (q (q (q (w 0x59609b81650e8a 0xffc3a084090d91 0x5960b286a30832 0x221c05084810391) (w 0x92c19684b105fe 0x136c1b582df0ea6 0xfcc13e801905a2 0x1d6c1c9897307fa)) (q (w 0x269430787470eae 0x2c1c077847d0d2e 0x1d04364874d1616 0x1a8c0a7813902a2) (w 0xec09b87450ea2 0x1cda050c1650cf6 0x28409b80ef9376 0x1b240a184068393))) (q (q (w 0x59433d80a10392 0x28417283428143 0x1c72077c13701de 0x1b1c5598c1507f2) (w 0xf4416f82e30552 0x54c33d874d0e82 0x3bc351814d02aa 0x1d4401d80a10ca6)) (q (w 0xada01dc1370e8a 0xec50d40a184fe 0x3be1b581a48077 0x5963c983510d7d) (w 0x2de45b8815f13bd 0x7260a78bd0834b 0x3be18f820f01dd 0x1dac3b389a10d95))))) (q (q (q (q (w 0xa1c00c86a50ed2 0x291c5dd81fc841f 0x92e155889883fb 0x5638381490029) (w 0x1e12154c15d06a5 0xaa608d82a9152e 0x1952155cbd30db1 0x1fa215bc6a502aa)) (q (w 0x18921a1c6b1027e 0x23741ce808f07ca 0xd4e54181ae86a3 0x18721e8c5c101c9) (w 0x2e941168c2b0b6e 0xb440298a2b017e 0x35c2b488110eda 0x124c26a8a1503d2))) (q (q (w 0x1fb424b831f064a 0x6ac1b5880b07ea 0xd9c3a881ad0352 0x2ddc3a8405396b2) (w 0xa241b388190b52 0x55c46a8449063e 0x14c3fe82db0d6a 0x6a45c382d11456)) (q (w 0x6a438d81ab035a 0x7aa029c1ad0356 0xcb443140d78406 0x2cc45141a9836e) (w 0x6b646f854c8357 0x52c3c74325881a 0xfd6608883a87e7 0xfe63318b6908e1)))) (q (q (q (w 0x298c521855b1671 0x5600a85d887fb 0xc721ffc1b711a5 0x101e0de82a90372) (w 0x102602982e1144d 0x1e9220cc0531189 0x14c463442180a6 0xece02983b28847)) (q (w 0x26ba212c0531301 0x14c008442780a6 0x36029800c8023 0x24ba003c053000d) (w 0x14c30f442980a6 0x10d602986428863 0xeba21dc05313cd 0x14c51343af80a6))) (q (q (w 0x115e0298a22888f 0x123a22dc05315f9 0x14c5a1445f80a6 0x11960298aba88c3) (w 0x17f2233c0530d89 0x14c0d7446d80a6 0x11de0298696835f 0x2da23cc0530ee9)) (q (w 0x14c10340b780a6 0x2f602980bc840f 0x82a038c05300e1 0x14c0c8420b80a6) (w 0x11602980448323 0xab2052c0530149 0x14c01742ad80a6 0x13e029804e805f))))))))) (q (q (q (q (q (q (q (q (w 0xf0208fc053023d 0x14c1c543c180a6 0xcce02983328717 0x37a1d8c0530761) (w 0x14c1a940df80a6 0xd4e06083c880a7 0xf263cd80c900e9 0x1e7a242c05d0cb1)) (q (w 0x156c3cf44878ad2 0x121c3b0448b8f7a 0xee412381bc890f 0x22544928a5d077a) (w 0x4dc44981330b96 0x10744d587a2837b 0x249434083930772 0x4cc2e580b3112a))) (q (q (w 0x123e0de83031126 0x89412382f70ef5 0x15341c984af0a0a 0x175c300863708e6) (w 0x105c20585fb11ba 0x61a239c3070606 0x1a043bd808511ba 0x1e8c0b683b902e6)) (q (w 0x1ee40de848f08e6 0xa1c1818003063e 0x1774243418786d6 0x17ec2e48ac30362) (w 0x61c36780c900ea 0x70c32c41878f36 0x127c02f8393095e 0x17dc2f68883070e)))) (q (q (q (w 0xc1418180c900ea 0xdac3d4879b0612 0x1d842ae87bc837b 0xe4c25785dd1156) (w 0xe1c0e1c49f0362 0x17242f68883051a 0xc0c03a85fb0bee 0xdac3d48309060a)) (q (w 0xe1c0e184a488e7 0xc0c2fb85ed1106 0x1ee20e1c309060a 0x1e8c20b848f863e) (w 0xc1c0e1840b147e 0x2cc06086810606 0x1e5c0de86cf08e6 0xdac3d4879b030e))) (q (q (w 0x6e435441878512 0x52c0ab86590d9e 0x4dc45987a302be 0x82c21487b9163a) (w 0x175c1808385137e 0x156c3de82d10ef6 0x129430d84870f3e 0x1c8c0db83030612)) (q (w 0x55e1b587a9030e 0xe1c1c9835703fd 0xc1449f81570f2e 0x1ef424386190bde) (w 0x6dc252879f0ab6 0x61c39183030612 0x19620abc36b0f52 0x1dec3cb822b0a9e))))) (q (q (q (q (w 0x2c141c982d1070e 0x55c0f4821b044a 0x1e7c2ad87bd09be 0x18642c685ef090e) (w 0x1c8c0db84a50c36 0xc241828303030e 0x123a0abc36b0f52 0x250c123877b053e)) (q (w 0x1dec0be8680830f 0x5f614b829f0546 0x3540b4892900e9 0xa74148877a837b) (w 0x1b3c32c81bd0d02 0x27b414b806f00c2 0x1c8c0db84a50c32 0xdac3d483030612))) (q (q (w 0x16ac44a85ca837b 0xa8c3bd868102d6 0x185c18f87b9053e 0x5f424241c38f2e) (w 0x70c367831f0f72 0x5f60ab8723037a 0x11c422c82d10f79 0x1dec16786a902aa)) (q (w 0x19643d187b9053e 0xe4c1de83b9063e 0x1e5c30c88b902fa 0xc240db84a5037a) (w 0xdac3d487230606 0x121c0ab818702ae 0x175c615415796de 0xc0c2ed861b02fb)))) (q (q (q (w 0xa7c0ab87b10612 0x61c1b587a8830f 0x1c8c3bd831f0f72 0x61c168848a830f) (w 0x12c43dc4187890e 0xe4c31184fb063e 0xa4252838f1092 0x177439282250362)) (q (w 0x15943d681f71286 0xc0c3cf85690ec2 0x1ec43d482870612 0x1b3a014c18702ae) (w 0x1d61e480750356 0x19620c3c5dd030d 0xe1c3d183a100ea 0xc0c2f789ed1082))) (q (q (w 0x1e5c0ab87b1060a 0x121a014c2890052 0x186425281b1030e 0x1ea418183090052) (w 0x1d0a014c36b16de 0xdd2014c02906ce 0x2b140e540758766 0x6ba0abc0bf0bba)) (q (w 0x7dc56289530d42 0x195c0a086cc830f 0x1d720d5c1c10cfe 0x156c59f82790a2e) (w 0xcbc22183f0837b 0x2a4404f80848383 0x42a0e1c83b0d36 0x1332085c15f12da)))))) (q (q (q (q (q (w 0x57e014844d0896 0x2a9c11282f10f29 0x2a6c0fb8835043a 0x6f42a681b1017e) (w 0x175c2e4863706a6 0x107404285fb11ba 0x20bc14487e71522 0x39c14387f91182)) (q (w 0xab418f883b0546 0x1374360814d1652 0x39e1b588c1026e 0x56436081b91651) (w 0x23040738795029e 0x1b0426e879481cf 0x39c404815102ba 0xb3c3ca40e79182))) (q (q (w 0x39c3738c030286 0xd7c14140e79182 0x3f40c3411f823e 0x215c2a54151867a) (w 0x6f6219846c82b3 0x1c7c0e5c63b1339 0x2f942374005800a 0x6dc1a941f7911e)) (q (w 0x6f60de838a8437 0x11fc23d845d0765 0x26720dec179037a 0x57a10eca1105a2) (w 0x152c237879104ea 0x167c1a088610c02 0x274c43c85c30b42 0x7d40a580c9067a)))) (q (q (q (w 0x20cc3ab880f0f1e 0x9d41a2815e8507 0x152c2a6846f0f22 0x16842cf88610c02) (w 0x57e09588791396 0x15ea00ec0290039 0xa400042918052 0xa7601485828003)) (q (w 0x1bfa178c0290629 0xa42bb43018052 0xc16014848c8607 0x2c02026c0290099) (w 0xa406343078052 0xa8601482a0818f 0x23a184c0290c9d 0xa41d2408f8052))) (q (q (w 0x1f6014807c862b 0xd42197c02907ad 0x4a408040298052 0x40e09481028203) (w 0x1002080c1010555 0x4a41f74295852a 0xd061e984088557 0xc0215ac2b5030d)) (q (w 0x5ac09943038606 0x1a6c0a681c2868b 0x5361b3875d0576 0x21fc187844307b5) (w 0x28fc404845307ea 0x45c46187f901a2 0x53454887d30232 0xa243f3831f0d82))))) (q (q (q (q (w 0xfd41f641c38ce2 0x4c4059816d1012 0x1f4c0e187e7026a 0x1f9c18f814d104e) (w 0x1b0433881530512 0xd120e1c7d3177a 0x464461830f81a2 0x5ac098816b0b56)) (q (w 0x5340e18795177a 0x1f9c18f87d30d82 0xfb20a6c6710512 0x1a6c06087e717c6) (w 0x46446141c38fce 0x70c2d58131112a 0x2e443bc4345904e 0x23021a2c49b068a))) (q (q (w 0xe143fc8561029a 0xd140b0849b00e6 0x1d720a6cb750386 0x1dc20a6c14d06ce) (w 0x70e16e82e1182a 0x7c2170c3f30dc1 0xb443be434587c6 0x806106820086a3)) (q (w 0x181a106c1f10325 0x1eec1e5834b0962 0x5c410b831f00fe 0x89462186f50e56) (w 0x21242c686230c3a 0x1fe18d83170c36 0xa2430381d1116d 0x1eec2ad87bf115a)))) (q (q (q (w 0xc340cb831f0e06 0x1bbc0db81e900fe 0x2fc1b585e306ce 0x80410684d3070a) (w 0x1fe0c9830d032e 0x22b43dd89d10c0d 0x188c2ad87bf063e 0x746186819710da)) (q (w 0x22b4303831306a1 0x7445c5830d032e 0x136c03f87070e06 0x6dc0f4820d09a6) (w 0xc3410083670dde 0xdac2f181970326 0xc2c3cc407f817e 0x2e2203fc19300fe))) (q (q (w 0x1fe0c9807f068a 0xcba0e8c8cf05ed 0x22e40328399018e 0x80622787191036) (w 0x154a106c41f0601 0x1cd45368a29027e 0x1c0068014827f 0x365d887fe800f)) (q (w 0xa1200ac1fb16e1 0x2fa0fdc2250a06 0x182405f42178dd2 0x4f609e80be8603) (w 0x2e22124c249017d 0x58c38489c30dee 0x14543f443178372 0xc6e35887830ff2))))))) (q (q (q (q (q (q (w 0x2fa054c0a9017d 0xe4c38941ed83da 0x1f603e89aa865f 0xa961528b250ca1) (w 0xd16320865b0c6d 0x14a10fc21f023d 0x2fa029ca4705be 0x2b6c05f434b82a2)) (q (w 0xd7e55380be86a3 0x5421bac3b1017d 0x2b605f80ad109a 0x2d6a0a8c187017d) (w 0x44003418781d2 0x1cfc1078776800f 0x32414f815e8023 0x83e13383ae82bf))) (q (q (w 0xa76241829d0c21 0x1d721c3cadf0cc5 0x206c1fa880902be 0x5ec399415f9076) (w 0x21433f417b88c6 0x624189870c8717 0x6f439981aa8313 0x8dc08543a1826e)) (q (w 0x5360a686708217 0xf5211bc42701ed 0x23fc2a6417982f2 0x174c43089050a92) (w 0xe9625882f30ba2 0x1cfa10ac2310429 0x182c2eb8b1d06ce 0xcc4144894f01ca)))) (q (q (q (w 0x1dac10a82e88463 0x1d8c46088970462 0xd9c509873e8463 0x3004072860111ba) (w 0xcc42358289129e 0xba63b48441088a 0xcc429f81d70749 0x2304231836b179e)) (q (w 0x104c0bc8a74874b 0x1cfc0eb80c90106 0x1dac1d2894f06ce 0x1114118810905d2) (w 0x40c46087690882 0x12441bf89508107 0xafc14483670692 0x392041c0830ad2))) (q (q (w 0x17b42d241098c02 0x8c61d5867682f3 0xa244a780c90249 0x20c1b3873f03ae) (w 0x22ac1a68208857f 0xa2424842e989be 0xd161a2854c8693 0xd9c1bf83490249)) (q (w 0x20e04182bf0ad2 0xee4277860d13d1 0x20e0418b78824b 0x5604181290029) (w 0x195433e80710ef1 0x15a43d042bf8ec6 0x2f1c2b5845f057e 0x2d400a88c113be))))) (q (q (q (q (w 0x20c0a181470252 0xc643b2401596f2 0x19240bb81c28107 0x70e43b87d082ef) (w 0x91411c824b000d 0x1e09b82ff047e 0x8e658583bb0781 0x1a9460a82dd0719)) (q (w 0x4dc0a0813b0cfa 0xe4439387248283 0x23041728102847f 0xe4c1c78c188497) (w 0x7e44e988790656 0x2fac144894f0922 0x92c3a587e9063e 0xa7215fcbeb0ad2))) (q (q (w 0xa244a7418f831e 0x2f0218cc0c9053b 0xac4080417782ee 0x1c34182e5088e) (w 0xd0a003c245026e 0xafc2b488c105ca 0x8861de8220848b 0xac61448beb0921)) (q (w 0x137c28183931259 0x167c30088c10662 0x253c12582b10256 0x3a42b482470512) (w 0x15a415842bf848a 0xafe15f825a8687 0xa244a781f90671 0x92c1a1812b057e)))) (q (q (q (w 0x1a6a125c569063e 0x1a0c00382eb0682 0x4a412384e302ee 0x3a42ae831f06d6) (w 0x5140a48137048a 0x1e12d8b710496 0x23044ef84df04f5 0x2dc41258149000e)) (q (w 0xc22003c24501d2 0x1a4147828d04e2 0x4201fc03f036e 0x4a4460828905ca) (w 0x1e003831f17d6 0x22242e4803f0255 0x4a617288c08023 0x5265f583190e7d))) (q (q (w 0xc942a684450331 0x10ec33e8bfd0546 0xa244a787691182 0x1ddc2588beb0e7e) (w 0x1dcc0a4876f063e 0x526003876306d6 0xa8c0bbc1ad0109 0x253c3bb867d17fa)) (q (w 0x91616f8bde8333 0x6640c08c151182 0x7bc144894f065a 0x1cfc1b5876f000e) (w 0x2ccc0c0c31f17d6 0x1ddc25881490eca 0xdac3b78773063e 0x66615183448293)))))) (q (q (q (q (q (w 0x2f1c0cc841d0539 0x1cdc15880070876 0x15a43d088c117d6 0x2f3c19884b10292) (w 0x2f1a0ccc99d06d6 0x17c20e89df00e2 0xcb4172810311b6 0x6645f78289129e)) (q (w 0x2f3c46083310f42 0xdac0a485690562 0xa8c2a6405f800e 0x2e417e8b048207) (w 0x17c00383b91182 0x47c10a8bb88293 0x17c00381491182 0x22b45f64149863e))) (q (q (w 0x17c0a48311061a 0x5060a0865480bf 0x1d943bb84b10301 0x52618f836b0ede) (w 0x2f1c2b481390d61 0x4dc11c80710292 0x1c46082e500be 0x50409d8bf88273)) (q (w 0xb9402f813913be 0x10ec53241399182 0x2fc0db8ab5178e 0x230419884b10272) (w 0x1c1b58bcf133a 0x17c01d828903c6 0xe0c03a413997d6 0x137c41e827d0412)))) (q (q (q (w 0xdac09c88c100eb 0xc7c02f8137000e 0x472003c897171e 0x224c001805f85ca) (w 0x4e61b58beb0262 0x4ee4498003184d 0xd9404d81290239 0xdac14484030262)) (q (w 0x26e0038a69112e 0x277c09c822f017d 0xdac5e784b10136 0x225c144894f082e) (w 0xcc45b8800714d2 0x7f44a58bb8823b 0x26740778139019e 0x1c44b8a69023a))) (q (q (w 0x2974099411d9182 0x4a65f5813b048e 0x30b206dc39301b5 0x1c534413980c2) (w 0x17ec2e4821a8283 0x70438080288293 0x105c19685450bbe 0x9bc5e388b5129e)) (q (w 0x26745e7839d0962 0x47419f814117de 0xa61b58b710662 0x47c5dc82510701) (w 0xa4460818189be 0x1cda014c897023a 0x1362014c02917d6 0x3c03f830d0622))))) (q (q (q (q (w 0x29a208ec0130012 0x1e014800702d6 0x19543bb823d0edd 0x9dc5e341998cfa) (w 0x6642b487f7179e 0xdac014816f043a 0x277a003c0070282 0x5bc003821d0756)) (q (w 0x2dc418f80290282 0x33c1238052800f 0xcc40818bc680a7 0x19f408187768333) (w 0x12bc43081988207 0xbf42378a470c06 0x12244a38a790892 0x3bc1578053077e))) (q (q (w 0xa40a0816b000e 0x1e5b880e91182 0xa609d87a70261 0x50417283650305) (w 0x30545ef40538512 0x277c03080bf05c6 0x14c0b9807117de 0x1cc20c1c14105be)) (q (w 0x24007801300fe 0xba41c741998622 0x87612180be8383 0x95a117c247017d) (w 0x90405f42398432 0x90639280be847b 0x2fa121c999017d 0x177405f424794a2)))) (q (q (q (w 0x95e22b80be8497 0x2fa12dca5d017d 0x8645d6426f956e 0x33e10c80ce84e3) (w 0x2fa13bc219085d 0x305405f41af835e 0x1de03b80be84f7 0x2fa061c0c3017d)) (q (w 0xcdc05f428f985e 0xabe15a80be853b 0x2fa158c21906b9 0x2b9c05f42b58736) (w 0xba61aa80be857f 0x2fa175c37d017d 0x295405f42138426 0x45608a80be85fb))) (q (q (w 0x2fa012c025017d 0x8640fe43099862 0x86645380be83fb 0x2fa001c003017d) (w 0x88405f41ef83de 0x4ee09d80be8443 0x2fa11fc23f017d 0xa405f41298252)) (q (w 0x2fe14481e28053 0x8e04080231405 0x96c12b82dd0051 0x4dc5f5813b0266) (w 0x1bc20f1c141000e 0x26c15b8969174e 0x12c455a867d112a 0x1dbc3bb8773036e)))))))) (q (q (q (q (q (q (w 0x4dc0f180bf0ed6 0x4ca0f1c141000e 0xb943584257819a 0x15a404d866102aa) (w 0x4dc0f188c116e2 0xad402f409b800e 0x9ec122405f8262 0x2dc44ef815b178e)) (q (w 0x2fac00181ef00be 0x17e0a08007026e 0xb8c16f873517bd 0x267404c8bc682ab) (w 0x56e0db83310133 0x2fc0ad815508e9 0x26c02f8bcf000e 0x9444ac405f9182))) (q (q (w 0x4a406781fd1772 0x1c09b80ef0302 0xc7c460805f0282 0x2fac39b836b112e) (w 0x17e1e0847c800f 0x2304003836b00a5 0x60c0034053912e 0xa240a082e501c6)) (q (w 0x1e1b588c1000e 0x225c00380530331 0x1c00a8a68800f 0x2f644238102802b) (w 0x1dac18b80d5148a 0x58c051808080a7 0x8945228393165e 0x22e417b846f125a)))) (q (q (q (w 0x2e74320863f0bae 0x195402980190ece 0x75c3af876b0462 0x1ddc2588007050e) (w 0x4ea029c0150ede 0x14c09b80ff112a 0x14e00a8287000e 0x1d7c38782891801)) (q (w 0x1ddc003828703ae 0x2414434838e8103 0x26e39d863d0656 0xa2405f8767173a) (w 0x14c0db822d0102 0x1ddc3af81d70962 0xa1c3b5876f0ee6 0x1c5bc4053800e))) (q (q (w 0xa7c25886128147 0x645e787f3082e 0x28c02985690512 0xc72071cb71050e) (w 0x38c09b813b112a 0x3fe00a8287000e 0x2f3c258809b0a99 0xa7c143822d1222)) (q (w 0x2fc20b8569133a 0x14c07f80e316e2 0x90a029c3310146 0x19544da83b5019a) (w 0x12c411482310cfa 0x277a041c76f0106 0x2f1c1188a01136a 0x2fbc5e78af90962))))) (q (q (q (q (w 0x28c14f80830ad2 0x14c1438003023a 0x29e40bb4083802a 0x2dc204dc7d70d16) (w 0x692041c99d0106 0x225412180cd136a 0x4dc003815d0646 0x4bc4da810c81c7)) (q (w 0x26c44a8707019a 0x200c3e28851065a 0x28c14f80e30ffe 0x20c09b8289017e) (w 0xa1c0018053000e 0x20e198811d002a 0x20430e82bd01c1 0x1734436822d036e))) (q (q (w 0x26740418bcf111a 0x1792040c0a3053e 0x17bc1b082610522 0x186c30c836d0b92) (w 0x23f42b4804300da 0x76c25881b70b0e 0x1e143c782f90efe 0x1c3af86f30f16)) (q (w 0x2e740be86408087 0x2f3c4ce829f0962 0x20414480bf0086 0x1b626480530106) (w 0xdb420a841b0605 0x1cec06280cb00ce 0x214419683271516 0x1ffc40189f70f8a)))) (q (q (q (w 0xa7c03687050ff6 0x20414480bf0086 0x20c02984c9050e 0x2ddc5b840438662) (w 0x99c4a380a30892 0x6408e81c1075e 0x14e14380430512 0xe4c1cf842b1609)) (q (w 0x1dfc0ed841700fa 0x1d7c379878b0f0a 0xcbc4964067800e 0x1f65b8806d882e) (w 0xa7c58e85d51172 0x6426f805300ce 0xa1c19f80430512 0x2e5c096824280a7))) (q (q (w 0x57419182e9112a 0x14c0518b71026e 0x540218003023a 0x62029c331050e) (w 0x137c143828900fa 0x2c742ea88b9053e 0x1f12033c0430146 0x19c198407d966a)) (q (w 0x2061de81c080cf 0x10c0338007034a 0xb9c12987c68107 0x2cd204dcaf116ce) (w 0x3bc112809b0bf2 0x1cea04dc29f017e 0x291c2578bef065a 0x105c5e781b70136)))))) (q (q (q (q (w 0x120405f829f000e 0x14c0418b71019e 0xcc405180670086 0x33451f40439182) (w 0xc04019898a80a7 0x7cc57a83b3004e 0x59c09d811d0e42 0x19e0ed838a8067)) (q (w 0x11f4479821108d1 0x10740d640838772 0x1074309409b810a 0x2f3c4ce8bc70962) (w 0xa1c05e82890032 0xa7c0218015023a 0x283c4ef40cb8146 0x174c209890508ee))) (q (q (w 0x267425882f30c26 0x32c14f811d17de 0x2f3c00a80430146 0x33e14480188197) (w 0x1c4c4588bc7083a 0xdfc13e842508ce 0x32c26f811d16f2 0x540218287000e)) (q (w 0x26e196809a800f 0xa2003c0071181 0x95c5c440298066 0x12c404d8bc7112a) (w 0x26745f78bcf053e 0xa400180bf0146 0x10c00a8007026e 0x4dc08e8075050e)))) (q (q (q (w 0x262014c043000e 0x11da019c1b7017a 0x18439d89df0826 0xcc5f784b1065a) (w 0x2674051829f036e 0x1c01480bf179e 0x5608e8043002a 0x11e44c584250411)) (q (w 0x5426f883d04e2 0x1c09b80430052 0xeec02f40079182 0x1e0038330802b) (w 0x1a014c3cb0789 0x116c1d04007863e 0x5c41564033826e 0x17e12482208087))) (w 0x28fa003c36b000d 0x618166 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1058472368484212782),(2,1080951332012187760),(3,15772106807),(5,128655881101459),(6,8486511185786645037089),(8,8782565639842110285384908540207126),(10,123708950970513),(11,1753174),(12,14362787926),(13,15704932439),(14,164713781428663573040849659881202540732450),(17,576949579437758370963938082961),(18,9150517408498549981230),(20,8892344060108602605713),(21,1008911880251703329),(23,9187491965286881665169),(25,616562149279298550198026084385),(27,111611974221965),(28,7674750846159474008204),(29,12214255649),(31,6287829258592954823239396564885526),(32,102815746965651),(33,9298172436875897438353),(34,9335174021313199620256),(35,15704653840),(36,121509860958363),(37,15705006261),(38,2028369718219765427300904573444102),(39,9187564045424062472386),(40,1080987069696835665),(41,123705729687699),(42,995394484165582994),(47,1085481321864765486),(48,123705729687575),(51,56829162303914597028922508728223662135),(53,15704752156),(54,7140004938915411448747889822990368),(56,1139534413803233425),(59,100066228879406),(61,299615645461810701747874029590),(62,7261657297508378042974403312410671),(63,94018043199622),(64,76473708761182573487054993),(65,623996742093014360709240455324),(66,12618117929805699014681),(67,708186330525489717430808944659),(69,12618009843414642122777),(71,68623707732133950399835851584589914146),(72,1917106),(74,7261716728910819203424703360581662),(75,92919940833326),(77,299612925378793142670347132953),(78,8633918487047965851782),(79,6957173539756478022558477596229657),(80,1116998273120780456),(82,1058469621718966407),(83,36572404367797585294180384),(84,106115422855214),(86,4766829272729370187430001906024479),(87,65289853400927223210492040),(88,36574175471421784959868953),(90,105563720744993),(91,1085491218274820249),(92,9335137992516180656288),(93,436899197472727065),(94,9335065925025665376409),(95,704545),(97,9335137998013403193390),(99,14351814606019314769930),(103,1491030),(105,11437274089914821189654),(106,118208171548817),(107,10994750418568285085706),(108,299616552525263421529146122272),(109,12987449133545797451801),(110,1950120765420855328),(111,121510599196879),(112,279794095989347741577211330592),(114,12987052816778924843040),(115,1134975279509544985),(116,1917121),(118,886437612163876186140134916160),(119,16980517037),(120,129206576603341),(122,842260551761535062),(124,76473228853040000707387482),(125,34155733486838724384120864),(128,1008893188419813409),(130,225322014140726817328243908630),(131,1916979),(132,15200662105624071036960),(133,4169401060404111015953),(135,129205167005742),(137,1022419930287661190),(138,9150427327159079993390),(141,1008911879848075288),(143,1139543212648317134),(146,76171477306278366437712079),(156,8486322008208714358823),(157,581901339336528359999671418926),(158,475423383278327734429534240801),(159,4543737650481146606024477597900833),(164,103669853607938883508887577),(166,623986462644401837423509233696),(168,129205166882862),(171,8671005645374336581678),(172,1400686012351053880),(175,23021416385294900060731287759221440807959687061530),(178,9335169499568207233057),(186,7626800098753644282063944331755574),(188,128452537762139101943423050),(189,1139534414675681425),(195,1916992),(196,11142914320168420458531),(198,98531328466168114862940166),(199,4206335084793312657414),(200,98967590600871),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(206,11031603344631304355874),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(211,911198831170329078187952701488),(212,2454451367623817491130020786528303),(213,864778000075456545),(215,98967590600750),(220,102815008792721),(221,102815948218414),(222,1013423728632242329),(223,1008911880117420065),(225,9150512885652033036366),(226,9150449851753615007760),(227,58639802094788840881594506),(228,1053925880050753565),(229,1080951332146298992),(230,138554169819160),(232,36574286084320138245832736),(234,864778000343892001),(236,279803768576604373966018437152),(237,8486466157489234174016),(239,98967590600829),(240,9150593972440189042721),(242,34155991763780352531103776),(243,9150449851754554531870),(245,10994736881380184383498),(246,102815948431406),(247,129205569691694),(248,1917123),(250,9150666030035837517881),(251,106394327265887860229415000),(252,1117015858930720855),(253,8707800057076181770287),(255,139103456157864),(256,583966414772609378673503750622413647503383),(258,76473708761182572614697112),(259,123708950913169),(260,9150670557827942711496),(261,76473745654670719161221198),(262,117270269065098162682298440),(263,9335156015710917484738),(265,9298240006267967332398),(266,76473708761182573151404201),(267,132502560841774),(268,132503701921838),(269,93696215596118192817561625),(270,132503030800430),(271,1139543212648358094),(273,873801144060690566),(279,132504104607790),(281,41210936217157393979016444960349552672),(282,1085497266461548689),(283,557134680053386916845965181064),(284,7084346956007787855919),(285,1859763),(286,97318121644078),(287,8486434630092149047342),(288,1035927981262946350),(291,8670987641421523140654),(293,129205166981166),(294,41210936217151951820151936521968410656),(299,87971601784979),(300,279794095952431733781381193750),(305,11289920815357093109778),(306,1053922586415644763),(308,128658295873575),(309,1058448728715903022),(310,123705729687687),(311,1022418831782789166),(315,7084346955458032042031),(316,1135033562148757543),(317,869287647553724462),(318,139104060448981),(321,2765619107595204950145381918234197714673066010),(322,1080969473349263407),(324,215),(327,132502493650990),(328,1787947744971800582),(329,5571209475026080645152),(330,7084391982655930638369),(333,123617129618052973334986786),(334,842260001468039198),(336,37480722275694266527842348),(338,37783396411920546149957657),(339,4464404830053416091680),(340,1008911880117485601),(341,100065758928919),(343,71031734548761351169884206),(344,76473450479729097831481391),(345,604187585622731814663048880192),(348,614076596982460081380659560600),(351,8634112168222034051118),(354,8855473096552094556231),(368,8855301933377975492641),(373,1035930730847363118),(376,1824012830304206920),(381,963870386419859479),(382,1058448726903808046),(386,7626493056676983223126425174900808),(387,1823983689890258962),(388,7158178967747667476526),(389,1695939),(391,106113543643271),(393,11142342363015744405542),(394,14942371661443848871953),(397,76170591641843556288233520),(399,249),(400,1085491218744606873),(404,911198830801286066893874798640),(409,9335106467318923387074),(410,1139513520666378273),(413,9187491972433707212945),(414,10551929453568162258970),(415,115),(421,708172733762614003680923615263),(423,9150296712869919252510),(424,11806681854848652394528),(425,11437526309087280939033),(427,1139543212648169641),(428,1139540463869198506),(429,1013430875927601309),(431,1085496715766095918),(434,1058472370632253579),(435,183),(436,871584749544235018415329902624),(437,231),(440,11409891374),(441,279805884528870633537433624608),(442,129205569806382),(443,2398324453952576544793),(444,299615645498780756036223762457),(445,13909592664853031796768),(449,1085492319867273425),(451,1008892088102395920),(452,91277921235013572783104045),(458,12986944727088460570656),(459,711654512695975969),(460,12987052816778052313120),(464,557139516236325778716399738913),(468,138554170409056),(470,1117015860944019485),(471,1085484072456282306),(474,87421443252359),(475,5030631862445970836595770831593519),(479,2007267),(481,36573585072016539659739153),(483,103367622153040725921095702),(486,8265136755452319170704),(487,5030631860934444735308793803636880),(488,11474419802734741610528),(492,11437373169657520209951),(494,29319845722928921377816598),(495,7084261378266736893985),(507,1819518576525467666),(508,106394770293986003725320208),(509,96722736381093845670412320),(510,138549069479983),(511,255035295166715121084143968278),(513,106113543618705),(514,139100435169308),(515,1008911880318812193),(524,9335065925025665384601),(528,9335065929974340403360),(529,1139534415615557826),(531,1013429226861772953),(536,8892344074404669964448),(538,98968060395688),(539,6899901992032109551670),(540,76473708761182573084483798),(553,138553498763357),(559,1013416579323601041),(560,6899893026069574566044),(562,98967590625448),(571,9335065929973467701393),(572,9335137992516784636064),(580,1859799),(604,139103254675552),(606,9150512907648506642489),(622,106115422740637),(628,11409866798),(632,138554169868318),(656,13724936101522781667380),(679,1085497266461343889),(680,1116998272919207993),(681,1008905284121591904),(696,129205167063086),(700,1035945575932575878),(702,3416349),(708,34155991687204313848217632),(709,26599578080273431238426646),(710,3547439),(711,3285257),(715,3449113),(717,138552289910815),(719,3383583),(721,16926990787607296603275286),(723,279794095952418218034696757270),(728,3318087),(736,2892087),(737,26296202859679909463449626),(738,702645114417979425),(747,3547457),(753,1035908187906162790),(757,927847086958313519),(764,197366699720752),(771,1080944184179867760),(777,4464580488581832179744),(782,11142297321521979711530),(784,1116972981198831736),(796,927841589400092719),(803,1445717610041311280),(828,138554170064950),(839,54408008319310178454085665),(848,102816485294234),(873,7600923336367873310753),(879,8486430102296889712670),(885,109412145684615),(887,819735405792378934),(893,702645114417717281),(903,299615645461891771489036132384),(905,596758433233301074223644999712),(917,123707608785053),(918,128656753606794),(920,1058470171071824010),(921,1013430876330262673),(922,106114214731921),(923,12483739702),(997,15705161806),(1024,15705309280),(1045,96768365748270),(1046,16644915320),(1047,2064618),(1060,3383655),(1061,2941249),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,69518842983037269615321177),(1068,871584749913088801011032358944),(1070,129206509478033),(1072,3449209),(1077,34155991763778153507848224),(1078,3383599),(1080,123160135016604),(1088,8855473062466563088465),(1092,3547423),(1094,11806425149669892284448),(1096,869295894964723857),(1098,87971601784967),(1099,1917114),(1100,1008911880251637793),(1101,106393368057717874364260432),(1104,123708951281809),(1108,123708011438230),(1116,3514721),(1117,2892097),(1121,1134987379708313724),(1126,3383607),(1129,19647073926779507122053142),(1134,3383639),(1137,9150593984536427307062),(1139,9150593972441799458873),(1141,102815075917963),(1143,842260551895662682),(1144,102815008735371),(1149,1035945575462789254),(1152,9150670557827942449320),(1154,3481969),(1157,11806208971939372072977),(1159,1035877396009836583),(1168,7651115062),(1171,36573843362457421347078166),(1174,12987052816778589241376),(1177,13208332681418425950255),(1179,129207784136843),(1181,96718529974000387191210001),(1183,1139543212648317098),(1186,299615645646426766220542205984),(1187,1139544862318485724),(1200,1085491220020134095),(1202,11812552750),(1205,3449191),(1207,927847086018789423),(1219,47153715432770366409023521),(1222,123705729695889),(1225,1085481872358973600),(1227,12986944727638752886809),(1229,819734300642893855),(1231,16108044400),(1236,3579082729848245190685),(1241,711654513233231905),(1245,102815075917981),(1246,67707557569739948162424879),(1247,1085496716705767594),(1254,931043344219167655751412547668),(1258,10671570977),(1265,1008919575893114927),(1266,963870386017198219),(1269,2454411750218014255928607238258705),(1270,3514711),(1271,3579082729848245256224),(1275,8486511180284925698087),(1276,26296534905579585849786399),(1282,1080977169931173935),(1283,86871082917935),(1284,1085491219281461295),(1285,13825450062),(1286,16913121358),(1288,16913399920),(1289,12617969311018801094687),(1291,16913268832),(1292,138550679658550),(1293,16912924726),(1294,16913317990),(1295,16913006656),(1303,102815008759955),(1304,7084391984856363483200),(1307,1008911880251736097),(1309,1135030814645682332),(1310,8264857502583775559738),(1311,123705729687702),(1315,1139543212648366256),(1324,138553297805468),(1328,12987016787981905813536),(1329,16912728094),(1333,15704768542),(1339,9150404799260976144438),(1340,1117015867252736089),(1344,127004197142558),(1349,108202698242195238399959087),(1352,9298194954321929101383),(1353,8634112172072002207878),(1358,8265069192108837552161),(1364,711654513434615946),(1365,124806650757288),(1367,9150548930945954291766),(1370,4464580488031405129753),(1374,8486430115490425069607),(1375,9150620988537844391975),(1376,1085495067438088337),(1377,11437373169657520111647),(1379,1441214007527989280),(1380,87421510426759),(1381,26296534901072137126412313),(1390,1013428677307007121),(1391,702640713217318928),(1394,1053956123466481799),(1410,1139543212648169648),(1420,138555110015096),(1422,1441218405574565920),(1423,16913465464),(1425,1135043453593067613),(1426,37783396393906147640672288),(1428,16912613392),(1429,9150666047630171045977),(1430,129205167022126),(1431,11812519982),(1435,1417262),(1437,1117005965338992671),(1438,3210026233041166532633),(1439,16912678936),(1440,864770297587687455),(1449,4888645084745856537483413293563936),(1455,106692167985821077882535953),(1456,96723215973965195295186976),(1457,1080977170870698031),(1465,927827288299634705),(1467,36573585126071831024295968),(1469,927827294809350172),(1470,74961702814824861019668632),(1473,86871888846983),(1481,702645110793838625),(1482,8264983604474263158880),(1485,138554573144176),(1486,113643491624268673533354039),(1487,15704965174),(1493,96723215973969593341706272),(1495,138553498271835),(1497,864776896872423488),(1503,15705358438),(1505,138548129161247),(1512,15704719384),(1523,864778000343957537),(1525,1581239),(1528,1008911880251195425),(1529,1917111),(1540,14905527722240192970804),(1542,106114751733806),(1543,8486466127797655748697),(1549,299615645461891771488432029721),(1551,648567828726947869),(1553,842260551761551505),(1558,8486322008206566809616),(1561,8855473083357954695207),(1564,2292130182306663800595177550299156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1d658e88bb00d9 0x19c204cc8b900d9 0x1ac2051c6c102a6 0xef41c740cb983e) (w 0x3fe0b489e481c7 0x225a081c2f10c61 0x5a40984007800e 0xf3c231835a821b)) (q (w 0x47614481370df6 0x4a634a814f0d75 0x2b041de8023071d 0x4b619580e28047) (w 0x2f9a003c0070e6d 0x4dc20c81ab02f6 0xe14027820a825f 0x5060ec824c809f))) (q (q (w 0x1a094c1290f1d 0x534413400786ce 0x55615d8006829b 0x1a0abc157000d) (w 0x2b43f0415b85a2 0x1d5c14486e103ea 0x1a0b1c00705de 0xb2c003415182a2)) (q (w 0x5de16a800682cf 0x1a0bdc2d3000d 0x88c003417d965a 0x46608c80068303) (w 0x1a0c1c2c7000d 0x44400341998586 0x45e08b80068223 0x1a0d2c2cf000d)))) (q (q (q (w 0xb2400341ad85b6 0x75e0aa81ea8383 0x1a0f1c15504c5 0xb0400341eb83da) (w 0x7ce16c800683db 0x1a0fac2d7000d 0x1cac00341fd91de 0x84621b80068417)) (q (w 0x28f2020c041000d 0x28c4003422182aa 0x8a651780068447 0x1a118c247000d) (w 0x6ec00342438496 0x9165ca80068377 0x1a123c2cd000d 0x23c400342499846))) (q (q (w 0x44e08980068497 0x1a128c9bb000d 0x1184003425389ba 0x986135800684b7) (w 0x1a131c35f000d 0x15c400340f581ea 0x30e061800684cf 0x1a087c10f000d)) (q (w 0x2a4003426b87f6 0x7fe0ff80068153 0x27a0e3c1c7000d 0x274003409f82aa) (w 0x9c614e8006813b 0x1a025c04b000d 0xabc0034287866a 0xab61758006853b))))) (q (q (q (q (w 0x1a109c213000d 0xbf400342af86ea 0x2e0058006856b 0x1a08ac115000d) (w 0x9400342b78d42 0xa5614a8006804b 0x35a15dc309000d 0x86400340d782aa)) (q (w 0x6e60dc80068433 0x1a15ec8eb000d 0x2b400342c18696 0xfe0aa803e800f) (w 0x6ba008c1550021 0xadc59b80ad86e2 0xb0e11e882a82ab 0xbd43a0833d0d99))) (q (q (w 0x2262163c5d71112 0xb261318217842e 0x536404814d0fa5 0x2e72165cae5165d) (w 0x5c258809706f6 0x2efc15d8465053e 0x267c5cf81870512 0x5f40f5800b0096)) (q (w 0x28da005c17d105a 0x20020f5c15b035a 0x2e0f5817d0016 0x13a40f980970321) (w 0x10415b81c1032a 0x5a005c2ad0016 0x29ac144829f13f2 0x1e3a00bcb9f030e)))) (q (q (q (w 0x54400b404182c6 0x5e0e0825f022a 0x25e005817d105d 0x2c417823b0425) (w 0x402005c0970382 0x24204bc397027e 0x2c0be81158306 0x58e15780e8827f)) (q (w 0x60e0ab81ad1705 0x6460bb81f30159 0x287c309829f1435 0xa242588019082e) (w 0x940208183143a 0x1060058163027e 0x2c02081990121 0x2a40d280968083))) (q (q (w 0x4f4165409782ce 0x28dc44c83df02f6 0xabc50f4097812e 0x7ac531814b0153) (w 0x2c1568041012e 0x25e49b82308083 0x7fa09ecb2314c1 0x4f209fc097021e)) (q (w 0x167c25e829f0c02 0xa2400c833d000e 0x298c50d82af143e 0x2c07e813f1422) (w 0x170c00c413d8082 0x29ac144825f053e 0x20b40488187173e 0x2c07e813d027f)))))) (q (q (q (q (q (w 0x17dc21f8178827b 0x9c406483c707ba 0x226420b839d065a 0x345f882e1153a) (w 0x2aaa006c0bf03c2 0x5140b38b3f04f6 0x3a4531809703de 0x4dc01d800d02b6)) (q (w 0x360058041027a 0x239c3c280070031 0x1d34400815b0512 0x122410940418db2) (w 0x1fa40208bae827b 0x9fc0794041801a 0x154c0558801056a 0x9140dd80310586))) (q (q (w 0x56c0158a371132 0x2c0208baf026e 0x90a005c00d0fd2 0x2a006c4a10362) (w 0xad4089400b863e 0x3f40a840319552 0x5dc05640418256 0x1c06740ab82fa)) (q (w 0xabc003c783053e 0x57c00c412b8e96 0x156c15787950512 0xcfc0aa812b01fa) (w 0x9400582190156 0x8640558a6302fa 0x2c164831f0016 0x124130412b82fa)))) (q (q (q (w 0x137c061823b06b2 0x11ba024c17d127e 0xe5410080c7041a 0x22e402080650732) (w 0x9ac2e685d50b3e 0x1f4c41d8795053e 0x1d7438c87f91036 0x1d2c00387f680cb)) (q (w 0x12453180650ab6 0x285c005812b055e 0x2c095831f0092 0x2c0be82af042e) (w 0x604147825a800f 0xab4048804b035a 0x20bc00580070432 0x2a4a003c367000e))) (q (q (w 0xa24156872d0dd6 0x12614f826a8017 0x56c0d382190155 0xc14e838f0726) (w 0x241402480a9070a 0x226c30586050bae 0x259411280770512 0x90415a8133004a)) (q (w 0xa741c7839302fa 0x12600383850006 0x1243f484b9175d 0xd42024c17d06e2) (w 0x287c305829f0bae 0x285c0be8b1f01ca 0x43c0ff8453055e 0x5440888049012e))))) (q (q (q (q (w 0x1c144801900ee 0x9c08a81348093 0xab439682bf1526 0x19602480070512) (w 0x92a054c09f0109 0x97c56481810526 0x31e5bb81868187 0x1c0404786011135)) (q (w 0x2b7c2288455073e 0x1ac1da8895018e 0x30c0888119013a 0xcb420b80a917a2) (w 0x1f2c5df882d053e 0x640488187173e 0x124032833f0512 0x12440080070ad6))) (q (q (w 0x882024c049105e 0x4c444a8065852a 0x4dc0ad82510552 0x2c15a813a811f) (w 0x20bc15a81568017 0x12404781370266 0x2c0994007800e 0x1e1b380068017)) (q (w 0x54439680271525 0x9e14482ad026a 0x242003c31f000d 0x5e00b817d03da) (w 0x2ba024c17d0321 0x6bc0508363084e 0x2cdc17d8021014a 0xdc411f8243055e)))) (q (q (q (w 0x1c020813d02ae 0x124109803102fa 0x32018c2ad002e 0x25ac50e8a110962) (w 0x5f401280310b42 0x298c02482130902 0x296401e400d8092 0x614213823712c2)) (q (w 0xa045c180831552 0x2b410e827f02f6 0x26fc02f8965045e 0x5f400682190156) (w 0x361568017000e 0x960068115002d 0x36012800d057d 0xbd43c981db01d9))) (q (q (w 0x173400c82c70c36 0x89400c82c10b3e 0xabc1338a1b14c6 0x25c24080490512) (w 0x96006801701fa 0x55a010c0210485 0x874555817b1706 0x9410c809704ce)) (q (w 0x3f409f800d002e 0x56c097400d802e 0x20c0de81aa802f 0x5c09b805f04c6) (w 0xbfa012c007001a 0x59c1378aab181a 0xe82018c17d03de 0x2d408980a508ba))))))) (q (q (q (q (q (q (w 0x5c01282130062 0x5440068137000e 0x9611e81aa802f 0x9201ec1ad0169) (w 0x7d41378aab01e6 0x259409b817b024e 0x2d408982b50042 0x54400b80970062)) (q (w 0x5e006813702fa 0x3a405a81ad105d 0x3618f8017001a 0x2cdc12e40178262) (w 0x43c133838f0772 0x5c40b98385053a 0x8408a82be8043 0x1c156800b004e))) (q (q (w 0x234c50f4021801a 0x6c40ff8b3f0182 0x90c08788a9147e 0x65c4b282b5044a) (w 0x1dc0a88231022e 0x64003817d0006 0xe010800d0512 0x2f42012c1750ead)) (q (w 0x97c14f8b3d0186 0x1dc4168091030e 0xc00682890032 0x225413281fc804f) (w 0x45c08c800702da 0x9b45e84031801a 0x2e7c14f84b10136 0x2efc3e5809d133e)))) (q (q (q (w 0x64003882d030e 0x46400180210512 0x1e4a003c00d004e 0xa3c21a402180ce) (w 0x864048809d0096 0xc0138119000e 0x4dc00b4003801a 0xad409940078006)) (q (w 0xc400bc231032e 0x1c0058119022e 0x9e0068003026e 0x61c018c1c900d5) (w 0x45c0058017004e 0x4dc00381110232 0xd9c18f800d0006 0x7e418d400386d6))) (q (q (w 0x24fc0bb8aaa800f 0x80c0ce80d68017 0x28241de83f8801b 0x191a00bc38f0726) (w 0x8b41898ac7001a 0x62c0c486f2801b 0x10619588a0804f 0xd4c20e82a302b1)) (q (w 0x5e19580168093 0x752025c06f0005 0x4dc0198be70676 0x4d407f81308067) (w 0x2af4069868480bf 0x1ae0b7813080cf 0x5bc12a82b91121 0x261c110407797d6))))) (q (q (q (q (w 0x20e08b81110232 0x23e39983bb01bd 0x2d8a00ac1710029 0x8cc1db824d03b2) (w 0x29e41b5802b0aa2 0xc7c00182890032 0x1f0c05d87c4812f 0x22a050c06f0d0a)) (q (w 0x1b2436f86e5013e 0x2842b586750db2 0x25c1448019043e 0xc7c19f80030056) (w 0xd3c03781c28057 0x18e403780668117 0x2d8c44685cd119a 0x1b7438786e480cf))) (q (q (w 0x17ac04580670dc2 0x7fc08f40678aa2 0xbec1438067042a 0xac1b582890032) (w 0xae1b3831f0006 0x298c015804b1419 0x524010402b8056 0x962010c67f0f16)) (q (w 0x12c3e54067820e 0x1b7c054408b8056 0x6418f86e506d6 0x19d419f856b0512) (w 0x13c204bc4f10d92 0xac0458097050e 0x2752015c02b17e6 0xdac010408b8222)))) (q (q (q (w 0xa2400c831f0f26 0x4c2010c7410006 0xd9c01040978446 0x2860ae811a8043) (w 0x215415083890eb5 0x162442983e9068e 0x21641ce81d90652 0x24142e6886d045a)) (q (w 0x22342ea88b90ba6 0xb140548832814b 0x2943ab86950157 0xc1db833f049a) (w 0x1a541528832814b 0xedc05080a50282 0xa2400c8a7906d6 0x84264831f0aa2))) (q (q (w 0x30403340a18006 0x2b6345874d014b 0x76434280a50e8d 0x101c53c899f015a) (w 0xc7c2a882890032 0x8401580030142 0x11bc03e83688143 0x17541c988491172)) (q (w 0x112417983570b9a 0x6b44a382a903fe 0xc08f8481077e 0x282a03eca790042) (w 0x27b42078a91065a 0x2cfc060828d0b8e 0xc03e8279143a 0xdac53c80190aa2)))))) (q (q (q (q (q (w 0x1f6050831f0512 0x12041c982110039 0x1d7426f811f0e26 0x1d4c3ad874b054a) (w 0x1d3c3a3867b0e9a 0x8403e803b0dda 0xdac53c80190aa2 0x76050831f0512)) (q (w 0x1f2c5e8832d0151 0xdac03ecbbf105a 0x2e7c417833f0ad6 0xa2400c801d080e) (w 0x2b2a00ec02b063e 0x284413c8b3f045a 0x16ec2c7802c8143 0x9cc04481e301d6))) (q (q (w 0x1cc23b84131872 0x22342e88597067e 0xde425b81390006 0x2af40da8abf0366) (w 0x2ac116825911a6 0x15ac001833f0182 0x22344258a8a805b 0x1a6434a86910962)) (q (w 0xc050802d0d0a 0x240423b8276805b 0x85410280ef0016 0xa2039c00309be) (w 0x8941158b2902e2 0x304001827911a6 0x640168073167e 0x74010836b0512)))) (q (q (q (w 0xa618f802b0aa2 0x1adc356832d00f5 0xb605f814f0182 0xb434281a90d21) (w 0x11dc09481650826 0x84015811d04a2 0xb600180bf026e 0x1f0c3fb84b10135)) (q (w 0x39c5088a1d0ab6 0x29659f809b817e 0xb62a8801d005a 0x39c2ad820b1725) (w 0x2cfc015801d0042 0xa241b5802d00e6 0xc7c00e802b0052 0x306c1448aae8053))) (q (q (w 0x1d6c33d803b0006 0x9f41c18712805b 0x29dc50c84df023e 0x1d2c01687571242) (w 0xec3ad836b0ea6 0xcfc18f85510052 0xc200ec01d0042 0x74010802b04a2)) (q (w 0x1f45cf4021826e 0x742b582890032 0x20bc18f833f06d6 0x761b38021003a) (w 0x19fc3c280bb0f05 0xd9c00c80218d9a 0xa3421e890e8053 0x22e4206802508de))))) (q (q (q (q (w 0x175446688dd10c2 0xae00c85cd0ba2 0x30cc05d80f91569 0x1d5c34a88331042) (w 0x2eac44682250dc2 0xbec00c83b70056 0xa418f855114f2 0xa241b583670006)) (q (w 0x1e2c05887928053 0xb633f87410f1e 0xf94043830707ed 0x74436e8691081a) (w 0xa3455f81b7181e 0x165c01380250516 0x21b446688dd10c2 0x22342e685d10b3e))) (q (q (w 0x154401682fb045a 0x10433540258032 0x1a54419805d0152 0xc7c01286e10eae) (w 0xc14480190052 0xdac2b5833f06ce 0x2afc1bb4025803a 0x2c1438982250eb6)) (q (w 0x1d4372402789be 0xa626f86c90db2 0xef433180bb0cc1 0x2d4c3244027804e) (w 0xa402e80270d32 0x6426f8a790042 0x118c0c240278aa2 0x2e44b08209046a)))) (q (q (q (w 0x13c10280270772 0xdac01284df0512 0x9600e83670006 0x9a4416825f054d) (w 0x1d32013c0030036 0x9c33d874b0176 0x9400c802114d6 0xd9c18f828906d6)) (q (w 0x2f44054882c8043 0xe3c1958b9f067e 0x6418f80210666 0x741b380250512) (w 0x2e6a010c2870ad6 0x960e6800300ce 0xdda013c021143d 0xc59f822d04f2))) (q (q (w 0xffc36e40319436 0x8b401886750d92 0xc600182fb1422 0x10444998093031d) (w 0x17ec30d838f0656 0x168c1de806900c6 0x287413c8b290022 0xc02e833f06ce)) (q (w 0x8426480311436 0xa2417d801906d6 0x741b3831f0aa2 0x36c1c74031804e) (w 0x171c19583a91172 0x97c1ec858b024a 0x2c640e6801b083a 0xbec0188679004a)))))))) (q (q (q (q (q (q (q (w 0x154401082890032 0xd9c18f836b004e 0x6e0108a63003a 0x6c0108143167d) (w 0x6e0108a63004e 0xd9c001802d019d 0x265a010c36b063e 0x171c28e88b90566)) (q (w 0x643c283530092 0x1e0c010828900e6 0xc7c3c9867f0036 0x1d041b5878b036e) (w 0x287c0c3800306ce 0x86c2e081f68043 0xa1441088330372 0x3040158bab111a))) (q (q (w 0x29e400d80210aa2 0xc18f836b076e 0x961b382890032 0x1a6434a870f0d21) (w 0xdac0018a79004a 0x841b3831f0aa2 0x169c41940258512 0x16c40c64027957e)) (q (w 0x2241f383f7036a 0x96446981d1096e 0x30411683791872 0x54142402b883a) (w 0x10340158c3311a6 0x9c20e80a9013e 0x154400d80030182 0xe141b3836b063e)))) (q (q (q (w 0x56010833f003a 0x9d4290836f0205 0x106c20a858901b2 0x251438784b1014e) (w 0x1a54348822d036e 0x9400a868d0d32 0xdac00182890032 0xcfc1b3831f0aa2)) (q (w 0x234a00ac56b0042 0x9655f866f0456 0x233445c821b06d1 0x1c4c2e685d50726) (w 0x137c0608025163a 0x1d434540258032 0x6453c80250d32 0xa24040807309be))) (q (q (w 0xc7c2a8801b0006 0x74010836706d6 0xf0c3a64015802a 0x194c38983930772) (w 0x1c3c3ab808109be 0x1d4c3ad8289155e 0x154400180150cf6 0x741b3836b063e)) (q (w 0x2cf400c40158042 0x24412f828906ce 0x9600a802117a2 0x540128367173d) (w 0xc05080ce802b 0x54010836706d6 0x1d6c53b870e804b 0x284450e80251242))))) (q (q (q (q (w 0xdac18f85510006 0x54010833f06ce 0x2ca40968084804b 0x234c2e3822b13da) (w 0x9e458f80c10436 0xa2400c8a1d167e 0xd9c1b5831f0006 0x9400a8021003a)) (q (w 0x5600a83671436 0x2e4022836b0059 0xd9c00182510552 0x2fc09b801b003a) (w 0x1bea010ca1f002a 0x4dc1288421011e 0x6c00a84070042 0x10c37d4025803a))) (q (q (w 0x101c010813704a2 0x9400e801b002a 0x166c00dc15b002b 0x7600d8a630006) (w 0x2842010c04b0fa1 0x12c4207805d002e 0x107455a85fb0c16 0x2c7c59f82790022)) (q (w 0xaac19f8003143a 0x6c18f82890032 0x545f5801d06d6 0x6c50d801b14c6) (w 0x86a00bc01517d6 0x2cfc2298a1707a2 0x56c00c8a1d163e 0x2fac001836b0512)))) (q (q (q (w 0xc7c00a801704a6 0xee41968a0c8037 0x12c44f68a11081e 0x2ad45be841d0b8e) (w 0x28ec58f80c106a6 0x6450e8b3f04f2 0xdac18f828902b6 0x5cc1298beb0006)) (q (w 0x5c00d801d802a 0x5c0ad8a1a802f 0x40200bc01517d6 0x6e00b8015034a) (w 0x292012c1670029 0xf2c12782ff052e 0x2df4012825b0776 0x4dc4d98a3b048e))) (q (q (w 0x5c144803b02b6 0x6c1b5831f17d6 0x6e00a81a5002a 0x2cfc58f82a30135) (w 0x59c34740258076 0x15c00f8079049e 0x100c035885d0106 0x17141238025057a)) (q (w 0x2fc09b8003076e 0x5c00d825302b6 0xc7c1b5801517d6 0x30419683dc803f) (w 0x285c5068b3f143a 0x9544c980230726 0xec05f813700ee 0x94c5f5845306d6)))))) (q (q (q (q (q (w 0xc7c53c815b0036 0x5400f80170512 0x7c2e28a16803f 0x5c00d825302b6) (w 0x5c01d801d002a 0x3a400d801517d6 0x2d8c0014015802a 0x6e2e68ac6802f)) (q (w 0x1b9400ec4170e1d 0x79c36c86dd0dc2 0x2c944f7401f8d9a 0xfc19e4023882e) (w 0xcfc001859f119a 0x116407d40258192 0x6e012801a804f 0xae0018a1d1422))) (q (q (w 0x182c509843d01c9 0x32420b80110bf6 0x1e2c3c182890032 0xcfc3a087850f26) (w 0xb618f836b0006 0x1bc4668abd0519 0x2cec14f888d0b9a 0xc00d88248063)) (q (w 0xfe22080e48037 0x22e419e87ff0fde 0x17342ea859f004a 0x6400d829f111a) (w 0xb418f836b0512 0x112c182401b8006 0x374305864101ca 0x238c1b983a70746)))) (q (q (q (w 0x1d6c25882890032 0x6c3a6874b0ea6 0xdac001833f005a 0x33a00dc56b063e) (w 0xdac18f801b003e 0x94084401b8006 0x208400c82830882 0x20cc59587f31006)) (q (w 0xcfc37082890eae 0xa240158018803f 0x6c5318a1b143e 0xd9c18f836b003e) (w 0x7e18f80208037 0x1bc2ea80990f89 0x18e426f829f163a 0xc1448019003e))) (q (q (w 0x174040866e803f 0x2b0c03689f68043 0x17342ea88cd1172 0x9626f829f163a) (w 0x1d3420284511351 0xc7c14488e30e96 0x8ac2a786528057 0x84012802b044a)) (q (w 0xb400f82890032 0xc7c1b584df0006 0xa4067401f8036 0xc7c00f86cd03ce) (w 0xfc3fc401b8036 0x442d180230c16 0xcfc00180c9053e 0x9e458f8a1d1436))))) (q (q (q (q (w 0x6450f8003142e 0xc7c00d836b0512 0x461b3801b14c6 0x137c10a82391201) (w 0xdac00a80710006 0xc01880168037 0x3bc00d40178192 0xc0388b408037)) (q (w 0x7e0088a1f002a 0xa2400c801b002d 0x7c18f801106d6 0xc31c80030b36) (w 0x714082864a802f 0x32402e8661185a 0x1c40de82890032 0x6e1b580150006))) (q (q (w 0xeec078842715b9 0xc5e1801502fe 0x4418f80170036 0x54038899a802f) (w 0x4400b8a1b0006 0x78c0cd81d6802f 0x414885bb0b66 0xa3402d8059011a)) (q (w 0x173443688cd0c3a 0x79c372890b014e 0x1c4326822b063e 0x1b0c00884c9002a) (w 0x2a0436e81b70d9a 0xc00b86c9067e 0x61b3801714c6 0x5e50f8011807a)))) (q (q (q (w 0x5c0a58011142d 0x460088a630002 0xcc0178a070da5 0x2d400881370006) (w 0x117c36940178002 0x4400a800300de 0x2ca200dc001016a 0x6c00a81ad040e)) (q (w 0x440d68a1f028e 0x25200dc001016a 0x6dc11685f9037a 0x2a0436e81e70dc2) (w 0x2dc00b801b0d9a 0x2d41b3803b0022 0xcfc00180010512 0x460c38001802a))) (q (q (w 0xa7c00c825f13f1 0x4441682890122 0x45cf831f0002 0x20ba008c00114d6) (w 0x4405a81ad0002 0x181a000c00117e6 0x141da81cb00be 0x460b08250800b)) (q (w 0x5200bc251037d 0x65c398401b821a 0x5200fc1190326 0x105c49340218022) (w 0x2cc0db84b1053e 0x188404b80f5000a 0xaf411085e30dde 0x92406a81330262))))))) (q (q (q (q (q (q (w 0x540018169076a 0x792002c36b0002 0x195c25883ab1766 0x1e143c587930f1e) (w 0x64a011c003050a 0x5409a81c1019a 0x163400640258302 0x16430581d30532)) (q (w 0xeb4238810b03ca 0x1c5455f86bf0cde 0x199a006c75b102e 0x12c42eb87531276) (w 0x105c496886b0c16 0x71400e400d801a 0x3444083ab0cde 0xc54604400d850a))) (q (q (w 0x3842c483eb04ea 0x1ffc4fb80d90e1e 0x201c47388510cc6 0xcfc00687fb0e9a) (w 0xa2400c84c90ad6 0x1414280210046 0x41b58003063e 0x1aec22889ea803b)) (q (w 0x200c595866b1066 0xa2400e87f30eae 0xdac00180050046 0x760008021063e) (w 0xed409881190139 0x8e000801502d2 0x9a45cf825f014d 0x61c014c091105a)))) (q (q (q (w 0xc7c00e8023050a 0x9200ec36b0006 0x2dea015c01f00be 0xc01380150022) (w 0xa240a689e3140a 0x74000805112de 0xc18f800506d6 0x58444a8024804f)) (q (w 0x2842012c0150222 0x287c0128a17001a 0x9c144801906ca 0x4264831f000a) (w 0x1600e836b0006 0x16002801d105d 0x141da80650035 0x4dc00b8001002a))) (q (q (w 0x52002c001000a 0x9241da802b01aa 0x360008023002a 0x23ec0d080370071) (w 0x38c1de82bd0af2 0x92400680d50372 0x400a8169076a 0x822006c00506d6)) (q (w 0xefc4a38871079a 0xc7c01084df023e 0x156c00340178002 0x444b78b290456) (w 0x5c1448019029a 0x140008015063e 0x1e1b58003001a 0x20041158387018d))))) (q (q (q (q (w 0x1c4168b9f0052 0x644b780010042 0xdac006831f0512 0xa6c31940078006) (w 0x12bc1f0854d139a 0x89c0fd8a47075e 0x15ac19f8003044a 0x774523401189be)) (q (w 0x128406884af01ee 0x12040cb8055006a 0xd640bb800b0452 0x4430e81e909aa) (w 0x180c2c6884910c2 0x105c072860b0c02 0x1e4c5d980ef036e 0x1d043c2878b0cae))) (q (q (w 0x5400186f30f0e 0xd9400c8021001a 0xa2421c84df06d6 0x140038001063e) (w 0x251c10782b08017 0x9cc02640118006 0x31407e81210246 0x29c14681cf038e)) (q (w 0x26f44fb84b900b6 0x201c47386b30cc6 0x11c43fd87050e9a 0x1754466857d1172) (w 0x2c5b085cd0b9e 0xd9400c80150006 0x8241c984490512 0x84006801110e2)))) (q (q (q (w 0x137c0038001063e 0x11a002c36b000a 0x61c005c0290456 0xdac001831f000a) (w 0x4650f8005801a 0x156c0728b5f0eb9 0x105c012831b08a6 0x2ca458f8a170456)) (q (w 0x4418f800d0006 0x1414483650032 0x20bc000800706d6 0x22c0df4005800a) (w 0x16000800d000a 0x2f4038896f0005 0x1e0008005002a 0x28fc09880d1003d))) (q (q (w 0x2f400a816d00a6 0x360008005002a 0x460b6826d012d 0x11e4211842d0861) (w 0x2c4b740178642 0x2f418f800d06d6 0x4002800300e2 0x444176400b802a)) (q (w 0x64c0d081a30382 0x3644a82bd0302 0x140b680530016 0x2dca005c0150002) (w 0x18403d401982a6 0x19ac32e8667065a 0x5403880bf0032 0xc1b58007053e)))))) (q (q (q (w 0xc7c0d681650076 0x5c0058001000a 0x54000800502da 0x20bc00f898c800f) (w 0x5e00a8053076a 0x82c051855b0195 0x1c00b80150022 0x1e00080050016)) (q (w 0x5b400380bd0019 0x400a800500a6 0x160ad800186ce 0x1cd4123816704b5) (w 0x40d280150002 0x141fe8002800f 0x77c4614003800e 0xaf40d0819f0346))) (q (q (w 0xc0b5830f04ae 0x60008015000a 0x2400040038622 0x1e0078000800b) (w 0x1403f80130001 0x1cc40f84005800e 0x1400380030002 0xc18580008007)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h7 h59 h61 h94 h95 h109 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4136,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1075,(R u98 Z2163 98),Z3758⟩,⟨(R Z404 u71 71),(R u94 (R u82 Z1331 82) 94),Z2488,Z3926⟩,⟨Z620,Z1659,(R (R Z2907 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z822,(R u98 Z1948 98),Z3325,Z4068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2240,Z3823⟩,⟨(R u65 Z449 65),Z1403,(R (R Z2616 u55 55) u59 59),Z3943⟩,⟨(R Z694 u30 30),(R u98 Z1737 98),Z2990,Z4019⟩,⟨(R u82 Z902 82),Z2021,Z3463,(R Z4084 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1214,(R u61 Z2286 61),Z3864⟩,⟨Z522,(R u94 Z1478 94),Z2691,Z3960⟩,⟨Z782,(R u34 Z1800 34),(R u123 Z3068 123),Z4035⟩,⟨Z950,Z2052,Z3572,Z4103⟩⟩,⟨⟨(R u7 Z310 7),Z1247,Z2370,(R Z3908 u109 109)⟩,⟨Z557,(R u94 Z1540 94),Z2782,Z3977⟩,⟨Z804,Z1877,(R u63 (R u61 Z3136 61) 63),Z4051⟩,⟨(R u82 Z1009 82),Z2117,Z3641,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2174,Z3763⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),Z2538,(R Z3930 u109 109)⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R u61 Z2918 61),Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,Z3335,Z4072⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2255,Z3830⟩,⟨Z486,Z1426,(R u123 Z2634 123),Z3947⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),Z3003,Z4023⟩,⟨(R u82 Z909 82),Z2030,Z3493,Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1218,Z2329,Z3895⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),Z2700,Z3964⟩,⟨Z786,(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨Z962,Z2056,Z3579,Z4108⟩⟩,⟨⟨(R u7 Z317 7),Z1274,(R Z2380 u109 109),Z3913⟩,⟨Z588,(R u94 Z1546 94),Z2793,Z3981⟩,⟨Z808,(R Z1903 u109 109),(R u63 (R u61 Z3140 61) 63),(R Z4055 u109 109)⟩,⟨Z1023,(R u34 Z2128 34),Z3680,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3774⟩,⟨(R u1 Z423 1),Z1370,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),(R u123 Z2940 123),Z4011⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3359,Z4076⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,Z1197,Z2266,Z3848⟩,⟨(R Z510 u66 66),Z1437,Z2652,(R Z3951 u109 109)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1777,(R u127 (R u123 Z3050 123) 127),Z4027⟩,⟨Z917,Z2041,Z3517,Z4095⟩⟩,⟨⟨Z275,Z1226,Z2333,Z3900⟩,⟨Z543,(R u94 Z1530 94),Z2745,Z3968⟩,⟨Z790,(R u98 Z1837 98),(R u123 Z3100 123),Z4043⟩,⟨(R u18 Z981 18),Z2064,Z3616,Z4112⟩⟩,⟨⟨(R u7 Z322 7),(R u18 Z1290 18),(R (R Z2459 u47 47) u64 64),Z3917⟩,⟨Z603,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2805,Z3986⟩,⟨Z812,(R u34 Z1918 34),(R u94 Z3222 94),Z4060⟩,⟨Z1057,(R u34 Z2137 34),Z3706,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4150,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2230,Z3791⟩,⟨(R u65 Z437 65),Z1395,(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z658,(R u98 Z1731 98),(R u123 Z2953 123),Z4015⟩,⟨(R u18 Z891 18),Z2016,Z3439,Z4080⟩⟩,⟨⟨⟨Z185,Z4166,Z185,Z185⟩,Z1210,Z2270,Z3860⟩,⟨Z518,Z1444,Z2678,Z3956⟩,⟨Z778,Z1790,(R u127 (R u123 Z3057 123) 127),Z4031⟩,⟨Z938,Z2045,Z3543,Z4099⟩⟩,⟨⟨(R u7 Z303 7),Z1230,Z2345,Z3904⟩,⟨Z550,(R u94 Z1535 94),(R (R Z2752 u119 119) u125 125),Z3972⟩,⟨Z794,Z1852,(R u63 (R u61 Z3126 61) 63),Z4047⟩,⟨(R u82 Z999 82),Z2077,Z3620,Z4116⟩⟩,⟨⟨(R Z400 u71 71),(R u18 Z1308 18),(R (R Z2482 u111 111) u128 128),Z3922⟩,⟨Z616,(R (R Z1632 u30 30) u64 64),(R (R Z2883 u55 55) u64 64),Z3992⟩,⟨Z816,(R u98 Z1937 98),Z3318,Z4064⟩,⟨Z1065,(R u98 Z2152 98),Z3722,(R Z4132 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4137,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2166,Z3760⟩,⟨Z405,(R u94 (R u82 Z1332 82) 94),Z2513,Z3927⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),(R Z3998 u109 109)⟩,⟨Z823,(R u98 Z1950 98),Z3327,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2242,Z3826⟩,⟨Z455,Z1404,(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨(R Z695 u30 30),(R u98 Z1739 98),Z2992,Z4020⟩,⟨(R u82 Z903 82),Z2025,Z3465,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1215,(R u61 Z2293 61),Z3866⟩,⟨Z524,(R u94 Z1479 94),Z2692,Z3961⟩,⟨Z783,(R u34 Z1810 34),Z3071,Z4036⟩,⟨Z951,Z2053,Z3575,(R Z4104 u109 109)⟩⟩,⟨⟨(R u7 Z314 7),Z1260,Z2371,Z3909⟩,⟨Z562,(R u94 Z1541 94),Z2783,Z3978⟩,⟨Z805,Z1881,(R u63 (R u61 Z3137 61) 63),Z4052⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3649,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 (R u82 Z1107 82) 94),(R (R Z2191 u47 47) u59 59),Z3764⟩,⟨(R u1 Z415 1),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨Z643,(R u98 (R u65 Z1689 65) 98),(R u61 Z2919 61),Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u71 71) u111 111),Z3337,Z4073⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4159,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1190,Z2261,Z3831⟩,⟨Z497,Z1428,(R u123 Z2635 123),Z3948⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,Z3015,(R Z4024 u109 109)⟩,⟨(R u82 Z912 82),Z2031,Z3496,Z4092⟩⟩,⟨⟨(R u65 Z239 65),Z1222,Z2330,Z3896⟩,⟨Z532,(R u94 Z1527 94),(R u61 Z2705 61),Z3965⟩,⟨Z787,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),(R Z4040 u109 109)⟩,⟨Z967,Z2057,Z3613,Z4109⟩⟩,⟨⟨(R u7 Z318 7),Z1280,Z2435,Z3914⟩,⟨Z590,(R u94 Z1551 94),Z2794,Z3982⟩,⟨Z809,Z1905,Z3177,Z4056⟩,⟨Z1048,(R u34 Z2131 34),Z3683,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1115 82),Z2223,Z3784⟩,⟨(R u1 Z424 1),(R u123 Z1383 123),(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨Z650,(R u34 Z1723 34),(R u123 Z2941 123),Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3385,Z4077⟩⟩,⟨⟨⟨Z173,Z4163,Z173,Z173⟩,Z1199,Z2267,Z3849⟩,⟨Z512,Z1438,Z2653,Z3952⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1778,(R u127 (R u123 Z3051 123) 127),Z4028⟩,⟨Z922,Z2042,Z3521,Z4096⟩⟩,⟨⟨Z287,Z1227,Z2339,Z3901⟩,⟨Z544,(R u94 Z1532 94),(R (R Z2747 u119 119) u125 125),Z3969⟩,⟨Z791,(R u98 Z1839 98),(R u123 Z3106 123),Z4044⟩,⟨(R u18 Z985 18),Z2065,Z3617,Z4113⟩⟩,⟨⟨Z353,(R u18 Z1296 18),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z612,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2859,Z3987⟩,⟨Z813,(R u34 Z1922 34),(R u94 Z3223 94),Z4061⟩,⟨Z1058,(R u98 Z2145 98),Z3716,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4151,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1151 u31 31) u55 55),Z2231,Z3792⟩,⟨(R u65 Z443 65),Z1398,Z2594,Z3939⟩,⟨(R Z666 u109 109),(R u98 Z1732 98),(R Z2963 u125 125),Z4016⟩,⟨(R u18 Z894 18),Z2017,Z3445,Z4081⟩⟩,⟨⟨⟨Z187,Z4167,Z187,Z187⟩,Z1211,Z2273,Z3861⟩,⟨Z519,Z1447,Z2679,Z3957⟩,⟨Z779,Z1791,(R u127 (R u123 Z3061 123) 127),Z4032⟩,⟨Z940,Z2046,Z3559,Z4100⟩⟩,⟨⟨(R u7 Z306 7),Z1232,Z2367,Z3905⟩,⟨Z551,(R u94 Z1536 94),Z2753,Z3974⟩,⟨Z795,Z1854,(R u63 (R u61 Z3127 61) 63),Z4048⟩,⟨(R u82 Z1000 82),Z2089,Z3632,Z4117⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1316 82),(R (R Z2484 u111 111) u128 128),Z3923⟩,⟨Z617,(R u94 Z1643 94),(R (R Z2884 u55 55) u64 64),Z3994⟩,⟨Z818,(R u98 Z1938 98),Z3321,Z4065⟩,⟨Z1069,(R u98 Z2154 98),Z3724,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2170,Z3761⟩,⟨(R u1 Z408 1),(R u82 Z1334 82),Z2525,Z3928⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),Z3999⟩,⟨Z824,Z1958,Z3328,Z4070⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2250,Z3828⟩,⟨Z460,Z1413,(R (R Z2620 u55 55) u59 59),Z3945⟩,⟨(R u94 Z700 94),(R u98 Z1740 98),Z2997,Z4021⟩,⟨(R u82 Z906 82),Z2027,Z3467,Z4086⟩⟩,⟨⟨(R u65 Z227 65),Z1216,(R u61 Z2295 61),Z3875⟩,⟨Z528,(R u94 Z1481 94),Z2694,Z3962⟩,⟨Z784,(R u34 Z1811 34),Z3086,Z4037⟩,⟨Z960,Z2054,Z3577,Z4105⟩⟩,⟨⟨(R u7 Z315 7),Z1268,Z2374,Z3911⟩,⟨Z564,(R u94 Z1542 94),Z2787,Z3979⟩,⟨Z806,Z1894,(R u63 (R u61 Z3138 61) 63),Z4053⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3665,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3765⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3932⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),(R u61 Z2930 61),Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3339,Z4074⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4160,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1191,Z2262,Z3832⟩,⟨Z498,Z1432,(R Z2643 u119 119),Z3949⟩,⟨(R (R Z771 u71 71) u95 95),Z1763,(R u127 (R u123 Z3045 123) 127),Z4025⟩,⟨(R u82 Z914 82),Z2039,Z3505,Z4093⟩⟩,⟨⟨Z249,Z1224,Z2331,Z3897⟩,⟨Z539,(R u94 Z1528 94),Z2732,Z3966⟩,⟨Z788,(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4041⟩,⟨Z969,Z2059,Z3614,Z4110⟩⟩,⟨⟨(R u7 Z319 7),Z1282,(R (R Z2456 u47 47) u64 64),Z3915⟩,⟨Z594,(R u94 Z1552 94),Z2802,Z3983⟩,⟨Z810,(R u34 Z1911 34),(R u61 Z3183 61),Z4058⟩,⟨Z1051,(R u34 Z2132 34),Z3684,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4148,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u94 (R u82 Z1120 82) 94),Z2226,Z3787⟩,⟨(R u1 Z426 1),(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2946,Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),Z2013,Z3395,Z4078⟩⟩,⟨⟨⟨Z175,Z4164,Z175,Z175⟩,Z1200,Z2268,Z3854⟩,⟨Z513,Z1440,Z2655,Z3954⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1779,(R u127 (R u123 Z3055 123) 127),Z4029⟩,⟨Z934,Z2043,Z3524,Z4097⟩⟩,⟨⟨Z288,Z1228,Z2342,Z3902⟩,⟨Z545,(R u94 Z1533 94),(R (R Z2748 u119 119) u125 125),Z3970⟩,⟨Z792,(R u98 Z1840 98),(R Z3123 u128 128),Z4045⟩,⟨(R u82 Z997 82),Z2068,Z3618,(R Z4114 u109 109)⟩⟩,⟨⟨Z379,(R u18 Z1297 18),Z2472,Z3919⟩,⟨Z613,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3988⟩,⟨Z814,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z4062⟩,⟨Z1063,(R u98 Z2148 98),Z3719,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2233,Z3813⟩,⟨(R u65 Z446 65),Z1400,Z2604,Z3940⟩,⟨(R Z669 u109 109),(R u98 Z1735 98),Z2965,Z4017⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z3452,Z4082⟩⟩,⟨⟨(R Z190 u66 66),Z1212,(R u61 Z2282 61),Z3862⟩,⟨Z520,(R u61 Z1465 61),Z2680,Z3958⟩,⟨Z780,Z1796,(R u127 (R u123 Z3062 123) 127),Z4033⟩,⟨Z948,Z2047,Z3560,Z4101⟩⟩,⟨⟨(R u7 Z308 7),Z1234,Z2368,Z3906⟩,⟨Z555,(R u94 Z1538 94),Z2778,Z3975⟩,⟨Z796,Z1866,(R u63 (R u61 Z3128 61) 63),Z4049⟩,⟨(R u82 Z1007 82),Z2100,Z3635,Z4118⟩⟩,⟨⟨(R Z402 u71 71),(R u94 (R u82 Z1319 82) 94),(R (R Z2485 u111 111) u128 128),Z3924⟩,⟨Z618,(R u94 Z1646 94),Z2898,Z3995⟩,⟨Z820,(R u98 Z1942 98),Z3323,Z4066⟩,⟨Z1070,(R u98 Z2157 98),Z3733,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),Z2172,Z3762⟩,⟨(R u1 Z411 1),Z1341,Z2537,Z3929⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2912,Z4000⟩,⟨Z829,(R (R Z1979 u47 47) u55 55),Z3333,Z4071⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1185,Z2254,Z3829⟩,⟨Z472,Z1423,Z2630,Z3946⟩,⟨(R u94 Z703 94),(R u98 Z1742 98),Z2998,Z4022⟩,⟨(R u82 Z907 82),Z2028,Z3488,Z4090⟩⟩,⟨⟨(R u65 Z237 65),Z1217,(R Z2298 u47 47),Z3881⟩,⟨Z529,Z1490,Z2697,Z3963⟩,⟨Z785,(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4038⟩,⟨Z961,Z2055,Z3578,Z4107⟩⟩,⟨⟨(R u7 Z316 7),Z1273,(R Z2377 u109 109),Z3912⟩,⟨Z565,(R u94 Z1545 94),Z2788,Z3980⟩,⟨Z807,(R Z1900 u109 109),(R u63 (R u61 Z3139 61) 63),Z4054⟩,⟨Z1021,(R u34 Z2126 34),Z3670,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4145,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2195 u47 47) u59 59),Z3773⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),(R u61 Z2931 61),Z4010⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3355,Z4075⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4161,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1192,Z2265,Z3842⟩,⟨Z501,Z1433,Z2647,Z3950⟩,⟨(R (R Z773 u95 95) u111 111),Z1769,(R u127 (R u123 Z3049 123) 127),Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),Z2040,Z3506,Z4094⟩⟩,⟨⟨Z261,Z1225,Z2332,Z3899⟩,⟨Z541,(R u94 Z1529 94),Z2736,Z3967⟩,⟨Z789,(R u98 Z1836 98),(R u123 Z3099 123),Z4042⟩,⟨Z970,Z2060,Z3615,Z4111⟩⟩,⟨⟨(R u7 Z320 7),Z1285,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨Z602,Z1606,Z2804,Z3984⟩,⟨Z811,(R u34 Z1917 34),(R u94 Z3221 94),Z4059⟩,⟨Z1053,(R u34 Z2134 34),Z3686,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R u82 Z1121 82),Z2229,Z3789⟩,⟨(R u65 Z434 65),Z1394,(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z656,(R u98 Z1730 98),(R u123 Z2952 123),Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),Z2014,Z3434,Z4079⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,Z1202,Z2269,Z3858⟩,⟨Z515,Z1442,Z2664,Z3955⟩,⟨Z777,Z1789,(R u127 (R u123 Z3056 123) 127),Z4030⟩,⟨Z935,Z2044,Z3536,Z4098⟩⟩,⟨⟨(R Z298 u66 66),Z1229,Z2344,Z3903⟩,⟨Z546,(R u94 Z1534 94),(R (R Z2750 u119 119) u125 125),(R Z3971 u109 109)⟩,⟨Z793,Z1850,(R u63 (R u61 Z3125 61) 63),Z4046⟩,⟨(R u82 Z998 82),Z2076,Z3619,Z4115⟩⟩,⟨⟨Z399,(R u18 Z1303 18),Z2476,Z3921⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨Z815,(R u98 Z1936 98),Z3317,Z4063⟩,⟨Z1064,(R u98 Z2151 98),Z3721,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2235,Z3817⟩,⟨(R u65 Z447 65),Z1401,(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨Z671,(R u98 Z1736 98),Z2977,Z4018⟩,⟨(R u82 Z901 82),Z2020,Z3460,(R Z4083 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1213,(R u61 Z2284 61),Z3863⟩,⟨Z521,(R u61 Z1466 61),Z2690,Z3959⟩,⟨Z781,Z1799,(R u127 (R u123 Z3063 123) 127),Z4034⟩,⟨Z949,Z2051,Z3561,Z4102⟩⟩,⟨⟨(R u7 Z309 7),Z1235,Z2369,Z3907⟩,⟨Z556,(R u94 Z1539 94),Z2781,Z3976⟩,⟨Z797,Z1867,(R u63 (R u61 Z3135 61) 63),Z4050⟩,⟨(R u82 Z1008 82),(R Z2112 u109 109),Z3639,Z4119⟩⟩,⟨⟨(R Z403 u71 71),(R u94 (R u82 Z1325 82) 94),(R (R Z2486 u111 111) u128 128),Z3925⟩,⟨Z619,(R (R Z1657 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z3996⟩,⟨Z821,(R u98 Z1943 98),Z3324,Z4067⟩,⟨Z1072,(R u98 Z2161 98),Z3756,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
