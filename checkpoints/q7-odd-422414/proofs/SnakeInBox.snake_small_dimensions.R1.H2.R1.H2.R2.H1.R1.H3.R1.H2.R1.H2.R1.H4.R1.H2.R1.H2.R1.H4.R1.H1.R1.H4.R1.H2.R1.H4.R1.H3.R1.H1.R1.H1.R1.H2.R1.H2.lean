import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129204361715851) (lf 1540279456911474710) (lf 3490145)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 1585320401054597152) (lf 1687630)) (node (lf 7969822190145161560200) (lf 9298023808194401697964) (lf 925775) (lf 7969822190145161560200)) (node (lf 53328528777233) (lf 15906513101) (lf 1711436585126035516) (lf 53328528777233))) (node (node (lf 22541666230281) (lf 15906250925) (lf 136904298930391) (lf 3506553)) (node (lf 6493974569610265067656) (lf 11511056563710483300376) (lf 1892455) (lf 126456722931776)) (node (lf 102815008776331) (lf 178126521466952) (lf 132506990739664) (lf 102815008776331)) (node (lf 88521223381137) (lf 62128917192783) (lf 3350935) (lf 88521223381137))) (node (node (lf 13624500363) (lf 35737416622125) (lf 14765670602) (lf 126453501706256)) (node (lf 14161436819) (lf 103366643826858) (lf 132506789404873) (lf 131956831289446)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 68727597867123) (lf 8117288054694580748428)) (node (lf 1482921) (lf 132506252353737) (lf 3326245) (lf 1482921))) (node (node (lf 87420906365067) (lf 106114751766673) (lf 14832803997) (lf 126454307012636)) (node (lf 118208171532423) (lf 106115557187765) (lf 129207784521898) (lf 118208171532423)) (node (lf 87421510402190) (lf 15638012041) (lf 1990871) (lf 87421510402190)) (node (lf 12416589993) (lf 14430134419) (lf 3227973) (lf 12416589993)))) (node (node (node (lf 9799024774) (lf 1053937981860438154) (lf 14430134471) (lf 3211625)) (node (lf 82209907429036952849072140) (lf 12685090997) (lf 123709823844560) (lf 1917034)) (node (lf 32437673615371) (lf 1441187618913452064) (lf 876591) (lf 32437673615371)) (node (lf 53330676293657) (lf 5436465223) (lf 139104127525053) (lf 53330676293657))) (node (node (lf 110512261177481) (lf 1433647) (lf 136903762026649) (lf 3375485)) (node (lf 7674638256168252833928) (lf 106115288604825) (lf 15638257863) (lf 126457662455886)) (node (lf 12550627467) (lf 14228750536) (lf 1990771) (lf 12550627467)) (node (lf 123705863938193) (lf 123709085573325) (lf 3457297) (lf 123705863938193))) (node (node (lf 95118293082253) (lf 35737416572945) (lf 14094516378) (lf 86871619387416)) (node (lf 117108525703317) (lf 1548349) (lf 1117020816129196200) (lf 138554169589866)) (node (lf 1302559) (lf 7047028807) (lf 139104664576213) (lf 1302559)) (node (lf 127005338427527) (lf 8265082710607389065360) (lf 3277107) (lf 127005338427527))) (node (node (lf 96216999387271) (lf 132504104607889) (lf 139103322218709) (lf 105563719991326)) (node (lf 963857191810515078) (lf 103916399665309) (lf 139104396091627) (lf 963857191810515078)) (node (lf 35736342749213) (lf 15772262603) (lf 1693419988130267224) (lf 35736342749213)) (node (lf 15637881001) (lf 14564368595) (lf 3211591) (lf 15637881001)))) (node (node (node (lf 11208302727) (lf 4094042157) (lf 66526963769431) (lf 3482023)) (node (lf 114908697059469) (lf 16443220149) (lf 1013430876934635680) (lf 2064508)) (node (lf 10671595675) (lf 106115557171361) (lf 1974385) (lf 10671595675)) (node (lf 106113677910173) (lf 113813078204559) (lf 139104060407996) (lf 106113677910173))) (node (node (lf 2885804043) (lf 97318524477583) (lf 9150593986187843240136) (lf 3506557)) (node (lf 10403094675) (lf 1116998273120764072) (lf 15504007335) (lf 136353267253326)) (node (lf 121506840682651) (lf 12027736546106405347334) (lf 16443662563) (lf 121506840682651)) (node (lf 123708011454617) (lf 132505178595529) (lf 3440927) (lf 123708011454617))) (node (node (lf 918828892453707914) (lf 106114751783085) (lf 68725987057693) (lf 123155503644696)) (node (lf 954862087519248530) (lf 68723839311931) (lf 130307900334251) (lf 138555109113976)) (node (lf 1288047087694561294) (lf 14564270279) (lf 139104664330421) (lf 1288047087694561294)) (node (lf 126455515504774) (lf 8855446076609772716176) (lf 3522875) (lf 126455515504774))) (node (node (lf 113811198713999) (lf 8855301943827363070096) (lf 139103322218653) (lf 131951999451166)) (node (lf 119307280507029) (lf 106115557138589) (lf 139104127639725) (lf 119307280507029)) (node (lf 53328528793625) (lf 15772246155) (lf 16712114361) (lf 53328528793625)) (node (lf 58827831877675) (lf 16443449557) (lf 3408215) (lf 58827831877675)))) (node (node (node (lf 11208417415) (lf 12684992683) (lf 66526963769369) (lf 3375481)) (node (lf 114910844559503) (lf 66524816023605) (lf 133606435250403) (lf 126456320278586)) (node (lf 10537361547) (lf 106115490054304) (lf 132507057856721) (lf 10537361547)) (node (lf 123705863954585) (lf 113813011087502) (lf 3260675) (lf 123705863954585))) (node (node (lf 11476787339) (lf 96768768688270) (lf 14832787659) (lf 86871082516496)) (node (lf 12013723795) (lf 1414163272303001626) (lf 66527500755017) (lf 126458870415456)) (node (lf 103914386137229) (lf 127007083520135) (lf 16309313715) (lf 103914386137229)) (node (lf 8265006124671624773776) (lf 132505178595473) (lf 3178789) (lf 8265006124671624773776))) (node (node (lf 43432789811215) (lf 132503030849705) (lf 15101305037) (lf 102265050841116)) (node (lf 47830836371463) (lf 68723839311925) (lf 129758144512170) (lf 47830836371463)) (node (lf 720663361889681550) (lf 15638077641) (lf 2040051) (lf 720663361889681550)) (node (lf 11879653543) (lf 14430150867) (lf 3440961) (lf 11879653543))) (node (node (lf 96217938911367) (lf 102816485367955) (lf 1843297) (lf 128654538260526)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 1135037413930401964) (lf 7969714099905612644488)) (node (lf 18143888220177) (lf 14027432139) (lf 2072701) (lf 18143888220177)) (node (lf 129204361732267) (lf 16443416725) (lf 3318163) (lf 129204361732267))))) (node (node (node (node (lf 1138823) (lf 129205167022219) (lf 1540279456911376406) (lf 3514795)) (node (lf 7600770206283894702214) (lf 12685058227) (lf 123709890961569) (lf 1753174)) (node (lf 1269787) (lf 9298010295745849426076) (lf 925743) (lf 1269787)) (node (lf 53330676293661) (lf 14027432077) (lf 139104664527069) (lf 53330676293661))) (node (node (lf 84122371432583) (lf 12684992653) (lf 119311441666201) (lf 3539321)) (node (lf 7674566190327676371080) (lf 106115288703129) (lf 15638257891) (lf 128655746220096)) (node (lf 10671579275) (lf 1679561) (lf 132506990739632) (lf 10671579275)) (node (lf 106113677893785) (lf 53331750412305) (lf 3514795) (lf 106113677893785))) (node (node (lf 15944059559947) (lf 35737416622121) (lf 14765670554) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 132506789404841) (lf 133056342933606)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 66528306159701) (lf 8117414157133615939732)) (node (lf 1482925) (lf 123709085524113) (lf 3244331) (lf 1482925))) (node (node (lf 96216999387275) (lf 132504104607917) (lf 16980353229) (lf 136349911810076)) (node (lf 963857191877664914) (lf 106115557187757) (lf 1941613) (lf 963857191877664914)) (node (lf 1318945) (lf 8560262142083443769480) (lf 1892567) (lf 1318945)) (node (lf 11879653513) (lf 16309182611) (lf 3260741) (lf 11879653513)))) (node (node (node (lf 1543626759) (lf 1053944578930204810) (lf 14430134423) (lf 3309929)) (node (lf 82209907429036952849072136) (lf 12416622741) (lf 123709823844512) (lf 1966192)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 843855) (lf 87421711769747)) (node (lf 53330676293649) (lf 114912858300615) (lf 139104597410012) (lf 53330676293649))) (node (node (lf 900803498022609030) (lf 3288719375) (lf 136904298930377) (lf 3391869)) (node (lf 1204243) (lf 136902151184553) (lf 15638257831) (lf 128656685744206)) (node (lf 6862900449933387776138) (lf 1630279) (lf 64329148424243) (lf 6862900449933387776138)) (node (lf 123708011454621) (lf 132505178595533) (lf 3424537) (lf 123708011454621))) (node (node (lf 112710479126669) (lf 62126769446929) (lf 1810525) (lf 1245208)) (node (lf 117110136316053) (lf 35738222026805) (lf 1117024664621220008) (lf 133057014022256)) (node (lf 10551681742394114621454) (lf 7047094345) (lf 139104664576181) (lf 10551681742394114621454)) (node (lf 95668787273862) (lf 8855378520966094717072) (lf 3211577) (lf 95668787273862))) (node (node (lf 113809185431687) (lf 7084346957107568115856) (lf 123709890928797) (lf 113260301500446)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 132507057873101) (lf 84628054252200188107210760)) (node (lf 53328528793629) (lf 15772278987) (lf 1693419988130267192) (lf 53328528793629)) (node (lf 15637749897) (lf 14832804051) (lf 3342663) (lf 15637749897)))) (node (node (node (lf 10134610055) (lf 7315267629) (lf 53332287348761) (lf 3359091)) (node (lf 97316511015049) (lf 9002857885867424759956) (lf 1859683) (lf 105565599039546)) (node (lf 102814874558611) (lf 106115557105825) (lf 7584194665) (lf 102814874558611)) (node (lf 123705863954589) (lf 114363102478534) (lf 3162371) (lf 123705863954589))) (node (node (lf 2885902347) (lf 96218744414351) (lf 8265118743802991411352) (lf 3539325)) (node (lf 12013707411) (lf 1116994424494424216) (lf 15503777959) (lf 138552290541646)) (node (lf 86322065875085) (lf 118211393167559) (lf 16443662547) (lf 86322065875085)) (node (lf 123708011454609) (lf 114912858284177) (lf 3473695) (lf 123708011454609))) (node (node (lf 1171471) (lf 132503030849709) (lf 12839366271999003951132) (lf 126454038577176)) (node (lf 1237015) (lf 33539064504349) (lf 130307900137643) (lf 1237015)) (node (lf 1288046537603203086) (lf 15638012103) (lf 1135043461982863540) (lf 1288046537603203086)) (node (lf 3825606697) (lf 1728595) (lf 3350935) (lf 3825606697))) (node (node (lf 96217938911371) (lf 1466419) (lf 139103053717661) (lf 136350046027806)) (node (lf 101715094446217) (lf 139101174472885) (lf 139104396091597) (lf 101715094446217)) (node (lf 35736342749201) (lf 1053955576194228362) (lf 136905641238713) (lf 35736342749201)) (node (lf 58827831861259) (lf 14564368533) (lf 3424599) (lf 58827831861259)))) (node (node (node (lf 13355901063) (lf 15906218155) (lf 123709622509781) (lf 3408249)) (node (lf 97316510998665) (lf 66524816023593) (lf 15705358563) (lf 138550948364346)) (node (lf 12550643867) (lf 106115489988768) (lf 132507057856689) (lf 12550643867)) (node (lf 106113677910161) (lf 1712209) (lf 3285391) (lf 106113677910161))) (node (node (lf 13624270987) (lf 96768768655502) (lf 14832787611) (lf 1179664)) (node (lf 14161207443) (lf 1414163272302936090) (lf 66527500754985) (lf 131956428636256)) (node (lf 121506572181645) (lf 127008023109831) (lf 16309182643) (lf 121506572181645)) (node (lf 8265006124671490523280) (lf 132506252353741) (lf 3195173) (lf 8265006124671490523280))) (node (node (lf 43433863553039) (lf 106114751783057) (lf 16980386013) (lf 105563585773596)) (node (lf 87421443301523) (lf 68723839311901) (lf 1062978719843958954) (lf 87421443301523)) (node (lf 87971601793174) (lf 14027399305) (lf 2040039) (lf 87971601793174)) (node (lf 12416524455) (lf 16309199059) (lf 3506497) (lf 12416524455))) (node (node (lf 113810124955783) (lf 133603213615283) (lf 1585320401323098192) (lf 131953073193006)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 1135039063399170220) (lf 7969822190145161576596)) (node (lf 35736342732825) (lf 14832738507) (lf 1711436585663037532) (lf 35736342732825)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3375457) (lf 129205167038635))))) (node (node (node (node (lf 1204359) (lf 837765199746654346) (lf 14564384979) (lf 3539297)) (node (lf 7600842263877932630150) (lf 12148170901) (lf 123709890896033) (lf 1835104)) (node (lf 32437673631771) (lf 9298023808193998979228) (lf 876647) (lf 32437673631771)) (node (lf 35736342700049) (lf 15906611405) (lf 139104664527037) (lf 35736342700049))) (node (node (lf 92919001391241) (lf 15906349229) (lf 136904298930389) (lf 3187075)) (node (lf 7674638256168252850316) (lf 136902151184565) (lf 128108608643271) (lf 138551351017536)) (node (lf 12550660251) (lf 1745097) (lf 132506990543024) (lf 12550660251)) (node (lf 123705863938201) (lf 62127843434513) (lf 3547567) (lf 123705863938201))) (node (node (lf 24740957921293) (lf 35737416622097) (lf 14765605018) (lf 136349106503696)) (node (lf 86321931657363) (lf 103366643761306) (lf 136905372803273) (lf 138553901154406)) (node (lf 8117414157133615939724) (lf 1035945575462789254) (lf 68727597867061) (lf 8117414157133615939724)) (node (lf 12081004712) (lf 132505178546321) (lf 3211569) (lf 12081004712))) (node (node (lf 113809185431691) (lf 106114751733905) (lf 14832738461) (lf 138548935098396)) (node (lf 963853893275631750) (lf 106115557187741) (lf 68727060930667) (lf 963853893275631750)) (node (lf 18144022470681) (lf 13893214411) (lf 136355684073686) (lf 18144022470681)) (node (lf 15637815465) (lf 1089988771796639890) (lf 3293509) (lf 15637815465)))) (node (node (node (lf 4764917767) (lf 3288703019) (lf 14430036119) (lf 3244397)) (node (lf 79724190736521) (lf 16443187381) (lf 123709823778976) (lf 1982578)) (node (lf 87421711769739) (lf 1441187618644951072) (lf 843823) (lf 87421711769739)) (node (lf 88521357631641) (lf 114912858300559) (lf 139104597409980) (lf 88521357631641))) (node (node (lf 900812294115631238) (lf 97318524510375) (lf 123709622395033) (lf 3416479)) (node (lf 5570453523) (lf 136902151184537) (lf 128108608413863) (lf 131955220676686)) (node (lf 1286173) (lf 47834058006599) (lf 1666395641519816786) (lf 1286173)) (node (lf 106113677861009) (lf 114912858316945) (lf 3359007) (lf 106113677861009))) (node (node (lf 112711552966797) (lf 91882494649641645491191848) (lf 68725987057749) (lf 105563317338136)) (node (lf 954848893111279762) (lf 35738222026797) (lf 1925227) (lf 136355548954736)) (node (lf 1288047087694594070) (lf 7047159881) (lf 139104933028053) (lf 1288047087694594070)) (node (lf 126455515512999) (lf 8855446076609906966672) (lf 3359035) (lf 126455515512999))) (node (node (lf 96217938927759) (lf 8855301943827497320616) (lf 139103322218701) (lf 123155906297886)) (node (lf 84122774184073) (lf 139100906021037) (lf 132507057873069) (lf 84122774184073)) (node (lf 18144022437905) (lf 13893197963) (lf 1693419988130136120) (lf 18144022437905)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 3277139) (lf 8560118009301034123400)))) (node (node (node (lf 11208351879) (lf 7315365933) (lf 66526426882073) (lf 3391859)) (node (lf 114908697059465) (lf 1515577) (lf 63229100089443) (lf 113262180548666)) (node (lf 10537361555) (lf 106115288670369) (lf 7584194641) (lf 10537361555)) (node (lf 88521357598865) (lf 114363102478478) (lf 3187075) (lf 88521357598865))) (node (node (lf 9597722763) (lf 96768768688294) (lf 9150562459341049888920) (lf 3383707)) (node (lf 14161191059) (lf 1531963) (lf 1044962122311188646) (lf 126458199326806)) (node (lf 103914386186381) (lf 127007486189767) (lf 16443662515) (lf 103914386186381)) (node (lf 7084274890716363292816) (lf 132506252353743) (lf 3490079) (lf 7084274890716363292816))) (node (node (lf 43431850270727) (lf 106114751783081) (lf 12839492372788570325020) (lf 128653061865496)) (node (lf 47830836387863) (lf 33539064438813) (lf 129207851638955) (lf 47830836387863)) (node (lf 88521357615247) (lf 13490512009) (lf 1117027414004367540) (lf 88521357615247)) (node (lf 7046832169) (lf 63227757748243) (lf 3375425) (lf 7046832169))) (node (node (lf 113810124955787) (lf 63225878454323) (lf 139103053652125) (lf 1425454)) (node (lf 119309428007061) (lf 106115557073053) (lf 139104396091565) (lf 119309428007061)) (node (lf 53328528793617) (lf 6241787981) (lf 136905641107641) (lf 53328528793617)) (node (lf 10994736874783114616842) (lf 16443482325) (lf 3539287) (lf 10994736874783114616842)))) (node (node (node (lf 13356032135) (lf 12685025453) (lf 119311441764505) (lf 3424633)) (node (lf 114910844559501) (lf 66524816023577) (lf 16242229475) (lf 113262583201856)) (node (lf 102815008776339) (lf 106115221553312) (lf 132507057660081) (lf 102815008776339)) (node (lf 123705863954577) (lf 53331750412365) (lf 3293443) (lf 123705863954577))) (node (node (lf 11476885643) (lf 96218677297294) (lf 14832722075) (lf 113259361976336)) (node (lf 12013756563) (lf 103916399648939) (lf 13282160193960348811304) (lf 136354475212896)) (node (lf 121508719730837) (lf 118211393151111) (lf 1099011914909499570) (lf 121508719730837)) (node (lf 160532187676712) (lf 123709085556881) (lf 3227941) (lf 160532187676712))) (node (node (lf 43433863667727) (lf 132504104607919) (lf 15101304989) (lf 113260167282716)) (node (lf 87421443301511) (lf 68723570810909) (lf 129758144315562) (lf 87421443301511)) (node (lf 87971601793166) (lf 15638143177) (lf 2040023) (lf 87971601793166)) (node (lf 11342766217) (lf 14295916691) (lf 3522881) (lf 11342766217))) (node (node (lf 113811198697607) (lf 133603213598867) (lf 1585320401323098144) (lf 1523770)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 925803) (lf 7969822186296669536392)) (node (lf 53328528777241) (lf 15906480331) (lf 1711436585663037500) (lf 53328528777241)) (node (lf 102816082649227) (lf 1761367) (lf 3408225) (lf 102816082649227))))) (node (node (node (node (lf 1204363) (lf 1053944579064430763) (lf 14564384967) (lf 3309923)) (node (lf 1187857) (lf 16443154611) (lf 123709622460577) (lf 1884262)) (node (lf 32437673615379) (lf 1581121) (lf 876623) (lf 32437673615379)) (node (lf 53328528744465) (lf 1695823) (lf 139104664395965) (lf 53328528744465))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 123709622493337) (lf 3219847)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 128108608643239) (lf 123159127523406)) (node (lf 12550627475) (lf 1745101) (lf 132506722107568) (lf 12550627475)) (node (lf 106113677893777) (lf 62128917192721) (lf 3244303) (lf 106113677893777))) (node (node (lf 86321394720907) (lf 35737416605713) (lf 120960373571738) (lf 138548129792016)) (node (lf 99516339658901) (lf 102816283967642) (lf 136905372803241) (lf 131957099724906)) (node (lf 8117414157133615890572) (lf 1646665) (lf 139104933028083) (lf 8117414157133615890572)) (node (lf 127005338443943) (lf 132506252353681) (lf 3162419) (lf 127005338443943))) (node (node (lf 87420906365063) (lf 132504104607913) (lf 16980353181) (lf 1294366)) (node (lf 963857191877664902) (lf 139101174472891) (lf 13429734148749316948012) (lf 963857191877664902)) (node (lf 18144022470673) (lf 129206509478091) (lf 2039929) (lf 18144022470673)) (node (lf 12416524425) (lf 6241853525) (lf 3342661) (lf 12416524425)))) (node (node (node (lf 9597689991) (lf 7315234859) (lf 1777753) (lf 3285391)) (node (lf 97316511015053) (lf 12685058197) (lf 123709555343520) (lf 2031736)) (node (lf 102815008792731) (lf 11806208974138999439392) (lf 647215) (lf 102815008792731)) (node (lf 88521357631633) (lf 114912858267791) (lf 139104597278908) (lf 88521357631633))) (node (node (lf 900812294652502150) (lf 97318524510351) (lf 136903761928345) (lf 3441021)) (node (lf 10134659219) (lf 136901614182553) (lf 15504007367) (lf 133054732320846)) (node (lf 103914654638235) (lf 56630687948871) (lf 1666395641519816754) (lf 103914654638235)) (node (lf 123705863905425) (lf 123709085573321) (lf 3408159) (lf 123705863905425))) (node (node (lf 918828891648401546) (lf 91882494582086001678942224) (lf 68725987057741) (lf 113259898847256)) (node (lf 954862087250813074) (lf 35738222026781) (lf 130307900334283) (lf 138554572243056)) (node (lf 1288047087694594062) (lf 14027399367) (lf 139104933028021) (lf 1288047087694594062)) (node (lf 126455112851590) (lf 8855446076609906933904) (lf 3391803) (lf 126455112851590))) (node (node (lf 113810124972175) (lf 8855234388183685070992) (lf 123709890863261) (lf 126454441230366)) (node (lf 101715094462613) (lf 139100906021021) (lf 139104127639757) (lf 101715094462613)) (node (lf 35736342749209) (lf 129206509461643) (lf 1693419987324829752) (lf 35736342749209)) (node (lf 1400875) (lf 14832836821) (lf 3359063) (lf 1400875)))) (node (node (node (lf 13355835527) (lf 11879686315) (lf 66526963769417) (lf 3252619)) (node (lf 114909770817679) (lf 35737953542169) (lf 194620672491619) (lf 123157785346106)) (node (lf 102814874558603) (lf 106115490054320) (lf 7584161873) (lf 102814874558603)) (node (lf 106113677910169) (lf 114363102445710) (lf 3227907) (lf 106113677910169))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 9150593986187843141784) (lf 85771570872336)) (node (lf 10403111059) (lf 1414163272303001642) (lf 1908841) (lf 133055269191766)) (node (lf 121508719763613) (lf 113812943986823) (lf 16309313747) (lf 121508719763613)) (node (lf 8264866511433774596240) (lf 123709085573265) (lf 3522847) (lf 8264866511433774596240))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 15101305045) (lf 1277980)) (node (lf 47830836371475) (lf 68723570860061) (lf 129758144512202) (lf 47830836371475)) (node (lf 88521357582479) (lf 14564335817) (lf 1135041812513849524) (lf 88521357582479)) (node (lf 7046897705) (lf 1522263958689046546) (lf 3408193) (lf 7046897705))) (node (node (lf 113811198697611) (lf 1378164161628233746) (lf 9298167940976408625308) (lf 126455514972206)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 1080994218401956012) (lf 6789122479188201341064)) (node (lf 53330676293663) (lf 7315628109) (lf 1121530463204868280) (lf 53330676293663)) (node (lf 102816082665643) (lf 14832803989) (lf 3244381) (lf 102816082665643)))) (node (node (node (lf 13745036271623) (lf 11879686285) (lf 123709622509769) (lf 3449251)) (node (lf 114910844690577) (lf 66524279021593) (lf 16242262243) (lf 123158187999296)) (node (lf 10671579283) (lf 869298094524989600) (lf 132506789224625) (lf 10671579283)) (node (lf 123708011454623) (lf 53331750412361) (lf 3326211) (lf 123708011454623))) (node (node (lf 13624369291) (lf 1450033) (lf 14161633435) (lf 123154966773776)) (node (lf 14161240211) (lf 102816351084699) (lf 136905372803303) (lf 128658296356966)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 2007157) (lf 6936696433977169445004)) (node (lf 1417385) (lf 132505178579089) (lf 3309861) (lf 1417385))) (node (node (lf 81605370723237347941498886) (lf 132503030849681) (lf 16980353237) (lf 123155772080156)) (node (lf 118208171532435) (lf 68723570745373) (lf 1062978719843958954) (lf 118208171532435)) (node (lf 87971601760398) (lf 14564270217) (lf 1990887) (lf 87971601760398)) (node (lf 15637749927) (lf 16309215443) (lf 3195205) (lf 15637749927))) (node (node (lf 113811198828687) (lf 133052988022930) (lf 1585320401323032608) (lf 1572928)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 925799) (lf 7969822190145161576584)) (node (lf 35736342732817) (lf 14832771277) (lf 1711436585662906428) (lf 35736342732817)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 3440993) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4e27f85010d51 0xe5236ac3570651 0x19da36bc399069e 0x19ea33bc6c10a06) (w 0x19de33b84ff0a1a 0x17542d6c6350b59 0x20236dc30b0db3 0x16942ee46dd8072)) (q (w 0x176a36fc30d0bbb 0x168e2da830d0b46 0x17642dac61f0c39 0x108e21183288dc3) (w 0x187630e861f0bfd 0x1b962b686e38902 0x22373c1770901 0x16b42fd46e98026))) (q (q (w 0x173631a85cc8dd7 0x1bb633883a70c71 0x1bbe2b686e10619 0x1102378c0390dd1) (w 0xde436a46f386d6 0xca237bc3970deb 0x15b21d6c3ad0766 0x16942db43b38c3a)) (q (w 0x1be60ff823c8b6f 0xe6237dc0dd02bd 0x5cc31f46f78dee 0x9f400446fd82ee) (w 0x16e431285c68dff 0x13222e3c1bd04ee 0xca2380c353095a 0xd0e1a783430756)))) (q (q (q (w 0x1c0e10c821b0b19 0x57a382c5cd0ba9 0x13a42904707833e 0x12341f486f48e13) (w 0x1c2e22284430916 0xc842fb86170bc1 0x13a426b445388a6 0x166c2f183208e1b)) (q (w 0x178e15181c48b37 0xc72387c42d091d 0x7f4004471184ba 0x18ac31685fc8e27) (w 0x1c5e1da848e8e2b 0x2238cc07f02b9 0x1fc340471b80e6 0x1c6c33a471d8cea))) (q (q (w 0x180630186008e37 0x1c7e23f86038bb6 0x712390c3c1091d 0x1bac23f472385e6) (w 0x18ac31685d68e4b 0x45408c80088e4f 0x173e31685ce8e53 0x1c7c185472b8b5e)) (q (w 0x42c08680088e3f 0xc842d085e68e5b 0xebc19445a18b82 0x123c23684690b83) (w 0x11642e045e78916 0x11b423483288b83 0x1cc6110831a8e5f 0x178a399c2f70b22))))) (q (q (q (q (w 0xd9422247358552 0x1074211473788c6 0x108e301830a883b 0xca239cc0750011) (w 0x10b4213873b8752 0x2239ec48b091a 0x1d0608f873f8246 0x3a23a1c6e10ad9)) (q (w 0x187c2f940e9816e 0x100c3a2c5b10be7 0x17be31a85ee8e8f 0x1a3a3a4c4630651) (w 0x1d2e34286830822 0x18aa3a6c5ef0bf5 0x1d40ae462b8c5a 0x1d4612881c48e9f))) (q (q (w 0x19aa3a9c07f0471 0x110a338c6710a02 0x1cc0ae47558176 0x1d6606d815a8eaf) (w 0x9543a8475b823a 0xc5c10b82c08ea3 0x16ec0de475d85c6 0x1d7e17382c28b77)) (q (w 0x1d86161803d0581 0x1d8e090811d0011 0x8d23b2c12502c1 0x1cc0b0476783fe) (w 0x1dae0ff84dc8ed3 0xc5a3b6c07f02c1 0x47c0ad476f84ba 0x1dce131831a8ee3)))) (q (q (q (w 0xa3c1fb813d01a1 0xe4c1bd832881a3 0x1d1c0a8413d891a 0x34605780d08eeb) (w 0x19923bbc36d0881 0x1a72332c2d1059e 0x86c11a47798a1e 0x1dee1da82530a4a)) (q (w 0x149a2d1c5a302a1 0x41433043438686 0x149a337c6990cde 0x19ea3bec35706ba) (w 0x19e233dc6c70a12 0x19e633d850309fa 0x19ee10c822509b9 0xf423bfc38109f5))) (q (q (w 0x223c0c325064e 0x36c39f47838036 0x1e1e19f83968f0b 0x1e260df81c30565) (w 0x14823c5c2450619 0x2f413f478d8716 0x184a3c7c2c1058a 0xe0427c46138c6a)) (q (w 0x56a31ac5270a46 0x70c1584791831a 0xdec1b94793837e 0x1fc3cac4430892) (w 0x1e6608f80088f2f 0x1ce23cdc7270611 0xa24181473980f6 0x1e7e06f80088f3b)))))) (q (q (q (q (q (w 0x1b0a3d0c39b072d 0x1ada361c5630ac2 0x1ad636186b50abe 0x1ade14082890585) (w 0x1a0a361c62b0c35 0x85c0e247a38aba 0xb1c10c82088f4b 0x18942c947a78586)) (q (w 0x18960de80010b72 0x159230ac62d0c29 0x1584346462d8a52 0x23d5c6830f53) (w 0xd122c9c5950b26 0x1c0724595869e 0x6440ae47ad8006 0x1eb40b047af8222))) (q (q (w 0x7425981ce8f63 0x1ed600d83968f67 0x1d5608f875502c1 0x16561cc85950729) (w 0x8ec3dbc2170415 0xfac23b47b9847a 0x1c1638282ba8f77 0x7041338303062d)) (q (w 0x49422147bd837e 0x1f061d883288f7f 0xf641c2839309f6 0x102622484450812) (w 0x18a22d2c5a50ba1 0x1ec0af45d18b9a 0xf401f84e08c53 0x1f161b583988f87)))) (q (q (q (w 0x138426b821b0811 0x158c2b0849d06d6 0x14941ac83c88813 0xec27047c78a46) (w 0x13a426c47c98072 0x1f3600e823a8f97 0x1a3a3e7c4e90b15 0xe40ae47d18f46)) (q (w 0x156424e47d3807a 0x117c3a447d58ab6 0x11223ebc4410e93 0x110a3ecc12707c2) (w 0x88411c47db824e 0x87411c47dd8436 0x1f742c887df8432 0x1f8e0ec82388fc3))) (q (q (w 0x8f40ec8019039d 0xf411e47e58472 0x15523f4c7b90fcf 0x1fae2c8858b0522) (w 0x102e0b0840b0891 0xe5a3f6c3ed07c9 0xa1c13f47ef8762 0x1fce28e84f68fe3)) (q (w 0x1fd606e80db0011 0x14823fbc4c10a41 0xfd42c847f989c6 0x1ff60cf815a8ff7) (w 0x17023ffc5410d65 0x122c24785c188ae 0x200e1da84889003 0x1bea402c36b0891))))) (q (q (q (q (w 0xd7c05446fb80f6 0x201e173858e86bf 0x20261aa835303d9 0x202e03d801902c1) (w 0x112221fc43f02c1 0xcec1cc43df87be 0x203e22c8328901b 0xca232dc2d70cb5)) (q (w 0xccc1c9481187de 0x204e0e182708667 0x148429281e50991 0x205e1f88328902b) (w 0x206620d841f0651 0xca240dc21d05fd 0xd44194481d8856 0x2086141827e903f))) (q (q (w 0x20961638823858a 0x15b2407c457101d 0x6640724827882a 0xebe1d7873a9053) (w 0x1cc63bf82250e61 0xc6a39dc3b50725 0xaca3bfc31d0512 0x20ae18d831903c2)) (q (w 0x572416c3c10651 0xdfc245482f80c2 0xc9c21a8831891e 0xf0c19448338646) (w 0x16862d081bc906b 0x20de24683570915 0xca241cc3f10b15 0x108c23e40298052)))) (q (q (q (w 0x20f61d384809077 0x20fe23183690889 0x210601b80150011 0xe4a3adc1990eb5) (w 0x116c2c7484386d6 0x19d402b863a908b 0x11241bd8442908f 0x212e06a814c9093)) (q (w 0x21360d983bd0919 0x86010829f01d5 0x3ae2b085630939 0x110c220803f06e5) (w 0x1d0e3a18308853f 0xb0a427c38509f1 0x99c2914851824a 0x100c3a6848090a7))) (q (q (w 0x215616886908e9b 0x215e21684270651 0x216611f84b70a4d 0x216e14e830d0ade) (w 0x20b240ec4251039 0x884427482d8776 0x136a427c5270a42 0xd5c37a83290702)) (q (w 0xa1c14882c089b7 0x217e375848090bb 0x1641d18861829e 0x2196082814c90c7) (w 0x212c06a84130e8d 0x294007802e90cf 0x1f8c11e402f8152 0xfc01b8394814b))))))) (q (q (q (q (q (q (w 0x21a60bb867e8fc7 0x572435c4ef09ad 0x1d140a8486d8222 0x217c0a6486f8802) (w 0x1d1e3a3814c90e3 0xc621cfc39f0901 0x86c102487385f2 0x1c9e393858090eb)) (q (w 0x20a60ae882902c1 0xe4a43bc16302b9 0xed443cc395002e 0xe4c43c834490f7) (w 0xe141c0848890fb 0x17fc2f9840090ff 0x17862f083209103 0x1102441c36710f9))) (q (q (w 0xc82442c36908b2 0x67c41845e58bca 0x221e30e85689063 0x123a444c1290891) (w 0x15a2445c48d07de 0x2e4004488d896e 0x17462e8857e911f 0x53a448c4bf0a41)) (q (w 0x1674000489380b2 0x167e2cf80008b3b 0x22cbc5970001 0x16e40de40018b32) (w 0x16e62de81bc8b33 0xc820dec5bf0379 0x187c2d543218bbe 0x16a630885a88b57)))) (q (q (q (w 0xc822ddc6270b75 0x185c2cb43218c4e 0x16e630b85b88b2f 0x22dec6170bc1) (w 0x17e42ce40018c1e 0x16fe2fc85e48b3b 0x1c022cfc5d30b3d 0xe043f945d383be)) (q (w 0x17860ba88628bbf 0x16822f2c17110cd 0x82225cc4b90976 0x99c0e244bb807a) (w 0xd9443e45a184c6 0x183e27988148bf3 0x1484293822109f1 0x57401a81408c23))) (q (q (w 0xbd418d4617821a 0x2bc14780ce8c3f 0x2be0ad8141028a 0x11bc1de81a90919) (w 0x189e01c8208819f 0x1642380c4bf109d 0xaac0e247f385ce 0x86c27d484f854a)) (q (w 0x219e26b84e110c7 0x225603380610011 0xc3e2ee82c9061d 0x225e2dd86090979) (w 0x57a44cc36b0889 0xb407e489b80ce 0x227e0b6884a913b 0x16b42da85d510b5))))) (q (q (q (q (w 0xbc40e248a18b62 0x2296132821d1147 0x229e13182e30635 0x1112454c2890389) (w 0x15342c548ab8206 0x219e1b58866915b 0x20ea457c2910b21 0x75c25e48b18306)) (q (w 0x11cc23a8328897b 0x11d61f7883888e7 0x13942bd48398fd6 0x139e30684e689cb) (w 0x15a42bd84b70ff1 0x1fe6134831a8c1b 0x22ce1a9834f0a41 0x22d629283590a45))) (q (q (w 0x12f62b484bd0ad9 0x712304c3210c12 0x115245bc2f304ca 0xf5a22ac5bd0bee) (w 0x2b6297852d015a 0xf5e275836909ad 0x14b62bf871508f9 0x16f6184860308f9)) (q (w 0x13922fbc1d90395 0x10f416144e58a82 0x22e617382c48c07 0x22c2440c88108f9) (w 0xd7438448b1859e 0x2fc1f248bb86ae 0xda444288bd888a 0x123245fc32708b2)))) (q (q (q (w 0x35420148c1905a 0x3fc06881009187 0x7ec16240d18632 0x106c24548c585c6) (w 0x130430848c79182 0x16d430648c98646 0xdcc222460d8c56 0xf9400380bf1197)) (q (w 0x118419448cd853e 0x9a418e446588ca 0x13841c28862919f 0x170c0fa486389ae) (w 0x1c542c041f58b72 0x114416b847f0b87 0x234e060827e91a3 0xca246ac4eb09ad))) (q (q (w 0x1b52214c42f0852 0x110236ac3ef06fe 0xb4418448bd917a 0x2366168830a91af) (w 0x163a435c36910d5 0x2246dc54f05d6 0xa442ab48dd824e 0x237e2a781c48aaf)) (q (w 0x23223cdc79b0afd 0xbd445148e186ae 0x238e1bf83289147 0x1632455c44b1155) (w 0xb8c18b48e589ea 0x1bc0c7815c91cf 0x218c19388bc91d3 0xfa437948eb90ce)))))) (q (q (q (q (q (w 0x23be1b288bc91db 0x93e12785bb0b89 0x1ae03580650011 0x1bca478c4f10b19) (w 0xca2479c3f507da 0x23aa456c749115a 0x119422248eb86d6 0x1ce606d873891eb)) (q (w 0x10041ff800d0661 0x15a4289857a801b 0x18342ff43318a82 0xe41ca45138bfa) (w 0x23b61f788ec8c1b 0xcc247bc3350725 0x17f42ff862b0b6a 0xd9c46a433188f6))) (q (q (w 0x23e62a0857e91ab 0x22da47dc61d08f9 0x1c8a45bc31904c2 0x1b0c2b448fd85ee) (w 0xcc428a85170af6 0xdec40843318a82 0x145e1b783948a2b 0x1b0e1f181270891)) (q (w 0xe4a408c37d0a41 0xeac3e048ff86ce 0xcce1d883328f83 0xca2441c3231105) (w 0x22ee27488bb08ea 0x10c2480c1e10a4d 0x1842481c323064e 0x64418d48119022)))) (q (q (q (w 0x241e2618852920b 0x82213ec27d058d 0xb0c16285350e06 0x178e13085e29213) (w 0x1e82485c4110901 0xcfc1cc47a18656 0x243e1ee8442921b 0x1faa443c8870901)) (q (w 0x13da488c32709e6 0x15043a14913864e 0x61414e86ee922b 0x245e22c88bc8ddf) (w 0x148248cc81d0842 0x213a48dc329070a 0x116c401491d89ea 0x2486110858c923f))) (q (q (w 0x712491c2e10389 0x14b2492c26504c2 0x1a02493c4510302 0xdb4494c6890a0e) (w 0x143c340492b86e2 0x24be10084dc925b 0x24c628085030e39 0xb1a499c29d0d1d)) (q (w 0x1c9c46c493583fe 0x24de10182c68e4f 0x16f620c829d0b79 0x167e08381090b3d) (w 0xb6614c82d90611 0x90612082430b31 0x90e168870511b1 0xca249cc1ff0ce9))))) (q (q (q (q (w 0xc2249dc46f08d6 0x112214bc2cb052e 0x57c33342cb824a 0x24f624086e702c6) (w 0x24fe1628283058d 0x1a244a0c5050d0d 0x108a4a2c36b1287 0x19f449e82cf0306)) (q (w 0x45409380b70cae 0x158c0e4874b0012 0x8fc11e89450ab6 0xe6c342836d0472) (w 0x14741cb4423872e 0x1a2c344868109b2 0x13fc282850b003a 0x3ac2b18687039e))) (q (q (w 0x3ae11c823d03b2 0x195c33e87290589 0x11d434882db11b2 0x32e16480cb01fa) (w 0x119433e88b10cad 0x108c22182c50896 0x32c069840107a6 0xec43258329005a)) (q (w 0xa7416483990756 0xc341858681052a 0x1a242ee85ef0a0e 0x120426c86050bf6) (w 0x1a0c11f839b0a3a 0x97c31d818b01d6 0x714342825d0cfe 0x8e411e81d904a6)))) (q (q (q (w 0xb1439486568197 0xc2c33e82c905b6 0x181434885dd11b2 0xe8c34484810e12) (w 0x32c1cb86810a0e 0x97431d867f0316 0x1a1411c823f04be 0x61436f863281d7)) (q (w 0x19fc31d857b053a 0x8fc12e825f09c6 0x192c3be85210a82 0xc8c40e842d0d1e) (w 0x157c346850f0cea 0x1c24348850b0d0e 0x141c34485010d16 0x18ea211c35d06ae))) (q (q (w 0x144c12f847b0746 0x143c33a840f0efa 0x1a442a084230d0a 0xd5c280868b0e12) (w 0x141c344855f0d1a 0x108e1ae850b0d0e 0x1a1c211855b0d1d 0x156c34344238a16)) (q (w 0x182236fc50b0a27 0x11340c583a30dc6 0x1826280850b089e 0x1a1421686ef0c95) (w 0x97c33f863b0c12 0xd1c207823f04ba 0x1504211850f0cea 0x1c2434886df0d1e)))))))) (q (q (q (q (q (q (q (w 0x1a341ab85010d16 0x1a1c28386890abe 0x1a2c293835d0a16 0x108e1ab835d0a02) (w 0x1bdc24f82310969 0x141433a86870abe 0x1c24344877d0a12 0xd5c1a8835d064a)) (q (w 0x17da1aec4230d02 0x149c118c0150462 0x127c27e84b50d16 0x210c34045f78d12) (w 0x1a1c1ae88e08c13 0x1a2427e85050d16 0xd441ab84230c12 0x1a1c2af85f686bb))) (q (q (w 0x1a041cb86890a0a 0x6e2211c6890a0e 0x11d427a858f0e46 0x150414a869101ee) (w 0x16c42da85690ade 0x40c08a80b7029e 0xfcc1f883e90886 0x158c218843707de)) (q (w 0x14c207868502ea 0xec004871d0cce 0x1a3c25b863b0726 0x108c261802d097e) (w 0x13f434585050d0e 0xe5c03e807106ba 0x141c34085090cea 0x4f221bc68d0d12)))) (q (q (q (w 0xd9419445f79116 0x1b8e283868106ba 0x82c0da825d0469 0xfa42218127022a) (w 0x17dc24186e3084e 0x1c741ae84ab0ef6 0x19d403e800900e2 0xe5c1c9803b0a12)) (q (w 0x1a2c21185070d02 0x1a24282868709fa 0x1414343855f086e 0x142c340403b8d12) (w 0x110c08182ba8847 0x19f41f783e905a2 0xf5c0f781ff0652 0x97433f84a309b2))) (q (q (w 0x142c343835d0a4a 0x8d221bc50f0cea 0x110426985f78956 0x15ec194844b07d2) (w 0x10dc27184eb0a36 0x188c30d85a50c56 0xd7420785410ad2 0x143c33a850b0d0e)) (q (w 0x1d244884437896e 0x215c0da457b9176 0x3ac3aa81151116 0x12d411881c90012) (w 0x110c49584cf09a6 0xca41f783e90882 0x148412e825f09d6 0x1a1c33a84370a4e))))) (q (q (q (q (w 0x1a34207850b0a1e 0xec2b3857b0d22 0x1a1c2ad868f06ba 0xec42186810a16) (w 0x1a1c285860881d7 0x137221bc03b0abe 0x10dc0754567845e 0x140447f868081d7)) (q (w 0x15ee4768328886f 0x1a2c2808681086e 0xee1ae803b01d6 0x22f2075c0690475) (w 0x1a1c2af8441080a 0xde436a83270a16 0x1c4433f44378076 0x18262b68295053a))) (q (q (w 0xfa401d86d50881 0x1b8e1ae84370652 0x195c33e816b11a1 0x243338115024e) (w 0x12d411c81c900da 0x148c27184cf09a6 0x195a388c25f1256 0x240a7811502d6)) (q (w 0x1b403485b70cce 0x15a411d862300a6 0x150438884b70956 0x97c495855b0d1e) (w 0x142c34384430206 0x143c33a85010d16 0xe6c20786850792 0x1a3437183e9070e)))) (q (q (q (w 0x1a4428586870abe 0xfc4280868b0f9e 0x1b541ae84370652 0x147c25a47118076) (w 0x1e411e823b09aa 0x1dee08f80090392 0x227c2d885b50c11 0x40c2a0877b0cce)) (q (w 0x1a3c341864b0c76 0x215c24383c70886 0x1a4438884251032 0x157c49587cf0d1a) (w 0x1a1c01d86d5081e 0x19d4280868b0a16 0xca41f483f10a1e 0x10de371835d086e))) (q (q (w 0x19d2304c1ff0589 0x140c33a407180e2 0x24345807d0dc7 0xca401b80bf0756) (w 0xdac37984450dee 0xec36a835d11da 0x8ea21bc4370d02 0x1f400446f78a3e)) (q (w 0x47c06d81608e23 0x1bde25586f681b7 0x8b410587dd0a45 0x72400480cb024e) (w 0x127c1c686f7096a 0x103c2af84410886 0x1a3c1da85090cea 0xeac19483e90ab6)))))) (q (q (q (q (q (w 0x1a1c1ae85070d02 0x1a2427e868b0a0a 0xee01d86d5086e 0xdb4065c0770731) (w 0x141c33a86810076 0xee21b86890a12 0xeac19483e90eed 0x1dc1ca86d506ba)) (q (w 0xf9424c84da871b 0xcec10088ed0de6 0x13fc27e86870d12 0xe5436a838d0d16) (w 0xe3603b80070076 0x8f221bc4b30479 0x163a052c0a5039e 0x10dc01d44db8506))) (q (q (w 0x1a2428286870082 0xe3603b838d06de 0xd7426e84eb0af5 0x140c345868906de) (w 0x18341c686750a12 0x19d4284868906de 0xeac2bd460d871a 0x140c344868b0c1a)) (q (w 0xd741c686750a12 0x13ac3ea8814871b 0x13fc34588d50756 0x1294290460d8d0e) (w 0x1dee46a83ab09d6 0x23aa3eec4af09ad 0x1f7427784af0abe 0x18343bd833b06ce)))) (q (q (q (w 0x192a306c03b06ba 0x206442b86831186 0x1dee01d832b081e 0x15ea40ac01d0479) (w 0xca22bdc35d0c1a 0x1d14425460d922e 0x40c08f86670ef6 0x192c246844302c6)) (q (w 0xca442b83ef07d2 0x2419d868306ba 0xec2828687067e 0x13f434583b5071a) (w 0x11023a2c57b0d12 0xd9422c860d07c6 0xcec1ae8745064e 0x1414343833f0012))) (q (q (w 0xe3401d857b0d12 0x184625486108c1b 0x8de256851b046d 0x6e4016828901ed) (w 0x96412e825f038a 0x13d410582370a4e 0x192c30884750b1e 0x45407486670bca)) (q (w 0xcac2218103023e 0x13f434585090cea 0xcfc004833b0d06 0x15ec34485050d0e) (w 0xe443068685071a 0xfc41f9803b0716 0xd741b2832907d2 0xd9419483e90fb6))))) (q (q (q (q (w 0x1a1c19f800906ba 0xec2bd86890a0a 0x2fc2204237871a 0x2411b8391888a) (w 0x1a242828687067e 0x8de1c6803b0af6 0x1b543a487010861 0xd74306823707de)) (q (w 0x1a1c19d84fd0d16 0xec2bd86890a0a 0xcee06a8774846f 0x8dc1c6c6df0d01) (w 0x43c2f086668863 0x195c0ff82c50206 0x236416482db0cfa 0x120430285dd0616))) (q (q (w 0x19fc31d83a30316 0x149c11f825d04be 0x1a2420787090d22 0x19d4280868b0a0e) (w 0x11d611b86810a1e 0x10741a080170f99 0x15042b6829d0c96 0xec207855f0d1a)) (q (w 0x10c4347850b0d0e 0x143c33a825f06ba 0x8dc34085010d16 0x1a4420786e70c3a) (w 0xca41f783f10f9e 0x141c34485010d16 0xd741e4839b0d02 0xc6a14ec23708f2)))) (q (q (q (w 0x15f424082c902c6 0x186c310862b0c02 0x120438a857c883b 0xc7418b81630592) (w 0x138c20e856d052a 0x150414e867f0a46 0x1a1c207855f0d1a 0x1a44218868f0a16)) (q (w 0xca41f783f10f9e 0x97c1cd85070d12 0x11e41ae84750792 0x1404345850f0cea) (w 0x8ea14ec2370d02 0xa74333806d0966 0xd7423a83c904be 0x1a2c28586870076))) (q (q (w 0x1a0428786750a02 0xec2548479046e 0x8dc340850b0d0e 0x11e42038902853b) (w 0xa76218829d0076 0x199c0b981030485 0x57c31d867f0886 0x8fc12e867d07d2)) (q (w 0x7fc37a8487078e 0x1a4400d801703de 0xd0426c85210a46 0x158c25784a91072) (w 0x1f74218835d0abe 0x143c33a829d0d0a 0x142c34385010d16 0x8dc34085070d12))))))) (q (q (q (q (q (q (w 0xd743ee85150076 0x1a1c28386890076 0xfc611b86810a16 0x97c33f86ef0c75) (w 0x150411d823f04ba 0x192c3468017003a 0x215c348855f0682 0xfc427584e91032)) (q (w 0x10c4347829d0d0a 0x1a24343868b0cea 0x141c28585010a1e 0xd7401d82370d02) (w 0x64c0ae403b881e 0xa7603f8396846f 0x1bc21aec27b0581 0x57416182c50172))) (q (q (w 0xedc24643f182b6 0x23a437d872c880f 0x62432b86670c96 0x10760b1818302ee) (w 0xc72218c72d11d1 0x15ee13284758552 0x228c18c85e30635 0x192a2f2c57b0bc7)) (q (w 0x10c433385e502e2 0x10c620e867f02c6 0x1bc0ae878502bd 0x5f40b5864b0cce) (w 0x10c60b184310cae 0x179617882a30631 0x195a306c2610c3d 0x1bec333816b0bc6)))) (q (q (q (w 0x107433f81630af6 0x444474441d8862 0x5c40be86670cae 0x101a20ec41d0c96) (w 0x58c20e868508ba 0x1f8c05b87828863 0x1bc0ae815f072e 0x107434283b702c6)) (q (w 0xe5c1bd881e8bc7 0x59432b4611872a 0x10c62f186670862 0x10c4325845910ad) (w 0xedc0b1848f080e 0x1d2a1dbc41d0d0a 0xc6220ec55b0ac6 0x104c3e8443185e2))) (q (q (w 0x157426444198832 0x1326254835310fa 0x178e10e82210b21 0x103600d840d01c9) (w 0xc7230dc1df039d 0x71c11a461d8336 0x188617189228c3f 0x1b9e16280bd0581)) (q (w 0x13a377c21d0a49 0x13e0a081430446 0xca2111c55f0d19 0x1552378c737066a) (w 0x22380c53307da 0x1d242214715806e 0x1d161d883928e6f 0x1c523bac27f0585))))) (q (q (q (q (w 0x47c0b047158026 0x1c14185477b81be 0x87414183048f07 0x11141f588e28f0b) (w 0x6fc10547d18892 0x1f6e3dc80a5039e 0x20923b8c0df0ee1 0xd3c3e847dd83fa)) (q (w 0xb3c0bf830a903f 0x138443a84d69073 0xe6440f839490eb 0x227e091815c903f) (w 0xf42458c36b09c1 0x161c2ab48c386fe 0x161e11284fa8aaf 0x234608f80bb02c1))) (q (q (w 0x235608884670889 0x22241f283eb0889 0x23861f583e49113 0xeba19bc3370fdd) (w 0x238e24787ef88d6 0xd12474c07b0f0d 0x11431248eb86a6 0x125429740438086)) (q (w 0x12562628520808b 0x189626c837d09c1 0x16e02d805d0c71 0x16c33580570c79) (w 0x19fc37e866680b7 0xda422c844480bb 0x19ac082865c8c73 0x114423e46fd8d2a)))) (q (q (q (w 0x245e27684d891ff 0x189426c85870589 0x57406e871a8b0f 0x57a491c22902b6) (w 0x1cfc49ec0dd00f2 0x47c3ac473f9246 0x2516292868a9247 0x5401b86e70011)) (q (w 0x251e1628239046a 0x210411a494983ee 0x49416248418472 0x16341fa85549297) (w 0x7dc0e2494d8b22 0x23ee47d856c929f 0xb024a8c0c10891 0x76c11a49538512))) (q (q (w 0x65444d495583c2 0x255e176878e9137 0x13623fdc7fb0aa9 0xb124acc1f909e2) (w 0x254a4adc1f70fbe 0x1fec2a949538502 0xe8c1d386ac8aa7 0x1fee4168526874f)) (q (w 0x51a4aec4e90a45 0x257e237848d0706 0x5824b0c1db0475 0x1dea4b1c0e100f2) (w 0x258c00483e10f2e 0x1dee0ff81fd024a 0x5823cbc79f02c1 0x1dd23cfc88f010a)))))) (q (q (q (q (q (w 0x1ffc35747758d6e 0x1ffe0f087a48d5f 0x1a1a4b1c5470b19 0xe1427b4965865e) (w 0x163c2c681ff12cf 0x25ae146895312d3 0x12d24b6c1ff09c1 0x7124b7c55f093e)) (q (w 0x2ec3ca497192aa 0xb1c0ff815b12e7 0xaac18e4975800e 0x16344b3858e92ef) (w 0xb844b5831892cf 0x10ee21d853c92d7 0x20d229ec1c90475 0x6411d4835877a))) (q (q (w 0x94c0e249798026 0x1d242c8497b84b2 0x894110894892fb 0x245e0fc89169293) (w 0x4661b881190889 0xf361e68323079d 0xc5a1e7c3270791 0x20b4464497f85ce)) (q (w 0x22bc3e748c9864a 0xfc09548af89d2 0xaae155897e807f 0x1632416c82d0911) (w 0x14642c5498189d2 0x26161e283289307 0xe524c3c1c90011 0x1054325498986d6)))) (q (q (q (w 0xd64265498b8d1e 0x8ec01c8234931b 0xc8c42b8720931f 0x7940ef823a9323) (w 0x264e13c82c283bf 0x26560ed86b70389 0xb0c16281fd111d 0x26660ff885c932f)) (q (w 0x195a4cdc45d0e15 0x1544194499d88ce 0xb3c0c1871e8aa3 0x267e17f85908e3f) (w 0x155a2efc2210bbd 0x68c2f2455787ea 0x15ee0d6857a8bcb 0x226a24ac3b10929))) (q (q (w 0xfbc308489b81ba 0x25ae0e1896a8c23 0x24622fcc3230bf1 0x140734919884a) (w 0x1b5430840e381c6 0x184600387dc81cf 0x13da2dec1890b79 0x169c02f47dd8436)) (q (w 0x14e424e405f8b2e 0x1e2447345978962 0xc002812a8b4f 0x1cfe491873e91cf) (w 0x1a3a4d0c01902bd 0xdac3dc45138a26 0x26962b186829347 0x207a4d3c1df0389))))) (q (q (q (q (w 0x1e2418b49a986d6 0x74256861a9357 0x1acc1d18646895b 0x18dc1d1865c8c8f) (w 0x26b610d820a8c6f 0x26b24d7c4d30082 0xa824c7c235131e 0x1222150c5bb0b96)) (q (w 0xc9419383eb0796 0x135c02082048b97 0x15404549ad89b2 0x22e0c8887280ab) (w 0xcda218c1910861 0xe94353487380f6 0x1f43da43a58c7e 0x136431284fa8f6b))) (q (q (w 0xc1b785948c4b 0x26ce0ff89469363 0x163a4dac1f90469 0xed40db49b78e92) (w 0x13a43f949b98772 0x26f627a85909377 0x26fe27a855311c9 0x1b2a4e0c45b0b21)) (q (w 0xe62365c6cf0a82 0x1a3a367c07d0f9a 0x270e34687cd8a82 0xb0a4e2c98b0d05) (w 0x24324a8c12712a2 0x156c4e1490d80fa 0x27260ef8576938f 0x1552034c0690479)))) (q (q (q (w 0x15564b3894d1226 0x26e42934913851a 0x272e12a861e9373 0x21f24e6c1271081) (w 0x120c2bb49cf86d6 0x254c4b849d18aae 0x274e17582c292e3 0xf224eac1f70dcd)) (q (w 0x275e291852709e6 0x1afa4ecc267062d 0x1a224edc50d0a12 0x277e33a89dd8a12) (w 0x237c3b7858d09d2 0x237e18b826313b2 0x1fc3ed48fd91fa 0x6dc01581ed03a2))) (q (q (w 0x1c002895d13ae 0xac1dc829e8057 0x121c214832907d2 0x13cc2c485770efa) (w 0x156c29185270b0a 0x25dc4ae82f905ce 0x23f413388df098e 0x7462c288528057)) (q (w 0x7442bb842f13ad 0x99c2638977036e 0x7b646f82f911fa 0x148c2c284290aed) (w 0x6dc0f685270756 0x99c46f897705f2 0x277a0f6c8fd098e 0x1ddc221820b1082))))))))) (q (q (q (q (q (q (q (q (w 0x15dc2ae843307d2 0xec429185850b12 0x257417b82e70a4e 0x25dc0f681970056) (w 0x23f413388df098e 0x15dc3be89d68057 0x99c46f802b03a2 0x237a015c8fd098e)) (q (w 0x74647e84c703a2 0x162421983e9053d 0x148c3be89b909e6 0x257417c85770aba) (w 0x25dc015819b035a 0x237c47e8267098e 0x121c2bb402b83a2 0xac29185270b0a))) (q (q (w 0x23f413384c712ee 0x74648e802b91be 0x16320f6c2e70581 0x213c015442f85ce) (w 0x148c2b988e48867 0x10cc17b82630056 0x354341402b83a2 0x149a0e8c6670c96)) (q (w 0x66c18d44338772 0x143c28486aa890f 0x16160f0826c8ae7 0xc6a3bbc46f10ad) (w 0x67c0ae47db84c2 0x16fe22685be9083 0x16fa1cfc417073d 0x46c44c4417889e)))) (q (q (q (w 0x214e036815c8b7f 0x21e2417c10d105d 0xdb41ca489986d6 0x23f6084859291bf) (w 0x139a43dc36b10f5 0xd9c26e44e78b72 0x122c23588348b73 0x33c42b891d891e)) (q (w 0xed40cc848e9373 0x10e021808893af 0x2002044c3a90bf1 0x23ba1d4c1b110ae) (w 0x54a477c32708b2 0x1dba0a9c2bb0e56 0x2572141c2830502 0xd6c29349d98986))) (q (q (w 0x215c24549e186c2 0x279645a874893c7 0x122230dc0150c35 0x109c41a49e7875e) (w 0x163a4f4c48b091a 0x230c1ca49eb8a8e 0x65c23a48c38dae 0x1df41c2832888eb)) (q (w 0x9a4219477d8a4a 0x23f608388fc8867 0x123a4f6c2a50631 0x11bc40e49ef903a) (w 0x1f024f8c48d091e 0x13a429249f38a9a 0x6741e3848c93eb 0x101e0d9840693ef))))) (q (q (q (q (w 0x12223bec3ef0ef9 0xed429349f9881e 0x27f6397848a93f7 0x8ec11f81ef0485) (w 0x1f2401e881e8487 0xefc4c247c989c2 0x261620b860a877f 0x27fe14682890b19)) (q (w 0x1fda500c8b512f9 0xf142934a03878a 0x207424543c58982 0x27a60d789e8940b) (w 0x11fc20883a30d61 0x8641824a0788fa 0x8ea504c2c3058e 0x1f429e4a0b80fa))) (q (q (w 0x283e124830c941b 0x1a2508c2db0cb9 0x1f411e406983fe 0x11f420886449427) (w 0x13f43564a07940e 0x18dc4854a158a0e 0x191c4854a178cc6 0x281c50b84510da2)) (q (w 0x1a1c25f868a8c8f 0xd861b0802c897f 0xe9c31e83a10c85 0x143c28686a88743) (w 0x18f6499864a874f 0x1a2a2dcc4ef0b71 0x1d8410446438a06 0xbb44de46d18582)))) (q (q (q (w 0x143c28186ac8ec3 0xbf402481449267 0x31c17d814285fb 0x26f62748a008287) (w 0x402500c6d50281 0x143c3354a078192 0x148c11286348cd7 0x286617b89be942f)) (q (w 0x286e0e081c304dd 0x2192467c1ad119d 0x53c3354a1d82d6 0xb8c3ed466b8b6e) (w 0x5dc0b8864c8fb7 0x5dc0c486488c9b 0xbdc13084868c93 0x9940d3897684c3))) (q (q (w 0x1fe60d387f8943f 0x26b250cc1c31431 0x69c30649ad89d2 0x18364908966834f) (w 0x154c478c2f711e1 0x18d2278c2f709e2 0x88413745538986 0x68c451831e8c6b)) (q (w 0x75e0eb82a09243 0xc9c1b488631179 0x8163e982048543 0x1dca3e9c061113d) (w 0x1d40b0477385ea 0x28660158a18913f 0x20ba278c1c309e1 0x70c4df482f831e)))))) (q (q (q (q (q (w 0x172e1f485ca937f 0xb124dcc1a11371 0x2dc38a4a21887a 0xa861eb82a08e2b) (w 0x232a1e7c325079d 0x1e541f283eb064e 0x163c488855087d7 0x85c10448cb8e92)) (q (w 0x139631584e49447 0x10d6247888b0869 0x2302512c857091d 0xba513c48b084e) (w 0x1232017c48f06be 0x142c356435f88b6 0x1b12356c6d30d82 0xb2360c6c90a0a))) (q (q (w 0x8bc1ca46c993c2 0x41415c46d389ba 0x28a628386a893c3 0x572515c2550639) (w 0x19243344a2d8e82 0xdac1c846498c9a 0xdac43183908c9b 0x218e08783f08cd3)) (q (w 0x11141e9844b1101 0xdac43a48818892 0x28c60d0813e945f 0x198a519c4670885) (w 0x1414351466388ce 0xa6c50746a38d42 0x28d63078328941f 0x26b43e58219137d)))) (q (q (q (w 0x26b62a0852c8f97 0x1a524f2c58913c9 0x136a34ac6990a16 0x1db41b944db850e) (w 0xd5407e47698ed2 0x28a435f435586a2 0xe4e3e083928d7f 0x1afc282850b0d55)) (q (w 0xdac3e888428d7f 0x21d419f849c9453 0x28de001836b0f8a 0x227a422c12f1089) (w 0x4a4444489f8246 0x47c4874889800e 0xc9c1be88bc921f 0x106c20f8a349473))) (q (q (w 0x145a20fc3b50842 0x1014442442180ea 0xdb444444059032 0x105620a864e8a2f) (w 0x1ee410581bf0f65 0x1ece407848c8c9f 0x122a40cc77f0389 0x67c24548858332)) (q (w 0x28ee0fe80a4946b 0x1e7251ec5590f1d 0x28fe18e831b0f12 0x582520c19913c5) (w 0x29160708a4380f6 0x1b1a1c0c38109ad 0x1492363ca150a02 0x16431d498f931e))))) (q (q (q (q (w 0x21a43424a478d02 0x5bc32848698cce 0x7a40e246518d3e 0x292e070888e9493) (w 0x224a0bbc1770d09 0x1a82392c3a30e4a 0x199a34ec69d0a16 0x1fe431d417782ee)) (q (w 0x1b1c35546a19146 0xf0c24746ab942a 0x1fe610c82048d8f 0x123a50ac2a91455) (w 0xf120d7c3c3035e 0x13a445a4a2b84be 0x166614c8598916b 0xc32363c1b30d8d))) (q (q (w 0x9944bb4a4d8c7a 0x1ace50886b292ef 0x154a4a7c27b129d 0x253c1614553837e) (w 0x724075494f858a 0x98e13185a681d7 0xb96172819110c5 0xc2411f82c9128d)) (q (w 0x218e0b988928b4f 0x224e1e1819d091d 0x1ac2186c5a70619 0x540e745a78d5e) (w 0x1abe12e8674802b 0xd8a508c5590d19 0x1a621b1c017001e 0x200a330c66105ae)))) (q (q (q (w 0x186c11c4699901e 0xa943c7461b846a 0x25fa527c97f05ce 0x293e52781f7109e) (w 0x53a528c05902a1 0x1b6608288390db2 0x53a247c77d091d 0x13d4377477d820a)) (q (w 0x294e39a831e8ddf 0x29560a086d50201 0x24da52bc09d028d 0x20bc3fa41218242) (w 0x11c0868140905f 0x29660298150926f 0xd461ab83511085 0x25ca1abc1250889))) (q (q (w 0x15044134973824e 0x1364276858694b7 0x2976144858e8b0f 0xf9252fc2590ce9) (w 0x22444414a6191a2 0x220e24a87c10652 0x1e3a448c2350ce9 0x131c4804a6392a6)) (q (w 0x299605c88209203 0x240626389010aed 0x19d21b1c363066d 0x1044444a67847a) (w 0x83c15d48898412 0x18f433f4215842a 0x11b6236891094d3 0x29ae0ce88350919))))))) (q (q (q (q (q (q (w 0x29b623881a90915 0x29be0ce889313f9 0x122a538c6f90ce9 0x27f2539c4710326) (w 0x25ec33a49fd8e42 0x25864b081c492f7 0x81a53ac4c50a4d 0x29742bb42079112)) (q (w 0x222628c81c50a9e 0xaea4c1c9830aed 0x168c351472b8e56 0x19242f3865094bb) (w 0x276c33a464982c6 0x240253bc07f0ca3 0x29e60e287550b06 0x714194854d1201))) (q (q (w 0xdb453c8009066e 0x29dc2ae85f9072a 0x243a53cc4e90ab6 0x1942487c3290e92) (w 0x1adc1058a77014a 0x47c48784c50aee 0x156c2ae85f90012 0x29de53c854f09d2)) (q (w 0xfea03ac07511bd 0xe5c147801b087e 0x1ec1948749136e 0x153c53b887310f2) (w 0x1d42ae85f914f2 0x125445640758ab6 0x146c30d8650887f 0x236c144820b0aee)))) (q (q (q (w 0x24042c784e9038a 0xfea24ac4f50a9a 0xfee147800907ba 0xca43a4836d0929) (w 0x15742fc843f10fa 0x71412c8650892b 0x21ce29384f509d2 0x30e21c843d0185)) (q (w 0x30c1ca805314b9 0x1f8c1b684488187 0x1924061800907ca 0xa9c2c781d101c6) (w 0xa54140828b0512 0x8fc439854f0aee 0xc9426283630a4e 0x13a403a8667092a))) (q (q (w 0x15742fc843f09ea 0x222203ac55b0ab2 0x22b2061c4f50b12 0x1d406183ab0762) (w 0xec427a897c8187 0x30e03a80c3038a 0x1f042a683b1136d 0x8ec2d68a5881c7)) (q (w 0x276c18486750baa 0x74407182c90d46 0x7840ed82af12ba 0x15342bb855d052a) (w 0x30c26386670f82 0x1d41dc83b500ba 0x1464456405d8ab6 0xeac1d882890aee))))) (q (q (q (q (w 0x1742a789b70a9e 0x1d2202ec0750762 0x27cc2c740c38762 0x13d428e896081c7) (w 0x260c14485710b16 0x1f3a153c07f13e6 0xa9c33a89db13e6 0x1d402e80c301c6)) (q (w 0xc3202ec6810ab6 0x1d63c5867503fe 0x289a061c10b0eb1 0xac2071c9911276) (w 0x2802085c575051a 0x130c29342a78122 0x240628140855f 0x7040e1826c861b))) (q (q (w 0x82431387b084db 0xb8c128894686c7 0x5c1a042e383ee 0x8e400a8234887f) (w 0x6be21681ae802b 0x2532216c9e90e5e 0x298a24aca630436 0x131610b822112c6)) (q (w 0xda627783690ed5 0xa72263c1c91425 0xe3c25a429d87a2 0x16321c7c23b0a4e) (w 0x1fea2c4c2eb10ba 0x11a639784690982 0x10fa0eac1d5112d 0xabc11d84b5069e)))) (q (q (q (w 0x38a21fc4c3038e 0x11942df40e3834a 0x12d411883968b7f 0x189e03783968bf3) (w 0x254c35b84e90975 0x11444d644bb93fe 0x1a3c324c6850e96 0x1a8e32b868d0d22)) (q (w 0x19d2397c4e91381 0xec48f47598a12 0x1e2e01d88028ed7 0x53a3d8c80f0915) (w 0x199c19f839900a6 0x252c081843d0012 0x1a8a3f1c2c50dce 0x1a22439c65705ae))) (q (q (w 0x15641f548798a0e 0x222600280030aba 0x14001838707d5 0x175430c885a912f) (w 0x19fc0c5883a8c33 0x28ac11f825d0c76 0x1d2416489e50d0a 0x1f3c2c6844b08b6)) (q (w 0x1a1c33a868909d2 0x142c28785070d16 0x16f4289485b8a02 0x1a8a289c67f0a0a) (w 0xb9c18886211392 0x1dec16481370a26 0x1a14225853f0586 0x1a42188c43d02c6)))))) (q (q (q (q (q (w 0x6fc38181cf138e 0x1edc10587b912f2 0x141425f45138a7e 0x1a444e184fd0aee) (w 0x25e43ba85df0b1a 0xaf444780b90f6a 0x192c07385130622 0x14fc3b4807f0fea)) (q (w 0x1041b98689087a 0x39e344875906f6 0x64073888d0969 0x1a3c21e89970fc6) (w 0xdec1b9855f093e 0x17fc2da86050b6e 0x1fd44e2868508fa 0x58c22585630ab6))) (q (q (w 0xb9c1d681ba857b 0xb2409b86a308be 0x156c1cb8485057a 0xdcc0b1855f0ac6) (w 0x1a2a15ec7f506f6 0x20442f8869109ca 0xcd425484030e92 0x1a34225832b0716)) (q (w 0x1a0c2ad868f0abe 0x1a42188c6890ac6 0x117c230867d10e6 0x1a2c33a87c1057a) (w 0xe5c24284fd0a12 0x1fd40b189c50622 0x10f40b0815d01a6 0x157c344855b0ac6)))) (q (q (q (w 0x1c7215ec37b06e6 0xdcc1c382bd0a12 0xaf6495868906f6 0x1be449a8019111d) (w 0x245422d86908623 0x19fc5348657059e 0x58c347819f0326 0x15bc10881d4875b)) (q (w 0x29a42de8a4d052e 0x1774347864b0cfe 0x11f42ff85b50c0a 0x8e426987c683ab) (w 0x1a2c0ea819b04ba 0x100c340832d0a02 0x11f42fd85ef06d6 0x1a0c0b183ad0d0a))) (q (q (w 0x158c0ae868d138a 0xdec225855f0ab6 0x1ffc18c41d58942 0x177c4bc42118636) (w 0xe5c1cc84d31212 0x17bc201832f0d02 0x201c225847d0bf6 0x157c29a86870b1a)) (q (w 0x34c13d821102c6 0x1a14209801b1172 0x1a0c44780131082 0x192c17382c31496) (w 0xa0c30642978fea 0x286a1bdc1c306c6 0x16341bd831109d2 0x1dd413f87f112fe))))) (q (q (q (q (w 0x2e445c82971496 0x1eb214bc2e70586 0xa5c1bdc0410816 0x65c0cd81571172) (w 0x9cc0228688852f 0xb2416282c30406 0x1a1c34789c311f2 0x158c2b0855d0f56)) (q (w 0xa72022c7ad07fa 0x70c1b187950506 0x24b433a42839092 0xa0c188836b053b) (w 0x21243df8477064a 0x1a0c20083d30892 0x2e413f8a4b081a 0x17bc0cd815701a6))) (q (q (w 0x184c2fe862b008a 0x192c20c88ff0bf6 0x67c342845102c6 0xa5c34881910cae) (w 0x1f140734045832e 0xcbc22487bf0d02 0x100c34383d30656 0x1a3c3d1855b0802)) (q (w 0xb0c16489ad0afe 0x11440ab80d3008a 0x17f431585fb0bde 0x65c325841911fe) (w 0x195c0cf868502c6 0xa5c348868d0322 0xb1c53282c4808b 0x14143444045808a)))) (q (q (q (w 0xcac340839906d6 0x1eac3438403065e 0x17bc02285290abe 0xa5c34888ff0bf6) (w 0x195c0ab816301a6 0x67c34284190322 0x1a12022c1970c96 0x1f92073c63b02ea)) (q (w 0x55e0fe86110abe 0x1fc0ab83111285 0x207a141c7630eda 0xa0c3df8297857a) (w 0x55c18880090176 0x55e03f87630eda 0xa0e28f81df04e1 0x1a24141896f1281))) (q (q (w 0x27c3b68311008a 0x1ee2022c07f02ba 0x284c10b80450f8a 0x202c00d89790f6a) (w 0x116001807f0eda 0x12d428f81df1319 0x4944d142838ab6 0x6400d839900fe)) (q (w 0xd8e022800300fe 0x19fc16787051071 0x14cc29d82928817 0x1e042208a61019a) (w 0x65c3a883151186 0x102c12e8313033e 0x195c19e809f0c76 0xdac08887c51312)))))))) (q (q (q (q (q (q (q (w 0x1be40f7823f0cfa 0x40c0028a130476 0x1fc1b1815f008a 0xc4c00e87c48627) (w 0x7244a0401d80fe 0x1a2403f80030f72 0x760228125003a 0x11603f84370149)) (q (w 0xe5402280410c9d 0x1f42189c07f072e 0x1141c5864f007a 0x55c189807f069e) (w 0xa5c0e74313803a 0x1ee40df87410eaa 0xe64020820b0012 0x740ab807f0626))) (q (q (w 0x2415e87548083 0xe6402080a506da 0x10600e807f0626 0x7403f80450f89) (w 0x8043cc40458082 0x26a400e8041008a 0x1a1a00ec04100fe 0x19f40ea80418a16)) (q (w 0x5843ca80d30622 0x1d5406d88d10892 0x743408007023e 0x6641bd87e4808b) (w 0x24091815d02c2 0x48c41440db808a 0x11400480db0ac6 0x1a042af8896808b)))) (q (q (q (w 0xb0c18785f481b7 0x2714534853b0806 0xc1f588890f2a 0xcbc341867f000a) (w 0x1a0418880db0d0e 0x1a0c06981630006 0x1a4206dc979047e 0x1e9452d83ad115e)) (q (w 0x1a3434789c514d2 0x1a2c2af855b04b2 0x1a0428585010d0e 0x1a0c0cc864b003a) (w 0x1ee441c85d90b6a 0x8f411f80db0cfa 0x644bc867f0c76 0x21040cc819d01c2))) (q (q (w 0xc00e815d02c2 0xb3c3c140db808a 0x49408186570cfa 0x192c06d867f02f6) (w 0x7bc4bc823f01ba 0x195c0228019047a 0x55e280868a81c3 0x1a044bc80e104ba)) (q (w 0x267a070c045003a 0x140434584e9115e 0x8f20e7c45b0fc2 0x72402041d58486) (w 0x21e40e7869103aa 0x11400e86810cfa 0x58c32b80db0206 0x384383867f02be))))) (q (q (q (q (w 0x11632b80db024a 0x11403c80730f31 0x24c4390868a81b7 0x36c385880f0076) (w 0x116c3e740e1808a 0x24c4283868b0d12 0x1d0c48a853f0d22 0x1a3434789c514d2)) (q (w 0x1a04020855f0ab6 0x19fc167819902c6 0x158c02041cf833e 0x73e34081cf03ab) (w 0x80600e81d50d01 0x116427c84fd1289 0x8f6344848508b6 0xd5c24483791199))) (q (q (w 0xb1c0fb822f047a 0x243ca83dd0182 0x73c33e807900e6 0x195c02280db01c2) (w 0x8062948201003a 0x1e142c385970469 0x304221845b060a 0x7fc304893504f2)) (q (w 0x73c33e819f0402 0x2406d865701c2 0x74022807300f2 0x7fc1f187948403) (w 0xec100423584fa 0x73c33e82350d1a 0x1e400480db01c2 0x7432b804500e6)))) (q (q (q (w 0x1140c9899a808b 0x102022c0450222 0x11400e8681083a 0x155c42d86a28083) (w 0x20840608443026e 0x49430489350592 0x141c3448163008a 0x19fa039c01d0d02)) (q (w 0xb2416882950ede 0x14a44e188f90dca 0x1c7c33f40db8d1e 0x195c45a823f04ba) (w 0x36c3488a330e6e 0x17f431584430896 0x159c45a40e18902 0x1a4441f890f09d2))) (q (q (w 0x18ac225843901b6 0x1a1407084810bfa 0x8a403c871b008a 0x80627487ea839f) (w 0x270c06d89850979 0xf740e782010d22 0xcb40b080790e36 0xf4c20083ff01a6)) (q (w 0x18ac2f7822901c2 0x1a3c2ff85b50bfa 0x140434585070d12 0x1a1c2ad80730cfa) (w 0x58c24085fb0a16 0x1a0402286850746 0x14a41fe8041003a 0x97441c867e81b7)))))) (q (q (q (q (q (w 0x240e4823b047e 0x554088811f0cae 0x1cc33e80db0246 0x1a1c2ad85010d16) (w 0x120430285dd0a16 0x1a1400e86810746 0x58c1fe8529008a 0x14fc42d40738082)) (q (w 0x14a416786a30e86 0xfaa06dc68f0cae 0x1d94308831112e6 0x29a406d41cf824a) (w 0x19f436f80db8cfe 0x66c036818f039e 0x104039863b032a 0x11400e868102c6))) (q (q (w 0x55a020c3fd0a52 0x2dc004897904be 0x1b442987d302be 0x712039c01d0d02) (w 0x28fc3bf89d909e2 0xff429480db04ba 0x1a2c2838689056a 0x142c343855b0a02)) (q (w 0x743408041008a 0x24f438d8a2c81b7 0x2ec38d42359246 0x21b40ad80e100f2) (w 0x156c39f80db0222 0x140434386890d16 0xe8c114850b0a0e 0x1a0402080730c76)))) (q (q (q (w 0x36e0228685003a 0x248c49e871b10d9 0x61c0c0864b0cae 0x38602286850452) (w 0x36c20c82350c95 0x8a4039863b01c2 0x11602080450d0a 0x25d2039c72d02b5)) (q (w 0x1d5c0ad871b111e 0x74114876302ba 0x106022867d0082 0x740208079039d) (w 0x11433e83fd0a52 0x1040ea86828083 0x108a020c01d0d02 0x1a342af8687003a))) (q (q (w 0x9242cc401d8082 0x1061858309048e 0xfe220803f0885 0x208a022c37709cd) (w 0x12d206dc1210406 0x96430f40e18672 0x1dfc4b58a1a8243 0x10bc26881ec839f)) (q (w 0x157c29885390936 0x17645d805c83ab 0x112101c4eb1105 0x23cc3e742358426) (w 0x8f61d887c10e92 0x29c054803500a1 0x90e1b587c8806b 0x9f64fa81e50e11))))) (q (q (q (q (w 0x20da14bc36b0dad 0x1adc10842b58326 0xbbc16281910116 0x76437c410f821e) (w 0x295a15ec1ff0472 0x1eec224409f813e 0x6a4502430f888a 0x1aea188c93b019e)) (q (w 0x1362189c3a1074a 0x13444b7432d83fe 0x71c261861f096a 0x1714126432f920e) (w 0x2dc0af424d8b76 0x1a3219cc07f0e32 0x288426d434f8d86 0x25f20f6c2e703da))) (q (q (w 0xd5e36b83950bbe 0x10f43f9837d0fb9 0x1d4414382c306ae 0xb8c0ff89670476) (w 0xed41af435785ce 0xde60e1895686c7 0xdee192854d136d 0x1cda1bec41108f9)) (q (w 0x221c5c32507b2 0xe86491889b0fa6 0x24da1d2c4631221 0x634061418f831e) (w 0x6361c28a388187 0xa82196c9490659 0x5d439242a190d6 0x5a60b486d8875b)))) (q (q (q (w 0x1721fec1c30975 0x874262405d8056 0xa4614883fa87ff 0x36a1fdc259087d) (w 0xbb424a40db800e 0x104e36d81508817 0x53a205c1c30815 0x15e02b82450db6)) (q (w 0x1e42122c22509f1 0x1d4c33a441d8222 0x201c0ea843a886f 0x23ea21cc2e70586) (w 0x1a14347843b8822 0x117e21d8684887f 0xa7a230c1ab0915 0x23041dd83e91176))) (q (q (w 0x1f7c18d429f86be 0x136c0e2435f84a2 0x3ec0d6802c8777 0x7e400a446381fa) (w 0x140038082802b 0x126e18e867e892b 0x199432c82db0d35 0x12fe0e487b88977)) (q (w 0x131622288e10891 0x1a2a272c2d10e4d 0x246a278c68709fe 0x3e21f7c3ef0daa) (w 0x7d20cac023032a 0xadc01981f5841a 0xddc22940338572 0x27c41e18310856f))))))) (q (q (q (q (q (q (w 0x114e0d787b28623 0x11c45368837102d 0x1a2427e868a88e3 0x13f60ab868089f3) (w 0x3e2289c45b0bc5 0x292207fc0ff0516 0x182433a43fd87fa 0xbdc289831a8a63)) (q (w 0x994014803485ef 0xd630f86748053 0x20aa289c267055d 0x77c33a453385f2) (w 0x14e612c89d883bf 0xb0c162827b0421 0x80e19382028a77 0x155e19487c114e9))) (q (q (w 0x19b434f81690d2d 0xe9445d45678cbe 0x23b41a883288b0f 0x165e2e882ba86a3) (w 0x9f64fa827d04d5 0x203a2ccc07d0ce9 0xb841ae41af835e 0x7ae0f5836086bb)) (q (w 0x19fc31d81730ccd 0xd8603c853c82e7 0x14f603380dd02b1 0xf6c47384650de5) (w 0x194a1edc3251352 0x512282c6550a0a 0x5160268227070a 0x2012113c36f125d)))) (q (q (q (w 0x28ea1b7c0bb016e 0x204a1c2c00300ee 0xcb431245bb8382 0x7e00f8054865b) (w 0xcb202ac4cf0969 0x213440e432d83fe 0x27b410845bd8916 0x26444078a268b8b)) (q (w 0x177e1218a2e8ba3 0x402247c48f0919 0x1bbc4df413b8276 0x1354141427d84fa) (w 0x72426387870732 0xa0e03e8a0d067e 0x7fc4b681ed0f1d 0x178e086875689ab))) (q (q (w 0x130c0e38259071d 0x6400986f8871f 0x130e25889168033 0xde22f8c85701f9) (w 0x68c50a45f583ee 0x8ec25683968bfb 0xcf403e8398895b 0x12b4293433d86d6)) (q (w 0x183619a8744895b 0x17ec20187a10901 0x100e2d885ad0be6 0x1362034c1c900d1) (w 0x2892253c523094e 0xb9c26a44d98362 0x183e191860e89ab 0xfea30fc0190ce9))))) (q (q (q (q (w 0xacc2aa838f0ac6 0x259a1fdc49f0816 0x1bfc3af440b9226 0x6da03cc15500f2) (w 0x149c3fd80970236 0xa342a482b303d2 0xb8c427831b0872 0xb9c4a382bf062e)) (q (w 0x16d4413868e812f 0x58c14a814b0b62 0x14fc08180530636 0x1a0c4d9809712ce) (w 0xb9c18b82e3109e 0x1584325866703a2 0xb9c29a8966812f 0xcbc4b2833a8297))) (q (q (w 0x192c427898b0296 0xc6c0b185610d06 0x1a0433382e7062e 0x253c37f8a0b002e) (w 0x14c11980970ebe 0xb8c4a381fd1366 0x152c21c409785ce 0x26540ed82bf038a)) (q (w 0x8ec03c80968297 0xb8c4a381fd0296 0x1e6173831b062e 0x25e32280590d61) (w 0xc5c171873500f1 0x152c4b4407985ce 0x95412881c506ba 0x1e6173807904ba)))) (q (q (q (w 0x7fc26385170011 0x4a4304414b893a 0x103c43041db85ce 0xc4c07e86710d0a) (w 0x554007845b036e 0x640e486f900a6 0x12740a581db0012 0xb04373828509aa)) (q (w 0x18240ff81030262 0x1e4173880712ce 0x25ac18a816304b6 0x6612e8255038a) (w 0x644cc825d0d55 0x8b41ab8255038a 0x71400c885d045e 0x201a00cc25d04aa))) (q (q (w 0xf14465414b88d2 0x261c11d41db836e 0x52c0ed8155023a 0x1adc14688070262) (w 0x1cd40fe831b07f6 0x293c53181ff0816 0xb9c03c8019062e 0x1e400c8a4f0aca)) (q (w 0x253200cc0790bea 0x85c18b81c30ae2 0xde4381821b05ce 0x85c2a389aa80f3) (w 0x20aa08ec2e70e06 0xb9c18c831b07fe 0x18d44d5414b8386 0x6fc17387f313d6)))))) (q (q (q (q (q (w 0x640a581b308b6 0x6c417b414b80f2 0x52c015826282ab 0x49429d414b82aa) (w 0x55603c82e7032e 0x19cc32281750d79 0x10441d9847a83b7 0x76c073866d0dda)) (q (w 0x112c2c6853f087e 0x1ccc14a82ad0442 0xc6418d88a70fb6 0x5540a582e70d06) (w 0x16dc423814e81cf 0x15b43b086ed0c46 0x10fc208844b0dca 0x112c22f41db8d0a))) (q (q (w 0x1a0a10bc21b0fe6 0x5540a5801903b6 0xa5407381ad02c6 0x85c45c4155855a) (w 0x52c34181550206 0x39e14a80e702c6 0x14fc47888e50cf1 0x1a3c00c82e701ce)) (q (w 0x14d42c640e7855a 0x1d740a5c97f0442 0x39e03c82e701ce 0x39c08e814b0581) (w 0xaca08ec2e700f2 0x4740df81c30ab2 0x6da03cc07901ce 0xaac132845b08ce)))) (q (q (q (w 0x1e3c1088079038a 0x39e2a782e70ab2 0x1e3c13f84d312a1 0x39c4b3842f0ab2) (w 0x47601582e700f2 0x52e26982bf0989 0x9e40a581ed09c1 0x10bc3ea8559023a)) (q (w 0xb9c03c80e712ce 0x2c4066411d8056 0xa9414940b187ee 0x15dc24181b6819b) (w 0xaac0f081e504ca 0x4c405880cd038a 0x47416182c10b8a 0x2c603c82e701ce))) (q (q (w 0xb2a066c2e710a1 0x10bc3c788d309a6 0x39e01582e712ce 0x25fc18c819b0c69) (w 0x33407381c10502 0x33601582e7085e 0x1c10488050f3d 0x1fc446982bf000a)) (q (w 0x1e3c108819b10a2 0xb9c05880cd0a9e 0x2c62ac80790032 0x6436884d31179) (w 0x1e3c403854d0fe6 0x2c446d82e70ab2 0x134c22340cd80f2 0x234c15f80070412))))) (q (q (q (q (w 0x236c3c780cd0fe2 0x156405888070fe6 0x2c603c801905ce 0x1e3c5318a1b12fd) (w 0x143434340cd85ce 0x6408ec67501cf 0x152c13d84388263 0x2406088048297)) (q (w 0x252c44f8a430412 0xc5a0aac12510a2 0xb9c134843307fa 0x22041b58206836f) (w 0xb9c2af81251296 0x1a0c4c580790032 0x1b420edc0b10262 0xe6c4dd85130776))) (q (q (w 0x11f4240868b0896 0x5442d685fb107a 0x61c0ed8667108e 0x1e400c82e70c76) (w 0x192c341898b0262 0x259a10bc0b10d02 0x8863688555050e 0x40c03584030299)) (q (w 0x8841b5888112a2 0xb9c0ed86670abe 0x2c409886831316 0x1e43408217036e) (w 0x43c32b406b8032 0x1ac0b8817d0cce 0xd8c0e7406b8c96 0xb9c0b183b71056)))) (q (w 0x6de3218674821f 0x1cec421820703d9 0x714423833b0656 0xed40cf85130cce) (w 0x1e400c81b706c6 0x157c32586831316 0x1ac3428131021e 0x58c0b10d02))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,846849518089030855946956030024),(10,8671005639326553186472),(12,1139528366422450351),(14,1433759),(15,673463562802440916150704545799),(16,693282995252667918627511648273),(20,4300385880692834866341770484220049),(21,139104932995265),(23,557135888315051691075982991500),(25,6368939076971017257972522568499240),(26,1040428282355720238),(29,217),(31,8117513250619136376978),(32,117277610963797497126060049),(33,370240508544743051130977787889309098033158),(34,33853944816850376856010792),(39,544755278406032920444406988938),(42,71637525826843542858285222),(43,19647258389713345988214801),(45,927828394320977935),(46,9335174030111171772494),(47,23575750664013640577925126),(52,8671010148973494280327),(53,626462344531037270911402754070),(56,113809185431598),(57,720663362091008134),(58,96722736381093845670297617),(60,1139528366422450349),(68,1035951623716331725),(69,1139516820946149533),(75,9150512881256066441231),(79,66498631664601462463430801),(82,1035924132972314758),(86,111838108835827811588161620),(87,544757696257681158551681302668),(88,626462344531037270914556870678),(97,87421711753363),(101,932356186829086859),(102,626470808745795557088709394576),(103,123708816728209),(104,66801121396443998319747208),(109,8929282580402863816843),(112,8560329705973458714759),(113,132506251927705),(115,1884207),(116,963857192078991494),(117,1040428282691068039),(127,7969808679346279465096),(133,1103501218603802792),(140,129207381500043),(142,1884334),(144,1085494515534741673),(157,547234786147519752868272906376),(158,68009899709672679297040544),(161,76472675473257231524511897),(162,507612242114560930430376452250),(165,1139544309341053109),(169,18136064199188363872485390),(170,62568847983097573956378774),(171,1966159),(180,19647221500728248306376718),(185,105563720646689),(187,123155906043937),(198,133056813514957),(199,8117283551094550700171),(202,65287861012938631364616327),(211,106114483200145),(215,123709890437265),(219,1966254),(222,222104838832168),(232,117658348617751),(234,1139544311622803643),(235,3874104517194728964120),(239,128104447197230),(245,128102769434758),(246,9334966838136812249258),(250,32038452901873012317683722),(256,76473708765689471984959700),(257,9187564045424532250829),(258,6862972516324592582815),(259,8929278091647650201771),(264,869298094256513184),(266,1414190210337841178),(272,5132063721132225743661129643966636),(273,1892466),(275,1062978718568669323),(280,11879637135),(282,33853944816850376856051752),(283,1013397337870123150),(286,1139543212648177871),(288,1747432393037717551),(289,129207784562827),(290,1135037413930401981),(294,33852284366665173459894312),(295,33851841631294956146851856),(304,1139516820207952017),(310,1080969475833340078),(318,5132063721132262641663872142262416),(321,1058472919918043271),(328,66498890031615083761713286),(331,129206509445262),(334,1687726),(335,76473450434699700305772704),(336,1090000317608280269),(339,537329149327595157081480634511),(343,1085494517749383337),(346,1013430875927601309),(347,4021822604765838245916),(350,1058448728514699406),(357,115462278439071),(364,11806479223652350337056),(369,106115422871725),(370,106115422740637),(382,76472675437228434505547921),(390,544741980111323183732053065862),(391,9298167931629888307354),(392,1121520013012082833),(393,1080987069696835665),(400,216059672625224),(406,9298240006267967332527),(407,72846303919362302492926121),(408,37783396492999085485949016),(409,1085485721589465289),(411,1085481323139809415),(412,932341340871843987),(414,1058464123825021063),(417,72846340956976084891861126),(423,111063224967282),(424,129207180583116),(426,7416487435122425118868),(431,869290946961080462),(432,1040428282691182727),(433,1139543211977072800),(436,1139539912099848367),(439,129206509035667),(444,1139543759182471338),(445,139104932765884),(446,12987052816778924843040),(448,1058470171273437386),(450,1035941726299480203),(453,139102651064474),(454,2040014),(455,8892371099300633370793),(456,14765605011),(457,1085484072322023622),(463,12987052816778052313120),(464,87971601784977),(466,1139547061408899277),(467,15436726319),(468,1013423729303625881),(470,3579082724898160984081),(471,123709286916303),(479,132505379938449),(486,1080987069898670224),(487,1008923428546789520),(491,132506923581645),(493,601709891343842495853308788871),(495,133605092835482),(501,73148646126795141430788234),(503,1085495068377948360),(504,846779545021571226),(514,129207717535959),(515,1013430876330533009),(516,1135036313143730330),(518,109411608748178),(521,19647258394216945615552526),(522,7600743172038122463310),(523,1824026575072108616),(524,6510288921),(526,87421711753366),(527,76473450457220447221768399),(528,1058460275534192779),(529,1687655),(532,136903761952921),(534,139103321661585),(536,869295895300268189),(537,1085495067438227601),(538,74961702814824861019668632),(539,932341891298746414),(540,9335151513209727836338),(541,36574286124867380379582496),(553,1013424276106322065),(554,4575211411229903487004),(560,1013430876934512797),(561,4381495708741934918596408827347078),(562,14832697501),(566,9335169527061703041229),(568,76473598008643490063556753),(569,139103053611165),(570,869291496448450713),(579,869298093987979409),(583,1085491219214500000),(586,927828394523099279),(589,101166882226240),(595,72846488553457116522037415),(598,8892267506061763010702),(604,36573880323514957748928556),(605,1135009371148263485),(606,931039717331005828323848421448),(607,70730683680983608022089863),(609,8892389116445774422183),(610,1089988771125084306),(611,1040445325121503367),(612,8597119600884155211944),(620,1013424279059439769),(621,139102986346675),(626,37782916774043986778521632),(627,33853944816841031007174696),(632,1966310),(636,1966314),(638,1966286),(642,128658296733720),(649,1085494517749522601),(650,121510599155912),(662,37783211944482009621430304),(664,1058449279075696686),(665,76473708544979550105477272),(668,9335137998015349252265),(670,5903674260600472608903),(680,1139545409590984885),(681,9298244509318174343337),(683,9187564032779678744752),(691,4543735176413940246811616043212814),(697,15705161775),(701,106114214731921),(706,8855301948225745174700),(707,9335169527061703123161),(708,1139540460647653546),(713,213856219643910),(714,8486466158039661658246),(715,37783211921946417352228890),(716,113809051148334),(717,220457719136328),(718,222652312666118),(719,1842004685268148230),(720,132504104632497),(721,19647110820264355939139598),(722,3547451),(723,9298276038911934242894),(724,3481873),(725,3449113),(726,3383583),(730,3449209),(731,3547423),(732,1139539912234213546),(733,1080969475833340048),(734,9187491979582747443345),(735,1058459725308846237),(736,123709890896079),(737,1589839395187032124),(739,4206091864026900660242),(741,8855450582408893153424),(742,3383611),(743,3416379),(744,132506251952281),(745,136355079839911),(750,3547457),(751,1058470171139063982),(752,3579064710499651502097),(753,788217906391654539),(754,106115020071065),(755,1139534415280070816),(759,3383639),(760,68009604453651418717520008),(761,3449175),(763,1049465718582927530),(764,70126220951338424833982641),(766,869290946692620441),(768,3514721),(769,995407130697097394),(774,1085494517682487497),(775,9335169526511208890573),(776,1089973925906169995),(777,3383667),(778,3416435),(779,8117288055794293702795),(780,1020135437826175646525613670425),(781,1049465168827113642),(782,869295894964723857),(783,1058448726903808046),(787,936862535235395729),(788,932333094467453063),(789,3416445),(790,136354878636147),(795,7600761199081552486428),(796,129207717437594),(798,136349642924089),(801,1966127),(803,7140032177226189398194071995605024),(804,5030592243525357695901942218489885),(806,129207381909651),(808,15705358510),(813,7084252354570109820987),(816,8486340029207381065789),(817,1139547059998621724),(820,9298240006267967496339),(821,130873820743436558292697102),(823,8486340030308973068315),(827,16108011694),(829,129206173802669),(842,126457663143994),(844,1085491219751624904),(846,126457663193152),(848,1085473624343945232),(853,16108044494),(854,16108011726),(855,132504104607790),(857,9298086840439994327101),(858,7651246166),(859,102816753819802),(863,15705358542),(864,138554170458236),(867,1013428676904624273),(868,8892123369431062618246),(869,9298249016208954138736),(871,932356185352691847),(872,8633923006042299809964),(873,71335294263840300300902575),(874,14832836817),(878,6420237140058287759494),(880,3088705),(881,1425521),(884,83022926962826),(885,2892063),(888,9335092949373081411738),(889,129207381934287),(890,119311240405195),(891,8892380109248801398926),(893,932333094467477639),(894,7600896314770914394139),(896,136355885244596),(900,1139543212648366288),(902,1139543212648317130),(903,1013424278857842841),(904,932341339932188810),(905,842269349062525062),(906,10403111055),(907,1085491219751624864),(908,932341340871843994),(911,29319845686888028321480733),(913,1139516821281800360),(916,10537361542),(917,1292566082363932698),(918,87421711769734),(919,1139543212648308924),(920,9298240007366338158752),(921,1139531664957218976),(922,106115288629401),(924,932332544308994191),(925,1085491219147604166),(926,1013430876330262681),(929,36574286084320138514333728),(930,1085481323207401670),(931,26599578080260235488083990),(932,16980353224),(933,136354475982937),(934,29319698144468883111936022),(935,932333094467485835),(936,106114953126063),(940,1425515),(941,1013412731167121555),(943,1139516821147631770),(947,1058448728581857446),(949,139104395993295),(951,1085473625686343855),(952,118208238706835),(953,1085473624679514269),(955,1013431426757140633),(956,113262583087151),(958,10551803340134145040398),(959,106115020226720),(961,19647258443765338347929626),(964,136351858401432),(965,132506252443855),(966,8892393620597305336007),(967,1089974476467503274),(969,136352328261805),(970,1053957775351300234),(971,7932816108707785031814),(973,37783211921949166198521888),(974,9298010295746184970396),(979,8633918497494601515146),(980,1761394),(981,933974),(982,117657945956491),(983,106113543676046),(984,123709555277984),(990,76171218835662161023672476),(991,120960373448863),(992,132505379938511),(993,129207784136843),(994,129206509420686),(995,72846488503903778604712080),(997,626472622208528154501192302766),(998,136347831410803),(999,1139544862318485724),(1000,114912522731674),(1002,2040035),(1003,139102315430088),(1004,118211057508499),(1011,788221204657979531),(1012,8633913992245169840270),(1013,9335169527061367455956),(1014,1103514963975757970),(1015,1013431426220679325),(1016,134706416214162),(1017,1139540462862344379),(1018,87421443301514),(1019,1085497268072218825),(1020,6973707025061889966239),(1021,1085495068646342832),(1022,1013416029702013078),(1024,123709555335328),(1025,1085491220020134095),(1026,129206710821018),(1027,1139544860908855483),(1028,7416487435123968778406),(1030,1040449725315760270),(1031,15101305032),(1034,896312544523829383),(1035,134704738697416),(1036,869291496649851040),(1037,7084401006900703273116),(1039,113813010727054),(1042,1089973925570625682),(1045,9150454358654194024600),(1046,1085491220020134100),(1047,716158662683582609),(1048,1013428677173059743),(1049,9150598488137598763160),(1050,123709286916241),(1051,123709823721632),(1053,29319845722916825407553568),(1056,1013416029702013070),(1057,129206576603334),(1058,9335151503311975456923),(1061,10551929440923711389721),(1063,136902151184556),(1066,138542827675707),(1067,123709622419609),(1068,132505110650929),(1071,1292586425275514912),(1072,29319698112917294823981070),(1073,10551893430268634284049),(1074,10551803340134145040406),(1075,9298240006267967496396),(1076,123158188507169),(1079,26599578134303431016497166),(1080,29319698112917294823981078),(1082,8670987639222433071242),(1083,87421510336545),(1085,1085496717913743495),(1086,8486466158589753508040),(1087,130307229155533),(1088,61056435924611024069853206),(1090,1013430876934234265),(1091,36574286156395326617550880),(1093,123709354016928),(1095,98416425255046),(1096,96768433111086),(1097,1013428676904345745),(1098,87420973490319),(1100,129206576603271),(1101,87421443252359),(1102,4381495706021261461097490666356870),(1104,710650428004830577800832614425),(1105,106115557032093),(1106,869298643810885777),(1108,103916265373864),(1109,13556752411),(1111,1139543212648267957),(1112,129207784562858),(1113,132506990485703),(1115,9334921797192064958609),(1116,1139516821147566234),(1117,1139543212648243404),(1119,1090000317541171405),(1122,1058452027854921882),(1123,1085491220020125856),(1124,9298244509318174744777),(1125,76473708765689469635887285),(1127,1085473625417654417),(1128,116009148244110),(1130,139101778206877),(1131,11806479192865622130720),(1132,11806479192865622065184),(1134,102814740201606),(1137,8302030247448095752349),(1139,837756402579759239),(1140,1040445877024710791),(1141,1049465171377447046),(1143,1089994819244777677),(1145,134705946730703),(1146,111064097464474),(1147,1040445877025063113),(1148,14020088512500852293692),(1150,1751932692720738310),(1153,1117015867454570701),(1154,869298093987979421),(1157,12987052816778589241376),(1158,1040445326933483655),(1162,309521584070535900715876286496),(1163,1085496717980590253),(1164,1121529363223486666),(1166,1013428674152865937),(1167,1139543211977146575),(1168,7121271971551621914777),(1170,106114953126033),(1171,37783211944479808718872593),(1172,1917134),(1174,1687599),(1177,16107814959),(1178,1058448728716075162),(1180,129205167022126),(1181,123709890822301),(1183,102816485294234),(1185,1917158),(1190,9335169527061367193780),(1192,111063292403859),(1194,101716571013289),(1196,1139539913509036205),(1197,842269349196808334),(1198,1139543212648366256),(1199,8301958174457740894356),(1203,9335151511563211866284),(1206,1058470170803527855),(1208,842274846889312426),(1211,1121502421430042769),(1213,132503232192558),(1215,1139516821147680944),(1216,1139544862318485692),(1220,129206576603278),(1221,136349643120727),(1223,72846414644858892733243558),(1224,1085491218744606873),(1225,846779546430816403),(1229,123705796829338),(1230,16980353052),(1232,752189109372567687),(1234,1892438),(1235,1049437680969285774),(1236,129206509060238),(1238,309521584070576447957808676896),(1239,130305752514731),(1240,8671005660219421343883),(1242,1058442681200779430),(1244,123705595469969),(1246,1139543212648005808),(1247,9335169527061702738093),(1250,136353804386393),(1253,1040437628540108969),(1254,842269899086971035),(1255,8671005660219488985288),(1256,616567288136508743590943850657),(1257,1139513522210095258),(1258,846779546028318867),(1259,8892344072205310877849),(1261,15705358383),(1262,1916975),(1263,1917102),(1264,11584825526706189361181),(1265,1013430876128936089),(1266,1139543211708489904),(1267,1013430876934668495),(1268,123709823328401),(1271,1121520016233693344),(1274,1139543212648169648),(1275,1085491220019667089),(1276,123709823778905),(1277,1085495068646301872),(1278,1139543211977146528),(1281,1085497268072161425),(1283,65289853400915678606860424),(1284,76169411027718040785748122),(1285,932341891634348167),(1287,11806461178465904492561),(1288,2039922),(1291,9298244509318241558704),(1292,1139543762806513837),(1293,1080963428250927248),(1294,10551974491763392094230),(1295,1121502421430018193),(1296,995407130697097386),(1297,1053939631262097546),(1300,1058459725308936346),(1301,1085494517279613073),(1304,56825306493165181198278796),(1305,139102315061402),(1306,1013430876934512799),(1307,73148682988747097684164743),(1310,1121499673859096746),(1311,623996740321928744308330168472),(1312,1013430876128927897),(1313,932332544376094855),(1314,968387730009702535),(1315,113259361591311),(1318,11807033183448947097632),(1320,10551893412126692392977),(1321,7121289985950399856793),(1322,4239479217460481894408915371786376),(1327,132503030800430),(1331,93469629595694),(1332,136352327991353),(1333,1013430876665798801),(1334,1139534415279661201),(1335,1139534415279677585),(1336,1058448727910498350),(1337,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a14058845b080d 0x742035c68100d6 0x1a0403580d302aa 0x1ae00c807905ce) (w 0x2c609289510989 0x64087c50f0ce9 0x134c0f6406b80d6 0x163414386028263)) (q (w 0x4c617381310fe6 0x15cc0aac4e909ae 0xac46584b1066e 0x73413781cb0296) (w 0x19d411881d9038a 0x1cd418c81ad12fe 0x1ac00c82e700f2 0x73e07088ca839b))) (q (q (w 0x3a41aa83ef08c5 0x162428d84b5039e 0x1b4415f84db050a 0x7140a5856502aa) (w 0x65c4bf802b04ce 0x1e439a8319039a 0x3a6035801905ce 0x1b741a083d10729)) (q (w 0x1e3c25a84ef09a6 0x19da0aac5650442 0x23720aac1550abe 0x55419184f70f86) (w 0x5542ad867682ab 0x55613781e51436 0x134c22085830aed 0x63451183e50852)))) (q (q (q (w 0x286c2ac8a3d06f6 0xc640d6826f03ca 0x1cd44bf801905ce 0x201a0c6c07900d6) (w 0x3843a487d70fda 0x1102070c0050aca 0x38421c87010b06 0x79450d82bf09a6)) (q (w 0xc002818d04de 0x6b40cb81cd02aa 0xc64074897f0362 0x6417380790e6a) (w 0x288440340e180d6 0xb043c784e10a6a 0x640748a1b01c2 0x1cd418c81ad12fe))) (q (q (w 0x38603582e700f2 0x1b444b385350441 0xc002818d01c2 0x6b40d8897f02aa) (w 0x1cd418c81cd032e 0x1ac00c82e700f2 0x14d43f840e181d2 0x10f426b40bd817a)) (q (w 0x1fcc2c680bd0da2 0x64173807901c2 0x11fc28786a6817b 0x16c335839b0c0a) (w 0x286c09883930e12 0x16344a6844b07ea 0x58c4bf86750fe6 0xc640cb81ad0362))))) (q (q (q (q (w 0x6417380790e6a 0x1344066405b80d6 0x128c257805b09d2 0x75424f87d5093a) (w 0x1cd418c81ad017a 0x1ac00c82e700f2 0x2604103405b8206 0x6dc2d0814b050e)) (q (w 0x25fc02d88b90ebe 0x6403c806b0e6a 0xa7c4fe401985ce 0x21202dc45b06c6) (w 0x1ff442087ad0026 0x1e622d844280d7 0x2f616982750571 0x712066c28d0b1d))) (q (q (w 0x7fc49f82bd12b6 0x3a649a867481c3 0x1a32098c2531369 0x14a424f414b8932) (w 0x63629b868c82ab 0xf920d6c52904fd 0xf8c34641cd8a52 0x7561ef868c839f)) (q (w 0x12720ecc5290fd9 0x14a43f541db8a52 0x7fe29488be83db 0x1842103c5291231) (w 0x14a44df42178a52 0x8c629486ca8443 0x23ba119c52913a1 0x14a43c742558a52)))) (q (q (q (w 0x99e2948a1884c7 0x1f2a137c5290541 0x14a41d2427b8a52 0xa062948a3684ff) (w 0x11b2142c5290b4d 0x14a41f542878a52 0x80629482008527 0x209206dc52901b5)) (q (w 0x14a41bc429f8a52 0xa9629484c48543 0x1a3213ec52904f9 0x14a42c342ab87b6) (w 0x2c629480b0855b 0x15420d7c1af13d1 0xaf62c8858f09e6 0x18ea15fc45b0d09))) (q (q (w 0x604333864b0742 0x18ea169c16b02fa 0x66453442e7885a 0xadc2be42f7833e) (w 0x2ba15bc54111f2 0x13a057c3290706 0x106c1f987ad054e 0x8dc0ad80af064e)) (q (w 0x44422e82b5091a 0x23e4348404f8326 0x287c4518486815f 0x5c40c486670cfe) (w 0x95c036823a846f 0x69c39a42a7838e 0xad617c8319034f 0x192c15f817d1339)))))) (q (q (q (q (q (w 0x1cd445b861c862b 0x60415f426184c2 0xc540b182610c76 0xb9e1738684857f) (w 0xb9a18bc18302fe 0x199a173c16b02ce 0xc5c33f82e7057e 0x1fd215fc99d062a)) (q (w 0x5660ac80a3008e 0x58c0bb82b50cfd 0x1cb418642b5885a 0x574048806100ce) (w 0xc3644d872c8123 0x78408540918122 0x1fd40ca80f70b1e 0x11c3968133026a))) (q (q (w 0x98405380a302b2 0x1fd403940918122 0x186048806100ce 0x1cb417e81430389) (w 0xad40308023004a 0x199a030c2bf02c6 0xc5c173867f04c2 0x1860b180610cae)) (q (w 0x199c342803b14dd 0x192c32b816502fa 0x334492407380c2 0x24617c808b090e) (w 0x624342804f14d9 0x192c15f80910cfe 0x163a027c07300c2 0x19fc06782f908e2)))) (q (q (q (w 0x199c0b8816f0d0a 0x1843258073009e 0x257a027c2bf02c6 0x122c18c885701ea) (w 0x5d417c864b0d0a 0x58c333817302da 0x186027863b057e 0x15d414680f50a65)) (q (w 0xbe4230858f12be 0x192c399873480e7 0x61c03986848123 0x18ec15f81630122) (w 0x1ce030808b009e 0x20dc23088170b1d 0x61c04840cd85f2 0x22c03980cd0d0a))) (q (q (w 0x13c31d82bf02c6 0x1bd446a407380c2 0x192c2468a73084e 0x19fc0c581850d0a) (w 0xafc0b1806100e6 0x2212030c04f0c76 0x192c33386850076 0x195c0bc81670302)) (q (w 0xafc027863b00c2 0x18601d8830809f 0x192c31d83bd08a5 0x184333816502ce) (w 0x1a12030c65702c6 0x58c030807385a6 0x10dc34040618cae 0xe82045c5010a06))))) (q (q (q (q (w 0x1efc51f409182c6 0x122c53583e9009e 0x5f434281630b7a 0x33632b80910c96) (w 0x1a2c066825b0dc5 0x192c0be868513ee 0x1a12066c6570122 0x5e40c0864b1482)) (q (w 0x18432b80cd0c76 0x1a144f4863a819b 0x5940b581670c96 0x33632b80cd0cce) (w 0x1ce32b816300e5 0xf0c40740cf835e 0x18403980cd13de 0xf0c01440f582c6))) (q (q (w 0x1e24159880f08ae 0x58c18e877f01ea 0x1840678073019a 0x19d413486428053) (w 0x1362014c02904b6 0x18ec0bc864b08b2 0x195c06680730052 0x17042e884fc80c3)) (q (w 0x334030816300e6 0xa431d81790c96 0x6bc32540298cae 0x1a140bf863b02f6) (w 0x195c014867f0306 0x215c09d84908053 0x19fc2f2892480c3 0x58c07b87f502ee)))) (q (q (q (w 0x56443440738052 0x1cc0638133124a 0x29c025804700c2 0x1ce01481630146) (w 0x2433f853d02ed 0x4e409980c5063e 0x29e014804702c6 0x3dc3fa81770935)) (q (w 0xa40238163014e 0x281c41a409d813a 0x58c1c1809d10ae 0x63c3fa409d8052) (w 0x27c452867f02ee 0x58c08080f70daa 0xc3443b409f8052 0x31c492867f02ee))) (q (q (w 0x27405089b9013e 0x1ce014816300e6 0x19fc18f857b1145 0x264062889502ee) (w 0x58c01489b900e6 0x295438a80f68133 0xa40b1809d0132 0xec080409980e6)) (q (w 0x26e40bb409d82c6 0xa4492867f013f 0x12c03080a6819b 0x26401481630152) (w 0x31c066404b813a 0x31444a804b0052 0x12e0148073013a 0x28405183bf0b09))))))) (q (q (q (q (q (q (w 0x1ce0f088a880c3 0x314099853d0011 0xec0b187f501f2 0x19fc04f8029008e) (w 0x12c01480490e6a 0x45c37480a0808f 0xa240e2830103c2 0x1e4c0a08147016e)) (q (w 0x13c0b1831108d6 0x20bc0bb404f8052 0x11c0148307009e 0x4fa027c04b01de) (w 0x249445180a10e2a 0xa40b182a30552 0x1cc054409981de 0xc4441a8a310f26))) (q (q (w 0x1fd40048177016e 0x13c077802902c6 0x12c02380990cfe 0x194031829c80e7) (w 0x182031c01300e6 0x1cb42f18a31043a 0x20d40bb87f501ba 0x13c03180a10146)) (q (w 0x58c07780990cfe 0x13e023804b0052 0x28c41a815f02ed 0x13c07c80c9008e) (w 0x186014803b02c6 0x20d415881e10151 0x18444a81770622 0x3fc023804b060e)))) (q (q (q (w 0x13c07c80c50192 0x11e014803b02c6 0x11c33f81a70095 0xe40a240478052) (w 0x32406283290012 0x12e0148163027e 0x5dc292808b0d15 0x89410c88a30cfe)) (q (w 0xa72025c0290096 0x19fc0bb806d00de 0x7140638a3105e2 0xc7a025c0290096) (w 0x5dc33f88a3034e 0xa40b1804b0e5a 0x2540128023004e 0x26e4023808d0126))) (q (q (w 0x26e4014404b8052 0x5dc396815c809f 0xa40b188a30cfe 0x12c02380250046) (w 0x11940144023809e 0xc7a012c047004e 0x58c06380f3124a 0x26c52940278052)) (q (w 0x9c01281470092 0x8c04881770cfe 0xa40b18047009e 0x78c3fa80f68047) (w 0x122a012c4750c2e 0x199c0ba86850076 0x58c18c88a3004a 0x96011863b0052))))) (q (q (q (q (w 0x199c0ba89e30d09 0x51c10f804d120a 0x58c012873505ea 0x96011863b0052) (w 0x1a14071873d09f9 0x58c012867f0316 0x96011863b0052 0x19fc0c5845d0d09)) (q (w 0x94011863b0052 0xa422e83cc804f 0x1cd2023c0250046 0xf241ad81010ee6) (w 0xa40b1804701c6 0xdfc36a80270046 0x168423a4047804a 0x199c2f28773038a))) (q (q (w 0x58c38b868502ea 0x1ce43d740498052 0x5d41ad866701f2 0xa40b1868507a2) (w 0x18ec36a804906fe 0x8c01480470fde 0x1362023c027004a 0x1d3c004404988de)) (q (w 0x58c025c6fb0e5a 0x1a140ba86670186 0x18ec01280470092 0x13601380290046) (w 0x199c0b185e3021d 0x1a14026868102ea 0x9401380470092 0x136011863b0052)))) (q (q (q (w 0x134027c7f50839 0x12434281750cce 0xa40128027008e 0xa2012c0230c76) (w 0x11742454027809e 0x18ec0c58685008f 0x940ad80f10046 0x126014810d02c6)) (q (w 0x34428481190d11 0x3c407780490cfe 0x43433a815b01da 0xa40b180270bc6) (w 0x38c0ab4027804a 0x9c33381750d0a 0x1a0401480230c76 0xebc0b1848c804f))) (q (q (w 0x9c01480250192 0x124387893a8093 0x940648163075e 0x199a024c0270052) (w 0x12434281750096 0x18ec01280c5004e 0x8e01481630046 0xa4012c03b008d)) (q (w 0xa9c371402782c6 0x20ac45184ff0d0e 0x61c31d8925046e 0x19fc0b181710cce) (w 0x192c01386850312 0x19d2023c0290046 0x126287801d803a 0x1a2c219804b8d02)))))) (q (q (q (q (q (w 0xc7445181e9008e 0x199c49282371056 0x61c0b8867f0c76 0x58c01386850312) (w 0x9e011864b0052 0x19fc33382f11209 0x192c014818902e2 0x4fa023c0270046)) (q (w 0xa2c08887af011e 0x18ec33382f10862 0x61c0b880470cfe 0xa40b186850312) (w 0x8e01380230c96 0x8a013c1111335 0x8e0b18029004a 0x9601d81a91239))) (q (q (w 0x8c33f8a6911ad 0x11e2b181d08053 0x168c08180531351 0x17542d68047029a) (w 0x92c27f8a4d0d0e 0x64c34584f90cce 0x122c401867f14d2 0x9431d802308c2)) (q (w 0x9a026c45d0076 0x238c24540278326 0x1864018422809f 0x18e11f84e309c9) (w 0x1a1c01d845d00c1 0x156c026406189e2 0xb244de4065834a 0xa411f83090d22)))) (q (q (q (w 0x8c2ad8a4d14d2 0x158c03040298cfe 0x1d42ad8a6880db 0x118433f80290cfa) (w 0x1a24030803b0046 0x38c012863b0a0e 0x175422e85010d16 0x1b40e88a510b5a)) (q (w 0x9431d802301c6 0x199c34085010d16 0x1940274025804e 0x9601280610076) (w 0x9e2eb862b0af9 0x69439e8777009d 0x52c3434029809a 0x13e0f580fc809b))) (q (q (w 0x105c3e6860b0979 0x1962da80618d1e 0x1b625d865b0d49 0x1b603684bb0d25) (w 0x9742fe87351241 0x62039c1a30ee6 0x52c2ef40758ac6 0x23612c823a8117)) (q (w 0x264a047c2cf13c1 0x71c046409185d2 0x1aa44318640811b 0xdac1c088988127) (w 0xe44095409590ce 0xf643eb4099888a 0x6fc00a409b8652 0x276395814c802b))))) (q (q (q (q (w 0x26b204fc2570ce9 0x1b32050c45105ae 0x7c02140a38462 0x10e2618130803f) (w 0x2034001803d0149 0xdb440f807706da 0x1f9c40f403d80ee 0xf42ca80cb0966)) (q (w 0xf61b6800300ee 0x276a03bc18d0485 0x7542b181db0486 0x29e01e867506da) (w 0xa94111803d0ca1 0x1dc1b680a7000e 0x29c00382a50892 0x76c3d4407786da))) (q (q (w 0x1dc01b82431362 0x29e01e867513b6 0x90a01ec03d13bd 0x29c1cc803d095e) (w 0xde1b68077006e 0xf633a85df13b5 0x1de01b864d0011 0x732053c74510f9)) (q (w 0x142c37e40c38b96 0x1a543c180c78cde 0x226403b40c98d3a 0x3364d080088197) (w 0x28a067c41110bd 0x53a051c2850a02 0x11cc15e40d1948e 0x139a076c1c505f6)))) (q (q (q (w 0x1fe410840ef841e 0x3ce0eb856881e3 0x19d207ac4a509bd 0x94c33a40f984be) (w 0x406171867481ff 0x272085c1f70ce9 0xb4448a410d841a 0x99c39189bc821f)) (q (w 0x4662da856e822f 0x52070c0e10ce9 0x25b433a401584a2 0x4d608188608267) (w 0x164c0de82cd0081 0x283c0a880d90b3a 0x42430285dd0b6e 0xe8c2f08481020e))) (q (q (w 0x41e3408a470c76 0x24209cc0a10d21 0x108c34340918226 0x1d2c083868e8227) (w 0x41e341867f0cfa 0x294209dc5c306f9 0x18ec067c3a3019e 0x164c020413f8d1e)) (q (w 0x50612c82ae8083 0x12dc46c86e10ad1 0x15042928521047e 0x236442c85688287) (w 0x18cc31785dd0b6a 0xb440a184e30afa 0x14c43041438a82 0x51e20889a4828b)))))))) (q (q (q (q (q (q (q (w 0x52e1ce844f08fd 0x7b20acc38b03d9 0x13a413e8467079e 0x2b624b80ac82bf) (w 0x15f42bf82d90089 0x16bc2d6862b0baa 0x5a433188ae808b 0x25e3228097038a)) (q (w 0xb24167899d0b21 0x1fdc076416389d2 0x1a0a076c39b0c6e 0x11fc485844b02b2) (w 0x53c3be810301da 0x176c2d68601148e 0x13a40b1830b0baa 0x119c4574097812e))) (q (q (w 0x18fc0e280590ace 0x14e412980970d4e 0x1f1c11f867d0292 0x197202cc27f09d2) (w 0x143c22586a70e3e 0x57c1cd83cf0402 0x8fc02c867504fa 0x19f413f84e90f8e)) (q (w 0x1d2c14c891480b3 0x19f41688563020e 0x1a1402c868f0d22 0x714251895880b3) (w 0x19d412f853912ba 0x1d2445786810a1e 0x2b204bc4e91406 0x166c20886070bda)))) (q (q (q (w 0xe7c2268061082e 0x16d430088f90296 0x17642ed86130c56 0x2b62a085d50bae) (w 0x1a0c3a5806106f9 0x18042da839f0ac6 0x84c2be86310c5e 0x236446b81d3049e)) (q (w 0xb442a080ad05b2 0x143c26684a10d22 0x21c33e80970d1e 0x1a14340851100b2) (w 0x166111868102ae 0xa04029839b0269 0x8f43a480ca80c3 0x10444d68690810f))) (q (q (w 0x1d24056c855012f 0x1a0c48680770896 0x3b61b5860d0ac6 0x32c03b80610889) (w 0x1a0c05684110896 0x19f40768563010e 0x1a3c02c836b0c1a 0x14c14b40618d0a)) (q (w 0x119c32b877d0e92 0x19f434583310d22 0x10441be86050b6e 0x2b622585630d06) (w 0x2b403b890d036d 0x184347868506d6 0x16633f822300b2 0xc2c2eb862b015d))))) (q (q (q (q (w 0x130403687fb047e 0x203c22b845d08b6 0x2dc02740618896 0xfc47385230f26) (w 0x4bc40d81b505fe 0xfb41fc83c70886 0x1f3c45785910912 0x16c27482ad0402)) (q (w 0x91c1248044807f 0x291c31d814f02d2 0x1a442448541078e 0x1b432b81050076) (w 0x19f401f80250a22 0x164266868f00c2 0x88c34081570292 0x1163068698807f))) (q (q (w 0x111404c88f31089 0xdac22d85e713ce 0x170447b404f806e 0x9404c405b901e) (w 0xfc1b5803700b6 0x8c33f814900b2 0x23f202cc929007f 0x8ac0a7815101b2)) (q (w 0x17e429340618482 0x1f0419486f10982 0x1b608a8a3307ba 0x82c03684c70011) (w 0xb2416782210cae 0x26613f803702aa 0x167450e800b0ef9 0x7c40f985ad037a)))) (q (q (q (w 0x41418587830baa 0xca414882bc8017 0x149c27a84c1038a 0x112c1cd81410a4a) (w 0x2b601b837d1216 0x364018804100bd 0x169450e877d0576 0x2b430285dd0b6e)) (q (w 0x195c082800b047e 0xe1c00480ab00da 0x2e14c829b006e 0x2c020c07d097d) (w 0xec28487590132 0x1a0c01b86850d12 0x164347867d0ac6 0x2e13f803f02aa))) (q (q (w 0x23c2f4852b0019 0xd2c1ba84550642 0x18042b7837d1216 0x150c2e685ef0b6a) (w 0x1d0c2ea85d90bb6 0xe1c25080990612 0x158c34184110af2 0x2c34486850eb2)) (q (w 0xfc02c868f0cfa 0x17fc1a480648017 0xe6c485874d110e 0x10442a085110286) (w 0xb412c855280bf 0x3ec0d081430762 0x31402f80d301fa 0xec01b84a10012)))))) (q (q (q (q (q (w 0x28432b82d1012e 0x1d6402084110d22 0xa5431e86850d12 0x19f42b18683006e) (w 0x2c01f80590d1e 0x10440878690805b 0x1a0c005802d0d0a 0x13e4347867d0ac6)) (q (w 0x88c33f8023007e 0x15142db80608017 0xdf4296883b0c0a 0x162016c2d10822) (w 0xfc27c800b0ed6 0x2324407878a8083 0x10402c800b007e 0x2c01f84f88017))) (q (q (w 0x1c3201fc1130017 0xfc00581db06d6 0x166199809a8083 0x106020800b1285) (w 0x106020800b09e1 0x18ac15d88ab0b01 0x17e2ea85d70b9a 0x23d409d83330d05)) (q (w 0x40c222830f0896 0x15f431985a50576 0x7bc34887cd05a2 0xdac26b84e109c6) (w 0x76c347867d07ae 0x1a1401f80410016 0x25401b800880c3 0x2c0ed86ad0cd2)))) (q (q (q (w 0x2c4a180610082 0xfb40978a328083 0x1f3c457820105fe 0x22ec4fe872f08b6) (w 0x76c13d8287122e 0x7d2030c0410016 0x18434840318062 0x10041e9807880c3)) (q (w 0x212c06a85ef0206 0x103c1da86191142 0x141422d86bf1006 0x183c20f88570d06) (w 0x1afc22d83b51006 0x18434780410016 0x18600580610d82 0x13c2032c351009d))) (q (q (w 0xc22030c00b00c2 0x20242644027804e 0x115c40783430ba6 0x32c42184e1045e) (w 0x1b61da836b1312 0xd340da812d056d 0x16d4244856b078e 0x112c1f3848b0c56)) (q (w 0x1e6c20785d70bb2 0x524534810f11ae 0x1f6168854108f2 0x322047c9f90285) (w 0x112c04783b501de 0x18ac2be857f06ee 0x150428888d90bae 0x25614d829905a2))))) (q (q (q (q (w 0x31c0a780310575 0x1b2018c149074e 0x1694018803d10f6 0x138c2be86330b6e) (w 0x150426681db0a4a 0xa6c14c829505a2 0x1694018403d847e 0x8d42bf40318b6e)) (q (w 0xed401886330afa 0x14440a48095007a 0x19f41688541099a 0xa64005804100c2) (w 0x24a018c68f0536 0xf1c10a82750972 0x23c06382b90ad6 0x200c2d685cd0b6a))) (q (q (w 0x17542ec844b06ee 0x1e6c013840f07ce 0x38c018810f11ae 0x150433e82d100fa) (w 0x10400581490d1e 0x13c4005894300c2 0x32a013c67f0016 0xdf4485844b0736)) (q (w 0xf604480648063 0x21c11e88b3014d 0x250c1b587a909d2 0x13c4013800b007e) (w 0x1c42020c6910016 0xdc40289a9039e 0x534081888080c3 0x408482ba80cb)))) (q (q (q (w 0x9dc2e385c9041a 0xcc03280d701b2 0x17742db85a511b2 0x1a143a580310c0a) (w 0x1334168829b0532 0xc4342400186d6 0x446b85db0c02 0x8a401f87a90d06)) (q (w 0x9c33e80410d1e 0x1f4408180568003 0xce1dc83b10c82 0x32c225802d0d69) (w 0x14341b586b90066 0xb440008675074e 0x9c33e80410d1e 0x600589430016))) (q (q (w 0x112c4fd80630a41 0x1cec06587a911d6 0xfc1b583b510f6 0x9c020867d0016) (w 0x13c400589430002 0x6011867f0016 0x1b1c407400b8aba 0x192013c1b30916)) (q (w 0x6c4400402d8dd6 0x74403986568067 0xfe0a481510efa 0xe6c29384ab131d) (w 0xfc2d685fb0902 0x1a2427c875904ba 0x32020c4790e96 0x20142f5834707a6))))))) (q (q (q (q (q (q (w 0x40c2cf865711ea 0x5440a7877d01b2 0x18142fd85b70bde 0x1284020836b0062) (w 0x1d2c3478683070e 0x4642ff400d88f2 0x1dbc48584b7052a 0x86c10c839b0a46)) (q (w 0x97411c84ad0416 0x10634484f90eb2 0x2fc32b87d70271 0xa5c19f87290256) (w 0x1041b587c51352 0x1a3c3a5800d00a6 0x11e434180370292 0x247c4648698801b))) (q (q (w 0x1bca020c03b09f2 0xf4c020836b00b6 0x21942d885f30802 0xa4023898b0cae) (w 0x52401d86850066 0x361118683001a 0xdac01884110059 0x158c006867c8053)) (q (w 0x1782016c929001b 0x233c32b863b020a 0x195a019c0730e6a 0x45c35086910142) (w 0x28ac0758341065e 0xcc0e880cf027e 0x1d2c27e804304ba 0x11e40a486810d1e)))) (q (q (q (w 0xb4006892d0cea 0x1742016c67d0d06 0xb5408640338362 0xf541c4801f049a) (w 0x140443787470042 0x192c4c581050a1e 0x16a405e803303a2 0x16c42d985cf0b56)) (q (w 0x195c01f81050b5e 0x291c31d868b0cea 0x9c280850f004a 0xec340868f0d0a) (w 0x7e3418149060e 0x19f2010c4150d61 0x158c006802d003e 0x6ac463400d8446))) (q (q (w 0x156c006401f88ba 0x123441b83ca801b 0x36011800c804f 0xb61cc88150149) (w 0x1a02019c00d09e1 0xd1201fc50f0bbe 0xa5c3e283290556 0x10e00689428083)) (q (w 0xf5c1b580590811 0x29c4d7861a808f 0x108a02bc5250a4e 0x1a0202cc103008e) (w 0x744285888106d6 0x5240ed80590d06 0x1064081800d0d0e 0x41432b80730c96))))) (q (q (q (q (w 0x164030811280b3 0xcc021800d0206 0x1f3416b859680b3 0x7bc32b86910896) (w 0x22c4394870d00ee 0x1574023836b067a 0x1a1c02180330846 0x11e00681db00b2)) (q (w 0x1a0436480111415 0x114414783ad01fa 0x97434887bd0606 0x18ec3b780730cae) (w 0x18b2030c735119e 0x1840e8402b8056 0x272030c14901a6 0x213c0f7876f0592))) (q (q (w 0x142c340862d1162 0xec023802b00c2 0x10c00a803303b6 0xae02c800d0d0e) (w 0x269a023c03b00c1 0x27d4179839b028a 0x1cd43b7804712ba 0x5412e814903a2)) (q (w 0x15c3404047801a 0x21c4285832b0736 0x1eac3a580470e8e 0x1640158a110f52) (w 0x10c006825d0d0e 0x76c01f402b8066 0xac08e40338cea 0x19f40118685001a)))) (q (q (q (w 0x13c43f88668057 0x18b201fc36b09ae 0xdac01f8207080a 0x340ed802b0292) (w 0x13fc33086c4807f 0x2014081868b02a6 0x63402981ef0356 0x10426e880103a2)) (q (w 0x13ec1a883a910ce 0x5241b5803d0112 0x1ea400680150cfa 0x3433b802b007e) (w 0x27ea00ac00d0d5a 0x1b1c1a9808104ba 0x32c22c880f06a2 0xdc43d89891086))) (q (q (w 0x34089403d876a 0x5240158015007a 0x5612e8a3e801b 0x56a006c00d0085) (w 0x1f12015c11f06de 0x1bec314807b081a 0xf601b802b0012 0x1fc19c80cd0fd1)) (q (w 0x22cc421403f8e32 0x10611e808709d2 0x89a01fc03f13bd 0xa0c00484210e62) (w 0x23440c40438672 0x11e03f825d06be 0x199c01b803d007d 0x70c102403d801a)))))) (q (q (q (q (q (w 0xdc4152403f81e2 0xd82003c0070246 0x124333404f84ba 0xf601e8681001a) (w 0x19d2024c2290395 0x72433a405783f2 0x186114808480b3 0x9aa031c2290411)) (q (w 0x7f433a40658452 0x1ce117867480db 0x19d203ec22d0ce9 0x1bdc33a407f8bee) (w 0x21611488748103 0x19d2043c7670ce9 0x1d4433a4089842e 0x23e4aa8674811b))) (q (q (w 0x19d2049c6cf0ce9 0x25c433a409593aa 0x2664e68674812f 0xa0204dc6d30ce9) (w 0x8a43d3409d8452 0x296114826c8143 0x19d2053c1210ce9 0xda433a40ab898e)) (q (w 0x2be1978674815b 0x9f205bc38f0ce9 0xe1433a40bd8452 0x3161968674817f) (w 0x1aa034c0690ce9 0x4c433a406b8452 0x3263898674818f 0x19d2065c9cb0ce9)))) (q (q (q (w 0x8a40454015802a 0x11e02386748117 0xfa019c2290065 0xb433a403f8452) (w 0x10e0218674805b 0x190a027c04f0ce9 0x34333801d0082 0x34333801d125a)) (q (w 0x1f3402640cd8d12 0x21449387d50a1a 0xdc1b5801d0832 0x19f434882d70d0a) (w 0x644066804b0cae 0x65c325819b0c76 0x1a240068667007a 0x199c284801c806f))) (q (q (w 0x3d201bc037001a 0xfbc28a813d09d6 0x123438b899110ae 0x15201ec3b51116) (w 0x130430687f7066a 0xfc024803d086a 0xed402388e90a26 0xf601b819f0ac6)) (q (w 0x15c01fc4ed094d 0xc74071879d018e 0xdc0cf86af0636 0x7c1a080ae808f) (w 0xf0402380150566 0x13c18e877f091e 0xf401b819f0d5e 0x199c286801c802b))))) (q (q (q (q (w 0x28d200fc687001a 0x10a023c03b08b6 0x1a2c02384fd0a06 0x34333801f033e) (w 0x143c00a4043806e 0x10c01e89fd0d02 0x34333819f0076 0x13e400ac01f006e)) (q (w 0xec38b8928807b 0x343338015033e 0x7c2ad8037007a 0x562cc8008801b) (w 0xeac1b3809b0a49 0x1474049401f89d6 0xdac152403789ae 0x112021c111007b))) (q (q (w 0x158c0ff836b06a2 0x11e1dc8626808b 0x2f2024c07b0139 0x1361da8363033a) (w 0x13e00680010ccd 0x743334055803a 0x1562ad805480af 0x2c333408589e2)) (q (w 0xdc2ca400b801a 0x2c0ed836b1312 0x14642bb400b810a 0xc944798295139e) (w 0x138c02f855711ae 0x22c426b81ef00e6 0xb44005855d06d6 0xe1c00f805d0d22)))) (q (q (q (w 0x19f404286670002 0xec0ed800d0cfe 0x3433380011422 0x15a005c55b003a) (w 0x250c006800b0002 0x39c000c02300aa 0x7e16889ac8017 0xde34585030001)) (q (w 0x1dc348844b003d 0x19fc00080490082 0x51c027867d001a 0x4045868f0016) (w 0x7e01b86850016 0xde34485090001 0x2714087401f803e 0x1344eb82f70d22))) (q (q (w 0xec281868b0e2e 0x3433f804f0002 0x2c00f85630cfa 0x277400580010116) (w 0x2e011868f0002 0x4508855b0065 0x44c000c0370016 0x67444987b08017)) (q (w 0x10ac4078a6a801b 0x13a006c00d084a 0x12a005c00b0ab6 0x52000c00b0002) (w 0x2fc1b5802d069e 0x4cc0ed80011272 0x2005c00106d6 0xb84000401584f2))))))))) (q (q (q (q (q (q (q (w 0xb61758000803f 0x2019c2e90001 0x24e4000403783f6 0x12e09480008093) (w 0x2026c1270001 0x494000404f8236 0x15e160800080ab 0x202ec2c50001)) (q (w 0xbbc000405f8586 0x216163800080ef 0x2045c10b0001 0xbb4000406d80da) (w 0x26e35b80008127 0x204ec75b0001 0x21c00040af918a 0x2260448000810f))) (q (q (w 0x205ec3f10001 0x254400040bf94e2 0x33e4e98000819b 0x204ac0950001) (w 0x2640004097812e 0x34e50480008133 0x206bc2e50001 0x98c00040a18142)) (q (w 0x38e298800081b3 0x2074c0e90001 0x162400040eb8f7e 0x3be2df800081db) (w 0x2078c1010001 0x2b400040db81b6 0x3d61658000815b 0x207dc29f0001)))) (q (q (q (w 0x31400041018542 0x41630f8000818b 0x200cc0190001 0x24fc000406980d2) (w 0x2c60588000820f 0x2064c0c90001 0x244000407580ea 0x4263ec80008123)) (q (w 0x1112000c0e10001 0x7141b98a5f13ca 0x1b4024802d04fe 0x2e0058112805b) (w 0x3862ee830b0cfd 0xa4a005c00b1285 0x1b40168373019a 0x24c04a410b84fe))) (q (q (w 0x41c0e24093838a 0x1a4416d830a812b 0x43633f80250cae 0x2242087c04d0191) (w 0xc12088c1e303ba 0x4405f41138b76 0x12c004400f801e 0x3a427c4011809a)) (q (w 0xd640ef84ca817f 0xcfc2cc8397096a 0x158c14940e980b2 0x13e208ac06d0016) (w 0x203c22141178092 0x41c07881c48233 0x32e08b800b0196 0x3c633f81d10825))))) (q (q (q (q (w 0x3de33381b901ee 0x17c40da803b0bcd 0x12542b185b901ee 0x23c088823f013e) (w 0x2c03b8093006a 0xb2400080530196 0x2e4059810701c6 0x1de05f811701f6)) (q (w 0x444078803b01f9 0x8fc10e8271012e 0xb2433384b1010e 0x14c0388563018a) (w 0x2e405980e30002 0x12c4448405381f6 0x41c07181c5043a 0x2c08b8077018a))) (q (q (w 0x1c404f803480e3 0x1403b80530106 0x2c000808901f6 0x13e40658117017e) (w 0xd608080948003 0x2c11180230001 0x12d404083968003 0x14e02c833f0b32)) (q (w 0x1a3c34886490cad 0x1de3c684b480e3 0x1dc28f84a9072d 0x1f440f8365048a) (w 0x1ce024800b00e6 0x2dc0e2809100e1 0xb24045804902aa 0x954122852480ef)))) (q (q (q (w 0x158c0398077076a 0x1240aa80530192 0x33c02f800b0002 0x55400580b7038a) (w 0x5404580010092 0x2dc0e280530192 0x55404580010016 0x297c2a940738092)) (q (w 0x1f6024811480ef 0x71401982c900e1 0xce045804900ee 0x2324407803b1059) (w 0x1f41ee83e10066 0x40058795005a 0x124039806d0116 0x158c085402d80be))) (q (q (w 0x12404580010016 0x5403e403380e6 0xb40198077038a 0x22c000800b00e6) (w 0x31a00ac0230092 0x41c0e2897b007e 0x540058001014e 0x25ec03f8a16805b)) (q (w 0x29c01a805d020e 0xb400a800b0002 0x43a000c00b0446 0x554000800b01d2) (w 0x5602486ab0092 0x13406480531251 0x1240aa80010016 0x560058223002a)))))) (q (q (q (q (q (w 0x400580ab0021 0x44000402d802a 0xc4c48586848023 0x7b41fc85f08067) (w 0x9c26781b50b16 0xcc22d80c30882 0xb2434180e10c0a 0x79406c84b50ac6)) (q (w 0x2b413885bb011e 0x13402780750202 0x1a40008099047e 0x5c347800f020a) (w 0x2c00a805914ce 0x232007c02d0022 0x5e10e8113003e 0x16bc30a80a30a5d))) (q (q (w 0x15c139866701a2 0x3c0628493002e 0x13c04c801100d2 0x5400081030016) (w 0x2ac004400f805a 0x2c026804b0d56 0x3e00780150002 0x4627480ed0389)) (q (w 0x17ec323810d0d09 0x199c06885ad0baa 0x3fc00885630d06 0x26411f86af01f2) (w 0x29c0008103009e 0xb40058015001e 0x88c011802d1252 0x74005855b0016)))) (q (q (q (w 0xdac2ae82a48003 0x3e07380008017 0x2008c9dd0001 0x140c0004015925a) (w 0x5c020868a802f 0x200bc0150022 0x3cc21d401d8c86 0xb6c16f82dd0b6a)) (q (w 0x1c406a85ff08a2 0x3bc01480310cae 0x183434787cd0e96 0x1a0c348836b0ab6) (w 0x277402286850ac6 0x5c3338015003a 0x5e0118001001e 0x5740ad801300c1))) (q (q (w 0x1844478160804f 0x70c03140298002 0xb605080fb035a 0x36c00080610f2d) (w 0x36c0044031802e 0x26c44e4009802e 0xc8c10189030382 0x6ec0208477060a)) (q (w 0x2d40ad867b026e 0x33403783e107ba 0x20141b7836b0c9a 0x7400b80091352) (w 0xd605c80a08067 0x142434480330029 0x10c01640338002 0x37400d80470376))))) (q (q (q (q (w 0x1ec5218a4502ba 0x5c0198003000a 0x15400a8001003a 0xe407d401b802e) (w 0xce2b183a6803b 0x42201cc06702b9 0x2914004803b86d6 0x1540088017002a)) (q (w 0x12bc0ed403f802e 0xc3c191826f1452 0x5401f801906d6 0x4400b801b01ae) (w 0xb200ac01700aa 0x6743b84019803a 0x5400b80090062 0x1840ce815a8037))) (q (q (w 0xba00ec8d10176 0x18b40e087f7014a 0x34c01b84d300a2 0x20d40ad888f010a) (w 0x1e431c819d001a 0x7407a8119064a 0x5400d80070012 0x24ca006c0170002)) (q (w 0x134c0e080650a4a 0x2140698485006e 0x3ac0068029004e 0x2400e807901ea) (w 0x6c00380150002 0x9400a4007802e 0x116c3264007800e 0x23ac119400d802a)))) (q (q (q (w 0x34c31688430136 0x2c402d85c102b6 0xdac326836f0182 0x2400a8017100a) (w 0x1c004803b001a 0x1e0088015004a 0x5c0008a450065 0x67401c400d800e)) (q (w 0x14005838c8023 0xc000802d000e 0x1e2005c007000a 0x76403c401b8186) (w 0x6c274845b0b16 0x1c0088005001a 0x1d0a00dc017002a 0x1ac401082850d66))) (q (q (w 0x64c00d850f0ef2 0x440018001004e 0x29a40068683002a 0xf400b80070016) (w 0xb40068007000a 0x1c00280030002 0x1600480188007 0x57404e815b01ba)) (q (w 0x400b80150332 0xf0c08c40038006 0x20cc0f380510152 0x36c13289770c3a) (w 0x7c0e280bb01ae 0x243b880af017a 0x67c3fe88410026 0x1aa003c017002a))))))) (q (q (q (w 0x243b880070056 0x2104009819f0002 0x1e00a80170ffa 0x21043fe80df0031) (w 0x1c00a80170002 0x3943d680348013 0x4c00080070012 0x5400b87fd1082)) (q (w 0x1c04e8004800f 0x43fe88410026 0xa000c015002e 0x5c02a80010046) (w 0xf0446 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h91 h95 h109 h111 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1065,(R (R Z2193 u47 47) u59 59),Z3762⟩,⟨Z347,(R u82 Z1316 82),(R (R Z2460 u47 47) u64 64),(R (R Z4038 u27 27) u91 91)⟩,⟨Z617,Z1548,(R u63 (R u55 Z2814 55) 63),Z617⟩,⟨Z792,(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z792⟩⟩,⟨⟨Z158,(R u82 Z1115 82),Z2255,Z3863⟩,⟨Z400,(R Z1415 u27 27),Z2594,Z4073⟩,⟨Z658,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2906 u119 119) u128 128),Z658⟩,⟨Z814,Z2019,Z3328,Z814⟩⟩,⟨⟨(R u65 Z239 65),Z1184,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3912⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2679,Z4154⟩,⟨Z719,(R Z1794 u97 97),Z2966,Z719⟩,⟨(R u82 Z907 82),Z2054,Z3496,(R u82 Z907 82)⟩⟩,⟨⟨Z328,Z1222,(R u109 Z2362 109),Z3955⟩,⟨Z556,Z1527,(R (R Z2752 u119 119) u125 125),Z556⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),(R u127 (R u123 Z3056 123) 127),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R u109 Z2103 109),Z3635,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1072 u81 81),(R u123 Z2210 123),Z3794⟩,⟨Z377,(R u82 Z1325 82),(R (R Z2482 u111 111) u128 128),(R (R Z4045 u27 27) u91 91)⟩,⟨Z632,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),Z632⟩,⟨Z796,(R u55 Z1964 55),Z3223,Z796⟩⟩,⟨⟨Z186,Z1129,Z2265,Z3873⟩,⟨Z405,Z1437,(R u123 Z2628 123),Z4108⟩,⟨(R u109 Z664 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2912,(R u109 Z664 109)⟩,⟨Z818,Z2039,Z3395,Z818⟩⟩,⟨⟨Z287,Z1199,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3919⟩,⟨Z498,Z1500,(R Z2697 u114 114),Z4161⟩,⟨Z724,(R u34 Z1802 34),Z2997,Z724⟩,⟨Z962,Z2059,Z3559,Z962⟩⟩,⟨⟨Z332,Z1228,Z2367,Z3966⟩,⟨(R Z564 u91 91),Z1532,Z2781,(R Z564 u91 91)⟩,⟨Z780,(R u109 Z1886 109),(R (R Z3092 u59 59) u64 64),Z780⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3644,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2229,Z3830⟩,⟨Z383,(R u82 Z1332 82),(R Z2487 u128 128),(R (R Z4049 u27 27) u91 91)⟩,⟨(R u109 Z648 109),Z1644,Z2859,(R u109 Z648 109)⟩,⟨Z806,Z1997,(R (R Z3227 u125 125) u128 128),Z806⟩⟩,⟨⟨(R u1 Z206 1),Z1161,Z2270,Z3878⟩,⟨(R u65 Z437 65),(R Z1442 u91 91),(R u123 Z2635 123),Z4112⟩,⟨Z701,(R Z1769 u33 33),(R u123 Z2940 123),Z701⟩,⟨Z822,Z2043,Z3463,Z822⟩⟩,⟨⟨(R Z298 u66 66),Z1210,Z2345,Z3931⟩,⟨(R Z510 u66 66),Z1504,Z2733,Z4167⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z3010,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z969 u81 81) u91 91),Z2063,Z3596,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨Z336,Z1234,Z2371,Z3977⟩,⟨Z595,Z1538,Z2788,Z595⟩,⟨Z784,(R u109 Z1898 109),(R u123 Z3101 123),Z784⟩,⟨Z1032,(R u98 Z2157 98),Z3718,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2242,Z3858⟩,⟨Z389,Z1407,Z2525,Z4059⟩,⟨(R u109 Z653 109),(R (R Z1655 u95 95) u128 128),Z2897,(R u109 Z653 109)⟩,⟨Z810,(R (R Z2010 u111 111) u119 119),Z3323,Z810⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),(R u109 Z2307 109),Z3897⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2655,Z4135⟩,⟨Z714,Z1782,(R u123 Z2953 123),Z714⟩,⟨Z827,Z2047,Z3488,Z827⟩⟩,⟨⟨Z309,Z1215,(R u109 Z2357 109),Z3945⟩,⟨Z530,Z1513,(R (R Z2748 u119 119) u125 125),Z530⟩,⟨(R Z772 u111 111),(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127),(R Z772 u111 111)⟩,⟨(R u82 Z997 82),(R u109 Z2091 109),Z3616,(R u82 Z997 82)⟩⟩,⟨⟨Z343,Z1267,Z2435,Z4029⟩,⟨Z613,Z1542,(R Z2804 u114 114),Z613⟩,⟨Z788,(R u98 Z1932 98),Z3177,Z788⟩,⟨Z1053,(R u98 Z2163 98),Z3756,Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1069,(R (R Z2195 u47 47) u59 59),Z3763⟩,⟨Z348,(R u82 Z1319 82),Z2474,(R (R Z4039 u27 27) u91 91)⟩,⟨Z618,Z1551,(R u63 (R u55 Z2815 55) 63),Z618⟩,⟨Z793,(R u98 Z1944 98),Z3220,Z793⟩⟩,⟨⟨Z172,(R u82 Z1119 82),Z2258,Z3864⟩,⟨Z401,Z1432,(R u123 Z2622 123),Z4074⟩,⟨(R u109 Z659 109),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),(R u109 Z659 109)⟩,⟨Z815,Z2020,Z3337,Z815⟩⟩,⟨⟨Z249,Z1187,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3914⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2680,Z4155⟩,⟨Z720,(R Z1795 u97 97),Z2968,Z720⟩,⟨(R u82 Z910 82),Z2055,Z3521,(R u82 Z910 82)⟩⟩,⟨⟨Z329,Z1223,(R u109 Z2363 109),Z3959⟩,⟨(R Z561 u91 91),Z1528,Z2753,(R Z561 u91 91)⟩,⟨Z777,Z1850,(R u127 (R u123 Z3061 123) 127),Z777⟩,⟨(R u82 Z1008 82),(R u109 Z2109 109),Z3637,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1074 u81 81),(R u123 Z2212 123),Z3799⟩,⟨Z378,(R u82 Z1328 82),(R (R Z2484 u111 111) u128 128),(R (R Z4046 u27 27) u91 91)⟩,⟨Z645,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),Z645⟩,⟨Z797,Z1985,(R (R Z3224 u125 125) u128 128),Z797⟩⟩,⟨⟨(R Z189 u66 66),(R u55 Z1139 55),Z2266,Z3874⟩,⟨Z406,Z1438,(R u123 Z2629 123),Z4109⟩,⟨Z665,Z1746,Z2922,Z665⟩,⟨Z819,Z2040,Z3434,Z819⟩⟩,⟨⟨Z288,Z1202,Z2329,(R (R Z3923 u27 27) u91 91)⟩,⟨Z501,Z1501,(R Z2699 u114 114),Z4162⟩,⟨(R Z746 u47 47),(R u34 Z1811 34),Z2998,(R Z746 u47 47)⟩,⟨(R (R Z964 u81 81) u91 91),Z2060,Z3582,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z333,Z1229,Z2368,Z3969⟩,⟨Z590,Z1533,Z2782,Z590⟩,⟨Z781,(R u109 Z1892 109),(R (R Z3093 u59 59) u64 64),Z781⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3651,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1089 18),Z2230,Z3833⟩,⟨Z385,Z1337,Z2488,Z4050⟩,⟨Z650,Z1646,(R u55 Z2860 55),Z650⟩,⟨Z807,(R (R Z2005 u111 111) u119 119),Z3317,Z807⟩⟩,⟨⟨(R u1 Z211 1),Z1167,Z2271,Z3879⟩,⟨(R u65 Z440 65),(R Z1444 u91 91),(R u123 Z2640 123),Z4113⟩,⟨Z702,Z1777,(R u123 Z2941 123),Z702⟩,⟨Z823,Z2044,Z3464,Z823⟩⟩,⟨⟨Z300,Z1212,(R Z2351 u45 45),Z3934⟩,⟨Z512,Z1506,Z2736,Z512⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),(R Z3013 u114 114),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2064,Z3613,(R u18 Z981 18)⟩⟩,⟨⟨Z340,Z1235,Z2374,Z3979⟩,⟨Z605,Z1539,Z2793,Z605⟩,⟨Z785,(R Z1901 u97 97),Z3112,Z785⟩,⟨Z1043,(R u98 Z2158 98),Z3719,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2250,Z3859⟩,⟨Z391,Z1412,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4064⟩,⟨(R u109 Z654 109),(R (R Z1656 u95 95) u128 128),Z2898,(R u109 Z654 109)⟩,⟨Z811,Z2011,Z3324,Z811⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R u109 Z2309 109),(R (R Z3901 u27 27) u91 91)⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2656,Z4137⟩,⟨Z715,Z1789,(R u123 Z2954 123),Z715⟩,⟨Z829,Z2051,Z3489,Z829⟩⟩,⟨⟨Z310,Z1216,(R u109 Z2358 109),Z3946⟩,⟨Z539,Z1516,(R Z2749 u119 119),Z539⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z998 82),(R u109 Z2096 109),Z3618,(R u82 Z998 82)⟩⟩,⟨⟨Z344,Z1268,(R (R Z2456 u47 47) u64 64),Z4030⟩,⟨Z614,Z1545,(R Z2805 u114 114),Z614⟩,⟨Z789,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z789⟩,⟨Z1058,Z2166,Z3758,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1070 u81 81),(R u123 Z2199 123),Z3764⟩,⟨Z349,(R u82 Z1322 82),Z2476,(R (R Z4041 u27 27) u91 91)⟩,⟨Z621,Z1552,(R u63 (R u55 Z2817 55) 63),Z621⟩,⟨Z794,(R u98 Z1948 98),Z3221,Z794⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2261,Z3866⟩,⟨Z403,Z1433,Z2623,Z4078⟩,⟨(R u109 Z660 109),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),(R u109 Z660 109)⟩,⟨Z816,Z2021,Z3339,Z816⟩⟩,⟨⟨Z261,Z1190,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3916⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),Z2690,Z4157⟩,⟨Z721,(R Z1796 u97 97),Z2978,Z721⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2056,Z3546,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z330,Z1225,(R u109 Z2364 109),Z3960⟩,⟨(R Z562 u91 91),Z1529,Z2755,(R Z562 u91 91)⟩,⟨Z778,(R u109 Z1880 109),(R u123 (R Z3068 u91 91) 123),Z778⟩,⟨(R u82 Z1009 82),(R Z2114 u97 97),Z3639,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1077 18),(R u123 Z2216 123),Z3813⟩,⟨Z380,(R u82 Z1329 82),(R (R Z2485 u111 111) u128 128),(R (R Z4047 u27 27) u91 91)⟩,⟨Z646,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z646⟩,⟨Z804,Z1988,(R (R Z3225 u125 125) u128 128),Z804⟩⟩,⟨⟨(R Z190 u66 66),Z1156,Z2267,Z3875⟩,⟨(R u1 Z426 1),Z1439,Z2630,Z4110⟩,⟨Z671,Z1751,(R (R Z2933 u59 59) u61 61),Z671⟩,⟨Z820,Z2041,Z3460,Z820⟩⟩,⟨⟨Z293,Z1204,Z2341,Z3925⟩,⟨(R Z507 u66 66),Z1502,Z2700,Z4163⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),Z3003,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z965 u81 81) u91 91),Z2061,Z3589,(R (R Z965 u81 81) u91 91)⟩⟩,⟨⟨Z334,Z1230,Z2369,Z3972⟩,⟨Z593,Z1535,Z2783,Z593⟩,⟨Z782,(R u109 Z1893 109),(R (R Z3094 u59 59) u64 64),Z782⟩,⟨Z1021,(R u98 Z2151 98),Z3703,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1094 18),Z2233,Z3835⟩,⟨Z386,Z1394,Z2499,Z4053⟩,⟨(R u109 Z651 109),Z1649,(R u55 Z2862 55),(R u109 Z651 109)⟩,⟨Z808,(R (R Z2008 u111 111) u119 119),Z3318,Z808⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1177 u95 95) u119 119),Z2273,Z3881⟩,⟨(R u65 Z441 65),Z1447,(R Z2643 u119 119),Z4118⟩,⟨Z705,Z1778,(R u123 Z2942 123),Z705⟩,⟨Z824,Z2045,Z3465,Z824⟩⟩,⟨⟨Z307,Z1213,(R Z2354 u45 45),Z3935⟩,⟨Z519,Z1508,Z2745,Z519⟩,⟨Z752,(R u98 Z1829 98),(R Z3015 u114 114),Z752⟩,⟨(R u18 Z983 18),Z2080,Z3614,(R u18 Z983 18)⟩⟩,⟨⟨Z341,Z1242,Z2375,(R (R Z4017 u27 27) u91 91)⟩,⟨Z607,Z1540,Z2794,Z607⟩,⟨Z786,(R u34 Z1916 34),Z3113,Z786⟩,⟨(R Z1046 u17 17),(R u98 Z2160 98),Z3724,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2253,Z3860⟩,⟨Z395,Z1413,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4067⟩,⟨Z656,(R (R Z1657 u95 95) u128 128),Z2901,Z656⟩,⟨Z812,Z2013,Z3325,Z812⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),(R u109 Z2311 109),Z3906⟩,⟨(R u65 Z449 65),Z1478,(R Z2670 u50 50),Z4139⟩,⟨Z716,Z1790,(R Z2963 u125 125),Z716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2052,Z3491,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z320,Z1217,(R u109 Z2359 109),Z3949⟩,⟨Z543,Z1519,(R (R Z2750 u119 119) u125 125),Z543⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z999 82),(R u109 Z2097 109),Z3619,(R u82 Z999 82)⟩⟩,⟨⟨Z345,Z1280,(R (R Z2458 u47 47) u64 64),(R (R Z4034 u27 27) u91 91)⟩,⟨Z615,Z1546,(R u63 (R u55 Z2808 55) 63),Z615⟩,⟨Z790,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z790⟩,⟨Z1063,Z2170,Z3759,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1071 u81 81),(R u123 Z2204 123),Z3773⟩,⟨Z353,(R u82 Z1323 82),Z2479,(R (R Z4044 u27 27) u91 91)⟩,⟨Z630,Z1606,(R u63 (R u55 Z2820 55) 63),Z630⟩,⟨Z795,Z1958,Z3222,Z795⟩⟩,⟨⟨Z185,Z1126,Z2262,Z3868⟩,⟨Z404,Z1436,Z2624,Z4105⟩,⟨(R u109 Z663 109),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),(R u109 Z663 109)⟩,⟨Z817,Z2031,Z3385,Z817⟩⟩,⟨⟨Z275,Z1196,(R (R u109 Z2327 109) u125 125),Z3917⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),Z2691,Z4158⟩,⟨Z723,Z1799,Z2992,Z723⟩,⟨Z950,Z2057,Z3553,Z950⟩⟩,⟨⟨Z331,Z1226,(R u109 Z2365 109),(R (R Z3964 u27 27) u91 91)⟩,⟨(R Z563 u91 91),Z1530,(R Z2776 u50 50),(R Z563 u91 91)⟩,⟨Z779,Z1881,Z3071,Z779⟩,⟨(R u82 Z1010 82),(R u34 Z2128 34),Z3641,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1083 18),Z2223,Z3823⟩,⟨Z382,(R u82 Z1331 82),(R (R Z2486 u111 111) u128 128),(R (R Z4048 u27 27) u91 91)⟩,⟨Z647,(R Z1632 u64 64),(R u63 (R u55 Z2826 55) 63),Z647⟩,⟨Z805,Z1991,(R (R Z3226 u125 125) u128 128),Z805⟩⟩,⟨⟨(R Z191 u66 66),Z1158,Z2269,Z3876⟩,⟨(R u65 Z434 65),Z1440,(R u123 Z2634 123),Z4111⟩,⟨Z700,Z1763,(R (R Z2934 u59 59) u61 61),Z700⟩,⟨Z821,Z2042,Z3462,Z821⟩⟩,⟨⟨(R Z296 u66 66),Z1205,Z2343,Z3928⟩,⟨(R Z509 u66 66),Z1503,Z2732,Z4164⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),Z3004,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z967 u81 81) u91 91),Z2062,Z3591,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨Z335,Z1231,Z2370,Z3975⟩,⟨Z594,Z1536,Z2787,Z594⟩,⟨Z783,Z1894,(R (R Z3096 u59 59) u64 64),Z783⟩,⟨Z1023,(R u98 Z2154 98),Z3716,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2240,Z3854⟩,⟨Z388,Z1406,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4056⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),(R u55 Z2865 55),Z652⟩,⟨Z809,(R (R Z2009 u111 111) u119 119),Z3321,Z809⟩⟩,⟨⟨(R u65 Z231 65),(R Z1178 u119 119),Z2274,Z3896⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2647,Z4121⟩,⟨Z713,Z1779,(R u123 Z2952 123),Z713⟩,⟨Z825,Z2046,Z3467,Z825⟩⟩,⟨⟨Z308,Z1214,(R u109 Z2356 109),(R (R Z3944 u27 27) u91 91)⟩,⟨Z525,Z1510,(R (R Z2747 u119 119) u125 125),Z525⟩,⟨Z755,(R u98 Z1836 98),(R Z3016 u114 114),Z755⟩,⟨(R u18 Z985 18),(R (R Z2086 u33 33) u45 45),Z3615,(R u18 Z985 18)⟩⟩,⟨⟨Z342,(R (R Z1259 u17 17) u27 27),Z2381,Z4028⟩,⟨Z612,Z1541,(R Z2802 u114 114),Z612⟩,⟨Z787,(R u34 Z1922 34),(R Z3123 u128 128),Z787⟩,⟨Z1051,(R u98 Z2161 98),Z3745,Z1051⟩⟩⟩,⟨⟨⟨Z146,(R u82 Z1114 82),Z2254,Z3861⟩,⟨Z399,Z1414,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4070⟩,⟨(R u109 Z657 109),(R Z1658 u128 128),Z2904,(R u109 Z657 109)⟩,⟨Z813,Z2016,Z3327,Z813⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u109 Z2320 109),Z3909⟩,⟨(R u65 Z450 65),Z1490,Z2678,Z4153⟩,⟨Z718,Z1791,Z2965,Z718⟩,⟨(R u82 Z906 82),Z2053,Z3495,(R u82 Z906 82)⟩⟩,⟨⟨Z323,Z1218,(R u109 Z2361 109),Z3952⟩,⟨Z551,Z1520,(R Z2751 u125 125),Z551⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1840 98),(R u127 (R u123 Z3055 123) 127),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u109 Z2102 109),Z3633,(R u82 Z1000 82)⟩⟩,⟨⟨Z346,(R (R Z1285 u81 81) u91 91),(R (R Z2459 u47 47) u64 64),(R (R Z4035 u27 27) u91 91)⟩,⟨Z616,Z1547,(R u63 (R u55 Z2811 55) 63),Z616⟩,⟨Z791,(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z791⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),Z3760,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
