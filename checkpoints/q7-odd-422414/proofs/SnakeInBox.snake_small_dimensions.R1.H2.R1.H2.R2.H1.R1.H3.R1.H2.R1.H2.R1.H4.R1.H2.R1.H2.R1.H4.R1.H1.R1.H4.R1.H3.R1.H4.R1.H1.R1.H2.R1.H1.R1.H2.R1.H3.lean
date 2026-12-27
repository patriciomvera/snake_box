import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 963883583378350214) (lf 13577380161132188991568) (lf 141838208024582)) (node (lf 188423) (lf 123709085573325) (lf 3195139) (lf 188423)) (node (lf 15436415143) (lf 12765570287955625001034) (lf 3473755) (lf 15436415143)) (node (lf 9002857885867424759956) (lf 133606435250403) (lf 131951596797976) (lf 9002857885867424759956))) (node (node (lf 109962438189190) (lf 12175256455500821782538) (lf 134156727763122) (lf 109962438189190)) (node (lf 1946378259) (lf 133605092925651) (lf 3522847) (lf 1946378259)) (node (lf 368683) (lf 68725987057741) (lf 3391851) (lf 368683)) (node (lf 16711622809) (lf 66527500755017) (lf 136353267253326) (lf 16711622809))) (node (node (lf 13624500363) (lf 5436448843) (lf 1117027414004367540) (lf 13624500363)) (node (lf 8117414157133615939724) (lf 2007253) (lf 3506487) (lf 8117414157133615939724)) (node (lf 3288686607) (lf 139103053717661) (lf 3375481) (lf 3288686607)) (node (lf 16980091061) (lf 59930564976683) (lf 128658296356966) (lf 16980091061))) (node (node (lf 10403111059) (lf 44535523139599) (lf 139104664527037) (lf 10403111059)) (node (lf 10805813401) (lf 15101255833) (lf 3342663) (lf 10805813401)) (node (lf 942131) (lf 1843297) (lf 1687630) (lf 942131)) (node (lf 1745097) (lf 139104396091627) (lf 1745097) (lf 1745097)))) (node (node (node (lf 9799024774) (lf 7047028807) (lf 132506990739664) (lf 9799024774)) (node (lf 83573018345606) (lf 132506252353743) (lf 3350935) (lf 83573018345606)) (node (lf 3825541159) (lf 120410684874907) (lf 3375457) (lf 3825541159)) (node (lf 170428060811286) (lf 1892455) (lf 119857237147676) (lf 170428060811286))) (node (node (lf 5033287691) (lf 129206509478091) (lf 66528306159669) (lf 5033287691)) (node (lf 221195) (lf 133605092909203) (lf 3260709) (lf 221195)) (node (lf 11544125578) (lf 139103322218715) (lf 3178861) (lf 11544125578)) (node (lf 172627352502314) (lf 136905372803303) (lf 123159932829786) (lf 172627352502314))) (node (node (lf 112161729912970) (lf 14027432139) (lf 1693423836756607032) (lf 112161729912970)) (node (lf 2214780943) (lf 1540282755446358038) (lf 3391803) (lf 2214780943)) (node (lf 166029477330958) (lf 9298167940976811344028) (lf 3375485) (lf 166029477330958)) (node (lf 139100905971869) (lf 130307900334283) (lf 131957099724906) (lf 139100905971869))) (node (node (lf 14161436819) (lf 12322848423588720590862) (lf 139104597409980) (lf 14161436819)) (node (lf 434217) (lf 16711950549) (lf 3359055) (lf 434217)) (node (lf 16241811602) (lf 106390194929471084095471648) (lf 1884262) (lf 16241811602)) (node (lf 56630151028807) (lf 139104127639725) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 11208351879) (lf 1712329) (lf 1085497268139327664) (lf 11208351879)) (node (lf 1253401) (lf 1080987069898670284) (lf 3547567) (lf 1253401)) (node (lf 11879653543) (lf 120960977551514) (lf 3539297) (lf 11879653543)) (node (lf 8120639541) (lf 1612345298024710182) (lf 131951865233436) (lf 8120639541))) (node (node (lf 10403029131) (lf 129207314800843) (lf 139104933028083) (lf 10403029131)) (node (lf 119857237680274) (lf 1089990970819895442) (lf 3440943) (lf 119857237680274)) (node (lf 11879686315) (lf 139103053766861) (lf 3375473) (lf 11879686315)) (node (lf 1548349) (lf 136905372803273) (lf 136354072559706) (lf 1548349))) (node (node (lf 647183) (lf 14832771277) (lf 16712016057) (lf 647183)) (node (lf 1288081172622131214) (lf 14430134423) (lf 3178813) (lf 1288081172622131214)) (node (lf 7583703081) (lf 6510338139) (lf 3383707) (lf 7583703081)) (node (lf 1548449) (lf 129758144315562) (lf 136355548954736) (lf 1548449))) (node (node (lf 99516339658901) (lf 114363102478478) (lf 8658067577) (lf 99516339658901)) (node (lf 1482925) (lf 15101141145) (lf 3539279) (lf 1482925)) (node (lf 7852204085) (lf 123709890896033) (lf 2031736) (lf 7852204085)) (node (lf 12027736550504451858438) (lf 132507057627309) (lf 12027736550504451858438) (lf 12027736550504451858438)))) (node (node (node (lf 13356032135) (lf 15638012041) (lf 1666395090623021106) (lf 13356032135)) (node (lf 12416393365) (lf 63228026216531) (lf 3408159) (lf 12416393365)) (node (lf 15637881001) (lf 53332555816989) (lf 3424615) (lf 15637881001)) (node (lf 12416622745) (lf 127558852591782) (lf 126457662455886) (lf 12416622745))) (node (node (lf 11476787339) (lf 981897982156300426) (lf 139104933028053) (lf 11476787339)) (node (lf 85837127663781805736280084) (lf 14832804051) (lf 3178801) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 123709890928797) (lf 3391859) (lf 15906250925)) (node (lf 8389107757) (lf 1080992019110232232) (lf 131956428636256) (lf 8389107757))) (node (node (lf 3422773267) (lf 14832738445) (lf 14020102025498824900668) (lf 3422773267)) (node (lf 6509830173) (lf 16711868629) (lf 3178821) (lf 6509830173)) (node (lf 131953275011240) (lf 6376087631) (lf 3506559) (lf 131953275011240)) (node (lf 103366442483872) (lf 62129722712109) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 5838675991) (lf 53331750412365) (lf 8658034785) (lf 5838675991)) (node (lf 6912548903) (lf 1008923978503880856) (lf 3490135) (lf 6912548903)) (node (lf 12685058227) (lf 63229100089443) (lf 117657945423896) (lf 12685058227)) (node (lf 127008023109831) (lf 1135039063399170220) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1138823) (lf 1035941177416278150) (lf 13577380161132188794928) (lf 1138823)) (node (lf 712727) (lf 132505178595533) (lf 3227907) (lf 712727)) (node (lf 15436406918) (lf 12765570287955625000986) (lf 3490139) (lf 15436406918)) (node (lf 3825623063) (lf 15705358563) (lf 136349643374616) (lf 3825623063))) (node (node (lf 109962438312073) (lf 12175328513094859710474) (lf 133605831098546) (lf 109962438312073)) (node (lf 1946378251) (lf 133605361361107) (lf 3277089) (lf 1946378251)) (node (lf 7181017131) (lf 68725987057693) (lf 3457387) (lf 7181017131)) (node (lf 1116994424494424216) (lf 66527500754985) (lf 138552290541646) (lf 1116994424494424216))) (node (node (lf 95118293049483) (lf 6241755211) (lf 1135043461982617780) (lf 95118293049483)) (node (lf 8117414157133615890572) (lf 1745045) (lf 3522871) (lf 8117414157133615890572)) (node (lf 2886000655) (lf 139103053652125) (lf 3449251) (lf 2886000655)) (node (lf 12684992669) (lf 1630362445917470762) (lf 131956831289446) (lf 12684992669))) (node (node (lf 12013723795) (lf 44535523106831) (lf 139104664395965) (lf 12013723795)) (node (lf 123705863938201) (lf 16711868617) (lf 3162443) (lf 123705863938201)) (node (lf 133602810945683) (lf 12987084341976450695248) (lf 1753174) (lf 133602810945683)) (node (lf 1745101) (lf 132507057873101) (lf 1745101) (lf 1745101)))) (node (node (node (lf 4764852231) (lf 14027399367) (lf 132506990739632) (lf 4764852231)) (node (lf 117657945956498) (lf 132506252353741) (lf 3449251) (lf 117657945956498)) (node (lf 3825606697) (lf 120960977617098) (lf 3473761) (lf 3825606697)) (node (lf 170428060712982) (lf 1612345848116297798) (lf 123155772080156) (lf 170428060712982))) (node (node (lf 2885902347) (lf 113813212455051) (lf 68727597867093) (lf 2885902347)) (node (lf 745499) (lf 133605361344659) (lf 3309861) (lf 745499)) (node (lf 4094009387) (lf 123709890977949) (lf 3244397) (lf 4094009387)) (node (lf 172627352502298) (lf 132506789404873) (lf 126458467762266) (lf 172627352502298))) (node (node (lf 1171471) (lf 14832738507) (lf 1693423836756508728) (lf 1171471)) (node (lf 1812127759) (lf 1540282755446259734) (lf 3473723) (lf 1812127759)) (node (lf 166029074677774) (lf 9298167940976811278492) (lf 3391869) (lf 166029074677774)) (node (lf 1135011022027194524) (lf 130307900137643) (lf 136355146301546) (lf 1135011022027194524))) (node (node (lf 1220629) (lf 12322848423038629232654) (lf 139104597278908) (lf 1220629)) (node (lf 160532187676712) (lf 15101239449) (lf 3408207) (lf 160532187676712)) (node (lf 1482805) (lf 12987084341976450596896) (lf 1917034) (lf 1482805)) (node (lf 56630687948871) (lf 130307900154029) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 13355835527) (lf 15638077641) (lf 1990771) (lf 13355835527)) (node (lf 101715094462613) (lf 1080987069898670280) (lf 3383707) (lf 101715094462613)) (node (lf 15637749927) (lf 120410617757850) (lf 3162467) (lf 15637749927)) (node (lf 8120639529) (lf 128108608643271) (lf 136349911810076) (lf 8120639529))) (node (node (lf 11476770955) (lf 120410416439435) (lf 136905641320629) (lf 11476770955)) (node (lf 119857237680266) (lf 6241820755) (lf 3457327) (lf 119857237680266)) (node (lf 12684992683) (lf 121510733389981) (lf 3457393) (lf 12684992683)) (node (lf 4094074909) (lf 136905372803241) (lf 138553095848026) (lf 4094074909))) (node (node (lf 9597698182) (lf 15906513101) (lf 136905574121656) (lf 9597698182)) (node (lf 1288081172219478030) (lf 14430036119) (lf 3309885) (lf 1288081172219478030)) (node (lf 1369155862660481064) (lf 6510338127) (lf 3408255) (lf 1369155862660481064)) (node (lf 1515697) (lf 129207784521898) (lf 138554572243056) (lf 1515697))) (node (node (lf 117108525703317) (lf 114363102445710) (lf 8658067569) (lf 117108525703317)) (node (lf 12081004712) (lf 16711950489) (lf 3342675) (lf 12081004712)) (node (lf 7852236853) (lf 15101206689) (lf 2064508) (lf 7852236853)) (node (lf 118211393167559) (lf 1135039063399415980) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 7305658333200028598407) (lf 1663051) (lf 134706483716275) (lf 7305658333200028598407)) (node (lf 6789122479188201341064) (lf 50033618214931) (lf 3440927) (lf 6789122479188201341064)) (node (lf 15637749897) (lf 51133398229021) (lf 3457383) (lf 15637749897)) (node (lf 16711622837) (lf 127008761233574) (lf 128656685744206) (lf 16711622837))) (node (node (lf 13624270987) (lf 1053955576194228362) (lf 139104933028021) (lf 13624270987)) (node (lf 6936696433977169445004) (lf 16443416787) (lf 3424565) (lf 6936696433977169445004)) (node (lf 12684992653) (lf 139103322218701) (lf 3424627) (lf 12684992653)) (node (lf 8389107741) (lf 1117020816129196200) (lf 133055940280416) (lf 8389107741))) (node (node (lf 5570256915) (lf 15906480269) (lf 14020102025498824769596) (lf 5570256915)) (node (lf 6509830169) (lf 14430150809) (lf 3293509) (lf 6509830169)) (node (lf 1466419) (lf 778331) (lf 3539327) (lf 1466419)) (node (lf 630857) (lf 68726792478765) (lf 630857) (lf 630857))) (node (node (lf 5838675991) (lf 53331750412361) (lf 8657969249) (lf 5838675991)) (node (lf 319495) (lf 1117010369560772760) (lf 3539287) (lf 319495)) (node (lf 16443154611) (lf 194620672491619) (lf 119856968712216) (lf 16443154611)) (node (lf 118211393151111) (lf 1974385) (lf 118211393151111) (lf 118211393151111))))) (node (node (node (node (lf 1204359) (lf 1035945575462789254) (lf 13577380161131920359472) (lf 1204359)) (node (lf 118207768879251) (lf 123709085573321) (lf 3293443) (lf 118207768879251)) (node (lf 1384489) (lf 12765570287955624935450) (lf 3539291) (lf 1384489)) (node (lf 3422871575) (lf 16242229475) (lf 138548666662936) (lf 3422871575))) (node (node (lf 1812062219) (lf 12175328519691929477130) (lf 2007157) (lf 1812062219)) (node (lf 6107144219) (lf 133605361377491) (lf 3178789) (lf 6107144219)) (node (lf 352267) (lf 123709890978005) (lf 3506539) (lf 352267)) (node (lf 4093992987) (lf 66528037642313) (lf 119861129461846) (lf 4093992987))) (node (node (lf 112710479093899) (lf 6241787981) (lf 2039929) (lf 112710479093899)) (node (lf 2214813719) (lf 16443482325) (lf 3178809) (lf 2214813719)) (node (lf 166029477363750) (lf 9298167940976811344076) (lf 3187075) (lf 166029477363750)) (node (lf 16980091053) (lf 1630362445917274154) (lf 136354877866086) (lf 16980091053))) (node (node (lf 12013756563) (lf 12322848423588720623686) (lf 139104127525053) (lf 12013756563)) (node (lf 15100813469) (lf 14430052505) (lf 3244363) (lf 15100813469)) (node (lf 12081062034) (lf 12986944728738600452128) (lf 1785946) (lf 12081062034)) (node (lf 14228750536) (lf 132507057873069) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355786375) (lf 1646791) (lf 132506990543024) (lf 13355786375)) (node (lf 117657945956486) (lf 132506252353737) (lf 3482023) (lf 117657945956486)) (node (lf 7046832169) (lf 990912328639266970) (lf 3490145) (lf 7046832169)) (node (lf 170427658059798) (lf 1612345848116297766) (lf 126454307012636) (lf 170427658059798))) (node (node (lf 5033385995) (lf 129207314784459) (lf 68727597867061) (lf 5033385995)) (node (lf 120407060603027) (lf 981902380739747986) (lf 3326245) (lf 120407060603027)) (node (lf 4094042157) (lf 139103053766869) (lf 3342701) (lf 4094042157)) (node (lf 172627352436762) (lf 132506789404841) (lf 128657491050586) (lf 172627352436762))) (node (node (lf 122891) (lf 15906480331) (lf 16712114409) (lf 122891)) (node (lf 1288081172622163990) (lf 12617996332616565440534) (lf 3506491) (lf 1288081172622163990)) (node (lf 1450033) (lf 9298154428528259072156) (lf 3416479) (lf 1450033)) (node (lf 1548473) (lf 129758144512202) (lf 138554169589866) (lf 1548473))) (node (node (lf 29139004497941) (lf 113813078204559) (lf 139104060407996) (lf 29139004497941)) (node (lf 1417385) (lf 16711852185) (lf 3457359) (lf 1417385)) (node (lf 3825639475) (lf 15101305041) (lf 1966192) (lf 3825639475)) (node (lf 56630151012359) (lf 139104396091597) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 11208417415) (lf 1908937) (lf 1666395641519816754) (lf 11208417415)) (node (lf 10268893333) (lf 1080987069898653896) (lf 3522845) (lf 10268893333)) (node (lf 11879653513) (lf 1810525) (lf 3309923) (lf 11879653513)) (node (lf 8120639513) (lf 127558852821190) (lf 119860592590926) (lf 8120639513))) (node (node (lf 13624254603) (lf 129206509461643) (lf 139104664576213) (lf 13624254603)) (node (lf 119857170497674) (lf 7852433491) (lf 3506479) (lf 119857170497674)) (node (lf 15906218155) (lf 139103053766813) (lf 3482023) (lf 15906218155)) (node (lf 8389107765) (lf 132506789159081) (lf 126458870415456) (lf 8389107765))) (node (node (lf 13825597578) (lf 14027432077) (lf 2072701) (lf 13825597578)) (node (lf 1318945) (lf 118211594469526) (lf 3350935) (lf 1318945)) (node (lf 16174686381) (lf 794719) (lf 3441023) (lf 16174686381)) (node (lf 1515681) (lf 1941613) (lf 138555109113976) (lf 1515681))) (node (node (lf 1237015) (lf 113813011087502) (lf 8658067553) (lf 1237015)) (node (lf 1368103) (lf 16711753881) (lf 3424599) (lf 1368103)) (node (lf 93091568025198314593337364) (lf 123709823778976) (lf 85772107743256) (lf 93091568025198314593337364)) (node (lf 127007486189767) (lf 1080994218401956012) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 92919001325703) (lf 58829979639883) (lf 134156727894226) (lf 92919001325703)) (node (lf 1269787) (lf 12470404365078758055954) (lf 3473695) (lf 1269787)) (node (lf 8560118009301034123400) (lf 68725718605853) (lf 3178857) (lf 8560118009301034123400)) (node (lf 12416524441) (lf 1908841) (lf 131955220676686) (lf 12416524441))) (node (node (lf 11476885643) (lf 1053962173263995018) (lf 139104664330421) (lf 11476885643)) (node (lf 8117288054694580748428) (lf 14295916693) (lf 3408183) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 123709890863261) (lf 3309941) (lf 15906349229)) (node (lf 11658900734476825231388) (lf 1117024664621220008) (lf 136354475212896) (lf 11658900734476825231388))) (node (node (lf 12013707411) (lf 8707854109071898132620) (lf 14020102025498287898684) (lf 12013707411)) (node (lf 53328528777241) (lf 15101255881) (lf 3342661) (lf 53328528777241)) (node (lf 434227) (lf 778327) (lf 1245208) (lf 434227)) (node (lf 178126521466952) (lf 13429788191944845393964) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 188435) (lf 62128917192783) (lf 3162371) (lf 188435)) (node (lf 843815) (lf 1117015867118911640) (lf 3359067) (lf 843815)) (node (lf 16443187381) (lf 194621209362531) (lf 123155503644696) (lf 16443187381)) (node (lf 127008023044231) (lf 62129722695729) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1204363) (lf 5436416071) (lf 132507057856689) (lf 1204363)) (node (lf 118207768879239) (lf 132505178595529) (lf 3326211) (lf 118207768879239)) (node (lf 3288670247) (lf 121510733439179) (lf 3318163) (lf 3288670247)) (node (lf 170428060811302) (lf 16242262243) (lf 113260167282716) (lf 170428060811302))) (node (node (lf 2885804043) (lf 120410416455883) (lf 68727597867123) (lf 2885804043)) (node (lf 221203) (lf 120410953375891) (lf 3227941) (lf 221203)) (node (lf 876587) (lf 123709890977997) (lf 3539307) (lf 876587)) (node (lf 3422904347) (lf 13282196226605859799080) (lf 123159664394326) (lf 3422904347))) (node (node (lf 112711552966797) (lf 7315628109) (lf 1693423836756607080) (lf 112711552966797)) (node (lf 2214813711) (lf 1761367) (lf 3359035) (lf 2214813711)) (node (lf 166029477363726) (lf 8265136760400524181660) (lf 3219847) (lf 166029477363726)) (node (lf 16980091037) (lf 1630361895557480490) (lf 138553901154406) (lf 16980091037))) (node (node (lf 14161240211) (lf 12322848423588720623630) (lf 139104597410012) (lf 14161240211)) (node (lf 15100813465) (lf 16711868569) (lf 3342667) (lf 15100813465)) (node (lf 16241819827) (lf 12987084341976450695200) (lf 1835104) (lf 16241819827)) (node (lf 1630279) (lf 139104127639757) (lf 1630279) (lf 1630279)))) (node (node (node (lf 10134610055) (lf 15638012103) (lf 132506722107568) (lf 10134610055)) (node (lf 117657878806662) (lf 1080978823360118984) (lf 3514795) (lf 117657878806662)) (node (lf 7046897705) (lf 120960977617050) (lf 3514795) (lf 7046897705)) (node (lf 1515577) (lf 1612345848116068390) (lf 128653330300956) (lf 1515577))) (node (node (lf 9597722763) (lf 129206375243915) (lf 13724936101522781667380) (lf 9597722763)) (node (lf 120407060603019) (lf 1089988771796639890) (lf 3408175) (lf 120407060603019)) (node (lf 7315267629) (lf 121510733455517) (lf 3285391) (lf 7315267629)) (node (lf 172626681348122) (lf 136904835915945) (lf 131956025983066) (lf 172626681348122))) (node (node (lf 122887) (lf 13758980237) (lf 136905641238713) (lf 122887)) (node (lf 1288081172622163982) (lf 14430134471) (lf 3522875) (lf 1288081172622163982)) (node (lf 7583703085) (lf 9298167940976408625308) (lf 3359103) (lf 7583703085)) (node (lf 1548465) (lf 129758144512170) (lf 133057014022256) (lf 1548465))) (node (node (lf 86321931657363) (lf 114363102478534) (lf 25636634718) (lf 86321931657363)) (node (lf 1482921) (lf 16711950537) (lf 3490127) (lf 1482921)) (node (lf 4094107701) (lf 15101304993) (lf 1982578) (lf 4094107701)) (node (lf 12027736546106405347334) (lf 139104396091565) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 13355901063) (lf 1646729) (lf 1666395641519685682) (lf 13355901063)) (node (lf 10268876937) (lf 1728595) (lf 3359007) (lf 10268876937)) (node (lf 15637815465) (lf 68725987057755) (lf 3342691) (lf 15637815465)) (node (lf 11511308765289616048152) (lf 127558852821158) (lf 123159127523406) (lf 11511308765289616048152))) (node (node (lf 10403045515) (lf 129207314768011) (lf 139104664576181) (lf 10403045515)) (node (lf 1286173) (lf 1745107) (lf 3522863) (lf 1286173)) (node (lf 11879686285) (lf 139103322218709) (lf 3506545) (lf 11879686285)) (node (lf 4094009373) (lf 1117024664621465800) (lf 128657893703776) (lf 4094009373))) (node (node (lf 13825597574) (lf 15906611405) (lf 14020102025498824900700) (lf 13825597574)) (node (lf 2214830105) (lf 15101255893) (lf 3547567) (lf 2214830105)) (node (lf 16174686377) (lf 6376087639) (lf 3473791) (lf 16174686377)) (node (lf 1450145) (lf 68727060930667) (lf 1450145) (lf 1450145))) (node (node (lf 204823) (lf 1712209) (lf 8658034801) (lf 204823)) (node (lf 335911) (lf 1117015867253227720) (lf 3473751) (lf 335911)) (node (lf 12416622771) (lf 1859683) (lf 113259898847256) (lf 12416622771)) (node (lf 113812943986823) (lf 1135037413930401964) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 110512261243017) (lf 50033081278475) (lf 134156727894194) (lf 110512261243017)) (node (lf 237595) (lf 120410953392339) (lf 3490079) (lf 237595)) (node (lf 1400875) (lf 68725987057749) (lf 3359083) (lf 1400875)) (node (lf 16711622825) (lf 66528037642343) (lf 133054732320846) (lf 16711622825))) (node (node (lf 13624369291) (lf 1679437) (lf 1135043461982863540) (lf 13624369291)) (node (lf 8117414157133615939732) (lf 1810645) (lf 3424567) (lf 8117414157133615939732)) (node (lf 3288686631) (lf 139103322218653) (lf 3252619) (lf 3288686631)) (node (lf 12685058205) (lf 1925227) (lf 138553498501216) (lf 12685058205))) (node (node (lf 14161191059) (lf 1695823) (lf 139104664527069) (lf 14161191059)) (node (lf 1297089471455658008) (lf 16711950551) (lf 3211591) (lf 1297089471455658008)) (node (lf 417811) (lf 778319) (lf 1277980) (lf 417811)) (node (lf 1679561) (lf 13429788193594314162220) (lf 1679561) (lf 1679561))) (node (node (lf 5838659603) (lf 62128917192781) (lf 3187075) (lf 5838659603)) (node (lf 11275657350) (lf 1794139) (lf 3391835) (lf 11275657350)) (node (lf 16443220149) (lf 194621209395299) (lf 128653061865496) (lf 16443220149)) (node (lf 1035945575865450695) (lf 70926083956785) (lf 1035945575865450695) (lf 1035945575865450695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c22ebc21103c9 0x125a2ecc2750416 0x150c25844978aa2 0x16f22eec5190bb7) (w 0x3322efc5b5073e 0xe402945e18156 0x179610882fc8bc7 0x7922f3c3810729)) (q (w 0xe7c22345e985ca 0x17b605585aa8bd7 0x124e249854f08dd 0x153a2f7c5510a11) (w 0x11bc28485f18aa2 0x131a2fac36b0be7 0x123428d44c78aa2 0x17c42a0451b8722))) (q (q (w 0x17ae2f5846f0be3 0xef22fbc2310615 0x9242eb45f98226 0x12822fdc2730baf) (w 0x3f40a245fd8922 0x18062ac846e8bff 0x128423784910ab5 0x12cc29a849c8943)) (q (w 0x181605580ce8c07 0x51a2fdc5fb04e9 0x6d422c4607824e 0x792304c471085a) (w 0x182e10582030506 0x1022306c17702c9 0x71c060460f87c2 0x184615b85d68183)))) (q (q (q (w 0x184e188830f06ea 0x143230ac19901e5 0x14d427646178a1e 0x13be28784ee89db) (w 0x12fa30cc1c101e5 0x2bc004448b8916 0x154427e40ad815a 0x186e24784cc89fb)) (q (w 0x126430ec54d0991 0x186e30d85028c3f 0x12b40ee848909b9 0x188614281e489bb) (w 0x1882311c1f904dd 0x15542374621864e 0xcec14083748aab 0x189617882eb03ca))) (q (q (w 0x189e19d833703c9 0xc4230ac19d0c29 0x17a2314c331044e 0x123425945e985b6) (w 0x2cc00380b08c57 0x2ce14081e48163 0x1302316c15b0355 0x150c27a44c1891e)) (q (w 0x126a317c49b09eb 0x14d42ab46318916 0x524259c46f0966 0x12de24884b68c67) (w 0x152a31ac33103c9 0x123c24f46378a9a 0x123c2868368893f 0x18e60ce80f2891f))))) (q (q (q (q (w 0x122607584890959 0x107a256c2330621 0x1544274463b8862 0x189a31ec50909d3) (w 0x153427f463f851a 0x11d423885bc8c83 0x11dc23d85bc8c87 0x12fe2ed84be8c8b)) (q (w 0x9cc137803b00a5 0x9bc12581e48bb7 0xccc05e464786ea 0x16d423c85c48c93) (w 0x182e305840e8b8b 0x192e0888113081d 0x1562326c09f0b19 0x128406845598a1e))) (q (q (w 0x16e423c85d08c9f 0x85420746458c8a 0x123429946518422 0xfc1e88386891b) (w 0x147e2a8851e8a67 0x68e07680f10345 0xfda29dc5430a75 0x1546207840b04a6)) (q (w 0x8ea329c3bb081d 0x195618783130496 0x159a32bc0fd0b55 0x1504225435586aa) (w 0x196e13b82728cb3 0x52a32ec13101e5 0x151423e465f897e 0x3ac00084a50cc3)))) (q (q (q (w 0x14e62a685388cc7 0x15f2332c1270295 0x85c0104667832a 0x11fc23e80008cd3) (w 0x9c4105820488fb 0x1534257447f84ea 0xe409444c98992 0x19b614381e48cd7)) (q (w 0xf4a248c491099d 0xf3a267c0390076 0x6c4235466f87c2 0xf842334671884a) (w 0x19d601e81288ce7 0x148a196c32d0c69 0x19de26586358a6a 0xf1233cc1610355))) (q (q (w 0x1534290467b824e 0x59225ec4bd0a43 0x12440d4467d82f2 0x1a06162846c8cff) (w 0x168a271c54509c5 0xc943104683884e 0x1a1611883128c43 0x80a343c443083d)) (q (w 0xc4a101c2d5041a 0x150c28c4689854a 0x1a2e0fc82748a33 0x792346c32703c9) (w 0x944108868f857e 0x1a4e0f9826e8d23 0x102420681170775 0x1a5e16081e48d2b)))))) (q (q (q (q (q (w 0x1a6616b82dd03c9 0x51234dc1fb05a9 0xa2420644bf897e 0x1a7e17781e48d3b) (w 0x1a32350c20d03c9 0x4f41fa468d864a 0xa1405946a388d6 0xa16144826e8167)) (q (w 0x774000866109b1 0x5740af866289b3 0x1a960bf84428cc3 0xa340f246a788c6) (w 0x77c0f182fa8d53 0x137626e80ea8d57 0x119a356c21106e9 0x12fc0c646af8582))) (q (q (w 0x1ac61068200897f 0xd261a481e30695 0x10721a5c50f0a6d 0xa8c1878537858a) (w 0x1ad6118826e8d67 0xb5235bc32908d5 0xb0422146b9841a 0xc4c125830e8d77)) (q (w 0x1afe2a684988d7b 0x112623785f10891 0x17cc1b345f1884e 0x84c10583988be7) (w 0x1b0e30f81ac8d83 0xc3c185803f0475 0x1b1e12b83f68d8b 0x103a364c1570815)))) (q (q (q (w 0x1afc27f46cb8752 0xbc417581e489ff 0x1afe174869e85e3 0x1b1a354c28b0d51) (w 0x1b3620784090272 0x1b3e281850f0c01 0x148e29185350a01 0xb5229ac09f0199)) (q (w 0xc5c18246d183f2 0xfc01b82708da7 0x121c26a84e68dab 0xf3236bc0010446) (w 0x1b6e11486d987ce 0x13e21a5c34b0a19 0x622260c1890982 0x67c079450d8c62))) (q (q (w 0x100613e84008c63 0xb2c237855909f1 0x1b762a9846e8ab3 0x17ca36fc1350251) (w 0x15342a946e1862e 0x115c237854b8a96 0x1536073862488af 0x154e1fc813507a5)) (q (w 0x153e2a785ef06c5 0x117227cc50f09f1 0x15622a5c46f0a96 0x1c09445598106) (w 0x12442ad45ef82ca 0x1b8e23781af0c4b 0x156c261c4d70985 0x152a372c46f0312))))) (q (q (q (q (w 0x4c137454b8376 0x1ba614486e784e2 0x812375c4c30319 0x332376c26f0dce) (w 0x6410046ef8106 0x17e41cd46f1872e 0x10c423345f9872a 0x1bd605581ae8de7)) (q (w 0x79405982290dd9 0x8b4193830a8def 0x1bee05583048df3 0x772014c0290449) (w 0x8b418541dd89b6 0x108c0bd844289b7 0x153c23746fd883a 0x140e28785028a9f))) (q (q (w 0x622287c62508dd 0x78c14746258106 0x1c0607881648dff 0xf3c1e680410471) (w 0x143e28781aa8473 0x10d4381c33708cd 0x1c1e0aa80f28e0b 0x102a384c2bf06e9)) (q (w 0x189c233470b873a 0x1c3e09981288e1b 0x1a9a388c3a90811 0xd6c2f046a7858a) (w 0x1b4e1a886d28bc3 0x2370c3510dc1 0x121c0004485890a 0x12062408000890f)))) (q (q (q (w 0x3aa000c4830001 0x129c0754483894a 0x129e25480ea894b 0x5d2075c4ab01d5) (w 0x156c23741758976 0x11be2ab846e8953 0x12520bac54302e9 0x1514289449589ae)) (q (w 0x12062a384808957 0x1292000c53f0001 0x14bc25344a58a7e 0x12162838484894f) (w 0x121a0eec50703b9 0xd74377448789aa 0x135601e85328977 0x156226bc4750dc1))) (q (q (w 0x10cc079450786ba 0x13ae32084ea8a27 0xfdc09c80ed0ca5 0x14ce12b840c8a5f) (w 0xe861d083a309b9 0x55426ec15701e5 0x1bb22a1c4110a7f 0x130c0c44545844e)) (q (w 0x155e1f686948a8f 0x108a29bc2b90a6d 0x3ca2acc41f0576 0xec11e455b87de) (w 0xfda11ec27304de 0x194e204840f0272 0xab2351c6a30e05 0xddc21146e180d2))))))) (q (q (q (q (q (q (w 0x1c0e24385168ddf 0xa5c210471386fa 0x1bba38bc15b0e2b 0x332377c15b052e) (w 0x18c238cc601093e 0x4d41fc46318336 0x1c6e0df80f2826b 0xb520bfc17f08d9)) (q (w 0x137c0f8471d8026 0x153e13e854e8e3f 0x1c861a0834303c9 0x1aba244c4890a59) (w 0xdec20a452d857e 0x1034109840a8d5f 0x1c8e1c086fc8427 0x10ba392c3810799))) (q (q (w 0x1072217c44b02e2 0x111a150c4350542 0x8b41e6442f885e 0xa4132472787c6) (w 0x5ec079402984d2 0xe6c107839684cb 0x1c9412582388e53 0x854307472b8702)) (q (w 0x214004472d8422 0x19c157472f810e 0x8b437c87318622 0xdd237cc1e3064e) (w 0x1cd616b87338d52 0x1cde0ef83ab0ca5 0xc4239cc21b0621 0xabc00380670476)))) (q (q (q (w 0xcbc0f242af8d8a 0x95c09a43338666 0x180209ac3cd07a6 0x6407f448f891e) (w 0xf3200cc397072a 0xec40f2473b87c6 0xb8c16c81e48e7b 0xf4c1f586748e7f)) (q (w 0xbb40f243eb879a 0xf8c20442ed85ea 0x19d6398830a85eb 0x1b62398c1c708d9) (w 0xe741c746d9845a 0x1d0e21d80f28e83 0xbd2307c6a90c1d 0x4f423542f58d52))) (q (q (w 0x1d1e03b80cc8e8b 0x1d2612b824d0615 0x1c6a198c3310de5 0x1d2439f471b8386) (w 0x9440f2474b854a 0x1cfc3a583308e9b 0x1d2e1f784688663 0x1b8620e86e1083d)) (q (w 0x1bb6137820d0dd9 0x7923a7c2b70bed 0x76c0f747518452 0x7be21c81e483b7) (w 0xc421f4c3e908d1 0xe413847538666 0x1d5611a83d30073 0x1cea3a7c2bf0e9d))))) (q (q (q (q (w 0x109c22d473b8452 0x18660e286188eaf 0xe323acc1e1068d 0x34207cc3a301f2) (w 0x4407f43a38106 0x1d76125868e8eb7 0x19b23afc39d0731 0xa1c349466d8506)) (q (w 0x1cb429681e48ec3 0x78c17b476387c2 0x7cc11e42f783be 0x934297476583be) (w 0x1d9e34a82710a5f 0x1b22297c52f0d29 0x13fc0694769875a 0x14f23b5c0ab060a))) (q (q (w 0xadc158453d83ba 0xe5410a85f88edb 0x1dc612981e48edf 0x1221a5c34b0809) (w 0x4ee05e80bf0276 0x6b2202c2990591 0x83411e461b8c36 0x834396823c8ee7)) (q (w 0x95c234477583be 0xecc22681e50c32 0x7ba3bbc2bf042a 0x1864236846b07da) (w 0x189a0f7c3b10766 0x1dee1ba877985de 0x11a23bec43708d5 0x13bc292477f886e)))) (q (q (q (w 0x10dc22f85428a4b 0x1e0624881ac8a87 0x1e0e0f282570811 0x1b123c2c3ef0c61) (w 0x1afa3c3c1e5056e 0x1ddc0f747898502 0x1dde09c846883df 0x56607780f102b1)) (q (w 0xc0a127c24f0091 0xe042fc478b814a 0x1e3615b85fa8bf3 0x121a3c7c69b03f6) (w 0x7923c8c0a70152 0x10723c9c33d0672 0xe043cac2c1056e 0x1e660bc846a8f2f))) (q (q (w 0x1e6e18880670615 0x10ba3cec6ad05f5 0xe042a9442f8a7a 0x8540f2453d8e4a) (w 0x1e7e173857c8aa7 0x9ba3d0c32d061d 0xafc18747a3850e 0xae43a647a583ca)) (q (w 0x5923a6c3130622 0x1e9e211841d02f6 0x108a308c61104e5 0x5ec21147a9854a) (w 0x198a3d5c2a5083a 0x59421147ad8256 0x1e923d5c2a50f56 0x44c07f47a58d7a)))))) (q (q (q (q (q (w 0xb52089c3950736 0x1c0c1bf478d8f1a 0x1c0e15b869a86ff 0x6a23d7c377078d) (w 0x1b7c1e644c98992 0x8541cc46df87a6 0x1e9635c87a48f63 0xe423d9c1f90735)) (q (w 0x82c3a647b583ce 0x44a3a6c27504e2 0x95c1a347b783f2 0x105a3dcc46b08d2) (w 0x8cc3a647bb82c2 0xa5612882948f7b 0x51220bc539082d 0x5840c347bf896e))) (q (q (w 0x1a2c30886d08f83 0xb3c2fd461183f2 0x7e41cc47c3856e 0x1f1e07e837a8f8b) (w 0xe6a264c4c90295 0xeda009c0110026 0x49433143b7842a 0xa8c3d047c98242)) (q (w 0x83c13947cb83ca 0x6a2143c2870ca6 0x1ec2329c15d036a 0x7d431347b183ea) (w 0x81610682048f9b 0x1a4306855308a5 0x10c42a9c41f083a 0xf9c33e84688f9f)))) (q (q (q (w 0x1f443ca87ce8fa3 0x10c420f841d00d2 0x154e3ca85528f9f 0x1f461e7824d07a5) (w 0x1d5408982cf0401 0xf8c1dc81290006 0x3c407781df04a6 0x1f4e03487d102ca)) (q (w 0x1f4c1e6822f0251 0x59430680f108a6 0x107403485530fa2 0x1442b04553883e) (w 0x1f56028864e8fa7 0x161a3ebc0830591 0x27c2c847d9813e 0x1f7613e82668fb7))) (q (q (w 0x12a2200c47b0801 0xe041cb467f8cfe 0xae615c82ac8fbf 0x119a340c6810881) (w 0x1a0421f47458e8a 0x1a06354840e887f 0x3ca101c2a90405 0x8742b547e18336)) (q (w 0x167e341859e8fc7 0xfd2341c43108d1 0x109438a43f584ae 0x77c0f0834c8e2b) (w 0xfd423547e58d5a 0xcb41a343f588d2 0xb1439082510c4e 0x8dc0578310858b))))) (q (q (q (q (w 0xa440ef8292846f 0xa4e13e83688523 0x5f60be8177083d 0xe5c1ca820b0c95) (w 0x1aa439b420b876a 0x5fc339432d83c2 0xb14236417f87c2 0xea420542c588d2)) (q (w 0x192e10e8304872b 0xf0a339c2150779 0x8342f347e7824e 0xef400c47e9842a) (w 0x1415647eb81da 0xeac0f247ed8402 0x8c413847ef87c6 0x16fc23c85d48fe3))) (q (q (w 0x146c23745d58c86 0x78437f451b86f2 0x1bfe0ef82f08c87 0xa1a3f9c2890fa5) (w 0xecc2a8428783be 0x1d1e06b87468feb 0x2ca3fbc32b0c25 0x1223fcc37505ae)) (q (w 0x12605f80c30062 0xb1423582530d2d 0x1a3234bc2110d22 0xd412747fb85ba) (w 0x93e1ad86fa806b 0x1f5a37dc4710ead 0xd5c202475786ba 0x10161ad860486af)))) (q (q (q (w 0xe8a302c2110ee9 0x11ec14943a386ba 0x1dd607687f48527 0x17c22f5c4770bd5) (w 0x77c2a245f188e2 0x153e23d854e8a8b 0x15602a800300ad 0x15e04580050119)) (q (w 0xa4a045c3530fb9 0xd6c3b5408d86a6 0xd4e1a9854e8527 0x1c722a7c5590d0d) (w 0xc54187400f801e 0x179c1c086f08ab3 0x1bc61bc838c8d0f 0xef238ec2310e99))) (q (q (w 0xdd23b5c3970e52 0x4a23ebc6ab0d1e 0x1f761e783cd0082 0xf3e1e787d107f1) (w 0xfe6001823508fd 0x16ec2d483570b4d 0x18603080888b4f 0x1d2a291c523078d)) (q (w 0x1a6221fc3ef087e 0x83434745bb867a 0xa5c2ac47f585aa 0xc0c38a845a8ab3) (w 0x124c281854908b7 0x55c34e47158c02 0x1ff60cf84528d3b 0x1f823ffc1610311)))))))) (q (q (q (q (q (q (q (w 0x16623f0c4530ffa 0x118420547fd81fa 0x1a5c207480188a6 0x20160ab83b31007) (w 0x201e1f682c50819 0x114a0f7c1ef1005 0x15a2404c469080e 0x27c2c4480b81fa)) (q (w 0x203e0678405101b 0x62404c80903dd 0x1d0c40448118752 0x7be0f78155100a) (w 0x10c422947438c32 0x2026093856a900b 0x204e2cb821d0b51 0x2002406c0ab1019))) (q (q (w 0x7bc3a181570766 0x61a3a1c78503df 0xde407e87e7097a 0x18c40f744bd82c2) (w 0x102c227874a8c63 0x18c40e2815503de 0x1dc2bc41ef8e86 0x3742ae444f8106)) (q (w 0x18c606d85668af3 0x180e0a386030809 0x1d0e1ea821b0789 0x1e923c2c7bf0951) (w 0x9c3d647a5854a 0x7623d6c149028a 0x27c3a347bf831e 0x20560af818c9003)))) (q (q (q (w 0x205e084817101d5 0x1eea2d3c4f90b4d 0x3f42e047bb8532 0x1f9a40cc1490c0e) (w 0xcf4178481b87ae 0xb0616082fa903b 0x77230dc61b0609 0xdf20eec321063e)) (q (w 0x13840f8431f8a2a 0x2a423e41f1890e 0x138611886e88643 0x9ca374c3a908a5) (w 0x207e144840f0726 0xf423c0c7810951 0x208e1f188218452 0xc121e4c3c90d29))) (q (q (w 0x116a1e0c45d0782 0x18e222dc6370c82 0x39430948258386 0xa042a248278656) (w 0x7760ee80ea8a8b 0xbc2414c08108f9 0x864010482b8502 0x20b618c878a8433)) (q (w 0x1a02417c69706e9 0xba439943b18762 0x20ce218846a9063 0xa562ec829504e1) (w 0xe341c88209074d 0x145c09284868413 0x194412b81e4874f 0x64c3314487881a))))) (q (q (q (q (w 0x61a41ac07d0102 0x1b8a0c9c19301ee 0x63241bc0a702be 0x198a41cc14b0196) (w 0x6e441c80fb01ee 0x20dc37181a90152 0x124426184b70ca6 0x29c19046538952)) (q (w 0x1aba41bc4830643 0x121428b86af902e 0x20a603e8828902f 0x198241dc3270d7d) (w 0x48409280fb01ee 0x19fe093867e907b 0xcf61ba833d0d7d 0x10523e7c3810f9d))) (q (q (w 0x1454075837b0852 0x13c02684848853 0x210621a846a907f 0x121a421c3e10819) (w 0xa242074487857e 0xc5c055845a908b 0x133c01e874c88b7 0x18b422d44cf87a6)) (q (w 0x4e41e8445b8156 0xfc439e41398262 0x6a2316c40d081e 0x84c162473d824e) (w 0x8541dc4847881a 0xf7e24483de8773 0x10120f4c1e90715 0xed40f2438b80a2)))) (q (q (q (w 0x19ee10e867a8913 0x15b2424c3170ac9 0x16e2425c56104fa 0x85417c484d88e6) (w 0x34217cc453057e 0x10c437040d180a2 0x20861f38820909f 0x17ca319c0fd0c65)) (q (w 0xf842e543198632 0xd2c04648518ba2 0x21242b9434b84fa 0x214e05587189093) (w 0x161a42ac15b0a1d 0x169242bc595014a 0x1405a45a58106 0x1cc05e48598006))) (q (q (w 0x72405f432f865e 0x49c2e541c980e2 0x21761d6840e90b7 0x143a32fc65f0319) (w 0x40c08e450f82c2 0x102c09e85508207 0x217e36981bc8817 0x1bd2430c43308a5)) (q (w 0x148c12746f5824e 0x45c32e4523824e 0x197607e86f0822f 0x17342e481ef0b95) (w 0x14406c880e8de3 0x1862431c5950b12 0x3642af4865875e 0x1dae07f876a90cf)))))) (q (q (q (q (q (w 0x174a434c5fd019d 0x1722435c47b08ea 0x49c264486d824e 0x20960cc88248993) (w 0x1da2437c0db0ab9 0xe2c2b2487187c2 0x21d605585b090e7 0x168a2bcc5790abd)) (q (w 0x161a191c5870646 0x164243bc57701ba 0x1c6243cc58101ba 0x1f7243dc7d50fb2) (w 0x9f42fa487d87c2 0x220605585b290ff 0x334441c0ab0ac9 0x174c2f885ce910b))) (q (q (w 0x124c32c45cf8ba2 0x221e0f785708cb3 0xfd2444c0ab0b29 0x7141f447778eee) (w 0x222e1cf865887d3 0x1542446c1f90bf5 0x15460768157075a 0x5e00b82d30d61)) (q (w 0x1ac6070871b03b1 0x223e29a85e10b11 0x20b20f5c1eb0ad1 0xcdc351482d86a2) (w 0x10fe078843e8d47 0x1f521d8c1e10761 0xd4422d47d586be 0xc661a8831888b7)))) (q (q (q (w 0x1a8a1a8c3590c95 0x11ec1a54359886a 0x116e23a845a8697 0x16da325c3510ad5) (w 0x1e429a46a387ae 0x224619286a880f3 0x1a341ba85d70ce9 0x157406b855e9127)) (q (w 0x225e1758732912b 0x1dce35587730fad 0x159a44cc32906e9 0x1c5c3c5486790ce) (w 0x1c5e26384fd0356 0x1bd244dc2a50615 0x2941a8489d82b6 0x228629a858c913f))) (q (q (w 0x1b7a451c0af0ea5 0x19a404d48a58462 0xe602080388cd3 0x1d942abc55703c9) (w 0x4cc21f47658cda 0x21f221fc87d0cde 0x1e62453c66f0266 0x19b4137479982f6)) (q (w 0x19403384229153 0x22b629b83449157 0xd8c36982410741 0x1424320842d0856) (w 0x124c36e84490cb2 0xd742b14241862e 0xcac072837486bb 0xd7e1af85608743))))) (q (q (q (q (w 0x1a6a1adc35b0ac9 0xac600287030562 0x10ae0ef83e70e19 0x19d234dc03b04e5) (w 0x2ca381c1e3049a 0x89c34c470d853e 0xb5c0598354915f 0x22ce45783549163)) (q (w 0x22cc18582cf04dd 0xd54458835d06be 0xd7e1ad835d06be 0x2ca2a3c5470a4d) (w 0x2ce144828106b2 0xd741aa87fb06bd 0x28c23e428186b6 0xa8c36240a18142))) (q (q (w 0xb7c2b140a383c6 0xe5c088877486ab 0x8ea1acc8110752 0x1a34051423b8492) (w 0x168c1a885b286b7 0x11cc2e8435d8b9a 0x2ac181435f88e2 0x178427f83038502)) (q (w 0x21bc318857c872f 0xb743c988948b9b 0x11c40dd87808c63 0x16842c38857024e) (w 0x1dd6140859b0b46 0xa0405281bb0c35 0x21be0ca86589023 0x15d614085930aea)))) (q (q (q (w 0x15ea458c21d1021 0x15d445885b110de 0x22c42c9486f8502 0x21be43784710b62) (w 0x16bc2c483d70a95 0x17ca1ebc28106be 0x215438a454b8502 0x14dc1a647158502)) (q (w 0x2156395838104ae 0x20442c984710db9 0x8741a881270c82 0x1c52408c2810156) (w 0x163c2e581bb08e2 0xd12408c0ab1022 0xc02458c1df03c2 0x49c39e83c70dde))) (q (q (w 0x147c27e84c7043a 0x87430d43018502 0x13f627f8350898f 0xa0407e84b30295) (w 0xe0412b88ac8967 0x94429944ff8e56 0x1b74320864a8a3f 0x158414080ab062a)) (q (w 0x94412b86948a67 0x1bbe23a85668c97 0x22b612581390a3d 0x22ce0dd80a50e29) (w 0x165c2bb80db06cd 0x2ac38a48b58502 0x172443684c68e2b 0x187422d44c78502))))))) (q (q (q (q (q (q (w 0x124444e841e90db 0xd44291850506ee 0xcf220fc0ab043a 0xe74366450581ca) (w 0x16b409383d710de 0xc5442a87751022 0xf5e17082df06da 0x15d41cf86950b21)) (q (w 0x148e45985930b1a 0xd7e291869506bd 0x65444586950b5d 0x16c42bd85ab08e2) (w 0x1a641eb825706be 0xb7c17082dd0b76 0xd7e140831506da 0x14ca1ebc6a30b71))) (q (q (w 0x15941af856708ea 0x20a406f88528a47 0x3e425384830946 0x87c14b86fd06ee) (w 0x93c18181b50372 0x155432085190e2a 0x165c2da85bd0dba 0xa042ea80910b52)) (q (w 0x165413e85ae8123 0x90441a80d281bf 0x6d40dc821f04c2 0x170c055845b049e) (w 0x18742b083530ba2 0xd8c24f86dd0c82 0x3e614086010c2e 0x165410fc3530b5d)))) (q (q (q (w 0x1754048869501f2 0x159a048c0b705fa 0x1f4c30140f986be 0x17341e8814d023e) (w 0x92c12b8251090e 0x98606d85f28483 0x160222dc2810aee 0xa042f9835301b6)) (q (w 0x11d422d824101b7 0x15ea120c31505ce 0x11d4173824104c2 0x95c27f809101f2) (w 0xd24458834504a2 0x148c18a82bf06be 0x124a048c5730502 0x227c2c540f98502))) (q (q (w 0x16dc409824e8483 0x190430b8367049f 0x98614086dd0c02 0x93e14086cf049d) (w 0xd1a1a2c3e10425 0x1cac1c082570542 0xd7e0ef87588693 0xa042c586cf0f15)) (q (w 0x128e19f856688b7 0x16dc2d4841f0b2d 0x218c23c84a0894f 0x984250c2810b62) (w 0x107c3784261894e 0x98220fc4790b42 0x129c250841f10ce 0x9861fd8455062a))))) (q (q (q (q (w 0x129c23c841f0b61 0x128630f81ae883f 0x129e2e584770b91 0x13fe2d884770b5d) (w 0x15c2291c53f0a3d 0x16da299c56d08ee 0x15d6093885b08f2 0xd1a2e4c72d03c9)) (q (w 0x148e21a84370a46 0x192a2e5c2dd0c4d 0x1eba1afc35f0692 0x9042cb4603824e) (w 0x1b742e586410b6e 0x93a120c281062a 0x554206424f862a 0x19ec1ef810501e6))) (q (q (w 0x14043dc8635086e 0xd440d881b70366 0x8fc12b80a50c36 0xd1c2c585751026) (w 0x1a442e585970b6e 0xafc22a83150482 0x128c14083fb0122 0x191412742418122)) (q (w 0x90604882410b96 0x93e3b1834306bd 0x1074217837703d1 0x109415a85410a32) (w 0xa5c2f584930aaa 0x116c2da85df047e 0x104c18a8349068e 0x19142de82bf08aa)))) (q (q (q (w 0x172c2cb824f0b72 0x7a614080910482 0x15f42da81951115 0xd0c39085e90fd2) (w 0x93c32285b903d2 0x24412085cb0b7a 0x148c13041e98502 0x9060f483610122)) (q (w 0x161c127c3530b21 0x191414085f301b2 0xc54120826186c2 0x17342f9424183d2) (w 0x10be1408361062a 0x8542178543083d 0x115418a82fd0bca 0xfec0f48361057e))) (q (q (w 0x2441a185e90122 0x36c45a42fd8482 0xd8432286010c2e 0x17a417e80db8502) (w 0x24418a82410686 0xd7c130424183d2 0xafc0488315068e 0x98612081e906c2)) (q (w 0xd0c3b185e901b5 0xc540f4824104c2 0x186a06dc5650122 0x162c40980a5024e) (w 0x7a614082df0b6e 0x124418088570359 0x90609385110a12 0xa042cd887706ce)))))) (q (q (q (q (q (w 0xbf6052871684c3 0xa0428482410b1e 0xd8c13e88788483 0x986140826106ce) (w 0x16742c880a5098d 0x906120826108f6 0x3cc1c183af0fc1 0x7a40f7824084c3)) (q (w 0x1ee40d882e7062a 0xb7c0488431057e 0x7bc10f41e981b6 0xc540f485950b52) (w 0x1c8404880db05be 0x7a606d82e30122 0xa0442b87170b0d 0x90614082fc843f))) (q (q (w 0xbf6140884b06c9 0x87e10f8241049d 0x87c284857905f9 0x10c416f81ef0ace) (w 0x2e210fc1b105ce 0xa403681ed0142 0x14a429584e3094a 0x10041a5812f07ba)) (q (w 0x1254274848d073a 0x1444284850b100a 0x9f40468105033e 0xfa40e085af01e6) (w 0x16242d580dd03de 0x87c2ca85a90af6 0xd1c3dc823f0362 0xafc22a83150692)))) (q (q (q (w 0xb9c048843105be 0xa040f483bf01b6 0x24406d82e30e42 0x161c06b85768053) (w 0x236239856c80db 0x24614084fd019d 0x16fa050c0770ab9 0x155205cc86b109a)) (q (w 0x1fa40f240d78502 0xcdc19d85c881b7 0x67e0a6865081bb 0x3320f4c59f0b41) (w 0xa041b540cd8502 0x33e14080ce83db 0xc12069c28101a5 0xa041b4421f8502))) (q (q (w 0x93e14083628483 0xb32165c2810595 0xa0416442cd8502 0x99e14082668593) (w 0x9aa134c28104d1 0xa04327426b8502 0xc0614085f085fb 0x1b92182c2810a69)) (q (w 0xa0422443438502 0xd2614084a8868f 0x18021a5c2810db9 0xa04237435f8502) (w 0xd8e14086e286c3 0x17d21b2c2810e31 0xa0428d43678502 0xdae140848e86d3))))) (q (q (q (q (w 0x1d1a1d7c2810bd5 0xa0422b43dd8502 0x1006140880e87d3 0x200220fc2810c35) (w 0xa041e0442f8502 0x1126140867e8783 0x1e1222bc2810ca5 0xa04319445b8502)) (q (w 0x11ce140878088df 0x143a246c28110d1 0xa04445448f8502 0x125614085ce8927) (w 0x2212251c281111d 0xa0403c44a58502 0x12a6140865880f3 0x21fa263c28110f5))) (q (q (w 0xa0442944e38502 0x34614080d089d3 0x1f82140c2811141 0xfc41f183830752) (w 0x142e27c82ca89fb 0x8bc12e803307a1 0x15402b801b0012 0x8c07981630202)) (q (w 0xecc37b81ff02aa 0x103438884090706 0x107435486bf09fa 0xbcc17782df0842) (w 0x86c0f5826a8047 0x52408f87fd07a2 0x13dc25b84ed028e 0xce3e982c909f6)))) (q (q (q (w 0xbcc16f844f0ac6 0x1bdc1f1840d029a 0x1aa417782df0706 0xfc43f040578d7e) (w 0x1afc02b87110752 0x15e01182970d52 0x934080c1d70819 0x3320f5c6bf06ea)) (q (w 0x33616484fb0bfa 0xc4404e8563089e 0xbcc1ba80d503d6 0x15c3708023052e) (w 0xb22011c6a905be 0x3f432f40578982 0x10241f884dc83d7 0x10cc35486bf0d02))) (q (q (w 0x18b2011c023089a 0x144c37041ff82aa 0xf9409c840c8767 0x15bc174802287cb) (w 0xb3631782cc8047 0x197c24f80fd0501 0x10840a3815b096a 0xcc1e88297023e)) (q (w 0x1bb422683830fa6 0x1c4420488950766 0x121c12b814d02ae 0x113c3c981ff03ca) (w 0xba42b7875d0ac6 0xdb417982ef05be 0x8c177868d0046 0xba416f88928047))))))))) (q (q (q (q (q (q (q (q (w 0xce0e781d10762 0xdbc206870303c9 0x224a140c1d906e6 0xb7c177828103ae) (w 0x8c209803305d2 0xec434688308067 0xce01981d503a6 0x6ec24c861d0cf1)) (q (w 0x16242d9857b00f2 0x39c011880d03de 0x1e601980d501ca 0x178424d84f506ad) (w 0x1e422780d50046 0x1e61aa80e7058e 0x188a046c08d0ae5 0x91c20141d5844e))) (q (q (w 0x9fc28485310482 0x91e0288268844f 0x136213fc09f019d 0x1b4202dc2b300b6) (w 0x18f41204281854e 0xbbe34880bc854f 0x34c1aac5fd0691 0xdce19f882e86df)) (q (w 0xef21d8c25307a1 0x49c1b143b381de 0x7b431e82688937 0x83435a41ed84fa) (w 0x13ac13344c18422 0xbd41d6855689b3 0xbd60ef81e30516 0x13c226ec4890c1d)))) (q (q (q (w 0x1f3411e44eb891a 0x13de296873289e3 0x15a157c329055d 0x274066405782c2) (w 0x9343a48311052e 0x6be0b081ae819b 0x99a27ec6a90811 0x181c2b544eb89d6)) (q (w 0x144612586e68a1f 0x8e2289c3e10589 0x11b228dc3cd0492 0xfbc33788ad0266) (w 0x90618a82408267 0x34a20bc4170695 0x1e4c44b452380a2 0x66c43045298dfe))) (q (q (w 0x14d631a83608a57 0x10ee078843b07e9 0x189c19b83ab0d01 0x14a607185288a87) (w 0x52a125c24b04dd 0x1a4413745559012 0x15d624383748aaf 0xfa2285c50b06bd)) (q (w 0x8343ae43e9884e 0xf1a2bcc27104e6 0x2ac2d743c78a6a 0x4f423286c68a6b) (w 0x1626375834888cb 0x15c21b1c16106c5 0x10fa2c5c55d032a 0x8c4267443f870a))))) (q (q (q (q (w 0x167e0038052899f 0x85e04d82170d1d 0x10e622984390d41 0xb3604182cd0745) (w 0x159a229c691090d 0x156416444879096 0x156606b84f50a96 0xec22e4c7890ef5)) (q (w 0x8bc1e843b18492 0x177e08786628b9f 0x9ca1aac3550809 0x1dda2f0c2750492) (w 0x1bbc2b945e58862 0x15cc23885708bd7 0x9fe13f855e8be3 0x15c42f9c4790acd))) (q (q (w 0xdd430286268beb 0x1682300c2891132 0x1224340460588e2 0x183e32881e48913) (w 0xa7e0f0829f0f41 0x17a230dc4310839 0x11ec113461f83be 0x18b600185da844f)) (q (w 0x124a066c2570199 0x11ec0f6447788ee 0xfa623883e883db 0x1a0a249c47b09c5) (w 0x188a271c46b04ae 0x1dc4138462f8d22 0xffc2b645d98bb2 0xadc3b186c487ff)))) (q (q (q (w 0x18ce44c87330516 0x16ca1f8c3f10819 0x1df2238c5b108e2 0x136410f45b38382) (w 0x136623d8566843f 0x159231ec49f0949 0x1e64079464b843a 0x103408b84088c9f)) (q (w 0x45e3e883e30a36 0xd72328c0770af5 0xc4061435d9102 0x1002018c0b50162) (w 0x33a058c80d0d86 0x149413340b5893e 0xc5e18b85a28a4b 0x2fa329c0510b39))) (q (q (w 0xc5c2ca40318062 0x196611988a2862f 0xafe15f86910f05 0x1d82219c4330aa5) (w 0x7ce0f9866d0d36 0xd9232fc3a9057d 0x49c239467f8106 0x1a560ab885c8d1f)) (q (w 0x1eea34dc1e7048d 0x14e430e86790ce2 0xf8438284dc8a73 0x80e002820289bb) (w 0xe3203fc07f1029 0x1f4a084c10f0212 0x22aa087c04b0bf6 0xd0442046718702)))))) (q (q (q (q (q (w 0x45e39381168683 0x17fa33cc5510e0d 0x13040f246a1824e 0x1afc17c44c18e9e) (w 0x862176c43105da 0x1e5c06d411b8236 0x86610a83ba81b7 0xbe61af83670b4d)) (q (w 0x138a2d3c57906e9 0x1a4428844e38862 0x1a8e11486de8a23 0xe611a803907a1) (w 0x8d623c84750de1 0x94612882570821 0xc7a361c82b06e9 0x181c2ff831f907e))) (q (q (w 0x12cc1be46cd824e 0x120c07584ab107e 0x206c366814f02a2 0xa6402b44ab824e) (w 0xe0c43287e080af 0x213c215846b0e8a 0x1afc17484310676 0x19f435384208857)) (q (w 0x1d6c00a878e8d4f 0x79200ac7b30f6e 0xf9409445e18bc2 0xf9614188230452) (w 0xb522f0c1f90bc1 0x1074210839300c6 0x65428646cd889a 0xf7a1eec07707ba)))) (q (q (q (w 0x6dc33d814b01ee 0x1484315831b0366 0x126424e80910162 0x294093838b00a2) (w 0x1bfc34688968123 0x6de41d88308367 0x34218dc4cf1149 0xa9c13340d180ee)) (q (w 0xc4c187821b062a 0x1424120830a854f 0x33c27584970436 0x62a120c2a7013a) (w 0x39c36142a7832a 0x210c1a285128717 0xf7e0fa87a2868b 0x1032069c0ab01a5))) (q (q (w 0x1aa41f6846d039e 0x11a41ea867a839f 0x107c28081b10c6a 0x876093821d06a2) (w 0x115a060c3350181 0x57c2554351824e 0x12dc31a816102ba 0xd861a4836106a2)) (q (w 0x160220fc7a90add 0x11e423d858303de 0x120a23cc4750b0a 0x21b42b7449782de) (w 0x12ae26c856c893b 0x13c223cc4790af9 0x27c1b244d98652 0x11ec11a44eb8abe))))) (q (q (q (q (w 0xce4354833c846b 0x163c05583dc8673 0xcf611a85b701ca 0x15a1eec5cb0e69) (w 0xcf41ee856300f6 0x5840ca82350b6e 0xca4300863280af 0x11ee30285a2867b)) (q (w 0x11d62da84750b8d 0x17aa278c0790be1 0x8d42db450183de 0x17fc2ee865c846b) (w 0xb9c03b84788a1b 0x122c0c680830ac6 0x11d42ff80fd0962 0x3cc0cd817b0dd2))) (q (q (w 0x55c0a6815b0baa 0x17cc443419b82aa 0x66e404819b08eb 0x189c10683990ad1) (w 0x83625f80f501fa 0x8341ee82f1089d 0xcec0bd8469080e 0x20240eb864f01e6)) (q (w 0x5540ab814d02b6 0x9cc3e9420d8336 0x5dc29f43dd8096 0x113c40584be88f3) (w 0x17c437482f305be 0x66c132820d08f2 0x56c404815702aa 0x836046819b829a)))) (q (q (q (w 0x5ec0b385e50a65 0x66e0cd820d0eee 0xfbc1f6848904c9 0x10d429986a9081a) (w 0xf0c33b86f4841b 0xf542a184a709fe 0x11a423583770706 0x1a410686b7083a)) (q (w 0x56c404816702ca 0x1284200420d8336 0x83c1ee8479901a 0x3541b8840f0c4e) (w 0xfd40ec86b7067e 0x3c40bb817b0f32 0x66c0ad8809041a 0x83627186be82f7))) (q (q (w 0x5ec0f7843b02ce 0xf0c227854682f7 0xbb41bb818f0342 0x1a41ea87f5083a) (w 0x20cc271868300c6 0x10ec0b381650862 0xbb611a815b0c8a 0x3543d087210945)) (q (w 0x63c07a81d90d82 0x17f42618189031a 0x1a541e180830a4e 0x3cc1bb83830ac6) (w 0x1d2c20e83d50fea 0x18c0ad846908d6 0xcfe0b2806900ca 0x103c0f5866d0fa5))))))) (q (q (q (q (q (q (w 0x20c10583b50b8a 0x1ae41f7856304ca 0x106c21a81e50426 0x8d40cd815b067e) (w 0x5ec40482ed03de 0x7ae0b2806900c6 0x1e62109c1df100d 0x84c0f5823588a6)) (q (w 0x5ec40482ed0336 0x7ac11a816683d7 0x66c404817b05da 0x7620f5c5eb02f7) (w 0x1d9a11ac07908a2 0x8d4028847b050e 0x8d602587f3081e 0x1fcc11a86cb0be1))) (q (q (w 0x1e540b34235811a 0x9341fb81e501e2 0x996196881f04e2 0xbea138c59f02d1) (w 0x1e540f282570716 0x5600a801304e2 0x176c1fb80050e01 0x541c98285049a)) (q (w 0x1544207840d04ca 0x225423c4015865a 0x95c346879305e2 0x1a444d816884cb) (w 0x78c3a4824d05f6 0x39c07284790f0e 0x54132837501aa 0x56206815b065a)))) (q (q (q (w 0x11e4077879b02c9 0x35407283bb0a5e 0x9c60ad8375042a 0x59c0b280690df9) (w 0x1b1c13280f103c2 0x103c00a838304e2 0x87a00ac15b081a 0x1e4c238880d0fc6)) (q (w 0xa3413b83151122 0x2252078c28908f6 0xb0c00380650276 0x3540ec860d05e2) (w 0x68c161804883c3 0x126072852903b2 0x1b14051806902d1 0x3c40f0804908f2))) (q (q (w 0x5414582890d52 0x5dc0b3401582b6 0x1e401181d90826 0x7ac11a808d002a) (w 0x56404819b02f6 0x10aa024c0b30b4d 0x12432a853305be 0x194034808d00a6)) (q (w 0x19f40b38005000e 0x12600a817903a2 0x3608e800d0401 0x5e4011841302cd) (w 0x9fa051c049002a 0xa2c3f982f1112a 0x6a4266849f081a 0x2024079813d0386))))) (q (q (q (q (w 0x540bc81b102b6 0x78c09d40f18092 0x17407286fd0a6e 0x72c003806500d2) (w 0xe0c07681790cfa 0x12407880150aa2 0x540bc81670146 0x12400a81790a7e)) (q (w 0x28e194830e80bb 0x1aa417588950161 0xed417d40f19012 0x1a7420880e70406) (w 0x118c230843506ea 0x3c442e8383083a 0x3cc05181ef0362 0x71c03280630a7e))) (q (q (w 0x1240b3867d00d2 0x540bc805d038a 0x118434e87d281e3 0x1fcc42e8383083a) (w 0x1a429f80f301e2 0x1740e2867d02ce 0x12600a81790092 0x17602484750bd5)) (q (w 0x1a421882610c35 0x2e40e2867d02ce 0x12402e81790c8a 0x14ac1c34015802a) (w 0x20c2024c3a906b2 0x17ac27885f108a6 0xe1c1ac880a80bb 0x1a62f580230826)))) (q (q (q (w 0xe741ea82e909f9 0x8c1bc850d0786 0x15a40a284af0a42 0xe1c1ac80690ad6) (w 0x17ac0a680230826 0x44a02ec80900ba 0x1742f840698006 0x2e6211856e80bb)) (q (w 0x7dc10781d70c15 0xca4300823d09b2 0x17419d8627066e 0x3c602e863f0ac2) (w 0x17430081d71089 0xb5c0e7413d8ac2 0x74423541458d32 0x153410a81450582))) (q (q (w 0x3c409e85610c02 0x172078c05d03de 0x3c6078813d88ea 0x211a0a2c5250789) (w 0x6020b3c77f0e0e 0x1084156805f03a6 0x16cc35b83370052 0xfbc00a80f3086e)) (q (w 0x3c412f813d02ce 0x5f40c0416980ba 0xab42a1805f0706 0x1adc19b80290842) (w 0x97c00a84370b66 0x3cc02e813d01e2 0x1740b383ef02d2 0x59e2ad805c80bf)))))) (q (q (q (q (q (w 0xfb4235843d0c1d 0x15c2bf416980ba 0xfec055821d10a2 0x15e078805d03de) (w 0x16ac2bd81950979 0x7bc02b85ad0b62 0x150c17883d500ba 0x5a418a832908be)) (q (w 0x59c09e805d07da 0x159202bc05f0ade 0x12bc290856b0cf6 0x97c40487d3028e) (w 0x15c0a683d501e2 0x1a6421e82ae80af 0xfb407980570d6e 0x3c412f805d07de))) (q (q (w 0xb1202bc05f027a 0x4f402b805d051a 0x102410a862680bf 0x4f402b805f08da) (w 0x15e02e861900ba 0x189c35483b50821 0x55c09e833708ca 0x2c202fc05d00ae)) (q (w 0x512058c37501aa 0x2c413b856b0c96 0x4f4078880900a2 0x119c1ea81c70362) (w 0x1002058c05d00be 0x17020a2c4b5093e 0x52c32b80fd0122 0x1ccc2af80d5028a)))) (q (q (q (w 0x1da422a83fb1012 0x71c058846100a2 0x4f402e805f00ae 0x2c4230852d01e2) (w 0x3442ae405f80ba 0x17c0e8833c8123 0x200a02fc05d027a 0x2c60ab81d90232)) (q (w 0x1b142b7880d035d 0x187423582bb086a 0x84c2448499066e 0x3540ab825f0122) (w 0x17c05880e501ce 0x174078813d00ae 0xd6c2b740579012 0x17e02b853280bb))) (q (q (w 0xe62048c6610351 0x51c07a814d001a 0x202c0a5400d8296 0x172404640b19012) (w 0x15c25540d18fa6 0x159429c849881e3 0x2254066880d0946 0x11b435f86970a0a)) (q (w 0x158c106856f0ef2 0x3c417982df089e 0xe6c34d8560819b 0x3d431584ed0162) (w 0x5840d484c90996 0x2c6404856f070e 0x46631d843104c1 0x1f4c05883ff028d))))) (q (q (q (q (w 0x6a4265862b00ae 0x2c6404856f02c2 0x6c405881d10b91 0x3340e281c10232) (w 0x17c078856b002a 0xdca00ac057011a 0x5140064057838e 0xe1433a844d023e)) (q (w 0x1bcc23383d101e6 0x7140e081cd079a 0xb7c34b85d707ce 0x3441b686ad03ca) (w 0x22543bd85c90c86 0x3600a808d00ae 0x7fc1a683e30fb9 0xe1417481ef0d52))) (q (q (w 0xce420987e50cbe 0x7bc01180331062 0x1a7a006c015001a 0xc541cb40238df2) (w 0x159424c82990a72 0x157c011842f013e 0x39406a8563089e 0x543e7856f0aba)) (q (w 0x23416f800d05d2 0x1afa011c00d00f2 0xe143c487550d46 0x23400a81d1041a) (w 0xce011800d00f2 0xa6424684fb0ead 0xb7c2b287d30ac6 0x8342b780e5101a)))) (q (q (q (w 0x35403c808d03a2 0x1a7a019c00d0066 0x8341c280330db2 0x8c04681d105d2) (w 0x360068079002a 0xd1429940238be2 0xce00681c1002a 0x8c00a80dd02fd)) (q (w 0xce011803302b2 0x1f7202fc72b0add 0x3429940798702 0x5540e28344811b) (w 0xcc00a808d01e6 0x14ca019c00d0be2 0x54019802310e2 0x53c33040b1801a))) (q (q (w 0xbd426e843e819b 0xcc01180b1011a 0x13da006c015001a 0x39c1f086ff0c4e) (w 0x5600a8533001a 0x17c2011c0e7112d 0x3600682f3002a 0x5600685010956)) (q (w 0x17d2019c0290de5 0xd7a006c00d002a 0xcec26c4015816a 0x340288014811b) (w 0x5840a18588802b 0x10ca058c00d06c6 0xa942b740b58702 0x3760b1856e81a3)))))))) (q (q (q (q (q (q (q (w 0x15ba078c41d0add 0xe042b741198842 0x5162098440827b 0x112a0acc413070d) (w 0x342234163801a 0x5a6151856e82cf 0x15ba0bbc2ab0add 0x3420141798552)) (q (w 0x5f6006845c82f7 0x93a0bfc00d08b1 0x3417e4181801a 0x68e20984d48337) (w 0xe120d7c6890add 0x342a541c18826 0x736359856e8397 0x15ba0e7c00d0685))) (q (q (w 0x3428341d18e0a 0x75e391856e83a7 0x15ba0f0c2a10add 0x3407c41e38bce) (w 0x7ae006834681f3 0x35a0f7c00d0691 0x341a540d7801a 0x7fe006835e83ef)) (q (w 0x15ba100c00d06c9 0xcc42b742038e4a 0x84e2098674841b 0x15ba10ac5f90add) (w 0x1e5c2b7421d8f2a 0x8d63d5856e843f 0xd9a127c5530add 0x14f42b74261801a)))) (q (q (q (w 0x9c63e5856e84cb 0x15ba13fc00d06d1 0x153c2b742858c76 0xa36343856e850f) (w 0x15ba14cc00d06d5 0x1e942b742a18f4e 0xa9600683c08547 0x15ba154c00d0891)) (q (w 0x3422b42ab8f9e 0xaee006845a855f 0x1f52160c00d08dd 0x3423942c5801a) (w 0xbae006848e85d3 0x12a2176c4130929 0x3426342f5801a 0xca600684e885fb))) (q (q (w 0x15ba158c4130561 0xa42b743319156 0xcde00684b28053 0x7a219dc89b0add) (w 0x341b141e98826 0xd0e3ef856e867f 0xc621a3c00d078d 0x342ac4319801a)) (q (w 0xd2e006836e8693 0x1db21a6c00d0a15 0x3420b43598826 0xd7e006867e86b7) (w 0xd521b1c00d0935 0xd042b74355801a 0xd963f4856e8683 0x15ba1b3c00d0d1d))))) (q (q (q (q (w 0x36c2b743698ce2 0xdae353856e81b7 0xbe2059c0b30add 0x15ba17cc00d0826) (w 0x34120436d8d9a 0xd4600683508483 0x13aa1b0c00d06c1 0x1e42b7400d801a)) (q (w 0xce019856e80f3 0x6b205ac0b50add 0x29418e81bb054a 0x16f44168592814b) (w 0x6ee07380a0835b 0xd8a152c04b0cb5 0xadc109431d82c2 0x13d406b42138616))) (q (q (w 0x56c08c42b786ae 0x16ec07287f88617 0xdbe3c4850486af 0x211a1b8c04b0581) (w 0x7160e283ef02aa 0x16c21b9c2990acd 0x2c41a541ad835a 0x3dc0a8814886f3)) (q (w 0xe0606488290906 0x5bc0de812d028d 0x4843574385834a 0x134c1c281a90552) (w 0x3f407d84850a2a 0x63405480c7014e 0x12dc0b08379039e 0x14ec0f784910986)))) (q (q (q (w 0x1f1c20a438581ae 0x14540b781730f82 0x48409284850702 0x3141b182eb067e) (w 0x14ec1c2808100fa 0x7bc06b84b70986 0x18c15140c582c2 0x18e11a841f0662)) (q (w 0x26a0b9c4250615 0x13d4164401d803a 0xa5c03a856301ae 0x18f40ff423585a2) (w 0xcc619586c28617 0x8021c2c49f03fd 0x44a09dc13b013a 0x38405e4387827a))) (q (q (w 0xa4e02582928727 0x15b42b583610ae5 0xc0e1818564872f 0x98215cc3070571) (w 0xb6c2fd430784ee 0x2ac1a542d385a6 0xea60b0818c8737 0x35c245856901fa)) (q (w 0xbbc311836b076b 0x8ac07080bb0726 0xdc169422b808a 0x25417385e90456) (w 0x2240478075046a 0x1a9408c422b8006 0xa401881c70cfa 0x71c0e183f2846b)))))) (q (q (q (q (q (w 0x16f212ec03104ba 0xd740c083d707d2 0xf4c12e83150e42 0x7040ff85030c2e) (w 0x1dba12ec4870522 0xf412b85cf02b2 0xc40d882ea8523 0x11411a825d0522)) (q (w 0xf4057803f013a 0xb6c17082e701c2 0x16a2018c5e905ca 0x127c30b818101a6) (w 0xb8424387d303fe 0x3843248393062a 0x25401885e9008a 0x23c03a801705a2))) (q (q (w 0xc611580030112 0x12dc13487fd0291 0xf60ff81ef09de 0xd2a01fc7d30695) (w 0xf8c2f4409580ea 0x7640e386c90816 0x34e070819d02ae 0xf4408f83370ad1)) (q (w 0xa1a11ac3e3045e 0x1f4c11a8383076a 0xb9c06983ad0bd2 0x55c0b281d9038e) (w 0x34e07080ef033a 0x30c0d180af0051 0xeec02281130176 0x5c17385e905ca)))) (q (q (q (w 0x5e0388003080e 0x17a415f80450185 0x3cc00b82e500e2 0x1c6c07086b102aa) (w 0x2743e98094802f 0x24c30a80430176 0xc4069871b002e 0x23c04480e10456)) (q (w 0x45a00bc0750006 0x5541f840318e76 0x1ee03d82a68087 0x19e2044c2cf0409) (w 0x22a2024c3950092 0x23e11881f90e9e 0x1af2049c13d0635 0xb5c2fd406180c2))) (q (q (w 0x14150409583f2 0x1fbc08040d3827a 0x79410a828b0e6a 0xab404a802906ca) (w 0x4c0f180d3043e 0x93a002c005027a 0x4f400280d3889a 0x36a002c38703c6)) (q (w 0x36a080c13d0fa2 0xb3c3f6411787ce 0x68e0fa875082ab 0x68c02f870f08d9) (w 0x45c0e882030082 0xa3202fc101000a 0x3c40eb82df089a 0x17c002813d02aa))))) (q (q (q (q (w 0x68c11c81df01e3 0x8741018005027a 0x3bc00c4117827a 0x3c20aac165027a) (w 0x44400c40f1843e 0x1ca410782650d02 0x17c002813d03be 0x87c08081170796)) (q (w 0x94c3aa86a2800b 0x14078813d03ca 0x7c2002c21f022e 0x16c164402d805a) (w 0x7e40e9856280b7 0x4f4143405f83ce 0x4f436c80da81e3 0xf8c02180788203))) (q (q (w 0x4f410a83e30a36 0x78c16a80d101a6 0xd9410f80db111a 0x10e09e81fd0026) (w 0x1f740ef81330fd5 0xf9c10182290066 0xce09e810101b6 0x4f40bc821d03ad)) (q (w 0x5941d9815480f3 0xa1c077876a81a7 0x4f406d81df01a6 0x36c1f1804300f2) (w 0x1e400480410406 0x4f406d87d10086 0x44c16782a08083 0x1e609e8043000e)))) (q (q (q (w 0x37407f80ed0bdd 0x5e41b680b90686 0x10c02080790012 0xcc09e80db0fa2) (w 0x120413d871e8067 0x13bc040826704d6 0xe2a020c1ff0336 0x6c40d440438656)) (q (w 0x38c40e86c280f3 0x376329834a81a7 0x38e0f58173039d 0x20c200bc007002d) (w 0x36418c40ff8672 0x44e1ac86d08223 0x18b208bc1a5028d 0x844137413383ea))) (q (q (w 0x5ce025855482ab 0x18b20d1c0030409 0x68c43386590422 0xdbc15e879c8347) (w 0xcc4195830d017a 0x3543de802f0466 0xc9c17841a58346 0x6940e8c8950716)) (q (w 0x188409941a38346 0x4ce11983110d1a 0x219c32c81f502a9 0x4ce11981a30266) (w 0x18bc3db823702b1 0xe5a0aac2330006 0xc6c188833303e6 0x30419781550382))))))) (q (q (q (q (q (q (w 0x1ef401785cd10ce 0x8cc09981af01aa 0xc9c1788894805f 0x1c341ba40c18656) (w 0x4cc01780c1061a 0x66a017c23301aa 0xbc02585630106 0x1a3431086930f7a)) (q (w 0xdca060c233095a 0xc4418a826f04ee 0x22401780c10466 0x8cc00183110c5e) (w 0x30640581728113 0xc3431781ef096e 0x1ef411980890d0a 0x155c0f382cc8113))) (q (q (w 0x158c01787bd0096 0xc4c18882970112 0x1a4419d402f8466 0x133c3f883f90382) (w 0x22601780370466 0x15ac405827f0ad1 0x9d423f81e700c6 0xbc01b82330006)) (q (w 0x219a001c0890706 0x2bc0e8802f015e 0x2741af4089805e 0x8cc001868b0ac6) (w 0xe044802f006e 0xc3a017c2630595 0xe41f2403781a2 0x6aa01cc28307c6)))) (q (q (q (w 0xa82015c1a90056 0x9f41204089827a 0x5563e9819a8267 0x9e413382430531) (w 0xe020b9c1ff09de 0xcfc25b81b5024a 0x3141bc81ef05d6 0x68c0dc82ea8347)) (q (w 0x188c10c40c5818a 0xb7c15f875d02ae 0xa2439a857505ba 0x484092866082af) (w 0x7bc24881ab05d2 0x6609e80188347 0xb20d2c6310b99 0x99c23b83a501f6))) (q (q (w 0x6240c5805904d2 0x1dc1a585610ada 0x7fc277819505ea 0x1f4c16381ef0986) (w 0x1cd416f82770ae2 0x17341ab81a506ea 0xb606a855d112a 0xb200bc0170011)) (q (w 0x20a41a5405985c2 0x40e1db81028313 0x6962dc80d90b21 0x3ec24183210311) (w 0x524092812101ee 0x6260f784b7028e 0x21400b416b82d6 0xb4c3c78668802f))))) (q (q (q (q (w 0x3bc038804b0fa6 0x7640a6816b0332 0x66402c8867037e 0x3ca038c0d5005a) (w 0x760438615003a 0x16443380170059 0x2164128866802f 0x67404d811503b1)) (q (w 0x11e02385e881df 0x216400b80ef01e6 0xb406a80bf0186 0x5ae038805910ce) (w 0x96c20883d1072d 0x4620ccc03504aa 0x274033806505d6 0x17a435d8199017a))) (q (q (w 0x1c6c094811505ce 0x46c0e381b1000e 0x219c0b581c3003a 0x354016807100b2) (w 0x1594175849c800f 0x2740fb85670ae6 0x242f48045017a 0x740e381b1000e)) (q (w 0x164433816b0386 0x1e06a802d00e2 0x5c00380850135 0x3540b581c3003a) (w 0x1c402c8867005a 0x1160568866800f 0x1141c980350ea5 0x214334809b003e)))) (q (q (q (w 0x3540e1801d002e 0x1c402c8867005a 0x11c00e401f800e 0x7c05f80c3008a) (w 0x219c01680d5000e 0xcca003c07100b2 0x164433802d05ca 0x6042df401f800e)) (q (w 0xc5401484870df6 0x178c1e880c0806b 0x12dc01a82950c5e 0x3e40f785090a92) (w 0x1d7412b82510ae2 0x45410b81b105ce 0x84390819d01de 0xb406a811b05ca))) (q (q (w 0x7c003805910ce 0x1b540294021802e 0x1d743488035852a 0x17a412c80bb05ca) (w 0x26c0428867000e 0xb402c80170042 0xd4c2df404581aa 0x7ac18082ed03d2)) (q (w 0xc5420880450052 0x1c84348818f003e 0x6842b8825705ca 0x26c43380070bd2) (w 0x16406a80170042 0x10343394045805a 0x26c0d0819d008a 0x842f482570d22)))))) (q (q (q (q (q (w 0x1c016801701aa 0x16d43118028808b 0x2dc2dc8477018a 0x1d74348818f003e) (w 0x2740d0857105ca 0x1c2f482590176 0x114383808510ce 0x5c010809b033a)) (q (w 0x164038802d01aa 0xc041a985a2808f 0x11c2b680350052 0x96405d80450e0e) (w 0x1a443ae85710e42 0x68404282e50bd2 0x8404d818f033a 0x219c01680d5002e))) (q (q (w 0x1c18a807100b2 0x216405d4021803e 0x740e1801f026e 0x16443380d500e2) (w 0xa201ac02d0042 0x14442f440458602 0x11c0c78044808f 0xb943908573003e)) (q (w 0x7640d08571000e 0x8400e81c3006a 0xb406a886700e2 0x2640ec400780b2) (w 0x4640688848803b 0x1c03781650ace 0x1c402c8867005a 0x9dc0c0401f88aa)))) (q (q (q (w 0x6c400e4021881a 0x152401083d502fa 0x35429f80f90a12 0x76038802d000e) (w 0x7ac213801f0ace 0x1c03984550886 0x111402c8867005a 0x7c00e402180e2)) (q (w 0x1c0398443084e 0x1c422a8445005a 0x59a00ec05910ce 0x740bf83d50e16) (w 0x6c407c85410a92 0x14fc010818f03b2 0x1642b380d500e2 0x71431c81d8803b))) (q (q (w 0x14fc43380d5038e 0x741738570803f 0xb4038801f0ae6 0xb9c016401d80b2) (w 0xb40438016803f 0x864248302802f 0xd621681b502e9 0x15440c82290271)) (q (w 0x52407a801b0732 0x53408781ef096e 0x121c3e9803c8037 0x6c0f381fd03f6) (w 0x25c2f4801700e6 0x7c00e82e5077a 0x70c06a81d9029a 0x219c038800701e6))))) (q (q (q (q (w 0x4e200dc02d00b2 0x2422a8397045e 0x3cc0e181d90036 0x1c037807101aa) (w 0xb42f4801d10ce 0x2c408c401b80b2 0x1f4c3e180c9018e 0x64401a403d8096)) (q (w 0x52406b8189107a 0xd60f784b7028e 0xf62b8814d007a 0xedc0b3842701e1) (w 0x15a2022c455073a 0x59c1c684270066 0x18240ee817c808f 0xddc02383a507fa))) (q (q (w 0x3d40a5811f079e 0x12dc28c8045023a 0x53c1cb85410a92 0x15b407c81ef01ae) (w 0x6c408280ed002e 0x59401e803503b2 0x1154039844300de 0x7c2b8809700e2)) (q (w 0x164433800700d6 0x7406a802d0036 0x40a01ac0590ace 0x12c3e9878f111a) (w 0x1ac0b2803d006a 0x110c00b801d00de 0x11544338073003e 0xb404b805900e2)))) (q (q (q (w 0x1c04c801b000e 0x1d242f44017805a 0x121c0bd401b81a2 0x7642b4814d0c46) (w 0x26434b83af049a 0x3e429883d50bd2 0x15c4236846b084a 0x15b406a8007003e)) (q (w 0x15cc43381c7003a 0x1e0168059002e 0x15cc003861f0e41 0xb402c8867002e) (w 0x5e14b835a800f 0x7fc0cd84f9005d 0x91402d401d84c2 0x13e4103800b004a))) (q (q (w 0xd34100819b0396 0xadc17c85a903fe 0x7e26b85848017 0xea2016c0ab0b51) (w 0xd842d6402f8106 0xf60558014806b 0x1d404180330ac5 0x116125823c8067)) (q (w 0x52023c1e70595 0x542b04055813a 0x4d415c81d680b3 0x22202dc13d064a) (w 0x4f40e6816906d2 0x19e14b875680cb 0xda035c3350e71 0x72c1008315013a)))))))))) (q (q (q (q (q (w 0x1be1518562806f 0x1c6100809d0691 0x69c0c640738106 0xb5403a8036810b) (w 0x158a043c1f901a2 0x8ea039c08700e6 0xdd43fb8213015e 0x2cc44c40898656)) (q (w 0x1fec457833a812f 0x48c1ed83c28133 0x48c09783c28137 0x2c605087fe815f) (w 0x1ba05dc2e10ac5 0x1d92037c0750106 0x1d8a05ec38303c2 0x16f205ec0bd0072))) (q (q (w 0x36a05fc5d10266 0xc605a813d0062 0x2d62bb82e70ac5 0xd12060c1350621) (w 0x229c337887d0262 0xa841b4830e8187 0x158c041830a818b 0xb84050830a8193)) (q (w 0x2c2078c0c901df 0x35c24582e10b16 0x158c04181548163 0x162058c0b101e7) (w 0x3443fd830f013a 0x209a058c0f10162 0x40e10082fd013a 0x3c405885630106)))) (q (q (q (w 0x166c05285868163 0x3cc16f80b0814b 0x194400f857c8163 0xb142ca401f85ce) (w 0x127c43940f18652 0xc7c3f340f383fe 0x168c0e3846d07aa 0x4441aa84d70b0e)) (q (w 0x3cc2ca85970b36 0xcc01480b10712 0x3c40fb852100fa 0x16a400e85948053) (w 0xa42b180830652 0xb9c328401d8162 0xb9c2bb4029807a 0x1dc2b1802901e7))) (q (q (w 0x10a2014c30b0106 0x135c0de80e9063a 0xf42d085970222 0x9c414848509a2) (w 0xd5419f82eb0256 0x35c29d83890156 0x1594040807d02c2 0xa400e80b101e2)) (q (w 0x9e0588566803b 0x3dc096849302a5 0x89415486650c0e 0x2a427384b90082) (w 0x540b987910642 0x5840f784b700a2 0x1f404182ff0712 0xb1400e80270102))))) (w 0x10541d3837a804f 0x168c0f48351055e 0xa606b853b02c2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,14698537099),(2,1058472921126355058),(3,1761313),(5,67707889642668919162667030),(6,10469244950),(7,118211594018951),(9,127008760782983),(10,5301862426),(11,116006262300722),(12,1058473471284412530),(13,1067473522639708274),(14,127008224428064),(15,623997043697225917155577626647),(16,1558384024165818450),(17,132506252443801),(19,1040444771338412064),(20,623996740801224293963800920070),(21,172627352502283),(22,123159932829723),(23,170432020537382),(24,1121528814138876018),(25,129208119345175),(26,1053962167961657434),(27,8080642240883340869654),(28,132506923425997),(31,13824638998),(33,1013430326574424217),(34,8634071641874446803142),(35,188029843726358),(36,9298280541963820024039),(42,10402521120),(43,139103321718941),(44,13824688154),(45,343045836792535510081774765780566616981618),(46,70730462468694406227099762),(47,15503843527),(48,8080619772916675043462),(49,124259512541298),(50,1058472920723660914),(51,22952960087),(52,127008761233547),(53,1139531112785330251),(54,927827295346475041),(55,120406858940439),(56,986341650546819094),(57,8523382164179311665184),(60,172636009545770),(61,1396182410777116697),(63,170430141087763),(66,1396139526535208982),(67,69823546725036846612226080),(68,579423948543549079409344618611),(69,12322934001327489499150),(70,76473192207307015183794383),(71,8892389116448727556303),(72,94902890647218711393550342),(73,1058472920723611762),(74,1040455223410811022),(75,76473192180282117944770674),(76,1013430327111704690),(77,1630371791766306861),(80,1245207),(81,1139534415481421978),(82,7708172398804131088052365501882446),(86,120407060603014),(87,1630361895557275693),(88,15101181984),(89,9335106467318923386994),(90,1121509562684915736),(92,124258908258418),(93,15100747862),(94,626472622171585117411285262450),(95,5030631860632397765816286213046286),(96,76171182131347190535766170),(97,139104396075234),(98,71032915316055994590183538),(100,14631485472),(102,4169193871180073877510),(103,157232310468622),(104,120410953375858),(105,123708950945945),(107,420),(109,129208120082546),(110,1080977167782985750),(111,8855419053355559501905),(113,945822449852153878),(117,222104838832168),(119,123709689618464),(120,119860592115734),(121,1121514518540304408),(124,413),(127,1121528813467205789),(128,1139539913844940914),(129,1013430326506291222),(132,1612345298024603689),(136,6510305309),(137,69823509831548701609443443),(139,1360120625791983630),(157,544755278406032917145200099350),(158,129208120270962),(162,1117027411990839411),(170,13824688150),(171,1085491219684516000),(172,15705333875),(177,206716307046456),(180,120410819158130),(185,436892599731879950),(187,120410684416114),(188,118211661160562),(201,170432422887465),(205,2147663886),(207,16174882865),(209,32988033400838),(210,1080987066341130273),(214,104581233990652157318070354),(217,1085491219952566425),(219,1121528813467689120),(221,15100813335),(224,15436898419),(228,76472675473257231524511897),(229,6510313504),(231,3758506006),(234,8523382168583667310797),(235,76171477279255118197964914),(237,12027736546106740891654),(246,4169401053257620783118),(247,432),(251,416),(255,428),(256,2147696662),(260,891425031574052344718489354278),(261,1085494518957547689),(262,1139547609620996210),(275,15200626076826045120544),(283,1058466873409249419),(291,183623811194950),(304,6510215200),(306,76171182131349938308202610),(312,9335038901779036323954),(320,8523382168583599734931),(322,1139547610090455154),(329,644065330356371478),(335,1139531116678127770),(337,986406526230118514),(338,113812741693455),(341,1139547610694869106),(344,8043748803866770071667),(349,3221569574),(352,6912606222),(354,5301862422),(357,188022327394326),(373,7718010906),(376,15101165721),(378,8121024568),(379,136354475983053),(382,113260166905878),(386,157232310493206),(387,14026547232),(389,14629994518),(395,9298140911124588765262),(397,129207784661199),(398,7718395930),(400,26105569286),(401,9298086840441269624910),(404,6107168790),(406,9298244509318174744777),(411,6912557070),(413,990912328974811250),(414,1139543211977171104),(415,7717863450),(416,1139527816330846322),(419,58830449360938),(420,8080367511959551344662),(421,1745010702),(426,6107168782),(427,123709488226461),(429,63779392602162),(430,104581381609640746623664220),(432,8389533803),(433,7181058074),(435,7181139994),(439,136904298848413),(440,9597411376),(444,7717732374),(447,4206335084793312657414),(450,287),(459,16913400042),(461,6107086862),(464,123709756670109),(465,157236001505294),(472,129206643695786),(476,131957033582760),(484,614091105937186065124056195272),(495,1085494517682487497),(501,1058470171004977307),(514,157236269940750),(532,8195009592078595304595239553302568),(540,9335174025161289031864),(574,213856219643910),(576,216055242899462),(577,213308745809960),(578,222652312666118),(581,3449143),(584,3547451),(587,1747430194349965352),(591,3514655),(593,1288149350664634390),(594,157244792766486),(603,3547439),(605,157236001505306),(608,129207314800844),(609,3547447),(619,68725987041312),(621,1058466873409683661),(624,8892389113150192607367),(631,3514703),(636,3514711),(641,3514715),(647,166041959661582),(652,3449191),(655,132505983885488),(656,3416427),(657,157235464585238),(660,132506251927705),(666,131956025983003),(669,3449203),(674,8486515704233438339277),(678,139103322103961),(682,166041959579662),(698,1085491219214500000),(700,121509995208846),(709,16644243513),(719,9866174598),(722,119861129461783),(748,1067469673812541582),(751,31736405927919789812039686),(752,8523364152535823220878),(756,14430077081),(758,126458467762203),(763,1058466873409683663),(767,166033168400426),(768,1139543211977072800),(769,199026839216202),(773,72846340956976084891861126),(776,1040449725315334286),(777,1013430877135569050),(782,3416379),(785,1040449725382910154),(786,170430141235250),(787,139103322218696),(788,1139531116141191322),(795,3416445),(800,3416411),(803,68009899709672679297040544),(806,126454307012635),(808,119856968712215),(811,126458467663911),(816,229707772936142854),(817,1918659564040838266886),(818,166033436753934),(819,1008889887535661113),(821,11544125583),(848,166033437286448),(853,136353804820632),(854,123709823721632),(858,1058466322915647686),(860,118211594494102),(872,1040449725517127830),(873,12765709902292852490266),(875,32039412254177976394006534),(877,1139539913509298381),(879,129207784521866),(886,1035945575999725770),(895,15101141145),(900,123709354016928),(905,4206317070394803175430),(910,1058466322848104590),(915,1085496717980950733),(916,127008761258150),(919,118207768879242),(920,139104060407965),(921,1085491220020101280),(922,1085491220020125856),(923,9298244509318174605513),(926,172630506700850),(927,16711868620),(928,1612416766616059942),(929,1630433370859986986),(932,130306826453197),(934,986402131404865678),(937,986399382491603098),(939,22951944274),(943,127006881923177),(953,5030617005654120920731282910216344),(966,968387732626915470),(967,968387729405624455),(968,27447746566),(975,1121519466946756632),(982,747734221765796387574675292166),(984,127007486189734),(986,1612398074918617126),(991,103365905481785),(992,170432020283430),(994,1044962121573064870),(996,234210822807764998),(1001,1687567),(1003,74961702814824861019668632),(1004,113260167282715),(1005,131951865233435),(1011,199018853261410),(1016,1058466322915647630),(1017,132506252353551),(1019,1013430323420307610),(1022,126457662259239),(1029,1884199),(1030,14631010331),(1035,4549855657513092737182362124116101405744381958),(1040,1139539912234213546),(1043,123709756252314),(1044,26105536522),(1051,234211372563652614),(1052,11438341440277997469723),(1055,27179237391),(1071,57495520299320238845096499909224529946),(1075,15033663521),(1082,136354072559643),(1088,138553095847963),(1089,1785883),(1092,119860592492571),(1098,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc74090883f0851 0x7fc24f833f019e 0x35c24581930a76 0x7240a2403d82c2) (w 0x71c070833508d6 0xf404e87d9053e 0x1dc2b185770052 0xe24041807d0102)) (q (w 0x55401385a1003a 0x7402a82a28053 0x1d404185630052 0x11b40d88366807b) (w 0x72c00d83150646 0x165c2cd8577015a 0xb5404e81fd007a 0x1dc2b180d10546))) (q (q (w 0x2c403a80330106 0xb1400dc01d0052 0x1c401b8562807b 0xa400d803d0b2e) (w 0x2d200dc01d0162 0x554014c08300ee 0x9e00d8027006f 0x1242be81ed0b01)) (q (w 0xb543a482e703ce 0x158c068820d0e7e 0x1d4019808300ee 0x6c00e80510162) (w 0xdc028819b004e 0xac42cf401b8036 0x20c2b186110226 0x19aa00ec01b00ea)))) (q (q (q (w 0x13041de83b101da 0x1f143d8808f0d6a 0x24009801102b2 0x184400e80030502) (w 0x1d4041856303f2 0xc1c01640118036 0x760fc809504e6 0x159a013c0110615)) (q (w 0xde0cd804b012a 0xf60cd82a504c1 0xde00d81f9006e 0xe5a01ec05f0079) (w 0x9cc14b82890146 0x1c742b3805f0eae 0x80427c804b013a 0x158c00d81ff0336))) (q (q (w 0x9e0088027006e 0x4401bc03d0035 0x10143284011804e 0x158c30882e70096) (w 0x2a013c0750106 0x12c00e856306de 0x9c0cd82010946 0x440ff849f0036)) (q (w 0x1e7c18381d48017 0x1dc2b182df0e7e 0x2c008801b0106 0x9e16c85e08017) (w 0x44005836f0019 0xf42b340118036 0x2e00d800b0022 0x159c00580730035))))) (q (q (q (q (w 0xa2405983968023 0x27438e805f04e6 0x6c1d184bb0096 0x441c2800b0ac6) (w 0x1cbc33380e28023 0x26400180870b7a 0x2c06886d100ea 0xda008c0110036)) (q (w 0x1d7c17a40378106 0x1ec0ca805f01ea 0x122c40680d30af6 0xdc2d480d70402) (w 0x4400d83290b62 0x4a01bc5630106 0x86c01d80090c06 0x1b442b5862302f2))) (q (q (w 0x1d401982770c22 0x7dc01e82610a42 0x6c01b80098016 0xb841aa85a88027) (w 0x1dc308855d0096 0x12c00e403380ea 0x4c019819b0402 0x4600d8011006e)) (q (w 0x4e0938713068d 0x1c7410d80a70ad6 0x94027809d0e9a 0x20c0cd82010096) (w 0x76005801b0712 0x9c368800f00c1 0xb8c39f80d105ce 0x2c00d801d0ac6)))) (q (q (q (w 0x24005c0c90022 0x2c16f85670036 0x39c0d940098022 0xeac10580188017) (w 0x4f4032872703ca 0x4617b80da801f 0xa2429480e50ee5 0x190430e80a48033)) (q (w 0x1e40ec401b8c6e 0xa3a00ec14d027e 0x205a012c3750d5a 0x6a405387910242) (w 0x584175873d0056 0x7bc24880d70a76 0x31c08b402781f6 0xbc00e802706f2))) (q (q (w 0x122c25b8491031e 0x35406b81ef039e 0x58400385630106 0x9e0048389003b) (w 0x24419084970c49 0x41c0a780fb0cc2 0x31c05481470cca 0x124425b80d70916)) (q (w 0x49c003856303de 0xe5c03580128057 0x29c2aa80fb0ad6 0x12dc04e80c70152) (w 0x4a019c86703de 0xd040af85d90436 0xd8c19a81c708da 0x13c026856b072e)))))) (q (q (q (q (q (w 0x219c019834b0096 0x158c04183890126 0xce0138009000e 0x2ac29a80351101) (w 0x86c02f8274806b 0xe241b1815f0026 0xd2c026804f0096 0x63c31240378106)) (q (w 0x53c07d81d90cc2 0x19940e3814d02a2 0x2a429a80350a1e 0x35c24580d5018e) (w 0x1c2b181ef096e 0x15ac01b80358ad6 0x9c01980070ac6 0x99201dc00910ce))) (q (q (w 0xa6c10d86d7047e 0x158c2b980210da6 0x36a010c3bf000e 0x15942b380210db6) (w 0x140c1a5804f009a 0x1c2b1808303fe 0x9c09e800904be 0x86019803b1106)) (q (w 0x4c10d80670625 0x2a4053866501f6 0x13e42b5809d018e 0x158c0f784b703fe) (w 0xd842d14033800e 0x20c01980dd0a46 0x158c0ff849f0ad6 0xac0d24033800e)))) (q (q (q (w 0x4c10d8311066a 0x2a4053866501f6 0x7bc25b809d018e 0xe24019803f0077) (w 0x15ac01080270106 0xce00480070ac6 0xfc01ac0351019 0x1c2b180830066)) (q (w 0x52a019c0210012 0x1ca407a818d034e 0x31c060822d03ca 0x35c2458083013a) (w 0x1c2b181ef096e 0x158c09e8083007e 0xaac008403d800e 0x240328007007a))) (q (q (w 0xf601380330042 0x86c0f380690dbd 0xb406f808b048e 0x31c05585351112) (w 0x20c0ff84ef007e 0x8400480070ac6 0xf40138033027a 0x5a428f834e8043)) (q (w 0xf7c18983110ea6 0x53407d80130436 0x2a4053850f0cca 0x15ac1c4809d018e) (w 0x9d2016c1ef096e 0x57c009821b008e 0xd8c025804f009a 0x7fc27c80830696))))) (q (q (q (q (w 0x143c0cf82708067 0x274063802d0c52 0x8401383890066 0x158c0f784b70ad6) (w 0xda016c009000e 0x1c2b1802d1106 0xb6004856b004e 0x145c0a9837d015d)) (q (w 0x3ec19087910972 0x31c2878665020e 0x14840f784b70ad6 0xe24016803f03ee) (w 0x2400385630106 0xb601083fb004e 0x1c01680310021 0x4601080270012))) (q (q (w 0xe5c059808d06e9 0x44013800901aa 0x15b4015856a8043 0x1c2b18083007e) (w 0x1b2010c0210012 0xfaa015c80d0a46 0xdd430980250492 0xbcc0eb817700b6)) (q (w 0x24c0328101027a 0xc2436f4025800a 0xcac3fb8237018a 0x9444a8005027a) (w 0x2400380d50042 0x191a010c011004e 0x1804384873700be 0x792012c0d50512)))) (q (q (q (w 0x2c19686ab00ba 0x1652016c33d036e 0x20341ae85230036 0x8c29483150c4e) (w 0x127c0fb80830dfe 0xb42b181ff0a06 0x9c0088021004a 0x6e00480d5000e)) (q (w 0x1f5c3f9839b0ac9 0x3fc00385630106 0x15c196402381aa 0xb400d802b0046) (w 0x35401281ff093e 0x2400385630106 0x260088021004e 0x84004800f0009))) (q (q (w 0x1cc2002c011004e 0x202c41c4009866a 0x122c0938161063a 0x140f784b701ae) (w 0xba008c56b001f 0x1c2b1801d01fa 0x761b085c68037 0x5440a786610319)) (q (w 0x2a400e86a101fa 0x841a485b88043 0x12dc06b848b0ad6 0x12ec04e808303de) (w 0x7fc24f83a3009e 0x243a183108043 0x5440664009866a 0x3f40c687db0047))))))) (q (q (q (q (q (q (w 0x84004858d0d42 0xc1404e80a9009e 0x49c04184bb0746 0x4403185630ad6) (w 0x35c24581ff093e 0x7dc29081ef096e 0x170a010c0050706 0x49c19b801d803a)) (q (w 0x5343df818a804b 0x74013c6a101fa 0x9406383670362 0x7bc25b80d70916) (w 0xcdc01d401d81aa 0x882012c127018e 0x137c00982cb03b6 0x4240802709ca))) (q (q (w 0x13c026815f0362 0x148c1a5836306ce 0x354041801d004a 0x13e424584b70042) (w 0x7fc06b81ef093e 0xe0c17f80630ac6 0x4e008856b000a 0x8629a83611101)) (q (w 0x9609380230575 0x16e42e984d70b5d 0x2040c2804d004a 0x841008363019e) (w 0x8a010c1ff093e 0x3f419b8839009e 0x17b405485350d42 0x12dc06b848b024e)))) (q (q (q (w 0x434330402583de 0x6f405b81ad02c6 0xaec2698297025a 0x13441f82850172) (w 0x56c0ae81850306 0xd9c067807d0102 0x1154012820106c6 0x150424f85030042)) (q (w 0x141c180f903fe 0x4c008856b024e 0x1f9c1ec81bc8043 0x16d42e1837d01b2) (w 0x20fc013851509a6 0x122c25b852108aa 0xd2c0ae815f0362 0x35c0f781f7003a))) (q (q (w 0xd4041836306ce 0x8406a80070ac6 0x15ac00280110026 0x105415a829c8023) (w 0x1dc00f40138832 0x16ac26b85c6803f 0x22c17385808043 0x5cc3c884e7044a)) (q (w 0x32c04080770052 0x9605481ff09de 0xae16287fd0319 0x5c42d08017017d) (w 0x48408586630322 0x3f419b82c10f82 0x145c279801306f6 0x29c0658791004a))))) (q (q (q (q (w 0xbfc29d83bf0152 0xac04185630102 0x58400881c10636 0x16400280d70916) (w 0x140e080110636 0xee421c878c802f 0x7c01481051042 0x140088445032e)) (q (w 0x960c7807700ea 0xb62d081930905 0x89c088822310bd 0x1f22017c5d10b62) (w 0x5bc012802f0326 0x1f0426284d109ca 0x50c0a0847d0002 0x1342b1811f0242))) (q (q (w 0xcfc03e80810096 0x80406784bb05d6 0x58400b8883002a 0x127c07c8011077e) (w 0x35c24581ff0a06 0x69c01185fe8003 0xac2cc859d002f 0xb14025804f0e3a)) (q (w 0x274054806f0336 0x7bc25b80d70916 0x136c2f48576804b 0x3440e583150bee) (w 0x80425d80770ac6 0x7fc24f8025002a 0x6441738874805f 0x4840a88187106e)))) (q (q (q (w 0x194419b82c1034e 0x122c06580810b4a 0x1432b85ed01ae 0x13c00b40318156) (w 0x195c018819b031a 0x2ac05485ed0a6a 0x7bc25b80d70916 0xe7c2d04017800a)) (q (w 0x16743fe80f3071a 0x5406b85190b32 0x1e3407e87b48063 0x158c1bf80310ad2) (w 0x20403b804b009a 0x33c25d807500fa 0x401780170402 0x7fc24f8011077e))) (q (q (w 0x600280d70a32 0x5e0028025002d 0xcda000c0010acd 0x15a4012c0fd010a) (w 0x122c2b18083018e 0x4017c00701ae 0x31c0124031800a 0xce00385630106)) (q (w 0xd606b848b0035 0x4b43d640378002 0xdfc08481a30cc2 0x6340c5807f02ba) (w 0x13c026856901fa 0xdc018834b0077 0x7bc2458519096e 0x1400883bf01ae)))))) (q (q (q (q (q (w 0x400385630106 0x1bc19b85aa8003 0x158a008c09d0196 0x44252806300e2) (w 0x127c09383830156 0x3e007800503fe 0xb6c0f387410c15 0x15743c6878f029a)) (q (w 0x1dc2b1804b0576 0x6142b4856100ea 0x5410084bb019e 0x127c093800f06c6) (w 0x1406b851903fe 0x72a007c0010ad6 0x5c41ad829d0566 0x1f04090810b01d6))) (q (q (w 0xdec07e83370582 0x121428b84f30026 0x58404080cb0f22 0x122c05380a90156) (w 0x195a009c0d70a76 0xae015818d0636 0x122c01580830025 0x7041df80ab01ae)) (q (w 0xc6c014401382c2 0x20c2b18015003e 0x3c0e080c30026 0xe3a00fc0050002) (w 0x1e3401081e70bbe 0x1f040b7802d0636 0x33c414804b0286 0x122c28c81250242)))) (q (q (q (w 0x35c19f82eb093e 0x540b081c103fe 0x158c040807d00ea 0x704061801f0106) (w 0x1400780130002 0x1400780130402 0x3ac0c882088027 0x122c28c81870212)) (q (w 0x69c090851d01ae 0x44414848506fe 0x2a403786570b56 0x20403e809d0156) (w 0xa401c873e8023 0x7e00a80830ac6 0xc5413b83c90675 0x34435c81cb04c2))) (q (q (w 0xc5c0e5402980c6 0x3f41c881e70f1a 0x35c28c80150042 0x7fc24f80cf0096) (w 0x5405e87d2802b 0x1341bf801f0052 0xefc0ff849f019e 0x158c040807d00ea)) (q (w 0x1400880050106 0x1f4a008c3bf07f6 0x66c2b2804b0e3a 0x4c00880ab013a) (w 0x441008001001e 0x159c00780010026 0x26a008c035001f 0x12e428b815306fa))))) (q (q (q (q (w 0x2419087910b8e 0x19342f680f701f6 0x31c01981470cca 0x35c2458127013a) (w 0x7dc29081ef096e 0x9c2b44009800a 0x12dc00483670362 0x15ac06b81ef0916)) (q (w 0x1406a800107f6 0x3c00385630106 0x1401740018022 0x12dc01d4009801e) (w 0x7bc1a5848b0a32 0x1c2b1808301ae 0x4400083bf0012 0x282000c00f000a))) (q (q (w 0x2600080830176 0x46441800f8402 0x4e00281c10636 0x2400980170401) (w 0x5608180008027 0x4e009800902a9 0xc27080530fe1 0x2c05040178512)) (q (w 0x40098017002a 0x5341b88578802b 0xa24072857506ea 0x4002880d0bda) (w 0x5c0508200802f 0x54000803905e2 0x3bc00040138026 0x20c0784017802a)))) (q (q (q (w 0x4c00a80170ac6 0x130200ac0350027 0x1eb40d140178a8a 0xdfc0b680230212) (w 0x202c03f818b031a 0x134027856d0ad2 0x14642b280ab0696 0x7bc06b84b70986)) (q (w 0x5c2b18083077e 0x40098015000e 0xa4c2b24015800a 0x1bb418a85790436) (w 0x5c00a828906ea 0x20c06a8001000a 0x5600980070ac6 0x27c01988270b19))) (q (q (w 0x43e9834b013a 0x7bc26185630106 0x4c00bc005000e 0xcc2f6401f802a) (w 0x1f4c0f7834b0986 0x20c0028015003e 0x4e00980070ac6 0x1aac17d82c30275)) (q (w 0xdbc1ab80090d5a 0x4072832b0086 0x2400640038006 0x25c1cb40038006) (w 0x40f784c30036 0x3600180d50026 0x3400080090205 0xa004c00d002e)))))))) (q (q (q (q (w 0x2c14483a1112a 0x172001c0010012 0x1cd435687330112 0x400480e50656) (w 0xbf2006c0130006 0xc004800b0142 0x3444a800d0002 0xe00080090016)) (q (w 0x130c405858b0315 0xdbc06980a103de 0x3a004c0050002 0x2e0018009101a) (w 0x22542b5854d0039 0x2c00385630106 0x4c00280010012 0x2e00180108013))) (q (q (w 0xfc3e980250bd9 0x20c006c1ef0986 0xc00580070ac6 0x802004c009000a) (w 0xfa007c0010376 0x1e00385630106 0x39407f83570031 0x1429480a1001a)) (q (w 0x2400180010026 0x15e413686ec801b 0xa240ab8375008a 0x44003800a8023) (w 0x240008013000a 0x6001800d101a 0xc006880d001d 0x101aa)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h23 h32 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u96 := (R (R (R Z3903 u8 8) u32 32) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1794 u97 97),(R Z2880 u55 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2039,Z3319,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),(R Z2297 u61 61),Z3738,(R (R (R Z965 u81 81) u87 87) u91 91)⟩,⟨Z1337,Z2525,Z3936,Z1337⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1874 u33 33),(R (R Z2961 u123 123) u125 125),(R (R Z190 u66 66) u72 72)⟩,⟨(R u29 Z624 29),Z2093,Z3467,(R u29 Z624 29)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2343,Z3803,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u96 Z1439 96),Z2655,Z4112,(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1906 34),(R Z3015 u114 114),(R u65 Z239 65)⟩,⟨Z721,(R u108 (R u98 Z2157 98) 108),Z3578,Z721⟩,⟨(R u23 Z1132 23),Z2374,Z3858,(R u23 Z1132 23)⟩,⟨(R u96 Z1539 96),Z2710,Z4153,(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z443 65),Z1962,Z3221,(R u65 Z443 65)⟩,⟨(R u96 Z815 96),(R u108 Z2256 108),Z3651,(R u96 Z815 96)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2435,(R (R Z3906 u8 8) u72 72),(R u29 (R u27 Z1248 27) 29)⟩,⟨(R u98 Z1736 98),Z2781,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z559 u79 79) u91 91),Z2045,Z3328,(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 Z972 18),Z2320,Z3758,(R u18 Z972 18)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2594,Z3951,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z207 1),Z1881,Z2969,(R u1 Z207 1)⟩,⟨(R u29 (R u15 Z632 15) 29),Z2106,Z3493,(R u29 (R u15 Z632 15) 29)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2358,Z3810,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2678,Z4124,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1932 98),(R (R Z3094 u44 44) u59 59),(R (R Z296 u66 66) u72 72)⟩,⟨(R u15 Z729 15),(R (R Z2193 u44 44) u59 59),Z3591,(R u15 Z729 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2378,Z3873,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1545,Z2732,Z4158,Z1545⟩⟩,⟨⟨(R u65 Z452 65),(R Z1983 u55 55),(R (R Z3225 u125 125) u128 128),(R u65 Z452 65)⟩,⟨(R u18 Z891 18),(R u108 Z2261 108),Z3680,(R u18 Z891 18)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2459,(R (R Z3912 u8 8) u72 72),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,⟨Z1752,Z2788,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u108 (R u98 Z1836 98) 108),(R Z2911 u128 128),(R u65 Z126 65)⟩,⟨Z565,(R Z2061 u72 72),Z3339,Z565⟩,⟨(R u82 Z997 82),(R (R Z2326 u111 111) u125 125),Z3764,(R u82 Z997 82)⟩,⟨(R u27 Z1398 27),(R (R Z2620 u55 55) u59 59),Z3957,(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z225 65),Z1892,Z2992,(R u65 Z225 65)⟩,⟨(R (R Z667 u79 79) u93 93),(R Z2115 u97 97),Z3539,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1103 82),Z2363,Z3826,(R u82 Z1103 82)⟩,⟨Z1500,Z2690,Z4131,Z1500⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u98 Z1942 98),(R u108 Z3117 108),(R u23 (R u15 Z320 15) 23)⟩,⟨(R (R u15 Z749 15) u31 31),(R u108 Z2200 108),Z3598,(R (R u15 Z749 15) u31 31)⟩,⟨(R u23 Z1189 23),(R u63 Z2385 63),Z3881,(R u23 Z1189 23)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z2750 u119 119) u125 125),Z4163,(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨Z497,(R (R Z2008 u111 111) u119 119),(R u63 Z3265 63),Z497⟩,⟨(R u82 Z910 82),(R u108 Z2267 108),Z3688,(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),Z2476,(R (R Z3916 u8 8) u72 72),(R u18 Z1303 18)⟩,⟨(R Z1770 u33 33),Z2795,(R Z1770 u33 33),(R Z1770 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),(R u65 Z130 65)⟩,⟨(R u108 Z607 108),Z2076,Z3462,(R u108 Z607 108)⟩,⟨(R u82 Z1011 82),Z2333,Z3787,(R u82 Z1011 82)⟩,⟨(R u96 Z1432 96),(R (R Z2645 u119 119) u123 123),Z4108,(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1900 u97 97),Z3003,(R u65 Z232 65)⟩,⟨Z694,(R u98 Z2148 98),Z3545,Z694⟩,⟨(R u82 Z1115 82),Z2368,Z3835,(R u82 Z1115 82)⟩,⟨(R u29 Z1509 29),(R Z2696 u114 114),Z4137,(R u29 Z1509 29)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1949 98),(R Z3199 u61 61),(R u1 Z423 1)⟩,⟨(R u15 Z781 15),(R u108 Z2252 108),Z3632,(R u15 Z781 15)⟩,⟨(R (R Z1231 u72 72) u87 87),(R u63 Z2396 63),Z3885,(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2757,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),Z2013,(R u63 Z3270 63),(R u15 Z519 15)⟩,⟨(R u27 Z926 27),(R u108 Z2271 108),Z3722,(R u27 Z926 27)⟩,⟨(R u82 Z1319 82),Z2499,Z3929,(R u82 Z1319 82)⟩,⟨Z1789,(R Z2805 u114 114),Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1795 u97 97),(R Z2883 u55 55),(R u65 Z24 65)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2040,Z3321,(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R Z2299 u61 61),Z3739,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u27 Z1344 27),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3938,(R u27 Z1344 27)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R Z1875 u33 33),(R (R Z2964 u123 123) u125 125),(R (R Z193 u66 66) u72 72)⟩,⟨(R u29 Z626 29),Z2096,Z3472,(R u29 Z626 29)⟩,⟨(R u29 Z1032 29),Z2345,Z3806,(R u29 Z1032 29)⟩,⟨(R Z1444 u91 91),Z2656,Z4113,(R Z1444 u91 91)⟩⟩,⟨⟨Z281,(R u34 Z1910 34),(R Z3017 u114 114),Z281⟩,⟨Z723,(R u108 (R u98 Z2158 98) 108),Z3579,Z723⟩,⟨(R u23 Z1141 23),Z2375,Z3861,(R u23 Z1141 23)⟩,⟨(R u96 Z1540 96),(R (R Z2722 u55 55) u61 61),Z4154,(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1965,Z3222,(R u65 Z446 65)⟩,⟨Z816,(R u108 Z2257 108),Z3661,Z816⟩,⟨Z1271,(R Z2456 u44 44),(R (R Z3907 u8 8) u72 72),Z1271⟩,⟨(R u98 Z1739 98),Z2782,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),(R u1 Z101 1)⟩,⟨(R (R Z561 u79 79) u91 91),Z2051,Z3333,(R (R Z561 u79 79) u91 91)⟩,⟨(R u18 Z981 18),(R (R Z2323 u111 111) u125 125),Z3761,(R u18 Z981 18)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3952,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z211 1),Z1882,Z2977,(R u1 Z211 1)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2109,Z3495,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u18 Z1081 18),Z2359,Z3813,(R u18 Z1081 18)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2679,Z4127,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z300,(R u98 Z1936 98),(R (R Z3096 u44 44) u59 59),Z300⟩,⟨(R u15 Z735 15),(R (R Z2195 u44 44) u59 59),Z3594,(R u15 Z735 15)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2379,Z3874,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R Z1551 u93 93),Z2736,Z4160,(R Z1551 u93 93)⟩⟩,⟨⟨Z459,(R Z1984 u55 55),(R (R Z3226 u125 125) u128 128),Z459⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u108 Z2262 108),Z3682,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1288,(R Z2460 u44 44),(R (R Z3913 u8 8) u72 72),Z1288⟩,⟨Z1763,Z2789,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1837 98),Z2912,(R u65 Z127 65)⟩,⟨Z594,(R Z2062 u72 72),Z3341,Z594⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),Z3765,(R u82 Z1000 82)⟩,⟨(R u27 Z1403 27),Z2623,Z3959,(R u27 Z1403 27)⟩⟩,⟨⟨(R u65 Z226 65),Z1893,Z2995,(R u65 Z226 65)⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z2122 34),Z3540,(R (R Z668 u79 79) u93 93)⟩,⟨(R u82 Z1107 82),Z2364,Z3829,(R u82 Z1107 82)⟩,⟨(R u29 Z1506 29),Z2691,Z4132,(R u29 Z1506 29)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R u15 Z750 15) u31 31),(R u108 Z2205 108),Z3603,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R Z1208 u8 8) u32 32),(R u63 Z2390 63),Z3882,(R (R Z1208 u8 8) u32 32)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z2752 u119 119) u125 125),Z4164,(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨Z498,(R (R Z2009 u111 111) u119 119),(R u63 Z3266 63),Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 Z2268 108),Z3706,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1306 18),(R u108 Z2479 108),(R (R Z3917 u8 8) u72 72),(R u18 Z1306 18)⟩,⟨Z1777,(R Z2801 u114 114),Z1777,Z1777⟩⟩⟩,⟨⟨⟨Z139,Z1852,Z2947,Z139⟩,⟨Z612,Z2077,Z3463,Z612⟩,⟨(R u82 Z1012 82),Z2338,Z3789,(R u82 Z1012 82)⟩,⟨(R u96 Z1433 96),(R (R Z2646 u119 119) u123 123),Z4109,(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1901 u97 97),Z3004,(R u65 Z233 65)⟩,⟨Z718,(R u98 Z2151 98),Z3566,Z718⟩,⟨(R u82 Z1119 82),Z2369,Z3837,(R u82 Z1119 82)⟩,⟨(R u29 Z1510 29),(R Z2697 u114 114),Z4138,(R u29 Z1510 29)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1950 98),(R Z3200 u61 61),(R u1 Z424 1)⟩,⟨(R u15 Z784 15),(R u108 Z2253 108),Z3639,(R u15 Z784 15)⟩,⟨Z1235,(R u63 (R u15 Z2398 15) 63),Z3886,Z1235⟩,⟨(R u34 Z1719 34),Z2762,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u27 Z522 27),Z2016,(R u63 Z3272 63),(R u27 Z522 27)⟩,⟨(R u27 (R u23 Z934 23) 27),(R u108 Z2273 108),Z3724,(R u27 (R u23 Z934 23) 27)⟩,⟨(R u82 Z1323 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3930,(R u82 Z1323 82)⟩,⟨Z1790,Z2859,Z1790,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1796 u97 97),(R Z2884 u55 55),(R u65 Z25 65)⟩,⟨Z542,Z2042,Z3325,Z542⟩,⟨Z970,(R Z2300 u61 61),Z3741,Z970⟩,⟨(R u27 Z1355 27),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3939,(R u27 Z1355 27)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1877 u33 33),Z2965,(R u1 Z205 1)⟩,⟨(R u29 Z628 29),Z2102,Z3488,(R u29 Z628 29)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2356,Z3808,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u29 Z1455 29),Z2664,Z4114,(R u29 Z1455 29)⟩⟩,⟨⟨Z282,(R u34 Z1916 34),Z3071,Z282⟩,⟨(R u15 Z725 15),(R u98 Z2160 98),Z3581,(R u15 Z725 15)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2376,Z3866,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 Z1541 96),(R (R Z2724 u55 55) u61 61),Z4156,(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1979 u55 55),Z3223,(R u65 Z449 65)⟩,⟨(R u96 Z819 96),(R u108 Z2258 108),Z3665,(R u96 Z819 96)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R Z2457 u44 44),(R (R Z3908 u8 8) u72 72),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u108 (R u98 Z1827 98) 108),(R (R Z2909 u119 119) u128 128),(R u65 Z118 65)⟩,⟨(R (R Z563 u79 79) u91 91),Z2054,Z3335,(R (R Z563 u79 79) u91 91)⟩,⟨(R u18 Z983 18),(R Z2324 u111 111),Z3762,(R u18 Z983 18)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3955,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z212 1),Z1886,Z2978,(R u1 Z212 1)⟩,⟨Z651,(R Z2112 u97 97),Z3496,Z651⟩,⟨(R u18 Z1087 18),Z2361,Z3817,(R u18 Z1087 18)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2680,Z4128,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u98 Z1937 98),(R u108 Z3111 108),(R u23 (R u15 Z314 15) 23)⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2196 u59 59),Z3595,(R (R u15 Z747 15) u31 31)⟩,⟨Z1182,Z2380,Z3875,Z1182⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z2747 u119 119) u125 125),Z4161,(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨Z471,Z1997,(R (R Z3227 u125 125) u128 128),Z471⟩,⟨(R u82 Z906 82),(R u108 Z2265 108),Z3684,(R u82 Z906 82)⟩,⟨(R u18 Z1290 18),(R u108 Z2472 108),(R (R Z3914 u8 8) u72 72),(R u18 Z1290 18)⟩,⟨Z1765,Z2793,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u108 (R u98 Z1839 98) 108),(R (R Z2934 u59 59) u61 61),(R u65 Z128 65)⟩,⟨(R u108 Z595 108),(R Z2063 u72 72),Z3458,(R u108 Z595 108)⟩,⟨(R u82 Z1008 82),Z2329,Z3773,(R u82 Z1008 82)⟩,⟨(R u27 Z1404 27),(R (R Z2641 u119 119) u123 123),Z4104,(R u27 Z1404 27)⟩⟩,⟨⟨(R u65 Z227 65),Z1894,Z2997,(R u65 Z227 65)⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z2125 34),Z3542,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1109 82),Z2365,Z3830,(R u82 Z1109 82)⟩,⟨(R u29 Z1507 29),Z2692,Z4135,(R u29 Z1507 29)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R u98 Z1944 98),Z3177,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z777,(R (R Z2222 u111 111) u123 123),Z3613,Z777⟩,⟨(R u96 Z1223 96),(R u63 (R u15 Z2392 15) 63),Z3883,(R u96 Z1223 96)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z2753,Z4167,(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨Z512,(R (R Z2010 u111 111) u119 119),(R u63 Z3267 63),Z512⟩,⟨Z917,(R u108 Z2269 108),Z3719,Z917⟩,⟨Z1311,(R (R Z2485 u111 111) u128 128),Z3918,Z1311⟩,⟨Z1778,(R Z2802 u114 114),Z1778,Z1778⟩⟩⟩,⟨⟨⟨Z175,Z1866,(R (R Z2959 u123 123) u125 125),Z175⟩,⟨Z618,(R Z2086 u33 33),Z3464,Z618⟩,⟨Z1021,Z2339,Z3793,Z1021⟩,⟨(R u96 Z1437 96),Z2647,Z4110,(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1903 u97 97),Z3010,(R u65 Z237 65)⟩,⟨Z719,(R u98 Z2152 98),Z3574,Z719⟩,⟨(R u82 Z1120 82),Z2370,Z3848,(R u82 Z1120 82)⟩,⟨(R Z1526 u32 32),(R Z2699 u114 114),Z4139,(R Z1526 u32 32)⟩⟩,⟨⟨(R u65 Z440 65),Z1955,(R Z3201 u61 61),(R u65 Z440 65)⟩,⟨Z790,(R u108 Z2254 108),Z3641,Z790⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u63 (R u15 Z2401 15) 63),(R (R Z3895 u8 8) u72 72),(R u29 (R u27 Z1236 27) 29)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2778 u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z2019,Z3317,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u27 (R u23 Z935 23) 27),(R u108 Z2275 108),Z3733,(R u27 (R u23 Z935 23) 27)⟩,⟨(R u82 Z1329 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3931,(R u82 Z1329 82)⟩,⟨Z1792,Z2872,Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z1800 34),Z2898,(R u65 Z28 65)⟩,⟨Z547,Z2043,Z3327,Z547⟩,⟨(R u18 Z971 18),Z2307,Z3756,(R u18 Z971 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3949,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z206 1),Z1880,Z2966,(R u1 Z206 1)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2103,Z3491,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2357,Z3809,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u29 Z1464 29),(R Z2673 u50 50),Z4115,(R u29 Z1464 29)⟩⟩,⟨⟨Z293,(R u34 Z1922 34),(R (R Z3092 u44 44) u59 59),Z293⟩,⟨(R u15 Z726 15),Z2170,Z3589,(R u15 Z726 15)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2377,Z3868,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u96 Z1542 96),(R (R Z2726 u55 55) u61 61),Z4157,(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1982 u55 55),(R (R Z3224 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R u96 Z822 96),(R u108 Z2259 108),Z3670,(R u96 Z822 96)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R Z2458 u44 44),(R (R Z3909 u8 8) u72 72),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,⟨Z1746,Z2787,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z2060 u72 72),Z3337,(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z985 18),(R (R Z2325 u111 111) u125 125),Z3763,(R u18 Z985 18)⟩,⟨Z1394,(R (R Z2619 u55 55) u59 59),Z3956,Z1394⟩⟩,⟨⟨(R u65 Z221 65),Z1888,(R Z2990 u50 50),(R u65 Z221 65)⟩,⟨Z653,(R Z2114 u97 97),Z3538,Z653⟩,⟨(R u18 Z1089 18),Z2362,Z3823,(R u18 Z1089 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2682,Z4129,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u98 Z1938 98),Z3112,(R u23 (R u15 Z317 15) 23)⟩,⟨(R (R u15 Z748 15) u31 31),(R u108 Z2198 108),Z3596,(R (R u15 Z748 15) u31 31)⟩,⟨(R u23 Z1186 23),Z2381,Z3880,(R u23 Z1186 23)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z2748 u119 119) u125 125),Z4162,(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨Z486,(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z486⟩,⟨(R u82 Z907 82),(R u108 Z2266 108),Z3686,(R u82 Z907 82)⟩,⟨(R u18 Z1299 18),(R u108 Z2474 108),(R (R Z3915 u8 8) u72 72),(R u18 Z1299 18)⟩,⟨(R Z1769 u33 33),Z2794,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u108 (R u98 Z1840 98) 108),(R (R Z2935 u59 59) u61 61),(R u65 Z129 65)⟩,⟨(R u108 Z606 108),Z2064,Z3460,(R u108 Z606 108)⟩,⟨(R u82 Z1009 82),Z2332,Z3774,(R u82 Z1009 82)⟩,⟨(R Z1420 u32 32),(R (R Z2642 u119 119) u123 123),Z4105,(R Z1420 u32 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1898,Z2998,(R u65 Z231 65)⟩,⟨Z671,(R u108 (R u98 Z2145 98) 108),Z3543,Z671⟩,⟨(R u82 Z1114 82),Z2367,Z3831,(R u82 Z1114 82)⟩,⟨(R u29 Z1508 29),(R Z2694 u114 114),Z4136,(R u29 Z1508 29)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R u98 Z1948 98),(R Z3198 u61 61),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u15 Z778 15),(R u108 Z2250 108),Z3620,(R u15 Z778 15)⟩,⟨(R u96 Z1226 96),(R u63 Z2394 63),Z3884,(R u96 Z1226 96)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2755,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2011,(R u63 Z3269 63),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u27 (R u23 Z922 23) 27),(R u108 Z2270 108),Z3721,(R u27 (R u23 Z922 23) 27)⟩,⟨(R u82 Z1316 82),Z2488,Z3928,(R u82 Z1316 82)⟩,⟨Z1779,(R Z2804 u114 114),Z1779,Z1779⟩⟩⟩,⟨⟨⟨Z187,Z1867,(R (R Z2960 u123 123) u125 125),Z187⟩,⟨(R u29 (R u15 Z621 15) 29),Z2091,Z3465,(R u29 (R u15 Z621 15) 29)⟩,⟨Z1023,Z2341,Z3801,Z1023⟩,⟨(R u96 Z1438 96),Z2652,Z4111,(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1905,(R Z3013 u114 114),(R u65 Z238 65)⟩,⟨Z720,(R u108 (R u98 Z2154 98) 108),Z3575,Z720⟩,⟨(R u23 Z1130 23),Z2371,Z3854,(R u23 Z1130 23)⟩,⟨(R u96 Z1538 96),Z2700,Z4140,(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1958,Z3220,(R u65 Z441 65)⟩,⟨(R (R Z803 u8 8) u32 32),(R u108 Z2255 108),Z3644,(R (R Z803 u8 8) u32 32)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R u63 (R u15 Z2402 15) 63),(R (R Z3896 u8 8) u72 72),(R u29 (R u27 Z1247 27) 29)⟩,⟨(R u98 Z1735 98),(R Z2779 u50 50),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u27 Z528 27),Z2025,Z3318,(R u27 Z528 27)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2276,Z3735,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1332 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3935,(R u82 Z1332 82)⟩,⟨(R Z1793 u97 97),Z2879,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
