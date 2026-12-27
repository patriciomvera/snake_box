import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3959775243) (lf 63228026183699) (lf 3350935)) (node (lf 96217938911371) (lf 7718002739) (lf 14698569883) (lf 119858445107246)) (node (lf 963857191877664902) (lf 68723839311901) (lf 6644391979) (lf 963857191877664902)) (node (lf 87971601793174) (lf 7047028807) (lf 8121147507) (lf 87971601793174))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 14832804051) (lf 3187075)) (node (lf 114909770817673) (lf 12685090997) (lf 1135028616360984732) (lf 138550948364346)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 925807) (lf 6789122479188201341064)) (node (lf 88521357631633) (lf 120410416455883) (lf 136905641107641) (lf 88521357631633))) (node (node (lf 11476787339) (lf 96768768688294) (lf 119311441748119) (lf 131951596797976)) (node (lf 14161207443) (lf 4362543145) (lf 4353927053985891008550) (lf 119861129461846)) (node (lf 102815008792731) (lf 4722659250934311747632) (lf 132507057856689) (lf 102815008792731)) (node (lf 1482921) (lf 15906611405) (lf 576529479565672508) (lf 1482921))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 136903762026649) (lf 138548935098396)) (node (lf 954862087519273109) (lf 279256166205636650) (lf 132506789404841) (lf 2064508)) (node (lf 8043618172539877081226) (lf 1745101) (lf 16309313747) (lf 8043618172539877081226)) (node (lf 7046897705) (lf 1712209) (lf 974959) (lf 7046897705)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 133604958691475) (lf 3326245)) (node (lf 113810124955783) (lf 102266662445202) (lf 68725718605853) (lf 133052584837166)) (node (lf 101715094462613) (lf 106115557187741) (lf 60479716802602) (lf 101715094462613)) (node (lf 1318945) (lf 13490512009) (lf 7986896999) (lf 1318945))) (node (node (lf 92919001391241) (lf 15906218125) (lf 16443449557) (lf 113259361976336)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 6376054863) (lf 126456722931776)) (node (lf 7969822190145161576584) (lf 9298010295745849426076) (lf 909415) (lf 7969822190145161576584)) (node (lf 106113677910161) (lf 113263389532298) (lf 136905573990584) (lf 106113677910161))) (node (node (lf 13624500363) (lf 1450033) (lf 972895731106496662) (lf 86871887822876)) (node (lf 7748434236364146507923) (lf 8120639513) (lf 127008828350631) (lf 136353804124246)) (node (lf 102814874558603) (lf 106115557171377) (lf 132506990739632) (lf 102814874558603)) (node (lf 3154452519) (lf 4058707078566841499718) (lf 16980549853) (lf 3154452519))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 1117012018828214424) (lf 113260301500446)) (node (lf 5838675991) (lf 12685107379) (lf 136905372803241) (lf 138553901154406)) (node (lf 121508719730837) (lf 56630151012359) (lf 68727597867123) (lf 121508719730837)) (node (lf 15637749927) (lf 132505178595529) (lf 909375) (lf 15637749927)))) (node (node (node (lf 10134560903) (lf 102266259726474) (lf 1089990970954121427) (lf 3318163)) (node (lf 7600842263877932630150) (lf 1482805) (lf 121510733389981) (lf 113262180548666)) (node (lf 101715094462601) (lf 139100906021037) (lf 13429788193594314162220) (lf 101715094462601)) (node (lf 18144022437905) (lf 15638143177) (lf 974951) (lf 18144022437905))) (node (node (lf 900812294652502150) (lf 4058562945784431853582) (lf 16443416725) (lf 86871619387416)) (node (lf 7674638256168252833928) (lf 7986372647) (lf 1859683) (lf 117661569302606)) (node (lf 50029859676187) (lf 516155) (lf 7449927727) (lf 50029859676187)) (node (lf 106113677861009) (lf 7315628109) (lf 2072795) (lf 106113677861009))) (node (node (lf 112709673787531) (lf 62126769446929) (lf 118211594469526) (lf 113260167282716)) (node (lf 99516339658901) (lf 106115288604825) (lf 127558852591782) (lf 131956025983066)) (node (lf 102815008776331) (lf 869298094524989600) (lf 1990771) (lf 102815008776331)) (node (lf 6912532487) (lf 114912858300615) (lf 16980353213) (lf 6912532487))) (node (node (lf 96216999387275) (lf 132504104607889) (lf 423388948615217178) (lf 126454441230366)) (node (lf 87421443301511) (lf 12550758555) (lf 1117020816129196200) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 136905641320629) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 132505178546321) (lf 8658067569) (lf 12416524425)))) (node (node (node (lf 13355835527) (lf 12684992683) (lf 1089990970954113170) (lf 3342701)) (node (lf 97316511015049) (lf 12416622771) (lf 1135028616763703500) (lf 126456320278586)) (node (lf 101715094446217) (lf 106115557073053) (lf 138554573168844) (lf 101715094446217)) (node (lf 35736342732825) (lf 1663051) (lf 4722911483303528562744) (lf 35736342732825))) (node (node (lf 10403029131) (lf 97318524510351) (lf 4353854988144777773078) (lf 117657945423896)) (node (lf 12013707411) (lf 531458844245934102) (lf 1892455) (lf 131955220676686)) (node (lf 50029859659787) (lf 516127) (lf 4722875450107926216752) (lf 50029859659787)) (node (lf 864779649745617040) (lf 13758980237) (lf 1794235) (lf 864779649745617040))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 119311441764505) (lf 126454307012636)) (node (lf 810733705035423890) (lf 864792845361676440) (lf 66527500755017) (lf 1884262)) (node (lf 120409073868939) (lf 106115221553312) (lf 531487984525656114) (lf 120409073868939)) (node (lf 126455515512999) (lf 936862535504150670) (lf 1056887) (lf 126455515512999))) (node (node (lf 113809185431687) (lf 1466419) (lf 14832853195) (lf 138549069316126)) (node (lf 118208171532423) (lf 68723839311931) (lf 7315677259) (lf 118208171532423)) (node (lf 88521357615255) (lf 127008023044231) (lf 1135043461982863540) (lf 88521357615255)) (node (lf 3154485291) (lf 1080978823225868432) (lf 8657969217) (lf 3154485291))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 120410953392339) (lf 3178789)) (node (lf 113810124955787) (lf 7717937171) (lf 14698504347) (lf 1425454)) (node (lf 963857191810515078) (lf 95509714830349899516968988) (lf 60480388087882) (lf 963857191810515078)) (node (lf 87971601793166) (lf 14027399367) (lf 8121147495) (lf 87971601793166))) (node (node (lf 84122371432583) (lf 15906250925) (lf 16443416787) (lf 3219847)) (node (lf 114910844559497) (lf 12416622741) (lf 6376087639) (lf 113262583201856)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 7584211047) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 113813212455051) (lf 136904835801273) (lf 106113677910173))) (node (node (lf 13624270987) (lf 96768768688270) (lf 119311441649815) (lf 133051108442136)) (node (lf 12013756563) (lf 4362543129) (lf 128108608643271) (lf 1753174)) (node (lf 120407194837147) (lf 4722659250934311747616) (lf 132507057660081) (lf 120407194837147)) (node (lf 1482925) (lf 15906480269) (lf 576529479565541436) (lf 1482925))) (node (node (lf 918828892453732493) (lf 132503030849681) (lf 136903761928345) (lf 95668115193886)) (node (lf 1237015) (lf 279256166205636634) (lf 136904835915977) (lf 131956831289446)) (node (lf 103914386186389) (lf 14228750536) (lf 16309313715) (lf 103914386186389)) (node (lf 11879653543) (lf 62127843434513) (lf 974943) (lf 11879653543)))) (node (node (node (lf 1105927) (lf 102266259734699) (lf 133605361377491) (lf 3244349)) (node (lf 113811198697607) (lf 133053390684339) (lf 139103053766869) (lf 136351119769646)) (node (lf 119307280507029) (lf 139101174472891) (lf 1941613) (lf 119307280507029)) (node (lf 18144022470681) (lf 14564335817) (lf 7986896983) (lf 18144022470681))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 14564368533) (lf 1179664)) (node (lf 7674638247921714299016) (lf 9002857885867424759956) (lf 6376054815) (lf 133053792796736)) (node (lf 7969822190145161560200) (lf 4362592315) (lf 909391) (lf 7969822190145161560200)) (node (lf 88521223381137) (lf 119860459298954) (lf 136904768684216) (lf 88521223381137))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 118761685926038) (lf 95667980976156)) (node (lf 86321931657363) (lf 106115288703129) (lf 127558852821190) (lf 138552827412566)) (node (lf 120407060603019) (lf 106115557171361) (lf 132506990543024) (lf 120407060603019)) (node (lf 6912548903) (lf 4058644027621966921742) (lf 16980549821) (lf 6912548903))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 1794139) (lf 117658348077086)) (node (lf 5838725143) (lf 103916399583387) (lf 132506789159081) (lf 133057014022256)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 13724936103172250435636) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 114912858284177) (lf 778303) (lf 12416589993)))) (node (node (node (lf 13355786375) (lf 1417261) (lf 981902380739747986) (lf 3342687)) (node (lf 7600842271574581174410) (lf 3825639475) (lf 139103053766813) (lf 117660227125306)) (node (lf 119307280507017) (lf 139100906021021) (lf 139104396091597) (lf 119307280507017)) (node (lf 35736342749209) (lf 14564270217) (lf 974935) (lf 35736342749209))) (node (node (lf 900812294652559497) (lf 4058562945784431820814) (lf 9003002018649834406036) (lf 102264782405656)) (node (lf 1204243) (lf 531458844648685606) (lf 7718363235) (lf 119860592590926)) (node (lf 50031738724379) (lf 4228341807) (lf 7449731119) (lf 50031738724379)) (node (lf 725166411895472272) (lf 14027432139) (lf 2072763) (lf 725166411895472272))) (node (node (lf 95118293049483) (lf 106114751783085) (lf 1777753) (lf 117658213859356)) (node (lf 117108525703317) (lf 136902151184553) (lf 127008761233574) (lf 133055537627226)) (node (lf 120407194820747) (lf 106115490054320) (lf 531488535422451794) (lf 120407194820747)) (node (lf 127005338443943) (lf 114912858267791) (lf 139104664395965) (lf 127005338443943))) (node (node (lf 113809185431691) (lf 7084346957107568115856) (lf 423388398255423514) (lf 131951999451166)) (node (lf 118208171548823) (lf 846779546229620890) (lf 1117024664621220008) (lf 138555109113976)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 139104933028053) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 941365585509941392) (lf 8658067521) (lf 15637881001)))) (node (node (node (lf 11208417415) (lf 11611234445) (lf 1744981) (lf 3309941)) (node (lf 114909770817679) (lf 12685058227) (lf 995415378645057692) (lf 131953878499386)) (node (lf 119307280490633) (lf 139101174472877) (lf 138554573168812) (lf 119307280490633)) (node (lf 35736342732817) (lf 6107553867) (lf 4722911483302723125304) (lf 35736342732817))) (node (node (lf 11476770955) (lf 97318524477583) (lf 4353854988144777674774) (lf 119856968712216)) (node (lf 14161191059) (lf 1515577) (lf 4353927054535982596166) (lf 133054732320846)) (node (lf 50031738740763) (lf 4228243487) (lf 4722875450107926020144) (lf 50031738740763)) (node (lf 864779649611399312) (lf 14832771277) (lf 138554707230906) (lf 864779649611399312))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 136903762043081) (lf 131951865233436)) (node (lf 954848893111279762) (lf 1116998273120764072) (lf 13282196226605859799080) (lf 1966192)) (node (lf 8043618172539944263826) (lf 178126521466952) (lf 16443662563) (lf 8043618172539944263826)) (node (lf 126455112851590) (lf 114363102478478) (lf 1056879) (lf 126455112851590))) (node (node (lf 96217938927759) (lf 3959857203) (lf 121510733373595) (lf 102266258800686)) (node (lf 711652314142883974) (lf 68723570860085) (lf 7315480619) (lf 711652314142883974)) (node (lf 88521357615247) (lf 963883583378350214) (lf 1117027414004367540) (lf 88521357615247)) (node (lf 3959791659) (lf 1728595) (lf 3162371) (lf 3959791659))))) (node (node (node (node (lf 1204359) (lf 96218878664843) (lf 133605092925651) (lf 3195173)) (node (lf 113811198697611) (lf 63225878437907) (lf 990912328639266970) (lf 126455514972206)) (node (lf 48932092911641) (lf 106115557187765) (lf 60480388087850) (lf 48932092911641)) (node (lf 87971601760398) (lf 14564270279) (lf 8121147479) (lf 87971601760398))) (node (node (lf 92919001325703) (lf 12684992653) (lf 14295916693) (lf 86871082516496)) (node (lf 114910844690577) (lf 16443187381) (lf 6376087631) (lf 119859653066816)) (node (lf 7969822190145161576596) (lf 9298023808194401697948) (lf 7584211023) (lf 7969822190145161576596)) (node (lf 88521357598865) (lf 120410282221707) (lf 136905574121688) (lf 88521357598865))) (node (node (lf 11476885643) (lf 96768768655502) (lf 118211661586583) (lf 136349643374616)) (node (lf 14161240211) (lf 8120705081) (lf 128108608643239) (lf 126458199326806)) (node (lf 102814874558611) (lf 4722659250934311682080) (lf 132506789224625) (lf 102814874558611)) (node (lf 12081004712) (lf 8707854109071898132620) (lf 576529479028670524) (lf 12081004712))) (node (node (lf 1171471) (lf 106114751766673) (lf 1117012018962530504) (lf 102265185058846)) (node (lf 47830433718291) (lf 279256166205571098) (lf 136904835915945) (lf 133056342933606)) (node (lf 121506572230805) (lf 1630279) (lf 1099011914909499570) (lf 121506572230805)) (node (lf 12416524455) (lf 132505178595533) (lf 974911) (lf 12416524455)))) (node (node (node (lf 4764917767) (lf 95669055742090) (lf 120410953375891) (lf 3178821)) (node (lf 113811198828687) (lf 133052988022930) (lf 121510733455517) (lf 138550143057966)) (node (lf 101715631349911) (lf 103916399665309) (lf 8389533805) (lf 101715631349911)) (node (lf 18144022470673) (lf 15638077641) (lf 974963) (lf 18144022470673))) (node (node (lf 110512261177481) (lf 1433647) (lf 16443482325) (lf 131951059927056)) (node (lf 7674638256168252850316) (lf 7986421811) (lf 6375989279) (lf 136352327729216)) (node (lf 1269787) (lf 532543) (lf 909359) (lf 1269787)) (node (lf 106113677893785) (lf 1679437) (lf 1121530463204868280) (lf 106113677893785))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 972895731106496662) (lf 102265050841116)) (node (lf 117108257235091) (lf 136902151184565) (lf 127558852821158) (lf 1785946)) (node (lf 102815008776339) (lf 106115557105825) (lf 132506722107568) (lf 102815008776339)) (node (lf 3154436103) (lf 4058707078566841499662) (lf 16980484317) (lf 3154436103))) (node (node (lf 43433863667727) (lf 132504104607913) (lf 423388948615282762) (lf 119857371365406)) (node (lf 87421443301523) (lf 12685107371) (lf 136904835670185) (lf 136355548954736)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 139104933028083) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 132505178595473) (lf 576525630872207422) (lf 11879653513)))) (node (node (node (lf 10134610055) (lf 4094009387) (lf 1089988771796639890) (lf 3211625)) (node (lf 7600842271574581174406) (lf 7852171315) (lf 139103053717661) (lf 119859250413626)) (node (lf 119309428007063) (lf 106115557138589) (lf 139104396091565) (lf 119309428007063)) (node (lf 35736342749201) (lf 15638012041) (lf 2039929) (lf 35736342749201))) (node (node (lf 1138699) (lf 4058562945234340462606) (lf 1761367) (lf 105563317338136)) (node (lf 10134659219) (lf 531458844648685590) (lf 1884387) (lf 1687630)) (node (lf 32437673615379) (lf 4228341791) (lf 1974385) (lf 32437673615379)) (node (lf 864779649745649816) (lf 14832738507) (lf 1990875) (lf 864779649745649816))) (node (node (lf 112710479093899) (lf 97318524526737) (lf 66526426882073) (lf 119857237147676)) (node (lf 117110136316053) (lf 136902151184537) (lf 1908841) (lf 136354072559706)) (node (lf 120409073901723) (lf 106115490054304) (lf 531488535422451762) (lf 120409073901723)) (node (lf 127005338427527) (lf 113813078204559) (lf 139104127525053) (lf 127005338427527))) (node (node (lf 87420906365063) (lf 8855234388183685070992) (lf 14832853203) (lf 133051511095326)) (node (lf 118207768879239) (lf 1548349) (lf 7449976931) (lf 118207768879239)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 139104933028021) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 1080978823360118928) (lf 8658034801) (lf 15637749897)))) (node (node (node (lf 13355901063) (lf 15906218155) (lf 7852433491) (lf 3342709)) (node (lf 97316510998665) (lf 12148170901) (lf 1135028616763703452) (lf 133053390143546)) (node (lf 101715631349897) (lf 139101174472861) (lf 131957301805228) (lf 101715631349897)) (node (lf 35736342700049) (lf 6107521035) (lf 136905641238745) (lf 35736342700049))) (node (node (lf 13624254603) (lf 96218744414351) (lf 4353854987594686316566) (lf 1245208)) (node (lf 10403111059) (lf 4362543157) (lf 4353927054535982596134) (lf 136353267253326)) (node (lf 87421711769747) (lf 1581121) (lf 4722875450107657584688) (lf 87421711769747)) (node (lf 160532187676712) (lf 15906513101) (lf 2072701) (lf 160532187676712))) (node (node (lf 918820095555379338) (lf 132503030849705) (lf 119311441666201) (lf 133051376877596)) (node (lf 954862087250813074) (lf 1116994424494424216) (lf 136905372803303) (lf 1982578)) (node (lf 8043618172539944263818) (lf 1679561) (lf 16443662547) (lf 8043618172539944263818)) (node (lf 126455515504774) (lf 114363102445710) (lf 1056863) (lf 126455515504774))) (node (node (lf 113810124972175) (lf 7717953587) (lf 14698569931) (lf 105564793733166)) (node (lf 963857191877664914) (lf 68723570860077) (lf 7449894955) (lf 963857191877664914)) (node (lf 88521357582479) (lf 1035941177416278150) (lf 1135041812513849524) (lf 88521357582479)) (node (lf 3959808043) (lf 63228026200147) (lf 3187075) (lf 3959808043))))) (node (node (node (node (lf 1204363) (lf 102815948431499) (lf 118211795902611) (lf 3227941)) (node (lf 96217938911367) (lf 102816485367955) (lf 1810525) (lf 131953073193006)) (node (lf 84122774184073) (lf 106115557187757) (lf 60480387891242) (lf 84122774184073)) (node (lf 87421510402190) (lf 15638012103) (lf 991351) (lf 87421510402190))) (node (node (lf 110511187370119) (lf 15906349229) (lf 14832836821) (lf 102264245534736)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 6376087583) (lf 1572928)) (node (lf 7969822186296669536392) (lf 9298023808194401632412) (lf 7584210991) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 120410416439435) (lf 136905574121656) (lf 106113677910169))) (node (node (lf 13624369291) (lf 96218677297294) (lf 118761685926086) (lf 138548666662936)) (node (lf 14161436819) (lf 3825541145) (lf 128108608413863) (lf 133055269191766)) (node (lf 120407060603027) (lf 4722659250934043246624) (lf 132506990739664) (lf 120407060603027)) (node (lf 1368103) (lf 1695823) (lf 16980549869) (lf 1368103))) (node (node (lf 25840603766799) (lf 132504104607917) (lf 977398781112287384) (lf 105563719991326)) (node (lf 2080579607) (lf 279255615845777434) (lf 136905372803273) (lf 136354877866086)) (node (lf 121508719730843) (lf 56630687948871) (lf 2007157) (lf 121508719730843)) (node (lf 11342766217) (lf 114912858316945) (lf 909407) (lf 11342766217)))) (node (node (node (lf 9597689991) (lf 102266125508746) (lf 133605092909203) (lf 3162443)) (node (lf 7600770206283894702214) (lf 133053390676114) (lf 139103053766861) (lf 105565599039546)) (node (lf 119307817394327) (lf 103916399599773) (lf 68727060930605) (lf 119307817394327)) (node (lf 35736342749213) (lf 14027399305) (lf 7986798679) (lf 35736342749213))) (node (node (lf 900812294115631238) (lf 4058562945784431853606) (lf 14832803989) (lf 85772107743256)) (node (lf 7674638256168252850312) (lf 7986421799) (lf 12913148743045081579550) (lf 138551351017536)) (node (lf 32437673631771) (lf 4362592303) (lf 7449927759) (lf 32437673631771)) (node (lf 106113677893777) (lf 6241755211) (lf 2072819) (lf 106113677893777))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 118761685827734) (lf 105563585773596)) (node (lf 99516339626131) (lf 136901614280857) (lf 1044962122311188646) (lf 126458467762266)) (node (lf 120407194820755) (lf 106115288670369) (lf 1085497268139327664) (lf 120407194820755)) (node (lf 6912598055) (lf 4058707078016750108686) (lf 16980484285) (lf 6912598055))) (node (node (lf 87420906365067) (lf 132503030800529) (lf 423388948615282714) (lf 1294366)) (node (lf 118207768879251) (lf 12550824107) (lf 1080992019110232232) (lf 138554572243056)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 136905641320661) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 132505178579089) (lf 8658067577) (lf 15637815465)))) (node (node (node (lf 11208351879) (lf 11879686315) (lf 1089990970819895442) (lf 3178861)) (node (lf 97316511015053) (lf 4094107701) (lf 139103053652125) (lf 1523770)) (node (lf 119307817394325) (lf 139101174472885) (lf 132507057627309) (lf 119307817394325)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 4722911483303528562776) (lf 18143888220177))) (node (node (lf 9597722763) (lf 97318524510375) (lf 4353854988144777773126) (lf 113259898847256)) (node (lf 10403094675) (lf 531458844648587286) (lf 1982691) (lf 126457662455886)) (node (lf 32437673615371) (lf 516143) (lf 4722875450107926216784) (lf 32437673615371)) (node (lf 864779649745649808) (lf 15906480331) (lf 1990843) (lf 864779649745649808))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 136903762043093) (lf 1277980)) (node (lf 117110136348821) (lf 136901614182553) (lf 66528037642343) (lf 138553095848026)) (node (lf 120409073868947) (lf 106115489988768) (lf 531488535422320690) (lf 120409073868947)) (node (lf 95668787273862) (lf 114363102478534) (lf 1139544861982818492) (lf 95668787273862))) (node (node (lf 96216999387271) (lf 8855301943827363070096) (lf 121510733439131) (lf 136350046027806)) (node (lf 118208171532435) (lf 35738222026781) (lf 7449976907) (lf 118208171532435)) (node (lf 1302559) (lf 127007486173319) (lf 136905641074869) (lf 1302559)) (node (lf 1400875) (lf 1080978823360086160) (lf 8658034753) (lf 1400875)))) (node (node (node (lf 13356032135) (lf 12685025453) (lf 14564368595) (lf 3252619)) (node (lf 114910844559501) (lf 16443154611) (lf 1135028616763637916) (lf 136351925076026)) (node (lf 119309428072601) (lf 139100905971869) (lf 138554371571884) (lf 119309428072601)) (node (lf 88521357631641) (lf 12175256455500821782538) (lf 136905641238713) (lf 88521357631641))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 119311441748167) (lf 126454038577176)) (node (lf 12013723795) (lf 3825639449) (lf 4353927054535982366758) (lf 138552290541646)) (node (lf 87421711769739) (lf 2398355985748246003744) (lf 132507057856721) (lf 87421711769739)) (node (lf 1417385) (lf 14027432077) (lf 576529479565672540) (lf 1417385))) (node (node (lf 918828891648401546) (lf 106114751783057) (lf 136903762043033) (lf 136349911810076)) (node (lf 954862087519248530) (lf 1531963) (lf 132506789404873) (lf 2031736)) (node (lf 8043618171440365453450) (lf 1745097) (lf 134706483716307) (lf 8043618171440365453450)) (node (lf 3825541159) (lf 113813011087502) (lf 1056831) (lf 3825541159))) (node (node (lf 113811198713999) (lf 3959840787) (lf 120410684874907) (lf 113261375242286)) (node (lf 963853893275631750) (lf 68723570860061) (lf 7449698347) (lf 963853893275631750)) (node (lf 720663361889681550) (lf 1035945575462789254) (lf 1135043461982617780) (lf 720663361889681550)) (node (lf 3154468875) (lf 63228026216531) (lf 3293443) (lf 3154468875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd6315824f0d05 0x1bde29185250d6d 0xf6a37cc38b06c5 0x1a1237dc3df0706) (w 0x1a1a37ec6e30a4e 0x1bf637e85230a62 0x1b7a37fc0670461 0x1a5a380c6d909ae)) (q (w 0xe2c23447038276 0x1c1e22e83628e0b 0x1c2619682c50565 0x1662385c1e909e5) (w 0x541ee470d8b0e 0x1c461d986f88e1f 0xfac1b1471387ba 0xe8c1b1471587ce))) (q (q (w 0x1c660e7822e8e2f 0x199a38dc24d068d 0x3d4227471d8672 0x148429486e28e3f) (w 0x1b0c25186cc8e43 0x164c2c386c88e47 0x1c4e38983de8e4b 0x1c9e2c385910dcd)) (q (w 0x1ca636684a70cdd 0x18aa395c1fd0461 0xcac33d4195832a 0xdcc367472d865e) (w 0x131c278472f8d82 0xe8c1eb4731870e 0xd0239ac3e50e67 0xa942bf434185f2)))) (q (q (q (w 0x15341de85488e6f 0xe0c1c5844e8e73 0x14a426b84be8e77 0xf941b1473d8b06) (w 0x1d061c1837d0e7f 0x15223a1c2990511 0x1a0c130874589ba 0x1b6c36f86d90d4e)) (q (w 0x1d2620f87108e8f 0x7123a5c45f0b55 0x3cc0c2474d8596 0x1d4604681828e9f) (w 0xd623a9c32b0689 0xcc4332475584da 0x51c0a580088eaf 0x1d6e2f986e08eb3))) (q (q (w 0x1d760a281490011 0xd541ac821f0651 0x1d861b983d68ebf 0x1c1a3b1c2d10e99) (w 0x20c35a470788b2 0x12a436147658012 0x3b407987650953 0x1d9e0d381830302)) (q (w 0x1ad43b4c08d0d05 0x1db615d82b68ed7 0x56e0ae800702b5 0x53c0aec1530011) (w 0x1dc614082b88edf 0x90a3b9c5870d79 0x94c1ab4775840a 0xd8a3bcc31b0eef))))) (q (q (q (q (w 0x117c2d4477b891e 0x1dfe16286de8efb 0x94c0e247818d4e 0x90a3c2c68d0f07) (w 0x94c33d4787811a 0x1a323c4c763066e 0xd6a3c2c78504b2 0xc6c1ab435b8c1a)) (q (w 0x1e2e2c386768c1b 0x18060de86010c11 0x602304c0810305 0x1e3e0a6878d81da) (w 0x19ba3c8c56d0b51 0x9643c147938956 0x1e5e22283de8f2b 0x1a0c3ccc2090011))) (q (q (w 0x1e7604180088f37 0x1e7e0a8814d0011 0x5443d0c081030d 0x19f619b867c8f47) (w 0x61a3d2c32d0d4d 0x161c35647a7811a 0x1eae2c386de8f53 0x6023d6c26106a5)) (q (w 0xffc23747af829e 0x1a3413086ee8f63 0x15b62b685a48f67 0x1b7a3dac5ef0dbd) (w 0xffc33647b78bea 0x17dc36f47b98cea 0x1e5430647bb8d4e 0x18363708683038a)))) (q (q (q (w 0x49a3dec33f0d4d 0x99c1ab47bf81de 0x37a3e1c31b0f83 0x5a6153842f02d2) (w 0x1b3a3e2c5210ce5 0x19a23e3c6e507fe 0xbdc33047c98a56 0x82412347cb85f2)) (q (w 0x16e42db87b88f9b 0x1a941ff86aa8f73 0x37a3e7c5b90b6e 0x59605b842f02ca) (w 0x1b723c9c7930d85 0x12440b647d18966 0x195c09886cc8fa7 0x1f5e10482428fab))) (q (q (w 0xc840b947d9810a 0x101c22547db892e 0xe3427847dd88b2 0x1b1a3efc54b0a92) (w 0x1b6a3f0c58f0b12 0xe442a647b78f6e 0xecc1fc47e38716 0x1f961ee83df0716)) (q (w 0x1f9e290852d0d0d 0x1b323f4c52d0d05 0x1fae32b86e10912 0x1fb61f484df072d) (w 0x1fbe1af836107f1 0xb923f8c0e9056d 0x195c3f9c2ff03fa 0x4b40aa81430d2e)))))) (q (q (q (q (q (w 0x70c16e47f58bd6 0xa0417147f7837e 0x1fee28585488ff3 0x15342a483bd0a3d) (w 0x3cc0cf81808ffb 0x200620184488fff 0x82401c1eb04e5 0xc042e1402186ea)) (q (w 0x201e1408554900b 0xca2404c1f3072d 0x3dc00443298542 0x8d2406c0f91017) (w 0x17ac2f3880f83fa 0x1ad425286cc9023 0x180c31085fa9027 0x7fc40ac1bd0002))) (q (q (w 0x13542cc41ff83f2 0x20662b48676902f 0x18f240dc2490a95 0x1b7c3c087670592) (w 0x207621580de8ecf 0x19e240fc393005d 0x92c11848199032 0x170a410c5eb0bce)) (q (w 0x17ec000482385fe 0xe0c1bf45fb8bfa 0x20962b485c28bfb 0xf72413c50d0b89) (w 0x15a42ab4829803a 0x7f414082e09057 0xb2415b482d85fe 0x20c616182b6905f)))) (q (q (q (w 0x17f61ef85fd07b5 0xada419c217041d 0x9241a34835838e 0xb0c1628644906f) (w 0x1a7c0fe868a8c8b 0x20ee1f483629073 0x61241ec1cf0469 0x208c32b483f8112)) (q (w 0xb240d3863c9047 0x17ac3fc48418f02 0x210642086de8ff3 0x15242a5838d07e5) (w 0x211616283469087 0xf2a423c1cf0565 0x19ba1e5c6db07c6 0xd0a424c6b5095a))) (q (q (w 0xa04159484b85ee 0x213e1628666909b 0x1dea428c6f50461 0x12a435a477b8916) (w 0x179c428868290a7 0x179c41e48518bd6 0x10a42bd483d8bd6 0x215e0e7823290ab)) (q (w 0xb2442cc0e70569 0x1c1c077844890b7 0x217614082b48893 0xada408c1cf1021) (w 0x87c121485f81c6 0x78c12148618432 0x2196285850290c7 0x1472433c4230829))))) (q (q (q (q (w 0x179c28448698a86 0x17ac2f3823090d7 0xf1c044876490db 0x1a5a438c81310df) (w 0x1944084873829a 0x219643285469023 0xad2307c6210c1d 0x15a435f462181d2)) (q (w 0x21de0fe822e90eb 0x21aa43cc2c90d59 0x10ac070486b83fa 0x14ea070c0c90546) (w 0xdcc1ef453b8a1a 0x21f617f864e90f7 0x21fe00d801f08a1 0x112c440c42706c5))) (q (q (w 0xf6a441c3bb0e76 0xdac1eb4885811a 0x22261c2844a910f 0x9da445c14f030d) (w 0x1d24227488d8386 0x152c0f784f08e93 0xdd4228488f8a8e 0x17ac2f1882e9123)) (q (w 0x16ac152857c905f 0x3140c048938b4a 0x1e5e3cb8484912b 0x155a44bc1cf0979) (w 0xbfc17048998502 0x169244ec2811137 0x14e42df84d50ace 0x20ba44fc5e70bba)))) (q (q (q (w 0x7cc27748a1839e 0x16aa451c5a50b52 0x143429b48a583de 0x22a604683de914f) (w 0x22ae1ac82a106ad 0x1d0c144829b06a9 0x9ec13f88148513 0x174c154857e84ff)) (q (w 0x14c18c816a902b 0x22b6037818280a7 0x22be1ac821f06a9 0x1434458c4890b89) (w 0xb41b148b38bba 0x22d61c2837a805b 0x127624e8361093d 0x1d4a24fc7070e3d))) (q (q (w 0x7cc2d4471f85ee 0x222422848b78b4a 0x22e612f82429113 0x22ee19a82f905c5) (w 0xb9245ec5810bd9 0x17dc1a148bf825e 0x230e1e0851e9183 0x231622284430865)) (q (w 0x140a463c26d0a91 0x1532464c5210a1a 0x6b41aa48cb89ba 0x233e09d8470919b) (w 0x23461cd813108e1 0x15342a382231185 0x23561cd850891a7 0x74c00482050389))))))) (q (q (q (q (q (q (w 0x145c1b148d783aa 0x114246cc7e30a92 0x218c12348db86e6 0x11c01f83da90c7) (w 0x237e03e83dc91bb 0x60a470c1a50309 0x3ac21d48e38286 0x239e26a84ba91cb)) (q (w 0x2332474c31d06a9 0xce442c48eb8612 0x23b6041818690b3 0xf22477c53f0b49) (w 0x7422548f186ce 0x4ec45d48f3888e 0xf6c00c83d69177 0x23de00a83de91eb))) (q (q (w 0xd4a47cc89106ea 0xdf422348fb84da 0x23d41bf48fd91e6 0xd9c21b48ff87ae) (w 0x13340f285aa9203 0x7c1bd490389ca 0x134a482c4cb099a 0x1c2c269490786ee)) (q (w 0x13742d2470b8996 0x242e2c885ec9213 0x16aa486c13b05cd 0x17d42cb490f91ce) (w 0x17b2488c4d70b06 0x239c2d249138be6 0x245e1b384ba922b 0x198a48cc13308e1)))) (q (q (q (w 0xcc433d46638672 0x24760fb82e09237 0xd4a48fc2f506a5 0x111a490c26d03e6) (w 0x13742a3492386e6 0x249e1618346924b 0x2052438c8710e51 0x1dac3c94815885a)) (q (w 0x1f7607787dc9253 0x1fb23edc05b0fb5 0xcac1a047ed86da 0xd062c685548657) (w 0x201a495c3310571 0xce442d48078b1a 0x24be19c82b4925b 0x239219ac335117d))) (q (q (w 0x164c2f648bf8b26 0x1ef63d287bc91cb 0x6f2000c5ff0001 0x18140de45ff8c06) (w 0x6f630381bc8c07 0x180a257c613095d 0x187c0de46038c46 0x63088000837b)) (q (w 0x24a2302c1e90e61 0xef443444a98952 0xcae2f9832a8c0f 0x1fca308c5870e11) (w 0x129c46743338666 0x12ae25588be8c27 0x23c230fc4a30f61 0x1532311c5290736))))) (q (q (q (q (w 0x147c11181bf09e2 0xdf2398c88f0e13 0xe6c23647b18032 0x21a61e0854a8fe7) (w 0xbe43a948bf869e 0x23c6075892e8ea7 0xeaa494c52b0bd9 0xf741eb89318086)) (q (w 0x1534111851e9267 0x12c446449358a8e 0x22c617f88b0926f 0xd5a49cc56f1211) (w 0x304209493b8632 0x24fe41b854a927b 0x234a4a0c00502bd 0xaec48f494389ba))) (q (q (w 0xb3416981c4923f 0x1714285854a928b 0x16fa4a4c249128f 0x13e6236855309f2) (w 0x245a4a5c13308dd 0xdfc1ee49178a52 0xeac4a6c0430006 0x1224402494f91fe)) (q (w 0xaec1a948058ad2 0x5c00449518492 0x24061ff890092a7 0x140a4aac0750309) (w 0x256628589578966 0x17024adc02f024d 0xe6c1e4495d8a1a 0x87c13a495f8a56)))) (q (q (q (w 0xd1a4b0c35906aa 0xc1c1ab4963833a 0x1374482496584ce 0x4c4244846e92cf) (w 0x25a600c845088df 0x112a4b5c39b12ad 0x125c1b1496d81e6 0x1ec40c2496f892a)) (q (w 0x18623d8c0f3089e 0x30420b46198c02 0x132a4b8c44f088e 0x25d61b7897389be) (w 0x132a4bbc27106ad 0xe0c2a3497986de 0xe342a4497b870e 0x9c42a6497d8a96))) (q (q (w 0x26061db83a892ff 0x140a4c1c3150389 0x13321d7c3b1075e 0x113a4c2c4d3070e) (w 0xa6c146498786f2 0xd7c1c189709313 0xd7c1b789709317 0x263e1cd83cc931b)) (q (w 0x1fea4c8c6010c39 0x12341b149938492 0x9c41ac49958922 0x266607c8986932f) (w 0x1334265801f03ad 0x267627383629337 0x267e22d845706c5 0x25e24d0c4e30995)))))) (q (q (q (q (q (w 0xe14482497989c6 0x11841b149a38996 0xb541ac446388c6 0x269e2168892934b) (w 0x1be621383bb0df1 0x26a61af84e71125 0x266a4d5c2d50b55 0xe3444949ad9206)) (q (w 0xaa42be49af86be 0x13bc0e0857c9363 0x24062c489009367 0xd4a4dac2690a9d) (w 0x6840c149b7860e 0xdcc26549b980fa 0x10de1ff84369377 0x26f61eb838511fd))) (q (q (w 0x1a144dfc4b30975 0x27061eb876106ca 0x113a4e1c5770b51 0x228a387c3750e1e) (w 0xd8a4e2c35f0ae6 0xa542b549c78846 0xba14ac5530ab2 0x25c24e4c35903da)) (q (w 0x75a4e5c35f06d6 0x33406449cd802e 0x273e1af849a819b 0xd4c26a82490a71) (w 0x6bc1aa49d18b4e 0x27561da888093a7 0x1d844ebc3b70a8d 0x119a4ecc3e509ba)))) (q (q (q (w 0xf9441d49db883e 0xfa4273893493bb 0xfa444349df86c6 0x2786207844a910f) (w 0x15323a1c0bf0e85 0x24c41ee49e383d6 0x1192498c3730ec2 0x60a232c35d06c2)) (q (w 0x24ca4f2c3df008e 0xedc38449e786d6 0x145c133854a8e13 0x27ae4eb893493d3) (w 0xd5a384c709111d 0x138446349ed8346 0x11441ea848493df 0x270626a89c093e3))) (q (q (w 0x13424f9c099005d 0x107c20b49f586ee 0x113c060892293ef 0x2f446d49f986e6) (w 0xe4438549fb818a 0xdb44d049fd8996 0x27fe0f181d69343 0xf5a500c3bd06c5)) (q (w 0xffc21c4a03876e 0x10de2c58436940b 0x281e1ae83851265 0x187a504c5750b51) (w 0xffc2364a0b8266 0xd8c1e08546941b 0x2846140892a941f 0x16aa509c4dd0995))))) (q (q (q (q (w 0x430d4a1585a6 0x186e214857c8003 0xaa42d34a178b4e 0x286e03e81849433) (w 0x2250ec7810b31 0x288600d8a1f8182 0x1c4a511c0450011 0x22441ba844f083e)) (q (w 0x14ee290853a944b 0x27fe00b823b13fd 0x912513c2630485 0x90a262c4c50a8a) (w 0x3b40c34a2984ae 0x16d425b4a2b829e 0x28be04283de945b 0x91a518c41f0825))) (q (q (w 0x91a519c86303b6 0x902419c2451066 0x16cc1074a35841e 0x28e60e984cc946f) (w 0x24f251dc08d07b9 0xecc1d5493d883e 0x28fe1688358947b 0xb2c1aa4a4184d6)) (q (w 0x24ea522c3151487 0xc541aa4a4784ca 0x5c405b81749493 0x29360f481da9497) (w 0x293e0c28019089d 0x902528c1a906b1 0x87c2a54a5383a6 0x28162c58a0494ab)))) (q (q (q (w 0x11c252bc1330665 0x117c31e4a598736 0x2252dc2c30f02 0x141252ec485017a) (w 0x71c1194a5f83fa 0x1e4c47c8a5c94c3 0x121247cc7291092 0xf5c1ef86f9007e)) (q (w 0x1be447c4a5d874e 0x269e4d385a491f3 0x26ce44989b31145 0x14de2f385dd0a6d) (w 0x298e042808b0011 0x113a532c29f0519 0x134a533c4471442 0xb245168a69906a))) (q (q (w 0x116422b863d0dbe 0x248c07185e30bd6 0x1e4c46d872906e6 0x16d43944a2d9092) (w 0xe8447c876094d7 0x12dc265839106c6 0x248c52e8a2d14d6 0x21243c9837311b6)) (q (w 0x23e41eb4a2d8e52 0x1e4c2238a5d08a2 0x1a5a47cc8490e52 0x29b61408a5d8b72) (w 0x38c2f185eb056a 0x11444cf86df0592 0x23e41d087070c7a 0x1e4c22387291092)))))))) (q (q (q (q (q (q (q (w 0x5400448f98dba 0x16d447c4a6f817e 0x7f428448f98e52 0xcce199865694e3) (w 0x16c4370812d028e 0x29ce39485b90d2e 0x90a384c3d10e11 0x29d628f8543043a)) (q (w 0x29de0df82570fbd 0x29d453b820f1465 0x29cc341873107a6 0x244436d8709090a) (w 0x267c21386df0ad2 0x1b741b5844b08a6 0x28b436c8a6b06c2 0x212447c83750012))) (q (q (w 0x16e42d886e10f26 0x15a41a047098e52 0x178c2f582b48683 0x1cc415d890e8e63) (w 0x110c14083410dbe 0x1b8434b870901c6 0x178c2f385b10b72 0x1e4c47c83650e52)) (q (w 0x1b6453587d10dba 0x12344114709945a 0x179c4874823890e 0x29ac3e883650bc6) (w 0x115c47c8a2d0db2 0x17744ae490f8f26 0x19c410491185fe 0x99c34186a703fa)))) (q (q (q (w 0x15240f581c504ae 0xfb431585c10a16 0x195c17f89110db6 0x15dc242814b11ba) (w 0x17742d289a70ace 0x243c22b86e114d6 0x1e4c42483a70b62 0x239c38487290cde)) (q (w 0x1f441b285e30bce 0x23e451686d914d6 0x1ca42ee88229043 0xe7c43548238ad2) (w 0xd6c123860f0d06 0x12ec26084d9038e 0x21241e385e30bce 0x17041d8872908d6))) (q (q (w 0x52c32b82ff0b86 0x208c242803f008a 0x1a5c41086df0ad2 0xe9c2d886e10b72) (w 0x17743e88709006a 0xd9451686d90e52 0x29ac36e884911f2 0x1fe436e435b8836)) (q (w 0x16e434b82ff14d6 0xe7e39485b10dc2 0xdd44ca87590909 0xdac1ad83630742) (w 0x1ca4424879311f2 0x195c097839e86b7 0x1ca42dc869706b6 0x298c389435b8cde))))) (q (q (q (q (w 0x1ca4201840d1092 0xe7e1ad8793087e 0xf841d8c53b0dc1 0x1cc1eb86f50b62) (w 0x10fc42485dd074e 0x1e4c394835b073e 0x17742d883b089b3 0xe7e1cf86f50e52)) (q (w 0xf5a307c7010a79 0x1e41cf83e108fa 0x103442484d90012 0x1e4c394835b087e) (w 0x1ca420188490e26 0xe7e1ad8793087e 0x1b643e885e710c9 0x12dc1b189750722))) (q (q (w 0x102c1cc83a10e22 0x1ca4201839f0db6 0x13661ad87931092 0x13641eb88870e7d) (w 0x212421f839f0db6 0x1ca43c9835b0806 0x16c437a83b0873f 0xf7c00a8009010a)) (q (w 0xd6c20685dd089e 0xf841cf87930e52 0x21241f286db07ce 0x1c0428685368763) (w 0x100c2d889b30dc2 0x1e4c394835b0816 0xf941d883730db6 0xd8c1cf884907c2)))) (q (q (q (w 0x1ca43c9835b0806 0x142c52f86968763 0x1a0c1e287d10b72 0x2436c8085006e) (w 0xec4387876107b6 0x103442485e706c6 0x1ca41ad840b0806 0x21421d8c39f0f26)) (q (w 0x1a0c2dc869703fa 0x541f58009010a 0xf7c1eb86db00ca 0xec41b58887089e) (w 0x1e4c1ad840d1092 0xd6a1cfc39f0e52 0xe7e394839f08fa 0xe7a1d8c8c90dc1))) (q (q (w 0xd6e394835b08ea 0xbfc24385dd104d 0x16c437085b90d2e 0x53c24289950cae) (w 0x3dc2258451070a 0x21c0408009081a 0x234409822d0952 0x1e0449f439f86b6)) (q (w 0x152c4a182610d4e 0xd8c1e0839f0db6 0x17742428883084e 0x16c40c081890bd6) (w 0x112c1c2837d029e 0x2420680f708a2 0x12a404688130102 0xe7e1ad8087045a)))))) (q (q (q (q (q (w 0x137436f87670b35 0x114c2f185dd09aa 0x112c228838506fa 0x24206814f01ee) (w 0x8b425480870102 0x10fe1ad808d1026 0x11d62a6873907e5 0x275a26cc3b307e5)) (q (w 0xea403d84d9087e 0x3dc2258451070a 0x12a40438009081a 0x2040468813045a) (w 0xe641e5839f06b6 0x10342288365073e 0x24315881301ee 0x1ec043808d0952))) (q (q (w 0x179c03280810ed6 0x222a1cfc35b045a 0x21fc41943a981ee 0xea40a9800902aa) (w 0xe7c1ad88531026 0x1a9a1e5c8130902 0xbfc17c86570346 0x16c4254c6e1087f)) (q (w 0xd0a26cc81306b6 0x14de2f585dd0586 0xae40e3891d048d 0x38c1cf85e30bd6) (w 0x204c2da86dd0502 0x14de17b85368e13 0x1c22394c2c30569 0x61c40985b10952)))) (q (q (q (w 0xe7c1ad83cb0306 0x1f621e5c81314ba 0x18f400482c3106e 0x177407c80f301ee) (w 0x12a61e5835b0bd6 0x2244384c9f7089d 0x544004873986ea 0x1c8c254818710e6)) (q (w 0xd6c0c485b90b6e 0x1a9c34b83cb073e 0x1c8c07c80088953 0x60c0aa887302a2) (w 0x1cfe34b835b030a 0x16dc4c683a307f1 0xdcc3f288a907ba 0x1e6c3ec8a3304c2))) (q (q (w 0x8b407c80f70012 0x12a40d486970796 0x1c8c1ad839f0e7e 0x242db87388953) (w 0x12a40c3887302a2 0xf2c1cf835b0e46 0x2fc00444a98d2e 0x1a5c2dc84a88e73)) (q (w 0x1e4e0d380fe8953 0x152407f81a507f1 0x91410284c70a3e 0x1f461c1837f0486) (w 0x1fbc48487810f79 0xbe43e88249014a 0xd8420f87930d4e 0x111420a837f10ce))))) (q (q (q (q (w 0x24254839f06b6 0x1e4e37081890706 0xc9c086828f0555 0x98412b81bb038a) (w 0x1ef605287ef04ba 0x12cc2d283410dbd 0xdcc36c8a4d0502 0x10bc3de82450fa2)) (q (w 0x1be44ca84a1085a 0x1b843c984850776 0xe0c2da85b10dba 0x54c45488850306) (w 0xe7c1ad8009074e 0x128625482df0796 0x1e4e001801b1065 0x16d43dec7710db9))) (q (q (w 0x71c07185e30bd6 0x1e4c25080071066 0x12861cf84a905be 0x28cc0ed81bf041d) (w 0xb7c41947d19066 0x7c24188a88ff3 0x54c0a780090ff2 0xe7c1ad84a1030e)) (q (w 0x1f42241c4a90796 0xf72250ca33008a 0x1fe645487d1947a 0x1282410c4b30981) (w 0xf2c3fc837506e6 0x120c39184a905be 0x208e1cf835b030e 0x22a4431837303b5)))) (q (q (q (w 0x208c0018047008a 0x61c24187230796 0x20ca411c39f06b6 0x208c41bc247008a) (w 0xd6c0c384a905be 0x1d241ee4823873e 0xdd444888a91093 0x1b6c2d5860e86eb)) (q (w 0x964130834f09de 0x3cc2f385dd0376 0x110c1b583730492 0x221405283e11152) (w 0x1140c182450092 0x1c8c07b8009048e 0xb7c41187930906 0xe7c1ad83cb0952))) (q (q (w 0x68c49386a68c1f 0x1140c181890c1e 0x177412282470492 0x24079863d0bd6) (w 0x120c391835b01ee 0x12a416f88230f26 0x20c4353460f873e 0x17ac09f81830346)) (q (w 0x3cc31e80e30bc6 0x1c8c1ad80f70012 0xb7c41187930906 0x183c0e3839f0952) (w 0x16bc45986e09063 0x7dc12182610db6 0x1a9c1cf85eb05ca 0x3cc31e81890a6e))))))) (q (q (q (q (q (q (w 0x38c49582810dba 0x4cc30781c70bc6 0x12a436688310cae 0x120c391835b1046) (w 0x1b842d787bc90a3 0x178c2f5885105fe 0x183c0e3882301c6 0x183e25488310cae)) (q (w 0x22a43dec3731465 0x183c0c18047008a 0x208c3c980f70012 0x12a416f84830e46) (w 0xe7e1ad839f0796 0x6140c180f902b9 0x214c409835b0752 0xea607b87ae82bb))) (q (q (w 0x1144225838506f9 0x178c2f587288797 0x204c3b7835a8907 0x94612887528953) (w 0x183e34f873d0d35 0xdd604680f906e9 0x28ca394c0451465 0xf741ed83730092)) (q (w 0x1e4e2a285a48e7b 0x21c23d7c08313c9 0x20340c2818113f6 0x204c1b9835b0f5e) (w 0x7a40eb48238e46 0x21da418c4cb09a6 0x179c2f583590492 0x1db439f839f0d06)))) (q (q (q (w 0x17ac07c80f70eca 0x204c1e387230bc6 0xe7c34181cf06b6 0x13542a686da90a3) (w 0x8cc25f82490dea 0x1a0c2f185e70bd6 0x11441b283d3073e 0x194438807d018a)) (q (w 0x2144432c1850302 0x73c1ad87231026 0x2192428c39f0d06 0x204c0e7885101c6) (w 0xd6c1cf86830e46 0x14da411c8230db2 0x4fc32b88518332 0x3e407980090c7a))) (q (q (w 0x21c40c281830e7e 0x208c353872306b6 0x92c0cd871e8e7f 0x4f431586570e3f) (w 0x6140c0807d10e6 0xd6c2ee873f01ee 0xe7c34187231026 0x18aa39fc8230d4e)) (q (w 0x93412586db07da 0x178c2f582b69047 0x219e0fe869690cb 0xb0c4b1486b8b72) (w 0x17740c080ed0c7a 0xf1c04487650bd6 0xd6c03e862b0496 0xd6c0c1839f0d06))))) (q (q (q (q (w 0x3c4428863c8497 0x195c044818506b6 0x5540a1876f0d2e 0x92e125873f06b6) (w 0x195c03a871f0c55 0x5540a184a90d2e 0xe7c341835b0bba 0x1b7453684828953)) (q (w 0x38c079863d0b6a 0x214c0ae84a90302 0x92e39f835b0496 0x120e1cf886d0d05) (w 0xd5c254c2f505c1 0x1a5c43584830492 0x16d436e8a6d0b72 0xe7c341873f0bd6))) (q (q (w 0x92c353815d00ca 0x16c43fa86e082bb 0xe7c341873f0306 0x226c32b424b86b6) (w 0xf541b68485132a 0xa0441e86d91062 0x21ac34b86dd096e 0x16c437085b90b6a)) (q (w 0x1941cf86830bd6 0x1cfc3b781810182 0x92c04480830012 0x6020aec35b02ba) (w 0xdcc269424b81ee 0x120e1b284c086db 0x219238fc1fd0e31 0x54c0c1473f839e)))) (q (q (q (w 0x21461b783628feb 0x2082429c3731061 0x21c60e785e30bce 0x1bd412681a90d4d) (w 0xe7c341815d06b6 0x1a0c43886dc90ef 0x295c3704871873e 0xd94438c8710b5e)) (q (w 0x1a5c43d86d907be 0x54434186cd0cae 0x1dbc004813f008e 0x1b62441c35b073e) (w 0x1b341cf868310e2 0x5e422883650cae 0x4f4062815d06b6 0x1dbc44189fb10e6))) (q (q (w 0xd6c0bc8a2506b6 0x227c36f487182ba 0x1a0c43b850d1142 0x228436f4873873e) (w 0x222e1cf86831107 0x224622184570e25 0x3cc31e888b10e6 0x1fac0c3835b01c6)) (q (w 0x21ce370887106b6 0x222e438818706b5 0x22442d584d50a71 0xb1c15f86010a1e) (w 0x210444580f30c7a 0x5742f385dd0576 0x11ac25786e110ee 0x10d41e3835b02ee)))))) (q (q (q (q (q (w 0x61c0718864857f 0x21c41ad81cf057e 0xafe439839f0d06 0x38c1cf873f0d05) (w 0x1a9c0d182be895f 0x3cc31e84af0586 0x21c40c3835b02ba 0xeec1fc42bf86b6)) (q (w 0xf7c1ed836b0a1f 0x21961d380088e7f 0x105a439c5b1057d 0x111a43bc441138a) (w 0x73c2f185e70906 0x3dc43b86dd0966 0xafc25c853506b6 0xafc44188910b5e))) (q (q (w 0x18f4341887301c6 0x61c1ad80f3073e 0x21ea15fc87106b6 0x29c434b487390ca) (w 0xe642f388778b6e 0x3e441884b70962 0x21ec1cf837306b6 0x1a0a441c2bf0db2)) (q (w 0x1d2446d4891873e 0x21ec1ee88911106 0xafe15f86d906e6 0xdcc43d884911b5) (w 0xf7439a883a8e93 0xd8c1d183da8e6b 0x1cd41b9836b0e82 0x20ee0e784be8e6b)))) (q (q (q (w 0x179c1b283730db2 0x212626a88910bc6 0x7f42eb82810951 0x108c21085bb0dba) (w 0xf74223853f080a 0x22442f582df1092 0x3e407b80090e6a 0xafc36d835b1116)) (q (w 0x1d9e3b3835a8953 0x12f2424c267136d 0x214c36c81cf0966 0x1a5c2db84b70dba) (w 0x178c2f384d50952 0x222c07c8891073e 0x16ac3b344a986b6 0xdcc26847678576))) (q (q (w 0x71c0e788838db2 0x12a43b382b71122 0x38c43885e30bd6 0x12a61ad888b01f2) (w 0x115c36f82c9095d 0x24079863d0e6a 0x12a41ad80f901ee 0x12be15f86db1116)) (q (w 0x214c2588877096d 0xf7c1cc84af0db2 0xe7c2f384a90886 0xd6c44580f91122) (w 0x196c29b86a68953 0x1a6c39f89950352 0xafc0ae81890c82 0x1e5c2dc835b01e6))))) (q (q (q (q (w 0xf7c1b588710952 0x1bc441c889c857f 0x1db42d444af8de6 0xaec39844af895e) (w 0x197c14085378b52 0x17ac41784af0cba 0x1cc6216839f0bc6 0x1a6434ec8210d39)) (q (w 0x179c3a089950e62 0x201a398c3650bc6 0x18bc25984af0ad2 0x18fc31986430c8e) (w 0x178c2f582bf0e62 0x3e443980f301c6 0x16e41ad839f01ee 0x265422185b10b6a))) (q (q (w 0xf6c1dd8363085a 0x12a43cb83df06d6 0x14dc34542bf90e2 0x1a3425982810682) (w 0x19621a0c1cf0d12 0x1a1437486e5105a 0xd061cf85eb0682 0xd0433d81cf0d31)) (q (w 0x26541b1842d057e 0x3dc07c887301c6 0x16d42dc835b073e 0xf7c221836b0b62) (w 0x12a43cb83db0776 0x3dc07c886510e2 0x21c40c3835b0952 0x174c4d842bf86b6)))) (q (q (q (w 0x12a60fe82e08683 0x17ac17084d902b9 0xa041cf868303fa 0x16e434b85b50dba) (w 0xafe15f84af9026 0x10fe0ae843f06b5 0x134a26cc5eb05c1 0x12ba29bc0170032)) (q (w 0x174e1ad82bf10de 0x73c34e8811057d 0x16d42dc85e30bce 0x1a1c4e088d28c87) (w 0x265432582ff104e 0x190c33d86890d1a 0xe7c2f185e70bba 0x16c42da85b9095e))) (q (q (w 0x1b8a23cc479090e 0xbfc413886d1036 0x26540fe83c10cb2 0x1a1434c86e906c6) (w 0x1941cf85dd08f2 0x109c24385b10b72 0xdac1b2817b13e2 0x112c257845107a6)) (q (w 0xafc0be85d3081a 0x20f223cc15d06b6 0x1b6444882bf00ca 0xd7439d89e68ba7) (w 0x22440fe85d28bbb 0x178c2f384828ba7 0x152a241c891039e 0x93c36d83e51406))))))))) (q (q (q (q (q (q (q (q (w 0x8cc2f1c8910492 0x1144227841f06c6 0x1b7425981cf0906 0x17742e986970b6e) (w 0x11e4448862b0db2 0x5f403285e70bd6 0xafc257807d02ba 0x1f8c1b1447986b6)) (q (w 0x92412785e30db6 0x12bc03e862b1122 0x5f42278451083e 0x120e0ae835b057e) (w 0x236c2698561096d 0x5740be847906e6 0x5761ad82bf095e 0x8cc25783730905))) (q (q (w 0x71c03285e70bd6 0x77415f889102ba 0xd6c044815d073e 0x3fa0aec2bf095e) (w 0x1b6215fc003000e 0xe1c1ee435b839e 0x1a5a1cfc3e9126a 0x16c437085b9087e)) (q (w 0x133221fc15d0e46 0x136434b447989ba 0x1c8c448886b0b72 0x1a5c140843f02ba) (w 0x1c8c2da86dd0b72 0xbec170415d82ba 0x141213dc33104f6 0xed41d542fb8966)))) (q (q (q (w 0x120e11581c4887f 0x60a257c38506fd 0xbc412344d9827e 0x15522eec01f0ba7) (w 0x139c2a345e38966 0x1ac03686248bcf 0x19a403386288c87 0xcb433e46298c86)) (q (w 0x19ee18086568c87 0x19f607880870309 0x246a0a7c14f0f19 0x17ac2384685866e) (w 0xfc4a946878736 0x19ba344c2430482 0xd5c0d3868b8672 0xb4416581c5060e))) (q (q (w 0x1a7618381c48d1b 0x1a34391c3310d2d 0x1a3412987628d1b 0x198e19b86628e63) (w 0x1cd617985b70519 0x21bc24486870cfd 0x3c42d981850f0a 0x50434080090c96)) (q (w 0x1cd4096815502a2 0x71410b878f0cc6 0x1e2439883370cc6 0x1a341a783490662) (w 0x1d5a325c2d10596 0xcb438e46638672 0x1a1e1ff85568cff 0x11de23b8421082d))))) (q (q (q (q (w 0x22346c2570d11 0xbb4120471d810e 0x192e32586a68e63 0x1cfe076814d030d) (w 0x23523a0c0810e39 0x81438e47578966 0x1c7612b8241048a 0xdea3b3c1510011)) (q (w 0xcc4347437b930a 0x7ac0f282408f0b 0x1e3e1cd83ce8f13 0x48a3cbc4210825) (w 0x145453b4807804e 0x204e04381869023 0x8fa325c32d0c95 0x1a5a11fc1eb03ca))) (q (q (w 0xcb43c2481b8f3e 0x20b609e824a8f0b 0x1d9a1e5c40f0795 0x6140c180f701f2) (w 0x92a41cc723105f 0x1d0441c424b829a 0xbca41cc7230496 0xd3c16c82990542)) (q (w 0x24104823f0486 0x1c8c32580f902f2 0x1c2211fc7411072 0x16dc123887f003e) (w 0x24178818702aa 0x1d0411f818702a2 0x384225423f8e46 0x204e07c881281c3)))) (q (q (q (w 0x3dc32582ef01c1 0x1c8c10488130012 0x1ad43f587f281c3 0x16e42d986cd0bd6) (w 0x3dc0c3808d0e46 0x204c00480e107f6 0x1c8c17887230412 0x3840d187a481c3)) (q (w 0x92c3a0882e81c3 0x8e4176835685df 0x1c8c07082ee8c97 0x61c116876a81c3) (w 0x8fc391814d01ee 0x1942f585e90f1e 0x31c2288365030e 0xd2c07b814d05e6))) (q (q (w 0x8fc39180e11072 0x1e9439185b90d9a 0x27e42d189ba81c3 0xbbe2db8416847f) (w 0x3842f5c3370d05 0x3e400c818681c3 0x113c20f82ee8ed7 0xcdc34042ef88a2)) (q (w 0x1e3e43a86ba8d03 0xbca409c5b30e45 0x1cd2417c18314de 0x1a7241cc2f3017e) (w 0x2074090469d860a 0x207607880250252 0x48241ec30506a9 0xa1c179486b83da)))))) (q (q (q (q (q (w 0x9640e2830510db 0x60a437c23904a6 0x1d040c14871829a 0x6c2e948738bd6) (w 0x1d0400485eb030a 0x21ce43981510bd6 0xc141ac81e50389 0x21de19686a490eb)) (q (w 0x21ca43fc32d0d5d 0x21d4120487190e2 0x1c417830710de 0x6043d285eb10e2) (w 0x1e943258873029a 0xd62325c5eb10e2 0x12c4282482f85a6 0x192e325868a90df))) (q (q (w 0x14dc438c1d50489 0x21d625b84cc90e7 0xd741fb488b8b6e 0xd841f943f587ea) (w 0x914020820e87ef 0x7ac0f281bf0f12 0x224601581228f13 0x217244dc30b06a5)) (q (w 0xffc4a5485d81d2 0x227e1ff8558913b 0x15d42eb82a10b4d 0x22ce1f883629143) (w 0x12ea473c4dd0ce1 0x141be48f98b12 0x229a487c41712e2 0x139426648a78be2)))) (q (q (q (w 0x246e02381609223 0xc9a48ec07f07b5 0x24ca192c3250386 0xc9e47f837f076a) (w 0x1a9a3dac7b50dc1 0xc842eb475b8eb6 0x7c533492b92de 0x254e1c684f29297)) (q (w 0x18f24aec2190481 0x1b0c4b1c6df08aa 0x111c1c388fc9383 0x94c18d8352938b) (w 0x2796020824093af 0x260a4f3c3d306f9 0x21439e49f18632 0x27964f282448e7b))) (q (q (w 0x9b4501c2670389 0x1e2c2c888e6945b 0x7bc0f482448f17 0xe7e1ae839e91cf) (w 0x1f5a51ec4e90ff9 0xc241aa47d78102 0xe240174a5785aa 0x6560ca866e94bb)) (q (w 0x17b2535c0d10255 0x14b43954a6d8a5a 0xd741b0846694df 0x181e111860694e3) (w 0xd0249ec4411279 0x31423b4341885a 0x6560ca86a688ef 0x2902522c1ad1489))))) (q (q (q (q (w 0x6b452b4a738362 0x1d4e2f9875294af 0x179a29dc5f10a75 0x17bc4124a7587d2) (w 0x209e2f88826904b 0x2342502c4a31409 0x129431148d1894a 0x11be253846e8c47)) (q (w 0x24024c5c38b1315 0xe2c5034901894a 0x296e19e8a5a940f 0x94239ec0030e79) (w 0x70440e42518bf2 0x28f60df8a3c903b 0x201253cc5ef1179 0x17cc2e148058bde))) (q (q (w 0x29ee25184728b87 0x249a53ec4a308d9 0x14844534927865a 0x20862948820914f) (w 0x24fa197c32f0e35 0x161c534471b8bee 0x24c0018094927f 0x3f400281008127)) (q (w 0x3f62518436812b 0xbba080c45b1395 0x14b452f42ef8b72 0x116e002881c886f) (w 0x24a240ec52b11a9 0x2343fc49cb894a 0x20862c488208ff3 0xcba251c4a31419)))) (q (q (q (w 0x87428e432f8bf2 0x11c23d83aa941b 0x25a600a896888f7 0x152252fc4891049) (w 0xc4a04a698b46 0x7c2638a4c9283 0x2a0618b835294ff 0x124541c21d041d)) (q (w 0x9044f28a82950b 0x2a1e1ae851e9507 0x134a2b1c563096d 0x2a1c2784a8987a6) (w 0x2a2e02485fc950f 0x13ca546c0450d11 0x1362279c4cd130a 0x68c4744a8f8102))) (q (q (w 0x29260d18a4891d3 0x2a4631583e30d69 0x22549c3ff14f5 0xdec2694a95810a) (w 0x1b3450286c286f7 0x15a43654a978dba 0x151c1e189349533 0x2a7607181869537)) (q (w 0x141a54fc4230895 0xbd43d64aa18736 0x1cc60f487309547 0x182552c3ed0365) (w 0x18141ee4aa78786 0xc140e24aa9848a 0x2ab6244861e9557 0x8aa1f1c3e30a75))))))) (q (q (q (q (q (q (w 0x94c4db4aaf80ba 0x2ac6211857c936f 0x1baa559c4b30ab1 0xd4a375c6ef0ad2) (w 0x26ca55ac2d304b2 0x6bc1ab49b3885a 0x11441c28880956f 0x109c2d443858896)) (q (w 0xe2c2d54ab98ae6 0x93c3124abb871a 0x2a1e54387fc8c4b 0x2af6020804907b5) (w 0x13942d3861b0b55 0x15a42e0461b85a6 0x1fc255fc50d0be2 0xb4c2d342c98592))) (q (q (w 0x2b0e16681c49583 0x2aa2560c5a71582 0xcc41724aa9811a 0x12cc2c8889685cb) (w 0x169a562c52d112f 0x1ac3484ac78a82 0x7f4032862707b6 0x189e19b822f0466)) (q (w 0x7fc140813305cd 0x72434c86590dca 0x189c19b81cf039a 0x1b4c44b86ce8c4f) (w 0x36a313c52d0c4e 0xa3c0e282ab022e 0x7141488626822f 0x2ce34181170166)))) (q (q (q (w 0x245a08bc12f0ca9 0x2ca313c5890966 0x13542d885af0492 0x25bc4ea84dd0a8a) (w 0x99c55c85a709ce 0x175c2d488fb04e2 0x1eb42d9835306aa 0x225e1988a6e8167)) (q (w 0x2ce1a98ac70165 0x266a21bc4b3086d 0x15d40e24a6f89ba 0xd4c13388fb0166) (w 0x12a619884a88167 0x23ee18b831b0389 0x172c2d34ab98166 0x2ce55c80b309d2))) (q (q (w 0x141a2e5c5cf0a91 0x1b3a55cc1fd0a5a 0xe6c3664ac78966 0x45a565c6b51593) (w 0xe6c30941178276 0x2b3e28a81c4959b 0x2b4605982cd05a6 0xcdc2c881cf1099)) (q (w 0x2b564a280b295a7 0x26c1f9808d0365 0x140ed892b048a 0x2b660ed89e495af) (w 0x187c3624adb8012 0x4cc2108adb11e6 0x1b3c24386590936 0x217256ec6e51256))))) (q (q (q (q (w 0x7dc1204adf8662 0x1c743354ae1838e 0xacc15a81c701ce 0xcc442e82810662) (w 0x18bc44e86388e3b 0x1b740ae871d0c76 0xd8c21088f30fc2 0x25f456e8adb1256)) (q (w 0x1a5c2a583bb090e 0x1a0c1dd835715ae 0x168c2d985d70b62 0x25f42a5859f09ba) (w 0xb4c16a82bb0a92 0xc6c2d782670166 0x2aba38ecad115aa 0x164437242118422))) (q (q (w 0x3ac07386388fc3 0x163456f86968c73 0x1a4c56986c490bb 0x18fc56986328d27) (w 0x23f436e869310ba 0x6bc1f6849b0842 0x164425f463f8776 0x20ea349c6e5039e)) (q (w 0x163415a485d8b12 0x217434c889d8502 0x1a4e29683370d26 0x111c23d80ff030d) (w 0x38c225447b87be 0x11ec1b2837f0d26 0x84400180070106 0x108411683f30366)))) (q (q (q (w 0x24ac31f83bb0936 0xd5c26a84dd0b46 0x17242a4897d0a96 0xb5415d85b30b62) (w 0xc6c2d782670166 0x84638e8ad115aa 0x8442eb859f0a91 0x2b4456a82670636)) (q (w 0xa940e240b38166 0x15242eb82670423 0x10dc36e447b918e 0x266c24dc6970db2) (w 0x17a31fc683096e 0x17e0ba816f0072 0x142c0f582610c7d 0x794266849a8d27))) (q (q (w 0x18fe25b86830c7e 0x1c76198858d1099 0x21362c083311099 0x1b7a42ec0031295) (w 0x71c34b86dd109a 0x142c15d863f1506 0x4cc09d86488c7f 0x14b40fe8aa0909b)) (q (w 0x11ec349863e9297 0x11ee2d785b30166 0x18aa31fc3490b95 0xcc411841918322) (w 0x1a5c38f86d88d27 0x1a0c38fc52d066e 0x924130899b155f 0x11ec2e688c70a92)))))) (q (q (q (q (q (w 0x16bc25b85b30c7e 0x126c4c9871e88f7 0x11ec2e583528937 0x8b44cd849a88f7) (w 0x16bc2d98683096e 0x11ee23d826104da 0x17b224dc0670d25 0x7f424d463f82ba)) (q (w 0xfb42a6449b8a5a 0x12b625683ce9327 0xd5a568c0eb056d 0xcc41714ad58352) (w 0x2b760f581c495af 0xd0a56fc4290e6d 0x2852571c2c30326 0xb3c07d4ae589ca))) (q (q (w 0x1eea573c0070006 0x1b6a574c75b0aea 0xffc44c4aeb8a42 0x10401b84829133) (w 0x2bb612f83568907 0xd5a577c07b144d 0x88c0564af184ca 0x7544834af38452)) (q (w 0x133447384f2920f 0x1e3609e878c95eb 0x90a57bc07b0305 0x78c4cd4af9810a) (w 0x2bf609f88ac95f7 0xf6a57fc3a71441 0x17ea580c073074e 0x13742d34137826e)))) (q (q (q (w 0x24460e989109607 0x17cc582c3310685 0x8743fe4b0785f2 0x95c0e24b098e8a) (w 0x18fa586c25d1617 0x2c462f98b0f8662 0xb8a589c39b0a05 0xb1458342e3855a)) (q (w 0x171427d8470962b 0x2c5e0e3824089f7 0x16a258cc28115ad 0x2c762b88b1b859a) (w 0x2ada58fc5f10c7d 0xa643d64ab784be 0x8840b54b218536 0x2c9600b8a4c9647))) (q (q (w 0xd0a20ec41d0ad5 0x148458742e385c6 0x1bec28783da964f 0x2ca60d38a3e8a1f) (w 0x2c6a276c4ed0b59 0x9343a945ad8aea 0x2cae286894a9637 0x12f4260838109b5)) (q (w 0xcac157822e8703 0xf041b1422f8662 0xb82157c54b0fc6 0x130614082e18662) (w 0x4da26dc2711325 0x4bc58c4135826a 0x29b2596c2ff026f 0x144c1b14a6d8662))))) (q (q (q (q (w 0x2cc62b989dc965f 0x10762aa841d0ab1 0xaba599c6390cd5 0xbd458c42af884e) (w 0x153428b899c966b 0xfbc45945178a96 0x2b24cec5171167 0x279451a4b3780ae)) (q (w 0x1b1e2c086c6946b 0x144259cc5af096d 0xb141a146198c32 0x16142c586f09677) (w 0x2cf627089928b0b 0x194259fc08b0489 0x164c4784b418602 0x89c10f87449687))) (q (q (w 0x2d1e0458246968b 0x1ae2368c5210da1 0xba5a4c52b0a42 0x13942684395872a) (w 0x2d362f886da9697 0xfb4274826f0a99 0x80c12a8242969f 0x191443c863496a3)) (q (w 0x18e4074863090f3 0xb3c2d44639886a 0x3ac5024b538aea 0x2d5e28a854a96ab) (w 0x23c242bc53110ad 0x149c35c48f1858a 0x13ac2a64b598a66 0x2606024898096b7)))) (q (q (q (w 0x19da2fdc5fb0c2d 0xd9c41d46179676 0x1acc09986509677 0x2d7e26e85aa96bb) (w 0x2cda5b0c0eb0d81 0xf840584b3784d2 0xc002816096c7 0x2d9e1f68b3696cb)) (q (w 0x16a25b4c05902d9 0x292c48d4b6b8ae6 0x34c0b64b6d878a 0x9bc59e4b6f891a) (w 0x2dc602680a8967b 0x1b225b6cb6d02e1 0x16a22c2c5850d8e 0x272a363c2cf0ae2))) (q (q (w 0xc340e246c98b16 0xb1435e4b73861e 0x164c2c886c496eb 0x227e140889e8d8b) (w 0x2dde2a482270ff9 0x896191822502d9 0x2aca5bcc3bd0455 0x2ace1ff82810b16)) (q (w 0x169a3d4c7a90bd9 0x7f44864b7b8ae2 0x2df61138548921b 0x4e609c839d08e5) (w 0x1f821cec2170389 0x1c9c2f647e18b1a 0x2e062c386d496ff 0x19ca5c1c3170389)))))))) (q (q (q (q (q (q (q (w 0x6c41ab46258c4a 0x28c04e83c4970b 0x290e18b8a42813b 0x9d25c3ca910a75) (w 0x265a5c4c1c10386 0x1b43324b8b8362 0x161c34f4b8d8d22 0x6360c68656971f)) (q (w 0x1bb25c8c26706a5 0x99456a4b938b0e 0x3725cbc31b172b 0x2e660b58171085e) (w 0x2e6e0d7826506a1 0x274a4cbc1af132d 0xd3c59149d3863a 0xc645cd4b238632))) (q (q (w 0x2e761368a3c9737 0x24c43b083b70a95 0x2e864fe844e973f 0x291a5d1c3bb0931) (w 0x160c3724a47835e 0x162437846e58b02 0x2e9e0a58484974b 0x1d825d0c3731741)) (q (w 0x254c491898d15fe 0xdcc4dd89fd0e16 0x2e9437344f389e6 0x108c4b846e58dca) (w 0x113a385c3731246 0xc6c5c849fd86e6 0x2e460fe82e495ff 0x15ea5d2c3730e25)))) (q (q (q (w 0x1ff254fc855153e 0x6fc1368ba989c2 0x7422188b49757 0x9d61118274916b) (w 0x2eb60d689f106a1 0x1fd25d7c425024d 0xef457947f580de 0xd5a28cc51b0a32)) (q (w 0xc2579c26716fa 0xc605380ad071e 0x6021c7c3190f81 0x8a455347c1827e) (w 0xb9e19882e68453 0x4e24afc4a512bd 0x68457e4139894e 0x2a9e2c98ad0894f))) (q (q (w 0x2b8a30dc1c10c35 0x161c1644ad1865a 0x8be2f0822e95c7 0x2cea42bc33710ad) (w 0x163c48b4afd8a5e 0x2cee2998230922f 0x21122f7c5ef0b31 0x160c2cd4845865a)) (q (w 0x2b6e0df8ada96fb 0x1d3a30bc68b0c2d 0xce45534bb1834e 0x2276198889c954f) (w 0x26ba252c4a514b1 0x164c44c49af8716 0x163e2c78afc9133 0x243244fc593113d))))) (q (q (q (q (w 0x17dc422490d8662 0x2676134899c908b 0x2e521fbc35f07ed 0x643844a59860e) (w 0x8740e2470992d2 0x93e12783e295fb 0x297a1f1c4a70011 0x107c2424bb385fe)) (q (w 0x1b8c29786b8976b 0x14a437446b98dee 0x2a1e54387de8def 0x2ede36c852f0d69) (w 0x636315818d0cdd 0x1a623bbc3190eed 0x14a432c4bb98a52 0x2ef629486ce9777))) (q (q (w 0x195a5dfc6f50db5 0x94c1a94bc18316 0x7a42794bc38632 0x13ce4dd836d1742) (w 0x19b25d0c25906b1 0x12925e2c84d022e 0x1d0426c4bc78266 0x2f2e02482429793)) (q (w 0x238226bc4d716f9 0x6ac09048e180f6 0x6ac0b54b7d8196 0x49440f8120979b) (w 0x6d60da8030903f 0x2b7e2b285af15bd 0x1aa2031c3e500c5 0x1c45134bcf8a52)))) (q (q (q (w 0x1aa441086aa944f 0xd741db888e97a3 0xb925e9c93307ae 0xb41cb4bd585ee) (w 0x27741eb44eb89d6 0x2f5e294867087af 0xdfa5ecc1b900bd 0xfb45804bdb8056)) (q (w 0x1c2600287089603 0x7125eec04307b9 0x152a3bac7950eea 0x27e40044bdf9186) (w 0x2f86073864893f3 0x3ea47cc4b311f1 0x18e45994be3821a 0x1d841da89308c73))) (q (q (w 0x2cce17a82e09263 0x25524d9c9b31145 0x3dc4f0495581f2 0x2f9600183aa93c3) (w 0xd525f3c0f1107d 0x169239bc8150e6e 0x13744d148158b92 0x2fae0f18a3c97d3)) (q (w 0x2fb653784dd099a 0x175a5f7c1c70e39 0x10b42b24bf191de 0x8245194bf38842) (w 0x2fde1d583de97eb 0xca2527c0f9149d 0xca61ac83570fee 0x1932413c2f9104d)))))) (q (q (q (q (q (w 0x2cea5fcc6330332 0x2a0c2a54b3b83fa 0x2ff642b869897f7 0x2ffe00c8015089d) (w 0x1a5434888d10c99 0x2f8c2d448d18cca 0x23f41be855d089e 0xd0a5f1c5af1286)) (q (w 0x2b3436b4c018c8a 0x19a2601c6790d7e 0x2dfa602c66d12be 0x272c3344b7f976e) (w 0xbe46004c078cda 0x16bc3ad83310d4e 0x1fce0ae87f29803 0xfec3f9890b0d9d))) (q (q (w 0x250c2738bb711fa 0xcc424388d31802 0x68c0cf86b50eb6 0x5740c485af093a) (w 0x2e8e1fb8ba29217 0x16bc24e81a11216 0x2ffc09f80089217 0x25b40c28181081e)) (q (w 0x5742364c0181e6 0xbe44a4832a88db 0x300435386451293 0x242c24e84871803) (w 0x20ca604c5af0eb6 0x1d045e481851442 0xb625e4c1c304e6 0xf042a58bc90f62)))) (q (q (q (w 0x10842ae84990b52 0x13a427389c5081e 0x12742db8c091286 0x1ec62d788d31216) (w 0xa245f987370ac9 0x112c4e284c301ee 0x1cde2db85af088e 0x1ad43f98b810bd9)) (q (w 0xfec0ae852d0662 0x16bc24387b50e6e 0x157456185a88bdb 0x1a0c2f68943138a) (w 0x230c2a5826d04c2 0x242c24e87b1071e 0x30022f6c5af11a6 0x2f7a39bc5af0f6a))) (q (q (w 0x223d8c38f04e2 0x1cdc4a189c5081e 0x234c2f684a70f62 0x293c2d7849d090e) (w 0x202c22545ed9216 0x12641fb8421094e 0x242c52785ed0776 0x16bc37085af093a)) (q (w 0x1a9c3c089488bdb 0xbe430986168e6f 0xcc4295839b0f52 0x2e04494461782ba) (w 0x57419886170f53 0x1fcc42b86ce8c2f 0x152c34182490c52 0x21745ff83c11066))))) (q (q (q (q (w 0x10845f184990006 0x139c4e283fb081e 0x234c35a86171286 0x1d6c0c485b7090e) (w 0x19ba3d8c5ed0b5e 0x1ea4309cacb0c26 0x16a23d4c15d0662 0x10842ae8499117e)) (q (w 0x16bc4698943138a 0x21743da87a890bb 0x17b424387b10d6a 0x1a923d4c5af1746) (w 0x152c12487f30ea6 0xfec21084990782 0x1ad430b8943138a 0x1d6c5d188d3090e))) (q (q (w 0x185e2d785ed032a 0x924349c1fd0d25 0x1a0c31487538a5a 0x64433747b184c2) (w 0x291451641918c7a 0x230c3d8854a90bb 0x12743d48617071e 0x1b842d78ba30bda)) (q (w 0x2b3436646178b5e 0x1ec616781c48f53 0x1cde2d7875b0e6d 0x225a3c5c78b180d) (w 0x98c341878b00da 0x12641e0854b0492 0x1cdc4a189c50842 0x185c198848711a6)))) (q (q (q (w 0x17b435a85af0eb6 0xd943d48c048e6f 0xeec24c8421088e 0x121c35a873707c2) (w 0x71239bc5ed0b5e 0x22ac3fe878b83e6 0x9c45238997035e 0x1cdc60147a98b5e)) (q (w 0x121c2f686170f52 0x18aa2f6c5af093a 0x209c36d461784a2 0x17b424387378d4e) (w 0x184e30986cc8f53 0x1ea62d787a90dc1 0x1824315824f0d05 0x1b6c004813f094e))) (q (q (w 0x68c52786b5104f 0x1274243861313c2 0x17b43d486e10b5e 0x17b62db86970b5e) (w 0x2522309c7370dc1 0x1d6c35383bb14b6 0x16bc24384990dc2 0x121c30985ed084e)) (q (w 0x62c33346138b5e 0x19ba0c5c64f0c6a 0x121c3668acb119e 0x64c317473782ba) (w 0x22fe0ae89188f53 0x292452285a308d1 0x234c157826d038a 0x68c1c7835d0776))))))) (q (q (q (q (q (q (w 0x109c2d7849d0932 0x209a2f6c6130bda 0x4b40c080f701f2 0x1b3435a81a3094a) (w 0x121c2f6849d0dc2 0x17b639b86130b5e 0x1a5a309c2cd1491 0x12622f6c5b70bda)) (q (w 0x242224cc35d06be 0x67431547378ae2 0x9b4417419d8c7a 0x233e29586a2904f) (w 0x21a2485c52b0d65 0x129435a48698776 0x250e45581c49233 0x252635685830d51))) (q (q (w 0x20ba4cbc5910d6d 0x1ea2452c2d3114a 0x143436d47a9831e 0x293e03588569493) (w 0x127a561c2d11741 0x2f1c32b449f86e2 0x195c0c7866e959b 0x14ac35a418f8d4e)) (q (w 0x32c07781229743 0x2c1617b8b049747 0x1ad24e7c35d139d 0x2f1e3668acd959a) (w 0x20725e4c19d0d4d 0x7f4341481d83fa 0x624576819097bf 0x2fce4268ad697c7)))) (q (q (q (w 0x2dfa600c9770321 0x6643244b7f82ba 0x62e0c587a90c62 0x16fa318cb410d7d) (w 0x2ea22f8c50d0be2 0x1eac4e547a9837e 0x5043ff4b418d6a 0x2ea62c886d88fff)) (q (w 0x134a5a5c1d31695 0x1b82601c37903aa 0x6b416e4c059492 0x2d365a686e0980f) (w 0x1bc2604c78f0d79 0x1af2378c5870b1a 0x14ac35f4c0b8a56 0x11c60ae8470981b))) (q (q (w 0x10f221dc15d0875 0x57421c443d82ba 0x11ce0ae84728873 0xf221e6c15d0799) (w 0x5741e743c982ba 0x244e0ae8912879f 0x239253cc15d14f1 0x57445e48e582ba)) (q (w 0x13ee0ae84fa917b 0x24a2536c15d14d9 0x5744c7492982ba 0x5760ae84f8931f) (w 0x270a27cc4e91429 0x285c27c49c3859a 0x2cc0e084e905a6 0x10e62ec8438942b))))) (q (q (q (q (w 0x10ea45fc489117d 0xe6c45f4a178c72 0x176c1b383ce917f 0x23fc001843e981f) (w 0x3a421c4327864e 0x304600b81da8873 0x90a609c11705c9 0x1b02592c241164a)) (q (w 0x10f22c7c6cf0b1e 0x176c11846c187fe 0x5438446cf8bbe 0x270e4e187748e13) (w 0x269260acbff13f1 0x2ec409489610132 0xb5422f80f3034e 0x17942ec82e28133))) (q (q (w 0x2d7c1528ab085c7 0x1340b649619212 0x306615282d8982f 0x2fae26e8beb1115) (w 0x16ac2d484e7138d 0x306e04f8276938f 0x295260ec22702e1 0x139c2a64c1f8a2a)) (q (w 0x308e2b989089843 0x309649282231195 0x309e0b686f90255 0x30a609186f90161) (w 0x28a2615c5330c7d 0x1cc5b84c2d8102 0x2a360038a8c96e3 0x1640b6811b0161)))) (q (q (q (w 0x30c60d38180985f 0x2a52619c07116a1 0x1f441ef4a95968e 0x12a61ac23d0fa3) (w 0x193a031c3db00c6 0x235252fc6a514be 0x114c07e4c3783ee 0x30ee2e981869873)) (q (w 0x174e2e9801f0fa1 0x11b261ec0a507f1 0xa045a1446d890e 0x31064df86aa987f) (w 0x11ca621c4530875 0x17ec2884c458736 0x17ee1f0895e8a23 0xf6c055803d0451))) (q (q (w 0x8a62e4875a8157 0x3cc09380bb01bd 0x112a06fc1bb12da 0x71407b87db0176) (w 0x1f6c0e24c47827a 0x16c420b844b02f2 0x37c0cf8c4701ba 0x32c3df40df8eb6)) (q (w 0x16c1e283a30012 0x8a406f81b70372 0x37e57481c50e1e 0x8a6315849b0cdd) (w 0x1a0c12485b30d2e 0x12a24dc75b04ae 0x1c7a3dfc8dd0746 0x1d943df47db8496)))))) (q (q (q (q (q (w 0x88424d87db0012 0x95c10b868301be 0x1c3c1b1802f038a 0x139c274854115d2) (w 0x16ac5af85a913ba 0x9241e3875b0f22 0x169457481c481bf 0x29d4273849b8a2a)) (q (w 0xbdc32b47658eb6 0x1aa219fc5df067e 0xd940c7833f1882 0x20cc4b88497011a) (w 0x16c40ed873d0bae 0x7142d982a10d2e 0x1c3c2ed85d91006 0x13544ec82bb0492))) (q (q (w 0xd8c28985470b3e 0x27743ad81eb0eca 0x225a19fc7bb01be 0x1a5c3dfc3db00ca) (w 0x175c2d98683076a 0x92419f8c1f04ae 0xd8c28985470b3e 0x27743ad81eb0eca)) (q (w 0x1d6c2d787bb01be 0x152c2738b2e81bf 0x1eec4ee80df0a9a 0x17e435340df8eb6) (w 0x37e06f833f8db6 0x3622fcc5d10eb5 0x112c2198109016a 0x1c7e411871e81b3)))) (q (q (q (w 0x1c7c3548ad30d55 0xf4c121871f8d06 0x2b6c38f47db8d2e 0x71415d82d901ea) (w 0x101c3ed844f0d2e 0x87c10c85f901b2 0x14544958c1f0622 0x22dc1af82a1038a)) (q (w 0x16bc2b985a90576 0x37c19f87bb1846 0x2b4c36e40d98eb6 0x17e634183118db2) (w 0x1a5c00481db13ca 0x150429f85b30e1e 0x169420384210bae 0x15cc2d482bb116e))) (q (q (w 0xcfc3dd8c230b5e 0x26fc36e471f8eb6 0x1c7c22383650db2 0x169426a85af01b2) (w 0xcfc3dd85731846 0x1d6c2ed85d901be 0x16bc44e86dc81b3 0x18f43378a5b01ce)) (q (w 0x264206fc45f0eb6 0xa5c1fe856b058e 0x15642aa889d042a 0x12cc1408b1905ce) (w 0x39c36686ab0276 0x16f42ec85b10b5e 0x276435486670eb6 0x117c31a899f067e))))) (q (q (q (q (w 0x37e2ca80d901be 0x61a10acc1f04e5 0x28ec04684a10886 0xed43df437586ea) (w 0x1a0c1398c1f0bae 0x9242ce84e906ea 0x27642a5854701be 0x1d6c4cf89dd0a26)) (q (w 0xb7c06c833f08ae 0x37e2d9875a81b3 0x1eec06f80d90d2d 0x1a7c2fb868e81b3) (w 0x27742b985a486eb 0x2af451b43fd8a8a 0x85e10b875b0943 0x85c19f83fd0eb5))) (q (q (w 0x8640e242178f76 0xff62d482a1116e 0x15ae36e8a0b0cad 0x1d6c06f85af0d2e) (w 0x21454547bf890e 0x1f6e105820f0006 0x1b0c1f4896f0f7d 0xcfc3ad86cd01b2)) (q (w 0x145410c85d68f7f 0x208c2d987da9047 0x27742b98c230f7e 0x1eec06c875b067e) (w 0x139c1d588fe8f7f 0x152c2a68abd0a26 0x85c3df833f1196 0x85e3dd80d90eb6)))) (q (q (q (w 0x1b723dfc2d70f61 0x2c5c25e4991987e 0x12cc19a81fd0d06 0x176c2ec86dd0cae) (w 0xaec4c8866e946f 0x1e1c5c886829323 0x24ac4c886570266 0x16bc2d482a1038a)) (q (w 0x152406f84e90d2e 0x1b3406c86c3042e 0xf941b185730f26 0xbd43dd83e90eb6) (w 0xf941b1857311de 0x85e3ad87bb07d2 0x1a5c243896f0ad5 0x23bc06f85af0bae))) (q (q (w 0x1d6c1f283630ae6 0x364361821707d2 0x278a10bc7bb0d9a 0x139c4a7456b89d2) (w 0x152c465854d0a26 0x307c15081c48f27 0xc9c2eb48ef8eb6 0x139c26e85410b3e)) (q (w 0x2ba42d243278f26 0xc9c24d8546929f 0x15ac3ad80d911de 0x16aa24dc7bb042e) (w 0x186421b49918a82 0xaf636e82c1057a 0xc4415e8ab30d55 0x71410982570d06)))))))))) (q (q (q (q (q (w 0x16cc2d486970aea 0xeb436186cd0db2 0x23fc274894d0756 0x264453a89250a8e) (w 0x85c3c9849b0f22 0x3643ad85bd0a6a 0x4c423942178f76 0x85e10b833e857b)) (q (w 0x17e2160c56b0b55 0x10de15d86970f12 0x85e3ad85b1042d 0x23ba24dc5b10eb5) (w 0x281a2b5c7bb0ad6 0x10e230cc2170936 0x8ec43a443987fe 0x10a458188030b5e))) (q (q (w 0x2494612851306c6 0x23fc1ed879309ba 0x85c30c87bb0936 0x132a355c75b01b2) (w 0x1d6a3c8c4dd1672 0x3f436e48038b5e 0x114c3c883651006 0x126c36680d90d86)) (q (w 0xc423c8c2170eb6 0x19bc3c386830586 0x21d6353863d146e 0x87c34b854909aa) (w 0x175c49580df05ea 0x18643ad85151046 0x23fe36c82170852 0x21d2000c00d0001)))) (q (q (q (w 0xbd418f86970fb6 0x15140e285d701be 0x169c26a84e90a7e 0x172a006c6d90eb6) (w 0x1d6c15081c503d6 0x2a0c608824281bf 0x1a5c3ed85f90f12 0x37c2eb85430b66)) (q (w 0x23fc00682bb0b46 0x10a41f284630df2 0x85c355879113ba 0x16bc3dd875b01b2) (w 0x175a006c33f0eb6 0x151c2ce84e9042a 0x1d6c1f285130f26 0x37e24d821701b2))) (q (q (w 0x29ec00e812d0f4d 0x210aca3b095e 0x281407e829501ca 0x16bc36e84b307fe) (w 0x11841d5863d006a 0x176438883e50836 0x17dc229875b0b7a 0x364361833f0f76)) (q (w 0x3436c849b0d9a 0x19ba000c6a7042e 0xc7c10a8657057a 0x16740e283ff0bae) (w 0x151c12b825d0dba 0xeac1db80df0b5e 0x2754000894d0f26 0x1eec19f86c30d9a))))) (w 0x186410b80d90eb6 0x600683990936 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035941726634770561),(16,64987400504012844940984455),(22,954875282531164297),(24,435805674616520401644369838214),(41,58337054090517623562469515),(47,544755279439118145865691332752),(49,40047192331988312521137636160897663115),(73,927837191354318991),(74,117658348617879),(76,616566683046265496742223143065),(78,71334740848004539675189385),(85,586846450401634976841080094856),(89,139104932995265),(102,64383048328715367900954771),(112,118209916428351),(126,517963990832963654),(128,9187568539678377894089),(139,981870484633411611),(154,1751932692720738310),(155,517946946456117277),(156,50033282244619),(167,986376289995923603),(173,981886983952629915),(174,316950433342874389716207886418),(178,121508115734677),(180,121508719665298),(197,864778000343957537),(198,86871888756769),(199,105563720744993),(200,86871620321313),(202,105563720646689),(206,83572547919905),(218,31905042018923835169517312246325280902),(222,218256548134952),(255,1918673076490464280582),(264,134702590951592),(274,41875144472763757057525538908229812372),(276,711647909921554479),(279,37783322480813119176564778),(287,75264155684704447117074579),(293,968376734960574611),(295,563012081130266641),(296,4612194960923368357905),(314,8855504605810728960144),(317,68723436593194),(319,2176945508470663233542),(324,869296994677686418),(343,1085489020795486384),(351,117657945956491),(352,9187564043775399035049),(356,4464643538426658078745),(368,32989308665898),(369,4390617856507960885274),(370,32989308600346),(371,32438948806682),(375,968382784086392978),(381,517974437535735850),(392,1089997557620736047),(402,1135012671898730652),(403,42041886283446800654808606618464780473),(404,623996740321928744308330168472),(405,562985691509096496),(407,508942495779250208),(409,702630265306341402),(410,270248416054075421),(415,16107700353),(416,134706416558269),(429,15435423783),(438,1040455773166624934),(442,1116998273187455034),(445,8523413693231168536710),(448,7301964598591474088643648282755110),(450,995413729243398294),(455,1085473624679514269),(458,1049431081818857606),(462,98967926169768),(463,1135039611141693582),(468,986406526632845459),(471,60479716958285),(472,138546049204298),(484,495439944778072134),(485,73450730012249808406995078),(486,495439944778072078),(487,495439394686681102),(491,1085484072322023622),(497,716158662213771398),(506,131955422773392),(507,117112015798416),(510,1121530462130905259),(526,921064870356481043704182112306),(539,1089997566144618665),(540,4759777935007897280537),(541,531473140380385302),(542,531472590289027094),(543,121510666264714),(548,7933045819780329840787),(557,55616823422433217888854151),(561,136903761952921),(562,136354006221005),(566,121502142447690),(567,562999986703556637),(568,50583642390554),(569,50033282596890),(570,8892375591904674709648),(571,133055739748507),(572,1121528813870399654),(573,139104396050625),(577,71333560143779537324466315),(588,138553297944777),(589,14698414209),(590,138553297944732),(591,968386083560824967),(592,1139525068826968235),(593,517964540790104138),(594,50583642431514),(595,87421711687819),(596,32989308665903),(597,48384350666783),(598,4058639521273291726862),(599,1035947225669755014),(608,63225945612330),(610,72846377854976078946623630),(619,4722911480553876947000),(620,720663362090942603),(621,1085495067438227601),(629,4888595568657767060404891605606545),(630,9187577545777181294761),(633,74962330121229603585056975),(636,1121528812863496361),(637,38690238328067758502535194),(647,8855432564711244300430),(648,307042983687456023622700843014),(651,9187564032779745624237),(652,9298240007363049431182),(667,127008760782983),(669,68727060693040),(689,1859763),(693,8892267497816298299521),(694,1139547611231748312),(706,136355683942519),(711,69521278372084815812485167),(726,1139547609419489461),(737,563013731270271036),(745,539804425939461355639653089415),(750,7342646410684390293639),(753,531488535422492722),(755,1121528814205796553),(757,1425471),(758,1094496220117393614),(759,4612231018861271253048),(760,68727262290012),(764,1089997565338279992),(765,114905072656454),(766,8486466158039661658246),(767,213308745809960),(768,224853617901608),(769,216057524879400),(770,136355079839911),(771,15906513073),(772,788217906391629963),(774,7121253952754528780334),(775,74962256090988549654396966),(776,66524815966246),(777,1121502422235340957),(779,5313225305308541706272),(781,9298280542513239957673),(783,517964540790104090),(784,4353823448651654381593),(785,463920795237351503),(786,8855148803289835233310),(787,517971138665177167),(788,927828394320977935),(792,9298086840439994327101),(796,117658348617751),(799,70376663924798),(801,12886327359),(802,136349642924089),(805,12550668351),(817,12483543103),(829,85770296107069),(830,788217906391621767),(831,12886196287),(832,119858445107263),(834,12483674175),(835,4353954082180255375410),(836,792729753094414482),(837,1294399),(838,8892118868581959295122),(841,495428397825384462),(846,106115557187752),(860,131956832059503),(864,4353949565386219896854),(866,15436791927),(867,1121529912375025817),(868,4722884446860411002942),(871,580990743364321294),(872,131956025974874),(882,136355684073591),(885,9298249016208954138736),(888,16644980855),(890,95667176218673),(891,138553901154415),(892,14832836817),(893,113813011112078),(894,131956831797359),(895,33247747651866065744683025),(896,136354877808745),(897,102260688543771),(898,1117012018828288152),(899,119311441690777),(900,1089990971020664967),(901,74055635715979087561023695),(902,576527280542384184),(903,972895730972352647),(905,977397681265098894),(906,116562259992721),(907,954876934080757899),(908,4058747601065802588202),(909,596758433233301061579059953696),(910,63225878478886),(911,534855084593351913808546201729),(912,16108011631),(913,1523775),(914,16644751479),(915,16644882551),(916,8486290489062865330310),(917,4058562951831812956174),(918,102266258858047),(919,8043712770668483002454),(920,8597034021494373867689),(921,936862535705477259),(922,6936818043812565958802),(923,9187573055923462799541),(924,98416425255046),(925,118211527385238),(926,968388282986913931),(927,842260551761551502),(928,96217938935951),(929,102266997989527),(930,1121528814205984944),(931,8707403696325689606190),(932,1040449725315334286),(933,1121523864993988761),(934,869296444452176025),(935,968361891486441614),(936,932341340871843994),(937,97310738866190),(938,1085473625417785504),(939,4243246589543164010538),(940,120407060603014),(941,16913006721),(942,102814874558598),(943,76169447916704787734986908),(944,1040449725382910154),(945,106115288629401),(946,616566985314676953786736771201),(947,842260551895761030),(948,113810124955694),(949,968383331963191431),(950,833230806410641430),(951,120407194820742),(952,4353949549441421983766),(953,136353267245134),(954,7121253956603356496011),(955,869290946961080477),(956,1139516820342284448),(957,139103053766856),(958,1121530462063755417),(959,16643530809),(960,16644571193),(961,869293696008708264),(962,12886425663),(963,932341891634380959),(964,102266997956777),(965,128105521250476),(966,720663362091032723),(967,9298248997517256466510),(968,75264524642099520391479425),(970,106114953126063),(971,995415378779332754),(972,842269349062525062),(973,842267148361449518),(974,932332543839166598),(975,102815008776326),(976,788217356300238987),(977,842269348257251467),(978,1572927),(979,932341340804694166),(980,1135039612752101545),(981,2031735),(982,1085473625686343855),(983,932353985255563403),(984,1121498023584923801),(985,9298028305192797995054),(986,16913465473),(987,16644964481),(988,842259997576028190),(989,16644571265),(990,64987400652645378418655366),(991,136901614207129),(992,720663362091008139),(993,1139543209829310624),(994,131951999442974),(995,8929260079443331440723),(996,113260301770782),(997,1134992872366907451),(998,842269348726947979),(999,864793938631483456),(1000,981898531508961418),(1001,66196252509633430609363084),(1002,119857236664347),(1003,842269899086880907),(1004,932347939015483531),(1006,118211795427475),(1007,9150670557827942449320),(1008,16242229367),(1009,132505715417264),(1010,8855414550312466382990),(1011,16107552879),(1012,1425519),(1013,138553096110173),(1014,8892371093803075444872),(1015,131955691233424),(1016,4353823448651654283289),(1017,50583642456143),(1018,986376289995858059),(1019,136351858401432),(1020,8043712770123626700938),(1021,132506721845357),(1022,1135039612819210412),(1023,968376734893449369),(1024,8080646800016091431062),(1025,16309026945),(1026,4612231017210325770269),(1027,65289410570967669760229511),(1028,65289669010057027776749704),(1029,968361341193633926),(1030,118208171532426),(1031,4058562951831745773582),(1032,9335169526511208620205),(1033,2072639),(1034,1139547610493460696),(1035,8596759265629327753272),(1036,9298275992726473170974),(1037,87421577379898),(1038,441402796563456047),(1039,455612715245090992391564951686),(1040,63228831383590),(1041,9335151512112028033195),(1042,563016481593065532),(1043,1121528811319795872),(1044,936862532081139847),(1045,4612231018861203963954),(1046,968361891486474387),(1047,1121502421899878560),(1048,1040455772025503878),(1049,837765749099577482),(1050,752166013118119958),(1051,837765749099683982),(1052,6936818043812565958807),(1053,4353927054535982366767),(1054,869297544769216672),(1055,932333094467453063),(1056,136350247673913),(1057,8892393606303452627088),(1058,66524815949856),(1059,4353895506245692309551),(1060,1085473625619234989),(1061,38688024583653332080656413),(1062,711654509138894875),(1063,864777997994369054),(1064,1040449725651321031),(1065,8523413693780991524998),(1066,1117027414004408500),(1067,56628070440974),(1068,531455545710993433),(1069,4464643524681957367833),(1070,1085473624947925145),(1071,680108419080192038),(1072,103915594293390),(1073,96218677321870),(1074,986402131471908998),(1075,12482633771),(1076,132505983885488),(1077,55617118610871343442477204),(1078,6936818044362321772691),(1079,124801952612394),(1080,1040428282691043463),(1081,1040455770549117063),(1083,119859653066815),(1084,136352327991353),(1085,1040449725315760270),(1086,7084252354570109820987),(1087,138551351017535),(1088,121510599164104),(1089,1044953324942835814),(1090,936862535503962271),(1091,1085485721589465289),(1092,118211594494102),(1093,127558852501670),(1094,8855301946026721869968),(1095,9150670557827942711496),(1096,65289410570967669760229521),(1097,9298280542513307254996),(1098,950347492976935059),(1099,32438814629902),(1100,522480784801194043),(1101,1139516821147680944),(1102,63225878478870),(1103,517967839324987451),(1104,9335174027362191507637),(1105,9187577558973267247304),(1106,1121515067424448672),(1107,68727060889680),(1108,932356186829086879),(1109,106115020226720),(1110,720663361889640587),(1111,106115221528736),(1112,4722929492202801815581),(1113,132505379938449),(1114,119310837670039),(1115,136905573990569),(1116,869290946759630990),(1117,4612095881731566354463),(1118,576527280475324478),(1119,562999986502459421),(1120,4464404833902378024992),(1121,138554371711148),(1122,73752592532275843088703636),(1123,1085497268139204777),(1124,68727060840522),(1125,1121528813870252208),(1126,869298094524833945),(1127,113262583472192),(1128,65894058065312060935995450),(1129,1135039612819579088),(1130,495449841188069418),(1131,8523206506205483950226),(1132,8892375597952793968813),(1133,1040449725517127830),(1134,114363102093451),(1135,936862535235395729),(1136,788217356233130129),(1137,986376289995956366),(1138,70376126865470),(1139,128104850071694),(1140,1139516820946149533),(1141,869297544769020057),(1142,932332544376094859),(1143,72845455342111115669995649),(1144,4464643538426859503647),(1145,118761685926023),(1146,114363102478471),(1147,932356186828890247),(1148,517974437267300422),(1149,139101174472872),(1150,8486475169637500305608),(1152,4243215057748501389391),(1153,1121523315976634537),(1154,8560329705974331457736),(1155,1040455772629491847),(1156,1121530463808970968),(1157,119860592762970),(1158,409860005039562783),(1159,4908912642396202648349303235002568),(1160,1121523315976298665),(1161,563014831989858366),(1162,616567892008640794358029500486),(1163,468430992672743503),(1164,113255872421914),(1165,8043694749126906568850),(1166,936862535503962257),(1167,106114683740217),(1168,1085495616254476457),(1169,1040450275608510671),(1170,1121528814205984976),(1171,576496489652813849),(1172,70376663670846),(1173,9335151509361906786461),(1174,545000429453565977),(1175,531455545710993430),(1176,8523391177432659263695),(1177,981899081869263046),(1178,1135039612819472588),(1179,124802959286346),(1180,9187573055923462799573),(1181,869291496716894365),(1182,119861331779735),(1183,69823804902845402390659094),(1184,981886983818403975),(1185,869291496649851040),(1186,136902151184556),(1187,72845455270019982500266044),(1188,1117019164310954048),(1189,486438792837161007),(1191,9187523502581048844417),(1192,106115489013809),(1193,1117024664621293736),(1194,968361891486376071),(1195,517974437535735882),(1196,1067416340988223562),(1197,4381495706021261461097490666356870),(1198,851277098341736614),(1199,50033148420166),(1200,76171514204273961841918163),(1201,136349643120727),(1202,1085473625619144864),(1203,75264524642109967228846280),(1204,118211594018951),(1205,4243246592292748484687),(1206,972895731106177177),(1207,139103053611165),(1208,8929206035155875692742),(1209,1085494518957547718),(1210,1085494518957662409),(1211,1085473625686147217),(1212,1121523315976626377),(1213,132506990485703),(1214,132506990485680),(1215,1085495067505336465),(1216,130305953980587),(1217,869298643475431581),(1218,127008761258150),(1219,1040450275608019079),(1220,133053592002706),(1221,1089990971021205705),(1222,8929264583050610270409),(1223,495445992159174670),(1225,1085495067438088337),(1226,121510733349021),(1227,126457662595150),(1228,1040450275608092807),(1229,1044962122310992040),(1230,1121528812594897041),(1231,136903762043084),(1232,1121523315976560841),(1233,8560329705974532849870),(1234,1121502421899804825),(1235,9298280542513307295960),(1236,9298280542513911234761),(1237,1121523865061171353),(1238,9187523510829668040878),(1239,1135044011537080521),(1240,1135041812513849533),(1241,623997044361407791259945992392),(1242,8892393620597372199057),(1243,869297544769167533),(1244,932332544577454225),(1245,1044962122311327951),(1246,8486479672687237652682),(1247,4353949575832721481798),(1248,136353804386393),(1249,616559429417560833222092374155),(1250,8597218685024632193230),(1251,9187564034978970435768),(1252,60453412252694212653424774),(1253,576525629597016126),(1254,95668787273871),(1255,121510666248348),(1256,5050924164386044802047296578371692),(1257,1139516820946133137),(1258,121510599155912),(1259,1139516820946280621),(1260,9187564043225576104141),(1261,977398781045178520),(1262,132505379938511),(1263,9298280541962209190092),(1264,1094493471136538771),(1266,96768768655499),(1267,8486443636193032790150),(1268,1085481873164476589),(1269,1135039612819472587),(1270,869298093987979421),(1271,1085497268072095913),(1272,106115557032093),(1273,7379494858986439647366),(1274,1044962121035858055),(1275,1089990971155439762),(1276,8523368657784717525126),(1277,1040449725315375251),(1278,1040450275608486038),(1279,11879637135),(1280,130306356682952),(1281,1085473625149415592),(1282,517963990832963606),(1283,119861331747017),(1284,1139547609419415733),(1285,4243165518152532975645),(1286,131957301805227),(1287,8892375600151817486536),(1288,531487981908049942),(1289,1121528813870399686),(1290,1121529364297031849),(1291,64683361205121973517738054),(1292,1121523863249158325),(1293,932333094467453073),(1294,74960484942358593976303720),(1295,116008611299462),(1296,116009685147786),(1297,94018647244934),(1298,968387729405624455),(1299,1085463728873414795),(1300,1085463729074946190),(1301,986375739837407374),(1302,132504104632497),(1303,932356186829086859),(1304,981904030141407378),(1305,1035924132972314758),(1306,837766299459616934),(1308,1044962122311000233),(1309,936862535235526815),(1310,1135044011469701289),(1311,869291496448458905),(1312,869287647553724561),(1313,1139516820744831129),(1314,106115020071065),(1315,106114483200145),(1316,16107151469),(1317,8117414157133615882380),(1318,128108541042822),(1319,463914195550068753),(1320,869295894964723857),(1321,1040428282691272873),(1322,1085497266528559277),(1323,1121502422637977753),(1324,869297544030838929),(1326,896308694488260742),(1327,539799891323714469535376998460),(1328,6161707950666083065870),(1329,113811198722191),(1330,134706416214162),(1331,972895730300936330),(1332,9187564045974489211056),(1333,65288783476248604570755208),(1334,70376663506991),(1335,9187564043226314031272),(1336,119311374590104),(1337,106114214731921),(1339,9150670557827942441133),(1340,563016481593212990),(1342,414381199336292426),(1343,15637995687),(1344,1139516820946329776),(1345,1067455378080784550),(1346,130305752514731),(1347,76171477306276163790143656),(1348,8523413690482456576143),(1350,96768768565387),(1351,788217906391654539),(1352,113259362263121),(1353,517963990765748250),(1354,7637740269920173834383),(1355,1089990970953105430),(1356,9298122849998177460310),(1357,1135039612819472525),(1358,87421510336535),(1359,9150688575523980214422),(1360,495455338746208298),(1361,1085473625417834557),(1362,72845492303137862524829848),(1363,47832514215967),(1364,74961997935707891241967775),(1365,869298644482097320),(1366,4612203982418153283610),(1367,126456320868400),(1368,1135041812513841332),(1370,1121502422705234089),(1371,869298093920854161),(1372,59378594439215),(1373,136903225057464),(1374,114363102224523),(1375,563016481593237564),(1376,1121530463204679852),(1377,869290946692645017),(1378,63228898762799),(1379,1035947768780972122),(1380,14630379595),(1381,14631419979),(1382,927827291320049723),(1383,1139543212782157992),(1384,576496490458112025),(1385,517970585956319279),(1386,869298093987979409),(1387,32989308665882),(1388,8486295003659353809030),(1389,8486295003659689410694),(1390,101716906614956),(1391,74962366951659658565591218),(1392,96768767647783),(1393,544983387828699161),(1394,1121523315305357481),(1395,9187311814154826997899),(1396,134703060787329),(1397,1966191),(1398,869298093920878737),(1399,1085463728873529489),(1400,869298093786661009),(1401,1085495066498539680),(1402,74962256293718159898493070),(1403,788217906391629969),(1404,932341891634380939),(1405,8560329705971848167591),(1406,130304208887976),(1407,1139543209829400749),(1408,1085487920612253835),(1409,1121530463808970936),(1410,4722659249284775673885),(1411,562985691509096480),(1412,76171514199765414411894955),(1413,1085466478122492072),(1414,132503232192687),(1415,70376663924795),(1416,563014831989858363),(1417,495455339216068687),(1418,563016478237351968),(1420,63225945612314),(1421,4612194960923368480800),(1422,1121529912375124149),(1423,563014832191553598),(1424,1085473625216540847),(1425,58337496888945382551404692),(1426,1049465168827113642),(1427,70376663949371),(1428,869291496448450713),(1429,4612194975218361917487),(1430,563013179299586077),(1432,9335174032310597722319),(1433,103907808657450),(1434,103911566827546),(1435,72845455256526777952116878),(1436,2072803),(1437,2914864819261820755982),(1438,1085494517682217105),(1439,932341891634348167),(1440,1117005965876224062),(1441,47832514314271),(1442,1121528813870096557),(1443,932341341542989959),(1444,16107815023),(1445,1121523314097250473),(1446,16913399937),(1447,1121528812259319953),(1448,842269349196734606),(1449,1139547609419391129),(1450,517963990832963615),(1451,1139543210835968173),(1452,131955220668463),(1453,1085481872895901865),(1454,8043708243427744768027),(1455,1121528813870317752),(1456,981902372550991895),(1457,6493974569610130817105),(1458,981886983952621703),(1459,72845418363038630533013646),(1460,66498483964537087903039633),(1461,1139547609419653304),(1462,321263112565330333312722423503567937839244),(1463,66196547657538609962229900),(1464,62871780292669494613074056),(1465,103916399558813),(1466,1117005962520567865),(1467,1135039612819316912),(1468,63173938086708093874684044),(1469,1121529913448792245),(1470,55616380669045303061651592),(1471,1117019165250551870),(1472,136354072551514),(1473,1139516821281800360),(1474,869298093987930257),(1475,927820696465055792),(1476,1080963428250927248),(1477,1085473625417654417),(1478,7600896314764337471503),(1479,136351925067834),(1481,136355548946544),(1482,869298093786652817),(1483,1139516820207952017),(1484,465519862336850895076083253388),(1485,869295894763380881),(1486,1135044011469840553),(1487,72846304009446391815987376),(1488,1687663),(1489,65289927079803932852248712),(1490,8523373161384681005198),(1491,8117553796212875042955),(1492,1884279),(1493,1135039612752240809),(1494,7121271971551621914777),(1495,65289853522526062416937096),(1496,968380033428299918),(1497,4612231017210325721117),(1498,8117553800061904306330),(1499,15436726383),(1500,126456320352314),(1501,126454307086364),(1502,126458467835994),(1503,131953073455153),(1504,85764121813017),(1505,869295894897729693),(1506,981871590654828571),(1507,981897978934165563),(1508,105563317993505),(1509,914327493124669579),(1510,56825306493165181198278796),(1511,126456723005504),(1512,8929260065147532607526),(1513,74962293182698311858643142),(1514,292766414190911514),(1515,126454441304094),(1516,36557907971070132391120708948521549968),(1517,69521130730605173451858054),(1518,936862535571259531),(1519,11677425707),(1520,711654504910757911),(1521,7121289985399704453153),(1522,119860459298951),(1523,932333094467477639),(1524,75264524642109967430238414),(1525,9298280541963484094633),(1526,9298280541963484414126),(1527,91816938922040),(1528,626472924513770026206316077244),(1529,5829873738865894187058),(1530,8486344543253510054022),(1531,8043712773423704948874),(1532,6862891440529069260833),(1533,8892267494516890919078),(1534,8486339975326143471630),(1535,118761685377159),(1536,72844901921758561143291937),(1537,1040455773166362759),(1538,16913399917),(1539,74960522092584359104356509),(1540,9298276038911934242894),(1541,136353267253359),(1542,138552290541679),(1543,4759723889612741492750),(1544,126455112851599),(1545,8043483010668542902303),(1546,8523368657784717566090),(1547,66496823744058005491163275),(1548,1103487474238554264),(1549,72543260780689007853240461),(1550,71636972158769917806723212),(1552,1121528812326690992),(1553,9335174030110903435477),(1554,1121528813870252205),(1555,4239479217460481894408915371786376),(1556,4482848325663525781442146834940040),(1557,576525628791570479),(1558,8892118868581959327883),(1559,36558171682014199202284711022618157201),(1560,869282149592932502),(1561,842269349196734603),(1562,65894095012852750739628170),(1563,770176015997296719),(1564,977344347165614150),(1565,6899870504772298784910),(1566,8855378519866314465441),(1567,517961789863297055),(1569,977345996164481046),(1570,50033282637850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43dd8791067d 0x41f6833e8003 0x16a415d8310801b 0x1a0c3dd8697124a) (w 0x17342e4854b04c6 0x1d6c2d785b30002 0x175a01ac33f001a 0x71457485a90ad6)) (q (w 0x2d3c3ad854b04d2 0x400680350f76 0x1c7c21940d9867e 0x16942d483270546) (w 0x173c2e381c506c6 0x1d9406c85150a26 0x401a87bb169e 0xcfc006875b0b62))) (q (q (w 0xd9407e86c2806b 0x342898933133e 0x16c4366803508a6 0x1eec3ad85af0dba) (w 0x2f944de40d9867e 0x37e499899f095e 0xe641e2809707b5 0x12cc0fe80df0a12)) (q (w 0x249413186d90d06 0x1a5c36e80d90a96 0x16cc00085db0f76 0x343ad85af0b62) (w 0x1caa04bc035067e 0xf6c34b868300ca 0xabc4ea824904c6 0xcfc01a8a07012e)))) (q (q (q (w 0x400685b30b62 0x63ad85df0bb6 0x176425d400d8d6a 0x156201ac4b30bb6) (w 0x25e2ec8401050a 0x36610081fb0a21 0x16f42ed809711aa 0x14d43ad803506d2)) (q (w 0x140c259800d067e 0xeb4289854709aa 0x12cc48086c3133e 0xcfc229875b0bb6) (w 0xd6006839b0f76 0xd406fc5af0db9 0x1d6c2d8875b0d9a 0x16cc34b40358db2))) (q (q (w 0xd63ad803501cb 0x144c4cf8b391345 0x1d6c01a84dd124a 0xd619f87bb0002) (w 0x80625985db1625 0x856006806b0c55 0x85e00685df1675 0x1b32142cbe90db1)) (q (w 0xf8400685db131e 0xa563ad85b1006a 0x3422989010509 0x16c436684570d86) (w 0x22cc2d786dd0002 0x1d6c3dd833f006a 0xa1440184b6850b 0xa5614a8215050b))))) (q (q (q (q (w 0x1d1448888a11615 0xcfc3dd875b09ba 0x97445081c4857b 0x1eec3ad854504ae) (w 0x1941e64311867e 0x30dc1d6c5db0486 0x16c425986cd0736 0x12dc15e86d90622)) (q (w 0xfcc2d783bd0dba 0xe2c14a8683050a 0x3401a83e10df2 0xd6000875b0bb6) (w 0xeb2142c5db0ead 0xa161cd828503ee 0xf3214ac2f71631 0x171c2d243ad80d2))) (q (q (w 0x176c1b383c88803 0x24244e285a48793 0x137415e89ac8837 0x171c2e4897b11fa) (w 0x111c000875b0836 0x21e444e42bd806a 0x112c07182bd06ea 0x16cc36184b712da)) (q (w 0xfec19f80350eb6 0x1d6a15ec3ff0aa2 0x37c3ad437581ca 0x1b3215ec2bd095f) (w 0x1d6c15e84bb8b62 0x1eec01a8814857b 0x22cc10a45118eb6 0x169434b85731676)))) (q (q (q (w 0x92418886830b66 0x177c28885470a92 0x1eec19f80350eb6 0x150e48784108a23) (w 0xf842a282850bf1 0x271c2eb82bb11de 0x1a5c2a183610ae6 0x1b3401a80010b66)) (q (w 0x1b6427484e70936 0x1b7419f851109ba 0x15ae3ad87bb0b5e 0x150a2d1c5730a85) (w 0x13742b584210b5e 0x43ad851109ce 0x126c3dd833f006a 0x200c4ab86dc8a23))) (q (q (w 0xcfc2ed84dd0db2 0x1b722b5c39b0f76 0x1eec01a856d0402 0xdbc20842018eb6) (w 0x1b6461184cb06c6 0x15ac2b684b70402 0x1d6c288850b0a26 0x1b343dd833f006a)) (q (w 0x171c48442018936 0x92459d83748a23 0x71412b8683042a 0x15d426e85ab03d6) (w 0x22cc2ef87451212 0x1eec6118511124a 0xdd619f80350eb6 0x13544e289170d85)))))) (q (q (q (q (q (w 0x12cc01a80010a8e 0x80425783750db2 0x188c3614511867e 0x1b6401a8001138a) (w 0x267410a82168b97 0xc440e285730d06 0x152445085a50492 0x1d6c2d986970b96)) (q (w 0xf843dd833f006a 0x8041ba86cd0a22 0x10dc2d542018936 0x1eec01a875b0b66) (w 0x15441ba820109d2 0x11b419f87bb095e 0x126c36682bd0736 0x804285896a8403))) (q (q (w 0x1b3425783750db2 0xf22100c5db0936 0x22cc61186d90736 0x189c36e421587c2) (w 0x153436c84d50b5e 0x1eec19f875b1196 0x1a0c3158263042a 0x19bc366806d00d2)) (q (w 0x80419f80350eb6 0xa1436e42158f76 0x308c20d86d9080a 0x1d6c1f088b30ae6) (w 0x98c3dd80350002 0x142c2b54217867e 0x85c19f854d0a96 0x1a4341862b04c6)))) (q (q (q (w 0x19bc36686c300da 0x16c410a8201067e 0x2b241e740698eb6 0x1a42ed8367042b) (w 0x12dc48142178936 0x1b62142c4e90ada 0x1eec14286c3042e 0x85e3ad8035067e)) (q (w 0x15cc4b883650429 0x1a42ed8217116e 0xcfc274856d0936 0x8563ad87bb006a) (w 0x71428a82690a91 0x24ac2b9899c842f 0x256436e42bd8a2a 0xc7c2d785d70736))) (q (q (w 0x1b641bac1c515d2 0x176c27384dd057a 0x8543dd833f0eb6 0x253a1e4c49b0d9a) (w 0xf2410b8437806a 0x8543dd833f0eb6 0xc441148682842f 0x151c2a486970492)) (q (w 0x10dc0e285150b66 0x1eec100833f0eb6 0x1b0a10bc217042a 0x168c1cd89c5181e) (w 0x1d6c28a892b0b5e 0x1b3403480350002 0x137436c84e70936 0xdd43dd833f042e))))) (q (q (q (q (w 0x176c10b84dd0db2 0x8543dd833f0eb6 0x362000c49b0d9a 0x25c2818509075e) (w 0x129425684b306d2 0xe6c401813b0dba 0x16f42ed85b30d2e 0x19bc03485350eb6)) (q (w 0x1b6424d86cd0402 0x25e3dd833f09ba 0x11cc1ff89710d85 0x1b342ed84ad06ca) (w 0xd404b856d0dba 0x43ea875b0f76 0x80433780690936 0x1d6c2d285730736))) (q (q (w 0x126c36687bb006a 0xd42d24001812e 0x1f5425240358f76 0x1d6c01a84e712de) (w 0x80433787bb067e 0x4243849b0d9a 0x63ad80010b92 0x11ca01ac3e10799)) (q (w 0x30c0c340698276 0x2b4c3c48682812f 0x3206cc2bb05be 0x30940e240018002) (w 0xa142ba86b513ba 0x151a006c9091846 0x13a456742018802 0x13a40e242158402)))) (q (q (q (w 0x16cc39642178402 0x1f8431f43118d4e 0xc44341852d0002 0x85c2a585af04ae) (w 0x225c5fe4215842a 0xc46296863e842f 0x1e140008bfb0d06 0x76c2d985410fc2)) (q (w 0x1a3a19fc20109d2 0xda60008347161e 0x62c1b48347179d 0xda63f087850002) (w 0xdd639e808d1065 0xf7436c83651075 0x9cc341807d0a5a 0x9244b7836906ea))) (q (q (w 0x76c19f854b0bae 0x13a426a83270e1e 0x1f8415d8b530386 0x15d42d482a10b62) (w 0x16cc10084e7042a 0x1a9a100c00d0b5e 0xfb40ca80010686 0x85617a867f0402)) (q (w 0x85415d8b6b13b9 0x212c32b42158402 0xaec00086a70d2e 0x27742b985b30b52) (w 0x9ce33f83ed032a 0x27744b7857317e1 0x80410a827307d2 0x9ce000863e842b))))))) (q (q (q (q (q (q (w 0x43538ad10c79 0xcfe3c28272864f 0x16bc29685b30fc2 0x29fc00187d086d3) (w 0x16942a28245149a 0xda4341808d1662 0x6ec0c243698b62 0x8041b4821486eb)) (q (w 0x106c3584201801a 0x156444f856707f6 0x1aec14084b30aaa 0x16c42d786910d66) (w 0x8044cb86b70b66 0x64c493400d801a 0x24141c184ca842b 0xebe1628aa686d3))) (q (q (w 0x18fa1e4cb750d45 0x2ada1e6c0010cfe 0xfb42a544018612 0x1dc01180ae8837) (w 0x11b651f869c886f 0x23aa24dca450e69 0x22c2e944ad85a2 0x140e270854c895f)) (q (w 0x142602c83ef0161 0x1692288c2a11431 0xb345bd44c38986 0x169460c85aa8aab) (w 0x15ae16683528ab3 0x168e1218c110481 0x266a2e5c0c70519 0x174e44584b703ca)))) (q (q (q (w 0x2c7a2fbc1d5168d 0xf4c26745f98a42 0xf6a267c2450a9a 0x91230cc9eb13fe) (w 0x181604687f90c0a 0x168c59281bf0ff9 0x19fe16288c08c4f 0x2a82355c9ff07b9)) (q (w 0x13dc23846b18a56 0x277428b44f78b8a 0x1aee29887188a2f 0xe72388c2cb0f59) (w 0xe761ab835503d6 0x2139c33d04e5 0x16dc2e94719915e 0x10ec5b0866c8ba7))) (q (q (w 0xb14347471f81fa 0x1eac31f472b8d3e 0x21ec2a28bca8e5b 0x1d5e040873d1376) (w 0x175611385d51185 0x1f7a3adcb430cdd 0x2c3a3b2c1bf0a2a 0x97452947858b1a)) (q (w 0x11415f87a68f23 0x1eee075843c8f27 0x2bc058803700c1 0x1f560d5889080c3) (w 0x22023edc7631199 0x1f7e09081250726 0xaba3f0c14502d5 0x64c35342af8df2))))) (q (q (q (q (w 0x1b620c9c63d0cde 0x178c36948038966 0x1b4e04187cc8bc7 0x178e2ab83ff0bc5) (w 0x305a3e6c423082d 0x6240c781950292 0x19ee33d86a6902b 0xc241dca910db5)) (q (w 0xd2027c003009e 0x2edc31f40358736 0x21d643483f29097 0x1fac440cbc70d2d) (w 0x225e5ef86969123 0x2d7c21487e308cd 0x1a2c31f48a19606 0x16e439148c182ee))) (q (q (w 0x8243de82be91ab 0x177440d47bd803a 0x1776454808d0662 0x1b0c2db86c10db9) (w 0x743de800901ee 0x69c2ee87a701c6 0x235436687230c96 0x1a9c2f288a906ca)) (q (w 0x1776345808d065a 0x17963f584a30d99 0x16dc2d986dd0b72 0x16e43e847bd8346) (w 0xe643de86c29153 0xcb4353864b01ee 0x9844c583f88f7b 0xe9c1d1873d0b6e)))) (q (q (q (w 0xfe600480ff0fae 0xfe4001801d1151 0x1ef40d381a9011a 0xfe619686a70c96) (w 0x1b723dec2ed0485 0x12bc00448ef8946 0x61c3d18155029a 0x6121fcc08d07f2)) (q (w 0x12be0468751017a 0x1a2c2ee83f90e45 0x16dc2d9878e87f3 0x17ac1fc86b48bbb) (w 0x1b061b286c087f3 0xf723c7c3f90c7d 0x8a21d9c3df0766 0x286a114c6db0dea))) (q (q (w 0x2d406d46f58352 0xc5c50482ab0856 0x1fc1ee48ff8aea 0x240e274854c9203) (w 0x8061e3899f0401 0xd42482c2bb0565 0x2d22487c26b05a2 0x163436e4917878e)) (q (w 0x36059800c924b 0x30b2487c1b1121d 0x67c3c6494d840a 0x1aee19b86ba929f) (w 0x127a415c5811055 0x16cc5f5449f86ba 0x1eee2c987ba92af 0x8c2027c1bf009d)))))) (q (q (q (q (q (w 0xcec11a49598676 0x264619c82b692d7 0x18fa4cbc3311675 0xcec37f499b8b16) (w 0x1bfe2c5843a8677 0x30ba275c35f09d5 0x10d438f49a38356 0x23fe16688fe8e3f)) (q (w 0xd1619e80010689 0x13aa26bc5f509ad 0x162c38f44eb87e2 0x1c7e26e87fc8beb) (w 0xcbc12487870d05 0x6b41ce432f868e 0x2e9453349ad948a 0xdb429b83730006))) (q (q (w 0x28041ed49bd90a6 0x157c22349c58df6 0x278e0998656938f 0x20aa4f5c0371731) (w 0x2806336867707fe 0x2d32503ca610d05 0x2c3c34b4a098b66 0x188e31186989433)) (q (w 0x1f1a38fcb450e3d 0x18f22f1c5570bc6 0x15c0b947c79782 0x56c01c81749437) (w 0x8940b7415b82c2 0x28de0d68776844b 0xde4269801b0899 0x75c0f187a886f3)))) (q (q (q (w 0x28fe2c3863e889b 0x28e651c81ef14a5 0x19a4359813b0d21 0x62441781928cd3) (w 0x1a5c2c88b0e905f 0xfc0b04a538db2 0x2986073899094b7 0x29d60028007011d)) (q (w 0x1ac253dc39b0dad 0x2a2e36686b5180a 0x63a559c5910dd1 0x287255bc18902e2) (w 0x1edc36d86df0e02 0x213c33b47018e4e 0x28761c183f2909f 0x1b6c3158a910759))) (q (q (w 0x1ad41cd866f0d6a 0x10a42bf43ad8d9a 0x18dc17c8ad08853 0x2a4600086910d46) (w 0x2e8a564c0ef16f9 0x8543234acf8e0e 0x191e07780c8842b 0x1f2c32683010d41)) (q (w 0x56e0ad816e8f97 0x63254aca95048d 0x2b4e0c88ad1948a 0x43e3d3810f0ea1) (w 0x2a0612f82cd1501 0x283a574c4631355 0x18aa507c4270df2 0x66e32b86a70336))))) (q (q (q (q (w 0x624078800f0309 0x6245618194801f 0x240e12e89029627 0xdac4ee8bdd110d) (w 0x2c4e5898190910f 0x96e12a825b0389 0xa76179829d02d5 0x1f8258bc1d5048d)) (q (w 0x159c2f847e18196 0x2fe05f828e8be3 0x19e258fc59d0ac9 0x244e333868b1226) (w 0x234e2a385cd11a5 0x1a6a40bc8170a99 0xa8c091469b8a42 0x21343264b2f8252))) (q (q (w 0x45c34a8b318262 0x9ac0168060822f 0x194417b86a2805b 0x227448f8b1880c3) (w 0x18ec16186a4923f 0x2cee02183c49673 0xb9c2398501113d 0x192432a811707fe)) (q (w 0x1072239c64d0502 0xc0c162827309fa 0x18040de861d0c16 0xae414b81fb03be) (w 0xcc45f982e7113a 0x45c32a89250b7a 0x197414086490b62 0x27e20dec64d0b5e)))) (q (q (q (w 0x1c3c3b083dd0086 0xa5e2da85ec83f7 0x1b72181c0050795 0x10762c683cb8b6e) (w 0x20f2280c5511351 0x77c25e4601859a 0xef446541df83c2 0x277461041e18e8a)) (q (w 0x116422544bd86c6 0x854357460b880a 0x280a10ac0010cf2 0x8bc536461d9756) (w 0x66432b422f83fa 0x7120ccc63d0d4e 0x1c3e150865d844e 0x23b2492c4b30d31))) (q (q (w 0x3b451149a991ba 0x238457b8aef0cfa 0x1d140f18a6e93f3 0x238c0ca4a2388f2) (w 0xe52471c1890336 0x21c438439583ea 0x1e3e1e3878e90e3 0xec636d88030761)) (q (w 0x18b631680670ce5 0x5aa57bc5b7096d 0x1b8204fc0a5013e 0x2c6e34b86db1636) (w 0x2fd2414c0151051 0x27925a3c003010a 0x83c3fe8003149a 0x98451e85a30432)))))))) (q (q (q (q (q (q (q (w 0x2af40254b618f5a 0x1cc46e83a300a2 0x22360e0888c80a3 0x197a46ec52b0ca1) (w 0x19ca32fc52114f2 0x2c3a5b5c679114e 0xb8e17c85f305c6 0x254a2f9c5b50db9)) (q (w 0x214c39e88e70eae 0x37a39ec0f91376 0x3cc61847578b1a 0x2df63bb81c496f7) (w 0x68458182a302e9 0x22fc32785110ae2 0x22cc11781c51536 0x9c413482630d06))) (q (q (w 0x115c26e85d904de 0xf1c23585ed0492 0x163436e85930d86 0x2076258881c845f) (w 0x2c0c15d832b0d4d 0x163436e82610ab6 0x20743414a9b8492 0x4f4004481d9536)) (q (w 0x61c0c281bb027e 0x27fc00f88b504c2 0x207426684cb17da 0x117c1e384dd045e) (w 0x16bc37085930d86 0x4f63d5858d0dba 0x1b7409e85b50d99 0x27644cf413d8b1a)))) (q (q (q (w 0x4f40f0899e845f 0x164c361822f0d6a 0x156c4ba413d8f56 0x25d240ec1e106c6) (w 0x24d41b18383138e 0x157c4b68558938f 0x15b439b89090c3a 0x157e5af81eb09ba)) (q (w 0x7ac2af8b0b17d9 0x13742b6873716be 0x4f449c8909103a 0x1b742c986c30f56) (w 0x15b44e3413d8b1a 0x7844cf89391212 0x156c5f6455f89ba 0x15b40f581c504ae))) (q (q (w 0x13745af89090e6e 0x2a4403686928adb 0xb7c2f082150cde 0x155430e42158d06) (w 0x8bc22f8249042a 0x157c2b684dd0b5e 0x1b0c2c686dd027a 0x2bec26642158b26)) (q (w 0x1a9c09d82e2845f 0x16d433786cd0dc2 0x98c13081910b5e 0x157c2b6845f042a) (w 0x1b742c986c30bc2 0x1aaa09ec13d0b1a 0xdcc4dd836d0a8a 0x15b609e87aa842b))))) (q (q (q (q (w 0x214c4e6801b1449 0xecc1b1469386da 0x16a43a185648d57 0x10142b7844b0e87) (w 0x3425a89df103b 0xb024e3c3c7133e 0x15b45d442c189d2 0x2407b88da8adb)) (q (w 0x2c7c26549cd8ac2 0x103c0618564944b 0x6040c2803f02be 0x22404189cc9523) (w 0x2345d249cd974a 0x16bc59586e09537 0x115c34189bd0d6a 0x16d4366856d0db6))) (q (q (w 0x1eac2c686dd1752 0x6124dec5930d86 0x1ec0d084a71016 0x184c0d18b7c8343) (w 0x68431582510d4e 0x1b8460288b10cae 0x26f460189110b5e 0x1b742ec85b50d9a)) (q (w 0x15b436d8ba90b1a 0x9462c986c30f56 0x1b6a4dec5af0dc1 0x2734565856d126e) (w 0x26f412885b508ae 0x1eac2c686dd1752 0x185a128c5930d86 0x1ad43f987eb0342)))) (q (q (q (w 0xeca0d0c6cd0db6 0x1a9c1b181a106e6 0xdcc35541a1937a 0x1aae0d184d88c2f) (w 0x156410284c7048d 0x25b42b88775038a 0x244422584470e86 0x2c743ba47438102)) (q (w 0x15b44cc80810342 0xb7c40e89110b6a 0x163436e83fb12f2 0x1eac5d485930d86) (w 0x26644f0800904a2 0x163436e8ba904a2 0x220d0c5930d86 0x26644f081a10e86))) (q (q (w 0xb7c5d487ab04a2 0x164c361858d0dba 0x156c26184468343 0x1eac2d781a10ac2) (w 0x163436e82511752 0xdea0d0c5930d86 0x91c00e82091016 0x192c34244c389a6)) (q (w 0x61c0d189408d0b 0x20b23a1c0f9030a 0x2d1459247f38346 0x13745b0481d8432) (w 0xf1c0d48b86926f 0x1a2c391864b07f2 0x90a4a0c2490f4a 0x263c283806503ee)))))) (q (q (q (q (q (w 0x14d441d85eb0bd2 0xe6c4a083c70352 0x192c34583f90a1a 0x23ba286c7a50e46) (w 0x11ac0d187eb0b6e 0x1c8c32583f90736 0x17a63d285bd0d16 0x1eb43fe87310d39)) (q (w 0x17a436180e11092 0x1c8c2f586db04c2 0x14343d285bd0d16 0x132c1e98a1c8a1b) (w 0x168c04d85b7096e 0x6fc10189651452 0x15242a687fd077a 0x29d401f87348bd3))) (q (q (w 0x28a40d38017011e 0x80c4b283070482 0x1c440e240178386 0x2eac5bf45eb8d3a) (w 0x1cc63da80170bd6 0x1cc2236c46d06ad 0x17a400b85eb09d2 0xb5442485ea802f)) (q (w 0x20640ae4731947a 0x16dc2de87b90cea 0x1b0c3928aa702bb 0x43408f81c713fa) (w 0x26dc1208b250576 0x1fac0d385e90406 0x1ed4235846d035a 0x1eb2236c5bd0e62)))) (q (q (q (w 0x2eac0f98b2505da 0x143400b846d0bd6 0x1c3200bc5bd0bd2 0x1ed436f86dd0ad2) (w 0xdcc61a446d8b7a 0x16dc236467586da 0xc243d682bb08db 0x5c2f484d50366)) (q (w 0x18145a040178b7a 0x14343da80170fae 0x5e2de846b0bd2 0x168c3d682031289) (w 0x5c51e84dd0d3a 0x1e2a00bc5bd0bd2 0x1c361ac88ab12ca 0xaec26a894508d9))) (q (q (w 0x2c92236c5bd0bd2 0x11b410187f709ba 0x17a438680170362 0x26c4a3446d8b7a) (w 0x1a7427488e70f6a 0x1fac23687ad05ea 0x17a438680170802 0x279200bc46b0b7a)) (q (w 0x8641078a8703d2 0x12943b94401964a 0x23444268ba10c7e 0x11b62358af9129a) (w 0x1b0c31e8ae30dbd 0x5f41fb8705089e 0x11b40e381a70c0a 0x29fc23587eb0136))))) (q (q (q (q (w 0x864113854b0482 0x2ddc3da8bc310c2 0x5c1ac85bd0f5a 0x13fc238446d8a1a) (w 0x19bc31f84719826 0x1eac2368697109a 0x14342358bc30fd6 0x5c3d687b505ea)) (q (w 0x11ac238446d8b7a 0xbd433787ab161e 0x11ac2de87eb0f6a 0x71418a8697109a) (w 0x2ddc2008bab08da 0x11c62de87ad002e 0x2a343c9873d11d9 0x2343c38605098a))) (q (q (w 0x2b3434b44a59552 0x1fac23881a7094a 0x2eac23681c5062a 0xd6400b846b0802) (w 0x10062de87ad16ee 0x168c107800315b1 0x100451e84dd103a 0x5c2de87ad16ee)) (q (w 0x68c3fc88908803 0x2982236c46b0b7a 0x294c337863d0bb2 0x29fc23687470a52) (w 0x8b429a833d038e 0xb542ca80170576 0x2074166839d040a 0x251426e8b25043a)))) (q (q (q (w 0x21a40b9446d8802 0x6cc1fb83f301ba 0x140438b3f16ca 0x9e45a140dd8136) (w 0x102436185650cde 0x16ec56d89dd138e 0x11ac2de808f07ca 0x10044a282bb002e)) (q (w 0x195a204c09b096a 0x23434b86b5117e 0x20cc06e84090346 0x86c1ce854b08da) (w 0x2c9440e8205043a 0xb544a2859f059a 0x5c23584dd09ce 0x14344e540dd8802))) (q (q (w 0xe760f683588437 0x48409283931391 0x1006151816a8727 0x1d0a204c1f308f5) (w 0x974267446d8112 0x5a238c4e103a6 0x8dc3fe401784c2 0x26440e38a34898b)) (q (w 0x13741b444cf81ce 0x1243e845e9984a 0x1374584470587be 0x1d1e0d68ac28e63) (w 0x15341228a7f07b9 0x13741e984ca8f17 0x78c26847939196 0x2d1419141e383de))))))) (q (q (q (q (q (q (w 0x21264f581828f73 0x7ea1afc35f110d 0xc7c24c484d86e6 0x114c2ac89628933) (w 0xd8c1b588de910f 0x163458848bf8e2a 0x237e16682aa91a3 0xffc31d84550da9)) (q (w 0x10ee1b2843b087a 0x115631e80e9152d 0x1a0c44b833b0c55 0x18ee1ff86c28677) (w 0x7fa44bc39111a5 0x7240e6828304fa 0x177c2ec82b7056a 0x16ee2a885ba84fb))) (q (q (w 0x259441386010389 0x16cc3da46018002 0x219c504860111db 0x9f613e83ca8c03) (w 0x219a477ca0910cd 0x1374445494191da 0x251e0e381cf0db2 0xae430a82930c05)) (q (w 0x200c1ad81df0702 0x1b7425b8bed0db2 0x176c2ec827d0b6e 0x14d40fc822d0bbe) (w 0x447780b30b2a 0x1ed20efc86711da 0x2fb20fcc8ef128e 0x1b7213ec7b515ee)))) (q (q (q (w 0x1b641b285b711f2 0x117c13e84d5089e 0x1ed431e82d50e96 0x38c2d980010bb6) (w 0x77c07586c301ce 0x77e433822d11de 0x219a13ec90506a5 0xba413e42938b6e)) (q (w 0x9e400085df0bb2 0x12dc5f686d9039e 0x25040598867045a 0x1b6213ec00111de) (w 0x16dc13e4381908e 0x1a74000427d90ce 0x5340bc82ee8c07 0x1b0c50a860305e6))) (q (q (w 0xf3c000836506ce 0x176c35a8acb00d6 0x1b6430081a90c56 0x8b414984b717da) (w 0x2cc337827d0b72 0x40ef88ef1282 0x1db21b3c1f710ce 0x180c5f6835306b6)) (q (w 0x17641498a3d096e 0x18f407488670bbe 0x2504059866f034e 0x1804477800103be) (w 0x2c40d4293845a 0x9e414182f303fe 0x1b7415b82b9058e 0x7e40e282910b6e))))) (q (q (q (q (w 0xa4c1a6826d04ce 0x3a443385df0bb2 0x2cc33781a70c7a 0x23bc00081df1282) (w 0x2e0fb81fd0c02 0x1ac12481f90465 0x177c2ed86b506ce 0x19bc0d4862b10ce)) (q (w 0x2504059860103be 0x206a0fcc00111de 0x860bd81790042 0xa7c2d384d51589) (w 0x41a78267038a 0x76401082f304fa 0xcc5f686030db2 0x40436e84b7142a))) (q (q (w 0x7f40fc85b90b6e 0x69c433822d03ee 0x2cc33786010352 0x2c36181df11de) (w 0x1b62005c9410002 0xa7c58180218d76 0x9243da81c5059a 0xce000826704da)) (q (w 0x16bc14780bf012d 0x177c2ed823100ca 0x8b42ed833b0cde 0x9c412485b30016) (w 0xce000800b0066 0x2d3204bc2490d9d 0x214c5c641d98066 0xd9425586c305ce)))) (q (q (q (w 0x19bc59884d312b2 0x1b34229839109de 0x6a40eb85a90b4e 0x141aa85b1035e) (w 0x7042ba82cd1712 0x12dc2d9828b051e 0x42ed87b70b5e 0x92413c800b045a)) (q (w 0xb9a019c1d90066 0x142c43741d7822e 0xa642d9828a83b3 0xcc00083530b5e) (w 0x177c2ec838083bf 0x401983530576 0x158c5f6403384f2 0x1ed45a6822d0066))) (q (q (w 0x197420d403383be 0x1ad43158271169e 0x1ed4337806d00ce 0xb8434b40678002) (w 0x2eac5a281c483bf 0x77a0fcc7b50002 0xcc17482f504f2 0x2e743da40338016)) (q (w 0x276c2d441df8002 0x145c35a41ff8aba 0x8c611a87b500d6 0x15942b8856f038a) (w 0x2c2ef85db03fe 0x12e425a81cf0066 0x8ce3da8b7709ce 0x16740e2851711f9)))))) (q (q (q (q (q (w 0x139c2b8856f0aba 0x176c11842358f6a 0x8c6315800b0bbe 0x11b44ee89a90011) (w 0x110420f840f1122 0x8cc11a85a90aca 0x1ed401985b516ee 0x77c30184b9096a)) (q (w 0x18ac0d1834b069a 0x1b72119c0010352 0x2c11982358982 0x77c301869705ea) (w 0x4b442f81808467 0x17641ac82bb05ca 0x1a5c11981cf0bbe 0x417a81df0c06))) (q (q (w 0x24f4548427d8016 0x159427385b503fe 0xaa418a8511163a 0x9f41a4821f038a) (w 0x2c11984c10dba 0xbd400087b50066 0x180c34b84b9096a 0x24f444a41ff83be)) (q (w 0x15943be85b51462 0x71436e82a9163a 0xb540d387190982 0x77c301869703fe) (w 0xcc00584b9096a 0x7fe17a80010f6a 0x1b6426e851103f1 0x12da0fcc7b503fe)))) (q (q (q (w 0x7fe26e8bed0aaa 0xd4c124822d0042 0x40fc87b5059a 0x1fc436140218016) (w 0x17642b28231080a 0x413380330bbe 0xcc56286dc8067 0x69c15d859f0c7a)) (q (w 0x99c5ca835706a6 0x12d436c81c5039e 0x1ed426a84dd09d2 0x8c601081f90002) (w 0x8ce2ed87fb0a09 0x71436c82670966 0x154425b8a1517da 0x43da800b045a))) (q (q (w 0x112a13ec2310042 0x38c07486c30aba 0x18f401985a1056e 0xd5c1a981a70576) (w 0x12d40e28267172a 0x176425c81cf03be 0x7e400087b50bbe 0xce13e86dd0042)) (q (w 0x2fb430e84b10465 0x2c11680330db2 0x8c401080010f6a 0xb54530863c8043) (w 0x19bc2ec83530576 0x43da81cf0042 0xcc12486ba8067 0x7642a440338016))))) (q (q (q (q (w 0x13745f681ff0c3a 0x25aa0ecc0010bb6 0xcc0e785db00ce 0x2c3da81d90db2) (w 0x19e010866f045a 0xc5434b83350cad 0x19c17a8001060a 0x19bc0ec86d90066)) (q (w 0x8b400587b50042 0x2bfc60387c28043 0xce05981c3037e 0x18f442c89510675) (w 0xc742ed85d9148a 0x24840e240678002 0x75c18e803300ce 0x11ec34b86dd0502))) (q (q (w 0x19bc2d985b10b5e 0x84005822d0002 0x45c073891e80cf 0x1b740d881af0c7a) (w 0xc5c2d885af12ee 0x9c42d986970cde 0x45e000802100ce 0x274c4b580650155)) (q (w 0x1b640e780010bb6 0x71459e81f303ea 0x106c1f68515022e 0x19bc033827109b6) (w 0x1ad400080210016 0x2ae599835280cf 0x45e00084e108f5 0x9b414080d90155)))) (q (q (q (w 0x1b6407280df0002 0x2ae010800b022e 0x13c41c383e917a5 0xd543e1874c81b3) (w 0x10e208bc001034e 0x75e361863d1382 0x69c08b87c31705 0x23ec00041178002)) (q (w 0x36434981d683b3 0x11ec36686dd096e 0x2ac08b85b10b5e 0x2cc35a822d00ce) (w 0x18aa033c0010042 0x1b4035866f15aa 0x176c28341d78002 0x77c1cd84ba83bf))) (q (q (w 0x77e01080670016 0x1ac0eb82710c55 0x2c04b406b8002 0x19c05581d900d6) (w 0xd436640978042 0x1ac2ed85b10a96 0x77c285809703b2 0x8603380210156)) (q (w 0x4136840906a5 0x19e00586ce806b 0x19a035c1330975 0x19bc0d1818300ca) (w 0x195c2d886cd0276 0x1a5c124812d00d6 0xa0417380010b66 0x16bc36e800b0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x2f840de40678b66 0x4ec48f40978c5e 0xb9a055c00101ce 0x68c0dec65700d6) (w 0x16c436680ab0cde 0x2c2d786dd0502 0x1a5c00082d50c7a 0x19c1ab83530b66)) (q (w 0x16bc11a40678002 0xc2c17a800b0d2e 0x843db800100ce 0xd4a005c021169a) (w 0x69c33740218532 0x75e4a2800080cf 0xd8c56a84a507ed 0x175c05588690cde))) (q (q (w 0x1eb438882a50c7a 0x15244be84f10a96 0x1a5c2d786dd006a 0x9842d886cd0b66) (w 0x400586830f6e 0x27f443a85d683b3 0x19bc5a186c3153e 0x43408b81b1023e)) (q (w 0x1a5c14081d905ba 0xd42d984f10dba 0x15242a5897d0b5e 0x9841ab87ad0576) (w 0x400586830f6e 0x2a0c5f786dc806b 0xaec2d985af0d2e 0x401a87ad04c2)))) (q (q (q (w 0xd63db800b0d06 0x281436187610759 0x175c303851d076e 0x18f40d980e712de) (w 0x97c0bb846b0bb6 0xe44277845306aa 0x16b40eb85750b4e 0x1a0c1298ab5038a)) (q (w 0x2cc2d786dd0016 0x1b0a08bc001006a 0x114c08b845f16aa 0x16bc36e81c50b5a) (w 0x2c3418ab504a6 0x39208bc001006a 0xb5431e80df0156 0x408b803506a6))) (q (q (w 0x1e0c4f640ab8976 0x2c3418ab50c26 0x2fbc12041178002 0x94c4eb82bb0367) (w 0x1b74000800b0d06 0x6f20ecc5af0d2e 0xa04055866f022e 0x7dc2d786dd006a)) (q (w 0x1ad20dec69703b2 0x20ec228836512be 0x119c06d8a9b0176 0x45c46f88ff0856) (w 0x1a0c0008a810166 0x36e01a85750016 0x19441d898f0d69 0xa3c06181870f4e))))) (q (q (q (q (w 0xe4427780db017e 0x69c2d885a70d9a 0x2a042ba85af0b5a 0x6f40eb81c506aa) (w 0x2c3418ab50bb6 0xd405980ab0cde 0x1b0a01ac5b30002 0x2cd436e40ab9132)) (q (w 0x195c03580350b5e 0x1a5c0008035063a 0xd600080350616 0x1ae1ab870d16ed) (w 0x269205fc0350f69 0x19e00080bf00ce 0x19c06dc2611699 0xd4000800b0d06))) (q (q (w 0x2c06d868280cf 0x2d3208bc0350002 0x2d142d141bd806a 0xd641ab8827128a) (w 0x6f408b80bf0002 0x17a20ecc00b0d06 0x1cec2d281d70ab6 0xfcc4d787e31576)) (q (w 0xd426e81e11196 0x28f42d141df817e 0x6a40be878703be 0x6f412181d90cde) (w 0x40058683022e 0x189a0ecc0bf006a 0x2c3418261006a 0x1c7c1a941df8002)))) (q (q (q (w 0x18f407382b70576 0x77c26e81e115d2 0x71c0ec80bf0bb2 0x2c34182610482) (w 0x2d3401a80010bbe 0x74413f41d9806a 0x8644a241cb8396 0x76405f835906ae)) (q (w 0x2c341800104c2 0x1b341fd813883a3 0x9e40e585b50aca 0x264448f86dd05ce) (w 0x1a5c10981f70bb2 0x15242cf82bb0406 0x8743a284b50db2 0xb5431e80e704c2))) (q (q (w 0x1a0c0ec82190f5a 0x2fc0de80010016 0x72e44e86968273 0x18f407382bb0406) (w 0x76410c87ad05aa 0x2fc000800b0d06 0x7e62f986cc83bf 0x1a5c09c813b03be)) (q (w 0x76400586830406 0x13e40e24139837a 0x2fc0de8001163a 0x7640fb84c083bf) (w 0x84e51e860283ff 0x77c36e81ff0d2e 0x4e40eb835305ea 0x1a0c0008261006a)))))) (q (q (q (q (q (w 0x4e605f81bd0016 0x413080350425 0x7fe05f800b0d06 0x84e0ff84c10d2d) (w 0xbd410c81df0dba 0x77e0de81d903ee 0x19c31e85d90c41 0x1a5c14082bb0272)) (q (w 0x77c3d681d70406 0x177c00586830002 0x4e605f81bd03b2 0x113c122801913cd) (w 0x227415980e3038e 0x176414081390d86 0x1d144be854b0576 0x2bf40eb82030d2e))) (q (q (w 0x9840ec8ab5059a 0x1a0c0de81df0f5a 0x2fc00085df0016 0x1b3406e86e08033) (w 0x152400c86dd0b6a 0x1eb455a82cd15fa 0x40de826103be 0x2fc01a800b0d06)) (q (w 0x29a43d6401983b2 0x1a0c0008219043a 0x640ec80bf0016 0x22840ff8b608033) (w 0x1a0c00c81d706a6 0x2fc01a80010016 0x5dc0338b4d01bb 0xcd434b4067806a)))) (q (q (q (w 0xd4c32b82f503fe 0x37433781d7035a 0x19c0de81d10032 0x40ec81f7017e) (w 0x75c5b04067822e 0x98400c855f0b6e 0x2c3418067169a 0x19e05f80350002)) (q (w 0x75c1a982f50425 0x7dc05f80010032 0x2d3403386dd03b2 0x1a0c01a80db006a) (w 0x1e3c000c0010016 0xf742a289528017 0x431f40198996 0x19e000821a806b))) (q (q (w 0x1b7205fc0011251 0x1f141e640db8606 0x45e0008b0e81bb 0x4e661287370389) (w 0x30aa0dec00109ed 0x3a431e41d18002 0x76600088e483af 0xa840ba83bf00bd)) (q (w 0x4460405f8546 0xe9c4ca8ba683bf 0x84e000878483ff 0x28fa10dc001164d) (w 0x102c36e42318002 0x8d62b886dc8467 0x15ea13ec5650db9 0x15442be427f8aa2))))) (q (q (q (q (w 0xa2e2a884b68507 0x1b72148c5610db9 0x41a342938ab6 0xa362a8828c854b) (w 0x166a159c551082d 0x42cb42c78002 0xc0e000859885c3 0x104219ac4050db9)) (q (w 0x154420a433b8aa2 0xd262a88418868f 0x16fa1adc40f0db9 0x42e243678002) (w 0xe1e00085388703 0xa3a1e7c0010b81 0x15442bc428f8aa2 0xfa62b786dc87bb))) (q (q (w 0x14f21a1c0010685 0x154442a43f38002 0x10262a88892880b 0x1b72205c55112e1) (w 0x44e5440f9272 0x105600088b08823 0x263220bc0011179 0x15444d744198aa2)) (q (w 0x11ae2a8898a8873 0x249a080c5510201 0x15444d844b78002 0x12ee2a889a68973) (w 0x11da1a0c5510681 0x154437544778aa2 0x13a62a8861a89b7 0x29b2277c00109f5)))) (q (q (q (w 0x15442c244f78002 0x13ee2a886e489f3 0x2a7a279c55109e5 0x154438545178aa2) (w 0x14e62a88bd08a3b 0x1c2229ecadf0db9 0x1544378455b8aa2 0x15862f686dc8abb)) (q (w 0x1b722b1c5511311 0x15444d9456593c2 0x15c62a88c088adf 0x266a2bcc55112c1) (w 0x15442a1457b8002 0x15f62a88a648a87 0x2c122c2c5511561 0x436445978002))) (q (q (w 0x15562aa86dc8b33 0xcba2cdc00113a1 0x15444fb432f8002 0x16860008a188b3f) (w 0x1f322d1c0011095 0xa5c36e45ad8aa2 0x16be0008816852f 0x1b722dac0010e59)) (q (w 0x273436e45b7944a 0x17064de86dc8b7f 0x5722e2c5510bc5 0x182c36e415d8002) (w 0x172e2a885ca8bb3 0xc422afc55f0db9 0x154422a40018002 0x4e609c86dc8623))))))) (q (q (q (q (q (q (w 0x1a9a22ac6c70db9 0x62415245519636 0x4f41e586968bb7 0x195a09ec5910db2) (w 0x94420a8189105a 0x17041e58c050d2e 0x177e2b2813d01be 0x2a3a2f1c0870e85)) (q (w 0x7c17745e98346 0x7e07c80051876 0x17b643b850d10fd 0x1b82300c7270069) (w 0x7a301c6cd0a1a 0x1e9401a401f810e 0x1ae130806a8c17 0x16e436680170dc1))) (q (q (w 0x2b2c1d846138b66 0x1e9c5a3880a8763 0x16e41d84615803e 0xf2c2d986130c2a) (w 0x186e2dc86028763 0x13cc5a480350b66 0xf2c145855d0762 0x163401a43b18c26)) (q (w 0x18865a480348c3b 0x16cc2dc858d0c06 0x2acc01a46278c26 0x189e31383ca8c5f) (w 0x2430b87e51385 0x6a44bc84e906e6 0x1d4430a80f70516 0x189c04687a70796)))) (q (q (q (w 0x7c30985b30762 0x53400f87668763 0xd21d8c3b10c2b 0x1e9405f46278b22) (w 0x7e00f80088c7f 0x11d232ec7a50b45 0x1ec3d3888b13fe 0x25d430a80f7030e)) (q (w 0x2eda23ac3cb0516 0x1e9401a8b4909ba 0x2dd42b883028d77 0x1aec36f80bf0d46) (w 0xf2c3d387a509aa 0xec430a80f70b66 0x2d2423a8bb68ae3 0xd430a80f70f4e))) (q (q (w 0x7c2b883b10f4a 0x11d622982c6803f 0x18f200fc41d003d 0x1e8c07986a7096e) (w 0x18541d886090312 0x7e00f87d70492 0xb921d8c8cf0069 0x4cc24482ff09de)) (q (w 0x12de09f87a085cb 0x21ec00480490f0d 0x14ac34844ef811a 0x2a3442f87a08ae3) (w 0x16343d282a50492 0x1c745fc4615838e 0x6240c28a8f01e6 0x71c040801f0c2a))))) (q (q (q (q (w 0x1142ed86088c2b 0x18544f282470492 0xcfa30ac7a50102 0x1904292801f067a) (w 0x18dc3d080f30586 0x3cc19e86150586 0x1dc4319433f8f42 0x16343d280e301e6)) (q (w 0xcf43d286208c6f 0x1d2c60546418b1a 0x190451381bb006a 0x61c0c284b7008a) (w 0xb1416181c70c6e 0x185426689bb0576 0x163419e87a50102 0x11419f41bb803e))) (q (q (w 0xae40e3824706da 0x2040dd828109ba 0xb0c43c80090c66 0x3cc07b80e31806) (w 0x163400f832d067a 0x6ec30a80088377 0x6ee19e80f71806 0xbee5db82fb0d6d)) (q (w 0xcfe3588ac70a09 0xd4c28683370f65 0x38400f86430d02 0xcfa070c5b30d16) (w 0x1ff219bc1f70a16 0xc13089e5149a 0xcfc58886a8867f 0x141425989250dd2)))) (q (q (q (w 0x16c4107820b0a36 0x7dc28583370b72 0xbec5db858d043a 0x23f217dc50b03ee) (w 0x33c0b943378a86 0x150e15d8aa28a1b 0x185623c82370e61 0x15746058b110d3d)) (q (w 0x1cac17c83ce8c67 0x1314266433d867a 0x15a419e8302898b 0xd219ec55d0c66) (w 0x1574196833d181a 0x1a846068116867b 0xc0c2a183ce8c67 0x18de2ae80348a87))) (q (q (w 0x18dc60582811055 0x1a3c2b485428c83 0x1c8c2ae86410d3e 0x131426a833d0c66) (w 0x12141fd86150aba 0x142c2dd88c30a36 0x11417d828b1302 0x1a5219ec21d0416)) (q (w 0x1c722a1c6910d62 0x87410587ad0576 0x1a8a319c33d0b9e 0x150c31986a50d62) (w 0x16c40fb850b038e 0x15042664633867a 0x157405f46419506 0x1a0606b81728c87)))))) (q (q (q (q (q (w 0x150c3218b750e39 0x7dc2858633065a 0x19040e3833d0b62 0xbec10e820b0516) (w 0x24244cf8368865b 0x8dc19684dd1196 0xbec14585130c82 0xcf42e3821d0416)) (q (w 0x16c41098542865b 0xcb45a481f70a16 0x4341432d867a 0x15741bd80e1067b) (w 0xbec1458bed089a 0x82417685b90006 0xcb42d9851b0a6a 0x8f41bd40e1843a))) (q (q (w 0x83430a8636865b 0x16cc28d82fb0516 0xda610e80e1041e 0x302c2b483c90bdd) (w 0x15741b48c0d0a56 0x83426284d50c2a 0x16cc28d82fb0516 0xda610e80e1041e)) (q (w 0x303460585690b5d 0x17742b48a7a889b 0x14d62dc85b30606 0x14d435e86b10da9) (w 0xd4c15d844d0a0e 0x16e40fb850b06d2 0x135430a855d077a 0xa2c10684c50a82)))) (q (q (q (w 0x16cc28f851b05f6 0x874070820f05da 0x83c2d985b90c06 0x45a070c21d01c2) (w 0x17cc48586951702 0x168217dc0e10796 0x2a843b943698796 0x7dc2858ba106d2)) (q (w 0x1a8a17dc2fb01c2 0x150c35886bf0656 0x37c2b6851a86d3 0xf2c34b80e1043a) (w 0xaec1b4444d81c2 0x1cc45818ac10492 0x240c57e823509ba 0xbec28f83bd0416))) (q (q (w 0x17cc06f821d0a36 0x142c0fb80e10796 0xf2c391844d0b46 0x15b401a42fb81c2) (w 0x1c8c17d890b0d2a 0xf2c2f980df0a36 0x1cba070c21d01c2 0xbee1b28bbd137e)) (q (w 0x5c5e783010701 0x1fac01a86f71776 0x142c4818afd0a1a 0xf0c46183c707f2) (w 0xbec17682f10012 0x23d41bf84350b1a 0x8e43fe84d506ba 0x16e41e5820d07b6))))) (q (q (q (q (w 0xf5c1f28abd041e 0x87428f8361076e 0x20145e7430181c2 0x163401a86f71776) (w 0x112c43c847486d3 0x5cc05d80b50196 0x1b7c0f9835306d2 0x163417d830101b2)) (q (w 0xf1c1fc837f086a 0xf5c1e1835d1186 0xbc447a800906c2 0x83c17683cb0b72) (w 0xf6c11c87fd09aa 0xf9455e820d076e 0x2d610e80e10a3e 0xd9a06cc3ff0f75))) (q (q (w 0x194c3658a990912 0x12240ae41f381b2 0x7cc33c86490cd6 0xd9a0aec3cb09f2) (w 0x57436b85690fd6 0x1ea436f8afd0a1a 0xa2c05a86750c2a 0x16e41e582ed011a)) (q (w 0xd9411c800905e2 0xf6c47a820f041a 0xedc1e18abd07ae 0x230c28f836107ca) (w 0x2d6070821d0a16 0x195435282f70981 0x4cc14a415d8d2a 0x18420f9c6970d4e)))) (q (q (q (w 0x7cc326864f0502 0x30e400641f38dbe 0x1b0c340815d03e6 0xf1c0fb887b11ae) (w 0x17342e785b101be 0x271401d8045000e 0x2a1402083df06ca 0x27940e3853f08f6)) (q (w 0x83c0708abd0c0e 0x87405a85b30416 0x4ce0998bd482bb 0x2ee20f9c8210cb1) (w 0x14e40f980350266 0x112c43c885e8267 0x5cc215842501a6 0x208439741f389f6))) (q (q (w 0x80427d81f30266 0x71c0ae85fd086a 0x181c1b2847b13ca 0x2af41ef89c50a7e) (w 0xc022803b0082 0x144c107820b150a 0x37c2d885cf0b9a 0x8740fb80b50b66)) (q (w 0x2d607083c707f2 0x283428d83bd0941 0x2d610e80e1016a 0x386525816102e1) (w 0x37a099c5b31469 0x1c8401a415d8c3a 0x7ce562869882c3 0xd2100c95507c5)))))))) (q (q (q (q (q (q (w 0x15ec361420d8fce 0xa563318034843b 0x9fa17dc11b0151 0x87c19143018862) (w 0xda6293803486cf 0x15821bfc1891155 0xf621c0c7250aba 0x106c53f851f076e)) (q (w 0x1fc12283ed1326 0xf0e2b68b8e877b 0xd21f1c5710069 0x1e940ae444d9742) (w 0x95c527868282bb 0xfc44da44758492 0x242c44c857088f7 0xbc134841b006a))) (q (q (w 0x1b0c092812b0022 0x6fc0e182db0f4a 0x1a5c0eb889c8023 0x4636181890022) (w 0x95c341852d0af5 0x1286361851512fa 0x16c43ab85150022 0x460c487c30f4a)) (q (w 0x25f4260c2570679 0x1f0c3d287570a2a 0x9a42a544f98312 0xd8c495819b07de) (w 0x1f0c28a81c304fe 0x2bbc19e45078312 0x24ac0cd818f0a3f 0x141c21784311046)))) (q (q (q (w 0x1d5c28a801109f2 0x460c487c30f4a 0x1e943ab88230a3d 0x13e4243888089f3) (w 0x66c0c782690836 0x1f0c2d885151256 0x128400885670312 0x460c487c30f4a)) (q (w 0xe441c588d30bad 0x101428a892b0642 0x225c1b1438b8386 0xe4637c842708ca) (w 0x1524232c4d5058d 0x1b7c1c885d7043e 0x70c0088453080a 0x37c2d987570a2a))) (q (q (w 0x494212896c8023 0x22cc07981890e0e 0x63c52a83ef0332 0xb6c19085150336) (w 0xe460df81c30636 0x12544b7897b0815 0x175c1808174884b 0x8840cd838b084a)) (q (w 0x37c0c481c304d2 0x120c02743018a2a 0x70c4b680f70012 0x292c0ad404f837e) (w 0xfdc027818f00ae 0x108c28b851d06f2 0x70c2eb84050862 0x13c22540f78312))))) (q (q (q (q (w 0x10840cd818f06f2 0x141c07b8495055e 0x2d5c4be87650516 0x145406f83010b66) (w 0x441c887c30312 0x1f0c3c081890b62 0x74434140118312 0x106c57786b5009f)) (q (w 0x1e943ab85150336 0x86410f83210166 0x2cc190818f0022 0x1d1432e40f78022) (w 0x2cc0cd82690836 0xc0628a87570022 0x145415e84e708f5 0x2433e8682857b))) (q (q (w 0x292c0b8813f09ee 0x16c25e884286f3 0x175c2b983790442 0xaf40ca81890a2a) (w 0x11ac36143798166 0x37c3a2854f0b8a 0x18ea1c8c56709ce 0x11d436c85570832)) (q (w 0x342d285670722 0x125c4b7846309ce 0x1a5c0ce828106f2 0x16cc31586a70d9a) (w 0x2cc3ab8301057a 0x4428a80f701be 0x130446c40f78b62 0x2cc3d287570b3a)))) (q (q (q (w 0xaf628a85d70ae6 0x1a52180c46b066d 0x1b0c2e282810c46 0xc061f083c70602) (w 0x6fc3a2825714dd 0x163c44c81f286f3 0x95c26a86c30d06 0x179c2a58547066e)) (q (w 0x341e383790602 0x159c2b9828b057a 0x37c3ab85b30bae 0x7ce2d883210a2a) (w 0xaf600683c70b45 0x1d5c15e85c91211 0xaf60f980b30f4a 0x118c180c3110d85))) (q (q (w 0x125c15e8453133e 0x7ce2d880df03e6 0x25ec4b942bd8716 0x1454145896f0623) (w 0x233c162889c866f 0xe2e07189230c16 0x1cac34885fb0e35 0x248c3d2838b0d1e)) (q (w 0xe2c48580348717 0xe2e3d2844b1246 0x159c2d988990d2d 0x145419083370bae) (w 0xe2a1c8c5b10d9a 0xe44361844706ca 0x16cc07b85b10eae 0x9fc21182bd0066)))))) (q (q (q (q (q (w 0xcdc2eb81f30386 0xd21c5c5150642 0xe463d289231816 0x2aa1fbc94d0c09) (w 0xe2c36a869f0722 0x175c2b3827f0846 0x16c43ab81c3066e 0xc8401985150b66)) (q (w 0xcf2055c2bd03e6 0xcc3d280ab1022 0xce06f81f30eae 0x9fc1b188690bad) (w 0x2ae28a897d0386 0x1b0c34b82810eb5 0x175c21080aa83e7 0x4340f985170896))) (q (q (w 0xaec16e811f034e 0x1f0c2d980df15fe 0x70c059831b04ce 0x112a055c515037e) (w 0x1e9415a427f975e 0x9fa15ac0df0502 0xad407188b30e0e 0x152c05083ef07c6)) (q (w 0x14540db82690836 0x2ac3d280330eae 0xe5413f42b58b66 0xb6c15a427f930e) (w 0xad605581bf0386 0xacc05d8395024d 0x3cc4b6899904fe 0xd41638c0a84ff)))) (q (q (q (w 0x114c38383e5057b 0x152c2a484d504fe 0x16c43ab85150eca 0x2ac0df82db0f4a) (w 0xaf213fc0df0386 0x283c447893109aa 0xaf64e784530df2 0x2ec23b876b12b5)) (q (w 0x25b422784210566 0x87c2eb89cf057a 0x694079851704fe 0x16c43ab8515056a) (w 0xb6c06f87a50066 0x2ee05581bf0386 0x199213fc7e90c15 0xad60e38aa70e3a))) (q (q (w 0x18141bd8bef07c5 0x21cc2a481f3129a 0x1d5c28a825714ee 0x16cc05587a50b62) (w 0x9fc05d80df0516 0x227a05dc0ab0eae 0xb9c17b86a509fa 0x1e9423980351632)) (q (w 0x1a0a0f9cbc50502 0xfdc0db427f89ee 0xd429583c90836 0x13dc34182570a92) (w 0x1d5c28a80bb0e56 0x2ac3d280330b62 0x2ac0ae40bb8b66 0xaf62528aa482bb))))) (q (q (w 0x15c446785970ca1 0x29dc2a58549057a 0x57429587e904ae 0xcc07b85b10a2a) (w 0x2ac05d88790b66 0x2f143a88b5c8177 0x2c6429587e9025a 0x234030415d806a)) (q (w 0x60c01a852b0fd2 0x95c0d942bd8f4a 0x13dc173868303ee 0xbdc04b82bd025a) (w 0x16cc3d2875702ba 0xa042d880330156 0x2ac43c80bb01be 0x12f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7919353903),(5,13892501614),(6,1139547611097399374),(7,716156462586454049),(8,1139547061341233185),(11,8892199941072168656987),(12,614088083290492036487918715022),(15,118210050777247),(16,869298094323687600),(22,4300385880692834866341770484220049),(24,435805674616520401644369838214),(25,139104395567261),(26,7919747134),(39,95665431109694),(40,936862535705043083),(41,58337054090517623562469515),(47,544756790485752738703819907216),(48,7600923335263932358715),(49,40047192331988312521137636160897663115),(51,68727396327503),(52,409872651033993247),(53,9298244486775233175712),(73,927837191354318991),(74,117658348617879),(75,76473708761148483390939195),(76,616566683046265496742223143065),(78,71334740848004539675189385),(79,63173310847859545213141137),(85,139104395731117),(89,139104932995265),(90,1941675),(93,1139547061341233313),(95,7919493182),(102,64383048328715367900954771),(108,517963990765715487),(109,8486470661086043594866),(110,1080969474289352734),(111,2072690),(112,4462669911486872350414054800588938),(114,2072634),(123,139104395567137),(126,517963990832963654),(128,9187460451637516640371),(135,8006819269330750095513),(139,7919747131),(153,1139507474493440166),(154,1751932692720738310),(155,517946946456117277),(156,75264524642104469267742834),(158,136905371869298),(167,986376289995923603),(173,4462669911486872350414054800654482),(176,131956831338558),(178,121508115734677),(180,121508719665298),(197,864778000343957537),(198,86871888756769),(199,105563720744993),(200,86871620321313),(201,105563720712225),(202,105563720646689),(204,105563586494497),(205,105563586428961),(206,83572547919905),(208,788217353950683168),(218,31905042018923835169517312246325280902),(221,571996610391542082602972110913),(222,4612185968569668304922),(229,102262299361302),(232,64876488146991),(235,10201260055),(236,7382687806),(239,7919747103),(240,1121528813870227632),(241,127006882013353),(249,4422040718792030224280031660269627),(252,933978),(253,8523368657784785199302),(255,8080619774019407945867),(256,7932820615057198170257),(262,131953073242174),(264,134702590951592),(265,7718420539),(266,8892371099301170503857),(267,1035930172098207758),(269,7919771707),(270,117655462592574),(274,5111711971772808855189187672096916),(276,8855220868586829996079),(279,1044962122311016622),(280,8121073726),(281,120410953375858),(282,136905640812658),(287,75264155684704447117074579),(293,968376734960574611),(295,563012081130266641),(296,977368538300244000),(301,98967926202513),(313,64878568546366),(314,8855504605810728960144),(317,68723436593194),(318,1099002567986659442),(319,11677909051),(321,1135041810500321395),(322,9335174030110903435433),(324,869296994677686418),(325,1859699),(326,98968060182643),(327,102266595065971),(328,15235440754),(329,16443531378),(330,102265185550446),(331,121510464962674),(334,465521978731857021866966466700),(338,292768064398032928),(343,132505983983792),(345,981901281160478835),(346,6862940983426860900408),(351,117657945956491),(352,1121528812863619241),(356,4464643538426658078745),(368,545000433883349080),(369,4612181450124486246426),(370,68725584125981),(371,32438948806682),(375,968382784086392978),(381,537328847096122236276697055372),(384,981902376712429656),(385,545000433883349048),(392,1085497268072366281),(402,1135012671898730652),(403,105563317305375),(404,623996740321928744308330168472),(405,562985691509096496),(406,571996610354788214841436921990),(407,512558561478054613483981832224),(409,702630265306341402),(410,118211795902578),(413,981902380739747955),(414,11677909054),(415,76171219002299194923122827),(416,134705007009907),(417,292768064666533920),(418,292768064666468384),(419,963886882650996851),(420,981902380672106611),(429,118211661160562),(431,1085485721589457035),(435,9298023808194401697969),(436,64878769848367),(438,1040455773166624934),(442,58034306108762754844328078),(444,9187564045975429071021),(445,8523413693231168536710),(447,106115020226593),(448,1117014218254172279),(450,995413729243398294),(451,508967238281003056),(455,1085473624679514269),(457,477900471655506295856448012422),(458,128102769434758),(462,869295894494969993),(463,1135039611141693582),(468,986406526632845459),(470,8855419053359653585006),(471,544983388030025759),(472,927847084273958974),(473,113813212414094),(478,76171218898707057644765329),(481,136355616604279),(484,1117005970171084857),(485,1532018),(486,105563720433774),(487,68727262249020),(491,1085484072322023622),(494,1135043461982355571),(500,136905641074802),(505,508967238012370992),(506,131955422773392),(508,639039),(510,1121530462130905259),(512,56826339632434347766923404),(516,9298280537014675341427),(517,8043753311868605218931),(519,9187564043225643262066),(520,64877293592638),(522,563009333156601885),(523,66528171900990),(524,8523377665534265466995),(525,1085497266461343889),(526,1532023),(532,1135043461982658740),(539,62870636662092568835793031),(540,1135044009322422387),(541,614084153285206366998653231126),(542,531472590289027094),(543,121510666264714),(548,7933045819780329840787),(550,13825392702),(554,1121515066619011186),(557,55616823422433217888854151),(561,136903761952921),(562,1049405241550372920),(566,65894390201300223350005895),(567,562999986703556637),(568,8892371099300633370793),(571,121510196109427),(572,1121528813870399654),(588,8154442775811992232093),(589,477901681577526655508297228434),(590,138553297944732),(591,118210990121095),(593,517964540790104138),(595,87421711687819),(596,32989308665903),(597,48384350666783),(598,869297543762387097),(599,932341340871843987),(603,788217356501565579),(604,1135041810500395123),(605,9298280537015010918515),(609,4685796229607872440474244247380110),(610,623994626140793145928648589483),(615,460566893807359615755356463129),(619,544997684231733304),(620,720663362090942603),(621,9298239943588489093232),(628,9298280536463375671411),(629,72845750544066088493457553),(630,9187577545777181294761),(631,571993285550394749589646360710),(633,74962256293718162583183475),(635,7919329327),(637,136354877857907),(640,9298280541962477576307),(641,1085494517749383337),(644,72845344589573134576918664),(646,66497856869814173953056908),(647,8855432564711244300430),(648,136904768463029),(651,9150688560678224183411),(652,9298240007363049431182),(667,127008760782983),(669,68727060693040),(670,74961739721824905826025586),(680,9298239982625781833760),(682,1121523863517569138),(684,9187523502581048737944),(685,981902925864427635),(686,16643973235),(687,9187564043225575850098),(688,995415378846400626),(689,103915862507635),(690,972895727683526770),(693,1121502422705283248),(694,16174211131),(695,623997044287575774020696080499),(696,113262180819002),(700,76171514199764863649734771),(701,63229301284926),(702,134702188085363),(706,1135041810433212531),(716,517963990765789246),(717,616567891160405859623907475564),(719,981904029939548275),(726,1103501769634365555),(730,16643899454),(731,616563963369107839632469803122),(733,138553096355955),(735,571996912696964135681015406706),(736,1015922),(737,563013731270271036),(741,116010557792371),(745,1044962119693836462),(746,15906611389),(748,968391028141899890),(749,725115278295760944),(751,75263565087115524076093531),(753,65894390138245979537924231),(754,9298140883638005981258),(756,869290946021531787),(757,72844901917263208792785049),(758,138553096405055),(760,134698563936348),(761,1794162),(762,8043492048106313932870),(763,1040445325121503367),(764,68727396507710),(765,114905072656454),(766,8486466158039661658246),(767,213308745809960),(768,136354877784126),(769,16913219647),(770,614088687458253926528391045258),(772,788217906391629963),(773,12885868654),(774,7121253952754528780334),(775,74962256090988549654396966),(776,66524815966246),(777,132504104689839),(778,76171514199764864320528555),(779,8523364152535823220878),(780,76171219011314642662596775),(781,16912965695),(782,7718420542),(783,517964540790104090),(784,131955220725822),(786,8855148803289835233310),(787,7382818878),(788,927828394320977935),(790,8855148803294063091727),(791,1135033558256959550),(792,9298086840439994327101),(795,136347160264766),(796,117658348617751),(799,12885868623),(802,136349642924089),(803,64987511238522682488291475),(805,12550668351),(815,74959156763271189135605788),(817,12483543103),(820,8043708259925788049435),(826,571996610502402717420214378634),(829,105563586273341),(830,788217906391621767),(831,544971293200973856),(832,66498779238556251163148428),(834,11678253119),(835,4353954082180255375410),(836,792729753094414482),(837,1294399),(838,8892118868581959295122),(841,8523413693780991525032),(845,131953878491194),(846,106115557187752),(853,869282149794168971),(860,131956832059503),(864,7342335629320457478166),(866,15436791927),(872,131956025974874),(873,7637794315864481456267),(890,932351236409311377),(891,138553901154415),(892,14832836817),(893,113813011112078),(894,131956831797359),(895,517962341498273814),(896,1117024664419827828),(897,102260688543771),(898,981898531509198990),(899,119311441690777),(903,130304812982440),(904,8892199941622327533721),(905,977397681265098894),(906,116562259992721),(907,954876934080757899),(910,63225878478886),(912,16108011631),(914,16644751479),(915,16644882551),(916,8486290489062865330310),(920,9298280541963484004523),(921,936862535705477259),(922,6936818043812565958802),(924,98416425255046),(926,5030609578316005951336709367120011),(927,842260551761551502),(928,96217938935951),(929,65894390138245978464043143),(930,1121528814205984944),(931,869290946692620441),(932,1040449725315334286),(935,968361891486441614),(936,932341340871843994),(937,97310738866190),(938,1085473625417785504),(939,2072695),(940,120407060603014),(942,102814874558598),(943,76169447916704787734986908),(944,1040449725382910154),(945,106115288629401),(946,9335169526511208628397),(948,113810124955694),(951,120407194820742),(954,7121253956603356496011),(955,869290946961080477),(956,1139516820342284448),(957,139103053766856),(958,1121530462063755417),(959,16643530809),(960,16644571193),(963,932341891634380959),(964,102266997956777),(965,8892267506061763010702),(966,720663362091032723),(968,1085494515534741673),(969,75264524642109966758838415),(970,106114953126063),(971,995415378779332754),(972,842269349062525062),(973,842267148361449518),(974,932332543839166598),(975,102815008776326),(977,842269348257251467),(978,1572927),(979,932341340804694166),(980,1135039612752101545),(981,2031735),(982,1085473625686343855),(983,932353985255563403),(984,1121498023584923801),(988,623997044324473749823011897524),(990,851283145722814606),(991,136901614207129),(992,720663362091008139),(993,1139543209829310624),(994,131951999442974),(995,85772107784223),(996,113260301770782),(997,1135009371148263485),(999,864793938631483456),(1000,981898531508961418),(1001,66196252509633430609363084),(1002,65289410557456870878118033),(1003,842269899086880907),(1004,932347939015483531),(1005,869298093719527577),(1006,118211795427475),(1007,66800678634040638034854036),(1008,56826413324833400894414988),(1009,132505715417264),(1010,8855414550312466382990),(1011,16107552879),(1012,1425519),(1013,138553096110173),(1014,8892371093803075444872),(1015,131955691233424),(1017,968380033428332691),(1018,986376289995858059),(1019,136351858401432),(1020,8043712770123626700938),(1022,1135039612819210412),(1023,968376734893449369),(1024,8080646800016091431062),(1027,65289410570967669760229511),(1028,65289669010057027776749704),(1029,968361341193633926),(1030,118208171532426),(1031,4058562951831745773582),(1033,2072639),(1034,66498004470788910746787873),(1036,9298275992726473170974),(1037,87421577379898),(1038,75264524651096822968082605),(1039,455612715245090992391564951686),(1042,563016481593065532),(1043,1121528811319795872),(1044,114363102060679),(1045,563016481592983602),(1046,968361891486474387),(1047,9187271275161110904865),(1048,1040455772025503878),(1049,837765749099577482),(1050,752166013118119958),(1051,837765749099683982),(1052,6936818043812565958807),(1054,869297544769216672),(1055,932333094467453063),(1056,136350247673913),(1057,8892393606303452627088),(1058,66524815949856),(1060,3813538712263556332951467646402699),(1062,1040450275608494287),(1063,1116998271307816990),(1064,1040449725651321031),(1065,8523413693780991524998),(1067,56628070440974),(1069,4464643524681957367833),(1070,1085473624947925145),(1072,103915594293390),(1073,96218677321870),(1074,986402131471908998),(1077,55617118610871343442477204),(1078,6936818044362321772691),(1080,1040428282691182727),(1084,136352327991353),(1085,1040449725315760270),(1086,7084252354570109820987),(1089,1044953324942835814),(1090,936862535503962271),(1091,8560154033698865094743),(1092,118211594494102),(1093,127558852501670),(1094,1080969475833340048),(1096,1135026966690742428),(1101,1139516821147680944),(1102,63225878478870),(1104,75264524642103368145567896),(1105,9187577558973267247304),(1106,1121515067424448672),(1107,68727060889680),(1108,932353987067363466),(1109,106115020226720),(1110,720663361889640587),(1111,106115221528736),(1113,132505379938449),(1114,119310837670039),(1115,136905573990569),(1116,869290946759630990),(1117,4612095881731566354463),(1119,7933054828629254725777),(1122,73752592532275843088703636),(1123,1085497268139204777),(1124,68727060840522),(1125,1121528813870252208),(1126,869298094524833945),(1127,113262583472192),(1128,563013182722416699),(1130,1794111),(1131,8523206506205483950226),(1133,1040449725517127830),(1134,113260167553052),(1136,788217356233130129),(1137,986393881175244833),(1139,128104850071694),(1140,1139516820946149533),(1141,869297544769020057),(1144,4464643538426859503647),(1145,118761685926023),(1147,932356186828890247),(1152,936862535235526801),(1153,1121528812326477993),(1155,1040455772629491847),(1156,1121530463808970968),(1157,119860592762970),(1158,409860005039562783),(1159,869298093518168209),(1160,1121523315976298665),(1161,9298023791147407491102),(1162,616567892008640794358029500486),(1163,16107036751),(1164,113255872421914),(1165,8043694749126906568850),(1166,936862535503962257),(1169,1040450275608510671),(1174,545000429453565977),(1175,531455545710993430),(1177,981899081869263046),(1178,1135039612819472588),(1179,623997044324482757571821109423),(1181,869291496716894365),(1182,119861331779735),(1183,69823804902845402390659094),(1185,869291496649851040),(1186,136902151184556),(1188,1117019164310954048),(1189,486438792837161007),(1190,1085463729074856075),(1191,87421711753363),(1194,968361891486376071),(1195,1121528813870080169),(1198,851277098341736614),(1201,136349643120727),(1202,1085473625619144864),(1203,75264524642109967228846280),(1204,118211594018951),(1205,4058495388490882342926),(1207,139103053611165),(1211,1085473625686147217),(1214,132506990485680),(1215,1085495067505336465),(1217,869298643475431581),(1218,127008761258150),(1226,121510733349021),(1227,355816809376899086),(1230,1121528812594897041),(1231,136903762043084),(1232,1121523315976560841),(1233,4462667441652123926058495919726737),(1234,1121502421899804825),(1237,1121523865061171353),(1238,869298093652418713),(1243,869297544769167533),(1244,932332544577454225),(1245,1044962122311327951),(1248,136353804386393),(1258,121510599155912),(1259,1139516820946280621),(1260,9187564043225576104141),(1262,132505379938511),(1263,9298280541962209190092),(1265,85768014356507),(1266,96768768655499),(1268,1085481873164476589),(1271,1085497268072095913),(1272,106115557032093),(1273,7379494858986439647366),(1274,1044962121035858055),(1276,8892118861434395500689),(1277,1040449725315375251),(1278,1040450275608486038),(1280,614084151772451754113384202270),(1281,1085473625149415592),(1282,517963990832963606),(1283,6420219099265995505678),(1285,4243165518152532975645),(1288,531487981908049942),(1289,1121528813870399686),(1291,64683361205121973517738054),(1293,66497856833785376934101137),(1295,116008611299462),(1296,116009685147786),(1297,9187564045975429071022),(1299,1085463728873414795),(1300,1085463729074946190),(1301,986375739837407374),(1302,132504104632497),(1303,932356186829086859),(1305,1035924132972314758),(1306,837766299459616934),(1307,869290946961055897),(1308,1040455770481967273),(1309,936862535235526815),(1310,1135044011469701289),(1312,869287647553724561),(1313,1139516820744831129),(1314,106115020071065),(1315,106114483200145),(1316,16107151469),(1320,869295894964723857),(1322,1085497266528559277),(1323,1121502422637977753),(1324,869297544030838929),(1325,8043618172539877081231),(1326,896308694488260742),(1327,539799891323714469535376998460),(1329,113811198722191),(1331,972895730300936330),(1333,65288783476248604570755208),(1335,9187564043226314031272),(1336,119311374590104),(1337,106114214731921),(1338,927828394523099279),(1340,563016481593212990),(1342,414381199336292426),(1343,15637995687),(1345,1067455378080784550),(1348,8523413690482456576143),(1349,1135039062124118058),(1350,96768768565387),(1351,788217906391654539),(1353,517963990765748250),(1354,932341341542989970),(1357,69823472938063306794852511),(1358,87421510336535),(1363,47832514215967),(1365,869298644482097320),(1366,4612203982418153283610),(1367,126456320868400),(1371,66498004475292510776819745),(1372,59378594439215),(1375,563016481593237564),(1377,869290946692645017),(1380,64986551913254707258335368),(1383,64987289796530653948436616),(1384,7121258450856128413729),(1385,869294244489199649),(1386,869298093987979409),(1387,32989308665882),(1390,101716906614956),(1392,96768767647783),(1394,1121523315305357481),(1395,9187311814154826997899),(1397,1966191),(1398,869298093920878737),(1400,869298093786661009),(1401,1085495066498539680),(1402,74962256293718159898493070),(1403,1859771),(1404,932341891634380939),(1408,1085487920612253835),(1409,1121530463808970936),(1411,562985691509096480),(1414,132503232192687),(1416,563014831989858363),(1417,788222854126764065),(1418,563016478237351968),(1419,1040427732599685255),(1420,63225945612314),(1424,1085473625216540847),(1425,58337496888945382551404692),(1426,1049465168827113642),(1428,869291496448450713),(1430,563013179299586077),(1431,7969808679346279465096),(1434,103911566827546),(1435,72845455256526777952116878),(1436,981890282084319289),(1437,71334740861516985543000203),(1441,47832514314271),(1442,1121528813870096557),(1443,1035941726299480203),(1444,16107815023),(1445,1121523314097250473),(1447,1121528812259319953),(1448,842269349196734606),(1449,1139547609419391129),(1452,131955220668463),(1453,1085481872895901865),(1455,1121528813870317752),(1457,6493974569610130817105),(1458,981886983952621703),(1459,72845418363038630533013646),(1460,66498483964537087903039633),(1461,9298239963928581505054),(1462,321263112565330333312722423503567937839244),(1463,66196547657538609962229900),(1464,62871780292669494613074056),(1465,103916399558813),(1467,1135039612819316912),(1468,63173938086708093874684044),(1469,968380033428308121),(1472,136354072551514),(1473,1139516821281800360),(1474,869298093987930257),(1475,927820696465055792),(1477,1085473625417654417),(1481,136355548946544),(1482,869298093786652817),(1483,1139516820207952017),(1485,869295894763380881),(1487,72846304009446391815987376),(1488,1687663),(1492,1884279),(1493,1135039612752240809),(1494,7121271971551621914777),(1496,968380033428299918),(1497,4612231017210325721117),(1498,8117553800061904306330),(1499,15436726383),(1500,126456320352314),(1502,126458467835994),(1503,131953073455153),(1505,869295894897729693),(1506,981871590654828571),(1508,105563317993505),(1510,56825306493165181198278796),(1511,126456723005504),(1515,126454441304094),(1516,36557907971070132391120708948521549968),(1517,69521130730605173451858054),(1521,7121289985399704453153),(1523,932333094467477639),(1524,75264524642109967430238414),(1527,91816938922040),(1531,8043712773423704948874),(1535,118761685377159),(1536,72844901921758561143291937),(1537,1040455773166362759),(1538,16913399917),(1541,136353267253359),(1542,138552290541679),(1546,8523368657784717566090),(1547,66496823744058005491163275),(1549,72543260780689007853240461),(1550,71636972158769917806723212),(1554,1121528813870252205),(1555,4239479217460481894408915371786376),(1556,4482848325663525781442146834940040),(1560,869282149592932502),(1561,842269349196734603),(1565,6899870504772298784910),(1566,8855378519866314465441),(1567,517961789863297055),(1569,977345996164481046),(1570,50033282637850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25342a486050761 0x13dc333868304ae 0x25c356863510b6 0x1e943ab85150502) (w 0x1a5c2d880ab01be 0x1841a140978b66 0x1863d2860b0a56 0xf220aec8cf022d)) (q (w 0x1d5c0ae8061017e 0x2ac3d2803301ee 0x95c13f406181ca 0x2f9c1e9883081ef) (w 0x4b45e281830ea2 0x19d40f986c282bb 0xa2c302805d0456 0x6ce1028af880bb))) (q (q (w 0x1a0c0d98b3500b9 0x106c1f2815d09ee 0x1d942a5854900c2 0x1d5c28a80e501ee) (w 0x16cc05580330b62 0x25c05d80df0516 0x167437c85d68067 0x1d5c40e863f001a)) (q (w 0x15242a580330156 0x3dc3ab827f0a2a 0x2ee401a400d8eae 0xa2c0198379001a) (w 0x1d5c28a85b301be 0x1b32006c0ab0f4a 0xa94356403393c6 0x186294803480bb)))) (q (q (q (w 0x25da04bcad30329 0x98c55740bb862e 0x25bc188897d0492 0x37c14585cd0b66) (w 0x6242e88977031e 0x15c0584097812e 0x9bc5ad40e584d2 0xac04b80e5038a)) (q (w 0x6540c9896f1166 0x4aa04bc4950312 0x1d8c1ac40e583ea 0x9c4008866f0f8e) (w 0x6240c7818d0166 0x5763b1835081ef 0x62407b831d1801 0x7d607a800883e7))) (q (q (w 0x57204bc09701ed 0xc740f9801110ba 0x3dc0c480970166 0x25e3e280348023) (w 0x3de00188511061 0x1b6a0aec52703bd 0x1a0c2c6801106d2 0x64c19c831d17c6)) (q (w 0x72a008c1770f8e 0xc740c483550576 0x18f436180e90b66 0x2ce40828a0481d3) (w 0x1a5c36181d7113a 0x16cc07484930c7a 0x4164aa800881d3 0x220e5c7430011))))) (q (q (q (q (w 0xacc2d981cb12d2 0x3a424984950fe6 0xdc200884883af 0x23a40eb813f09b2) (w 0xc7407481890fe6 0x13a0ebc0110cde 0x20b4082404f951e 0xcc40c4858d009e)) (q (w 0x16cc45f86970d6a 0x75c0c986a7033a 0x13e24a849701d2 0xda434140e98332) (w 0x29c0f88a50820b 0xfac1f88620833b 0x2bb4106402d805a 0xb40e283170176))) (q (q (w 0x1b34245877b091e 0x16cc34b83311416 0x163424381890d86 0x3a4008866f172e) (w 0x22016c04f0cae 0x2ee4aa87f50752 0x1bd40c0812d1231 0x75e05d86cd101a)) (q (w 0x22e40f8c58d04fd 0x1bc0c180451036 0x624016895503ae 0x3a4008866f090e) (w 0x18f40cb86568023 0x4602780110c56 0x1a5c2d88a0b0d99 0x195c24386c30b66)))) (q (q (q (w 0x2ec44b4881a805b 0x1832027c0f31862 0x16f416882cb09ee 0x59443540e98b1a) (w 0xd6418d8317038a 0x11dc02780e906aa 0x62401680f31862 0x460cd818d0022)) (q (w 0x2e0a016c58d02b9 0x41457687791586 0x13e0c4858d0db6 0x712074c58d06d1) (w 0x107c19d410591ce 0x596210833a82bb 0xba012c0250241 0x29ac0b5816d0932))) (q (q (w 0xec10281c501a2 0x7ce0438b1683af 0x95c5af82111211 0x2341bd420d84ba) (w 0x148401a421195ea 0x1e7c1bb87f88457 0x1b0436a42bd82aa 0x61c071858b0ff2)) (q (w 0x10ec3fc42bd857a 0xa942518b38858f 0xe6435385b90fd6 0x9dc4dc80a5110a) (w 0x62412483c707f2 0x13742dc82bc85b7 0x53439f84af05b6 0x914266800903de)))))) (q (q (q (q (q (w 0xa2c483808d0da6 0xb6e575857a857b 0x74c2c58c430ab1 0x53439f818701c6) (w 0xbde2638365011a 0x1824087810d0b55 0x243d18151057e 0x241c26386df05ee)) (q (w 0x2232087c2bd0516 0x1f5c3d78545014a 0x132c08288a91476 0x43e046828b021e) (w 0xaf62c585b9058d 0x1c07185950e7e 0x43c046814d030e 0xa2c48342c78d86))) (q (q (w 0xf44263893485ef 0x9dc03180190746 0x18240d2819f0516 0x1e8c0a88863057e) (w 0x243cc86d30fae 0x43c2ca82c705ee 0x1822087c6c3011a 0x1e8c0a882bf034e)) (q (w 0xd4c4a282bc858f 0xb6a15ec2c70d86 0xfe417682bd04c2 0x38c39f86c3078e) (w 0xbdc004814d030e 0xaf6046810f058e 0xaf4121834d05e5 0x53425781870e72)))) (q (q (q (w 0x43c16382f70012 0x964555410f811a 0x1e7c0ea84c2857b 0xb1e0c181850516) (w 0xa2c0ea84c31875 0x61e3cf818685b7 0x61c0bc886d01fd 0x9641bd81c5046e)) (q (w 0xb1c16d828b034e 0x5e62d9810f057a 0x90c0fb85b91515 0x16e418042bd821e) (w 0xaf439885eb1382 0x5e4122824303a6 0xcb417941798b66 0xa2c3d481c51642))) (q (q (w 0x21c087835702f6 0x2eac34e42bd84c2 0xa2c10842bd857a 0x71404384e903a6) (w 0x16cc0bc8305057a 0x5ec01082f28423 0x8f411d81c506ae 0x21c145837b03a6)) (q (w 0x16cc08781790422 0x43c145837a82f3 0x1d02108c0870b66 0x21c3cf82f3050e) (w 0x281459c42bd847a 0x32407180ed056e 0x16a4229815d0012 0x1b0c2c581c70f3e))))) (q (q (q (q (w 0xa6c2dc85ed054e 0x1aba076c2a10552 0x122446e42c794be 0x30344858825181a) (w 0x3b436f803505ea 0xaf45b985b90bda 0x74c361858b038a 0x43c04380810422)) (q (w 0x22076c1790b66 0x17b2108c8790e7e 0x7cc3cf42bd8b72 0xd1446742db85d6) (w 0xbd43de8249043a 0xaf416d81830312 0xaf42bd42db821e 0xffc2dc890a85d7))) (q (q (w 0x15a427a858b0aa6 0x15a41e78c0b181a 0x43c1758c0b181a 0x38c41a42eb8d86) (w 0x1b0c2c581870422 0xae20c3c1d5057a 0x54417980e304f2 0x71c0c382090f46)) (q (w 0x61e15e86c30b16 0x18c2108c2bd0439 0xb142ed421d8a56 0x233c10e81410306) (w 0x91412482111816 0xb6c17582bd030e 0x16cc0bc80ed021e 0x259c5f4850081db)))) (q (q (q (w 0x3b414582111692 0x1a0c0bc85b3021e 0x1f2c43e86ae81db 0x5e617a8abe821f) (w 0x220c3c30906ad 0xf5a108c19500e6 0xf6210ec35f0e2e 0xfca15ec0730e2a)) (q (w 0x14a436c42db89aa 0xf4023816c85d7 0x1b34034869685ef 0x6ae0d58c168603) (w 0x43e08787cb0d1d 0x5400e847d07bd 0x2fda188c0c10206 0x40c00a801d0006))) (q (q (w 0x304188841306c2 0xcb60d6816c8623 0x28841b6858d02c1 0xa2c0b0c3c707f2) (w 0x111420183d70466 0x1f9c30e43378622 0xfe41eb8337145e 0x8cc2018445078e)) (q (w 0xe9c0b043378622 0xc44119828b066e 0x2774414800882c3 0xe9c20180c102c2) (w 0x19c20b0c311066e 0xf1c1fc8bd70c4e 0xe3414889ba8467 0x134219bc3350c2e))))))) (q (q (q (q (q (q (w 0x1a0c3128a0705b6 0x19cc19b806514c6 0xcd44ee87150f8a 0xf8406083c707f2) (w 0x8cc222844103f6 0x1dd41e642db8622 0x1f142798b6b16a6 0x2be219bc28b07c2)) (q (w 0x298c3828337042a 0x13540f480fb10a6 0xdb42658a670036 0x7ec16d828b0b1a) (w 0x111422080c10466 0x2be20f4c1610622 0x214c10a80850e0a 0x1c1451941fb8516))) (q (q (w 0x299c0fd81dd010a 0x77642981dc83f7 0x13cc0e28ae70ef9 0x7745a381d31866) (w 0xf7c1cc83010036 0x24cc0fd87ef00e6 0xfec533801b01f6 0xa2c06085ad03d2)) (q (w 0x1104222840b06c2 0x63a0eec1610622 0x91a0fdc18905ee 0xfe419e80850e0a) (w 0x16340b08445078e 0x220eec31103ba 0x3040ee83ab11ee 0x1104222840b06c2)))) (q (q (q (w 0xf2c0eec31102c2 0xb6e0b086cc8467 0xe6451782290d05 0xe6415e422980d2) (w 0xb6c34b80690452 0x8cc19a821d07f6 0xc4422281e903ba 0x5ac08488cc83bb)) (q (w 0x2400a87d083d3 0x7740b084450182 0x11143d741618622 0x104c1a385f283bb) (w 0x104c1b083aa8453 0x30421a82bf08fa 0xf1c1fc832e8467 0x163403086d8857b))) (q (q (w 0xb6c0dd883085b7 0x1b6c10e83350516 0x11144068049057a 0xb0c11986c301f2) (w 0xf1c1fc86a70c7a 0x11f41d541bb82c2 0xafc044801d0766 0x8ce0b080c101fe)) (q (w 0xe342778c3d0c11 0x104a15ec9bb10a6 0x195a161c3610742 0x29240d182db882a) (w 0x1a5c370821d0f5e 0xf2c06f86cd101a 0x58422084450816 0x6ee0dd823308fa))))) (q (q (q (q (w 0x26ec39e84dd0579 0x110407c80c1109a 0xcf210ec1610106 0x163410e82bd9466) (w 0xa2c04180470092 0x6ec1b083350756 0x3e41e383f908fa 0xaf20ddc23302c2)) (q (w 0x20c1e383f90d8a 0x1c9210ec3ab0092 0x24d436842338b52 0x641e88a7f14fa) (w 0x37c2d487eb0522 0x218c123839907f6 0xeac02487870106 0x8cc00587e90846))) (q (q (w 0x60c0cf810d043a 0xd2449e86c301e2 0x11c04184130846 0x6ec07982c30756) (w 0x3c443280c102c2 0x2e0b080c10376 0x1b0a00cc1d90d85 0x38c1b28445087a)) (q (w 0x67c54740f187f6 0x1b0c2c980f0821b 0x543ce419f888a 0x2c0cf80c107be) (w 0x11fc0c1400b82c2 0x741ef83b30756 0x6240b08a1f0112 0x77415f40158016)))) (q (q (q (w 0x58400a800b0312 0x3c40c487ae8183 0x3cc3618593002a 0x2e00581610182) (w 0x5618489ad0935 0x1aaa060c1ad03d1 0x79c5d640838106 0x6b412f89e5014e)) (q (w 0x3c610287630076 0x1d8c0788ac303ad 0x248c5198045040a 0x21400581ad0006) (w 0x110c22c871281e3 0x1bec0ff80f082c3 0x5844918a330092 0x1260058003010a))) (q (q (w 0x1b8a078c00b088d 0x183a016c671005a 0xae426a82811356 0x163401681cf097e) (w 0x99c01f850e805b 0x884132816b02ea 0x23341ab81090ec6 0x12d413e419f835a)) (q (w 0xb6144802d0377 0x4ac069857f0612 0x229413681ed0dfa 0xc643b181c506b2) (w 0xd94522819f063a 0x1a0c0d680e301e2 0x3ec1e383f90092 0xc081800b1246)))))) (q (q (q (q (q (w 0x10b4069832c81e3 0xd941b5802d06c6 0xfe40d68015088e 0x11c0718923078e) (w 0x1a0c296803d0746 0x2c07880fb0092 0x231a00ac0030206 0x17543b181c501ca)) (q (w 0x5ac19683150632 0x541af836301a6 0x3c402383a3007a 0xc08180fb035a) (w 0x6b46138732802b 0xfc0b0402d80aa 0x4540898707005a 0x40c00a84430216))) (q (q (w 0x56a00ac00301f6 0x29c1dd826b1306 0xfc02a8b9b0152 0x146a016c1490296) (w 0x56c1e2831d0632 0xb41fa88cd02ce 0x6b4023814b0292 0x1872016c70700aa)) (q (w 0x15841ac81e30d72 0xc243e9832d0cc6 0x5ac18a8319038a 0xb43838055035a) (w 0x22d408581150226 0x5400180fb0206 0x11e1ce812a805b 0x3ec08881ad0739)))) (q (q (q (w 0xacc2b040498006 0x3c64f888cc81cb 0xc07d81110092 0x4ac02987628093) (w 0xc07d81ad0092 0x3dc10b4049805a 0x22ba029c6830516 0xf406040f7835a)) (q (w 0x14e02a80528183 0x304029820b0095 0x92406985f30b72 0xd4406881c504b2) (w 0x1572029c1ad0212 0x1802060c0351356 0xfd41b1839706de 0x15840b889ab00aa))) (q (q (w 0x2d6431480530182 0x96434286830126 0x3dc0e2890f03de 0x540d6810306a2) (w 0x3440838109005a 0xc07d804901a6 0x1a0c5ac85b48093 0xd2029cae50cc6)) (q (w 0x1a0c5ac80531752 0x2b0c184866313e2 0x3ec0168015035a 0x12602489f10006) (w 0x27c40b18763008d 0xa52023c1ad0632 0x1e52029c0490292 0x2d643418243148a))))) (q (q (q (q (w 0x12401f804500a6 0x14e00180fb002a 0x42416a838102b5 0x11c0a4814b035a) (w 0x3ec00a802d0092 0x11c46680530006 0xc07d802d0092 0xb61688754802b)) (q (w 0xe3c3b14047835a 0x6b400a804701e2 0x71200ac00301f6 0x540fa4047946e) (w 0xd8424880e48093 0x27a44ee844c80a7 0xcc44558b29038a 0x1560d383610ada))) (q (q (w 0x154049c26104fd 0x15b404940558ada 0x15b413f40938d2e 0xd643c481c48183) (w 0x68c1c780f19156 0x210c02a82dc81ef 0x2bcc046807b103a 0xd5c0e288610e1e)) (q (w 0x45a02ac0c11156 0x1cc43c341098ada 0x4242948ba10db2 0x42e06080ab0fee) (w 0x27940208a9d1069 0x1b0a089c20f151a 0x1c7416480c906b6 0x71c3a0817d02f6)))) (q (q (q (w 0x1b7c08982410486 0x7144a28b210546 0x1540d3863d0216 0x15b419882bb0f12) (w 0x15604986970182 0x15b419887870899 0x1a5c04980c10217 0x28f439881da8227)) (q (w 0x210415b41158166 0x10454e81c7022a 0x83c0018a8d13ca 0xd642b683310226) (w 0x24c02a86970182 0x44c10c810a8227 0x24c060805506a6 0x68401a40558d2e))) (q (q (w 0x148434b83310312 0x1a5a049c0550db6 0x743fc40c18436 0x1b343f58919107e) (w 0x5040a881551036 0x7609682df0b66 0x30602a80c10db5 0x192c01a401d803a)) (q (w 0x743a88ba10182 0x242f48656803b 0x1b342e085df082a 0x16343d585f30bc6) (w 0x164c361801f0d2e 0x163406f813d180a 0x17e437040c18f56 0x1b6c1e383f90182)))))))) (q (q (q (q (q (q (q (w 0x44e11586da8217 0x7408ac5b30125 0x16e4366413d8182 0x1b840858055002e) (w 0x24c00e410b827a 0x186c22640938182 0x454060810b0126 0x2e0a00ec0c1003a)) (q (w 0x275c1ac835504b2 0xd5412c89828127 0x7e2060c77706b2 0x1a5c085cb2d05ca) (w 0x1ddc1ab8657060e 0xb3416981c504a6 0x4de09b8696822b 0x71426a83050aaa))) (q (q (w 0x94c17a8657070e 0xd54060824904b2 0x1b84602811506b2 0x1b6c290801d0cde) (w 0x24c3bc89448183 0x1a2c2da40938182 0x1b6c29080c1803a 0xc2c03540938126)) (q (w 0x45a035c26106ae 0x17cc36687eb037a 0x4560978ad70502 0x1eac16e80470cae) (w 0x1a5c17a801d0cde 0x1e24116860d0b7a 0xd5c455835900d6 0x2c9209ec09304c2)))) (q (q (q (w 0x152410c813d0e8a 0x1ac3c4870f038a 0x9841ab88ab06b2 0x2ea403040938126) (w 0x157c36140618db2 0x71c15b8aa70b1a 0x39c03087310482 0x1a2c15d82d50c7a)) (q (w 0x2cc130801d0cde 0x2ddc34e893680c3 0x2cc51e80610f5a 0x14a4060806184c2) (w 0x42c32b40b38db2 0x2f0c37086970183 0x7433780ab136e 0x1a5c18a80c08157))) (q (q (w 0x1b845d5869d038a 0x2cc3d6801d0cde 0x74c54140c18156 0xc5c44d81c513de) (w 0x1eb405980ab0182 0x133c31e40ab84c2 0x19bc3c481c50e22 0x1843d58261003a)) (q (w 0x24c055834b0576 0x3062d9800d0167 0x452059c6130165 0x1fdc51b865705fe) (w 0x1b8430986970166 0x1eac00e866f0182 0x17e2030c0ab00c2 0x1b8436d801d0d16))))) (q (q (q (q (w 0x2ae20e85b300c2 0x1b6c290868b0031 0x1b3200cc01d00c2 0x16c5bc40b385b6) (w 0xe641a789450ec2 0x1414464859b03ee 0x1ce42db84b10526 0x267c4f8835b08a2)) (q (w 0x2140458c150012 0x22e1b98b4b0a42 0x1d243f2800b1245 0x292405981af0116) (w 0x2ea42e083730be6 0x1a2c08987ab0b1a 0x18405586970db6 0x6600c801d0126))) (q (q (w 0x10541d681af0cad 0x17042f98a490d9a 0x44c2c686db0a42 0x1a2c05586970032) (w 0x660308093003a 0x16343368017012d 0x16cc1e585b90cf2 0x1c1a00bc6650d16)) (q (w 0x21343b0854b076e 0x248c00589fc803b 0x2764045c99f00c3 0x25e12e82448127) (w 0x2ae03086f90ec1 0x152a04bc1d3012d 0xdac06d40b39166 0x332060c35b08a2)))) (q (q (q (w 0x115c30b40cd880e 0x235430140db80c2 0x7c34140e79026 0x44e07385988217) (w 0xd208ac0e70821 0x39c0ec403581ce 0x556073861c827b 0x1b8a0b0c45308c9)) (q (w 0x18b442b84d50ba6 0x94c26d86830606 0x9240e285b30796 0xd5c2568a450576) (w 0xc243768b9311d6 0x58e3ff81ad14ae 0x59e030845f09e5 0x15ea0bdc0591799))) (q (q (w 0x1c8401a417d81ce 0x69403e817e833f 0x163422f85648347 0x39c31041a78f56) (w 0x6be0c4882c835b 0xa920dec0e70cfd 0x39c1a241cf81ce 0x76607382b683af)) (q (w 0xae20edc0e70685 0x39c53c41dd81ce 0x7a6073841683c7 0x2fa0f7c0e7127d) (w 0x39c13940bf81ce 0x7e6073823083ef 0x197a105c0e70b69 0x39c000420f81ce)))))) (q (q (q (q (q (w 0x74607381d08003 0x203a02ec0e700b9 0x39c027421781ce 0x876073862e809f) (w 0x8aa074c0e701d1 0x39c31b422b81ce 0x56003801481cf 0x1e5a118c7c70cdd)) (q (w 0x164c0ee40e581ca 0x17e0e1805e8467 0x13da023c747008d 0x1c42442598b1a) (w 0x1842cf88da84e7 0xa4627d80348513 0xe9c43d80030e51 0x209410e4293810a))) (q (q (w 0xaac15d805d05d6 0x1be4216842f0976 0x12140878325090e 0x238c20181c503fe) (w 0x277412e8545067e 0xa3c1ed86fb1602 0x16c45a385f3000e 0x21ec1498a33040a)) (q (w 0x9240428003074e 0x21ec2f9858d033e 0x67a02ec085074e 0x1744f28a7f0ffa) (w 0x16342d88a33040a 0x21ec51780030be6 0xd202ec085074e 0x3ac508419f8f8a)))) (q (q (q (w 0x9762c5869b043b 0x12ac2298b2f12c5 0x1a340db802f038a 0x1bec337825d1602) (w 0x40c1d38a2f06ca 0x71c4318003000e 0xd40228085048e 0x17cc02e86c30b16)) (q (w 0x6de0ac814b02a6 0x285a12ec25d0f89 0x6dc106845308c6 0xc2fe8a2f06ca) (w 0x2a3401a825d07ca 0x11412381c70b16 0x1b0c0ac81530be6 0xe9c04283db00ba))) (q (q (w 0xd4508869a836f 0xa3e07587c484bb 0x1b0c2c5825d006a 0x91c0e381b704c2) (w 0x5640a985f3151a 0x11602e8085008a 0x1fbc28782290909 0xe9c04283db000e)) (q (w 0x1ff20a9c04500ba 0x19da0dbc9e514fe 0x1b8407582811056 0x1b0c2c5843d0d2e) (w 0x2c20f87a70af2 0x131403181ff07f6 0x28bc1b281b70a8a 0x17cc14585b90b62))))) (q (q (q (q (w 0x1742fe83db13ba 0x11458080030df6 0x6ca005c085074e 0x12a005c00b04ae) (w 0x306a031c2050442 0x214031804b10c6 0x6ce37c8bb48097 0x62c08781d70d4d)) (q (w 0x16a459782a302d6 0x60c08181b307fa 0x1c5405280a30aee 0x2bd4272810504ee) (w 0x12c01d8237099a 0xf6c003824900c6 0x16e42d880030bfa 0xe9c2f9828b00ba))) (q (q (w 0x2c00c8085008a 0xc45b7818e8097 0x1bfa031c1890306 0x6ac2538639110e) (w 0x296361899501ae 0x35409380a10249 0x1822050c103036a 0x16ac0508645034a)) (q (w 0x43c35381db0576 0x1c540d98063014a 0x16c41ed83650df6 0x29fc00c85f30b72) (w 0x279446b81d3145e 0xc02e85fd000e 0x11402582430076 0x2c0a98085074e)))) (q (q (q (w 0xee0aa85f28017 0x2c341852d02a9 0x4341400b8be6 0x12e0c48184808b) (w 0xd202ec249039d 0x149401a40638a5e 0x1a427f82e68143 0x21c4a7800880d3)) (q (w 0x9b459440818102 0x2d641c78a45038a 0x196a040c0810d06 0x57406440a58a42) (w 0xb5c231812a81ab 0x3ae07581dc81af 0x40e0f0899f1211 0x41635183c9039d))) (q (q (w 0xb9a093c2811259 0x1a8c095c61115c2 0xb1a0a9c2810d7a 0x9bc281415d837a) (w 0x95412981948317 0x3d40118b2e836b 0x75e41286de83a7 0x8020eec52703f1)) (q (w 0x20fc00441ff905a 0x20e4168083101a 0x203401b840104e5 0xc7447481810306) (w 0x8162ad80de8403 0x8a602a824f0db5 0x21c34182050dc2 0x50c09f80090396))))))) (q (q (q (q (q (q (w 0x7fc315882d0282 0x4fe0c480830d6a 0x1b840ff82290c55 0x203454786830402) (w 0x20c35a813f0302 0xa7439a40838312 0x10401b80830612 0x4fc0c08183101a)) (q (w 0x2201bc189105a 0xb7c125881b115a 0xcc199404192aa 0x7c406f40338d2e) (w 0x1a0c34b80330dc2 0x6240e0803104be 0x18f432b81970c56 0x2b5456e83548107))) (q (q (w 0x20c01986e1172e 0xe402080bb12aa 0x1a0c0c4806f0306 0x195c0cb862b0032) (w 0x1b82041c63d006e 0x9940e28033062e 0x674018403384d6 0x6434180830066)) (q (w 0x255403781830072 0x65c31580410176 0x62431e80370cae 0x96406f88908063) (w 0x61437a807b0d06 0x10434b8031101a 0x195c0cb862b0176 0xc631e8189006e)))) (q (q (q (w 0xce0c48a471285 0xc43f4882f0415 0x1ad2019c0330032 0xde29985311106) (w 0x37c26a8c05070d 0x1a0c36d85270aaa 0x4fe3d580008107 0x71429381550106)) (q (w 0x9c413582650db6 0x6434180330492 0xc40c880310462 0x1984107865a8063) (w 0x5600a80088067 0x20e0c48a410061 0x20c4f88b850061 0x9943ed80308283))) (q (q (w 0x50604189f10282 0x243c0e2818915e1 0x20c0e241438062 0xc1c09b86568107) (w 0x50c17a81410106 0x1eac08b41378cde 0x149c34b8265134a 0x62401880190d06)) (q (w 0x64653981c48303 0x1b820c0c0310302 0x60436d41978666 0x60418380828303) (w 0xb40e240838286 0x6060c48965005b 0x7d451387e903bd 0xf0c45985d90fba))))) (q (q (q (q (w 0x19bc0c489a514aa 0x20c0c08271026e 0x50c11382190062 0x2e2a041c0310322) (w 0x4de01880830596 0x37a0a1c37f0105 0x4bc0cb8031009e 0x50409b86570d2e)) (q (w 0x19bc0a1825f0d06 0x62404182cb107a 0xc4568804f8062 0x1d8c01281c48107) (w 0x2c4c40f402581ea 0x3bc00a412f8312 0x56027818d0062 0x4de0c682d113e1))) (q (q (w 0xc20a0c523022d 0x4be00a804f025e 0x945b28221030d 0x4840f683508287) (w 0x2974224418185a2 0x6040e2805b159e 0x50c00a8009018a 0x6240b781750072)) (q (w 0x20c027818d0062 0x27c4168839c8073 0xc4027818d0072 0xdc01a41438312) (w 0x48201bc6df0b0e 0x9400a8143026e 0xc40c480390632 0xe6041804f031a)))) (q (q (q (w 0xe4a0a1c7590319 0xc640128015026e 0x13c0c680310312 0x20041b141818106) (w 0x1c1c09180270026 0x50c07a802500b6 0xe40c0816f02ea 0x13c0c680310312)) (q (w 0x3d440340278106 0x2c8c3b1403988ba 0x50c3ef813706ae 0x26542488039002a) (w 0x13c0c680310312 0xe242274039804e 0xdc341405b88ba 0x79c092812f08be))) (q (q (w 0xe5402d802f05a2 0x5402780310312 0x48409b8356805f 0xc40278015005e) (w 0x1d842b040378312 0x135c34180e90db2 0xe40e286db036a 0x275437c84530576)) (q (w 0x48c16a86df08ba 0xb4401b8a03004e 0x62400a802f0242 0x1b7a00ac0830062) (w 0x2d9452b816303ba 0x1e54133816b0d06 0x9418c80390442 0x13c0c681890106)))))) (q (q (q (q (q (w 0xc641ab8031002a 0x6340418015004a 0x5602780310312 0x20c01881890059) (w 0x20c51681891276 0xe52012c04f031a 0x124094844f0026 0x62422f82d51356)) (q (w 0x63401880150196 0x161c1154013809e 0x9400ac6db0dbe 0xb4443540138026) (w 0x9605b81c51652 0x1d3c01f8be70011 0x23a422d402796f6 0x9c0488763038a))) (q (q (w 0x1d3c01f80f3004a 0x9d42eb402796f6 0x1f0c04c83570a2e 0x3cc01381bf0636) (w 0x4424b8384804f 0x3cc5bd802708ee 0x62401880131486 0x20401a401181be)) (q (w 0x16c40af4027811a 0x7c3bc8025004e 0x3cc06f858d0022 0x290c5bd874f007e) (w 0x460c480310026 0x14b400fc7570069 0x3cc00888e10d06 0x22008c0310026)))) (q (q (q (w 0x2dec012c03f004a 0x9e079874f12aa 0x291c00483a91121 0x2dec01f802714b2) (w 0x9e3a7807d12aa 0x117c3d580870089 0x1d3a016c74f17fe 0x3cc5bd8025804a)) (q (w 0x6240188013005a 0x94c4ae8356805f 0x6ec26485bf0122 0x114422f84290a7a) (w 0xd6c06185650ebe 0xbc004824b129e 0x1d3c01f8027005a 0x17640088b7b0312))) (q (q (w 0x9e018801301e6 0x48422e800f13e5 0x22ac1aa82a7024a 0x4c07981890e9e) (w 0x3e01882cb0382 0x87c0124027804e 0x2dec079835506b2 0xf541e983c4804b)) (q (w 0xbd458c881a805b 0xc45bd8027025a 0xb4048402f8026 0x2e54111822104a6) (w 0xd8c24e802f06ae 0x3143ee888908a2 0xfc1d4894f038a 0x941688b7b0e9e))))) (q (q (q (q (w 0x3cc0c48011001e 0xfc00480310026 0x4c5bd81890e9e 0x12044b4400f8062) (w 0x962ad874e8023 0x943a7801116f5 0xc40098027001e 0x74435a400f8312)) (q (w 0x2ffa008c6830f56 0x19f4008401388be 0x460c480130112 0x29a009cba90069) (w 0x612012c0af077e 0x4607c81890022 0x3c02580751791 0x1a0a008c0f90022))) (q (q (w 0xdc440440279066 0x16402b8363038a 0x8c5ff80a8805b 0x4400781950312) (w 0xbe008800f0326 0xc6008800f0325 0x4a409180d30059 0x3d40ca802303a6)) (q (w 0x3c0c4802f0062 0x44007818f0022 0xbe22f820a805b 0x1ad403b86830a66) (w 0x62401180a900f2 0x6540c7870700b2 0x64c008802d001e 0x652016c011001e)))) (q (q (q (w 0xde0088031801e 0x3c01b80230325 0xf2c07040238022 0xc55b84810566) (w 0x87c1df88f3000a 0x74c09481eb038a 0x2ffc24f8363004a 0x8c07a812301a6)) (q (w 0x654016818f0326 0x14c0088189001e 0x1424f88f306c6 0x3d409180d30e2a) (w 0x63c0c980230312 0xb40078011032a 0x1b6c292802e8007 0x65438a86b51166))) (q (q (w 0x64c016800308b2 0x5c2001c011001e 0x624026814b02f2 0x1212002c195031e) (w 0x229a008c40d028e 0x1df426a811916c6 0x1436f845f0812 0xc8c11380b30db6)) (q (w 0x5c406884b906ce 0x1340a581ab16de 0x6242f980110012 0x6540c781930006) (w 0xe5a008c5bd001e 0x1b6c26f836f1166 0x1a9c5888525176e 0x6540c9802b0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c246800f0d6a 0x2c0c989950922 0x63c00180090022 0x2c14b858d001e) (w 0x8e00880030012 0x32c4ca87070fa9 0x44248802301de 0x3c0ca818f0326)) (q (w 0x8e2d886e08023 0x3441b340118022 0x9602681ab02e2 0x22cc124853b0db5) (w 0xac05480a707c2 0x10c1d28b6f06c6 0x63c0c98189009a 0x2b3a016c00f032a))) (q (q (w 0xde24889950056 0xdc0b7829b0449 0x24065840d0c8e 0x64c0018189005a) (w 0x16f40078195031e 0x63c00880230eb2 0x22008c003001e 0x440c483a90006)) (q (w 0x1ad42c681d08047 0x2a3c341800b0be6 0x8e00880230312 0x3cc0bf806f0011) (w 0x3c01181990336 0x440c483a90006 0x4600180110ede 0x1ad429981a70069)))) (q (q (q (w 0x66c470868300fa 0x3c0af819901e6 0x3cc0c481850022 0x45a011c00f0332) (w 0x14cc0018009034e 0x66c47086830d6a 0x68c007819901e6 0x3cc0cd86970046)) (q (w 0x612011c00f0332 0x3cc0cd802300de 0x8e0c4800f0332 0xb6011818903fd) (w 0x1f0400181af0011 0x3c5e480f30312 0x712011c023005a 0x1b32016c321063e))) (q (q (w 0xd9435a80110bf6 0x3c0178192806f 0x22cc48b8023005f 0x64c22c86b5032a) (w 0x111a01cc00f0046 0x1160aa803f866a 0x96c0518ae714d5 0x5b40968c448093)) (q (w 0x1c402480a7020e 0x13435a81930312 0xd2024c195031e 0xab445d404b9742) (w 0x1a0a027c24d0656 0x19bc36d804f0092 0x161c3ab86df0dc2 0x4436680e50096))))) (q (q (q (q (w 0xc0048ba10212 0x111c1fd844f0d2e 0xdc00780230072 0xdc01c8ba1008a) (w 0x114077844e808b 0x8c0c980370072 0x1c9c01a4037801e 0x3c01b86a68073)) (q (w 0x16440a086da806f 0xfb438380610db2 0x64c0ca869707ce 0xde01b8023001e) (w 0x13c2022c07f0d05 0x98c03f854d11ce 0x148c29886db0d06 0x12e1ad844a8093))) (q (q (w 0xdc01880490069 0x8c36c86df0b06 0x2dc456780088093 0x63c024835d0056) (w 0xc4001800f0312 0x3c0c98023006e 0xbe435340318046 0x18a024c569079e)) (q (w 0x1ad436f86d90b06 0x215c34140318062 0x2a4124825b00ca 0x13406881070162) (w 0x228c2f886da809f 0x7144b78b670dc2 0x1cc5b880290056 0x6540c781930312)))) (q (q (q (w 0x3bc0254053890e 0x158422a80530012 0x3c0c9845f0006 0x4944ce87b08097) (w 0x117c07780cb0fba 0x15dc167877c80b7 0x24029805113be 0x25bc2b78b4f00b6)) (q (w 0x6540c780030202 0x3c0c4819308be 0x14bc0aa40518096 0x12c02880538d6a) (w 0x14c36c404b8db2 0xd8c0628b6880a3 0x3bc06587dd0896 0x16b41b2891480a7))) (q (q (w 0x16e2c4844b089e 0x56c154802d06cd 0x16c08881070efa 0x2b401485290966) (w 0x24108804d16e2 0xc028810100a6 0x117c36c8195031e 0x3c0c4804b0326)) (q (w 0x4401180370062 0x34c04e836280b7 0x7140ba891b0446 0xa40158367004a) (w 0x8440268b71015a 0x63c0c981890012 0x3040294063832a 0x296c056406f81de)))))) (q (q (q (q (q (w 0x1340ad81ab06ce 0x1d60c4804e80e7 0x2c40548a5b0049 0x1d4227837d0712) (w 0x24031804d00e6 0x16c06f845500de 0x63c00880030096 0x64c22f86d9032a)) (q (w 0x3c0118189006e 0x163408a40258062 0xc635a80110d9a 0x114c2a784d505c1) (w 0x1494017404b8b02 0x1b6c131804a805f 0x15a405586b5005e 0x1582017c6df0dc2))) (q (q (w 0xd8c1da80ab0062 0xc601287dd0022 0x7e2025c45d0fa9 0x7a202dc6b50a56) (w 0x16c36f40638a66 0x14c0b6845f13f6 0x12c1b1803100b2 0x943ee80ef0312)) (q (w 0x8c00781950196 0xc6011800f031e 0x1842b08b190d2d 0x1b3409d80250022) (w 0x25bc370869705f2 0x4403085610832 0x3c011818f004a 0x12c3e488d08097)))) (q (q (q (w 0x10644b786e10d2e 0x9400880610ac2 0x12e0078023031e 0x158402588cf0425) (w 0x18400780110d2e 0x28435a404b804a 0x1b6c2c6802500c2 0x152c52d8c1c80a7)) (q (w 0x2cd202dc269166e 0x1be0b6815b025a 0x1bc068818b0389 0xdc0c4805300b6) (w 0xc4004804d0d2e 0x8c0ca818f0006 0x94008804b001e 0xfe462803e80a7))) (q (q (w 0x2ae402dc2630d05 0xf14285851900df 0xa84092803f06c6 0xb40e2839b0552) (w 0x2b4014802b043e 0x7ec0ad8a5b0152 0x1a5c01b818902da 0x18435a80110d9a)) (q (w 0xc4004804d004a 0x8c0ca818f0006 0xfe029804b001e 0x96c03289970d05) (w 0x41c05880a90492 0x1ad434b80370312 0x24026802500c2 0x3440ca80030062))))) (q (q (q (q (w 0x8c007818f007e 0x2c40f5812880a7 0x2cec05640738052 0xb40e28367044e) (w 0x113c1b7836300e6 0x9401b818900a6 0xc0188009009a 0x34c068804b032a)) (q (w 0x8c007818f007e 0xd8c1118b6c80a7 0x2b4014802b038a 0x14c55b8a5b0152) (w 0x12c01f80d101a6 0x63c0ca8009009a 0x44001800f0312 0xae01880370046))) (q (q (w 0x2adc0ba8a5b05f5 0xfe0ca818f0312 0x65401780630d05 0x1ad422c83630782) (w 0x11744b789d50156 0x3c22f86df031e 0xfc4ea80ab0ac2 0x4422e8025006e)) (q (w 0xc0188009009a 0x8c0158195031e 0x2094370403f801e 0x12e0c7848712de) (w 0x12c1e2850b1295 0x6540c7804d0d2e 0x15843a989a28097 0x296c35a86830096)))) (q (q (q (w 0x194108804300e2 0x443668697006e 0x1b7c22c845d06c6 0xc018800908be) (w 0x8c0158195031e 0x10e01f82f5001e 0xe6c285806f0a35 0x1b342b081fb078a)) (q (w 0x1ad40ca818f009a 0x142c0244053801e 0x7ec1e24049801e 0x18e0ca818f009a) (w 0x2754017804b0d05 0x1b84029804900c6 0xa408d821f005a 0x185c05480ad0d6a))) (q (q (w 0x13401f82f50086 0x1b3400483630dbe 0x117c0c781950d2e 0xc4015845908ba) (w 0x44001800f0312 0x64c01280370046 0xf2c008c00f0046 0x344186816a8047)) (q (w 0x5241038734804b 0x15c18787e10012 0x4400181890386 0x3c0ca818f0326) (w 0x4401287348057 0x9bc284402d8312 0xbc55f86da805f 0x62422f87070dbe))))))) (q (q (q (q (q (q (w 0xac0e280290046 0x1b8417a81950326 0x3c0c780110626 0x2afc45b86de8063) (w 0xa401786db0046 0x65401581c50326 0xa0c0078189031e 0xbe01186e106c2)) (q (w 0xd0414180d31029 0xde0c783130326 0x205406b848703ad 0x6540c980290312) (w 0x1cc02786d8807f 0x34c1b1838306de 0xc401786e1007e 0x71401682f50626))) (q (q (w 0x65401180070056 0x64c0c78149004a 0x10e00781890022 0x15a400284190e01) (w 0x3c36d80230b2a 0x1b7c16b84ec800b 0xd8c02184eb000a 0xdc01f80d302d2)) (q (w 0xc4c3708031005e 0x8c0ca802d05ea 0x52401281c5000e 0x440078193031e) (w 0x8a002c02b0312 0x824341852d02aa 0x30a2002c011000a 0x7140148ac903d6)))) (q (q (q (w 0x3bc065802502da 0x6240028009028a 0x63c0c980110006 0x16015800f032a) (w 0xd8c0e282870199 0x3bc06587d50052 0x243838acf028a 0xac002804d00b2)) (q (w 0x6240c9818f032a 0xe0088003001e 0x3c0c480410335 0x2f22002c0110006) (w 0xc00287ff03fe 0xe0c4800f0022 0x1a0a002c2570d05 0x2d2c341400f8406))) (q (q (w 0x1b5408986bc8023 0x1f240f186788047 0xa63e48034804b 0x1a0a015c1c703b1) (w 0x240c341402d9452 0xc638186cc805f 0x1b9a01bc2eb0069 0x1a6c01a403f8a52)) (q (w 0x10e29086ee8083 0x1a0a024c13d0d85 0xf0c01a404b8486 0x13e08781da809b) (w 0x1b5a026c52b0099 0x9240824053962a 0x19a4296868302a6 0x15e02681770d22))))) (q (q (q (q (w 0x49c383812b0c69 0xa041f286930dbe 0x8544dd8b9f09c2 0x16614585e100c2) (w 0xffc09d828100d1 0x1a5c09d80590d86 0x15e06f80e700ae 0x1663708781160d)) (q (w 0x18e3708b150dbd 0x1a5c02b80590d4d 0x1840b089ba80af 0x1645a186c280b3) (w 0x2e0402686b30516 0xa0435286d5058a 0x14c06f80570d2a 0x15c34a86a50daa))) (q (q (w 0xc392827e80a7 0x1fa41cc891c80af 0x1b3401881551526 0x1ad40bb819507da) (w 0x14c00186c3009a 0x98c59b83bc80d3 0x62402b806f80fe 0x1a5c0c780df07da)) (q (w 0x65402686b500d2 0x1ba026c05302ee 0x184361405387da 0x1a63c08c3e80af) (w 0x1063d5804d0081 0x1eac10d804d0db5 0x2e8407340418082 0x16041628058809b)))) (q (q (q (w 0x16403486c280b3 0x13414586df0d2e 0x10602085f30d4e 0x1a634f8bb903d1) (w 0xfc08b406f8082 0x4aa038c04109f6 0x4ec16281cf0492 0x2ef429686830502)) (q (w 0x10427d807103ee 0xfc01a406f80de 0x104148407189f6 0x1be2d8806e80e7) (w 0x7a203ac1350bfd 0x10403786f30dee 0x2c54020807080df 0x1a6020806900de))) (q (q (w 0x1040348bcf00e5 0x10401c406981be 0xe40208bb88073 0xe403486f680df) (w 0x2c5401f40698082 0x1bc03480390082 0x1a3c5e78116807f 0xfe020803f1292)) (q (w 0x2bc21b8bdb1201 0x1a0c13183ed00fe 0xe42988721176e 0x5dc36c8193032a) (w 0xfc00181890082 0xfe16081388073 0x10611a82cf0b4d 0x7da034c57306c5)))))) (q (q (q (q (q (w 0xb8c370406f8b1a 0x1bc06f86970062 0x267c2c2844a8063 0xc2037c1e10206) (w 0xbf403a40318be6 0x1b8417384a904f6 0x25ac15881cd0392 0x1a0a036c06d03fa)) (q (w 0x1ad403680718032 0x55434b803501be 0x1ce1dc817280db 0x1a0c48682b1042d) (w 0x19401a86cd0032 0xec1b9808b0766 0x1a5c036820b0092 0x1960e3821c8077))) (q (q (w 0x11a2036c0190fd1 0x236c20f89dd003a 0xea00ec0610fc6 0xc024403b80da) (w 0x1de01d801280eb 0x1e61f6807f0f15 0xee01d82eb00ed 0x1a0a01bcba9006d)) (q (w 0x98419440778f5a 0x1ebc405845080fb 0x11b442985bf083e 0x19ba03fc06106e6) (w 0x2a6c03f40818076 0x1841b085f30102 0x164c2c686c30116 0xd203fcba90f56)))) (q (q (q (w 0x1fe03f808180da 0xd52041c26110e1 0x2bcc0e282cd0a22 0x6b2043c82709ba) (w 0x3c2044c58d00fe 0xec014408d84c2 0x53c48540918b1a 0x19440048c0d1766)) (q (w 0x3dc4a6800d00fa 0x302c1308083011a 0x5542b8852b0fd2 0x1fc02880870122) (w 0x122028c0df0112 0x7f43158a8b0176 0x1ad437086830452 0x14433786970032))) (q (q (w 0x12603f803b1692 0x14601d80550cdd 0x241c00440498092 0x37c2c6808080ab) (w 0x164c128805680fb 0x1f43708b87006a 0x1b40d48bbf0026 0x19bc34b86db0032)) (q (w 0x4e02880490076 0x1a0a00cc1d50d05 0x914341403b8482 0x14613086828093) (w 0x1a0a02bc2470d05 0x1ec341406d8412 0x1f611e868280f7 0x1a0a03fc23b0d05))))) (q (q (q (q (w 0x8e43414081810a 0x21611b86828107 0x1a0a043c7d90d05 0x1fe4341408990c2) (w 0x2463448682811b 0x1a0a04cc9b70d05 0x8b4537409d8f4e 0x28e59086828143)) (q (w 0x1a0a053cb510d05 0x244434140a9945e 0x2b660186828157 0x1a0a057c7910d05) (w 0x2a5434140b18bee 0x2de58686828167 0x288a05dca390d05 0x11c434140c1845a))) (q (q (w 0x32e0d086828187 0x8ba066c9f90d05 0x43434140d1845a 0x11e023868281a7) (w 0x1a0a06bc20d0d05 0x241c34140e18266 0x39e30a868281cb 0x1a0a074c1f30d05)) (q (w 0x1d0434140ef896e 0x3ce41b868281e3 0x1a0a035c06b0d05 0x5c34140f5946a) (w 0x25e04b8682802f 0x1fa207bc1b70d05 0x1e434140f9845a 0x15602a868280f3)))) (q (q (q (w 0x1b0a029c0530d05 0x1a42d441018006 0x3e403a406989c6 0x66a009c01300e2) (w 0x16c03c40718f1a 0x3360d280cc80f3 0x16aa077c2bf01dd 0x17d2034c46300d2)) (q (w 0x1b32081c5ab08a6 0x2bac0aa40fd81fa 0x3c40388bc8820b 0x37a038c07b0312) (w 0xac079407b820a 0x117c030402b81c6 0x1d6575807481e3 0x60a083c0130d4d))) (q (q (w 0x4c03881850056 0xc4337402b8312 0x1b6c11585210196 0x15440838697020a) (w 0xc603a807b0026 0x1da40058a2b00a9 0x3415a80e08017 0x164361884f0062)) (q (w 0x2f5c33b81070516 0x17400980390f92 0x82c3e48079032a 0x41c0098039109e) (w 0x2fbc07a40558062 0xb1434b8031001a 0x41c162805d020e 0x3340cd40598dbe)))))))) (q (q (q (q (q (q (w 0x6c00480ff01a6 0x6140c180bd01e6 0x1640c4800300e2 0x37c018801300aa) (w 0x267c4504003827e 0x144c14281e500d2 0x133406080a101a2 0xaec581401b89ba)) (q (w 0x7140e385750e3a 0x3414580ab099a 0xbac00f400d89ba 0x6c0068696803f) (w 0x37c01880030516 0x1dfc0154003803e 0x1a5a006c0310786 0x6e01880350ada))) (q (q (w 0x1a5c083800300c5 0x63c02987c8803f 0x3407c8189032a 0xc400f80f90d4e) (w 0x4c01c801b0006 0x7e00c89f4801b 0xae145806508f1 0xe626e86191195)) (q (w 0x178434b802b0cdd 0x3404986c30036 0x29c2015c031006e 0xbc49a81c50082) (w 0xbe26e8c25007e 0x1ee416c81bf17b1 0xdc001803100be 0x13c00981b9001a)))) (q (q (q (w 0x11842158b030576 0x277420783e9084e 0x41c015802f07ca 0xc009809300f2) (w 0x2e8401b8031001a 0xf440d9402b8036 0x1dbc01c855908ce 0x16ec23c84cb0016)) (q (w 0x7c04980130516 0xe7c01b809709ba 0xc018800d0ed2 0x23426480268017) (w 0xdd200fc769006e 0x9f400f80ef057e 0x107c58182d90532 0x277420783e908c2))) (q (q (w 0x25c00585f3005e 0x4c049876900f2 0xdc00680310006 0x6c0158ba10007) (w 0x1e400181948017 0x2e8400580310026 0xe00d852d0036 0x2e045835d01b5)) (q (w 0xa006c2df0005 0x16e400140138b66 0x7e14380028037 0xa013c3050005) (w 0x564001402b861a 0xc60ab8002805f 0xa01cc1510005 0xbc4001403f8292))))) (q (q (q (q (w 0x13e0a680028083 0xa02ac1450005 0xf2c001405985e6 0x18e176800280bf) (w 0xa007c00f0005 0xba4001406580da 0x1b6187800280d3 0xa038c0870005)) (q (w 0xbbc00140758f9e 0x1ee41c800280f3 0xa043c7350005 0x264001408b9116) (w 0x25e52b8002811b 0xa04cc69d0005 0x29c00140a195ee 0x3065b98002814f))) (q (q (w 0xa065c75d0005 0x1e6c00140cd92ae 0x34e085800281a3 0xa06dc0ed0005) (w 0x3400b400380d6 0x5e02280a6801b 0x862b180210519 0x1a8c35280670d5d)) (q (w 0x1ae06c86d0808b 0x29e01a828f0465 0xdcc1b6807d0e09 0x124263870481b3) (w 0x12403e8a888093 0x37e00787fd0a96 0xed428685e50d85 0xf6c1cc83ab0772)))) (q (q (q (w 0x20c042808b0a8a 0x2d403180d901be 0x71403280130036 0x394068800f0186) (w 0x2d601b80150516 0x1a9a061cc0b0069 0x2d402640df837a 0x1af403386d4809b)) (q (w 0x44c35140678de6 0x2fc31840b58d4a 0x44c36640bf82ba 0x7ba070c6b50036) (w 0x7438380e310f2 0x8545cf809907ca 0x2bc36f837300c2 0x37a030c0370516))) (q (q (w 0x157403080c305ea 0x18601b80af0132 0x193c352807508dd 0x1d60de801b0d5e) (w 0x206432484890b85 0x30e333866d0cf2 0x30406180750dbd 0xbd404c80610d86)) (q (w 0x2bc00980590036 0x1860268037002a 0x1fb44ee89e906c5 0x47c24e8a750866) (w 0xb7408e8047170a 0x31c05c81c507ba 0x28c02583530036 0xc02880210132)))))) (q (q (q (q (w 0xdc00a80af0026 0x1ce400e4021809a 0xdc056821500e2 0x23c1578a1a803b) (w 0x1c05c802d0896 0x172c0e280b700f6 0x11e01b80af051a 0x3dc03c80e3125d)) (q (w 0x1b7c35382c500ba 0x9433b405d8aba 0x70c00f800900ba 0x1a413c8013008e) (w 0x134010801d015a 0x541458061006e 0x11405f8066804b 0x4c2ae801d004a))) (q (q (w 0x184010801b0516 0xebc353401d802a 0x2dc01d81c70d86 0x71c07540258dbe) (w 0x1574012801f0166 0x19e2012c6c304f2 0x1b0c13c80251402 0x19b440c8686804b)) (q (w 0x9401180b511e2 0x8400d801d0d86 0x4c2ae806104f2 0x38200ec04d002a) (w 0xc0c7819500a6 0x4c00e81890202 0x1b4200ac05f002a 0x7601a8043155a)))) (q (w 0x52010c0130066 0x187c36640238082 0x1142012c6c30fd6 0x22019c0bd018a) (w 0xbc0d680438162 0x8c00a80370062 0x478aba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,966703),(1,132504104468526),(2,132503030833198),(5,1121523315238363278),(6,106113475657758),(7,11611234350),(8,1121523314097201198),(9,253),(10,136350046306350),(11,113811064496174),(12,127004801294382),(13,219),(14,623994323392320440420792508442),(15,12148170899),(16,614090803078208536658586558490),(17,136350918754350),(18,9298140915526594879514),(19,12953559221),(20,113260301828126),(21,12685058205),(22,1085462629361762350),(23,14698111115),(24,14698111123),(25,118210788810899),(26,966766),(27,230),(28,10671579275),(29,96768433111086),(31,10537361547),(32,1400987),(33,8523328100644965924910),(34,9298140911130964312128),(35,9150666044877633904686),(36,576949881816782710966561390638),(37,96768432914478),(39,10671579283),(40,132504104607790),(42,10537361555),(43,93469629595694),(44,103366039781530),(45,132503030603822),(47,114),(49,1548459),(50,11476754478),(51,9298276025717794734198),(53,72543592475268873728868383),(54,12684992669),(55,5111783787106089062127956420378739),(57,66498484158208914511577236),(59,1085473625686343726),(61,846775697401921687),(62,94019452526638),(63,97317987409966),(64,113809051181102),(65,97318255845422),(66,97318256042030),(67,846775697401921682),(68,103915459821614),(69,15571148966),(70,106115221528622),(72,792727003308638254),(73,1121528813870309583),(74,117658348617879),(75,136902150955161),(76,12953559208),(78,932332544376094766),(79,63173310847859545213141137),(80,227),(82,131951865225244),(83,8855148788998734233638),(84,932356186828791854),(85,1121523315976249390),(86,1040455773166034990),(87,1085494515199189038),(88,1040445324785672238),(93,1040455770146414638),(96,12684951709),(101,10537361542),(102,136905372786857),(104,94018043166766),(105,14429708334),(106,4422102624257213091369524367876211),(107,9187564043225642967086),(108,69823804992969081716301870),(109,8523359626942741372974),(110,1080969474289352734),(114,1040455772629164078),(115,76171514199764864320495662),(116,1040424983082360878),(120,1121523315238363289),(126,981847946591658054),(129,616564265305266190729834324038),(174,623987673341253008213689204768),(178,995415378779332723),(179,72544072590571531473723507),(189,61964384938171274156474513),(190,7718420567),(199,105563720744993),(202,105563720646689),(207,131951999500318),(214,16107815030),(241,68727597850734),(244,8121114734),(247,8523413684429370359830),(266,8892371099301170503857),(287,75264155684704447117074579),(324,69823509831548701609443443),(325,1859699),(403,105563317305375),(413,981902380739747955),(471,544983388030025759),(540,1135044009322422387),(543,121510666264714),(633,74962256293718162583183475),(647,8855432564711244300430),(648,136904768463029),(667,127008760782983),(684,9187523502581048737944),(686,16643973235),(693,1121502422705283248),(702,134702188085363),(741,116010557792371),(792,9298086840439994327101),(796,117658348617751),(829,105563586273341),(832,66498779238556251163148428),(872,131956025974874),(905,977397681265098894),(948,113810124955694),(969,75264524642109966758838415),(991,136901614207129),(994,131951999442974),(1000,981898531508961418),(1013,138553096110173),(1022,1135039612819210412),(1058,66524815949856),(1094,1080969475833340048),(1133,1040449725517127830),(1161,9298023791147407491102),(1164,113255872421914),(1203,75264524642109967228846280),(1215,1085495067505336465),(1218,127008761258150),(1232,1121523315976560841),(1258,121510599155912),(1277,1040449725315375251),(1289,1121528813870399686),(1338,927828394523099279),(1409,1121530463808970936),(1442,1121528813870096557),(1444,16107815023),(1488,1687663),(1554,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x8402a803f0085 0x4b401b84f30d86 0xa2c2ae8023002a 0x862ae81ad008e) (w 0x2c4018802f0011 0x27ec012402f806e 0x2c409680910196 0x8c009802f006e)) (q (w 0x32c0124031802a 0xbc0098031042a 0x8400a812d0162 0x9614580370046) (w 0xbe001809b12fd 0x18c429581e30dc1 0x131c017804502ba 0x154025803b0066))) (q (q (w 0x7ba018c0370122 0x6c415d84c70c72 0xc04c8077005e 0x12c36f803b015e) (w 0x1141d78028805f 0x29d401886c3005e 0x12c04881c70dbe 0x8c00a80370076)) (q (w 0x9414580210aba 0x19a014c0130036 0x1442ae8045108a 0x6c00980290492) (w 0x242012c021004a 0x6540c7805b00aa 0x940c480210006 0xe02f8023002a)))) (q (q (q (w 0x156200ac1030d85 0x1efc151809501aa 0x1243e88365002a 0x18c2b5801f00ca) (w 0x36400780ab038a 0xa2c01b80030036 0x3242bb833a802b 0xd2010c01f0556)) (q (w 0x67c011c58b00d6 0x9626983650b16 0x364361801500fa 0x5601b828b0036) (w 0x6b2014cb4902f9 0x34400a802f8b1a 0xa601486c2802b 0x25c1b1817b1119))) (q (q (w 0x8415580950aee 0xeaa010c0cf003e 0x3241ed816500e6 0x1efc4468095013e) (w 0x7c0678021059a 0x72010c0630036 0x1f1448940318262 0x162c018400d801a)) (q (w 0x1b4405287c50063 0x19400d802102fa 0x2ac0e280d10026 0xa2c0428985001e) (w 0x20c001800b0d86 0x2e0178037002a 0xdc07280ad0051 0x2e020800b0516))))) (q (q (q (q (w 0x56144816701f5 0x71404480810011 0x2c05080bb010e 0x27543404021806e) (w 0x131c0548713007a 0x15f414c85a70b52 0x268405d80c100b2 0xce04080570142)) (q (w 0xd436680310149 0x1b0c2c5800d0063 0x5401080090066 0xdc00180130142) (w 0x236a006c01b0016 0x1b402c807b0b96 0x461b98011038a 0xec010c1c7014d))) (q (q (w 0x134c1b280228067 0x5cc21f850f00fe 0x162c33780330442 0x30402c8279002e) (w 0x2e4361828b0176 0x2ec0e280c100b2 0xdc00180110516 0x34003801b0016)) (q (w 0x1b8433d8326800f 0x3c411f808d0cde 0xa2c01b80030026 0x26401880dc8023) (w 0x9e401940178b16 0x8e2c5801700b2 0x862c5802100ad 0x9e4010807f0049)))) (q (q (q (w 0x1b0c011821f00b2 0xa2c05d81c50022 0x1c01b80130016 0x372003c00d0036) (w 0xdc00180f1064e 0x4400b86c28023 0xbd401580270b1a 0x1c0e0801f00b2)) (q (w 0x6c0058013001a 0x360658007805e 0x292008c9fb0029 0x162c01a858b003a) (w 0x6c00680110d86 0x4b401b80130516 0x14da003c02f000e 0x1c00c80570142))) (q (q (w 0x1e02f80370016 0x1bc03d80bd0121 0xb421c879312ce 0x7146128b45000a) (w 0x17c14580e7019a 0x2c0a002c0370026 0x1b0a005c29f0532 0x2462006c09301fa)) (q (w 0x32c00686cd0fd6 0x114c0058059025a 0x70c28887fd01ae 0x39c1b28019000a) (w 0xa2c00d8a130116 0x4c003805f09ba 0x1ea001c0370006 0x1e3b4809d0112)))))) (q (q (w 0xdc00780e90011 0x26001804f0072 0x2400380d30051 0x34c06d81c3001e) (w 0x2e02f80370006 0x70c0038ba103d1 0x34c06d800f0dbe 0x36c0e18009000a)) (q (w 0x2c00180d3006e 0x17c2c6800100be 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h112 h117 h125 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u53 Z1043 53),Z2083,Z3328⟩,⟨Z340,(R u27 Z1248 27),(R u125 Z2321 125),Z4024⟩,⟨(R Z563 u91 91),Z1516,(R u53 Z2719 53),(R Z563 u91 91)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1802 34),(R u63 Z3019 63),(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z139,(R u82 Z1114 82),(R u98 Z2148 98),Z3866⟩,⟨Z397,(R u82 Z1325 82),(R Z2381 u112 112),Z4064⟩,⟨Z612,Z1546,(R u63 (R u53 Z2808 53) 63),Z612⟩,⟨Z805,Z1880,Z3113,Z805⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1177 u95 95) u119 119),Z2200,Z3936⟩,⟨(R u65 Z447 65),(R u27 Z1399 27),(R Z2620 u179 179),Z4114⟩,⟨Z647,(R Z1628 u160 160),Z2898,Z647⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1217,Z2265,Z3960⟩,⟨(R Z511 u66 66),(R (R Z1469 u61 61) u157 157),Z2680,(R (R Z4140 u48 48) u112 112)⟩,⟨Z670,(R u98 Z1739 98),(R u125 Z2955 125),Z670⟩,⟨(R u18 Z985 18),Z2011,(R u63 Z3241 63),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,Z2100,Z3496⟩,⟨Z344,(R (R Z1282 u81 81) u91 91),Z2339,Z4031⟩,⟨Z594,Z1529,(R (R (R u53 Z2726 53) u61 61) u181 181),Z594⟩,⟨Z777,(R u98 Z1829 98),(R u63 Z3029 63),Z777⟩⟩,⟨⟨Z184,(R u82 Z1121 82),(R u98 Z2157 98),Z3906⟩,⟨Z401,(R u82 Z1332 82),(R u63 Z2399 63),Z4073⟩,⟨Z616,Z1551,(R u63 (R u53 Z2817 53) 63),Z616⟩,⟨Z811,(R (R Z1901 u97 97) u117 117),(R (R Z3120 u123 123) u128 128),Z811⟩⟩,⟨⟨(R u65 Z239 65),Z1182,(R Z2218 u111 111),Z3940⟩,⟨Z455,(R u27 Z1404 27),Z2636,Z4122⟩,⟨Z652,Z1643,(R (R Z2907 u119 119) u128 128),Z652⟩,⟨(R u27 Z922 27),(R Z1979 u167 167),(R u125 Z3209 125),(R u27 Z922 27)⟩⟩,⟨⟨Z309,Z1224,(R Z2275 u112 112),Z3969⟩,⟨(R u27 Z522 27),(R u125 Z1480 125),Z2691,Z4157⟩,⟨Z716,Z1765,Z2966,Z716⟩,⟨(R u82 Z1000 82),Z2043,(R u63 Z3245 63),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1075 u81 81) u117 117),(R Z2111 u97 97),Z3756⟩,⟨Z349,Z1288,Z2364,Z4053⟩,⟨Z599,Z1535,(R Z2779 u50 50),Z599⟩,⟨Z782,(R u98 Z1839 98),(R u63 (R u27 Z3036 27) 63),Z782⟩⟩,⟨⟨(R Z191 u66 66),(R Z1153 u151 151),(R u98 Z2163 98),Z3919⟩,⟨Z405,(R u27 Z1356 27),Z2488,Z4103⟩,⟨Z622,(R u63 (R u27 Z1566 27) 63),(R u63 Z2824 63),Z622⟩,⟨Z820,(R u34 Z1922 34),(R u127 (R u125 Z3153 125) 127),Z820⟩⟩,⟨⟨Z277,Z1202,(R (R Z2222 u111 111) u123 123),Z3949⟩,⟨Z497,Z1437,(R (R Z2645 u119 119) u123 123),Z4129⟩,⟨Z658,(R Z1653 u95 95),Z2912,Z658⟩,⟨(R u27 Z937 27),Z1985,(R u125 Z3213 125),(R u27 Z937 27)⟩⟩,⟨⟨Z329,Z1228,(R (R Z2300 u61 61) u173 173),Z3975⟩,⟨Z543,(R u125 Z1493 125),(R Z2697 u114 114),Z4165⟩,⟨Z721,Z1781,Z2995,Z721⟩,⟨(R u82 Z1010 82),Z2056,(R u63 Z3266 63),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R Z2116 u97 97),Z3817⟩,⟨Z385,(R u82 Z1316 82),(R Z2376 u112 112),Z4059⟩,⟨Z605,Z1540,(R (R Z2800 u114 114) u117 117),Z605⟩,⟨Z789,Z1852,(R Z3093 u188 188),Z789⟩⟩,⟨⟨(R u65 Z225 65),Z1158,(R Z2193 u171 171),Z3929⟩,⟨(R u65 Z440 65),(R (R u27 Z1367 27) u155 155),Z2594,Z4110⟩,⟨Z633,(R u63 (R u27 Z1572 27) 63),(R Z2881 u184 184),Z633⟩,⟨(R Z828 u112 112),(R u98 Z1938 98),(R u127 (R u125 Z3166 125) 127),(R Z828 u112 112)⟩⟩,⟨⟨Z288,Z1213,Z2253,Z3955⟩,⟨(R Z506 u66 66),(R Z1441 u91 91),Z2655,(R (R Z4135 u48 48) u112 112)⟩,⟨Z664,(R (R Z1657 u95 95) u128 128),(R (R Z2938 u61 61) u185 185),Z664⟩,⟨(R (R Z965 u81 81) u91 91),(R Z2006 u111 111),(R u63 Z3233 63),(R (R Z965 u81 81) u91 91)⟩⟩,⟨⟨Z333,Z1235,(R u125 Z2310 125),Z3980⟩,⟨Z556,Z1504,(R u53 Z2706 53),Z556⟩,⟨Z751,Z1792,(R Z3013 u114 114),Z751⟩,⟨(R u53 Z1027 53),(R Z2063 u112 112),(R u63 Z3273 63),(R u53 Z1027 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,Z2091,Z3488⟩,⟨Z341,(R u27 Z1251 27),(R u125 Z2322 125),(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z564 u91 91),Z1526,(R (R (R u53 Z2721 53) u61 61) u181 181),(R Z564 u91 91)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1826 98),(R u63 Z3023 63),(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z172,(R u82 Z1115 82),(R u98 Z2151 98),Z3868⟩,⟨Z398,(R u82 Z1328 82),(R u63 Z2394 63),Z4067⟩,⟨Z613,Z1548,(R u63 Z2811 63),Z613⟩,⟨Z806,Z1882,Z3117,Z806⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1179 u95 95) u119 119),Z2205,Z3937⟩,⟨(R u65 Z449 65),(R u27 Z1400 27),Z2623,(R (R Z4115 u48 48) u112 112)⟩,⟨Z648,(R Z1629 u160 160),Z2901,Z648⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R Z3200 u61 61) u190 190),(R u82 Z910 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1218,Z2269,Z3963⟩,⟨Z512,(R (R Z1470 u61 61) u157 157),Z2681,Z4154⟩,⟨Z703,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2956 125),Z703⟩,⟨(R u82 Z997 82),Z2021,(R u63 Z3242 63),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1071 u81 81) u117 117),Z2102,Z3601⟩,⟨Z345,(R (R Z1283 u81 81) u91 91),Z2361,Z4032⟩,⟨Z595,Z1530,Z2753,Z595⟩,⟨Z778,(R u98 Z1836 98),(R u63 Z3030 63),Z778⟩⟩,⟨⟨Z185,Z1126,(R u98 Z2158 98),(R (R Z3909 u48 48) u112 112)⟩,⟨Z402,Z1337,(R u63 Z2401 63),Z4076⟩,⟨Z617,(R u63 Z1557 63),(R u63 (R u53 Z2820 53) 63),Z617⟩,⟨Z814,(R (R Z1903 u97 97) u117 117),(R (R Z3122 u123 123) u128 128),Z814⟩⟩,⟨⟨Z244,Z1190,(R (R Z2219 u111 111) u123 123),Z3943⟩,⟨Z486,Z1432,(R (R Z2641 u119 119) u123 123),Z4123⟩,⟨Z653,Z1644,(R (R Z2909 u119 119) u128 128),Z653⟩,⟨(R u27 Z926 27),(R Z1981 u167 167),(R u125 Z3210 125),(R u27 Z926 27)⟩⟩,⟨⟨Z310,Z1225,Z2276,Z3970⟩,⟨(R u27 Z531 27),Z1481,Z2692,Z4162⟩,⟨Z718,Z1777,(R Z2991 u50 50),Z718⟩,⟨(R u82 Z1007 82),Z2044,(R u63 Z3246 63),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1076,(R Z2112 u97 97),Z3757⟩,⟨Z350,(R u18 Z1290 18),Z2365,Z4054⟩,⟨Z600,Z1536,Z2793,Z600⟩,⟨Z783,(R u98 Z1840 98),(R u63 (R u27 Z3037 27) 63),Z783⟩⟩,⟨⟨(R Z193 u66 66),(R Z1154 u151 151),Z2166,Z3924⟩,⟨Z406,(R (R u27 Z1363 27) u155 155),(R u53 Z2499 53),Z4104⟩,⟨Z628,(R u63 Z1568 63),(R u63 Z2826 63),Z628⟩,⟨(R Z825 u112 112),(R u98 Z1932 98),(R u127 (R u125 Z3154 125) 127),(R Z825 u112 112)⟩⟩,⟨⟨Z281,Z1210,Z2223,Z3950⟩,⟨Z498,Z1438,(R (R Z2646 u119 119) u123 123),Z4130⟩,⟨Z659,(R (R Z1654 u95 95) u128 128),(R (R Z2933 u61 61) u185 185),Z659⟩,⟨Z950,Z1991,Z3222,Z950⟩⟩,⟨⟨Z330,Z1229,(R (R Z2302 u61 61) u173 173),Z3977⟩,⟨Z545,(R Z1494 u95 95),(R Z2699 u114 114),Z4167⟩,⟨Z722,Z1789,Z3003,Z722⟩,⟨(R u82 Z1011 82),(R Z2059 u112 112),(R u63 Z3268 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1108 82),Z2117,Z3848⟩,⟨Z388,(R u82 Z1319 82),(R Z2377 u112 112),Z4061⟩,⟨Z606,Z1541,(R (R Z2801 u114 114) u117 117),Z606⟩,⟨Z791,(R u53 Z1866 53),(R Z3096 u188 188),Z791⟩⟩,⟨⟨(R u65 Z226 65),Z1161,(R Z2195 u171 171),Z3930⟩,⟨(R u65 Z441 65),Z1394,(R Z2615 u179 179),Z4111⟩,⟨Z634,(R u63 Z1573 63),(R Z2883 u184 184),Z634⟩,⟨(R Z829 u112 112),(R u98 Z1942 98),(R u125 (R Z3175 u117 117) 125),(R Z829 u112 112)⟩⟩,⟨⟨Z293,Z1214,Z2257,Z3957⟩,⟨(R Z507 u66 66),(R Z1442 u91 91),(R Z2673 u50 50),(R (R Z4137 u48 48) u112 112)⟩,⟨Z667,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u125 Z2943 125),Z667⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z2008 u111 111) u119 119),(R u63 Z3234 63),(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨Z334,(R u27 Z1236 27),Z2311,Z4018⟩,⟨(R Z559 u91 91),Z1507,(R u53 Z2710 53),(R Z559 u91 91)⟩,⟨Z752,(R Z1794 u97 97),(R Z3015 u114 114),Z752⟩,⟨(R u53 Z1032 53),Z2064,Z3317,(R u53 Z1032 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1052,Z2093,Z3489⟩,⟨Z342,Z1254,(R Z2324 u111 111),Z4028⟩,⟨Z584,Z1527,(R (R (R u53 Z2722 53) u61 61) u181 181),Z584⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),(R u63 Z3024 63),(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z175,(R u82 Z1119 82),(R u98 Z2152 98),Z3897⟩,⟨Z399,(R u82 Z1329 82),(R u63 Z2396 63),Z4069⟩,⟨Z614,Z1549,(R u63 Z2814 63),Z614⟩,⟨Z808,Z1887,(R (R Z3118 u123 123) u128 128),Z808⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1180 u95 95) u119 119),Z2211,Z3938⟩,⟨(R u65 Z450 65),(R u27 Z1401 27),Z2624,Z4118⟩,⟨Z650,(R Z1630 u160 160),Z2904,Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1955,(R (R Z3201 u61 61) u190 190),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z300,Z1222,(R Z2270 u112 112),Z3965⟩,⟨Z516,(R (R Z1471 u61 61) u157 157),Z2682,Z4155⟩,⟨Z704,Z1746,(R Z2962 u123 123),Z704⟩,⟨(R u82 Z998 82),Z2040,(R u63 Z3243 63),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1072 u81 81) u117 117),Z2103,Z3632⟩,⟨Z346,(R (R Z1285 u81 81) u91 91),Z2362,Z4033⟩,⟨Z597,Z1532,(R u53 Z2755 53),Z597⟩,⟨Z779,(R u98 Z1837 98),(R u63 (R u27 Z3031 27) 63),Z779⟩⟩,⟨⟨Z186,Z1129,(R u98 Z2160 98),Z3914⟩,⟨Z403,(R u27 Z1345 27),(R u63 Z2402 63),Z4077⟩,⟨Z618,(R u63 (R u27 Z1560 27) 63),(R u63 (R u53 Z2821 53) 63),Z618⟩,⟨Z815,Z1905,(R Z3123 u128 128),Z815⟩⟩,⟨⟨Z275,Z1191,(R Z2220 u123 123),Z3945⟩,⟨Z489,Z1433,(R (R Z2642 u119 119) u123 123),(R (R Z4124 u48 48) u112 112)⟩,⟨Z656,Z1646,(R (R Z2910 u119 119) u128 128),Z656⟩,⟨(R u27 Z934 27),(R Z1982 u167 167),(R u125 Z3211 125),(R u27 Z934 27)⟩⟩,⟨⟨Z320,Z1226,(R (R Z2297 u61 61) u173 173),Z3971⟩,⟨Z539,(R u125 Z1482 125),Z2693,Z4163⟩,⟨Z719,Z1778,Z2992,Z719⟩,⟨(R u82 Z1008 82),Z2047,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R Z2114 u97 97),Z3794⟩,⟨Z351,(R u18 Z1297 18),Z2374,Z4055⟩,⟨Z601,Z1538,Z2794,Z601⟩,⟨Z785,(R u98 Z1841 98),Z3071,Z785⟩⟩,⟨⟨Z194,(R Z1155 u151 151),Z2170,Z3925⟩,⟨(R u65 Z434 65),(R (R u27 Z1364 27) u155 155),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4105 u48 48) u112 112)⟩,⟨Z630,(R u63 Z1569 63),Z2859,Z630⟩,⟨(R Z826 u112 112),(R u98 Z1936 98),(R u127 (R u125 Z3162 125) 127),(R Z826 u112 112)⟩⟩,⟨⟨Z282,Z1211,Z2233,Z3951⟩,⟨Z501,Z1439,Z2647,Z4131⟩,⟨Z660,(R (R Z1655 u95 95) u128 128),(R (R Z2934 u61 61) u185 185),Z660⟩,⟨Z962,Z1997,Z3223,Z962⟩⟩,⟨⟨Z331,Z1231,(R u125 Z2308 125),Z3978⟩,⟨Z547,Z1500,(R u53 Z2701 53),Z547⟩,⟨Z723,Z1790,Z3004,Z723⟩,⟨(R u82 Z1012 82),(R Z2061 u112 112),(R u63 Z3269 63),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u34 Z2125 34),Z3849⟩,⟨Z391,(R u82 Z1322 82),(R Z2378 u112 112),Z4062⟩,⟨Z608,Z1542,(R (R Z2802 u114 114) u117 117),Z608⟩,⟨Z794,(R u53 Z1872 53),Z3111,Z794⟩⟩,⟨⟨(R u65 Z227 65),Z1167,(R Z2196 u171 171),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u65 Z443 65),(R u27 Z1395 27),(R Z2616 u179 179),Z4112⟩,⟨Z645,Z1606,(R Z2884 u184 184),Z645⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),Z3177,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z295 u66 66),Z1215,Z2258,Z3958⟩,⟨(R Z509 u66 66),(R Z1444 u91 91),Z2678,(R (R Z4138 u48 48) u112 112)⟩,⟨Z668,(R u98 Z1735 98),(R u125 Z2944 125),Z668⟩,⟨(R (R Z969 u81 81) u91 91),(R (R Z2009 u111 111) u119 119),(R u63 Z3235 63),(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨Z335,(R u27 Z1239 27),(R u125 Z2319 125),Z4019⟩,⟨(R Z561 u91 91),Z1509,(R u53 Z2713 53),(R Z561 u91 91)⟩,⟨Z755,(R Z1795 u97 97),(R Z3016 u114 114),Z755⟩,⟨(R u53 Z1038 53),Z2070,Z3318,(R u53 Z1038 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1057,Z2094,Z3491⟩,⟨Z343,Z1267,Z2329,Z4030⟩,⟨Z593,Z1528,(R (R (R u53 Z2724 53) u61 61) u181 181),Z593⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),(R u63 (R u27 Z3025 27) 63),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z176,(R u82 Z1120 82),(R u98 Z2154 98),Z3902⟩,⟨Z400,(R u82 Z1331 82),(R u63 Z2398 63),(R (R Z4070 u48 48) u112 112)⟩,⟨Z615,Z1550,(R u63 Z2815 63),Z615⟩,⟨Z809,Z1893,(R (R Z3119 u123 123) u128 128),Z809⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3939⟩,⟨(R u65 Z452 65),(R u27 Z1402 27),Z2630,Z4121⟩,⟨Z651,(R Z1631 u160 160),(R (R Z2906 u119 119) u128 128),Z651⟩,⟨Z917,Z1958,(R u125 Z3208 125),Z917⟩⟩,⟨⟨Z308,Z1223,(R Z2271 u112 112),Z3966⟩,⟨(R u27 Z518 27),(R (R Z1473 u61 61) u157 157),Z2690,Z4156⟩,⟨Z707,Z1763,Z2965,Z707⟩,⟨(R u82 Z999 82),Z2041,(R u63 Z3244 63),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1074 u81 81) u117 117),Z2106,Z3661⟩,⟨Z348,(R (R Z1287 u81 81) u91 91),Z2363,Z4050⟩,⟨Z598,Z1534,Z2768,Z598⟩,⟨Z780,(R u98 Z1838 98),(R u63 Z3035 63),Z780⟩⟩,⟨⟨(R Z190 u66 66),(R Z1151 u151 151),(R u98 Z2161 98),Z3918⟩,⟨Z404,(R u27 Z1350 27),(R Z2404 u48 48),Z4078⟩,⟨Z621,(R u63 Z1562 63),(R u63 Z2823 63),Z621⟩,⟨Z817,(R u34 Z1910 34),(R u127 (R u125 Z3151 125) 127),Z817⟩⟩,⟨⟨Z276,Z1192,(R (R Z2221 u111 111) u123 123),Z3946⟩,⟨Z491,Z1436,(R Z2643 u119 119),Z4127⟩,⟨Z657,Z1649,(R Z2911 u128 128),Z657⟩,⟨(R u27 Z935 27),(R Z1984 u167 167),(R u125 Z3212 125),(R u27 Z935 27)⟩⟩,⟨⟨Z328,Z1227,(R (R Z2299 u61 61) u173 173),(R (R Z3972 u48 48) u112 112)⟩,⟨Z542,(R u125 Z1491 125),(R Z2696 u114 114),Z4164⟩,⟨Z720,Z1780,Z2994,Z720⟩,⟨(R u82 Z1009 82),Z2053,(R u63 Z3265 63),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R Z2115 u97 97),Z3810⟩,⟨Z382,(R u18 Z1299 18),Z2375,(R (R Z4056 u48 48) u112 112)⟩,⟨Z604,Z1539,Z2795,Z604⟩,⟨Z788,Z1850,(R Z3092 u188 188),Z788⟩⟩,⟨⟨(R u65 Z221 65),Z1156,(R Z2191 u171 171),Z3928⟩,⟨(R u65 Z437 65),(R (R u27 Z1366 27) u155 155),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4108⟩,⟨Z632,(R u63 (R u27 Z1571 27) 63),(R Z2880 u184 184),Z632⟩,⟨(R Z827 u112 112),(R u98 Z1937 98),(R u127 (R u125 Z3163 125) 127),(R Z827 u112 112)⟩⟩,⟨⟨Z287,Z1212,Z2252,(R (R Z3952 u48 48) u112 112)⟩,⟨Z504,Z1440,Z2652,Z4132⟩,⟨Z663,(R (R Z1656 u95 95) u128 128),(R (R Z2935 u61 61) u185 185),Z663⟩,⟨(R (R Z964 u81 81) u91 91),(R (R Z2005 u111 111) u119 119),(R Z3229 u128 128),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z332,Z1234,Z2309,Z3979⟩,⟨Z551,Z1503,(R u53 Z2703 53),Z551⟩,⟨Z724,Z1791,Z3007,Z724⟩,⟨Z1023,(R Z2062 u112 112),(R u63 Z3271 63),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u98 Z2145 98),Z3854⟩,⟨Z395,(R u82 Z1323 82),(R Z2379 u112 112),Z4063⟩,⟨Z610,Z1545,(R (R Z2804 u114 114) u117 117),Z610⟩,⟨Z804,(R Z1874 u33 33),Z3112,Z804⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),Z2198,Z3934⟩,⟨(R u65 Z446 65),(R u27 Z1397 27),(R Z2619 u179 179),Z4113⟩,⟨Z646,(R Z1627 u160 160),Z2897,Z646⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u190 190),(R u82 Z906 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1216,Z2259,Z3959⟩,⟨(R Z510 u66 66),Z1447,Z2679,(R (R Z4139 u48 48) u112 112)⟩,⟨Z669,(R u98 Z1736 98),Z2946,Z669⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3236 63),(R u18 Z972 18)⟩⟩,⟨⟨Z336,(R u27 Z1247 27),Z2320,Z4022⟩,⟨(R Z562 u91 91),Z1510,(R u53 Z2716 53),(R Z562 u91 91)⟩,⟨(R Z772 u111 111),(R Z1796 u97 97),(R Z3017 u114 114),(R Z772 u111 111)⟩,⟨(R u53 Z1039 53),Z2076,Z3325,(R u53 Z1039 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
