import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 132503030800529) (lf 9298167940976811278492) (lf 85772107743256)) (node (lf 101715094446217) (lf 103366643761306) (lf 132507057873069) (lf 15369355310)) (node (lf 35736342732825) (lf 14564270217) (lf 3260675) (lf 128657893703776)) (node (lf 58827831877675) (lf 14564368533) (lf 3539279) (lf 58827831877675))) (node (node (lf 5033517067) (lf 4094074931) (lf 133606435250403) (lf 16241590296)) (node (lf 32437673615371) (lf 139100906021045) (lf 16175177905) (lf 16107618416)) (node (lf 106113677910161) (lf 14832738507) (lf 3522845) (lf 131957099724906)) (node (lf 3288702989) (lf 119311441764505) (lf 3162467) (lf 3288702989))) (node (node (lf 10604380303) (lf 12349530278) (lf 127008761233574) (lf 10603487262)) (node (lf 85837127663781805736280084) (lf 12953559225) (lf 1135041811574325428) (lf 119859653066816)) (node (lf 10773348927599370633250) (lf 6510223433) (lf 3408175) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 120960977617050) (lf 3408241) (lf 1360113478899417126))) (node (node (lf 1466517) (lf 864792845495992472) (lf 130307900334251) (lf 11677319203)) (node (lf 1288047087694561294) (lf 1630279) (lf 16980549853) (lf 1876182)) (node (lf 3288670247) (lf 14430150867) (lf 3473729) (lf 3288670247)) (node (lf 62126769446959) (lf 123709890977997) (lf 3539325) (lf 62126769446959)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 53332555800609) (lf 12215058456)) (node (lf 119309428007049) (lf 35738222026797) (lf 9298240007368016167116) (lf 16241770542)) (node (lf 53330676293661) (lf 7181393995) (lf 3482023) (lf 1884389)) (node (lf 102816082665643) (lf 119311441748167) (lf 3359067) (lf 102816082665643))) (node (node (lf 112161730035853) (lf 7852171285) (lf 860261) (lf 12215091228)) (node (lf 10404224882845128286218) (lf 106115557138589) (lf 133605898215603) (lf 12482797626)) (node (lf 123705863938201) (lf 15906513101) (lf 3473695) (lf 138554572243056)) (node (lf 11879686315) (lf 123709622493337) (lf 3342691) (lf 11879686315))) (node (node (lf 26939175854093) (lf 4362543157) (lf 62129453998121) (lf 105563719991326)) (node (lf 121508719730843) (lf 869298094524989600) (lf 860249) (lf 128655746220096)) (node (lf 1482925) (lf 7583965201) (lf 3522863) (lf 1482925)) (node (lf 97318524510375) (lf 53332555817045) (lf 3539313) (lf 97318524510375))) (node (node (lf 1728691) (lf 1531963) (lf 129758144315562) (lf 14630469667)) (node (lf 10671571086) (lf 15436677319) (lf 1139544861982818492) (lf 1982678)) (node (lf 11342766217) (lf 16309215443) (lf 3178821) (lf 11342766217)) (node (lf 62126769446929) (lf 121510733455517) (lf 86871082516496) (lf 62126769446929)))) (node (node (node (lf 92919001391241) (lf 133603213615283) (lf 1585320401054597152) (lf 14362542104)) (node (lf 972878684850651272) (lf 68723570860061) (lf 1974385) (lf 1491011)) (node (lf 53330676293649) (lf 15705145547) (lf 3178761) (lf 16108003440)) (node (lf 102266259734699) (lf 14430126278) (lf 3539291) (lf 102266259734699))) (node (node (lf 25840603766799) (lf 12685090997) (lf 1908965) (lf 119857237147676)) (node (lf 12550643867) (lf 9298023808194401697964) (lf 1099011914909499570) (lf 12483076154)) (node (lf 123705863905425) (lf 15906480269) (lf 3309861) (lf 123705863905425)) (node (lf 12685025453) (lf 1794139) (lf 3457387) (lf 12685025453))) (node (node (lf 97316510998665) (lf 106115288719541) (lf 128108608430249) (lf 123155906297886)) (node (lf 8117288054694580748428) (lf 811075) (lf 7047159865) (lf 1753155)) (node (lf 1324080283297005574) (lf 123709085556881) (lf 3391803) (lf 1324080283297005574)) (node (lf 96768768655502) (lf 68725718605909) (lf 3449251) (lf 96768768655502))) (node (node (lf 99516339658901) (lf 1414163272302936090) (lf 62129722712109) (lf 12215238702)) (node (lf 35736342749213) (lf 5973352521) (lf 1974497) (lf 15369715802)) (node (lf 15637815465) (lf 7852433491) (lf 3342661) (lf 15637815465)) (node (lf 106114751783081) (lf 123709890928797) (lf 105562780467216) (lf 106114751783081)))) (node (node (node (lf 1006739467) (lf 16308953267) (lf 1013430876934635680) (lf 15369175064)) (node (lf 17044376608779) (lf 106115557187765) (lf 1657386792527921232) (lf 1491045)) (node (lf 123705863954589) (lf 6241787981) (lf 3522841) (lf 15705358442)) (node (lf 1417261) (lf 6510288969) (lf 3473761) (lf 1417261))) (node (node (lf 2080497675) (lf 101717107957927) (lf 127008828350631) (lf 128653330300956)) (node (lf 14698143899) (lf 1441187618913452080) (lf 8389566517) (lf 131953878499386)) (node (lf 417827) (lf 183623811121166) (lf 3326247) (lf 417827)) (node (lf 15906218125) (lf 1558295504352788506) (lf 3309933) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 101717107875993) (lf 1630362445917470794) (lf 128653464518686)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1711436585663037500) (lf 1982531)) (node (lf 127005875364007) (lf 1728595) (lf 3350935) (lf 127005875364007)) (node (lf 62125695688749) (lf 68725987057741) (lf 3391869) (lf 62125695688749))) (node (node (lf 152833727062022) (lf 103916399583387) (lf 110016382146554406048989228) (lf 14362722350)) (node (lf 53328528793625) (lf 13490512009) (lf 3162371) (lf 16242131034)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 3359055) (lf 8560118009301034123400)) (node (lf 132503030849681) (lf 139103053652125) (lf 128652524994576) (lf 132503030849681))))) (node (node (node (node (lf 1543626759) (lf 8855301943827363070096) (lf 9298154428528259072156) (lf 86871619387416)) (node (lf 119307280490633) (lf 102816283967642) (lf 139104127639757) (lf 15436464174)) (node (lf 53328528777241) (lf 15638012041) (lf 3293443) (lf 131956428636256)) (node (lf 58827831894059) (lf 16443482325) (lf 3162451) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 4094107701) (lf 128658297356515) (lf 138548666662936)) (node (lf 50029859659787) (lf 103916399599773) (lf 16175145169) (lf 1982646)) (node (lf 123705863954577) (lf 15906480331) (lf 3359007) (lf 16242262122)) (node (lf 7315267629) (lf 123709622509769) (lf 3195235) (lf 7315267629))) (node (node (lf 11678122127) (lf 12282380454) (lf 1908841) (lf 95668115193886)) (node (lf 85837127663781805736280076) (lf 12953559217) (lf 958569) (lf 123158187999296)) (node (lf 1417385) (lf 7583965257) (lf 3440943) (lf 1417385)) (node (lf 1360113478899417102) (lf 120960977551514) (lf 3457393) (lf 1360113478899417102))) (node (node (lf 1728661) (lf 833265998702641304) (lf 130307900137643) (lf 1490979)) (node (lf 10738720922) (lf 1468213065706651654) (lf 16980549821) (lf 1884374)) (node (lf 3825541159) (lf 133605361361107) (lf 3506497) (lf 3825541159)) (node (lf 62125695688721) (lf 139103322218715) (lf 3383707) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 12282405043) (lf 1585320401323098192) (lf 102264782405656)) (node (lf 828750302635262088) (lf 35738222026781) (lf 9298240007368016167084) (lf 138550143057966)) (node (lf 35736342700049) (lf 99740291233316286277107722) (lf 3514795) (lf 15704342629)) (node (lf 129204361732267) (lf 118761685926086) (lf 3391835) (lf 129204361732267))) (node (node (lf 1171471) (lf 12416622771) (lf 893029) (lf 102265050841116)) (node (lf 10671595675) (lf 106115557073053) (lf 134156727894226) (lf 14362820666)) (node (lf 106113677893777) (lf 14027432077) (lf 3490079) (lf 16913416316)) (node (lf 12684992683) (lf 123709622395033) (lf 3309929) (lf 12684992683))) (node (node (lf 79724190736521) (lf 3825639449) (lf 13282160193960214593576) (lf 10603749406)) (node (lf 103914654638229) (lf 581699) (lf 860217) (lf 131954281152576)) (node (lf 1876149) (lf 62128917192781) (lf 3162419) (lf 1876149)) (node (lf 96218744414351) (lf 53332555817037) (lf 3252619) (lf 96218744414351))) (node (node (lf 115460667555988) (lf 33539064422427) (lf 129207784521898) (lf 15704342563)) (node (lf 1318945) (lf 1646665) (lf 2072817) (lf 16913186940)) (node (lf 15637749927) (lf 16309248211) (lf 3195205) (lf 15637749927)) (node (lf 106114751783085) (lf 139103053766861) (lf 95667175669776) (lf 106114751783085)))) (node (node (node (lf 110511187435657) (lf 16308936883) (lf 15101305049) (lf 119856968712216)) (node (lf 972878685320454280) (lf 68723839311925) (lf 62129722695761) (lf 1753270)) (node (lf 88521357631641) (lf 15705260235) (lf 3162391) (lf 1982565)) (node (lf 128654538801323) (lf 1777753) (lf 3318163) (lf 128654538801323))) (node (node (lf 2080514063) (lf 16443187381) (lf 1941733) (lf 123155772080156)) (node (lf 14698127515) (lf 9298023808193998979228) (lf 133605831098546) (lf 15369453626)) (node (lf 8265006124671624773776) (lf 8707854109071898132620) (lf 3326245) (lf 8265006124671624773776)) (node (lf 15906250925) (lf 1558296054712647754) (lf 3506539) (lf 15906250925))) (node (node (lf 114908697043081) (lf 101717107974297) (lf 1080992018976014504) (lf 10604027934)) (node (lf 8117414157133615939732) (lf 630857) (lf 1693417238545760312) (lf 14630469699)) (node (lf 100617059377319) (lf 132505178579089) (lf 3473723) (lf 100617059377319)) (node (lf 96218677297294) (lf 68725718605853) (lf 3187075) (lf 96218677297294))) (node (node (lf 117108525703317) (lf 1414162721943142426) (lf 68726792478765) (lf 102266258800686)) (node (lf 53328528793629) (lf 14027399367) (lf 1974465) (lf 15436824666)) (node (lf 12416524425) (lf 5973385237) (lf 3211591) (lf 12416524425)) (node (lf 97318524493969) (lf 123709890863261) (lf 14362476560) (lf 97318524493969)))) (node (node (node (lf 1812062219) (lf 16308986035) (lf 1859683) (lf 15436283928)) (node (lf 32437673631771) (lf 106115557187757) (lf 1657386792527921200) (lf 1876150)) (node (lf 88521357598865) (lf 5436448781) (lf 3244315) (lf 16108011632)) (node (lf 4094009387) (lf 53332287234073) (lf 3490145) (lf 4094009387))) (node (node (lf 2080497671) (lf 101167352135846) (lf 127558852821190) (lf 131951865233436)) (node (lf 120409073901723) (lf 1441187618913452064) (lf 139104664576213) (lf 16241868858)) (node (lf 811043) (lf 183623408467982) (lf 3309867) (lf 811043)) (node (lf 8707709976289488486540) (lf 121510733373595) (lf 3342701) (lf 8707709976289488486540))) (node (node (lf 7674638256168252850312) (lf 106115288703129) (lf 1630362445917470762) (lf 131951999451166)) (node (lf 1302559) (lf 1745097) (lf 1711436585662906428) (lf 14631485530)) (node (lf 100067236446375) (lf 185823102918722) (lf 3375425) (lf 100067236446375)) (node (lf 35737416622121) (lf 53332555702301) (lf 3416479) (lf 35737416622121))) (node (node (lf 1253401) (lf 102816351084699) (lf 110016824868412175078228012) (lf 119858445107246)) (node (lf 35736342749201) (lf 14564335817) (lf 3187075) (lf 138553095848026)) (node (lf 1400875) (lf 16443416787) (lf 3408207) (lf 1400875)) (node (lf 106114751766673) (lf 9298167940976811344076) (lf 131951059927056) (lf 106114751766673))))) (node (node (node (node (lf 2617368583) (lf 1466419) (lf 1843297) (lf 10200834072)) (node (lf 119309428007061) (lf 1548349) (lf 139104127639725) (lf 128654538260526)) (node (lf 35736342732817) (lf 1663051) (lf 3326211) (lf 16242180192)) (node (lf 58827026554891) (lf 14832803989) (lf 3277139) (lf 58827026554891))) (node (node (lf 112710479126669) (lf 3825639445) (lf 133056612303075) (lf 86871887822876)) (node (lf 50031738740763) (lf 139100906021037) (lf 1085497268139327664) (lf 16912924796)) (node (lf 88521223381137) (lf 13758980237) (lf 3408159) (lf 138554169589866)) (node (lf 7315365933) (lf 123709622509721) (lf 3228003) (lf 7315365933))) (node (node (lf 11678236815) (lf 1515577) (lf 7584161865) (lf 12215107614)) (node (lf 121506840682651) (lf 12953526449) (lf 958553) (lf 15369502784)) (node (lf 1482921) (lf 7584096337) (lf 3457327) (lf 1482921)) (node (lf 1360113478899384334) (lf 120410617757850) (lf 3482023) (lf 1360113478899384334))) (node (node (lf 1466523) (lf 864792845495894168) (lf 129758144512202) (lf 12482723875)) (node (lf 87971601793166) (lf 127008023060679) (lf 16980484317) (lf 15705227370)) (node (lf 3825606697) (lf 133605361377491) (lf 3522881) (lf 3825606697)) (node (lf 62126769446957) (lf 123709890977949) (lf 83572547584016) (lf 62126769446957)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 972865490711117960) (lf 68723839311931) (lf 9298226494919463764140) (lf 12483739706)) (node (lf 53328528744465) (lf 129207314784459) (lf 3547567) (lf 15705350250)) (node (lf 129205167038635) (lf 14497276114) (lf 3473755) (lf 129205167038635))) (node (node (lf 1140973579) (lf 12685058227) (lf 958565) (lf 105563585773596)) (node (lf 102815008792731) (lf 139100905971869) (lf 134156727894194) (lf 119859250413626)) (node (lf 123705863938193) (lf 15906611405) (lf 3522847) (lf 123705863938193)) (node (lf 11611234445) (lf 1008925627905638600) (lf 3359083) (lf 11611234445))) (node (node (lf 97316511015049) (lf 4362543145) (lf 132506789404873) (lf 14362591262)) (node (lf 121508719763613) (lf 614467) (lf 729145) (lf 16241918016)) (node (lf 125356406571176) (lf 62128917192777) (lf 3309875) (lf 125356406571176)) (node (lf 96768768688294) (lf 68725987057755) (lf 3375481) (lf 96768768688294))) (node (node (lf 10537345173) (lf 1414163272303001642) (lf 1941613) (lf 16107044899)) (node (lf 18144022470681) (lf 7047028807) (lf 2072801) (lf 123159932829786)) (node (lf 12416589993) (lf 1744981) (lf 3227973) (lf 12416589993)) (node (lf 97318524526737) (lf 121510733389981) (lf 12214992912) (lf 97318524526737)))) (node (node (node (lf 109962438246537) (lf 12550856883) (lf 15101272273) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 62129722695729) (lf 14631223386)) (node (lf 88521357631633) (lf 5436448843) (lf 3211543) (lf 1982693)) (node (lf 128655344107691) (lf 6510288981) (lf 3375457) (lf 128655344107691))) (node (node (lf 3154255887) (lf 12685058197) (lf 2007269) (lf 15369207836)) (node (lf 120409073885339) (lf 1581121) (lf 2007157) (lf 15436562490)) (node (lf 319523) (lf 183623811153990) (lf 3162407) (lf 319523)) (node (lf 12684992653) (lf 1558296054712647706) (lf 3539307) (lf 12684992653))) (node (node (lf 6493974569610265067656) (lf 106115288719529) (lf 1925227) (lf 15369224222)) (node (lf 8117414157133615939724) (lf 696393) (lf 2072701) (lf 1884227)) (node (lf 127005338443943) (lf 123709085524113) (lf 3506491) (lf 127005338443943)) (node (lf 1450033) (lf 68725987057749) (lf 3219847) (lf 1450033))) (node (node (lf 954862087519273109) (lf 103916399648939) (lf 68727060930637) (lf 105564793733166)) (node (lf 18144022437905) (lf 14564270279) (lf 1843393) (lf 128657491050586)) (node (lf 15637881001) (lf 7852433429) (lf 3342663) (lf 15637881001)) (node (lf 132503030849705) (lf 139103322218653) (lf 119856431841296) (lf 132503030849705)))) (node (node (node (lf 2885902347) (lf 1482805) (lf 13060772240729089523746) (lf 128653061865496)) (node (lf 50029859676187) (lf 106115557187741) (lf 1657386792527724592) (lf 1884342)) (node (lf 106113677910169) (lf 7315628109) (lf 3391773) (lf 1982694)) (node (lf 7315234859) (lf 6510288921) (lf 3514795) (lf 7315234859))) (node (node (lf 3154370575) (lf 12349530290) (lf 127558852821158) (lf 16241623068)) (node (lf 14698373275) (lf 1441187618913386528) (lf 139104664576181) (lf 138550948364346)) (node (lf 434217) (lf 1712209) (lf 3326251) (lf 434217)) (node (lf 1433647) (lf 120410684874907) (lf 3285391) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 106115288604825) (lf 1630362445917274154) (lf 16241639454)) (node (lf 1288047087694594070) (lf 1745101) (lf 1711436585126035516) (lf 15034138720)) (node (lf 126455515512999) (lf 120410953392339) (lf 3408193) (lf 126455515512999)) (node (lf 62125695688745) (lf 68725987057693) (lf 3473789) (lf 62125695688745))) (node (node (lf 84628054252200188107194376) (lf 103366643826858) (lf 110016824881924623227781164) (lf 123156980039726)) (node (lf 53328528793617) (lf 15638077641) (lf 3195139) (lf 15369764960)) (node (lf 32438747504683) (lf 14832836821) (lf 3457359) (lf 32438747504683)) (node (lf 132503030833297) (lf 8265136760400524181660) (lf 16241524752) (lf 132503030833297))))) (node (node (node (node (lf 4764852231) (lf 168228769128482) (lf 53332555800657) (lf 95667712540696)) (node (lf 119309428072601) (lf 35738222026805) (lf 132507057627309) (lf 131953073193006)) (node (lf 53328528777233) (lf 6107537483) (lf 3350935) (lf 138553498501216)) (node (lf 90068884478223274941366282) (lf 9003002018649834406036) (lf 3342675) (lf 90068884478223274941366282))) (node (node (lf 112711552868493) (lf 4094074901) (lf 827491) (lf 95667980976156)) (node (lf 50031738707979) (lf 139100906021021) (lf 134706483716307) (lf 105565599039546)) (node (lf 106113677893785) (lf 14832771277) (lf 3440927) (lf 16242311280)) (node (lf 7315234829) (lf 119311441666201) (lf 3309923) (lf 7315234829))) (node (node (lf 1187857) (lf 35737953542169) (lf 7584161833) (lf 102265185058846)) (node (lf 103914386186389) (lf 12953526433) (lf 958521) (lf 15436611648)) (node (lf 1876137) (lf 6510223377) (lf 3506479) (lf 1876137)) (node (lf 1360112928808026126) (lf 1810525) (lf 3506545) (lf 1360112928808026126))) (node (node (lf 1728667) (lf 864792845361676440) (lf 129758144512170) (lf 1753123)) (node (lf 10738720910) (lf 14362935495) (lf 139104664395965) (lf 16107880560)) (node (lf 12416524455) (lf 14698602707) (lf 3547567) (lf 12416524455)) (node (lf 62126769446953) (lf 139103053766869) (lf 85771570872336) (lf 62126769446953)))) (node (node (node (lf 9740205152083120300038) (lf 12550840499) (lf 1585320401323032608) (lf 10201096216)) (node (lf 972878685320454292) (lf 68723570860085) (lf 9298240007367613317292) (lf 12886392896)) (node (lf 53330676293657) (lf 14631403723) (lf 3383707) (lf 16107044965)) (node (lf 129205167055019) (lf 14497276102) (lf 3490139) (lf 129205167055019))) (node (node (lf 1140973575) (lf 16443154611) (lf 1876195) (lf 14362574876)) (node (lf 120407194837147) (lf 139100905906333) (lf 134156727763122) (lf 123157785346106)) (node (lf 106113677861009) (lf 14832738445) (lf 3178789) (lf 106113677861009)) (node (lf 15906218155) (lf 1008925627771322520) (lf 3391851) (lf 15906218155))) (node (node (lf 114908697059465) (lf 4362543129) (lf 132506789404841) (lf 119857371365406)) (node (lf 6936696433977169445004) (lf 680003) (lf 7852597337) (lf 138551351017536)) (node (lf 1368103) (lf 62128917192721) (lf 3359035) (lf 1368103)) (node (lf 96768768688270) (lf 53332555816989) (lf 3424633) (lf 96768768688270))) (node (node (lf 12147957909) (lf 1414163272303001626) (lf 68727060930667) (lf 1982499)) (node (lf 18144022470673) (lf 4899528713) (lf 2072769) (lf 14630559834)) (node (lf 11879653513) (lf 5973385299) (lf 3293509) (lf 11879653513)) (node (lf 132503030849709) (lf 139103053766813) (lf 102264245534736) (lf 132503030849709)))) (node (node (node (lf 109962438312073) (lf 133603213631667) (lf 15101272225) (lf 10201374744)) (node (lf 1269787) (lf 68723839311901) (lf 62129454063665) (lf 15033876576)) (node (lf 106113677910173) (lf 6241755211) (lf 3277079) (lf 16913309820)) (node (lf 128655344124075) (lf 53332287332377) (lf 3408225) (lf 128655344124075))) (node (node (lf 25840603750411) (lf 16443220149) (lf 128108608413863) (lf 15436316700)) (node (lf 12550660251) (lf 35738222010417) (lf 8389566549) (lf 128655343566906)) (node (lf 352291) (lf 183623811153934) (lf 3309863) (lf 352291)) (node (lf 15906349229) (lf 1558296054712582170) (lf 3244397) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 106115288719513) (lf 58830516477995) (lf 15436333086)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 16107044931)) (node (lf 127005875314855) (lf 132505178546321) (lf 3522875) (lf 127005875314855)) (node (lf 35737416622125) (lf 53332555767837) (lf 3375485) (lf 35737416622125))) (node (node (lf 17044108140551) (lf 103916399648923) (lf 68727060930605) (lf 11677491246)) (node (lf 35736342749209) (lf 15638012103) (lf 138554573062336) (lf 131956025983066)) (node (lf 15637749897) (lf 14564368595) (lf 3342667) (lf 15637749897)) (node (lf 106114751783057) (lf 139103053717661) (lf 123154966773776) (lf 106114751783057)))) (node (node (node (lf 5033385995) (lf 3825639475) (lf 1594329250314862626) (lf 131951596797976)) (node (lf 50031738724379) (lf 103916399665309) (lf 1657386792259289136) (lf 15704965226)) (node (lf 123705863954585) (lf 14027432139) (lf 3490077) (lf 16913318012)) (node (lf 4094042157) (lf 123709622509781) (lf 3539297) (lf 4094042157))) (node (node (lf 96217938927759) (lf 101167352135846) (lf 127558852591782) (lf 138548935098396)) (node (lf 1286173) (lf 1441187618644951072) (lf 134706483601589) (lf 14362869824)) (node (lf 434221) (lf 6510223437) (lf 3359023) (lf 434221)) (node (lf 26941189349391) (lf 120960977617098) (lf 3375473) (lf 26941189349391))) (node (node (lf 1269909) (lf 864792845495992488) (lf 1630361895557480490) (lf 138549069316126)) (node (lf 1288047087694594062) (lf 125358554317000) (lf 16980549869) (lf 1753189)) (node (lf 1384489) (lf 133605092925651) (lf 3440961) (lf 1384489)) (node (lf 35737416622097) (lf 123709890978005) (lf 3506557) (lf 35737416622097))) (node (node (lf 119307817394325) (lf 103366643826842) (lf 132507057873101) (lf 11677769774)) (node (lf 53330676293663) (lf 15638143177) (lf 3227907) (lf 15436873824)) (node (lf 58827026571307) (lf 16443449557) (lf 3490127) (lf 58827026571307)) (node (lf 106114751733905) (lf 9298167940976811344028) (lf 138548129792016) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f2396c3650715 0x11ea397c5f703c6 0x7a433a447b8856 0x7842f8473183c6) (w 0xcd2398c7310bd6 0xbec16f4733868a 0x148e2f1852285f7 0x178c2ad47358ab6)) (q (w 0x1c0c1ce861e8e6f 0x1cee05280dc8e73 0x158a2b2c50d0ac9 0x1cf629582bf0a16) (w 0x1aba2e7c5d10b9d 0x108421d45d1814a 0x1d061d382de8e7f 0x16523a1c5e30a7d))) (q (q (w 0x1d1e07087458a46 0x14fa2a7c5e30a9d 0x91411e453f8e6e 0x1d2e0b584528e93) (w 0x16fa18fc31f05f5 0x86411e474d8bc6 0x12cc21c82428e9f 0x143429647518432)) (q (w 0x1d4e0bd82808a5b 0x16fa3aac2170479 0x78415f47578e86 0x1bdc1e7863a8eb3) (w 0x15142e285288eb7 0x1d7e145863a8ebb 0x1d8615d828b0c61 0x1d8e321818f0c8d)))) (q (q (q (w 0x70a3b2c0a501bd 0x3ec2fb47678306 0x134424f476981fe 0x16542df82bf0822) (w 0x48c07344d18ab6 0x152e2e9854a8ed7 0x1db60a082070a5e 0x1dbe1c6837f0955)) (q (w 0xa3415c477186be 0x1dd611984c08ee7 0x1dde25c828f09b1 0x1de60ee84470935) (w 0x9b43bdc54f0ab5 0x1df607f828d0576 0x165a3bfc1590879 0x9fa3c0c5d90bb6))) (q (q (w 0x38c3214783854e 0x1e1e2ce859a8f0b 0x1e2e20787898ac6 0x15fa2bec5c50af9) (w 0x1e362a3857f8b3a 0x103a3c7c1c50672 0x176c2ae47918e8a 0x178c2c447938bb2)) (q (w 0x15523cbc5950f2b 0x176c2a847998a16 0x1e663cc858e8f37 0x1e7605880b30d59) (w 0x15c23cfc7950bad 0x1e8629982d70a0e 0xaf23a0c3a10e81 0x14242a247a38f12))))) (q (q (q (q (w 0x1e962b081c50a8b 0x90a2a4c50d0a91 0xfac16f47a782b2 0x17662ed85d88f53) (w 0x532285c50b0a55 0x15a416b452b8dc2 0x1c5e38b814c8f57 0x141e0a085070a65)) (q (w 0x89616b82250ae2 0x12b2299c0b701c5 0x1ebe21787ad886a 0x1ec60e287430b29) (w 0x11a23d9c18f0399 0x108423347b5831e 0x1ee63d282bc8f6f 0x15e23ddc0b901c5))) (q (q (w 0x1efe2ca87bd8bc6 0x176c2c547c18672 0x1f162be85288f87 0x18fa3e3c159087d) (w 0x1aea3e4c28d0516 0x1a2a3e5c63d0516 0x3823e6c627052e 0xfb406847cf8e7a)) (q (w 0x10bc21a84aa8fa3 0xe841b0838c8fa7 0xa64104827c86c3 0x1f5610a823c8743) (w 0x1bb23ebc5090b85 0x1f66319870707a6 0x9c23edc5e30b59 0x9823eec2910306)))) (q (q (q (w 0xafa130c265028a 0x1e9415f426583be 0x1f8608980e28fbf 0x97a2d6c7370b59) (w 0xaea39bc1430292 0x1f6c2eb47e38f26 0x1f9e05580e28fcb 0x9fa246c4330919)) (q (w 0x9ba3f4c22b0462 0x13e23f5c2bb0ef6 0x429787ed8ba6 0x5fc0c287ef8282) (w 0x1fc60c181c682ff 0xaf23f9c3010029 0x23fac1c30a7e 0x170227cc4fb09f2))) (q (q (w 0x6a40ca44fb8bb2 0x15442ed85408fef 0x1dee3bd82708aa3 0x175a286c50d0aad) (w 0x11b423345578a9e 0x1d342bc47f982f6 0x170c28485608e9b 0x170e24e82bf0a13)) (q (w 0xf021f3c3e70f51 0x17142d847a9817a 0x73a3fec5530ff7 0x11723ffc1ab0362) (w 0x1ff413848018306 0x176c2d747fd88ba 0x1d5e3ab81c28b5f 0x160e2b485d30b05)))))) (q (q (q (q (q (w 0x200e34381df0bf5 0x200a402c1bd03c2 0x11bc26e48038e62 0x2026237849c900f) (w 0x18b2405c3e105bd 0xdf416f480d8522 0x80e0a48202901f 0x20461cf83a305bd)) (q (w 0x38a409c2050485 0x50c1334815882e 0x20661bc82de902f 0x57240dc3df1015) (w 0x207e11e881d82ce 0x38c03288218486 0x143c2eb84dc9047 0x43f685688a1f))) (q (q (w 0x8dc260456985ae 0x85c12144e789ce 0x209610b82828fdb 0x9ba3d0c7a10281) (w 0x10bc21148278a1a 0x1e8e3d1840c8847 0xffe1ff82dd0801 0x171a200c34f0821)) (q (w 0xd941c648298b3a 0x20b61c184aa9057 0x20be1c882f50719 0x20c61e283210781) (w 0x1492419c2170965 0xc441df48358bb6 0x20e614b82ba906f 0xecc287c50f0b11)))) (q (q (q (w 0xcdc3df840a8b13 0x11bc22c483b868a 0x20fe17c8016907b 0x20d42c5484182e6) (w 0xeac1d482de8b17 0xc2404e83b68757 0x20c418883c4906b 0x1632422c0b51087)) (q (w 0xecc2d8c5b10b8a 0x9f22e2c30908be 0x1042423c22f046e 0xd1c3a2c0df0e8a) (w 0xf341db48498066 0x21363cb840c9097 0x120c232484f876a 0x214e08d80e690a3))) (q (q (w 0x126a2cdc8290b35 0x85c256482983ce 0x215e1a2849c90ab 0x103a414c4471051) (w 0x12042294859868a 0xcd242dc4bf029a 0x189a42ec4110f7e 0xd1424c485f879e)) (q (w 0x218e1a0841090c3 0x13722b8c57105ad 0x3ac07148658f26 0x21a607580e490cf) (w 0x21ae24c859b0815 0xe32436c74d0931 0x10843b7486f86fe 0xb9c21d476f8d06))))) (q (q (q (q (w 0x10840a1885b10e3 0x534227887090b7 0xb743b7885b091e 0x12ac25d84bf0d02) (w 0x13023b7c6830842 0x216e25584b3045e 0x120c34188738842 0x1dbe340876f05be)) (q (w 0x8ea43ac797081d 0x55c21e487784aa 0x15b62b682d690f3 0x19e243dc4c309ad) (w 0x21c23b7c76f06d2 0x102a43ec14308a6 0xd7c33c487f8b2a 0x10ec3a584409103))) (q (q (w 0x220e22184988e97 0x9ca442c4c709b1 0x2941db4273814a 0x15be2b782d6910f) (w 0x189a444c3930719 0x4243c286430156 0x103a3c2c0eb01fe 0x222e01983370f7e)) (q (w 0xb5a446c34701fa 0x1f0420845838b06 0x163e2ce858e911f 0x11921c3c073070d) (w 0xa7413f4891861e 0x6441c6887c9127 0xe0c18783c104f6 0x12cc25582dd06fe)))) (q (q (q (w 0x9d40d5819084f7 0x1a04278827a90fb 0x9ec276885a84f7 0x1edc21084650d02) (w 0x19e213dc76f0d06 0x12ac1bf8895871a 0x217a44bc6830842 0x194030840b01ae)) (q (w 0x178c2ca86791112 0x1d2c17087330af2 0x21f434383450d02 0x13ac42d45798966) (w 0xc84192867b0af2 0x19f444b82df061a 0x1194182868104f6 0x1dbc34187b70842))) (q (q (w 0x15e601980de84f7 0x1dd22f1c2e10671 0x10d42604775886a 0x114e21884528983) (w 0x1222247c433091d 0x10cc24544898866 0x200e15a88028917 0x61a273c38309cd)) (q (w 0x10a42254187826e 0xb8e16582e28853 0x81a166c2cd0615 0x10ac23e42078272) (w 0x112e21584788617 0x5421adc2cf06b5 0x4ec20f4151826a 0x107609d841c883f))))))) (q (q (q (q (q (q (w 0x5fa09cc1390ed9 0x140c000417f826e 0x11f6282800088f3 0x227ec4fd0001) (w 0x140400044ff89fe 0x140629781408003 0xb5a0a0c5310281 0x176c28e42d78ad6)) (q (w 0x14162ce851e8a07 0x148228cc5670a31 0x174c2d0451d8ace 0x144e2e985128a3f) (w 0x168a290c5d30a69 0x175427e452f8baa 0xb5e2ea82d689fb 0x13fa298c5cb0b49))) (q (q (w 0x172c2b644ff8b96 0x62de80008a6b 0x15ba23cc59308f1 0x156429c45678b26) (w 0x14f62ac853c8a73 0x107a23ec55908f9 0xb4420e441f85a2 0x1076213841e85a3)) (q (w 0x1092168c42705a1 0x10d4273441f885e 0x10d607e8848884b 0x139e16f8363061d) (w 0x6442acc06704fd 0x12b42608149046e 0x139c16e84ed00d2 0x11943db827b0d02)))) (q (q (q (w 0x139e341876f0842 0xee22b5c7c30af5 0x6ac0c9456d8612 0x19c2b7c28304fe) (w 0x1676135845c8b27 0x1686019858b01bd 0x168e10384790a99 0x12ca2d2c3791059)) (q (w 0x37a2dec4ad06f6 0xee22e5c33b0f8a 0xe7c33c45d38b16 0x1a0416f8881112a) (w 0x176e14a85068bab 0x27c26e879f076d 0x1d2a3b6c29107a6 0x11143d047c585c2))) (q (q (w 0xf4c41a482d888e 0xb8420d874a9093 0x1ef43ed833508b2 0xd44398849d0b7e) (w 0x106c22c485f867a 0xd642eb885b0fb6 0xfcc3e6858909ba 0x135416e8681078e)) (q (w 0xf4c28788349103 0x143e26a86270f9a 0x1cc412783490b85 0x4a409686070bd6) (w 0xaf22e1c0eb0cea 0x178409185650e62 0x143c1e984dd0c86 0x3ac2e186270f9a))))) (q (q (q (q (w 0x11bc42f88810832 0x13d427886750d0e 0x175434186810612 0x143e26a84e70d0a) (w 0x20e227dc4fb09b1 0xe94303824f0202 0x13742f085650cf2 0x13d433a83d3052e)) (q (w 0x19c425a88548b87 0x176441e84d90836 0xaec2ad855d0fb6 0x6b4199485f88de) (w 0x9f40c98313035e 0xec442f8285042e 0xe42d1485f8d0a 0x37c13787770006))) (q (q (w 0x148c2a785d901ba 0xa3415d855b0aba 0x19c442f8673014a 0x11bc330867701ee) (w 0x1a14184824f0d0e 0x217e05588148b47 0x2206142809701a9 0x181c42f85a30c85)) (q (w 0x170c3138679074a 0x13d420a84130cea 0x1a1c237850f0baa 0x143e27884e70d0a) (w 0x143e28784ed0d15 0xeda2d1c3090d09 0x1d222d0c3090b42 0x11bc3b645c3840a)))) (q (q (q (w 0x217e2d784588edb 0x189c14680b50ce5 0x190a444c8390576 0x40407b8627015e) (w 0xe32444c24f1112 0x22243038895874a 0x106c22c85b50aca 0x20c41df885b060a)) (q (w 0x1a1c237867906ca 0x13b427886750d16 0x139c342868109ea 0x143c33d83e105ba) (w 0xb8419a44e78baa 0x17562b282ba8a1f 0x162242fc85f0af5 0xcea2c4c46f0612))) (q (q (w 0xc241d948898afa 0x226e0d7848e9133 0x81411e489d88d6 0x22862378498913f) (w 0x127a451c3590719 0x352452c2bf0a12 0xe42453c0d900be 0xf442b348a985c2)) (q (w 0xb8c16a835a87a3 0x6c23e85750b0e 0x1ccc1d983b7000e 0x11640ce830a9157) (w 0x1a040a6419d88be 0x22b608487a28617 0x22622c1c58306b5 0x1c171489986b2)))))) (q (q (q (q (q (w 0xd1419b8733115f 0xfdc1fc82de9163 0x119418283b287ef 0x22ce13d842106b2) (w 0xc24264886d1161 0xe64236876f0d0a 0x12ec1af838690db 0x1c23e8574870f)) (q (w 0x1ccc1db88b5803a 0xc2422e883b1162 0x1dbc4358685088a 0xd14330867708da) (w 0x22c420e885e916f 0xb5c2b385730b4e 0x22c6184885c90bf 0xcdc19a8573115d))) (q (q (w 0x22e61cc840705ae 0x49433a873109a1 0xe743138607024e 0x3ac2078411079e) (w 0xb841ac838a9177 0x10ea45ec7330766 0x10ea45fc2e5089a 0x2242460c42105ca)) (q (w 0x1a411e48c385b2 0x22fa463c38d118b 0xda413d48bf8842 0x22bc19a48c9917e) (w 0xda41c648af866e 0x1a241c986791197 0x1ccc45a88ae919b 0xc2422e883b076e)))) (q (q (q (w 0xb94221873f0d0a 0x11b445b886b05d6 0x1a0c1a286610cee 0x108446188b290d7) (w 0x22ac41d48b38762 0x21ac45986850612 0x1a0c3de87950fb6 0xd1420586790b2a)) (q (w 0x233434486610cee 0x1e163c2867490d7 0x12dc26b48ab89e6 0x22d6455840c9167) (w 0x15cc1ad82d5115d 0x1c00084fd0b0a 0xcdc1db83b30036 0x16543de8795066a))) (q (q (w 0x1d4c33942d58816 0x136c146845f050a 0x216c33a868b0836 0x1f6c2ec84f309d6) (w 0xdc445a85950b2e 0x25c1ac858306da 0x19fc34083b70766 0x232434283090cee)) (q (w 0x10342ca87950d12 0xb541a0833f1156 0x1a0c46486850612 0x233443586870cf2) (w 0xb5634486610cee 0x1a142c2c42108c9 0x1a0c45c83050612 0xf241e586770cfe))))) (q (q (q (q (w 0x1d4e172838e8cc3 0x15cc203839310da 0x19dc33f839905ae 0x21ae34183c90796) (w 0xaec01288810771 0xe3433a873106b2 0x102434082df09de 0x1a2c1ce8607070e)) (q (w 0x189c34483c7079a 0x1d4c3438393079e 0x127c0d1847b0612 0x16642df88bb0932) (w 0x15f43de85650f86 0x21ac33085810af6 0x101c1c983cd0d0e 0xe6429a85b70d12))) (q (q (w 0xf241e586770cfe 0x16bc0ce43878d06 0x1a1418488b90af6 0x10741c384911192) (w 0x169c26684c90d06 0xe6429a85670b6e 0x1a2433b867f0cf2 0xb541e483cd0796)) (q (w 0x1a14460876e833b 0xb5c2b988af0612 0x11b424c8443088a 0xe1e34186770cfe) (w 0xc1416c87c50e65 0xee621084651122 0x168a203c4ef0f09 0x1a0c1c388af0772)))) (q (q (q (w 0x1a1c1a283b10d02 0x19dc33f82d70ae6 0x12ec1af84aa870f 0xf34275868a8813) (w 0x16fc44144bb85aa 0x22bc34287bd0e7e 0xd14341868910be 0x19dc33f82d70ae6)) (q (w 0x14d625e84ac85af 0x1214228830b041a 0xc2434284210e7e 0x1a2417582e505ae) (w 0x104216bc46d0d06 0x12642e38787080e 0x1a14184885f088a 0x19fc23682d70ede))) (q (q (w 0xf241e586890cee 0x67416a83cd0d16 0x1a1c1a286710cf2 0x1f5c1c342d78976) (w 0x10442ca85990f7a 0x1a1c1a282eb080e 0x11460ab8240870f 0xab415d830b048a)) (q (w 0xab633a8285055e 0xab427484a70721 0xc2442e82e10e96 0x15943de83b90d0a) (w 0x101c208859f0b2a 0xd1416b838709de 0x1a0c33884bb0d0e 0x1a2c313819d0cf2)))))))) (q (q (q (q (q (q (q (w 0xf2c1e683c9079e 0xec434482d5078e 0x22fc13d419d8d02 0x22402b427b86ca) (w 0xebc11f8325010e 0x10e42f5831f106e 0x10d41bf842105ea 0x11425784b30722)) (q (w 0xe3405c80650c86 0xd941df83c1012e 0x1a0434186710d12 0x19ec33c83c7080a) (w 0xc5c22c42ad833a 0x20ac34442af863a 0x19e4156839305ab 0xe2a156c19d0cf6))) (q (q (w 0x1e0420642d785ca 0x2114339430b89b6 0x176426d828d0f9a 0x22ac33a840d0b2e) (w 0x9ec26a836509e6 0xaec3c4840c84f7 0xa342ea859e862f 0x13cc4558675081a)) (q (w 0x131c25782170ce6 0x19c4341827b096a 0x21ca13dc68906ca 0x126218fc681112e) (w 0xc7c342846f10f6 0x16642cb87d70bb2 0x9ec34383450816 0xd9434182ad09aa)))) (q (q (q (w 0x67433d86790d12 0xc14287839084f7 0xb941c8431f877e 0x16543de831f07ce) (w 0x13ac34383450816 0x1a241b2827b0d16 0x19ec34086790d06 0x19e213dc2ad033a)) (q (w 0x19ec13d839305aa 0x440bc419d833a 0x110417b843c84f7 0xb5614588ac855b) (w 0x224217bc2370981 0xc7e21085850642 0x8f21c3c79101b9 0x9343b9438b80ca))) (q (q (w 0x1a42c941e783ce 0xf2623a84988773 0x139c1d187530d05 0x67433e86790d12) (w 0xf9e10b823a833b 0xfa61f683e905bd 0x1194235832d1135 0x11d63a6849c880f)) (q (w 0xa44207878109b9 0x56c21e44a787ba 0xdf419382fa8977 0x139e24182de85f7) (w 0xf02274c28d0575 0xa3415e450f8166 0x164e18688508af7 0x136a2d1c2150485))))) (q (q (q (q (w 0xdac25945c78fc6 0x1ef43ca88bc8bab 0x1e1c20845eb8b2a 0x189e10b827e8c0f) (w 0x1402321c3451141 0x19ce16886618a3e 0x127233bc1af0321 0xbf43a5467b8b36)) (q (w 0xd641c842fd8946 0x19f616d83fc8947 0xf1233fc21f0271 0xeb2340c36b017a) (w 0x12ba341c2d905ba 0x86c1414685896a 0x1d3619088188d0f 0x1dbe24c859b0821))) (q (q (w 0x1d2a3c0c36b0a1d 0x127a3c2c43b05fe 0x86c13f459b8b36 0x1e663cc82708f23) (w 0x10023e2c2050475 0xc2a33dc34f0cf6 0x10423e6c3dd020e 0xd1424f459b8b36)) (q (w 0x206604f83b48fc7 0x1a92422c4210e95 0x454275862907ba 0xd1c1a285ed0d42) (w 0x1a94153862890a3 0xaea42fc3cd079e 0xe34349486b849e 0xc6c1b9822490db)))) (q (q (q (w 0x30c06081650342 0x18a43f386448343 0x896075810901fe 0x11b423784690d3d) (w 0x11a61d2838e86e7 0x21ee25a84af0d45 0x41c07180ab0c51 0x11c021488181d6)) (q (w 0x93c41c4047837a 0xf74206859f0aca 0x48430486290d1e 0x136a441c11b022a) (w 0x165c2ec86a30d0a 0x1a341ee8291081a 0x19405b80670c52 0x1a1644180e30156))) (q (q (w 0xd14441c7c10815 0xe4435083dd05c2 0x2ac03384f30c52 0x3ac11280e30d1e) (w 0xac02385ed0d0a 0x88c0a040478d26 0x127423c81a5049a 0x8400682bd057e)) (q (w 0xce419b85650fae 0x167c2cc81c3038a 0x134420887430f7a 0x1a643318691068a) (w 0x1a84347822503c2 0x11c35284eb09de 0xe74304400d8056 0x11e0de80428043)))))) (q (q (q (q (q (w 0x38c023811b0041 0x341c9838d00ce 0xda4351400d8d26 0x11e40a838d0043) (w 0x696127887b0b8d 0xf4c1d286090202 0x18a434a838d052e 0x2ac05c806500ce)) (q (w 0x13b434786a5008e 0x1a4c006869709ea 0xe4c170888e801b 0xa0a342c38d0722) (w 0x843424815831e 0xfc2f683471102 0x1a4c00686710056 0x21ee1ce84108043))) (q (q (w 0x8434b80470d25 0x156c3de8338808f 0x4142bd82e11103 0x19c314868d0722) (w 0xd2402380ab016e 0x1a3c35286a103d2 0x1a5c27a84ed09e2 0x19c401f85ed0042)) (q (w 0x360158693001a 0x14042b88449093d 0x8a41b880490896 0x1f3406180c1034e) (w 0x167c28e8291094e 0x8620885990fae 0x1a3c0f4828b0579 0x1a9427584ef0d42)))) (q (q (q (w 0x11f42b285b90042 0xc24183847909f2 0xbc016884f0b3e 0x1a141e7841110ba) (w 0xe4c20b82e10d2e 0x1a54346838d0722 0x2e405b80670c52 0x1a6433186910156)) (q (w 0x3407380eb012e 0x1ef42f1838e8043 0xf343c5857a805b 0x126210846a808f) (w 0x1a5c0d3c4ed0d49 0x21aa114c3cf07a6 0x46c30480eb0aca 0x454314868d0516))) (q (q (w 0x3407381210d1e 0x214420643078bda 0x46c304887b073a 0x39c075876b0d2e) (w 0xc1c2cf85ed001a 0xc241db43718176 0x167c1ce840c8893 0x1a5411480b7060e)) (q (w 0x1dac34b80eb06e2 0x454314811b0c12 0xc1e2f6800d01ce 0xc1c1a386930042) (w 0xdc6184869e8043 0xd241de83730939 0x340738417071a 0x1a840f484ed0d4a))))) (q (q (q (q (w 0x13d4347830709e2 0x1f5c138817b0d26 0x15ec2ad85610a9e 0x2bc34686290516) (w 0x13b435280970176 0xc1c27886a103d2 0x8434b84f50d1e 0x47c0d286088177)) (q (w 0xa5c073806500ce 0x3405586290452 0x13d434784ed0d4a 0x2ec34a80210d2e) (w 0x2ee07580e68043 0x34074800d0042 0x8621484d2801b 0xaea0d2c53f0385))) (q (q (w 0xc1e12482298526 0xdce0eb81db0a01 0xb7a1dec0a308f1 0xb52214c3f307e2) (w 0x76c0a044a7879e 0x1a6c0a6451d83ae 0x178e12685068b73 0xdde1bf83770955)) (q (w 0x11e08881df008d 0x202a3c5c42106ed 0x1fdc0e947cd86fa 0x7e40e847f783a2) (w 0x21460aa843c9017 0x21ae20687970765 0xc3a43dc21104f9 0x225e23584670646)))) (q (q (q (w 0x20fa3dfc7bf066d 0x5be02b805902de 0xaa615582a90b71 0x226e2c284211139) (w 0x732267c4cf09ad 0x19413e489d82aa 0x27c3ee48a18502 0x96c12e85b89157)) (q (w 0x22d604e80de915b 0x201a45bc1070c49 0x155e14887dd0aae 0x1d5e40481830ead) (w 0x1f7616f837d0781 0x6523bdc77b0579 0x11cc26c48b98286 0xe3417a82e888e7))) (q (q (w 0x22f61b388bb8722 0x1fba45fc3650965 0x20c43ee419b8336 0x1fbe0ac82408fbb) (w 0xa14146827f0d55 0x11040b5815a9183 0x43c309415b8876 0xa2c08282bc9193)) (q (w 0x15462a8826c919b 0x1196235867708c9 0x126a33bc2e505bd 0x14fc0e044fb89f6) (w 0x233e148863a8a7f 0x71a468c1b7091d 0xb943ee45518aa2 0xe323eec391071a))))))) (q (q (q (q (q (q (w 0x53c3e248d380d2 0x152428681c104da 0x119c191846a8f8b 0xd401e85e88647) (w 0x235e1a4849e91ab 0x17da3b7c3450edd 0x1efc20848d98692 0x3f42f847bf868a)) (q (w 0x38a46dc6c30c92 0xf7420648dd815a 0x2386240846691bf 0x3ac02e876911b5) (w 0x23961a2833691c7 0xc8c23388d10501 0x239e01e864891a3 0xc1423684750e65))) (q (q (w 0x11d61a2846b08ce 0x15ae1db856b066d 0x19540a681891141 0x23ae32a814c91d3) (w 0x1dd2476c6c50299 0x97a477c4ad0b7a 0x23c60b3822b0472 0xb9a1e2c0690789)) (q (w 0x108422048f3855a 0x23de210843c91eb 0x73247cc23104f9 0x90a47dc16d02ce) (w 0x10c07448fd80ca 0x2406242846691ff 0x18fa47cc22b11f1 0x1042481c3cd079e)))) (q (q (q (w 0x5640214905868a 0x24261ce8600920f 0x242e35783cf0c55 0x1072486c7bd066d) (w 0xcd2487c5070b52 0xc2419b43358612 0x244e1b488ba9223 0xecc17088890b19)) (q (w 0x18c41ee86fa9113 0xcac01449039206 0x225a02ac05500b6 0xb6c201432b831e) (w 0x240c3ec440385b2 0x1e4403384ae8fb3 0x240e2378658912f 0x24561ce810d0cf5))) (q (q (w 0x245e1a8835505bd 0x6560a1819511f5 0x7f60fe820111d5 0xb7a100c0130119) (w 0x4f4103435786ae 0x11e429b854d02a2 0x7040e1826d000a 0xae42ad87430a9e)) (q (w 0x6c138413d8306 0x156c3a1854f0386 0x4f60c182b9027a 0x193a48cc18308b5) (w 0xbd439f491b879a 0x554232491d85fe 0x86c475844f087a 0x1614235889b035e))))) (q (q (q (q (w 0x114c25d44658842 0x191248fc1430316 0x5d412049218432 0xb641b588909247) (w 0x2484259836905ce 0xc3a490c42108c6 0x137c42d492586d6 0x195416d89250956)) (q (w 0x1084490832308ce 0x1943ee82e6924b 0x249416f85bd06c6 0x108432a89210646) (w 0x10844908323061e 0x12ac25f84649243 0xb742de835f0812 0x23bc11e435f8842))) (q (q (w 0xd7c273885a88cb 0x1614210865506d2 0x19321afc64d1242 0xb7a1afc35f05ca) (w 0x226a226c47f089a 0x12f4226845305b2 0x12ac03484ac88ff 0x139c25f847e89cf)) (q (w 0x19540d7846311d6 0x1cfc210844102d6 0x8f432241af86be 0x139c117823308ff) (w 0x16f4260422f8842 0x135403484bf895a 0x56a273c421045e 0x230c229415b8432)))) (q (q (q (w 0x56c259836b035e 0x5ac11788eb0316 0xd7c39f84210882 0x12cc273865f09d6) (w 0x8bc475818b02b6 0x1cfc210844102d6 0x84c2de415b86be 0x1954470844d11d6)) (q (w 0xd7c39f844102d6 0x6be210815b08ce 0x121442d82db1089 0x1954034821311d6) (w 0xd7c39f844102d6 0x6bc210815b08ce 0x23ac24284c0845f 0x52425e848e889b))) (q (q (w 0x8bc25685bd089a 0x56c2338323035e 0xd7c39f844102d6 0xe74308415b8842) (w 0xe7430141af8dba 0xd7e47e80e2845f 0x1972226c3090e49 0x1f6225ec65702b6)) (q (w 0x52273c3c70782 0x444328484585f2 0x1a823b4c7690bd2 0x16fc3f148c3868a) (w 0x7ec0ff85b88fc7 0x248601e80e091fb 0x22b23e6c3a30f99 0x1da446d48ad84ae)))))) (q (q (q (q (q (w 0x216e3e9885a8ed3 0x238a2c1c2cf0b05 0x86c44b48db81b6 0x1c1c079863e912f) (w 0x2496359814c91c7 0x1cfa493c2970b8d 0x1e1c206492985ce 0x24b61a385fe9257)) (q (w 0x954497c2510299 0x24ce21988909263 0x24d62cb85d9100d 0x22c249bc2190485) (w 0xab422948b1868a 0xb843e34939887a 0xe2c071493b8886 0x24f60c884668717))) (q (q (w 0x123a49fc03f0ed5 0x11024a0c4670646 0x64c1d048f391e6 0x85c47749438292) (w 0x16c62d8845e928b 0x108a4a3c3091219 0xf9c4a4c4bf02ae 0xfcc40843e7842e)) (q (w 0x24c621789309297 0x5324a6c42f0299 0xd242fe42098412 0x1ea4034827e929f) (w 0xf1413f4951817a 0x63c45043c5817a 0x12ae1b284aa92a7 0x11f249ac93510b1)))) (q (q (q (w 0x85c13e495580ee 0xe4417a880e92af 0x1e1c4824959871a 0x25040d9846692b7) (w 0x25760f185e88367 0x8224afc1590475 0x258611e824102ae 0x195a4b1c4f50ca1)) (q (w 0xa6c14c88eb02ae 0xa6447582550476 0x85c32e49658536 0x7c444e496592ca) (w 0x19740ad865892cf 0x25964b2864492d3 0x23e647c88fb1299 0x55c21e817512c1))) (q (q (w 0x1e963d282b891f7 0x12fa30cc6190299 0x1d9a4b5c255129a 0x26c318496d806a) (w 0x25c606f876512df 0x1bb23fec1830ff9 0x2944b749738612 0x25d60bd81cc92df)) (q (w 0x25de34681830d3d 0x41e08381030bc9 0x25e604f80a50c49 0x1d760e1875d0ec9) (w 0xcda4bdc6fd0299 0xf023c6c1c30f1a 0x20c61b2883112b2 0x126a4bec03d0e8d))))) (q (q (q (q (w 0x84429a447b88f6 0x24060c689008a6b 0x1dd24bfc18d12ad 0x78415e498186fe) (w 0x119c25081b29307 0x9bc00e81868367 0xcc424744a184da 0x77c01887ce8663)) (q (w 0x201439886ca8f9f 0x201643287728e63 0x12ba432c46f1231 0x52440b4985842e) (w 0xede3cc83b6902f 0x1e6614382490279 0x7040a1814f1271 0x1edc4c3c17b0322))) (q (q (w 0x37a4c4c1bd0842 0x1b924c5c0a50062 0x106c0bd845708d6 0x2bc0714457860a) (w 0x19ce25c8672815f 0x68e26d84dd0346 0x176a4c6c3d50acd 0xd2c1e445db8526)) (q (w 0x1b6c057862e8793 0x18ba057c3cd07ba 0x3fc084864d11ba 0x264615f898f81d6) (w 0x16fc4c9c3451011 0xf641ea8570932b 0x6640bd8940932f 0x1a4a250c4a104da)))) (q (q (q (w 0x1b8c3b982450fde 0x13c44c384669333 0x111418c8566930f 0x137424d849d096e) (w 0x1f5c4c3846d09b2 0x15742b087430bb2 0x23bc11d449d8ab6 0x12840ac82051337)) (q (w 0x1b94371841b0cf2 0x128616885a90a7a 0x153c25081bd0939 0x106c36f86d10ab6) (w 0x169c37284d50dc6 0x1aac27886e705a2 0x13643e285e08943 0x19e423b817d0a7b))) (q (q (w 0x91412484c70a0e 0x12843b981e71332 0x199c36f86ab051a 0x13c437382d10b52) (w 0x1d52250c6e90d26 0x1ba42508999928a 0x128626a841b0d26 0x2632431c39910c5)) (q (w 0x834295498d87b2 0x1a4c0ac88f2933b 0x267e371841b0cf2 0x2384339815f0a55) (w 0x834136817b02fa 0x1b7c25a84ad040a 0x5f6372841b0cce 0x119c22581990321))))))))) (q (q (q (q (q (q (q (q (w 0x136426d846d063a 0x13dc349849102fa 0x17644cf81bd0dd2 0x106c2ad855d0a9e) (w 0x14c42db86e509aa 0x18ba0bec6ab05a2 0x3fc084864d0fce 0x15ec339c0eb063b)) (q (w 0xad4355828d02fa 0x1ba20bec4a10dba 0x5f4250c6931332 0x112a0bec4d50836) (w 0x1b740d1877707b2 0x75c1b986e709e2 0xa344cf81e103b6 0x16dc28f86670dbe))) (q (q (w 0x17640be82d10a62 0x8644cd41a38aba 0x112e371841b02b2 0x13c4075831d0db9) (w 0x7841b986e7060e 0x1a4c374844b0cf2 0x5f425086ab0346 0x199c36f82d10a3e)) (q (w 0x243a0bec4d50836 0x22e40e641a38972 0x140a842d19272 0x9fa002c1c10386) (w 0xb42107c0b1041e 0x1dfc0ac893902e2 0x1b8c20d82d18d26 0x14f218ec17d08aa)))) (q (q (q (w 0x1a4c09e8245098e 0xc7433c81e10306 0x199c36886ab051a 0x12840be86e708de) (w 0x11ca18ec4d50836 0x9343e285070bc2 0x1e6409e8245098e 0x2ba239c183051a)) (q (w 0x175c15d84db01d6 0x1df42a7864d0ab6 0x12e425f820504da 0x11cc1b9821d0492) (w 0x1b7c368828d0306 0x1b740be841b0cce 0x107428f85a909e2 0x1a4c374844b0cf2))) (q (q (w 0x1aaa057c4d5063a 0x1a4c37480af1332 0x1fba057c41b09aa 0x1dfc0ac893902ea) (w 0x13ac371841b02fb 0x53c0af8938863b 0x147e1a284d088e7 0x11040bd82e108e9)) (q (w 0x14ac0af8157000a 0x121426f84ad041a 0x1b8c20d87431312 0x78437484ed0dba) (w 0x1b9c349831d0cf2 0x10742d4853909d6 0x178a23ac0af0dd6 0xaf43ac8289050e))))) (q (q (q (q (w 0x11cc002428783c2 0x11d437281830382 0x1aac143855b0e86 0x1b8c20d86670dbe) (w 0x1a4c18e867903c2 0x16a429c84eb0dce 0x13b436e8673083a 0x156218ec0af0dd6)) (q (w 0x2154419821709c6 0x1bac34986e9063a 0x102a057c41b015e 0x11ce4c6831d899e) (w 0x112c0bd80050cf1 0x24e40a1815f1282 0x13cc27786e30836 0x16a429c86e90d26))) (q (q (w 0x11d605786bf083a 0x133e0a48219097d 0x19e40e0817b1282 0x106c23a814f02b2) (w 0x1a4c27984ef0dc6 0x11d605786bf0dd2 0x14c621e89231271 0x159c1ca84b709a5)) (q (w 0x14f624f83c9069a 0x2634205849309ad 0x14f422284c90986 0x17642e787870b7e) (w 0x15042a185470e86 0x1b7436f86d108ea 0x1b9c27786eb09ea 0x1afc20e85a709e6)))) (q (q (q (w 0x60c0024493815e 0xf9c22586ab0cf2 0x24e40a2815f02ea 0x13bc371841b087a) (w 0x14e4374869309e6 0x2bc35f841d0b52 0xdec26043e78dca 0x1aac42a88330742)) (q (w 0x19e40e0817b0306 0x106c1f3814f02b2 0x1ba434984ef0dc6 0xdee37280af0d7e) (w 0xd34261898d09ad 0x17642df88090936 0x11bc1bd85410e86 0x1b7436f86d10dca))) (q (q (w 0x1b9c27786eb09ea 0x1afc20e85a709e6 0x132c3f1437b815e 0xdec23a84930e86) (w 0x13cc37384f50dba 0x23921bdc0af0d7e 0xa3c1368457037e 0x12fc10282170d56)) (q (w 0x7740ec8507043a 0x107422585a90cf2 0x199c36f86930dd2 0x1bac27a86dd0836) (w 0x1afc27986e709de 0x1ef42a7837b015e 0x134c1cc898c837f 0x1ddc147849509b6)))))) (q (q (q (q (q (w 0x87425f82170d56 0x7740ec81a30a0e 0x112c2d385a90cf2 0x1b4434986e9083a) (w 0x1b7420d86670dbe 0x1b9c27786eb09ea 0xdec05786bf09e6 0x7760df85d70b9a)) (q (w 0x119a147c6430db9 0x4bc37282c910fa 0x1364308846d08de 0x874111824b097e) (w 0x7640f185070be6 0x107422585a90cf2 0x59434984c70dd2 0x6fc2eb81dd048a))) (q (q (w 0x1bac373837b03aa 0x2bc35f84ef09e6 0x2be20d86670dbe 0x12440dfc17d0dc5) (w 0x60425b882c83bb 0xabc26c87770936 0x1f6c2ec87d708b6 0x20142ad855d0ac2)) (q (w 0x606237828d0ee6 0x1b8a0eec1dd0d25 0x92e0a78443087a 0x9a43bb849d0281) (w 0x1f5c3bc855d0bb2 0x228435542af8ac2 0x25040cc81b7055e 0x53c0e0817b08ce)))) (q (q (q (w 0x1b7c36886e30a62 0x135433c84910cce 0x132c26384fa855f 0x11b415782b906f7) (w 0xa343718679130e 0xabe26a84a10d56 0x5ec2a5820704d9 0x11b423b84670a02)) (q (w 0x79c12484cb0936 0x1e6c2ad85bf0572 0xa3415785410e86 0x1b7c27b84a10d56) (w 0x77435f84910cce 0x79e372869309aa 0x12fa157c17b12ad 0x5ec42a8217108e))) (q (q (w 0x2bc432845b0d56 0x1aaa1d0c46f09aa 0x6040e08285055e 0x130c265824b09b2) (w 0x15242df85d70936 0x1ba41d085b50fb6 0x2bc33386df0da2 0x11bc0ee86790d7e)) (q (w 0x215a0f3c69303ce 0x19cc28f424b88da 0x14ac0ab8530855f 0x121426f84ad041a) (w 0x1b8c34984911312 0x14aa1d0c7430dd2 0x2154271897f11f6 0x11ea1f3c6e10a6a))))) (q (q (q (q (w 0xd2c14484cb0b76 0x134415e82bf050e 0x1aac1d0855b0b7e 0x1b8c33986e907ce) (w 0x199c36f86e50d26 0x1b740ee86790d7e 0xa1e0f386eb09da 0x1628085210009)) (q (w 0x11c40a7893902be 0x60c48c87990382 0xa263ed87430922 0xa2435583b91065) (w 0x1b7c36886e30dd2 0x115433c80af0cce 0xa1c0ee86bf0d26 0x13b415786dc83bb))) (q (q (w 0x79c37581dd050f 0x2d431741dd8d7e 0x1b8a0f3c2971182 0x1b94144c6e90842) (w 0x9143aa42af83ba 0xdac3d4434b9322 0x1764442877286d7 0x20242e485c10aca)) (q (w 0x10421d0c46f051a 0x1f5c3c3849f0992 0x166a1f3c5610ac6 0xf9c15f84cb099a) (w 0x1bac27686dd0ce6 0xdec0c043a18742 0x1b440c0c28d08de 0xdee05786670dbe)))) (q (q (q (w 0x1bac27683450db9 0xdee35583a106f6 0x15942ec88850571 0xae21d0c5c90b82) (w 0x130c26584d90f26 0x255c14283a10936 0x11bc22d817b0d26 0xe8622a841f015e)) (q (w 0x1b744c783e70695 0x13b436e83450d26 0x107c1bd83a10dd6 0x1afc3ed82af08aa) (w 0xf440a0434b83ba 0xc6414982950db6 0x85c26b84d903ce 0x1aac2618447088a))) (q (q (w 0x11bc40481810936 0x2bc33386df0da2 0x60414386ea8303 0xabc22a841f0d26) (w 0x7741a585bf0bae 0x1e0431741818d7e 0xf1c1e683dd0db6 0x1b8c144817c83bb)) (q (w 0x19e424886e50d26 0x79e35f818103c2 0x78433c849105a1 0x79c22a86bf0302) (w 0x24da143c6e304d2 0x108c34982af82b2 0x78433c8287083e 0x79c22a86bf0302))))))) (q (q (q (q (q (q (w 0x6fe0df8692850f 0xa5c13f80b10c5d 0x5642d142d1850a 0x6fc21186930697) (w 0x79c22a82870d56 0x1afc0c081e10cf2 0xf3420741818922 0x116c3ed8994837f)) (q (w 0x11bc05781cd02f6 0x7ac4ce823a83cf 0x1b940f382c503e2 0x5640be86e90512) (w 0x1b7424886930dc6 0x60427786eb09ea 0x11f42ba82e283cf 0x190c49d833883d7))) (q (q (w 0x1f6c2bf85bf068a 0x1b94237845b0b66 0x744144817b0056 0x1a4c0ac817d039a) (w 0x13d436e8491015e 0x7540c084ef0dd6 0x16a0bec6e303ce 0x1d2c09082fd0606)) (q (w 0xf4170864d0876 0x1b8447287330056 0x79e27a86dd0922 0xa7440383dd0c5d) (w 0x133c0c841f1850a 0x92e12581918f6e 0x11ac18281b303cd 0x70401a817b0be6)))) (q (q (q (w 0x1ef4298814f038a 0x92c2e485bf0a92 0x19e427a86dd0922 0x1ba4371869302fa) (w 0x60427782890942 0x2174075805c8367 0x226c24783050372 0xb8416c82f305f2)) (q (w 0x110c264873f1252 0xb6422988708373 0x1ef40f383051136 0x11b40dc88610b7e) (w 0x14c41a281570322 0x6cc0ea81e30be6 0x13bc24882890942 0x5f433c84f50dba))) (q (q (w 0x60437486e30d26 0x159c4c688b28323 0x16fc24c83c9069a 0x111423941b38bae) (w 0x6ce2eb81b3092e 0x1b9427a89930db9 0x60427786eb0322 0x5ec0f889568373)) (q (w 0x1764432845b0d56 0x2bc2df85c10fb6 0x1bac23784f50dba 0x1ddc0a041e789de) (w 0x1f6c3c385d70366 0x76423788650b66 0x1bac27a828e8283 0x19e437281e709de))))) (q (q (q (q (w 0x116c3f284d68367 0xa6c4ab817b03ba 0x130c3f681570a56 0x50435589430366) (w 0x11bc0f387790372 0x1b8c37481910dca 0x1bac0be86790d26 0x60427a84ef0dba)) (q (w 0x2bc33386df0da2 0x1bac10d82d0815f 0x5f627986bf09d6 0x171c2ef84cd1255) (w 0x131418b418189b6 0x7740c0c181098e 0x1b7433984eb0dd6 0x1ba427986bf09e2))) (q (q (w 0x1aaa0c8c0af0dce 0x1ba40c8828d02fa 0x13ac27986eb0d7e 0x13e2057c0af0dce) (w 0x7a446b40a18142 0xc178856882fb 0x136c18d801906ea 0x37c06e840d081e)) (q (w 0x1e1c2eb80c30182 0x15542a785050a16 0xa4404d83dd04de 0x2941e683868033) (w 0x30e2c588348183 0x9ba06ec3cf1031 0x14b42bc41918136 0x23ca0d9c40f0b3e)))) (q (q (q (w 0x263428e41b98842 0x79e184888683bb 0x9b20f8c35306ad 0x19fc136424b8306) (w 0xa261e68858850f 0x1e32147c17510f1 0x126a168c0350612 0x8c411d42f98996)) (q (w 0xf43b242fd845a 0xc5e18488008607 0x10fa18dc7470821 0x6ac159434d85c2) (w 0x6721a9c27f0506 0xd142fd435783a2 0x5b40e84375868e 0xe1e01e81c686f7))) (q (q (w 0x18221d0c03d0c89 0x54c0e843c9849e 0xef428e43d183e6 0x10fe3e9871487cf) (w 0x17f2222c7150299 0xd43fa4447806a 0xd14365444b83be 0x11ae01a85f088af)) (q (w 0x17d2238c3091095 0x197a239c5ff079a 0x1e243ac44759236 0x30c45a447790b2) (w 0x11ee1ee81808187 0x11a242c52d1169 0x9141204047868e 0x71415f848f829e)))))) (q (q (q (q (q (w 0x12563eb849a8927 0x6ea24bc3dd0c79 0x2943464499850a 0x127601280d08937) (w 0x25fa0b4c1690481 0x145403c42a5854a 0x12de1e681808943 0x131e09b8135038d)) (q (w 0x94c267c20d0479 0x13fc28d80a889a3 0xa8c14f88ea8153 0x136e039809489a7) (w 0x1bbc33486d30f41 0x1c941e686f489bf 0xac40da80d089f7 0x5a60b480928563))) (q (q (w 0x9ca27fc0f30c59 0xf3c31642738306 0x141628987aa8a03 0x221a289c3cf1069) (w 0x53228ac1830b62 0x26c06f451b8352 0x121624285908a3f 0x179a289c51301e6)) (q (w 0x196a295c0f301fa 0x238c32f453192ba 0x1ae40c187208a7b 0x236401a87568a83) (w 0x121442445438bee 0x14ac45b85e8890b 0x152e01e86468a57 0x191c32f87570cb5)))) (q (q (q (w 0x15460c185508ab3 0x1b2a2aec581066d 0x18322b4c61f021e 0x180a2bfc0ff01f2) (w 0x18022d4c0ff021e 0x18922d8c0f901e6 0x16c62d886030206 0x179a2dbc7110299)) (q (w 0x41e0838601021a 0x182a2ddc39d0c45 0xd1439c45c1873a 0x171e202840d081e) (w 0x43607e810d0c05 0x1b6c31788ab0dc9 0x24e22e4c6ab0dd6 0xd1437342398472))) (q (q (w 0x17242aa87870816 0x10143ec86e30f6e 0x187c081863a8b93 0x162e2c584488207) (w 0x7ec16445cd81be 0x10844cc45df8256 0x17d614d897e8bc7 0x1f4c210877110e5)) (q (w 0xd9445d861186ca 0xddc42d4667815e 0x90441583910872 0x21bc42d467386ca) (w 0xd9433984230956 0xeba255c667015e 0x21bc3ba437786ee 0x19ce1b288ba8ccf))))) (q (q (q (q (w 0x1dd416e8383106d 0x19e410c84ae8cf3 0x2bc1b286730c22 0x13cc37344ab8956) (w 0xc0c291859510b2 0x1b6c37586ab079a 0x3e425583690c23 0xaae15585de8ce7)) (q (w 0x9042efc4390721 0x19e417283768cf3 0xdde2028391071a 0xddc10c8667095d) (w 0x12ac308807b0ce6 0x19cc45d437781f2 0x3e4255861106ee 0x12ae1bf84b086ef))) (q (q (w 0x184635e80a50df5 0x5c4208301071d 0x199e16e83ae802f 0x19ce0a2894910ed) (w 0x17d411e825112d5 0xda41c845f5842e 0x12fc21187ed0872 0x85c2fa8943015e)) (q (w 0xdde0de83770beb 0x1c9a24bc4970e55 0x1b4e208867f868a 0x1efa36fc3470bf9) (w 0x60c39246e1807a 0x25f436946e58d7a 0x13e41a087aa8da7 0x1b5c336870f07aa)))) (q (q (q (w 0x10441a283190e52 0xb4c1664319881a 0xce42ba857705c6 0xf41a286e10606) (w 0x1b6435d866f08fa 0x165429687bd0e4e 0x16a166c3190b3e 0xb4e16382c5002e)) (q (w 0xaac02b83311279 0xe44273883f0256 0x8f403480650cf2 0x104419e837505a6) (w 0x15e2798405081a 0x1c9c06f801f0f7d 0x11402b859f0a5a 0x1b4c03b82cd006e))) (q (q (w 0x115407c807b037a 0xddc27980af073a 0x1aec0c1838680af 0xc64166859f0a92) (w 0x34c161805a859b 0xe44273883f0256 0x8f4034806500c2 0xf1c19e837505a6)) (q (w 0x13cc202840d0822 0x71c00e80de8257 0x4ac2cf85490a5a 0x1dc1668037008a) (w 0x2bc07c807b0da6 0x107c49c814f037a 0xe74279837700ae 0xdc1bb871c806f)))))))) (q (q (q (q (q (q (q (w 0x954228871c806f 0x128a01bc377006e 0xd1418d404585c2 0x85413f4057807a) (w 0xb0e218843a8257 0x14b406f80970255 0x1c9c1a284110b3e 0x13cc3ea82c1007a)) (q (w 0xde07c8377006e 0x4ae2ca83471219 0xde277839d006d 0xe341c882f5075d) (w 0xb4e48586ac859b 0x1de420e81d90cc1 0x11bc43288090eee 0x1f5c2ec84bd0cb2))) (q (q (w 0x16542cc85970fb6 0x13cc32d83450822 0x191c32f86530c82 0x133c47541d9806e) (w 0x190c26184d88633 0x154c2a787d70bae 0xb2410282850496 0x11bc18c81ff0ce6)) (q (w 0x196c32f815b0cb2 0x191c32b82ab09e6 0x8e44774319806e 0x20243bc81408473) (w 0x106c48c87db0b7e 0x11bc18c82550472 0x1904325815b0cb2 0x196c32b83450ca6)))) (q (q (q (w 0xdc32f864709e6 0x16c408685e90cba 0xdc03d81d901d6 0x196a086c4ef073a) (w 0x1d5432e41d9868a 0x16ca18cc037021a 0x5ec237845b12b6 0x178c4ab841b0cb2)) (q (w 0x13cc32d865d128a 0x95412888eb0536 0x197c18c839d021a 0x2c413f431b806e) (w 0x19741bbc2170663 0xa6c03d831b0b62 0x43412a825111d6 0x251218dc0370632))) (q (q (w 0xc6c32e897f0846 0x94412a88eb0536 0x13bc08680370632 0x10040f187b0806f) (w 0x81400c410d8062 0x18ac04e86ac8033 0x1aec00c863c8633 0x8f436c866f0e26)) (q (w 0x3cc31e40198e56 0x1c9c08685fc8637 0x1112086c241029e 0xe1e155823d0416) (w 0x1d3c2798451021a 0x3f41c385fc821b 0x4363a78451021a 0x4343a7831b0031))))) (q (q (q (q (w 0x1d3c46386e88033 0x1b8a00cc0190726 0x1d3c38e410d9176 0x1c8a00cc0190637) (w 0x23542ac438788de 0x196c29885e9069e 0x9040ab814c8803 0x1004155843b89a2)) (q (w 0xdc301865509e6 0xaae00c815b0cb2 0x1784286889f0495 0xa44279865b100e) (w 0x1964155862507ba 0x64323865f02b6 0x6432b80190cba 0x1ddc0a080048033))) (q (q (w 0x15242df85d70ef2 0x11bc43285b50fb6 0x106c210861d0306 0x183c30286170472) (w 0x95412886190332 0x13cc30f860b0c46 0x186c01b801904ae 0x188401b801904ae)) (q (w 0x13bc01b801904ae 0x6f42fa8620800b 0x1f5200cc037000a 0x13bc002801904ae) (w 0x662378914800b 0x60c3e28809119d 0x179c1a7863a806f 0x18ec0f180368283)))) (q (q (q (w 0x6201bc5e70c72 0x17bc35b86b903c6 0x50401b40198c16 0xa441c384dc806f) (w 0x165c3eb85d9006e 0x125c206859f0b32 0x1cac08380190e4e 0x19ec3fc81c08033)) (q (w 0x45c3f3403783c6 0x1a433c4117800a 0x53c2a485fd006e 0x103411e82410b3e) (w 0x13cc39386e9092e 0xe4c46381ae806f 0x41c3a78405006e 0xd43e04037822e))) (q (q (w 0xb841ba85c70bfa 0x24240d783dd071e 0xdc00c83930b76 0x13cc2028117020e) (w 0x663a7871d0e9e 0xde20281af0b91 0x6400281210715 0x24c0b480148033)) (q (w 0x6408e838a8127 0x108411c4019800a 0xb3421c84aa820f 0xb1c00c41178722) (w 0x56e02180e68283 0x5060a08005037a 0x1f9a0aec15d06bd 0x4843dd41698242)))))) (q (q (q (q (q (w 0xb7424480368333 0x38c03384af0eea 0x4840de81970432 0x140a081690332) (w 0x95c12a84f3020e 0x45c1af40378032 0xdc10c83691196 0x48400c8257080a)) (q (w 0x4840ae80050282 0x95400281bd0282 0xde37480198032 0xb841c9867f1105) (w 0x1f640338391071a 0x38c07387bb0056 0x4842798169006e 0x1420280190282))) (q (q (w 0xde0de87308033 0x1f9a08bc29f041d 0x4ec0d141218226 0x50607d87ce8277) (w 0x1f5209dc42d0275 0x642998019058e 0x1c02002c4ef000a 0x1436e40198a86)) (q (w 0x6dc4a0415d89ea 0x6660a987b282d3 0x6720d1c1591271 0xf3420641c18fde) (w 0x8e604f8448841f 0x6638180190d5d 0xc14128c365077d 0x155c3fe83c70fb2)))) (q (q (q (w 0x1c04148809b08de 0xaae31986af0ca2 0x1c0a1c3c0050e09 0x12c2155c7070556) (w 0x8641c884391302 0xefe1b4835f1196 0xe2a16bc2d705bd 0xe4c45143bf877e)) (q (w 0x1a2c00287068803 0x11462d2885a885b 0x4e4213842b1231 0x71c0cf822102c2) (w 0x60c3b3827304e2 0x1e6c2d785450273 0x58605285250a52 0x1bfa0cfc20504e5))) (q (q (w 0x1e5c2244221800a 0x27c1e7885904e7 0x886110819c884f 0x10ae01a89730f19) (w 0x58601e81610605 0xe1e0ce84f5070d 0x88222dc4ef0bea 0xb1c3a7422189ea)) (q (w 0x1d3c1c342c7870e 0x1c0c3978018892f 0x6ec19484888033 0x8c00b805d032e) (w 0x41c16082ab0032 0xb1412b8255125e 0x88416383bf092e 0x140ae86fd070e))))) (q (q (q (q (w 0x13bc216845b033a 0xc6a00bc4f509e6 0xb3200cc0170fde 0x232c10c84af06fe) (w 0x1b8c38e810786d2 0x57600c825709ea 0x95c27a8107015d 0x734498818b083e)) (q (w 0x5740d182c502b2 0x13cc00c8255002e 0x15fc2d48648802f 0x85c40f87ec8033) (w 0x65e08a80e282bb 0x158a0d1c2151041 0xfc42941bb92b6 0x88614686ba842b))) (q (q (w 0x1fd212ac0690485 0xa0c13f817b050a 0xaae29f82bc84af 0x167c26585650eb1) (w 0xb060f084110b36 0x14243ac42c5868a 0x78426484cd093e 0x22a18dc345058f)) (q (w 0x1922194c06d024a 0xe34057438789fe 0x1ec16643bf8726 0x145c1ad807906da) (w 0xc23e80010b0e 0xd64296873b0eca 0x1014206884f0b3e 0x21403542cd814a)))) (q (q (q (w 0xda4465874f020e 0x1014371871d0432 0xdb609280ce86b7 0x432202c5010d81) (w 0x1892086c35b00ce 0xd6e1c3810901fe 0x195a1c3c3ef0781 0x1b021f7c6c701fe)) (q (w 0x22a216c6c90ada 0x175222dc08f0fe6 0xa340c044898432 0x77224fc3cd092f) (w 0x125c38f41dd860e 0x19c25944a38d8e 0x16941fd44ab80ca 0x195407f86c48963))) (q (q (w 0xaec2e1826e8997 0x92a267c5630aaa 0xe7c3ba424b840a 0x8641b484b289cf) (w 0xb0e161878489ff 0x234c07489070485 0x1d34203450180ce 0x20da203c5a510b6)) (q (w 0x112a1b1c2dd06c6 0x19dc39645098306 0x1bec37282d08a63 0x1e32168c7250bfe) (w 0x179a29fc3090306 0x1a3a2a1c0fb01e2 0x3fc364455381fe 0x3fc36045578e02))))))) (q (q (q (q (q (q (w 0x15de2c784ce8ab3 0x19622acc5590c9d 0x201c35045578aae 0x18c22c3c7950bae) (w 0x19222cbc64f01e2 0x3b6316860d01da 0xeda2ccc0f70c01 0x166e184809f0522)) (q (w 0x11222d4c8c90d81 0x1f6c3ca83090b3a 0x16d607587e68b3b 0x166a2ddc1ef0339) (w 0xa3422545c38306 0x10bc499444b8306 0xb6416d83fa8b8f 0x4ae095840e85b7))) (q (q (w 0xb422e4c347006a 0x9a449685ff03be 0x175624f865085a3 0x12c22ecc5590dd9) (w 0x12c618f8421065a 0x11220d9c3470365 0x1c0434b85778aee 0xa342ea8181014a)) (q (w 0x114620d84508bab 0x1a922f1c4b10e3d 0x1f4c16b45f5802e 0x18063a9842885af) (w 0x16962d2836910b5 0x191434f858703cd 0x161e00b869483cf 0x52e0a5842f097d)))) (q (q (q (w 0x12c4302c0170d39 0x201c3cf84488c1f 0x14340cf84ac8c2f 0x112428a85910836) (w 0x196a0cfc0a50612 0x21d444345159206 0x104c465461981fe 0x166607885988c37)) (q (w 0x25d2112c2250d2d 0x6741db815903f2 0x1c04052819f0612 0x15440ce461d8ca2) (w 0x9043f78205029e 0x1740158089047a 0x3fc32c81fd00b2 0x89426884c10c3a))) (q (q (w 0xa342ea80eb0ed2 0x22446d41fd89ee 0x67420687ef03f2 0x1e542f8819f0b2a) (w 0x134444384350982 0x19243478309014a 0xe4c0fe86c30d92 0xffc1e3812109ee)) (q (w 0x12c41fd832f064e 0x186c16d837d075e 0x15640c0419f9196 0x1b04376828d0242) (w 0xffc1e383af033e 0x186c465837d05b6 0xdf409083ae833f 0x1bfc1f784a283fb))))) (q (q (q (q (w 0xb6c1ff83c703fa 0x67e0cf861b1196 0x1a820fec0170d2d 0x1f9a112c34509e6) (w 0x13cc0cf432f824e 0xd142ce887e87df 0x1a8434f81e708de 0xebc197801707de)) (q (w 0x67c0fe82db06fa 0x232c1c9861b07fe 0x67c00b8695078e 0xc5e237831683cf) (w 0x183a197c3450ded 0x67e0cf81e70c36 0x221a0f3c3091079 0x197a1f7c0ff109a))) (q (q (w 0x1c9418483ef0242 0x178c37d87070d9e 0xffc1c983c7075e 0x67c465837d05b6) (w 0x67c2fa43ef8c36 0x8e434f419f87de 0x8e63ca86950c52 0x1a5c34781090c51)) (q (w 0x51c21884ba87df 0x13ac0cf4147885e 0x27c14583b68863 0x18cc4b98183086b) (w 0xb1c16044a38e02 0xc242f588588583 0xb1e350869f0d2e 0x1b0c31980f10ca1)))) (q (q (q (w 0x154c322435b86b6 0x191414585768977 0x25e431286490cb2 0x154e036808c8aa3) (w 0xff2272c4e5063d 0xc7c210832d0812 0x15de16c867c8ab3 0x16522cec10d0d39)) (q (w 0x128c36145d5928e 0x103411c85948947 0x75415c423987de 0x5ec12281cd0aca) (w 0xedc3f781590b22 0xa2c0ce86ff0892 0x128c34b8973013e 0xf1c38086c30c66))) (q (q (w 0x22ea251c8cb0826 0xd7a2c8c7191132 0x16443f78159010e 0xdd420585950f2a) (w 0xb3210ac393042a 0x25c422480390cd6 0x1654167852d0f2a 0x103442785510b3e)) (q (w 0x8e410a835b12f2 0x106c27f42158726 0xb36184818308be 0x18e439081e1094d) (w 0x1f6c16642cf8d92 0x1b2a166c40d0b2a 0x20ec1db84a78ebe 0x39c071802b012e)))))) (q (q (w 0x60c18482cd01d6 0x25e4139840c859b 0x67416782cd06b6 0xf1c2518239042a) (w 0x15dc1d784310726 0x856465841306fa 0x8542ac859d0dfd 0x856465819f0826)) (q (w 0x91434a87ef0219 0x167c0ce85650576 0xa2c16a840d03c2 0x1bb431886f70212) (w 0xf1c20982150d82 0x85621888cb0726 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(2,106115153797167),(6,1491103),(11,1581239),(12,864778000075071521),(16,931039717146520359992090361896),(22,1860105407788875790),(27,1080969473349263407),(34,14429085767),(35,37782510941170765541007377),(36,1094503917571096746),(42,53199082463666751791022216),(43,34155733468806181718056982),(73,65289373785582406743564432),(80,117570471193471488694116358),(84,163425615864568328805763072006),(87,214),(93,10671472673),(96,309514329630138465305336471574),(97,32342160285446053338259470),(110,12765583798204147130397),(118,7084261378817700397089),(129,8855139800492855271457),(131,1094497869183246488),(134,15436537953),(139,12550840477),(144,10671595673),(149,29319845686892974311612430),(156,60153936233631115725027925917840916494),(157,563014281495674920),(158,2170381255323172849328379369218082),(160,2398328957001978265617),(163,127008962429102),(165,138554774429874),(168,161630893957126),(173,95668250337424),(174,1094501165839081646),(176,3948013091778682159135),(180,76171182140359338062487722),(183,62871485144761566481203340),(190,1657386792259166225),(191,264949393987766175309473579014),(192,4612122918173140287520),(195,10994736874783114616842),(200,11584825526706189361181),(202,1053944579802652841),(203,87421711761553),(204,8670811988390934077609),(205,2028404386888390116774549011906566),(206,1425454),(207,9298253509369731407931),(208,212523165492200682788326650029407069528578917757329434),(209,126456388051118),(210,1445681871819456526),(211,15100985468),(215,123159664853081),(217,3579082699059637731345),(220,1094503917571195046),(221,1445717609303179296),(223,12987070831177367158816),(224,127005942538286),(236,1080950778497736734),(238,3568289389565677743199059641352937964952633376),(243,13356005721448725102683),(245,2656650938473884237830),(248,1085492868750647441),(254,15033966688),(256,7969898751338826858641),(257,8855301946026721869968),(259,20535738419),(260,8412557571359201657000),(263,12987070831177367224352),(266,73450397984372231138148411),(272,1089973372794183741),(274,106115086688337),(276,11806479192865420779552),(279,711652310518538270),(293,11585361481450796834863),(296,1094495670428688586),(298,14161469606),(299,463043377573595008880301309966),(304,105565532897432),(306,11806208971939372072977),(317,70124486732194071539032209),(323,777456570030584210928213245992),(324,12987070839973862924320),(327,1040455771153162409),(338,9335147005211651268781),(340,869298644146520221),(341,19647258394225192691089440),(342,127008761258150),(343,133606166421679),(344,41875144472763757057525538908229812372),(352,4169401053807041175584),(353,1080990919330308294),(354,4169401058205087686688),(355,4868357728522602319949051026169888),(360,5111746641950376894593562957013039),(361,8265123232005697019962),(363,73450766910246507417059532),(365,1135030266232520905),(369,179225227747334),(379,138554908508349),(380,1657386792527536176),(381,125359158403281),(382,103916131229862),(385,10551947470166701637663),(387,1441220604597805088),(389,37783211944482009621430304),(395,109412398870107955571154991),(396,8043618171433854951451),(397,4169401058754843500576),(398,940940819941187561208723243088),(399,8966180598543021744346),(401,129207784546474),(404,828748653367795848),(405,1058470171877269679),(407,1080983763846643793),(408,103366643826845),(410,1504261105521393734),(421,127006143865007),(422,127558852329543),(425,76169411027718040785748122),(427,96768164479022),(429,1008911880251736097),(431,100616455323807),(432,14430150809),(433,1094503367077224661),(437,133605428519099),(438,56825306493165181198278796),(440,128655075008587),(441,117269494144196338226946082),(442,131951059804241),(443,1094478076094898333),(445,833262149673730190),(451,1139531116342124698),(453,101167351988383),(464,100066161713167),(469,1026944424662892697),(476,128657021952174),(478,122407096840658888262115334),(479,1720409),(482,120410080772283),(484,100065759207481),(488,824254950418817166),(499,136128068075627420567365118791552516448262),(500,1026942225773822109),(503,1008911881862348833),(507,1139536064882999453),(511,1135030266232520860),(512,14429134931),(513,1135028616763613340),(514,8043645193034236928064),(515,623995230898868873924032831688),(516,1139544311555875029),(526,2900067),(527,16242262243),(529,15705358563),(530,16443482301),(531,34156102444244243623182365),(532,1026944424931295389),(533,4543799525417410410631884586696721),(534,104580717454782197068726298),(536,8966203108843704737851),(538,27808651491859996669722653),(541,73450766964272658568806553),(543,1876178),(546,133052987965608),(547,133050571022351),(548,1558304301117038618),(549,37782879758955350080094225),(550,1135035757280059467),(552,1135040711592919139),(553,131957033337000),(555,1080969470195408960),(557,6789158511833712328848),(562,1135040711928242354),(564,123709488152729),(565,864770297587687439),(568,12765709907790813421594),(569,9298140877039728304144),(570,9298140884736309698590),(571,34155733486830477442932768),(572,1823994135250550790),(573,4612122903329397538845),(574,1842008533760032774),(575,101167016427550),(578,37782879876034095910985742),(580,133605831172279),(581,1135039063399415980),(582,1135037413930401964),(583,12281389095),(585,792372905793825371783038238734),(586,1914091971288039472),(587,4612122918173140279328),(588,8707655931444491026493),(589,837769592356200475),(590,66498483964537087903039633),(591,4612122917623384465440),(592,215505889845254),(595,8855301932278463569979),(597,16309305499),(600,76171292811814381907845338),(603,4612122917623384473632),(605,864791194617258017),(606,15771877406),(607,1135040711928217778),(608,138554908508340),(611,166029410197518),(613,1031429878388105249),(615,129361814499863264477052954),(616,133602945179801),(617,6973711525362110013470),(621,65289853400915678606860424),(623,539769061058762446553242501160),(626,9335147005214604370138),(627,9298262518767942295737),(628,11806479192865622130720),(636,1751936541212622854),(637,9298212975316300472413),(638,1769950939722104838),(639,133605831139511),(640,69823436044574608009191568),(641,3416349),(642,10293733599277256081474),(643,15089887040847405711394),(644,32341164021669329054728209),(645,3514655),(646,3547451),(647,120960977617053),(649,3948040130967558660110),(650,8855491084563197567006),(652,3547417),(653,1026919682966642856),(654,122105197422654854925770786),(655,10551803340134145040398),(656,3186983),(657,3383583),(661,711654512695975969),(662,3547423),(663,3219811),(664,601708682971479263127449272524),(665,12550668447),(666,1139544311555645621),(668,3350823),(670,9298167906338033598497),(671,32342123342433154566053902),(672,8855491099955487432747),(673,702640711069343775),(674,3481903),(676,3547439),(677,837756396002205711),(679,3383611),(681,972865490979594376),(683,8634085138376321482785),(684,5132051339615880619121600573923484),(686,237499880914958),(690,3547457),(691,14942313105852063088706),(692,8855301930079440609313),(693,3394610781114079592462),(694,1558304301049856026),(695,1053945129088696474),(696,15052993570294320398402),(700,1288047087694594065),(701,11806479192865622065184),(702,3481935),(703,864774697848676383),(705,450406147796074568),(706,1094504467595583690),(707,14631313498),(708,37783101309053563839332412),(709,1292591923102179354),(711,3514715),(713,1139539913509396685),(715,8043492070646436339745),(716,702645109115854879),(717,37782879880570133010530333),(720,32342160285446053338234897),(721,12550856870),(722,1135040711928553687),(724,8043645190835213647905),(726,2974017),(727,3416427),(728,711654513232846881),(730,10671595553),(731,1080962878159519856),(732,100067639132328),(733,132503030833198),(734,133605831123122),(736,837753100084912186),(737,37782879880570133010571293),(738,3948044635120968810538),(739,129207985979596),(740,3579082722150455705617),(741,2730433392477196206094),(742,32342160285446053338234894),(743,3449209),(744,8264979067335235330075),(745,1292583126337929242),(746,1589829498441433102),(748,8265123235304366096417),(749,123617277192009961460531234),(751,1040456322922463399),(768,69823878811473873085325469),(770,1884353),(771,1932097572362125344),(776,9298140900131283918875),(779,37783101309053563839152154),(780,240188176272882659873069162527),(781,133605764079831),(787,1094478076094898330),(801,13577366650333239771233),(819,1008925627301560472),(832,133605361270971),(833,123159866687693),(834,7933045760948537917454),(835,133603213525146),(879,133050571432017),(880,34155733468821026131673119),(882,9298212957725321977899),(907,1135006073687965820),(918,1094495120471548102),(919,8264925050529462878257),(921,1504264404458881094),(922,2629919),(923,105565532897453),(925,10551947470165694996502),(926,1292568830941724704),(927,1094503917638443206),(928,1026940026482163865),(929,3383599),(930,29319698112917294823981070),(932,12282380345),(935,16308961463),(936,1094501717138530487),(937,127008090284233),(940,11806425149669892284448),(941,8855419025868775497821),(942,225322920576877649162462814222),(944,792347517355601883927392223264),(945,8670739917045080899614),(946,10551947470165694996494),(948,1008911880251637793),(949,123705729622158),(950,37783101309053012942479389),(951,4169450606599229603872),(952,133605831139541),(954,138554908508345),(957,19647258443765338347929626),(960,133605428519069),(961,1139513522008596634),(963,3514721),(965,1094503917571219669),(967,2951794330158877687822),(968,133603280773274),(970,3383643),(973,3416379),(974,86322065391674),(977,29319845722916825407553568),(978,19647258430254539801411598),(979,127005875388591),(981,14315123807345938333762),(982,133606032556210),(983,16309330098),(986,1062978718233223343),(988,19647258394225192422604814),(989,14698152095),(990,3383631),(993,3416411),(995,1044962120432017583),(996,1134992872366907451),(997,1089973374874558525),(998,8412728729038447386839),(1000,66196252509633430609363084),(1001,16309330130),(1002,12550865079),(1003,3481969),(1004,1135030266030686301),(1005,3383659),(1006,8523422703179806687386),(1007,19647110820272602746191886),(1008,87421711761561),(1011,10738720925),(1012,102816753819802),(1013,19647258443769736931311642),(1014,133603213631654),(1015,127005942538415),(1016,11142315338119445266446),(1018,19647258394225192691040270),(1019,1053944579131490446),(1021,3481963),(1022,32644945066126123295170586),(1023,103915594293390),(1025,1080959577744744497),(1029,1085463728604979342),(1030,7084252354570109820987),(1031,1026942225639637192),(1032,1026944424662982860),(1033,12282282035),(1034,1058448728716075162),(1035,105565532823704),(1037,1026944424931451080),(1038,126456253759655),(1041,1035928531287408799),(1042,1094477526070542490),(1043,1950091627960090650),(1044,1657386792527601705),(1045,133605361385687),(1047,14430126281),(1048,1094500068475199642),(1051,1053963273782313164),(1052,11806479192865420607517),(1053,4169401060405654667278),(1054,13356005721448725102666),(1057,128657559011482),(1058,109412682432649),(1059,134702725243050),(1060,12765709907790410276893),(1061,12765709902292852490266),(1064,1044962122311000233),(1066,1099011914909311159),(1068,1585329197751697440),(1069,1135040711928479954),(1070,3579064711052293357600),(1071,6973711533054597242971),(1073,193520556646432),(1075,10671570977),(1076,87421510336545),(1077,29319845736440270149992480),(1078,14497235126),(1081,76171292811814382176207058),(1085,1094478076094881962),(1088,176476985540622),(1092,7342218522535402225678),(1093,29319845686892974311727121),(1094,436899746356125713),(1095,3579064711052024610830),(1096,1062978719844090060),(1097,869297544366366874),(1098,123709488251033),(1099,134156727582907),(1101,76171292834334579537576138),(1102,1040428282691272873),(1104,12617998506),(1106,34155991687204313848217632),(1107,990895282853224588),(1108,14430126151),(1110,106115288629401),(1111,1504381501306388552),(1112,34156102444244245569650720),(1114,10551947455322220896270),(1118,15436832983),(1119,1094498968963571890),(1121,131953609941073),(1122,14161477815),(1125,16309223639),(1126,11806208973588706598929),(1128,76171182131347188388020378),(1129,14497276083),(1130,86871082655759),(1132,1008885488952279121),(1134,102815075917981),(1135,12987070831177165439005),(1139,864777994169081871),(1140,56826413414915290053197854),(1141,810742502202261534),(1142,864790096045736000),(1143,1135040711928258738),(1144,105565532872871),(1146,1094503917571063974),(1147,1094503917638443174),(1148,8375664084311025746090),(1150,869294795721678993),(1151,95668183187600),(1152,1139539913509134509),(1154,1585329197751664672),(1160,1504261105521393678),(1161,16309338327),(1163,1026944424327389329),(1166,1094503917571219657),(1167,594282251772298576948570202283),(1168,1288055334098952214),(1170,837768498281513018),(1171,37783211921949165929889821),(1178,37783101309056312685330464),(1179,16308953254),(1180,1080990919329906854),(1182,8707921672960638042284),(1183,123706803478673),(1186,9298253512116429856951),(1189,8412728729038313152669),(1190,124806650757288),(1191,133050571563089),(1192,120960977436859),(1193,129205234262191),(1194,123615100178952994213257226),(1195,1094478076094898346),(1196,1026942225505468620),(1199,1040432681274720431),(1200,8523422685585540047020),(1201,106113476067358),(1202,869298644481982494),(1203,1040437628540108969),(1204,127004197077022),(1206,11142315338119512449041),(1207,981870484633411611),(1208,86446239585456102966550542),(1211,1053944579600277547),(1212,711654509138894875),(1213,1008905284121591904),(1215,8966176069101918019757),(1217,11806425149670160719904),(1218,1099011913835569335),(1221,86441553675605619815735313),(1222,122408351372412926619615298),(1227,123315045737123898500644930),(1228,1135040711928275127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf43a081070d2d 0x8541fc83f51196 0x4dc22f4239833e 0x29c29784fd083a) (w 0x112416580070ae6 0x1e543ed8733115e 0x20ec20585950f7a 0x1a7c3508309068a)) (q (w 0xf1c1d782eb020e 0xb0a003c37d0726 0x10bc3e987090712 0x10c446580070e82) (w 0x67c10a83f907ea 0x41c34e40078472 0x29e1be83af123a 0x1d04219831f0e11))) (q (q (w 0xfd44658007014e 0x1e0cf821507f2 0x1bcc0ce87c70d29 0x16a4309824f08ee) (w 0xfdc3a082ff05ea 0x1bc436086ed0dee 0x8541fa83f9000e 0x232c0cf83c70862)) (q (w 0x29e3e3819c800f 0x1e0cf84ef000d 0x166430181010c49 0x186c1ff40ed81da) (w 0x4de18485c8820f 0x1adc0ce85ef0d5e 0xb6c1be83ae833f 0x13c408988cb042b)))) (q (q (q (w 0x6240a64239820e 0xd1c44542738422 0x147403b83bc8587 0x14b415f892101be) (w 0xa4c206859f0aca 0x182c0c085c1049e 0x1a9c323854b0d5e 0xb2e33286b10d52)) (q (w 0x1a52166c4a90719 0x1a32167c6ad0c4e 0x31406680070f22 0x13c410a80870fde) (w 0x1a5a043c8cb020e 0xb562a38787081a 0x5ec0e181df0bd9 0x189c34782d50502))) (q (q (w 0x6741c983c7033e 0x21c0ce88d5059e 0x1c4658215024a 0x13c406280cd01d6) (w 0x2a2043c239020e 0xcdc224801b005e 0x103c2ca87bd0f2a 0x1a3200dc309068e)) (q (w 0x17a2017c007055e 0x196432586410036 0x17b41b882c28037 0x9fa054c6970036) (w 0x2a2062c28104e6 0xbc46e80bf078e 0x1c08384f1010e 0x85610b87a6819b))))) (q (q (q (q (w 0x12ba066c02f019a 0x8e644e827506d2 0x1c5c476818112f5 0xa141e384250472) (w 0x2c43c882a3053e 0xbc27880cd03f2 0x132c4bd40cd820e 0xa8c2128239029a)) (q (w 0x7e40588791053e 0xbc46e80cd0ed2 0xbe08384f1010e 0x1c35682150d29) (w 0x13c40cf402f805e 0x25c2d040cd878e 0x2a40ef821704ae 0x1c0436185f70ca2))) (q (q (w 0x162c2fc419f91aa 0x60211cc1b301be 0x25c3138273850a 0x6e46a801b0472) (w 0x8e636481370be1 0x6c39281370bfd 0x6740cf80a90472 0x33427880bf11ba)) (q (w 0x21c0838007078e 0x96421d401b805e 0x2a626886b3124a 0x8c066c06d019d) (w 0x1a342e680970152 0x152c1658181050a 0x21c1e387e70c8e 0x1adc017819d0036)))) (q (q (q (w 0x13c435786a70d7a 0x15ba00dc007020e 0x8c0c940a98436 0x6041428790826f) (w 0xf434f85cd012e 0x22220cfc3c7033a 0x8e61c6838f06b2 0x237434b819f0c89)) (q (w 0xbc00d84f1010e 0x67e352868f020e 0x32415181930505 0x67c161c21706ee) (w 0x6e00d802f020e 0x1ab434a827306ed 0x1bec36084f10dda 0x41c00383c70036))) (q (q (w 0x3fc2da86468037 0x1a5a0cfc6a70d5e 0x21c46e427389e2 0x67c13984bb020e) (w 0x41c00d800709e2 0x13c400d819f0586 0x6e0038107005e 0x1c35a89990d3a)) (q (w 0x1f8200dc01b0846 0x13cc00d402f815a 0x135c414813a8037 0x1f5c3fd85d703ce) (w 0xecc14a858d0f2a 0x21e23783090b12 0xfc41f9894b05ad 0x175c18e86428277)))))) (q (q (q (q (q (w 0x16cc3ed87870b7e 0x79a139c34508de 0x4ec357827308a2 0x1a9c35c808706b2) (w 0xf1c35986b70d7a 0x16343fd81e68277 0xb0e2098600852b 0x1c3436280870e21)) (q (w 0xb0a043c6a50586 0xf1c04342cb885e 0xfc4165885b06b2 0x21542128376810f) (w 0x4ec27b82cb010e 0x21e00381070036 0x2a209dc0b10f21 0x1ab434a82150f3a))) (q (q (w 0x21e0838007010e 0x9cc41e841b0b49 0x1af435c86af0612 0x4ea054c3c70d6e) (w 0x6c27a80a9053a 0x161c0838087000e 0x266434e401b810e 0x1c00d84230d6a)) (q (w 0x6c25886b48037 0x1d4c35a4087800e 0x1acc083894b0852 0xcaa043c087000e) (w 0x63c13e838d0952 0x234416682828153 0x171c40880a90192 0x63c08383f309e2)))) (q (q (q (w 0xc843da40a98036 0x261434e40c9865a 0x3241fd83790706 0x21c00d80a90962) (w 0x101c4a587528153 0x6c34e8421028e 0x51e27881070152 0x85c0a5894b1195)) (q (w 0x41e0438107028e 0x6c08384b10d39 0x6c25881a2828f 0xde41c189848037) (w 0x41c00d81468297 0x13b400dc0870152 0x2a6003868c810f 0x1b22083c4e50035))) (q (q (w 0x6a0a3c62d0186 0x114435421589d6 0xc241a2839310ba 0x1a7c35083ef058e) (w 0x21c1e386950d2e 0x343224215842a 0xcd402283b284e7 0x21642ca87bd0f2a)) (q (w 0x1562022c309068a 0x85434e801b09da 0x189408285e8842b 0x18ec0848702820b) (w 0x1a5c07f8644858f 0xb36153813a8597 0x2a600d82150152 0x2a210ac3090471))))) (q (q (q (q (w 0x1ae2054c01b09de 0x1abc08484eb008a 0x6c1e3862b09da 0x1c35b86ad0d4e) (w 0xb3e3a9810c808b 0x93c23b80a70d69 0xe9c17f82f50c16 0x13ac0cf86b9059e)) (q (w 0x1141fa83f70d5e 0x1c1e386b30d4e 0x2612022c0a90036 0x6c02284e106d2) (w 0x41c35a40458152 0x572003c007008a 0x21c2ac83fd0192 0x1c022801b0296))) (q (q (w 0xa9c1bb40458152 0x6c0548007008a 0x412003c0a9002e 0x8143f5401b8a86) (w 0x5643f78243048a 0x21e0b68444808b 0x18aa053c1cf0339 0x2a635686b70186)) (q (w 0xb0a061c06701c5 0xe6c2b840c98e2a 0x1cd42744105872e 0x234c12141078eca) (w 0x111c0e2414b8d46 0x1a8c0a781590d12 0x111c1a6833882bb 0x1f5c0be844302ba)))) (q (q (q (w 0x156c2b087430f7a 0x5f62fe81e9129e 0x1e920cfc12306bd 0xac344814f048a) (w 0x1dac49f819f0716 0x1a8c00b86cd0246 0x1d0c0ae835e833f 0xe2c12282b90ab6)) (q (w 0x1a8c00b86cd0e3a 0x14041c6415d833e 0x1c740cf815d082e 0x1c9a0aec6e90d46) (w 0x1b340f4819f89e2 0x67a0e7c6a3002e 0x24fc34482a783c2 0x5c36681cf0bfa))) (q (q (w 0x14cc3e541cf8d46 0x56a161c1230fce 0xb0c38e835f02b2 0x5c36681cf02ba) (w 0x13b4395415b8d46 0xb3e31e82970587 0x73c0ae815b0232 0x46635180170d9a)) (q (w 0x1a8c00b82cf0d99 0x8240af815082b7 0x9041218537102e 0x70c00e814f08f2) (w 0x148c3a180df038a 0xafc0a0855b00ee 0x50607d803103be 0x5b41478199083d))))))) (q (q (q (q (q (q (w 0x1fbc12188170412 0x5040ce815d82b2 0x1b6438a8621049e 0x5c366871d0cde) (w 0x50608c865d0d46 0x57e38e834b0d45 0x77c15e817d033d 0x4a40ad815f0d12)) (q (w 0x17f407d871d0282 0x197435180170d9a 0x142c267415b8232 0x18f43e5809b0af2) (w 0x5c36680fb0252 0x1aec08c865d0d46 0x156c27482c28137 0x46432e80fb0a46))) (q (q (w 0x1b34310824f0d76 0xdea0afc6a3002e 0x90c11582670082 0x1f720bec1590fde) (w 0x1d0c0e2814f04aa 0x37c37c855b012e 0xc40ef898b04ca 0x1c7438a817d0d12)) (q (w 0x1aec08c865d01f6 0x5c3668621049e 0x17f40af86a30dd2 0x17f40ad809b0063) (w 0x17f40a080308137 0x253c44082be8063 0x1c9c122803303d2 0xb8417284f10126)))) (q (q (q (w 0x26c01883a508d2 0x1b3438e85fd01f6 0x197435186e9002e 0x22d437c40318232) (w 0x1064064881b0c7a 0x148c3de8339067a 0x4c408c865d0e2a 0xb9417083a50062)) (q (w 0xce374871d08d2 0x7840ce81590295 0x1c9c1d280170d9a 0x1a8c38e86e909e2) (w 0xafc12288c48127 0xe941c680170d9a 0x26e04986a30dd2 0xe3438e815904a9))) (q (q (w 0x50637486a3074a 0xf404d80330ab5 0x46432e81410d12 0x53c19e878e8067) (w 0x18f406482550832 0x1a2401e803301e2 0xe3417080930282 0x1c7409883a508d2)) (q (w 0x1a8c37480170d9a 0xce01881190cba 0x1a2400b82a70d99 0x24e351871d02b2) (w 0x3dc049803d0fbd 0x188412781190cba 0x53c00b86cd0066 0x1a8c38e81590d12))))) (q (q (q (q (w 0x34403082428127 0x35204dc0df012e 0x13a414286bb0162 0x26c291855b0576) (w 0x204427680250e56 0x1c5409680c90832 0x197407b80310e3a 0xcc310824f0232)) (q (w 0x1a8c37480170d9a 0xe8c3a9409b8126 0x1c5445a86f91036 0x46432e86e90e3a) (w 0x3dc41c82c28193 0x1b3412781190cba 0xb8a098c6a3002e 0xc1419b833b0686))) (q (q (w 0x1be423e83c30aea 0x32404b809900ee 0x1ef406f80e1116a 0x18f4098855b0a46) (w 0x3dc33786d90136 0x46432e80330c42 0x1c9c35180170d9a 0xe7c0a5409989e2)) (q (w 0x1c540158099122e 0x26e04986e90062 0xafc3ac81d506ad 0x245c1cf802d0ab6) (w 0x13c404c8727067a 0x197407b80310e2a 0xcc310824f0232 0x1a8c37480170d9a)))) (q (q (q (w 0x90a019c09b0126 0x7440f684450416 0xcc01e819d07a2 0x197435180930136) (w 0x160a018c0310232 0x2403c403386de 0x1412049c0e1038a 0xcec049802d062a)) (q (w 0x1d0c3de82e1007a 0xafc2ad838f0a46 0x1b64389839d099a 0x1b3407f86e90726) (w 0x1c1432e86a3000a 0xf419c40058062 0x26600b86cc8127 0x1e1c267409b8d46))) (q (q (w 0x1b7c20840c9881a 0x1c7208cc5630f0e 0x181a098c6a30fde 0xafc45285630992) (w 0x1c9c2fe8111069e 0x8ac22281ef03da 0x4c4122824302da 0xc438281cd03aa)) (q (w 0x1a8c38e81590136 0x21e0d480868263 0x35e06b83f70e55 0x19415687cb051a) (w 0x1aec20f826d00c2 0x6240c581ad0356 0x4c40bd809b0e2a 0x1c740ac8243040a)))))) (q (q (q (q (q (w 0x129439341418d46 0x1184208833d068a 0x5d4310841f073a 0x5042228259051e) (w 0x156c2b1854f0f0e 0x8ac04380310e0a 0x1c740ac82410486 0x1a120a0c1310d46)) (q (w 0x1cac2758727068a 0x57435d825509d2 0xc4382871504b2 0x74401586e9056a) (w 0x4c4121822b010e 0x56412082450282 0x52e04d86a30e3a 0x18403282ad01ad))) (q (q (w 0x1aec3e5841f09d2 0x11140c4818b035a 0x50415d82850296 0x914098809b0e2a) (w 0x56412082430456 0x17f206bc6a30e3a 0x3fc088865d007e 0x8ac04381d101ae)) (q (w 0xc438282410486 0x1a8c38e81590136 0x58c0cd403f8262 0x7140e1801d0012) (w 0x14b42a480e101be 0xaf401e80878446 0x19bc36c8713057e 0x159401f86890136)))) (q (q (q (w 0xc438284110b3e 0x1f4177800e81af 0x1e412382bb044e 0x428883730a2e) (w 0x37c005801f09f2 0xf44908093066e 0x1ef406b81df03b6 0x16542b2852d0a32)) (q (w 0x1b6438984110b3e 0x26c01887050cde 0x1caa007c03f0d12 0x26c149807d89d6) (w 0x740a881c681af 0x14842a4803d08f2 0x9ac14086ba81c3 0x38400481c702f6))) (q (q (w 0xa1406b851d06e6 0x19bc36c87130576 0x25c04d81db007a 0x1a2429689210a92) (w 0x265c0c040d7807e 0x1b64389807d01c3 0x141c04d80310e0a 0x75c0ed866f0e26)) (q (w 0x26c15b803f0d12 0xd0404d80d70492 0x35e0188705001e 0x167c20681dd00f9) (w 0x19bc36c871301ae 0xd0401f86890136 0x35e0188705001e 0x16ac12484b90041))))) (q (q (q (q (w 0x1cac4cb898d0a0e 0x19bc36c871309d6 0x76c24880310e0a 0x26c01f868903ae) (w 0x173c3c38021881a 0xd0406b855f0ac6 0x35e0188705001e 0x148c2e785950041)) (q (w 0xf406b80df0a4e 0x3c1a0803f0d12 0x11f2010c0310e0a 0x7140e18009003a) (w 0x148c3a1892101be 0x9342ed401d807a 0xafc15e866f0e26 0x13ac39589970136))) (q (q (w 0xc438286d90e26 0x744cb807c81af 0x1b6438980d70ab6 0xd0401f86890cde) (w 0x840188705001e 0x159404382be801f 0x3c20687a30b3e 0x1b64389803d0042)) (q (w 0x26c01887050cde 0x3e32e803f0d12 0x1c141cc83950009 0x1601f86890062) (w 0xd7437c83cd0429 0x121c24082df0e46 0xe3401887050e2a 0x258411080e0803b)))) (q (q (q (w 0x111410e82530a0e 0x19bc36c87130e2a 0x26c01887050d46 0x129421b82548043) (w 0x197401e86a3003a 0xe3c172838d0d12 0xe4c01f800503aa 0x7600786e90e3a)) (q (w 0x55c227825904f5 0x76c010807c81af 0x188406b839903ae 0x17f40188705073a) (w 0x26c01f868903be 0x1c74007800503aa 0x7403e40058d46 0x21c2c04005800a))) (q (q (w 0x156c04982bf057a 0x1c4c1c7802d05c2 0xe4c04d866f0db2 0xfc344803d0dd2) (w 0x6fc37c401d8cba 0xe34016835d0b2a 0x1a2401e80310e0a 0x1ba41c9865d007e)) (q (w 0x740ef85fd03e2 0xfc344800f067a 0x1f438a80050136 0x18f41ee8926800b) (w 0x133426286210226 0x1ba41c680c3073a 0x1404d80310e0a 0xf02007c07d0726)))))))) (q (q (q (q (q (q (q (w 0x77c3d2814f04aa 0x45431085fd049e 0x3a407187e10056 0xf1c1ee80b90c7a) (w 0xa3424f81810df2 0x1a2404d80310e0a 0x1aec00286a3007e 0x2b40cb401d80fa)) (q (w 0x1c1414b847a8043 0xafa03ec09b0062 0xc4382824f0232 0x77c0178621001e) (w 0x1f431e80210bfa 0x1400e84eb0e56 0x1604d803f0d12 0x26c01882c50e09))) (q (q (w 0xfc34480050e4e 0xc418d8704801f 0x1c9c01f86890136 0xaf2002c00f000a) (w 0x3e2b282bf010e 0x762b285490925 0x197431081210c79 0x1407f810f0212)) (q (w 0x1601887050136 0x172010c2fb0129 0x172018c08d05f6 0x223a01fc0d10106) (w 0x474071407d868a 0x25614a8848810f 0x110204dc3470255 0xf2434740ad82b2)))) (q (q (q (w 0x2942e987648187 0x3861f9849c81af 0x43e1e683091119 0x2282054c2d30151) (w 0x692088c1890536 0x44e0f08759007a 0x1c9a08ac7610d81 0x434381411992ae)) (q (w 0x4860ac84ed023b 0x8242db82310479 0x1ffa095c1530e22 0x156c29180df0056) (w 0x3c411e82451072 0x25c13b80b70cb6 0xa6c36581210e52 0x48609582a30c76))) (q (q (w 0x6ac09088250e4d 0x62408c41218256 0x225c39341198242 0x4642db87d50466) (w 0x1c9a08cc12102a6 0x16da08cc1190fda 0x1b02090c25304b2 0x45635681150b2e)) (q (w 0x4ae37b80a50d71 0x2272098c57f0d85 0xee4421414183ea 0x494100414b817a) (w 0x23c180880e82af 0x3dc098415b8116 0x6600c86150ca2 0x672014c3250051))))) (q (q (q (q (w 0x784367413183a6 0x2364381415d8e52 0x170c319415f86ea 0x1abc37687010e0e) (w 0x239c0a341638fb2 0x7b40ce417d8c92 0x59c3f4814c8317 0x6644a687ac8333)) (q (w 0x59c10b88250356 0x8f412186270462 0xd7441b4199842e 0x177c211419b922e) (w 0xd6a0cfc8bf06ca 0x97416441a5870e 0x3bc2f841a983fe 0x6e00d862d0c92))) (q (q (w 0x65a077c12f0351 0x4b407041978156 0x6a61e9859a81c3 0x4e20d9c0fd0365) (w 0xe944154139814a 0x70e0db848c837f 0x18ca0ddc1bb0eb1 0xd42fd41cf813e)) (q (w 0x1b0c202814683bb 0xac406941478d82 0x1bec0b086bc83bf 0x520f7c65f0e4a) (w 0x56048808f025e 0x24642881711139 0x37a0b8c0a50ad9 0x12ca0f8c9710632)))) (q (q (q (w 0x35a0ffc3690436 0x1bec35e87250612 0x113437d40d78cbe 0x8261bf84c08403) (w 0x1a5434f830908b1 0x37c1f3800e8417 0x14b4490803d00ee 0x83c0c0859f0526)) (q (w 0x1ac430585c1079a 0x3e35686650d52 0x196a10ac7410aa5 0xafc347421d807a) (w 0x82a110c59f0aca 0x1a3c21082bb0b5a 0x1af2105c41b0d3a 0x88e3e4862b052e))) (q (q (w 0x89e092802501a9 0x5e60aa81f502f1 0x10342088341132d 0x68617881a08467) (w 0x23aa0c9c19312ad 0x19720f6c1ed03e6 0x13bc276835b059a 0x3be4b280ee8483)) (q (w 0x4419482590c89 0x34a124c0ef06b6 0x2c403681670042 0x4402d865503a2) (w 0x440a1805503da 0xeac2a9402183da 0xacc058806d01c2 0x3bc00881430caa)))))) (q (q (q (q (q (w 0x72c2d1864480ab 0x92402a80211142 0x1972010c24101d6 0x13d407680558276) (w 0x16c20a1c02100b7 0x840a1865100aa 0x6414e85b080ab 0x54c32241438ca2)) (q (w 0x90c322415389a6 0x54c0e682750397 0x13d4076829f03da 0x51402a41438286) (w 0xb2408b826280ab 0x3ac02d8019002e 0x197202ac14300aa 0x1540f6805b8422))) (q (q (w 0x9f40e481ca82a7 0x1560a1805502a6 0x258a0a1c05b04f9 0x15602a80ed0b62) (w 0x54e164825b11d1 0x54c14c829b11d5 0x195a077c1f701de 0x19120a9c73702b2)) (q (w 0x6240e681530faa 0x3ac02a80ef11d6 0xd64257865c82a7 0x19320e5c3d30b12) (w 0x11fa0fbc419074a 0x54e0a9822d0462 0x9e01480270621 0x4c189881b12a1)))) (q (q (q (w 0xa64a9865500ba 0x9c01483510621 0x66c326402792a6 0xd4432a83551036) (w 0x25c062865c8053 0x196a02ec6550c2e 0xa5c1e9805d09e2 0x3164a9864f0cb2)) (q (w 0x3140cdc4ed0cbd 0x9c1e280ef0c92 0x3bc1ad862502a6 0x82013c0eb00aa) (w 0x172010c055028a 0xbe415c405d87a6 0x17842ee85650fae 0x13741e381f6818b))) (q (q (w 0x197c0778649018a 0x145402e864f0052 0x197c14b865b0cb2 0x50a014c0ef0c92) (w 0x9a40de80290ec6 0x7b40fc81d509da 0x72417e86448053 0x72c05e864e80bb)) (q (w 0x17414186590cbe 0x8dc11682850cb6 0x12f40fc81ed0542 0x18941ad80270052) (w 0x84075805501de 0x134c02d8330804f 0x134c47480270042 0x195a010c0270042))))) (q (q (q (q (w 0xf841ef83a30a62 0x193432a80071036 0x1974003864c804f 0x18aa014c6551036) (w 0x25bc356809d12f2 0x1a3c07d85ec80ab 0x17624d869480b7 0x27632d80f10c75)) (q (w 0x3be0da81ad12ad 0xaec20781a10819 0x140c2ad8595057a 0x50e14585250a46) (w 0x2ea0a9c4210955 0xa6443d40bb8056 0x16e02d86448343 0x6b63c5891d05bd))) (q (q (w 0xafc15d81d50931 0x19540788634836b 0xd8416f41c98d8a 0xd6c00d835506a2) (w 0x72e00b81c901da 0x206c003c0070009 0xe940e584190392 0x5c1ad80eb01da)) (q (w 0x100c17288bc8393 0xe9420c84ed0392 0xd6c07581cb08d2 0x29a0e4c01701da) (w 0x80a053c1d503c2 0x5d449c41d5828a 0x1d441c841ed887a 0x18bc31b81f786d2)))) (q (q (q (w 0x1fa404741f98c52 0x80e033806306a6 0x80c035806f06a5 0x7e60fc863c80df) (w 0x38a0b4c16908cd 0x5a44a9411f823e 0xadc1434169831e 0xfe092803e8407)) (q (w 0x23e2108c22b0f4d 0x7240be422b8362 0x8ac13e417d802e 0x8ae0ac81cd12be) (w 0x5c33a82af0131 0x90604f862c8133 0x13642b084c30929 0x9263c080048487))) (q (q (w 0x90a12ac8cb0009 0x12062c2bd018a 0x940b7424391ea 0x1c0c397842a82df) (w 0x6740af87010bee 0x9961f183c084c7 0x12135c4b30009 0x244c002426d8d0e)) (q (w 0x1e4427182f684eb 0x86c25584ad0b7a 0x1a3c0e480ae84ef 0xe940e584188393) (w 0x3ac3268645004e 0x9c07881f8804f 0x9e0e4835b01da 0x72e2f480f70bc9))))))) (q (q (q (q (q (q (w 0x72c08580fb0c05 0x294146826e81f7 0x72e1b280048217 0x12106c20d0009) (w 0x12b400242138426 0xa3e257800484f7 0x12149c4210009 0x12a4002421b8436)) (q (w 0xa661b48004852b 0x1210bc2170009 0x1dc400242198432 0xa7e43980048537) (w 0x12151c4090009 0x1d3c00242a78e7e 0xace2de80048563 0x1215ac5850009))) (q (q (w 0x1a0400242b78e5a 0xafe44d80048573 0x12161c7910009 0x23bc00242c5912e) (w 0xb3e4a28004859b 0x12169c4bf0009 0x255c00242d59056 0xb6e4bf800485af)) (q (w 0x12171c8310009 0x12400242e58a6a 0xbae23280048093 0x12177c36b0009) (w 0x13fc00242f189a2 0xbee244800485f3 0x1217ec4ab0009 0xd8c002413b8276)))) (q (q (q (w 0x946128800485ff 0x12180c3770009 0x14c400242a5854a 0xc5641280048623) (w 0x1218cc8f70009 0x67c00241998332 0xc6e3d78004833f 0x120c9c1930009)) (q (w 0x7fc002420b8416 0x3be077800483ff 0x120d0c1a10009 0x7dc002415382a6) (w 0x6b60d6800483ef 0x120dfc1bf0009 0x24dc00242af855e 0x6e60dc8004863b))) (q (q (w 0x1213bc2770009 0x129c35c4005804e 0xc7e09287d0804f 0x210a190c3590859) (w 0x8d403a43258396 0x1ac03f83810196 0x86c1618299071a 0x6a431640758a66)) (q (w 0xd640b8407f8d92 0x6a61a2885c8197 0x9ca11ac2d90ccd 0x13bc34742c381f2) (w 0x1a5c07e82728653 0x13b416583288657 0x3cc3224329801a 0x18a427a800d0d2e))))) (q (q (q (q (w 0xb741c2815a865b 0x1a3c07882728663 0x136a196c629065a 0x22a19ac917082a) (w 0x2ac434433781d6 0xcb403683368673 0xaa401880d8866f 0x1a6c12d825d11fa)) (q (w 0xc6042832d01d6 0xc7c12dc00701a1 0xc434782cb0156 0x1a6c1d28741004a) (w 0xcdc042832d01d6 0x216032828e8063 0xc4349425d80ce 0xc407585528063))) (q (q (w 0x245c20c4031865a 0xb8c036825a863f 0x96e19680eb0d36 0x33619680eb0199) (w 0x96e0ad825b0d05 0x97c036808f01a2 0x1a6c0a480cd0552 0x23a066c32d01d6)) (q (w 0xdb4068823104b6 0x1a6c06685b900e2 0x21b2066c32d01d6 0x19c15482c90112) (w 0x33405582cb0d1e 0x134008832d01d6 0x972044c0310096 0xfc1d480d905ee)))) (q (q (q (w 0x22421484190106 0x1a6c027804d0096 0x4c196832901d6 0x8c412f403f8062) (w 0x16420a808e8097 0x19c147404d81d6 0x16e411b822d0113 0x31c025804d0362)) (q (w 0x13d4018803f0022 0x20c18f404b865a 0x136009842900e6 0x9402983ab0831) (w 0x342029c0130852 0x13402980d90096 0xcb4075869b0852 0x392025c0310026))) (q (q (w 0xaa434782cb0156 0xc4008832d01d6 0xcb2026c04b007e 0x212029c03f0672) (w 0x16419382df0706 0x3ac34d88ad03f6 0x5419883ac80b3 0x33c34d806700b2)) (q (w 0x4400380eb065a 0xb2c347804d007e 0xcb41f4804b00a6 0x4601880130d36) (w 0x9401188ad02b5 0xcb4075869b0022 0x12c02982cb0d1e 0x20447e82c88023)))))) (q (q (q (q (q (w 0x5619680eb00e2 0x8c02888ad0591 0x1a3c00a801101b2 0x12c02680530596) (w 0x4619680eb0062 0x442f684f50655 0x54006805a802b 0x13d434740118022)) (q (w 0x1824006864501ee 0x81414740158022 0x5416186968047 0x13a2008c0110c12) (w 0x56008868f0186 0x1a018c0350a7d 0x4fc0c3403f87ca 0x42c13881e7040e))) (q (q (w 0x542ad854f0fb6 0x145c20e807900f6 0x42d3853b0a9a 0xa34348866308f2) (w 0x13c435080a50d1e 0x1d9439d80390076 0x3432280110606 0x5bc40840018d1a)) (q (w 0x6fc0968391082a 0x37c2f6802b05aa 0x72c1e080970af2 0x1914008869b015e) (w 0x434a83e5001a 0x5ec02780a68003 0x7942f68203066a 0x13c420c86a103d2)))) (q (q (q (w 0x4a4057803f074a 0x15ec00a8245049a 0x148c3cd855b09d2 0x1a6434780010a4a) (w 0x13d434680110d36 0xa4c0b44001834e 0x1a7c1498276802b 0x30a025c6a108de)) (q (w 0xa1410582f706c2 0x92413b8299051e 0x12c10d803f0276 0x1a9427a80110d26) (w 0x1a7400084ed09e2 0xfe12086c08003 0x692025c1cf0dd9 0xbf4171404d84ca))) (q (q (w 0xe843fb867080a3 0xc340cf85cb0056 0xb8417a837f05be 0x19141c882d5051e) (w 0x25c17780b900ca 0x4412883c1060a 0x8a029c1cb0d36 0xa44185826f096a)) (q (w 0x18a435280110d1a 0x25c4ac83ed07d6 0x10342cf850d0396 0x4434d87cd0d2e) (w 0xb8c02983c70726 0xeec17140238d36 0x8c15c80530d36 0x2034367402385aa))))) (q (q (q (q (w 0x1a421f40538446 0x88c35340598636 0x49c068405380a6 0x1a3406086a480b7) (w 0x191400886970d2a 0x1ce02c82de80e3 0x204203cc0590e81 0x16414f407b80b2)) (q (w 0x20e02c83e88103 0x245a053c0590299 0x16417140c180b2 0x33602c8310818f) (w 0x10a2067c0591295 0x16428d40e580b2 0x49e02c81ac8217 0x142096c0590429))) (q (q (w 0x1643e6405180b2 0x4fe2ed82ba80b3 0xb944808091014d 0x561498015031e) (w 0xbea048c28b0ef5 0x2e406341498526 0x56e0fa81d0829b 0xb4a0b4c20d05d5)) (q (w 0x5a614981690432 0x1b4436a81f70d21 0x61e145819082df 0x114c16c830f057d) (w 0xa9c0b584f109da 0xc3c024416b8486 0xb9a024c2930646 0xb640c8c0810532)))) (q (q (q (w 0x13b40b582931122 0x69416e8890834b 0x13c415f41a58526 0x118c27682dd034f) (w 0x5aa0d6c049034a 0x5ae0d684ed0322 0x118c27682d9034d 0x1260b58049034a)) (q (w 0xe601c80a301bd 0x56a051c16f12a9 0x2ec0be415b82aa 0xf3c22b84270ad6) (w 0x13ac27686cb0d86 0xec401f862d0612 0x11540c1807f0d9e 0x7aa01fc68f015e))) (q (q (w 0x1d1400582ed003e 0xf4370805700fa 0x37a005c16f068a 0x46435c401f8e7a) (w 0xefc17081a880af 0x3d4324407d8722 0x1fe07d860d0be2 0x2ee055819711fd)) (q (w 0x3dc38384f50d9d 0x49a07ac65f01f2 0x3e614982d50b26 0x3ee03981270ea5) (w 0x247c49e8155014d 0x13ac48f412789d6 0x6a4350416b85b2 0x5d404580eb0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x5ac053844f02ee 0x18417081270632 0xbe413583910426 0x8d41c9829903fe) (w 0x120c15a830504aa 0x3ec02482d90646 0x22e14982a301f2 0xa4c14c829b0101)) (q (w 0x5cc04740818116 0x1b41d281290aa6 0x142c10e851e8117 0x54c2a082710aaa) (w 0x18ec35c865b012e 0x1b2c04e80bd004e 0x23e0ce80b30172 0x1a8204ec0170d41))) (q (q (w 0x19404e808f0f4e 0x31c373408f8e36 0x594143408f811e 0x159428682bd0576) (w 0x3ee3d3810c81f3 0x9c04f8205104d 0x46402b80fb0b3e 0x1d6c0af8043081e)) (q (w 0x46c07487030c76 0x38c08f87e101d6 0x23c37b80870d42 0x4241df80c88087) (w 0x1b2c31d86b90eb6 0x1b9a02bc017004e 0x2ac02b8703112a 0x10c04b8067016e)))) (q (q (q (w 0x1032021c6a1011e 0x9d202bc75b0206 0x1b9c35080bb055e 0x15c20080dc810f) (w 0x18ec37b87030dce 0x674401813c80af 0x93c04082af0e42 0x9a4013866d0e36)) (q (w 0x21c30f80170d96 0x2ae373816f0086 0x1d0c3f881530e41 0x9140a782bb0ab6) (w 0xd7c0ce88230056 0x24fc07180e70716 0x1e1c02b80ab0246 0x9c08084cf0b1e))) (q (q (w 0x10c30f80170d96 0x21c31d809f04d2 0x10e350808f0dee 0x1ae405b80750dcd) (w 0x139c14740438086 0x86414c82550562 0x15e35086e709da 0x4743d3821d0339)) (q (w 0xaec2ad852301be 0x3fc10c823d048a 0x10c32d80170d96 0x1c8203ac0570e06) (w 0x23c37b808102c2 0x196c00b86cb01fe 0x67402b87030086 0x1ae437380fb021a))))) (q (q (q (q (w 0x86402b87030602 0x1b9a021c075050a 0x168c08c881d03ee 0x1d402180270faa) (w 0x1aa013c6a1002e 0x5bc0bf40438532 0x21e0b7847c80eb 0x1eaa047c16f0acd)) (q (w 0x5bc2b840ab82de 0x3760b784fc8193 0x282073c16f0279 0x5bc08240a182de) (w 0x3ee0b7823281d3 0xc52080c16f0285 0x2f406341038162 0x3fc017865a820b))) (q (q (w 0x1c0c36582c70ad2 0x1d6c2e6865a805f 0x2c405b8721043a 0x664040819d012e) (w 0x1bdc350871b0232 0x15c0178703020a 0x36c02a402f813a 0x2760e583c080ab)) (q (w 0xb541d280b30a79 0x31e07a8623018e 0x36402d82f70109 0x1b3c012800700da) (w 0x14f407e80ff0bfe 0xe3403983a50e0e 0x197c0758299105e 0x31c07a862306c2)))) (q (q (q (w 0xd640e580d680b7 0x80430885ca818f 0x95c04b801e81af 0x144c0cf86fa81eb) (w 0x664058863f0dd6 0x1c7c14987250b46 0x1af401e8217059e 0x1f5207ec6bd0faa)) (q (w 0x13c40ae80f5048a 0x1b3c10b80fd0e0e 0x3d635e803d002e 0x96438b81ab0601) (w 0x188c08187d504a6 0x1b3c06d80f7000a 0xa4c38f40f7802e 0x2dc0cc40fd859e))) (q (q (w 0x3d607a819c820b 0x85c07a81890455 0x41432f82cf0846 0xd2c21140f58d7a) (w 0x1c5c0b385a28213 0x3d408481930462 0x1af407e86bd059e 0x197a07ac2690faa)) (q (w 0x3d607a80f7020a 0x3de35380ff0c8d 0x1fba07ec1790339 0x14740e040ff8422) (w 0x1b0405286a6820b 0xec06e84a08213 0xee01c87650e76 0x21206ec0170021)))))) (q (q (q (q (q (w 0x3dc35740858532 0x74c0b6810a81ef 0x13402d410b83a2 0x3741ad83670166) (w 0x20c009812c809b 0x8b40ef405b87da 0xd9c035805b01a6 0xd6c00c80eb00da)) (q (w 0x2cc26a80dd0ed2 0x13606e835b009a 0xd9c06e889501d9 0x16c1f2850e80b7) (w 0x219a026c04d06ce 0x9aa026c04d0172 0x4402dc35f0872 0x19407582750722))) (q (q (w 0xfc364406580ce 0x3ac03280e280d7 0x3ac003841880cb 0xbcc0fb82e88107) (w 0xa641c840b38022 0x19c24e40b38166 0x1b41b0838d00e6 0x38e02680068173)) (q (w 0x4208cc3a702ad 0x11b43fe819d055e 0x155c18983090666 0x3dc2ec809702a6) (w 0x34406c83a5050a 0x1cc07180250172 0x13406e80eb0232 0x9d41b080b300ca)))) (q (q (q (w 0x21142a9407380da 0xe94045c08b08d2 0x37407580730ed2 0x3c4014407380ca) (w 0xe943a981f90832 0x3ac039835b0392 0x9d4059806501ba 0x2cc02680828053)) (q (w 0xccc0db848a80e7 0x13c445380490626 0x1cc03d80cf004a 0x64076807f09da) (w 0x19405982750052 0x9606e80eb009a 0x86c058806d0085 0x3741ad8019004a))) (q (q (w 0x1bc00980e48053 0x1a40318419011a 0xd841c680c100ce 0x13b401280dd01d6) (w 0x6a009c029074a 0x3ac1d280130116 0xa3a009c02901ba 0x18408b820900c6)) (q (w 0x2c412a807b01c2 0xa407684ed004a 0x19406e801300fe 0x6e00b869e8027) (w 0x672012c1110339 0x540ce40298312 0x10e2e886ec802b 0x116a026c10b0fdd))))) (q (q (q (q (w 0x3fc02640618266 0xac054404d82b2 0x264040804d008a 0x1a92031c1bd00aa) (w 0x18c34b868f0302 0xd6c05787d900a6 0x402031c4eb01b6 0x1c2c31c8701079e)) (q (w 0x15405481470272 0x131c29285af0f36 0xd6c0f885290a8a 0x1960ce808101b6) (w 0xf6c04781050579 0xa2c0c38245043e 0x454080886307ae 0x1ab436086950c62))) (q (q (w 0x131c03286ef0dda 0x1e6c2a2855b0b2a 0x7c429285290a46 0x2bc031819d007a) (w 0x15602a80db06b6 0x202a031c2af00b9 0x1adc2f785cd0056 0x5641e680810366)) (q (w 0x1abc355868d0d7a 0xab404082e680cb 0x1a61498159015a 0x1a9414684b70d2d) (w 0x22a406b406f8d1e 0x91406d8107018e 0x1ee015804c80e7 0x1fbc03480af00e6)))) (q (q (q (w 0x18c032806f0132 0x1e2031c1bd09d6 0x43c11c85ef044e 0xa1404086b70612) (w 0xf340c0800f000e 0x42405286110d56 0x3e01e80970086 0x1ada021c081015d)) (q (w 0x125a032c6af08e2 0x58438086c909f6 0x1f0c02181ef00ca 0x13ac00780df0a4a) (w 0x36c031819d007a 0x4c057400f80aa 0x9c2007c00f00ab 0x24843f880090142))) (q (q (w 0x156c29187430a9e 0x218c05584df060e 0x76c0eb80f90b3e 0x20437a81830fea) (w 0xf64157819d007a 0x1bec146818107aa 0x19a436d869509d6 0x176436086ad0dde)) (q (w 0x13c406d800f0dda 0x29414680448013 0x240958026801f 0xa54184807c804f) (w 0x1fbc3d386b703da 0xb040ce81590102 0x11635786ab068a 0x672031c07b0339))))))) (q (q (q (q (q (q (w 0xd141608065855e 0x1c040b0806480d3 0x114057808100d2 0x24144318032808b) (w 0x148c3e1859502e2 0xe7401d40338a4a 0x1e5406583908077 0x24140d4859505c2)) (q (w 0x18641e580330076 0x198c040869f0612 0x1a4c34683450d32 0x1a12019c0450d2e) (w 0x1e9c01581ed052a 0x6740ac804d0fde 0x1b6c34a832f0582 0x9c00480330dda))) (q (q (w 0xa5444a82668067 0x3fc3d381ed032a 0x1aaa01dc1590fde 0xec375404583ee) (w 0x124004800f09da 0x1b92007c0450066 0xf42bd875d09da 0x156c007819d03c2)) (q (w 0xcc02480270a46 0x18c3b2400f808a 0x3e022800f0606 0xea022c03b0339) (w 0x13b437d403b8092 0xf40c187f5051a 0x1b6c01d819d03c2 0x9c00786ad0dea)))) (q (q (q (w 0x2601980490012 0x18a4276876d0d49 0x1a5434683090002 0xcc02480090d3e) (w 0x10c3644009804e 0x1b0404c8161001f 0x154004868f0d4e 0xcfc1ec840e8013)) (q (w 0xce07480fa804f 0xee01382470a0e 0x13614980510d25 0x218c064839501f5) (w 0x7dc0574051804e 0x24011869300c7 0x8c349400980c6 0xf8402c80cc80c7))) (q (q (w 0x1dd411f405987be 0x27410c8085033e 0x166276805905fe 0x1bfa034c3cf0869) (w 0x2413a406f821a 0x1b8a004c0090dc6 0x10041074073917a 0x148c3e18595076a)) (q (w 0x1b8a03cc3cd0a4a 0xb42ca407b8026 0x1a5c1128070805b 0x1c606d84ef002e) (w 0xc2ca808700a1 0x212c2e680390f2a 0x13bc35283cd00f2 0x1a4c040869f0612))))) (q (q (q (q (w 0x1a5427a869700e2 0x5c331869900ba 0x5c008801700c6 0x9ca001c0170d3a) (w 0x672001c003002e 0x7340ce4039831e 0x1760fa819c80a3 0x672038c1550339)) (q (w 0x1ffc0ce407983e6 0x1fe0de81a280fb 0x4da041c1bd0add 0x20540ce4087837a) (w 0x2360de814a8117 0x672047c1410339 0x202c0ce40218042 0x2760de82628133))) (q (q (w 0x2ea050c15b0339 0x259c0ce40a5837a 0x2ae00b800c8153 0x22056c167014d) (w 0x78c4b640b38006 0xc00486448173 0x3061a282c08177 0x195a005c00b0edd)) (q (w 0x2ec063c0af03ee 0x2ee00680b38166 0x32605d80650219 0x1b1a065c0650175) (w 0x33606480c10006 0x1b02067c39304a9 0x17c40cb803f029a 0x24142cf85490172)))) (q (q (q (w 0x1a9c04086c9019e 0x230c16040b98006 0x2cc06080b8819f 0x14fa05cc0cd0192) (w 0xfc0cb803708d6 0x2ba060c0030d4e 0x33638d80b98172 0x57c01b81dd0a7d)) (q (w 0xc24034863b032e 0x20437b87210a82 0x1ae400186cb029a 0x2cc05c80cd0dce) (w 0x2e637f80378192 0x12c04840c98196 0x60c04e81970c66 0x7840a680810e02))) (q (q (w 0x2e406486dd0e06 0xdc35780030d86 0x16b418b40378166 0x8ea025c1e10af6) (w 0x9140a7854f0496 0x260c07382ab0ab6 0x1b8a048c18303c2 0x48c3dd409d84ea)) (q (w 0x1b04024806a8173 0x122035c1970172 0x2e604e80370292 0xd2401a801d0ab9) (w 0x11200ec1e10bde 0xdc3268645097a 0x11604e80030012 0x32604e80650019)))))) (q (q (q (q (q (w 0x12c0cd4045808a 0x12f402c89690c9e 0x191432d86470c92 0x2404e80370c9a) (w 0x1dea004c0450006 0xa2c34a8977013e 0x78431480230102 0x1a3c34680010d26)) (q (w 0x304364404b8006 0xd240a686c10092 0x1a9c03585f1015e 0x27402280090006) (w 0x16c1c84059806e 0x16e09182190532 0x12435b8309003a 0x12c355814d0d5a))) (q (q (w 0x11405c804a803b 0x2ba035c037013a 0x114004804b00b6 0x9ba02dc037013a) (w 0x1ee42a7814f1026 0x233404f80350ab6 0x18e42fc86f50516 0x24409a82aa806b)) (q (w 0xc2048c18303c2 0xa2c2f386310692 0x2940f080350122 0x1ac02d80af029a) (w 0xdc0258059003a 0x15c0048045013a 0x13ac004c055006e 0x9e0138032803b)))) (q (q (q (w 0x1bca018c1970165 0x1bfc00e871f093e 0xc03986c70d6a 0x2ba00ec00909e2) (w 0x72019c0b3029a 0x1b2201ac0bb00ca 0x26c05783090102 0x1b3c2f8846b079a)) (q (w 0x13ac00186c30d82 0xcc0188009003a 0x11c3554037806a 0x1bac36d85f30dba) (w 0xc241e685c8808b 0x1ab435b86bd0bde 0x13ec2848472808f 0x11c168828d0302))) (q (q (w 0x17dc2258700808f 0x20402386af0e0e 0xc401a8037008a 0xcc004801d09d6) (w 0x1b0401f800e8063 0x6e2007c0030d4e 0xac404082cd11e2 0x2427580030526)) (q (w 0xde0c086bc806b 0x1bec10086e500d1 0x58c01b81810c7e 0x1f64032800f006a) (w 0x13ac019803100a6 0x2400e80030176 0xe02a800909e2 0xc29580f30041))))) (q (q (q (q (w 0x3e15080028013 0xa00ec18d0005 0x86c00140218072 0xce05e80028063) (w 0xa01ac0b50005 0xa740014037816e 0xfe05880028073 0xa022c27d0005)) (q (w 0x9fc00140478502 0x14e14180028097 0xa014c0290005 0x211c001405784f2) (w 0x16e42f800280b3 0xa034c26d0005 0xb3c001406b858a 0x246450800280e7))) (q (q (w 0xa04dc2d70005 0x1fc001409f85b6 0x29609d800280ff 0xa058c3010005) (w 0xc5400140838106 0x22e04580028167 0xa05ac8930005 0x94001408d811a)) (q (w 0x2de0cc8002804b 0xa05cc0ef0005 0xa9400140bb8342 0x5600a8002817b) (w 0xa060c1030005 0xbc00140cb81ea 0xe3c18002805f 0x9ea004c0bf0011)))) (q (q (q (w 0x212435240bf85ee 0x1a54000869f0c52 0xacc05f8044819b 0x1a5402d8934817f) (w 0x2403186a10d4a 0x13d40fc81fd0036 0xa1404584ef016a 0xf3c2e240098096)) (q (w 0x1a5c34f83250d2a 0x9ec1ac841b0d26 0xc27181f9051e 0x24025808b09ee) (w 0x163c066400382f6 0x1a54184845d0b66 0x1a9434f832508de 0xc27686930d42))) (q (q (w 0x14c0bd808b0c8a 0x121434a40038062 0xa3a029c0630013 0x3f202dc2370532) (w 0x70c13084a5009e 0xa3c17b82dd06c2 0x113c02e80410532 0x13cc02d80a70142)) (q (w 0xa4001809d09d6 0xc434980210096 0x1a5428986968007 0x1a2014c6450d3e) (w 0xc601980038006 0x1a5c34f88b10d29 0xe341c8839305c2 0x84001802f00ce)))))))) (q (q (q (q (q (q (w 0x12e349803109da 0x1a9434f80950d29 0x7e420d8645009f 0xbc01980a505fa) (w 0x12c010800300ae 0x15c052404b8d26 0xac014405b8006 0xebc0a280610132)) (q (w 0xdfc10484390eea 0x1ac417838d0722 0x7e417e806700be 0x84001805700b6) (w 0x12c27584f109e6 0x443498031013a 0xa603383908043 0x2a405d8025014d))) (q (q (w 0xa43494025813a 0x8402882fd0872 0x1a82014c003013a 0x9ec007841b009e) (w 0x29c1098059008a 0xfc0fc80790316 0xcc01080290c8a 0x3e04e80150006)) (q (w 0x1c4053807d0121 0x9401481d50262 0x8404e800f0082 0x84c02c8088801f) (w 0x23c01485bb014e 0xc010809d001e 0x18a2001c09d00ca 0xa007c695090a)))) (q (q (q (w 0x1d40e340038192 0x860168288802b 0x75c0ed803b027d 0x962ad8595004e) (w 0x28c0a88185038d 0x52014c0770a72 0x76c1b9852102a2 0x541238228802b)) (q (w 0xa4013859f0aca 0x148c490807703b6 0x943a1803d004a 0x5c08686c2802b) (w 0x1a4c040869c804b 0x194411781ba804f 0x5ec04b80b28053 0xa401e8113003e))) (q (q (w 0xac200fc00303c2 0x1b1c38d801f048a 0x25c05b401f8032 0xae001803d01be) (w 0x13ac02184ed003d 0x204349401f804e 0x9c0b486c6805b 0x53c18e4031803e)) (q (w 0xa1404d817b038e 0x156c15882450576 0xac29485230a8a 0x195a019c003007a) (w 0xc4019803b82d2 0xce00f80270032 0x9143ac802f0dc5 0xac291855b0562))))) (q (q (q (q (w 0x5a4018803b0006 0x9c01984f1003e 0x7c013816900f6 0xe4c15b86c0803f) (w 0x24c208891105c2 0x33c34b40318006 0x1a4c275802f0006 0x83a019c68f0032)) (q (w 0x5434a839d0442 0x198c34c86090046 0x30c34b869f0d4a 0x1a3c00c801f0006) (w 0x5632280af0066 0x4007403389da 0xf434f86a50046 0x5400f80330006))) (q (q (w 0x3e32280110d26 0xf401884eb08ad 0x1654294857d0006 0x1b24057802b0a46) (w 0x3c00f80158d86 0x123c0e240318032 0xce00181e10eb2 0x1b9a01dc4eb005d)) (q (w 0xcc01dc03b09d6 0x148c2a2855b0062 0xc015803d0a52 0x196a018c019001e) (w 0xc3a4802909d6 0x192400c800f0432 0x108c17540298062 0xa410c801f03ee)))) (q (q (q (w 0xd40414031801e 0x237c10781f90db6 0x165401881af0dba 0xc00f802b0a46) (w 0xa406580190432 0x6600780c7001e 0x2fa014c08d0005 0x79c22e841b02f6)) (q (w 0x1b2a018c30908de 0xa4360803109e2 0x86436484ed0196 0xac29285af0032) (w 0x192400f800f0026 0x15142ad80328053 0xac01e85290a46 0x2c431240318006))) (q (q (w 0x314019c285052e 0x196427680cb08de 0xbc01481e10062 0x3c001801309e2) (w 0x1afc009c019003e 0xc427886e6803f 0x3c009801900aa 0x3e009864d003e)) (q (w 0x10c0374013801a 0xdc04140198026 0x864007801f8006 0xa00cc0190026) (w 0x7a014c16900fe 0x6200fc0290432 0x4c007801f09da 0xb2009c4ef001f)))))) (q (q (q (q (q (w 0x3a00cc00f002e 0x1a5200cc0190c0a 0x2c01183930042 0x198c0018345015e) (w 0x402986288017 0x1a84237800b0d2e 0x5c1d086a50d3e 0x13cc00180190026)) (q (w 0x3c00b8645001e 0x5c008800f0156 0x13434e4001801e 0x3e01886c68017) (w 0x4e00081210561 0x10c009800f0cad 0x3e27b8027017a 0x7424081b50049))) (q (q (w 0x94c039894d0172 0x156c158824504b2 0x5a4000802b0a46 0x195c013800f09d6) (w 0x3c01384eb02d2 0x2c024869c801f 0x13b4007400b801e 0x6dc0da86c6801f)) (q (w 0x253405c801d013e 0x91412c825300e6 0xac291855b0562 0x5a432b81690002) (w 0x44005c00b001e 0x8f417880ac801f 0x864060801d063a 0x2c002800f0002)))) (q (q (q (w 0x1a5c06786a0800b 0x2e27580030d1e 0x25c092806d01a5 0xe8408785cd0bda) (w 0x1c1e680010006 0xa5c31486930d2a 0x1a541e68181050a 0x1a3c34b869f0d4a)) (q (w 0x1914002800b00c6 0x54018803a8017 0xc72007c0050016 0x212009c219033e) (w 0x8f405b83610eea 0x3c05782190002 0x4c326400f8016 0x196c0ec82c0802b))) (q (q (w 0x60200cc00309d6 0x6406584750066 0x3c3248651002a 0x2e02a80050016) (w 0x1a4c00083a504a9 0xc4373400f8016 0xc8200ac00f0d7e 0x2dc1c68031012e)) (q (w 0x541d28013005e 0x401585250f86 0x15400780050016 0x1ca002c00b09e2) (w 0x13b41c7831d0872 0x86400083a5047a 0x14005800f0c9a 0x34002c0050cae))))) (q (q (q (w 0x2c01b80b68017 0x2e2778005800a 0x36002801700c5 0x3e0028017004d) (w 0x5c01e80090d49 0x3c002801b0006 0x19140fc800d0016 0x352004c005002e)) (q (w 0x4bc0018047010e 0xfc00280390002 0x340078693000e 0x440048005002e) (w 0xa22000c005002e 0x7f435286950baa 0x2c00b80af005e 0x14007801b001a))) (w 0x40af800311aa 0x1406e800509e6 0x3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835166),(2,192),(85,1581215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (w 0x13d400080ab0009 0xa 0x0 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h60 h73 h75 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1227,Z2379,Z3918⟩,⟨Z605,(R (R Z1497 u95 95) u125 125),Z2783,Z4027⟩,⟨Z789,(R u98 Z1840 98),Z3323,Z4136⟩,⟨Z1032,(R u98 Z2158 98),Z3688,Z1032⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),Z2525,(R Z3937 u57 57)⟩,⟨Z632,Z1533,(R u128 Z2900 128),(R Z4046 u27 27)⟩,⟨Z811,(R u98 Z1936 98),Z3458,Z4158⟩,⟨(R u18 Z1088 18),Z2253,Z3765,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3961⟩,⟨Z694,(R u128 Z1645 128),(R Z3017 u124 124),Z4069⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2016 39),Z3538,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3827,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1443 u124 124),Z2733,Z3981⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R u128 Z3215 128),(R Z4117 u43 43)⟩,⟨(R u18 Z971 18),(R u73 Z2094 73),Z3617,(R u18 Z971 18)⟩,⟨Z1191,Z2357,Z3879,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,Z2448,(R Z3923 u27 27)⟩,⟨Z611,Z1502,Z2800,(R Z4031 u57 57)⟩,⟨Z793,(R u39 Z1866 39),Z3335,(R Z4142 u51 51)⟩,⟨Z1051,Z2198,Z3733,Z1051⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1308 18),(R u34 (R u18 Z2557 18) 34),(R Z3944 u27 27)⟩,⟨(R Z639 u9 9),Z1538,Z2958,Z4051⟩,⟨Z816,(R u98 Z1943 98),Z3464,Z4164⟩,⟨(R u82 Z1103 82),Z2262,Z3774,(R u82 Z1103 82)⟩⟩,⟨⟨Z356,(R u60 Z1407 60),Z2666,Z3966⟩,⟨Z707,(R Z1653 u95 95),(R u60 (R u59 Z3079 59) 60),Z4074⟩,⟨(R u82 Z910 82),(R u39 Z2021 39),Z3543,(R u82 Z910 82)⟩,⟨Z1156,Z2330,Z3832,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1447,(R (R Z2750 u119 119) u125 125),Z3997⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z1795 u67 67) u97 97) u103 103),(R Z3228 u125 125),(R (R Z4121 u43 43) u57 57)⟩,⟨(R u82 Z999 82),(R u73 Z2106 73),Z3632,(R u82 Z999 82)⟩,⟨Z1202,Z2362,Z3897,Z1202⟩⟩⟩,⟨⟨⟨Z184,Z1268,(R (R Z2460 u47 47) u64 64),(R Z3929 u43 43)⟩,⟨(R Z615 u75 75),Z1510,Z2859,(R Z4036 u27 27)⟩,⟨Z797,(R (R (R Z1901 u69 69) u97 97) u103 103),Z3351,Z4146⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3741,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨(R u73 Z650 73),Z1548,(R Z2962 u123 123),Z4057⟩,⟨Z821,(R u98 Z1950 98),Z3495,Z821⟩,⟨(R u82 Z1113 82),Z2276,Z3806,(R u82 Z1113 82)⟩⟩,⟨⟨Z391,Z1421,Z2683,Z3972⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R u60 Z3091 60),(R Z4081 u43 43)⟩,⟨(R (R Z941 u27 27) u51 51),Z2052,Z3591,(R (R Z941 u27 27) u51 51)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2335,Z3861,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z497,(R (R Z1471 u31 31) u61 61),Z2757,(R Z4017 u27 27)⟩,⟨Z780,(R u34 Z1810 34),(R u128 (R u127 Z3298 127) 128),Z4126⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3641,(R u82 Z1009 82)⟩,⟨Z1213,Z2368,Z3903,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u73 Z1277 73),(R Z2483 u111 111),Z3933⟩,⟨Z620,Z1527,(R (R Z2880 u55 55) u64 64),(R Z4042 u27 27)⟩,⟨Z807,(R u34 Z1916 34),Z3439,(R Z4153 u51 51)⟩,⟨Z1076,(R u60 Z2240 60),Z3761,Z1076⟩⟩,⟨⟨(R u39 Z315 39),Z1369,Z2636,Z3956⟩,⟨(R u73 Z657 73),(R (R Z1628 u31 31) u64 64),(R u60 Z2978 60),Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3506,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2302 u47 47) u61 61),Z3816,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,Z1428,(R (R Z2721 u55 55) u61 61),Z3976⟩,⟨Z723,(R u98 Z1735 98),(R (R Z3199 u61 61) u64 64),(R Z4097 u57 57)⟩,⟨Z961,Z2064,Z3613,Z961⟩,⟨Z1186,Z2343,Z3874,Z1186⟩⟩,⟨⟨(R (R (R Z536 u9 9) u27 27) u43 43),Z1481,Z2776,(R Z4023 u43 43)⟩,⟨Z784,(R u98 Z1829 98),Z3317,(R Z4130 u57 57)⟩,⟨Z1021,(R u98 Z2148 98),Z3680,Z1021⟩,⟨Z1218,Z2375,Z3913,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1234,Z2380,Z3919⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),Z2787,(R Z4028 u51 51)⟩,⟨Z790,(R u98 Z1841 98),Z3325,Z4137⟩,⟨Z1038,(R u98 Z2160 98),Z3697,Z1038⟩⟩,⟨⟨Z287,(R u18 Z1299 18),(R (R Z2537 u81 81) u97 97),Z3939⟩,⟨Z633,Z1534,(R u128 Z2902 128),(R (R Z4047 u27 27) u57 57)⟩,⟨Z812,(R u98 Z1937 98),Z3460,(R Z4159 u57 57)⟩,⟨(R u18 Z1089 18),Z2254,Z3767,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2647,Z3963⟩,⟨Z695,(R u128 Z1647 128),(R u60 (R u59 Z3073 59) 60),Z4070⟩,⟨(R u82 Z906 82),(R u39 Z2017 39),Z3539,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3829,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1444 u124 124),Z2736,(R Z3983 u27 27)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R Z1770 u43 43) u51 51),(R u128 Z3216 128),(R (R Z4118 u43 43) u51 51)⟩,⟨(R u18 Z972 18),Z2096,Z3618,(R u18 Z972 18)⟩,⟨Z1192,Z2358,Z3881,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u73 Z1264 73),(R (R Z2456 u47 47) u64 64),Z3924⟩,⟨(R Z612 u75 75),Z1503,Z2801,Z4033⟩,⟨Z794,Z1877,Z3337,Z4143⟩,⟨Z1053,(R (R Z2217 u111 111) u123 123),Z3735,Z1053⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨(R u73 Z645 73),Z1540,(R (R Z2959 u123 123) u125 125),(R Z4054 u43 43)⟩,⟨Z817,(R u98 Z1944 98),Z3465,(R Z4166 u57 57)⟩,⟨(R u82 Z1107 82),Z2267,Z3799,(R u82 Z1107 82)⟩⟩,⟨⟨Z380,(R u60 Z1410 60),(R Z2670 u51 51),Z3967⟩,⟨Z709,(R u34 (R u1 Z1663 1) 34),(R u60 (R u59 Z3080 59) 60),Z4075⟩,⟨(R u82 Z914 82),Z2025,Z3553,(R u82 Z914 82)⟩,⟨Z1167,Z2331,Z3854,Z1167⟩⟩,⟨⟨(R (R u73 Z455 73) u75 75),Z1455,(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨Z777,Z1799,(R u128 (R u127 Z3292 127) 128),(R Z4123 u43 43)⟩,⟨(R u82 Z1000 82),(R u73 Z2109 73),Z3633,(R u82 Z1000 82)⟩,⟨Z1210,Z2363,Z3900,Z1210⟩⟩⟩,⟨⟨⟨Z185,(R u73 Z1271 73),(R u128 Z2473 128),Z3930⟩,⟨(R Z616 u75 75),Z1513,Z2871,(R (R Z4039 u27 27) u43 43)⟩,⟨Z804,(R (R (R Z1904 u69 69) u97 97) u103 103),Z3422,(R Z4147 u57 57)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2223,Z3756,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨(R u73 Z651 73),Z1552,(R (R Z2964 u123 123) u125 125),Z4058⟩,⟨Z827,Z1955,Z3496,Z827⟩,⟨(R u82 Z1115 82),(R (R Z2297 u47 47) u61 61),Z3808,(R u82 Z1115 82)⟩⟩,⟨⟨Z392,Z1423,(R Z2699 u124 124),Z3973⟩,⟨Z720,(R u34 Z1719 34),(R (R u60 Z3097 60) u64 64),Z4083⟩,⟨Z948,Z2053,Z3594,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3866,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z498,(R (R Z1473 u31 31) u61 61),Z2762,Z4018⟩,⟨Z781,(R u98 Z1826 98),(R u128 (R u127 Z3299 127) 128),(R Z4127 u51 51)⟩,⟨(R u82 Z1010 82),(R u34 Z2132 34),Z3644,(R u82 Z1010 82)⟩,⟨Z1214,Z2370,(R Z3907 u43 43),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1280 73),Z2488,(R Z3934 u51 51)⟩,⟨Z621,Z1528,(R (R Z2881 u55 55) u64 64),(R Z4043 u27 27)⟩,⟨Z808,(R u34 Z1918 34),Z3445,(R Z4154 u51 51)⟩,⟨(R u18 Z1081 18),Z2241,Z3762,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3957⟩,⟨Z660,(R (R Z1629 u31 31) u64 64),Z2997,(R Z4062 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3524,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,Z2311,Z3817,Z1126⟩⟩,⟨⟨Z404,Z1432,(R (R Z2722 u55 55) u61 61),Z3977⟩,⟨Z724,(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),(R Z4114 u43 43)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2088 u9 9) u43 43) u57 57),Z3614,(R (R Z964 u67 67) u81 81)⟩,⟨Z1187,Z2344,Z3875,Z1187⟩⟩,⟨⟨Z565,Z1490,Z2778,Z4024⟩,⟨Z785,(R u98 Z1836 98),Z3318,Z4132⟩,⟨Z1023,(R u98 Z2151 98),Z3682,Z1023⟩,⟨Z1222,Z2376,Z3914,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1235,Z2435,Z3920⟩,⟨Z607,Z1500,Z2788,Z4029⟩,⟨Z791,Z1852,Z3327,(R Z4138 u57 57)⟩,⟨Z1039,(R u98 Z2161 98),Z3703,Z1039⟩⟩,⟨⟨Z288,(R u18 Z1302 18),(R (R Z2539 u81 81) u97 97),Z3940⟩,⟨Z634,Z1535,(R Z2908 u119 119),(R Z4049 u27 27)⟩,⟨Z814,(R u98 Z1938 98),Z3462,Z4161⟩,⟨(R u18 Z1094 18),Z2256,Z3769,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1394,(R u60 Z2664 60),(R Z3964 u27 27)⟩,⟨Z701,(R u128 Z1650 128),(R u60 (R u59 Z3074 59) 60),Z4072⟩,⟨(R u82 Z907 82),(R u39 Z2019 39),Z3540,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3830,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1445 u124 124),(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨(R (R Z774 u95 95) u111 111),Z1780,(R u128 Z3217 128),(R Z4119 u43 43)⟩,⟨(R u18 Z981 18),Z2102,Z3619,(R u18 Z981 18)⟩,⟨Z1197,Z2359,Z3895,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨(R Z613 u75 75),Z1504,Z2804,(R Z4034 u27 27)⟩,⟨Z795,Z1886,Z3339,Z4144⟩,⟨Z1058,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3738,Z1058⟩⟩,⟨⟨(R u39 Z304 39),(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3946⟩,⟨Z647,Z1545,(R (R Z2960 u123 123) u125 125),Z4055⟩,⟨Z818,(R u98 Z1948 98),Z3467,Z818⟩,⟨(R u82 Z1108 82),(R Z2270 u124 124),Z3801,(R u82 Z1108 82)⟩⟩,⟨⟨Z385,(R u60 Z1412 60),Z2679,(R Z3970 u43 43)⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R u60 (R u59 Z3081 59) 60),(R Z4076 u57 57)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2028,Z3560,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2332,Z3858,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1469 u31 31) u61 61),Z2753,Z4009⟩,⟨Z778,(R u34 Z1802 34),(R u128 (R u127 Z3293 127) 128),Z4124⟩,⟨(R u82 Z1007 82),Z2117,Z3635,(R u82 Z1007 82)⟩,⟨Z1211,Z2364,(R Z3901 u27 27),Z1211⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1273 73),(R u128 Z2478 128),Z3931⟩,⟨Z617,Z1515,Z2872,(R Z4040 u27 27)⟩,⟨Z805,(R u34 Z1906 34),Z3424,(R Z4148 u57 57)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u60 Z2235 60),Z3758,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1331 82),(R u98 (R u82 Z2587 82) 98),Z3954⟩,⟨Z654,Z1606,Z2965,(R Z4059 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3498,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1119 82),(R (R Z2299 u47 47) u61 61),Z3809,(R u82 Z1119 82)⟩⟩,⟨⟨Z400,Z1425,Z2700,Z3974⟩,⟨Z721,(R u34 Z1720 34),Z3177,(R Z4091 u51 51)⟩,⟨Z950,Z2055,Z3595,Z950⟩,⟨Z1182,Z2341,Z3868,Z1182⟩⟩,⟨⟨(R Z511 u66 66),Z1478,Z2767,Z4019⟩,⟨Z782,(R u98 Z1827 98),(R u128 (R u127 Z3300 127) 128),Z4128⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3651,(R u82 Z1011 82)⟩,⟨Z1215,Z2371,Z3908,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1288,(R Z2511 u51 51),Z3935⟩,⟨Z622,Z1529,(R (R Z2883 u55 55) u64 64),(R (R Z4044 u27 27) u51 51)⟩,⟨Z809,(R u34 Z1922 34),Z3452,(R (R Z4155 u51 51) u57 57)⟩,⟨(R u18 Z1083 18),(R u60 Z2242 60),Z3763,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z3958 u57 57)⟩,⟨(R u73 Z663 73),(R (R Z1630 u31 31) u64 64),Z2998,Z4064⟩,⟨(R u18 Z891 18),Z2011,Z3525,(R u18 Z891 18)⟩,⟨Z1129,Z2320,Z3823,Z1129⟩⟩,⟨⟨Z405,Z1437,(R (R Z2724 u55 55) u61 61),(R Z3978 u57 57)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R Z4115 u43 43)⟩,⟨(R (R Z966 u67 67) u81 81),Z2091,Z3615,(R (R Z966 u67 67) u81 81)⟩,⟨Z1189,Z2345,Z3877,Z1189⟩⟩,⟨⟨Z591,(R (R Z1495 u95 95) u125 125),Z2779,Z4025⟩,⟨Z786,(R u98 Z1837 98),Z3319,Z4134⟩,⟨Z1025,(R u98 Z2154 98),Z3684,Z1025⟩,⟨Z1224,Z2377,(R Z3915 u57 57),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z1259 u9 9) u27 27) u57 57),Z2446,Z3922⟩,⟨Z610,Z1501,Z2795,Z4030⟩,⟨Z792,(R u39 Z1854 39),Z3328,Z4140⟩,⟨Z1046,Z2166,Z3706,Z1046⟩⟩,⟨⟨Z289,(R u18 Z1305 18),(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨Z638,Z1536,Z2946,Z4050⟩,⟨Z815,(R u98 Z1942 98),Z3463,(R Z4162 u57 57)⟩,⟨(R u18 Z1095 18),Z2258,Z3773,(R u18 Z1095 18)⟩⟩,⟨⟨Z353,Z1406,(R u60 Z2665 60),Z3965⟩,⟨Z703,(R u128 Z1651 128),(R u60 (R u59 Z3075 59) 60),(R Z4073 u51 51)⟩,⟨(R u82 Z909 82),(R u39 Z2020 39),Z3542,(R u82 Z909 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2329,Z3831,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1446 u124 124),(R (R Z2748 u119 119) u125 125),(R Z3995 u43 43)⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z1794 u67 67) u97 97) u103 103),Z3222,(R Z4120 u43 43)⟩,⟨(R u82 Z998 82),(R u73 Z2103 73),Z3620,(R u82 Z998 82)⟩,⟨Z1200,Z2361,Z3896,Z1200⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u73 Z1267 73),(R (R Z2459 u47 47) u64 64),Z3926⟩,⟨(R Z614 u75 75),Z1507,Z2805,(R Z4035 u27 27)⟩,⟨Z796,(R (R (R Z1900 u69 69) u97 97) u103 103),Z3341,Z4145⟩,⟨Z1064,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3739,Z1064⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),(R Z3950 u43 43)⟩,⟨Z648,Z1546,(R (R Z2961 u123 123) u125 125),Z4056⟩,⟨Z820,(R u98 Z1949 98),Z3488,Z820⟩,⟨(R u82 Z1109 82),(R Z2275 u124 124),Z3803,(R u82 Z1109 82)⟩⟩,⟨⟨Z386,(R u60 Z1413 60),Z2680,Z3971⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R u60 Z3085 60),Z4078⟩,⟨Z917,Z2031,Z3589,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z3860,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z488 73),(R (R Z1470 u31 31) u61 61),Z2755,(R Z4011 u57 57)⟩,⟨Z779,(R u34 Z1803 34),(R u128 (R u127 Z3294 127) 128),Z4125⟩,⟨(R u82 Z1008 82),(R u34 Z2119 34),Z3639,(R u82 Z1008 82)⟩,⟨Z1212,Z2365,Z3902,Z1212⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1274,(R u128 Z2480 128),Z3932⟩,⟨Z618,Z1516,Z2878,(R Z4041 u27 27)⟩,⟨Z806,(R u34 Z1910 34),Z3427,Z4152⟩,⟨(R (R Z1075 u69 69) u81 81),Z2236,Z3759,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z314,(R u82 Z1332 82),Z2630,(R Z3955 u51 51)⟩,⟨(R u73 Z656 73),Z1617,(R u60 Z2977 60),Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3505,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3813,(R u82 Z1120 82)⟩⟩,⟨⟨Z401,Z1426,Z2719,(R Z3975 u51 51)⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4095⟩,⟨Z952,Z2056,Z3596,Z952⟩,⟨Z1184,Z2342,Z3873,Z1184⟩⟩,⟨⟨Z517,Z1479,Z2768,Z4020⟩,⟨Z783,(R u98 Z1828 98),(R u128 (R Z3316 u124 124) 128),Z4129⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),Z3670,(R u82 Z1012 82)⟩,⟨Z1216,Z2374,Z3909,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R (R Z2512 u51 51) u57 57),Z3936⟩,⟨Z628,Z1532,(R (R Z2884 u55 55) u64 64),(R Z4045 u27 27)⟩,⟨Z810,(R u98 Z1932 98),Z3456,(R Z4157 u51 51)⟩,⟨(R u18 Z1087 18),Z2250,Z3764,(R u18 Z1087 18)⟩⟩,⟨⟨Z334,(R (R Z1391 u75 75) u123 123),(R (R Z2645 u119 119) u123 123),Z3960⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),Z3001,(R Z4068 u43 43)⟩,⟨(R u18 Z894 18),(R u39 Z2013 39),Z3536,(R u18 Z894 18)⟩,⟨Z1132,(R (R Z2323 u111 111) u125 125),Z3826,Z1132⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1442 u124 124),(R (R Z2726 u55 55) u61 61),Z3980⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z3214 128),(R Z4116 u43 43)⟩,⟨Z970,Z2093,Z3616,Z970⟩,⟨Z1190,Z2356,Z3878,Z1190⟩⟩,⟨⟨Z604,(R (R Z1496 u95 95) u125 125),Z2782,Z4026⟩,⟨Z787,(R u98 Z1839 98),Z3321,(R Z4135 u51 51)⟩,⟨Z1027,(R u98 Z2157 98),Z3686,Z1027⟩,⟨Z1225,Z2378,Z3917,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
