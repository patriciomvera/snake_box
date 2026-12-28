import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2548191 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92484965266054652776169490) (lf 958565) (lf 9664503824)) (node (lf 6493974569610265067656) (lf 105565801365660) (lf 16443662515) (lf 14362001443)) (node (lf 85837127663781805736280084) (lf 7315496973) (lf 3375385) (lf 131954281152576)) (node (lf 3825541159) (lf 66526963769431) (lf 3539287) (lf 3825541159))) (node (node (lf 4764917767) (lf 1396146674501828630) (lf 108807456308923179341512744) (lf 119856968712216)) (node (lf 12013756563) (lf 106115489988768) (lf 2040051) (lf 102266258800686)) (node (lf 18144022470673) (lf 53331750412361) (lf 3162407) (lf 16107044942)) (node (lf 102816082649227) (lf 51133398212635) (lf 3195235) (lf 102816082649227))) (node (node (lf 2885804043) (lf 106115288719529) (lf 16980517101) (lf 10469769244)) (node (lf 47832447049751) (lf 1630279) (lf 1693419987324829752) (lf 12214362166)) (node (lf 53330676293649) (lf 120410953392339) (lf 3391803) (lf 131956025983066)) (node (lf 3154468903) (lf 53332555816989) (lf 3391859) (lf 3154468903))) (node (node (lf 17043571204103) (lf 103366643761306) (lf 7583965233) (lf 786462)) (node (lf 32437673631771) (lf 15638077641) (lf 3162371) (lf 119859250413626)) (node (lf 1384611) (lf 16443416787) (lf 3260741) (lf 16643981413)) (node (lf 91882494582086001678942224) (lf 139103053717661) (lf 3506557) (lf 91882494582086001678942224)))) (node (node (node (lf 1204363) (lf 133603213631667) (lf 2007269) (lf 133050571571216)) (node (lf 1204243) (lf 1581121) (lf 133605898215603) (lf 786467)) (node (lf 103914386137229) (lf 14832771277) (lf 3375389) (lf 639043)) (node (lf 7046897705) (lf 66526963769429) (lf 3440987) (lf 7046897705))) (node (node (lf 10134610055) (lf 1515577) (lf 136905372803241) (lf 133051108442136)) (node (lf 10182981059645553156114) (lf 614467) (lf 1990887) (lf 117659421818926)) (node (lf 35736342749209) (lf 53331750363153) (lf 3309867) (lf 119861129461846)) (node (lf 837765199679471754) (lf 1558295504352788506) (lf 3228009) (lf 837765199679471754))) (node (node (lf 5033517067) (lf 136902151184553) (lf 1135039063399366860) (lf 133051376877596)) (node (lf 118207768879239) (lf 56630687948871) (lf 2072701) (lf 12214599734)) (node (lf 106113677861009) (lf 981902380739747986) (lf 3522875) (lf 827488)) (node (lf 97318524477583) (lf 68725987057749) (lf 3375481) (lf 97318524477583))) (node (node (lf 43432789794827) (lf 35738222026797) (lf 132506990739632) (lf 16241279006)) (node (lf 50029859659787) (lf 50033081278475) (lf 3293443) (lf 126456320278586)) (node (lf 88859811084653856798556166) (lf 14832803989) (lf 3211591) (lf 131956831289446)) (node (lf 106114751783057) (lf 53332555735073) (lf 85771570872336) (lf 106114751783057)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 7047274535) (lf 10200793112)) (node (lf 1812127763) (lf 1441187618913452064) (lf 66528306159701) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 5436465223) (lf 3440927) (lf 16107044931)) (node (lf 15637749927) (lf 136903762043093) (lf 3318163) (lf 15637749927))) (node (node (lf 13356032135) (lf 35737953558553) (lf 15906660523) (lf 10940022812)) (node (lf 1237015) (lf 11953940565911115726914) (lf 1892535) (lf 15369355310)) (node (lf 53330676293663) (lf 114912656949392) (lf 3162419) (lf 126458199326806)) (node (lf 7315234859) (lf 120960977617050) (lf 3244397) (lf 7315234859))) (node (node (lf 13624270987) (lf 1414163272303001642) (lf 843855) (lf 11677319198)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 1711436585126035516) (lf 131953610063926)) (node (lf 417827) (lf 6241820755) (lf 3440961) (lf 16241279072)) (node (lf 96218677297294) (lf 68725987057693) (lf 3506553) (lf 96218677297294))) (node (node (lf 81605370723237347941498886) (lf 68723570860061) (lf 1990771) (lf 11678277678)) (node (lf 102814874558603) (lf 119860459298954) (lf 3514795) (lf 138550948364346)) (node (lf 127005875314855) (lf 1540279456911474710) (lf 3359055) (lf 133057014022256)) (node (lf 132504104607913) (lf 1585320401323032608) (lf 95667175669776) (lf 132504104607913)))) (node (node (node (lf 1543626759) (lf 1499191) (lf 15638257863) (lf 105563317338136)) (node (lf 14161191059) (lf 106115557105825) (lf 68727597867061) (lf 16644333688)) (node (lf 1288047087694561294) (lf 5302181903) (lf 3195173) (lf 786510)) (node (lf 15637881001) (lf 136903762026649) (lf 3490145) (lf 15637881001))) (node (node (lf 110511187435657) (lf 35737953542169) (lf 15839346858) (lf 105563585773596)) (node (lf 30238650327059) (lf 1745101) (lf 66528305946681) (lf 136351119769646)) (node (lf 53330676293661) (lf 63228026216531) (lf 3424567) (lf 138552827412566)) (node (lf 7315234829) (lf 1810525) (lf 3285391) (lf 7315234829))) (node (node (lf 9887797121271134789642) (lf 103916399583387) (lf 1974385) (lf 548894)) (node (lf 7969822190145161576596) (lf 5436416009) (lf 139104597410012) (lf 105565599039546)) (node (lf 1466531) (lf 6241820693) (lf 3547567) (lf 15436914790)) (node (lf 35737416605713) (lf 121510733455517) (lf 3375485) (lf 35737416605713))) (node (node (lf 1187857) (lf 106115557187741) (lf 1666395641519685682) (lf 12483584058)) (node (lf 120409073868939) (lf 7315529805) (lf 3244303) (lf 119859653066816)) (node (lf 6715398561535624495238) (lf 1777753) (lf 3359063) (lf 138554706460786)) (node (lf 1080961229026295952) (lf 1089997568963535010) (lf 9664315408) (lf 1080961229026295952))))) (node (node (node (node (lf 1138823) (lf 92487031301390908245950482) (lf 1876195) (lf 15369109520)) (node (lf 7674638256168252850316) (lf 138551351550138) (lf 134706483585203) (lf 14362632278)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 3424537) (lf 133053792796736)) (node (lf 7046766631) (lf 53332287348761) (lf 3293529) (lf 7046766631))) (node (node (lf 4765048839) (lf 1396146674501730326) (lf 136905372803303) (lf 10201333784)) (node (lf 14161240211) (lf 106115221553312) (lf 2040039) (lf 105564793733166)) (node (lf 35736342749213) (lf 62128917192783) (lf 3211559) (lf 16241279054)) (node (lf 12550791339) (lf 1558296054712647754) (lf 3309923) (lf 12550791339))) (node (node (lf 5033287691) (lf 106115288719513) (lf 16175177933) (lf 15369207836)) (node (lf 100615582834835) (lf 47834058006599) (lf 16712016089) (lf 12214452278)) (node (lf 88521223381137) (lf 120410819158163) (lf 3440955) (lf 133055537627226)) (node (lf 3154468879) (lf 68725718605909) (lf 3424627) (lf 3154468879))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 132507057856689) (lf 1875998)) (node (lf 50029859676187) (lf 15638143177) (lf 3187075) (lf 12483035194)) (node (lf 15302197410) (lf 14832836821) (lf 3293509) (lf 16644874360)) (node (lf 106114751783081) (lf 139103053652125) (lf 3539325) (lf 106114751783081)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 1892455) (lf 136349106503696)) (node (lf 1543675923) (lf 35738222010417) (lf 1099011914909499570) (lf 1335392)) (node (lf 121508719730837) (lf 15906513101) (lf 3490077) (lf 14362001475)) (node (lf 11879653543) (lf 66526963769417) (lf 3490139) (lf 11879653543))) (node (node (lf 11208351879) (lf 35737953558581) (lf 132506789159081) (lf 136349643374616)) (node (lf 86321931657363) (lf 680003) (lf 1990871) (lf 119858445107246)) (node (lf 53328528793625) (lf 62128917192721) (lf 3326251) (lf 14362083414)) (node (lf 3288703019) (lf 121510733439131) (lf 3309929) (lf 3288703019))) (node (node (lf 11476770955) (lf 136901614182553) (lf 925799) (lf 136349911810076)) (node (lf 118209782161559) (lf 98531217785703672605851654) (lf 1711436585663037532) (lf 12214640694)) (node (lf 88521156264080) (lf 1089988771796639890) (lf 3350935) (lf 1876064)) (node (lf 96768768688294) (lf 53332555767837) (lf 3408249) (lf 96768768688294))) (node (node (lf 25840603750407) (lf 35738222026781) (lf 1085497268139327664) (lf 16643981342)) (node (lf 50031738740763) (lf 12175202411205714526218) (lf 3326211) (lf 131953878499386)) (node (lf 100617059377319) (lf 16443416725) (lf 3342663) (lf 133056342933606)) (node (lf 132504104607919) (lf 53332287299617) (lf 9663922192) (lf 132504104607919)))) (node (node (node (lf 1006706695) (lf 3557187605) (lf 6913024071) (lf 95667712540696)) (node (lf 3422773267) (lf 1441187618913386528) (lf 66528306159669) (lf 16241279011)) (node (lf 17044242358287) (lf 5436465167) (lf 3490079) (lf 16241279043)) (node (lf 12416589993) (lf 119311441764505) (lf 3375457) (lf 12416589993))) (node (node (lf 40133852274697) (lf 66524816023607) (lf 15906463915) (lf 95667980976156)) (node (lf 30238650343447) (lf 1679561) (lf 1761463) (lf 126455514972206)) (node (lf 53328528777241) (lf 1728595) (lf 3309875) (lf 131955757547606)) (node (lf 3288702989) (lf 120960977551514) (lf 3309933) (lf 3288702989))) (node (node (lf 11476885643) (lf 1414163272303001626) (lf 843823) (lf 12214255646)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 139104664527069) (lf 133053121708086)) (node (lf 811043) (lf 5704933397) (lf 3473729) (lf 16643981408)) (node (lf 1450033) (lf 105180088500219139439820828) (lf 3539321) (lf 1450033))) (node (node (lf 96216999387275) (lf 68723839311925) (lf 64329148424243) (lf 12214255651)) (node (lf 120407060603019) (lf 1679437) (lf 3547567) (lf 12885450816)) (node (lf 100617059360903) (lf 1540279456911376406) (lf 3457359) (lf 136355548954736)) (node (lf 132503030800529) (lf 1585320401054597152) (lf 100065222246416) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 31339772796951) (lf 15638257831) (lf 10201096216)) (node (lf 10403111059) (lf 869298094524989600) (lf 139104933028083) (lf 16912449571)) (node (lf 1288046537603203086) (lf 12322785372643846045710) (lf 3227941) (lf 827470)) (node (lf 8560118009301034123400) (lf 136903761928345) (lf 3514795) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 66524816023605) (lf 15168258218) (lf 10469621788)) (node (lf 47830836371475) (lf 1876173) (lf 1693419988130267224) (lf 138550143057966)) (node (lf 35736342700049) (lf 63227757748243) (lf 3506487) (lf 14630518874)) (node (lf 1433647) (lf 53332555817045) (lf 3309935) (lf 1433647))) (node (node (lf 86321394720907) (lf 102816351084699) (lf 7584194609) (lf 639006)) (node (lf 7969822186296669536392) (lf 7047159881) (lf 139104597409980) (lf 12482797626)) (node (lf 1859747) (lf 7852433429) (lf 3178821) (lf 16108003440)) (node (lf 62126769446957) (lf 139103053766861) (lf 3391869) (lf 62126769446957))) (node (node (lf 82209907429036952849072140) (lf 139101174472891) (lf 1666395090623021106) (lf 12886237248)) (node (lf 837755303000948874) (lf 5436448781) (lf 3457297) (lf 12885688384)) (node (lf 8486322021408760414342) (lf 53332287348821) (lf 3408215) (lf 138555109113976)) (node (lf 1466419) (lf 827491) (lf 117657408552976) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 92487031319405306755432466) (lf 1908965) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 138551150198940) (lf 16309313747) (lf 14630469667)) (node (lf 103914386186389) (lf 14832738507) (lf 3490073) (lf 136352327729216)) (node (lf 3825606697) (lf 66526426882121) (lf 3359067) (lf 3825606697))) (node (node (lf 9597689991) (lf 1396146124410372118) (lf 132506789404873) (lf 126454038577176)) (node (lf 14161436819) (lf 869298094524989600) (lf 2040023) (lf 11677491246)) (node (lf 53328528793629) (lf 53331750412305) (lf 3309863) (lf 16643981390)) (node (lf 11745452171) (lf 1558296054712647706) (lf 3342691) (lf 11745452171))) (node (node (lf 2885902347) (lf 101717107875993) (lf 16980484301) (lf 126454307012636)) (node (lf 118207768879251) (lf 43435608825863) (lf 136905641238745) (lf 117659958689846)) (node (lf 106113677893785) (lf 133605361377491) (lf 3473723) (lf 136354072559706)) (node (lf 3154436111) (lf 68725718605901) (lf 3506547) (lf 3154436111))) (node (node (lf 43432789811215) (lf 1548349) (lf 132507057660081) (lf 15435874334)) (node (lf 32437673615379) (lf 1663051) (lf 3195139) (lf 12483076154)) (node (lf 1368103) (lf 16443449557) (lf 3342661) (lf 16912449637)) (node (lf 97318524493969) (lf 995415378645057692) (lf 3383707) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 1089971177395601554) (lf 7047274595) (lf 138548129792016)) (node (lf 1812111379) (lf 35738222010401) (lf 2007157) (lf 15435874339)) (node (lf 121508719730829) (lf 15906611405) (lf 3359007) (lf 786499)) (node (lf 12416524455) (lf 66526963769369) (lf 3539291) (lf 12416524455))) (node (node (lf 13355835527) (lf 66524279136309) (lf 9150634525732254580904) (lf 138548666662936)) (node (lf 117108525703317) (lf 811075) (lf 1990839) (lf 11677728814)) (node (lf 35736342749201) (lf 132505178579089) (lf 3359023) (lf 14362124374)) (node (lf 4094009387) (lf 121510733373595) (lf 3342697) (lf 4094009387))) (node (node (lf 10403045515) (lf 1116994424628641944) (lf 925775) (lf 138548935098396)) (node (lf 963870385950048390) (lf 127007083520135) (lf 1711436585663037500) (lf 15369420854)) (node (lf 319523) (lf 1744981) (lf 3375425) (lf 15435874400)) (node (lf 96768768688270) (lf 68725987057741) (lf 3424633) (lf 96768768688270))) (node (node (lf 43432789794823) (lf 68723839311931) (lf 132506990543024) (lf 16912449566)) (node (lf 102814874558611) (lf 14698520779) (lf 3350935) (lf 133053390143546)) (node (lf 96218610196615) (lf 1761367) (lf 3162443) (lf 136354877866086)) (node (lf 132503030849681) (lf 1585320401323098192) (lf 9663963152) (lf 132503030849681)))) (node (node (node (lf 2617319431) (lf 7852171315) (lf 6912794663) (lf 100065759117336)) (node (lf 5570256915) (lf 1441187618644951072) (lf 68727329415253) (lf 16241680498)) (node (lf 1288047087694594070) (lf 5302214727) (lf 3522847) (lf 14362001486)) (node (lf 15637815465) (lf 136903762043081) (lf 3408225) (lf 15637815465))) (node (node (lf 84122371432583) (lf 66524279136297) (lf 15839543498) (lf 100066027552796)) (node (lf 47830836387863) (lf 1745097) (lf 1117025763931635894) (lf 131953073193006)) (node (lf 35736342732817) (lf 63227757764691) (lf 3359031) (lf 133055269191766)) (node (lf 7315267629) (lf 990912328639266970) (lf 3342701) (lf 7315267629))) (node (node (lf 13624369291) (lf 1414163272302936090) (lf 647215) (lf 12482723870)) (node (lf 6789122479188201341064) (lf 5973352521) (lf 139104664527037) (lf 136351656640566)) (node (lf 1368227) (lf 6241853525) (lf 3506497) (lf 16912449632)) (node (lf 35737416622121) (lf 105181121517887267174711324) (lf 3187075) (lf 35737416622121))) (node (node (lf 96216999387271) (lf 68723839311917) (lf 1666395641519816786) (lf 12215148598)) (node (lf 120409073885339) (lf 5436448843) (lf 3383707) (lf 12885540928)) (node (lf 127005875364007) (lf 1540278906820018198) (lf 3277139) (lf 138554572243056)) (node (lf 132504104607889) (lf 1859683) (lf 105562780467216) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 11437233557518980268054) (lf 1044962122311188646) (lf 10201186328)) (node (lf 12013723795) (lf 106115490054320) (lf 139104933028053) (lf 16912769148)) (node (lf 1318945) (lf 1712209) (lf 3309861) (lf 1876046)) (node (lf 1400875) (lf 1117012018962530504) (lf 3539297) (lf 1400875))) (node (node (lf 1006739467) (lf 66524816023593) (lf 1941613) (lf 117658213859356)) (node (lf 30238650327047) (lf 1876181) (lf 1693419988130267192) (lf 102266795671606)) (node (lf 53328528744465) (lf 63228026183699) (lf 3522871) (lf 14630559834)) (node (lf 26941189316623) (lf 53332555817037) (lf 3482023) (lf 26941189316623))) (node (node (lf 112710479126669) (lf 103366643826858) (lf 7584161873) (lf 14362001438)) (node (lf 7969822190145161560200) (lf 7047028745) (lf 139104597278908) (lf 12482887738)) (node (lf 368675) (lf 14564368595) (lf 3195205) (lf 16241279077)) (node (lf 35737416572945) (lf 121510733389981) (lf 3416479) (lf 35737416572945))) (node (node (lf 114909770817679) (lf 139100906021021) (lf 16443662563) (lf 639011)) (node (lf 981870491076804746) (lf 7315628109) (lf 3178773) (lf 15369502784)) (node (lf 1384489) (lf 66526426882133) (lf 3424599) (lf 1384489)) (node (lf 63225878470707) (lf 860261) (lf 119856431841296) (lf 63225878470707))))) (node (node (node (node (lf 1335431) (lf 102816619585683) (lf 1941733) (lf 131951059927056)) (node (lf 7674638256168252833928) (lf 138551351550108) (lf 16309313715) (lf 14631067738)) (node (lf 121508719763613) (lf 15906480331) (lf 3522841) (lf 138551351017536)) (node (lf 7046832169) (lf 66526426882073) (lf 3391835) (lf 7046832169))) (node (node (lf 11208302727) (lf 828762948696850582) (lf 132506789404841) (lf 131951596797976)) (node (lf 10182981059645284720658) (lf 581699) (lf 2039991) (lf 11677581358)) (node (lf 18144022437905) (lf 62127843434513) (lf 3244331) (lf 16912449614)) (node (lf 12550758539) (lf 1558296054712582170) (lf 3211625) (lf 12550758539))) (node (node (lf 5033385995) (lf 106115288604825) (lf 139104396091597) (lf 131951865233436)) (node (lf 100615582834823) (lf 56630687899719) (lf 1121530463204868280) (lf 119858981978166)) (node (lf 106113677893777) (lf 120410953375891) (lf 3506491) (lf 138553095848026)) (node (lf 11142049619144025096206) (lf 68725718605853) (lf 3252619) (lf 11142049619144025096206))) (node (node (lf 43433863553039) (lf 35738222026805) (lf 132506990739664) (lf 16107044894)) (node (lf 32437673615371) (lf 50033081294923) (lf 3227907) (lf 15369453626)) (node (lf 30239724199943) (lf 16443482325) (lf 3162439) (lf 16913309820)) (node (lf 132503030849705) (lf 53332555800609) (lf 83572547584016) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 1089973376418857106) (lf 7047274567) (lf 85772107743256)) (node (lf 3422724115) (lf 1441187618913452080) (lf 68727597867123) (lf 15436374118)) (node (lf 8117288054694580748428) (lf 5436465227) (lf 3408159) (lf 15435874371)) (node (lf 11342766217) (lf 103972048106303450790821912) (lf 3244381) (lf 11342766217))) (node (node (lf 11208417415) (lf 35737953558569) (lf 15906660555) (lf 10469228572)) (node (lf 116558702747794) (lf 630857) (lf 1892567) (lf 11677769774)) (node (lf 53328528793617) (lf 132505178546321) (lf 3211569) (lf 15369683030)) (node (lf 3020251149) (lf 120960977617098) (lf 3178861) (lf 3020251149))) (node (node (lf 11476787339) (lf 32439015923739) (lf 925743) (lf 1335326)) (node (lf 1253401) (lf 117661167575174) (lf 1711436585662906428) (lf 126456051843126)) (node (lf 352291) (lf 5973385299) (lf 3408193) (lf 16107044960)) (node (lf 96768768655502) (lf 53332555702301) (lf 3449251) (lf 96768768655502))) (node (node (lf 43433863667727) (lf 33539064438813) (lf 132506722107568) (lf 11677319203)) (node (lf 120407060603027) (lf 14698504331) (lf 3449251) (lf 136351925076026)) (node (lf 127005338443943) (lf 1540279456911474758) (lf 3342667) (lf 138553901154406)) (node (lf 106114751733905) (lf 1585320401323098144) (lf 10939924496) (lf 106114751733905)))) (node (node (node (lf 4764803079) (lf 4094107701) (lf 15638257891) (lf 102264782405656)) (node (lf 5570453523) (lf 106115557171361) (lf 68727329415221) (lf 16643981347)) (node (lf 1288047087694594062) (lf 5302214671) (lf 3178789) (lf 14630469710)) (node (lf 12416524425) (lf 119311441666201) (lf 3440993) (lf 12416524425))) (node (node (lf 92919001391241) (lf 66524279136281) (lf 15839543466) (lf 102265050841116)) (node (lf 47832447000599) (lf 1876169) (lf 2039929) (lf 133052584837166)) (node (lf 53328528777233) (lf 63228026200147) (lf 3408183) (lf 136353804124246)) (node (lf 7315365933) (lf 120410617757850) (lf 3211631) (lf 7315365933))) (node (node (lf 13624500363) (lf 1414162721943142426) (lf 1648379043114500142) (lf 12885426206)) (node (lf 7969714099905612644488) (lf 7047094345) (lf 139104127525053) (lf 138550679928886)) (node (lf 1400995) (lf 7852466261) (lf 3522881) (lf 15435874405)) (node (lf 35737416622097) (lf 139103053766869) (lf 3219847) (lf 35737416622097))) (node (node (lf 79174434898054) (lf 68723839311901) (lf 1666395641519816754) (lf 12482723875)) (node (lf 120409073868947) (lf 6241787981) (lf 3178765) (lf 117660629778496)) (node (lf 127005338427527) (lf 14564384967) (lf 3342675) (lf 136355683172466)) (node (lf 864788446912512144) (lf 13060754226330580041762) (lf 9664225296) (lf 864788446912512144)))) (node (node (node (lf 2617434119) (lf 1396146674501828646) (lf 1908841) (lf 117657945423896)) (node (lf 14161207443) (lf 106115490054304) (lf 1117027414004498644) (lf 100067235512366)) (node (lf 18144022470681) (lf 53331750412365) (lf 3326245) (lf 15435874382)) (node (lf 10994466657705893576714) (lf 1794139) (lf 3162467) (lf 10994466657705893576714))) (node (node (lf 1812062219) (lf 66524816023577) (lf 13429734148748914294828) (lf 119857237147676)) (node (lf 47830836371463) (lf 125358554317000) (lf 1693419988130136120) (lf 105565330604086)) (node (lf 53330676293657) (lf 102157552558725185994768402) (lf 3359035) (lf 126458467762266)) (node (lf 3288719375) (lf 68725987057755) (lf 3359091) (lf 3288719375))) (node (node (lf 1171471) (lf 103366643826842) (lf 7584161841) (lf 14630469662)) (node (lf 1269787) (lf 14564335817) (lf 139104060407996) (lf 117660227125306)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 3227973) (lf 16242221170)) (node (lf 62126769446953) (lf 139103053766813) (lf 3441021) (lf 62126769446953))) (node (node (lf 114910844559501) (lf 139101174472861) (lf 16443662547) (lf 1335374)) (node (lf 1286173) (lf 6241755149) (lf 3277077) (lf 126456722931776)) (node (lf 3288670247) (lf 53332287348809) (lf 3490135) (lf 3288670247)) (node (lf 63225610002451) (lf 893029) (lf 9664462864) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df6225844d0e3d 0x1aca3bfc2df057d 0x1ad23c0c769089e 0x1e063c0844b08a6) (w 0x1534286c5e50a19 0x1e1607581148f07 0xa542abc4f30aad 0xa5427885548f0f)) (q (w 0x173c2e647898a26 0x1b8a3c6c5510f17 0x13cc2e9478f81d6 0xafa3c8c515097e) (w 0x17942964397872e 0x1e4e2e785968a5b 0x1e5e1f987958b9a 0x4c41f94799897e))) (q (q (w 0x1e7628685928f37 0x17942e4479f8232 0x13bc2e684be8f43 0x14fe2f2853e8b9b) (w 0x14523d0c7a10a69 0x68c0e8451589e6 0x1e9607581168f47 0x1e9e098812d0bfd)) (q (w 0x1ea60ac820b001d 0x145c298c5d50a61 0x87a101c15f0406 0x9b414747ab8466) (w 0x4ac0598118851f 0x1ebe29f854c8f5b 0x4c4136829104a2 0x1ece22084668f63)))) (q (q (q (w 0xac42c785c70abd 0x1e0c08c43d387a6 0x16e42b047b58526 0x17742ca47b789fe) (w 0x1a0c00747b98bb6 0x195c13f866c8f77 0x16662cd85988f7b 0x1f061f887bf8aaa)) (q (w 0xa8a2b9c5bd0ae5 0x13bc29c47c383e2 0x14e63ce83f089df 0x1f162ed85dd0a9d) (w 0x3cc00747c78526 0x17942c247c981de 0x151a3e5c5930b0b 0x17742a047cd89e2))) (q (q (w 0x162a3e7c50f0a83 0x1f2437047cd8f9a 0x1a1c00747c98cf2 0x3d407680f10d0f) (w 0x1f0414947c98f92 0x1f4e34e800e8fa3 0x3a33dc67b001d 0x19e4007468b8d16)) (q (w 0xac43db80a68cf3 0xac42768564814f 0x91c0b147b78a3e 0xe5e1c983968fab) (w 0x14d23ebc7bf0525 0x1e3425f45358bca 0x1f6e29a854c8fb3 0x15f23eec4f10a75))))) (q (q (q (q (w 0x1f8628887df8b9e 0x17942bc47e386e6 0x14423f2c5c90af3 0x26c06647e789de) (w 0x1fae33a800e8fd3 0x1bdc36282330e6d 0x1fbe1ed82be8fdb 0x1b2436283810da9)) (q (w 0x1fce2bc85928fe3 0x144a2edc5dd0bb5 0x8cc3a944f189e2 0x1f52289c6c90df6) (w 0x1fd613d87670d3a 0x1a763b3869d02c5 0x19d636686750fa9 0x1a0e397868302c5))) (q (q (w 0x9723b3c55b0561 0x136a3fbc15702b2 0x1f543fcc4070812 0x91c34e87f78fee) (w 0x199c226865a8ff7 0x1c0422686f48ffb 0x57c276851e8fff 0x147e0d181ca89db)) (q (w 0xa72400c1a30871 0x17942b8480383d6 0x20162ee85868ae3 0x2be1b4810b015d) (w 0x196a085c7e30231 0x1912403c66508a2 0x1bd2404c6e904d6 0x2036351880b88aa)))) (q (q (q (w 0x3a407c7890231 0x114439848118ce2 0x19fc00748138e2a 0x11a4170842c8cff) (w 0x78c0e7481588da 0x384322481782d6 0x11ba40cc6e90cca 0x1ae240dc2df05c6)) (q (w 0x170a40ec6a90702 0x207e2a185c38b9e 0x12e025804f0101 0xa422f2c5e50b7d) (w 0x177429b48218f8a 0x12ac3b548238b82 0x12a439a4825895e 0x94a412c8250e62))) (q (q (w 0x175427048278f5e 0x20ae20f84bc9053 0x12fa248c491097d 0x123c335482d871a) (w 0x17062ee85c0905f 0x11da418c5e50b91 0x1cda27ac4f50b7e 0x1cc22dfc76d095e)) (q (w 0x16fe2df84a3094a 0x2417c82f0cd9 0x177a270c4e309c2 0x123c23c44e38b9a) (w 0x88c3d084c08b9b 0x20d613282909067 0xa7241bc7af04a9 0x1a8a41cc1f1050a)))))) (q (q (q (q (q (w 0x152241dc69f0466 0x129439244f389e6 0x8dc41645498e2a 0x56c20183f8905b) (w 0x14c02a843a907b 0x11b41708330907f 0x14421d484188d2 0x110421b4843809e)) (q (w 0xc601881ce908b 0x1362423c1a30399 0x8cc32b48498882 0x21360fe847a9097) (w 0x213e25184a107f1 0xebc3f7c3d70fdd 0x214e24684dc90a3 0x94a42ac0f70761))) (q (q (w 0xd841a5485783fa 0x216e120829c90b3 0x119a42ec42508cd 0x17542b6485f887a) (w 0x218624787268adb 0xeda431c27b09b9 0x6542164345868a 0x12fa216c46708da)) (q (w 0x20a42ad4865870e 0x3a2adc2b10002 0x64c126416182c2 0x98a414c2a1053e) (w 0x1edc0af42098412 0x219e1b284d88f6f 0xfca3ebc7d707dd 0x6e43db48698656)))) (q (q (q (w 0x8ec11e835b0602 0x40408184cf09a2 0x153428485d90522 0xc0605a81148373) (w 0x45a284c5dd0a1d 0x9b409682530f9e 0x12ac25783f88bbb 0xb9c174855a87f3)) (q (w 0x9dc07181b885cf 0x1f9c08c41b98246 0x9dc14842e98442 0x120e241849e90d7) (w 0x11a23ecc7d90521 0x1fcc1f9486d83e2 0x51414f486f86e6 0x1426284858690e3))) (q (q (w 0x161e07583a70f0a 0x45c439c79d07e5 0x45243ac065064a 0xe0c3f1487781c2) (w 0xe9a43cc301016a 0x1f2c1f7487b877e 0x166c2e247cb874a 0x15ba2e2c58b08ea)) (q (w 0x417584eb0a96 0x111622284348adf 0x1aca43ec44d0d69 0x2206353887f88a2) (w 0x1a823eec7dd0afd 0x1f9c110488384be 0x1aea442c1150fcf 0x1e4c1f748878882))))) (q (q (q (q (w 0x1f8408c457d8afa 0x452444c3710f27 0x1f8c08a488b90e6 0x69c10447e38182) (w 0x223e19083f2911b 0xac2448c27d0c65 0x36430945658aca 0x32e06586129127)) (q (w 0xfc23e2c7c509a1 0x166c2bf4895863a 0x1f563ea82a28aff 0x225e2ce855710d5) (w 0x1a8a29ec5590a79 0x225c1f7489984da 0x22062548880912f 0x226e1f8879d022d))) (q (q (w 0x1f5244ec0c10229 0x1a8c2f8861303ea 0x474098812f0256 0xdc2338c6b10ce2) (w 0x1a9a3eac5970fbe 0xac244fc6b5089a 0x12a43c0455f8abe 0x228e07583a69143)) (q (w 0x1a822b1c5630561 0x224607580e31122 0x4bc35181f50be1 0x166c2c548a58262) (w 0x229e07c83b68b17 0x882454c0b50ca1 0x15c17848ab8182 0x32a456c437086a)))) (q (q (q (w 0x32e351883b047e 0x1aea457c78d0521 0xee41df88b189b2 0x22d6132829c9167) (w 0x119a45bc41f0975 0x19408b48b98846 0x83e0ac820e9177 0x127a0bcc15502f1)) (q (w 0x564106449f8812 0x6a60ab81a8841b 0x11220bdc15502f5 0x56c4274449880e) (w 0x10262048482909f 0x67a1fcc15b07f1 0xff4210419f829e 0xbae15482ea8843))) (q (q (w 0x802102c1510409 0xffc21f420182a2 0xcfe155833e887f 0xb2a0b4c14d02d1) (w 0x54c1fb42cb854e 0x90e121867482a7 0x80a1fbc7f50ff5 0xaa42b7420382a2)) (q (w 0xb9e15482e68907 0x2274c4e90001 0x139400044eb89d6 0x6273800089cb) (w 0x57a273c51702bd 0x146c0af45178a32 0x57e28e815e8a33 0xac228dc55d0561))))))) (q (q (q (q (q (q (w 0x16dc22b42b18ac2 0x115e2dd84568a3b 0x13ea281c5cf0a05 0x166c28244fb8b7a) (w 0x142e2cd850a8a0b 0x167a283c5590a0d 0x17542b345598baa 0x14862ea85208abb)) (q (w 0x13922b0c5d70b41 0x175c28b44e58bae 0x146e2eb851a8a2f 0x22b3c5c70b51) (w 0x171c28c40018b8e 0x157e2e3855e8a33 0x160a158c5b90561 0x1644274456f8b22))) (q (q (w 0x158e2c8856289d3 0x13aa295c54b0a55 0x55400744eb8a96 0x56e0ad800e82ab) (w 0x3a0abc157001d 0x193c007415982b2 0x160e347800e8a97 0x3a2c8c695001d)) (q (w 0x18c4007459b8d22 0x168634c800e8b3f 0x58a007c5ef001d 0x2c0b14007800e) (w 0x3600681628017 0x54e1fd82ad02a5 0x1fda0b1c3610811 0x4bc43a43fb84f6)))) (q (q (q (w 0x16a609588788813 0xdf61c2837d0ac5 0x5621c2c54104a5 0x45a2dbc00b000e) (w 0x13a429945b98a12 0x12fc3f283708b77 0xe161c2850e8b7b 0x13aa2e3c1170ca1)) (q (w 0x173e08c80bf0176 0xa4a2eac27509d9 0x1e3426045d783a6 0x74c20f85ef852a) (w 0x2042318c46d08ce 0x193e005800d000e 0x22d233ac27b09bd 0x3d4350468f8452))) (q (q (w 0x21ac148863304da 0xe9c19e82e68d23 0x2dc2de42e7874a 0x9dc3e384ce8b7b) (w 0x224a34ac48f078e 0x1a8c11480cb047e 0x1a6601581548197 0x22222dec2370b79)) (q (w 0x1e361c380b5024e 0x16ca3e3c4411159 0x10823fac43f0ac6 0x11d23fbc5170b4e) (w 0x1332209c36f0826 0x37c1d847fb8bb6 0x21ae24e84d89023 0x21d6246848f1161))))) (q (q (q (q (w 0x13622e2c5c50745 0x22443284879893e 0x22c618284349127 0x193a440c8810d6d) (w 0x22d6213864f8d62 0x7cc19848bd88ce 0x22fe213846908ce 0xae432784510d66)) (q (w 0x110423883b910f2 0xc441f648c18d4e 0x1f7c2ca836f1187 0xdba462c589100a) (w 0xc3c18a83ed0fe6 0x2304462c8c50746 0x1ab43548339113e 0x22fc32748c18d4e))) (q (q (w 0x110443c88bf8572 0x113435a84510d66 0x231e23886a70772 0x1942464c1890841) (w 0x232e23688a5914a 0x17c4466c1f30c9d 0x233e18e832508da 0x1ad4402859507da)) (q (w 0x224c26d48d1889a 0x179423a8893891a 0x10d41f683f50b26 0xe8c1d282e5061e) (w 0x2356436864e91a7 0x212443c836b0196 0x32a46bc4410d72 0xafc198836903ea)))) (q (q (q (w 0x11a423388d70612 0x1ac425d84bf083e 0x224c1b4c4410d72 0x110423885970f16) (w 0xfbc18e88ca9127 0x4e42e348cb87da 0x9f413d86330d46 0x136c0ce82570d42)) (q (w 0xc5c24684730872 0x1e2c1d3836905ca 0x165c449851509e6 0x234446988cb0b3a) (w 0x231c22686b50882 0x1aec35386ad1182 0xce4462436988e2 0x1aac1b488808b8f))) (q (q (w 0x32c14886a286d3 0x137c1b5826504fe 0xee435c88b310f2 0x12f2449c3c10c66) (w 0x32c3c5817d0842 0xdac13f85510c9e 0x21e443a84df1126 0x113435a84411092)) (q (w 0x146c31985a708a2 0xee41de83e70782 0xe2c40e86a50d5e 0x32e35c84710712) (w 0xf861f083e3057d 0x1a8c13f83e389be 0x1ac409281310c66 0x233c1f843e78ca2)))))) (q (q (q (q (q (w 0xa8c123864e90eb 0x22ce22083e69127 0x38c44883e30c65 0xc5c08b43e38d62) (w 0x11041f183a71183 0x167428a844d0d6a 0xf8e32885930b0a 0x1ad422088b310ea)) (q (w 0x1aac35380cb089a 0x1aec35683691102 0xda61b188668197 0xafc43c83091179) (w 0x221c22886b306d2 0x220435d86b108e2 0x32e065889f0d4e 0x9fc433c49f09b5))) (q (q (w 0xf9432881310d46 0x110415982b510f2 0x10fa43ac6bb0196 0x10fe26584cf036e) (w 0xb9e08b801905cd 0x217a443c4af0859 0x227e25d84cb083e 0x194445d889110cd)) (q (w 0x119c28a832f0be2 0xfc415a84250b3a 0x11041cf88750196 0x41c43348758d76) (w 0xacc15a887907ca 0x21d408e83f107c6 0x11443598471073e 0xe9a1f1c6bb0882)))) (q (q (q (w 0x18cc32880e30b72 0x17c421280cb0286 0xc3c189832508ce 0x11041f1831d07d6) (w 0x113435a839f0d76 0xe3430984510d66 0x19c432840cb8d72 0x3ac173878487c7)) (q (w 0x16e6460887a85cf 0x22b42d182f30ac5 0x7ec23b83f502a6 0x1a842dc80df04be) (w 0x10f4132865105ce 0x17942ed84cb099e 0x164c2ca85150b0a 0x1abc1f183f10b3a))) (q (q (w 0x11441cf866f0d4a 0x12cc34f42e7891e 0x46407484eb017a 0x10fc2f18515022e) (w 0x54c2e2833d0ca2 0x158c2b285b10b46 0xc3c189831f0abe 0x19bc35286af07d6)) (q (w 0x32c24782e708a2 0xe241c5844d0d6a 0x1aca065c6b9103a 0xa82173c451095e) (w 0x18cc13f82f383ea 0x4f409986a30be2 0x1aa21f5c11d027e 0x32e06585c705ce))))) (q (q (q (q (w 0x16d421082af087d 0x62410b84ed0b5a 0x133c25d84bf036e 0x165c2ed878b0996) (w 0x22fa0c4c3ed0b2a 0x1acc2208879056a 0xee41df86bb08a2 0x11c422686b50196)) (q (w 0x11b417084688197 0x32e0658880836f 0x21fa170c1f508dd 0x22a430943f58952) (w 0x233419845b590e2 0xad415c846708d2 0x123425d841f10f2 0x224a2dcc6b909b2))) (q (q (w 0x4dc35185f103ea 0xfac309811d0272 0xa9645282a48b8b 0xf5446785c507e5) (w 0x1a94357855f0b1e 0x65c32743d58d76 0xdcc05880d701b2 0x4741f586130586)) (q (w 0xfca058c32107e6 0x2c41ea82f707ce 0x17242e885790b32 0x16e41b2836b056a) (w 0x1aec22084d910f2 0x2c640e86a90772 0x65e25d88c9097d 0x9b414a821b0401)))) (q (q (q (w 0x8440e981f50d46 0x16d444c820086d7 0x84413282290436 0x9b434888828437) (w 0x51c15043d584ca 0x7ec10d83d50d46 0xdcc19d836b04ca 0xc941f485f106de)) (q (w 0x86e1e886330622 0x86c1eac3e307e5 0x176c2cc8477099a 0x17442ab85790bca) (w 0x65c2e985c90b96 0x169c2d1853302a6 0x1a94357851b0ac6 0x10f424783cd08b2))) (q (q (w 0x16d4258883a8437 0x12fc132822907cf 0x165c2ed878b099a 0x207435486b90b2a) (w 0xdcc40e83d5087a 0x1a8a1f5c81d0d52 0x474114828d054a 0x13341f984bf04ca)) (q (w 0x15e42ed85970b92 0xb0c1f5857b0fbe 0x1aa421e821b0642 0x1ae435b848f103a) (w 0x12a405883d10c66 0x32c22886b30d56 0xa4c1b584768437 0x174c2e485570bca)))))))) (q (q (q (q (q (q (q (w 0x7d425d81530d46 0x74c19d85a30a66 0xdcc2b185f1083e 0xfa4233846d06de) (w 0xc741888321064a 0x123c1e686a50d5e 0x17442cc83d4851b 0x1abc28d85a7032e)) (q (w 0xa9624784590d4a 0x8a4354826507cd 0x1ae4247881d097e 0xf5646a86a286d7) (w 0x11a40e9836b0526 0x155c3c584bb083e 0x20741f9859d0b2e 0xdcc1f186b9091e))) (q (q (w 0x1aa414682a50586 0x1ae435b83cd103a 0x12a405883d10c66 0x86c06584510d66) (w 0x146c2d38196851b 0xc7445283f2854b 0x12ec20f846708d2 0x1f7c2bc85970b92)) (q (w 0x2c4247821b051a 0x207435c84a90d6e 0x2c606584510d66 0x1aec22084a910f1) (w 0x1acc058834d0792 0x2c643e83b908a2 0x11dc23a8097067d 0x110c17684348437)))) (q (q (q (w 0x2c617380b0851b 0x51c161c1f50545 0x172c2ed843e869b 0x123c2af82a50b62) (w 0x65c2b385b086d7 0x15e42ed85c9087e 0xdac19a836f0af6 0x11441888321063e)) (q (w 0x11442478189091e 0xc7445a87b28313 0x16e42e8859907da 0x1acc0c486bb0882) (w 0x19bc35286af08a2 0x1aa423886b50d72 0xf521b5c0b1089a 0x219c0e982650fae))) (q (q (w 0x1ecc19785f1026e 0xf7c21281b70c66 0x1aec22083d70fde 0x1ac422881890d66) (w 0x1ae433786a50d5e 0x1ad435480cb0d56 0xdac23880b1089a 0x2c41fa86b68163)) (q (w 0x1ee41f740b185ce 0x10fa0c4c4cf0197 0x20721b5c5630b66 0x66a058c0b105ce) (w 0xbbc1da419b806e 0x14940b442e781f2 0xf5e13d826087ab 0x10da1f1c7d507dd))))) (q (q (q (q (w 0x83413143e788fa 0xfae29c811487d3 0xfd616f82e30f65 0x14ce0d380f104c1) (w 0x14e61d980a30695 0x227a0dcc3c70371 0x1ab21e3c5db0f16 0xf6415f40b18162)) (q (w 0x149c0cf43dd87ba 0x1ee426845198a32 0xf4413883f10a4f 0xcec05d83748abf) (w 0xe541c882be8177 0x2c625180b08723 0xe661cd8399057d 0xe6e19988111139))) (q (q (w 0x1dfa058c0b110fd 0xeba2b3c3630612 0x9b414845398a72 0x16c613682928b1f) (w 0x832222c2ed0889 0x16ce12e82610142 0x16d609580b510dd 0x133a2dcc26d0fad)) (q (w 0x2cc08a45c59042 0x132c18e885e8be3 0xefc2c985d907da 0x15ac15782ca8c27) (w 0x11c04884eb0906 0xdbc1d183a50042 0x5fc3db404786e2 0x78428b852e855f)))) (q (q (q (w 0x1d9c2b682ea83c3 0x1fbc43582be85d7 0x15ae24684c68a5f 0xdc41b780210595) (w 0x11e19c80468043 0x165a2b6c8b70c25 0xfbc1e3c595078e 0xfd41b4839c8c27)) (q (w 0x17242b646338882 0x15e42f284128adb 0x104e19c848f0ada 0x19be260845f0529) (w 0xfba338c48f099d 0x146c2b446918f2a 0x1a8615a83e48ad3 0x76e0ed81df09d9))) (q (q (w 0xafa351c0c10231 0xda622083f506d2 0xe721fac7870b39 0x1e121cec2b30572) (w 0x109c43646af8182 0x1ace10582628d63 0x164c2bc8585008d 0xe041f946b587de)) (q (w 0xae422388788d73 0x5e60c58178888f 0xdba35dc33906e1 0x123c3ec477f8672) (w 0x2d419c88888f0f 0x2c605886a68f6f 0xfba3eac0b305d1 0xf440c448118a4e)))))) (q (q (q (q (q (w 0x207606584ca8313 0x16e2271c4e3099d 0xfd41f945b9877e 0x2086098865287eb) (w 0x1f5a41dc3d1112d 0x98a42fc27707a2 0x6740e648678346 0x1f163e285b090d7)) (q (w 0x21b603981a50399 0x1b0a43ac4550d3d 0x39c275487b88aa 0x9cc148487d81ca) (w 0x8e4148487f8476 0x1144361423984ce 0x2c3f548818d9e 0x10da441c6cd001a))) (q (q (w 0x18d2232c1cd08ca 0x9dc13083bf0f92 0xa4c35e83c704ca 0x1b5c2ab85b1091e) (w 0xc941f987b30b3a 0x1afc0a084650d86 0x74c0f681eb0be6 0x15a2232c6c9039a)) (q (w 0x11c01083c50786 0x8619c85850af2 0x17ca023c3bf0d91 0xf1c0f683ed064a) (w 0x115434f83791036 0x1ecc36b848f0d92 0x1b4c16f844d0da2 0xb8c22886cf0952)))) (q (q (q (w 0xf1607a82608787 0x1b3c1e184a30da9 0x1943cf43c388a2 0xc9432983f3016a) (w 0x7b435f85f3027e 0x1b24362881b03d6 0x1b341cc83950c2a 0x113436882b306f2)) (q (w 0xa921cac4550d3e 0xf240a083250f2e 0x1b242268451079a 0x7ac0f686bf0be6) (w 0xb441bc86cb0d82 0x123c1e184550d3e 0x1ecc36b83950daa 0x1b4c16f844d0da2))) (q (q (w 0xb8c22886cf0952 0xb8c22686d108de 0x7240bc42a585be 0xa9436141798056) (w 0x123c1df86128393 0xb7e0038882854b 0x131441e88b11091 0x1ecc22083690846)) (q (w 0xe56261846685c7 0x1b141df85c70d85 0xe5422183910d92 0xde436682e30dae) (w 0x171c01042e38da6 0x123c2b683bf0826 0x17cc17086be8043 0xe5c30a813d027e))))) (q (q (q (q (w 0x107c16b80210d8a 0xfb42ef878b0976 0xefc15283c70996 0x1b2c33986c10d9a) (w 0x1b5c364848f06f2 0x1b4c21e84430882 0x17cc0fa86be8043 0xdac100832904da)) (q (w 0x11dc19e83370422 0x1564298815308ea 0xfb417c843f0b5e 0x11c26584cf0d92) (w 0x17442f285db0b32 0x123c25d85c90b96 0x11641bc86cb0d82 0x11b4233841f0da6))) (q (q (w 0x1b54010842d0816 0x11e0e486cd05c6 0x11c36b88870c65 0x1b3417186d50042) (w 0x37c12a40218392 0xd8c1ae826d0762 0x6740d182bf0d7a 0x1afc20b8437051a)) (q (w 0x724366846d03d6 0x115434f84510d9e 0x10cc20d81ca808f 0xafc1dc835d075e) (w 0x10f422184630996 0x172c27985db008e 0x1b3424784bb0ba6 0x114436781c906f2)))) (q (q (q (w 0x11e20f84550d3e 0x8061b487ef088d 0x10740bc817708c9 0xd741d7842f0866) (w 0x119c22182bf06c6 0x1b3c34f804708de 0x1b4c1bc845108aa 0x1b1c25b82010dae)) (q (w 0x1b5436681c90042 0x1b0c22886cf0946 0x11e0c881ca8043 0x8601084a91101) (w 0x5e6368844d0d85 0x1d40e740218042 0x37c20486528403 0xa961bc83b30423))) (q (q (w 0x194c171c0eb0811 0x159c1bc82a50d8e 0x1b2419685f30d9a 0x200435e844d0da2) (w 0x1a7c010830b0606 0x171c36242a588aa 0xefc25486d3095e 0x1b5c22886cf06f2)) (q (w 0xd9422686d11092 0x159c0e482a5057e 0x1b1c36486cd0042 0xd740108567075e) (w 0x1b340e482a5057e 0xca60f683308617 0x18d435e81250abd 0x1fac32980ef01ee))))))) (q (q (q (q (q (q (w 0x10f4217841d02ee 0xcf60f682ef08d2 0x45c07781250c69 0x1d428a86530fd6) (w 0x12ec0e785d300be 0x123c19e841f0836 0x7b417784a30daa 0x114436783b101be)) (q (w 0x115434f844d0da2 0xc741bc86c90662 0x12a4369830b06ba 0x212436b84510d9e) (w 0xafc1b2844d0da2 0x842b381c9054a 0xca40e6433d8d9a 0xcf417881a500a2))) (q (q (w 0x1b4434f82a50616 0x840e4844d08aa 0xa960d182608043 0xfb2010c0210d85) (w 0x2d4085430b877e 0x99426f86d68217 0x16742ab82930b62 0x1afc35e814107e6)) (q (w 0x74c0f588010be6 0xc742b38303065a 0xde422188b908d2 0x108c36484550d3e) (w 0x113436884510d9e 0x194a19ec6cd0d86 0xdae364831d0b6a 0x17cc32983250b69)))) (q (q (q (w 0x1b141b5846f03da 0xcf41cc83910c2a 0xde436684230d92 0x114436780210582) (w 0x115434f844d0da2 0x844130433d8d86 0x16c413286bd0346 0xfcc2ce85570526)) (q (w 0x1afc2f983250282 0x11bc0e981eb03da 0x1b441bc87b30dae 0x1b0c22a869f089a) (w 0xb3c01680308423 0x12fc11f8615072e 0xde425486d3091e 0x1b5422886cf0042))) (q (q (w 0x7b436681c9067a 0x113436884550d3e 0xde43cd87950d86 0xd8c1b288490dae) (w 0x113436886cd057e 0x724198831d0d86 0x99408e82a0805b 0x176c2cc84cd07e6)) (q (w 0x1332018c5cb0ba2 0x47413283f30f72 0x12fc11482a3053a 0x1afc234843d0062) (w 0x12a4369848f005a 0x1b5422886cf06f2 0xd9442486d7067a 0xc7436682bf06c6))))) (q (q (q (q (w 0x724108833103da 0x113436884550d3e 0x1e1a016c6530d86 0x1064016403184da) (w 0x1b0c22886cf0042 0xb41bb839c805b 0x86364833d0042 0x10ec21b830705e1)) (q (w 0x72636682de805b 0x846329812b0d91 0x7bc16fc2470545 0xd960c8817a867b) (w 0x9721b5c16f0395 0x45a050c2610142 0xd8424f437781c6 0x4dc317437988fe))) (q (q (w 0xe463f783b0826f 0x11d21cac1fd08ed 0xc0c198439d9062 0xf1e41b82928787) (w 0x7420d0c1a107d1 0xa4a209c15702aa 0x18f209ac26b026a 0xc341f2441787be)) (q (w 0x11e220cc4dd09b6 0x7f423c4423903e 0x10fe0fe821e885f 0x229c1a5835f0765) (w 0x123c1c684e288cb 0x10dc183843a88ff 0x19c03785ea8987 0x196c03185f880cf)))) (q (q (q (w 0x3041b8406780ce 0x195c09785f4898b 0x38431d44e38df6 0x1c622acc6dd0cb6) (w 0x15a63a7855f889a 0xba22b6c3d107dd 0x1c2c845af8182 0x1a2e3c75f0016)) (q (w 0x1c33c45cb83c6 0x72a2e9c6e70016 0x2c003815702aa 0x18ce331800a8c27) (w 0x152a34fc663000d 0x1da319c69f0c66 0x13434c469f809a 0x174a34cc1cd0396))) (q (q (w 0x28434c45d3801a 0x184e00686128f2b 0x18ca3cac79504c1 0x127a319c663001a) (w 0x198e26f84db06ce 0x1c005800d0cf5 0x1a4425f46fd8dfa 0x64c0c681ca8d23)) (q (w 0xd261af83488327 0xd7e192832b0e41 0x1e5e1df83c10c99 0x1f2a3cfc44108d1) (w 0xf443a347c9877e 0x1c8a3cbc7970c7e 0xb24361481f90c2 0x15f62be86ba9063)))))) (q (q (q (q (q (w 0xb2028c0510689 0x68c21d402d8346 0x21860c98612906f 0xd22441c2490545) (w 0xd2624584ab0756 0x152a1d5c16d0401 0x1982443c07500e6 0x1fbc1f248918282)) (q (w 0xc261b383e10612 0xf9617780f30765 0xf12449c2b90661 0x9ec14e43c584fa) (w 0x136c18484de912f 0x2266214879e8613 0xafa44fc44109b5 0x22442f548a5865e))) (q (q (w 0x22a61df865e9123 0x16f2458c4550cb5 0x22c432845bd870e 0x22d622786669167) (w 0x11262618449086d 0x22de1c083870c45 0x22dc31583830ea5 0x1cac1c6861e8c57)) (q (w 0x22e61c68610916f 0x22de31588b70e6d 0x13e0e7804f0395 0x17c245ec4a90cd1) (w 0x1e9c44845f1823e 0x22460f781c88f4f 0x22fe329812f0d91 0x1f4613581390fa1)))) (q (q (q (w 0xfe2427c403109d 0x1e9c27143f98806 0xcf60a4833c89c7 0x16d22dbc00d0b6d) (w 0xaa417545b58706 0xbae09c885e8553 0x1c20d0c0090341 0x174a000c00109f2)) (q (w 0x1407d40718dce 0xee41d840fb8006 0x1c9c192860c89f3 0x17a4192863a8ba7) (w 0x1e9e192865a8dcf 0x11a242fc30305e1 0x1dba460c405080e 0x73a462c7270592))) (q (q (w 0x83a027c04f00ee 0xa4107c227095a 0x196a027c04f000a 0x14c34c42278592) (w 0x10d402b81a8918f 0xc9c38c41a9886e 0x3420943278bfe 0x78c2e5800b1193)) (q (w 0x2c00685a09197 0x1caa3b1c763000e 0x23363a8873b0d76 0x233e39a848f0e71) (w 0x3f2468c1a30f29 0xd0c1da48d38136 0x216e0f8885a91ab 0x1c005800d02b5))))) (q (q (q (q (w 0x123c3b844038806 0x19436147758eea 0x236624786d491af 0x284130805501f9) (w 0xa8c0f7863291b7 0x229e17788a691bb 0x98a46fc1ed0399 0x1d40e848e18b6e)) (q (w 0x23961e8866091c7 0x236a473c32b0f31 0xccc27c48db875a 0xfbc3dc867091d3) (w 0x23ae0f1836a8f73 0x1a62476c44b0cc9 0x2dc41948ef81ee 0x882419c237070e))) (q (q (w 0x64c20148f183fa 0x14c02b83448327 0xccc211825680a7 0x15e1d983af01be) (w 0xd16006800702ad 0x3400580070cfd 0x5b40e544238e3a 0x7c444c48f383e2)) (q (w 0x18fe070863e9133 0x23d620181571089 0x230423381f50661 0xadc15d8405080e) (w 0x2a47cc00711ef 0x23d647c88f511ee 0x1d640f584530c9d 0x128c47a800d1182)))) (q (q (q (w 0xcb415f48999132 0x18fe075863e91eb 0x136a47bc27b04b9 0x230430948f984f6) (w 0x72a327c64f03d6 0x1b1247dc165033a 0x187a47ec61f0faa 0x1a2a47fc0c10166)) (q (w 0x2406005800d000e 0x23fc30a80b50d89 0x49c09585fe91ff 0x240e005800e824f) (w 0x160a3a5c74b1201 0x1d64005800d000e 0x171e00685c69203 0x88a3c8c7910be1))) (q (q (w 0x3842f849058182 0x241e09186608be3 0x242611881290521 0x1ab4485c4550e31) (w 0x10be19c842e921b 0x1bdc39581310cb9 0x24461e48562921f 0xf122eac2730ba9)) (q (w 0xf242b249138346 0xbbc21d4915879a 0x24662268714922f 0xe2c447491b8e66) (w 0x24461e68910911f 0x247635484550e29 0x13b248fc01f02d1 0x1332116c235045a))))))))) (q (q (q (q (q (q (q (q (w 0x3b43dd4235887a 0x1cd446783949243 0x139c2908168872b 0x4bc32e4923803e) (w 0x1fee3fd854e924b 0x1382493c4a91025 0x79c341492981ce 0x24b622687329257)) (q (w 0x7c0a9887d0b49 0x1eac4788253072a 0x1c2c29a853f0bca 0x7f413684c90d02) (w 0x116c3fa43958e6a 0x6d41aa82db05fa 0x12fc25e8671099a 0x15342e485d9051e))) (q (q (w 0x1cdc3f688cf072a 0x9b4264872d0e16 0xe5636287350dee 0xe5219fc33f08f5) (w 0x249c409840b0946 0x1caa1cac6df0cba 0x17c435445b8262 0x1a0a435c11704aa)) (q (w 0x514151892f848e 0xa8c0c686829263 0x1940e785fb028e 0x13cc435493380be) (w 0x7ac48d486b8a2a 0xbe404580a6926b 0x45416a8495092e 0xfbc26784d10202)))) (q (q (q (w 0x178c28584f107e2 0x94c43585470b3a 0x24c431e80e107a2 0x29e396870b019e) (w 0x21dc3d689330c79 0x94447d822485f3 0x143c288854109de 0x187c47f871505f2)) (q (w 0x1cac36281fd014e 0x29e39a86df126a 0x17ec47e80650e29 0xa7449881470452) (w 0x1b1439a81fd0542 0x9c431e89350dbe 0x29e36f80a704ca 0x67a17cc9351261))) (q (q (w 0x197224ac5650a56 0x29e1ca8927014e 0x4ac31e82f90c3d 0x1f3c08d4497824a) (w 0x125c395452b84aa 0x29e1ca865d014e 0xe5639588b711cd 0x1c54226892b0e65)) (q (w 0x23ee05e84e091cf 0x22c00c82d50ab5 0x133c17d803d06b6 0x45c08a83ef07e2) (w 0x16642ec81030202 0x151c29f850b09e2 0x9c407083d104a6 0x1ccc22588248033))))) (q (q (q (q (w 0x1e7a045c47103ce 0x204c4968101884e 0xf8216ac6830e2a 0x1cbc22084df036e) (w 0xb54045868285f7 0x1fba045c0a70e72 0xac1b242d5836e 0x112c3cf873286cb)) (q (w 0x6460b781910e62 0x139a47ec0390109 0x60c49145218a42 0x12f43d588f10822) (w 0x1a0439687370fda 0x9a4362873503fa 0x1a0a0c1c6f704ce 0x6740e581918322))) (q (q (w 0x7f439c853f04a2 0x246a491c6c50e6a 0x11a2493c4d90882 0xbec34184d50852) (w 0x112c251873085f7 0x10a417d87328853 0xa443f6892705f7 0x1ce436f89230a9a)) (q (w 0x60a214c6f7014e 0x1e2c26e848d05f6 0x6ec2a685510a6a 0x99436f80a70e72) (w 0x17240a984f48307 0x117c0ed84bd0b4a 0x1cb439b87ed052a 0x128c22586f70d02)))) (q (q (q (w 0x1104399844b0e62 0x1cd40fe80a70e72 0x137c24686df0d8a 0x29c39c818309ba) (w 0x1bdc214826704ca 0x60e04588e70dbe 0x73a0edc5d70ded 0x17c05387390322)) (q (w 0x14fc2a681db022e 0x7f4129854709e2 0x9ac07086c50e6a 0x60c36f86f70c7a) (w 0x1cd20c1c08b0cba 0x1b1436f81fd0116 0xd3c17a855a8117 0x2e405e80430323))) (q (q (w 0x228c1d283ef07e2 0x162c2cc87850f4a 0x3ac129854709e2 0xf8439482d10e56) (w 0x1cbc396870b07be 0x76e1dc865d0d02 0x138217dc0e1104d 0x45c05c80bd007a)) (q (w 0x6cc27380e110ee 0x151c28584f10206 0xa44117822b04a6 0x1a04396870b0526) (w 0x3841dc86f70d8a 0x1b140ed863d05f6 0x1040c8403d8cba 0xfbc1f880b9017a)))))) (q (q (q (q (q (w 0x45c12b88a3074a 0x14fc2c28599022a 0x3ac2a685550a1a 0x95c3e688a28207) (w 0x2f427080410086 0x3ac08a81170172 0xfbc19b838e8083 0x14344028593074a)) (q (w 0x128439a80410a1e 0x8bc273815f0ade 0x1cb438587ed0466 0xb4406786c50d02) (w 0x23f2021c6f701d6 0x17ec3998143065e 0x17c27381dd03be 0x1cb438581170082))) (q (q (w 0x1060e980eb0d02 0x1241a782f50929 0x228c1d283ef07e2 0x1504402859304ae) (w 0xa54020850f0a1a 0x1cac07581030086 0xf7c1f0872905a2 0x9a413582670c7a)) (q (w 0x1cbc396870b007a 0x1bdc0dd86c50d02 0xaba01ec3b90cba 0x8741f78269069e) (w 0x8e414a82f5074a 0x201427785931212 0x1444286810307d6 0x3ac3c285870a1e)))) (q (q (q (w 0xf8439482d10e56 0x1cbc396870b07be 0x10611883b90d02 0x9ac07083850be1) (w 0x187c47f80410c7a 0x1b7c0458183007a 0x1bdc05387390d8a 0x1bdc32e845b0cba)) (q (w 0x1062468848807b 0x10e2a6853f10ad 0xe52024c1990f3d 0x1a0c024873310a6) (w 0xa740a382290bf6 0x1ce413f82f90542 0x1cac24b8737014e 0x2254236408b807a))) (q (q (w 0xf0443584410b3a 0x1e42081c6df01c2 0x1a0c123861f116e 0x1cdc36284dd091a) (w 0x1ce4045863d01c2 0xa7411486df014e 0x1fbc394408b807a 0x40e39781b70206)) (q (w 0x1e142f884170e51 0x22dc1f7859d0a2a 0xee4362861f11fe 0x1ac440941838e56) (w 0x24b4341884909aa 0x24d404587390e2a 0x22e32e80a7007a 0x167438a85151175))))) (q (q (q (q (w 0x5242fd832b07e2 0x40c12387330546 0xee413284d70d06 0xbe431e80e1092e) (w 0x24bc14e41038dbe 0x24d424b81830206 0x29c39c803d0116 0x22e32e872b0dbe)) (q (w 0x1ce404588991235 0xf648e803d014e 0x11b440d830d057d 0x29e3c5882a8117) (w 0x23ea081c0e51251 0xefc26741838172 0x54c24984768323 0x11b20d9c5a302be))) (q (q (w 0x23fc32e41db8882 0x22e1b1808a83bf 0x28e24580a30691 0x87601e84b11025) (w 0x1cc211cc32d1149 0x79c02442af88a6 0xbe6197885c85eb 0xbee212832f08dd)) (q (w 0xcae324848f0c99 0x81219bc2330521 0xefc3a243498b76 0xc94392434f8ef6) (w 0xe3e19c8478870b 0x2c21cac0650e49 0xe041c243eb88aa 0x9821c2c3ef07e2)))) (q (q (q (w 0x1e0c08b4417850e 0xa9c15583748853 0x117e0d180b088b7 0x5940de81cf0161) (w 0xd220dec1d300be 0x2c2049c1510126 0x72c05841518d32 0x122e0ee82948693)) (q (w 0x2272249c4530161 0x201a24ac0c10fce 0x68c20b44978952 0x13d618983f2882f) (w 0x182a285c1a311c5 0xe161c283ef0702 0x15be32586e70d71 0xf443bd85d30d71))) (q (q (w 0x181a1c2c3850ade 0xd7e1af85f90646 0x15be22a84530e3d 0x22d432845878162) (w 0x16ee226874e8b17 0x1c822ebc4510e31 0x18422f8c455089e 0x19461b688ff016e)) (q (w 0xd12362c16b0a3d 0x110430343458016 0x113c22086668e2b 0x1e963f086a28f23) (w 0x76a2e3c75f0b8d 0x10cc1da475f863a 0x137412f84df02c6 0xf141ef827d01ea))))))) (q (q (q (q (q (q (w 0xed6177843882c7 0x19b21e2c1f30201 0xf2c2b244399152 0x115436e43cb879e) (w 0xff425d43cf8162 0x1f6c48247cd8802 0x3c449047e7852a 0xc00280fc900b)) (q (w 0x1c00689028007 0x209e07586bc81fb 0x20ae1ec80ad021d 0x214e36182330e49) (w 0x2c003800d0b3d 0x1c006859a90bb 0xb1c05d486b8016 0xeec1de82a90906))) (q (q (w 0x2ee19c83a50752 0x1c02154c1250c71 0x6541a242c7889a 0x120e0708116874b) (w 0x17a6092812f0bd1 0x17aa161c1490585 0x21da09bc5e9026e 0x17c405845e9824a)) (q (w 0x160c225859a90ef 0x196c09785f88897 0x48609086408b37 0x186244ac2ef02c1) (w 0x1842451c1310256 0x183a452c131027e 0x18ba307c12b024a 0x183e30786110266)))) (q (q (q (w 0x21aa454c4410d61 0x3ac377486b8eb6 0xd1447b48b58e8a 0x3f630180fc9177) (w 0xc02301c3bf0e4d 0x192a471c61d0ab2 0xf4439348fb87a2 0xefc2e948fd8c76)) (q (w 0x1dea481c3f307de 0x51c44148fb91f6 0x4f4308490583de 0x4ac2f34909825e) (w 0x1f0a484c9090bd6 0x12c438f42418482 0xbca48dc45508a6 0x18c3db4921828e))) (q (q (w 0x6a622081a89247 0x24a635d87e10f09 0x1c3c3b583bf0d69 0x24b639f876f0d1a) (w 0x1b82497c1a70875 0x18de31b80e381c6 0xf44498c2710f71 0x23760a488dc9267)) (q (w 0x1cca321c64310b9 0x194242ec6270706 0x230440a46518432 0x1fd61ff87f4902b) (w 0x98200cc1250031 0x230404548db91b6 0x20ee09c883a8117 0x22ea449c2b51125))))) (q (q (q (q (w 0x89c33248bb8b6e 0x1b7c1c086e2844f 0x1da422887208dbf 0x1df625887698efa) (w 0x193a49ac1a30891 0x216e48d877d10b6 0x2c446086c50c25 0x216c14c877d1236)) (q (w 0x175e2eb874c8d8b 0x204249bc4510e4d 0x20463a9877b11f6 0x134426683d10655) (w 0x1144085862491f7 0x238c1f983130622 0x178c2f085150b32 0x175c403881311f6))) (q (q (w 0x16a2471c43d023a 0x18b437880e1118a 0x1d5439c864d0cda 0x205421e881111c6) (w 0x22dc14c8265023a 0x216c14b86c51072 0x13c40b45a98efa 0x16a40a3861302d6)) (q (w 0x2c425882991182 0x216c14b891b0d8a 0x514142404f8efa 0x13e42d86c5009e) (w 0xa1603284510c09 0x4dc2ff81210cc1 0x906120864e8243 0x13e48d804f0efa)))) (q (q (q (w 0xa5e3aa83810e71 0x1902027c4ad009d 0x12cc027411f823e 0xa661df873e809f) (w 0x9c613880e104a5 0x2c22d4c9370edd 0xe043a7462d9236 0x1bba326c7730e66)) (q (w 0x78c151464f8dbe 0x6dc03e83c28d8b 0x205c22081db086a 0x12b43098241107a) (w 0x18b40dd81eb1182 0x13e258804f0ed2 0x142120c12f10d1 0x14602981cd0d32))) (q (q (w 0x1122029c44d0ee5 0x229432b43c382ae 0x4f42fa462d9146 0x11961778464827b) (w 0x6422fac1310ccd 0x15f2065c3bf0196 0x81c0ab41918782 0xf8a130c26104be)) (q (w 0xedc1d983330772 0x4f609e8618876f 0xf8e055814301a9 0x872154c2a90cad) (w 0x245a30cc3810966 0x81c13146df834a 0x1e2c33742078346 0x19be2ce85970aae)))))) (q (q (q (q (q (w 0xfcc230845d0bdd 0x4c4317445d8cde 0x152a09cc2a90272 0x4c432d42a98262) (w 0xf7c1d844618dea 0x1bfc09886648bdf 0xaa6154867a8cdf 0x19aa130c27d04c1)) (q (w 0xb2439148118262 0x161c0f381cc8593 0x10dc42184070016 0x223441e8769034e) (w 0x1cfc2288716834f 0x205e03988de902b 0x1ad413083c10c89 0x1cc43b58381125a))) (q (q (w 0x114c22a868d0e1e 0x9860d380b10966 0x81c0d1815904c5 0x12b40d382610783) (w 0x1cfc22986aa84c3 0x69e0d383c104c2 0x1aec1b982c90ed5 0xb2611e848a84c3)) (q (w 0x1c8c33e80eb0175 0x181205dc4510dba 0x2ec374892d05c6 0x1f341308807017e) (w 0x165c2bc85850f16 0x8741c089030b26 0x211440b84b30076 0x1da441e8587034a)))) (q (q (q (w 0x114436e403b834e 0x114430e40bb8dd2 0xee256803a84c3 0x123c171c26d0195) (w 0x1f4a355c76f0917 0x19ec33c85910916 0x12ee20784ba8917 0x165c2bc878b0efe)) (q (w 0x123c1df83ef0b26 0xe0437486ed0de2 0x207c17186f48b2f 0xe04171c4510e4e) (w 0x69c027821d0b2e 0x19e435586fe8cf3 0x13c10e85970702 0x114439141a7834e))) (q (q (w 0x69e0d386798ed6 0x110421a844705e1 0x1ba618282f08d57 0x1104355c4350d56) (w 0x20f43b4803b034e 0x69e171876e8077 0x1bd201dc4b30075 0x1dbe37f82e388a2)) (q (w 0x72a01dc4ad0075 0x205241cc1e702d6 0x11941e0403b8076 0x135c16a43c1840e) (w 0x161c25983c085ab 0xee440e43c18076 0x119621a83b3087a 0x15e43c584bb06dd))))) (q (q (q (q (w 0x36225dc54d0aa2 0x76440d85f90286 0x13b425d85b103a6 0x87415f82d1122a) (w 0xd1c04f83430132 0x1c7433e861d0cfe 0x114438d870911fa 0xe740cb40998666)) (q (w 0x24442d185ab02a6 0x160c1a182bf05a2 0x26438787570eb2 0x1ee424784590666) (w 0x8fc27c80bb04da 0x1e1c114823b047a 0xbbc05d826d0f72 0x19e4146848f08ca))) (q (q (w 0xf042d4876f107a 0x186402787690076 0xde442440998782 0xec3b480990762) (w 0x18ec1358254813f 0x95206cc6f50ab2 0x114437f88091032 0x21140ce80bb01b2)) (q (w 0xf7c1f7859d09e6 0x8741c0809f0772 0x20f41e080990966 0x12b401d8769009e) (w 0x26624586868077 0x27e38383d10c71 0x1eec06cc3390f91 0xb4634385910fa6)))) (q (q (q (w 0x1cfc3b586b50e61 0x114c22a868d0e1e 0xe9c47d874685df 0x284172843d04ca) (w 0x2c40d1843b086e 0x16542c285db05de 0x3b43cb83ef0b26 0x20f441f80df05a2)) (q (w 0x143402f83768143 0x74c0dc81a3039a 0x114c34a865d0162 0x1a04385872d0c7a) (w 0x201437b87310e6a 0xa5c1c0838b0e52 0xec02784b30142 0x6e61c087b88143))) (q (q (w 0x19ec3dd827707a2 0x167c25985910fa6 0x20fc05080f501ee 0x28641e803b009e) (w 0xb4641e883f0075 0x36638180d90e0d 0x95411e81ab0405 0x155c279829104a6)) (q (w 0x1ee420084990b3a 0x9b41df80cb07de 0x165c06c81a70b72 0x205410e808901be) (w 0x28416880990432 0x1864259803b009e 0x114433f40998142 0x27c49840cb8b06)))))))) (q (q (q (q (q (q (q (w 0x1b6438187070c72 0x62613b818881b3 0x69e32284510c75 0x6ac12a41898312) (w 0x8f400c84f30406 0x1a4c33486ed0b3a 0x15b4175883b0e26 0xcac24c848f04ee)) (q (w 0x3642d481890802 0x37c065808901de 0x26430c883d107e 0xec02782190142) (w 0x211412c86628113 0xec3b4883d0882 0x20fc35540998112 0x22441e803b0882))) (q (q (w 0x3bc14040a18ed2 0x10d41d6815709be 0x2842208845107e 0x13c41e80890132) (w 0xee256803b0ed2 0x2260a0813f0bcd 0x26640381310edd 0x13c01d82e30cdd)) (q (w 0x28409888068143 0xe447a403b8076 0x1cc025882b0106 0xe60f6881700b6) (w 0x12e15c83070a71 0x20e202840708cd 0x77a050c34710a9 0x1e8447840cb8ca2)))) (q (q (q (w 0x9dc24785c481b3 0x77e0ad83c28313 0x1832101c4a10b65 0x49c330423d80ca) (w 0x1c62093c9090c46 0x4c437c42d188c2 0x4ec2ff42e38cbe 0x220a044c0890c46)) (q (w 0xb8c39d413b83e2 0x4ee09d874a85d7 0xbbe3a0844d0e2d 0x1902183c2470d89) (w 0xcae09c86fb120e 0x35a1a3c1ed05f5 0x6da062c0ab018a 0xacc35041b78882))) (q (q (w 0xdde11d84e68567 0x1bea1cec0730551 0x1d6a044c089027a 0xf0638e813d889a) (w 0x1a62100c1770401 0xf0e07880ed02ae 0x1b6437181310ca9 0x3c4076815a87a3)) (q (w 0x74c132879482b7 0x1d4a200c2950522 0x208436444619022 0x122e0f8834488cb) (w 0x23dc3ca81e30b6d 0x126613d87f90346 0x12ee37a880f0cb5 0x226a276c81f0e49))))) (q (q (q (q (w 0xfc227cc317061e 0x14542c981170626 0x13e41d3858d0b0a 0x23fc0658652874f) (w 0x13e60f580b08197 0x5ea1bac7e106e9 0x924309417b8056 0x72c1b281cc8493)) (q (w 0x160e032811886cb 0x4d607084290269 0xfc2191c3230e45 0x2382214c31f077a) (w 0x4c4334459181ea 0xd4404a855a8b2b 0xd64046855a812b 0x109c122819a811b))) (q (q (w 0x1134391417182e2 0x91c2e3419b8ee2 0x43c2b380dc848b 0x9141a6819a821f) (w 0x4bc09286090c92 0x91633485950e06 0x914314812b0cd1 0xd6600488c6848b)) (q (w 0x1312122c2450ea1 0xa43d1439b8736 0x16561ba811a8ab7 0x12522cbc83d1089) (w 0xdca2cfc1fd01c2 0x79c05845b98fba 0x142628483a88c13 0x186600580071191)))) (q (q (q (w 0x2c2314c1fd0dd5 0x4a437d46398f46 0x1fbc26e46458c5a 0xc26220830889bb) (w 0xc0e21a83031159 0x1bd202ac0550dd1 0x2d41b8464990a6 0x21841514651870e)) (q (w 0x1caa32ec1a303d6 0xdac341465f87e2 0x1a1e0d1892b0d03 0x1caa16fc2df0c25) (w 0x18f4123861f0266 0x7bc15082a304f2 0x243c08e821d0d06 0x17ec492872a8267))) (q (q (w 0xcb404341338266 0x5ec0e5405d80ba 0x68c200417b839a 0x10060d18844865b) (w 0xf22fdc1870fed 0x187e48c87330802 0xb22dfc40b0b7d 0xa9431e883f01ea)) (q (w 0x176c266826504ee 0x1bdc3f682950a9e 0x12dc09981d303d6 0xf40d18437087a) (w 0x68c34089190e66 0x1ce42df88cf007a 0x20f22dfc8130c3e 0x1ccc01e85bf0d0e)))))) (q (q (q (q (q (w 0x29c2a845bf9232 0x16fe2df891c814f 0x1a0c0f880490539 0x2464399803d04f6) (w 0xf449588d08093 0x197a30fc9190e66 0xee426b846d063a 0xa442aa8599124e)) (q (w 0x16fc09984a10fda 0x24ac13280490dee 0xa4226bc9190e66 0x1cdc3f68469014e) (w 0x135c246849b09aa 0x4cc30f82651256 0x1bdc2df89190e66 0xaba024c91d0092))) (q (q (w 0x1a0c48c8733084e 0x1a0c0f38046814f 0xf405380b10346 0x2c2023c9190e66) (w 0x11c441240a791a2 0x1aa4157c4530b7e 0x3b4143445391ce 0x1ea43dd865d04c6)) (q (w 0x21b40bd816d00fa 0x2344237872f0952 0x11c0d181cd0396 0x1ccc22985bf0092) (w 0xf415786a91232 0x7341ac8076808f 0x1ea424388428093 0xac023804910ce)))) (q (q (q (w 0x16fc0d181cb039a 0xf415786a908a6 0x23c425c842e807b 0x163429e80c1098a) (w 0xce42c485c30fbe 0xdec1bf8564808f 0xdee2208878855f 0xdda1bfc4411001)) (q (w 0xa4c14881d903ba 0x114e132852a86ef 0x126e37782330db1 0xdaa166c2cd0839) (w 0x1f7447844d583ce 0xe1c05b84d786e6 0x23e421888f68a57 0x163a23ec47d090e))) (q (q (w 0xdca2c6c8f10fb6 0x6543d945bf8632 0x62c3d1461f83b6 0x10da31ec1a3039a) (w 0xfdc438465f909e 0x8c409487d487ef 0x3041ba86a28d03 0x22e2b3808a8d07)) (q (w 0x19943a6812b0c49 0x188c32286608acf 0x15bc35346458c5a 0x1a4e42e874e8d0f) (w 0x1d3a21cc4390cc1 0x10da193c35f064e 0x7ac460435f8346 0x113436e413d827a))))) (q (q (q (q (w 0x113439246958dd6 0x4f421146998ee6 0x15b209ec1e90c26 0x10c420e456d8702) (w 0x1ac40b7842706d6 0xe0c05b8372884f 0x96612c88ee8d43 0x127615a849d09b9)) (q (w 0xe4226ec38107dd 0x111a1a0c2b50682 0x7cc0b843db87b6 0x7ce15e849c82e3) (w 0xfda025c30d0095 0x129c101430d84f2 0x22e460808a8407 0x10b215ec2bd0681))) (q (q (w 0x53c28c40838106 0x48e09181348683 0x14aa09ac3fd0bf5 0xaac04a43f7846e) (w 0xe60a18038812b 0x14201dc4b70075 0x3cc01c40518012 0x3ce12380068073)) (q (w 0x28a0a1c06f0161 0x9ec12f886308fa 0x10b642586528147 0x22ea223c7bf09b9) (w 0x38a24ec27b0ff2 0x8f433640e38c7e 0x13e253804e847b 0x47e307811f0c45)))) (q (q (q (w 0x146601688430c79 0x47433783070acd 0xe94233452b8e9a 0x130c221830308da) (w 0xe9614181108607 0x196c38b80eb0db9 0x1400480768887 0x118623087048013)) (q (w 0x1dca24dc49b0d79 0x159e36887010466 0x163a181c3030f8d 0xe5c06245fb8466) (w 0xe5e3018716818b 0x1db2301c1e70b6d 0x1f12353c72508a2 0x15842d346a984da))) (q (q (w 0x9b40fe87788ac3 0x11a22d3c25504ae 0x30433246ab8866 0x131441886658d9e) (w 0xdbc113837106de 0x1140d58340844f 0x183a1b7c25304a2 0x1ad6330864504f2)) (q (w 0x23b21e9c2fd07a5 0x152c333850b02ee 0xa9429981ed01da 0x1982299c6b511a2) (w 0x14ce299860f8c1e 0x18da2dec3390b79 0x1f8432846378c7e 0x18ec13586f48c7f))))))) (q (q (q (q (q (q (w 0x23c434788568ca3 0x1444277850f0a82 0x13c13f88288d1f 0x1b1641386c68d6b) (w 0x13f2374c1e70201 0xcc05482cb0aba 0x34406983530426 0x1e3428880970a06)) (q (w 0x34a019c3870232 0xcc28880170a06 0xe1c05987d50232 0xc443cd4017846e) (w 0x164c28887df06e6 0xb6404640338a1a 0x76c30f81f6812f 0x84e3d4886683ef))) (q (q (w 0x1cc43b686b90e99 0x19a444587508597 0x199c098874e86a7 0x157643380b08a07) (w 0x211a10dc1530435 0x18408146eb9196 0x2482030c119022a 0x115435b46f784f2)) (q (w 0x20941c087768d6f 0x1ade35b87228dff 0x88a017c02f0ab5 0x1f3c241455b846e) (w 0xb54424427184e2 0x76c0db830885ab 0x30425886d283b7 0x1adc0f385c68613)))) (q (q (q (w 0xc2618483528907 0xd4e20584a30dfd 0xea2e3c145060d 0x14720b9c17302ea) (w 0xc8c17b83510a36 0xfcc26e82d30622 0x1f7c2c9837306e2 0x1d7438985110a1a)) (q (w 0x209412286b70376 0x113423487708647 0x1d0c1db87230866 0x211c20d86ed01d6) (w 0x46402f81cf039a 0x1b4c0608323113a 0x12c41a988250eee 0x19a412286b70946))) (q (q (w 0x1f8a191c6790816 0x209436983090622 0x19a412284b106a6 0x19e4205832301be) (w 0x66e0cd84830e46 0x1d42122c1770a15 0x118c1b2419b8336 0xeec1de87668613)) (q (w 0xd4613086248647 0x182a1a9c8d70be5 0x128c3c04395872a 0x118e24c88990777) (w 0x120e13d804f0b65 0x42a285c4990d0d 0x142a00bc063002e 0x1b0a285c49907d6))))) (q (q (q (q (w 0x13c43a451b809e 0x1e4228dc51b0932 0x7ec12f80df113a 0x160428a853d0442) (w 0x10c420e82c106e6 0x66425485b30cc6 0x7bc14e8229031a 0x127402780b104f6)) (q (w 0x126401e88b70196 0x146c285804f08c6 0x1c5447c41ef823a 0x16f43db848d00c6) (w 0x97c00b85fc84bf 0x182c4918744802f 0x18c3c94017802e 0x18e31085e70d76))) (q (q (w 0x127200bc455002d 0x233212fc50b1152 0x162a160c623016e 0x5a28ec25f0932) (w 0x12a40cd8063089e 0x474285840b007a 0x13c47f8463116e 0x3fc24c851b0162)) (q (w 0x58c0f7851d0296 0x5e23181ef0296 0x5c231804f1051 0x62c24e401784f6) (w 0x18e00b83fb112e 0x228425a82cf0839 0x127c254856e8297 0x20fc0b080f70832)))) (q (q (q (w 0xeec058814b056a 0x131a0a5c1f9032a 0xe6421983af09a6 0x80c0f9804b0696) (w 0x7e40ca87f90942 0x126413d829f0292 0x12e00b83fb112e 0x1fbc428885910c5)) (q (w 0x1fe402784b5059a 0xeba0b0c00504f6 0x584051837909a6 0x7e40ca825b0866) (w 0x52c00280030096 0xc3444b814900c6 0xa7c12f804f0992 0x5c24c827b07f6))) (q (q (w 0x120446d88628097 0x12c12e85b30876 0x9ec264830d009e 0xacc15f404b802e) (w 0xd9c21a83ad060a 0x1fe4025867509b6 0x5c13d84c9061a 0x18e13d86628097)) (q (w 0x213c03184310905 0x21da025c04b08fa 0x225c02583d70916 0x1fe424c801707f6) (w 0x12a40cd401784f6 0x18e34781148097 0x192a051c3e709b1 0x217c30f414b81c2)))))) (q (q (q (q (q (w 0x586143837f0806 0x1a9c3b184d500a5 0x372029c1a30e4a 0x16fc35141638332) (w 0x16742c985150af2 0x14cc093418b8182 0x3ac1368252832b 0x2344301825c8333)) (q (w 0x7be0d1875904ca 0x74c0f684e30525 0x199411241f38512 0x81c40981fb0d9e) (w 0x55412c80a110ce 0xac421816505e2 0x7cc46888470396 0x16a421e84d10772))) (q (q (w 0x165c1af88370986 0x178429d8555107a 0x2c43b481ef0346 0x84a050c45108aa) (w 0x130c42182f104b2 0x211c01588d1106e 0x18920aac1a30396 0x33404580af01b6)) (q (w 0x144173818f0d02 0x7ec24486130d9e 0x219c35982090426 0x23443ac876904b2) (w 0x72c423802b00be 0x11440d181550326 0x219a028c4550162 0x11540588155090e)))) (q (q (q (w 0xf0c1ac81608117 0xa243b480510116 0x72c423802b11a2 0x115405881550346) (w 0x4b430240518142 0x1440e981ed0526 0x1da422a80b103de 0x16a2028c55508a2)) (q (w 0x1da4132826d03b6 0x7f4115836e8117 0x5ac48040a1830a 0x2be22884550162) (w 0x46418c831310dd 0x2d605a83830066 0x115405881e71201 0xdda066c4510ed2))) (q (q (w 0xb2c081859d0aae 0x181404583250812 0x73c0d180750176 0xe0400880cd0396) (w 0x1d64253876d0076 0x204c3ab870f0d1a 0x11442eb84550162 0x22e43354011815e)) (q (w 0x2be256819a8117 0x66a066c4ab0335 0x12140cd40db8942 0x4b6243819a8207) (w 0x66a0aac4710419 0x11c441e41618416 0x68e238887882d7 0x6820f7c4710a71))))) (q (q (q (w 0x11c43ba41a188e2 0x7e624b819a83e7 0xf6a101c4710b65 0x11c4276420788e2) (w 0x82e238837a8413 0x169a106c47107d1 0x84c0cd425b88e2 0x97e23882c08427)) (q (w 0x622051c0a30335 0x1fcc3bf41898466 0xc0419c863e8337 0x19c41e984cc84f7) (w 0x84430a429f891e 0x194c09286c88423 0x22fc2f942b38c6a 0x119444886be8583))) (q (q (w 0xb3623286be8597 0x21608e82cb0109 0x474084829b0599 0x8406e41098566) (w 0x1fc08e81090043 0x1fc165808080ff 0x5e2042c11d010a 0x1b3415980ad0472)) (q (w 0x26c01487ea85cf 0xb9c08780d5009a 0xacc08e86cd00fe 0x4740104029810a) (w 0x47408480868043 0x8616580210052 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(1,119857237680263),(3,15302197383),(4,9866182799),(5,15302197387),(6,15302197395),(7,657604719695413264),(8,69521130658506892114133023),(11,139102583791803),(12,2535548817783202240660741470543901),(16,55617303006246239021219873),(22,1017933375103950986),(23,102816082485383),(24,309521584070535900715809177632),(25,710606902247952746125117874198),(28,596756015787733446905841197195),(29,1035928528602734689),(30,14362787926),(32,139104395952245),(33,11843327642267988451354),(35,859166961513258265664530341919),(36,6494042137349443420294),(37,1892466),(39,1581239),(40,15791448857819310727199),(41,136351992635512),(42,121510666264731),(43,544759813427198308464242081834),(46,72845344589573134576918664),(48,7890565457472423925014783756255249),(49,3914940843157395123115444261830678),(51,9664061455),(56,12483625018),(65,9150670557827942711496),(68,105563317993505),(69,1116976276981882910),(70,16617236399593237087901235419493253126),(73,282270278373146871828672757766),(74,2028471242300489109506482273075206),(75,136128400686889749762659555718424179056646),(76,126456722890785),(79,9298023790046486437952),(80,52174531559270023069093006316749070382),(81,1139540462862155890),(83,103366643810350),(87,1499250),(88,1425454),(90,29319661214943689786515481),(93,15436562490),(98,564565645203929936007949082760),(101,117659959230487),(102,1761394),(108,13909362977973501091862),(109,2039922),(113,8043618171432042995739),(121,1026926830328946823),(125,102265051635847),(126,11275468816),(128,1139543212379472041),(129,15235440754),(133,26599578080260235488075790),(143,85772107784223),(144,10470162465),(145,19647221500728248306376718),(147,10201727009),(150,15235178610),(153,14362001441),(154,277330306866150144393750085666),(155,85771571437601),(156,105563586043937),(157,1121528811319722080),(158,106114617507985),(161,95662813470735),(165,9150287688076464742427),(168,792727003308638254),(169,23757373539),(170,100067571810419),(171,94018043199622),(172,98416089710726),(173,1022419930287661190),(175,14905419600110310195234),(176,102816350888050),(177,70427898747188300177637512),(180,10847144907794660253702),(181,15436898419),(184,8892371075658583056529),(185,824254950284402785),(188,16107618358),(189,8486322025807343861928),(193,117570471175457090184601610),(196,309521584070553915114050027549),(197,106690950599804599530684447),(200,284755528844466903997535723542),(201,124806986326186),(202,842269347786530846),(203,931039717331005828323848421448),(204,94905288935630121780789279),(205,13023919280029776404550),(207,1342097980676988938),(208,6899902034917157068915),(209,9335169523761758765171),(211,15436316700),(212,1139543212044009646),(217,67133518578307852587661242631723483170),(219,139104395796656),(220,309521584070576447957741568032),(222,3288653839),(228,12215189558),(237,1139543212178243760),(239,1135039057291722886),(240,2271877479334687806636249575604240),(247,8117553798412569755763),(249,9298239943588489093232),(251,9335137983169325023376),(252,933918),(256,1040428282691068039),(257,846779546498056307),(258,11289920815357093109778),(259,9335169526510470668403),(260,1135043453391888462),(261,9335169526510537834611),(262,6899902032168378056819),(263,6863017558367844614290),(264,100065759117345),(265,6899870498173819601010),(269,7505368117057444026126415715549268),(270,14362820694),(275,12618608874393092939858),(278,123617129618052973334986786),(282,1711498158918238268),(284,1085492868750647441),(286,1134986279256711183),(288,12987016787981636984849),(289,106115288473654),(290,1040434330005020807),(292,9187505475537685840047),(300,8080525187430506422427),(301,777502511240898437642916806682),(303,6937123890989139388337624120483895),(304,10201391128),(312,37781108803955435071840270),(317,299616249482075199291347124249),(322,1035907084434268175),(326,132506319544525),(327,11806479192865622130736),(331,1135024762164027481),(332,8486484127351483146333),(335,4237311749011185027091816076414821594164592668),(338,103366643802266),(340,7084207325725359611937),(343,123314123386405015691821122),(344,14794739153262386675778),(350,1139531116678127770),(352,100065222246433),(353,1085473625417654417),(355,131954280882240),(356,11806461178465904492561),(358,105565330522145),(360,12885540897),(362,76473561187226134781599920),(367,8412584589108406648985),(368,1085495067505336465),(369,981890278393331745),(372,16926990841650492131688462),(373,119859653066785),(375,16107913306),(377,1085473625686147217),(378,1139543209292456105),(380,1085497268072161425),(381,1085494517279621265),(385,1139543212178555098),(387,869290946692645017),(388,72846525437937515333279914),(389,12987070831177367224400),(401,117269494288334069109948482),(403,16107307089),(404,8892272008013733568687),(405,12886179873),(406,11806758476516061282336),(411,11806461178467179749408),(414,106114214731921),(415,7505328435577908255056601729613842),(416,30225064158939170161885194),(418,15302221992),(419,1085494517279613073),(420,96768433111086),(422,1085473625417687185),(423,9298276025712023183453),(424,15436283928),(425,819734300642762767),(431,129757540212911),(434,8597218666330316988586),(436,1139543212178481356),(437,1040428282691272873),(442,1292580927314640918),(443,7870367244415686452791706793541649),(446,122408203798455938494070850),(447,1139543210433405103),(450,871585959133831136440144814112),(455,13651113095329869389874),(456,9335079442422691332250),(458,1116971880478400527),(459,1135026959375114318),(460,1121521666105114777),(461,6937292252650342671580691286982687),(462,475421870977296535680889659425),(466,623988277804297944960393756820),(467,29319845736435318991872026),(469,792729753027223687),(474,129757070311563),(475,542278793642921171429886263318),(480,1966309),(482,1139543212379414673),(483,19647258443765338347929626),(485,123314123386407213708361757),(487,12483674170),(488,105565598990369),(490,14905428604010761609222),(494,1026942225773822109),(496,1139536064882999453),(497,55616380669045303061651592),(498,120960977182859),(501,1425487),(506,29319698112935438443741216),(507,36574249186331140179812377),(508,1859799),(512,1139543212044017839),(513,1859752),(516,3579064710499651502097),(521,788210208669253766),(523,9298023807094151676058),(528,13282160193960348811304),(529,1376334),(531,72846303919362302492926121),(532,12986944727088460570656),(534,864791192133902366),(535,111829918476942290041921591),(540,138553095594014),(543,11437499272096421175334),(545,119859250315291),(546,139103389311181),(547,11843354684208932642848),(548,138554573078698),(549,1080990364205138054),(553,57123921881760154756759566),(555,1819515828954578990),(557,188022327369750),(558,36574175444400737622622240),(559,12550758446),(560,136352327729185),(575,309521584070576447955929595929),(584,13872496542212319518776),(585,1425511),(586,26296202859679909463449626),(589,9150449853955188408377),(605,58031317285805668635426830),(610,12617969311018801094687),(618,1085494515534741673),(619,284752808613717738307371589654),(622,12987052816778924843040),(624,14351864145614343323654),(625,12886081569),(626,14499438098204019736582),(627,14315123789751604543522),(628,14942159955973048975366),(629,15089733908562725388294),(631,3449143),(632,3514655),(633,3547451),(634,12986944725439192760335),(636,132504104607790),(637,3481873),(641,131948912058401),(642,3514649),(643,3547417),(644,1292583126337929242),(646,3383583),(649,1116998272918749241),(650,3547423),(651,14499591230488700059682),(652,1017933375103951017),(655,102816149790886),(656,10884029392041627942946),(659,1589839395187032124),(661,1035924132904878113),(662,3383599),(663,76473745632148873740386504),(664,3186995),(666,3383607),(670,3547447),(671,3383611),(672,3416379),(676,8053768270),(677,80273610948638),(683,3547457),(684,102265051004955),(685,11437526291493953937430),(686,102816283836462),(687,925792),(688,2957667),(689,14942313105852063088706),(690,15052993570294320398402),(691,9150666030035837517881),(692,1966176),(693,1121523865061097589),(694,106390084357094681826557981),(695,1884207),(696,3383631),(697,3481935),(700,3383639),(702,284755528881373903497283764246),(703,3514711),(705,10551893412126692392977),(706,3383643),(707,1884334),(710,309519768837001462063827255318),(711,11806479192865622130720),(712,8412701688745696755869),(714,26297162157915291007500302),(716,3514721),(717,79171347398689),(719,284752505349182113926925770781),(720,1116972981198831736),(724,16913318012),(727,26296202859679909463449614),(728,11806479192865622065184),(730,3579060207452397232153),(731,15302287528),(732,1400667868462891030),(733,16106913871),(736,3416435),(737,3449203),(738,37783211921949166198521888),(739,869290946692620441),(741,1026926829792256135),(742,13651153631026661179442),(743,8296213655892576140887563882840074),(745,1134986279256858705),(746,123617277192009961460531234),(747,1884256),(749,3416445),(750,309504657042854804172140847118),(754,3383667),(756,10551974491763392094230),(759,1139531116342124698),(760,1966127),(762,1080925489730166817),(765,96718677800160054364004384),(769,1085492866535792815),(772,132503030800430),(775,85772107784222),(777,125356138160296),(780,125356070994062),(788,8855274888140710928435),(789,136349643120727),(790,105563317608481),(792,596758433233301074223644999712),(793,1376286),(795,981886983817388059),(796,102815478431790),(798,102816082632846),(801,11275567132),(802,12886147105),(804,1116998272918601785),(806,1117024663345430617),(807,1117010367815032890),(808,864776895597092923),(814,8892357570358467223712),(815,16712040618),(823,1035933474257379361),(824,14020088512500852293692),(829,864771402066083904),(831,80273610948686),(833,26297162157928485549760526),(837,80273610948704),(840,36574286124867380446691360),(841,1080981568514555993),(842,16107651130),(844,16644964472),(846,16912810108),(847,85221816000646),(848,12618009843414642122777),(849,10551929453568162258958),(851,16644882552),(852,37782916774043986778521632),(853,1085495067169652907),(855,86441553801713007995387935),(856,1085497268072095913),(858,9335169500118231785624),(860,12987052816778589241376),(866,8043618185727237677083),(879,124259512213643),(883,702640713217220636),(884,1139543212379463849),(885,1026926830463344782),(891,1085473625619013777),(894,12886278208),(933,1376352),(943,139104395591761),(945,16644374648),(947,14315123807345938333762),(948,1966310),(951,15436611648),(958,1966263),(959,12618090910408166268998),(961,2629919),(962,10551947470165694996502),(963,309521584070535900715876286496),(964,1292568830941724704),(965,3449209),(967,837722313356206107),(971,1135026963334570077),(972,36574286124865180886564896),(974,2892063),(975,139104396050608),(976,3088695),(978,12654858277971051143182),(979,53331750010897),(981,11437526296992653131814),(982,10551974489564368805902),(983,2629947),(984,309514328670813196232205615135),(986,19647258394216945615552526),(988,309521584070576447957808676896),(990,851266649557827614),(991,2892097),(992,1445708812874547232),(993,1085473625417785504),(997,29319845736440270149648410),(998,206716307021912),(999,2580767),(1000,29319845686888028321480733),(1002,16926990841650492131713038),(1003,29319845722916825407553568),(1004,36574286084320138514333728),(1007,3449175),(1009,26599578080272879938953242),(1010,3088727),(1011,215421213946507966182341214239),(1012,963870386218524806),(1013,819735405792378934),(1015,1139536064883155144),(1016,1117010367546597430),(1018,33853944717761840547381292),(1021,1445724207648178236),(1022,1966110),(1023,16107700288),(1025,1085473625686343855),(1027,1884190),(1029,12885426223),(1030,12886327360),(1031,19647110820264355939139598),(1034,15436824666),(1035,1085463728873414795),(1036,1035930179346415643),(1041,3039543),(1046,13872496542762679066649),(1047,1135043453391888414),(1049,4464580488031405129753),(1050,1441255788969918496),(1052,1085468127255675049),(1055,15167873163),(1056,1085497266260017296),(1057,15167774859),(1058,139104396001450),(1059,102816149790862),(1060,139104597450972),(1062,13651108582383788974135),(1063,2040035),(1065,1116992768381034553),(1066,990912328639144083),(1067,11585073225236054728730),(1074,13872496542762007986201),(1075,102816284008602),(1077,16107503728),(1078,96768768483467),(1081,1292586425275514912),(1085,12214255663),(1086,123615100291544634567647238),(1087,11806479223652350337056),(1088,15436529718),(1090,16926990841650492131721238),(1091,788210208870621214),(1092,26599578134303431016497166),(1093,29319698112917294823981078),(1095,12987052816778052313120),(1097,14295900304),(1098,986399930166952070),(1102,10551929453568162258970),(1103,139104597450940),(1107,120410617634955),(1108,1139543212379611305),(1109,11437373169657520209951),(1111,1697892797673570336),(1112,385054),(1113,1425438),(1114,9150566947541339070491),(1118,15503081502),(1120,16175112368),(1121,12986944727638820380743),(1128,103366643810479),(1129,981870491076845706),(1130,8117553797862142460051),(1132,9150404784419448447030),(1134,869295893421105182),(1135,1085463728873414798),(1138,68725718106141),(1140,120406858768467),(1141,1040437628540108969),(1143,8080516174183870578843),(1144,11437499272096421175318),(1145,8892199934474763706503),(1152,15436415078),(1154,1121502421430018193),(1157,786479),(1158,1425504),(1160,122408351372412926619615298),(1161,1139531114798768285),(1162,123315045737123898500644930),(1167,10847144907794660253719),(1168,1085473625686122641),(1172,284753715345052498618726211606),(1175,124258371461259),(1177,309521584070576445756839034909),(1178,1135039062660833455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2548191,get4 s2548191 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2548191 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8601082430599 0xb0401080370391 0x22bc25e40218422 0x192439286f50053) (w 0xa61198028809b 0x87a03fc1eb03b5 0x11ba042c221123e 0xd406e409b8856)) (q (w 0x4bc007403581e6 0xc1c319400f8d16 0x426183874a81e7 0x1d3c084844f0d59) (w 0x190a084c11d024a 0x191c22780b1060e 0x1b3a084c11d0212 0x846025810f88a2))) (q (q (w 0x244446c85ab032d 0x65e36a86c10d96 0x1f7c2c988c30efd 0xc2a159c5890b0a) (w 0xe8c18783150336 0x66e1df83390566 0x15fc2cc83ef04bd 0xace1a7875284bf)) (q (w 0x1c72160c447066d 0xd7c05842cb87d6 0x119c19488c0859b 0x101c20282bb056e) (w 0xe0422e42b78596 0xadc1e042bb8466 0xb2e13c82a0856f 0xb9e1b887e50981)))) (q (q (q (w 0xc063c280eb0a11 0x152a14bc2970ef5 0x4ac30b400f801e 0xc0435e43058caa) (w 0xadc005430b8d8e 0xc3612387c28017 0xa5a187c2b70c25 0xa5e25e84c1091e)) (q (w 0x7be15c82ed03dd 0x1fba15cc2b7057d 0xadc00642bf856e 0x1e15b8006801b) (w 0xda2176c2b70a5d 0xadc1ee4329856e 0xd3e15b83988697 0x16da1acc2b707c1))) (q (q (w 0xadc1c8435f856e 0xda615b85ca86cf 0xe21a2c2b70689 0xadc30c4039856e) (w 0x8e615b823886df 0x1642124c2b70491 0xadc32e4379856e 0xe4615b860286f7)) (q (w 0xb7a181c2b70605 0xadc37542df856e 0xb5615b82d48733 0x1fa0edc2b703b5) (w 0xadc062407f856e 0xd615b8034818b 0x22aa05bc0b70ab5 0x25c06942b78a26))))) (q (q (q (q (w 0x3ca04bc2f701a2 0x12bc00b43a3828a 0x186c0f582de802f 0x474098812b0de6) (w 0xeb62e3830e85bf 0x3bc08843bb83d6 0x9940ed41118696 0x8cc14a833703a6)) (q (w 0xd6402080288783 0x76c0db841f04ca 0x2132020c44108d2 0x12c36d82ab055a) (w 0x17042fb81ed108e 0x1a0c2bd805f00ca 0x12bc38580c108b6 0xaac153870d05be))) (q (q (w 0x115438442a78e12 0xa9e32c82a70d4a 0xaae38784510e11 0x113438842a7854e) (w 0xaaa153c709054e 0xa9e15386c10962 0xfb2155c1e7039d 0x3a408b42ad8772)) (q (w 0x5bc15542df80d2 0x4543c182908557 0xf0e3c4811686b3 0x19fc2a584130285) (w 0x18f41b7414380be 0xf4e1c183f286df 0x14443ef83110d41 0xfcc0c587fc87af)))) (q (q (q (w 0x1a8c02f836e87b7 0xf86281870087bb 0x191c33381250e9d 0xfa6123886a87cf) (w 0x10821f6c79d09b9 0x1e8425f43fb8b5a 0x1ccc05a8626880b 0x1da205ac74f0262)) (q (w 0x7cc3b94407895e 0x2cc094858c83e7 0xc4c3d641298462 0x13c36883db07ae) (w 0x2d4349812b0e02 0x1ccc33387210c4e 0xd0c15c40b58e9e 0x8c61a583b103de))) (q (q (w 0xd0e3b484a30c99 0x4c408c831307b5 0xdca1ebc0c10066 0x104e18883130f4a) (w 0xa8a1edc0c107b6 0x7a41f483e7028a 0x1c041ed812f0c0e 0x199c390834307ae)) (q (w 0x2c405a874f0e66 0xab41d840b58be2 0xdc41b983330622 0x2d43be86d0855b) (w 0x1e0c35140b5880e 0x17042174343866e 0xdf6153837c87af 0x13aa1f3c2a709d1)))))) (q (q (q (q (q (w 0xa9c2e743e9854e 0xac615382b0880f 0x1d9a20cc2a70ac5 0xa9c2b2441d854e) (w 0x10ae15384e0883f 0x21f2217c2a709c9 0xa9c3fa4431854e 0x10ee1538910886b)) (q (w 0x62223c2a71229 0xa9c0c14019854e 0xf2e15383ca8307 0x232049c2a70125) (w 0xa9c157408d854e 0x61538000855f 0xc8a030c2a700c1 0xa9c14f4323854e))) (q (q (w 0x25e1538096853f 0x2342153c5f50e01 0x13c0e4444f84f2 0x38e07f80e288b7) (w 0x97a07fc11f0c1d 0xdd444e425f86da 0x8dc04b436d8182 0x7fc215841c86eb)) (q (w 0xfd20ffc2210922 0x50603c85d30282 0xfd640c84510ab1 0x11763b780bb078e) (w 0x116128804504a5 0xfba021c0430525 0x15e42cc837111d2 0x232129c54d0aaa)))) (q (q (q (w 0xfcc16c8013077a 0x166406980d107de 0x221401f853b0a0a 0x2cc09587d50442) (w 0x4c0748096811b 0x4543d683ef07e6 0x1414278859901a6 0x1f2a009c0b30256)) (q (w 0x81407483bd08e6 0x13fc298842b0562 0x23c1ad80a909fa 0x34c06882dd002a) (w 0x24a047c2150256 0x6c1de82d703fe 0x1eb41f783f301d2 0x141c286859d022a))) (q (q (w 0x88c10a808f0a02 0x174429d882d0982 0x4ac059808d0026 0x12bc3124013871a) (w 0x10cc02b408d88a2 0x1ac441783b90872 0x1ef4114866b08fe 0x128c132800d04fe)) (q (w 0x201c0fe8921069a 0x221c0ce81f90ffa 0x15e0f481cf0396 0x15c403816f0c65) (w 0x3fc182804f0042 0x33c3228195024e 0x4ac459812b027e 0x181c22685f880af))))) (q (q (q (q (w 0x166a047c7fd025e 0x24e1dd80b108aa 0x49a047c127011e 0x23c09b40938126) (w 0xe7204bc4e3011f 0x21b415440a980ea 0x25c22682a703da 0x80416884550162)) (q (w 0x113405882a703da 0x33e04b82d108aa 0x34633681310e0d 0x4be125834f01b9) (w 0x235202dc05b0551 0x66c17180ef0696 0x12c1c080cf05a2 0x12bc080813301a2))) (q (q (w 0x2b40978461056a 0x79c09c803700ba 0x26408e862d09c6 0x27443383a4825f) (w 0xd8c19480c30fd2 0x27605680dd07c6 0x30e19481630f3d 0x79c088851f0505)) (q (w 0xbc409740dd856a 0x2a404e818d01ba 0x2b4061807500e6 0x79c09c803700ba) (w 0x1ce08e862d09c6 0x1ce03982ab0131 0x2a4064805b0101 0x1cc1c980c501ae)))) (q (q (q (w 0x18b401b805d015a 0x47427181e70272 0x8e404d82b880b7 0x4e401b805d00b6) (w 0x4740f384e30c5a 0x16e1c08872806f 0x7ca02ec1a50769 0x1b42039c209089a)) (q (w 0x2cc44240818c52 0x16a422882988133 0x8dc04c409b872e 0x26c1d3409983fa) (w 0x5ac3b4873f0606 0x1ebc19b409d88a2 0x60c19140a990ae 0x13c42cc82df111e))) (q (q (w 0x30e1df869b0eca 0x72c1148165043d 0x95c132819d053a 0x7f429d854710ae) (w 0xc4c0c18118818b 0x166421483f1083a 0x4d425e40c989e2 0x3242aa85d1052a)) (q (w 0x15c046861c8193 0xb6c2b08420811b 0x12fc2af840d02a6 0x17042e48477097a) (w 0x7f447885370a6a 0x8dc3aa80cd091e 0x5f448287530d6a 0x7a422786e30c46))))))) (q (q (q (q (q (q (w 0x4ec126834c81af 0x2cc06b8569009e 0x47409380ff0cc2 0x234311804f0042) (w 0x35c046890c81af 0xd140fa8448811b 0x35c187849281af 0xbcc22540d784fe)) (q (w 0x2404003800d01ae 0x12bc1fc833d0016 0x1d2a06bc08d023a 0x3763218633024a) (w 0x237406b808d048e 0x42404640ff811a 0x91c16180d701fe 0x35e06b808d01ba))) (q (q (w 0x24e09080930e95 0x3fe06b808f0ad1 0x3a049c1f10125 0x2432003c0070016) (w 0x4840468093075a 0x3fc06b808f01ae 0x3e337874c8017 0x242a046c0d10ea9)) (q (w 0x12bc00740d180ae 0x2e00582d108a2 0x3e1688451001d 0xb4206bc8170161) (w 0x7b405840ff889a 0x44622a82d08213 0xfcc169801d0129 0xfc06084d7098a)))) (q (q (q (w 0x16642bf84950b5e 0xfe0fe88ab0a76 0xabc1b982d307e5 0x42a093c3cd088e) (w 0x62c1e983110626 0x4be0fe82248217 0xdb209ac63d0161 0xce40758301062a)) (q (w 0x18c209bc7450e4a 0x19dc0094139863a 0xe8407583fd0616 0x15f40c8827b05ce) (w 0xbdc01f40138672 0x14ec2cc825f07a6 0x1cf436386e111e2 0x20ca009c0130d0a))) (q (q (w 0xdd201fc40f082a 0x34c11183ef002a 0x39c283853d0b26 0x1f8c2da85810af2) (w 0xf7405840158d42 0xcb43c183dc81a7 0x4fe1b780b08277 0xcc0c584f50231)) (q (w 0x5a41f385248067 0x5be3c7873a82c7 0x23c4050c28b0141 0x57c1348376831b) (w 0x46405f83e70856 0x16742ab85150592 0x10241f980e501ce 0x1b2c1a985f3064a))))) (q (q (q (q (w 0x1b6205fc6c30ce6 0x30432786dd0066 0x62c20986b88067 0x13cc0c685b082bf) (w 0x4ba0c6c5570a7a 0x66c378412f8182 0x87437086dd0c9e 0x65606089288323)) (q (w 0x4de06081370ddd 0x1aba003c00d000d 0x2fc36a419b87da 0x87435f86bd0fe2) (w 0x19ac2ee860a817f 0x149c26e41a58dde 0x30410886c283e3 0xc9402d858283e7))) (q (q (w 0x21202dc6d50be6 0x1443b741ff8a42 0x7a419e830e80a3 0x8463e68760840b) (w 0x40608084030605 0x1b543bd826d10ad 0xacc1d342158e0a 0x1ba4038421f8ea6)) (q (w 0x322038c4550162 0x9d4074838b0712 0x17141d3869104e6 0x1c4378848f077e) (w 0x1b6437786bd0936 0x102c37186e50cee 0x1ba4201407188b2 0x115405880c98606)))) (q (q (q (w 0x10fc0bf81fe81d3 0x30c2aa853b052a 0x2a4442826904ce 0x1d9436b81fd0466) (w 0x11541d383bf0d36 0x9b405440c381d6 0x30c3aa86c903ff 0xefc1d340c381d6)) (q (w 0x30c37d87070447 0x1c407580e9043e 0x72a038c40b0962 0x7b40ba8171068a) (w 0xc5c18a85948187 0x8406080470752 0x118419c80eb0186 0x4cc271864507a2))) (q (q (w 0x115405880710016 0x1b8c019821c808f 0x11e023804a8067 0x1c636482230dad) (w 0x38c2188447053d 0x2a416d83550bb6 0x1f642e2854f017a 0x17ec2c6826d0052)) (q (w 0x8cc0648747091e 0x1cf434284b10d8e 0xbac02587450dc2 0x115405880470df2) (w 0x1c941e086c2808f 0x17ec39340c98dea 0x1bd436e87250d86 0x3a6257821c81c7)))))) (q (q (q (q (q (w 0x19240fe8171892a 0x11c36e84430d86 0x72e1c0819482eb 0xb4402584b102e9) (w 0x2040b84047808e 0x11c07586d10ace 0xaec0744081889a 0x1c8439281718d86)) (q (w 0x11c25886950102 0x11c17780470ad2 0x20402383e08103 0x5d407f808082eb) (w 0x143c25c83d68103 0x3fe0ca86af092a 0x12c02380810ffd 0xc7c1e683f0808f))) (q (q (w 0x5d615e81a28103 0xae416a836106cd 0x87e10381db036e 0x4544478431088d) (w 0x16641f885ed0c02 0xc4c03680650a1a 0x16c43da854d0aaa 0x224c0d1422384da)) (q (w 0x68e22081f707be 0x71c2d1801f07cd 0x11e423a824f02a6 0x39c07283b10666) (w 0x143408b87b501be 0xa4c2a685e50a5a 0x15dc093821a838f 0x95408984310b4a)))) (q (q (q (w 0xf240e3806b0386 0x176c2cc84cf0772 0x155429f85790bca 0xe7c149854d0a9e) (w 0x10ec2d5406b84da 0x12bc01941278842 0xf02019c4b10d7a 0xf7c31a86e70f82)) (q (w 0x99413584df0772 0xc9407e41c78882 0xee40ba821c81fb 0x37c07e83f10d72) (w 0x44c11040fd822e 0xd4c0fe82330152 0x88605e83e682eb 0x39c33e84570d86))) (q (q (w 0x1ed408b80fd0122 0x143429a859902ea 0x71c149854d0aaa 0x1d8c22084590816) (w 0x12c40dd86e90e96 0x110442081d30066 0x18ea048c047040e 0x11541dc87190fa2)) (q (w 0x68c18e88930416 0x74c04880b103ee 0x11c10384411082 0x6bc02c40918066) (w 0x94403d808109ee 0x14fc27d85990306 0x15342a9855501ce 0x9b42d881a50f6a))))) (q (q (q (q (w 0x1dec0fe83250246 0x1a5c36a860b072a 0x1ec17f83f080b3 0x10c427d8599083e) (w 0x154c2aa838b0712 0x203c14a8141017a 0x18342e982330786 0x1ee36b869b0eca)) (q (w 0x15d420385a30435 0xac420f841902ba 0x39c1e483ff086a 0x19c42668081111e) (w 0x17942ed8599022e 0x15342a785550a1a 0x1ec136848f0b62 0x7fc089822280f7))) (q (q (w 0x16403d8353047a 0x1ee072822080b3 0x9b422b853f008a 0x15340fe81ff0b1a) (w 0x38c36186490e4e 0x102c02c867d0e4a 0x18202cc047073e 0x151c27384f10306)) (q (w 0x7740ec80a10456 0x67c1f3852880c3 0x1ec4091c0bd01fb 0x39c07280610b1a) (w 0x1dec0fe81d9034a 0x1a5c36a860b072a 0x208c04240618ec2 0x3a2042c5250366)))) (q (q (q (w 0x1b5c0fe82330b5e 0x1fc411d87868283 0x9b425884af017e 0x10ec04240bf8066) (w 0x61c16d814f0356 0x1ec43c385c507fa 0x2fc0fe82330052 0x102c0a0826d091e)) (q (w 0x24422c805900c2 0x163205fc4b10066 0x8f411981ff0226 0x16403080bf06a6) (w 0x12c4019809108b2 0x115c073807a817f 0x192439381ff0b1a 0x18405f867d0d86))) (q (q (w 0x12c422c840b00b2 0xa7a02cc0910066 0x153c1aa82db0bb6 0x1e1c2e2802900c3) (w 0x123c0fe85fb04e2 0x1b24289806504da 0x1d4c38c85ff0eaa 0x75c035407b8e92)) (q (w 0x19f42fc82090e4e 0x1ec02c84550e36 0xe7c20580330122 0x49a02cc4b1008e) (w 0x1714014838b030e 0x1d8a035c48f0f0e 0x1c9422a80b10dd2 0x2c437481c880f7)))))))) (q (q (q (q (q (q (q (w 0x1ec05486c308aa 0xd8413283b101be 0xafc15c884909be 0x1ee103844105f2) (w 0x1b419082c50635 0x54c2d183e70876 0xecc19982e508f6 0x10d2048c3b90762)) (q (w 0xfc41ab81b10642 0x2443eb84cf0d52 0x176c2cc82510102 0x39429f85710bca) (w 0x153c2aa80df01ce 0x7f42d880430a9a 0x244268404384da 0x15cc2e185d9036a))) (q (q (w 0x15142a1853f03c2 0x7f40c280a10456 0x39407380df04da 0x16340d581228123) (w 0x39c07280910f62 0xcfa048c04303fa 0x16942bb83c902a6 0xc4c05c83e907e2)) (q (w 0x45444e806900da 0x13c42cc85c3022e 0x24410a85470a86 0x1dec34b8761073e) (w 0x1c9422a86d503fa 0x168c2ba821a80db 0x65c21d82b10702 0x19c4040888f0792)))) (q (q (q (w 0x17942ed878b0b32 0x15342a785510aaa 0x1372040c48f0d96 0x12bc10e87f1032e) (w 0x177c2cc878b111e 0x7840da84cd0bc2 0x21fc2d8858f030a 0x1b5c136848f0102)) (q (w 0xe7c20586cb0ce6 0x14d445580e88103 0x8cc0fe82950a9a 0x7840be869c8123) (w 0x1e422c826904ce 0x21205fc7650d36 0x7c0bf81ab07ce 0x14fc3d588f104a2))) (q (q (w 0x2fc19b854d0a6a 0x7f420580e701ca 0x7e3b2869b0466 0x45c12d806901f9) (w 0x14ec29b84f10a82 0x2f40f0817f087e 0x221413482670172 0x1d94048801f0152)) (q (w 0x7f403c84590d36 0xfa4223401f8466 0x53c05e838b07fa 0xa42e280e701ca) (w 0x7fc3d8858d0f0e 0x8cc00f826d091e 0x1b422a808103fa 0x16403c803300f6))))) (q (q (q (q (w 0x102c02384590962 0xe2c1e68094803f 0x171407380bd0b9a 0x7fc2c685e50f0e) (w 0x1c9c2a681fd04da 0x38c36186490412 0x1b400f871b0cfa 0x1ec03c84590816)) (q (w 0x11c25880590066 0x17140708060803f 0x7fc2fd87870052 0x1b24289826d091e) (w 0x7c3a487530eaa 0x12c402c803300f6 0x2d200fc047073e 0x5c2014c01f089a))) (q (q (w 0xa439087250962 0x12c00f8569003e 0xe04060815e803f 0x12c435f84af043a) (w 0x7c37a86fb0e0a 0x191406183ea803f 0x16ec00f82d109c6 0xa600f82d10262)) (q (w 0xdf2019c6e90e95 0x12fc0d5808505fa 0x61c3388251099a 0xa5c136848f051e) (w 0x15342e48033011a 0x1d3c05885410bb6 0x113422a85370a6a 0x8428981fd1156)))) (q (q (q (w 0x4cc20582d10052 0x1a24005846107a2 0x12c00f81310e92 0x15e42cc82ac8053) (w 0x10f426585d90bc2 0x203407781ed08d6 0x12c401080c1019e 0xa9c2478425065e)) (q (w 0xd2c1ef844d0e0e 0x1bec1c084e30772 0xce37a800b0266 0xe9202cc3c50df9) (w 0x16406780ef0156 0x1bec2718645023a 0xa4382832b0066 0x1bd41638047003e))) (q (q (w 0xf2a00fc04b0052 0x215c26e826f045a 0x143416985410b26 0x17a43f1888b0a1e) (w 0x3041c080e10b3e 0xce066821c8053 0x11e00f816b0605 0xf1c07d81d3043d)) (q (w 0x441fa803b0ca2 0x21140ce85d70d4e 0x16600f816b0966 0xcc407783ab02ad) (w 0xd1404185ef03ce 0x82c42482b506c2 0x2114103805907be 0x5ac0d4844100ba)))))) (q (q (q (q (q (w 0x7c05d8881003e 0xa040ed4047808e 0x17600f80ba80b3 0x1d8c2eb81c708b9) (w 0x1640e981e703da 0xc0c0d480470432 0x7c0b58845033a 0x104353405980ba)) (q (w 0x211402c834503ce 0x11c00f816b0352 0x11e00f87688083 0x43c07140418082) (w 0xe042ab821d0966 0x17143dc85e30466 0x9b4353848f0ce2 0x83a02cc0bb0b52))) (q (q (w 0x8a411f861d018e 0x87400883810f0e 0xec0b984b3000a 0x9b42b780b10bae) (w 0x1aa002c0bb0b52 0x1a3436780430466 0x4613684510eae 0x7f420885350f55)) (q (w 0x1c7c361804d0a9a 0x26c002801101c6 0x175c247826d00b2 0x7c05d85a90d4e) (w 0x1602384590082 0x1dba008c7fb0521 0xca002c01f000a 0x1d405840338182)))) (q (q (q (w 0x8cc08786488077 0x155c41a889e8083 0x1ae43cc859d091a 0xe040208631063a) (w 0x175c22080cd043a 0x1da400f8005015e 0x7c2d4801f0d4e 0x13606f8252808f)) (q (w 0x1b0a02cc0050199 0x16410e82c1015e 0x9b4002809b074e 0x3ac02384c90d4e) (w 0x175c02e801f102a 0x1341ac4059803e 0x33410e81f30702 0x175c05780410b1e))) (q (q (w 0x11c02c86a704da 0x1dbc00f800500ba 0x4c42eb4005803e 0x7c3b78005003e) (w 0x11e218841e800b 0x13622084451081 0x8940c0814d02c5 0x1660fe88f101ca)) (q (w 0x8c17b841907a9 0xfcc1f7833505a6 0x176444821106e6 0xb4c17b804704ad) (w 0xfcc26e81c102ce 0x1f7c2c9812f06e6 0x143419a854109de 0x1a8c444850f0a22))))) (q (q (q (q (w 0x11e1c081fd0182 0x14ec278857f0735 0x7d417d82250696 0x18ec0238067038a) (w 0xa406081fd0702 0x1c6c33e86c30e4a 0xa602784550be2 0x18d42f980e10811)) (q (w 0x13c1dd82430586 0xb3c213845a808f 0x32c02d83470402 0x1fc40bc81eb008e) (w 0x172023c04f0d86 0x1f7c2c9812f0302 0x1444286878b09de 0x7f406086a305d2))) (q (q (w 0x14ec2cc824080b7 0x39407380590002 0x742dc82248003 0x814193401b8036) (w 0x404c888b0c3a 0x2c41ed867d0e42 0x7f4205805b0036 0x1aac1db40018182)) (q (w 0x73c0e680df0836 0x6e06081eb00c6 0x17c00d80010d31 0xa4058840b00b6) (w 0xeec0a580628003 0x1c94226877303d6 0x304000862b0702 0x87401480b1008e)))) (q (q (q (w 0x30420983f28003 0x1b7435e864f0316 0x610e804f0002 0x145a00dc04f0d91) (w 0x11412b8217035a 0x5a4291842f01ce 0xdcc0a680230302 0x13bc3ef8211025e)) (q (w 0x144419d85410f16 0x1a8c44482e90a1e 0xb0a00ec1fd0182 0x135c2ff86230452) (w 0x15a418c806507ee 0x30400e87190ea6 0xeec320401d9216 0x7ac03180e10c56))) (q (q (w 0x242c058801d0ad2 0x6e10e801b0182 0x1444239878b10c9 0x304351888905d2) (w 0x6c371401d846e 0x12c257840b0002 0x188411b80128003 0x18dc07583810776)) (q (w 0x13c0f58063116a 0x36441640138182 0x108a00dc48f046e 0x95a011c145061a) (w 0x72c07440298386 0x1b7436187250e2e 0x402780b108aa 0x7ac0808070808f))))))) (q (q (q (q (q (q (w 0x1b0c0bc86c70d8a 0x6540744059809e 0x4177804700b2 0x3a41c0813680b7) (w 0x4023805900b6 0x4c074405b8d2a 0x11c02d800100b2 0x12bc08081908027)) (q (w 0x11c02d81eb0026 0x4da009c04b0002 0x3a407581fd01fe 0x402786c90e76) (w 0x12c00986e30026 0x7a400340018946 0x4e08e82a303c6 0x474183813d000d))) (q (q (w 0x2d4226861d000f 0x2c400085690256 0xd7401a40478be2 0x47411883b10cfe) (w 0xd605683e50016 0x13c42a080290235 0xa6a014c53b0a6e 0x8a40e081c508a6)) (q (w 0xa601488f1025e 0x7bc15c803501be 0x7d431d82fb0696 0x1c6430e808f024a) (w 0x4cc060811d01a2 0x13c01081fd0016 0x402380b108aa 0x30408e8028806b)))) (q (q (q (w 0x840fe800b0266 0x5bc0498029809e 0x2c40008047012e 0x110c0144059806a) (w 0x115401a805903ea 0xa600080470162 0x9440ce88eb061d 0x99447885370a82)) (q (w 0x7ac00982a10452 0x30408e81fd0052 0x2c099804f0042 0xf3a005c0470002) (w 0x2c3718305000e 0x1da4000c04b0002 0xfd41dd8350800f 0x86059800b8002))) (q (q (w 0x10cc47980770399 0x8741c183b7061e 0x16a400d86a7094a 0x7ac420804d0016) (w 0x1b7c146802101be 0xa6003800102d6 0x205201ac27f00fd 0x1a9a023c0eb0002)) (q (w 0xd412485a90036 0xa41fa800b069a 0x1c0f58021008e 0xfc00a40218002) (w 0x42c38f871b0cfa 0x2c3538383046e 0x36c066821d0002 0x2e00380210066))))) (q (q (q (q (w 0x210410482350b51 0x5ac1468285009a 0x541618350802b 0x1294401826503d6) (w 0x6437340158002 0x16a41dd814907e2 0x1c6c33e861d072e 0x540b5809d0606)) (q (w 0x176421f82290546 0x95c2a1853f09de 0x7340e7819d02ca 0x166410e811700be) (w 0x31406080b309e2 0x1c0f581fd00c6 0xd9200ac00b0002 0x11b423783af0866))) (q (q (w 0x89c18e83b90666 0x1a9c1c086b909ba 0x36c0f58001009e 0x26a00cc0cd043a) (w 0x1a9c0cd86b90ebe 0x14443ef8019102a 0x87444e850d0b26 0x2c00a80db019a)) (q (w 0x2e00381eb0002 0x2c02780011101 0x175a005c0010b0e 0x2e00580158002) (w 0xc3c295824704c1 0x4ac2c381eb0026 0x5400080070016 0x1c00080ba800f)))) (q (q (q (w 0xa8c17a830e8003 0x201a003c1a903d6 0x43fe400b8002 0x22a420180068027) (w 0x1844065801a800f 0x115431780b10746 0x19ac1c0866d1266 0x402786550cb6)) (q (w 0x1c25784a3043a 0x4330800b0026 0x1c00081f8800f 0x1c941cb84dc800f) (w 0x13c0038652802b 0x22a431940078002 0x4e0008013100e 0x22c11b87a70f31))) (q (q (w 0x184445e866b105e 0x5140a385eb0946 0x40058013000e 0x24cc1c080e8800f) (w 0x18bc00588bd0cd6 0x4c3368655000e 0x198400584a30002 0x5dc05840078002)) (q (w 0x4e0b680b08017 0x2c200cc1d10161 0x684058401b83ca 0xa61b480b08043) (w 0x2c2019c36b0161 0x237c058402d805a 0xfe48980b0806b 0x2c2023c1930161)))))) (q (q (q (q (q (w 0x20e4058404d91de 0xe601c80b080b3 0x2c202dc3650161 0xdec058405d854a) (w 0x12602480b080c3 0x2c2031c4010161 0xdfc058406582f6 0x1ae26a80b080d3)) (q (w 0x2c2036c2590161 0xe4405840718a32 0x1de10980b080eb 0x2c203cc9350161) (w 0x105c058407b8732 0xbe01780b080ff 0x2c2040c3090161 0x14c0584083848a))) (q (q (w 0x21607980b080a7 0x2c2045c8eb0161 0x113c0584037806e 0x23e09d80b0811b) (w 0x47402b80850c21 0x22c400380010cc2 0x402786530002 0x1e27c83488003)) (q (w 0x15e0008005100d 0x2161c081390d71 0x24626680810ad5 0x25635787cf0331) (w 0xbb40db86090689 0x25e1468441108a 0xd0421b81b10121 0x1160228251033a)))) (q (q (q (w 0x1a8c09781bd0b61 0x14fc27884ef0a9a 0x112048c5470a86 0x18740c6834f0bc6) (w 0x5ac14682190e36 0x8bc114826d03fa 0x10a022c58d0456 0x11422887570142)) (q (w 0x11640488251029e 0x3042c6812904da 0x25c2d484a5007a 0x201c10c816b03fa) (w 0x405d85d70ede 0x4007876900ae 0x116000876e8087 0x3ac04a809d0a91))) (q (q (w 0x175c40388150b52 0x12dc05d81fd008a 0x5ac021830300ae 0x36c000800f0ed2) (w 0x1ff2007c56f00ae 0x10e000800f003e 0x11041e087bf0109 0xc61c080310cda)) (q (w 0xc4022c4af0079 0x195c10c866b085a 0xdc31940318cc2 0x7c32a86610062) (w 0xc60218001001e 0x4007801f0cb5 0x7c45e803108aa 0x3c251800f0002))))) (q (q (q (q (w 0x7e2ea83fa801f 0x400284b10ca5 0x2202000c057001e 0x1600084a7001e) (w 0x600284a30001 0x3e4000400588be 0xc607b8000801f 0x201bc0f50001)) (q (w 0x9e4000404381e2 0x216076800080af 0x2048c25d0001 0x98c000409584fa) (w 0x2660b08000812f 0x204dc8550001 0xb400040218042 0x27631c8000805b))) (q (q (w 0x2050c8a70001 0x134000403f807e 0x2a60ad8000809b 0x2055c92f0001) (w 0x17400040ad8406 0x2c62ae800080bb 0x2059c3790001 0xb34000406180c2)) (q (w 0x18e0318000816b 0x2053c0a70001 0x4d4000406980d2 0x1b603680008173) (w 0x205dc20d0001 0x1bdc000407180e2 0x1de03b8000817b 0x203cc0790001)))) (q (q (q (w 0x1fc000407b80f6 0xbe017800080ff 0x2041c0830001 0xb2c000405380a6) (w 0x5e00b8000817f 0x2061c13f0001 0x23400040c581a6 0x23e0478000811b)) (q (w 0x42000c0510001 0x16a43b78041091e 0x1b427c80118d4e 0x18c048809704ca) (w 0x1060b580b5087a 0xa1c0868107010d 0x18403f405185c2 0x14411c807d07b2))) (q (q (w 0x3404d8349031e 0x2ec00480a500ea 0x42028c0c300ba 0x16a43b781a704ee) (w 0x14401b804d09f2 0x18c21e80810082 0x143b4816b016a 0x10620188448023)) (q (w 0xa4c35f889d0cad 0x1bea02ec5570a2a 0x1b243308513011e 0xf402e859d070a) (w 0x4243048041019a 0xdc03681d309f2 0x24404b826501be 0x28408180aa80db))))))))) (q (q (q (q (q (q (w 0x5440098077112a 0x26403a835f0692 0x143b4801100da 0x16c02880768023) (w 0x42401a803b0162 0x138c01b803f0072 0x1403086450656 0x46008811d0ed2)) (q (w 0x4e00280510161 0x13e414381550121 0x4c01b8031009a 0x1432f80630102) (w 0x443b480db109e 0x24402082868023 0x1402c80b306be 0x463b48011009e))) (q (q (w 0xb2009c0210059 0x4e0098021907e 0xbe469802f0151 0x4b405180550161) (w 0x2114220806902d6 0x5ac0094039800a 0x10f40f885a88027 0x9942348797007a)) (q (w 0x16c04680cd00a6 0xe400284f9014e 0x400a403f8026 0x31428684f10b26) (w 0xe400980cd007a 0x2c2000c03f1102 0x1c403e812d0092 0x16c032846f0056)))) (q (q (q (w 0x13e4003807b00c2 0x201a003c013000a 0x175c00887690002 0x6008801301b6) (w 0xb401d80a900ed 0xcac27180d7006a 0x1400980070002 0x30a000c7690022)) (q (w 0x440b5802d1086 0xd4a000c001015e 0x272003c117113a 0x222008c025004e) (w 0x11c20180d50036 0x1b22009c11d020a 0x6c0044015856e 0x30c000800d0066))) (q (q (w 0x402580050176 0x1bec04f81b88013 0x254056400d8e0e 0x21402181df004b) (w 0xf41a1867a804f 0x244257801704ca 0x1fac2a5815903be 0x1400085a10286)) (q (w 0x3e004800f0062 0x1b2433083430df5 0x1742ce83270d72 0x2b42578265007a) (w 0x1340e980df002e 0x14c02f80830012 0x4002800b0032 0xa4143402b801e))))) (q (q (q (q (w 0x134007802b015a 0x3e0028009006e 0xcc00d869f0171 0xa620180208037) (w 0x24002801b001e 0xd0c3ff401b8002 0x99402b81790ffa 0x1cc2e0838e8057)) (q (w 0x1ff408b850f05de 0x94015809103f6 0x17c02984af007a 0x6c00580030032) (w 0x2406f8001001e 0xa4c0064003800a 0x2e286854d04ca 0x2c04881fb0029))) (q (q (w 0x14342778593070a 0x622003c0070a22 0x19b4317865711ca 0x12bc01e80070ca6) (w 0x13e4084804100a6 0x37c01b804d03a6 0x14001806b0012 0x1ac00480290002)) (q (w 0xe00080050006 0x5c045840300f1 0x4c05640078002 0x840a8802f0022) (w 0xdc0428043004e 0x24003832b000e 0x542003c003000a 0x138c1958109010a)))) (q (q (q (w 0xc08e800700c2 0x402580050012 0x425180010962 0x7a001c56f0003) (w 0xcdc25e84bf05b6 0x123c119854d0b92 0x1e43d8000800b 0x322004c8b10001)) (q (w 0x46422a850d0a9a 0x3606080448017 0xc00080170016 0xf14211400b8012) (w 0x4005806f00ce 0xc25180090006 0x2005c0010be2 0x2c003400f8be2))) (q (q (w 0x461c3801c8017 0x8c31d856d0e31 0x44286861d0b26 0x1c94257803d0d46) (w 0x440584550e4e 0xc005800f0946 0x14340ea80048023 0x1c6c14481190976)) (q (w 0x214c392800d0cfa 0x128c00884550e4e 0x2c001840b0002 0x4458800f08b2) (w 0x362518002800b 0x4637a86490fcd 0x2dc1c382370809 0x187419e84228027)))))) (q (q (w 0x12bc01e80110026 0x82439281c5037e 0x2c001806f001a 0x22c4000800500ce) (w 0xc25880070002 0x1e4058000800b 0x48408f833d01b9 0x2f404980be8017)) (q (w 0x14003811d0016 0xa240884007801e 0x240028001000e 0x30096) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h86 h90 h95 h97 h103 h112 h117 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2548191 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1256,(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z400,(R (R Z1547 u86 86) u90 90),(R u123 Z2942 123),Z3995⟩,⟨Z694,(R u34 Z1924 34),Z3432,Z4075⟩,⟨(R u18 Z972 18),Z2229,Z3724,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1364 u31 31) u59 59),Z2670,Z3930⟩,⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),(R u127 (R u123 Z3045 123) 127),Z4018⟩,⟨Z779,Z2016,Z3498,(R Z4110 u103 103)⟩,⟨Z1063,Z2285,Z3767,Z1063⟩⟩,⟨⟨(R u1 Z206 1),Z1425,(R u117 Z2781 117),(R Z3952 u112 112)⟩,⟨Z531,Z1746,(R (R Z3096 u59 59) u64 64),Z4036⟩,⟨Z797,Z2091,Z3591,Z4129⟩,⟨(R u55 Z1142 55),Z2333,Z3835,(R u55 Z1142 55)⟩⟩,⟨⟨Z305,(R (R Z1497 u95 95) u125 125),(R u55 Z2869 55),(R (R Z3972 u79 79) u112 112)⟩,⟨Z621,(R u98 Z1837 98),Z3317,Z4055⟩,⟨(R u82 Z901 82),(R u98 Z2151 98),Z3637,Z4149⟩,⟨Z1205,Z2374,Z3878,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1274,(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨Z406,Z1606,Z2958,(R Z3999 u112 112)⟩,⟨Z714,(R u98 Z1942 98),Z3451,(R Z4079 u103 103)⟩,⟨(R u18 Z985 18),Z2235,Z3737,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1394,Z2691,Z3937⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3055 123) 127),Z4023⟩,⟨Z783,Z2029,Z3524,Z4114⟩,⟨(R Z1070 u86 86),(R (R Z2302 u47 47) u61 61),Z3795,(R Z1070 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z1438,(R Z2805 u86 86),Z3958⟩,⟨Z547,Z1763,Z3177,(R Z4041 u112 112)⟩,⟨Z820,(R Z2112 u97 97),Z3596,(R Z4133 u112 112)⟩,⟨Z1161,Z2341,Z3858,Z1161⟩⟩,⟨⟨Z315,Z1502,(R (R Z2907 u119 119) u128 128),(R Z3978 u79 79)⟩,⟨Z633,Z1867,Z3325,Z4059⟩,⟨Z940,(R u98 Z2161 98),Z3644,Z4154⟩,⟨Z1216,Z2450,Z3896,Z1216⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R u55 Z2601 55),(R Z3919 u79 79)⟩,⟨(R u1 Z417 1),(R (R Z1629 u31 31) u64 64),Z2968,Z4010⟩,⟨Z720,(R u55 Z1964 55),Z3463,Z4095⟩,⟨(R u82 Z1000 82),Z2252,Z3756,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1400,(R u117 Z2733 117),Z3942⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3062 123) 127),Z4027⟩,⟨Z787,(R (R Z2059 u103 103) u112 112),Z3553,Z4118⟩,⟨(R u18 Z1083 18),(R (R Z2325 u111 111) u125 125),Z3813,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2823 55) 63),(R Z3963 u79 79)⟩,⟨Z588,Z1799,(R (R Z3201 u61 61) u64 64),Z4046⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2122 34),Z3616,(R Z4138 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2345,Z3863,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z323,Z1510,Z2912,Z3982⟩,⟨Z652,(R (R Z1900 u97 97) u103 103),Z3337,Z4064⟩,⟨Z952,(R (R Z2193 u47 47) u59 59),Z3680,Z4162⟩,⟨Z1226,(R (R Z2459 u47 47) u64 64),Z3900,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1341,(R u123 Z2628 123),Z3925⟩,⟨(R u65 Z441 65),Z1646,Z2978,Z4014⟩,⟨(R (R Z749 u31 31) u47 47),(R u55 Z1977 55),Z3489,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 Z1011 82),Z2265,Z3762,(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1406,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3946⟩,⟨Z524,(R u98 Z1739 98),Z3087,Z4032⟩,⟨Z793,Z2076,Z3575,Z4123⟩,⟨(R u18 Z1095 18),Z2329,Z3823,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1481,Z2859,(R Z3967 u79 79)⟩,⟨Z614,(R u34 Z1812 34),(R (R Z3224 u125 125) u128 128),Z4050⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2135 34),Z3620,Z4142⟩,⟨Z1196,Z2362,Z3873,Z1196⟩⟩,⟨⟨Z353,Z1529,(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨Z664,(R u34 Z1917 34),Z3385,Z4069⟩,⟨Z964,Z2223,Z3716,Z4166⟩,⟨(R Z1231 u86 86),(R Z2538 u97 97),(R Z3906 u103 103),(R Z1231 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1259,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z403,(R (R Z1548 u86 86) u90 90),Z2948,Z3996⟩,⟨Z695,(R u98 Z1932 98),Z3434,Z4076⟩,⟨(R u18 Z974 18),Z2230,Z3730,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u31 31) u59 59),Z2678,(R Z3931 u112 112)⟩,⟨(R u65 Z450 65),(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3049 123) 127),Z4019⟩,⟨Z780,Z2019,Z3500,(R Z4111 u103 103)⟩,⟨(R u117 Z1064 117),(R (R Z2297 u47 47) u61 61),Z3773,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1426,(R u117 Z2782 117),Z3954⟩,⟨Z541,Z1751,(R u123 Z3105 123),(R Z4038 u103 103)⟩,⟨Z814,Z2097,Z3593,Z4130⟩,⟨(R u55 Z1145 55),Z2335,Z3837,(R u55 Z1145 55)⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z2898,(R Z3974 u79 79)⟩,⟨Z622,(R u98 Z1839 98),Z3318,(R Z4056 u112 112)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u98 Z2154 98),Z3639,Z4150⟩,⟨Z1213,Z2375,Z3879,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,Z2594,Z3916⟩,⟨(R u1 Z408 1),Z1617,(R Z2963 u125 125),(R Z4000 u112 112)⟩,⟨Z716,(R u98 Z1943 98),Z3456,Z4081⟩,⟨(R u82 Z997 82),Z2240,Z3739,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1395,Z2692,Z3938⟩,⟨Z486,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3056 123) 127),Z4024⟩,⟨Z784,Z2031,Z3525,(R Z4115 u112 112)⟩,⟨(R u18 Z1077 18),Z2309,Z3799,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1440,(R u63 (R u55 Z2811 55) 63),Z3959⟩,⟨Z548,Z1769,(R (R Z3198 u61 61) u64 64),Z4042⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2114 u97 97),Z3613,(R Z4134 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2342,Z3859,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1503,(R Z2908 u119 119),(R Z3979 u79 79)⟩,⟨Z634,(R Z1875 u53 53),Z3327,Z4061⟩,⟨Z948,(R u98 Z2163 98),Z3651,Z4155⟩,⟨Z1217,Z2453,(R Z3897 u79 79),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1296 18),(R u55 Z2606 55),Z3922⟩,⟨(R u1 Z423 1),(R (R Z1630 u31 31) u64 64),Z2969,Z4011⟩,⟨Z735,(R u55 Z1968 55),Z3465,Z4097⟩,⟨(R u82 Z1007 82),Z2253,Z3758,(R u82 Z1007 82)⟩⟩,⟨⟨Z159,Z1401,(R u117 Z2736 117),Z3943⟩,⟨Z518,(R u98 Z1735 98),(R u127 (R u123 Z3063 123) 127),Z4028⟩,⟨Z790,Z2064,Z3560,Z4120⟩,⟨(R u18 Z1088 18),(R (R Z2326 u111 111) u125 125),Z3816,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),(R Z3964 u79 79)⟩,⟨Z590,(R u34 Z1800 34),Z3220,Z4047⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2126 34),Z3617,(R Z4139 u112 112)⟩,⟨Z1182,Z2351,Z3864,Z1182⟩⟩,⟨⟨Z329,Z1513,Z2922,Z3983⟩,⟨Z653,Z1905,Z3339,Z4065⟩,⟨Z960,(R (R Z2195 u47 47) u59 59),Z3684,Z4163⟩,⟨Z1227,(R (R Z2460 u47 47) u64 64),Z3901,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1344,(R u123 Z2629 123),Z3926⟩,⟨(R u65 Z443 65),(R Z1653 u95 95),Z2992,Z4015⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1980 u47 47),Z3491,(R Z4106 u103 103)⟩,⟨Z1021,Z2269,Z3763,Z1021⟩⟩,⟨⟨Z194,Z1407,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z525,(R u98 Z1740 98),(R (R Z3092 u59 59) u64 64),Z4033⟩,⟨Z794,Z2080,Z3578,(R Z4124 u112 112)⟩,⟨Z1129,Z2330,Z3824,Z1129⟩⟩,⟨⟨Z275,Z1490,(R u55 Z2863 55),(R (R Z3969 u79 79) u103 103)⟩,⟨Z615,(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2137 34),Z3632,Z4146⟩,⟨Z1197,Z2363,Z3874,Z1197⟩⟩,⟨⟨Z377,Z1530,(R (R Z2938 u59 59) u61 61),Z3988⟩,⟨(R Z665 u79 79),(R u34 Z1918 34),Z3395,(R Z4070 u112 112)⟩,⟨Z967,Z2224,Z3718,Z4167⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),Z3907,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1260,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z404,(R (R Z1551 u86 86) u90 90),(R u123 Z2952 123),Z3997⟩,⟨Z703,(R u98 Z1936 98),Z3437,Z4077⟩,⟨(R u18 Z981 18),Z2231,Z3733,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1367 u31 31) u59 59),Z2679,Z3934⟩,⟨(R u65 Z452 65),(R Z1658 u128 128),(R u127 (R u123 Z3050 123) 127),Z4020⟩,⟨Z781,Z2020,Z3505,(R Z4112 u103 103)⟩,⟨(R u117 Z1065 117),(R (R Z2299 u47 47) u61 61),Z3774,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1428,(R u117 Z2787 117),Z3955⟩,⟨Z542,Z1753,Z3111,Z4039⟩,⟨Z815,Z2102,Z3594,Z4131⟩,⟨(R u55 Z1148 55),Z2337,Z3840,(R u55 Z1148 55)⟩⟩,⟨⟨Z309,Z1500,Z2901,(R Z3975 u79 79)⟩,⟨Z630,Z1852,Z3319,Z4057⟩,⟨Z917,(R u98 Z2157 98),Z3641,Z4151⟩,⟨Z1214,(R Z2377 u112 112),Z3881,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1285 u90 90),(R u55 Z2595 55),Z3917⟩,⟨(R u1 Z411 1),Z1618,Z2965,Z4005⟩,⟨Z717,(R u98 Z1948 98),Z3460,(R Z4085 u112 112)⟩,⟨(R u82 Z998 82),Z2242,Z3741,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1398,Z2697,Z3939⟩,⟨Z498,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3057 123) 127),(R Z4025 u112 112)⟩,⟨Z785,Z2053,Z3536,Z4116⟩,⟨(R u18 Z1081 18),Z2311,Z3800,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1444 u90 90),(R u63 (R u55 Z2814 55) 63),Z3960⟩,⟨(R Z564 u79 79),Z1782,(R (R Z3199 u61 61) u64 64),Z4043⟩,⟨(R u18 (R u1 Z833 1) 18),Z2117,Z3614,(R Z4135 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2343,Z3860,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1504,(R (R Z2909 u119 119) u128 128),(R Z3980 u79 79)⟩,⟨Z650,(R u117 Z1886 117),Z3328,Z4062⟩,⟨Z949,Z2170,Z3661,Z4156⟩,⟨Z1218,(R (R Z2456 u47 47) u64 64),Z3898,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1297 18),(R u55 Z2613 55),Z3923⟩,⟨(R u1 Z424 1),(R (R Z1631 u31 31) u64 64),Z2971,Z4012⟩,⟨(R (R Z747 u31 31) u47 47),(R u55 Z1970 55),Z3467,(R Z4103 u103 103)⟩,⟨(R u82 Z1009 82),Z2257,Z3759,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,Z1403,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3944⟩,⟨Z519,(R u98 Z1736 98),(R u123 Z3068 123),Z4030⟩,⟨Z791,Z2067,Z3572,Z4121⟩,⟨(R u18 Z1089 18),(R Z2327 u125 125),Z3817,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2826 55) 63),(R Z3965 u79 79)⟩,⟨Z612,(R u34 Z1810 34),Z3221,Z4048⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2128 34),Z3618,(R Z4140 u112 112)⟩,⟨Z1187,Z2354,Z3866,Z1187⟩⟩,⟨⟨Z332,Z1515,(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨Z654,(R u34 Z1906 34),Z3341,(R Z4067 u103 103)⟩,⟨Z961,(R (R Z2196 u47 47) u59 59),Z3703,Z4164⟩,⟨Z1228,Z2488,Z3903,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1362 u31 31),(R Z2643 u119 119),(R Z3928 u103 103)⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),Z3003,Z4016⟩,⟨Z777,Z2011,Z3495,(R Z4107 u103 103)⟩,⟨Z1023,(R Z2270 u112 112),Z3764,Z1023⟩⟩,⟨⟨(R u1 Z195 1),Z1412,Z2753,Z3950⟩,⟨Z529,(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4034⟩,⟨Z795,Z2083,Z3579,Z4125⟩,⟨Z1135,Z2331,Z3830,Z1135⟩⟩,⟨⟨Z288,(R (R Z1495 u95 95) u125 125),(R u55 Z2865 55),(R Z3970 u79 79)⟩,⟨Z617,(R u34 Z1815 34),(R (R Z3226 u125 125) u128 128),(R Z4053 u103 103)⟩,⟨(R u18 Z886 18),(R u98 Z2145 98),Z3633,Z4147⟩,⟨Z1199,Z2364,Z3875,Z1199⟩⟩,⟨⟨Z388,Z1536,(R u123 Z2940 123),(R Z3993 u103 103)⟩,⟨(R Z666 u79 79),(R u34 Z1922 34),Z3412,Z4072⟩,⟨Z970,Z2226,Z3719,Z970⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3908,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1273,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨Z405,(R (R Z1552 u86 86) u90 90),(R u123 Z2953 123),Z3998⟩,⟨Z713,(R u98 Z1937 98),Z3439,Z4078⟩,⟨(R u18 Z983 18),Z2233,Z3735,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1388 u95 95),Z2680,Z3936⟩,⟨(R Z483 u2 2),(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3051 123) 127),(R Z4022 u103 103)⟩,⟨Z782,Z2021,Z3521,(R Z4113 u103 103)⟩,⟨(R u117 Z1069 117),(R (R Z2300 u47 47) u61 61),Z3794,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1437,Z2793,Z3957⟩,⟨Z546,Z1754,(R Z3123 u128 128),Z4040⟩,⟨Z817,Z2103,Z3595,Z4132⟩,⟨(R Z1150 u31 31),Z2339,Z3854,(R Z1150 u31 31)⟩⟩,⟨⟨Z310,Z1501,(R (R Z2906 u119 119) u128 128),(R Z3977 u79 79)⟩,⟨Z632,Z1854,Z3321,Z4058⟩,⟨Z934,(R u98 Z2160 98),Z3642,Z4152⟩,⟨Z1215,Z2448,Z3895,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1286 u90 90),(R u55 Z2600 55),Z3918⟩,⟨(R u1 Z414 1),(R (R Z1628 u31 31) u64 64),Z2966,Z4006⟩,⟨Z719,(R u55 Z1961 55),Z3462,Z4091⟩,⟨(R u82 Z999 82),Z2247,Z3745,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1399,(R u117 Z2732 117),(R Z3940 u79 79)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1719 34),(R u127 (R u123 Z3061 123) 127),Z4026⟩,⟨Z786,Z2056,Z3546,Z4117⟩,⟨(R u18 Z1082 18),(R (R Z2323 u111 111) u125 125),Z3810,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1464,(R u63 (R u55 Z2815 55) 63),(R Z3962 u79 79)⟩,⟨Z565,(R (R Z1794 u97 97) u103 103),(R (R Z3200 u61 61) u64 64),Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2119 34),Z3615,(R Z4137 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2344,Z3861,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z320,Z1508,(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z651,(R u117 Z1898 117),Z3333,Z4063⟩,⟨Z950,(R (R Z2191 u47 47) u59 59),Z3670,Z4157⟩,⟨Z1225,(R (R Z2458 u47 47) u64 64),Z3899,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1299 18),(R u123 Z2622 123),Z3924⟩,⟨(R u1 Z426 1),Z1644,Z2972,Z4013⟩,⟨(R (R Z748 u31 31) u47 47),(R u55 Z1974 55),Z3488,(R Z4104 u103 103)⟩,⟨(R u82 Z1010 82),Z2258,Z3760,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,Z1404,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3945⟩,⟨Z522,(R u98 Z1737 98),Z3071,Z4031⟩,⟨Z792,Z2070,Z3574,Z4122⟩,⟨(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3820,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1473 u31 31) u61 61),(R u55 (R Z2829 u53 53) 55),(R Z3966 u79 79)⟩,⟨Z613,(R u34 Z1811 34),Z3223,Z4049⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2131 34),Z3619,Z4141⟩,⟨Z1190,Z2361,Z3868,Z1190⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1516,(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨Z663,(R u34 Z1916 34),Z3372,Z4068⟩,⟨Z962,(R u123 Z2204 123),Z3706,Z4165⟩,⟨(R Z1229 u86 86),(R Z2511 u53 53),Z3904,(R Z1229 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1363 u31 31) u59 59),Z2647,Z3929⟩,⟨(R u65 Z447 65),(R (R Z1655 u95 95) u128 128),(R Z3015 u90 90),Z4017⟩,⟨Z778,Z2013,Z3496,(R Z4108 u103 103)⟩,⟨(R Z1046 u53 53),Z2276,Z3765,(R Z1046 u53 53)⟩⟩,⟨⟨(R u1 Z205 1),Z1413,(R Z2776 u53 53),Z3951⟩,⟨Z530,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3094 u59 59) u64 64),Z4035⟩,⟨Z796,Z2086,Z3589,Z4127⟩,⟨(R u55 Z1139 55),Z2332,Z3833,(R u55 Z1139 55)⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),(R u55 Z2866 55),(R Z3971 u79 79)⟩,⟨Z618,(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),Z4054⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),Z3635,Z4148⟩,⟨Z1200,Z2365,Z3876,Z1200⟩⟩,⟨⟨Z395,Z1542,(R u123 Z2941 123),(R Z3994 u103 103)⟩,⟨Z671,(R u34 Z1923 34),Z3417,Z4073⟩,⟨(R u18 Z971 18),Z2228,Z3722,(R u18 Z971 18)⟩,⟨Z1251,(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112),Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
