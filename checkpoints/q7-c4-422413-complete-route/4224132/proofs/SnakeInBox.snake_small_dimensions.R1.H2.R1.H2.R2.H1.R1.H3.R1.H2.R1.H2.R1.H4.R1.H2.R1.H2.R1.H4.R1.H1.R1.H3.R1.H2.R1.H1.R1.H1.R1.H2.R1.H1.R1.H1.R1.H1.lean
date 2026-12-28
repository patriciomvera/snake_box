import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2550660 : Store4 := (node (node (node (node (node (lf 9799024774) (lf 995415378645057692) (lf 9799024774) (lf 9799024774)) (node (lf 88521156264080) (lf 139104597278908) (lf 88521156264080) (lf 88521156264080)) (lf 1532083) (lf 119860459298954)) (node (node (lf 3154255887) (lf 130857723248810) (lf 3154255887) (lf 3154255887)) (node (lf 1400875) (lf 3522875) (lf 1400875) (lf 1400875)) (lf 103366643826858) (lf 114912656949392)) (node (node (lf 1253527) (lf 16175194287) (lf 1253527) (lf 1253527)) (node (lf 12684992653) (lf 3342709) (lf 12684992653) (lf 12684992653)) (lf 139100906021021) (lf 122060287918230)) (node (node (lf 121508719730843) (lf 2007157) (lf 121508719730843) (lf 121508719730843)) (node (lf 106114751783057) (lf 1523770) (lf 106114751783057) (lf 106114751783057)) (lf 12953452704) (lf 999920078253867162))) (node (node (node (lf 13356032135) (lf 193520221224992) (lf 13356032135) (lf 13356032135)) (node (lf 1482921) (lf 3350935) (lf 1482921) (lf 1482921)) (lf 7852204085) (lf 15906480331)) (node (node (lf 12013707411) (lf 1941613) (lf 12013707411) (lf 12013707411)) (node (lf 12550791339) (lf 3522881) (lf 12550791339) (lf 12550791339)) (lf 1548349) (lf 14698569875)) (node (node (lf 7969714099905612644488) (lf 1657386792259289136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1360113478899417126) (lf 3416479) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 139101174472877) (lf 1777753)) (node (node (lf 8117414157133615939724) (lf 2007221) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 132504104607917) (lf 2064508) (lf 132504104607917) (lf 132504104607917)) (lf 14228750536) (lf 8389369947))) (node (node (node (lf 10403045515) (lf 860199) (lf 10403045515) (lf 10403045515)) (node (lf 11745435815) (lf 3178789) (lf 11745435815) (lf 11745435815)) (lf 16443220149) (lf 15906480269)) (node (node (lf 7748434236364146507923) (lf 16175177901) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 3408225) (lf 1417261) (lf 1417261)) (lf 68723839311925) (lf 14832836821)) (node (node (lf 102814874558611) (lf 1085498367919390896) (lf 102814874558611) (lf 102814874558611)) (node (lf 1071953480082866318) (lf 3383707) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 9298010295745849426076) (lf 14564270233)) (node (node (lf 2214830097) (lf 1999064) (lf 2214830097) (lf 2214830097)) (lf 132503030800529) (lf 15638012103) (lf 139103053766869))) (node (node (node (lf 13624369291) (lf 132506789159081) (lf 13624369291) (lf 13624369291)) (node (lf 11879653543) (lf 3506479) (lf 11879653543) (lf 11879653543)) (lf 1360022) (lf 925777)) (node (node (lf 954862087250813074) (lf 139104396091565) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11611234445) (lf 3539297) (lf 11611234445) (lf 11611234445)) (lf 106115557187741) (lf 14564352151)) (node (node (lf 120409073868939) (lf 16443400371) (lf 120409073868939) (lf 120409073868939)) (node (lf 62125695688721) (lf 1245208) (lf 62125695688721) (lf 62125695688721)) (lf 1441187618913386528) (lf 1558296054712647706)) (node (node (lf 4362346513) (lf 1711436585662906428) (lf 4362346513) (lf 4362346513)) (lf 168228769128466) (lf 15638143177) (lf 139103053766813)))) (node (node (node (node (lf 10134610055) (lf 1135028616763703452) (lf 10134610055) (lf 10134610055)) (node (lf 105563922038928) (lf 139104060407996) (lf 105563922038928) (lf 105563922038928)) (lf 1466515) (lf 1679437)) (node (node (lf 7674566190327676371080) (lf 130857723052202) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11745468587) (lf 3375425) (lf 11745468587) (lf 11745468587)) (lf 103366643826842) (lf 1728595)) (node (node (lf 1237139) (lf 1958063) (lf 1237139) (lf 1237139)) (node (lf 15906349229) (lf 3252619) (lf 15906349229) (lf 15906349229)) (lf 106115557138589) (lf 118761350283414)) (node (node (lf 121508719763613) (lf 204517015191604) (lf 121508719763613) (lf 121508719763613)) (node (lf 132504104607919) (lf 1572928) (lf 132504104607919) (lf 132504104607919)) (lf 1679561) (lf 999920078253801626))) (node (node (node (lf 84122371432583) (lf 193520221159456) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482925) (lf 3482023) (lf 1482925) (lf 1482925)) (lf 12685058227) (lf 13758980237)) (node (node (lf 10403111059) (lf 1639371844329504812) (lf 10403111059) (lf 10403111059)) (node (lf 11745452171) (lf 3359055) (lf 11745452171) (lf 11745452171)) (lf 35738222026781) (lf 1728659)) (node (node (lf 972861642219094152) (lf 132507057660081) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1360113478899417102) (lf 3473789) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 139101174472861) (lf 1777877)) (node (node (lf 8117414155484147122316) (lf 16980549813) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 132503030833297) (lf 13423403142) (lf 6241869853))) (node (node (node (lf 11476787339) (lf 1908841) (lf 11476787339) (lf 11476787339)) (node (lf 11342766215) (lf 3227941) (lf 11342766215) (lf 11342766215)) (lf 1098981675319574676) (lf 183623811153934)) (node (node (lf 1220629) (lf 16980484301) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 3473761) (lf 7315267629) (lf 7315267629)) (lf 68723839311901) (lf 16443449557)) (node (node (lf 120407060603027) (lf 1085498367650955440) (lf 120407060603027) (lf 120407060603027)) (node (lf 1071953480082833550) (lf 1179664) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 9298023808193998979228) (lf 1777817)) (node (node (lf 4362346525) (lf 1900760) (lf 4362346525) (lf 4362346525)) (lf 132504104607889) (lf 13490512009) (lf 121510733455517))) (node (node (node (lf 13624500363) (lf 131957033337000) (lf 13624500363) (lf 13624500363)) (node (lf 11342766217) (lf 3522863) (lf 11342766217) (lf 11342766217)) (lf 1414163272303001642) (lf 663569)) (node (node (lf 954862087519248530) (lf 139104127393965) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218155) (lf 3244397) (lf 15906218155) (lf 15906218155)) (lf 139101174472891) (lf 14967054487)) (node (node (lf 981870491076804746) (lf 16376414418) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106114751783085) (lf 1277980) (lf 106114751783085) (lf 106114751783085)) (lf 12953551024) (lf 1558296054712582170)) (node (node (lf 88521223381137) (lf 1711436585126035516) (lf 88521223381137) (lf 88521223381137)) (lf 12550840499) (lf 1663051) (lf 139103053717661)))) (node (node (node (node (lf 11208417415) (lf 1135028616763637916) (lf 11208417415) (lf 11208417415)) (node (lf 160532187676712) (lf 1958111) (lf 160532187676712) (lf 160532187676712)) (lf 12550824083) (lf 14027432139)) (node (node (lf 7674638256168252833928) (lf 129757540335786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550774955) (lf 3473729) (lf 12550774955) (lf 12550774955)) (lf 103366643761306) (lf 1745107)) (node (node (lf 1237127) (lf 1657386792527921232) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 3187075) (lf 15906218125) (lf 15906218125)) (lf 139101174472885) (lf 122060287819926)) (node (node (lf 8117288054694580748428) (lf 2072821) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 132503030849681) (lf 1785946) (lf 132503030849681) (lf 132503030849681)) (lf 1745097) (lf 999919527894007962))) (node (node (node (lf 110511187435657) (lf 193519952724000) (lf 110511187435657) (lf 110511187435657)) (node (lf 12081004712) (lf 3547567) (lf 12081004712) (lf 12081004712)) (lf 12148170901) (lf 14832771277)) (node (node (lf 12013723795) (lf 16980517101) (lf 12013723795) (lf 12013723795)) (node (lf 12550758539) (lf 3359067) (lf 12550758539) (lf 12550758539)) (lf 68723839311931) (lf 7852433491)) (node (node (lf 972865490711134344) (lf 1085498367919587536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1360113478899384334) (lf 3506557) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 139100905906333) (lf 14564368537)) (node (node (lf 1318945) (lf 16443580633) (lf 1318945) (lf 1318945)) (lf 106114751733905) (lf 14027399367) (lf 68725718605853))) (node (node (node (lf 13624270987) (lf 16175145161) (lf 13624270987) (lf 13624270987)) (node (lf 95668787273862) (lf 3326245) (lf 95668787273862) (lf 95668787273862)) (lf 1458342) (lf 183623811121166)) (node (node (lf 86321931657363) (lf 16980484269) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 3490145) (lf 11879686315) (lf 11879686315)) (lf 106115557187765) (lf 16443482325)) (node (node (lf 102814874558603) (lf 16443531475) (lf 102814874558603) (lf 102814874558603)) (node (lf 1450033) (lf 131951059927056) (lf 1450033) (lf 1450033)) (lf 1581121) (lf 1794139)) (node (node (lf 2214797329) (lf 2072701) (lf 2214797329) (lf 2214797329)) (lf 8855234388183685070992) (lf 14564335817) (lf 139103053766861))) (node (node (node (lf 86321394720907) (lf 16040878251) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637749927) (lf 3162419) (lf 15637749927) (lf 15637749927)) (lf 1414163272303001626) (lf 7583965201)) (node (node (lf 10268893331) (lf 1135039063399170220) (lf 10268893331) (lf 10268893331)) (node (lf 12685025453) (lf 3457393) (lf 12685025453) (lf 12685025453)) (lf 139100906021045) (lf 14967005335)) (node (node (lf 981886983751221386) (lf 16376283314) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 132503030849709) (lf 138548935098396) (lf 132503030849709) (lf 132503030849709)) (lf 12953551008) (lf 999920078253867210)) (node (node (lf 106113677893785) (lf 139104597410012) (lf 106113677893785) (lf 106113677893785)) (lf 1482931) (lf 13758980235) (lf 139103053652125)))) (node (node (node (node (lf 13355901063) (lf 1827035) (lf 13355901063) (lf 13355901063)) (node (lf 1417385) (lf 1949918) (lf 1417385) (lf 1417385)) (lf 3825639475) (lf 14832738507)) (node (node (lf 3422773267) (lf 130857051963562) (lf 3422773267) (lf 3422773267)) (node (lf 11611234443) (lf 3506497) (lf 11611234443) (lf 11611234443)) (lf 102816283967642) (lf 1794259)) (node (node (lf 1253401) (lf 1657386792527724592) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3391869) (lf 1433647) (lf 1433647)) (lf 106115557073053) (lf 122059885166742)) (node (node (lf 8117414157133615939732) (lf 2007253) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106114751766673) (lf 1966192) (lf 106114751766673) (lf 106114751766673)) (lf 1745101) (lf 1810525))) (node (node (node (lf 13624254603) (lf 860231) (lf 13624254603) (lf 13624254603)) (node (lf 1368103) (lf 3391773) (lf 1368103) (lf 1368103)) (lf 16443154611) (lf 15906611405)) (node (node (lf 14161207443) (lf 16175177933) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654346) (lf 3375457) (lf 837765199746654346) (lf 837765199746654346)) (lf 68723570860061) (lf 14832804051)) (node (node (lf 50031738724379) (lf 1085498367919587504) (lf 50031738724379) (lf 50031738724379)) (node (lf 1071953480082866342) (lf 3539325) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 9298023808194401697964) (lf 1777865)) (node (node (lf 2214830105) (lf 1999080) (lf 2214830105) (lf 2214830105)) (lf 132504104607913) (lf 14564270279) (lf 8389369885))) (node (node (node (lf 11476885643) (lf 16175145129) (lf 11476885643) (lf 11476885643)) (node (lf 3825606697) (lf 3359023) (lf 3825606697) (lf 3825606697)) (lf 1458326) (lf 1712209)) (node (node (lf 99516339658901) (lf 139104396091597) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 3514795) (lf 12684992683) (lf 12684992683)) (lf 106115557187757) (lf 14967054547)) (node (node (lf 120407060603019) (lf 16443531443) (lf 120407060603019) (lf 120407060603019)) (node (lf 62126769446959) (lf 138548129792016) (lf 62126769446959) (lf 62126769446959)) (lf 1441187618913452064) (lf 1558296054712647754)) (node (node (lf 4362346521) (lf 1711436585663037532) (lf 4362346521) (lf 4362346521)) (lf 1466419) (lf 15638077641) (lf 121510733389981))) (node (node (node (lf 112710479126669) (lf 130857723248842) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815465) (lf 3391803) (lf 15637815465) (lf 15637815465)) (lf 1414163272302936090) (lf 132505178579089)) (node (node (lf 10268893319) (lf 1974511) (lf 10268893319) (lf 10268893319)) (node (lf 15906250925) (lf 3506545) (lf 15906250925) (lf 15906250925)) (lf 103916399599773) (lf 122060287918278)) (node (node (lf 85837127663781805736280084) (lf 15168323762) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106114751783081) (lf 1425454) (lf 106114751783081) (lf 106114751783081)) (lf 106115489988768) (lf 8191345281055680184474)) (node (node (lf 106113677893777) (lf 139104597409980) (lf 106113677893777) (lf 106113677893777)) (lf 12550824083) (lf 14698504331) (lf 1135028616763703500)))))
set_option maxRecDepth 65536 in
private def p2550660 : Prog := (q (q (q (q (q (q (q (q (w 0xa8a175c17502d1 0xa3415442a385a2 0x7460e881688553 0x214bc2a3052d) (w 0xb1414e4105820a 0x3e604280f90522 0x88a148c0090129 0x8c414ec0d1002a)) (q (w 0x932151c0a301ba 0x74c13942c5845a 0xb1c16482b085db 0xad2178c20b05df) (w 0xbd615382f3856e 0xb4415642f78416 0xa7a17cc2af055b 0x7340e8429f8592))) (q (q (w 0x74617a8158839b 0x57a14dc28d0535 0x7d40b442f581b6 0xb1e16482c685f7) (w 0xa5217ec09d0119 0x9c2144c0850512 0x2d4090429584ca 0xbf217fc13702b6)) (q (w 0xbf6138827304d2 0xc0609180170241 0xea155c2d10555 0x3ec090403b821a) (w 0x5e4129410d826a 0xa2c15e42d182ea 0x2dc06182228607 0xa3614682a0860b)))) (q (q (q (w 0x89a150c22904f5 0x682183c0170032 0x5de127825102ee 0x560098015044d) (w 0xa2e15e828b0549 0xbea152c22d04f9 0x69c0f241f183e2 0xaf60d8816883cb)) (q (w 0x9ba17dc09f04e5 0x40409343098426 0xc360e882088617 0x80e10181670409) (w 0xafa102c19d0419 0x40408b42b7856e 0x10c0228000857f 0xc46080825e861f))) (q (q (w 0x572189c0c304f9 0xadc15a431580fa 0xade0cc8244856b 0x6fa18bc0ad0615) (w 0x1c0e0431982d6 0x7241394007837e 0xc6600383188637 0x25218ec199048d)) (q (w 0x25608a8117000a 0x9f218fc0450231 0x5ec111427d84ca 0x87412f43218142) (w 0xc9604e821a8647 0xc9e13480fd04b9 0xa1a0cfc19f04a1 0x81c1434329847e))))) (q (q (q (q (w 0x87c00d81808657 0x1408a401b8442 0xa401d432d822e 0xee10381e48053) (w 0x2120f2c2410545 0xb2414740858526 0x21616180848483 0x972147c18f04a1)) (q (w 0x8f20d1c0f70346 0x98413840bb8176 0xa8e039830c8527 0x7ee0fd81fd02d1) (w 0x712115c2bb0455 0x8fc16242bb8082 0xb1617782088587 0xa402542c984f2))) (q (q (w 0x12e09582a28053 0x4ae09b80a50249 0x5a2151c1010229 0x5820f9c1f703e6) (w 0x63c05d42ef81e6 0x5a205dc21f044e 0xbaa197c1cf0396 0x55a175c1b1031a)) (q (w 0x4b40ac4331825a 0xcd610b82728667 0x9f219bc26904e1 0x6240ee433983e2) (w 0x7d413e433b831e 0x81c19d832e83eb 0x7d619781f5034e 0x86a19dc1010129)))) (q (q (q (w 0x8bc0b4433d813e 0x8c40758250867f 0x91e15a82468683 0x3e21a1c1970585) (w 0x61c15e40f9820e 0x6ac02181c0820f 0x694133825a857b 0x91415a820c868b)) (q (w 0xd1e15a8248848b 0x8121a4c26b04e1 0x20cec19d048e 0x2017c005005e) (w 0xbdc1994017802e 0x42413c420583d2 0x12a084c13102ae 0xbe40eb404b83d6))) (q (q (w 0x6240c041318412 0xb6a0abc2270442 0xa6c065407180e2 0xb400041d78142) (w 0x7040b7816a848f 0x63c100416f838e 0xbe6140827f05ef 0x8f214bc2970191)) (q (w 0xb4419f434b8186 0x8840c48226867f 0x8601082d28313 0xb6a122c1990489) (w 0xd2c092434d80e6 0x882092c1890442 0x2dc091434b817e 0x7ac16e434f824e)))))) (q (q (q (q (q (w 0x8b412742dd83d2 0xd4e121815686a3 0xa821aac26504fd 0x2a41a942a1858e) (w 0xc00280d28153 0x46408a8247050a 0x6340f882008007 0xc92100c1b503f6)) (q (w 0xc96137827102f2 0x78e0bf805703c5 0x82a0b3c1670341 0x3c404641a18332) (w 0x3402440eb81d6 0xd4e09d815a81e3 0x80613f82010505 0xc121abc23f04a1))) (q (q (w 0x9fa0edc1db02f6 0x4f6116826b027a 0xcd41acc2eb0585 0xd0c106435b842e) (w 0x93a1a1c2a705e6 0x1cc0ac80d5047e 0xa0c094814105b6 0x5041a6834280e7)) (q (w 0x724116828300e6 0x462039c21706b6 0x3bc1a941418376 0x23419a807305c6) (w 0x8b413f4073827a 0xcd41a4808c827b 0xd0e13682a4845b 0xb8c02580d506ad)))) (q (q (q (w 0x5a411b827f028a 0xbac0d882e505b6 0x2341a181f103f6 0xb8410b821504da) (w 0x12e11681c900e6 0x1ce02583590459 0x4a403c81d10419 0x5d40cb81c90402)) (q (w 0x3bc12582d305c6 0xd4416180d501d6 0x12c116808d047e 0x12c13582a48097) (w 0x1e4169404b80e6 0x1e60f482e480e7 0x5d60f782f104f1 0x7460df81710631))) (q (q (w 0x56a0f8c243050d 0x33a100c0db0292 0x5d417440138026 0x4a4088808d0402) (w 0x50c04640cf84c2 0x2ac14e4111828e 0x4e00980d28157 0x66c06583210325)) (q (w 0x34e16f82d30042 0x5d607780e90119 0x9cc13781b3067d 0x6fc0b882728327) (w 0x3dc130811282e3 0x17c08e82790066 0x4bc120829f058e 0x17e0cc820c8067))))) (q (q (q (q (w 0xd42039c07305c5 0x90c0554113847e 0x4be0e781708157 0x6020b8c19b05ad) (w 0xc9408c4181830a 0x8840c4823c8367 0x16e015805a837f 0x45a116c02b0245)) (q (w 0x26415142378082 0x3b407d808c8483 0x40409040fb81ce 0xa8c00281168497) (w 0xd2c0df40058202 0x36606c82d284db 0xc8a021c043022d 0x6ec14380ad005e))) (q (q (w 0x23408b809d04e6 0xb22017c137026a 0x9bc03681c904c2 0xb940f6816104e6) (w 0x49c015800100b2 0xb6c0948117005e 0x24c09d82e90272 0x4d4046809d0132)) (q (w 0xbe0808115026e 0x46202cc3130501 0x85c08941278122 0x9ac046411381de) (w 0x56c0748113027a 0x5140a4808c8273 0x44e08981390277 0xb6a09cc26504dd)))) (q (q (q (w 0x35c0ac404f809e 0x5160c8823c827b 0x57a0a4c10104b9 0x21411541ed81ce) (w 0x50e0a18314810b 0xa02115c07f02c1 0x63c0b4425d84ca 0x9e214ec25105a2)) (q (w 0x6c414e429f83d2 0x2d405f8222853b 0x46c01380f8854b 0x4c0014027823e) (w 0x4e40bc833c8007 0x64c1274013852a 0x46e071809481f3 0x3e208fc0ad0001))) (q (q (w 0x30c11040f9842e 0x93e0f782da8327 0xb0e0cd819905a9 0x682164c0d70639) (w 0xb8a15ac2c9056a 0xd1c0d042d181ae 0xba216ac0d70332 0x79c105407980f2)) (q (w 0x27414881c285af 0xbb4138811904b2 0x70e0e98041046e 0xa0a087c10f0119) (w 0x5360a681fd0476 0x7f6180832d0001 0x55a11dc2850681 0x8bc0cf4157850a))))))) (q (q (q (q (q (q (w 0x304032419f850a 0x95c13740c1829e 0x27c05a808c8523 0x36606c82e6816b) (w 0xa60208029046d 0x22e044808b01e9 0xb4a16bc2d70505 0xa84128407180e2)) (q (w 0xbc608580948543 0x4de09a81370119 0x45a03bc07705b1 0x48c180805b80b6) (w 0x56c0ae808101f6 0xb6403782da8603 0x56c079808080df 0x8b40fe40f382ba))) (q (q (w 0x56c07d81fd822e 0x9fc0e582f681f7 0x23413582710502 0x56c04080e701da) (w 0x72e0e1820702ba 0x4e4135c09d0281 0x72c09d827f852a 0x1fc0f6413b818e)) (q (w 0x8e407481768397 0x52c142814d0396 0x2fc16182d6829b 0x5720a6c14b029a) (w 0xaac069417780da 0x53415c82af0536 0x1fc142808d017e 0x52c0ad80d502ba)))) (q (q (q (w 0x72e0dd8272829b 0x53404c809f0232 0x22a0a6c14b02b6 0x56c03f814d0226) (w 0x31c09d814b02ba 0xb8c09d814b02ee 0x4ee10382e48117 0x83410481e902e1)) (q (w 0x9841978270829b 0x2fc13b80f5045e 0xba40f480d30452 0xa6c06a8285018e) (w 0xb1c15782ab0572 0x43c08d41718562 0x82a074c27101d2 0x3a4087c2c300f2))) (q (q (w 0x3a60ea814d0392 0x1b403f813b02e2 0x68208dc15b02ba 0x5c617482e7049e) (w 0xba416d80330119 0xac416e82e1009e 0x204073813b02e2 0x56c036811b01e6)) (q (w 0xce06381c302ba 0x672073c2c30419 0xb4c17380d30452 0xaac14d8285018e) (w 0xc6c07382b9055e 0x35407680ef013e 0xcc0ae815b00da 0x3a403f83008067))))) (q (q (q (q (w 0x31c0e1813b03aa 0x34e0ad815d0066 0x2073c1d70219 0x3fc02a808f063e) (w 0x3d417f812b019a 0x8404080e702ea 0xa6c06381c301f6 0xae40ad80d502ba)) (q (w 0x56a066c03301a6 0x5dc01980cd0482 0x65c12881708067 0x33616e82850416) (w 0xab4170804f03b5 0x4ec16e80cd055e 0x2340a380bd0186 0xcc063828505e2))) (q (q (w 0x1ba066c033026e 0x31c0e180cd0222 0x3b411540cd8066 0x9c4135826e81a7) (w 0xb1c14f82e881cf 0x85c08740e98562 0x3a40a681c904e6 0x4ec0ea80e704c2)) (q (w 0xcc066812901a6 0x39c017815081cf 0xcc06680870112 0x1d603a82d88067) (w 0x1bc06980e785a6 0x31c0e180cd0066 0xbba019c08b05c6 0xcc194407f80fe)))) (q (q (q (w 0x240b7408b82aa 0x202004c119038e 0x5440ae815b01da 0x86a040c0870112) (w 0x336138826f039e 0x89406180bf02b5 0x8ac04040bf814e 0x6340ff408181da)) (q (w 0x3b6132832481d3 0x45404a809902b5 0x924107819481df 0x36617380d90042) (w 0x91c0b4817d017d 0x234004812f008a 0x9a4133825904ae 0x36404080cd012a))) (q (q (w 0x11c0aa8033018e 0xaac18182e70332 0x834040c2af0566 0x22e04582e70332) (w 0xb4c0ae80d30221 0x1d6036806f00ea 0xc62045c0470116 0x85c10a809504b2)) (q (w 0xb9c04081a0817f 0x7241398271017e 0x31c0aa80330116 0x1e40d381d08103) (w 0x22c0e482730102 0x11c03a81550066 0x22e027811c8103 0xae419c828d05ca)))))) (q (q (q (q (q (w 0x664122820d0452 0x4a40a580f705c2 0x7240bc815b022a 0xa5400980ed0612) (w 0xb9c03a82650272 0x4e04080470226 0x48408b802b002d 0x404002802f0246)) (q (w 0x51c04640138026 0x58200bc3150286 0x5e03e8017013e 0xa2004c0410011) (w 0x70408c81a50136 0x96413840298082 0x2604a81d30012 0x4c16c801705d9))) (q (q (w 0x74c0148008802f 0x55401980c7002e 0x512004c01305b2 0xb41164013818a) (w 0xe1428002802f 0xb7a014c16502cd 0x51c17a402d8486 0x240f882de805f)) (q (w 0x51c06d815a808f 0x2060d381dc80fb 0xb8a021c0ff0085 0xb44064407780ee) (w 0x7a4162829e8137 0x31614b8158817f 0x782064c34d05c5 0x6ac12f40cd83f2)))) (q (q (q (w 0xa407440d38206 0x58c0b281fe8053 0x35415082b081b3 0xb4c0cd82050416) (w 0xa60f38029025a 0x7fc074c1b504e1 0x394194819f01db 0x85c118808c81cb)) (q (w 0x3ce11f825304a2 0x3ac079818d01d9 0xa611f8029066e 0x1cc03b80e50385) (w 0xa617282e30052 0x396076818d051d 0xa4072833702e9 0x922014c2e9047e))) (q (q (w 0xb7c04d80d70422 0xb9c12180a10332 0x26e12a80bb044a 0xb9c0d0823700ed) (w 0xc6414280bb04ae 0xa6c18182f30136 0xb2c166818f030e 0x6d413c81ff059e)) (q (w 0x79c01480d904c2 0xb8a014c2e304e2 0xb7a014c029025a 0x87c12180098012) (w 0x26e138831904aa 0x57a05dc2fb02c1 0x1f417e40e5854a 0x18e031811501de))))) (q (q (q (q (w 0x2ec046811101c9 0x87c12b828500c6 0x63c0c3809b050a 0x9c4074816904d2) (w 0xba4014820301b2 0x18e11f829c8053 0x21411180d70059 0x25c05980270142)) (q (w 0xb1c198810904f6 0xae415882a9051a 0x60c0968209061a 0x79c0e48187031e) (w 0x7fc0e9807705c6 0x11c016c0290362 0x26e12b81b2810b 0xbcc10440b3822e))) (q (q (w 0xb7c01080cb0532 0x18c07380d501c6 0x2cc0e481e700fe 0x87c11180a1005a) (w 0xbac083818f03a6 0x6ec10180d903fe 0xa40d88085050a 0xf4024402185d2)) (q (w 0x6641734029806a 0x12614a8020805b 0x13c04581a303b1 0xabc15682b9051a) (w 0x7240378209009f 0xb9409481d304ca 0x8413281b105f2 0x73c0fd804903ce)))) (q (q (q (w 0x45a010c0210092 0x40418880498372 0x6bc0da814880c7 0xc6412a827080ff) (w 0x8601082e0810b 0xaf4022811f0449 0xc2a022c2bf010a 0x18c10e824b00c2)) (q (w 0x3641018287008a 0x1fc0ff8187031e 0x14021811e808b 0x61c02282850446) (w 0x8403f81ff031e 0x52402482948087 0x10c01082650202 0x10e09982788043))) (q (q (w 0xa52022c01d00c9 0x61400d404983ea 0x2440014061843e 0xa1405181928007) (w 0x1960f4820880c7 0x1fe09e828b0591 0xb8a042c07b01e1 0x22e03c82e705aa)) (q (w 0xa1405683070249 0x2b400b80008167 0x5e046810d026a 0xcb400b809d0395) (w 0x40408a82ff022e 0xa141958020802f 0x2b606f8002813b 0x1b40b080e100e1)))))))) (q (q (q (q (q (q (w 0xb2017c06d005e 0x1c6142819704a2 0x82c067804f0275 0x1f406d808700e2) (w 0xb840f780c30252 0x1f416d820105d2 0x36c00b815b005e 0xbe07e8116802f)) (q (w 0xbe01781bd064d 0x2b401780170119 0x24c15140098012 0x1c606680c8802f) (w 0x96a03ec2070101 0x24023408184ca 0x9f411c804a8013 0x4e2023c1a105ce))) (q (q (w 0x12c17382b70426 0x9f412e82290186 0x7ac02382b30606 0xb82023c2e505b6) (w 0x9c402781b70292 0x7ac03280bf04c2 0xb8c099820705ca 0x10a025c2db0012)) (q (w 0x10e15882c70526 0xcd4169823b0119 0x82c17381970336 0x72419b80430342) (w 0x7ac00482e30096 0x1bc04e804705d2 0x10e10382e505b6 0x37412881810445)))) (q (q (q (w 0x11e11880a303ca 0x6a025c0b30151 0x9b4068404f847a 0x2d41264015802a) (w 0x624117806104a2 0x196060806680c3 0xb84174820505c5 0x4c00d406f85ca)) (q (w 0x62c10f4013803e 0x9ca00fc2850322 0x5c0464093865e 0x2cc0ab8001014a) (w 0x2a60358042802f 0x2bc0a7801f060e 0x2404e8285009e 0x34c00b81c30072))) (q (q (w 0x2a200fc207068a 0x2dc05380b900ba 0x70c01c809d003e 0x81c1a280d3002e) (w 0x3c06180a8802f 0x55c1138221060e 0x70c01c8017037e 0xd1404e8207050a)) (q (w 0xc1c02e400f81a6 0x7e031814e802f 0x194041801300d5 0xd1404e80390086) (w 0x7c14280d3002e 0x2400782070096 0x28c00a81568027 0x4c0208127011a))))) (q (q (q (q (w 0x3e1038285001e 0xd140b482190125 0x18400d8231011a 0x3e103800f050a) (w 0x4e19a80990281 0xa52008c01100b9 0x3e0078081036e 0x4fc182801900b5)) (q (w 0x81c14280a50242 0x560468101069e 0xa0c05e80ab0129 0x95c08b830f046a) (w 0x4c200bc09d00b2 0x88c131817b035a 0x9c14480a10582 0x6404b806e8033))) (q (q (w 0x98411482710392 0xcc4084827904f6 0xac4154828d058e 0x4b4172820b0572) (w 0x6617082e305d2 0xb40cd823b05a5 0xa1403c8019032e 0x81c00b80770162)) (q (w 0x660818236802f 0x11c020809b046d 0x5c14282070386 0x3c04680150012) (w 0x5e0e68028802b 0xa4200dc27f0029 0x2440018115013e 0x3e2001c00f002a)))) (q (q (q (w 0x3e00a82850026 0x9cc08081bb022d 0xb9c10980d700de 0xcc103808b005a) (w 0xb7c03b800f0036 0xe00480030386 0xa007c03d0061 0xac0004003805e)) (q (w 0x1c0bf81c103c2 0x1e001807d034e 0x53a009c03b0041 0x79c0d04015817a) (w 0x7e03d80448037 0x1402a80510001 0x9e0d5800e800b 0x7f2002c0050615))) (q (q (w 0x2c02640298202 0xae03a80768017 0xac01f800b00e5 0x1dc0e9800900da) (w 0x14c0ef400b8012 0x2015c0030352 0x2c001802b03c6 0x4a015c0090192)) (q (w 0x324005800100ae 0x212009c02b0012 0xf401a81f3039a 0x1dc01581f70026) (w 0x4e00480730192 0x6a4029807105d1 0xae00480c90006 0x2c015817f0001)))))) (q (q (q (q (w 0xdc00a402b8026 0x5600e801f00d2 0x7dc0f9800d002d 0x19c0858064801b) (w 0xd40d4800f001a 0x2c036817f0002 0x2403980c900ee 0x14c000400d84ea)) (q (w 0x4c015800d00ae 0x3600580090192 0x3e0b6800b02d5 0x4e00481d300ed) (w 0x4c03b80030575 0x52007c00f0012 0x5cc01280230022 0x7402081c502d6))) (q (q (w 0x8414a80190002 0x324006800b0006 0x3c03b81d300e6 0x9a006c00900da) (w 0x40828051006a 0x32403b800d0016 0x15418b40018012 0x3400480c90002)) (q (w 0x2e119827c8003 0x7c2006c0030651 0x1a001c2df0006 0x17c0d081c903ce) (w 0xa54005832e800f 0x3e063833a8017 0x2e00580490041 0x8a4179801b04f9)))) (q (q (q (w 0x4609e807f054e 0xd540f382290569 0xb9c008812904ba 0x24171401185c6) (w 0xb9417980068027 0xba41998205054e 0xb9c0cc80d70022 0x24001801305c2)) (q (w 0x404000c00d0002 0x3e0078000800f 0x2008c2a30001 0xa40004005800a) (w 0x1405080c48003 0x4a4173815301ae 0x340448087011e 0xb8c00780110002))) (w 0x24005800300ee 0x7046e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2550660 : (runProg 5 (evenMask 217) (s2550660,get4 s2550660 0) p2550660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  intro h15 h59 h79 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u107 := (R (R (R Z3970 u15 15) u43 43) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have good : Claims4 f s2550660 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z2377 u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z3226 u125 125) u128 128),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z1900 u97 97) u103 103)⟩,⟨⟨(R u39 Z310 39),(R (R u117 Z2748 117) u125 125),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1023,Z3596,Z1023,Z1023⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2059 u103 103) u112 112)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R u127 Z2841 127),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u82 Z1119 82),Z3849,(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z1536,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨Z707,Z2965,Z707,Z707⟩,⟨Z1216,(R (R Z3965 u15 15) u79 79),Z1216,Z1216⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2325 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z907 82),Z3328,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u18 Z1303 18),(R u98 Z1937 98)⟩,⟨⟨(R u65 Z440 65),Z2753,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u117 Z1064 117),Z3619,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1500,(R u107 Z2103 107)⟩,⟨⟨Z613,(R (R Z2884 u55 55) u64 64),Z613,Z613⟩,⟨(R (R Z1151 u31 31) u55 55),Z3875,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,Z1541,Z2223⟩,⟨⟨Z721,(R u124 (R u121 Z2995 121) 124),Z721,Z721⟩,⟨Z1223,(R (R Z3980 u15 15) u79 79),Z1223,Z1223⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 Z2332 48)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u59 (R u51 Z2603 51) 59),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 Z948 91),Z3488,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u82 Z1332 82),(R u98 Z1950 98)⟩,⟨⟨Z455,(R u117 Z2783 117),Z455,Z455⟩,⟨Z1076,Z3759,Z1076,Z1076⟩,Z1513,(R u98 Z2154 98)⟩,⟨⟨Z650,(R Z2909 u128 128),Z650,Z650⟩,⟨(R Z1179 u95 95),Z3881,(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z1551,(R u107 Z2258 107)⟩,⟨⟨(R u48 Z792 48),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R u48 Z792 48),(R u48 Z792 48)⟩,Z1227,(R u98 Z1828 98),Z2361⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2692,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z997 82),Z3542,(R u82 Z997 82),(R u82 Z997 82)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u48 (R u39 Z2019 39) 48)⟩,⟨⟨(R Z509 u66 66),Z2794,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u82 Z1108 82),Z3764,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z1529,(R u107 Z2200 107)⟩,⟨⟨Z664,(R u121 Z2948 121),Z664,Z664⟩,⟨Z1192,(R (R Z3919 u15 15) u79 79),Z1192,Z1192⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u48 Z797 48),(R (R Z3200 u61 61) u64 64),(R u48 Z797 48),(R u48 Z797 48)⟩,(R (R (R Z1259 u17 17) u27 27) u57 57),(R u98 Z1839 98),Z2365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z2378 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z3227 u125 125) u128 128),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,(R u121 (R u91 Z1277 91) 121),Z1905⟩,⟨⟨Z401,(R (R u117 Z2750 117) u125 125),Z401,Z401⟩,⟨(R u117 Z1053 117),Z3614,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z1496 u95 95) u125 125),Z2064⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R u127 (R u117 Z2847 117) 127),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u82 Z1120 82),Z3854,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1538,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z713,(R (R (R Z2989 u50 50) u57 57) u60 60),Z713,Z713⟩,⟨Z1217,(R (R Z3966 u15 15) u79 79),Z1217,Z1217⟩,(R u98 Z1735 98),(R Z2326 u125 125)⟩⟩,⟨⟨⟨Z172,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z172,Z172⟩,⟨(R u82 Z910 82),Z3335,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u82 Z1319 82),(R u98 Z1938 98)⟩,⟨⟨(R u65 Z443 65),(R (R Z2776 u50 50) u53 53),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u117 Z1065 117),Z3680,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1503,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R Z615 u92 92),Z2901,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3877,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1542,(R u124 (R u107 Z2252 107) 124)⟩,⟨⟨Z722,(R u124 Z3004 124),Z722,Z722⟩,Z1224,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u48 Z2333 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z951 91),Z3491,(R u91 Z951 91),(R u91 Z951 91)⟩,(R Z1337 u92 92),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨⟨Z459,(R u117 Z2787 117),Z459,Z459⟩,⟨(R u18 Z1089 18),Z3761,(R u18 Z1089 18),(R u18 Z1089 18)⟩,Z1516,(R u98 Z2157 98)⟩,⟨⟨Z651,(R Z2910 u128 128),Z651,Z651⟩,⟨(R Z1180 u95 95),(R (R Z3897 u15 15) u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z1552,(R u124 (R u107 Z2259 107) 124)⟩,⟨⟨(R u48 Z793 48),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R u48 Z793 48),(R u48 Z793 48)⟩,Z1228,(R u98 Z1829 98),Z2362⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z2696 u114 114) u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z999 82),Z3543,(R u82 Z999 82),(R u82 Z999 82)⟩,(R (R Z1469 u31 31) u61 61),(R u48 (R u39 Z2020 39) 48)⟩,⟨⟨(R Z510 u66 66),Z2799,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z1109 82),Z3813,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1530,(R u107 Z2203 107)⟩,⟨⟨(R Z666 u79 79),(R (R (R u121 Z2959 121) u123 123) u125 125),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1210,(R (R Z3940 u15 15) u79 79),Z1210,Z1210⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z814,(R (R Z3201 u61 61) u64 64),Z814,Z814⟩,(R u91 Z1262 91),Z1852,Z2374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z2379 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 Z3260 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u121 Z1280 121),(R u98 Z1932 98)⟩,⟨⟨Z405,(R (R u117 Z2751 117) u125 125),Z405,Z405⟩,⟨(R u117 Z1058 117),Z3617,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z1497 u95 95) u125 125),(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z2880 u55 55) u64 64),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u82 Z1121 82),Z3866,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z1539,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z719,(R u124 (R u121 Z2992 121) 124),Z719,Z719⟩,⟨Z1218,(R (R Z3971 u15 15) u79 79),Z1218,Z1218⟩,(R u98 Z1736 98),(R Z2328 u125 125)⟩⟩,⟨⟨⟨Z185,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z185,Z185⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3339,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R u82 Z1322 82),(R u98 Z1942 98)⟩,⟨⟨(R u65 Z446 65),(R u117 Z2781 117),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u117 Z1069 117),Z3733,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1504,(R u34 Z2125 34)⟩,⟨⟨(R Z616 u92 92),(R Z2906 u128 128),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3878,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,Z1546,(R u107 Z2253 107)⟩,⟨⟨Z777,(R u124 Z3111 124),Z777,Z777⟩,Z1225,(R u98 Z1826 98),Z2339⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u124 Z2690 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z966 u81 81) u115 115),Z3496,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨⟨Z486,(R u117 Z2788 117),Z486,Z486⟩,⟨(R u82 Z1103 82),Z3762,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1527,(R u98 Z2160 98)⟩,⟨⟨Z652,(R u121 Z2946 121),Z652,Z652⟩,⟨Z1182,Z3914,Z1182,Z1182⟩,Z1606,Z2276⟩,⟨⟨(R u48 Z795 48),Z3177,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1231,(R u98 Z1836 98),Z2363⟩⟩,⟨⟨⟨Z275,(R u117 Z2739 117),Z275,Z275⟩,⟨(R u82 Z1000 82),Z3553,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R Z1470 u31 31) u61 61),(R u48 Z2031 48)⟩,⟨⟨(R u107 Z542 107),(R Z2805 u114 114),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u82 Z1113 82),Z3829,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1533,(R u107 Z2209 107)⟩,⟨⟨(R Z670 u79 79),(R (R (R u121 Z2961 121) u123 123) u125 125),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1212,Z3960,Z1212,Z1212⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2323 u125 125)⟩,⟨⟨Z815,(R (R Z3224 u125 125) u128 128),Z815,Z815⟩,(R u121 (R u91 Z1265 91) 121),(R u117 Z1888 117),Z2375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R u127 (R u107 Z2420 107) 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z906 82),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,(R u18 Z1290 18),(R u98 Z1936 98)⟩,⟨⟨(R u1 Z423 1),(R (R u117 Z2752 117) u125 125),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u117 Z1059 117),Z3618,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z1499 u95 95) u125 125),(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨Z565,(R (R Z2883 u55 55) u64 64),Z565,Z565⟩,⟨Z1129,Z3874,Z1129,Z1129⟩,Z1540,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z720,(R u124 (R u121 Z2994 121) 124),Z720,Z720⟩,⟨Z1222,(R (R Z3977 u15 15) u79 79),Z1222,Z1222⟩,(R u98 Z1739 98),Z2329⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u59 (R u51 Z2602 51) 59),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z917,Z3452,Z917,Z917⟩,(R u82 Z1323 82),(R u98 Z1948 98)⟩,⟨⟨(R u65 Z447 65),(R u117 Z2782 117),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1070 u81 81),Z3758,(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z1510,(R u98 Z2148 98)⟩,⟨⟨Z628,(R Z2907 u128 128),Z628,Z628⟩,⟨(R Z1177 u95 95),Z3879,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z1548,(R u124 (R u107 Z2257 107) 124)⟩,⟨⟨(R u48 Z790 48),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u48 Z790 48),(R u48 Z790 48)⟩,Z1226,(R u98 Z1827 98),(R u48 Z2345 48)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u124 Z2691 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z981 18),Z3536,(R u18 Z981 18),(R u18 Z981 18)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2011⟩,⟨⟨Z497,Z2793,Z497,Z497⟩,⟨(R u82 Z1107 82),Z3763,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1528,(R u107 Z2197 107)⟩,⟨⟨Z653,(R u121 Z2947 121),Z653,Z653⟩,⟨Z1191,Z3917,Z1191,Z1191⟩,(R (R Z1629 u31 31) u64 64),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u48 Z796 48),(R (R Z3198 u61 61) u64 64),(R u48 Z796 48),(R u48 Z796 48)⟩,Z1235,(R u98 Z1837 98),Z2364⟩⟩,⟨⟨⟨Z288,(R (R u117 Z2747 117) u125 125),Z288,Z288⟩,⟨(R u82 Z1009 82),Z3591,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R Z1471 u31 31) u61 61),Z2053⟩,⟨⟨(R u107 Z547 107),(R u127 (R u117 Z2834 117) 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u82 Z1115 82),Z3831,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1534,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z694,(R (R (R u121 Z2964 121) u123 123) u125 125),Z694,Z694⟩,⟨Z1213,(R (R Z3963 u15 15) u79 79),Z1213,Z1213⟩,(R (R Z1656 u95 95) u128 128),Z2324⟩,⟨⟨Z817,(R (R Z3225 u125 125) u128 128),Z817,Z817⟩,(R u91 Z1273 91),(R u117 Z1898 117),(R Z2376 u112 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2550660 ok2550660)
