import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076969 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8389369947) (lf 141838208024582) (lf 141838208024582)) (node (lf 8117414155484147122316) (lf 139104060407996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133603213615283) (lf 1523770) (lf 133603213615283) (lf 133603213615283)) (lf 14564270279)) (node (node (lf 10403045515) (lf 23623073880) (lf 10403045515) (lf 10403045515)) (node (lf 12282306727) (lf 3326247) (lf 12282306727) (lf 12282306727)) (lf 100617327796375) (lf 663623)) (node (node (lf 10403111059) (lf 129757540335786) (lf 10403111059) (lf 10403111059)) (node (lf 1532075) (lf 3424599) (lf 1532075) (lf 1532075)) (lf 103366643826842) (lf 14564368595)) (node (node (lf 963853893275631750) (lf 16980549875) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11812520078) (lf 3391869) (lf 11812520078) (lf 11812520078)) (lf 9298023808194401697964) (lf 5973401673))) (node (node (node (lf 9799024774) (lf 8389369885) (lf 9799024774) (lf 9799024774)) (node (lf 88521223381137) (lf 3350935) (lf 88521223381137) (lf 88521223381137)) (node (lf 133603213598867) (lf 138551351017536) (lf 133603213598867) (lf 133603213598867)) (lf 1663051)) (node (node (lf 13624369291) (lf 2900067) (lf 13624369291) (lf 13624369291)) (node (lf 1499303) (lf 3424567) (lf 1499303) (lf 1499303)) (lf 100617260679318) (lf 581647)) (node (node (lf 14161240211) (lf 15906480301) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 3318163) (lf 4094042157) (lf 4094042157)) (lf 35738222026781) (lf 16443449557)) (node (node (lf 1269787) (lf 16980549813) (lf 1269787) (lf 1269787)) (node (lf 12953460909) (lf 100065222246416) (lf 12953460909) (lf 12953460909)) (lf 12953551024) (lf 14564384921))) (node (node (node (lf 11208351879) (lf 121510733389981) (lf 11208351879) (lf 11208351879)) (node (lf 434217) (lf 3490077) (lf 434217) (lf 434217)) (node (lf 1089973376486105234) (lf 2064508) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1679437)) (node (node (lf 1171471) (lf 15571108006) (lf 1171471) (lf 1171471)) (node (lf 15637749927) (lf 3506491) (lf 15637749927) (lf 15637749927)) (lf 1531963) (lf 63227757764691)) (node (node (lf 117108525703317) (lf 1666395090623021106) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 3514795) (lf 12685025453) (lf 12685025453)) (lf 106115557187757) (lf 1540279456911376406)) (node (node (lf 120407060603027) (lf 1999064) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953460881) (lf 105563317338136) (lf 12953460881) (lf 12953460881)) (lf 1745101) (lf 1558296054712582170))) (node (node (node (lf 13356032135) (lf 1135028616763703500) (lf 13356032135) (lf 13356032135)) (node (lf 1482925) (lf 3490079) (lf 1482925) (lf 1482925)) (lf 16443220149) (lf 15906480331)) (node (node (lf 79174434898054) (lf 1908905) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550774955) (lf 3178821) (lf 12550774955) (lf 12550774955)) (lf 1414162721943142426) (lf 981902380739747986)) (node (node (lf 47832447000599) (lf 134156727763122) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218125) (lf 3342709) (lf 15906218125) (lf 15906218125)) (lf 139100906021021) (lf 119311441649815)) (node (node (lf 10478164998020038606860) (lf 1711436585662906428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 102816619602099) (lf 102266795671606) (lf 102816619602099) (lf 102816619602099)) (lf 14430052551) (lf 14698569883)))) (node (node (node (node (lf 1138823) (lf 6241869853) (lf 1138823) (lf 1138823)) (node (lf 19193348118) (lf 3162371) (lf 19193348118) (lf 19193348118)) (node (lf 133602810945683) (lf 117660629778496) (lf 133602810945683) (lf 133602810945683)) (lf 15638012103)) (node (node (lf 11476787339) (lf 23623073872) (lf 11476787339) (lf 11476787339)) (node (lf 1384615) (lf 3178801) (lf 1384615) (lf 1384615)) (lf 12282380454) (lf 5436399631)) (node (node (lf 12013723795) (lf 15168258218) (lf 12013723795) (lf 12013723795)) (node (lf 1400971) (lf 3490135) (lf 1400971) (lf 1400971)) (lf 103366643761306) (lf 14832804051)) (node (node (lf 119307817394327) (lf 16443662549) (lf 119307817394327) (lf 119307817394327)) (node (lf 11409866894) (lf 3416479) (lf 11409866894) (lf 11409866894)) (lf 175926223011896) (lf 5973401625))) (node (node (node (lf 1543626759) (lf 139103053766869) (lf 1543626759) (lf 1543626759)) (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (node (lf 837769598330101906) (lf 1753174) (lf 837769598330101906) (lf 837769598330101906)) (lf 14698520779)) (node (node (lf 13624500363) (lf 1990883) (lf 13624500363) (lf 13624500363)) (node (lf 1368199) (lf 3506487) (lf 1368199) (lf 1368199)) (lf 35737953558581) (lf 663625)) (node (node (lf 14161436819) (lf 138554371571884) (lf 14161436819) (lf 14161436819)) (node (lf 11879686315) (lf 3375457) (lf 11879686315) (lf 11879686315)) (lf 68723839311931) (lf 16443482325)) (node (node (lf 3959660571) (lf 16443416757) (lf 3959660571) (lf 3959660571)) (node (lf 11879686289) (lf 102264245534736) (lf 11879686289) (lf 11879686289)) (lf 12953551008) (lf 14564368537))) (node (node (node (lf 13355835527) (lf 139103053766813) (lf 13355835527) (lf 13355835527)) (node (lf 160532187676712) (lf 3359007) (lf 160532187676712) (lf 160532187676712)) (lf 12685058227) (lf 6241787981)) (node (node (lf 139279) (lf 15570878630) (lf 139279) (lf 139279)) (node (lf 15637815465) (lf 3522875) (lf 15637815465) (lf 15637815465)) (lf 1414163272303001642) (lf 133605092925651)) (node (node (lf 1237015) (lf 134706483716275) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 3539297) (lf 15906250925) (lf 15906250925)) (lf 139101174472891) (lf 14564384979)) (node (node (lf 120409073868947) (lf 16376463576) (lf 120409073868947) (lf 120409073868947)) (node (lf 864788446778294416) (lf 1245208) (lf 864788446778294416) (lf 864788446778294416)) (lf 14228750536) (lf 14832853203))) (node (node (node (lf 900812294115631238) (lf 995415378645057692) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12081004712) (lf 3522847) (lf 12081004712) (lf 12081004712)) (lf 1499191) (lf 15906611405)) (node (node (lf 1204243) (lf 15839543498) (lf 1204243) (lf 1204243)) (node (lf 1417387) (lf 3293509) (lf 1417387) (lf 1417387)) (lf 103916399648939) (lf 1089988771796639890)) (node (node (lf 5838921751) (lf 133605831098546) (lf 5838921751) (lf 5838921751)) (node (lf 11879669927) (lf 3449251) (lf 11879669927) (lf 11879669927)) (lf 106115557138589) (lf 14430134471)) (node (node (lf 6936696433977169445004) (lf 139104597410012) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 100617462112403) (lf 105565330604086) (lf 100617462112403) (lf 100617462112403)) (lf 14430036103) (lf 14698504347)))) (node (node (node (node (lf 1204359) (lf 8389369941) (lf 1204359) (lf 1204359)) (node (lf 19193348110) (lf 3187075) (lf 19193348110) (lf 19193348110)) (node (lf 102816619585683) (lf 119859653066816) (lf 102816619585683) (lf 102816619585683)) (lf 15638143177)) (node (node (lf 13624270987) (lf 23623041104) (lf 13624270987) (lf 13624270987)) (node (lf 12282306727) (lf 3359031) (lf 12282306727) (lf 12282306727)) (lf 12282380438) (lf 663567)) (node (node (lf 14161207443) (lf 16980484301) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 3359067) (lf 1417261) (lf 1417261)) (lf 102816283967642) (lf 16443416787)) (node (node (lf 972865490711134356) (lf 16443662517) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (lf 175926223011888) (lf 14564384981))) (node (node (node (lf 9597689991) (lf 121510733455517) (lf 9597689991) (lf 9597689991)) (node (lf 106113677861009) (lf 3514795) (lf 106113677861009) (lf 106113677861009)) (node (lf 1089973376620331187) (lf 1785946) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 14698504331)) (node (node (lf 112710479126669) (lf 15638225063) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541159) (lf 3359035) (lf 3825541159) (lf 3825541159)) (lf 35737953558569) (lf 663569)) (node (node (lf 86321931657363) (lf 1990771) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 3408225) (lf 12684992683) (lf 12684992683)) (lf 68723570860061) (lf 9003002018649834406036)) (node (node (lf 6107144219) (lf 1135041812513849524) (lf 6107144219) (lf 6107144219)) (node (lf 12953460905) (lf 105562780467216) (lf 12953460905) (lf 12953460905)) (lf 12953452704) (lf 14564270233))) (node (node (node (lf 11208417415) (lf 139103053717661) (lf 11208417415) (lf 11208417415)) (node (lf 1417385) (lf 3408159) (lf 1417385) (lf 1417385)) (lf 12148170901) (lf 5436448781)) (node (node (lf 122887) (lf 15168225446) (lf 122887) (lf 122887)) (node (lf 15637749897) (lf 3350935) (lf 15637749897) (lf 15637749897)) (lf 1414163272303001626) (lf 133605092909203)) (node (node (lf 3691192343) (lf 134156727894226) (lf 3691192343) (lf 3691192343)) (node (lf 12684992653) (lf 3342691) (lf 12684992653) (lf 12684992653)) (lf 139100906021045) (lf 14564384967)) (node (node (lf 120409073868939) (lf 1900760) (lf 120409073868939) (lf 120409073868939)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (lf 5839069255) (lf 14832853195))) (node (node (node (lf 1006739467) (lf 1794263) (lf 1006739467) (lf 1006739467)) (node (lf 1368103) (lf 3309861) (lf 1368103) (lf 1368103)) (lf 1396146674501828630) (lf 15906480269)) (node (node (lf 1543675923) (lf 15839543466) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431499) (lf 3342661) (lf 102815948431499) (lf 102815948431499)) (lf 103916399648923) (lf 7852433491)) (node (node (lf 100615582834835) (lf 2007157) (lf 100615582834835) (lf 100615582834835)) (node (lf 11812552870) (lf 3187075) (lf 11812552870) (lf 11812552870)) (lf 139100905971869) (lf 1777753)) (node (node (lf 8117288054694580748428) (lf 139104597409980) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133602945179827) (lf 1490998) (lf 133602945179827) (lf 133602945179827)) (lf 117661167575174) (lf 990912328639266970)))) (node (node (node (node (lf 1204363) (lf 8389369933) (lf 1204363) (lf 1204363)) (node (lf 19193315342) (lf 3326211) (lf 19193315342) (lf 19193315342)) (node (lf 133603213631667) (lf 1572928) (lf 133603213631667) (lf 133603213631667)) (lf 15638012041)) (node (node (lf 11476885643) (lf 1859683) (lf 11476885643) (lf 11476885643)) (node (lf 12282290311) (lf 3408183) (lf 12282290311) (lf 12282290311)) (lf 12282282134) (lf 614415)) (node (node (lf 12013756563) (lf 16980484269) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 3539291) (lf 3288703019) (lf 3288703019)) (lf 1548349) (lf 14832836821)) (node (node (lf 972861642219094152) (lf 139104664576213) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1369121227708629008) (lf 85771570872336) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 175926222979120) (lf 14564384969))) (node (node (node (lf 10134610055) (lf 139103053766861) (lf 10134610055) (lf 10134610055)) (node (lf 88521156264080) (lf 3547567) (lf 88521156264080) (lf 88521156264080)) (node (lf 1089971177462849682) (lf 1982578) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 119860459298954)) (node (node (lf 918828891648401546) (lf 15571108038) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653543) (lf 3391803) (lf 11879653543) (lf 11879653543)) (lf 35737953558553) (lf 1728595)) (node (node (lf 99516339658901) (lf 1666395641519816754) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 3490145) (lf 15906218155) (lf 15906218155)) (lf 106115557187765) (lf 1540279456911474710)) (node (node (lf 6107389979) (lf 1999080) (lf 6107389979) (lf 6107389979)) (node (lf 11879653521) (lf 1179664) (lf 11879653521) (lf 11879653521)) (lf 178126521466952) (lf 977398781112287384))) (node (node (node (lf 13355901063) (lf 139103053652125) (lf 13355901063) (lf 13355901063)) (node (lf 1482921) (lf 3440927) (lf 1482921) (lf 1482921)) (lf 16443154611) (lf 14832738507)) (node (node (lf 9731956875) (lf 1908937) (lf 9731956875) (lf 9731956875)) (node (lf 1400875) (lf 3375425) (lf 1400875) (lf 1400875)) (lf 1414163272302936090) (lf 133605361344659)) (node (node (lf 5838675991) (lf 134156727894194) (lf 5838675991) (lf 5838675991)) (node (lf 15906349229) (lf 3391859) (lf 15906349229) (lf 15906349229)) (lf 139100906021037) (lf 14564384919)) (node (node (lf 10478164998020038606868) (lf 2072701) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 63225878470707) (lf 1277980) (lf 63225878470707) (lf 63225878470707)) (lf 5839052807) (lf 14698569931))) (node (node (node (lf 1812062219) (lf 1786070) (lf 1812062219) (lf 1812062219)) (node (lf 161630893957126) (lf 3326245) (lf 161630893957126) (lf 161630893957126)) (lf 1396146124410372118) (lf 663627)) (node (node (lf 12013707411) (lf 15839346858) (lf 12013707411) (lf 12013707411)) (node (lf 12550758539) (lf 3359063) (lf 12550758539) (lf 12550758539)) (lf 103366643826858) (lf 7852433429)) (node (node (lf 100615582834823) (lf 1675407238955171892) (lf 100615582834823) (lf 100615582834823)) (node (lf 11812552846) (lf 3375485) (lf 11812552846) (lf 11812552846)) (lf 139100905906333) (lf 5973401685)) (node (node (lf 8117414157133615939732) (lf 139104597278908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102816485367955) (lf 105565599039546) (lf 102816485367955) (lf 102816485367955)) (lf 5973352521) (lf 1810525)))))
set_option maxRecDepth 65536 in
private def p2076969 : Prog := (q (q (q (q (q (q (q (q (w 0x8ba149c2e50525 0xa4c16543138456 0xab617282ac862b 0x38a14dc28f0535) (w 0x29c09343178182 0x80c17b405f80be 0x52417b4319861a 0xc7603780848637)) (q (w 0x21a084c1090011 0xab415b431f80aa 0x4ce0a581630266 0x9620f4c1e904e9) (w 0xb44167425984c2 0xa2e14582a8859f 0xb12154c3150445 0xb8c15742c585ca))) (q (q (w 0xaf2190c295055f 0xa7c0b782898512 0xa9617282a4853f 0xa3415542bd856e) (w 0xb0616d82c08647 0xb9415f42db852e 0xb961458296857f 0xc8e14c8323023d)) (q (w 0x5ca094c0a90251 0xafc165420f841e 0xa361468298864b 0x38a14cc0e90135) (w 0x98413843278042 0xa6607682988653 0x5440b480cb027d 0xcb606080dc8657)))) (q (q (q (w 0x48a197c22b0479 0xcc605482990226 0x38a199c0a90465 0xc9c0a143358152) (w 0xb741414327817e 0xb5e17182d685bb 0xa0e14282830001 0x90a142c28f0565)) (q (w 0x90a013c0270052 0x83a014c023004a 0x34406f420b8416 0x3dc09a40cd819a) (w 0x6ee0e281ba841f 0x5bc00082dd0571 0xa3e14f8092838b 0x95214fc18102f9))) (q (q (w 0x3ec09241cb8396 0x4de19081368567 0xae608e82e5010d 0xb760e883250449) (w 0x5aa192c06f0105 0x46409f43378116 0xc541124339822e 0x1ac041433b810a)) (q (w 0xb96172811c867b 0x952166c2cd0441 0xb44161433f84c6 0x88c18a80848587) (w 0xd0602d8082862b 0x95a1a1c23904e9 0xb3207ec26501fa 0x472166c2e105c6))))) (q (q (q (q (w 0x640be42e180b6 0x7c200cc22f0462 0xaec0b742e380de 0x5bc14482a08577) (w 0x8ec015818e82df 0x51c0b4402b847a 0x61438000828f 0xa42049c29d0125)) (q (w 0xb2415d428785a2 0x615a80008513 0x6e20e1c1c30395 0x33c12541b98096) (w 0x1640e741cb8486 0xa7600880088523 0x85610a821702e5 0x8ea0bcc179045d))) (q (q (w 0x6cc12a42a18456 0x60c11841b384ce 0x65c0154183846a 0x43a015c22b0542) (w 0x99e0a281430226 0x836108820d02e5 0x7960f381e502e5 0x620bcc23702f1)) (q (w 0x5ca00cc22f0302 0x9d20f5c1ed03d6 0x52c0b141ed846e 0x50c023810e8423) (w 0x57c140410f827e 0x5c14f415f848e 0x6040c28312845f 0xad602a80828303)))) (q (q (q (w 0x6e612a81b904ad 0x5e215dc15102d1 0x78c14841798456 0xb2602d80868523) (w 0x9fa168c26904e1 0x724136426984d2 0x5121a2c26f0627 0x44c0a243478182)) (q (w 0x70412a41458286 0x3040a141c18392 0xd2611581c08393 0x63a1a5c11304fd) (w 0x63e121823d0332 0xd3606880d30501 0x72e150822b0395 0x4fa1a7c0a301b9))) (q (q (w 0x221a8c143008e 0x2fc13343538086 0xd5e054812686ab 0x4e00880130469) (w 0x44c120813b0215 0x91413d827d032e 0x5cc0c2826e8217 0x95c12a804b0216)) (q (w 0x98413881c104c2 0x8f40cc82428097 0x65e02d81ce8217 0x666180806b05ed) (w 0xc2c0cb82db0681 0x45404082fd0332 0x8e404d81130202 0x72c00c819d0492)))))) (q (q (q (q (q (w 0x7dc0fc81f30542 0x6bc02581d30372 0x7040ee825704aa 0x16c15c401984e2) (w 0x374010829c8097 0x50c1a8810181be 0x67605d80e28333 0x33605c80cd0285)) (q (w 0x3820c7c0c1031d 0x6e61a9800f002a 0x8c20e0c15302d1 0x45c09141cb8472) (w 0x8e01180dc839f 0x49c09180430221 0x8e01180e08087 0x2c605980b101c1))) (q (q (w 0x5040a180bf06a5 0x74e00383548223 0x92a0f9c0a90245 0x26a0fcc23d0216) (w 0x26a0a8c151029e 0x3a415d423181f2 0x91607681688483 0x1820ccc0c10331)) (q (w 0x3c093424983b2 0x3e413640118022 0x29c071427b820e 0x7e4069823c814f) (w 0x49c052823083f3 0xd1413a427d824a 0xa86076834e853b 0xa8214ec2390539)))) (q (q (q (w 0x3dc08e42a18182 0x5060aa8140823b 0x48a0aac0a1024d 0x4bc0b140fb81f6) (w 0x81c10282888573 0x81e1268042840b 0x60c11a801302f9 0x8ac05181ca8027)) (q (w 0x60e04e811e82fb 0x5b20adc15b066d 0x56c14c408b8116 0x5fc0e2408b8116) (w 0x740df803d0016 0x8841118279032a 0x1e403b80850106 0xa1c14682cf05be))) (q (q (w 0x82409a82b1055a 0xad2005c14d00d6 0x97a00ec2b70526 0xab4107403d837a) (w 0xf41284077856e 0xf616c8229049e 0xf203cc20b04fd 0x34c11f403d85aa)) (q (w 0x8c0dc40cb8196 0x2a40a6c3570246 0x10e050804282b7 0x5fe02d82e50681) (w 0xb720cac20104f1 0x5d60ba81e10356 0x60e14b828b0305 0xbba00dc1870035))))) (q (q (q (q (w 0x8e41194187835a 0x71c0c281ee8357 0x37a0dcc27104de 0xb2205cc0b901d6) (w 0x63411f41bd85b6 0x26c1188140831b 0x6fe08b809a8283 0x1f60b080d500f9)) (q (w 0xa0206ac0d70479 0x1ac04240d783ea 0xc4410482f682c3 0x71e04b829c838b) (w 0x49409380af0461 0x76414f41c18382 0x17415941cb802e 0x9d403181c083b3))) (q (q (w 0x9520a9c15302d6 0x33c04d41c18456 0x8260828008819f 0x4d2021c0970085) (w 0x36c09f409780d6 0x65206dc2310246 0x50209ac201059a 0x5020a1c14302ae)) (q (w 0x1ea05ec143017a 0x45c1a5407b8112 0x11c024825a8283 0x50e0e182188093) (w 0x50a00ec01d0571 0x50e015822b0336 0x8ac0cd81b30435 0xca40a1402b8056)))) (q (q (q (w 0x65618d830682af 0x79c10a802b0285 0x6aa015c14302ae 0x2ac11a41438146) (w 0x67c18a415782f6 0x694111417b834e 0xb1414d82cb010a 0x2160bd81f1058e)) (q (w 0x21a053c00f014d 0x73c138417b8066 0x67e05d80dc8337 0x1c03041a781d6) (w 0x34406b40038006 0x18206bc2470196 0x3dc18040a7814e 0x536050814c8357))) (q (q (w 0x5a206ac0bb01a9 0x53c120824501b6 0x49c117827481b7 0x70e10082208367) (w 0x8c071803701e5 0x50a01bc0bf0047 0xc02071c3430396 0x842079c30d00de)) (q (w 0x74208ec11d057a 0x2bc18b41cf8352 0x26a057c0c101be 0x3e41a181e78482) (w 0x3e607c81e68417 0x8e40a982490465 0x82c07c8095038e 0x3c0908105020e))))))) (q (q (q (q (q (q (w 0x9ec0b8824a81f3 0x8e40e58273047e 0x9405f80950286 0xdc0688110804b) (w 0x94010800f02b6 0xc5a010c0f90242 0x4610480110242 0x960088121064d)) (q (w 0x4405f80210669 0x4f407180bc8043 0x460108011004a 0x4413e4021824e) (w 0x28404d40118482 0x44091832b01b6 0x9610e802a8023 0x56a015c0ed0299))) (q (q (w 0xcc40b5403781d2 0x18c0cd409582da 0xc02031c0a906ae 0x89416982850272) (w 0xbc040818700d2 0x8dc0ee81ef02e2 0x2dc19982710372 0x18400180a7002e)) (q (w 0x3ec19880370022 0x7cc08a811701ea 0x3c41ab8063011e 0x66a001c0a902b6) (w 0xd5c054800303ae 0xac04d4003812a 0xba2001c003006e 0x1640e840118066)))) (q (q (q (w 0x5440b4401783c6 0x8601081228057 0x42a017c06d0109 0x5f40b9809b0176) (w 0x98c13281790456 0x7e40a0809a806f 0xa419780df01a6 0x8d400480a30186)) (q (w 0x6d40ed825702ae 0xdc01281c10456 0xa603e807e804b 0xde00280070071) (w 0xe60a181d504e9 0x16611d80cf0485 0x1860ec805f0011 0x6613280fd0031))) (q (q (w 0x162024c22b0091 0x30c01140638032 0x1b601880de8047 0xa541578147041d) (w 0x7440d0822480fb 0xa4c16582970582 0x6e05a801a80ff 0x23e1a4818102e5)) (q (w 0xc5a04ac0550649 0xce2007c015001e 0x9ac0e640158182 0x29e00a82708143) (w 0xc1a05ac1590331 0x96c18740bd8006 0x1f603e8082817f 0xb22061c259061d))))) (q (q (q (q (w 0x79416840cf8646 0xafc0e782c881a7 0x16c16982cb0536 0x4c0c182c881b7) (w 0x5b2009c05b0062 0x3ac04d40e381e2 0x69416e40e981de 0x78c03f80870352)) (q (w 0xaa40bd405780ae 0x8ac00c407f835a 0x21e081830e8033 0xc3a076c255061d) (w 0x93413640ef8456 0x3ee084830e81f3 0xc3a07ec253061d 0x6dc187410384c2))) (q (q (w 0x41e126810c820b 0x74a084c24d0375 0x934189410b849a 0x4460be830e821b) (w 0x10a087c24d021d 0x9341334043849a 0x48e19f830e8243 0xc3a012c025061d)) (q (w 0x124187406380c6 0x23e047830e8093 0xc0200cc019061d 0x44c0834127832a) (w 0x2a40cf809a8227 0x25e0a48096827b 0x70c0d780c30611 0x9418181e30522)))) (q (q (q (w 0xb2c08f80f501ee 0xa5c149828b0582 0xbc417d8055012a 0x25617f8305017a) (w 0x2f6036814501d1 0x5ca012c025043d 0x2ac00440c384d6 0x51404d40e9862e)) (q (w 0x2be06080af019a 0x37c04e8031019d 0x20a066c0bb033e 0x6cc1194083826e) (w 0x5ca052c239014a 0xdc00440cf83da 0x63406e80df0156 0x26c05d824701ae))) (q (q (w 0x7740e282d10686 0x2ae0c382250446 0x49417680f5012d 0xd0402980110006) (w 0xb9c035833d02c2 0xd5c17c400385d6 0x5ec164816100a6 0xa6c14280030066)) (q (w 0x87418580ab05a6 0x14c1ab82f48023 0x44019817b0592 0xb4c14d82850006) (w 0xe10e830b0156 0x892008c1e30449 0x234071405381b6 0x63c013810a80d7)))))) (q (q (q (q (q (w 0xc1c093801c804f 0x1f40788002803b 0x761808055003a 0xbcc001c06b0005) (w 0x1cc0388069003a 0xd0410e830a803b 0xc1c04b82b1051a 0x1c417b8069003a)) (q (w 0xbf4039830101ee 0x12402380410252 0x10607780be803b 0x414002800701f6) (w 0x1060828040808f 0x7d404080d90479 0x26c03180d50176 0xc4400582f70222))) (q (q (w 0xc0400e80fd0206 0xfc04380f5008e 0x3bc07640418082 0x42020c1050082) (w 0xbcc18f80170346 0x4616782c3051a 0x2bc01e81330601 0x2dc15180e70122)) (q (w 0xd403682830002 0x394064801f0062 0x5fc025817b02c6 0x10400e803b02ce) (w 0xb5c155828d00b6 0xb8415282b7054e 0xbba000c21d0616 0xc1c008806b02f6)))) (q (q (q (w 0xb84155828d0002 0x610e830b00b6 0x2c40b4802b0225 0xb24177803101e2) (w 0x4602d811b02f6 0x6c40c9816f013d 0x88411280ad02ee 0xb2c08f81d1032e)) (q (w 0xa5c149828b0582 0x16c07a81750022 0x8b400940118616 0x8e404d80b9034e) (w 0xc2c07f8053030e 0x1ea00bc0f5043a 0xc4400582f7005a 0x44c0298079030e))) (q (q (w 0xbcc0f580170602 0x6140088307025e 0x4138826f03ba 0x3d4020801d0236) (w 0x2e10e830b007e 0x46185805705e5 0x2a407580370339 0xd5c17e4017827a)) (q (w 0x1400383530016 0x2c08b81068017 0x740e4401f8082 0xd600e8346805b) (w 0xce01980bd05dd 0x2bc12782270025 0xcc164829505ae 0x97410e82fd0616))))) (q (q (q (q (w 0x3d400582090276 0x1c002802d006a 0x6fa009c041003a 0x1c1a98155002e) (w 0x7c0058117000a 0x57c04d40078026 0xc8404b400b8426 0x6f40e84017867a)) (q (w 0x16c02981a1034a 0xb610e830b003f 0xbbc049820500fd 0xa404d8089018a) (w 0x7f40c581730142 0xd0c18881ed041a 0x2e168800a8053 0x19c03280890035))) (q (q (w 0x4ac0058029008a 0x22c13a8307025a 0x7741a181e10002 0x74002804d005a) (w 0x4c18080f70022 0x874185805b0082 0x5c00183068003 0x3dc02d800105ee)) (q (w 0x874008830b0602 0x4a2000c0410026 0x1c00082fd00ba 0x30a000c21d0022) (w 0x160f5827103da 0xbf2003c07702c9 0x85c06940138356 0x25200dc15d04d2)))) (q (q (q (w 0x5a4180809d0296 0x46400a8233026a 0x7740ea825d021a 0x9dc13a826f03d2) (w 0x21200ac21d004a 0xb6180801d80de 0xb4013822d0659 0x874012815b002a)) (q (w 0x3ca00ac21d061a 0x21418882f7016a 0x8741868015005e 0xabc0098138802b) (w 0x534018831d052a 0xd3c05180b701c2 0xc34180806f004a 0x6c18c4013843a))) (q (q (w 0x87418682010622 0xd3c06080128037 0x4e00a801b0136 0x9618682010621) (w 0x80c012815f05ed 0x540ff8013061a 0x2cc01c4013843a 0x941a6809a802b)) (q (w 0x5410e81ff0036 0xc0403481c88037 0xb2c16282e303e2 0x32c0c381890446) (w 0x212012c0d101d6 0xc04060814500d2 0x6c012809b003a 0x4c10e830d002a)))))))) (q (q (q (q (w 0x20a00ac21f0027 0x48c067401b818e 0x760c581f7011e 0x162008c0130021) (w 0x6408880ef003a 0x26401180608033 0x10c10380a90022 0x8a00ec0a90262)) (q (w 0x8410383530132 0x17c052835703e6 0x8600880130152 0x406881010241) (w 0x29c060809b021e 0x77400f40238686 0xc2c18082fd0046 0x1a010c0130042))) (q (q (w 0x644034828f0036 0x4c402780050052 0x424096812b0296 0x2c188811d04e2) (w 0xc2c02d80110686 0x160008013060e 0x14406581fb0051 0x1404d80f9019a)) (q (w 0x4ac09682710212 0xbdc0058311023a 0x4c41838001002e 0xc2c02d80110686) (w 0xbf401080f70026 0xc2c0ee81df03c2 0x7c17e40018026 0x74009830b0002)))) (q (q (w 0x6009821f0042 0xe00080030021 0xcea002c08b0021 0xc4006806703ba) (w 0x2408a80e9001e 0x4fc0348075030e 0x53c0a280f106a2 0x904150809b0056)) (w 0x5400280030182 0x5400c80010022 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076969 : (runProg 5 (evenMask 217) (s2076969,get4 s2076969 0) p2076969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u87 := (R (R (R Z4030 u23 23) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u117 := (R (R (R Z4158 u53 53) u56 56) u120 120)
  have good : Claims4 f s2076969 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u48 Z2332 48),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z722,(R (R Z3227 u125 125) u128 128),Z722,Z722⟩,⟨Z1268,(R (R Z4061 u56 56) u120 120),Z1268,Z1268⟩,(R u98 Z1827 98)⟩,⟨⟨(R u65 Z231 65),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z948 87),Z3506,(R u87 Z948 87),(R u87 Z948 87)⟩,Z1381,(R u55 (R u39 Z1964 39) 55)⟩,⟨⟨(R u65 Z443 65),(R (R u117 Z2751 117) u125 125),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z3719,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R (R Z1496 u95 95) u125 125),(R u98 Z2145 98)⟩,⟨⟨(R Z560 u79 79),(R u124 Z2992 124),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3874,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,Z1548,(R u48 Z2228 48)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u48 Z2345 48),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z814,Z3328,Z814,Z814⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,Z1852⟩,⟨⟨(R u65 Z238 65),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u115 (R u87 Z961 87) 115),Z3575,(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,(R (R Z1393 u95 95) u123 123),(R u55 (R u39 Z1977 39) 55)⟩,⟨⟨(R u65 Z450 65),(R u117 Z2789 117),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1087 18),Z3756,(R u18 Z1087 18),(R u18 Z1087 18)⟩,Z1503,(R u98 Z2157 98)⟩,⟨⟨Z618,(R u124 Z3004 124),Z618,Z618⟩,⟨(R u87 Z1210 87),Z3901,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u124 Z2259 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z891 18),Z3456,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨(R Z1286 u81 81),(R (R Z4164 u56 56) u120 120),(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z1905⟩,⟨⟨Z300,(R (R (R u115 Z2642 115) u119 119) u123 123),Z300,Z300⟩,⟨(R u82 Z1000 82),Z3595,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1447,Z2067⟩,⟨⟨Z498,(R (R Z2938 u59 59) u61 61),Z498,Z498⟩,⟨(R u82 Z1113 82),Z3763,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1528,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z651,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z651,Z651⟩,⟨(R u87 Z1216 87),Z3925,(R u87 Z1216 87),(R u87 Z1216 87)⟩,(R u98 Z1739 98),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2376 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z910 82),Z3465,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u82 Z1332 82),(R u98 Z1937 98)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u124 (R u115 Z2682 115) 124),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u87 Z1051 87),Z3632,(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R (R Z1473 u31 31) u61 61),(R Z2112 u97 97)⟩,⟨⟨Z522,(R (R Z2961 u123 123) u125 125),Z522,Z522⟩,⟨(R u82 Z1121 82),Z3849,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z1536,Z2205⟩,⟨⟨(R Z695 u16 16),(R (R Z3200 u61 61) u64 64),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1262,Z4034,Z1262,Z1262⟩,(R u115 Z1780 115),(R u111 Z2315 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u48 Z2333 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3317,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1271,Z4068,Z1271,Z1271⟩,(R u98 Z1828 98)⟩,⟨⟨(R u65 Z232 65),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u115 (R u87 Z950 87) 115),Z3545,(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u39 Z1965 39)⟩,⟨⟨(R u65 Z446 65),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z3722,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,(R (R Z1497 u95 95) u125 125),(R u98 Z2148 98)⟩,⟨⟨Z598,(R u124 Z2994 124),Z598,Z598⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z3875,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u48 Z2230 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2361,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z815,Z3333,Z815,Z815⟩,⟨(R Z1282 u81 81),(R (R Z4120 u56 56) u120 120),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u117 Z1886 117)⟩,⟨⟨(R u65 Z239 65),(R u117 (R u115 Z2525 115) 117),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u115 (R u87 Z962 87) 115),Z3578,(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,Z1395,(R u48 (R u39 Z2016 39) 48)⟩,⟨⟨(R u65 Z452 65),(R (R Z2805 u114 114) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),Z3758,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1504,(R u98 Z2160 98)⟩,⟨⟨(R u15 Z621 15),(R u124 Z3007 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u87 Z1211 87),Z3902,(R u87 Z1211 87),(R u87 Z1211 87)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u124 Z2265 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2365,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3460,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u82 Z1319 82),(R u34 Z1916 34)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u82 Z1009 82),Z3596,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R Z1469 u31 31) u61 61),Z2093⟩,⟨⟨Z512,Z2947,Z512,Z512⟩,⟨(R u82 Z1115 82),Z3764,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1530,(R u111 Z2197 111)⟩,⟨⟨Z663,(R u124 (R (R Z3121 u92 92) u123 123) 124),Z663,Z663⟩,⟨(R Z1234 u120 120),(R (R Z3936 u56 56) u120 120),(R Z1234 u120 120),(R Z1234 u120 120)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u111 Z2303 111)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z2377 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3467,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,Z1341,(R u98 Z1948 98)⟩,⟨⟨Z406,(R (R (R u117 Z2747 117) u119 119) u125 125),Z406,Z406⟩,⟨(R u117 (R u87 Z1053 87) 117),Z3639,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,Z1478,(R Z2114 u97 97)⟩,⟨⟨(R u15 Z531 15),(R (R Z2964 u123 123) u125 125),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u87 Z1156 87),Z3861,(R u87 Z1156 87),(R u87 Z1156 87)⟩,Z1538,(R u111 Z2207 111)⟩,⟨⟨Z718,(R (R Z3224 u125 125) u128 128),Z718,Z718⟩,⟨Z1264,Z4035,Z1264,Z1264⟩,(R u115 Z1792 115),(R u111 Z2317 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u48 Z2341 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3318,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1273,Z4069,Z1273,Z1273⟩,(R u98 Z1839 98)⟩,⟨⟨(R u65 Z233 65),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u115 Z952 115),Z3572,(R u115 Z952 115),(R u115 Z952 115)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u55 (R u39 Z1968 39) 55)⟩,⟨⟨(R u65 Z447 65),(R u117 Z2787 117),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1076,Z3733,Z1076,Z1076⟩,(R (R Z1499 u95 95) u125 125),(R u98 Z2151 98)⟩,⟨⟨(R Z614 u92 92),(R u124 Z2995 124),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1182,Z3881,Z1182,Z1182⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u124 Z2252 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2362,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z820,Z3337,Z820,Z820⟩,⟨(R Z1283 u81 81),(R (R Z4129 u56 56) u120 120),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u117 Z1898 117)⟩,⟨⟨Z288,(R u115 Z2624 115),Z288,Z288⟩,⟨(R u18 Z972 18),Z3589,(R u18 Z972 18),(R u18 Z972 18)⟩,Z1399,(R u48 (R u39 Z2020 39) 48)⟩,⟨⟨Z486,Z2912,Z486,Z486⟩,⟨(R u82 Z1107 82),Z3759,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1510,Z2166⟩,⟨⟨(R u15 Z622 15),(R Z3016 u114 114),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u87 Z1213 87),Z3903,(R u87 Z1213 87),(R u87 Z1213 87)⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u124 Z2269 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z906 82),Z3462,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u82 Z1322 82),(R u34 Z1918 34)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u82 Z1012 82),Z3613,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R (R Z1470 u31 31) u61 61),Z2106⟩,⟨⟨(R u15 Z518 15),(R (R Z2959 u123 123) u125 125),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1119 82),Z3774,(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z1533,(R u111 Z2201 111)⟩,⟨⟨Z664,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z664,Z664⟩,⟨Z1235,Z3944,Z1235,Z1235⟩,(R u39 Z1751 39),(R u111 Z2304 111)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u127 (R u111 Z2420 111) 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z917,Z3495,Z917,Z917⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z1950 98)⟩,⟨⟨(R u1 Z408 1),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1057,Z3641,Z1057,Z1057⟩,Z1479,(R u34 Z2125 34)⟩,⟨⟨Z541,Z2965,Z541,Z541⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z3866,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,Z1545,Z2223⟩,⟨⟨Z719,(R (R Z3225 u125 125) u128 128),Z719,Z719⟩,⟨Z1265,(R (R Z4046 u56 56) u120 120),Z1265,Z1265⟩,(R (R Z1794 u97 97) u103 103),(R Z2327 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u48 Z2343 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3327,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1274,(R (R Z4075 u56 56) u120 120),Z1274,Z1274⟩,(R u98 Z1841 98)⟩,⟨⟨(R u65 Z237 65),Z2488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z960 87),Z3574,(R u87 Z960 87),(R u87 Z960 87)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u55 (R u39 Z1974 39) 55)⟩,⟨⟨(R u65 Z449 65),(R u117 Z2788 117),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1077 18),Z3741,(R u18 Z1077 18),(R u18 Z1077 18)⟩,Z1500,(R u98 Z2154 98)⟩,⟨⟨(R Z615 u92 92),Z2997,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1205 u23 23) u56 56),Z3896,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u124 Z2257 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2363,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z3339,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1285 u81 81),(R (R Z4162 u56 56) u120 120),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R (R Z1900 u97 97) u103 103)⟩,⟨⟨(R Z296 u66 66),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z997 82),Z3591,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1400,Z2064⟩,⟨⟨Z497,(R (R Z2934 u59 59) u61 61),Z497,Z497⟩,⟨(R u82 Z1109 82),Z3762,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1527,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u15 Z634 15),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u87 Z1214 87),(R (R Z3914 u56 56) u120 120),(R u87 Z1214 87),(R u87 Z1214 87)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2271 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2375,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z907 82),Z3463,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u82 Z1323 82),(R u98 Z1936 98)⟩,⟨⟨(R u87 Z329 87),(R u124 (R u115 Z2681 115) 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1023,Z3614,Z1023,Z1023⟩,(R (R Z1471 u31 31) u61 61),Z2109⟩,⟨⟨(R u15 Z519 15),(R (R Z2960 u123 123) u125 125),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1120 82),Z3835,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1535,(R u111 Z2203 111)⟩,⟨⟨(R Z694 u16 16),Z3177,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1248,(R (R Z3957 u56 56) u120 120),Z1248,Z1248⟩,(R u39 Z1764 39),(R u111 Z2313 111)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),Z3496,(R (R (R Z940 u17 17) u23 23) u51 51),(R (R (R Z940 u17 17) u23 23) u51 51)⟩,(R (R Z1367 u31 31) u59 59),(R u55 (R u39 Z1961 39) 55)⟩,⟨⟨(R u65 Z440 65),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1063 87),Z3716,(R u87 Z1063 87),(R u87 Z1063 87)⟩,(R (R Z1495 u95 95) u125 125),(R u34 Z2137 34)⟩,⟨⟨Z546,(R (R Z2991 u50 50) u60 60),Z546,Z546⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z3873,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,Z1546,(R u48 Z2224 48)⟩,⟨⟨Z720,(R (R Z3226 u125 125) u128 128),Z720,Z720⟩,⟨Z1267,Z4050,Z1267,Z1267⟩,(R u34 Z1810 34),Z2329⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076969 ok2076969)
