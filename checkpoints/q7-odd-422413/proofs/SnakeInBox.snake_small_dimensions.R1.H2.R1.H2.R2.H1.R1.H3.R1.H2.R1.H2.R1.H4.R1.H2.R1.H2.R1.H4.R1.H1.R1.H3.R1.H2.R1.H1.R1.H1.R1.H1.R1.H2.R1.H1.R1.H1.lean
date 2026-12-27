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
private def s2082559 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876003) (lf 155655) (lf 155655)) (lf 7046897705) (lf 44535523155985) (lf 136905641320661)) (node (node (lf 25840603750411) (lf 133053792796736) (lf 25840603750411) (lf 25840603750411)) (lf 864788446912512144) (lf 14564384967) (lf 3178789)) (node (node (lf 47832447049751) (lf 136355683172466) (lf 47832447049751) (lf 47832447049751)) (lf 1414163272303001642) (lf 139103053652125) (lf 3539297)) (node (lf 1288047087694561294) (lf 1630279) (lf 15906463915) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (lf 12550791339) (lf 131955422724240) (lf 2072701)) (node (node (lf 82209907429036952849072140) (lf 827470) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825639475) (lf 66526963769429) (lf 3424567)) (node (lf 119307817394327) (lf 68723839311931) (lf 12986944727638820388896) (lf 3424627)) (node (lf 53328528777233) (lf 7047094345) (lf 925799) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 133605361344659) (lf 3227907)) (node (node (lf 3422724115) (lf 14630518874) (lf 3422724115) (lf 3422724115)) (lf 101717107957911) (lf 1558296054712647754) (lf 3195205)) (node (lf 50029859659795) (lf 138551150198940) (lf 7047274535) (lf 3416479)) (node (lf 1368227) (lf 50033081278475) (lf 62129454063665) (lf 11677319198))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 35737416605713) (lf 14832804051) (lf 3277077)) (node (node (lf 29139004497941) (lf 15436914790) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 53332555816989) (lf 3424599)) (node (lf 85835946946058649289785356) (lf 106115489988768) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 127005875314855) (lf 13758980237) (lf 134706483585203) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 62128917192783) (lf 1135041812513980628)) (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (lf 63225610002451) (lf 14430134423) (lf 3309861)) (node (lf 118207768879239) (lf 103916399648939) (lf 1135028616763637916) (lf 3211625)) (node (lf 18144022470673) (lf 56630687948871) (lf 15839346858) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 63228026200147) (lf 1711436585662906428)) (node (node (lf 114909770817679) (lf 16241279054) (lf 114909770817679) (lf 114909770817679)) (lf 4094107701) (lf 136903762043093) (lf 3391803)) (node (lf 6789122479188201341064) (lf 35738221912093) (lf 1089997568963535010) (lf 3342709)) (node (lf 53330676293649) (lf 7047028745) (lf 843823) (lf 10469621788))) (node (node (node (lf 1138699) (lf 15369420854) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 1744981) (lf 3350935)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 101167352135830) (lf 14832853203) (lf 3342661)) (node (lf 85232590957988797898440714) (lf 35738222010401) (lf 128108608643239) (lf 3383707)) (node (lf 434217) (lf 14698504331) (lf 132506990739664) (lf 548894))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 16443482325) (lf 3522841)) (node (node (lf 86321931657363) (lf 16242221170) (lf 86321931657363) (lf 86321931657363)) (lf 101717107875993) (lf 68725987057741) (lf 3359067)) (node (lf 103914654638235) (lf 614467) (lf 136904835915977) (lf 15369109520)) (node (lf 127005338427527) (lf 15906480269) (lf 134156727763122) (lf 12483584058)))) (node (node (node (node (lf 89070240874630) (lf 16241680498) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 62128917192777) (lf 1693419988130267192)) (node (node (lf 79174434898054) (lf 15435874371) (lf 79174434898054) (lf 79174434898054)) (lf 102816619585683) (lf 1777753) (lf 3522863)) (node (lf 963853893275631750) (lf 103366643826858) (lf 53332555800657) (lf 3244397)) (node (lf 35736342749209) (lf 127007083520135) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 4094009357) (lf 63228026183699) (lf 139104664527037)) (node (node (lf 7674566190327676371080) (lf 14362083414) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 136903762043033) (lf 3350935)) (node (lf 7969822190145161560200) (lf 68723570745373) (lf 958565) (lf 3424633)) (node (lf 106113677861009) (lf 15638012103) (lf 7584194665) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 5704933397) (lf 3383707)) (node (node (lf 14161191059) (lf 827488) (lf 14161191059) (lf 14161191059)) (lf 35737953558581) (lf 14698569931) (lf 3162443)) (node (lf 120407060603019) (lf 1441187618644951072) (lf 1044962122311188646) (lf 9663963152)) (node (lf 15302197410) (lf 6241787981) (lf 1990771) (lf 786462))) (node (node (node (lf 112710479126669) (lf 12885540928) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 48934106587159) (lf 3391773)) (node (node (lf 17044108140563) (lf 16913309820) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184553) (lf 68725718491165) (lf 3539291)) (node (lf 103914386137229) (lf 11953940565911115726914) (lf 136905372803241) (lf 136349106503696)) (node (lf 8486322021408760414342) (lf 44535523106831) (lf 66528306159701) (lf 639011)))) (node (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (lf 1400875) (lf 132505178546321) (lf 136905574121688)) (node (node (lf 44533509398543) (lf 16912449603) (lf 44533509398543) (lf 44533509398543)) (lf 837769598262853778) (lf 66526963769431) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 1585320401323098192) (lf 3309935)) (node (lf 53330676293663) (lf 1646665) (lf 16175177933) (lf 10469228572))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 3288719403) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828630) (lf 977398781112287384) (lf 3506497)) (node (lf 32437673631771) (lf 139100906021021) (lf 2007269) (lf 3187075)) (node (lf 319523) (lf 15638143177) (lf 7584161841) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 12482887738) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 7852499029) (lf 3375377)) (node (node (lf 12013756563) (lf 16241279072) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 1810525) (lf 3277139)) (node (lf 981870491076804746) (lf 106115288670369) (lf 66528037642343) (lf 102264245534736)) (node (lf 100617059377319) (lf 6241755149) (lf 1666395641519685682) (lf 16241279006))) (node (node (node (lf 17043571204103) (lf 12885729344) (lf 17043571204103) (lf 17043571204103)) (lf 106114751733905) (lf 1540278906820018198) (lf 3440927)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 1116998273120780456) (lf 139103053766861) (lf 3408225)) (node (lf 8117414157133615939724) (lf 1745101) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 7046766631) (lf 5302181903) (lf 68727597867061) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 53331750412361) (lf 139104664576213)) (node (node (lf 43432789794827) (lf 136352327729216) (lf 43432789794827) (lf 43432789794827)) (lf 1080969475564880016) (lf 14564384919) (lf 3195173)) (node (node (lf 100615582834835) (lf 138554706460786) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3162467)) (node (lf 1288046537603203086) (lf 47834058006599) (lf 15235375275) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 11677581358) (lf 4764917767) (lf 4764917767)) (lf 11745452171) (lf 1728595) (lf 68727329235005)) (node (node (lf 82209907429036952849072136) (lf 1876046) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094074931) (lf 66526963769417) (lf 3506487)) (node (lf 101715631349909) (lf 68723570860061) (lf 1859683) (lf 3506547)) (node (lf 53330676293661) (lf 5436416009) (lf 925775) (lf 102265050841116))) (node (node (node (lf 110512261111943) (lf 119858981978166) (lf 110512261111943) (lf 110512261111943)) (lf 11142049619144025096206) (lf 981902380739747986) (lf 3260675)) (node (node (lf 5570207763) (lf 14630559834) (lf 5570207763) (lf 5570207763)) (lf 100617327796375) (lf 1558296054712647706) (lf 3227973)) (node (lf 32437673615371) (lf 138551351550108) (lf 6913024071) (lf 3441021)) (node (lf 1400995) (lf 12175202411205714526218) (lf 132507057856689) (lf 12214255646))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 16443416787) (lf 3375385)) (node (node (lf 46731190542357) (lf 16107044965) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719529) (lf 68725718605853) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 106115221553312) (lf 136905372803303) (lf 119856431841296)) (node (lf 127004935774343) (lf 14832771277) (lf 133605898215603) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16107044899) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 53331750412305) (lf 1135043461982748884)) (node (node (lf 81605370723237347941498886) (lf 14630469699) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3326245)) (node (lf 118209782161559) (lf 103916399648923) (lf 1135028616360984732) (lf 3228009)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 129757540335786) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 11677769774) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 63228026216531) (lf 1711436585126035516)) (node (node (lf 114910844559501) (lf 16643981390) (lf 114910844559501) (lf 114910844559501)) (lf 7852204085) (lf 119311441764505) (lf 3506491)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 827491) (lf 3252619)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 647215) (lf 117658213859356))) (node (node (node (lf 1006739467) (lf 126456051843126) (lf 1006739467) (lf 1006739467)) (lf 96768768688294) (lf 5973385299) (lf 3449251)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 101167352037526) (lf 14832853147) (lf 3162439)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 128108608413863) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 119860459298954) (lf 132506990739632) (lf 639006))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 14832803989) (lf 3244315)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 53332555702301) (lf 3391835)) (node (lf 121506840682651) (lf 680003) (lf 136904835915945) (lf 126453501706256)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 133605831098546) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 53331750363153) (lf 1693419988130136120)) (node (node (lf 95667176464522) (lf 16107044931) (lf 95667176464522) (lf 95667176464522)) (lf 133603213631667) (lf 53332287348821) (lf 3178801)) (node (lf 963870385950048390) (lf 103366643826842) (lf 53332555800609) (lf 3309933)) (node (lf 53328528793625) (lf 127008023044231) (lf 68727060930605) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 102157552558725185994768402) (lf 139104127525053)) (node (node (lf 7674638247921714299016) (lf 14362124374) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796951) (lf 136903762026649) (lf 3375425)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1876195) (lf 3449251)) (node (lf 88521156264080) (lf 13490512009) (lf 7584194641) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 6241853525) (lf 3260681)) (node (node (lf 10403111059) (lf 1876064) (lf 10403111059) (lf 10403111059)) (lf 35737953558569) (lf 14698569883) (lf 3359055)) (node (lf 120409073885339) (lf 106115557171377) (lf 127558852591782) (lf 10939924496)) (node (lf 1368103) (lf 7315529805) (lf 64329148424243) (lf 1875998))) (node (node (node (lf 112159850864778) (lf 117660629778496) (lf 112159850864778) (lf 112159850864778)) (lf 106114751783057) (lf 1540279456911474758) (lf 3490077)) (node (node (lf 30238650343447) (lf 131956831289446) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 121508719730837) (lf 1679561) (lf 132506789159081) (lf 138548129792016)) (node (lf 1384489) (lf 5436465167) (lf 68727329415253) (lf 1335374)))) (node (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 131955422757064) (lf 136905574121656)) (node (node (lf 44533509398541) (lf 14362001486) (lf 44533509398541) (lf 44533509398541)) (lf 1089973376620322978) (lf 53332287348761) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 1585320401323098144) (lf 3482023)) (node (lf 35736342732825) (lf 5436416071) (lf 16980484301) (lf 10469269532))) (node (node (node (lf 9740205152083120300038) (lf 105565330604086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719399) (lf 120410819158163) (lf 139104060407996)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 1396146674501730326) (lf 1117012018828214424) (lf 3522881)) (node (lf 50029859676187) (lf 139101174472861) (lf 1892455) (lf 3219847)) (node (lf 352291) (lf 8560262142083443769480) (lf 7583965233) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 35737416622097) (lf 6241820693) (lf 3457297)) (node (node (lf 14161240211) (lf 16643981408) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 53332555817045) (lf 3342675)) (node (lf 1286173) (lf 869298094524989600) (lf 62129454243913) (lf 105562780467216)) (node (lf 96218610196615) (lf 14027432139) (lf 1666395090623021106) (lf 16643981342))) (node (node (node (lf 25840603766799) (lf 15369502784) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607913) (lf 14564384979) (lf 3473695)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 1116994424628641944) (lf 121510733389981) (lf 3440993)) (node (lf 8117414155484147122316) (lf 1876173) (lf 9150666052578913616040) (lf 95667712540696)) (node (lf 3825606697) (lf 12322785372643846045710) (lf 112434528969722038816768052) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 1876131) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 62127843434569) (lf 1135043461982863588)) (node (node (lf 25840603750407) (lf 138551351017536) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 119311441649815) (lf 3227941)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272302936090) (lf 995415378645057692) (lf 3309923)) (node (lf 1318945) (lf 56630151028807) (lf 15839543498) (lf 10201186328))) (node (node (node (lf 4765048839) (lf 117659421818926) (lf 4765048839) (lf 4765048839)) (lf 12550758539) (lf 50033618231379) (lf 1711436585663037532)) (node (node (lf 82209907429036952849055752) (lf 15435874382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187605) (lf 66526963769369) (lf 3522871)) (node (lf 119307817394325) (lf 35738221977629) (lf 13060754226330580041762) (lf 3539315)) (node (lf 53328528744465) (lf 7047159881) (lf 925743) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 12214599734) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510375) (lf 1089988771796639890) (lf 3293443)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3260741)) (node (lf 50029859659787) (lf 1581121) (lf 6913024039) (lf 3506557)) (node (lf 1466531) (lf 14698520779) (lf 132507057660081) (lf 12482723870))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 35737416572945) (lf 14832836821) (lf 3424537)) (node (node (lf 10182981059645284720658) (lf 16108003440) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106115288719513) (lf 68725987057749) (lf 3539287)) (node (lf 85837127663781805736280076) (lf 869298094524989600) (lf 132506789404873) (lf 9664462864)) (node (lf 100617059360903) (lf 15906513101) (lf 134156727894226) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 62127843434513) (lf 2039929)) (node (node (lf 96216999387275) (lf 786499) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 14430036119) (lf 3162407)) (node (lf 118209782145171) (lf 103916399583387) (lf 1794263) (lf 3309929)) (node (lf 53328528793629) (lf 127008023060679) (lf 15168258218) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 50033618214931) (lf 14020088509751603462204)) (node (node (lf 114910844690577) (lf 16912449614) (lf 114910844690577) (lf 114910844690577)) (lf 4094074901) (lf 136903762043081) (lf 3522875)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 860261) (lf 3375481)) (node (lf 106113677893785) (lf 14027399367) (lf 1648379043114500142) (lf 119857237147676))) (node (node (node (lf 1812045835) (lf 131953610063926) (lf 1812045835) (lf 1812045835)) (lf 792729753094504590) (lf 6241820755) (lf 3514795)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 100617260679318) (lf 121510733439179) (lf 3211591)) (node (lf 120407060603027) (lf 1441187618913452064) (lf 127558852821190) (lf 85771570872336)) (node (lf 1384611) (lf 1679437) (lf 132506990543024) (lf 14362001438))) (node (node (node (lf 7453250302387237781643) (lf 138550948364346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783081) (lf 16443416725) (lf 3326235)) (node (node (lf 116558702747794) (lf 16644874360) (lf 116558702747794) (lf 116558702747794)) (lf 136901614297241) (lf 68725987057693) (lf 3440987)) (node (lf 103914386186389) (lf 811075) (lf 128108608430249) (lf 131951059927056)) (node (lf 6715398561535624495238) (lf 5436465227) (lf 2007157) (lf 12886237248)))) (node (node (node (node (lf 1006706695) (lf 16644333688) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 95667176464518) (lf 16241279043) (lf 95667176464518) (lf 95667176464518)) (lf 133602945163411) (lf 66526426882133) (lf 3211569)) (node (lf 1253401) (lf 103366643761306) (lf 53332555735073) (lf 3342701)) (node (lf 35736342749201) (lf 117661167575174) (lf 13429734148748914294828) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 136351119769646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 102158438020455122562727954) (lf 139104597410012)) (node (node (lf 7674638256168252850316) (lf 15369683030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11437233557518980268054) (lf 136903761928345) (lf 3408193)) (node (lf 17044376608787) (lf 106115557187741) (lf 1908965) (lf 3506553)) (node (lf 105563922071704) (lf 14564335817) (lf 7584194609) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 105565599039546) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 7852466261) (lf 3293449)) (node (node (lf 12013723795) (lf 15435874400) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 14698504347) (lf 3457359)) (node (lf 120409073868947) (lf 106115557171361) (lf 127008761233574) (lf 95667175669776)) (node (lf 56628540203047) (lf 5436448781) (lf 1666395641519816786) (lf 15435874334))) (node (node (node (lf 1171471) (lf 119859653066816) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 1540279456911474710) (lf 3359007)) (node (node (lf 47830836387863) (lf 133056342933606) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 139103053766869) (lf 3318163)) (node (lf 8117288054694580748428) (lf 1745097) (lf 136904835670185) (lf 85772107743256)) (node (lf 3288670247) (lf 5302214727) (lf 68727329415221) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 10994466657705893576714) (lf 114912656949392) (lf 136905573990584)) (node (node (lf 44533509398537) (lf 14630469710) (lf 44533509398537) (lf 44533509398537)) (lf 1089971177395601554) (lf 66526426882121) (lf 3359031)) (node (lf 88520954929289) (lf 35738222026797) (lf 1585320401323032608) (lf 3359091)) (node (lf 53328528777241) (lf 4899528713) (lf 139104396091597) (lf 10940022812))) (node (node (node (lf 9740205152083657170950) (lf 12214362166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288719375) (lf 133605361377491) (lf 3162371)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 1794139) (lf 3547567)) (node (lf 50031738724379) (lf 105565801365660) (lf 7047274595) (lf 3375485)) (node (lf 417827) (lf 1663051) (lf 62129722695729) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 62126769446959) (lf 7852433429) (lf 3522833)) (node (node (lf 14161436819) (lf 16912449632) (lf 14161436819) (lf 14161436819)) (lf 66524816023605) (lf 53332555817037) (lf 3359063)) (node (lf 51129237069845) (lf 106115490054320) (lf 66528037642313) (lf 9664225296)) (node (lf 127005338443943) (lf 14832738507) (lf 134706483716307) (lf 16912449566))) (node (node (node (lf 43432789811215) (lf 126456722931776) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 119311441748167) (lf 3490079)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 1116998273120665752) (lf 139103053766813) (lf 3490145)) (node (lf 1288047087694594070) (lf 1876181) (lf 15906660555) (lf 100065759117336)) (node (lf 3288670217) (lf 1712209) (lf 112434676557187076642734132) (lf 786467))))) (node (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 44535523123217) (lf 1117027414004498644)) (node (node (lf 43432789794823) (lf 639043) (lf 43432789794823) (lf 43432789794823)) (lf 63225878470707) (lf 14430134471) (lf 3260709)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 1135028616763703452) (lf 3342691)) (node (lf 18144022470681) (lf 47833655336967) (lf 15839543466) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 119858445107246) (lf 11208302727) (lf 11208302727)) (lf 837765199679471754) (lf 63227757764691) (lf 1711436585663037500)) (node (node (lf 88520417992841) (lf 16107044942) (lf 88520417992841) (lf 88520417992841)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 119309428072601) (lf 68723839311925) (lf 16309346531) (lf 3309941)) (node (lf 53330676293657) (lf 5973286921) (lf 843855) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 96218744414351) (lf 1089990970819895442) (lf 3326211)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 101167352135846) (lf 1558295504352788506) (lf 3293509)) (node (lf 50031738740763) (lf 35738222010417) (lf 6912794663) (lf 3539325)) (node (lf 1859747) (lf 13758980235) (lf 132506789224625) (lf 12885426206))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 16443449557) (lf 3490073)) (node (node (lf 10182981059645553156114) (lf 16241279077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136902151184567) (lf 53332555767837) (lf 3293529)) (node (lf 88521223397525) (lf 581699) (lf 132506789404841) (lf 9664503824)) (node (lf 127005875364007) (lf 15906611405) (lf 134156727894194) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16241279011) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 53331750395921) (lf 1693419988130267224)) (node (node (lf 96216999387271) (lf 1876035) (lf 96216999387271) (lf 96216999387271)) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 3326251)) (node (lf 118209782145159) (lf 102816351084699) (lf 1786070) (lf 3342697)) (node (lf 18144022437905) (lf 118210990497927) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 126455514972206) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 63227757748243) (lf 139104664527069)) (node (node (lf 6493974569610265067656) (lf 119861129461846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 119311441666201) (lf 3277117)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 893029) (lf 3408249)) (node (lf 106113677893777) (lf 14564270279) (lf 1974385) (lf 10469769244))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 7852433491) (lf 3547567)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 121510733439131) (lf 3375433)) (node (lf 102814874558603) (lf 1441187618913386528) (lf 127558852821158) (lf 9663922192)) (node (lf 1876137) (lf 5436448843) (lf 132506722107568) (lf 14630469662))) (node (node (node (lf 86321394720907) (lf 12885450816) (lf 86321394720907) (lf 86321394720907)) (lf 97318524493969) (lf 1761367) (lf 3375389)) (node (node (lf 1237015) (lf 16912449637) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 68725718556701) (lf 3490139)) (node (lf 121508719763613) (lf 630857) (lf 136905372803273) (lf 133050571571216)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 68727597867123) (lf 1335363)))) (node (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 132505178579089) (lf 136905641238745)) (node (node (lf 95667109314694) (lf 16643981379) (lf 95667109314694) (lf 95667109314694)) (lf 133603213598867) (lf 53332287348809) (lf 3162419)) (node (lf 31337759285257) (lf 102816283967642) (lf 53332287299617) (lf 3285391)) (node (lf 53328528793617) (lf 126457260597382) (lf 16980517101) (lf 138548666662936))) (node (node (node (lf 13745036271623) (lf 138550143057966) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349391) (lf 133605092925651) (lf 139104597409980)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3440961)) (node (lf 17044376608779) (lf 139101174472891) (lf 1941733) (lf 3539321)) (node (lf 105563922071696) (lf 15638077641) (lf 7584161873) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 35737416622125) (lf 5973385237) (lf 3244303)) (node (node (lf 14161207443) (lf 16107044960) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 990912328639266970) (lf 3162451)) (node (lf 120409073868939) (lf 106115557105825) (lf 1908841) (lf 100065222246416)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 1666395641519816754) (lf 16107044894))) (node (node (node (lf 17043571204107) (lf 12885688384) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849681) (lf 1540279456911376406) (lf 3408159)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 864792845495894168) (lf 121510733455517) (lf 3375457)) (node (lf 8117414157133615939732) (lf 1876169) (lf 8855486620552901755048) (lf 10200793112)) (node (lf 3825541159) (lf 5302214671) (lf 68727597867093) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 131955422757008) (lf 136904768684216)) (node (node (lf 82208726765350394861289480) (lf 786510) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1089973376418857106) (lf 66526426882073) (lf 3408183)) (node (lf 101715631349911) (lf 35738222026781) (lf 1585320401054597152) (lf 3391859)) (node (lf 35736342732817) (lf 5973352521) (lf 1135039063399366860) (lf 95667980976156))) (node (node (node (lf 84122371432583) (lf 12214452278) (lf 84122371432583) (lf 84122371432583)) (lf 3154468879) (lf 133605092909203) (lf 3187075)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 101717107957927) (lf 51133398278171) (lf 3178821)) (node (lf 32437673615379) (lf 138551351550138) (lf 7047274567) (lf 3391869)) (node (lf 811043) (lf 50033081294923) (lf 62129722499121) (lf 1335326))) (node (node (node (lf 13624254603) (lf 12483035194) (lf 13624254603) (lf 13624254603)) (lf 62125695688721) (lf 14564368595) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023593) (lf 68725987057755) (lf 3408215)) (node (lf 51131384569883) (lf 106115490054304) (lf 66528037642281) (lf 9664315408)) (node (lf 100616656707719) (lf 15906480331) (lf 134706483716275) (lf 11677319203))) (node (node (node (lf 43433863553039) (lf 131954281152576) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607889) (lf 119311441748119) (lf 3522847)) (node (node (lf 47830836371463) (lf 138554572243056) (lf 47830836371463) (lf 47830836371463)) (lf 1531963) (lf 139103053717661) (lf 3514795)) (node (lf 1288047087694594062) (lf 125358554317000) (lf 15906660523) (lf 102264782405656)) (node (lf 3825541129) (lf 53331750412365) (lf 139104933028083) (lf 1335392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97e12f8269103d 0x97c3aa825d0eb5 0x16842d188a484bf 0x24261da837e920f) (w 0x242e47985a5105d 0x242c2d085a91061 0x19d63a486749217 0x243e0be890d8d66)) (q (w 0x23f446b84a50f21 0x244e0a3817c9223 0xd4435dc64f0d75 0xd4432686b8922b) (w 0x4cc18949178cfa 0x246e39987309233 0xed425d491d8d6e 0x184c3278736923f))) (q (q (w 0x149c2a649218cfe 0x2496257837e9247 0x1cc4493c7330df5 0x184c494c51f0e63) (w 0x24b60cc851e9257 0x604497c6750ded 0x24ce3a4872c9263 0x1a9a49ac7490ded)) (q (w 0x6a428f46a78e92 0x24ce499869c926f 0xb2249cc2210621 0xf6c484493b859e) (w 0x24fe3988612927b 0x94a33fc64f0cfd 0x79416549418442 0x17742c24943820e)))) (q (q (q (w 0x232427087b6928b 0x252618f87b6928f 0x252e3e082210f89 0x6644a6c14702fd) (w 0x6640ca8764929f 0x71414b801092a3 0x1a5e39c869692a7 0xa360e5828d0d02)) (q (w 0xd2a4aac2d7056d 0x1942c449578642 0xc6448c4959849e 0x64c07981809233) (w 0x257635386b292b7 0x664190834d0602 0x25862cb85c892bf 0x158c4b1c1e70a9d))) (q (q (w 0x259e258861e92cb 0x6024b4c5ff0bd1 0x1b124b5c34f121a 0x1be24b6c6610e2e) (w 0x18624b7c73f0e82 0x1fdc00849718ade 0x25d6328873c92e7 0x1ae437ec6ff0df9)) (q (w 0x1b524bcc51d12ef 0x9ec1b146d58e36 0x192e32586a092f7 0x24bc28e46a18576) (w 0x1cfc3a086b492fb 0x424c0c34f12ff 0x1ba24c1c14d02a2 0x261e37b89858e92))))) (q (q (q (q (w 0x1aa24c4c64d0d55 0x262e33b86a98e82 0x21724c4c9890ddd 0x424c1c7e91306) (w 0x52c0a787fb8ff6 0x424c1c98302a6 0x1fb4008498d9032 0x1ffe3ff80108fdb)) (q (w 0x3923f4c7e90021 0x1b224b6c37112da 0x263e34583710c92 0x24924c8c2ef03a1) (w 0x79c12549258956 0x26564bb834e9327 0x1a72402c8050021 0x247430949978e92))) (q (q (w 0x266e4cb86b29333 0x1a8a4cec2850605 0x14e431a499f8c9a 0x1ccc37049a18a6e) (w 0x11dc4d2c6791347 0x1b763a486dc934f 0x192c33c49a98e5a 0x26b606981129357)) (q (w 0x1a424d7c7e50021 0xb5c45e46918c9e 0xb324d8c8731082 0x13e41bf49b383ce) (w 0x210424c8850936b 0x1b7437b49b7908a 0x26ee3a0873e9373 0x742326c64d0cf9)))) (q (q (q (w 0xb5c46d467d8412 0x26424dec84510ee 0x26fe19b88f11032 0x2066478881903a1) (w 0x1f9642487e51321 0x270640c826d106d 0x1fde45a87f703a1 0xc424e1c6bf06e1)) (q (w 0x18da4e2c1c3038a 0x26444e3c5370a72 0xbbc40c89c5938a 0x1f5c2d187ca9393) (w 0x16942d485609397 0x21fc2d18870939b 0x72c324868a939f 0x1a2e2ff861c8c93))) (q (q (w 0x187430f85390cf9 0x14e42f349d18382 0xc4c033831093a7 0x20a410f87fe93ab) (w 0x2766110824a93af 0xd724edc2210b11 0x1aa434f49dd84ea 0x27862ff85e693bf)) (q (w 0x1b4a4f1c5270b0d 0x1d0437546d38e92 0x279e29385ea93cb 0x27a647c856311fd) (w 0x23fa4f5c42b0985 0x18624f6c83704ea 0x1b5433d49ef8bfe 0x22e42b188b68dab)))))) (q (q (q (q (q (w 0x7742b3855293e3 0x20bc2b1883093e7 0x11ac0b980ec93eb 0x27de4d3818082e7) (w 0x94a4fcc7c1104a 0x169c3e549fb83ce 0xc7c3de49fd8faa 0xcb441b49ff8642)) (q (w 0x16ac4384a018f3e 0x245c0c04a03903e 0x281e2b189ca940b 0x1f840084a0993fa) (w 0x226c2d388b69417 0x1fce3f98010941b 0x283e3d7813b1181 0x284629985390bc9))) (q (q (w 0x7ba509c21f049d 0xedc2bc41ef8382 0x94250ac5cd0b96 0x1ed250bc1d904da) (w 0x286643287d50272 0x286e29a85390c35 0x287608182910591 0x287e1da83b90b9d)) (q (w 0x288641284991069 0x1ebc46e84e31181 0x289612d83509447 0x2ba390c7330e41) (w 0x1c72513c05d00c6 0x82c1404a298e92 0x28b64bf834c9457 0x1cba4bac9750e39)))) (q (q (q (w 0x265c39e4a2f9376 0x28ce4ae83029463 0x1ce431e4a35869a 0x72c0018681146f) (w 0x28ee2ab86109473 0x184a2f8c5f10c25 0x17bc3ed4a3d894a 0x290618c8312947f)) (q (w 0x175a38fc7410e3d 0xa1438ec6510e3a 0x28fe51f87dc9487 0xa162c2850589) (w 0x148231ec63f0c7a 0x1a7415c4521894a 0x24cc30a463f8ca2 0xb5c3ca46518576))) (q (q (w 0x2574182493385aa 0x206c16b881e948b 0x193e32786ac948f 0x28f2356c58f0c55) (w 0x14cc2944a3d85b2 0x1a42c64529838e 0xedc20e4a4980ce 0x1632525c5cb0b9a)) (q (w 0xd42526c06300ca 0x165c2c34a4f85ae 0x74c10c825294a3 0x2956019825094a7) (w 0x18d252bc221049d 0xb5c3e34a598b2e 0x26d627a89b494b7 0x18e252ec99b0571))))) (q (q (q (q (w 0xa1c1814a5f8bda 0x1116231844494c3 0x1722531c2e306b9 0x163c2e44a658aca) (w 0x29a6234863a94cf 0x1afc36bc7390dad 0x1b4639c86d094d7 0x1852536c5ef1159)) (q (w 0xcdc31c4a6f8aae 0x20c412d876c94e3 0xb64441425f84be 0x1734107857894e7) (w 0x182430c45798b92 0x29de24f861294eb 0x186430e82130aed 0x29ee10281ee94f3))) (q (q (w 0x1de40084a7d8592 0xc51b86be8ef3 0x73400846bf86e2 0xd7c10582fa839b) (w 0x14e453a4a3786c2 0xa4c1664a7f8c32 0x2a0e14983169503 0x18ea4c7c98f0395)) (q (w 0x119c31a4a858632 0x2a263278302950f 0x146a545c3af0729 0xde42844a8d932a) (w 0x105428f45078a0e 0xb3410281d08a13 0x1792547c2930592 0x12b430c4a9188d2)))) (q (q (q (w 0x84c30e4a938aea 0x24bc28d4a958c32 0x3d40be4a9782fa 0x2a6e14985ea9533) (w 0x1afa54ec7410ced 0x154a1dfc3bf0782 0xc121e0c3b7075a 0x26ac0c04a9f9316)) (q (w 0xcb41a64aa18572 0x2a962f086069547 0x172a4ccc9990699 0x158c2e74aa784f6) (w 0x11dc4dc851e9553 0x2ab60d6835e9557 0x244c375ca9d0dd5 0x173a54ec147098a))) (q (q (w 0x185412a8aaf8aae 0x742558c2e106a2 0x24bc28f4ab383ba 0x102c55bc17f156b) (w 0x4e40be4ab980fa 0x3d424d89a69577 0x137c2624abd9532 0x130c4c3851a957f)) (q (w 0x175437f8722930f 0xa4c2f34ac18dde 0x173c318859e9587 0x7b414c8203062a) (w 0x2b140f081d0958b 0x110c2a785e50bd6 0xe541ba83b1075a 0x20c2562c5270b0e))))))) (q (q (q (q (q (q (w 0x19f42aa4ac78b46 0x20b43f0867d8a9a 0x6141a64ac98a4e 0x5d418c881f148e) (w 0x1e7c5478315066a 0x2afc0a3813b103a 0x1d043a486b50dd2 0x137c312873f0e7a)) (q (w 0x11b42348835106e 0xdfc2f686010c06 0x12343e085e51052 0x2b245628487071a) (w 0x17c034858f104e 0x161c1de83c9078e 0x149c41687e10b1a 0x89414c46e98016))) (q (q (w 0x1f8429386e90bd6 0x169c41746e98016 0x1ba43a4c8230e7f 0x267e4cf86e28dd3) (w 0xc52547c3131039 0x26ac15c4ac58632 0x20da564c17d1357 0x249c28d4acb8b2e)) (q (w 0x26940c046e18dc2 0x5f2566c475124f 0x269c0be4acf956a 0x2a0a568c101134f) (w 0x159c2a74ad3844a 0x167c56bc1e115ab 0x149c2f2860303a2 0x2b661bc882d0fc2)))) (q (q (q (w 0x1d2256dc4030a3d 0x143a374c6e915b2 0x151c15e4ad9897a 0x2b7e293874895bb) (w 0x89a570c6f90a35 0x2b8e2f5858d12a6 0x2b8a1cbc397091d 0x2b7e3f086e915be)) (q (w 0x1d2428683950cf9 0x1ba456f857d0796 0x19f61bc882d0fc2 0x20dc374c3390f3d) (w 0xb2a56fc4df09c2 0x2ab2571c1df05d2 0x1b241b84ae5866a 0x2b9e096877a8d93))) (q (q (w 0x7442cf81e315a9 0x149c2f2860315ab 0x1f8433e874906f2 0x42c3bd467d905a) (w 0x146c49a869c95d3 0x25fc315469d8572 0x2bae03a8180926b 0x1892576c3fd0a39)) (q (w 0x15c430d4aef92de 0x1b8e37f86e295e3 0x89a579c22512a5 0xd8a57ac2990016) (w 0x288441449919322 0x1c0435d8aa295ef 0x2bee0d8836295f3 0x207a352c6bd0d49))))) (q (q (q (q (w 0x2be428d4afd8642 0x2bfe248861e95f3 0x2c0628e892f02fd 0xb1c164802f03dd) (w 0xdfc2cc890a9607 0x2bd2582c82d0cfa 0x153c01981e115e6 0x744305856b0a9a)) (q (w 0x149c2f285eb0b1a 0xdfc1ef859b160a 0x19f641687e10cfa 0xb2a57ac10102f9) (w 0x9fc4c84b058416 0x64c40f87550ef6 0x1f840c28199032e 0xc41664991905a))) (q (q (w 0x81430f4b078aaa 0x153a584c56b0a9e 0x2c362b58b0b83c2 0x2c3e41885a31045) (w 0xe52361c6c306e1 0x1534588c54f0066 0x2c562b186189627 0x2c5e589856703a1)) (q (w 0x16641bf84370a4e 0x19f441687e1161e 0x17fc31a467d8e92 0x2c6e0d487549633) (w 0x189258ec2090aed 0x51c2624b1f8bda 0x1b1e36383709643 0x183a591c60b0bc9)))) (q (q (q (w 0x105c2e64b258e62 0x4ec374881c964f 0x29ac1b846e9828e 0x207c13f875494d7) (w 0x1bba594c199032e 0x3d43e046ef8dfe 0x2cb608082b89657 0xf2a597c4f50c69)) (q (w 0x2cc62c3858500d6 0x207c52382e115d1 0x2cce31a883695d3 0xd7259ac4d909be) (w 0xcd41894b378632 0x2cee2ab85ca9673 0x183a59ec309044d 0x20d45898a210aae))) (q (q (w 0x2d061fe851e967f 0x20b41e5850d162d 0xde458787e100d6 0x19f4293858513c6) (w 0x15ac0e84b178e92 0x7b25a1c82d0fc2 0x12040088b09052a 0x15342a78b130066)) (q (w 0x2cf431d8b231686 0x1f844f185eb00d6 0x20b458b837f07ba 0x1d2433e85270b0a) (w 0x1f862b185c88e93 0xb1a58bc07d02fd 0x1d5259ec2c9005e 0xb9c30e4b4380fa)))))) (q (q (q (q (q (w 0x2d1e06780ec968b 0x7b214fc1c5053d 0x14e430341ed8382 0x182629c86088c0f) (w 0x89a14ec1c50539 0x7040f842278386 0x181629c860483e3 0xa6214dc1c50535)) (q (w 0x14e43054299838a 0x15de29a85768c17 0x167a2bdc5350af5 0xd1412f459f8a6e) (w 0x2a9629c8aa484bf 0x15820ddc1bb0439 0xda41e1421d8a5a 0x158629885fc8787))) (q (q (w 0xa3a2fdc5310bf5 0x6f4145428f837a 0x165629785948517 0x10ca21ac36b0869) (w 0x6e40eb443386d6 0xe2e1b3838a83af 0x1f92292c1bf0a49 0x14b44e645fd85ca)) (q (w 0x27360838ae28fcb 0xa324dfc9bf1391 0x70c559428d837a 0xefe1b483be9393) (w 0xa559c00915a9 0x191c00146458c8a 0x190632080028c8f 0x72a001c6430005)))) (q (q (q (w 0x1a0c0e546438d02 0x1a0e34281ca8d03 0x72a342c6870395 0x1b041b841cb8d12) (w 0xdc636283708d0f 0x16b21d5c6cf0755 0x1d0433845ad8e32 0x199639986648ce3)) (q (w 0x199a32dc71b0cb5 0x1bfc33946678dfe 0x197635e865c8ce7 0x1c0a334c6bd0cd1) (w 0x1ce436546898e72 0x1a3639c868c8d7b 0x1a1a340c73b0d01 0x1cac38546878e76))) (q (q (w 0x190639586408d83 0x1b0a341c72b0d05 0x1c5c32946c38e56 0xe38b80028ca7) (w 0xdc2342c7170d09 0x1bd432a43718e2e 0x1b1637a86e68cab 0x1b1a322c6f50c89)) (q (w 0x1ac433646c78dea 0x1a3e358868e8cdb 0x42323c6b10c8d 0x71c00841c18382) (w 0x70e0e18010838f 0x420e2c1c50021 0x200c00846b18fde 0x1b3e3df80108d97))))) (q (q (q (q (w 0x42373c8090021 0x203400846f59022 0x1c0e3ce80108dff 0x42385c8150021) (w 0x240e840118ea6 0x3600681d08013 0x1492007c00f03a1 0x2a920e8c52b06da)) (q (w 0xcdc4e2452588c6 0x1c660cb8ab88e2f 0x2aca38dc1931579 0x1254363472b8a6e) (w 0x1aa41814495893a 0x3400481c48e67 0x1cee18f834c8e73 0xb323a0c3e70b99))) (q (q (w 0x19c0ac475394f6 0x1aec1a7479d8626 0x1fbe375817e8f7f 0x11d2401c6450d35) (w 0x72a404c6131352 0x1ccc33b480d892a 0x19e448d86148e67 0x205609d8af49023)) (q (w 0x17aa4e2c4611521 0x1f0253dc5e708c6 0x3ec3234a9182fe 0x1922552c18101fe) (w 0x180458a4ab38656 0x24d649a834e9573 0x110a55ec0d70885 0x9541a74ad581ba)))) (q (q (q (w 0xd4448e861495c7 0x172412a85571693 0x245054b4b8b9a 0x17a25a6c00d001e) (w 0x2d461428b4f8846 0x24d249dc2851275 0x17242e7858f04aa 0xcdc31d49358ac6)) (q (w 0x2cde1678b3696a7 0x1e7c19081531039 0x17925aacaa3069a 0x10c41df4b578bda) (w 0x2d6e26184c516b3 0xd325aec58f0c49 0x3dc4044b5f8d76 0x20b41788b4c9013))) (q (q (w 0x2d8e37584c296c3 0x2d96315858f0b99 0x138c19689810c51 0xb8457349818bde) (w 0x2b9e40f82cf15d2 0x2022574c02b0381 0x63c566480985b2 0x2cc25b3c49f01ea)) (q (w 0x1b1c3894b698b2e 0x2dae11987138b2a 0x1a045b6c7090439 0x246c3598ab096df) (w 0x263a5b8c6790cea 0x2a8a2c8c5930b22 0x4cc0be4593859e 0x4ec27184c296e7)))))))) (q (q (q (q (q (q (q (w 0x17b42f78b3289c7 0x2dd614283129667 0x2b042604b778266 0x2de61728aac9583) (w 0x246c30785570b91 0x2df62608b7b8dda 0x1f025bfc6070c69 0xf742c24b818dd2)) (q (w 0x105c58d834e9707 0x2c6e2e585c904aa 0x177456f82270b0d 0x2b7e26c8b350c76) (w 0x2df61de83db16f9 0x2df25c2c5270e7d 0x2cc42c283c715be 0x19f43a48423170a))) (q (q (w 0x20cc4138823106a 0x29645c18b3095bf 0x2b7c2f6867d170a 0x2b7e41988371046) (w 0x1ae43aa86fd126d 0x24de2e48b1b082e 0x24da58dc82d1699 0x2c6c2b385c907fa)) (q (w 0x18ec18c833b103e 0x13843cf84d90b3a 0x2d360d18a8c926f 0x2c6a56fcadf161d) (w 0x2e0e2e48b7d8ace 0x2cc42c283db0af2 0x10725c3c67d105a 0x159c2e585c904fa)))) (q (q (q (w 0x2c6c2d3882f1713 0x174426c8b7f06f2 0x14625c5c8230b2e 0x1be42398b8d87de) (w 0x2e3e37689e51346 0xfd428c89b908e5 0x2e3e5c784c107da 0x20942158b0f1716)) (q (w 0x2c6a5c5c8231052 0x2dfc5c4c3791712 0x20c42d3882f0b2e 0x174441184d90b46) (w 0x2e4e100821c9723 0x17345cacb290f81 0x2e6613e8b1a972f 0xff420585cd0eaa))) (q (q (w 0x279437c85191737 0x18da5cec5a31062 0x17545c0c5ed1702 0x146429186f71452) (w 0x130c1de83ed0b0a 0x2a9c58d4b9f8982 0x2dfc2368ae71743 0x2e8e2cb883514b2)) (q (w 0x1074235827f15cd 0x17245d183e306fe 0x183c30985570b96 0x2e8e2cb8835105a) (w 0x174437d891b1702 0xff45cb4b818b2e 0x2a425cbc5190a36 0xcdc3cf881f0346))))) (q (q (q (q (w 0x864183881d0672 0x17b42e985890c6e 0x13145d183bd07ee 0x2e0433f864f1236) (w 0x2e7c5cb87010df6 0x168c4188597173a 0x208c4148b8b1722 0x2e3a548c5d1106e)) (q (w 0x2a4456f4b818856 0x207a548c8271052 0xc6419d8ae7069a 0x2cd45bf863b08da) (w 0x13843cf84d9106a 0x7cc10e861095bf 0x1adc58d8ae71236 0x18ec56f846d0676))) (q (q (w 0x165c52c8b7f1666 0x1c242d385a31062 0x144c27086870f3e 0x208441584d909ba) (w 0x174425084a31442 0x14041bf4513906a 0x2b9e31d8adf89fe 0x6643cf881f0676)) (q (w 0x1f04599c82d031a 0x2e2e5cd851c966b 0x2e461b182ef1635 0x1e7a5cbc5971669) (w 0x20b409d86e915ce 0x2e8e1fb817e973b 0x20c42cb8b9d098a 0x2614380867f0b46)))) (q (q (q (w 0x2e2c5cec7c10dee 0x168c4188597172e 0x144e41388230a26 0x108c2c283bd0981) (w 0x2e1a1dec7490a4e 0x168c41788310a4e 0x2e1e41988230b4e 0x20dc4148a910a26)) (q (w 0x2a4606486468a27 0x2e0a543c465150d 0x2a1c1bf8b7f07c6 0x174456585a7105e) (w 0x208c5c38837105a 0xd32289c513161e 0x181c31b4acb834e 0x66440f833b161f))) (q (q (w 0xdd45bf85050f82 0x20dc289859706e6 0x18a41198594970f 0x6c5ad4b8b8c4a) (w 0x1c442ca4b5b82fe 0x2e5e2b2854c8b2b 0x155c5334ba5871a 0x2c3a533c60f0c4a)) (q (w 0x1d543e08b170dd2 0x1c042e4867f0832 0x144c28e83750aca 0x20dc2cb84bd170e) (w 0x14140b78b0e8dd3 0x2e741b9837516fe 0x12f437481850a3a 0x165c2d3882f0ba2)))))) (q (q (q (q (q (w 0x1fbc26246e9906e 0x6ac3cf87c10276 0x17243aa85650a26 0x145c1f683f30816) (w 0x20dc2cb86e907fa 0x20bc2d18831097a 0x20d4252877b0b4e 0x1fbe4c887c08dd3)) (q (w 0x244a5c3c5230bad 0x2afa5adc14716b6 0xf343634ba39746 0x148c0e88b310e0a) (w 0x4cc18982850bae 0x1f045ad881d1746 0x1894314858f0632 0x19fc4c28a291376))) (q (q (w 0x147438086f70df2 0x1f7c410882b0fde 0x2d6e2f785a7097a 0x206c16482e91635) (w 0x3bc142864701fa 0x5fc0c085d7028a 0x1d1c39e867f1452 0x2b0421887c11716)) (q (w 0x1b24388870503a2 0xfcc1ff86c30d8e 0x2084415851707da 0x17bc5ad85a70fbe) (w 0x128c2d188310dd2 0x20d4252877b0942 0xbc08581ec8a2f 0xe341e0848f0406)))) (q (q (q (w 0x172c2e48b29173a 0x169c41787c10b2e 0x15945998b9c8783 0x20bc2cb87c10782) (w 0x6145ce43c18b4e 0x12f41e084af0a26 0x1bdc4c28b9f0846 0x145c2d188310b2e)) (q (w 0x9fc1b043c1906e 0x1d543cf833b0dd3 0x69c0d2819d103e 0x2d0c0c04ac1830a) (w 0x172407784190f82 0x20bc1c68565091e 0x20dc2cb8b9d0b4e 0x29925a1c7010cfe))) (q (q (w 0x2d0c54384bb123e 0x108c1e0877b1582 0x145c37b8985173e 0x168c41888370b2e) (w 0x144a1e0c5a7105e 0xff40c285c90aca 0xf042cb85190a36 0x168c41884bd106e)) (q (w 0x2e0441285a7105e 0x1a1c5b643c18a2e 0x183c30984290402 0x1d0c4c2891b0982) (w 0x10a426045138e7a 0x163c3888b7b0d86 0xffc28986251716 0x169c1fe83ed0806))))) (q (q (q (q (w 0xdbc5c545138bde 0x19243878715043a 0x184c11982010552 0x246c31286290c1e) (w 0x146437c86fb1376 0xf042f7851306df 0x20d43ef88211056 0x145c2d385a31062)) (q (w 0x2dfc1ba8b888783 0x20dc2d3882f0b2e 0x20c41e084d909be 0x2e921e0c5d10b46) (w 0x145e39f85138a4e 0x172238ac8330cfa 0x172a3a1c3b1075a 0x2e0a1dbc5cd076e))) (q (q (w 0x149c2c28b3107b6 0x12f438a85a7105e 0x2b1c1e088331442 0x2d0e1a8881e923f) (w 0x1d5401580270161 0xe4c20581850aaa 0x1be450585190a36 0x27941e383e107b6)) (q (w 0x20bc29383bd0b0a 0x10dc21f837f0b4e 0x247c38a882d0e92 0x168c41883c11066) (w 0x168c41888330a2e 0x149c59140278782 0x19f41ba873f077b 0xf04419882d0b2e)))) (q (q (q (w 0x2e3c21185a31062 0x145e48f8027104a 0x1d241b98b851661 0x2e3c2118833097a) (w 0xf0401388250a2e 0x149c2c24027923e 0x180c21b85e48a2f 0x24dc2938b688e2b)) (q (w 0x20c441984bd105e 0x20dc1e0891f0b46 0x9e2d3802709be 0x1dea1e0c1e10595) (w 0x107248fcaad1656 0xde42e485cb1732 0x183c2ab8b7f06ea 0x24de41a86350bda))) (q (q (w 0x11cc23b80c50869 0x1d5413f8b90818b 0x6140d181a1103e 0x248a595cac10ef6) (w 0xd925adc67d0aca 0x1d0c4914365972a 0xf1458d837f0ace 0x165c31a85170c06)) (q (w 0xfcc5524b6d905a 0x1bec3e089910a3e 0x1b944d180490cfe 0x108c22084731416) (w 0xe041c88b230d92 0x19f45ad83750732 0x1f7c410882b105a 0x2db42938a21104a))))))) (q (q (q (q (q (q (w 0x100c53580c496f7 0x10e43a44b8387de 0x282a5c2c82d06fe 0x2c8c49184410722) (w 0xf145c283750aca 0x2dec4f1851700d6 0x149c5b6883709d2 0x147a5bdc4d9105a)) (q (w 0x1bcc2798b9b1656 0x20dc410882b0d86 0x4b41088b1a89e7 0xe0c23b80ef0256) (w 0x147c0c28ac10ef6 0x2cd428f46f38806 0x1bf437984f307a2 0xdd439687350dba))) (q (q (w 0x2dfc49b846708da 0x136441b85970c6a 0x184a279ca21104a 0xa2a379c60f1726) (w 0x207c19083510566 0x2b06151825504fe 0xacc48f8afd0515 0x2bf61518319059e)) (q (w 0xc641908b55151d 0x207c0d78360951f 0xc641428afd151e 0x11cc23b842f1582) (w 0xfbc20585150eaa 0x147a547c4ed0f3e 0x189c5478afd8fde 0x28a44dd86fd0bae)))) (q (q (q (w 0x1cbc39a86bb0dba 0x74437987370e5a 0x1b1c38487050d36 0x16bc410882b0d0e) (w 0x2a3e2c785ef09d2 0x2cfc0a9857d09ad 0x247c40f8321103a 0x189c3098319059e)) (q (w 0x1be437d89bb1236 0x163c5108825106a 0x11dc2118a2115fa 0x2076510882508e6) (w 0xb3c1a48365103d 0x147c3098319030a 0x26ec37d872d0c4e 0x207436f89a30dba))) (q (q (w 0x2a3c1cc84030706 0x288441284d90b1e 0x1e7c41a88330bde 0x209c5bd84f309da) (w 0xd2601385a7105e 0x28a41a78ac10bad 0x207c39b872d0d76 0x1a6c13f860f03a2)) (q (w 0x155c12a842f0e0a 0x11cc23b86c70eaa 0x102c28a85c90b9a 0x20ac1fe83ef0806) (w 0xd962f784e91042 0x1bcc39a86fd15f9 0x208441586870e12 0x2e1a28ac5ef0b5e))))) (q (q (q (q (w 0x291c1648b3f050a 0x3bc4128319123e 0x17bc5108613059e 0x2e8440f469b906a) (w 0x95434d834f103b 0x246c30785570b96 0x1bdc37d86bb1452 0x17bc510851f0e02)) (q (w 0xe0c23b87ef106a 0x20941b285150732 0x20d441984e91442 0x2dec27984ed0f3e) (w 0x9c2d3882f104e 0x1c2437943658692 0x2e5428f43838d0e 0x155c2e485cb07fa))) (q (q (w 0x1b7437d872d0c1e 0x17bc1a483651346 0x20d45bd883309e6 0x209c2d3882f1442) (w 0x2db45bf4349804e 0x112427288370b2e 0x209c2d3882f0692 0xd2656384d9004e)) (q (w 0x175c2ea80cb0865 0x16641e2858486cb 0x1456286882689e7 0xd3a1a4c349004e) (w 0x1a6e1958627045e 0x6bc48fc27f06c5 0x2a3e2ab8960948f 0x1c4439789bb1715)))) (q (q (q (w 0x2b062f786c30706 0x2e2c37986c10e21 0x1b7c36e89bb0e5a 0xffc560842708e6) (w 0x17bc2d383ef0806 0xdbe2d385ef06de 0x14641fe8b7d12c1 0x165c49b87350dfa)) (q (w 0x169c417836f106e 0x20d43ef88211056 0x168c41285d11062 0x2a3440e46c18692) (w 0x68458782550632 0x1e7c4b084190eaa 0x26d427e8565076e 0x20bc41b859709ea))) (q (q (w 0x20ac41685a706de 0x209c41a87df1042 0x168c4188825004e 0xdbe36085d10692) (w 0x169c1c189a91705 0x1c3a27ac3ff0806 0x8cc15482010c92 0x18a430786130de6)) (q (w 0x1b744dd872d0c4a 0xef421184730dbe 0xfbc2d384f50892 0x1fbc28d44f58806) (w 0x17dc5c189a30df6 0x20ac41683ff09ea 0x209441a87df1042 0x168c4188b6d106e)))))) (q (q (q (q (q (w 0x20bc1b788330692 0x13d601388270b4e 0xaa4100839916dd 0x183c3098b3f0466) (w 0x1f7c41586250c52 0x2e12119c82f106a 0x2d6c2b28517078a 0x108c5ab46c19246)) (q (w 0x26ec48d84730466 0x1bdc37c86fb0dba 0x2db427a88370a32 0x1b041c08527104a) (w 0xdbc41985a7105e 0x209c1a485a31062 0x2c43aa4233804e 0x102c0c2805d00c6))) (q (q (w 0xe4428c851b1416 0x19f437d83b3075a 0x11cc28b858d1346 0x149c2118441099a) (w 0x165c3a140b18702 0x271405883bd0e92 0x20bc29386c10466 0x20c4412882d0b4e)) (q (w 0xdbc41983490b46 0x9c28a8027104e 0x8ce4b7851a8163 0xd261a689770a35) (w 0xd921b7cb5f0e01 0x1434510436594d6 0x9e0588027104e 0x2c60ab83c909ad)))) (q (q (q (w 0x153a1decb47025d 0xc521d8c5550762 0xc7c5a644f5866e 0x165c4a28a588a2b) (w 0x1b0631785e48cfb 0x149c28b83dd1661 0x1c4614e83168e1f 0x25823f7c97d02f9)) (q (w 0xc5240ec3b50772 0x24de1128835829e 0x25161e5800b0885 0x299a4d4c59f0b09) (w 0xb1a510c9bb1236 0x15944b04a678526 0x20c42d3882f14d7 0x9c4144ac18b46))) (q (q (w 0x13ec27b837e804f 0xb3c2f6861a95fb 0x1aec4dd834d0c52 0xff428e87010df2) (w 0xd7249ac563126a 0x25bc3154b0f85ce 0x13b41918b2b8a3a 0x153401981ec966b)) (q (w 0xa7c16641ed8a9e 0x2d36248861c967f 0x2c6a5aac2cf06a1 0x2d6e2e58b578416) (w 0x2d7e25684a906fd 0x1dec2a983810e35 0x135c17a82050266 0x2c4c5ad857d1636))))) (q (q (q (q (w 0x29d430f837508c6 0x20a44168563162a 0x9c3e08ac7104a 0x2c4a38dc8270a1a) (w 0x2d525b6c54d075e 0x1c0430d881f0d76 0x107428f846704fe 0x2ca41fe83b5127a)) (q (w 0x15f42e585c904aa 0x20a4013882d078a 0x12cc1bf4b558922 0x3d43bd8b6f896a) (w 0x1724594859913f2 0xff41f783f31552 0x158c2488825105a 0x64c07a8ace96f7))) (q (q (w 0x12cc26b877b0266 0x186a5bec49108be 0x1dec40d82ed0c12 0x2b3a5c1c0f50202) (w 0x264626b81331322 0x17b440f8b610c35 0x1c7c37d85d5125a 0x108c23a86df1346)) (q (w 0x20945be8b831322 0x158c24888330a1a 0x2db42918b5516f6 0x143401388290ac6) (w 0x1f04413871b158e 0x1c6e17983628dbf 0x27e236fc6df0e7d 0x209407a83ef07e6)))) (q (q (q (w 0x12d42488b5f0ef6 0x280427b8afd14ea 0x2ca413f881f126a 0x17242e7875507ce) (w 0x20dc41683fd0816 0x2646013856309b2 0x158c58a846914e9 0xb3c5b08b4293f3)) (q (w 0x17b450f861b04aa 0x163c1f3862506fe 0x280623284d9105a 0x242623283e31211) (w 0x17242e78b291401 0x1be435d89bb1212 0x27e424885190e02 0x20dc41685631322))) (q (q (w 0x2b1c39f802709b2 0x209c3e086df1052 0x172c5ab861e8dbf 0x9c56385970ac6) (w 0x28062cd837e9323 0x2a9c38087bf103d 0x9541fe8b1b0a3e 0x172c2e48b330632)) (q (w 0x165c2b1881d0c76 0x26445638a758922 0xbcc30f4b29804e 0x20a4594873e9667) (w 0xeda594c6df0f82 0x187c3178ac716ae 0x20b44da85690c32 0x24245604ac7804e))))))))) (q (q (q (q (q (q (q (q (w 0x2b1c39f4ac1905a 0x1b7c59489b51582 0xd3236fc827105a 0xc841a748278642) (w 0xc5406c829c9583 0x3d45554ac78622 0xbd458d4b298326 0x20bc41885630c3e)) (q (w 0x2d6a5a1c5a70b46 0x2c5430f85ed16ba 0x2aa25aac8370ac6 0x2c6c28e820b07fa) (w 0x187c5aa87450dfa 0x20c43bd85630326 0x169c2d18b43105e 0x152c2474b439052))) (q (q (w 0x187c30e82cb08c6 0x1f02231c2ed0216 0x20dc26f80271686 0x26464c888290dbe) (w 0x15ac5a1c2eb0c3d 0x172c105861e96ab 0x1cfa5abc5970ae2 0x168c4fa49919322)) (q (w 0x1f43e049f58b4e 0xe7402686be96b7 0x28c1fd80a1006e 0x1304214843116b6) (w 0x1f7c410882b157e 0x6944168b5f079a 0x2e0441284b10ef6 0x1c0432e80271066)))) (q (q (q (w 0x146437b89850da6 0x264424886df09be 0x10c62148b58873b 0x24f6416893d0b09) (w 0x176c2f980c7077d 0x24f21dfc4310baa 0x10c426183bf0a46 0xfdc05180370072)) (q (w 0x19744c28a29073a 0x1d5438086f7034a 0xff420b82550a32 0x20ac2cc85c90b96) (w 0x168c41885630fbe 0x1dec254882d16be 0x12445c088250962 0x9c41986df09be))) (q (q (w 0x27d401340379322 0x25844848a74873b 0x9c41685a31062 0xdc41b839d1322) (w 0xc454540378f82 0x1cfc01b8828877f 0x2db423e8748806f 0x10c64918527075e)) (q (w 0x2c6a23eca2d0c51 0x2c240f6465d85d6 0x1d2622085ea8dbf 0x24d23bdc9b51631) (w 0x3cc0be47df8642 0x20c62048ace9057 0xc4a49ec2ed0c39 0x10c439f49918526))))) (q (q (q (q (w 0x1b7a218c39d006e 0x20bc293861f0cba 0x9c01b839d0b4e 0xce428240278862) (w 0xde2ff8b190c6e 0xe762f28ad50bcd 0xdfa218c20f0aed 0x7d44c745778b32)) (q (w 0x9ac34086948cbb 0x270c36883c28d2b 0x187c17686de8787 0x5fc09b8aa48da3) (w 0x183c2d886248dbf 0x288437d45b18bde 0x2a1c25b473f8df2 0x16c2417c597103a))) (q (q (w 0x1be437d89bb1236 0x16e41a845b18a32 0x17bc31449f58c2a 0x28b6398851a9443) (w 0x192253ac3750a09 0x183a552c26304ce 0x16cc2db8625145e 0xae22d8c5ef0b62)) (q (w 0x4040c04a2f8ba6 0x2d661fe896095ab 0x17ea146c2a10519 0x1154150c6c70e4e) (w 0x55c5694b5b855e 0x2d7630085e495a7 0x2d6e3158b5b0c49 0x165c40e8a8706fd)))) (q (q (q (w 0x245648a8700950f 0x2d861b98379096d 0xc5a5bdc567154d 0x158c3684b7d852e) (w 0x126428f46d18a4e 0x2c96592851e9707 0x17625c2c6e30e45 0x16745bf4b878bda)) (q (w 0xbd430f4b7f86f2 0x10ac23a4b898ad6 0x2e3e21584729717 0xc4a5c8c5ef1331) (w 0x10ac5664b9392a6 0x26241824b9581ea 0x2e6e07a81809733 0x2a82013c0271045))) (q (q (w 0x185c2e44b9d81e6 0x18222cec59d0c6a 0xf840394b9f88ce 0x2e8609e84c287c3) (w 0x2e8e01780d70381 0x147a5d2c2250629 0x1f0a48ac2e1122a 0x13b457c4ba78332)) (q (w 0xcb42768a8c95f3 0x2eae17088509753 0x70a5d6c221062d 0x25e45604baf80ce) (w 0x8641274bb189be 0x18f432f80e49767 0x15742af859081cb 0x157e111824e8abb)))))) (q (q (q (q (q (w 0x9dc2af4bb5811a 0xb841a44bb7811a 0x16ac40d4349894a 0x2eee2d5883e9773) (w 0x2ef609f81430c8d 0x2efe16e83270699 0xc9c1a682ab0c51 0x95c12c86428557)) (q (w 0xc845228ac09783 0x5040a286449787 0x14562708514978b 0xb6e18d82db0699) (w 0x2f1e12b82590395 0x2f2642585a7107d 0x2124007800d135d 0x214c26f88449797))) (q (q (w 0xed42d1884d12c2 0x2e044224bcd8772 0x248c4278491179a 0xee41d785a71096) (w 0x146420587569703 0x124450f873f04ee 0x17bc42285ab1036 0x168c426896110a6)) (q (w 0x212c491884f076a 0x1cfe1dc83af0b4e 0x1e845e6c1530629 0x1f7c18c832d1072) (w 0x210c41d81a7126a 0x287c5c08275048a 0x12b42a9877d1082 0x211439f885116de)))) (q (q (q (w 0x212c1d783731092 0x214c2d5881b0b4e 0xed42d1884d12c2 0x1f4498473f8772) (w 0x102c3e1851f01ea 0x9dc41d8757034e 0x21144208a1f04ea 0x21245b784ad0efa)) (q (w 0x168c42683730922 0xe0a3efc5ab1036 0x13940d4840b1252 0x21142d185a709d2) (w 0x9d413b883b0eae 0xe642488847107a 0x17bc39f85ab1036 0x258442987df10a2))) (q (q (w 0x213c1da85a3109a 0xebc2d3884b1246 0x168c42685cf0772 0xe0e41f83b50772) (w 0x179239fc0091795 0x92a3efc46708be 0x168c41f49298412 0x23c1284b81909a)) (q (w 0x4cc38c87c2979f 0x2f4e0a3871897a3 0x2f2e0ee81e91795 0x1cfa5eac2770839) (w 0x212c2d5881b13e6 0x21242d1884d0b4e 0x2f5e110831493e7 0x1f7a5ecc5290b19))))) (q (q (q (q (w 0x27cc41f4bdb8a4e 0x2f7626f851893e7 0x27da5efc9b91259 0x18ec42949f781ea) (w 0x1aec1a78ac10632 0x20e40d4851f0e02 0x9d44ed87571076 0x24241ed841704aa)) (q (w 0x16643f085cb07fa 0x21142d5881b0922 0x21342d3884b0ac6 0x2f86424883f0b46) (w 0x21141fe8b290f85 0x1f0c2058b2897c7 0x2f8c2e782770eae 0x2dbc5af877d1082))) (q (q (w 0x21242b1884517c2 0x212c4f983810922 0x206c2d1884d0b4e 0xc525f0c83f0b56) (w 0xc6441c822117a2 0x1c0435d834f1582 0x1d5c20581a90a3e 0x95413a82771076)) (q (w 0x258442985cf17a3 0x206c2d1884d0922 0x29525f1c83f0b56 0x1df44928395005a) (w 0x213c2f7861305c2 0x212c4f9849117b6 0xdfc5f088510b4e 0x206c13b88490706)))) (q (q (q (w 0x20fc2d1884d0b56 0x214c248892d0e62 0xdfc232846714b2 0x20fc2d1884d1092) (w 0x1cc61c1841d07fa 0xc6452ac18506c1 0x26ec37e86270a3e 0x189a397c72f0e6a)) (q (w 0x61418c851f12de 0x184c167836306ba 0x20ec2e5858f0e5e 0x2f6c42785ef0e62) (w 0x21442d3884b0922 0x119c52c885317c2 0xff4424837f08ca 0xe0c5f1841d04ee))) (q (q (w 0x168c42685ab1036 0x7742a7472f907e 0x1cbe39787c28e63 0x94401684811515) (w 0x214c3978bd10a96 0xdfc232846714b2 0x27cc1c184911092 0x168c42685a71096)) (q (w 0xe0e41f85ab1036 0x2d82397c5990b99 0x2f844f983830902 0x117c55e4383908a) (w 0x161c1ef83ca88bf 0x212439f481b8b1a 0x1f0c0c988448e7f 0x2af6177836293e7))))))) (q (q (q (q (q (q (w 0x8240f84b6184f2 0x2f862cf851697a3 0x2f6c5b683b906fd 0x254c3a44be38a4e) (w 0x7741254be5935e 0xc5406c831097cf 0x2fae37b851a97d3 0x1e625f6c13b02fd)) (q (w 0xa1c2eb4bef8342 0x155c0e9865097e3 0x10725f9c54d0aaa 0x29141a74bf587b6) (w 0x2fde06a81c4948b 0x17aa5fcc2990bd5 0x87c3884bfb887a 0x2ffe0f382ca97fb))) (q (q (w 0x30060e181c104a5 0xd3a3a9c7530591 0x167a0cfc31f033e 0x89c2c64c0387ce) (w 0x301e27e87a8980b 0x1412604c4fd0f55 0x302e31c863707ce 0xada606ca1b11d9)) (q (w 0x14ac51c4c0f850e 0xb42aa452b86da 0x96c5604c118056 0x30562b1854e9827) (w 0x15da60bc32b131d 0x152c0f74577943e 0x28ae51585ce9833 0xa6260dc5ff1585)))) (q (q (q (w 0x18dc1ee858b0612 0x162a60ec59b0c6a 0x18d431b84cd0612 0xc242648638899b) (w 0xe7414c84d10b1a 0x179406e8c1d16be 0x13263ef85ff0bce 0x14dc14c84cd006d)) (q (w 0x37460e87df0992 0xde2ff85e70bca 0x2a5430c85350e71 0x179406e80370993) (w 0x163201bc5ff0bce 0xe72266c58707be 0x2243a7458b88f6 0x1ec3af407f80fe))) (q (q (w 0x242a03fc07f0f96 0x37414c8c1d8442 0x11d260fc5e70bca 0x65c3ad4c218202) (w 0x1332611c8770f8e 0x1f7c1dc837f183e 0xbd439c4c1f8a6a 0x30961b9837b0972)) (q (w 0x26a2613c5a111c1 0xdc21e8c2509a2 0x37460f861b0fbe 0x17942c585e70bca) (w 0x4e43d4443d8fbe 0x1eda2c5c8590f96 0x26a643387d70272 0x307e46b85a3113d))))) (q (q (q (q (w 0x2132612c4ed0a35 0x15ac39c4c298b46 0x134428b8b6d0a6e 0x179406e847b073a) (w 0x10f621e87df0bce 0x287c615c20b0c35 0x14dc39c837f0aea 0xe7427984d10b0a)) (q (w 0x3743ef843d08f6 0x2a8221ec5e70bca 0x10f42644c2d8202 0x10f62f385e501ba) (w 0x13263b782731101 0x23a400680090de9 0x30c61368008985f 0x1fa2619c26d0e71))) (q (q (w 0x1fa6431800d0012 0x240e181c10495 0x1f4c0064c35801a 0x30e63e98008986f) (w 0x30de61c8c370d9d 0x93c125806115d1 0x1fa600787e895d3 0x30d261ccbe915d1)) (q (w 0x30e418a4c35801e 0x30ee3e98c349873 0x30de3e9800f186d 0x18ec31b84690c0d) (w 0x3400787ec987b 0xb3261fc87b0012 0x182a620c1e5020e 0x184a621c5e714f6)))) (q (q (q (w 0xafc17c4a2d945a 0xec41ca4c45840a 0x31262938554988f 0x92a625c5270a9d) (w 0x181a626c20b040a 0x229a302c60514d2 0x1ef2303c40b082a 0x1dd2534c4df09c2)) (q (w 0x1e22627c7bb094a 0x172a628c8cd094a 0x7941664c538b2e 0x315e205851e98ab) (w 0x29a43d684ed119d 0x316653688a894d3 0x316e3b985ef0edd 0x1ab2370c6e11715))) (q (q (w 0x88440d46ad9376 0x317e110858c98bb 0x30d25a7c5ed169d 0x14d45894c61989a) (w 0x29a45114c6386ee 0x29a61108c4c9447 0x310a632c2f106c5 0x319e005800712a6)) (q (w 0x31a660881e904a1 0x30dc635c1db179d 0x702636c21f0386 0x93c125808f011a) (w 0x2343674c6d98da 0x23c1244c6f811e 0x1f42124c26f03b6 0xbc1284c718352)))))) (q (q (q (q (q (w 0x31d65fb8c738052 0x30da63bc2cb058e 0x26d42824c7984e2 0x31ee2348adf07c6) (w 0x7943ea85a90f81 0xee458e4c7d83d6 0x187a63fc61b0c3a 0x18242338375163a)) (q (w 0xdcc2104b1d98fe 0xde420e441f883e 0x3206204851c8843 0x2f32641c27d186d) (w 0xcdc1ae4bcd8672 0x18dc63d863a990b 0x321e2b185ca98f7 0x314a644c5ab0f81))) (q (q (w 0xbc46424c8b8ae2 0x323e2cb8636991b 0x2d5c61b4c918632 0x32562b88c369927) (w 0x1f440d489950a3d 0x12443e98c7b0632 0x1d3c3e383b507fa 0x954641827b0b8a)) (q (w 0x324c61b8c5312c2 0x10641bf43b5992a 0x2656638874e8b8b 0x248a638c5ab0f95) (w 0x3012641c3b9075e 0x7840ee82990016 0x17ac5798c371927 0x15ac2a74c958a4e)))) (q (q (q (w 0x159c649854e992f 0x16345f08af3186e 0x159c4e54be18a4e 0x30dc11381dd0a9e) (w 0xb2a649c06b0a4e 0x16ac4a54c998426 0x1f2c64982ff1937 0xe5400384429927)) (q (w 0xe4c21f86ce993b 0x11041e486ce993f 0x165c4e54945928a 0xe444a28b231943) (w 0x161c3e98375071a 0x328e2938c93099a 0x1c652c50d0729 0x329c39586ce994f))) (q (q (w 0xf2421c85e50c06 0x1334651837f0b0e 0x329e29387d31926 0x159c2a781dd1911) (w 0xe5438a8c370b3e 0xdfc65383cb000a 0x324c2c384cd1946 0x324e3e585270fa6)) (q (w 0xde453d871517c1 0x32642a74be18a4e 0x30dc2f3829903c2 0x166c591848b0c16) (w 0x8941ca8be106fe 0x145c3e980050016 0x122e2938c930b1a 0x327c5f08a011645))))) (q (q (q (q (w 0x145c29387d30726 0x166c5914a019926 0x2f86293837f193a 0x149c1bc872b0a2d) (w 0x28041ca8be11942 0x324c28b87d30916 0x1794301872a8917 0x272a395c3790872)) (q (w 0xe54395837f09e6 0x149c64985170fa6 0x122e245850d0916 0x16343e582231911) (w 0x135a395c5271926 0x17ac59180d90c5e 0x2022220c4410bca 0x4bc3bb8809893e))) (q (q (w 0x17ac2118ba301a2 0x7743e18c05052e 0x149c61b820503c2 0x1b3c220839d0bda) (w 0xecc1d887cd0e56 0xdd41d7838d0722 0x1f6c64985170916 0x30da068c5270fa6)) (q (w 0x149c1cec3af1612 0x281c58943b381a2 0x149c64f83b30883 0xcc64a43b381a2) (w 0x149c61b856b0a9e 0x1f844e5448b81a2 0x133424583db07be 0x34430087d306fe)))) (q (q (q (w 0x149c1d9839d0a4e 0xe4422043b381a2 0x179c64f80dd0d9e 0x34429383b30bca) (w 0x3445868c368723 0xe741bf43b38a4e 0x180414c8af3099a 0x2c00285270fa6)) (q (w 0x10f41d980d10722 0xe7606885270766 0x13341bf838d1289 0xe4400287d30b1a) (w 0x149c1ce8a7b0bd6 0xdfc50f8b088767 0x153c10189cb0b32 0x1ac28b8c370ad6))) (q (q (w 0xe441ce8a7b0766 0x34629387d301a2 0xe462cc856506fd 0x149c2aa8209186d) (w 0x1f02068c0d11246 0x16943eb439d98e2 0x13342cf85868767 0x126430f87da87bf)) (q (w 0xb9c30f44418922 0x234c24c8c0c8917 0x126424f878a8a2f 0x1e5424d88da8e57) (w 0x12943c3472b8e56 0xb8c1b149459162 0x37414f4a0184da 0x251445e45e18bc2)))))))) (q (q (q (q (q (q (q (w 0x126c44d472b8e56 0x25d431349458f0a 0x18e031824a92eb 0xb2c16380d5053d) (w 0x25661118958853f 0x30da031c06304a1 0x119c2bb4a0784f6 0x9422bbc61f0c36)) (q (w 0x20aa579c20f0412 0x318c61a482b830e 0x12e430c4b0d83ba 0xddc29c837d0a6a) (w 0x25464a889949747 0x1cfa4cac40b107d 0x65c4224be184f2 0x11fc22f4c058f86))) (q (q (w 0xf8602f83e088bf 0x2d8223fc9511845 0x180c5974c238362 0x1ce60078738965f) (w 0x14aa62ac10f18a9 0x14dc1c841bf837e 0x14ae5088b228723 0x2ca2150c5310541)) (q (w 0xda41e14b238936 0x2ca650d8c7e8787 0x118a5d4c1a31751 0x14bc2c844638952) (w 0x1576296855c8953 0x24e04980050129 0xd2204ac00b17f9 0x195c0454349834e)))) (q (q (q (w 0x6343de408b8c82 0x218c3f4459191ba 0x1fa60f28b3e8caf 0x2c4649185271621) (w 0x1dca59fcaf31869 0x1ea25fec8ad0816 0x1f2a63fc74d0816 0xb8c61a4c898816)) (q (w 0x1d40e982509927 0x32661ed83ca992b 0xdec64ec5371661 0x2c6a650c533193f) (w 0x14dc2e54ca385c6 0xe2447c4ca78a6a 0x147c3e84ca9915a 0x79c0ec8a149957))) (q (q (w 0xb2c0f38b28942b 0x32be0338ae8995b 0x15ee2a783b10af5 0x161c2c2806b044d) (w 0x32c6071898e80d7 0x227a659c3530c6d 0x3002206c765081a 0x30c40068cb5801e)) (q (w 0x3c3854cb784da 0x32e64768009001a 0x22fa623cc470aa9 0x30e265dc8bb0bde) (w 0x10ec26b4cbd8442 0x33060698312997f 0xb22531c27b14c5 0x15fc2e54cc38216))))) (q (q (q (q (w 0x324e2998c92998b 0x23b447485ef11e1 0x26342f78c2e998f 0x24006800f0e16) (w 0x3c0e34cc7998e 0x33262998009001a 0x30d2665c00f0381 0xd74184824b03b2)) (q (w 0x20fa666c1cf04da 0x1a143574ccf80fa 0x1abe136835c8d0b 0x2fa418a806902b1) (w 0x15662ac861080d3 0x33461b18279186d 0x1d3a669c1e10a51 0x1f1c0c281a119a2))) (q (q (w 0x250c3674cd18346 0x9dc1274cd5943a 0x336639c831699af 0x23c1294cdb83b2) (w 0x337e13c873899bb 0xc5a670c2930621 0xbc1644ce381a6 0x1f42672c29314ce)) (q (w 0x13b43e84ce78a36 0x33ae18c831099d3 0x4ba676c4151255 0xa41654cef820e) (w 0x2e142ec4cf18056 0x33ce1498608970b 0x92a67ac1e504a5 0x29344a04cf798f2)))) (q (q (q (w 0x33ee0f382c699f3 0xb2416581e10e71 0x484241811099fb 0x83c101848b0596) (w 0xc4c587835f0e72 0x130c5a786288223 0x146c4b78a208917 0x2d3e1368be692df)) (q (w 0x1f5c2d2894b0f82 0x334417787769297 0x30dc19a8799033a 0x33fe2d087d499a3) (w 0x33da4a5c7d71296 0x1f542d487c10442 0x2caa67bc2090ace 0x172c2e7858f07fa))) (q (q (w 0x33444a5827b19ee 0x13b461b831905fe 0x1e6419b87dd0fa2 0x554574494b866a) (w 0x186c5cf861e9657 0x33de178856b19a3 0x183a680c221169d 0x12a6254855d093a)) (q (w 0xb6424f80f70ca1 0x194614382b88abb 0x33224bac9750bad 0xbac6644d03989a) (w 0xd3c4bf8a209a0b 0x34007877892ff 0x1de63c680090f1a 0x7fc1d38493131d)))))) (q (q (q (q (q (w 0x24b428e83d90462 0x284051834f06a2 0x19d432d86b30dee 0x76416540a38cf6) (w 0x240e141ff85d2 0xb241028231801e 0x332462143a7859a 0x19ee286889c8cb7)) (q (w 0x3c00680090fe5 0x9ec645478d9146 0x253409c87ac9917 0x158c0f64d0782fe) (w 0x342e0e18a509a13 0x3324007800d0012 0x342e6648d0a9a1b 0x322c3068c0d1a19))) (q (q (w 0x343e2ff861a9917 0xc42688c41706fd 0xbc46854d13866e 0x89c5284d0b9916) (w 0x322c1788cc905fe 0xcdc31b4d15846a 0x14e468a88631a2f 0x322c1788d0b0012)) (q (w 0x32cc6294d0b8b2e 0x342c00685390a6a 0x32ce64582f10b2e 0x3c29a835318a5) (w 0x18dc64582f11966 0x165c659800f0a72 0x30d2659cc8b05e2 0x345613a8d0b994e)))) (q (q (q (w 0xbc46598d199636 0x8641254c8b9916 0x2e744204cb383a6 0x3cc3c34d1b8f0e) (w 0x243ff4d1d8202 0x4268fc00d001e 0x3c00487030342 0x51c3cc4d21801a)) (q (w 0x3d442d4d23827a 0x2102692c77f0f8a 0x347668e877d01ea 0x349e0c781930ec9) (w 0x347a694c00d0021 0x243734d1f91a6 0x34ae470800d001e 0x20aa696c00f185d))) (q (q (w 0x96c1a749219242 0x34be43b876508fe 0x20aa698c1010575 0x62c3e84d338272) (w 0x34de1e285889a6b 0x34e616a81910699 0xb1a1f4c3e90b3d 0x16ac44f4d3b85ce)) (q (w 0x138a69fc8291a7b 0x1ebc507817d0dd6 0x23041af8aad030a 0x96c03d8a04955b) (w 0x1f4408088b09a83 0x27744144d438a1a 0x35162d085a911ae 0x18a428d85ed1699))))) (q (q (q (q (w 0x14e429a8618969b 0x352613983609a8f 0x17a26a5c2f50f19 0x2e642624d4d8526) (w 0x22f439589149a9f 0x94248ac7871162 0x1ec0bf4d5183b6 0x6643e64d53828e)) (q (w 0x355e43988b11aab 0x1b1a6acc53b1419 0xb845654d5b89ca 0x2ace1938ab29597) (w 0xd2e30a891d0695 0x247627484e50d91 0x226a6aec3c90b19 0x358645c8d5f8b46))) (q (q (w 0x356a56dc4a315b5 0x16ac44d4d5b89d2 0xb2a6b2c8251ac7 0xa7a6b3c1eb020e) (w 0x159c3984d698ba2 0x35b62d088b69ad7 0x2fc26b7c3b106fd 0x75a6b8c8bb1976)) (q (w 0x75e01086430d1a 0xe522afca4d0abd 0x1a361d885551822 0x1472509c08d1425) (w 0x65c3e64c1189be 0x35d627687aa9ae7 0x1c4a6bbc5271419 0x28a41b24d798826)))) (q (q (q (w 0x128425184df09d2 0xd345c8847d0d66 0x35de6bb85e686cb 0x186a6b6c5271ad9) (w 0x1cbc45c4d7b8ac6 0x2dbc49683fd0b76 0x26c412a861d0922 0x22d40cc895f069e)) (q (w 0x34e43c386ab0dfa 0xc8418086a70d66 0x602397c84110e6 0x2ef407e82bb003a) (w 0x19d44cb86a7060a 0x11f425186b3123a 0x22f44d88999069a 0x21043fa88b31112))) (q (q (w 0x35f643981990642 0x149c64bc1dd192d 0x36063fb8a0d1aff 0x8646bb85ed1afa) (w 0x165634185949aef 0x18a411785b509d2 0x1cbc1a785ed0c4e 0xb4c16886b30e7a)) (q (w 0xc044af86a7059e 0x6646bb88bb050e 0xc8442087f51166 0x1f34458821910e6) (w 0x1cbe13887f68d07 0x216a6bbc3cf0d91 0x9544ab46838d06 0x1d1c1d686bb0b9e))))))) (q (q (q (q (q (q (w 0xdfc1c886271246 0x16642f38a7b0bda 0xc844f185270b1e 0x310a6bec8b5141a) (w 0x26c46be88b91ada 0x22e26b6c8730c42 0x36046b64d7d8b46 0x7445de87069adb)) (q (w 0x19441818d710042 0x265c3538a2912aa 0xc8431087f51112 0x1c4a6b8c8bb050e) (w 0xe941eb8d818b6a 0x2884313822f08a6 0x1cf44ab86130c22 0x32ec6b886b30e5a))) (q (q (w 0x22cc44488bd1362 0x22ec43983210c42 0x10cc2ed44539082 0x153c5de85230db6) (w 0xc0c0e9802101f2 0x1a9c51482b70ca2 0x139426f86b3132e 0xc840cc8935069a)) (q (w 0x22244588563050e 0x28346b088bb0fea 0x10ce2cc8d368043 0x187c26f8b6f115e) (w 0x358445a8563126a 0x1e1c45883210332 0x114c01082cf05aa 0x21044398a0d0a76)))) (q (q (q (w 0x216c3418d6d0f9a 0x114e0cc88b08043 0x1a0e2f58a7b0885 0x16324abc1d30579) (w 0x31a42688c471392 0x22e429382750bd6 0x143c44d8a0d0b46 0x122a4e4c021116a)) (q (w 0x2eca245c9bb13ca 0x2ece0bf830500ea 0xd8c69bc2ef0fed 0x35c603a82509adb) (w 0x1fda6b6c1ad1ad9 0x1d840d78363040a 0x360e03a807d04a2 0x2ece33f864f1765))) (q (q (w 0x25b26c2c2751ac1 0x17cc2fa83d3017a 0x18ac0b1817d073e 0x193428e851b0c52) (w 0x1aac38087470ce6 0x4e427683031766 0x222408a8d6d0f56 0x360c3d545f59166)) (q (w 0xaf24b6cabb12b6 0x1aa432583011966 0x226c4b686770cf2 0xa1c2fa87871a3a) (w 0x216c6c288b11082 0x1f444d45f59176 0x6bc16787611a36 0xa1c1b0835d1ada))))) (q (q (q (q (w 0x361442d88411176 0x17d418c83230f56 0x36146b645f590b6 0x1b2434781ba92db) (w 0x27242fa87cc8377 0x25b43c345f58042 0x1a3e0c681930f56 0x2726182898b0305)) (q (w 0x1f342fa868f1161 0x1cac67640218042 0x105460845f59162 0x168c39788b89823) (w 0x2c346234ced9136 0x2c36506852718d2 0x347416a8a5d1a71 0x2c3252ec8410f0e))) (q (q (w 0x86010829b19da 0xdfa586c0fd0c79 0x105c20c8b6f1572 0xe7c35f4ab99552) (w 0x117405e801b073f 0x147431483d50096 0x58c0bf817d0a36 0x193437e873d02ca)) (q (w 0xc0c35586a70ce6 0x6e191813909da 0x22e42d08c4b116d 0x346e138820f0406) (w 0x35f46b6c56718a5 0x360e3fb889b141a 0x7746c3c57f0a9d 0x10544bc83509b13)))) (q (q (q (w 0x18ec1db8ade92f3 0x28ea6c5c8b50b2e 0x346c3fb4d8d8bda 0x8445f8d831a37) (w 0x364629383b09b1f 0x2f426c9c3b71369 0x360c45f4d958056 0x168462988b89b07)) (q (w 0x365e0ee8209116e 0x2e826ccc047016d 0xf5435f4d9b89c2 0x158622785609b3b) (w 0x367e18c8639117d 0x19442a081f903ad 0x22f44d8861112aa 0x22ec14387f51166))) (q (q (w 0x21cc18d831d1082 0x153c10787f683af 0x148c0e98545116e 0xc1c028817e83f3) (w 0x3e407e81bf0286 0x303c15e82d3037f 0x367c2f685d703f2 0x19d44cb86a71452)) (q (w 0x210445d82870d66 0x1506439831b063a 0x175c0fc81bf0579 0x19d44cb86a71452) (w 0x14220dfc8bb050e 0x22e430f87610922 0x22c4138820f04de 0x17b40df86f70fee)))))) (q (q (q (q (q (w 0xb3c4d882d30c72 0x22fc420854106a2 0xc6c18e831904aa 0x365c3fb41bf90e6) (w 0xc0410c824b03f3 0x22ec14388bf0d4e 0x165c6b045419082 0x15c42e545458c6a)) (q (w 0x362e6c587f70c62 0x12446cbcb890fed 0x16842dd88b7125a 0x367c6c588b89b3f) (w 0xd341a789b10a8a 0x216c2a086b30dee 0x22c44398021117e 0x75c6c58d608a83))) (q (q (w 0x265c48d86390bda 0x22fc11a86b30d6e 0x75e18c885b0042 0x1c1c39681d10e39) (w 0xd442dc8aa50c22 0x1fd445988bd1362 0x365a2dcc5a110e6 0x22dc2cd85b916de)) (q (w 0x22d42cb88b90b42 0x22ec1438021117e 0x18ec2f6885b1082 0x8445f81d70c72) (w 0x21cc2a0831b0632 0x363c3e68ced10b6 0x1506571887283af 0x8445f81f904a1)))) (q (q (q (w 0x1acc2a0817f00ea 0xc0c355864d0d4e 0x4e442088bb050e 0x216c43987ab063e) (w 0x75e6c787cd03ae 0x216c1438d8f1175 0x29743e641f99082 0x1f3468d81be8a83)) (q (w 0x75c6c188730a82 0x6fe42d802103f2 0x75e22583cf0d7d 0x147407c80fd00a6) (w 0x253459084c30a36 0x193437786fd1226 0x22c40a383030d56 0x13f456f88af0732))) (q (q (w 0x1fd445a88b31112 0x28ca2a0c4d90f9a 0x2a2438045b98272 0x3f4025863c8e3b) (w 0x4e455d817f01f2 0x19340b2822d0c86 0xb4418186ab0ce6 0x22241a7834d05a6)) (q (w 0x21cc42087f51166 0x1eac2dc813909b2 0x8b63e688410a82 0x3e407e805103ad) (w 0x2c84261851b0a3a 0x1bf40be817f060e 0x1ae433a86a7130a 0x2c820ebc1470d66))))) (q (q (w 0x14402983071312 0x5fc07c80fd0c7a 0x129a028c14702fa 0x1bdc261851b0852) (w 0x14433b867513ca 0x72c362868b1176 0xb5c16984b50c86 0x22cc44482cf1362)) (w 0xe6408a88410fea 0x253c873028e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(13,20771215915279992755492794126762762269),(16,7896044233145682206806),(19,1425454),(27,1139547611231699126),(40,529526884696036568464023805646963806044191),(49,96768768655499),(52,8043694750228364476572),(53,129757540204718),(63,9664061455),(69,1582191371073917348503010435743750),(73,11678122127),(74,8929066404873044705419),(81,214768032062890090241803503869556212477074084810858510),(88,990912328639144075),(98,846853145309220565352855535686),(104,16309346334),(114,1703885830509216127492984450138118),(136,41376846236096820702577374921250455686),(185,121508719665298),(207,11806208973588706598929),(221,2028448957264014187368343803355146),(223,544758301901304197518923055136),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,14905419600110310195234),(230,92918531571846),(232,23757373539),(235,29322491768256012660771711346023892470975764365343),(246,8560329705972183711912),(247,1035923583082487942),(248,1035927981128999046),(252,7896044233145681887283),(255,824254950418882710),(270,13282160193960348811304),(275,102266259726474),(278,42041318309116743468233035868650487840),(280,125355802558602),(281,1715924790516842528),(292,788223404620783751),(303,1080959577744744497),(325,11289668611578937106450),(326,282280554205729115229634494482),(327,11289920815357093109778),(332,102266796662930),(333,133053390700723),(334,133053122240658),(335,1089973376754573478),(336,297140974714950986839901093940),(341,114859759342597481028821024),(354,828762947891413043),(365,11806208973589042167833),(420,4464548965583463874585),(421,36573843362462369485094960),(434,11419330894642318083404831811721506229119512674336),(439,1589806406616678432),(440,14794739153262386675778),(449,14564114486),(453,12027736546106405347334),(456,1085497817962438868),(459,69521204589670402100478086),(462,1425438),(463,16617155289764583561958757454873444358),(467,8412539554211376054410),(469,124523196739434889154707464),(472,127008761258150),(473,16106512414),(474,139104932995102),(475,132506990485680),(478,534854176828931903333271257224),(479,119311374540951),(480,1040432681274646678),(481,30226244894692669982834698),(495,138554573078698),(496,13624279181),(500,138554573168781),(518,79172421288017),(527,16107839632),(528,117112015749264),(536,1080992019110232241),(537,132505849667754),(538,12470512453668838203410),(542,1121530463943147702),(544,8560117965864955469854),(546,1103514963975757970),(553,963817603619627039),(559,119861331779735),(561,9187518998433074962585),(574,37783211921949166198521888),(575,12886081569),(581,1032515441575152628765896966170),(586,122408203798455938494070850),(595,104088910881007367103187570560381676252816599590690114110035853343),(596,4192710258614144095408718211193115768867061794),(612,8929021365024385925136),(614,15168282794),(625,12765709898993713274909),(633,132506319544525),(634,1139516821147566234),(643,138553297944732),(644,12987016787981636993041),(649,1094507216106086601),(650,29319808829428677921341469),(651,125906430140503),(656,106389936675052951844421657),(658,136355885244595),(660,16242229475),(661,9298276039463033012434),(674,1139544860909027414),(684,13872496542763753201720),(686,4464580488031405129753),(687,124256626532491),(688,13724936103172250427444),(699,75264524669134864467296432),(700,74962293209726508034818248),(701,9150666051479267508390),(709,102265051004955),(712,1134992876326101023),(713,11806749441829015650333),(714,277331515718200797126260490274),(718,76473745654662473696542925),(719,138554573168844),(726,1819515828954578990),(728,37783396492999085485949016),(738,8892357580805304320145),(752,134704335896755),(760,13872496542212319518776),(762,41210408681357919746441268823601709073),(765,13724918087124272185396),(766,106115288473654),(770,1117027414004564156),(771,131947905556497),(772,138554908754132),(773,138555110105300),(798,14351864145614343323654),(799,1860017436120989718),(800,14647012050793696149510),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3449143),(806,3514655),(807,3547451),(808,11437499272096421175318),(809,3285257),(810,3318025),(811,12483625018),(813,1135043461848121512),(814,16617053857906804222948496783695994914),(818,3449113),(819,3514649),(820,3547417),(822,3350811),(824,3416349),(825,3514653),(826,3383583),(829,14429143118),(830,9335147008512400974026),(831,3547423),(832,14499591230488700059682),(833,8966135553199758000274),(834,11695686131284848214050),(835,14499591248083033849922),(836,3187043),(837,1139547611231617208),(838,1040455773099180175),(839,64684652580778379609120799),(840,3547439),(842,2271877479334687806636249575604240),(843,3186995),(845,114859759342610675168288800),(846,240188176162094098593387642902),(848,1896046233139855382),(850,3547447),(851,3383611),(852,3416379),(854,1878131345130750012),(855,869298094524981417),(856,80273610948675),(861,3547457),(862,3187015),(863,2028448957264014187361744988487686),(864,9335147006313780453586),(865,14647165200672710262850),(867,14942313105852063088706),(868,15052993570294320398402),(869,80273610948709),(871,80273610948638),(872,75264598474125007253782681),(873,3383631),(874,2744607),(875,3187027),(878,3383639),(879,8296213655892576140887563882962958),(880,284755528881373903497283764246),(881,3514711),(883,1035908187906162790),(884,1085473625686147217),(885,2842911),(887,3514715),(889,931039717331005828323848421448),(890,1089951383434608754),(894,3514721),(895,1080944184179867760),(897,702641815480746012),(901,1116972981198831736),(903,1094504467327066330),(904,8929066404872709161106),(905,277331515718236839119298248748),(906,1139544311555875029),(907,1139516821147689113),(908,3579064710499651502097),(909,1121502421899804825),(910,1589803657770450970),(911,3416435),(912,3449203),(917,136353804386393),(919,1085485169820164182),(920,1044962122311000233),(921,1292566082363998234),(924,15302287528),(925,11806208973589243494429),(927,12215189558),(928,1085489020191482032),(929,132506990485703),(932,1094498968963268755),(937,8486326530506415587462),(956,11275534360),(957,76473745663678469782593736),(966,1376334),(974,65893393987040003142942866),(991,1950094376806252576),(1007,133605831155925),(1008,1121528814205984976),(1010,1621353595046060072),(1012,73146875099735434166681735),(1014,864771402066083904),(1015,29319845686869884500394006),(1017,80273610948686),(1019,14362673238),(1021,981864992377716826),(1023,80273610948704),(1025,11326598117525976858630),(1026,125903880405126),(1028,4464634531228745654297),(1030,20106601897586841678289148997976522786),(1032,1292599620488855608),(1034,86441553801710807428620317),(1036,16912810108),(1037,124259445063818),(1038,139104395927753),(1043,11806479192865622130720),(1045,10551785325185745502233),(1047,1139547061341593814),(1048,279803768576604355822398685206),(1050,846779545692643467),(1155,1884273),(1156,125359158403281),(1157,16108011694),(1158,2629919),(1159,1445673074652561430),(1160,1117024659184681049),(1161,10551947470165694996502),(1162,614082942625095550971297529888),(1163,1292568830941724704),(1164,102816283074587),(1165,3449209),(1166,123315045737123898500644930),(1167,1085473625417711761),(1168,2454458790729400644094515197722649),(1169,133606233923782),(1170,1026940026482163865),(1171,1544752266454679566),(1172,1049435481946013865),(1173,36574286124865180886564896),(1174,12986944725439260139551),(1175,2892063),(1176,1589788262728384526),(1177,1116976274834137143),(1178,5050916748228279694518374927663136),(1179,103366643654795),(1180,103366643826863),(1181,100615380738099),(1182,1121530462130856089),(1183,1589837196700614712),(1184,102816082608270),(1185,828762948495417479),(1186,963853889651286094),(1187,8855419025868775497821),(1188,8855139778499468304443),(1189,106115557187614),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,9664208929),(1193,1094477525801844870),(1194,11437526296992653131814),(1195,1396207697397170198),(1196,129754184671371),(1197,10551974489564368805902),(1198,2629947),(1199,309514328670813196232205615135),(1200,139104396050640),(1201,1044962122311065775),(1202,9187564043226314105007),(1203,1121523864993988761),(1204,1139547611231568050),(1205,19647258394216945615552526),(1206,7896075754493575372886),(1207,309521584070576447957808676896),(1208,1121530463808848073),(1209,963850593868234838),(1210,37783212025555599678210098),(1211,2892097),(1212,279803768724115271212572344337),(1213,1085473625417785504),(1214,1292586425543950368),(1215,309521584070553915114385702944),(1216,309521584070549411513952895005),(1217,707150362641645626),(1218,3383643),(1219,29319845736440270149648410),(1220,2842939),(1221,2580767),(1222,1134987379708313724),(1223,2028448957264014187371642338213922),(1224,1094478076094898330),(1225,1040432131049119914),(1226,819708463931637777),(1227,3383607),(1228,36574286084320138514333728),(1229,2629943),(1230,1414228693312036890),(1231,2810167),(1232,16980418780),(1233,3449175),(1234,2810143),(1235,26599578080260235488083990),(1236,1080966175620202523),(1237,1292563883072307222),(1238,963870386218524806),(1239,819735405792378934),(1240,9150548936445525671993),(1241,1040432131183337622),(1242,1139536064883155144),(1243,1117010367546597430),(1244,2892119),(1245,3416445),(1246,1116998272918749241),(1247,869297544836096124),(1248,1135013220848730158),(1249,14315123807345938333762),(1250,133605831188693),(1251,16980418748),(1252,18136064199188363872485390),(1253,1966110),(1254,100616656593031),(1255,16107700288),(1256,136903694680231),(1257,133606032556210),(1258,103366643826827),(1259,6899852479376994861102),(1260,102816149790886),(1261,129755929600175),(1262,1085473625686343855),(1263,2580791),(1264,1139547611231699122),(1265,133606502359210),(1266,3416411),(1267,133606166642866),(1268,9298280537558256320614),(1269,12765664863547799822362),(1270,9298028305192797995054),(1271,1139547611231748312),(1272,9187528005075795230806),(1273,100059182276633),(1274,931027628072796158036596424736),(1275,26599578080260235488075790),(1276,623997044361412295409798979800),(1277,1040432130981970062),(1278,1884190),(1279,1134992872366907451),(1280,869295345141883040),(1281,12886327360),(1282,19647110820264355939139598),(1283,132504104607774),(1284,16712015902),(1285,783706608773414958),(1286,15436791894),(1287,981870487116439579),(1288,16309330130),(1289,842269899086766219),(1290,614091105974070521880817033383),(1291,869295345141883022),(1292,1035930179346415643),(1293,16711983288),(1294,842274297670213779),(1295,132505715417264),(1296,14020088512500852293692),(1297,138553096110173),(1298,11806208971939372072977),(1299,6494024117452704669832),(1300,3383667),(1301,72846340857885897033891984),(1302,36574286124867380446691360),(1303,93696068076206599713513494),(1304,3121463),(1306,19647258443769736931311642),(1307,9150454358654328242328),(1308,2028404384168011861222355525255174),(1309,1693481561117065272),(1310,13872496542762679066649),(1311,1135043453391888414),(1312,102816283836477),(1313,1860085060180271202),(1314,19647258443765338347929626),(1315,1085473625417687185),(1316,15167873163),(1317,1085497266260017296),(1318,15167774859),(1319,11806461178466844147744),(1320,139104396001450),(1321,96216797241383),(1322,106115489988641),(1323,102816149790862),(1324,139104597450972),(1325,864757652734271518),(1327,139102986403957),(1328,11585073225236054728730),(1329,1085473625686335657),(1330,1085497268072218825),(1331,1094477526137757862),(1332,102816753770665),(1333,1139543212379734217),(1334,1134973634403524686),(1335,1693481561116835896),(1336,1139544860908855483),(1337,9150449786876590481433),(1338,995415378108162204),(1339,13872496542762007986201),(1340,75264635363109006095352008),(1341,133605831123122),(1342,69519986937908557633470598),(1343,9298280542513307254996),(1344,1094477526070509718),(1345,1094477526070542490),(1346,139104060407869),(1347,1139543212178481356),(1349,119311374540934),(1350,29319845722916825407553568),(1351,139104395853929),(1352,123615727512368337815420934),(1353,1121530462063894697),(1354,136905573990569),(1355,29319845722898681519357974),(1356,10551929440923711389721),(1357,1094498968359362743),(1358,27808651491856696322809878),(1359,1292566082363932698),(1360,16926990841650492131688462),(1361,11806479192865420607517),(1362,123616834470152191827386402),(1363,1085497268139204777),(1364,1121528813870252208),(1365,29319698144468883111936022),(1366,36225377855713533313292509806850203670),(1367,132505111232617),(1368,7626978365443625745080110658355225),(1369,123617277192009961460531234),(1370,1292586425275514912),(1371,29319698112917294823981070),(1372,616567590700032066020191707281),(1373,10551803340134145040406),(1374,869291496448458905),(1375,12765709902292852490266),(1376,11806479192865622065184),(1377,1099011914909311159),(1378,102815746965565),(1379,1089974476467519658),(1380,16926990841650492131721238),(1381,11806461196059701379097),(1382,26599578134303431016497166),(1383,29319698112917294823981078),(1384,26599578080272879938953242),(1385,1094495118525128843),(1386,10551929453568162258958),(1387,1085494518957400233),(1388,1753179),(1389,12987052816778052313120),(1390,11437445235497895346198),(1391,1139536064882999453),(1392,1873550777474809888),(1393,1441249191900184608),(1394,869297544769020057),(1395,9335115476166841434269),(1396,792729753094414482),(1397,1288108110657085462),(1398,1585381974309830688),(1399,1589839395724034140),(1400,1121530463808585897),(1401,128104850071694),(1402,10551929453568162258970),(1403,1117010367009726510),(1404,37782510927659966457446429),(1405,869295894964674705),(1406,1026942225773822109),(1407,136904768421977),(1408,29319845686869884500393998),(1409,8486331036855090659496),(1410,824256049930616982),(1411,8523413676186859257991),(1412,1121523315976634537),(1413,1044962122311065769),(1414,963137299869344482792256454666),(1415,1121502422705299632),(1416,1094502268303753416),(1417,1044962122311319752),(1418,1121530463808970968),(1419,10551893412126692425745),(1420,1139547611231781084),(1421,11678318638),(1422,623997044361407791260415492263),(1423,1711502556964683868),(1424,12765561280205473407007),(1425,3579060207452397232153),(1426,36574286156395326617550880),(1427,1085497266327126161),(1428,9187577558973266985127),(1429,8080516174183870578843),(1430,11437373169657520209951),(1431,1139544312226996437),(1432,129757540466892),(1433,1121523865061171353),(1434,37782916796570231252451357),(1435,106114683740217),(1436,869297544366366874),(1437,132506990280809),(1438,101167352135815),(1439,1049464069315485838),(1440,1585381974309797920),(1441,1121523865061089449),(1442,1121530462130938039),(1443,116560246309013),(1444,36573843362462369216593952),(1445,596758433233301074223644999712),(1446,7708187234437712904646561622360096),(1447,1040437628540108969),(1448,134156726722611),(1449,1139540462862344379),(1450,1121523315305275561),(1451,1139547611097399465),(1452,139104396050513),(1453,517249969341432039186687935647780430217282),(1454,1121529913046376658),(1455,1121521666105204940),(1456,869287647553724561),(1457,1292583676697788442),(1458,114856845130878787506634812),(1459,36573216146123571549315086),(1460,1139543212044271820),(1461,277331515718236839119298248765),(1462,1044962122311344342),(1463,1121521666105114777),(1464,710650428004830577800832614425),(1465,1288114707726852118),(1466,103366643630131),(1467,103366642786331),(1468,869298094457725081),(1469,1085497268072095913),(1470,1094477525197996179),(1471,9335169527061703000269),(1472,16107618358),(1473,12987052816778589241376),(1474,1544798451580682290),(1475,1666466560019677234),(1476,1121523315305160857),(1477,12618090910408166268950),(1478,12986944727638820380743),(1479,12618090910408166268998),(1480,309521584070535900715876286496),(1481,8965964399367460831366),(1482,284753715345052483775252078606),(1483,1085494518957547718),(1484,1562782060006162458),(1485,10551929440923711381518),(1486,16926990841650492131713038),(1487,138554908754137),(1488,12765561280206010277917),(1489,136904567341208),(1490,103366643630219),(1491,819708462857895969),(1492,4612122915974116933661),(1493,9150404751430072582169),(1494,102816284008602),(1495,94018647244934),(1496,309514329630138468605683433504),(1497,1072109273213833035960054702106),(1498,96768768483467),(1499,132502896386187),(1500,100067235717174),(1501,12214255663),(1502,123615100291544634567647238),(1503,11806479223652350337056),(1504,117269494144196338226946082),(1505,37781330205425513064038426),(1506,122407096840658888262115334),(1507,122105197422654854925770786),(1508,15436529718),(1509,1040431581226131510),(1510,1139531114798727325),(1511,792729752825897095),(1512,1049465169229701254),(1513,29319808829436374502596625),(1514,8892272008013733568687),(1515,103366643802266),(1516,133056343654570),(1517,133606166700245),(1518,12987070831177367224400),(1519,12654903332112488210463),(1520,869294795520090166),(1521,8966158076695654613196),(1522,601707171482019217629267410998),(1523,1040428282691272873),(1524,103366643761299),(1525,1855536378965327904),(1526,10551947455322220896270),(1527,702614870398582801),(1528,13651113095330338922551),(1529,571996609764109550677930729494),(1530,114912589840528),(1531,98416425255046),(1532,8966135548799832473746),(1533,1094498968963571890),(1534,1134986279256858705),(1535,1040432681274695830),(1536,788210208669253766),(1537,138554573168861),(1538,100059182276625),(1539,1139532216457084956),(1540,9335047917225567240220),(1541,9335151499467107565724),(1542,15369437304),(1543,11437499272096421175334),(1544,106390084321065885076029457),(1545,96718677547955175890878481),(1546,1121528813870399654),(1547,170157800514327138535910310766060564185122),(1548,8597079050343285055622),(1549,9335174031210079281335),(1550,131956831903915),(1551,1966176),(1552,12617969311018801094687),(1553,106114214731921),(1554,12987070831177165439005),(1555,15436914801),(1556,131953609793590),(1557,1121530463204548777),(1558,26296202859679909463449614),(1559,133052182446194),(1560,1026926829792256135),(1561,8412584590757808431250),(1562,125356138160296),(1563,1376286),(1564,846779546095444138),(1565,96768768671774),(1566,1139547061408858300),(1567,12886278208),(1568,824256600088977543),(1569,1135043461848514738),(1570,1116998273120755879),(1571,1040455773099180166),(1572,133606166544550),(1573,133606233923750),(1574,101716571013289),(1575,9150287705671201398812),(1576,9150566928848098377817),(1577,139104396050608),(1578,968374537145409671),(1579,12986944725439192760337),(1580,1135040155125456974),(1581,9298248963432396005392),(1582,1017933375103950986),(1583,124258371461295),(1584,1026922431678636202),(1585,127008962789590),(1586,1121502421899878560),(1587,9298276039463032807571),(1588,1040455770549117063),(1589,792729753027223687),(1590,6899875013318856024094),(1591,788210208870621214),(1592,385054),(1593,96768768532615),(1594,806241102067851402),(1595,6789226074625692450954),(1596,132503030849566),(1597,9335115476167445512380),(1598,100616522227742),(1599,702640713217220636),(1600,12987016787981905813536),(1601,133606166700233),(1602,1139516821147680944),(1603,1121528814205984944),(1604,53331750010897),(1605,139104932995265),(1606,9335174003719671251113),(1607,139104597450940),(1608,139104597450813),(1609,8375691105909326872751),(1610,96768767614991),(1611,1121523315976298665),(1612,119860794843274),(1613,94013546250270),(1614,125909249769676),(1615,15369781466),(1616,1876186),(1617,869296445190422574),(1618,120409946644614),(1619,16175112368),(1620,1135033558256771143),(1621,1585315452715008030),(1622,75264635363083714307678358),(1623,792729752087707787),(1624,136125575894832257351907518491613175422997),(1625,96768767647783),(1626,8412503519914852696198),(1627,1026926829792256142),(1628,16644374648),(1629,9298249001915302977622),(1630,103366643810479),(1631,8117553797862142460051),(1632,846779546229465235),(1633,968375087236792473),(1634,1085495068780265643),(1635,1135043461780930677),(1636,1859752),(1637,1026913085225517190),(1638,58337570707452373815910569),(1639,819684821075894287),(1640,1135044011537268920),(1641,1089995916675719335),(1642,56524071293057988377526302),(1643,1085463728873414798),(1644,1026923530787553434),(1645,68915671624572380816662682),(1646,788223404419457159),(1647,1026926829926490257),(1648,1094478076094898346),(1649,842270998262898835),(1650,1094477526137757831),(1651,1585317652275134494),(1652,68725718106141),(1653,102816283967549),(1654,117659623874646),(1655,65288783485251954930679943),(1656,101167351849095),(1657,9298262511619103187123),(1658,824254950485901447),(1659,9298280542513239957673),(1660,1017916331868340363),(1661,1040432681274720431),(1662,1040456870597681302),(1663,15435964446),(1664,1040437629345456297),(1665,124806986326186),(1666,136904432885943),(1667,86446239585456102966550542),(1668,75264524642109965081100456),(1669,132502963740840),(1670,139104396017832),(1671,1139547611231748280),(1672,8892357580805304287377),(1673,1139516821147631786),(1674,132504104591528),(1675,1139544861982597307),(1676,132504104534062),(1678,963870386016215063),(1679,1376352),(1680,8412471988120525217825),(1681,85768014356507),(1682,963872585039691799),(1683,79167052046361),(1684,8412471982622967382032),(1685,15436415078),(1686,133056209158258),(1687,11806780977473848311855),(1688,11437373169657520111647),(1689,10551803352778528759833),(1690,52780920479773),(1691,963876435545759830),(1692,11806208974138932191257),(1693,1121502422369714342),(1694,786479),(1695,1425504),(1696,19647110815760756311769105),(1697,120402966142999),(1698,869298094524391520),(1699,16711983320),(1700,869298093920878737),(1701,136901614051406),(1702,1099011913835569335),(1703,27808651491857247890653210),(1704,792729753027199111),(1705,86441553675605619815735313),(1706,963823652343128097),(1707,117660629778465),(1708,14362140758),(1709,122408351372412926619615298),(1710,124259512172683),(1711,14362222678),(1712,16107880534),(1713,14362001455),(1714,14362722390),(1715,1040432681274515591),(1716,837770698042949747),(1717,1085494518957334697),(1718,1139543212379472041),(1719,8523422707027896008870),(1720,96768768655375),(1721,963823652342865937),(1722,7895909093815544946774),(1723,123314123327853821684154434),(1724,18611402971252947660349056570519552017),(1725,1121530463808970936),(1726,131955757334607),(1727,1121529913381609641),(1728,269901154809098583199109750828),(1730,963876435009069142),(1731,1067480670539178150),(1732,8744801653057215881385),(1734,1693488165703065656),(1736,133606166569126),(1737,76473450484243694521901232),(1738,1049465169229701263),(1740,62871559003799853940744334),(1741,12765583798204147130397),(1742,16617053870286204615721217694883725318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e40d584191b31 0x190c13282670ec2 0x22240bf805100ea 0x9540a387f51166) (w 0x112c1e781ba80a3 0x130c28d851d00ae 0x279437b83071642 0x14433b86750d52)) (q (w 0x51c0eb84a706a2 0x2b7c45783991162 0xc7c18d87ab09fa 0x22cc444822d063a) (w 0x8d442087f5116a 0x14626c87cd10e6 0x146c18e844b0cb9 0xd441e784c3056a))) (q (q (w 0x192c37b8d3905b6 0x19d40eb87ef13ca 0x244c54e86770cf2 0x22bc1cc88b1028e) (w 0x22cc44484fd15be 0xb5426c87f5116a 0x4e43998d3280af 0x347402b87ab063e)) (q (w 0x7e40df80510f0e 0x8445f884110b6 0x1f3422987cd10e6 0x17b452c405190e6) (w 0x6ee2ff863880af 0x6fe35986a714c1 0x17d20ebc21318a5 0x1fdc0eb88b914be)))) (q (q (q (w 0xd740d782cf0ec2 0x22fc19d896d06c2 0x22c434788bd0042 0x2bb42e641f980a2) (w 0x2ecc2cb8701045b 0xad642d813909c2 0xbbc3c3872b1241 0x210431c85ed0fee)) (q (w 0x7e43d58139117a 0xb3c42d8021117e 0x22ba0fcc05106ba 0x22d41db82b5136a) (w 0x34cc60488ae856b 0x146c380867f1226 0x21043c38d1d0e56 0x28321ccc8b109b2))) (q (q (w 0x1fdc52c863116f6 0x7e445f889b1afa 0x1f3401080511b0a 0x226c33f8b1683f3) (w 0x1d8420a851d0e02 0xbbc45c83630362 0xc6431987f7056a 0x1eac09c868f09b2)) (q (w 0xd7215ac85b12da 0x1a3c1cc82b51a6e 0x22fc02881f91b0a 0x1f34458885b0042) (w 0x7e46458d6083f3 0x860288021117e 0x24b42c783fd0fc1 0x187c2f684910c4e))))) (q (q (q (q (w 0x22dc45c89f11af6 0x17b42488b1480a3 0x163c1fe8627125a 0x22e44f88c870b9e) (w 0x15dc64341f9916e 0x22dc45a88b913e2 0x860108d64856b 0x173450f83e706fd)) (q (w 0x112e48d8a3a8733 0x18a2229c0f91619 0x1a240e844a789be 0xe943f245418c86) (w 0x28a439686130c22 0x16e62938036874b 0x7442eb85610bb5 0x36342a745618e52))) (q (q (w 0x19122fac5270bce 0xa6232ec0850102 0x1c1c2b0468f81ba 0x1b162cb85cc8ac3) (w 0x1c1e29386031add 0xe62399cd1d0f99 0x51c245439988ca 0x79c2fa47e589be)) (q (w 0x27ea2fac021141a 0x28340f385270d1a 0x17d4142895f0432 0x6641a686b71236) (w 0x8442d88b10642 0x22fc6b287cd117a 0x1c1429e81d08beb 0x246c6ad86110e0b)))) (q (q (q (w 0x2e441b286b70946 0x1f340cc834d08fa 0x22242fa88bb1976 0x22fc19088b11166) (w 0x311a1b2c8bd10b6 0x2ffc08385f58a4e 0xb3c0108a0d03ce 0x359445e82e10f0e)) (q (w 0x9545d9492186ca 0x51c510897f0e8e 0x25b60cc832109be 0x148c2c4858f12e9) (w 0x2fdc1e48c470446 0x2ffc67d8107050a 0x25b44578a0d03ce 0x216c19088b10042))) (q (q (w 0x1f346b288bd1176 0xb843c389211976 0x22fc45e8365059e 0x51c4ce87e486cb) (w 0x22be17587f68fcb 0xa322e2c4170b89 0xa361828301018e 0x26ec37e8d5900a1)) (q (w 0xd3c45786b50d72 0x22fc19088b104aa 0x16bc010836510b6 0x1bf46ac81f880a3) (w 0x22c435a86b91376 0xad20fcc5af0642 0x7e41a682cf1ab2 0x216c45f832100a2)))))) (q (q (q (q (q (w 0x35843e685af06ca 0x7e62ab896280a3 0x2ffc163806318e9 0x22bc01042b583ce) (w 0x146028887286cb 0x142457c5a9116d 0x14645888731aaa 0x18d2490c2e90fed)) (q (w 0x24542f682551b26 0x143c5a583fd1256 0x22d42cb89210e56 0xb3c45e80211162) (w 0x28544ac8c768c6b 0x22d42cb872f122b 0x75a31ac6350042 0x18c63b492184e2))) (q (q (w 0x21cc31a88b892db 0x3c4b9463580a2 0x25642b88c7703ca 0x22d42cb872f18a6) (w 0x18d445c83650042 0x40c4b9405180a2 0x20946af805086cb 0x343c1dc843080a3)) (q (w 0x84c58543b98d16 0x18d620c8a648863 0x1c1a028cd6300a1 0x10642e747078b36) (w 0x18d457349758aca 0x15a425a861e93e3 0x35540284a3385da 0x172a028c8731162)))) (q (q (q (w 0x2244a64a3b8426 0x297e0ec829e94bb 0x172a532c98b1299 0xb8c3fb45778aee) (w 0x1fda544c02100a2 0x144544836304f2 0x1ee42f787bc9513 0x2b9e16b834c953b)) (q (w 0xa3a576c88510a6 0x188c30948039006 0x143a585c72d069a 0x2f2c1254b0d88de) (w 0x20fc2d382211096 0xd3418c8cbc9767 0x2b543e38bcb85ae 0x1c0435d867f1766))) (q (q (w 0x2b542ab88109767 0x20fc3e585cf05ae 0xff4205860710e2 0x204603a8bb30a3e) (w 0x147c5d9c40b1155 0x1f6c56a86750dee 0x54c2874c0990a2 0x1d44088c0898eb)) (q (w 0xb4c13081ca9023 0x31de1a6834f05a2 0xc9c32482650145 0x24746ad8c770656) (w 0x19d437b86b30a3a 0x346e5d98c7795aa 0x204c44189050fb6 0x125c4db889711d6))))) (q (q (q (q (w 0x295c03a88110932 0x293a699c18508de 0x322428f4a4f84b6 0x1ae433a86fd15aa) (w 0x102c55a4c898d66 0x293c3e3887115aa 0x2eec69bc07f1912 0x1f6c03d8c089aab)) (q (w 0xb4c60b4d599aaa 0x28144b5840f05a2 0x1ec60bc10118ee 0x220c48287db04b6) (w 0x26dc44b88eb1026 0x356424c84970926 0x6142378d33004e 0x1c0418c87be98ef))) (q (q (w 0x102c110851f062a 0x28e23dfc255107e 0xd440bf82df00ee 0xc9c21686bb0cfe) (w 0x2a344c387010656 0x210c00984df0a36 0x53c0a58153135e 0x20ec3e187bf0266)) (q (w 0x95442387e3107a 0x2bd45488c20885b 0x1f2c364807700f2 0x102c20988870fe2) (w 0x147c296845909d2 0x1bf430a86130a36 0x322433a86dd1236 0xd4435986b70d72)))) (q (q (q (w 0x24c428f445985ae 0x21c4080840b00fa 0x95421684590f8e 0x281403e88ac885b) (w 0x214c3ee82d70202 0x35540134459910a 0x10b612a8459085a 0x22aa22ccbc50395)) (q (w 0x1f6c60487bf80fa 0xcac22c442d885a 0xd3c57a82ab05a6 0x1aec33f89bb06a2) (w 0x305a155c7010df2 0x220c48287db0f7e 0x26dc44b88eb1026 0x10b424c84970926))) (q (q (w 0x6142378c7704aa 0x201439c4459836e 0xb2416581ff03ca 0x201650e818101de) (w 0xb2c10c81d30485 0xc6409980ef062a 0x19fc1a7817f0302 0xe2a121c6bb0d22)) (q (w 0x3144b580230b52 0x1b3430785ef0c46 0xdc434385570db2 0x200444786408047) (w 0x7fc0a48cd90cd6 0x3fc07d8049043e 0x5fc0c0880501de 0x54c25e815b05fe))))))) (q (q (q (q (q (q (w 0x336410f87f28093 0x228c4b681d903ca 0x19d437b851f0816 0x1a1e0a98a1d0092) (w 0x173c45088870045 0xff420584130c0e 0x146c28f84e909ca 0x90c37287010e6e)) (q (w 0x12f4343802704b6 0x1a462d580268047 0x1f2c2d387d5056a 0x1f466a40238046) (w 0x93c0f2821f0fe6 0x1d403f802704a2 0x8e50e8b0d0046 0x21c403e86871405))) (q (q (w 0x8e01187c7161a 0x1c04013825b0485 0x102c03e851f0d0e 0x220c3ed850f1156) (w 0x25b2011c46f0046 0x336c031468783ca 0x263436cc21f029e 0x147a400c8f10d0e)) (q (w 0x90c380888f97fa 0x9c03d825b1523 0x8c44287dd1002 0x87c41a4023943a) (w 0x229c138878c9003 0x20d6284851f0816 0x3354402807d0fe5 0x20164a18a1d1002)))) (q (q (q (w 0x87c0778aeb04a5 0x1f1c3f6820303fe 0x201418c834f187e 0x20d438086bb0cfe) (w 0x20164a18255143a 0x94c077807512d5 0x336418c820303fe 0x20d610f814f1002)) (q (w 0x11dc37985430bad 0x22a414280ef0bde 0x80c53382c70596 0x221c6ad870d0502) (w 0x102c20988ab1142 0x1c9439b851b0a3e 0x1ec12186e50e02 0xa0c2d7802704aa))) (q (q (w 0x8c402802718e2 0x1f7403d8a908507 0x201401382550506 0x8c4028a030046) (w 0x87c0a78cd88047 0x1a1c4b6870b03b2 0x15602a83c28507 0x9c1e1c5ab1155)) (q (w 0x126428b82830a87 0x250c41a870a8507 0xa0c2a18255143a 0x126428b88830fb6) (w 0x6dc22c8a1d0046 0x188c28d4283830a 0x1bdc22cc613069a 0x19e433a891b0d66))))) (q (q (q (q (w 0x1acc39684588a2f 0x116635189970dfa 0x150e56a8c951a61 0x2e444cc85f9051d) (w 0xc4c00183190d32 0x13c00e8285018e 0x2bd469882b90266 0x11643a7810115aa)) (q (w 0xbfc3ab82d70a2e 0x1dcc3a8875d030a 0x42001c4990eb6 0x188e3b486870db2) (w 0x1d7c31185ab0ea9 0x250c41a80108c47 0x1a1e12a8a1d0ed2 0x1a1c3aa85ab0ebd))) (q (q (w 0x6143a781b70c46 0xc311ca1d0eb6 0x295a141c2830ee2 0x356401386879022) (w 0x225c68d4699885a 0xbe236cc81311d6 0x295c57b47518416 0x1b6403a875100f6)) (q (w 0x126424b89b70fb6 0x20da34cc46f0d32 0x12643a88d590d0e 0x207a34cc699120a) (w 0x126469b842d0d0e 0x6dc34c88831076 0x1dc2343c283030a 0x1a1e34380038006)))) (q (q (q (w 0x33246008c6711d1 0x24aa1d3c3a71722 0x2a04663878d0816 0x91c10f83a68d33) (w 0x79418983170632 0x31d41678699057e 0x28ac4534247830a 0x147c2ab83fd0816)) (q (w 0x246c37e86150a12 0x96c1a886b70d72 0xb3c0c28247004e 0x7041664247836e) (w 0x1ce40078009001a 0x126412388f1074f 0x30fc65c824788de 0x147424c8bb28d33))) (q (q (w 0x47c34c47558a36 0x1a66141868705d2 0xba434c8769074d 0xa0e141811f0d0e) (w 0x2fa4124808d135d 0x1a1e1378221049e 0x145c57a8af90f31 0x2f5c099868705ae)) (q (w 0x57c1a646878932 0x1bf43598af50a36 0x57e35189970c9a 0x74c48d8a6f042d) (w 0x57c2a18d310cf2 0x214c3de87dd05ae 0x9bc02283430d0e 0x2ddc15c46878932)))))) (q (q (q (q (q (w 0xb5c28b845915ea 0xd0c61b873f0202 0xd0c18946998932 0x9542e788fe900b) (w 0x18541a885570b82 0x19d41fe891b0d66 0x17060be8acf0cf2 0x2b5423b83f10a3d)) (q (w 0x1ae433a86dd0dfa 0xc6457688ad0d66 0xa142e081330626 0xb5c080815f0572) (w 0x204642987bd0fba 0x1a1e24c86870d32 0x1a6613783431979 0x6ac343c6871972))) (q (q (w 0x21c241ac1850506 0x1b7456a847707f2 0x146c38086f70cfe 0x20ec24c84ed0202) (w 0x1f1c44288830f4a 0x3ec09b86449457 0x2240c0817f01fe 0x1c040e5867f107e)) (q (w 0x146c12c825705ba 0x1e842768ba915f2 0x126442387e3107a 0x190433581489523) (w 0x34c4120818095d7 0xb5c080851708b2 0x2a4624c8a9115db 0x1f0c3cc82d715f1)))) (q (q (q (w 0x2012548c4991522 0xae40998b77850a 0x4040af85c11767 0x1264548881082bf) (w 0x2bd409a865c8b83 0x1c045e3867f15aa 0x2ea457c851b05a2 0x224455481189da)) (q (w 0xf4c3154be995aa 0x2a8c1688bc70d8e 0x1acc37b834f0a3a 0x2fa433b86751376) (w 0xcb440884970926 0x1eec42887db09da 0x225c4758813120a 0x28ac41a80270b82))) (q (q (w 0x170614181ab030a 0x335c3da85a10f6d 0x1c0c10f808d13f6 0x299c03186f49023) (w 0x20141498c2e906b 0xb24187824e982f 0x5f40bf80ef00ea 0x55c2874c678266)) (q (w 0x305c6338cd518ef 0x26ec510883503b2 0x95438086f90cfe 0x13b41968ba90a36) (w 0x20464a18a1d1022 0x55c18c8a231519 0x95439c83170622 0x234129824f03b2))))) (q (q (q (q (w 0x2044478898d043e 0x250c50e846f0932 0x20d60778b729023 0x1acc16483170cea) (w 0x76412a834f0e72 0x87c0468253049e 0x1eec3ed870b065a 0x250c40888ed120a)) (q (w 0x16ac3d44811943a 0x1bd25b9c811004e 0x1ce44e68343174a 0x201450e829311d2) (w 0x22543228bc6974b 0xb24149880f11ce 0x20404280ef01f6 0x1b3a407c17f02fa))) (q (q (w 0x2c343ec815719ca 0x28845d28133101e 0x1c0437c867f1376 0x2ea457c851b05ba) (w 0x28745b984ed065a 0x203e24c8811004e 0x89444ac3430629 0x2e962d588ac96e7)) (q (w 0x203e4078811004e 0x19fc0bf80891159 0x23da5d4c51b0e02 0x41c16581eb0b52) (w 0x305c5b9870a982f 0x203c4088027143a 0x19da60bc1850356 0x55c0be88cd0916)))) (q (q (q (w 0x339416481c101de 0x319e099829314ce 0x16c3598ae30165 0x1c2c33a83fd00c2) (w 0x474083817d0fde 0x4cc3ed818501de 0x7ac26a8bd8992b 0x5fa5ecc70b02b2)) (q (w 0x1aec33f834f047a 0x233421584e30de2 0xb2c1878bd902ae 0x319c4808c950592) (w 0x13b41968c170266 0x203c48287bb0fb6 0x6ac0c28811004e 0x14f42a0480f943a))) (q (q (w 0xcc419782010a7b 0x288430985d70c1e 0xa1414988810bde 0x1bdc51487eb10f2) (w 0x1bec48d86f91376 0x2012100c4ed0a36 0x19fc10082c9106a 0x13b424c851b0e02)) (q (w 0x150644188850f4a 0x6142e0880f0f8e 0x150a2e0c2830356 0x2a443d0879f0ea2) (w 0x2be43cc851708b2 0xe9a22cc2cf0932 0x1ecc22c879f85d2 0x116624c82cf15f2)))))))) (q (q (q (q (q (q (q (w 0x108c26984e310e9 0x17b42f788811a9a 0x1bec4c2891b0c26 0x80428d88050dee) (w 0x1f1c3d28a2b09da 0x80624c82cf08b2 0x221424c82cf02bd 0x1e7c429415f8f7a)) (q (w 0x80447887dd02be 0x1d442a18af682bf 0xb3c237885117d2 0x8041748cb88403) (w 0x2be43598675132e 0x24143dd87db1546 0xb3c08f815f1106 0x61414181ab0b82))) (q (q (w 0x17a42118c208403 0x236435985ed0dba 0xc645c8834d1332 0x28e2141c7d10626) (w 0x2efc064832b04ca 0x2bd4610834d06a2 0x1e432686e30d66 0x30b4351899700ee)) (q (w 0x234414182850572 0x1f44080888d0ffa 0x74c4a08af68507 0x2b54698807500f6) (w 0xd343598675132e 0x116623783130632 0x1f44616807d113d 0x1f4422c82828a87)))) (q (q (q (w 0x236c46e8543050a 0x11bc42289bd18ea 0x8943ff428390ee 0xba422cc9cd143a) (w 0x9a2a1c3171a3e 0x227c03e85ab0092 0x28a42ec842b1182 0x2841d1803c8093)) (q (w 0x3ec322804d013e 0x19540bf818101fe 0x27e4a189d6809b 0x72c026807b004e) (w 0xc641958347062a 0x196439e8a210143 0x1ff446881150092 0x17bc1488285111a))) (q (q (w 0xb742a1829311b2 0x19fc02445c185be 0x235a3a8c7370e5a 0x16f40138255122a) (w 0x189c697834f0b1e 0x1cf4359887711a6 0x12432c80a10b7b 0x22343fe88d1022a)) (q (w 0x23642f78291050a 0x1d943e885430526 0x236c43b82df05ba 0x175c195853c8143) (w 0x19dc33a871f0b7a 0x183c16e82df0142 0x1ff446887510c26 0xa4c46c85ef050a))))) (q (q (q (q (w 0x21dc3b287d10a86 0xba468f40a191b6 0xf5c117880c8a7b 0x2efc39e8627069e) (w 0xf405243d78d66 0x1341e883d900f2 0xd1c0e58655092a 0xb7c2e083d70656)) (q (w 0x22343fe88d1022a 0x1acc5df8659093a 0xa4c46c85ef0092 0xc5201ec543050a) (w 0x289418c8027013e 0x124359803d069a 0x23642f78291050a 0x311a01ec5430526))) (q (q (w 0x9c46a894303ce 0x148c44f85ab0b4e 0x19dc38f80498bae 0x17bc29e80a1007a) (w 0x150c142829311b2 0x1d9446d846f030a 0x5fa01ec8770fa2 0x273468f404d921a)) (q (w 0xf40a7814b0ffe 0x1d9446e81850506 0x8844f1403d8402 0x18ac01388d50b1e) (w 0x26ec46c85ab0b4e 0x2a8c23e86b50bde 0x21dc19688db137a 0xf601e81b6813f)))) (q (q (q (w 0x19d44cb8bb315e9 0x26f40808aa30d66 0x21dc3d787d1108a 0x28a402440a191ba) (w 0x2cec307404988de 0x163c25483d711ae 0x189c16f825509de 0x2a8c5df834f0c52)) (q (w 0x124359872d0e7a 0xa1414988d90bde 0x1ff446888050093 0x21dc3d7832d111a) (w 0x125438240a591ba 0x2e4427885d70c22 0x246c46c8a210bde 0xa141498a291376))) (q (q (w 0x201435986b50d6e 0x234405282cf1546 0x21dc3d7832d111a 0x122c46c40a591ba) (w 0x26ec51188c11442 0x5f43ff867702ae 0x237416480ef020e 0x1241ebca1d0266)) (q (w 0xcb444687fd11a2 0x392024c8dd0f5e 0x58c2fc85f70096 0x19c4196847d02ca) (w 0x9a025caa30d6a 0x227c3ff85ab1882 0x12c511815702aa 0x4cc44687fd022a)))))) (q (q (q (q (q (w 0x1762072c7af11ba 0x23642f78b9108e2 0x3ec07282850526 0x28a40be817f01fe) (w 0xb3c55186b30cea 0x28405281330092 0x6ac3d787d1065a 0x21dc46d88dd007a)) (q (w 0x9a01ec1850402 0x12611e8075167e 0x80656a80e584aa 0x186c2488383151a) (w 0x21321ecca1b0c3a 0x2b5224ac73f0ae2 0x16ec30f84950092 0x146c28e82550922))) (q (q (w 0x1d1435d86fd069e 0xf642f686290e8e 0x241c24a40499436 0x1cfc1c18b890c3e) (w 0x52433686da87b3 0x2b7224ec0c9086a 0x1af40a4838b018e 0x14bc36489c30cda)) (q (w 0xd3c35a89bb0c4e 0x7c30f82a101ca 0x124424b836707f2 0x13c24e8c2108f2) (w 0x4041688ad515ea 0x13a427284df07b2 0x18344cb86dd0092 0x26543ab44a99436)))) (q (q (q (w 0x2641f9875e89df 0x13be28f84ef15aa 0x8043ab82690929 0x13bc248861f0403) (w 0x12a435986f7069e 0x26ec5a644959436 0x12a633a86f70cee 0x17346ad880b0395)) (q (w 0x189c2c7852f045e 0xdac1cd82a109e3 0x308423b83fd0b76 0x139427482550a3e) (w 0xdac23c453d8202 0x16d438985bd86ce 0x17b4313852f045e 0x14f424884970c3a))) (q (q (w 0x13941ec810105a2 0xd3c0fd84a909d2 0x26ec4d186b30dee 0x125433b86790cea) (w 0x6e415e44958c1a 0x5243358641037a 0x11dc027801f085e 0x2b5457a8c210b7a)) (q (w 0x265c36e83d90202 0x1bdc277834e8a7b 0x1762277c53d0d66 0x19ac0a4842f018e) (w 0x26ec313852f0d86 0x13c072834f0d6a 0x40456a8af50b7a 0x286c36e8a2907b2))))) (q (q (q (q (w 0x1acc100834e8293 0x187430f85ed0292 0x137c2778491092e 0x286c02484e909ca) (w 0x151c1c54149892a 0x270c15e86bd004a 0xe6c27885310ba6 0x11dc1fe85bb07de)) (q (w 0x1394274851f1842 0x80608085bd04aa 0x189c297822f1b01 0x124424b861d0bda) (w 0x40416885bd0402 0x13941a783d903f6 0x268c35986f709d2 0x19d425489bb0c96))) (q (q (w 0x12540a486770cf2 0x740638aea8293 0xae42de804f0372 0x40456a8af51a62) (w 0x1b7402484df07b2 0xd343598675132e 0x88401341498292 0x6f4063880283f7)) (q (w 0x10be03f81fa8403 0x8bc2df83d30e25 0x522117c62d0a3a 0x56c17f83130632) (w 0x13be2b885ce892b 0x56c0a4c2ff0291 0x13c601e81850356 0x174425f84e50939)))) (q (q (q (w 0x2e7c02784750a36 0x186c30f8af50922 0x39432686e30dfa 0xd1c15c8c2d0d46) (w 0x3072072c1011436 0x127630f8b890ae2 0x135c36688c30d01 0x151c21183e10716)) (q (w 0x5ec1f7839b004a 0x49423b84750a3e 0xaf40dc849d0922 0x19d432589a30dee) (w 0x6ac0c28ad50cf2 0x10bc0f98101062a 0x1ce418a82850356 0x12445f541259436))) (q (q (w 0x2b5424e8675097f 0x11bc56c81248a7b 0xc64193832b007a 0x61401e81ab092a) (w 0xe0c24e412589e2 0xc5409287390b6b 0x61424a84f10632 0x49601e8a1b0356)) (q (w 0x125c249840f0d91 0x104c48e44958a3a 0x1244278c51b0a3e 0x240f9849d0c92) (w 0x260c3b188c30ff2 0x16fe0a98a1b05fe 0x12746178cc90d05 0x146c26184910856))))))) (q (q (q (q (q (q (w 0x4cc23785bf09be 0xcac19381530296 0x27940ad83110292 0x16f433a86f70cee) (w 0x4cc57a86791346 0x92c01341498202 0x16fe0e982550476 0x1b2428e83d30c49)) (q (w 0x170624b8493123a 0x1ca427884930bf6 0x17de3b188c30c92 0xa84312852f131d) (w 0x14741e784970926 0x17dc26f8abf0a36 0xb442df834f0656 0xae42e881b903ee))) (q (q (w 0xa14187829d057a 0x54c0a5860d0292 0x192c33b89bb13ca 0x16f433a86f70d66) (w 0x4cc57a86791346 0x9941a841498202 0x170427845bf85a6 0x230c3fc85bf0c92)) (q (w 0x16cc38945bf8ec6 0xf3c24b84930a5e 0x2afc28d851d0c4a 0x16ce34d85bf09be) (w 0x5a40d581850291 0x189421287128293 0x10544f289bb0986 0x1fbc33b840f0826)))) (q (q (q (w 0x12a220ac4df02fa 0x137c0be84150656 0x4bc020873e882b 0x18742f6841501de) (w 0x1d5c4d788430706 0x59c0a48847107a 0x4cc0a7814b02a6 0xf40d58185024a)) (q (w 0x1f5c0688cfe8083 0x187c0688b9e824b 0x52650489fd0c36 0x186a0b3cc9b0f95) (w 0x52401e45bf9412 0x26ac57a40418082 0x14d461a41498202 0x16cc01385ed0c32))) (q (q (w 0xd4419382550476 0x1bdc69885bd069a 0x26ec32589a30d66 0x19dc33c867513ca) (w 0x4cc39f810115ea 0x18fa2d9c18502a6 0xd3439f86b30202 0xdec03945f78632)) (q (w 0xc540bd805d0e72 0x2baa31fc2850bee 0x2bd402780c715b2 0x2b5469885bd003a) (w 0x40433a89970dba 0xd3439f81bd0d66 0x18fc18983190bee 0x61417f846f0b66))))) (q (q (q (q (w 0x49c0918c3702b6 0xf402082cf05ea 0x1a1419940418356 0x177c2b883de818f) (w 0x27a2091c61d0c3e 0x147c248861f0b46 0x2b5433a86f70b4e 0x6144568bfd00fa)) (q (w 0x1f740d58773007a 0x2062093c04110a6 0xf4020812705ea 0x7ac2d488c68083) (w 0x41c4a182cb004e 0x1052093ca1d0ff6 0x125c20788e70542 0xda4212842b08e2))) (q (q (w 0x2afc261851b0a3a 0x12a44f286f7064e 0x137c30686770cea 0xb2c0ec8738837b) (w 0x5f403d80ef004e 0xa860998a1b02fe 0x4cc17681bd024d 0x188c17682a10526)) (q (w 0x1052093c2ed030a 0x260c35886cb0bda 0x484083861d0022 0x54c09382c901de) (w 0x61417f8133029e 0x49e1768a1d0356 0x1ce20dec9cd0011 0x48416583338412)))) (q (q (q (w 0x105650d861d0c36 0x1740bd45b385da 0x1fc4b5405d862a 0x3bc125802704be) (w 0x82410785710596 0x17418c83090e72 0x3ac30f81bd038a 0xa4c2d98cf3173e)) (q (w 0x287450d81ab030a 0x340e145f785da 0x484083861f0412 0x17dc18b82c9058e) (w 0xbb450e8a1b024e 0xb2a093c041007a 0x53c367810718fa 0x92c48545f7943a))) (q (q (w 0x8242b5820f0ae2 0x1b3c02e8309186e 0x2e7c075861f037a 0x286c14985b319e6) (w 0x187a31fc2ed143a 0x48461b86418412 0x17dc31f82c9058e 0xf402082ed024e)) (q (w 0x7ac2d488f8824f 0x41c4a182cb004e 0xbb450e814f131a 0x18fe03d896a8bef) (w 0x92c12f80ef004e 0x82410785710596 0x17418c83090e72 0x3ac30f81bd131a)))))) (q (q (q (q (q (w 0xa4c2d98cf3173e 0xbb450e8a1b030a 0x97e3ee81ab0ee6 0xb1c09086411031) (w 0x49c2fb825f0592 0x10601e804105da 0x18740978601168d 0x229429384cc824f)) (q (w 0x1ce212fc5ab0b52 0x97c5b745f79436 0x17dc12480270246 0x36414e830f1436) (w 0x48e06c829d12a6 0x1c041c1867f15e9 0x48a124c4910a36 0x1040db846f18ee))) (q (q (w 0xd0c1884123807a 0x114124812e84bf 0x34c0668a1b001e 0x19c0998a2302b2) (w 0xfcc19687a8819b 0x2bd429e87ef0952 0x12a402442498202 0x1e842fbc32d0093)) (q (w 0x190650d80090492 0x1ea42d385270f69 0x8ba320c64109da 0x71a117c62d0a5e) (w 0x22316c5eb0c82 0x1e843818a1b0492 0x1eda124c049065a 0x168c5cf87b51af6)))) (q (q (q (w 0x1ea4004849d0b4e 0x286c12484ed0e06 0x19062b885768493 0x18b4124465584fa) (w 0x19c06684d302aa 0x2c7a066c13304be 0x168c1ff861d0e26 0x1ea424884970926)) (q (w 0xcac2de851b0f62 0x26ec4d186f7065a 0x19dc33c86750952 0x9260808af50fde) (w 0xf40c281230199 0x49a066c041036e 0x153c2aa86170062 0x20c44f441238bbe))) (q (q (w 0x48c30e861b0922 0x337401381d511f2 0xa1418782bd03a6 0x23e2091c03f0266) (w 0x48c2f585a70a4e 0x2bd433c864b0202 0x35ea091c8ad0266 0x127447c88ff173e)) (q (w 0x22b440c85a70b46 0x88441b412784be 0xa74093449d8b56 0x134c0aa898d0246) (w 0x3344298b0d02ae 0x1040db803d030a 0x5f423884e2819b 0x2a8c3598675130a))))) (q (q (q (q (w 0x48e3d0884315f2 0x2d6c0fa85bb0b29 0xf3c69885bd0f36 0xcac1938497157e) (w 0xd3428d87b10f5a 0x1acc37b8aa306a2 0x27944dd864b1346 0x1fbc33b86790cea)) (q (w 0x288c091810115ea 0x3ec0418d9c824f 0x5f40bf81650a3a 0x1ae433a86710dfa) (w 0x125c24986b30d6a 0xcb457c8aa30026 0x1e844d7883f09da 0x7d642387e3107a))) (q (q (w 0x1acc55189eb0f59 0x2bd433b867513ca 0x48e5118123024e 0x2a8c3d980090e05) (w 0x7d457a86750d66 0x1834091815702aa 0xb3c17a88190266 0x10401e8185019a)) (q (w 0x34606889fc819b 0x1bf450484410a35 0x16fc2f686290e8a 0x1f743cc832d19d2) (w 0x7d617a8c36824f 0xf40c280cd024e 0x19242e040cd8082 0x12a4312832b0a5e)))) (q (q (q (w 0x18742f686771376 0x19d437b851b0922 0xa1415e81b9024f 0x192c4d185bd100a) (w 0x48c33c82d305a2 0x288c080860d15ea 0x192c16982b88247 0x1c0a093c679024e)) (q (w 0x4c0138441843e 0x190c0e5863d0cba 0xc9c3cd87b10f4e 0x1240f9853d0656) (w 0xa5c44a8a1b0e72 0x20143d681450282 0x4e0918a230bee 0x18a42e082d31565))) (q (q (w 0x1a9437e873d0572 0x176439287231452 0x124430e85ed16ee 0x1ee43d6842b0dc2) (w 0x17dc3d387b10f36 0x4e51180130202 0x1ce4381826f1aa1 0x1d40448027043e)) (q (w 0xc9c18a812715aa 0xa140808a1b0632 0x1ea4024879b0f4e 0x17b411740498bee) (w 0x124424b84930c3a 0x1bdc2de834f0a36 0x19d44dd89a30d66 0x122091c6770cf2))))))))) (q (q (q (q (q (q (q (q (w 0x5064028049852e 0x8be041808715d5 0x60455082d1024d 0xa7414280bb045e) (w 0x1e9c08082ff100a 0x17dc12487a90f36 0x9261108894824f 0x50625e8141024d)) (q (w 0x1edc01382771571 0x169c2d185ab0f6a 0x11c61f9851e8657 0x321a195ca1b0655) (w 0x9c62382770afa 0x16ac0e987b50f6e 0x192c15e85a70b46 0x2b522cac7a90cf2))) (q (q (w 0x135c2ca8af5045e 0xa1400380bb01ba 0xbfc2378805053a 0x1e6c3d384bd0202) (w 0x8be3d4832b0f52 0x8ba195c22119b9 0x614009814109da 0xf402081b7019a)) (q (w 0x212c49a884c8027 0x13b441f85a70b46 0x4c0a0c7a1065a 0x4e020803d030a) (w 0x1acc55187b30e71 0xa1408082b9132e 0xbd4402873f045f 0xf40c28013059e)))) (q (q (q (w 0x229a009c0cd0082 0x16a42d288a5126a 0x272c49a89fc8b2b 0x16fe0c28799065a) (w 0x22922cac5ab0b29 0xf22e0c8a70ac6 0x17de00980410b7e 0x17dc30bc4ed0f31)) (q (w 0x2252009c0410026 0x4c2fbc8ad093a 0x2e1a009c041019a 0x1244376861d0e42) (w 0x33621589870986 0x286c0f38cd71639 0x1c0c4a186908c5b 0x9a32cca1d0f52))) (q (q (w 0xa4c187862d0b2a 0x3bc03a82c90596 0xbb4254817d02fe 0x196419684ed0266) (w 0xbb4237850f02ae 0x55c66a86908cb3 0x6dc32c850f0f96 0x1966176818508de)) (q (w 0x110650e89430881 0x33ba32ec2931009 0x33cc23681c5007e 0x19ae1768a1d0c3a) (w 0xc543d484410d21 0x1c0a220c319065a 0x18b4129466d96e6 0x1b9a316c08d043e))))) (q (q (q (q (w 0x19ac2d3812117fe 0x9c4a1862d0fe6 0xbb450e81850b2a 0x19b44a180268d07) (w 0x13b43d48a1d0b56 0xbb422081b70d06 0x110632c88050cba 0x187c2d485a513d1)) (q (w 0x18b44c380270922 0x4cc46781590856 0x9a32cc2931206 0x19ac4a184911752) (w 0x287432c8157131a 0x19663ee813305da 0xc4408380671319 0x263232eca1d0592))) (q (q (w 0x19645118157037a 0x19661768a1d1436 0xbb432e830d04bd 0x6140db86590882) (w 0x4ec066425f8882 0x110412f85f6819b 0x4e01e80410026 0x1f428e892f15a9)) (q (w 0xbd461f40418816 0x147c2b18afe84bf 0x168c37b887d10fe 0x1f456a86750b4e) (w 0x20ec12f88710816 0x6140d587c70eb6 0x11061248a0284bf 0x263a32cc25f036d)))) (q (q (q (w 0x10941e781f7092e 0xaf428d8331065e 0x1bdc25484e3098a 0x19d416789e50c96) (w 0x1fbc0a486770cf2 0x404276813b102a 0x23c66b887e83ef 0x55c3f685a31406)) (q (w 0x1104438830f01b2 0x61414281f710ea 0x1e9443787eb10f2 0x9dc55441f7910a) (w 0xff443e832f90fe 0xcc63f785a70b46 0xcc4212c1331759 0x6140fb88711406))) (q (q (w 0x40444287a509da 0x97c32c81f78f8e 0x97e009803d1076 0xcc60998b630541) (w 0x1fb4314831900b9 0x3ac51481bd0e7a 0x16cc2f68cf30bb2 0xa4c440842b0662)) (q (w 0x221443d8185050a 0x30fa02ec2ed143a 0xb1c090861f0412 0x172198c2ed0592) (w 0x176198888509be 0x11140de80b10fd9 0x21ec02e88750b66 0xcc414982ed143a)))))) (q (q (q (q (q (w 0x83c30f405d88de 0x6dc02e87c68663 0x4c3ad825f007a 0x1fb44a18a0280bb) (w 0x11022ecc2ed143a 0x33443a85d902ae 0x61414282931102 0x1e9427687c705da)) (q (w 0x12a2066c8850356 0x1fb40be806719d6 0x201407781070266 0x28740c280cd0592) (w 0x1e9427687c705da 0x97c02e88850356 0x255a009c03d0026 0xb4545405d8c96))) (q (q (w 0x74c30f855304a6 0x235c15e85630442 0x168c325802711aa 0x19e416785ab0b4e) (w 0x227c03e8ad51542 0x1d940c2846f050a 0x33642287d10202 0x7ec12fc25b0c7d)) (q (w 0x54c18b83130632 0x6dc08080cd0a1e 0xf40c2846f0fa2 0x4c3b2884510ee) (w 0x138c21588d8819b 0x110633b89e50916 0x8842e780a919ad 0x235446b856304ee)))) (q (q (q (w 0x2052271c5a70b46 0x288c4608a0f0882 0x227a220c7af11ba 0x138e69e802709c6) (w 0x336009803d019a 0xb240a781070ffd 0x25b22a1ca1d0a86 0x16cc0ec8b9f0662)) (q (w 0x1ffc4eb814f19b2 0xa4c69e80271286 0x287400988d30a86 0x6dc066803d05da) (w 0x250c31687fe8663 0x28741498d3d004e 0x288c314454385da 0x19dc2f681571376))) (q (q (w 0x4cc0be861d0ffe 0x20140778121020e 0x28740c285430592 0x1ebc19687d105da) (w 0x150e46e88770356 0x33401e80130662 0x19d425f8b328027 0x229c2768ad50ac6)) (q (w 0x16943d4883f114a 0x1fc5d285ab0b52 0x17433c403d804e 0xc541ab824e80bb) (w 0x1d7c640876c819b 0x277433a86070dee 0x4cc1858af50fde 0x1d456a43318202))))) (q (q (q (q (w 0xc24254824f097f 0xcc45eb831906ae 0x340439c4331830a 0x286c3d485a70f6a) (w 0x13b419883d88bb3 0x6b417985d90362 0x27b45f38c348663 0x12742d385a311f2)) (q (w 0x286c19883d9915a 0x61401e823505e6 0x92a198c1b1035a 0x2774013462d8612) (w 0x252c3e589cb0b56 0x1d52198c2f30662 0x22b43af86f709da 0x2b542d586750f52))) (q (q (w 0x197603f8bbb0c7f 0x146c335c4990ee1 0x10bc066466d8eaa 0x2b5457a80750266) (w 0x3360c287010cfe 0x10be3dd8c7f1705 0x13b44828bfd1705 0x1cfa217c66d085e)) (q (w 0x20fc2d3884b1a02 0x1974013842f019a 0xcc40d881ad030a 0x4942d887d8819b) (w 0xbbc61d41258fae 0x4941ce89dd04ea 0x252c3ed86170932 0x6b419880cd0fba)))) (q (q (q (w 0x12a418c8938819b 0x6142128af4824b 0x1bdc5fe851c8663 0x2132092c675024a) (w 0x169c2d1884b0ac6 0xcc41c1883f1666 0xbcc0d88185024a 0x12a613a8c34824b)) (q (w 0x168c3da87b71a02 0x183460687a90b4e 0x16c427683d88b63 0x61401e8235024a) (w 0x183460681b1035a 0x190201ec0cd05e6 0x59c188412584f6 0xbfc01e83d99296))) (q (q (w 0x1974013403d819a 0x20fc21287188b63 0x19fc19889b70eae 0x11bc2d8842f0e02) (w 0x33401e83d9030a 0xf60d881ad05fe 0x181c3af84090ed9 0x1dcc02088ac819b)) (q (w 0x15c439c433190a6 0x3342488b3307b3 0xb2a212c51d0a36 0x2d1430d81210412) (w 0x44418c86290bda 0x286c50e8739139a 0x30c4013411185ca 0x5fc587801100fe))))))) (q (q (q (q (q (q (w 0x4cc18582a102ae 0x1be433f89bb0222 0x6c40c284250e02 0x4461728a1b143a) (w 0x13b43d485d90d21 0x44617281ad0222 0x23e401389c11325 0x22b42d385ab093a)) (q (w 0x340e041118222 0x4840838b330412 0x2c3408882c9058e 0xf41728a1b143a) (w 0x32dc61a41118026 0x1d403d8027142e 0x16ac2d488a48543 0x764212c0270617))) (q (q (w 0x3bc165873919fa 0x2382150c2a10302 0x14d44518b130b4e 0x7e224ec53306ee) (w 0x183c3b580270a46 0x12642d385ab0bae 0x1dc43af876f18b6 0x28a448d849d0542)) (q (w 0x1c0437b86fb0cfe 0xa4c142846f085e 0xc5c10f81c083f3 0x5f403f8133004e) (w 0x10bc380867f0302 0xa8616480ef058e 0xa822d8c13b152d 0x4440fc82c9020e)))) (q (q (q (w 0x28740d881ad030a 0x446009803d05ca 0x281c1d9c3b30f81 0x2eba2ecc7d31866) (w 0xb241898311020e 0x4444a5835d0bb2 0x4c01e82e5143a 0x19062d188d68223)) (q (w 0x235c13a862d13b9 0x19762d3889e8c5b 0x16ac2d1862d004d 0x19e432582bd03a6) (w 0x1d9444f807d15aa 0xa143e888450202 0x1a0e1778d1e8c5b 0x279c46c462d8c5a))) (q (q (w 0x3514211842b11aa 0x23042208319155a 0xc5a220c10111ba 0x235c11082751656) (w 0x227c2d585a3004e 0x153c2b58d1e8d0b 0x1a14220469b8a4e 0x18b4220c7d1108a)) (q (w 0x4c0d681b10222 0x4c0888683030a 0x235c66684a88d07 0x234c2d585a3004e) (w 0x32254c2e5113e 0xc5a342cb330412 0x275418c83d7044a 0x287416481070ffe))))) (q (q (q (q (w 0x1ffc34288db05ca 0xb241638121020e 0x1a0c1728a1d0952 0x6b408888d30fa2) (w 0x16d2009c1850026 0xf5e03d81118a7a 0x3240dc82ab15d5 0x308407282bd0b7a)) (q (w 0x19fc1c1810115ea 0x1bdc36e87010d4a 0x189429784910a36 0x146c37c89bb0c52) (w 0x187c30d84910bda 0x1d403c807715e6 0x6e62b5855281cb 0xf5c01380e50221))) (q (q (w 0x286c14282ff0e72 0x7ea072c15b09b2 0xcc4072875f0b56 0xc5426c81850cb2) (w 0x4c0db816f02d6 0x10b424c88aa81cb 0x26dc6ac81fa8223 0xaae20786be83f7)) (q (w 0x6dc03a811114ad 0x61400984d90082 0x302424b86d88223 0x6140888c2d05ae) (w 0x302455984948223 0x1bdc44b88eb1026 0x30b433a82d705a6 0x9c03d825f15aa)))) (q (q (q (w 0x40402088710222 0x7ec00984d9030a 0xc54142818508de 0x4c0db816f02d6) (w 0xb5c34e404181ca 0x214c48281010932 0x3940208111910a 0x61400984d9050a)) (q (w 0x49a001c0e50006 0x6ac0c281f70092 0x1040a0883a8083 0x12f426c81ab030a) (w 0xc0d585070996 0x141c26585f70026 0x10600980030356 0xc0d586871455))) (q (q (w 0xf0a024c1850082 0x28ac02480271522 0x10408880030356 0x61400984d9050a) (w 0xc5417f81668007 0x1060db816f02d6 0x136402081ab0b7d 0x1063e387dd0026)) (q (w 0x2f2c01340498006 0xd443a78d3704aa 0x1c043cc86bb0356 0x126416b851b15f2) (w 0x1f1c3e180490fb6 0x13640c280030fba 0x5ac18940038026 0x132c402404982de)))))) (q (q (q (q (q (w 0xc072c0490a0e 0x1da439c40038026 0x1acc28e83510132 0xae435189970dfa) (w 0x1cfc1428101185a 0x4c26c81850cb2 0x44600182f5059e 0x206439f822f187d)) (q (w 0xb3c0c281110356 0x4c072800305ea 0x146c03d866a8223 0x1a8c12886fd004e) (w 0x40461682b900ea 0x35644ec8026824f 0x6ac0938757136e 0x4c26c818508de))) (q (q (w 0x82c6228285059e 0x49e001811105f2 0x30b40448699004d 0x6dc0af88511156) (w 0x61414282f9024e 0x444001811f059e 0x1c0435d8bca8223 0x126469b851b004e)) (q (w 0x30dc17a820b0fb6 0x13640c281ab0e9e 0x7d43ed41278f8e 0x49c3cc8af90932) (w 0x4443ee87c70f86 0x61400182cf01ca 0x11a467940038026 0x4c00185b30223)))) (q (q (q (w 0x1c2c24c8022824f 0x5064a188010022 0x96c12187010cd9 0x59e24c877100f6) (w 0xc0c280230c45 0x59c44141f58356 0x9c26c81f50932 0xc0b781ab0282)) (q (w 0x24fa0a0c1850026 0x1264123851b18b6 0x6ac26c81851972 0xba408f82cf0026) (w 0xa4409382930282 0x5041748c3f0006 0x5060018291024e 0xc0c2880f0a81))) (q (q (w 0x59e0938141036e 0x47c174815f1971 0x504001818502ce 0x47e00980e5024e) (w 0x7d43cc40418082 0x2884309832d059e 0x1be437d89bb1236 0x1f6c51f84990a36)) (q (w 0x61414987d90082 0x1f1c3ee800309b2 0x4c0728013023e 0x10617284148007) (w 0x7e44a585d906b9 0x6c40c281110082 0xb9400981ad143a 0xa82020c003007a))))) (q (q (q (q (w 0x484083894b13a2 0x10416482c70626 0x141c17284cb143a 0xc0d681b1007a) (w 0x1822001c013030a 0x1a6c4fc8d7b08ca 0x7542d288d511ae 0x19e432582bd03a6)) (q (w 0x234c414807b15aa 0x1d941108101050a 0x5bc0d5816b062a 0x4c00187d1030a) (w 0xc27181b6807b 0xf417a8d1e8083 0x275a01ec0030082 0xb2c18a802703ca))) (q (q (w 0x4840b7816b1a7a 0xbb42a1861d036e 0xf442282910222 0x1d9201ec0130006) (w 0x61405082830356 0x24dc3ff40418006 0x2860b788d3037a 0x28428384cb0149)) (q (w 0xf446d80410522 0x3940098003030a 0x12a4316403d8026 0x347c22c84408083) (w 0x10418b831306aa 0x6b40d885070996 0x6140098003007a 0x137c205889c8007)))) (q (q (q (w 0x242a009c51b0a3e 0x173a01ec5710ad6 0x229a020c57104fa 0x1df2050c5ab0b4a) (w 0x1e02052c9331756 0x1dda072c93314e6 0x4462378d1d01ee 0x35ec30f846719e5)) (q (w 0xbac3c6411f8ac6 0x16a405088a5023e 0x49e0448180823f 0x7644ec414181ea) (w 0x59e006823082bf 0x3a40bd859b00e5 0x6ec31d829d0016 0x3c006815880e7))) (q (q (w 0x7de13e873883eb 0x1aec12182cf1449 0x165c47e41f984b6 0x8be2cb876c83f7) (w 0x8c62d285970fad 0x16c2121c79f0591 0x128c155424789c2 0x146c28e81450942)) (q (w 0x3e433a86fd02fe 0x350435986b901fa 0xc4a141c07b149e 0x13f419c815300e6) (w 0x2b46294073836e 0x22942b185970b92 0xa862d585a90142 0xc4a155c9a515a9)))))))) (q (q (q (q (w 0x172a17cc63b0996 0x34b2198c57104fa 0x59c2c3435591d2 0xa8403943c39992) (w 0x9c001846f0a1e 0x16942cb88a687af 0xb5c3ab44158b56 0x160426b442d8ee2)) (q (w 0xc4c31d85250883 0x13f419c81530c72 0x10540134459979a 0x125e6b6878c892b) (w 0xb5c24c8b4b015a 0x16a441f88ab114a 0x125405081850b56 0xbe2056ca03004e))) (q (q (w 0x1acc1a683190b2e 0xa1412e867511ae 0x4045508a0515aa 0x227c42289bd0112) (w 0x6dc05687d110ee 0x6141eb8b0d08b2 0x1102056c0270006 0x18e40dd863b088a)) (q (w 0x2f3427e833902a6 0x9761e485888377 0x2400681c1058d 0x6ec15081b685f3) (w 0x143c05682ed143a 0x2b6001802708de 0xdec1be85051341 0xf5e20a863a86fb)))) (q (q (q (w 0x1e34452827d1ad9 0x11062d585a90142 0x6dc0018445804e 0x2c3400180ad08b2) (w 0x1ea41968594815b 0x170224ac8ad10e2 0x2d1a254c5a50b52 0x16ac24a446d88da)) (q (w 0x132e2868d62892b 0x12a224aca230929 0x12a601389670b56 0x59c1888169062d) (w 0x351c25482f50e72 0x2b4265850f0962 0x1252254c1b7004e 0x12a40d58d3d0996))) (q (w 0x125601380ad030a 0x137c141c2d70505 0x221c3f888a10ebe 0x1f2c41f88711156) (w 0x34f42d5867b115a 0x138e26581850a1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1135009921240342615),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(9,106393515469506790379749393),(13,20771215915279992755492794126762762269),(16,117660227911766),(17,188591442671487147958897045299344754879494768822583313),(19,1425454),(27,1139547611231699126),(30,136904835449001),(32,1121528812326428817),(36,995398333932773533),(37,93547158421234226196743901805228010464714645024399366),(38,1445673074652561422),(40,117660630597718),(42,30226244894692669982834715),(43,139104395952245),(46,1292624905967648790),(49,96768768655499),(52,8043694750228364476572),(53,129757540204718),(57,5132066190059209752534002804400272),(63,9664061455),(69,1582191371073917348503010435743750),(73,11678122127),(74,8929066404873044705419),(79,41209962555020878610382519755111399453),(80,1966127),(81,214768032062890090241803503869556212477074084810858510),(82,1116992773347090489),(86,7084391993103103500375),(88,990912328639144075),(98,846853145309220565352855535686),(99,2515266397298923014271456770277404),(102,131951059804241),(104,1990686),(114,1116998270905163831),(136,819738700904062999),(143,76171513956544093008543791),(145,390685533178879042964072601814665930211350),(146,9187564041574832079017),(147,10551893420373096783894),(160,86441406191725022686732313),(164,26296202859679909463449626),(175,842273747444818089),(179,15302221992),(185,121508719665298),(207,11806208973588706598929),(220,1121523314097201318),(221,76473745555579981345824914),(222,125356607742087),(223,11843327642267988451354),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,14905419600110310195234),(230,92918531571846),(232,23757373539),(235,1139543209292464297),(246,8560329705972183711912),(247,1035923583082487942),(248,1035927981128999046),(250,1026940573083467931),(251,1085492866535792785),(252,8782746403266620561577615816794126),(253,1139547061072363632),(255,824254950418882710),(256,282270278373146871828672757766),(270,13282160193960348811304),(275,102266259726474),(278,106394364519677170971017248),(279,1139541007517220880),(280,139104126099486),(281,1715924790516842528),(289,1026921332301045910),(291,29319808829410534100279318),(292,9298023807094151676058),(302,129757070311563),(303,19647258389713345988182033),(321,11053721301619726183210795354219865268137601785873),(325,11289668611578937106450),(326,52174511276858908223245567086349860904),(327,11289920815357093109778),(332,102266796662930),(333,133053390700723),(334,133053122240658),(335,1089973376754573478),(336,1139547605728108591),(341,12654858277971051143182),(346,1040432681274704047),(354,828762947891413043),(365,11806208973589042167833),(380,8412544060560252403858),(389,1884207),(405,842269348726972551),(407,616563962704912443743230885952),(408,1121528814205477009),(409,128108406923431),(420,4464548965583463874585),(421,36573843362462369485094960),(426,16241721458),(434,64684283546847403920375894),(439,1589806406616678432),(440,14794739153262386675778),(446,139103590629532),(449,14564114486),(453,12027736546106405347334),(456,1085497817962438868),(459,69521204589670402100478086),(460,8892357585753643548848),(462,1425438),(463,16617155289764583561958757454873444358),(466,112141151969989257175883816),(467,125356607864982),(469,124523196739434889154707464),(472,127008761258150),(473,16107552798),(474,139104932995102),(475,132506990485680),(476,76473745663680668939780273),(478,534854176828931903333271257224),(479,119311374540951),(480,1040432681274646678),(481,15839559848),(491,139102986403887),(492,1121528814004633779),(495,138554573078698),(496,13624279181),(500,138554573168781),(518,79172421288017),(522,16980484143),(527,16107839632),(528,117112015749264),(530,1884334),(534,9150404794861318774800),(535,871585959133831136440144814112),(536,1040455771153162409),(537,132505849667754),(538,12470512453668838203410),(542,1121530463943147702),(544,16979730479),(546,16979968145),(549,1896143544348737592),(553,117570471175457090184601610),(556,1139547059864952989),(559,119861331779735),(561,9187518998433074962585),(566,134702188167317),(568,12986944725439192760335),(574,37783211921949166198521888),(575,12886081569),(581,1032515441575152628765896966170),(586,76171513979064289833787545),(587,1139543212379471950),(590,1876182),(595,14020088509750865256508),(596,75262716663003769228959888),(607,10552181672741024563231),(612,8929021365024385925136),(613,14697545775),(614,15168282794),(625,623996740285017233514990059567),(631,1121528812326486185),(632,8276094665860160089353457924046865),(633,132506319544525),(634,1139516821147566234),(643,138553297944732),(644,12987016787981636993041),(649,1094507216106086601),(650,29319808829428677921341469),(651,710615365946220198338247458848),(656,106389936675052951844421657),(660,16242229475),(661,9298276039463033012434),(674,1139544860909027414),(684,13872496542763753201720),(686,4464580488031405129753),(687,124256626532491),(688,1010270902270517682980363075634),(699,9187564043776204144816),(700,74962293209726508034818248),(701,9150666051479267508390),(709,102265051004955),(712,1134992876326101023),(713,11806749441829015650333),(714,616531922075065051264999350304),(718,76473745654662473696542925),(719,138554573168844),(726,1819515828954578990),(732,1139547611231740086),(734,188022327369750),(738,1085492868750647441),(752,134704335896755),(760,13872496542212319518776),(762,1094501717406695558),(765,13724918087124272185396),(766,106115288473654),(770,1117027414004564156),(771,131947905556497),(773,138555110105300),(779,702630267856855070),(794,1085497268072161425),(798,14351864145614343323654),(799,343045835088587757783777504812436321198094),(800,16106913871),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3449143),(806,3514655),(807,3547451),(808,11437499272096421175318),(809,3285257),(810,9187564041574227976337),(811,12483625018),(813,1135043461848121512),(814,843872),(818,3449113),(819,3514649),(820,3547417),(824,3416349),(825,3514653),(826,3383583),(829,14429143118),(830,9335147008512400974026),(831,3547423),(832,14499591230488700059682),(836,3187043),(837,1139547611231617208),(838,1040455773099180175),(839,116010960470195),(840,1425487),(842,2271877479334687806636249575604240),(843,3186995),(848,1896046233139855382),(850,3547447),(851,3383611),(852,3416379),(854,1878131345130750012),(855,869298094524981417),(856,80273610948675),(861,3547457),(862,3187015),(863,2028448957264014187361744988487686),(864,9335147006313780453586),(866,139104395854000),(867,14942313105852063088706),(868,15052993570294320398402),(871,80273610948638),(872,75264598474125007253782681),(873,3383631),(874,2744607),(875,3187027),(878,3383639),(879,8296213655892576140887563882962958),(881,3514711),(883,1035908187906162790),(884,1085473625686147217),(885,2842911),(887,3514715),(889,931039717331005828323848421448),(890,1089951383434608754),(894,3514721),(895,1080944184179867760),(899,76473598089726430063394982),(903,1094504467327066330),(904,8929066404872709161106),(906,1139544311555875029),(907,1139516821147689113),(908,3579064710499651502097),(909,1121502421899804825),(910,1589803657770450970),(911,3416435),(917,136353804386393),(919,1085485169820164182),(920,1044962122311000233),(921,963870386016665623),(924,15302287528),(925,11806208973589243494429),(927,12215189558),(928,1085489020191482032),(929,132506990485703),(932,1094498968963268755),(937,8486326530506415587462),(938,106394622148047674540294161),(956,11275534360),(957,76473745663678469782593736),(966,1376334),(974,65893393987040003142942866),(991,1116958680366063631),(1007,133605831155925),(1008,1121528814205984976),(1010,8458542304514273450104985848602655),(1012,73146875099735434166681735),(1014,864771402066083904),(1017,80273610948686),(1019,14362673238),(1021,981864992377716826),(1023,80273610948704),(1024,846779546028187787),(1028,4464634531228745654297),(1036,16912810108),(1037,124259445063818),(1038,139104395927753),(1043,11806479192865622130720),(1045,10551785325185745502233),(1047,1139547061341593814),(1095,106394769933687039560712224),(1111,126458199195695),(1155,1884273),(1156,125359158403281),(1157,16108011694),(1158,2629919),(1159,1445673074652561430),(1160,1117024659184681049),(1161,10551947470165694996502),(1163,1292568830941724704),(1164,102816283074587),(1165,3449209),(1166,123315045737123898500644930),(1167,1085473625417711761),(1168,1139543209292456105),(1169,133606233923782),(1170,1026940026482163865),(1171,1544752266454679566),(1172,1049435481946013865),(1173,36574286124865180886564896),(1174,12986944725439260139551),(1176,1589788262728384526),(1179,103366643654795),(1181,100615380738099),(1182,1121530462130856089),(1184,102816082608270),(1186,963853889651286094),(1187,8855419025868775497821),(1188,8855139778499468304443),(1189,106115557187614),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,9664208929),(1193,1094477525801844870),(1194,11437526296992653131814),(1196,129754184671371),(1197,10551974489564368805902),(1198,2629947),(1199,309514328670813196232205615135),(1200,139104396050640),(1201,1044962122311065775),(1202,9187564043226314105007),(1203,1121523864993988761),(1204,1139547611231568050),(1205,19647258394216945615552526),(1206,828762948562706598),(1207,309521584070576447957808676896),(1208,1121530463808848073),(1209,963850593868234838),(1210,1085494517279621265),(1211,2892097),(1212,279803768724115271212572344337),(1213,1085473625417785504),(1214,1292586425543950368),(1215,309521584070553915114385702944),(1216,309521584070549411513952895005),(1218,3383643),(1219,29319845736440270149648410),(1220,2842939),(1221,2580767),(1222,1134987379708313724),(1224,1094478076094898330),(1225,1040432131049119914),(1227,3383607),(1228,36574286084320138514333728),(1229,2629943),(1230,1414228693312036890),(1231,2810167),(1233,3449175),(1234,2810143),(1235,26599578080260235488083990),(1236,1080966175620202523),(1237,1292563883072307222),(1238,963870386218524806),(1239,819735405792378934),(1240,9150548936445525671993),(1241,1040432131183337622),(1242,1139536064883155144),(1243,1117010367546597430),(1244,2892119),(1245,3416445),(1246,1116998272918749241),(1247,869297544836096124),(1249,14315123807345938333762),(1250,133605831188693),(1251,16980418748),(1252,18136064199188363872485390),(1253,1966110),(1254,100616656593031),(1255,16107700288),(1256,136903694680231),(1257,133606032556210),(1258,103366643826827),(1260,102816149790886),(1261,129755929600175),(1262,1085473625686343855),(1263,2580791),(1264,1139547611231699122),(1265,133606502359210),(1266,3416411),(1267,133606166642866),(1268,9298280537558256320614),(1271,1139547611231748312),(1272,626470506366937860168507170961),(1273,100059182276633),(1274,931027628072796158036596424736),(1275,26599578080260235488075790),(1277,1040432130981970062),(1278,1884190),(1279,1134992872366907451),(1280,869295345141883040),(1281,12886327360),(1282,19647110820264355939139598),(1284,16712015902),(1285,783706608773414958),(1286,15436791894),(1288,16309330130),(1289,842269899086766219),(1290,614091105974070521880817033383),(1292,1035930179346415643),(1293,16711983288),(1294,842274297670213779),(1295,132505715417264),(1296,14020088512500852293692),(1297,138553096110173),(1298,11806208971939372072977),(1299,6494024117452704669832),(1302,36574286124867380446691360),(1303,93696068076206599713513494),(1304,3121463),(1305,1121523314298642585),(1306,19647258443769736931311642),(1307,9150454358654328242328),(1308,2028404384168011861222355525255174),(1309,1085497264984948905),(1310,13872496542762679066649),(1311,1135043453391888414),(1312,102816283836477),(1313,1860085060180271202),(1314,19647258443765338347929626),(1315,1085473625417687185),(1316,15167873163),(1317,1085497266260017296),(1318,15167774859),(1319,96718529974000387191210001),(1320,139104396001450),(1321,96216797241383),(1322,106115489988641),(1323,102816149790862),(1324,139104597450972),(1325,864757652734271518),(1326,86441553765684210439553055),(1327,8929061902373466005673),(1328,11585073225236054728730),(1329,1085473625686335657),(1330,11621858626440848990222),(1331,1094477526137757862),(1332,102816753770665),(1333,1139543212379734217),(1334,1134973634403524686),(1335,1693481561116835896),(1336,1139544860908855483),(1338,995415378108162204),(1339,13872496542762007986201),(1340,75264635363109006095352008),(1341,133605831123122),(1342,69519986937908557633470598),(1343,9298280542513307254996),(1344,1094477526070509718),(1345,1094477526070542490),(1346,139104060407869),(1347,1139543212178481356),(1348,963872585577275478),(1349,119311374540934),(1350,29319845722916825407553568),(1351,139104395853929),(1353,1121530462063894697),(1354,136905573990569),(1356,10551929440923711389721),(1357,1094498968359362743),(1358,9298248970029465772060),(1359,1292566082363932698),(1360,16926990841650492131688462),(1361,11806479192865420607517),(1362,123616834470152191827386402),(1363,1085497268139204777),(1364,1121528813870252208),(1365,29319698144468883111936022),(1367,132505111232617),(1368,7626978365443625745080110658355225),(1369,123617277192009961460531234),(1370,1292586425275514912),(1371,29319698112917294823981070),(1373,10551803340134145040406),(1374,869291496448458905),(1376,11806479192865622065184),(1377,1099011914909311159),(1378,102815746965565),(1379,1089974476467519658),(1380,16926990841650492131721238),(1381,11806461196059701379097),(1382,26599578134303431016497166),(1383,29319698112917294823981078),(1384,26599578080272879938953242),(1385,1094495118525128843),(1386,10551929453568162258958),(1387,1085494518957400233),(1389,12987052816778052313120),(1391,1139536064882999453),(1392,1873550777474809888),(1393,1441249191900184608),(1394,869297544769020057),(1395,11806461178467179749408),(1396,792729753094414482),(1397,1825580289944514897476308764278790),(1398,20771641845888319565664811147524833311),(1399,1589839395724034140),(1400,1121530463808585897),(1401,128104850071694),(1402,10551929453568162258970),(1404,37782510927659966457446429),(1405,869295894964674705),(1406,1026942225773822109),(1408,29319845686869884500393998),(1409,8486331036855090659496),(1410,824256049930616982),(1411,8523413676186859257991),(1412,1121523315976634537),(1413,8357145076113027251948350610014240),(1416,1094502268303753416),(1417,1044962122311319752),(1418,1121530463808970968),(1419,10551893412126692425745),(1420,1139547611231781084),(1421,11678318638),(1422,623997044361407791260415492263),(1424,12765561280205473407007),(1425,3579060207452397232153),(1426,36574286156395326617550880),(1427,1085497266327126161),(1428,9187577558973266985127),(1429,8080516174183870578843),(1430,11437373169657520209951),(1431,1139544312226996437),(1432,129757540466892),(1434,37782916796570231252451357),(1435,106114683740217),(1436,869297544366366874),(1438,101167352135815),(1440,1585381974309797920),(1441,1121523865061089449),(1442,1121530462130938039),(1444,36573843362462369216593952),(1445,596758433233301074223644999712),(1447,1040437628540108969),(1448,134156726722611),(1449,1139540462862344379),(1450,1121523315305275561),(1451,1139547611097399465),(1452,139104396050513),(1454,1121529913046376658),(1455,1121521666105204940),(1456,869287647553724561),(1458,114856845130878787506634812),(1459,36573216146123571549315086),(1460,1139543212044271820),(1461,277331515718236839119298248765),(1462,1044962122311344342),(1463,1121521666105114777),(1464,710650428004830577800832614425),(1466,103366643630131),(1468,869298094457725081),(1469,1085497268072095913),(1470,1094477525197996179),(1471,9335169527061703000269),(1472,16107618358),(1473,12987052816778589241376),(1474,1544798451580682290),(1476,1121523315305160857),(1477,12618090910408166268950),(1478,12986944727638820380743),(1479,12618090910408166268998),(1480,309521584070535900715876286496),(1481,8965964399367460831366),(1482,284753715345052483775252078606),(1483,1085494518957547718),(1484,1562782060006162458),(1485,10551929440923711381518),(1486,16926990841650492131713038),(1487,138554908754137),(1488,12765561280206010277917),(1489,136904567341208),(1491,819708462857895969),(1494,102816284008602),(1496,309514329630138468605683433504),(1498,96768768483467),(1499,132502896386187),(1500,100067235717174),(1501,12214255663),(1502,123615100291544634567647238),(1503,11806479223652350337056),(1504,117269494144196338226946082),(1505,37781330205425513064038426),(1506,122407096840658888262115334),(1507,122105197422654854925770786),(1508,15436529718),(1511,792729752825897095),(1512,1049465169229701254),(1513,29319808829436374502596625),(1514,8892272008013733568687),(1515,103366643802266),(1517,133606166700245),(1518,12987070831177367224400),(1519,12654903332112488210463),(1520,869294795520090166),(1521,8966158076695654613196),(1522,601707171482019217629267410998),(1523,1040428282691272873),(1526,10551947455322220896270),(1527,702614870398582801),(1528,13651113095330338922551),(1529,571996609764109550677930729494),(1530,114912589840528),(1531,98416425255046),(1532,8966135548799832473746),(1533,1094498968963571890),(1534,1134986279256858705),(1535,1040432681274695830),(1536,788210208669253766),(1537,138554573168861),(1538,100059182276625),(1539,1139532216457084956),(1541,9335151499467107565724),(1542,15369437304),(1543,11437499272096421175334),(1544,106390084321065885076029457),(1545,96718677547955175890878481),(1546,1121528813870399654),(1548,8597079050343285055622),(1549,9335174031210079281335),(1551,1966176),(1552,12617969311018801094687),(1553,106114214731921),(1554,12987070831177165439005),(1555,15436914801),(1556,131953609793590),(1557,1121530463204548777),(1558,26296202859679909463449614),(1561,8412584590757808431250),(1562,125356138160296),(1563,1376286),(1564,846779546095444138),(1566,1139547061408858300),(1567,12886278208),(1568,824256600088977543),(1569,1135043461848514738),(1570,1116998273120755879),(1571,1040455773099180166),(1572,133606166544550),(1573,133606233923750),(1574,101716571013289),(1575,9150287705671201398812),(1576,9150566928848098377817),(1577,139104396050608),(1578,968374537145409671),(1579,12986944725439192760337),(1580,1135040155125456974),(1582,1017933375103950986),(1583,124258371461295),(1584,1026922431678636202),(1585,127008962789590),(1586,1121502421899878560),(1588,1040455770549117063),(1589,792729753027223687),(1590,6899875013318856024094),(1591,788210208870621214),(1592,385054),(1593,96768768532615),(1596,132503030849566),(1597,9335115476167445512380),(1599,702640713217220636),(1600,12987016787981905813536),(1601,133606166700233),(1602,1139516821147680944),(1603,1121528814205984944),(1604,794786824919358591621904080910),(1605,139104932995265),(1606,9335174003719671251113),(1607,139104597450940),(1608,139104597450813),(1609,8375691105909326872751),(1611,1121523315976298665),(1612,119860794843274),(1614,125909249769676),(1615,15369781466),(1616,1876186),(1617,869296445190422574),(1618,120409946644614),(1619,16175112368),(1620,1135033558256771143),(1621,1585315452715008030),(1622,75264635363083714307678358),(1623,792729752087707787),(1624,136125575894832257351907518491613175422997),(1625,96768767647783),(1626,8412503519914852696198),(1627,1026926829792256142),(1628,16644374648),(1629,9298249001915302977622),(1630,103366643810479),(1631,8117553797862142460051),(1632,846779546229465235),(1633,968375087236792473),(1634,1085495068780265643),(1636,1859752),(1637,1026913085225517190),(1639,819684821075894287),(1640,1135044011537268920),(1641,1089995916675719335),(1643,1085463728873414798),(1647,1026926829926490257),(1648,1094478076094898346),(1649,842270998262898835),(1650,1094477526137757831),(1651,1585317652275134494),(1654,117659623874646),(1656,101167351849095),(1658,824254950485901447),(1659,9298280542513239957673),(1660,1017916331868340363),(1661,1040432681274720431),(1662,1040456870597681302),(1663,15435964446),(1664,1040437629345456297),(1665,124806986326186),(1666,136904432885943),(1667,86446239585456102966550542),(1668,75264524642109965081100456),(1669,132502963740840),(1670,139104396017832),(1671,1139547611231748280),(1672,8892357580805304287377),(1673,1139516821147631786),(1674,132504104591528),(1675,1139544861982597307),(1676,132504104534062),(1678,963870386016215063),(1679,1376352),(1680,8412471988120525217825),(1681,85768014356507),(1682,963872585039691799),(1683,79167052046361),(1684,8412471982622967382032),(1685,15436415078),(1686,133056209158258),(1688,11437373169657520111647),(1690,52780920479773),(1692,11806208974138932191257),(1693,1121502422369714342),(1694,786479),(1695,1425504),(1696,19647110815760756311769105),(1697,120402966142999),(1699,16711983320),(1700,869298093920878737),(1701,136901614051406),(1702,1099011913835569335),(1703,27808651491857247890653210),(1705,86441553675605619815735313),(1707,117660629778465),(1710,124259512172683),(1711,14362222678),(1714,14362722390),(1715,1040432681274515591),(1716,837770698042949747),(1717,1085494518957334697),(1718,1139543212379472041),(1720,96768768655375),(1721,963823652342865937),(1722,7895909093815544946774),(1723,123314123327853821684154434),(1724,18611402971252947660349056570519552017),(1725,1121530463808970936),(1727,1121529913381609641),(1731,1067480670539178150),(1732,8744801653057215881385),(1734,1693488165703065656),(1736,133606166569126),(1738,1049465169229701263),(1741,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc07e83ff0d7d 0x5fc0c0851d026a 0x128425186750dfa 0x13b457c86b30d72) (w 0x26c43d580891546 0x210445f87cd117a 0x22cc3fa88731136 0x3e402541359112)) (q (w 0x19d40bf817d010a 0xb5c09d8aa30d66 0x22ac44387f10f52 0x22b43e5883f10e2) (w 0x143451185ab0cf6 0x288c04f404b826a 0x237444f87af0a1a 0x138c0d5804b1162))) (q (q (w 0x2b40c28115092a 0x1cc287404b804e 0x2d5c14040738096 0x105405088a5190e) (w 0x12c434880270b52 0xf5a039c04b00e6 0x22843af828309b2 0x21c445588870fe2)) (q (w 0x27e33d87cb107e 0xce422c850f0b56 0x1cc0138185036e 0x1ce0138d3d0096) (w 0x4d60b381f5062d 0x4de27584e70d91 0x229431d870f1879 0x14340fac5a9082a)))) (q (q (q (w 0x12c22080728507 0x2b46b2404b804e 0x152c223848e80e7 0x4bc01f81ef08c6) (w 0x1874165820908da 0x12c408589670526 0x6ac039850d1986 0x12c1768a1d0952)) (q (w 0xa4c2938c42807f 0xc9c065828a815b 0x17bc4bf85d70baa 0x22940e880ad1152) (w 0x22ac15882ff0b52 0x270c3448697115a 0x147425084a3081e 0x7e438087250026))) (q (q (w 0x1f2c456825b09be 0x221c450875f0cf6 0x16ac03f850d1156 0x4e0138d3d004e) (w 0xce42d58283004d 0xfc02581850026 0x280c0138073036e 0x1d1c33f8bec8027)) (q (w 0x2604510823d03df 0x16a445280ad1152 0x1f2c3d488ad065a 0x143451188ab0cf6) (w 0x90a1ebc5ab0507 0x11141eb44478e72 0x1cc01f8027030a 0x280c00981ab0096))))) (q (q (q (q (w 0xc84080825e8027 0xbd401e861e807f 0x16941da87d68097 0xc1411c834e80e7) (w 0x19dc33a86a90d66 0x1d7c01f88ac876b 0x1442d5883f10b2 0x97a01fc18518e2)) (q (w 0x1d7c31d81010632 0x13f42d58415107e 0x61428781b707af 0x1cc0dbc03f00a2) (w 0xfe0098027007e 0x19d409186b30b25 0x224276832d0302 0x1f1443687a30202))) (q (q (w 0x1652039c83910b2 0x16ac45687a909da 0xa8403989ff0247 0x34f40d58027030a) (w 0x4c028803f004e 0x12646448a4e807f 0x1fc3ed874f0fa2 0x9c0db87c3030a)) (q (w 0xfe01f801300a2 0x2aea039c5ab10b1 0xc7c3d4858b076a 0x40403985ab0f52) (w 0x31c40dbc0511776 0x9c0c2803f0356 0x9a01fca030026 0xed40bf42a180e6)))) (q (q (q (w 0x187c0908cfc888b 0x16a405088a50ac6 0x9c1768a1b0b56 0x4f43d44121807e) (w 0x83c1404463913a 0x12560f0829e88db 0x8fc18244a98786 0x8fc5e144e38d4e)) (q (w 0x51c1da894d047a 0x2ef427844eb8642 0x3fc33a86fd02fe 0x304c12f86b30d72) (w 0x149c25444f18642 0x10543c6806b05d2 0x1fc3af84f1115a 0x127401f8073030a))) (q (q (w 0x229445087f1110e 0x16ac45584990b52 0x4c0288121004e 0x8f411f8a44807f) (w 0x162c18f83b502fe 0x16ac01f81ab0f52 0x4c0138073030a 0x48636288a6807f)) (q (w 0x1496298852d0c1d 0xe74013803f1a79 0x334c14f403f9406 0x2c6403583c30a5b) (w 0xedc5fa452f8b2e 0x14c62cb85890d8a 0x17b4454871f17e1 0x2c5436885230cee)))))) (q (q (q (q (q (w 0x19ec4528d09129e 0x16a4050804b107e 0x12e03f84b10b56 0x82424780331831) (w 0x259c30e82cb0bc2 0x12c08582ed1986 0x253a019c0270962 0x19ec3af8a4f121a)) (q (w 0x12e03f883f1156 0xb3c254453d8b56 0x1acc31d8a250e1e 0x22b433a8319082a) (w 0x51c275894f076a 0x228c33d875f114a 0x1fc28685ab0b52 0x1cc019853d0953))) (q (q (w 0xfc0098027030a 0x22b229ec0271a7a 0x16ac33d84eb0882 0xd3c11b83048a83) (w 0xe7a11bc6b90d56 0x146c22b80bd07aa 0x58c0b289130a3a 0x8dc339864d0dfa)) (q (w 0x118c3d4831f09c2 0x221c3f888a10cf6 0x143404280890102 0x2f62d5867a8103) (w 0x1ea40b2c31f0769 0x20628680811a0e 0x1cc05e81470b56 0xfc0098027030a)))) (q (q (q (w 0x9c69e853d0356 0x4e501802718e2 0xaf41a782851481 0x19e433a864b0d66) (w 0x1ce2b1861e807f 0x3343f085631b0d 0x28c45588a507fa 0xb5c0e981d5062a)) (q (w 0x350401f83190552 0x20fc0808ad504be 0x22843f888870332 0xfe3af825b00fe) (w 0x229416381e10f19 0xbb401385a9023e 0x47e1768a1d0376 0xff430a8281155d))) (q (q (w 0x24b416782e9114e 0x116424c80230a12 0x1c0439b811f1156 0x1d7c0a9803f03f2) (w 0x9c287889b00fe 0x124c28d40238332 0x103c20981370d8e 0xb4c05186490396)) (q (w 0x350437b83250652 0x96c080867504be 0x1d7c3d4883f15aa 0x221c3f888a100fe) (w 0x8c01381991136 0x2e7c5ac892c807f 0x35ec30f8b110922 0x2844528a330ac6))))) (q (q (q (q (w 0x7e438082ed0b52 0x2a12051c199004e 0x19d4359834f082a 0x24b420981370dbe) (w 0x1d54217849909b2 0x7e438080a31156 0x1fc3af87a904b6 0x226c44387f11142)) (q (w 0x6640138023007e 0x18a41e98b6a8047 0x192c698403f8c4a 0x2b5450286790476) (w 0x34c2051c1990202 0x47e0cc83511336 0x281433c823b0d41 0x2e7a0ddc1990302))) (q (q (w 0x35ec30f84b51622 0x11040eacd4b0ac6 0x7e62d488a50142 0x1ea4091832d1159) (w 0x8f4120811e8247 0x7e445582d70146 0x8c013883f1136 0x1400381588147)) (q (w 0x47e39c8134800b 0x9f42b381e1042d 0x4d62d480a1114a 0x1e320fcc78d008a) (w 0x28c01381f905d2 0x17e44cc40238046 0x1a4401140a385ba 0x240078d288047)))) (q (q (q (w 0x2840ea88a483f3 0xf5a0eac0270b52 0x664013850f0882 0x754011823780a2) (w 0x8ee2b8861e83ab 0x7520bcc33f02f1 0x11b42e441d58d22 0x1ce458142418b9a)) (q (w 0xbb450d8a330aea 0x3ac234817684bf 0x187c30e825f06fe 0xbb450d8b6f067e) (w 0x187c2b1830a84bf 0x1d7c27884910142 0x221c0cc802700fe 0x22b442c88a10fe2))) (q (q (w 0x13dc075817484fb 0x5344e681cc8503 0x97e12f878d02a2 0x5440a681bd0fe5) (w 0x97c27d807102f2 0x144009850f04fa 0x7541768a1b0046 0x5e639c82f88027)) (q (w 0x13f450d852f0141 0x8c01380130a1e 0x4e34881d505da 0x9c2d581990245) (w 0x1ea40b2817e8247 0x6642d588590b16 0x48c220802700fe 0x4e01180270026))))))) (q (q (q (q (q (q (w 0x22b4455849915d9 0x9c0cc85ab107e 0x9c0db823700a2 0x174c18041238332) (w 0x183c23a8347051a 0x246c4d185250c2a 0x60433b86790d52 0x11120b2c4990332)) (q (w 0x138c35941b78332 0x6f60cc834f036e 0x2141cd8bbd1239 0x1b74546896b08ee) (w 0x1ae437e892d0d66 0x2161908199069e 0xa140e5821b0601 0xb3c16e82df0592))) (q (q (w 0x72c1d0834a8397 0x3fc3228bbd123a 0x1bf4496808501de 0x1ae40a1813f0d4e) (w 0xd3c54681bd0d66 0x21619084990332 0x8744d1838708ed 0x3fc0c081650cf2)) (q (w 0x2f1c34086450e12 0x12642d485a50332 0x8e411e825904ae 0x6dc0a1813f0146) (w 0x6641908085047a 0x18ea042c4990562 0x28e18c831f180e 0x24b422083fd0481)))) (q (q (q (w 0x6641a786b90dfa 0x59601384150142 0x28c0b28255092d 0x126404288ad082a) (w 0x1fc445088ab114a 0x16a40508859110e 0x143c02880270b56 0x4e01180130246)) (q (w 0x2842b18d4b12cd 0x9c2d585a9114a 0x130c1e780548047 0x149c2f284230982) (w 0xfc2f685ef1152 0x146c28e84a30942 0x2614450888709be 0x1bf435a89bb0d66))) (q (q (w 0x2a3c308403f8d72 0x18dc31a85ed18f6 0x15645588a3013e 0x1ea4220807f17d9) (w 0x105402a80858672 0x19d448d803f115a 0x2842d286b30d6e 0x22ac2d488a50cf6)) (q (w 0x35dc28e40558b56 0x1bdc25184a1098a 0x19dc33a851713ca 0x2acc5e38bc502fe) (w 0x9640cc84df064e 0x105463d8120813f 0x6ec07e809f115a 0x95411e875f12ea))))) (q (q (q (q (w 0xd341a88a250632 0x66441f82d700aa 0x221c33d80a10b4a 0x229445188a10fe2) (w 0x1562d588ab0b52 0xb3c50e8d670fe5 0x22b449b803f06a2 0x169428681f50506)) (q (w 0x22ac2d488a50cf6 0x22b2051c0270b56 0x1acc01f8675010a 0x6640518319069e) (w 0x16a4452867b0b4a 0x21601385ab1156 0xe94000828b0bad 0x1a5c2f78347013e))) (q (q (w 0x96434087091782 0x290c661400184ae 0xd3431482cf0e7a 0x17bc34481d10002) (w 0xfc5df88a91782 0x110445680ad09be 0x21412d823d0ebe 0x8c45580550562)) (q (w 0x221c3f888a1114a 0x16ac2d285a90cf6 0xbfc0098199004e 0x111c1748cfc8003) (w 0xfe14982428047 0x216445585410065 0x4c0cc80270b56 0x10544f840338002)))) (q (q (q (w 0x16a402ac8a50142 0x51c1908081115a 0x66442c88a30096 0x16ac18c80bd0c1a) (w 0x6dc11e81bc8097 0x16ac42c8085828e 0x12e01380bd0096 0x6642d480550951)) (q (w 0x66404088ad1146 0x9c05e81470632 0x12c15085ab0642 0x9c00980010066) (w 0xcc04282a08067 0x4c0008027017a 0xba41e040019a7e 0x84c102854e8027))) (q (q (w 0x12e387863a8067 0x2292000c0010739 0x16ac2d484150096 0x15617a823a8097) (w 0x1852040c599164d 0x22aa042c2d70932 0x195204fc83f05ae 0x3c37f40a39436)) (q (w 0x1ea2056c00d0012 0x1a3c2f340bd8346 0xa1415e41218bca 0x59621184d68247) (w 0x1e92000c0011405 0x53c3f641b7831a 0x6f610781668377 0x5fa0e5c167062d)))))) (q (q (q (q (q (w 0x354c3af41d18272 0x156443541d58f96 0x33220fac86510ce 0x25f45f6421b84f6) (w 0x80c2a7421d89c2 0xbbc1b1820f046f 0x6340cb874c8473 0x90639c865a8477)) (q (w 0x90e08f850d0fed 0x5e212bc491091d 0xef46614179801e 0x47410b42598216) (w 0x4760f080130ace 0x1d3a10bc1b1123d 0x219a11dc23b17de 0x14dc035425b8b46))) (q (q (w 0x340f686e684bf 0x170c2d48009001e 0x9c664806b0a6e 0x9f6000836304f6) (w 0x282141c18d1575 0x135a13ec02704fa 0x29645bf80670bba 0x160c4da841d044e)) (q (w 0x322c29886c5076e 0xa2e2cb806b0a66 0x3322146c6ad0b99 0xa862cb806b16f6) (w 0x11541e982291af1 0x18ac182851d0a36 0x22b419184ed0c52 0x1aa44dd86f70542)))) (q (q (q (w 0x22940bf86770cea 0x1f2c3d4858b0ebe 0x28442c88871142 0x6142d585a50b52) (w 0x9f40d8807f035a 0x9c69e8001004e 0x9f62d5878c8453 0x8a417782a1804e)) (q (w 0x28401342298002 0xb4e2d186fe8553 0xb7e37385a10dfd 0xbe63e581970ebd) (w 0x47c2c684d50395 0x332419a81670e72 0x9fc5b08361194e 0x6b41b041cb8362))) (q (q (w 0x3212194c335064b 0x2dec18543478e2e 0x19ec0f7862a8697 0x163c2d588ad0f52) (w 0x1fc2878a230696 0xc640c281cb0996 0xca41ae82431296 0xd1c65383630006)) (q (w 0xd2e653811e83df 0x14341b080030fed 0x90c690863e870f 0xe1c2fe894b1a3e) (w 0x7bc17982ef0696 0x329c03f8329068e 0x327c08f41cb8396 0x327c0b341ef9992))))) (q (q (q (q (w 0x9f2179ccc91036 0x401381cb04f6 0x72e01380a10452 0x8a6664825f0e71) (w 0x14720c4c1890f5d 0x314c050425f8dfa 0x8241b181ad0682 0x143c08582cb0406)) (q (w 0x72c01382a105ca 0x9ec05043298002 0xb940d68363068f 0xe1e1e481cc8697) (w 0xd04611828b0141 0x72c01383290696 0xa841a382a10002 0xd72145c001004e))) (q (q (w 0x9c1458329868e 0x40e582a105ca 0x2fd41ba82588517 0x163426685cf124a) (w 0x32141ae830907be 0x80c10482070a52 0x330c16580130526 0x2b9461181cf0216)) (q (w 0x474506425985ca 0xb9413d83630006 0x1b2001c33704b2 0x55c112825d07d2) (w 0xe1c19b8003039a 0xb9450e82590a1e 0x9ec1544003939a 0x24c145800306ba)))) (q (q (q (w 0x72c17282a11846 0x69c43f40018002 0x64c3c040038f22 0x69c3bb406d8332) (w 0x29743bb411d8332 0x69e3c287890efe 0x3c00680090ff5 0x15ac687829e8397)) (q (w 0x91c3dd425983c2 0x6343ba428b919a 0x6743cc42a18326 0x2dea150c2a10eee) (w 0x239405643478b2e 0xd2e2048ab4815b 0xe7e3c284a51155 0x16ac4528b7b0f19))) (q (q (w 0xe9605084150b52 0x21aa0e5c8c50395 0x12943a543b5894a 0x14741cf840b0ee2) (w 0xe9450143bd8a36 0x59c68943a5846a 0x7e63b481f88783 0x24121e4c4df1159)) (q (w 0x1dfa1e9c797094a 0x19ec44d43b5876a 0x1f721ebc5ab07ab 0x31421f4c7970282) (w 0x22fa20ec72b0a1a 0x1116511850d1aea 0x1f2c3c2858b1531 0x185c0a0877488ab)))))))) (q (q (q (q (q (q (q (w 0x8d400083e909da 0x118e27687ba88af 0x11b63d484ed1159 0x19fc2d581d510b1) (w 0x137c5fe41d58e02 0x123e0ea851f0a36 0xf4c0ea84df0779 0x75611a8001091e)) (q (w 0x1e121deca1b02f1 0xf5c2d587cb1736 0xf5e380867f00fe 0x102c3b1850d0ec1) (w 0x126c62b448f87aa 0x12a6066851e892f 0xca613e82e30651 0x146a231c4631209))) (q (q (w 0x132e2d5894508da 0x138e13c81af18c9 0xb8c0e781250141 0x17b431344f184fa) (w 0x108c26b857d0bca 0x19e44dd89a308ea 0x2ff407781810cee 0xb2c14f807f091e)) (q (w 0x163c1048169035e 0x9ec2e685cf06c6 0xcd413e82e30632 0x136428f83fd0652) (w 0x4278841d0a36 0x6bc1b1429f846a 0xa7c254448f84f2 0x107413e82e3091e)))) (q (q (q (w 0xf5c11a800109e2 0xb8c24782350002 0x227214fcc7104fa 0x75414f83d78b56) (w 0x123c194833509e2 0x11b20eac27d05c6 0x22b214fc44508ae 0x2fb21f4c8bf07d2)) (q (w 0x1ef445684458112 0x14340ea84ca88af 0x4d2254c2350002 0x163c55382150b56) (w 0xd8c0d982e30c56 0x26ec171831904f6 0x14341f4829f0df2 0x75425487010cfe))) (q (q (w 0x8d4000832904fa 0xff45b241358142 0x1bdc28d851d07a6 0xa7e33b86751376) (w 0x3bc14582471539 0x2a9c10482cb14ce 0xb8c314862b0b1e 0x288c28d86f91376)) (q (w 0xd044a583d708ae 0x288c13e827b053e 0xc6427881d5026a 0xa2e11a80010652) (w 0x10741cf8445189d 0x413d829f0516 0xd044a58319046a 0x288c278832904fa))))) (q (q (q (q (w 0x244209ac1d5026a 0x146c28e839f0812 0x4d609a80a083ab 0x6960cb81a50eed) (w 0x6943a781930e95 0x4d4150848f034b 0x8d4000827d05c6 0x9f6171897a826b)) (q (w 0x34b2145c49b0f1d 0x4d450142418482 0x278209ac235074a 0xd1409a429f8e72) (w 0xe9603d8b948653 0x2a22035c59700d5 0xf8c28143d3835e 0x43408781c687af))) (q (q (w 0x1ce4004875287d3 0x340048cca883b 0x1a2c22f85e4888b 0x17fc59444578bfe) (w 0xb2c1018738891f 0xcdc4e38c850592 0x1076171841c8953 0x121601884851515)) (q (w 0x25ba265c19703f1 0x2c0a278c4ed0646 0x244c3d642298452 0x83c2a744f79576) (w 0x2ff42768c7e89f7 0x1e4424d88b88a2f 0x44615881108a4b 0x33021e9c3d300a1)))) (q (q (q (w 0x14e4383452f81aa 0x14f60ca8d408a63 0x6a12cc2eb04b1 0x286c58e401b831a) (w 0x150e65385768a83 0xe622a5c5270bc9 0x6341234399994e 0x15660d18af8848f)) (q (w 0x49210ec18d0439 0xdd42104125839e 0xf0639c83c08843 0xcdc4e3841d0951) (w 0x15d62d488d4883b 0x235a2bbc1531671 0x3d455d45938b4a 0x1f5c0c387b68b2b))) (q (q (w 0x16ce1948d3c8b63 0x22222c9c3290b25 0x70462345b58b7a 0x16fe004800d001e) (w 0x15ea2e0c2910389 0x126442f45d583ce 0x169c45345d990b6 0xf7a2f0c90711e6)) (q (w 0x197446a45f78442 0x18262d388ac8bf3 0x1f42308ccc90ba9 0x62611d87650312) (w 0x1f5230bc27d1a31 0x21943c787b50b2a 0x126445f461d916e 0x604655462391ba)))))) (q (q (q (q (q (w 0x1cdc39a867f0dfa 0x18d60c387ae8c5b 0x2e8231fc4df118d 0x1a9c4c2830316a2) (w 0x19262d08d2a8c8b 0xad232ac1390605 0x23e232cc2e304da 0x33fc3eb46098c12)) (q (w 0x16ce2d980268cb7 0x332429b87390bcd 0x864180465d8c6e 0x126468f43018632) (w 0x191a335c7f71972 0x235a09bc13700ee 0x19b647e88b90932 0xd8a2ecc5d910d5))) (q (q (w 0x914188467384da 0x19ee39c8245858e 0x1f1a340c5a311f9 0x2a02036c06d023a) (w 0x1f5a341c29314fa 0x8cc25346858332 0x52c0dd423389be 0x6ee3e3818d0f4a)) (q (w 0x4a21b2c10b06c9 0x1f1a343c0e90356 0x88c6ae41b7836e 0x10de21b85e88d13) (w 0x1a3e1108291062d 0x1bec35d891b13e9 0x16dc5a446998e02 0x16de34c851f0b76)))) (q (q (q (w 0x16ee0d181990f31 0x66436741b7836e 0x21c40cc87ca8d33 0x21f40cc87d48d37) (w 0x1a8634c87ec8d3b 0x6dc0dd814b0d31 0x1a6602286868377 0x1f6a14ac2950e91)) (q (w 0x169c44e46ad8332 0x23466b46c3918e 0x8840e283168d97 0x169c42c46cd8d1e) (w 0x169c3c246d190ca 0x23d42d388a88db3 0x1b862d388708dbf 0x76412546e790fa))) (q (q (w 0x17aa382c2710e07 0x1b9a383c0d901b6 0x30fa384c9fd0332 0x53c0dd470b8332) (w 0x271428141bb836e 0x2d40238d108e27 0x1bc0468a270502 0x1f92023c2770d96)) (q (w 0xc0a05ac6a90642 0x1ae4355834d1276 0x1b2e10581668503 0x10da38bc21f062d) (w 0x44439944378c06 0x1c860e98d908223 0x130a072c0e51075 0x1f43b94723828e))))) (q (q (q (q (w 0xf5e21083d68e53 0x6943c58d270fa1 0x1a6e34d889e834b 0x1d7a399c19910e9) (w 0x1cf644f88710352 0x256a399c7330f9d 0x3cc487474980fa 0x14cc64e47519a72)) (q (w 0x122e4ce848a8ea7 0x1d561b983750a05 0x1c4a3b4c27b18c9 0x1c4e387852707ce) (w 0x147412a828d0df1 0x1f2c3a7840b1762 0x17a2146c3210fa2 0x1184234864f133a))) (q (q (w 0xf9c31585030e8e 0x122a3b7c4d90b1e 0x2b0435986b50d4e 0x51c3b785cd04aa) (w 0xc8426c83d7051a 0x102c4be8b16851b 0x1d061f187408917 0x2d43b786f90459)) (q (w 0x9dc0a384d90642 0x1b9c3618199051a 0x27f418585f9004e 0x2e64391422d8e26) (w 0xf9c2bc428d828e 0x324c4ee476f87c6 0x185c281816f138a 0xca401382750e82)))) (q (q (q (w 0x3541cb45078a0e 0x141c14c479b800e 0x118423485e90f36 0x9c13a87410a06) (w 0x1d54389830b0bf2 0x23e2116c2ff045a 0x141e45687130b4e 0x10fc14c422d845a)) (q (w 0x8b438985e08e83 0x23242d1889c845b 0x1e7e6a38a788eab 0x19dc3d2c6a90fc9) (w 0x17943a085e68f5b 0x308c40c4741968a 0x1ef62d188fe8f63 0x2b823e0c5790bc1))) (q (q (w 0x1f2c34d80b5816a 0x1f3e26c889f10e2 0x17e44fe869d0169 0x13643e786e70b4e) (w 0x1c4c11686c30922 0x19ce1778672816b 0x1f423e7c1ad1992 0x10923f0c8c114ba)) (q (w 0x2d42f0839904ea 0x11ec50889090e26 0x1eba05ac507045a 0x8b60db88771a6a) (w 0x1842283c27704a1 0x1846000810b03fe 0xeda3f2c27712e9 0x41409547eb84ee))))))) (q (q (q (q (q (q (w 0x165c1db410581d2 0xf9c38a8504876f 0x17e43f7c70f0a4e 0x144c32047f5816a) (w 0x2b7c320c5f9113e 0x1fd605a88d30fea 0x1f021b9c37314e9 0x14141bd83e307ce)) (q (w 0xb7616e86428f83 0x147418c82850e39 0x14141fe8c7b086e 0x13642cb876f0af2) (w 0x1fbc69185e106e6 0x1fbc1be86c3016a 0xccc2f34643816a 0xe3431783b11246))) (q (q (w 0x13fc1bf870f0a4e 0x1fd432185010ea6 0x9c46644333816a 0xedc598830b004e) (w 0x13fc1bf85e10b2e 0x1fd432185010ea6 0x1782199c333016a 0x23435046438fde)) (q (w 0x1fae2cb87ea8e3b 0x13fc3a9864106fd 0x2d4199822d0a02 0x1fd631781208c83) (w 0x178438785270c22 0x190403680010fd6 0x140427f875306fe 0xbfc199847f045a)))) (q (q (q (w 0xcf46054333816a 0x1fbc686879e867b 0x17fc54a8d4706e6 0x15bc2b485e089ff) (w 0x351c30c84ff15be 0x15be05a83330bfe 0x18460e785390cb9 0x10dc14cc79b0531)) (q (w 0x1fbc3b7850508c2 0xdcc05a837d05fe 0x69230cc0b50c86 0x754320c1851a92) (w 0xedc10d8b3083ab 0x108c360421b8b2e 0x1784391870f0a4e 0x75437b898501a2))) (q (q (w 0x75605a84d9183e 0x7543e787f51661 0x1d4c56f821b05fe 0xaa405a85010676) (w 0x14043a98adf0436 0x2b7c10d8755016a 0x2d430c85010ea6 0x14843e841d58ade)) (q (w 0x1bf427b81a70fb6 0xc0a0d3c2ff0c9a 0xca446044f79a46 0x9c0d386ab09ee) (w 0x614165896d01de 0x9f461182e30412 0xc64664828518a6 0x108463d843704fe))))) (q (q (q (q (w 0x15e42828b3107fa 0x13643f7876f0b2e 0x190c1b980b506fa 0x69e0ea856f016a) (w 0x14043a9821b15bd 0x69c2b780b50437 0x9f60d78d48834f 0x178429386590ba9)) (q (w 0x69c2b781d50552 0x2a546648740834f 0xbfc2b781a70bfe 0x2f443841a7816a) (w 0xdcc3f7876e817b 0x14863a98a8683ab 0x17822b7c94910fd 0x320c2f0461997fe))) (q (q (w 0x19662d188e48c87 0x2941a846c19146 0x1fbc1b987c08e1f 0x1d060d38465016a) (w 0x1484308864315bd 0x2d43a085010676 0xa199c333034e 0x146c28c80bd0812)) (q (w 0x13dc5a884c28007 0x2614380864f1a46 0x15c468f40bd8dee 0x156c1d544c392c2) (w 0x45c3648405070a 0x235c1a7834d154a 0x58c07080e30986 0x66c32286b30cde)))) (q (q (q (w 0x1ebc46a8877027a 0x22343fe889f0f16 0x12c42ff849111a2 0x33242c240e18632) (w 0xa071c9610ae2 0x124407080e3017a 0xe18c84b10bfe 0x279427b8b510e45)) (q (w 0x61c3f086770d52 0x1ebc44f80270fa2 0x1d407989c881c3 0x2bcc3e888450432) (w 0x123c070896d0b12 0x4f41788d0f0772 0x322c3c587af1a3e 0x2f428d40e18bfe))) (q (q (w 0x124400180e10542 0x1b0c18c84b10bfe 0xf341f183e707ba 0x13643f785051816) (w 0xccc05a85ff08ca 0x1d4c56f4003834e 0xccc25680030a02 0x2e4a001c0b5034e)) (q (w 0x7a45e740b59002 0x52c0e18ae8817b 0x43c54040e1829e 0x52c0e140e383d6) (w 0x19e670899100ce 0x155208bc1dd0371 0xc4209ec39303d2 0x2d44a9814b0386)))))) (q (q (q (q (q (w 0x38c03340b59002 0x58e107824a81c7 0x66e00187130da1 0xd3412a83191871) (w 0xf9c1ee89da834f 0x2341eb85ce8373 0x93c0ed81c117a2 0x178439c82710496)) (q (w 0x11a46a685e9052e 0x6e4281875308c2 0x10940cd82210e26 0x11a46a6419b8e26) (w 0x75412d433388c2 0xc0cd885910c6 0x10dc2328298870b 0x1fbc1c2850508c2))) (q (q (w 0x96a14cc19b06e6 0x21c2c8590a26 0x102c1da87590fd6 0x1ae437e851d0a36) (w 0x217c1db825506a2 0xadc39081f48757 0x99c06382a3055e 0x246c1a8834d04c6)) (q (w 0x1c0437d86bb0d4a 0x6641d588671902 0xa640ad8adf0f8a 0x188426c885505ae) (w 0x21643f388630336 0x217c435883910c2 0x1fbc36840c78006 0x96a0fac0030336)))) (q (q (q (w 0x31c12dc1f50436 0x31e00188590336 0xc06385b90da1 0x9a450240c78336) (w 0x1fbc0cd426380fa 0x10845db83ca84cf 0xa662cb857913b6 0xf2c02f8065015d)) (q (w 0x314c2c481b5042a 0x7dc0f783090002 0x141421084370532 0x165c0ea857918f6) (w 0x17e0cd837d06e6 0x17820d3c1a706a1 0x17e13380c700be 0x68e3db81a311ad))) (q (q (w 0x21120dac6ad11b5 0x5fc67341d5974e 0x1acc35c86750dfa 0x1d424884af0e1e) (w 0x107c23f82530776 0x9bc101820f041a 0x165c12a81330e72 0x30e418a8311071e)) (q (w 0xce411080b513b6 0x248c2b682f2816b 0x12c01341ef871a 0x136449b83cb016a) (w 0xce44e38adf0a02 0x12e0cd805f018e 0x12c49b81ef0dcd 0x17c19c89c715be))))) (q (q (q (q (w 0x344a025c19b018e 0x90a02fc3370f3a 0x31ec2bc40b584da 0x30e20f7c9c70b2e) (w 0xcdc4e38221016a 0x10fc2978396816b 0xc4c02f84bb000a 0x47a002c337086e)) (q (w 0x106c059405f84f2 0x16c2c4806107ce 0xcdc27a806902b2 0x15fc68b405b86e6) (w 0xf9c2c240698bbe 0x2ce38a850507ba 0x17c642821100b5 0x177c03481b30cba))) (q (q (w 0x271c0028297146e 0x40598373066e 0xdcc13381ef016a 0x31c025833708de) (w 0x9b439c40058336 0x271c1108d131872 0x12451b405b866e 0x82401a4049866e)) (q (w 0x179423d84890776 0x24c0348b310c5e 0x5ac0d784f5083e 0x1ce451b838f0086) (w 0x2b7c280804912a6 0xcdc49b821b138e 0x31c025800500b6 0x66c02d80010336)))) (q (q (q (w 0xee2002c04b018e 0x332414f40358416 0x2a5423d89688087 0xf742c482430612) (w 0x11bc60585050c66 0x2a5408f40498bfe 0xdc299804908ca 0x66c00285ff018e)) (q (w 0x2a4c66480368093 0xce44e38adf0bfe 0x66c06380050092 0x21c450287ca800b) (w 0x1b440018384806f 0xc43181f515be 0xc644b540498336 0x2a040ef86828097))) (q (q (w 0x1624112824307d2 0x14141f383dd0372 0x11bc1be80b30fde 0x17e0cd80050666) (w 0x2a0401f81df05f9 0x1d4c033810f19ca 0x12402f85010672 0x216201fc0050336)) (q (w 0xfc0cd800304b6 0x19c087841c8093 0x344c110805f01c6 0xfc0248293066e) (w 0x195a01fc0050336 0x218c2ff8adf1526 0x1b1448484fe8093 0x17e0cd803f04ee))))))))) (q (q (q (q (q (q (q (q (w 0xcc402f8d050451 0x1fbc05988630b2e 0x66c002803f0092 0x119419e405f8006) (w 0x122c3ac805f0f3e 0x1fbc3e285bb0276 0x1243d1885f06e6 0x136442e885910aa)) (q (w 0x66c01f85ff0006 0x1a2c22f82c88093 0x306c1498d4d1a0a 0x25641f4405f8bfe) (w 0x195c656826d08ae 0x217c1f38329004e 0xb9c6458b4516be 0x17fc02f88630092))) (q (q (w 0xc0cd8005007e 0x1662c88aa8007 0xfe1fb83ed1601 0x1bdc0bf83f30a39) (w 0x131437889850cfe 0x74c126403f807e 0x60415d825500ea 0x1aec33f86a506a2)) (q (w 0x315408681c28093 0xa1451a405f859a 0x79c5ff82cd059e 0x76462682ca80cf) (w 0xa41294069874e 0x24e14882c3038a 0x9a059c02919e9 0x4443e140b5849e)))) (q (q (q (w 0x269423c40c79a3a 0x20fc61687ca81c7 0xac0f8410f9136 0x47e1788c348223) (w 0x5661258d95049d 0x67a0b5c07d0301 0x297a026c139009a 0xd2c093419b8416)) (q (w 0x113406486be838b 0x116c05f86be8193 0x46405f817c83bf 0x168c45440bf81e2) (w 0xbbc1aa40f191f6 0x5d4484813083df 0x7d60058cae82eb 0x338a0fbcb8b10e9))) (q (q (w 0x34c347420d8522 0x86e2948c5c8423 0x21da114c0291281 0x4d443b42438936) (w 0x99e2f78a7684b7 0x2c1a148c1550a1d 0x154c46a41eb83d6 0x173a14bc3810712)) (q (w 0x52214cc5711856 0x15214fc2870272 0x9c401342a396de 0xcc637584c6855f) (w 0xcce00680091969 0x39219ec28710cd 0x158c58940a5814a 0x1b40c8887681cb))))) (q (q (q (q (w 0x51c198894c8697 0xdce5ab878c8663 0x21dc42f873b0f5d 0xe162cb8c7a86fb) (w 0xe362c283db1661 0x25b21c7c1910ea1 0xe9e175839783b2 0xeae58983ad0a99)) (q (w 0x21c2011c1030045 0x3d423a43b5813e 0x2bcc2a743b9893e 0x20fa1ddc57b0d1a) (w 0x149c2f043d7850e 0x24640c88a9887b7 0x64435d867f069a 0x64412a803687bb))) (q (q (w 0x1e1403a824b01ea 0xbb44fd81e710e2 0xde16787cb05ce 0x15a41d882bf0c3d) (w 0xec617186ae857f 0xf8e1d8867b06b9 0xf9e3ba80f502d5 0x9f21f4c13b1055)) (q (w 0xefc30f427d866a 0x31841b143bf8596 0x92a1fbc22104ea 0x22c2202c5c70a92) (w 0x2f9c3fb441b8a3a 0x107e110872f083b 0x22c2212cabd1869 0x1eac1778787033a)))) (q (q (q (w 0x1eac0c688b0833b 0x6721e9c3d30f9a 0x9e41b08363066a 0x355c0c283d30fee) (w 0x1d846b988b0833b 0x137c28d419d833a 0xf4e1778ae486c3 0x2e221bc5670b9d)) (q (w 0x2f9a20bc071082e 0x11ac07644578442 0x116e19a831481db 0x27bc14c84911681) (w 0xa660ce85ff0fee 0xd8222fc02d0729 0x2db4584436195de 0x77427d8be688d7))) (q (q (w 0x93c088824a88f3 0x122611081a68223 0x147a247c9970d66 0xf144ed44ad8812) (w 0x88452844af8b36 0x15441d6845e8977 0x159c0ee843704a2 0x22e425d8020875b)) (q (w 0x325c3fb44379abe 0x54c62e445f917a 0xcb45eb87ab1492 0x1ad44dd86270632) (w 0x9d443989b106a2 0x163c306819d04aa 0x22e401082210b0e 0x84110841d1abe)))))) (q (q (q (q (q (w 0x10dc45f845f1976 0x107c294432d941a 0x357c45c8021065a 0x10760a984d6865b) (w 0x359220fc44b0d6d 0x75c1ae432d865a 0x8419b87f704f6 0x32f20ebcd5f1172)) (q (w 0x357c45c80210e5e 0x22c41b7829884f7 0x6742b88d0f059e 0xff420d429990e6) (w 0x151426c86330b9a 0x26c41a686b90dfa 0x21cc196819d0532 0x22e4397831903ae))) (q (q (w 0x107c1a642999abe 0x18c445e89b10b96 0x1cbc14c85ed0bfe 0x67413d83190fee) (w 0x21cc1968d5f1172 0x110a0ebcd6503ae 0x36e23084cf01b6 0x357c45c8567115d)) (q (w 0x9c4494427b8fee 0x9ec01382210fee 0x9ee6af88b90042 0xcb445b852703d9) (w 0x8da0f6cced04f6 0xcb445b81ed0a4e 0x33b441285a904f6 0x8de29383aa83db)))) (q (q (q (w 0x7b42d488b70b9e 0x357c45c832d04f6 0xc5c0a583428533 0x2a44a9897307ee) (w 0x2c445da811103b6 0x32f42e788b50832 0x9ec110824f0496 0x22e40f6832d03ae)) (q (w 0x8414c88251abe 0x93c0fa80908153 0x26c4063804886df 0xcd40ba870110e6) (w 0x142c0b9816f0a3a 0x108428784d709b2 0x178c3e685431162 0x254c526806500b2))) (q (q (w 0x6741b78bad16fa 0xff41f288b51082 0x2a42e58cbd0b9e 0x81c626824f0056) (w 0x9ec110824b0222 0x357c45c832d03ae 0x8414c882503da 0x9ec0f685cf046e)) (q (w 0x866af88b9065a 0x126359872d1561 0x5411582ad1471 0xd4405f811903fa) (w 0x276a02cc1810236 0x99416e40a98b2e 0x5be1a7834d04c2 0x75e20784131385))))) (q (q (q (q (w 0x20f6c5271035 0x1edc3c8887f04fa 0x6340c981990eda 0x1bfa11bc8d7032e) (w 0x33e20a7c14b029e 0x3134056427b8a52 0x2b213ec2210c32 0x1641a6429985d2)) (q (w 0x2cc03086fe80b3 0xcca156c27d04a6 0x79437f806111ca 0x83418b82ad03b2) (w 0x6544b542ad84fa 0x30cc3b6887f0fae 0x24c03a808d04aa 0xab416182530496))) (q (q (w 0x83407788e50632 0x184049420d84fa 0xc54049c2c304a6 0x88413e820d0622) (w 0x2d542428116841b 0xc846a7427b84f6 0x23240a3886684fb 0xb761388be6855b)) (q (w 0x194201dc1fd0075 0x3dc0fec477133e 0xcb65438372862b 0xdbe328899b104d) (w 0x1ca20cc3f908ed 0xb5c3c9890116de 0x106e47482cf05aa 0x107e362820f12c1)))) (q (q (q (w 0x88412782031281 0xd960838364886f 0x9bc0468be70435 0x2e7210dc4370442) (w 0x4b2221c2d50322 0x3262053c12f014e 0x38c56a406580ca 0x24241cc40e38202)) (q (w 0x112e38287388733 0x250222fcb8508e9 0xb042e08cf10586 0x1216645890a88c3) (w 0x1f5446a81930f1d 0x1e2c1a587d08987 0x1184348434b80da 0x133e1858822898b))) (q (q (w 0xaa2262c461098a 0x118426285530ac6 0x11862e080310586 0x21ca262c49b0e95) (w 0x33420fbc88103ee 0x2a1c03943d987b2 0x165c2c48529078e 0x1184149822514a2)) (q (w 0xa4c1ec82c11436 0x235a112c2c11436 0x9ec00643c78a4a 0xb0450d82c30526) (w 0x894050802708c2 0x33420688d6844b 0xbac2b88cd084f7 0xb2c67e85408583))))))) (q (q (q (q (q (q (w 0xa4c39c82eb0582 0xbb45d142c1844a 0x164c01342c39436 0xc42a9890a87b3) (w 0x337c0d9893717ee 0xd742548203041e 0xb8c531800106be 0xcdc4e387390762)) (q (w 0x14cc2ea8c2686bf 0x9c1f1826d041a 0x2c6a1f1c35d0b26 0x298c13a8d1f0652) (w 0x342a1f1c35d07c6 0xc242d982750e0a 0x118666483de881b 0xf64230826d0e05))) (q (q (w 0xd7c1f18309081a 0xf8e110858687b3 0x347c29b83291946 0xf6417187391992) (w 0xb9c60682c087b3 0xb061af83d90c1a 0xef21afc1d902f1 0x287c48543bd85ce)) (q (w 0x186c24186010972 0x7841018cd11686 0x416483bd0412 0x34ec3068c0d06be) (w 0x282a1ecc2e70582 0x275429787ff0652 0x2cf41af83d9066e 0xb9c69d8c0d0592)))) (q (q (q (w 0x15d21ecc2c10c1a 0x5e40f080270652 0xd7e16082c706be 0x6344728c1103f1) (w 0x1f4c13a8273118a 0x87c18b81f502ae 0x1d1437e82110382 0xcd43d984ed1442)) (q (w 0x2cf416482c70632 0x73c2998ac306aa 0x14e429b8d1711e2 0x8464768329105a) (w 0x20b4108824506b9 0xb041af88d30652 0x9d4653421187b2 0x87c2d088e4843f))) (q (q (w 0xca4651896311c2 0x844299853511a6 0x59c1a98310848b 0x328a18bc2e3186a) (w 0xc5c1718d1f0652 0x84610882c1048a 0x28b2001c50d0005 0x19040bc82cf0bda)) (q (w 0x5e417280030e56 0x18dc31d84d90c0a 0x25b2122c9c70762 0xb0613681d905c6) (w 0xb8e61a835302f1 0xb8c10fc21f0cb1 0x91416082e31146 0x14dc16082e2848b))))) (q (q (q (q (w 0x7042bd82de862f 0x30d40068cc904ea 0x14dc1d88009001e 0x2162122c245062e) (w 0x32e216fc8670b46 0x8ea122c2450582 0x614172836304e6 0x64c61b42e58542)) (q (w 0x2de465082e2862f 0x280425e83170ef2 0xb8e01382e5030a 0x1e32172c5d50c91) (w 0x7e461b81470916 0x30d410f878c8653 0x137c194821f84e6 0xb8c16086571032))) (q (q (w 0x8461088027048a 0x3092122c2c11a3d 0xb0c0bc42e38932 0x2b466482e505ce) (w 0xb0e50082350c2e 0x14340e583bd0421 0x91411a8a010586 0x303416081788587)) (q (w 0x72a172c60d05ce 0x143417282110582 0x30d2108c245046a 0xb0424e817906b2) (w 0x5e62d982110586 0x59a108c5270e0d 0x287c25c4245840a 0xb066bd807308ce)))) (q (q (q (w 0x3de24d80f708ed 0xc0c39185d3094d 0x19dc35489e51376 0xb0e26f894d028e) (w 0x274a112c2250595 0xa4c54182451992 0xa4c16482cd040a 0xb361868b2a848b)) (q (w 0x173a172c4990a35 0x89416342e784ee 0xc3629b8166844b 0x60e372867f0305) (w 0x6c413c82ef06b5 0x61e0c3859485df 0xa8a194c4f916fd 0x329c1cc41cf839e))) (q (q (w 0x49617881248547 0x1e6a178c1970915 0x62c02640dd81ba 0x24e1878092809b) (w 0xeb2064c36b0191 0x6ac023418b84e2 0x98e0ca8262808f 0x2b52023c151008d)) (q (w 0x150a0a8caeb009e 0x36c2f4430f8ac6 0x36e19b831314e2 0x1c5a1a9c4991459) (w 0x296c3e1415782ae 0xd7e4bb82e486b3 0x30da1ccc2551ae1 0xf020fcc1f900fa)))))) (q (q (q (q (q (w 0x321d6c337138e 0x1f721d8c2f31942 0x18d43c543bd8e52 0x4ec01f43c18542) (w 0x14346bf83b08277 0x1036526843687b3 0x2eb42ef8c5d0e72 0x16ac01383d90da2)) (q (w 0x2bc2230c50d1942 0x2a0c21e87391a06 0x17843688221175a 0x1552233c5ab004e) (w 0x149c243843d03ce 0x9c23084670a96 0x11862868ca10b56 0x179c2aa81dd0e71))) (q (q (w 0x32842a58527090e 0x103462e44678a1a 0x1a7433984c2881b 0x2552241c8d5030a) (w 0x1b9c0e982d7091e 0x116c12582851096 0x1b441108bad0526 0x4ec09981470f6a)) (q (w 0x3441388483007e 0x23542f085ab004e 0x23e426f8d2b0b4e 0x231c46a8a5908b7) (w 0x143423388f70bc2 0x16ac01385a70006 0xb463982568917 0x2bcc04885dd164a)))) (q (q (q (w 0xff41c685c50aae 0x107c2418c5312b2 0x165c30183b104e2 0x23542f6850d1942) (w 0x178446388d508b6 0x9c2d3850d11ee 0xec212bc48b0b56 0xb645ce445b9ad6)) (q (w 0x29c14287910326 0x1bfc04885eb019e 0x21342468481090e 0x25b42aa806300ea) (w 0x774019820f15e6 0x9c09e80d10e62 0xec446b85a30b56 0x95c293845b11fa))) (q (q (w 0x16ac01385a30a1a 0x11ec54a83b0814f 0x313212bc50d0bca 0x15c430d85cb0afe) (w 0x143412b83b104e2 0x9c05383d90bc2 0x51c23042578b56 0x120c26f803f0266)) (q (w 0x95c2ff83b111f2 0x29c1ec88c711aa 0x9c2d380d10a1a 0x1d410e40a78b56) (w 0x1734104830c84af 0x9d412782510b9e 0xacc164883e87b3 0xf64438834d059e))))) (q (q (q (q (w 0x147403a80ef07fa 0x19dc37c894d1226 0xc8c14287a50d6a 0x1fc445088870036) (w 0x2bca159c18d09c2 0x107c62983fd04ae 0xacc45683b104e2 0x29941824257913a)) (q (w 0xc6419d82190e7a 0x180c31d85890b8a 0x51c4518a590b2e 0xc843d6894e8567) (w 0xc6452a851c860b 0x19dc33a87a50dee 0x19cc1d843d989be 0x25344ad81850f0a))) (q (q (w 0x9d441f83d908b7 0x22b4182887102f2 0x22741fe80650566 0x2272032c075113e) (w 0x5e441f889f08b6 0x17a410987388567 0xc6421185ed06ba 0x26ec3d287230c4a)) (q (w 0x163c159867713ca 0x21c413a85cf0b9a 0x227c44e84df060a 0x107c1d842b39146) (w 0x1d403282b3115a 0xdd43ef80dc80cb 0x150c0e0860b1886 0x77410281db0242)))) (q (q (q (w 0x314c111857f03b2 0x2bcc12782510b96 0x1ea403283b104e2 0x29c42c889f04ae) (w 0x196286800301a2 0xcd43a2869b04bd 0x87426f87a90c56 0x314c2c783fd115a)) (q (w 0x1d418c85cb0b9e 0x10dc16e8cbd02b2 0x8841d8827102be 0x143444e80d100ca) (w 0x2cc2032c0a7113e 0x35fc29583790b3e 0x7b43f98167087e 0x4f405388a30a1a))) (q (q (w 0x37603285e10a4e 0x149c06e822307bd 0x1e1206ec0650bc2 0x272406780f3025e) (w 0x17ac5fc83190432 0x18ec4f18075107e 0x51c2468481090e 0x2bcc10a820f056a)) (q (w 0xcc42c85550a62 0xec420681dd0e62 0x2274068800301ba 0x119c293850d014e) (w 0x1e32001c0650bc2 0x29c24389230ace 0xc01380a10616 0x17340de85c880cb)))))))) (q (q (q (q (q (q (w 0x3762668599071a 0x180426f839f06c1 0x2da41bf858f115a 0x17942f680dd1662) (w 0x64c293851300ca 0x9c3c2830b0142 0x227c45180030002 0x143406880a7113a)) (q (w 0x19619f81768007 0x1f2c44e814710b1 0x4861018b04814f 0x4f6003800b0121) (w 0x7fa0afc2370fad 0x220a0dec0010216 0xd643ed41b5836a 0x21fc16b88fc83db))) (q (q (w 0x3745b44215909a 0x87616b882681bb 0x8de3eb82690e9d 0x41212bc26f18d5) (w 0x15fc51d4105924a 0x9c40ec870512da 0x45c240861e84bf 0x349c0b587648567)) (q (w 0xd661e4889c860b 0x23da1b0c2710e71 0xf26455838d8b4e 0xf662c2830d0b19) (w 0x10fe42581010fa9 0x14602881790041 0x116e2938b0907b1 0xe5a230c27109dd)))) (q (q (q (w 0x9bc61b439784e2 0xc24626812888cf 0x32f2067c0d5019e 0x252c177447b8672) (w 0x6ec0678bac85df 0x11452b808f18da 0x1f440c2846705de 0xa82067c467197a)) (q (w 0x6ee3e8834b066a 0x1f5c19581e919fd 0x24dc13b814b0d9e 0x52e0dd8cbd17ae) (w 0x52c0ddc2a10fa1 0x2022067cc37019e 0x17fc54a414b8856 0x1ea418f887085df))) (q (q (w 0x1d404480b4866b 0x12624f8048816b 0x1aa43288b3714c1 0x120e33c864b0cee) (w 0x121e0bc833b146d 0x197a245c1e10449 0xe4073838b0d7a 0x46408d8451054a)) (q (w 0x2d9c33c80cb0cca 0x46a01cc49f0302 0xe433c80190cca 0x127c0798b9d0302) (w 0xbb46b3403985b2 0x11dc1f7892c8197 0x19d437b86791346 0x17342028586854b))))) (q (q (q (q (w 0x7fc223438b8b96 0x265c5178474880b 0xf9455444478dba 0x13442f43e5990e) (w 0x1363d787d110ee 0x10e1778d470085 0x1b9a177c3a303bd 0xb6015802d1892)) (q (w 0x30fa228c9531759 0x2934623809703ba 0x11bc370887d0a4e 0x1434439402d805a) (w 0xd4646402d805a 0xd62ff80db0e72 0x25e5ed8c8306fd 0x11ca06dca1504a1))) (q (q (w 0x1c3f4448d8932 0x89c12f83c2891f 0x1edc2d187a8844f 0x12765d6802684bf) (w 0x1b9436e86bb1615 0x12a635d8488894f 0x3052247c107091d 0x244a276c4451992)) (q (w 0xa2c46a44ef81e6 0xd5e1ab8c348517 0x26aa27accb714ad 0x13de079882b05b2) (w 0xd8a27cc5ab1065 0x13e445441ef83de 0xe2424c847689f3 0x13fe042884e89f7)))) (q (q (q (w 0x8a2280c25512d5 0xedc1c2402f805e 0xbb416442298d8a 0x220426481ee8593) (w 0x64c0cc81970f26 0x30d20f7c4f9030a 0xe165f384f911d2 0x22a42d3822111ea)) (q (w 0x132627c814710d2 0x140e27c82210709 0x169c47a838509f1 0x15fc553833e870b) (w 0xd540c58d6d0ace 0x143427c8503070a 0x169c47a85a311f6 0xe1626488cb1152))) (q (q (w 0x62c16e85671989 0xad427f88808a07 0x246c30a82cf06ba 0x240424c851f0df6) (w 0x172c64383fd0aae 0x32fa27fc4f90b9a 0xe462b2839115fa 0x1bd41c883ab0b9d)) (q (w 0x88c2c0857f18d2 0xe4628684f911d2 0xb3c20d835d1101 0x2b5433c864b0576) (w 0x74c0f3884f0202 0x16641c8824b016a 0x21a409c87b909fe 0x23ec47a8385197a)))))) (q (q (q (q (q (w 0x22ec2d185a703de 0x232c28688a911b2 0xe1609984f90992 0xe4627c827106a9) (w 0xd521c2c0f1070a 0x1b7c27c846f0a06 0xd5645485a311f6 0x240c2cb8d6d0785)) (q (w 0x1434465803f09be 0x23a40f783551176 0x168c47d86df070a 0x3c41c888d91152) (w 0x7be138850281e3 0x19ca078c0f10fb1 0x75c28f4355835a 0x1ae454686fd09ca))) (q (q (w 0x154a0ebcac10642 0xcaa1c2c20f0406 0x170c0ac432b83d2 0x5e416e8c3e8723) (w 0x106e6818cfa8757 0x5e411083ab139d 0x31340bc8c3e8757 0x51c0c144c999f6)) (q (w 0xb920c1c87503ee 0x136443b834b1262 0x34142c1888309ae 0x21cc0778cfb188e) (w 0x34c06b81e700be 0x88c3e387ed0206 0x7de0bc89b30992 0x90e0bc824310e5)))) (q (q (q (w 0x7dc12189e70305 0x17c07783ab10aa 0x1e043e380d703ce 0x132411187ed0206) (w 0x35e03a81791366 0x132406b86cb04a1 0x33ec0bc81e710f6 0x1d6c0c7818081af)) (q (w 0x21fc23b827707f2 0x1cb42d1867f0dba 0x220c24f86150e6e 0x21cc2ab8d0510e2) (w 0x154c2aa87c70f02 0x31cc018810718aa 0x33ec07782cf01ae 0xc60f381791366))) (q (q (w 0x5e415a8213187d 0x35c1078c3e81af 0x35e0f381791896 0x5e4018887b0e71) (w 0x35e1d580d70336 0x15fc2d1822710fd 0x18c39c843110e2 0xc406b82b50496)) (q (w 0x207c0f3887b0756 0xd8415a403182f2 0x5440be40d799f6 0x60e2d1879082a3) (w 0x63e29384f317c5 0x9f20fbcc4901e1 0x13744e1422789be 0x4743c5424389b6))))) (q (q (q (q (w 0x9f65fd80f0823b 0x1e3a1d5c4e30ef1 0x333c3ab44318db2 0x13263df8770893f) (w 0x271c0bc85b90069 0x242a01acc8b066e 0x187c25c83af070a 0x82c234805b1916)) (q (w 0xebe1d68c8d041e 0x3234105820f0c35 0x12121d7c3af075a 0x2d4c02d857f0a9e) (w 0xcdc01a8179158e 0xeb46468203041e 0x16c2674035875e 0x1ec01c89f6875f))) (q (q (w 0x16c34883ae8073 0xe242058aaa875f 0x12160bc883e88d3 0x121402d81791771) (w 0x4cc57a8230890b 0x1a9415c82850626 0xe0423b86e50cfe 0x2b1c61e857f0aa2)) (q (w 0xb3c10282131896 0x9c19b827906ba 0x1cac06383ad02f2 0x5e401a805b0042) (w 0x8c60c28485075e 0x17b403d822f1a2d 0x1d8a0a5c14b172a 0x233201cc14b0072)))) (q (q (q (w 0xe601c8771074a 0x1d2c5c5807b124d 0x16ac01c407b8f12 0xebc1a383ac8073) (w 0x52c02d83b28297 0x80c1078c4a8297 0xeb42938033190a 0x1ec2d280388407)) (q (w 0x14ec010820301e2 0xd43958185075e 0x121401381791a3a 0x52c0d9815b00b6) (w 0x8c40d984590462 0x5e451b4039806a 0xd619b8039006a 0xd601a805b0001))) (q (q (w 0x3c201cc5390e71 0x120c0be405b8bd6 0x332464c841e80f7 0x1a02054c3430152) (w 0x22ac1e48cb905ba 0x84c098414b8442 0x1b7420c8ad48407 0x40438086f70cfe)) (q (w 0x96c01886e6845f 0x227427588588463 0x2b5213cc5ab115a 0x40403a868d00ba) (w 0xbb 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,1990871),(2,1135043461780512846),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(9,1040432130579177622),(13,2535548817783202240660741470543901),(16,14362787926),(17,1040456870530326675),(19,1425454),(22,1094495118860345408),(23,102816082485383),(24,127005874454574),(25,127008761127081),(26,139102583791803),(27,616563961856321683957622693966),(28,16443138216),(29,9740205157030922625030),(30,136904835449001),(31,29319845736435318991872026),(32,1121528812326428817),(33,139104933011672),(35,596756015787733446905841197195),(36,1020135437826175645975857856537),(37,57124143269711187126960142),(38,58035302232911941988392974),(40,14362820694),(42,1121528812863299737),(43,139104395952245),(44,239478555724302879372056982676053456799775627191435274),(45,124258908258418),(46,4685796232024100369847218736463903),(47,64986515114354248252702858),(49,96768768655499),(50,623988277804297944960393756820),(51,4685689757393953241241532473016346),(52,1026921332099858582),(53,1139543212044009646),(54,105563317608481),(57,1121528813870317752),(61,3914940843157395123115444261830678),(63,9664061455),(64,132504909906065),(66,113643491624268673533354039),(69,1582191371073917348503010435743750),(73,6899906540717217112215),(74,8929066404873044705419),(75,1094501718346637516),(79,1116992768381034553),(80,1966127),(81,1121528810715816081),(82,1116998272919207993),(83,119859250315291),(84,4888622805151429704820831907184778),(86,16107503728),(88,990912328639144075),(89,824254950485975175),(90,792726998207422479),(94,1040428282691068039),(95,708186330525489717430808944659),(98,846853145309220565352855535686),(99,117659959230487),(100,2028471242300489109506482273075206),(101,1121523313090437255),(102,131951059804241),(103,842269347316768798),(104,1990686),(107,8892371100398601560239),(109,614091105974070521880817033358),(110,1139543212178555098),(112,6899875013319594303622),(113,26297162157928485549760526),(114,9187564043226314358984),(118,121506505072786),(120,1982578),(123,12618009843414642122777),(130,564565645203929936007949082760),(135,64684246315537051739750414),(136,8486322025807343861928),(139,1121523314097250473),(142,83567246057496),(143,9187505475537685840047),(144,100617193595030),(145,1396214294466838550),(146,136905372475561),(147,10551893420373096783894),(154,100611824025647),(155,1115169304938632429110081844723050369817632774),(157,29319845736435318991872029),(158,9866182799),(160,86441406191725022686732313),(164,26296202859679909463449626),(165,136351992635512),(167,8855279414832968810608),(168,26125345419253054536899987026500122338348176130054),(171,986391134678147211),(172,8597218666330316988586),(175,131953945608225),(177,1049434931854647462),(178,990912328102002771),(179,15302221992),(181,10551893412126692392977),(183,7870367244415686452791706793541649),(185,121508719665298),(186,37887237359087562859652910133361606792),(188,1581239),(193,131951596527640),(195,10551929455767118389273),(196,10470162465),(197,8892371099301103132841),(199,73451135912689123314049238),(205,8929061901823307538601),(206,14362001441),(207,11806208973588706598929),(209,1080949679992610849),(210,10201727009),(211,96720965439677298989531168),(218,136352327729185),(219,105563586043937),(220,121509793718447),(221,85772107784222),(222,118209782292633),(223,11843327642267988451354),(224,91819019944070),(225,94018043199622),(226,279803768576604364068803043350),(227,124804368777350),(229,14631108698),(230,92918531571846),(231,1121528812057993369),(232,10551803340134145040398),(234,100059920646177),(235,528139004677211781937263213393462801203217),(239,16617236399593237087901235419493253126),(245,1040455771018903687),(246,1116998272918429726),(247,1085494518152028329),(248,1035927981128999046),(250,96768768565387),(251,127006881923186),(252,92368641056783),(253,1139547061072363632),(254,284752808613717738307371589654),(255,824254950418882710),(256,282270278373146871828672757766),(257,70427898747188300177637512),(262,1080966727188471920),(264,133606166192275),(266,9150666030035837517881),(267,1085473625417654417),(269,8929206019210272383121),(270,96718677800160054364004384),(271,106114617507985),(274,1121499123901980838),(275,309514329630111447007919161370),(276,1139543212178243760),(278,12886179873),(279,106690950599804599530684447),(280,12886401088),(281,37783211944481459865616416),(283,1080943079768596510),(284,8523413681683813367961),(285,85771571437601),(288,1135043460841406578),(289,117269494288334069109948482),(290,1094477526070411414),(291,3579078226246335963158),(292,9298023807094151676058),(299,96218610016391),(300,9335174024610325127337),(301,105565397712943),(302,129757070311563),(303,16107405340),(305,34155069282441684479819793),(307,113643639274792352479641625),(316,76170370253843043344187423),(317,16107307089),(318,1017933926738837618),(320,1059731987518848873676346228762),(321,10551974491763392094230),(325,1035911484024758359),(326,27808651527886044909617183),(327,11289920815357093109778),(328,117660294799507),(330,1094498968963309715),(331,8560036900521772703815),(332,1080965627676663920),(333,133053390700723),(334,133053122240658),(335,284752505349182113926925770781),(336,85772108308513),(337,132505983983792),(338,710606902247952746125117874198),(340,1966254),(341,12654858277971051143182),(342,8855419042361449373723),(343,132503030800430),(345,75264192600710591129444521),(346,1040432681274704047),(351,75264155684704996470218931),(352,75264524642103368145567896),(353,2535585955985303143781221217329166),(354,828762947891413043),(356,1121496924475826326),(358,8080525187430506422427),(361,1080944184179867727),(365,11806208973589042167833),(366,1085494515534741673),(367,16107651130),(369,106390084357094681826557981),(370,12987052816778924843040),(371,1085495067505189009),(375,136128400686889749762659555718424179056646),(376,3579082724898160984081),(377,14631108746),(380,79171347398689),(384,1414234198319259698),(386,86443509197128211359801366),(389,1884207),(390,15906201768),(391,1121528813870055600),(394,284752808613717738307371589657),(395,92365486563353),(402,869298093987963033),(404,9335169527061702992077),(405,1040434330005020807),(406,9335174030110702010446),(407,616563962704912443743230885952),(408,27506087995559712257204238),(409,125356070994062),(410,864776895597092923),(414,8855274888140710928435),(419,1139543212379611305),(420,4464548965583463874585),(421,12886147105),(425,36574286124867380379582496),(426,869290946692620441),(427,8412584596255232295073),(428,1135026959375114318),(431,11843354684208932642848),(432,1085492866535792815),(434,824242854582894678),(439,309519768837001462063827255318),(440,14794739153262386675778),(441,1139547611097399374),(446,96721149956649937485103136),(449,14564114486),(450,127006882013353),(451,986399930166952070),(453,8892393620045468917930),(454,136354877866063),(455,2398346975798534291481),(456,72846525437937515333279914),(459,1085468677548400809),(460,96218407903247),(462,1425438),(463,1116976276981882958),(467,1121496924341788841),(469,9187347829757303726104),(472,1786024),(474,1116998272918601785),(475,139104395796656),(476,12618117929806504124441),(477,74962256293718162515812518),(478,1134986279256711183),(479,75264192524140601371189414),(480,85772107784223),(481,15839559848),(483,1080981568514555993),(484,16644882552),(489,869297543762387097),(490,6040502350),(491,819718359335002163),(492,15168258216),(493,16309420259),(494,1072112597870639041122626953241),(495,138554573078698),(496,13624279181),(497,129757540212911),(498,1121528813870227632),(499,5801155429879026014521381324292113),(500,10551947467966604615705),(507,8892357570358467223712),(514,1026921332099719318),(518,1017933375103951017),(522,16980484143),(523,72845344589573134576918664),(525,8523418179786486702250),(526,8117553796212875288733),(527,139104395853993),(528,14295900304),(530,8412584589108406648985),(534,9150404794861318774800),(535,871585959133831136440144814112),(536,15436283928),(537,132505849667754),(538,12470512453668838203410),(539,102816082632846),(542,1121530463943147702),(543,1035927976699158551),(544,16979730479),(545,2398324455051618361358),(546,15302197415),(547,1022573837773095336522956595222),(549,8892357564860372213930),(552,8965959889170763694214),(553,117570471175457090184601610),(554,86445058993886516537311264),(555,1040434330072375465),(557,1121529913381945546),(559,35063091916325800731099158),(560,1121528812326477993),(561,9298275991627162722397),(563,97318524297246),(564,255044967790932804960025493521),(565,9187523510829668024489),(566,1134992874514653262),(568,12986944725439192760335),(572,1040455770481967273),(573,1139513521874526365),(574,37783211921949166198521888),(575,12886081569),(579,9335169500118231785624),(580,11806758476516061282336),(581,9187518983037966016681),(582,12618117935304398225478),(583,8929061901823173140615),(586,8929264565456276480169),(587,106389051186294267465375761),(590,102816283836462),(591,819734300642762767),(595,849264650346164774728439889952),(596,15975722637174419947552),(598,12987016787981637378080),(599,1139531116006826159),(605,1139543212044017839),(607,10552181672741024563231),(609,126454038577185),(610,5608458770086332391440),(612,1116971880478400527),(613,756683908745273375),(614,15168282794),(625,1121502421430018193),(630,1121528813870416040),(631,86441553675610017862246425),(632,309521584070576445756839034909),(633,132506319544525),(634,1026926830463344782),(635,36572035410387666330664985),(637,103367622153040725921095702),(640,53497365864910495131287566),(643,1085463728604979342),(644,12987016787981636993041),(650,29319808829428677921341469),(651,9297861653862831333457),(658,8855401009271242760281),(660,16242229475),(661,9298276039463033012434),(662,8929246551057766998185),(670,2398328957001978265617),(673,1121528813937164464),(677,134156727935186),(684,4612122915974116999197),(686,4464580488031405129753),(687,124256626532491),(688,1010270902270517682980363075634),(695,8855301932278463569979),(699,986394433817034909),(701,9150666051479267508390),(709,102265051004955),(712,1134992876326101023),(718,76473745654662473696542925),(726,1819515828954578990),(728,1080949679992348697),(730,188030850195478),(731,36574175444400737622622240),(732,1139547611231740086),(734,188022327369750),(735,1040456873416507560),(736,842273747645841542),(738,1085492868750647441),(748,1117010367815032890),(752,1966310),(760,13872496542212319518776),(762,1094501717406695558),(763,1135039062660833455),(764,1884256),(765,13724918087124272185396),(766,106115288473654),(771,131947905556497),(772,16913318012),(782,708171223601909577270332014624),(785,1135024762164027481),(790,13909241392326823297038),(798,14351864145614343323654),(799,8486484127351483146333),(803,15089733908562725388294),(805,3449143),(806,3514655),(807,3547451),(808,11437499272096421175318),(809,3285257),(810,11584825526706189361181),(811,12483625018),(813,16108011550),(819,3514649),(820,3547417),(821,136353804517465),(822,1117024663345430617),(824,3416349),(825,869290946692645017),(826,3383583),(830,9335147008512400974026),(831,3547423),(834,1080925489730166817),(835,55616380669045303061651592),(836,124259512213643),(837,1139547611231617208),(838,1040455773099180175),(839,842273747377537171),(840,1425487),(842,2271877479334687806636249575604240),(843,3186995),(844,55616823408919120069157009),(845,12885540897),(846,1035933474257379361),(848,7084207325725359611937),(850,3547447),(851,3383611),(852,3416379),(856,80273610948675),(861,3547457),(864,1966309),(865,15436824666),(866,139104395854000),(867,14942313105852063088706),(868,15052993570294320398402),(870,6899906538516784431238),(871,80273610948638),(872,15436562490),(873,3383631),(874,2744607),(875,3187027),(878,3383639),(881,3514711),(883,15436611648),(884,1085473625686147217),(887,3514715),(889,931039717331005828323848421448),(894,3514721),(898,1085468127255675049),(900,126456722890785),(901,864783493941698591),(904,8929066404872709161106),(908,3579064710499651502097),(909,1121502421899804825),(910,475421870977296535680889659425),(911,3416435),(917,136353804386393),(919,1085485169820164182),(920,1044962122311000233),(921,981890278393331745),(924,15302287528),(925,11806208973589243494429),(927,12215189558),(929,132506990485703),(932,86441775126610894857117713),(938,16107913306),(948,1121528811319795872),(956,11275534360),(957,76473745663678469782593736),(966,1376334),(984,1135013219238289532),(990,138554572243023),(999,1022423230030520473),(1010,1085494517279613073),(1017,80273610948686),(1023,80273610948704),(1036,16912810108),(1037,124259445063818),(1038,139104395927753),(1043,11806479192865622130720),(1047,1139547061341593814),(1095,106394769933687039560712224),(1155,1884273),(1157,16108011694),(1158,2629919),(1160,1117024659184681049),(1161,10551947470165694996502),(1163,1292568830941724704),(1165,3449209),(1168,1139543209292456105),(1169,133606233923782),(1173,36574286124865180886564896),(1182,1121530462130856089),(1184,102816082608270),(1186,963853889651286094),(1187,8855419025868775497821),(1189,106115557187614),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,9664208929),(1193,1094477525801844870),(1194,11437526296992653131814),(1197,10551974489564368805902),(1198,2629947),(1199,309514328670813196232205615135),(1202,9187564043226314105007),(1205,19647258394216945615552526),(1208,1121530463808848073),(1209,963850593868234838),(1212,279803768724115271212572344337),(1218,3383643),(1219,29319845736440270149648410),(1220,2842939),(1221,2580767),(1222,1134987379708313724),(1225,1040432131049119914),(1227,3383607),(1233,3449175),(1234,2810143),(1235,26599578080260235488083990),(1236,1080966175620202523),(1238,963870386218524806),(1239,819735405792378934),(1241,1040432131183337622),(1243,1117010367546597430),(1244,2892119),(1245,3416445),(1246,1116998272918749241),(1247,869297544836096124),(1249,14315123807345938333762),(1253,1966110),(1256,136903694680231),(1260,102816149790886),(1263,2580791),(1268,9298280537558256320614),(1272,626470506366937860168507170961),(1273,100059182276633),(1275,26599578080260235488075790),(1277,1040432130981970062),(1278,1884190),(1281,12886327360),(1282,19647110820264355939139598),(1284,16712015902),(1286,15436791894),(1289,842269899086766219),(1292,1035930179346415643),(1295,132505715417264),(1302,36574286124867380446691360),(1303,93696068076206599713513494),(1304,3121463),(1310,13872496542762679066649),(1311,1135043453391888414),(1314,19647258443765338347929626),(1315,1085473625417687185),(1316,15167873163),(1317,1085497266260017296),(1318,15167774859),(1321,96216797241383),(1323,102816149790862),(1327,8929061902373466005673),(1328,11585073225236054728730),(1332,102816753770665),(1333,1139543212379734217),(1334,1134973634403524686),(1335,1693481561116835896),(1339,13872496542762007986201),(1341,133605831123122),(1343,9298280542513307254996),(1345,1094477526070542490),(1347,1139543212178481356),(1356,10551929440923711389721),(1357,1094498968359362743),(1359,1292566082363932698),(1360,16926990841650492131688462),(1362,123616834470152191827386402),(1363,1085497268139204777),(1364,1121528813870252208),(1365,29319698144468883111936022),(1370,1292586425275514912),(1371,29319698112917294823981070),(1373,10551803340134145040406),(1376,11806479192865622065184),(1378,102815746965565),(1379,1089974476467519658),(1380,16926990841650492131721238),(1381,11806461196059701379097),(1382,26599578134303431016497166),(1383,29319698112917294823981078),(1384,26599578080272879938953242),(1385,1094495118525128843),(1386,10551929453568162258958),(1387,1085494518957400233),(1389,12987052816778052313120),(1393,1441249191900184608),(1395,11806461178467179749408),(1397,1825580289944514897476308764278790),(1401,128104850071694),(1402,10551929453568162258970),(1405,869295894964674705),(1406,1026942225773822109),(1416,1094502268303753416),(1418,1121530463808970968),(1419,10551893412126692425745),(1424,12765561280205473407007),(1425,3579060207452397232153),(1426,36574286156395326617550880),(1429,8080516174183870578843),(1430,11437373169657520209951),(1431,1139544312226996437),(1434,37782916796570231252451357),(1445,596758433233301074223644999712),(1447,1040437628540108969),(1454,1121529913046376658),(1455,1121521666105204940),(1463,1121521666105114777),(1464,710650428004830577800832614425),(1466,103366643630131),(1469,1085497268072095913),(1470,1094477525197996179),(1472,16107618358),(1473,12987052816778589241376),(1476,1121523315305160857),(1478,12986944727638820380743),(1479,12618090910408166268998),(1480,309521584070535900715876286496),(1483,1085494518957547718),(1486,16926990841650492131713038),(1494,102816284008602),(1498,96768768483467),(1502,123615100291544634567647238),(1508,15436529718),(1513,29319808829436374502596625),(1514,8892272008013733568687),(1515,103366643802266),(1518,12987070831177367224400),(1519,12654903332112488210463),(1520,869294795520090166),(1522,601707171482019217629267410998),(1523,1040428282691272873),(1529,571996609764109550677930729494),(1530,114912589840528),(1531,98416425255046),(1532,8966135548799832473746),(1534,1134986279256858705),(1535,1040432681274695830),(1536,788210208669253766),(1537,138554573168861),(1538,100059182276625),(1543,11437499272096421175334),(1546,1121528813870399654),(1552,12617969311018801094687),(1553,106114214731921),(1554,12987070831177165439005),(1556,131953609793590),(1558,26296202859679909463449614),(1562,125356138160296),(1563,1376286),(1567,12886278208),(1568,824256600088977543),(1570,1116998273120755879),(1571,1040455773099180166),(1573,133606233923750),(1574,101716571013289),(1577,139104396050608),(1578,968374537145409671),(1579,12986944725439192760337),(1582,1017933375103950986),(1583,124258371461295),(1585,127008962789590),(1588,1040455770549117063),(1591,788210208870621214),(1596,132503030849566),(1599,702640713217220636),(1603,1121528814205984944),(1605,139104932995265),(1607,139104597450940),(1608,139104597450813),(1618,120409946644614),(1619,16175112368),(1620,1135033558256771143),(1624,136125575894832257351907518491613175422997),(1625,96768767647783),(1630,103366643810479),(1631,8117553797862142460051),(1634,1085495068780265643),(1636,1859752),(1640,1135044011537268920),(1654,117659623874646),(1659,9298280542513239957673),(1661,1040432681274720431),(1664,1040437629345456297),(1665,124806986326186),(1666,136904432885943),(1674,132504104591528),(1676,132504104534062),(1679,1376352),(1682,963872585039691799),(1685,15436415078),(1692,11806208974138932191257),(1694,786479),(1697,120402966142999),(1702,1099011913835569335),(1716,837770698042949747),(1718,1139543212379472041),(1727,1121529913381609641),(1732,8744801653057215881385),(1734,1693488165703065656),(1741,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa189c461004d 0xa840d284e3062e 0xc5e139871a8543 0xcde137870b08cd) (w 0xc421a1c26f0665 0x238418c8cbd06c2 0x11fc1a743a58442 0xeae1a2825504ee)) (q (w 0xa14425843f0579 0x14345d6868f141a 0x74c1e581c1059a 0x295c125802b149a) (w 0x317c26683ab197a 0x88435186b90a52 0x16ac01385e1074a 0xb3422843ab8b4e))) (q (q (w 0x317c2668a4d0796 0x92c52b802b197a 0x4bc3c743ad8442 0x110c08982a302e6) (w 0x212c28680b1040e 0x114414285e3186a 0xb345d68b7d1506 0x1d465e88e10bc2)) (q (w 0x340c1258a570056 0x9c2d38221075a 0x150c1e441738b56 0xa14425815912aa) (w 0x74c2f08bad1506 0x8841d68d030496 0x5662d580270b4e 0x56407081f50151)))) (q (q (q (w 0x32f41a285e102e6 0x8841258a570056 0x1a8c2d58027075a 0x6543b540a98756) (w 0x2a412a8277069e 0x17842d58027074a 0x2aaa054c6b90b4e 0xa940c083f907e6)) (q (w 0x56607a849b01c3 0x34ac0b9c2e9072d 0x17e40ac878f0bc2 0x16ac01385a7141a) (w 0x141ac8a2c832b 0xb364ef830683eb 0x28b21a2c5ed191d 0x3c21cbc00508da))) (q (q (w 0x17a407843a58bce 0xeb629380f08757 0x3c21d7c95301e1 0x174414e43b38bc6) (w 0x10662ff80f0853b 0x3c221cc43901e1 0x174414d42938526 0x11662e885288537)) (q (w 0x3c2230c5d114fd 0x14ac07844679536 0x121649180f08907 0x3c225cca7b01e1) (w 0x19f407844cd965e 0x10f621e80f0899f 0x3c204ac5d10129 0x2c4407844db97ca))))) (q (q (q (q (w 0x13e62e88cf689d7 0x3c227fcd4d01e1 0x1dec078450397f2 0x142e34580f08a0b) (w 0x3c2289c5b901e1 0x34407845199afe 0x14862e88ac681a3 0x14b2293c54b01e1)) (q (w 0x174424a45298ba2 0x14ae2e88a5e892b 0xca214ac29501e1 0x174400243298ba2) (w 0x14b654180f0800b 0x86a0cdc5d10335 0x312c078421b8ba2 0x14c62e88cd08a5f))) (q (q (w 0x1c42122c24501e1 0x2d7407845398ba2 0x116e22d80f08a83 0x3c2001c00301e1) (w 0x25c07842118422 0xb601680f0812f 0x3c2247c5d1091d 0x114407840438086)) (q (w 0x151656980f088a3 0x3c22a5c5f501e1 0xf6c078418f831e 0x7d62e881f481e3) (w 0x1d6a1cbc5d1072d 0x14d42a743db885a 0x219a216c7391992 0x9d4187454d8ade)))) (q (q (q (w 0x88429c84508a9f 0x1556137800c8aa3 0x2e3a2adc91b04cd 0x78c2a945699372) (w 0x126c55a41e38726 0x27cc3be41418282 0x1f0c0c688448727 0x30143ab456d8f42)) (q (w 0x7545f0883a8adf 0x7560ea883a8aeb 0x2de0c28575016d 0x6140b8835b03a9) (w 0xe0c09841718ada 0x2ac0c2817106b7 0x2ac2ba80ae8157 0x2e0205bc185016e))) (q (q (w 0x21242b680eb0b8a 0x34c01489ae8af3 0x15e40ba812900c2 0x15b40c288490156) (w 0x6141ad4061816e 0x6140b880b88157 0x1862ba80ab00c2 0x18603085fd03a9)) (q (w 0x15bc03080450e7d 0xeb42fb40618726 0x2de09981648157 0x173a05cc743172d) (w 0x65c00841298ae6 0x19cc61b40118ffe 0x5c62d3884a82cb 0x305403982050e7d)))))) (q (q (q (q (q (w 0x3144d2817e82eb 0x2ef432386d70106 0x3ec07f86c91386 0xdfc5358852818b) (w 0xff4062844909ca 0xb9456d851f07a2 0x18441e87e3108e 0xc01084bd1092)) (q (w 0xdfa062c3ad09e6 0x13cc2cb84cd0172 0xdd427540b9875a 0x2e430784830aae) (w 0x11cc21185270bda 0x1bdc37d86dd1236 0x5d442889b7018a 0x8442483ad031e))) (q (q (w 0x168c42681710006 0x20744b840c59072 0x5d62cb85050832 0x149a062c0c51089) (w 0xdfc21c84b90072 0x82461484f30aca 0x212c1d681f7090a 0x212406283810712)) (q (w 0xf92062c0030042 0x2bcc19941d584ee 0x8261cb88aa83ef 0x1dcc5fe81a10a39) (w 0x2e345c741a191ba 0x1bb44c289a30dee 0xfd42b48bdc86b7 0x10ac1ad84c107da)))) (q (q (q (w 0xe4e1748c3486b7 0x23fa1adc4df06b5 0xff45fe89e905ce 0xe5e1118c0085cf) (w 0xdfa1f6c53318c5 0x227a1fac4b707ca 0x96c0184419928a 0x10ae262876484b7)) (q (w 0x9ea21cc3ed1869 0xfd2224c3fd1552 0x120e50f8aa90842 0x16fa25bc27109d9) (w 0xfb61f682eb1a0a 0x228a1afc35f15cd 0x2f5465344b98d22 0x14d41bd83770b92))) (q (q (w 0xdde36084b90a6e 0x11d21bdc6231209 0x4436744b997be 0x29844c484c68023) (w 0xddc00644c1828e 0x13161bb8c34801b 0x3a1bfc37706fd 0xddc004400f86ee)) (q (w 0x131e1bb8b5e8013 0x2bf2275c377150d 0xddc5b7452786ee 0x14d61bb87388a67) (w 0x27c2282c3770a09 0xddc1e1453786ee 0x59e1bb81668787 0x11a120c3770481))))) (q (q (q (q (w 0xddc199404786ee 0x15961bb85c48667 0x47a034c37700d1 0xddc011411f86ee) (w 0xfde1bb83f68047 0x1112196c3770659 0xddc225444586ee 0x10161bb84048897)) (q (w 0x3721b0c37706c1 0xddc04b40dd86ee 0x10961bb8424812f 0xd5a276c37709d9) (w 0xddc06d435786ee 0x13d61bb84f481b7 0x8a21a1c3770685 0xddc06b422986ee))) (q (q (w 0x63e1bb818e81af 0x4122aac3770aa9 0xddc05c410586ee 0x5d61bb81748173) (w 0xe4a0fbc37703ed 0xddc1fa439386ee 0x120e1bb848287eb 0xeaa1bbc377096d)) (q (w 0xbbc08d43ab8bda 0x592177c3d10232 0x9d44e543d1835a 0x15a60678950896f) (w 0x21bc3c182750849 0x15b60c281990326 0xd5613a83550989 0x102c3a486d507f5)))) (q (q (q (w 0x15be1b4836700fa 0x2a9c5f3857f0065 0x1d7452384c50ace 0x9d41aa87830ade) (w 0x33143984033910e 0x13142b9c56717ce 0x221c2b7875d04ee 0x165c13883c28adf)) (q (w 0x1b4c1fd45758452 0x1d74359807d0816 0xd9c12a8277069e 0x143444443fb86d2) (w 0xd9c19880e31116 0x5da198c36b06d2 0x89a0bbc527029a 0x5dc4454227828e))) (q (q (w 0x1f94358822701d2 0x86411181e90356 0x1f405a82510eba 0xc841fd833100ea) (w 0x21bc2b6888706d2 0x22642b787830066 0x137c44540338aea 0x4cc0a9875d05e2)) (q (w 0x215c65e8bd704ee 0x221c2ba88990066 0x88416e83b08067 0x6ac26088568357) (w 0xda425e850f0006 0x2234019831906d6 0x6ae03a83328067 0x143444481ef01c6))))))) (q (q (q (q (q (q (w 0xd9c2b680331116 0x215a019c88d06d6 0x19fc13b8abb14ae 0x1d403e86e50eba) (w 0xd9c08080e30b7a 0x138409d40e386d6 0x38c444850d1116 0x221c01987a7031a)) (q (w 0x16ac4104033911a 0x215a019c8870066 0x153a071c489104e 0x8a2113c275023e) (w 0xd4457382550632 0x16ac44342dd85ae 0x1f221b4c8210663 0x169c44340338066))) (q (q (w 0xce01983fb9122 0x95413a835110dd 0x18541fe85570b9e 0x1aec37b872d0a3e) (w 0x126423986e50dba 0x2242260c36b06ce 0xd9c246454f8b4e 0x168c449448d86d6)) (q (w 0x15ea019c8870066 0x8842898479088a 0x221a055c3ad0156 0x2592289c8930b46) (w 0xda4443854f075a 0x153e2898033107a 0x130416780d707f5 0xc44481990a26)))) (q (q (q (w 0x5e4437888d0f92 0x35e1b48033107a 0x35e06b854f112d 0x224a1b4c27104a1) (w 0x2ffc03988210b4a 0x126c44b878305da 0x11cc24680ef0922 0xdac1b388890b6a)) (q (w 0x19521b3c033107a 0x159c29a4473863e 0x5ac3ae448d87f6 0x2ffc15a80ef04ee) (w 0x5e443787c90332 0xfec4468033107a 0xd8462988988983 0x123426082cf01c6))) (q (q (w 0x1f240cc85a31126 0xcc41e817910de 0x221c1988821111a 0x176c39286bb0cfe) (w 0x35c1b5836d050a 0xd441cc818081af 0x2812071c6bb0cfe 0x27ec1b0c25500ea)) (q (w 0x434358822300c6 0x38c372836718aa 0x26cc67d80ef059e 0x21bc3e4819901ae) (w 0x20f40f3888d02f2 0xfec19888210066 0x1b340aa81c08067 0x21da06bc1e50d12))))) (q (q (q (q (w 0x5fa086c8dd006a 0x2d2041c083028a 0xda20e0c0750686 0x15942e641e583ba) (w 0x15ac17585308663 0xda6001850e86cf 0xdae0be890d0699 0x219a1b6c91702fd)) (q (w 0x24c5624399841a 0x1acc16382cb069e 0x5fc1b68675059e 0x2504125807504aa) (w 0x79c11a80310442 0x165c6b683c28127 0xb2e21b8332858f 0x9d43b481670221))) (q (q (w 0xa821fdc179044e 0x300221bc1850e36 0x138c5da80bd001e 0x6044d4876d00ea) (w 0x12362d1817d02d6 0x74c1ae83010495 0x192c32882bd059e 0x123433b86790d52)) (q (w 0x168c426828705fe 0x251c01f430182f2 0x1c6c15688c9035a 0x3cc02887910a1a) (w 0x5e42d1884d0202 0x74c091805a8983 0x31a41ec854b09a2 0xda428c80030c96)))) (q (q (q (w 0x1234180867901e2 0x235c42684370982 0x178417f81790b46 0x14643c640039396) (w 0x13e43c641238bc2 0x162c08f835d0676 0xc41f812300f6 0xe17f81790bc2)) (q (w 0x14ba091ca9f02f9 0xeb423543018ad6 0x7841df8552886f 0x17820f0c56b05d6) (w 0x1782157c30b055e 0x187a189c30b0626 0x29a411089d102c6 0xe04579855282c7))) (q (q (w 0x1b7456a847700ea 0x77438086f70cfe 0x6a44bc43bf8202 0x14bc6c683a48353) (w 0xaec14281d3075a 0xe96325891b0572 0x341ef82770121 0xccc6648009098a)) (q (w 0x10e02181630442 0x10f4268803900b5 0x22da01cc3ad08b6 0x6c3da41638516) (w 0x23e446f88070faa 0x347a145c03311aa 0x227c2d188d703de 0xf7e28685f90002)))))) (q (q (q (q (q (w 0x23dc50c8499156d 0x66c1c9443d8b4e 0x1db21c9c0010a56 0x116e2d189a90e32) (w 0x272c22d85a30cd9 0xc419a816e88b7 0x1aec31e883f02f2 0x1e403b810101f6)) (q (w 0x142455b8acf0e02 0x1d7c45588a70932 0x22843f888590b16 0x1444e585e108b6) (w 0x411a81890a1a 0x1de019827b07be 0x14340fd81ef0785 0xbc4231843d0b5e))) (q (q (w 0x1dc426481390816 0x14443587db0f76 0xf7c00081890a1a 0x67c3e3416f80ee) (w 0x2c920fdc25504ea 0x292c2ab8329147e 0x2cd43ee42f18b96 0x7ec178858f0b2e)) (q (w 0x1f143cc874f01a2 0x1c0435d80770002 0x14424c81890a3e 0x26ca194c3df0a1a) (w 0x79c00983c3885a 0x79c1e140138f42 0x4c0e8883903de 0x1f40b5843d01de)))) (q (q (q (w 0x4e000850d00a2 0xc4077831f00cd 0x1d5c14181390063 0x4c3ac874d0ed6) (w 0x19fc2d38329045e 0x8d40c4851f0e02 0xf7c24c80770002 0x4e286805102de)) (q (w 0x2b444d380310ead 0x8d42d383ef0ed6 0x102c3ac874f0272 0x1264009803198fe) (w 0x624286805102de 0xb92009c3df0002 0x193437e81d1026e 0x5e443883350502))) (q (q (w 0x40407f80fb107e 0x2284286805101de 0x1ea442c87cb0fe2 0x1e32033c0330b16) (w 0x1bdc07dc42f083e 0x104c033817d0cea 0x1f2c03b818907fa 0x4c455875f0b16)) (q (w 0x19e286805107be 0x5e443883350501 0x1bf40778101107e 0x1264033851f159e) (w 0x1f2c42c858b1156 0x62428680510026 0x11cc438401387be 0x20fc1648179050a))))) (q (q (q (q (w 0x193c1418af501de 0xdcc23640678cfe 0x1de28f851d0922 0xa9c49e83d70bf5) (w 0xc8c314801b0bda 0xdcc36381a10e4e 0x183424884930a22 0x104c20787f11142)) (q (w 0x14ca00dc0330ebe 0x22b426c83730b3a 0xff400d8c250a36 0x1e3200dc7a900ee) (w 0x147c48384911712 0x1d1c00d827b114e 0x1ea42c580670e02 0x143402887cb10b2))) (q (q (w 0x6e00983df0312 0x168c033cb890159 0x9ec28f84910bc2 0xddc26240778312) (w 0x4de02a860901ff 0x402a80ff1a55 0x1244018851e82df 0x143402885a702de)) (q (w 0x4c1ef80010312 0x4c00d80770036 0xa14239403187be 0x127c0bc82c90eb6) (w 0xa0c0e88af501de 0x1d643a7874d0272 0x5be1768bfe80ef 0x169c07788391432)))) (q (q (q (w 0x2c5c0b58ad503a2 0x108423041a180fa 0x7ec62984831552 0x14344e58a0901a2) (w 0x6843e289fd0002 0x1dc35d801b0002 0xc4380867f0c9e 0x1440c483df0026)) (q (w 0x5bc3d041a18a1a 0x2b542d38a1901de 0x1e6403e8b1702d6 0x19fc32780770342) (w 0x4c00d80310e02 0x1434028800107be 0xf9c3cc40138312 0x5ac0e88d248037))) (q (q (w 0xb3c160403180fa 0x67c39d823704aa 0x272c1fd802680ef 0x187403b87c70b56) (w 0x147c38086bb0b4e 0x1f143bb840b0936 0x115400d80310fa2 0x6cc0c4850d00a2)) (q (w 0x126c28f40778026 0x1f2c24b877682df 0x89c46b41a18fa2 0x6ce2d585a3004e) (w 0x9a416782c111ad 0x21dc026837d04aa 0x169c0b788d50366 0x582026c05100fa)))))))) (q (q (q (q (q (q (q (w 0x26c13082651962 0x19c418f819f05b6 0xcc33a86b30cee 0x21dc0d985f88137) (w 0x234442f81390136 0x102c20384010ffa 0x19d437b86b3009a 0x7bc1f682f6809b)) (q (w 0x9c2928073044e 0x16ac2d1849102c6 0x1e2c205851f0b4e 0x19d437b81a1009a) (w 0x1440c4801300ee 0x322c438404d8a1a 0x103c20988ad0136 0x162c0b780cd184a))) (q (q (w 0x1e1445087f110b2 0x144026889f128a 0x1bdc00981890a1a 0x1dd2026c0770cea) (w 0x1343d78c7f02de 0x14403b86750dee 0x13600981890a1a 0x1de43b82e106f9)) (q (w 0xa1414383ab14ed 0x5e442284f705b2 0x18b4359842300ee 0x1f409c8675159a) (w 0x217c3d7830511b6 0x134395816f113e 0x62400981a101ea 0x269a03bc50d00a2)))) (q (q (q (w 0x217c3d7813907de 0x26e02880f5113e 0x9ec04d840b01f5 0x1440d0807707fa) (w 0x4c026872b0312 0x7ec17840778a1a 0x16ac06880270b2e 0x1f743e8840b0fb6)) (q (w 0x1f4406884f11396 0x6c01887c50fb6 0x1c0435d867f08aa 0x134395818900a2) (w 0x1e1200dc50d0026 0x6c03b878b18ae 0x624286804d0e56 0x15c379401b8026))) (q (q (w 0x1024028877109f6 0x1122018cacf0806 0x1d6c3b5831f15c6 0x1c340188c8b0b4e) (w 0x136428b84e70d8e 0x268c35986f70a36 0x9ec20183ff1236 0x61c56786790cea)) (q (w 0x1d9c3a6813901ea 0x10ac3a587590e9e 0x4c00d87650ebe 0xcc28680510312) (w 0x268c1f780f68037 0x8bc4e540318cf2 0x6c418b404d8a3e 0x3174524809480af))))) (q (q (q (q (w 0x11642d5802700ef 0x130c1aa869c8137 0xa2c3ea8147007e 0xa1c06e860909be) (w 0x178404d802710ca 0x231c22c884b0b56 0x9f414a89728137 0xb2a066c3af09b6)) (q (w 0xbca07dcad500ea 0x14340a7821b012a 0x21fa04ac20d0656 0x63446b413984e6) (w 0x9a0a7c7b70fae 0x15341c741619366 0x9cc00d418790fe 0x16c4079818700f6))) (q (q (w 0x4a0c3c8670fae 0x308c056418980ae 0x4cc0c387910036 0x22e20c3c155029a) (w 0x1aac3268af50a1a 0x61c43f81a308e6 0x5343db87d70266 0x21340aa8867050e)) (q (w 0x178406c80d31366 0x36610885e081a7 0x34c01385ab114d 0x77405640d381b2) (w 0x3c462380a1004e 0x229c00385a711e6 0x340405640d98a1a 0x406c84590536)))) (q (q (q (w 0x143401a85f681e3 0x1e44078829b0002 0xac406c821505b2 0x77466440f191fa) (w 0x2fcc2a980a1004e 0x185447983810aae 0x1b8c39684fb08ee 0x3c459686a3132e)) (q (w 0x229c14288fd0cda 0x22e43eb810111ae 0xfc40b740f18a1a 0x1e44150895b01ee) (w 0x1bf4371864d0fae 0x15844af886682ab 0x7240f8853b0596 0x864349826b03e6))) (q (q (w 0x2d431e864704a2 0x13c03a8087004e 0x5ac1a682550456 0xd440a48c2d024e) (w 0x202c05d80070332 0xac446b88a701b2 0x1c7c351864d0202 0x2cb44cb86b30d3e)) (q (w 0xcc28688b90fae 0x1db40cb816a810f 0x21fc0aa800100ae 0x2cb4351864d010e) (w 0x1f5c08088d7114e 0x21e306850d1172 0x169c479856b0159 0xb3c30d80f1114e)))))) (q (q (q (q (q (w 0x21e14280f1010e 0x66445c81590f21 0x7fc05640b591ae 0x5e443f80b50002) (w 0x229c3eb8087109a 0x1c0058bf70a1a 0xa6424a85e0810f 0x36205dc0d9015a)) (q (w 0x2ee05d80f18536 0xdba0aac5ab0939 0xb540c3c0f30322 0x6b4339800e8323) (w 0x34c5eb82a8833f 0x34c0aa88a68343 0x1f40e0876c81a7 0x175c291805c8347))) (q (q (w 0x19dc2f0871f0596 0x28401381a315aa 0x57c45c87d7114e 0xc242f6850d109a) (w 0x34c14280870b82 0x36400580070342 0x21fc05d80b48017 0x229c07881790a1a)) (q (w 0x58202ec7d70016 0x256a043c5e10142 0x2134026803107e6 0xf1c0c9887f02f2) (w 0x1f5c4538791016a 0x11ca05ac8d71172 0x13205dc2831316 0xa940cc818107e6)))) (q (q (q (w 0xaac23b40d38202 0x134078c3ef07e6 0x40c043404d8202 0x67c43f415f909a) (w 0x22e43eb88a701a6 0x143405a800111ae 0x1244033866c81a7 0x14342f080b501a6)) (q (w 0x21fc0c4866c80cf 0x1edc0a780bb009a 0x229c143810100ce 0x235c45c87d710ce) (w 0x2c28680b50002 0x2d402e815f01b2 0x243456a400b8a1a 0xcc323405d95ce))) (q (q (w 0x34e019837080cf 0x270a06cc0330d8d 0xcc364414f8066 0x586019863c82bf) (w 0x114a0c4c0331779 0xcc575419f8066 0x68e01982008343 0x1620d9c03303bd)) (q (w 0xcc04540598066 0x72601981d68117 0x90a0a8c03302a1 0xcc17741d18066) (w 0x75e342887e8067 0x1cfa0efc2ff00a1 0x5e412d41f182f2 0x6ee1e081ba83f7))))) (q (q (q (q (w 0x56209dc18d0275 0x64c0a041598326 0x1b741f884768283 0x24145b880490302) (w 0x1e5a0c6c3fd01ea 0xbfc02888ad02b2 0xe5a100c179110a 0x27ec0658bff0206)) (q (w 0x214a065c00105da 0x602106c8bf045e 0x32c5ff807501de 0x83430482ed0002) (w 0x22b428f87010cfe 0x124446e87dd0a1a 0x22140ac8797026e 0x168c47f82e7044e))) (q (q (w 0x22b43ee850d117e 0x2212065c53b11ba 0x6643b9879700ae 0x182202bc1970326) (w 0x1f7446e80570196 0x2c8a02bc8ad0d22 0x23fa065c5530702 0x3d40a081c5031a)) (q (w 0x22fc01380010f2e 0x4de46e819906f6 0x32a438081e701c5 0x22140cc8b2302de) (w 0xe620e2c0f502f2 0xb840e28409031a 0x22b445f87970402 0x5e44428199120a)))) (q (q (q (w 0x7162d188ac831b 0x26343b9827700c5 0x3bc081810702d6 0x8360ff88188403) (w 0x18c37b8277111d 0x41c100898d0cea 0x22140cc88ad0206 0x18240f3820d02f2)) (q (w 0x4dc0c681c511fe 0x22b43ee8179110a 0x143402b837b11ba 0x1524071873680c7) (w 0x32942ab8bf3010a 0x9dc3f280bd0b9e 0x4041bd83fd17fa 0x1f740cc850d117e))) (q (q (w 0x18c42982d711ba 0xe92042c057120a 0x24ac37b86fb088e 0xb5c04281078a3e) (w 0xdec48288dd0332 0x18c429810100ae 0x21628688bf0fba 0x22fc4298101020d)) (q (w 0x1ba44df8340820f 0x4de5fe82170362 0x4dc28f83bf0989 0x214c46e83550b22) (w 0x141a09bc275117e 0x1cdc0e9867f097e 0x173c2ab86150aba 0xb6408383fd17fa))))))) (q (q (q (q (q (q (w 0x9d409b87970326 0x1f7445f8085110a 0x15c1bd890511ba 0x21603188530a1a) (w 0x1e5c4ad80310281 0x237401380010112 0x1e5c3d888848063 0x65c0c981990ee6)) (q (w 0x2bea044c8dd0fba 0x1e5c56a83bd04e6 0xb5c16c867f110a 0x12b40838701059e) (w 0xc404288ff0812 0x237445687dd117e 0x143402b837b120a 0x1824044806310a6))) (q (q (w 0x15e16c80328063 0xa24031c161029d 0x184a042c2b90be2 0x1a2044c2d7145e) (w 0xb12017c02f0442 0x1acc1a68303059e 0x5fc33b86750d52 0x4de0df834e820f)) (q (w 0x2fc23b801902a1 0x199c32686e30236 0x5060798b2d0d46 0x46c05f80150341) (w 0x13740d940bf809e 0x146c28f83a3002a 0x199c37e811b0232 0xae4564804f0d46)))) (q (q (q (w 0x13e0798193173a 0x147c00a81450065 0x46c0be895b0a36 0x64c333864d0dfa) (w 0x174c4c3401581e6 0x34c147814509ba 0x197c330869702c2 0x5c060845d01ce)) (q (w 0x64c08d81190752 0x2140d140c1854e 0x51400e84dd0742 0x5f44ad851b0a3e) (w 0x198c33486750e02 0x185415d82a70182 0x5439a86a3147a 0x12940c980f3009e))) (q (q (w 0xe8c04e803a802b 0x22ac16c87848077 0x2d3c6c48b7a809f 0x9d41b182fb0426) (w 0x16ac2d380270f1e 0x173c10982fa810b 0x4e204ec27506c6 0x15cc00740c184ee)) (q (w 0x94463789cb13fa 0x77461b40d384e6 0xd2c0d280d313fa 0x64c1ce8193022a) (w 0x45616987f281a7 0x65c3b685a30ebd 0x16ac17c41399396 0x69409c8355004e))))) (q (q (q (q (w 0x1c7209cc47f0476 0x2ed43504145811e 0x4e42d181d704ee 0x2f434d85ab004e) (w 0x168c01381d704ee 0x4e609c869b0b56 0x53e3ee81991109 0x54617a85330261)) (q (w 0xdd407281171991 0x1be03786a081cb 0x93208bccc907b1 0x78c0a281cd0446) (w 0x1140ee8567020a 0x6dc0368185022e 0x5f623f827706f2 0x1ccc0a68527197d))) (q (q (w 0x126409c869b06b6 0x159c0ce814f0a5e 0xdd40be81dd1ada 0x105c0758151036a) (w 0x11fc13881b7008a 0x4e6384818500da 0x26b406a8bad00c9 0x1a1c23284eb0206)) (q (w 0x314a032c0eb0262 0xcfa098c4eb0406 0xdd4138817713b2 0x53c1e58138829f) (w 0x2340a28065040a 0x105c0758131011e 0x11fc13881b7008a 0x1c22032c18500da)))) (q (q (q (w 0x2ba032c06503ca 0x4ac0a2810900de 0x3ac03284ab020a 0x6dc0368045082e) (w 0x1960c2847f04e2 0x1942b2812906fd 0x1b40db8045082e 0x1160c2827108fe)) (q (w 0x972032c4991569 0xcf4426406d8446 0xa1c02f883e80df 0x2be2868369050a) (w 0x1f2c2d58c79004d 0x131c58a40eb9396 0x15cc61b410587ca 0x27f44e585ab004e))) (q (q (w 0x14c2075c7cb01d6 0x42628683690c42 0xc840a3803f10e1 0xd7465e82df0253) (w 0x4ae05080270632 0x4c603b854913b1 0x7a4111800f0385 0xb0c03a8251049e)) (q (w 0x15ac095813105be 0x28401382b50212 0x3ac2868369061e 0x150c2b883b08213) (w 0x42628681090bc2 0x169c464830f118d 0x1434084889d0b46 0xf9426380728213)))))) (q (q (q (q (q (w 0x1edc23d82ac8257 0x168c09d803f11fe 0xb7c23d87a88263 0x19fc3c284ef07d2) (w 0x12c41c1851b0e02 0x28401380eb0922 0x1e3209cc50d0eaa 0x22b409c861f0ad6)) (q (w 0xad408480eb0262 0x4ac3aa80a1004e 0x3742f0412b8a1a 0x42409584590c12) (w 0x1b0a084c50d06d2 0x11f44af85d3051a 0x1b9c10c86d10642 0x157c08f881b18ba))) (q (q (w 0x178406e80270c12 0x4ae16784590616 0x22b409cc5730d21 0x18942b18c5309da) (w 0x17b428e86f91376 0x321c08283fd0b1e 0x3ac084812b1552 0x110a082c50d06d2)) (q (w 0x20fc4388785015e 0x94416f813100ea 0x2f9c0ee8a690446 0x42409582eb05ea) (w 0x14343aa836901d6 0x4c608280a1004e 0xec20a2c0f31591 0x284013811f0262)))) (q (q (q (w 0x4c62868109020a 0xb7c03a81290585 0xec40ee8a6904a2 0x1d540138131023e) (w 0x42409581050142 0x416075850d06d2 0xc1c03785a3015d 0x1d44a686770d52)) (q (w 0x8641118251074e 0x17841b48be703ba 0x14343aa82df028e 0xec45f3822101d6) (w 0x1032037c50d0bc2 0x18fa057c57308b2 0x4261ac86090b4e 0xec42b8857318a6))) (q (q (w 0x1be082850d00de 0xc2c1ac83e50659 0xd6208fc5ab0142 0x4a63aa84df0f7a) (w 0x41408f806f004d 0x83c159406f8a1a 0x14341d841058416 0x17840508027020a)) (q (w 0x9c41d8410580de 0x1bc095c50d023f 0x12040394131820a 0xc2c1d8820b070a) (w 0x1bc2868131004e 0x15cc68f406f820a 0x235c013837700e7 0x227c2fc85a30b56))))) (q (q (q (q (w 0xb640a2406f80de 0x4c62b983b0820b 0x14342d580270bf2 0x47c44f85a311ae) (w 0x168c2d588d7004e 0xc1a0a2c50d113e 0x127c143895514a6 0x1a9c0bf80750992)) (q (w 0xec20a7c675132e 0x1acc1a8415184da 0x53e43883b5029e 0x21fc10a807d06d9) (w 0x1f60a785a30eda 0x54403e826f0761 0x51c12a806f06d2 0x3ac286812b0eaa))) (q (q (w 0x27ec03a836c80fb 0x9546b48167059e 0x1f40fd81e70336 0x4ac2f08755028e) (w 0xbfc075850d06d2 0x14dc18c8a4480fb 0xdb43d4823f00fe 0x9e41708515082a)) (q (w 0x16ac053830b0142 0xa1c082407f85fe 0x1fc0fd883f020b 0xe7c1ea88ab014e) (w 0x42d5830b0f0a 0x11bc12a807d004e 0x1bc075850d06d2 0x2ada03ec2ff028a)))) (q (q (q (w 0x1fc362823d07fa 0x41441f813504f2 0xe7c1ea88ab014e 0x42d580a10f0a) (w 0x1fe17f8369004e 0x2adc4a783fd16e1 0x1d42cb80da8257 0x16dc0fa88a70256)) (q (w 0x22ac3c2839f05c2 0x93a095c17910e2 0x21a06dc0db061a 0x8a445640878a6a) (w 0x193414083190642 0x21c06d8075129e 0x21c4095810b037a 0x1f403f836907aa))) (q (q (w 0x1434075806f028a 0xec2043c17908de 0xfa06dc50d037a 0x178446380dd0212) (w 0x1a5206ec5a708b2 0x202c18d831d17a6 0xdb43aa891111c6 0x15cc0f18bf7020e)) (q (w 0x17c03a81f30426 0xb3c111825102ce 0xad44c981e703f6 0x21c2d180db01ba) (w 0x1f403f823506d2 0x1434075806f028a 0x15cc0b3405f88de 0x1d542d388c71326))))))))) (q (q (q (q (q (q (q (q (w 0xbfc02f8147014e 0x1bc0a2807d00fe 0x17e237850d01d6 0x169c04d85730395) (w 0x51c05380878eaa 0x257457340a785fe 0xcec19240db94c2 0x21fc3c88129128e)) (q (w 0x67c0e840dd8262 0x1bf40418adb020f 0x137c40b88ef0c9a 0x255465983068213) (w 0x41a085c6a30d56 0x2b6c11488e31016 0x193437e81090106 0x36c56483190216))) (q (q (w 0xa1c08280dd05ae 0xfc2d3809b0b46 0x1fc02f80a7010e 0x3ac037807d08de) (w 0x20e0a2850d06d2 0x21e42685730e7d 0x21c041813111f9 0x17c2d185a70136)) (q (w 0x51403e846f00fe 0x14341b480eb00de 0x8641668c0e8107 0x1d4128824f03a6) (w 0x21c4085864d02fe 0x20fc14388ab076a 0x10a42518062810f 0x146c28e83cf00a6)))) (q (q (q (w 0x1bf40bf8b211b36 0x14e270864d0dde 0x92c16781d3056d 0xc1c18c821906ba) (w 0xa1c35186ab14c2 0x178411c833280c7 0x1d41aa81ad0f9e 0x1934029817f0f52)) (q (w 0x1ec07e80f900c6 0x20fc0828785010e 0xf5445087f11156 0x1fc02f80a70106) (w 0x14341b4846f00fa 0x14e0a2806f01d6 0x17e22b80af0bc1 0xda40298859098a))) (q (q (w 0xd7443840638a1a 0x8cc16782e10632 0xb1c456800503ea 0x2841858785073e) (w 0x22ac03180270002 0x14341b4846f07aa 0x9a002c14500de 0x9c02f85ab098a)) (q (w 0x14341b480050b56 0xb7c09886d080bf 0x142d5802700be 0x9a002c0530a1a) (w 0x216402fc5ab023e 0x143402f406385be 0x4f414e405f800a 0x1edc0aa82cb012a))))) (q (q (q (q (w 0x18c1b4809b00be 0x168c2868053000a 0x16ac013813b0b4e 0x514075803f0266) (w 0xfc02f8398807f 0x14c2d185ab004e 0x143408f8004807f 0xc641a281f480f7)) (q (w 0xe7c1a482e1145a 0xda403d80010f0a 0x1bc45581450a1a 0x1ee01f817910e2) (w 0x1d45eb80ef0095 0x8844a0813300d2 0x28401381e70126 0x5e4438807b0bc2))) (q (q (w 0x14c002806304aa 0x12e01f850d01d6 0x6a43af826f1991 0x21c2034c255013e) (w 0x1dc453806902a2 0x18c1b480a1004e 0x1bc0a28053000a 0x1a601f804b0a1a)) (q (w 0x1dc2d6853b08b1 0x128420780d9046a 0x1bf428d851d0946 0xed443883510d72) (w 0xda413b82750ebe 0x14c002806304aa 0x22ac450850d028a 0x16bc025806f007e)))) (q (q (q (w 0x91c00a406980d2 0x1e141cf804f01e6 0x12c41f80690002 0xfc45087f11156) (w 0x14c0a2806f01d6 0x9c13881ca802b 0xfe44e87550b56 0x562868005002a)) (q (w 0xe6411083390a41 0x9c02f8129128e 0x18c1b485a30b56 0x14340a28053000a) (w 0x4cc049404b802a 0x17841108bd70a42 0x165c31d8415004e 0xd643d483390c76))) (q (q (w 0x136401f84e10096 0x14c0028063002a 0x3ac2868369028a 0x964175848a800b) (w 0x132c1e8401586ce 0x75a01fc2730476 0x1092025c2770b46 0x614339803f030a)) (q (w 0x12c000403f8002 0x51401f847f0d36 0x114262404b800a 0x12c34d85a303ae) (w 0x5140028001007e 0x1e140428182807f 0x51415081850326 0x1401f834b02f2)))))) (q (q (q (q (q (w 0x1140698776808b 0x160028145007e 0x36004800d0021 0x59a008c69d11a9) (w 0xfe12882530416 0x42022c0d31a79 0x9a008c69b0b4e 0x124c22f404b84ee)) (q (w 0xaf2027c4270be6 0x19d44cb8ad5003a 0x1bf40b7401d8202 0x27da02fc3fd00a7) (w 0x8bc0b783ef07e6 0x18e418c8ae680c7 0x24ac38085ed0d76 0x28c431340698a3e))) (q (q (w 0x4041d78a6d057a 0x20fc0e9802b0792 0xe444ec8543115a 0x178415784bb0e0a) (w 0xc6429a8c4d08f2 0xf8c5eb82850b1e 0xae11082cb175a 0x1ea40a0815316e9)) (q (w 0xb541b7855910b2 0x227c0c984bd0fe2 0x1be002889b01ea 0x10410283fd0195) (w 0x1444d878d0146 0x1e1444f80a10616 0x143a020c2350002 0x7bc07f4077800a)))) (q (q (q (w 0xf1c013816300f7 0x10642d185ab0b4e 0x9a03ec0050e56 0x106c623407f824e) (w 0x79c01782210896 0xf5450685ab004e 0x16dc45c8077097a 0x144458887305c2)) (q (w 0xbe0bc8005117a 0x1aec33f866900b1 0x5bc56787010286 0x20e2cb8b4a80b3) (w 0x220c45581590fb5 0x20e1708082810b 0x17b435d8c911595 0xff40b7892b0e02))) (q (q (w 0x5e404282e10106 0xec32986608107 0x11dc06180e70032 0xd4408c811b08ea) (w 0x1aec33486dd09ca 0x1cb4516892b064e 0x17bc5c885590e6e 0xb84041803104ce)) (q (w 0x30da00cc179010a 0x16ac013803b83de 0x3d43e589fd0107 0xb842db80b50032) (w 0xbc03b8085000a 0x8c200cc17900fa 0x155c14b408782f2 0x1b9439b84770c2a))))) (q (q (q (q (w 0x16ac01381e701c6 0x227c2fc80f505c2 0x21c00c87d111b6 0x12200cc07d005e) (w 0x194402c899707fa 0x1f6c03188aa805f 0x7bc0f8409390a2 0x16ac2d380271096)) (q (w 0x29441f8b81012b 0x64010809305b2 0x216204dc07d000a 0x22843f8883f005e) (w 0x1f42db8159016a 0xbe00280c70042 0x27e41c806310b1 0x20fc5c080951075))) (q (q (w 0xcc28d4095800a 0x199c37e801f02de 0x1fc43518aa10286 0x194414381051142) (w 0x27c04a8063062a 0x8404980c7005e 0x26c03e80050032 0x2d2c02f86b8805f)) (q (w 0x1ba019c59705ba 0xcc0188b910632 0x16dc0ac80b5107e 0x6401080770126) (w 0x17e04d807d000a 0x7bc13a83571979 0x169c013884b07ee 0x20fc5c0883b0b56)))) (q (q (q (w 0xa140a0406f800a 0xd4104815b0aee 0x1bc03187f110e2 0x1f401782ff00be) (w 0x12f400280190042 0x1a8a017c09b00ee 0xc5432883ef00a6 0xc42ad86b680a7)) (q (w 0x32f2019c0330912 0xcc3e3894b04ea 0x16ac01380530f8a 0xbc3e187cb1396) (w 0x8403e80930136 0x640028077018e 0xa1c1fc8aa0805f 0x12240864033862a))) (q (q (w 0x19d448d86b304ce 0xcc42f80fb0cf2 0x227c16c85ab004e 0xbc3e888db108a) (w 0x1f400c8021018e 0x1cc46b4019800a 0x17e401385a304e6 0xd2c0d28045113e)) (q (w 0x64019c0d3005f 0x13fa022c3690033 0xee453b85ed0846 0xa4c1ee86e50e6e) (w 0x2b5c120405385c2 0xeb41dd805f875a 0x332037c1e7000a 0xa4c15883ad03d6))))))) (q (q (q (q (q (q (w 0x1ce00280510a8a 0x2832042c0851179 0xd4a039c00500e6 0x1b6c21a844d089e) (w 0xee423b801f00ce 0x60436e8143027e 0xff45b880491532 0x1fc442c88a700b2)) (q (w 0x3d40ac80531142 0x21417085b700e6 0x11425e808701a2 0x5e400c807d000a) (w 0x14e02987d08093 0xe0448d8a6f0909 0x51c48989a70cf2 0x1445887d101ea))) (q (q (w 0x5e443b88db05c2 0x1f442f85f91182 0x6402980490032 0x21dc46d80051162) (w 0x17a029c1790092 0x17e42d188d70172 0x640248053113e 0x2fca024c1790696)) (q (w 0x151c2ae4053875a 0x5c02b405f8a7e 0x1bdc08d82bb0a36 0x1b740a186690d4a) (w 0x3dc5688b230dca 0x122448680fa802f 0x19e1a18a5680af 0x212c039c1ef0e7d)))) (q (q (q (w 0x2e042d585a7004e 0x2292042c005107e 0xb641c0805300be 0x2fc0ae851a80a7) (w 0x19fc33486f70232 0x27dc00b86e50dba 0x14c16c80f715a2 0x21403188a10fe2)) (q (w 0x6403e80d10126 0x11406384bd0042 0x1fa00bc049000a 0x62c68f404581f6) (w 0x16ac1d688d7004e 0x5c44f85f90b46 0x34c00bc0050032 0x1d2a00bc017005e))) (q (q (w 0x5ac0f380750a0e 0x65415280270302 0x1f42d185ab0f22 0x4743c580050f0e) (w 0x11c40c04019802e 0x11d2017c2a5045e 0x246c32589a30112 0xbc00c877c8093)) (q (w 0x1ddc002878700fa 0x6608e878b0f0a 0x1e44093804b0d89 0x1d2c1fe84090cfe) (w 0x13ec2348aab0dca 0x643c0404b8712 0x2ffc3484019802e 0x3bc3bb819500a7))))) (q (q (q (q (w 0x1e14002811d018e 0x4846b6405f802e 0x1e4402f82fd032a 0x4743c287770b46) (w 0x31c07780170f02 0x14a02fc0050032 0x14e0028195059e 0x1cdc01384a90efd)) (q (w 0x2e4430985ab0642 0x1e5403e85ef00a6 0x1a42029c017023a 0x14c002819500de) (w 0x3bc063805f0062 0x1dc3c2811d0032 0x5c3c080050eee 0x1e441a387788033))) (q (q (w 0x31c025878f0b46 0x1e1c3ca807d0eee 0x1400c878b02f2 0x12e00b8785002e) (w 0x12c0c284870375 0x6bc3a5404b8032 0x102c0138775013a 0x147c2d582e307fa)) (q (w 0x1df43ca804d045e 0x1de2029c77702f2 0x169c3c7827f0272 0x1e5c3c58053034a) (w 0x5c00287870096 0x5c0c1801900fa 0xdfa00bc0170f0a 0x15ac21b4019857e)))) (q (q (q (w 0x1ac298404b800a 0x14ac00a890b007a 0x22a00ac2eb0a52 0x50c09f8607003e) (w 0xb540a48059062a 0x1fc4438889f0886 0xb7c2d182871142 0x14407a80b51702)) (q (w 0xb3c1b0803e807b 0x79c0f08d690872 0xf201fc00503f6 0x1f411a803f00f6) (w 0x1402880f5002e 0x1d7c2208030807b 0x20fc16a853d030e 0x28442c84ed03c2))) (q (q (w 0xf40138a030b56 0x5c002805101ea 0x1403d403d80ee 0x79c01b8224807f) (w 0x3ec48681a6806f 0x21c401b883f05aa 0x2d42d182211136 0xf400b8005007e)) (q (w 0x14f4020875e806f 0x13b40f0883f05aa 0x28444d856301ea 0xdc0138a030b56) (w 0x1e3201bc017000a 0x1b440c8883f002a 0x1164279832d0062 0x28342fc8159002e)))))) (q (q (q (q (q (w 0xdc2f086e7000a 0x135462f401580ee 0x9c34480150056 0x1164373830b02b2) (w 0x1401b8a0d0bf2 0x6401c401580ee 0x134404b854100b6 0x12c1d683d9078a)) (q (w 0x6600a8077002e 0x9c3c682af074d 0x6ac0c0402b8616 0x1acc1fe86750626) (w 0x20fc16a8d3900b2 0x3d403e83210056 0x1fc4450830b004e 0x17e40ac81750062))) (q (q (w 0x178400b8005141a 0x20fc16a8056806f 0x9c01b88590056 0x17e4373830b02b2) (w 0x1dc00a8019141a 0x272a00ac017000a 0x5400287cb0106 0x6400a89fc8033)) (q (w 0x168c05640158696 0xa00cc78d09da 0x28416f802704da 0x13e409280351396) (w 0x5e400280c7002e 0xe00a80170032 0x5c001804b0031 0xc2c0928d188007)))) (q (q (q (w 0x5400b80030bc2 0x7bc3bc40038066 0x1e1400285ab004e 0xc3c281830006) (w 0x127a001c0030862 0x8840c080450382 0xc5c480fe802b 0xc1c98c36802f)) (q (w 0xc1c98656804f 0x168c397866c8067 0xc00080051136 0xe624c814a806f) (w 0xde0018001006e 0x7e201ec00519d9 0xa941cc818103de 0x2aaa01fc0050b46))) (q (q (w 0x7bc1c2827b0702 0xc00080050f1a 0xdc0fd803f0083 0x40f389d9007a) (w 0x45201bc0330006 0x155413b808f0046 0x79c4ec80030686 0xdc07784048047)) (q (w 0xc00080330046 0x123c6648c468047 0xc00282ff0726 0x112c20d403383ce) (w 0x250411088d70d1a 0x8c44f885f0b46 0xc00081e70066 0x1cc5c04023800a))))) (q (q (q (q (w 0x1401180030002 0x21640178854806f 0x122201ec1010bb2 0x22ac1da80490d6e) (w 0x140108101005e 0x268c1f78476807f 0x5411786791706 0xe401f888310e2)) (q (w 0xdc08080030002 0xe600280230042 0x168c47e81ef0cd5 0xc00084991156) (w 0xfe00280230042 0xd445c180990115 0x1bec00f813f0286 0x1240fe8ac90d6e))) (q (q (w 0x1fc445583b5021e 0xa1c0108101005e 0x8bc0788b82803f 0xfc00f888310e2) (w 0x411a8039007a 0x8401b81010006 0x122201cc0050046 0x140108015121a)) (q (w 0x265c35982dc807b 0x217c1b786510062 0x26f42d188d7007a 0xe446d8877113e) (w 0x8c01080370202 0x1428780030002 0x79c1128d688047 0x5a01bc00305da)))) (q (q (q (w 0x168c07088670922 0x20e442c88550202 0x213201cc0050042 0x2e2400c403f802e) (w 0x108c20e40198006 0x1bdc61284750f52 0x19e433a80311346 0x3ec25781b9078a)) (q (w 0xe0c0178533008b 0x8400180190922 0xe0c00c404b800a 0x14cc110843280a7) (w 0x12c2488871009a 0xe402981010032 0xc00280370042 0xc0198000806f))) (q (q (w 0xe624880188067 0x1d6a01fc383007d 0x147c1fe840b065e 0xfc080802f045e) (w 0xdc0ef85a30072 0x2dc25c403f800a 0x754020404b959e 0x140ef800107ea)) (q (w 0xc29984b3096a 0x1acc00e81888083 0xa1c5528ac1026e 0x13c168815f0642) (w 0xfac2cd803106de 0xff413d841100e2 0xf1402088a70096 0x149c01c87f11142)))))))) (q (q (q (q (q (w 0xa1c05d87a9096a 0x14cc1e681df0202 0xc002850f0032 0xcc01f8871107e) (w 0x143c0018001006e 0x10ca00cc023000a 0x7bc00b853302ce 0x6444f85a311ae)) (q (w 0x143c00180010046 0x1401d4019800a 0x1adc16e8030803b 0x272a011c04906de) (w 0xc0008019003a 0xc1b284048033 0x35a41748656803b 0x9c42b940338006))) (q (q (w 0x15f42c1838a806f 0x3040f784c48073 0xc000819903ae 0x11fc002869b0b46) (w 0x9dc262403b8032 0x168c01d88d703de 0x1400180010d36 0x2fca01dc01908fe)) (q (w 0x6d40f680ef0932 0xa6c01c80e501be 0x3a40a6843b09ae 0xe5429386cf06fe) (w 0x11c03080bd0102 0x272c01382770fca 0x8b4002819d0a1e 0x642b487d108fe)))) (q (q (q (w 0xc000803b0f8e 0x1400e80208033 0x195c0ec8032803b 0x2cc0488940804f) (w 0x9c11080d7080a 0x14e2013c6890006 0x317c26a82cb027a 0x116436880338442)) (q (w 0x7fa013c459004e 0xc60083330206 0x1a24001848f0122 0x126400f8bc88073) (w 0xbfc01c86e70792 0x1a2411a801d004e 0x6422c80050a1e 0x642fc80030002))) (q (q (w 0x3546228698803f 0x2eb412485510222 0x2764595808f01ae 0xc11084bb14ae) (w 0x1312013c2770d12 0x38201cc00302e6 0xf242d38499087e 0x8a01dc0190dce)) (q (w 0x20fc1da84990202 0x7401d88711156 0x9c01c86d10d12 0x14287801f04ee) (w 0xc000801908b2 0x642f080190bf2 0x169c0e78d2a803b 0x73c3c6401f8006))))) (q (q (q (q (w 0x73c26240238006 0x8a013c0030002 0x143c00e84f3003e 0x178400c8459000a) (w 0x644fe401d8032 0x64384401d803a 0x6600c85f9003a 0x7600c80371a29)) (q (w 0x97c5c0829f05bd 0x9cc0d88363059e 0x5e401080030026 0x311a00fc0050032) (w 0x19cc004c009088a 0xc00281ad0f9e 0x17dc6808cc88047 0x1dc011801f006a))) (q (q (w 0x7600c8005003a 0x614339800f0019 0x614339821f0006 0x3600c8003003a) (w 0x2004c0050011 0x2006c003001a 0xc61180031a2a 0x3c00d8076801f)) (q (w 0xc000801906aa 0x7400685e0803b 0x5e40078032803b 0x1dc001800108b2) (w 0x17dc00c800d003a 0xc000801d006a 0x3422c80050032 0x4c0d88164801b)))) (q (q (q (w 0x3400c807707a2 0x32f2007c0030002 0x4007894b096e 0x3600680190006) (w 0x322007c1730005 0xaec28f839b004a 0x265c37e84771842 0x1ae425384e90286)) (q (w 0x8741af836b0d66 0xcc200cc2d70642 0xeb4004401d84ee 0x133400e4009801a) (w 0xeb401b83ba803b 0x40ee800d000a 0xc0400fc0090006 0x4006800903ba))) (q (q (w 0x134402d40098006 0x346648535022e 0xf22012c0770047 0x9ec32d804b0932) (w 0x1782019c47f0dce 0xc0008025001e 0x5b4096400f8012 0x24426b802902d2)) (q (w 0x1b45fa81f7099e 0x107c1db8c530452 0x20bc13889210b2e 0x8c0018001000a) (w 0x1dc006801b09fa 0x4b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,152),(2,215),(4,231),(5,131956093378672),(6,115),(7,183),(8,15436611617),(9,986390583445758096),(10,5801232191231652018219752370724886),(11,1121528813870317743),(12,11419330872861255594058094492264443680531996205078),(13,120409006768272),(14,76473450484238743631962226),(15,2031847),(16,14362787926),(17,1794216),(18,1139547061341339792),(19,136905372565680),(21,136904634196046),(22,986393881107906624),(23,1967611635298177712997310776205334),(24,16913227900),(25,337599989490943471885166462889971663167510),(26,139102583791803),(30,3793261258950581734166636026650646),(33,1121515067021844594),(34,2442210661854232466878215888963845445254373398),(37,299484874604097386824627310983280161185814),(40,14362820694),(42,1121528812863299737),(43,463042468407366596429923745823),(46,299607786041985620508739362830),(50,10588976087196347531296),(51,102816082436238),(52,42041297796421577053251128640680681504),(54,129757070352523),(59,218),(64,132504909906065),(67,1499200),(84,15791448857819310727199),(85,8855477589711059804274),(88,990912328639144075),(98,542273958972736937284570701847),(103,842269347316768798),(104,933918),(112,240186967199484584104573526038),(117,30),(118,121506505072786),(125,86445095972907320600690719),(145,18136064199188913963876374),(158,9866182799),(165,136351992635512),(171,986391134678147211),(176,1751918947952836614),(181,10551893412126692392977),(184,126456051654710),(188,1581239),(199,8892371095453014081650),(202,69521130658506892114133023),(225,94018043199622),(227,124804368777350),(228,64470093344386203849759068954793607185),(246,1116998272918429726),(278,12886179873),(290,842273745968218226),(299,96218610016391),(305,34155069282441684479819793),(317,16107307089),(328,117660294799507),(329,102816619585650),(337,132505983983792),(411,7084346957655511408673),(449,14564114486),(451,986399930166952070),(454,136354877866063),(467,1121496924341788841),(471,842271545871089778),(473,124808731189362),(474,1116998272918601785),(484,16644882552),(489,869297543762387097),(493,9150449851753615007760),(496,13624279181),(537,132505849667754),(552,6899870498173819601010),(563,1017928977057505394),(575,12886081569),(610,11812593832),(612,1116971880478400527),(634,106115422871694),(637,103367622153040725921095702),(640,53497365864910495131287566),(641,8338874179505261527154),(642,9335174027361318928498),(645,1139547609419415666),(659,121510733349021),(662,842273747041992818),(665,136903761952921),(752,1966310),(764,1884256),(806,3514655),(825,869290946692645017),(826,3383583),(836,124259512213643),(872,15436562490),(883,15436611648),(894,3514721),(1205,19647258394216945615552526),(1234,2810143),(1246,1116998272918749241),(1260,102816149790886),(1289,842269899086766219),(1429,8080516174183870578843),(1473,12987052816778589241376),(1494,102816284008602),(1508,15436529718),(1537,138554573168861),(1553,106114214731921),(1567,12886278208),(1568,824256600088977543),(1574,101716571013289),(1679,1376352),(1697,120402966142999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xa608080c5107d 0xd3c1a6826907b5 0x6045c184c8806f 0x1acc35c86750dfa) (w 0xe401b86e68073 0x2c074817b0632 0xcc26a838707c2 0x14400680030052)) (q (w 0x11fc0078009000a 0x2e03b827b0036 0x1f0c0f6849900d1 0xb201bc7c70fb6) (w 0x92c18c80750a02 0x15f42c1863b04a6 0x1c0ed84d10a06 0xdc014800b0066))) (q (q (w 0x1402880030002 0x8c23f800f0012 0x9ec006801b09fa 0x98a003c077004a) (w 0x26f43b288d70052 0x1c43b87d1113e 0x14403b800d004a 0x72003c00f000a)) (q (w 0xc000800d0b2e 0x2400385e100ee 0x22ac24c8018800f 0x2e45087f110b2) (w 0x1441e4849901c1 0x14028800b000a 0x2f2437380770062 0x14028800d0052)))) (q (q (q (w 0x1dc003800f0012 0x24008800d01a2 0x1412003c0090bf2 0x142c25a85330b36) (w 0x652005c00d0006 0x24043802b000a 0x9bc1d3400f800e 0xc03b80010046)) (q (w 0x11fc00780ea8033 0x8a007c0070032 0x1dc001800b05ea 0x72403c81608017) (w 0x4fc0a1825512d6 0x8641fe81230b9a 0xc8445087f10ebe 0xbc2cc84330096))) (q (q (w 0xf1437386d10706 0x12d429985e10a4e 0x2c01880030922 0x3c0148009000e) (w 0x6c006800500a2 0x154011400b80ee 0x3e2f0800300ee 0x2e00480070016)) (q (w 0x413b8081004d 0x1c00585e10006 0x34400480110012 0x1e00485f9001a) (w 0x70c23384d30a59 0x912004c00d038e 0x310400481030522 0x34002829302ae))))) (q (q (q (q (w 0x2603b80030002 0x2e205806502d5 0x19c047808d075d 0x63c00b4011801a) (w 0x400680050156 0x7c00480770006 0x269400a4017800e 0x84001800109f6)) (q (w 0x5c200ac0050012 0x6600b80070012 0x1daa00dc0a90dcd 0x841c6800b002a) (w 0x172005c0050012 0xc4403a802d0632 0x2c00880670296 0xc000800d0442))) (q (q (w 0x64080801700ee 0x1400380090042 0x20fc1da80568017 0xc000800b10e2) (w 0x1c00480050042 0x350c01e400b81d6 0x1f4444f8845137a 0xc000800b10ee)) (q (w 0x2e003800900ee 0x407d864d0035 0x8400c80170006 0x4600280070012) (w 0x2c00b8491001d 0x1142998042801f 0xc000800d001e 0x4441f81010016)))) (q (q (q (w 0x1c004802100ee 0x17e400680d1000a 0x95c2284009802e 0xcdc61f800b9426) (w 0x54c23f80cf0332 0x4003800d045a 0x3e03b80090006 0x3c68f826f0015)) (q (w 0x24116815308fe 0x4003800d00ee 0x308c26240078006 0x4009800984e6) (w 0x2e00380770006 0x1c00180090001 0x6b433980228013 0x1c03b80030002))) (q (q (w 0xa8c097400b8016 0xecc05880ed1806 0x244089868900da 0x2cac0ed8207175a) (w 0xf4c136813d13b2 0x88401184f5189a 0xd40bc8077001a 0xc0008007000a)) (w 0xb0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z985 18),Z2015,Z2994⟩,⟨⟨Z314,Z4076,Z314,Z314⟩,(R Z1229 u86 86),(R u111 Z2201 111),Z3488⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3764⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R u117 Z2736 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 Z1064 117),(R (R Z2062 u103 103) u112 112),Z3177⟩,⟨⟨Z377,(R Z4106 u103 103),Z377,Z377⟩,(R u18 Z1290 18),Z2235,Z3575⟩,⟨Z598,Z1504,(R Z2461 u64 64),Z3837⟩,⟨Z792,(R u34 Z1811 34),(R u63 (R u55 Z2811 55) 63),Z3944⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u55 Z1148 55),Z2109,Z3321⟩,⟨⟨(R u1 Z414 1),(R Z4124 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3633⟩,⟨Z631,(R (R Z1551 u86 86) u90 90),(R u55 Z2601 55),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2878,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1196,(R u98 Z2148 98),Z3417⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,Z1413,Z2333,Z3719⟩,⟨Z692,(R (R Z1656 u95 95) u128 128),Z2670,Z3907⟩,⟨Z952,(R u98 Z1938 98),Z2948,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z2019,(R Z3016 u90 90)⟩,⟨⟨Z320,Z4081,Z320,Z320⟩,Z1251,(R u111 Z2209 111),Z3495⟩,⟨Z547,Z1478,(R Z2379 u112 112),Z3794⟩,⟨Z779,Z1763,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2070,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z388,(R Z4111 u103 103),Z388,Z388⟩,(R u18 Z1299 18),Z2252,Z3591⟩,⟨Z612,Z1514,(R Z2538 u97 97),Z3849⟩,⟨Z797,(R u34 Z1815 34),(R u63 (R u55 Z2824 55) 63),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,(R Z1176 u95 95),Z2117,Z3328⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1390 u95 95) u123 123),(R u111 Z2303 111),Z3641⟩,⟨Z643,Z1618,Z2624,Z3881⟩,⟨(R u18 Z891 18),(R u117 Z1898 117),(R (R Z2906 u119 119) u128 128),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,(R u98 Z2160 98),Z3439⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,Z1428,Z2343,Z3733⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),Z2681,Z3911⟩,⟨Z962,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4012,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),Z2028,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4091,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1273,Z2223,Z3543⟩,⟨(R Z560 u79 79),(R (R Z1495 u95 95) u125 125),Z2446,Z3813⟩,⟨Z783,Z1782,Z2767,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1093 18),Z2083,Z3221⟩,⟨⟨Z401,(R Z4115 u112 112),Z401,Z401⟩,Z1341,Z2259,Z3613⟩,⟨Z617,Z1520,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z820,(R u98 Z1828 98),(R u55 Z2860 55),Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2126 34),Z3341⟩,⟨⟨(R u65 Z441 65),(R Z4133 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1395,(R u111 Z2313 111),Z3661⟩,⟨Z653,(R (R Z1631 u31 31) u64 64),(R Z2643 u119 119),Z3898⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u34 Z1916 34),Z2912,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z288,(R Z4067 u103 103),Z288,Z288⟩,Z1215,Z2174,Z3452⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,Z1438,Z2349,Z3741⟩,⟨Z714,(R u34 (R Z1729 u2 2) 34),Z2691,Z3916⟩,⟨Z967,Z1965,Z2968,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z363,Z4101,Z363,Z363⟩,(R Z1282 u90 90),Z2229,Z3559⟩,⟨Z588,Z1500,(R (R Z2456 u47 47) u64 64),Z3824⟩,⟨Z787,Z1799,(R u117 Z2782 117),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u55 Z1133 55),Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,(R (R Z1364 u31 31) u59 59),(R Z2271 u112 112),Z3618⟩,⟨Z621,Z1536,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u55 Z2866 55),Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4053 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1187,(R u34 Z2134 34),Z3392⟩,⟨⟨(R u65 Z449 65),(R Z4138 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,Z2329,Z3703⟩,⟨(R Z666 u79 79),Z1649,Z2652,Z3902⟩,⟨Z948,(R u34 Z1923 34),(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z305,Z4071,Z305,Z305⟩,Z1225,(R (R Z2196 u47 47) u59 59),Z3463⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,(R Z1442 u90 90),Z2363,Z3759⟩,⟨Z721,(R u98 Z1739 98),Z2697,Z3921⟩,⟨(R u18 Z974 18),(R u55 Z1977 55),Z2978,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4003,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z2016,Z2997⟩,⟨⟨Z315,Z4077,Z315,Z315⟩,(R Z1232 u86 86),(R u111 Z2203 111),Z3489⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,(R (R Z1470 u31 31) u61 61),(R Z2376 u112 112),Z3765⟩,⟨(R (R Z750 u31 31) u47 47),Z1751,(R u117 Z2745 117),Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4022 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u117 Z1065 117),Z2064,Z3196⟩,⟨⟨Z378,(R Z4107 u103 103),Z378,Z378⟩,(R u18 Z1293 18),Z2240,Z3578⟩,⟨Z603,Z1510,Z2488,Z3840⟩,⟨Z793,(R u34 Z1812 34),(R u63 (R u55 Z2814 55) 63),Z3945⟩⟩,⟨⟨⟨Z177,Z4040,Z177,Z177⟩,(R Z1150 u31 31),(R Z2112 u97 97),Z3323⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨Z632,(R (R Z1552 u86 86) u90 90),(R u55 Z2606 55),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1875 u53 53),Z2898,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,(R u98 Z2151 98),Z3432⟩,⟨⟨Z472,Z4145,Z472,Z472⟩,Z1425,Z2339,Z3722⟩,⟨Z694,(R (R Z1657 u95 95) u128 128),Z2678,Z3908⟩,⟨Z953,(R u98 Z1942 98),Z2958,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4009,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z2020,(R Z3017 u90 90)⟩,⟨⟨Z323,Z4083,Z323,Z323⟩,Z1256,Z2211,Z3496⟩,⟨Z548,Z1479,(R Z2381 u112 112),Z3795⟩,⟨Z780,Z1769,(R (R u117 Z2751 117) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2076,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z395,(R Z4112 u103 103),Z395,Z395⟩,(R u18 Z1303 18),Z2253,Z3595⟩,⟨Z613,Z1515,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z814,Z1824,(R u63 (R u55 Z2826 55) 63),Z3950⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3333⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1392 u95 95) u123 123),(R u111 Z2306 111),Z3642⟩,⟨Z650,(R (R Z1628 u31 31) u64 64),Z2630,Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,(R u98 Z2161 98),Z3445⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,Z1429,Z2344,Z3735⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),Z2682,Z3912⟩,⟨Z963,Z1955,(R (R Z2964 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R u82 Z1011 82),Z2029,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4095,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1274,Z2224,Z3545⟩,⟨(R Z564 u79 79),(R (R Z1496 u95 95) u125 125),Z2448,Z3816⟩,⟨Z784,Z1792,Z2768,Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2086,Z3223⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,Z1344,Z2265,Z3614⟩,⟨Z618,Z1525,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1829 98),(R u55 Z2862 55),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3355⟩,⟨⟨(R u65 Z443 65),(R Z4134 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1399,(R u111 Z2315 111),Z3680⟩,⟨Z654,Z1643,(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z917,(R u34 Z1917 34),Z2922,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4068,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1216,(R (R Z2191 u47 47) u59 59),Z3456⟩,⟨⟨Z518,Z4154,Z518,Z518⟩,Z1439,Z2354,Z3745⟩,⟨Z716,(R u98 Z1735 98),Z2692,Z3917⟩,⟨Z970,(R u55 Z1968 55),Z2971,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,(R (R Z2058 u103 103) u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z369,(R Z4103 u103 103),Z369,Z369⟩,(R Z1283 u90 90),Z2230,Z3560⟩,⟨Z590,Z1501,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z789,(R u34 Z1800 34),(R u117 Z2787 117),Z3941⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4035,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u55 Z1136 55),Z2097,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R (R Z1366 u31 31) u59 59),(R Z2275 u112 112),Z3619⟩,⟨Z622,Z1542,Z2594,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R u55 Z2869 55),Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1190,(R u34 Z2135 34),Z3395⟩,⟨⟨(R u65 Z450 65),(R Z4139 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1406,Z2330,Z3706⟩,⟨Z671,(R Z1653 u95 95),Z2653,Z3903⟩,⟨Z949,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z308,Z4072,Z308,Z308⟩,Z1226,(R u111 Z2197 111),Z3464⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,(R Z1444 u90 90),Z2364,Z3760⟩,⟨Z722,(R u98 Z1740 98),Z2699,Z3922⟩,⟨(R u18 Z981 18),(R Z1980 u47 47),Z2989,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z2017,(R Z3013 u90 90)⟩,⟨⟨Z317,Z4078,Z317,Z317⟩,Z1235,Z2205,Z3491⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3773⟩,⟨Z777,Z1752,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u117 Z1069 117),Z2065,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z379,(R Z4108 u103 103),Z379,Z379⟩,(R u18 Z1296 18),Z2242,Z3579⟩,⟨Z604,Z1512,(R Z2511 u53 53),Z3841⟩,⟨Z795,(R u34 Z1813 34),(R u63 (R u55 Z2815 55) 63),Z3946⟩⟩,⟨⟨⟨Z184,(R Z4041 u112 112),Z184,Z184⟩,Z1156,(R Z2114 u97 97),Z3325⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1388 u95 95),(R (R Z2300 u47 47) u61 61),Z3637⟩,⟨Z633,Z1606,(R u55 Z2607 55),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),(R u117 Z1886 117),Z2901,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1199,(R u98 Z2154 98),Z3434⟩,⟨⟨(R Z483 u2 2),Z4146,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1426,Z2341,Z3724⟩,⟨Z695,(R Z1658 u128 128),Z2679,(R Z3909 u112 112)⟩,⟨Z960,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),Z2021,Z3071⟩,⟨⟨Z329,(R Z4085 u112 112),Z329,Z329⟩,Z1259,(R u111 Z2214 111),Z3498⟩,⟨Z554,Z1481,(R u127 (R u111 Z2420 111) 127),Z3799⟩,⟨Z781,Z1780,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),Z2077,(R Z3203 u64 64)⟩,⟨⟨Z399,(R Z4113 u103 103),Z399,Z399⟩,(R u18 Z1305 18),Z2257,Z3596⟩,⟨Z614,Z1516,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z815,(R u98 Z1826 98),(R u55 (R Z2829 u53 53) 55),Z3951⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3337⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3644⟩,⟨Z651,(R (R Z1629 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨(R u82 Z901 82),Z1905,(R (R Z2909 u119 119) u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z244,Z4064,Z244,Z244⟩,Z1213,(R u98 Z2163 98),Z3449⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4150,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1430,Z2345,Z3737⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2683,Z3914⟩,⟨Z964,(R u55 Z1961 55),Z2965,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4097,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1277,Z2226,Z3546⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),Z2450,Z3817⟩,⟨Z785,(R (R Z1794 u97 97) u103 103),(R Z2776 u53 53),Z3938⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,Z1129,Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z403,Z4117,Z403,Z403⟩,(R Z1362 u31 31),Z2269,Z3615⟩,⟨Z619,Z1529,(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),(R u55 Z2863 55),Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R u34 Z2131 34),Z3357⟩,⟨⟨(R u65 Z446 65),(R Z4135 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1400,(R u111 Z2317 111),Z3684⟩,⟨Z663,Z1644,(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨Z935,(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z300,Z4069,Z300,Z300⟩,Z1217,(R (R Z2193 u47 47) u59 59),Z3460⟩,⟨⟨Z519,Z4155,Z519,Z519⟩,Z1440,Z2361,Z3756⟩,⟨Z719,(R u98 Z1736 98),Z2693,Z3918⟩,⟨(R u18 Z971 18),(R u55 Z1970 55),Z2972,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u53 53),(R (R Z2059 u103 103) u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z372,(R Z4104 u103 103),Z372,Z372⟩,(R Z1285 u90 90),Z2231,Z3572⟩,⟨Z596,Z1502,(R (R Z2459 u47 47) u64 64),Z3833⟩,⟨Z790,(R u34 Z1803 34),Z2793,Z3942⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4036,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u55 Z1139 55),Z2102,Z3317⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3620⟩,⟨Z628,(R (R Z1547 u86 86) u90 90),(R u55 Z2595 55),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2872,Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1191,(R u34 Z2137 34),Z3399⟩,⟨⟨(R u65 Z452 65),(R Z4140 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1407,Z2331,Z3716⟩,⟨Z678,(R (R Z1654 u95 95) u128 128),Z2664,Z3904⟩,⟨Z950,(R u98 Z1936 98),Z2946,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z309,Z4073,Z309,Z309⟩,Z1227,Z2198,Z3465⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R Z1446 u90 90),Z2365,Z3762⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1742 98),(R u117 Z2732 117),Z3923⟩,⟨(R u18 Z982 18),Z2011,Z2991,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z2018,(R Z3015 u90 90)⟩,⟨⟨Z318,(R Z4079 u103 103),Z318,Z318⟩,Z1248,(R u111 Z2207 111),Z3493⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),(R Z2378 u112 112),Z3774⟩,⟨Z778,Z1755,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1070 u86 86),Z2067,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z384,(R Z4110 u103 103),Z384,Z384⟩,(R u18 Z1297 18),Z2247,Z3589⟩,⟨Z610,Z1513,(R u117 Z2525 117),Z3848⟩,⟨Z796,(R u34 Z1814 34),(R u63 (R u55 Z2823 55) 63),Z3947⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,Z1167,(R Z2115 u97 97),Z3327⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z634,Z1617,(R u55 Z2613 55),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 Z1888 117),Z2904,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,(R u98 Z2157 98),Z3437⟩,⟨⟨(R Z484 u2 2),Z4147,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1427,Z2342,Z3730⟩,⟨Z698,(R u34 (R u1 Z1663 1) 34),Z2680,Z3910⟩,⟨Z961,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),Z2026,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1260,(R Z2220 u123 123),Z3525⟩,⟨Z558,Z1490,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3800⟩,⟨Z782,Z1781,Z2753,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2080,Z3220⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,(R u18 Z1306 18),Z2258,Z3602⟩,⟨Z615,Z1519,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z817,(R u98 Z1827 98),Z2859,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3339⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,Z2309,Z3652⟩,⟨Z652,(R (R Z1630 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z275,Z4065,Z275,Z275⟩,Z1214,Z2170,Z3451⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1437,Z2348,Z3739⟩,⟨Z713,(R u34 Z1719 34),Z2690,Z3915⟩,⟨Z966,(R u55 Z1964 55),Z2966,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4015,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,Z2053,Z3111⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4099,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1280,Z2228,Z3553⟩,⟨Z579,(R (R Z1499 u95 95) u125 125),Z2453,Z3823⟩,⟨Z786,(R (R Z1795 u97 97) u103 103),(R u117 Z2781 117),Z3939⟩⟩,⟨⟨⟨Z146,Z4033,Z146,Z146⟩,Z1132,Z2093,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,(R (R Z1363 u31 31) u59 59),(R Z2270 u112 112),Z3616⟩,⟨Z620,Z1530,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1837 98),(R u55 Z2865 55),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1184,(R u34 Z2132 34),Z3385⟩,⟨⟨(R u65 Z447 65),(R Z4137 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,(R Z2327 u125 125),Z3697⟩,⟨Z664,Z1646,Z2647,Z3901⟩,⟨Z940,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z302,(R Z4070 u112 112),Z302,Z302⟩,Z1218,(R (R Z2195 u47 47) u59 59),Z3462⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R Z1441 u90 90),Z2362,Z3758⟩,⟨Z720,(R u98 Z1737 98),Z2696,(R Z3919 u79 79)⟩,⟨(R u18 Z972 18),(R u55 Z1974 55),Z2977,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,(R (R Z2061 u103 103) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z374,(R (R Z4105 u103 103) u112 112),Z374,Z374⟩,(R Z1286 u90 90),Z2233,Z3574⟩,⟨Z597,Z1503,(R (R Z2460 u47 47) u64 64),Z3835⟩,⟨Z791,(R u34 Z1810 34),(R Z2805 u86 86),Z3943⟩⟩,⟨⟨⟨Z172,(R Z4038 u103 103),Z172,Z172⟩,(R u55 Z1145 55),Z2106,Z3318⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1369,Z2283,Z3632⟩,⟨Z630,(R (R Z1548 u86 86) u90 90),(R u55 Z2600 55),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2875,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4056 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1192,(R u98 Z2145 98),Z3412⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1412,Z2332,Z3718⟩,⟨Z681,(R (R Z1655 u95 95) u128 128),Z2665,(R Z3906 u103 103)⟩,⟨Z951,(R u98 Z1937 98),Z2947,Z3981⟩⟩,⟨⟨⟨Z310,Z4075,Z310,Z310⟩,Z1228,Z2200,Z3467⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,Z1447,Z2374,Z3763⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2733 117),Z3924⟩,⟨(R u18 Z984 18),Z2013,Z2992,(R Z4000 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
