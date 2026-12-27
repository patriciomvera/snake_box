import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 88521357631641) (lf 12953518256) (lf 16175136944)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 3825541159) (lf 1695823) (lf 139104664527069)) (node (node (lf 14161240211) (lf 117661569302606) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 53332287234073) (lf 3473729)) (node (lf 50029859659787) (lf 100617327796375) (lf 827491) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 106113677861009) (lf 1745091) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 13087752250) (lf 96216999387271) (lf 96216999387271)) (lf 58827026554891) (lf 7583932433) (lf 3482023)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 136903761928345) (lf 3244369)) (node (lf 86322065875085) (lf 66524816023593) (lf 15504007367) (lf 133050571571216))) (node (node (node (lf 9740205152083120300038) (lf 15033720928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10773348927599370633250) (lf 127007486173319) (lf 1892535)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 7852433491) (lf 3490079)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 133603213615283) (lf 68725718605853) (lf 3539297)) (node (lf 1288046537603203086) (lf 9150449853405433594024) (lf 8855486620552901755048) (lf 10201374744))) (node (node (node (lf 10403029131) (lf 11677491246) (lf 10403029131) (lf 10403029131)) (lf 88858040197222780681601030) (lf 1663051) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 1597530) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 1540279456911474710) (lf 3506479)) (node (node (lf 101715094446217) (lf 128658296356966) (lf 101715094446217) (lf 101715094446217)) (lf 12148170901) (lf 6510321753) (lf 3539313)) (node (lf 18144022437905) (lf 68723839311931) (lf 139104396091627) (lf 113260167282716)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 1597507) (lf 7852679219)) (node (node (lf 43432789811215) (lf 12214550582) (lf 43432789811215) (lf 43432789811215)) (lf 11879653543) (lf 13893189774) (lf 16980476124)) (node (node (lf 86321931657363) (lf 15369617486) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 119311441764505) (lf 3178821)) (node (lf 102815008792731) (lf 1515577) (lf 1876195) (lf 102264245534736))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 7084274890716363292816) (lf 1876173) (lf 139104933028021)) (node (node (lf 113811198713999) (lf 123157785346106) (lf 113811198713999) (lf 113811198713999)) (lf 102815948431499) (lf 7584096273) (lf 3293449)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 7084346957107568115856) (lf 6241869907) (lf 3473751)) (node (lf 121506572181645) (lf 101717107974297) (lf 1908841) (lf 86871619387416))) (node (node (node (lf 92919001391241) (lf 15704809578) (lf 92919001391241) (lf 92919001391241)) (lf 1417385) (lf 1646665) (lf 66527500640313)) (node (node (lf 97316511015053) (lf 15369502784) (lf 97316511015053) (lf 97316511015053)) (lf 11611234445) (lf 6241820693) (lf 3227941)) (node (node (lf 118208171532435) (lf 136354475212896) (lf 118208171532435) (lf 118208171532435)) (lf 8929043885775664726162) (lf 53332555702301) (lf 3359079)) (node (lf 87421577519247) (lf 1531963) (lf 7315742819) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 11677679662) (lf 13624270987) (lf 13624270987)) (lf 96218610196615) (lf 129206509461643) (lf 1024059)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 792729753094504590) (lf 972895731106496662) (lf 3309875)) (node (node (lf 7969822190145161576596) (lf 138553901154406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443154581) (lf 15101296856) (lf 3375481)) (node (lf 53328528793617) (lf 68723839311917) (lf 139104127639725) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 15369224222) (lf 1335435) (lf 1335435)) (lf 123705863954577) (lf 811075) (lf 134706483716275)) (node (node (lf 43433863536651) (lf 126456051843126) (lf 43433863536651) (lf 43433863536651)) (lf 12416589993) (lf 7583948877) (lf 3195139)) (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 119311441666201) (lf 3162439)) (node (lf 102815008776331) (lf 35737953558569) (lf 1892455) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 56630687948871) (lf 2040051)) (node (node (lf 96217938911367) (lf 128655343566906) (lf 96217938911367) (lf 96217938911367)) (lf 129204361715851) (lf 63227757764691) (lf 3424537)) (node (node (lf 47830836371463) (lf 15435874394) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497287824) (lf 6107521051) (lf 3391835)) (node (lf 990879889489084556) (lf 101717107875993) (lf 136905372803303) (lf 102264782405656))) (node (node (node (lf 900812294115631238) (lf 16241680498) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876141) (lf 860233) (lf 13872496542763149099064)) (node (node (lf 97316510998665) (lf 133053792796736) (lf 97316510998665) (lf 97316510998665)) (lf 15906218125) (lf 14832836821) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 15705350250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3557187605) (lf 139103322218701) (lf 3539303)) (node (lf 87971601793166) (lf 3959840795) (lf 129207851638955) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 126455514972206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338427527) (lf 761933) (lf 876635)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 96218677297294) (lf 53332287348809) (lf 3473719)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 123709823844512) (lf 3506553)) (node (lf 53328528777241) (lf 1581121) (lf 8855504637150434525356) (lf 133051376877596)))) (node (node (node (node (lf 873787397950750854) (lf 133051511095326) (lf 873787397950750854) (lf 873787397950750854)) (lf 123705863938201) (lf 1859779) (lf 1099011914909499570)) (node (node (lf 87420906365067) (lf 136351656640566) (lf 87420906365067) (lf 87420906365067)) (lf 8560118009301034123400) (lf 7584096335) (lf 3293443)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 136903762026649) (lf 3440975)) (node (lf 1286173) (lf 66524279136297) (lf 1612345848116068390) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 1400995) (lf 127007486189767) (lf 1990887)) (node (node (lf 6420178585566483398790) (lf 138550948364346) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8633913991695749628042) (lf 133604958691475) (lf 3359007)) (node (node (lf 100615582834835) (lf 16643981402) (lf 100615582834835) (lf 100615582834835)) (lf 32439284424723) (lf 53332555817037) (lf 3440993)) (node (lf 10551681742394114621454) (lf 106115288604825) (lf 136905372803273) (lf 113259898847256))) (node (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (lf 30239724216359) (lf 13490512009) (lf 16712114361)) (node (node (lf 792713258540826760) (lf 13826023502) (lf 792713258540826760) (lf 792713258540826760)) (lf 1360113478899417126) (lf 16443416725) (lf 3309867)) (node (node (lf 84628054252200188107210760) (lf 16643981413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094074901) (lf 139103053652125) (lf 3375473)) (node (lf 18144022470681) (lf 12550815898) (lf 1062978719843958954) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 136351119769646) (lf 112710479126669) (lf 112710479126669)) (lf 8486322021408760414342) (lf 13758980237) (lf 8389566557)) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 66526426882073) (lf 3277117)) (node (node (lf 50031738724379) (lf 136355683172466) (lf 50031738724379) (lf 50031738724379)) (lf 1396146124410372118) (lf 133606435250403) (lf 3416479)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 132507057856689) (lf 10940039198))))) (node (node (node (node (node (lf 155659) (lf 10603749406) (lf 155659) (lf 155659)) (lf 88521357631633) (lf 12953518240) (lf 1990771)) (node (node (lf 25839664226315) (lf 13087719478) (lf 25839664226315) (lf 25839664226315)) (lf 3825606697) (lf 1504245711217672206) (lf 139104597410012)) (node (node (lf 15944596496403) (lf 13825163342) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 66526963769369) (lf 3506497)) (node (lf 50031738740763) (lf 12282388647) (lf 860261) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 1679561) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 113262180548666) (lf 113809185431687) (lf 113809185431687)) (lf 90068884532266470469812234) (lf 7584096329) (lf 3514795)) (node (node (lf 30238247673863) (lf 131955757547606) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607913) (lf 9150593986187843240136) (lf 3342675)) (node (lf 121506572230805) (lf 66524816023577) (lf 15504007335) (lf 136349106503696))) (node (node (node (lf 9740205152083657170950) (lf 15435874339) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1384611) (lf 7896134315035445444742) (lf 1761463)) (node (node (lf 82208726765350394861289480) (lf 12885639232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094042157) (lf 5704933397) (lf 3522847)) (node (node (lf 100615582834823) (lf 128657893703776) (lf 100615582834823) (lf 100615582834823)) (lf 102816619585683) (lf 68725987057749) (lf 3162467)) (node (lf 88521357615255) (lf 9150449853405433594008) (lf 9150634525732254580904) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 13087653934) (lf 13624254603) (lf 13624254603)) (lf 88859811084653856798556166) (lf 50033081294923) (lf 1024115)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 97318524510351) (lf 1540279456911376406) (lf 3522863)) (node (node (lf 119307280490633) (lf 131956831289446) (lf 119307280490633) (lf 119307280490633)) (lf 16443154611) (lf 6510321697) (lf 3309941)) (node (lf 35736342749209) (lf 35738221977629) (lf 132507057873101) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 10603937822) (lf 1335431) (lf 1335431)) (lf 106113677910169) (lf 581699) (lf 7718199347)) (node (node (lf 43433863553039) (lf 123157516910646) (lf 43433863553039) (lf 43433863553039)) (lf 12416524455) (lf 13893157006) (lf 139104597410012)) (node (node (lf 117108257235091) (lf 126457662455886) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526737) (lf 123709622509769) (lf 3227973)) (node (lf 102814874558611) (lf 35737953558581) (lf 1908965) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 8264866511433774596240) (lf 1026937276964864194) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 12483076154) (lf 96217938911371) (lf 96217938911371)) (lf 129205167038635) (lf 12396644405983100600336) (lf 3211535)) (node (node (lf 47830836371475) (lf 15033172058) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320616) (lf 6241869851) (lf 3490135)) (node (lf 720662262378037388) (lf 106115288719529) (lf 66528037642343) (lf 10939990040))) (node (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 598087) (lf 1693419988130267224)) (node (node (lf 88520417992841) (lf 126456722931776) (lf 88520417992841) (lf 88520417992841)) (lf 15906218155) (lf 7852433429) (lf 3260709)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 68725987057693) (lf 3424615)) (node (lf 720663361889681550) (lf 4094124083) (lf 130307900334283) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 123156980039726) (lf 11476885643) (lf 11476885643)) (lf 127005338443943) (lf 927853687049044106) (lf 942187)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 1777753) (lf 3326259)) (node (node (lf 7969822186296669536392) (lf 131957099724906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1098979476296319124) (lf 123709823844512) (lf 3424633)) (node (lf 53330676293663) (lf 68723839311901) (lf 139104396091597) (lf 126454307012636)))) (node (node (node (node (lf 1597579) (lf 126454441230366) (lf 1597579) (lf 1597579)) (lf 123708011454623) (lf 1630403) (lf 16309313747)) (node (node (lf 25840603750407) (lf 128655075131446) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 5302231057) (lf 3227907)) (node (node (lf 117110136316053) (lf 136353267253326) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 136903762043033) (lf 3293511)) (node (lf 711654513434574986) (lf 35737953558553) (lf 57731273252903) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 13825064995) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 98530627489893313900199942) (lf 2040039)) (node (node (lf 113810124955783) (lf 131953878499386) (lf 113810124955783) (lf 113810124955783)) (lf 129205167022219) (lf 63228026216531) (lf 3490073)) (node (node (lf 47832447049751) (lf 15704342618) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827363070096) (lf 12765561280206010400794) (lf 3539291)) (node (lf 990879889489035404) (lf 106115288703129) (lf 132506789404873) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 16643981347) (lf 1138699) (lf 1138699)) (lf 1876149) (lf 7047159881) (lf 1693419987324829752)) (node (node (lf 97317584773257) (lf 136352327729216) (lf 97317584773257) (lf 97317584773257)) (lf 1062946280693907596) (lf 16443449557) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 16107044965) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852171315) (lf 123709890863261) (lf 3211625)) (node (lf 87971601760398) (lf 3959775259) (lf 129758144512202) (lf 10940022812))) (node (node (node (lf 15944059559947) (lf 128654538260526) (lf 15944059559947) (lf 15944059559947)) (lf 6715398561535624495238) (lf 893005) (lf 876603)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 66526963769431) (lf 3506487)) (node (node (lf 17044376608779) (lf 133057014022256) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828646) (lf 1859683) (lf 3539321)) (node (lf 35736342732817) (lf 35738222010417) (lf 9298240007367613317292) (lf 136349911810076)))) (node (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (lf 106113677893777) (lf 11953940565911115726914) (lf 2007157)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 1400875) (lf 6510206993) (lf 3326211)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 136904298930377) (lf 3457359)) (node (lf 51131384569883) (lf 66524279136281) (lf 1612345298024710182) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 737315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466531) (lf 113812943986823) (lf 1990871)) (node (node (lf 7600770206283894702214) (lf 12885450816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1417261) (lf 963886882651390098) (lf 3408159)) (node (node (lf 118207768879251) (lf 16912449626) (lf 118207768879251) (lf 118207768879251)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3473761)) (node (lf 1288047087694594070) (lf 136902151184553) (lf 136905372803241) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 100067235512366) (lf 2885902347) (lf 2885902347)) (lf 30239724199943) (lf 15638143177) (lf 136905641238745)) (node (node (lf 792721505079378060) (lf 14362001475) (lf 792721505079378060) (lf 792721505079378060)) (lf 1360113478899417102) (lf 1761367) (lf 3359023)) (node (node (lf 101715094462613) (lf 16644874360) (lf 101715094462613) (lf 101715094462613)) (lf 7852236853) (lf 1008927826794610844) (lf 3441009)) (node (lf 18144022470673) (lf 12550750362) (lf 129207784521898) (lf 105563585773596))) (node (node (node (lf 918820095555379338) (lf 138550143057966) (lf 918820095555379338) (lf 918820095555379338)) (lf 8486322024707295297670) (lf 15906611405) (lf 8389566525)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 66526963769429) (lf 3350935)) (node (node (lf 32437673615379) (lf 138554706460786) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 8634112179769926238370) (lf 3383707)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 16175169768) (lf 95668115193886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087522846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910173) (lf 12953452704) (lf 7852679267)) (node (node (lf 25839664226311) (lf 113261912113206) (lf 25839664226311) (lf 25839664226311)) (lf 3288670217) (lf 13893189830) (lf 16980541676)) (node (node (lf 29139004497941) (lf 123159127523406) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 123709622509781) (lf 3522881)) (node (lf 87421711769747) (lf 12282388631) (lf 893029) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 123708011454617) (lf 1745097) (lf 139104664576181)) (node (node (lf 96217938927759) (lf 117660227125306) (lf 96217938927759) (lf 96217938927759)) (lf 102816082665643) (lf 6510157841) (lf 3547567)) (node (node (lf 47830433718279) (lf 133055269191766) (lf 47830433718279) (lf 47830433718279)) (lf 132503030800529) (lf 8265118743802991411352) (lf 3359063)) (node (lf 121506572230797) (lf 66524279021593) (lf 15503777959) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 15436374118) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 8486430125394151096454) (lf 1117025763931635894)) (node (node (lf 79724190736521) (lf 123158187999296) (lf 79724190736521) (lf 79724190736521)) (lf 7315365933) (lf 7852466261) (lf 3178789)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 133603213631667) (lf 53332555767837) (lf 3309923)) (node (lf 88521357615247) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 113261375242286) (lf 10403045515) (lf 10403045515)) (lf 88859811120682653817520134) (lf 99740291233316286277107722) (lf 1024107)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (lf 97318524477583) (lf 1540278906820018198) (lf 3162419)) (node (node (lf 6789122479188201341064) (lf 133056342933606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622741) (lf 1585320401323098144) (lf 3342709)) (node (lf 53328528793625) (lf 68723839311925) (lf 132507057873069) (lf 10469720092)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (lf 123705863954585) (lf 614467) (lf 16443662563)) (node (node (lf 25840603750411) (lf 12214640694) (lf 25840603750411) (lf 25840603750411)) (lf 11342766217) (lf 113813011087502) (lf 3162371)) (node (node (lf 99516339626131) (lf 128656685744206) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 123709622509721) (lf 3293509)) (node (lf 102814874558603) (lf 31339772813337) (lf 1941733) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 8265006124671490523280) (lf 1630279) (lf 9298276040563618513076)) (node (node (lf 113810124955787) (lf 15369453626) (lf 113810124955787) (lf 113810124955787)) (lf 102816082649227) (lf 1728595) (lf 3244303)) (node (node (lf 47832446984211) (lf 827482) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 6107586635) (lf 3539287)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 66528037642313) (lf 95667712540696))) (node (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 1876137) (lf 7047028807) (lf 1693419988130267192)) (node (node (lf 97316511015049) (lf 128655746220096) (lf 97316511015049) (lf 97316511015049)) (lf 11879686285) (lf 14564368595) (lf 3309861)) (node (node (lf 118208171532423) (lf 15435874405) (lf 118208171532423) (lf 118208171532423)) (lf 3825639475) (lf 139103322218709) (lf 3457383)) (node (lf 720663361889681550) (lf 4094124059) (lf 130307900334251) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 11677769774) (lf 13624369291) (lf 13624369291)) (lf 100616656707719) (lf 8634004080183119200394) (lf 942171)) (node (node (lf 3422773267) (lf 15704342595) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 53332287348821) (lf 3359031)) (node (node (lf 7969822190145161576584) (lf 133056611369066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 15101296800) (lf 3449251)) (node (lf 18143888220177) (lf 95509714830349899919687724) (lf 139104396091565) (lf 128653330300956)))) (node (node (node (node (lf 1335443) (lf 128653464518686) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 1663171) (lf 16309313715)) (node (node (lf 43433863667727) (lf 131953610063926) (lf 43433863667727) (lf 43433863667727)) (lf 15637815465) (lf 6510207049) (lf 3260675)) (node (node (lf 954862087250813074) (lf 138552290541646) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783057) (lf 136904298930389) (lf 3342667)) (node (lf 837755303000948874) (lf 66524816023607) (lf 1612345848116297798) (lf 9664413712))) (node (node (node (lf 11208417415) (lf 13825761358) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 98531217785703672605851654) (lf 2040023)) (node (node (lf 113811198697607) (lf 133053390143546) (lf 113811198697607) (lf 113811198697607)) (lf 6862972516324592599178) (lf 50033618214931) (lf 3522841)) (node (node (lf 47832446984199) (lf 16107044954) (lf 47832446984199) (lf 47832446984199)) (lf 1466419) (lf 1810525) (lf 3318163)) (node (lf 1302559) (lf 136902151184565) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 2885787659) (lf 16644333688) (lf 2885787659) (lf 2885787659)) (lf 1026919682631073954) (lf 14564270279) (lf 16712114409)) (node (node (lf 6493974569610265067656) (lf 138551351017536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 16443482325) (lf 3162411)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 139103322218653) (lf 3244397)) (node (lf 87421510402190) (lf 102816351084699) (lf 129758144512170) (lf 95667980976156))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 8486322024707362447522) (lf 14832738507) (lf 745531)) (node (node (lf 10403094675) (lf 16241279043) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 53332287348761) (lf 3522871)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 63229100089443) (lf 3187075)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 1974385) (lf 138548935098396)))) (node (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 123705863938193) (lf 1646787) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 105565599039546) (lf 113809185431691) (lf 113809185431691)) (lf 58827026571307) (lf 7583948817) (lf 3350935)) (node (node (lf 30238247673875) (lf 15369683030) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607917) (lf 123709622395033) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 35737953542169) (lf 15638257891) (lf 128652524994576))) (node (node (node (lf 1122313) (lf 1335386) (lf 1122313) (lf 1122313)) (lf 1859747) (lf 127008023109831) (lf 1990839)) (node (node (lf 7600842263877932630150) (lf 13087801408) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288703019) (lf 1089987672217763986) (lf 3440927)) (node (node (lf 87421443301511) (lf 15033213024) (lf 87421443301511) (lf 87421443301511)) (lf 102816619602099) (lf 53332555816989) (lf 3490145)) (node (lf 1288047087694594062) (lf 136902151184537) (lf 132506789159081) (lf 10201284632))) (node (node (node (lf 5033517067) (lf 102266258800686) (lf 5033517067) (lf 5033517067)) (lf 56628540203047) (lf 14564270217) (lf 136905641107641)) (node (node (lf 792721505079378056) (lf 14362894422) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360113478899384334) (lf 48934106587159) (lf 3440943)) (node (node (lf 119307280507029) (lf 16912449637) (lf 119307280507029) (lf 119307280507029)) (lf 7852171285) (lf 1135028616360984732) (lf 3457393)) (node (lf 35736342749213) (lf 102816283967642) (lf 1941613) (lf 10469531676))) (node (node (node (lf 918828891648401546) (lf 102266795671606) (lf 918828891648401546) (lf 918828891648401546)) (lf 1384489) (lf 14832738445) (lf 8389369917)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 53332287332377) (lf 3375425)) (node (node (lf 50029859659795) (lf 138555109113976) (lf 50029859659795) (lf 50029859659795)) (lf 12416639155) (lf 8929260084949279064226) (lf 83572547584016)) (node (lf 53330676293657) (lf 106115288670369) (lf 132506990739632) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 113260301500446) (lf 1138823) (lf 1138823)) (lf 123705863954589) (lf 106115221553312) (lf 7852679251)) (node (node (lf 25840603766799) (lf 117659958689846) (lf 25840603766799) (lf 25840603766799)) (lf 7046832169) (lf 113813011087502) (lf 16980541660)) (node (node (lf 46731190542357) (lf 13825253454) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 136903762043093) (lf 3547567)) (node (lf 87421711769739) (lf 828762948696850582) (lf 958565) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 123708011454609) (lf 1745101) (lf 139104933028053)) (node (node (lf 113810124972175) (lf 12482986042) (lf 113810124972175) (lf 113810124972175)) (lf 129204361732267) (lf 7583899665) (lf 3260681)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 9150562459341049888920) (lf 3424599)) (node (lf 121506840682637) (lf 106115288719541) (lf 1044962122311188646) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 15704342563) (lf 92919001325703) (lf 92919001325703)) (lf 1482915) (lf 8486466154191170060422) (lf 2039929)) (node (node (lf 88520417992845) (lf 12885729344) (lf 88520417992845) (lf 88520417992845)) (lf 11879686315) (lf 7852499029) (lf 3195173)) (node (node (lf 100615985488019) (lf 133055940280416) (lf 100615985488019) (lf 100615985488019)) (lf 133603213598867) (lf 68725987057741) (lf 3342691)) (node (lf 88521357582479) (lf 9150449853405433495704) (lf 1925227) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 117659421818926) (lf 11476787339) (lf 11476787339)) (lf 100617059377319) (lf 129206509478091) (lf 1024091)) (node (node (lf 1812127763) (lf 1876163) (lf 1812127763) (lf 1812127763)) (lf 96218744414351) (lf 14430036119) (lf 3277107)) (node (node (lf 7969714099905612644488) (lf 136354877866086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443187381) (lf 123709890961569) (lf 3252619)) (node (lf 35736342749201) (lf 35738221912093) (lf 139104127639757) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 10604027934) (lf 1204363) (lf 1204363)) (lf 106113677910161) (lf 680003) (lf 16443662515)) (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 15637749927) (lf 6510207053) (lf 3187075)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 136903762043081) (lf 3342661)) (node (lf 102815008776339) (lf 66524279136309) (lf 2007269) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 56630687899719) (lf 9150688575524852891828)) (node (node (lf 113811198697611) (lf 126456320278586) (lf 113811198697611) (lf 113811198697611)) (lf 129205167055019) (lf 50033618231379) (lf 3457297)) (node (node (lf 30238650327047) (lf 1876058) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497320592) (lf 6107586587) (lf 3359067)) (node (lf 990879889489084564) (lf 136902151184567) (lf 108807456308923179341512744) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 16241279011) (lf 110512261243017) (lf 110512261243017)) (lf 1482925) (lf 729161) (lf 1693419988130136120)) (node (node (lf 97317584773263) (lf 131954281152576) (lf 97317584773263) (lf 97317584773263)) (lf 15906250925) (lf 14832804051) (lf 3326245)) (node (node (lf 7895918115861830975622) (lf 15704342629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074931) (lf 123709890928797) (lf 3506535)) (node (lf 87971601793174) (lf 3959840811) (lf 130307900137643) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 15369355310) (lf 13624500363) (lf 13624500363)) (lf 127005875364007) (lf 1053954476615417994) (lf 942139)) (node (node (lf 5570256915) (lf 15705071722) (lf 5570256915) (lf 5570256915)) (lf 96768768655502) (lf 66526426882133) (lf 3424567)) (node (node (lf 7969822190145161560200) (lf 136355146301546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772698647) (lf 15101264032) (lf 3473785)) (node (lf 35736342732825) (lf 95509714816837451367415836) (lf 139104127393965) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 131951999451166) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 1728707) (lf 16309182643)) (node (node (lf 81605370651179753903570950) (lf 133053121708086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637881001) (lf 7583948873) (lf 3285391)) (node (node (lf 954862087519248530) (lf 14362034262) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607919) (lf 123709622493337) (lf 3359055)) (node (lf 837756402512576650) (lf 31339772715033) (lf 1612345848116297766) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 118211393167559) (lf 2039991)) (node (node (lf 113811198828687) (lf 136351925076026) (lf 113811198828687) (lf 113811198828687)) (lf 8633859947400709554314) (lf 102158438020455122562727954) (lf 3391773)) (node (node (lf 87421443301523) (lf 16241279066) (lf 87421443301523) (lf 87421443301523)) (lf 63225610018867) (lf 53332555817045) (lf 3375457)) (node (lf 17044242358287) (lf 136901614280857) (lf 128108608430249) (lf 13087473688))) (node (node (node (lf 1812062219) (lf 16912449571) (lf 1812062219) (lf 1812062219)) (lf 1368103) (lf 15638012103) (lf 16712114393)) (node (node (lf 720655664502898824) (lf 13825065027) (lf 720655664502898824) (lf 720655664502898824)) (lf 25841409253391) (lf 14832803989) (lf 3244331)) (node (node (lf 84628054252200188107210772) (lf 16242221170) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852204085) (lf 139103053717661) (lf 3285391)) (node (lf 1318945) (lf 12550815914) (lf 129758144315562) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 133052584837166) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 15906480331) (lf 2072701)) (node (node (lf 12013707411) (lf 16241942642) (lf 12013707411) (lf 12013707411)) (lf 62125695688749) (lf 66526426882121) (lf 3244349)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 1657386792527921200) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 123708011454621) (lf 1679555) (lf 112434676543674628493180980)) (node (node (lf 87420906365063) (lf 12482797626) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 7584096333) (lf 3449251)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 136904298930329) (lf 3539279)) (node (lf 121506840682651) (lf 66524816023605) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 434221) (lf 118211393151111) (lf 1892567)) (node (node (lf 7600842271574514024582) (lf 113262583201856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094009387) (lf 1744981) (lf 3473695)) (node (node (lf 100615985504407) (lf 15369764960) (lf 100615985504407) (lf 100615985504407)) (lf 102816485367955) (lf 51133398229021) (lf 3514795)) (node (lf 1288047087694561294) (lf 136901614182553) (lf 136904835670185) (lf 123155503644696))) (node (node (node (lf 9597722763) (lf 105564793733166) (lf 9597722763) (lf 9597722763)) (lf 56628003266567) (lf 1044953874296258696) (lf 136904835801273)) (node (node (lf 792721505079361672) (lf 737347) (lf 792721505079361672) (lf 792721505079361672)) (lf 1360112928808026126) (lf 1540279456911474758) (lf 3457327)) (node (node (lf 119307817394327) (lf 16913309820) (lf 119307817394327) (lf 119307817394327)) (lf 12416622771) (lf 1843297) (lf 3482023)) (node (lf 53328528793629) (lf 35738222026781) (lf 110016824868412175078228012) (lf 13087506460))) (node (node (node (lf 918828892453707914) (lf 105565330604086) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288670247) (lf 15906480269) (lf 68727329366077)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 66526963769417) (lf 3440961)) (node (lf 32437673615371) (lf 12416639127) (lf 8929278099347788546210) (lf 85771570872336)) (node (lf 53330676293649) (lf 106115221553312) (lf 16175169712) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25fe17f830710bd 0x25fc3c282fd0f15 0x252424c891292ff 0x21c16d498192ea) (w 0x26163bd87489307 0x1dec35c49878dfa 0x6ec4c5c6fd1313 0x263e3b686dc931b)) (q (w 0x16ac4a449918e96 0x1dec37e49939282 0x265e03380b8932b 0x1d3432686a10edd) (w 0x1c1635287048edf 0x1db435e499987f6 0x1a8c381499b8e96 0xf624cec6c107f6))) (q (q (w 0x1db43b5499f82e2 0x19344d1c6ff1343 0x1d6a4d3c3fb134b 0x22a23adc76b0eda) (w 0x144421549a98306 0x26ae3bd86da8a23 0x6fc4d6c9890ed1 0x1dac3b68738935f)) (q (w 0x26ce2d5864a9363 0x1da24dac9890e6d 0x20424449b78ef6 0x1a7c3b5864e9373) (w 0x26ee3bd87368ed7 0x1e6a4dec9850ed1 0x1e024dfc9630952 0x1b324e0c8170952)))) (q (q (q (w 0x106c120870d0e6a 0x2716350874c9387 0x1bb236dc9950db5 0x1dbc2cb4995936e) (w 0x105420c85d28edf 0x271e3bd8758936f 0x1c940de852f09bd 0x19424446b98d72)) (q (w 0x272e23384889393 0x122a4e6c6a50d85 0x1d9c3aa49cf8146 0xbc22efc5df0d92) (w 0x97416c4755855e 0x274e254893493a3 0xfea4eac9ab0eb1 0x14f43f749d785fa))) (q (q (w 0x1d7c35f49d9926a 0x10b424549db8dbe 0x277e1ef87e493bb 0x229a4f0c13d03a5) (w 0x6f24f1c6710ce6 0x79c3cb49e58306 0xd1c00c49e783d6 0x10f449849e98476)) (q (w 0x8440e949eb922e 0x1b963ba86e493db 0x1d224f7c39506e5 0x1d6c2fb4749938e) (w 0x276c0de49c78ca6 0x79408f81be93e3 0x27d6165868493e7 0x17ea4fbc21303a5))))) (q (q (q (q (w 0x1d9c38549f98bc2 0x27ee2f085d28e17 0x27f61fc898b037d 0x15ba4ffc3b304a9) (w 0x147c2b74a018a3a 0x281605b81d09407 0x281e46e88390031 0x282642d80b71109)) (q (w 0x1cf2505c3b102c9 0x2836381873d8e7e 0x101a38dc75f0e35 0x1cfc38e4a0f8646) (w 0x1a7e34f86ee8e3b 0x6ca397c77b0e5d 0x199c45c4a118aaa 0x20f400c4a13914e))) (q (q (w 0x62c0c6883d91c2 0x23fc00c4a15914e 0x20b400c4a1790b2 0x239400c482d917a) (w 0x20a400c48419082 0x87c50848299142 0x10ac2a8856c9423 0x28662b7851d0a2e)) (q (w 0x286e2a8854d0855 0x287634482cf0809 0x14424ffc3b913fd 0x24bc50c45098a12) (w 0x2dc481451191c2 0x2b44814a1f90d2 0x1a8436f4a21907a 0x288e38082dd0dbf)))) (q (q (q (w 0xdda512c77b0dd9 0x268c3274a27932a 0x28ae51286fc9453 0x1a8c3794a2d86ee) (w 0x28c63608377145f 0x1af4393c76d0e4d 0x1c9251ac4e31467 0x28e63b48a378ef6)) (q (w 0xde251dc69f0d79 0x54a51ec6c1145e 0x209400c4a3f81f2 0x1a9437148259106) (w 0x1b8e18484048d4b 0x23044438395124d 0x221c27988989483 0x1a8c3604a439116))) (q (q (w 0x23141ca89488d47 0x64400c46c19116 0xcec34b86e6948b 0x20e412a46978d96) (w 0x1c2420d4a47923a 0x8e411d83d69493 0x16342c786849497 0x27fe52589ff149b)) (q (w 0x21664af885904a9 0x292e1d983b913fe 0x1a76120869d0d9d 0x73a367c0ab03a1) (w 0x29460c78a4f826e 0x20e641c88dd1489 0x291620082c707ad 0x294e1ec806b07ad)))))) (q (q (q (q (q (w 0xfe252ac9ab0e6d 0xab44204a57941a 0x2b44164a5990d6 0x6440c7883c94b7) (w 0x297e15782ea94bb 0x29860c880ab03a9 0x6252dca5b117d 0x175a531c191031e)) (q (w 0x2dc0ea4a65855e 0x29a618b840094cf 0x17522efc5df0481 0x288c1fc4a6b8af2) (w 0x1c5e3bd871694db 0x15a2398c7790e61 0x27143944a6f9436 0x1bbe4c786ee94e3))) (q (q (w 0x2e24c7c31d0809 0x29ce245848500d2 0x10aa53ac413088d 0x15b4242841508ea) (w 0x29e651a81be94ef 0x278c45886751265 0x1fec53c886693c7 0x29f613782f094f7)) (q (w 0x6fa53fc5ab0b31 0x218c00c4a81933a 0x68c08b4a839042 0x62542c0f509ae) (w 0x45a41ac8d9106a 0x276c0df4a8786c2 0x8dc13b4a8985ba 0x2a2e19e83d684ef)))) (q (q (q (w 0x1d72546c45b0c01 0x13cc43c4a8f8d42 0x15044954a9190ce 0x10122a0c7e71296) (w 0xf0c1e28a938522 0x122a54ac3670cb2 0x16a430044418882 0xf1c12583c2952f)) (q (w 0x92412783c48787 0x2a6617d83fa878f 0xca24eac9d50bed 0x12a43ca4a9b8522) (w 0x121254fc935153b 0x24c2550c413082a 0x2a964448aa384ba 0xa6c553c33507ad))) (q (q (w 0x2aae25489229553 0x2ab631f863b12c9 0x247c557c6391249 0xdc2454aad955a) (w 0x2ace1af83d89563 0x1a3255ac6ef05bd 0x143628ab78eea 0xa741508ab98482)) (q (w 0x1ffc0538788853b 0x27c3ca42a19146 0x140c3274abb94ba 0x259c31f8926957b) (w 0x18cc31a891e957f 0x18d44924abf957e 0x249a561c6311583 0x2b1656189790c76))))) (q (q (q (q (w 0x2b1e443863d1249 0x2b1c321863b112d 0x1a3c3468004958f 0x1a3e01c848a8d1b) (w 0x2b261bb89950ca5 0x1f32565c68f05e1 0x9d2566c393072a 0xe5442f4275846e)) (q (w 0xe6c3274acf90b6 0x2af61cd8abc95a3 0x15f2569c25d0b35 0x74a56ac23d0b12) (w 0x1a843784ad78166 0x1ac03685da95b3 0x2b762ee85d495b7 0x2b7e03380690bb5))) (q (q (w 0x2b861fd8a2b13dd 0x243a571c39507f5 0x16ac3294ae58952 0x2ba62f085d495cf) (w 0xbb2350c6a10e01 0x1a843ae4aeb855e 0x186c34346a187f6 0x2bb62e786888ebb)) (q (w 0x1f22577c5e10d05 0x12a440b4af18952 0x2bd61ca880095e7 0x2bde31b8635110d) (w 0x2be6035806703a1 0x15f257dc4a90f25 0x15f257ec6330c62 0xb6a57fc63d0c82)))) (q (q (q (w 0x134c31749d593aa 0x2c0e51583749603 0xa241764b0587ee 0x1d3656c874c960f) (w 0x100256cc61b0d09 0x10e42454b098756 0x2c362ee86889617 0x1a22587c5b30bf5)) (q (w 0x186c3274b1189aa 0x2c5610981ce9627 0x2c5e05980b71505 0xa624f0c0b313c1) (w 0x1e7a58cc45908ae 0xbf458dc87505f6 0x25fc58d4b1d85aa 0x2c7e1cd88d29637))) (q (q (w 0x19323a5c76d0e95 0x289e1cd85ab144e 0x1222590c4d10855 0x2cc52d4b23816e) (w 0x12743c54a5b917e 0x17fc14a85c2964b 0x142c2154b278bf6 0x81c2b64b298a0a)) (q (w 0x2cb637782d89657 0x10aa597c51b0855 0x1da45894b3188aa 0x2cce27c864e9627) (w 0xcbe1988249065d 0xcc62cc874d06ed 0xbc23a6c61b0c99 0x2dc2464b358562))))))) (q (q (q (q (q (q (w 0x1edc3d58018966f 0x2ce634f83748f57 0x92c127832d0809 0x1455b87089677) (w 0x90c00c4ab78836 0x100c14883c48487 0x2640e84b3d880a 0x2d0624e8934967f)) (q (w 0x1a0a5a1c49d1245 0x2cb41bc4b4589a6 0x26410881d0965b 0x15ee2c4857a968f) (w 0x136126804d0855 0x216a52bca570ac9 0x127443a4b498c7a 0x2d3631d88669697))) (q (q (w 0x15925a7c20d14a1 0x21c3c34b5189ea 0x9025aac85b16a7 0xd4c30486978d2e) (w 0x2d6633a893496af 0x2d6e0dd8a3309c1 0x6ec4dac9b50ac9 0x2d7e09081ba96bb)) (q (w 0x5625b0c2270ad9 0x15f201fc03f074a 0x6fa1d2c63b0c7e 0xfda2bec3751476) (w 0x28a41fb4b6387d6 0x2d9e19185fc96cb 0x6ea5b4c5b10c01 0x85c2014b6b8306)))) (q (q (q (w 0x106c385872096db 0x12bc55b44ab8956 0x145c215470b896a 0xbcc54b47218a3a) (w 0x2a5e1d183fb0ca6 0xf5a28ac515165d 0x2c1c1784b2f86c6 0x272603689c8960f)) (q (w 0x1e125b7c20903a5 0x199c4344b718952 0x2dd6333887a96e7 0x2dde04c82090395) (w 0xdd4517ca2f0e55 0x21725bdc4e316f3 0xcd41ba4b7d87b2 0x2e0651d837496ff))) (q (q (w 0x178443d4b838376 0x21d25c3c667170b 0x14bc2704b85970a 0x1b0c39281bb1713) (w 0x1d0439b87070ef6 0x138451981be8d87 0x2e3624c88749717 0x2e3e333887b0bc2)) (q (w 0x28d60998a350375 0x165433385ab1709 0x15345ba4b858e9e 0x2e4e33a885c9723) (w 0x188c5cacb7310f5 0x1c3e387841a972f 0x217a5ccc56910d5 0x26f43294b9b8746))))) (q (q (q (q (w 0x21c443a85ab0b2a 0x1bb64dd86ec973b 0x12124ddc2251431 0x2e7e431863b088e) (w 0x2e145d0c73f0e55 0x15a25c2c13309c6 0x15ba5d1c4d309aa 0x286c3434ba58446)) (q (w 0x176c16585f3174f 0x84c28b856e9753 0x1fec1cd8acf0f5a 0x2ea42b98b85173a) (w 0x21c4213886310de 0x10c45d18b8710b6 0x18c45c7886b10f2 0x2e7c432863b10ce))) (q (q (w 0x2ea631e887110d2 0x2ea42758b910ad1 0x2e7c4328b8f10d6 0x12644324b8f90d2) (w 0x21744f484691723 0x21ec2f088750cea 0x21a4431886b16e6 0x2e3c2e58b970c32)) (q (w 0x1bd638386f48b97 0x199c5c7cba710f5 0x21a4431886f0b96 0x2a445cc45cb972e) (w 0xcc2424b9f89d6 0x21d45c88ba78912 0x21a42e58b8710d6 0x2ea610781d29723)))) (q (q (q (w 0x2e745c28acf0ff6 0x10b401b87450aee 0x28c386848b0e6a 0x12a424f87850836) (w 0x21b440f88610946 0x21d442d88710b8e 0x2e442358b87170b 0x180c431886b1522)) (q (w 0x18f400384bf084e 0x172c318887910ce 0x7022e5c63b10d2 0x8942014b879712) (w 0x74c01381669713 0x2dcc5c74b91827a 0x2e5c2e5886310de 0x2dce27585688b97))) (q (q (w 0x172a5c7c3230801 0x1bd41bc45cb8c72 0x1e1405387fa9757 0x12145d38446975b) (w 0x2ebe2758564888f 0x172c21585e716e9 0x172e434886f10c6 0x21d424c8b8510c9)) (q (w 0x2ece09981ba9763 0x88c5dac49d0f09 0x1d0c3ba8708976f 0x125c30e85770836) (w 0x1da43a789b30b2a 0x1c94395877b0e7e 0x187621885ab09be 0x187c38687350ec5)))))) (q (q (q (q (q (w 0x127c1ab87098836 0x1da4251864b0ca6 0x16ac2ca472b8b56 0x1876248861c9773) (w 0x18725ddc5e11729 0x111c43d8865173e 0x218423b85e708f6 0x171c431886d103e)) (q (w 0x21d443c886710e2 0x11a45d880188c3b 0x218c41082cb0bb6 0x645318b76903f) (w 0x1fec42e8b8516e2 0x49c09986750f5a 0x1dec39284e10232 0x207c2f986770e56))) (q (q (w 0x2184548849910ca 0x218c437886d1042 0x21e443a886710b6 0x8943d6472590e2) (w 0x1cae42d8acf0736 0x133c43487251731 0x10ac25f84b9099a 0x180c431886f0c3a)) (q (w 0x18e42e58613095a 0x2eec318863b0c7a 0x133623384468973 0x4843d645cb8856) (w 0x1c3420d461389c6 0x1876109856e8837 0x1c360f581ff1759 0x7a442f83270f09)))) (q (q (q (w 0x4cc1ba472583d6 0x20865938874903f 0x17542e9806f08d5 0x194c4d183f694c7) (w 0x188c2a6868296e3 0x2e7e099885a970b 0x15ba392c7250bfd 0x122a5d6c56d09a2)) (q (w 0x1a1443d4bb18166 0xf625ddc4b90cce 0x2eec4344bbd8312 0x2dcc2a88b749777) (w 0x1dec04486b896e7 0x88c3b487fb0f0a 0x75c29389b3041a 0x15b42b4843116e6))) (q (q (w 0x172c23a886510d2 0x21bc43a8ba30856 0x21e4433887110c6 0x18342e9861b0c62) (w 0x2c9c25c863b1776 0x1ae625c863110de 0x21942338b970855 0x2084431886f0932)) (q (w 0x18342e986b910d6 0x18c425c886f1776 0x16c42fd44b98c72 0x1ae604481bc8b63) (w 0x2b523bdc39307f5 0x3dc54348218832 0x15ee11e857a950f 0x9ea139c23704e5))))) (q (q (q (q (w 0x105c25d427b846e 0x18be2c7862e8977 0x110a2bfc23d0afd 0x8ec1a444438826) (w 0x105e20b84bc8693 0xada15ac2390569 0x105423542b78472 0x9e611b827888d7)) (q (w 0x18b2222c4130889 0x8e415c44bd8b1e 0x11be20a846e8573 0x11b22f8c58d0be1) (w 0x162c2e0446d882a 0x17162c585c48b83 0x170a2f9c58d0be5 0xfc458d45c38b16))) (q (q (w 0x2b560568b168c5b 0x2bf2580c58f1601 0x8f457f4afd847a 0xe9611e83a495ff) (w 0x187a2d7c5830b5d 0x1034232461f8b0e 0xa8e11882a288cb 0x98219dc2330675)) (q (w 0x103c25b4261845e 0x9961178264896f 0x10d2131c22f04c5 0x102c21944358816) (w 0x15de11a85768867 0xa7258bc58716ad 0x103c385429d8462 0x29de2118a768e17)))) (q (q (q (w 0x1234cc6990009 0x1a44002469b8d36 0x1a4e34980048d23 0x902002c6950009) (w 0x1b1c12046958d8a 0x1b1e36482408d8b 0x902364c6cb0481 0x1de435b42418d9a)) (q (w 0x1ac63b686b08d6f 0x1aca357c75f0d5d 0x1c1c35a46b38e7e 0x1b2e3ba87428d6b) (w 0x1b52366c7750e21 0x1ddc34846d58eea 0x1b163bb86c48d23 0x1b1a349c7670d25))) (q (q (w 0x1d5c35346c78ece 0x163ab80048d4f 0x1aa2364c7570d91 0x1cd438946a98e6a) (w 0x1a6639a86988e0f 0x1b4a20dc7350835 0x1bec37546d38df6 0x1a6e37d869a8dd7)) (q (w 0x6211bc2370031 0x8f400c4247848e 0x8e611c8018847b 0x6211dc23b0031) (w 0x20bc00c4245848a 0x1c463fc80188df7 0x62389c8450031 0x213400c473590a2)))))))) (q (q (q (q (q (q (q (w 0x1d0e3e980188e7f 0x623abc8550031 0x1e0c00c475f9092 0x2e00582548033) (w 0x952008c01104a9 0x20c412a4015802a 0x1604208857684ab 0x160620c857a8aef)) (q (w 0x2bf22bfc5890afd 0x106457f47678832 0xe9620c83a48edb 0x1bea11ec4190479) (w 0x239c12a46fb8812 0x1c46402871084ab 0x1cd2389c8eb0e25 0x23cc39f473591ee))) (q (q (w 0x1d0e3ef87428e7f 0x1d7a3abc8fb0ead 0x1e3c00c475f91de 0x1dd61198b168033) (w 0x106a3bbc42914ed 0x21a23bcc4f709de 0x12e43c1c8730ce2 0x44005823a8f1f)) (q (w 0x1fe62a9856c8fa7 0x542417c47b0bfd 0x1ac15b4831805e 0x21260358192908b) (w 0x1ba2426c19307b1 0x28e427048518d32 0x5dc5d948558c9e 0x23ce3ea87fb11cf)))) (q (q (q (w 0x11ba53bc5eb164d 0x2bf6245848500d2 0x2ed21f4c3e90d39 0x8742b64aff8422) (w 0x19c15b4b178aa6 0x268e4d186529637 0xbcc2d48b5787f6 0x2a0a5b9c5ff0bf6)) (q (w 0xc7400880150016 0x100c20283b90766 0x240ca4b7590de 0x2e8e0bb8b5e972f) (w 0x21525dac67110e5 0x19b44344855824e 0x29d42454bbb90ee 0x111c2378069000e))) (q (q (w 0x2efe2f285fe888f 0x8da5e0c12709c1 0xe6c42a4bc38062 0x2f163ae864e90ab) (w 0x2f2651b8bc78ed2 0x16be36287530b5d 0x2d7a3a9c09f03a5 0x4640e94bcb83c2)) (q (w 0x2f3e1d5832c979b 0x217c3d683ad0805 0x174a5e8c1eb03ca 0x15642154bd388ea) (w 0x13445a24bd58aae 0x2f5e1b183d8968b 0x2f425ecc3270809 0x115c2fd4bd183ae))))) (q (q (q (q (w 0x2f762bc85d297b7 0x192c32983570c3d 0x138c07584b686af 0x86c20240eb89be) (w 0x2f7e1938406896f 0xfdc5f0ca0d0ac9 0x2f9630389b297c7 0x6ea5f3c3630c5d)) (q (w 0x18342ea4be9939a 0x298c306868497d7 0x2e3424088630bc2 0x19b443b84b90846) (w 0x19c4439866710f6 0x116c4fc4b8d90d2 0x216c1cd837497db 0xf6a5f7c335068a))) (q (q (w 0x2fce1598bf1831a 0x184e275851d0c25 0x17ca5fac27f0d39 0x173430c4bf78556) (w 0x176c5fb85d297f3 0x2fee15583da97ef 0x20825fecbed0add 0x27e453185b38b66)) (q (w 0x2ff45da4a638bc2 0x21ac5dd878f10d2 0x9825ffcb95171a 0x1b4c1828127024a) (w 0x1d1c1fd84e30b32 0x15dc3828a37130a 0x194c5ce87730ed2 0x21c42d581ef0746)))) (q (q (q (w 0x49c5a4412590ea 0x194c3b48a3709c6 0x49442f84030712 0x18e443885ab0862) (w 0x142c28e88670f5a 0x21e4338856f09d6 0x21a42aa87d50c06 0x21ac5dd878f0ada)) (q (w 0x2ffc43a8b95171a 0x5bc0798116824b 0x178434440f382da 0x21a4338887304c3) (w 0x2edc4354bff972a 0x2e625dbc125171a 0x89c5cd4b99971a 0x2243b487850ca6))) (q (q (w 0x10c43098a7b146e 0x1fec09081d70b56 0x2ffc43a84eb15fe 0x142c4338879024a) (w 0x1e3c5cc851d0f5a 0x184e5c6886b1776 0x184c53dc63910e1 0x17845b946139776)) (q (w 0x75c27c8b4b15ff 0x2e54434867110e6 0x217c1d182110f0a 0x8343d688790426) (w 0x2d345c6886b024a 0x1cac1fd4b4b9776 0x17fc31e86fd05e6 0x21d435c85e11312)))))) (q (q (q (q (q (w 0x88c5db885f0f0a 0x75c5dd8879044a 0x5dc3388873024a 0x15543ea8b4b0ff6) (w 0x2e34435861310d2 0x10c453d46b9972a 0x2d7c35e872709c6 0x1ae43d684f90242)) (q (w 0x4940eb8bbb10f2 0x1f545a587fb02ee 0x21ac30988690aaa 0x2eec5a68b95171a) (w 0x184e2f185fa824b 0x141e28785070855 0x143e29085190855 0x1a1a35cc5e90d11))) (q (q (w 0x3fc1a448738c52 0x166253dc3d707b6 0xb1c1944b4b8b52 0xf861f08a56969b) (w 0x1a125c6c11f0375 0x18c45dd4b998bda 0x1b2c34a4125824a 0x29c10181d09737)) (q (w 0x2ffe05381d0976f 0xad2600c4670855 0x2745414c038596 0x17a43424a838146) (w 0x2f0627a8bc0980b 0x2dd45b6820b11e5 0xdc016816a91e7 0x179c3444b7594ea)))) (q (q (q (w 0x1212604c42b180f 0x26c42b24c0b8872 0x3036212855a9363 0x1a72607c2210805) (w 0x6f2608c301060a 0x6fa609c7fb02e2 0x303c5674c158266 0x16744fc4c178712)) (q (w 0x86c2014c199042 0x30761d784029837 0x2c8260fc0810915 0xc6c5254c2188ea) (w 0x2e7a611c403080a 0x4640e987fb17a2 0x11a42444b9f83ae 0x165c012843288d3))) (q (q (w 0x2b5409b87ac8867 0x108c2664bd183f6 0x2fb45a2842a899b 0x4cc5b54c258bc2) (w 0x309e0c287d496d7 0x2d9a614c9c903a1 0xd1c1ee4b678b6a 0x30b62f085fe9857)) (q (w 0xe241cd88f30f59 0x23ce2fd85a90ca6 0x1fec3c28bd1039d 0x75c2ff8725064e) (w 0x309a5e8c70d10be 0x1fec3c28ad503ea 0x17fc3928bd1064e 0x1eb2386c70d10be))))) (q (q (q (q (w 0x1c9642d839b182e 0x21a43fd8133170d 0x138a5c3c081014e 0x122c5cf8bd1885a) (w 0x28dc39e8565170e 0x1dcc3b48771139a 0x12a43c287250ca6 0x18f442d812510ca)) (q (w 0x16ac31d8a9110ce 0x21e431c887110ea 0x23cc5674b878c62 0x1ce44e689a10ca6) (w 0x16a42b288690e82 0x2f6c24585fb0e1a 0x18f442d85e10972 0x21e431d8a9110ce))) (q (q (w 0x21945c387830c62 0x21ac5dd8b95024a 0x1e0e20d87628e1b 0x23ce0b8818316f9) (w 0x21ac43d853b10d1 0xd0c479487b8e1a 0x27944f9885d10b6 0x8540d748f3837a)) (q (w 0x1fec47987ad0212 0x21aa479c081014e 0x23ca4f2c70d0ac2 0x20454180a71826) (w 0x2a0e2f5868891e7 0x982139c28904e5 0x23cc2454a918a6a 0x1dcc5ce89cd085a)))) (q (q (q (w 0x1e142bb83570e4a 0x106c25486cb0ec6 0x21e422485ab1492 0x18e431884b910e2) (w 0x171c54888750c7a 0x494432886110da 0x2eec30186770a6a 0x1f5429b853910f6)) (q (w 0x21ac38688690a7a 0x165225cc869176a 0x279425c44338866 0x1c9621385f08973) (w 0x12e23c2c43b0915 0x12e6435870d0ac6 0xf622b1c4b309bd 0x12cc5c5470d93d2))) (q (q (w 0x49c1bb44b38242 0x21b650d8c0890d7 0x2bf243dc45515f9 0x23ce211845517da) (w 0x146c43c839b1691 0x27963c7851d0f5a 0x2b54548c18f07b1 0x138429781c10ff6)) (q (w 0x18f442d812717de 0x1bd451b867510ba 0x194c3b98769139a 0x18e443885ab13ca) (w 0x494432848b0102 0x1154275887510d2 0x146c285886710f2 0x2eec3c7851d0f5a))))))) (q (q (q (q (q (q (w 0x4045fc49e58972 0xf6434282b30326 0x193419a861b07ae 0x1af434f89a106ea) (w 0x21a43fd88e70266 0x2d5a3eac85b0faa 0x1eb442f897f09f2 0x1f5410682130422)) (q (w 0x1cac31c88710b56 0x217431e863110f2 0x21a431d88670cea 0x15bc0eb88751776) (w 0x12e44f285690aaa 0x1fee4348bb5172a 0x21762118c2510f5 0x1f5643487d51725))) (q (q (w 0x1eb442f84f915fd 0x1cac3ea820d0426 0x15542b781d70c7a 0x18ec43385a90ad2) (w 0x27e42dc887910ba 0x1fec3c7886310de 0x12e409288651776 0x4964348bb5172a)) (q (w 0x15bc2b6851b1435 0x1cae08f857c8973 0x17ea3c7c6250d09 0x17ea3d6c42b08f6) (w 0x196e2f586830cb6 0x16523eac2cf0d09 0x15cc2cb47fb8aee 0x219605381d290bb)))) (q (q (q (w 0x2212434c6110bb1 0x12a4445486f8936 0x21d6338889290e3 0xf8243cc4a90f0d) (w 0x126444243e18a76 0x27960c2882490f7 0xb6a567c49d1129 0x12a444a4ad58536)) (q (w 0xfac2a58a569693 0x29424d878696fb 0x226242dc85b1412 0x21bc3c34a098746) (w 0x2e2e15783dc970f 0x22125c9c06b0471 0x21ec44a4b958916 0x21be246886e90f7))) (q (q (w 0xf724f2c18713c9 0xe8c5f14b9d8566 0x1b6c16d4b9f8a06 0x2eee0548aea976b) (w 0x2fbe0be81810d31 0x153e2a9854f0855 0x223c00a80111049 0xc4172827297f3)) (q (w 0x2fe60058bf884e7 0xf6a609c0a105dd 0x2bc2464c17855e 0x2c1c13c82f0984f) (w 0x29e60908a78985f 0x30c60c4820703a1 0x1912619c0b70915 0xf5a61ac57b0c32))))) (q (q (q (q (w 0xe46194c378682 0x6440c788249873 0x175423b846a9877 0x1e0c1ab4c3d8bb6) (w 0x1e0e4478bf886af 0x2fe619083b9080d 0x101261fc3b30805 0xd1c1ec4c418636)) (q (w 0x3116333889a9887 0x11d45984c479112 0x6ba598c4890916 0x2bdc44c4c498316) (w 0xbba57bc50309ea 0x16ac5ab4c4b8152 0x169413c4b5785fa 0x194c4de85988b4b))) (q (q (w 0x1a22626c5ab137b 0x139c0a84c4f859e 0xa3c13c44e7806e 0x31461078406851f) (w 0x83c3c3821310e1 0x314e13582ea90e3 0x31561ed80ff07ad 0x315e1d983b90f05)) (q (w 0x187a62cc1770379 0x1ba43b1833b0cd2 0xc5c2ff4c5b86a6 0x317e0fa87d098bb) (w 0x273a630c0b90911 0x2bcc40649cf887e 0xd8c1a44af38f02 0x3ec017823a98c7)))) (q (q (q (w 0x319e18685fe98cb 0x8ea516ca2d07f5 0x12743cb4c6981f6 0x31b615f8ab898d7) (w 0xbc2637c2ad07b5 0x2cda638c239046e 0x28b259bc413082a 0x52441e4a2d8726)) (q (w 0x7f43de4c73829a 0x176c60185d298eb 0x31de0a481ce9807 0x1a1c342847b0ab5) (w 0x31ee36a869498f3 0x24aa63ec2fd1459 0xbf43bd4c7f8952 0x320636d82d88ef7))) (q (q (w 0xdca641c31d0801 0x1cfa642c6fd144a 0x542643c0190952 0x2502644c007001e) (w 0x115c2454c8b84ba 0x4dc09e883c991b 0x1fe63fc8720991f 0x1a22648c0b30881)) (q (w 0x128438745ef8bde 0x32560c381d09927 0x176a64bc5b90bf5 0x275264cc5d508ee) (w 0x126445f49d585fa 0x2543c04c9b918a 0x21c3c84c9d8116 0x24aa64ecc9d100e)))))) (q (q (q (q (q (w 0x126464fc94b0cce 0x328e33389029943 0x329e6508ca5922a 0x25de4bb86671269) (w 0x12644674ca19942 0x32ae33388c29953 0x29e2645cc8b1115 0x4cc2704cad8862)) (q (w 0x32c603c80de995f 0x1e2a64dcc9b119d 0x32ce462880103d2 0x2a0265ac54b0ac9) (w 0x32ac46a4cb7823e 0x37c4f38cb29957 0x4cc2be4cb983ae 0x2074333880a9977))) (q (q (w 0x205c24c8806997b 0x22fc04a8800997f 0x4400587349983 0xc240054cc392ae) (w 0xc246614cc5861e 0xc243e94cc7861e 0x2c4144cc9861e 0x74a665c8ad0022)) (q (w 0x333e09e8ccd8162 0x2c11c823705d5 0x1cfa668c2550022 0x1945e14cd38932) (w 0x332a5e1c2ed05d6 0x6441ed4ccb802a 0x335e62a8bc299ab 0xf6a668c01519a1)))) (q (q (q (w 0x33661528cd799ae 0x204400580110e21 0x18ba66dc811002a 0x20b266ec68509aa) (w 0x12a44624cdf802a 0x2c0088cde99c3 0x2c44164cdf9192 0x4dc0c781d499c7)) (q (w 0x2ac058824699cb 0x338e0558ce299cf 0x1e2c462849b117d 0x33ae4d8864e99d3) (w 0x33b60c781911059 0xaac677c37d07ad 0x3386670878a99e3 0x33ce46584311181))) (q (q (w 0xbaa67ac76d1879 0x1ae267bc2910516 0x1d4a66ec5e919ba 0x26142cb4cf98412) (w 0x33f626784ba99f7 0x319a588cb110c5d 0x17a42ea4c678bda 0xf5a680c2a719ff)) (q (w 0x2c4425e4d0386be 0x2b9624d8ae4897b 0x2c4629d853d0fe9 0x22a40c8818f1081) (w 0x341e10681d29a0b 0x342645984a90f11 0x342e48184991269 0x343649c85030f79))))) (q (q (q (q (w 0x343e454853d0fb1 0x31da688c5e10bf9 0x2ca42b74d13830a 0x31de0c78c769a2b) (w 0x2c405280ab0031 0x346624c879e9a2f 0x24aa68dc0b103a9 0x126c4724d1d8936)) (q (w 0x34861a483d89a3f 0x3482691c49b0f29 0x126c3d14d219566 0x1f942a5893a9a4b) (w 0x12a43d04b119622 0xf6a694c9731a4f 0x6440e88d2b80ce 0x74463283d89a5b))) (q (q (w 0x34be310868498cb 0x3192698c4311109 0x12a43be4c659a5a 0x34d623d85f09a67) (w 0x34de3438685055e 0x1f269cc3671a06 0x34ee0d581af08fa 0x176a69ec2af1879)) (q (w 0x18e461a4d3f855e 0x241463589449a83 0x240424d879298d7 0x2b9468c87909a87) (w 0x1572635cc6b15cb 0x150268cc423084a 0x34642b645419622 0xabc31c857a9623)))) (q (q (q (w 0x310c0808c550c32 0x34d4343457b802e 0x34e42014d198d0a 0x186431d8cfc9a6b) (w 0x304e1348c129a73 0x3516050809b0e21 0x351e189830d19b5 0x352604e80a30e21)) (q (w 0xbf46a5c5ab0bed 0xc7c1928cda9a9b 0x354630888209a9f 0x202a6a9c2270add) (w 0x1a126aac8190cda 0x19c440a4d578c52 0x355c2f08d599016 0x201c24d87809ab7))) (q (q (w 0x27e433588149abb 0x336c31888190b76 0x19d44054d5b9ab6 0x35862f086849abf) (w 0x26626afcd5f0ffd 0x116c2e24d6385e6 0x21522e2c65f052e 0x13e43d8465f89f2)) (q (w 0x13e43d74855916e 0x13e43ab4d659132 0x13e43df4d678f56 0x13d44a44d6989e6) (w 0x1eea6b4cd690f9a 0x35a449389190a06 0x1ee427a89009ad7 0x35be4e285969adb))))))))) (q (q (q (q (q (q (q (q (w 0x35c63e584f5128d 0x15ba6b9c499102d 0x11fc03e4d75841a 0x6bc0d9868900c2) (w 0x35e6390856e9aef 0x336e191831d19b5 0x12226bdc6391031 0x2e326bec42308de)) (q (w 0x108c57e4b8d83b2 0x18c4336896c9aff 0x360e19f83d89b03 0x8de11b8b371069) (w 0x279c3c081ff1019 0x36161578b2e93cf 0x1e0a6c3c06300fd 0x35e26c4c31b0642))) (q (q (w 0x43c0b74d8b8aa6 0x363e04a88849b1b 0x3632630cba718c1 0x20926c8c50f076e) (w 0x15b26c9c137027a 0x10642bf4d958422 0x1d9e2c487668aff 0xe923b6c5890ed9)) (q (w 0xeb462b43a58b12 0x279e4f38cb298af 0x2fe2659c217187d 0xe42d24bf98442) (w 0x308620a8c208b4b 0x364a6a4c0a71a91 0x543e94d93827e 0x316e3048c5a8fa7)))) (q (q (q (w 0x2e8a67cc13d19f1 0x93c66e4ba383b2 0x1dde213877699bb 0x2cc265cc1b51971) (w 0x93c69a4b3189a2 0x2df60fb8b7c9a6b 0x298a6c8c2531b21 0x1bc2354a63883a)) (q (w 0x1f4a6cbc5d30baa 0xd1c2bd47d384aa 0x298e2118a628af7 0x20825cfc1fd173d) (w 0x10026ccc5a30c2a 0x183c5f34d9b878e 0x3676036846e97cf 0x1802456c8ad1995))) (q (q (w 0x61469d4ccb8632 0x2e5a086c00f021a 0x167c1474b97800e 0xe9c200459f8072) (w 0x245424d87a49a77 0x1dfc24d87e09b3f 0x368e69d8cd09b43 0x17f26d2c4310b31)) (q (w 0x25a22fec58b0b1a 0x29d26d3c9150862 0x36a66198d7d9afa 0x1e8a6d5c1f10fb5) (w 0x244a6d6c913093a 0x12a44a04daf8936 0x30842b64db18f36 0x4fe09f81ce9b67))))) (q (q (q (q (w 0x17542e9806f0569 0x36de10284029b6b 0x1c2a6dcc0b30f09 0x2944f6470b885e) (w 0x2d4057871093db 0x36f605a8ab09b77 0x17ce2ea8c990be5 0x36fe4b285ab12f1)) (q (w 0x446e0c01518e1 0xc241878255198a 0x4400a8756998b 0x100a6e1c95b0016) (w 0x17b42ff4dc58426 0x372607c81929b8f 0xf626e5c47f00fd 0x21141ec4dcd81f2))) (q (q (w 0x37461278a8b1b9f 0x2407c8277070d 0x37561918b089ba7 0x18026ebc5ed0d11) (w 0x12f45cc4dd98b7a 0xb2c1eb4ddb8bda 0xba41bd83d69bbb 0x1e8424e891086f7)) (q (w 0x129e253841a9bbf 0x2c00880150479 0xa6c1eb45898b12 0x378e19e87d29bc3) (w 0x379654582e10801 0x198237cc6c90df1 0x1b40c94de78b52 0x221a6f4cc5507b6)))) (q (q (q (w 0x16ac3264deb9aca 0x37be1578cd69bdb 0x106420a841f17ed 0x2b2e05a8aca97ef) (w 0x20826f8c31905d9 0x2841784a7d94fa 0xc6c1908de29be7 0x37de1a283d69beb)) (q (w 0x33726fcc4bd0d09 0x1c3a6fbc2ab1bee 0x149c2b44dfb8922 0x37e4392862e9bfb) (w 0xd0c1eb47259a32 0x380656f87549bff 0x380e39282cf1bf1 0x38162f982cf0ba9))) (q (q (w 0x165a703c6651029 0x10c44034e098b56 0xee411284069c17 0x13e40938ac89c1b) (w 0x33dc2c44e0f8736 0x543d54e119a06 0x1f0c00587c30022 0x44005875e8f87)) (q (w 0x8e2709c951002a 0x20d270ac0150016 0x242400a80110016 0x242c12e88849213) (w 0x38664c882dc9c2f 0x15d4218808b0b36 0x1cd4503825d106a 0x18c431a8713090a)))))) (q (q (q (q (q (w 0x23bc31b8633104a 0x104c00682f30bc2 0x218c20a80170026 0x4c00b80190d0a) (w 0x26442cb4575801a 0x5d60ba87e490c7 0x251a4c8c4d10ab5 0x1b8439e866b0aca)) (q (w 0x36044994e1b85b6 0x229425987b09b03 0xa7c1ed88b5114e 0x32746c08e1b0536) (w 0x67c6bf8d5b024a 0x10ac22a89911b6e 0x1454343853509a2 0x18c431a84eb0a1e))) (q (q (w 0x17842f585f90cc2 0x75c2ba86850b1a 0xc9c1798a690806 0x384a14fc401063a) (w 0x330c11c8ae90cd6 0x95400a80110016 0x163c31086290b12 0x100418e8b8f053e)) (q (w 0x162c2c685fa853f 0x5d60c181748967 0x8e41eb86731159 0x540058e1304aa) (w 0x17842f680110fa6 0xa7c1dd83b50b1a 0xa7e14f86590d0a 0x22c22bac08b1221)))) (q (q (q (w 0x1eea2c5c66f0cd6 0xcc2458c133023e 0x2c420433184ba 0x624c8c011002a) (w 0x1df25c7c74303ea 0x1f426bfc1f503e2 0x221a0bcc1790306 0x360645887af0242)) (q (w 0x384e0f081e50f2d 0x264270dc0110031 0x546614991927e 0x387612e8a889987) (w 0x387e44c825d12cd 0x18f4452813310f9 0x2542414e218c76 0xdda712c4311c47))) (q (q (w 0x83c2024e278266 0xbf43508d4c9c53 0x193430285968d43 0x33fe1558cfe8c0b) (w 0x73a715c29b05b1 0xbf41fc4e2d805e 0x38c60938a2c9c5f 0x38ce1c981e307ed)) (q (w 0x24aa71ac0951511 0x21c5404e378cea 0x1bac3b24e3985f6 0x38ee1068a028dd7) (w 0x25fe58e897f119d 0x1c8258ec2910655 0x24743f1855311ba 0x78c4094e3d8a1a))))) (q (q (q (q (w 0xc542024e3f8f8a 0xe4c581877a9c83 0x390e0528df09607 0x245a722c20d1401) (w 0x9f44e14e478cea 0x39264c481ba9387 0x6f2725c26905dd 0x84c0e84e4d810e)) (q (w 0x394604388089c9f 0x281a1f2c3e507d1 0x73a1f4c1d1030e 0x394e0c48c6598ca) (w 0x1d9272ac66d122d 0x1641514c119822 0x151c2a1870e9caf 0xb6472b82dc8a87))) (q (q (w 0xe641c7869c8a8f 0x39660c48bb69caf 0x319272dc18b140d 0x17da72ec189040e) (w 0x293a33fc64d0cfe 0x28c2204a4f830a 0x398652083fa9cbf 0x245a731c0a503a1)) (q (w 0x9c45034e658cce 0x2cfe0c38b3e9ccf 0x39a60c4820518c9 0x1222735c0b1140d) (w 0x119c2eb4e6d8b9e 0x15c22f1c5e31cdf 0xa3c3004e718a3e 0x39ce17582ed0062)))) (q (q (q (w 0x1f8c73acb171af1 0x79c0ee89190f26 0x237448e81d703d6 0x2b7273bc1e30f76) (w 0x30e46174add8ae6 0x4dc0c281ca9cf3 0x16962d2848a8397 0xbba73dc3b9148d)) (q (w 0x12a448c4e7d8102 0x2402740c7931cff 0x126c4804e83893a 0x3a1e3188a409d0b) (w 0x12da744c12f0d19 0xd7c5234e8b862a 0x1014201830f0612 0x3a3e1af8a689d1b))) (q (q (w 0x2292740c20f1d01 0x1c842b84e479c8e 0x1514252870e9d23 0x19c448b4e938a92) (w 0xa3e018828e9d2b 0x3a5e4c483d10375 0x6ec35e83cb1671 0x155410c856c9673)) (q (w 0x3a6e26986869d33 0x2e2274ec6210d0d 0xd9c3434e9f8766 0x3a8e30d8dec9d43) (w 0x17fc546847b0855 0x3a260948e88951b 0x15b42a985150add 0x24c04686988aa7))))))) (q (q (q (q (q (q (w 0x3a9e31186869d4b 0x3aa64d587591a99 0x2a32755cd811011 0x40469c4a8d89a2) (w 0x276c16d4ead8c32 0x3ac618c85fe9d5f 0x3ace16382cf0bad 0x3ad6192831f148d)) (q (w 0x27e275bc3670d09 0x16d44fc4eb9852a 0x194c262861e9d77 0xbcc6164ebd8c9a) (w 0x3b066468b269d7f 0x286a761c5bd0855 0x15545954ec594c6 0x3b1e111856c9657))) (q (q (w 0x2492764c3a91b19 0x1dc0d94ecb8cc6 0xbec04582da9d9b 0x25bc332897c9d9f) (w 0x199c33289329da3 0x3b561ca87d69da7 0x24da6d7c4f31b5d 0x25ea76bc6670cc6)) (q (w 0x3b6676b893b0cda 0x3b6e4be86671271 0x2d92428c8510675 0xbec5714edd8cf2) (w 0x2fc25f0cbe115c7 0x199c3ca4edf855a 0x28ec7134ee18f4a 0x1592772cbb31dc7)))) (q (q (q (w 0x198c44b4daf9b5e 0x3ba64ed82de9dcf 0x19ac4b84eeb837e 0x3bbe05a82ee9ddb) (w 0x6f2778c0871511 0x198c19d4ef39316 0x102c20784e49deb 0x3be615781249def)) (q (w 0x214277dc2ef0249 0x3052076c23301da 0x2f0c09242339d5e 0xc0e18183fa90a3) (w 0x2e045d94bc38722 0x1be41f74efd8266 0x1be62948b5a87df 0x2c1a77fc0870465))) (q (q (w 0x12644b94f01815e 0x3c162188ad29e07 0xbc26f9c2af1be5 0x13cc2b24f07816a) (w 0x159427987a29e13 0x152c6cf4daf9b5e 0x1e822a5cdaf1b42 0x2d726d0c9110936)) (q (w 0x24c5f74daf82ee 0x3c2e279893897df 0x3c3644986651135 0x3b4c4b886711275) (w 0xa9418582ec92e3 0x3c3e03c842a9da7 0x1ea26c7cd8f0ff9 0x2072788c7af1976))))) (q (q (q (q (w 0x28243d74e079c0e 0x2c7c3d94a09959a 0x49c3d44acd959a 0x1f3a58fc4db1b02) (w 0x348a789c7bd0cce 0x6fa78acca30cce 0x3c546cf4f17812a 0x9540088e149e2b)) (q (w 0x24cc33589369c2b 0x3c6e33688d09e33 0x26d2737c5e71cdd 0x251a4dac8e70a7a) (w 0x440c94f1d8cda 0x19c44b64f1f802a 0x10546004f218cda 0x3c744954c018ba6))) (q (q (w 0x3c8e33689729e3b 0x19b47908bf30e69 0x24ce33589329e4b 0x1cd278ccf211e31) (w 0x2a0c2154f218cda 0x199c4944f2797aa 0x3cae33689249e53 0x2922796cf29122d)) (q (w 0x19c44904f2f9d12 0xe7c1f382409e63 0xbf44eb83f90742 0x24d42f089329e67) (w 0x24ce49b87950952 0x34a278dcf1b1185 0x14f46d74f358cda 0x3cde33887ec9b5f)))) (q (q (q (w 0x3ce630d853519d5 0x244279dc6711285 0x3cf624c890d0cd6 0x25ca6e7cdcf07ad) (w 0x255c6614f3f8cd6 0x240c338890c9987 0x3d063368910921b 0x1e1a7a1c66d0f41)) (q (w 0x2b8a7a2c7a3072a 0xbec7a24a0d941a 0x25aa7a3c3f907ee 0x3d044814f498cd6) (w 0x3d2e33589509e83 0x3d3607a84d9022d 0x64a79dcf3b1255 0xa041f74f4f80ca))) (q (q (w 0x25aa7a8c355057e 0x24d27a9c9350ce2 0x3c7c1ee4f239e46 0x12647914f1f9c2a) (w 0x3cde79b87e49eab 0x3d5e1ed8c550325 0x23b27acc3e307ed 0x24827adc8df0ce2)) (q (w 0x19c43ca4f5d8cd6 0x3d0e7a187949ebf 0x3d8649586751151 0x284c33a86691275) (w 0x3d8e61689349427 0x16627b2c6750f29 0x19d444445999c32 0x2f8a7b3c87d1c33)))))) (q (q (q (q (q (w 0x1dd25f1c4f3072a 0x19d44614f6981e2 0x160c3254f6b913a 0x4cc4444f6d8b0e) (w 0x377470a4f6f922e 0x28ac7134ddd87ae 0x1be629586f89457 0x3dc6287807901ad)) (q (w 0x3dce0f58a2b07f5 0x159276ec67d1db9 0x35a361c6c30df2 0x14f43f846f980ee) (w 0x3dde72a89249eeb 0x3c6272dc18d1cb5 0x37e46ee8de319ba 0x3de603b81b09bbb))) (q (q (w 0x3dee03a809d01ad 0x3df600380090325 0xf627bfcf211079 0x1f4c78f4f819bc6) (w 0xf6c16481aa9e3f 0x3e160b080de9f07 0x386e00580151c35 0x20a2765cecb1251)) (q (w 0x21f27c3c83d0cea 0x4c7c34f898306 0x3e3600b8f8b801a 0x285a7c7c10f035d) (w 0x4c00b88290cd2 0x198c45a4829801a 0x3e4e33a89389f23 0x37622a1c4950a85)))) (q (q (q (w 0x62c4204dd9864a 0x2ad41bc4f95831a 0x7dc0ff877e956b 0x3e6624c88b29f2f) (w 0x36927cdcaa913dd 0x13cc3294da584ba 0x135c0b34f9d872a 0x21d44444f9f89a2)) (q (w 0x3cc679889169f43 0xf627d1c4310b35 0x3b543f94fa58682 0x3e9e1ca89389dab) (w 0x3ea644283951225 0x3eae3c183951b85 0x24ba7cccf991145 0x61c5bb4fad8cce))) (q (q (w 0x21762d4885c830f 0x20d25bbc4991221 0xb3c06a4faf8932 0x3ece333894a9f63) (w 0x23322d8c5b11041 0x30027dac8c30ce2 0x233a7dbc42b0bce 0x3ee62d485ab13f2)) (q (w 0x3eee1eb833506f1 0x1c2e270870b09c5 0x20b27dec1df0fb5 0xb1c70a4fbf831a) (w 0x3f0e0ef87d89f83 0x162c45a867312d9 0x357660a8d5c8b17 0x293439283230fa5))))) (q (q (q (q (w 0x3f1e7ae89249f8b 0x25ea776c6631dd9 0x25b6776896d0cca 0x3bb60ef81e90efd) (w 0x24e27e4c24f1a31 0x24c27e5c96f0ce2 0x224a7e6c9610ce2 0xcb2339c87d0ce6)) (q (w 0x2f7a7e7c24b049e 0x317c3c04bdf8442 0x19a44bd4c5f9dda 0x3e4445c4eed8cde) (w 0x199c4984eed9dda 0x3f460ed87e69f23 0x3b824dac1df1369 0x19d445a4fd38952))) (q (q (w 0x7943d948b58cda 0x19d43d84fd583d6 0x19bc49b4fd78f7a 0x1ea27ecc8b5114e) (w 0x2aca7edc1eb03fa 0x19b43e54fdd8312 0x13d43614fdf8f7a 0x2a7e54f86c38242)) (q (w 0x54008800b1079 0x22bc33a89309fc3 0x1ef433887c69fc7 0x7940ef87a69fcb) (w 0x1ea40f887d09fcf 0xc9c1154fe79fce 0x258a7f4c4030802 0x140c4894feb8862)))) (q (q (q (w 0x38541eb4fed8f72 0x3f864978fe09fdf 0x22da7f8c8ad0cea 0xc6c7144ff38a06) (w 0x1eec0fd87929feb 0x1e663cc8e1a9fef 0x35fc3d381fb0efd 0x386e7f987b09aff)) (q (w 0x3fce3c98e4d1011 0x330a7fcc6650f8d 0x7ec3d44ffb8cc6 0x7943be4ffd83d2) (w 0x283a7fecffd0f02 0x199c42c4fff8756 0x240c0458794a003 0x1f240f887eea007))) (q (q (w 0x401e0c483daa00b 0x6ac0d884d70229 0x402610d8bd8822b 0x36d26edc24f1bb5) (w 0x376c4108db58bc2 0x18f47ec500b8c82 0x403e31e8ed8a01b 0x984201819f1fd1)) (q (w 0xf6470a83a71ba2 0xa7c6ed8de307ae 0x86c0c94fe9949a 0xacc2018dd3065a) (w 0xf5c1ec83a71a76 0x18dc66e8de31fc2 0x1b0c78c8641149a 0x4034807863d1fd2)))))))) (q (q (q (q (q (q (q (w 0x7940aa855f05aa 0xc841918a9ea023 0x79480883ab0802 0x404633a8902953f) (w 0x122a2ddc5bb0531 0x86c6205013813a 0x21667fd8858a02b 0x24a26e8c33d1ba1)) (q (w 0x37547f446638cc6 0x1f563ea8d189fd3 0x12647fdd0111145 0x2d665ac88b2a023) (w 0x343c4535011a022 0x18f43218f769a1f 0x355254fca9f202f 0x374c0c950198c7a))) (q (q (w 0x2a7e54f9018a037 0x9da80cc2cf0659 0x126448542778072 0x2fc61548bf0a03b) (w 0xf6a4f8c9f105b5 0x40641638689033e 0x100431e8fe9065a 0x2bc27f4c4030456)) (q (w 0xb543be8fe90646 0x403c2008a9f0abe 0x374c4244af1a01a 0x320c6f183d707b2) (w 0x175c78c4849949a 0xcb480c82c71bd2 0xb5431e86411092 0x403c5788b6d0802)))) (q (q (q (w 0x37a42ed4fe9a01a 0xacc6308ae4a03f 0x37e4701901f0b9e 0x18f432088210c6e) (w 0x2db47f4824b0646 0x403c20082d515e2 0x190480d4af1a01a 0xf5c1ec8dd10566)) (q (w 0xc6c1908df50f86 0x100c5788c1b0442 0x293454f82d50802 0x1f2a578d00f201a) (w 0x37dc3e3863d0cd6 0xeb41d783ab0f86 0x2a7c8078af1074e 0xc8c42443ada01a))) (q (q (w 0xad23e1c4010c82 0x19d43f242b595f2 0x15d62ba87a09093 0x372a54fc4751b39) (w 0xda47a642d185a2 0x2be605b8dba95e3 0x2c7a4bfc2d512fd 0x8040e54b1f86da)) (q (w 0x2cfe1018b3e8397 0x3732266c41f0999 0x93c0864c6181f6 0x367607f8dd2821b) (w 0x22d26ddc2151ce9 0x79c71c4dcb9e4a 0xd5e7b683569b9b 0x3792086c2050219))))) (q (q (q (q (w 0x17f45464dd3874e 0x36be0ef8dae951b 0x17541eb858d0fa5 0x33c47f74de59516) (w 0x8e2678c5fd06fa 0x2b920a3c14b028e 0x7c43d54ae58166 0x2b9464347ab8e86)) (q (w 0xacc191838503aa 0xcf41a18fc51bc6 0x29341ed83d9058e 0x2b961d6820f201e) (w 0xb3c15b8fc507ad 0x24e26e8cdd11bf2 0x2a3c49889351a96 0x1cee2b2873b0cda))) (q (q (w 0x38e63ca853d0efd 0x34a439d89d90952 0xbcc7e78df90bba 0x156a39dc55f1ad6) (w 0x39d634284750c56 0x17841308e150ba6 0x208439d8ae90646 0x6446e88df70c82)) (q (w 0x29342af82d515ca 0x82c107820503ae 0x18dc8078401075a 0x2b961658e148e77) (w 0xeac1d383af1bb9 0xebe8078a4d0e76 0x37dc39dc7d31fdd 0x30746e883ab074e)))) (q (q (q (w 0xebc6968403080a 0x403c1d682d5149a 0x156c2118b26875f 0x94c344868509aa) (w 0x34243378d2884a7 0x162c80782d52016 0xeb61d6820f075e 0x330a2c5c3af0b15)) (q (w 0x100a684c8ad0cde 0xe9c68443ad875a 0x162c66e83ad0756 0x34ea1d6c3af201e) (w 0x18dc1d643af9f9e 0xb1c15b43ad8c7a 0x34261d384028b17 0x3c741d6c6430759))) (q (q (w 0x377631e82131ba3 0x1df26fbce0b1025 0x33c2705c7a309f2 0x1f0c1d583a707fa) (w 0x18f46ee8d548f87 0xb2c7e28b0899e3 0x29341ed83d915ca 0x2f943cf4b099bf2)) (q (w 0x3c763d087a30f36 0xb6c1d582f30801 0x3c96526829b15ca 0x25d44b986070c95) (w 0x1b4c6494f4d8bee 0x25944b182650962 0x3d342c1844d0b26 0x29e42708f1d004a)))))) (q (q (q (q (q (w 0x3bdc35f8a8f1342 0x4840df86bd0e4e 0x25e43368938804b 0xbcc16e802509f2) (w 0x378c13e83ab0802 0x1afc36f8f2507ae 0x29341b68121037e 0xb541d78df90bba)) (q (w 0x940438f42804b 0x19043e18f771fbe 0x33c46ee81d705aa 0x87c8078f1919ba) (w 0x3f646e88225044e 0x9967b28788804b 0x9631b863d0049 0x149a1d7ce830f25))) (q (q (w 0x1136588856f175a 0x1ef2258c8551149 0x1b4e405879503c2 0x21c3e1c1db18b1) (w 0x20643d089370fe2 0x20740ec87f49927 0x21661d3885899e3 0xf5a6e8c0250805)) (q (w 0x17a45728ddd9bc6 0x3f645268df91c06 0x34246e883ab080a 0x3f826e8c0251db2) (w 0x263c78eccc30cda 0x946e88d091ffe 0x3bdc46d40258c6e 0x248427c87c69ba3)))) (q (q (q (w 0x9631e80249def 0x1d6e6a5875b1365 0x94792c30f0249 0x3d367c988b69e87) (w 0x99c17582af1dd9 0x99c52f4f65824a 0x25b40128f6494bf 0x4e44264f439e86)) (q (w 0x12246354139870e 0x37961578de4909b 0x229645284f31151 0x10041848de51dd9) (w 0x2fdc66b4f659042 0xff47768bf7855e 0x940928f431eca 0xe1a776c64112da))) (q (q (w 0xb84156819301f2 0x1f127a1c3d707b2 0x25b27b2c91f09f2 0x17fc2fe8cd10bca) (w 0x4945348317074e 0x17960128eed1baa 0xc2418788590805 0x942f28125080a)) (q (w 0x1e5c7e8880c8bcb 0x9409245fd98be 0x49418b8404804b 0x252c279892890b3) (w 0x179631e85e492db 0x1e6a62fc1d90fcd 0x1792776c96305fe 0x87c6d845e58c86))))) (q (q (q (q (w 0x12842534db18436 0x129e04389f08943 0x3db63e581d90fe1 0xdea012c6430049) (w 0x37e45848ae5038a 0x29342008d3b0756 0x374c0e1838686f7 0xc3c7018de307b2)) (q (w 0x29341bd83fd0612 0x3c8c3ad8dac86f7 0x1d6c6d889628eb7 0x67c34485dd1b7a) (w 0xbcc0a78d6b0456 0x3e43ea861b062a 0x50c6438a58829f 0xc541bd82d5029e))) (q (q (w 0xe1c07c8a8b055a 0x380c1ec83fd1ba6 0x9418783091bc6 0x3d0a0a7c5e5149a) (w 0xc3c6f1814f043e 0xdec52683fd0612 0x33ba0a7c5e5004a 0x34ec1d58df915ca)) (q (w 0x1794526814f0802 0x37941878a5e829f 0x3424701437b99ba 0xdec321814f080a) (w 0x53e2f280251042 0x375418b8c671b45 0xdec31e814e86f7 0x3f642f28a4d004a)))) (q (q (q (w 0x53e2aa856c804b 0x25121bdc66f1165 0x17964ba892309e6 0x923adc8a5116d) (w 0xc3c20340258c7a 0x96320802494b3 0x17ca584c32107fd 0x1dc06f4c878472)) (q (w 0x368e1d18b569a13 0x36b67ea8fdb1001 0x345a6d8c1fb0f15 0x1ec2671cce303fe) (w 0x29426e9c89d03fa 0x19e452b4dd58412 0x2945b746798cf6 0x27604e84689bcb))) (q (q (w 0x3c6a701cb3718e1 0xaa47c04f438c7a 0xaa43924f8187b6 0xcf41a2823b17e6) (w 0x3e4e1ed83d90686 0x77c3ed818b1f7d 0x3d0a7dfcced1002 0x19b44b24f43804a)) (q (w 0xe8c5ab8fc59262 0x3d0c092863d1fbe 0x18f42818fde9fa3 0x1edc7294fd19fa2) (w 0x7dc0fe8dad0f4e 0x3d0c0128fd103ae 0xaa419e87249fa3 0x18f41ed83d90566))))))) (q (q (q (q (q (q (w 0xd0c7bf4fe9a01e 0x8e27bfc63d07b2 0x3fbe1ed83d90686 0x3d027bfcfe91efd) (w 0x19478c849908d2 0x29727f4cf7f0c7a 0x3aa2790c18f1e42 0x95c6fc82d90bba)) (q (w 0x367409c829b0496 0xbf40c983431bfe 0x62c6e58a148273 0x4945ab83890272) (w 0x3c847e2863d0792 0x403c7bf8fe90c7a 0x255a09ccfd11e86 0x13cc80b4d9d9e96))) (q (q (w 0x20147c941398272 0x3f44807813f0fa2 0x4e40f581f703ae 0x6343e8413f9e86) (w 0x6243a14dff8322 0x62c3884ea9831e 0x4fc6ff8ea90fa2 0x3d0c09c81f703d6)) (q (w 0x4e431e8f228273 0x4fe64083f88273 0x3fec132809d13c5 0x1eca640c4a90932) (w 0x8540b24db19b62 0x4e48064dff8212 0x3c867de88008273 0x1754133858d1f01)))) (q (q (q (w 0x3cf2133c2ad1c02 0x99c6ce8f811e02 0xab41ee83451042 0x176a640c1391902) (w 0x1b431e8f191042 0x32066408d9d80d6 0x3806157834307b9 0x20f4336863d0e69)) (q (w 0x3c8e31e8f189e03 0x18f478c82af18a9 0x1dbe2b9876e9e7b 0x32047808f3d2019) (w 0x7ac3e84c818272 0x201a780cf2103ee 0x204a790c8bf03d6 0x1c427a1c8cb03d6))) (q (q (w 0x3efc0c58f4b83d6 0x3d2c4164f7f9e02 0x3e060f58f6a9e97 0x3d227c9c04b01ad) (w 0xd14410897304ce 0x25ca133c2ad07ba 0x3d26459866f0c7a 0x18f479f426784ce)) (q (w 0x3d2439f8e0112d6 0x99e640813904ce 0x3d246ce8f3d0e7d 0x4e6640813904ce) (w 0x24e4336863d12f1 0x26c6f841398272 0xc0e1d0830284cf 0x35a4b5ca770855))))) (q (q (q (q (w 0x11dc5934a778102 0x2bf424284230852 0x36763338a1695fb 0x3cf657482b31fdd) (w 0x22d476c8f1911ee 0x4e431e866d1042 0x3b6479e8f18916b 0x18f447088211fb2)) (q (w 0xf6245ac139116a 0xd8c3434f3d8476 0x115422c816a9e7f 0x33ce67988be9e93) (w 0x2b6c2e984150471 0x37e27dec5e115d2 0x3ef40c585e104a6 0x4e42af8f191042))) (q (q (w 0x1d02129ced9116a 0x94c7ec48b59ac6 0x7f43be42538c7a 0x7dc7544d6383fe) (w 0x3dfa754cfbf0322 0x357a7bfcf01031a 0x7d43c54f819f02 0x37c27decf970fb6)) (q (w 0x7ac4644fbf8152 0x2a42454fc59022 0x2c365868d4a9fa3 0x1ee27f4c21f029d) (w 0x2dc7014fff83c6 0x1da433f83f49c07 0x1d444c287050eb2 0x402e1d186a08cff)))) (q (q (q (w 0xca26fec4231bf9 0xbf4511500d855e 0x2b4234500f93ae 0x405e17e85f688d3) (w 0x21b26f3c3891bcd 0x2c7c755501b8a16 0x3aae2ee86a0963f 0x1df2810c31d1c29)) (q (w 0x5343a9502383e6 0x40960a08de48ea7 0x1dfa813c4f90f71 0x1e9a814c1ef03f2) (w 0x9146435023a046 0x40ae64481d4990f 0x1fa643c23d190d 0xb1c80642cd859a))) (q (q (w 0x17fc2ea85fb052a 0x40b63328928a01b 0x40be0c781910e7d 0x29ea818c2ad185d) (w 0x6445a350338c62 0x40de56f81d0a06b 0x365a59bcb371805 0x40a48114d978bc2)) (q (w 0x40a6566887ea047 0x33044658e1d10fd 0x7743bf50399002 0x367c4a5503b83ce) (w 0x348e691892a9b3f 0x3ff43df8e131019 0x3c8679089049c27 0x3ff64a181eb1199)))))) (q (q (q (q (q (w 0x1e4281ec1eb1185 0x1e4648288bf03fe 0x32a665481eb1ae5 0x20526b9d03d1015) (w 0x32a47904ffd9ffa 0x3c8618c878a9953 0x40f63de81ef0fc9 0x40fe40581dd0fc9)) (q (w 0x1f6c3d981d91001 0x410e0f187a6a083 0x37a63acc751185 0x31a2822c0490642) (w 0x47c4c65047829a 0x7e43cb4e339c66 0x24aa6b1cd630f7e 0xc7c7f050499ae6))) (q (q (w 0x11ec593504b864a 0x11d4759882ea09b 0x338667088ce905f 0x410a827c21d0add) (w 0x22c00c504383ba 0x29661dc8a58a0a3 0x23143f381dd1019 0x28c40dd4f019e02)) (q (w 0x415624e8264a0a7 0x2c9a606c4231819 0xc6461650578bc2 0x416e0f98794a0b3) (w 0x417646181f70fc9 0x231282fc2fd07e9 0x204a6b1cd631b62 0x142c50d4db19772)))) (q (q (q (w 0x418650483fa8a17 0x3e2a831cbd91c25 0x23ba7c5c0170792 0x7bc3e850658ce2) (w 0x410682090430f52 0x2352821c50d0add 0x2e32833c7f503ba 0x974536506982ee)) (q (w 0x1e6c12e8786a0d7 0x288e0458a22a0db 0x41be1a082a50fa5 0xf62838cedf0e19) (w 0xada837c3db20de 0x392a839c07500ee 0x62c11e50758626 0x62c11c83d6a0ef))) (q (q (w 0x3b7e76f907113d2 0x3c5a838c18d20ed 0x85c1e25077823e 0x41ee10c8552a0f3) (w 0x335a83ec2ad0471 0x11d4532507f85e6 0x7a4770508188f6 0x38ae1798e2aa107)) (q (w 0x42164b1825d1129 0x19c44b0508785fa 0x28c65188f16a113 0x352a845c2110add) (w 0x1ac437f45c98b92 0x1fb40fb88cca11b 0x47c518508f8ce2 0x1f440f98780a123))))) (q (q (q (q (w 0x5060a08b6ea127 0x206a5b7d07f07f5 0x1ff283fc94903d6 0x424284ac88b03d6) (w 0x1f546cd509184ba 0x2cec59e50979a32 0x42661cd8a309677 0x29a418b8cd913fd)) (q (w 0x3366191902094d3 0x1f4a810ca4d20ad 0xf5c66b8341061e 0x317282bca4d055e) (w 0x40ec8494c5d8bc2 0x8ec01782f0a077 0x1452849c3430702 0xa44661465b8cb6))) (q (q (w 0x2eae5d58750a137 0x1ff284ecba109c5 0x2ad258fcd81163e 0x25453c4ab584ba) (w 0x28ce51984e49b03 0x201a84fc43109c9 0x428648088851976 0x247c4098cbb1121)) (q (w 0x42960188278a147 0x429e1dd83b519a1 0xa3e175828f05d9 0x247a854c72b1111) (w 0x387640488871c3a 0x6fa728ce510f25 0xabc80f50ab8112 0x13f4280870ea03f)))) (q (q (q (w 0x14064e4873489fb 0x6fa84dc2c72135 0x42b60438eaf9d5e 0x57c23f847b0365) (w 0x2ada0afc5250856 0x55a264c4c901c6 0x31b2292c9d7211a 0x39c02d80230502)) (q (w 0x6fc0de82dd05b6 0x2ade1aa89cd0d4a 0x39c011805b0d35 0x3c5c0de82dd05b6) (w 0x8e04a89891356 0x16e0c48203039d 0x1c141fd8ab707f1 0x55c07181ba81cf))) (q (q (w 0x61439a40e38236 0x46e0c38cf9039e 0x1cd20c3cc2d12e5 0x35a55bc09f0132) (w 0x46c3d04c6d834a 0x1f2c0fb87f103fe 0x75c0f5881903fa 0x42be7c98bd4a11b)) (q (w 0x4dc09e8b3f0e69 0x1f2c3f887a1211a 0x7f40fb81ff1032 0x2b46d0508d83d6) (w 0x32560eb8b3f192a 0x42c609e81370e69 0x2adc0e881891fb1 0x1f2c0fd87a103ae)))))))))) (q (q (q (q (q (q (w 0x3c0a859cc952162 0x3e45db891117b2 0x1f2c0fd87a12166 0x23440eb8c952162) (w 0x30fc6614c95a11a 0x18406d831b0642 0x1e84858809903a2 0x1fc40f881f50f96)) (q (w 0x423446881d7192a 0x56e0ad8c1a80c3 0x330a64ac18d1fb1 0xecc60750b38766) (w 0x1fc403b83211986 0x42ce1dc90b2981f 0x35c03b8c0f07fe 0x325439a802f0052))) (q (q (w 0x1e843e588d101f2 0x306c3f84c0f8fe2 0x32563f880772166 0x1fc464a815b0355) (w 0x77c3e587a1181e 0x18440c81e503d2 0x18684688d103ae 0x1dc60d8f850355)) (q (w 0x4114661415b8636 0x303e0d5815b021e 0x2c260878b091985 0x3441ff4c95a166) (w 0x42cc6078c9502ca 0x77c3d087f102b6 0x75c0e7881903d2 0x56e030908d11a2)))) (q (q (q (w 0x5940248cb31985 0x40548598b092166 0x7a40ef87a10fe2 0x18484688d103ae) (w 0x1cd40598da09613 0x74c03281850236 0x2adc0c78fd88237 0x46c3f881f50f42)) (q (w 0x56c584881903a6 0x74a08dc06103ae 0x1fc40e78185156e 0x7ec0f888190f42) (w 0x18408d87cb03ca 0x3240d5406183ae 0x1842b689468237 0x155476c415b83ae))) (q (q (w 0x1844a3815b1613 0x303e248841a82b7 0x63c03f8ab701ad 0x11747ec8c651a5a) (w 0x15bc2b68a1b0aa2 0x255c76b897b1fea 0x1844a381d711ee 0x7b43d08f6d1032)) (q (w 0x56e3e5815b0fe2 0x255c2b68a1b1db1 0x251c0eb8a0111ee 0x56e0ad897b80c2) (w 0x15b25cec1911739 0xe5444b4c959b16 0x6b40b180de9b17 0x75c0a7416380f2))))) (q (q (q (q (w 0x7bc58487f09edb 0x56c468897b0f96 0x251c2b68061128e 0x36fa030c1d700c2) (w 0x127c48883571cbe 0x12a43d084990946 0x25e447a86bd1342 0x25ee74d8ed882b7)) (q (w 0x12a44b985e11db1 0x2c243448ed89613 0x394c4a382030f42 0x3f6478c88f71cba) (w 0x3e166128f029613 0x14ca576caed07b5 0x56c39884af0a6e 0x62c0de87350d76))) (q (q (w 0x2042878aed02e2 0x309424587cb12e6 0x24dc78c846b0d86 0x19dc23084eb00c2) (w 0x115458488191fb2 0x23dc4ab897b0856 0x251c4928f19180e 0x196c4bc415b9db2)) (q (w 0x1bf46ef8973152e 0x42ac35e89891342 0x13ac47b89571222 0x3c6232dc1210f42) (w 0x1d74599446788ce 0x1cc61d186bd1342 0x2f2c270852f126d 0x25e41d187311792)))) (q (q (q (w 0x48432d84670a2a 0x8643d088d10f96 0x3b642b6821d043e 0x18447b892502b6) (w 0x255c584881909d6 0x119e23b868882b7 0x196e47b89571652 0x122c4888f8508d9)) (q (w 0x251c03081bf0102 0x11dc21584550cb6 0x2f12236c8f712ae 0x2b1a3aec6bd1342) (w 0x1d742368aed823e 0x2c2440c84eb0746 0x1f2c4bd897909b6 0x255c34484770a12))) (q (q (w 0x1322236c15b11ee 0x55c0ac801b00ae 0x273435a89f30376 0x193c675877308e2) (w 0x225c30d839b023e 0x11b446880250d0e 0x10ac28484490f96 0x255c4bc868908ee)) (q (w 0x213c47a895511ee 0x20644bd84eb00c2 0x56c32d89471612 0x11b4233850688db) (w 0x3b640ad88f712ae 0xd8c32b8b0082b7 0xfe2233c68707b2 0x1bf416e83fb1ea2)))))) (q (q (q (q (q (w 0x27c435f89890dbe 0x11b617e8095037a 0xf5c3198be70d0d 0x49469e82af1042) (w 0x25cc5d3891108da 0x255447b8957184a 0xf2433b8061109e 0x301c78c846702e2)) (q (w 0x3c64233818b0e6a 0x66458488191db2 0x3f3a0adc97b02b6 0x2cbc2008c1b055e) (w 0x1a1c32b862f06ce 0x3c640ad88d104c2 0x56e7ec8ed912f6 0x119e78c8bf31fb1))) (q (q (w 0x14f449b415b82b6 0x275c381873d0aca 0x8243f887cb0746 0x29c03081d30406) (w 0x13263b1861e88e3 0x131c1ae849f0e11 0x193c2b285ad0cf2 0x1c0c4d0873d0ca6)) (q (w 0xe8c4eb85250dfe 0x6447ec435d85fa 0x1f2c10490b103a2 0x2554238811906ba) (w 0x21dc053806111ea 0x5021aec97916ee 0x12644888471814e 0x13cc28189250f96)))) (q (q (q (w 0x406a1aec97906ba 0x141628288f712ae 0x141e30f86eb0675 0x3dd2284c4d11d35) (w 0x196e2758a5702b6 0x377a33cc2231d21 0x13b449246eb9aa6 0x244610581ce8ebb)) (q (w 0x3b6417982fd030d 0x18cc4bc497b9e32 0x2c2631f892509e6 0x69c0d281a91f05) (w 0x1a1435c86270ab6 0x18fc49241a78bd2 0x69c66e4b2989e6 0xaac2eb84790abe))) (q (q (w 0x3c6476c85e91fb2 0x10e4063848a834f 0x155450d84b900f6 0x69c4a386891bf2) (w 0x11e423585d51042 0x17a42eb82d300c6 0x23dc4ab824f0556 0x18e76c8f191fb2)) (q (w 0x138a03dc2ff1305 0x24946ff8b1f1ae2 0x116411c8fef18d2 0x23dc216843b086e) (w 0xe2440f8896818f 0x10dc0638fef124a 0xcd40da88f70876 0xbf425b88d0818f))))) (q (q (q (q (w 0x122c04082db05e6 0x28dc37a83d9018e 0x1a9403d87a10e6e 0xa6c15788770e82) (w 0x1cd40408784818f 0x31c0b8818b037a 0x1e82063c741139a 0x251c254848b0146)) (q (w 0x100c80641a78876 0x1e146fc80a31d6e 0x69c4b985e1192e 0x15540c5819f0e6a) (w 0xacc47b895717aa 0x1a145eb8df885a7 0x59a21cc5e1192e 0x3bac08f87cb042a))) (q (q (w 0x134584896504ba 0x318419f80f71986 0x21dc03088f707b2 0x10dc3ae8a48809b) (w 0x234049848b0d1a 0x225c3d0804d0102 0x3fbc254849f01c2 0x69c5d785650472)) (q (w 0xb4c21c8973018e 0x14d442788f512aa 0x251c2ab85590536 0x255c5ea84490aaa) (w 0x21dc15982ab11ee 0x302a026c061055e 0x2f5402688210ba2 0x3772026c8f712ae)))) (q (q (q (w 0xe145ce40c792ae 0x69e3b68d3d14c2 0x8ea169c9dd09c5 0x3c1a21bcf07015e) (w 0xe0e1a1823b0706 0x2c9221cca391665 0x28cc0e044b7813e 0x184c2da896a8ba3)) (q (w 0x27e2213c423084e 0x3aec41046139d86 0x217e790885e8ebb 0x11aa4c1cd5b1035) (w 0x2c6e04b7788ea 0x27240c94bc58022 0xedc70a4bcb98aa 0x340c53d4bd7877e))) (q (q (w 0x17ac2dc8446980f 0x30b42ff8b690c02 0x20464644479542 0x2da617881248b73) (w 0x17fc5ed80cf0915 0x18643b68d409817 0x35065049028991b 0x492541c5511505)) (q (w 0x26dc4774d538eaa 0x4c00b80189b83 0x19542fc86849bbb 0x3c62223c635088e) (w 0x111e318844713f2 0x195622386311e81 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,8377647825138995449960361045000223),(18,16644579511),(31,693282995252667918627511648273),(38,42041744291720667438282244645521866783),(45,842260552030011537),(48,16241279009),(49,133052719538290),(61,11142342353119804121105),(78,129206508986507),(99,73146911993221933660700786),(113,708186330525489717430808944659),(115,71946493676246668789299004826024402958),(117,846853145309220565352855535686),(118,282270278373146871828672757766),(121,534854176828936409132123234440),(134,7121258451406152687760),(138,54407565547911714012545164),(141,53500871183200741863071887),(146,1425454),(156,9150666050926625734753),(159,19647258394225192691089440),(160,968361341327909006),(163,7158160953350030549130),(167,139103321718941),(173,1089992070666625138),(175,322625571382726615346034586046527098249364),(177,4462667440744359578133654846775441),(186,85765866643483),(188,711654509138894875),(195,9335142501611285135472),(211,8670897558983347134623),(229,716158662683549838),(281,215418191336774992334095114254),(283,52896666536813259746492494),(284,873792345753075846),(285,873796743799586950),(286,124804368777350),(288,14905419600110310195234),(289,873791246241448070),(290,873793445264703622),(291,873797843311214726),(297,1117019163707097185),(298,107214464712872),(304,139104396075228),(305,10847144907794660253702),(306,12483428368),(307,1085463728873414795),(313,100067437764751),(314,1035927981531660455),(315,1035937327380496551),(316,1035927981128999046),(317,1035927981531652230),(327,8597218666330316988586),(334,2170465435547780508135207559380998),(335,139104932995265),(336,6862832853051513225232),(337,10994736881380184383498),(346,6862972516324592582815),(347,1053937981860438154),(348,1053944579064422538),(358,918831641232777354),(360,130302598029450),(361,12618505269611430862870),(385,11806461178465904492561),(407,1080969475564880016),(408,31435871654542306642878486),(413,11289920815357093109778),(420,1089971177462849682),(427,62476231120297846563851675032787419202),(430,5030636797278768260128403947790401),(445,131953878524016),(449,512565816066305284040427913354),(466,1859799),(470,106115153797167),(471,963883579619549270),(481,1116998273120780440),(483,1116994424628682904),(496,309514329630174497402702397472),(498,123617277192009961460531234),(500,529886699713699103678827380822),(503,2515266397298923014271456770277404),(523,133055135768722),(525,14942313105852063088706),(531,626472622171607640906309058729),(537,886463599420017561080559157320),(538,12027736546106405347334),(539,512565815771121345115649622159),(540,12655011433897177579545),(544,127007485706375),(545,963883583378350214),(546,1035941177416278150),(547,139104932995279),(550,76171477234209772585320600),(562,12175328519691929477130),(563,16241631371),(564,129206509101195),(565,113263389532298),(566,1382800026555699317580573137118768429172752410),(567,128656552321162),(568,968387730009694353),(592,14942371661443848749073),(595,14508844018487257410519057),(597,247617025176151133020431597584),(600,9150548933144977547322),(601,1974501),(603,58034306050206611356115008),(604,9335174022963675021472),(605,117661972979858),(606,1117027414004564148),(612,14905527722240192970804),(614,1058472370632253645),(627,896316391606640786),(638,123314123386405014953541657),(640,8929156462020238819442),(642,76473487373226592777724018),(643,307044495029234019142147137554),(644,16980320469),(645,76472970819354333613318338),(647,9187505488733100589209),(648,1139534411521531994),(650,9187505493132019597506),(658,2292130182306663800595177550299156),(672,138553498763357),(673,123315045737123898500702274),(675,747805852612901954708832616486),(677,7140032177226189398194071995605024),(679,8412728729037172129949),(681,9187505493130475733149),(689,12618090910408166268998),(698,8929151952371149299727),(699,194621209395299),(701,1099011912291967123),(702,16926990841650492131688462),(703,16242262243),(704,15705358563),(708,124806650757288),(709,1053939631262097546),(716,31435871654537908059422734),(719,128106460790951),(722,932345189699477646),(727,2271889873848535090615370251567138),(728,1121529364297384163),(729,1090003616613032137),(732,128106997817359),(733,75264524430413293931511944),(736,1080992019110232232),(737,1117020816129196200),(738,131957033476281),(740,111225640025577310462435376),(741,581901340111435754874072531138),(744,26297162157915291007500302),(751,2515288693821595256373964144181282),(753,1085496716705767594),(754,9150666047630171045977),(759,139102986543277),(760,1080994218401956012),(761,9298240006267967209642),(766,1008893188419747873),(770,931039112868091513011654033446),(777,626470506330030852427186978985),(782,123709555220639),(783,13724936101522781667380),(790,1080959577744744497),(791,1117027414004367540),(810,139104932995150),(813,40213609539906943537625701810360942624),(815,4464634531228745654297),(817,138552827338838),(825,128655344189494),(828,68917073743771113484394641),(831,888878731603387024313852297264),(838,14351864145614343323654),(839,113810661818503),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,299615645646426766220542205984),(849,3514655),(850,3547439),(851,3285257),(852,3318025),(855,3481873),(856,3449113),(857,3514649),(858,3547417),(859,3416349),(860,139103993299117),(864,9150593972441799458873),(865,3579078225696647274521),(866,14499591230488700059682),(867,14647165183078376472610),(868,14794739135668052885538),(869,3187043),(870,3187015),(871,788217906391629963),(873,711652313672663073),(874,3186987),(877,2629935),(879,3481903),(881,106114617548960),(882,3186995),(885,73148314094409016530583665),(886,2892087),(887,2548015),(890,3547447),(892,6383294111765278867592),(893,80273610948675),(898,3547457),(899,3318087),(900,2515308503280075497729613917339700),(901,465523393786755840861655188370248951742470),(902,8965991420965225054342),(903,15052993570294320398402),(904,711649014735487006),(905,1035908187906162790),(907,3383631),(909,3481935),(910,3514703),(912,8412728726838417309849),(914,76473708765688922161709228),(915,3449175),(917,16926990841650492131713038),(919,3383643),(920,86749762600709384632279065),(922,1089951383434608754),(925,1026923531458674856),(926,3514721),(927,1080944184179867760),(929,702641815480746012),(932,3023207),(933,3449191),(934,1693488158186733624),(937,968361891486376071),(938,1058448728514674830),(939,1116972981198831736),(941,9150593984536695742522),(942,9335142504913780367529),(943,1053922586415644778),(947,2040035),(949,1896081971361808440),(950,1859767),(951,68611004897670781668360230),(954,4316799350066922192914),(955,1013423729370775712),(956,122408203798455938494070850),(957,96718234826095207838384153),(961,819754099772031030),(962,113812943519879),(967,139104530301109),(968,8265069192107898028065),(972,810742502202146832),(981,47153715432770366409023521),(982,72846340947973834312057026),(993,10551947454772330766350),(1001,1026919683100868776),(1002,1139544862251368625),(1020,68917073730254814762475673),(1021,108211921663782136115421254),(1039,11437373169657520209951),(1040,16242229475),(1042,819735405792378934),(1044,16913031354),(1046,864771402066083904),(1047,1085496717645291693),(1048,7896026202252887867535),(1050,927821796849270862),(1052,64684431147823790921138262),(1054,80273610948698),(1056,1008886590141939808),(1058,1053937981860438171),(1060,10469466140),(1062,1080987069428400270),(1064,7158129427602614665262),(1066,9150422813659485626426),(1068,132504104468526),(1069,6715330993792620085294),(1070,1612416774937829414),(1071,8892195431967533416464),(1073,1364647868610920486),(1074,932333094467453073),(1076,74055672631994578025996458),(1077,11437373169657520111641),(1078,76473229087284363116740802),(1079,61058059620925166322106385),(1080,7121262956105425625142),(1081,139104932823221),(1082,128655075008566),(1084,819734304602726454),(1085,1080977172481187894),(1106,8265105217604838694970),(1110,837768498281513018),(1112,963853886832238615),(1114,1589867979603378208),(1139,86441553801710807428620317),(1145,1139543211440201929),(1156,927840490828922958),(1158,15705161806),(1160,869282149592932502),(1177,9335142502708649140314),(1205,626472622171585122908642017474),(1206,9298167937122211668057),(1208,2064618),(1211,16913399920),(1213,1089933786348920879),(1215,1080969473349263407),(1216,1117024664017289336),(1217,9335137963375833579550),(1218,3383655),(1219,2941249),(1220,3383583),(1221,2629919),(1222,1445673074652561430),(1223,132504104575136),(1224,1008905284121591904),(1225,9150621011627119288416),(1226,3088695),(1227,6420237140058287759494),(1228,1950094376537817120),(1229,2941215),(1230,1292568830941724704),(1231,12550815771),(1232,3449209),(1233,1445722007819452472),(1234,1445722008624889912),(1235,36574286156377732283760672),(1236,8264979067335235330075),(1237,3383599),(1238,3088671),(1239,1697874653785276430),(1240,1697910392007360544),(1241,13872496542763753201752),(1242,29319808829440772280672285),(1243,15839617219),(1244,13893189647),(1245,9335079445720152416409),(1246,36573843430029008950460454),(1247,1080990364070625377),(1248,1080950781651984414),(1249,3427974836415235819003942357270562),(1250,3481959),(1251,36574175493949131160223792),(1252,13892804747),(1253,129206509478030),(1254,3547423),(1255,118211392708743),(1256,11142297321521979711530),(1257,131947905630225),(1258,34156139369243293977493518),(1259,11806425149669892284448),(1260,1080949679992873053),(1261,2482463),(1262,13892698183),(1263,702611024255623227),(1264,932333094467477639),(1265,1917114),(1266,6715331001493094449206),(1267,1008911880251637793),(1268,8965991420966902775942),(1269,932354531118497878),(1270,1013406134097330321),(1271,11437526296992653131814),(1272,14508844018487257410519054),(1273,10551974489564368805902),(1274,139104596893867),(1275,1013416029701980302),(1276,139104396075240),(1277,1139543212648317130),(1278,19647258394216945615552526),(1279,9334921798841869369497),(1280,123708548317337),(1281,136904298463385),(1282,932341340871843994),(1283,963850593868234838),(1284,1116992773347090489),(1285,55314591967526261657600136),(1286,106692167985821077882535953),(1287,1085473625417785504),(1288,9335065917326600863884),(1289,2064570),(1290,707150362641645626),(1291,1134987379708313724),(1292,9335079445720152146073),(1293,9335079445721964413122),(1294,1139531664957218976),(1295,716150961873731630),(1296,5866722219609308217422),(1297,11843165506083527901201),(1298,3383607),(1299,299616552525258912430752473110),(1300,1445722008624758840),(1301,11843201539279130247199),(1302,19647073926779507122053142),(1303,2810167),(1304,195611453197918226425913270294),(1305,1292580927314640918),(1306,26599578080272879938953242),(1307,3383639),(1308,3088727),(1309,2547999),(1310,1292563332980850710),(1311,7896026205551691227270),(1312,9150548936445525671993),(1313,9150593984536427307062),(1314,869297544769192109),(1315,963869287847886934),(1316,14315123807345938333762),(1317,7121285487298574753916),(1318,2072805),(1319,720663362091032723),(1320,842261101920067731),(1321,12550815883),(1322,2892079),(1323,29319845722916825407553568),(1324,869290946692645017),(1325,7084265876919165763648),(1326,842260551895662682),(1327,8670811988390934077609),(1328,842269348257251467),(1329,9335142504913780195529),(1330,1062978718233223343),(1331,932341340804694166),(1332,76473450295073266436792473),(1333,1094504467595583658),(1334,19647258394225192422604814),(1335,9335079445721628868802),(1336,2941271),(1337,7637843854910089724038),(1338,1035945575462789254),(1339,720655664368648207),(1340,26599578080260235488075790),(1341,1089973926376145066),(1342,8929246549407895470222),(1343,13208413754460270542886),(1344,19647110820264355939139598),(1345,139104395993293),(1346,121508115734677),(1347,116560246309013),(1348,14508844000472858901004302),(1349,102816619602090),(1350,1085489020795371696),(1351,3481969),(1352,102816283877523),(1353,106115288604832),(1354,1103483625746464920),(1355,931027632500050764523907579929),(1356,11806208971939372072977),(1357,7084382987553988771984),(1358,79172421296218),(1359,128657693171867),(1360,1695939),(1361,1035877396009836583),(1362,1035927975893524519),(1363,12550750259),(1364,12549775403),(1365,1080981564823355409),(1366,7651246166),(1367,127007955238998),(1368,113809588076679),(1369,102816753819802),(1370,31131869222130632009891854),(1371,8928940284290255675506),(1372,2028404384168011861222355525255174),(1373,6899798441129872670736),(1374,13872496542762679066649),(1375,8053899350),(1376,136905438937174),(1377,16711041110),(1378,8053997654),(1379,7651115062),(1380,36573843362457421347078166),(1381,113811198918791),(1382,1116998270905163831),(1383,1080963971429089297),(1384,13872496542762075086873),(1385,13208332681418425950255),(1386,1360181098931675150),(1387,932333094467453063),(1388,16980476021),(1389,129207784136843),(1390,129204025663587),(1391,129207784038539),(1392,299601136617913825975664427040),(1393,96718529974000387191210001),(1394,1067478468093370536),(1395,13872496541113814548536),(1396,1139543212648317098),(1397,1058448728581857422),(1398,513457638600810519),(1399,1139544862318485724),(1400,134700644655253),(1401,1080987066475610142),(1402,7084261359569871495198),(1403,819708464468508697),(1404,932341339932188702),(1405,963849492678582358),(1406,9150670556728431075526),(1407,626470506329548899088008151072),(1408,1117027414004408500),(1409,279794095952431733781381193750),(1410,19647258430258388293386262),(1411,96218677321870),(1412,1089998111067873369),(1413,127007486189710),(1414,111230510447905627165220912),(1415,132506990731465),(1416,1135030814645682332),(1417,1855617744771940408),(1418,1013416029702013078),(1419,123708816728209),(1420,7416487435123968778406),(1421,1053937981860438159),(1422,8855301948225745174700),(1423,963870386419859479),(1424,8412710712439907877058),(1425,113813010899103),(1426,864770300876283968),(1427,9150670557827942875336),(1428,8929264529717450252377),(1429,139103321710749),(1430,16624574910307145563291670),(1431,134702725243050),(1432,8412710712440109154446),(1433,13872496542762007986201),(1434,1058442130840731787),(1435,581900130410798836606309752970),(1436,151046518514938761147261861910),(1437,614090802155988457352766619792),(1438,9150454355355659141272),(1439,87421711687819),(1440,131947435778065),(1441,1080981564085100561),(1442,139104060383445),(1443,1013397337668722827),(1444,1080963972637048849),(1445,1612416766616059942),(1446,7084346957107501006992),(1447,1013412731167121555),(1448,12986944727638752886809),(1449,6715263390866586460175),(1450,6715398548333900587023),(1451,299615645461891771489036132384),(1452,16107651184),(1453,26599578134303431016529942),(1454,29319845722898681519357974),(1455,10551929440923711389721),(1456,123709823656081),(1457,11806479192865420607517),(1458,36574286084320138514333728),(1459,1085497268072095913),(1460,93469629595694),(1461,86441553801713007995387935),(1462,106115221397657),(1463,792340264944765192415425789984),(1464,36573843362462369485094944),(1465,72846488039968136470396960),(1466,569517707961641409315949715604),(1467,121509860958346),(1468,1544765462205054998),(1469,26599578080273431238426646),(1470,4612122915974116933661),(1471,1396214294534086678),(1472,1292563883072307222),(1473,16926990841650492131721238),(1474,1139544312227045589),(1475,927841588460920886),(1476,123708011643033),(1477,1058448728716075162),(1478,10551785325185745502233),(1479,47153494062834282639663137),(1480,7969714103204348854407),(1481,873792346357121158),(1482,891812791307583542),(1483,102265051635847),(1484,139104597450925),(1485,13097638680886774136866),(1486,1058448728715944075),(1487,4464548965583463874585),(1488,3514711),(1489,10551947485558790660121),(1490,123709554892945),(1491,13893189767),(1492,869282149324431502),(1493,1616822506151526422),(1494,15101239456),(1495,1585386372356341792),(1496,113812742332551),(1497,10551929453568162258970),(1498,1445681871819456526),(1499,932332544577454225),(1500,13208413754460270772294),(1501,8670902062582504743057),(1502,102816283877533),(1503,132506923172013),(1504,12618009843415447429145),(1505,11806208971389213605905),(1506,68915929865478614002499726),(1507,15201256648396795215928),(1508,12655605966224877092920),(1509,7637794313115165491355),(1510,87971601694743),(1511,594269556353898501132059508880),(1512,1540340479873966102),(1513,1062978719844114637),(1514,9335079443521531822237),(1515,9187505471138766872729),(1516,132504104468625),(1517,132506990485703),(1518,1094504467595583690),(1519,1085473625417654417),(1520,2454411750218014255928607238258705),(1521,299610809352780439751368302624),(1522,113643491673817066601381971),(1523,136355885252787),(1524,1950076232918056982),(1525,1103515515208163498),(1526,1139543212648243401),(1527,1002758937318736161087940681743),(1528,102815948316811),(1529,129205166907531),(1530,123616354638624696635285538),(1531,9298240006265349996719),(1532,106114214731921),(1533,129205167038618),(1534,9335137998014946812064),(1535,932333094467485841),(1536,71335294353922738880110792),(1537,8670987639222433071242),(1538,139104597401773),(1539,1089973926577488042),(1540,76473229087281614337671362),(1541,8892393606853006991505),(1542,123160135016604),(1543,122407908650548009825271874),(1544,112736502093620529255030818),(1545,792729753027223687),(1546,10551929453568162258958),(1547,129205167055002),(1548,1139543762806857955),(1549,106115221397649),(1550,136902151168160),(1551,13893156879),(1552,1026942225639629000),(1553,7121285473553404272764),(1554,76473450479740094625972418),(1555,932356186829086859),(1556,932333094467387531),(1557,1094477525197996179),(1558,139104396075184),(1559,8486322025257252274310),(1560,1013412731167154318),(1561,113812742463647),(1562,5030641767175432444328564204421298),(1563,133603213615274),(1564,932341341341606023),(1565,6899902026121131114550),(1566,1058470171071824010),(1567,106115020095641),(1568,106114483224721),(1569,133603213394067),(1570,138550679658550),(1571,16912924726),(1572,8117409653533988520083),(1573,932341891634348177),(1574,36574175471422335722389542),(1575,139102986313901),(1576,869295894964723857),(1577,1040428282691272873),(1578,12550750355),(1579,869296444452053046),(1580,10551947455322220896270),(1581,1819518576525467666),(1582,1139543212648046767),(1583,8264843959342521901081),(1584,12550594707),(1585,1103514961828012178),(1586,873801142785794202),(1587,139104395583661),(1588,873796744135131270),(1589,131956429406352),(1590,66799055198962212339302536),(1591,102816082509963),(1592,7158124910807975280774),(1593,968361341193633882),(1594,864774697849143329),(1595,968376734960574611),(1596,1139544861177446556),(1597,11031603344631304355874),(1598,279794095952418218034696757270),(1599,123152886349841),(1600,614090803521052000414050689121),(1601,132504104665261),(1602,1445686270402904102),(1603,76171182131329593450250374),(1604,963870386017198219),(1605,8486511180284925698087),(1606,614092012926716688527108096178),(1607,716156463526002778),(1608,127007485845639),(1609,86447125038232174110588975),(1610,8412728714191080497305),(1611,136905372827849),(1612,129207784546474),(1613,1080987069697228864),(1614,927828394320977935),(1615,16913268832),(1616,138554573062223),(1617,13825450062),(1618,16913121358),(1619,138553499172977),(1620,72543814246069859320078369),(1621,16913006656),(1622,255042247670909129261354000398),(1623,12617969311018801094687),(1624,7563957791726800871560),(1625,106115020071065),(1626,12987070831177165439005),(1627,160949132097932079029763121166),(1628,67706930240854047609593887),(1629,26296202859679909463449614),(1630,16912728094),(1631,1080977170870575134),(1632,7600923336362504347663),(1633,1089970077414260850),(1634,8412584591307564245134),(1635,73147133340642768407642226),(1636,564559297937638673671957897362),(1637,132506721837201),(1638,788217906391597191),(1639,788217906391621767),(1640,8412526042313250930856),(1641,8855094756801476567119),(1642,102815747006603),(1643,873801143859667114),(1644,8892357570357997478059),(1645,8892199937224012447774),(1646,1139547061408850093),(1647,864790096045736000),(1648,1080987068757311552),(1649,58034896418080613427060769),(1650,842260551761551502),(1651,7158151948349799022735),(1652,1008919579114733632),(1653,36574286124867380446691360),(1654,7084391984856363483200),(1655,102816753836202),(1656,9297870667660967288857),(1657,8486466157489234174016),(1658,8670996648620509708426),(1659,101716571013289),(1660,87421443252359),(1661,1860043827621675046),(1662,121510397894802),(1663,1139539913509134509),(1664,1139539913509036205),(1665,102816753819818),(1666,8264857502583775559738),(1667,1013397337601654926),(1668,6494033124652764766344),(1669,131955220553818),(1670,1116976276981891161),(1671,1008908581582118970),(1672,1139543212648366256),(1673,968361891486474387),(1674,8412728725738905682080),(1675,788217355763310608),(1676,1139544862251368620),(1677,788217356300238983),(1678,123151342755857),(1679,123158389186577),(1680,8929066406522781909138),(1681,123154966724687),(1682,1116971880478941263),(1683,1089950282312196193),(1684,1090003060883603553),(1685,102814673133707),(1686,102815075917963),(1687,139104933011692),(1688,7600878270131204579382),(1689,684626315781611544),(1690,76473413397078220452782240),(1691,76473561182699992212930731),(1692,9003105606939358675090),(1693,106115154485424),(1694,8670987641421523443850),(1695,1058470170803527855),(1696,1116998272919207993),(1697,963883579619418198),(1698,6457072074813548388382),(1699,8892141388779454971934),(1700,932325396946477086),(1701,13577348635934797389872),(1702,111225640025577860217970735),(1703,8892141388778314014750),(1704,134705611301043),(1705,1058448727910498350),(1706,16241639454),(1707,139104932954293),(1708,15704768542),(1709,9335174030106943537182),(1710,5801279225698446291890249360736270),(1711,12483543070),(1712,139104597450987),(1713,1008911879848984609),(1714,9150404799260976144438),(1715,74959009283906837427200087),(1716,1117015863091470423),(1717,1117015867252736089),(1718,7896134288640320413774),(1719,1914087023150120998),(1720,8929233021562488823895),(1721,864777996384026657),(1722,123709554942105),(1723,76472675432724834878128272),(1724,8412728719690920362137),(1725,127004197142558),(1726,579425459516324627911827079302),(1727,702645114417979425),(1728,217903743965704388027491803161),(1729,102816485163155),(1730,1103511113872875695),(1731,918845935957803149),(1732,7121262966551994310710),(1733,8929043853335708835897),(1734,65288783476248604570755208),(1735,7600878300365559554063),(1736,616555801939071663091001532552),(1737,716156463526002742),(1738,123709823377553),(1739,9335137998015013961932),(1740,15235178663),(1741,9150454355355390812312),(1742,1134987379708313691),(1743,1135030265225281660),(1744,1089984369185931361),(1745,299615645461891771488432029721),(1746,108202698242195238399959087),(1747,9298194954321929101383),(1748,4746653364357731243776642494054534),(1749,7084252339176946802713),(1750,864778000075071521),(1751,3579078226246335963158),(1752,886434587192676242981432901662),(1753,8412728726838350250144),(1754,76473450479738993033724076),(1755,106115221414045),(1756,113812943659143),(1757,8412728714190879137937),(1758,113811198763143),(1759,9150675058121249792105),(1760,15839289450),(1761,1116991675178483832),(1762,123708011643039),(1763,139104395591853),(1764,711654513434615946),(1765,1089957431285432411),(1766,2398328957001978265617),(1767,1053945129088696492),(1768,188030850195478),(1769,7084387477404552478753),(1770,842260551761551505),(1771,139104395952301),(1772,132504641413265),(1773,1139547061408899245),(1774,107212048482320),(1775,1089984369185931377),(1776,12550815787),(1777,8412557571359201657000),(1778,788217356233130129),(1779,1121530462130217017),(1780,914333540103209116),(1781,9150548930945954291766),(1782,13872496542763753201720),(1783,1058452577610760367),(1784,1085463728873414798),(1785,8670811983992216232071),(1786,68915893003520062491336849),(1787,8486430102296889712670),(1788,1139547061408858292),(1789,123314603015258981706301506),(1790,74961702841849758124449944),(1791,55616380669045303061651592),(1792,8670811988390866796691),(1793,7637740263871517638790),(1794,9298240006267967250602),(1795,138554169868318),(1796,13208413754460270772262),(1797,9150269686874108518416),(1798,1013416030842986649),(1799,4464580488031405129753),(1800,8375664084311025746090),(1801,1008893188151312417),(1802,1026919682631098536),(1803,8486430115490425069607),(1804,12214296630),(1805,9150422813660022513722),(1806,38219645765129442846264554911344803854),(1807,9150620988537844391975),(1808,1094476967924981783),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1812,106114684543121),(1813,1360184405720948774),(1814,720663361889624199),(1815,11806425149670160719904),(1816,26296534901072137126412313),(1817,19647258425742143007178777),(1818,23878056036510077672480790),(1819,15033172027),(1820,702640713217318928),(1821,136904298455193),(1822,8302030247994227081244),(1823,8486213926217247629345),(1824,106114617442449),(1825,1085463728873529489),(1826,123708548309145),(1827,14362820694),(1828,1860004240370647062),(1829,792729753027199111),(1830,10551749296938616569873),(1831,1013416029702013070),(1832,7895918111459421577231),(1833,873801142785794205),(1834,14362239062),(1835,123617129618052973334986786),(1836,932347937874485393),(1837,7896048723000072126550),(1838,1013416581336916125),(1839,127007485730951),(1840,6490985156112635803088851235635232),(1841,788217906391629969),(1842,14362320982),(1843,69823362077430136337154134),(1844,873804443132616861),(1845,64683988425961073888280662),(1846,1067482318196007054),(1847,1139539912234213546),(1848,1121520017038639257),(1849,8892366571509669814442),(1850,76473265962755912398971036),(1851,963817603619627039),(1852,569514986697843049748151656590),(1853,64684652625860011387723862),(1854,96768768655375),(1855,1008923971859169297),(1856,67707741974166030911414358),(1857,963883577538953233),(1858,963883576465211409),(1859,8966081495708430155833),(1860,117570471175457090184601610),(1861,106114617417873),(1862,7896075756693806645334),(1863,1085473625216540847),(1865,123314123386407213305405457),(1866,14362173526),(1867,15237276345301798739990),(1868,139103321694361),(1869,139102986641621),(1870,139104933011676),(1871,123708011618457),(1872,139102986379445),(1873,13873054991866326212664),(1874,122406174417886809864421391),(1875,139104530170069),(1876,58035339139943329654644769),(1877,586820152796741659992583954464),(1878,9003105606939358675099),(1879,14508844018487257410486286),(1880,132506990272657),(1881,129206173704365),(1882,8892294512816187121750),(1883,139104060121269),(1884,1139543212647915689),(1886,931043344219167655751412285492),(1887,139104396075057),(1888,614091105974093065720967061646),(1890,5132048865549338369752181948137666),(1891,123709823328401),(1892,65288746582760457151651976),(1893,138554707198038),(1894,8117346603139205333137),(1895,11142189240628413808657),(1896,138555110015096),(1897,842269349196734606),(1898,9150404801458388541468),(1899,1982589),(1900,2064626),(1901,16913465464),(1902,37783396393906147640672288),(1903,8965991420966634496134),(1904,16912613392),(1905,10588822942266880737311),(1906,26296202859673312393682970),(1907,133053121798198),(1908,1292558934397468686),(1909,14206428078128464511811598),(1910,8855473062466562695215),(1911,932341891634348167),(1912,14508844000472858901004305),(1913,1445673074652561422),(1914,11289970354952994185234),(1915,8634040080387332194393),(1916,129205167022126),(1917,96768164479022),(1918,26296202859679909463449626),(1919,215418191336774992334095114257),(1920,1008911880251736097),(1921,1090003058870198351),(1922,108202661326189092844003375),(1923,932341341542989959),(1924,12987052816778924843040),(1925,1116946039942357079),(1926,138554170064950),(1927,68916594038347704447410317),(1928,3691789782859409328379071029248014),(1929,16912678936),(1930,138552290705505),(1931,10551893420373096783894),(1932,1982698),(1933,16241918016),(1934,133052987965608),(1935,68915671611059932532818076),(1937,1917111),(1938,106114751733806),(1939,76473450448206100000424093),(1940,138552827142230),(1941,133055269003350),(1942,16913186902),(1943,16617053857906804222961999335368351754),(1944,15705227350),(1945,67132504457827065467285634022837059613),(1946,1090003060883464283),(1947,15704752156),(1948,74054860457265503704383520),(1949,15705309280),(1950,7158178958401818673286),(1951,139102986346675),(1952,16242032718),(1953,8486367051903113371681),(1954,9150404794861318774800),(1955,792356585258722879859044245536),(1956,7416487435122425118868),(1957,58034269170230913495998497),(1958,16644522104),(1959,711654513434574991),(1961,16108044400),(1962,133057013882959),(1963,842266599411122314),(1964,11806208971939774726173),(1965,1916995),(1966,128657222688854),(1967,9664552976),(1968,15033909344),(1969,1139539910153076826),(1970,8486466127797655748697),(1971,12483739702),(1972,4316911943906366947368),(1973,12886425664),(1974,139103321694241),(1975,963870381855465495),(1976,41376846295519754980759256396637257864),(1977,240186664156269352916145717279),(1979,16242098262),(1980,8117346603139205382289),(1981,7637672708777528352904),(1982,86871888846983),(1983,58035339135439730027274273),(1984,864793393640513569),(1987,102264380407942),(1988,6863008500583537827867),(1989,1597499),(1990,1597626),(1991,8117382631936224346265),(1992,15436062822),(1993,7416311777693990502540),(1994,8264983604474263158880),(1995,702640713217089569),(1996,1080977172749623354),(1997,93698650647388621143105574),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2000,15704965174),(2001,13208332681419566997542),(2002,133603213615258),(2003,1116942189973676087),(2004,9150512902143969075257),(2005,74960116241692341310070841),(2006,1876093),(2007,7600716159789227188321),(2008,71635238106271946609098888),(2009,138553498271835),(2010,15705047104),(2011,626468692683038006252437831874),(2012,76473228925097594745315392),(2013,11437823592292419944470),(2014,864776900026572833),(2015,1085481321395208337),(2016,1026919682966642856),(2017,6862891410292029530143),(2018,1031429878388105249),(2019,133056612188246),(2020,1139544862251368629),(2021,16644915320),(2022,15705358438),(2023,1080963428250927248),(2024,113812742463633),(2025,138548129701985),(2026,864774697848676383),(2027,12483493912),(2028,1982650),(2029,711652310518341665),(2030,842274847291859101),(2031,16241590296),(2032,98967590600794),(2033,15436562534),(2034,15704719384),(2035,711654513232846881),(2036,139103321989277),(2037,8855473044873370263623),(2038,9150512885652569923662),(2040,102266662387880),(2041,708166385832406592823859871770),(2042,106114483216529),(2043,7895891089862395871265),(2044,128653062021144),(2045,13825949774),(2046,8634085138376321482785),(2047,7600743148397011410975),(2048,1135006073687965787),(2049,927820694115704847),(2050,8855139800492855271457),(2051,102815747006621),(2052,132504104444049),(2053,299615645646426766219938103321),(2054,72846488553454368816849040),(2055,34154552733070276633559054),(2056,131955221282913),(2057,113812742217867),(2058,106114483200145),(2059,13577312604388730609711),(2060,8855504605810728960144),(2062,1035941171577012321),(2063,8670987630975357534364),(2064,9335169526511544615112),(2065,702645114417717281),(2066,968370137823649937),(2067,7600743172038122463310),(2069,64684246680382504472526987),(2070,138552827273302),(2071,8855279415932480438384),(2072,69520134529876093897367686),(2073,1121499123767738538),(2074,1013412731167056011),(2075,8670987616130876784779),(2076,38219483530618670629929661365341126678),(2077,711654512695713825),(2078,702645110793838625),(2079,711654509071835169),(2080,864778000343957537),(2081,123709487841433),(2083,7932973748439779303562),(2084,1008911880251195425),(2085,1085466478122246234),(2086,74962293182703810289180872),(2087,123709554925713),(2088,44131105699797614385815567),(2089,16926990787607296603275286),(2090,102264245985359),(2091,626471110792787526907942265004),(2092,1139543212647899281),(2093,648567828726947869),(2094,864776896872398881),(2095,11806425149670160793647),(2096,96723215973969593341706272),(2097,72846045642409129272344609),(2098,15705071707),(2099,9298023790048297885727),(2100,10551947467966604615705),(2101,255035295351214087569393582094),(2102,8486322008206566809616),(2103,8966144543353965183130),(2104,1022419930287661190),(2105,8633859946850014077069),(2106,1085463728806281351),(2107,86441110935733452277014553),(2108,614076596982460083579682824349),(2109,9187505493130475708569),(2110,7158178969948368552070),(2111,9150593953745940783137),(2112,1058467422225785007),(2113,1134986277444395039),(2114,8855473083357954695207),(2115,72544035498842526474166311),(2116,128658296324187),(2117,123709554942097),(2119,8633941003392942563361),(2120,255039526444008785631066185753),(2121,480377259277109102104450097290),(2122,8264961087019841667105),(2123,626472622282310626644432699544),(2124,2454367173192523396179511424000022),(2125,8929057396574412693618),(2126,1932092624492609558),(2127,12618036865013211848726),(2128,4340945741489597362302450498011150),(2129,4665484102188652763256395961466894),(2130,1035927981128999055),(2131,75264044855604722401665196),(2132,450637377197080283050817036302),(2134,14508844018487257410486289),(2135,42041460303315733231494202125970423948),(2137,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4608f81e31459 0x1d641fd8de70bed 0x182c2724de78dfa 0x38ce0f18e329d77) (w 0x2dba761cf9112d1 0x1b45bb4f21855e 0x3dd67d488be9ea3 0x3f825afc1e316bd)) (q (w 0x30ac7bb4f838cce 0x2c45038e47031e 0xc5c66b4f858156 0x63c7354f91855e) (w 0x3a1e31e8e869cd7 0x230448c8e9f0f75 0x3ea60f981f503da 0x3fbe050804501b9))) (q (q (w 0x360e5038e5b1b05 0x33e459f8dd5140d 0x39de73b8808a037 0x2d3c67c9035140d) (w 0x19e2814c9191012 0x37423f804b0a9e 0x694559447f81b6 0x1e439086791b1a)) (q (w 0x1eec80d88088a9f 0x19e648c81fd03d6 0x1174503809f01ad 0x34b450d818f05a2) (w 0x1a14845868707b2 0xd7c1d9891d089a 0x391c20183b506ce 0x46a81ac8dd03ae)))) (q (q (q (w 0x101481a8c310312 0x75c723840306ca 0x245c0a78f288237 0x46c40481d90fc6) (w 0x75c20183b30f76 0x1f8c7ee88088237 0x46c48c81f103ca 0x75c20183b30f76)) (q (w 0xc84202411b9c8e 0x75c620811b148e 0x77481487ba8237 0x230472381ef03ee) (w 0x31845034fdd8236 0x30c45a3805b013e 0x40a67ee87e31c8e 0x37281acb1d02dd))) (q (q (w 0x40a473b50458522 0x35a814c11b1182 0x62473b508d805e 0x46c4608e472052) (w 0x1f8c33c8fdd0fc6 0x46c72388c11fba 0x75c0e583e88237 0x7d43f181e91012)) (q (w 0x46c48c8ff70f26 0x19c1ed8e468397 0x293c0e58a0700ca 0x7d43f181e91012) (w 0x46c48c8ff70f26 0x624723406783ae 0x19c09e89110397 0x7a446087e31012))))) (q (q (q (q (w 0x24640ff81f51fee 0x15b2033c11b0f26 0x19c0eb83e99c7a 0x19c0eb856f0332) (w 0x291c18e8b428cf3 0x10142018e9f0772 0x2404033811b0f26 0x230440489e103ae)) (q (w 0x19e43f181f303b6 0x19e608d879303ae 0x24460c48e2d1861 0x391a5a1cc1d0049) (w 0x19c0f088091222 0x1eec0f687e303ae 0x19e608d87930cf2 0x2022488c1d71685))) (q (q (w 0x7b40f087e3200e 0xef41da87bb1f82 0x391c08d8793123a 0x75c20284030522) (w 0x294466a8a069687 0x3076723867903ae 0x76c3f18e5b07b5 0x2cf47e08c1d1012)) (q (w 0x19e408d8793123a 0x100c14889111c8e 0x2d0e5a181d7080a 0x20240e7810d02a1) (w 0x1eec3f181e11cb6 0x100c5a183b31f52 0x19e408d879303ae 0x1f8a086c9111c8e)))) (q (q (q (w 0x7e40f987bb192a 0x1e4c033810d1182 0x247446e81d70236 0xfa4100856e80cf) (w 0x3a12086c2010332 0x1e4c09e8a07015a 0x294480d81cf03a2 0x43448c82011c8e)) (q (w 0x50c505410d8396 0x14ec2b2411b808e 0xbcc2878e6082a3 0x6cc6bb80dd00f2) (w 0x15940a885351252 0x5bc27587f91232 0x92448b891d11ba 0x1bf472d802f008e))) (q (q (w 0x4640dd89890e6e 0x19c0b8810d1012 0x72e7238b6d1182 0x249c48f83071a95) (w 0x16f42df85b71246 0x1774460879308be 0x2db472d804701ae 0x1a2479443e98342)) (q (w 0xbc48b83e90b6f 0x1afc5478e5b006e 0x5c440481190376 0xfa60ae81a300ce) (w 0x11dc06b84871a85 0x24641f4842b0b6e 0x6840d1815d0ad6 0x247446e81cb0222)))))) (q (q (q (q (q (w 0xdc0178047122e 0x5760868e471cb6 0xb0c1a7866707dd 0x23041fb83fb06ea) (w 0x1bf40ae83890772 0x6ec35e89890d3e 0x19c41b891b0232 0xf2408688090332)) (q (w 0x391c443891702e2 0x325448c415d84fa 0x247446e84eb02a2 0x2db20e5c73700ce) (w 0x3a6c29143e98772 0x49223bc45517aa 0x6f40408ff31c96 0x59a243c0671012))) (q (q (w 0x36ec06a84770342 0x6f4040803b090e 0x2024033891d11ba 0x396c023810d02e2) (w 0xefc14582911c8e 0xc1c300892281ab 0x16f6460806707f6 0x6842de80df0f25)) (q (w 0xd6c32784eb02ce 0xfdc1fd82c307de 0x1af44c489a10dfa 0xa5c1df892701aa) (w 0x20dc48d83890522 0x9f41e4819900ce 0x23040ae8e5b008e 0x391c1f48e651252)))) (q (q (q (w 0x248c75a80de81ab 0x24641adc9010932 0x247446e8dbb0146 0x24642f58aaa8b7b) (w 0x247446e851f0a1e 0x249c520864e8cf3 0x16f43c986798cf2 0x2040de86bd1342)) (q (w 0x92c0b8880900ce 0x186c0b684eb0342 0x5940d186890d0e 0x396c023815d01aa) (w 0x4341f48e651252 0x1da433c45bd9c8e 0x195c23b467989d6 0x121c2b682890076))) (q (q (w 0x23743c986791312 0x1a240b68171123a 0x5940d186870c36 0x396c023815d01aa) (w 0xfa47328929021a 0x16f406b85bd1c8e 0x57406a81650342 0xee7238e5b008e)) (q (w 0x43c0d08fb1148d 0x19741b383c081ab 0x291c16780de82bb 0x1daa1e0c10f0342) (w 0x148435e89271482 0x59408c815f0376 0x186c269815d0782 0x5c4033891d11ba))))) (q (q (q (q (w 0x29044cc415f89d6 0x37c287874105e6 0x14d40d285590aca 0x247446e815f0d0e) (w 0x246472d804500ce 0x202479484eb1182 0x391c01d810d122e 0x57e48e88dd1b76)) (q (w 0x20408c80d502cd 0x5c403381bd0376 0x121e01781668783 0x11406f80dd0342) (w 0x352290c2f309a7 0xe240b6816f005e 0x262437e852107f6 0x2024033815f0782))) (q (q (w 0x396c022803b021a 0x6f206ac8c11c8e 0xfec37e898914ee 0x684846816d0712) (w 0x396c022817100ce 0x4644c683fa82bf 0x57c0b781670712 0x396c022817100ce)) (q (w 0x24a439e815082bf 0x5741fd86850e06 0x13ac46080670712 0x24a40d286888783) (w 0x6ec4c481cb01ae 0x20240338119005e 0x114086891702e2 0x72e06a8e471cb6)))) (q (q (q (w 0x72c0b281a30b6d 0x245c404815f0782 0x396c022803b021a 0x23746dd89191c8e) (w 0x57e06a88c1123a 0x396c02281a101bd 0x1a1479441a385e6 0x245c0e5816502ba)) (q (w 0x57c0d18e5b008a 0x134c723803b01aa 0x391c72d815f05e6 0x40546598a4681ab) (w 0x37201dc03b01aa 0x26740de40d5805e 0x247446e8dba82bf 0x72e10a803a8347))) (q (q (w 0xfbc34a86e51de9 0x1bf41fb834f0586 0x2a040a9898901c2 0x46401781bf0afa) (w 0x246c0b781670712 0xf244438067106e 0xfa4460827d0332 0xf0604088091c8e)) (q (w 0x5b403a829101bd 0x42446e81530486 0x148610a80490782 0x37c2dbc45f1e1d) (w 0xcc0b68291052e 0xf040888521005e 0x12410a891d11ba 0x131c011870e8783))))))) (q (q (q (q (q (q (w 0x29041fd864f0dfa 0x3ad40b1850f124e 0x126424785351246 0x1d043b98565092a) (w 0x20dc48d88dd01ce 0x854033891d11b6 0x230412581a31232 0x58e27581cb07d2)) (q (w 0x116c0b281110a45 0x85430084c7852e 0xefc2dd45218092 0xbcc17e89230a42) (w 0xc4433890102c6 0x68c05080a3005e 0x2041f488c10092 0x194c08c89ae8a43))) (q (q (w 0x290430085a9098e 0x2374658850f124e 0x68c10a8067123a 0x13ac04083e90092) (w 0x3f1a263c8090782 0x16ee31c8c53055e 0x1d042b285351891 0x16ec43382fd01ce)) (q (w 0x246c32985ab123e 0x16ee03388db106e 0x1cf42b28535035d 0x249c52085bb0ee2) (w 0x1e4121850f0212 0x19c48e88dd00be 0x23040d18919042a 0x2040e58e4707d2)))) (q (q (q (w 0x20241e0852109d6 0x85406f84c71246 0x4240d644c78092 0x15947bd85350486) (w 0x39c0b187411202 0xbcc18880c910ce 0xf042758521098e 0x20dc48d88dd0102)) (q (w 0x246410a806711b6 0xfa446080490346 0x31220b1c8090396 0x247c72f82430212) (w 0x143c4938a4116ae 0x35c480807500f2 0x23742b284990a6a 0x246410a8067123a))) (q (q (w 0xfa446080490346 0xc4443381631c8e 0x275c7b88a40835b 0x23740d687410e0a) (w 0x12410a8067123a 0x219c0b183e91182 0x16dc06b41ad8622 0x4440848153006e)) (q (w 0xa540d6816f02da 0x85448e88dd0522 0x85406e81630092 0x3720d6c1630092) (w 0x8540d689231d6a 0x6b60b180490496 0x12410a904502dd 0xf060d684eb02c6))))) (q (q (q (q (w 0x10ac263c03708bd 0x1d403c816d0486 0x37406b8291052a 0x13ac1e081110212) (w 0x247446e8163035a 0x1e60868049042a 0x1c423a8f930855 0x4440848a070552)) (q (w 0x237403b81ab0362 0x85401d8e47123a 0x159445a80dc80e3 0x360a086c53509d6) (w 0x291c08781ab00ea 0x391c03c82150076 0x2acc523407180e2 0x85401d81ab00ee))) (q (q (w 0x4320b1ce4700f2 0x36345b688c11482 0x1dc5238d9102c6 0x23740d781ab08fa) (w 0xec03c891900ce 0x1c402282150346 0x43c37c8a468077 0x11410a80790076)) (q (w 0x198c19d403b80e2 0x1a541f786e50cee 0xdd41bb82c304fe 0x230452083fb07ee) (w 0x291c202834b1b22 0x11f403b80c9018a 0x1a7c37e81af0356 0x1af44c480e10212)))) (q (q (q (w 0xbc0df8e5b02a6 0x20dc48d88dd0232 0x6641e4888700ce 0x1e480d8809042a) (w 0x1c601d80811c8e 0xb0c143867b07dd 0x26841fd83f70ca6 0x33ac3a087390e0a)) (q (w 0xe2449388c10aca 0xd2c6c883b309d6 0x314523816702ca 0x6ac29a847d00ee) (w 0x20dc48d88dd035e 0x8540cc83c900ce 0x391c03c81a31232 0xd6a038c0710076))) (q (q (w 0x281a086c0450146 0x291c03b810d1a56 0x72c0388109021e 0x68c48c80790076) (w 0x45a01dce47042a 0x93c195407189ae 0x2c6c81540798496 0x41cc08a410d856e)) (q (w 0xa941848cd6822b 0x58e1098e80822f 0xbf44eb80951769 0x40608084ba8347) (w 0x6b617690a505d5 0x25a0d8c2fd1d21 0x72e34986ad0932 0x62411680590182)))))) (q (q (q (q (q (w 0x26ac0ea81d305b2 0x1bf408c8123023a 0x20dc3dd877b145a 0x157c040806711b6) (w 0x48e17e83f1036a 0x82467c883903a1 0x48c57d822d99ca 0x204433888704ba)) (q (w 0x83c20141239c8e 0x48c46084a90f26 0x19b431889248247 0x1f8c58f8daf1ad6) (w 0x157c201821b0442 0x8fc19d42a99012 0x26ac512854706e6 0xd6e17e89d70dfa))) (q (q (w 0x13ec82984731e5d 0x29045ab86a109fe 0x19b44928631124e 0x1eec01d87e302ee) (w 0x246c15488c10362 0x97403388db106e 0x20240468e51110e 0x48e48b88670246)) (q (w 0x39421e0c2270805 0x11f643383c11b8a 0xd6a25dc20d1431 0x1a641adc6d90dd2) (w 0x28b408e866d0ce2 0x245c25d87bb0726 0x394404180851e5a 0x236c46e88370f26)))) (q (q (q (w 0xbf41e4891d00ce 0x464516411d9182 0x84411681d30f76 0x29045ab44ff80ce) (w 0x15bc275851f124e 0x20240d887bb0446 0x230417e811d09fe 0x204091891908fa)) (q (w 0x221c12e80671c8e 0x5cc744412390ce 0x20dc4048e1d037a 0x5ce443806711b6) (w 0x294467c8d2d140d 0xf9c34a81730412 0x1eec351803b0fc6 0xe4c1c8838b0dc2))) (q (q (w 0xbf480782dd14da 0x20dc48d8e471182 0x221c12e859100ce 0xaa448b403b90ce) (w 0xf042018919041e 0x245a0b9c1230076 0xb7437086a318b2 0x1e4c17f812304ba)) (q (w 0x221c033886702e6 0x41ec48c42a99012 0x23048078a410952 0x2c7c15487e316da) (w 0x247403388dd1c3a 0x5cc3c982ff0b22 0x48c433888704ba 0x1dec6e288c08553))))) (q (q (q (q (w 0x19c46e84bb0f76 0x12a448c8f2d123a 0xb744d586fd0552 0x48c0b9879305fe) (w 0x48e433888704ba 0x5ce48f86391eed 0x47416e41238246 0x3ddc31c891f04ba)) (q (w 0x26ac17e83f1110e 0x48c1c489d70dfa 0x39fc723806710ce 0x3a40e5411d8f26) (w 0xddc1b98059003e 0x5cc12e803b05b2 0xfc444388db106e 0x1bf451289ab05fa))) (q (q (w 0x219c091838913ae 0x6d408e80c100ce 0x97404f84fe8397 0x6440c7891f140e) (w 0x8447bb8c650c72 0x221c46e81cb1232 0x47443382fd1c8e 0xaa628e8ba48397)) (q (w 0xd6a1e0cec71436 0x245c752866d0ce2 0x97401d83770252 0xf2444388db106e) (w 0x1bf451283f11c8e 0x219c091838913ae 0x19b4557403b80ce 0x72c404803b123e)))) (q (q (q (w 0x2a4a01dc917023a 0x2fec3f18e150436 0x5c40bb83db1566 0x884620411d923a) (w 0x86c08a41299496 0xf6c5598c430fc6 0x414c0b88177023a 0x19c31c891f04ba)) (q (w 0x2c7c1c48867110e 0x19dc01d88c10252 0x3cac0da8e470246 0x18e414d8c06822b) (w 0x48c0338e1d1d5e 0xbfc0da8e511c8e 0x37e208ec8670f26 0x3012094cc070596))) (q (q (w 0x1b7449089a10e9a 0x9742d582dd0ce2 0x249c0948639123e 0x2c7c1de83b31496) (w 0x1e4c72882ff023a 0xe244338887022a 0xec46086770246 0x45648b81b51c8e)) (q (w 0x35444908b770bb1 0x1a1474a813d15ae 0xb1c1678a0707ae 0x28745288d2d0c72) (w 0x292c1058129080a 0x19dc09183bd0766 0x2024723803b1182 0x173469c411d822a)))))))) (q (q (q (q (q (q (q (w 0x2acc3438fc9031e 0xd7c75b8d0306ce 0x391c2fa8163167a 0x72e1098e7e8253) (w 0x47409181291eed 0xec46081151012 0xb3c6978c06823b 0x72c2024129858e)) (q (w 0x291c7fa87930252 0x202408e83bb076a 0x391c01d88c1022a 0x39ea01dcf2d0246) (w 0xd3c34b41158766 0x19343b9870507ee 0x47618283010eea 0x261454785c90b2d))) (q (q (w 0x4741fd86fd0e02 0x3a431889270b56 0x249403388371236 0x352a091c91f1242) (w 0x2a3c08e859715ba 0x1bf438085ab130a 0x48c1578b6f158a 0x23741b9837701d2)) (q (w 0x20dc03383c9123e 0x3c84798411d9236 0x237408e8a250dfa 0x249431c8e8700ce) (w 0x2304723803b110e 0x2a45d4411d9caa 0x126425489010f26 0x27dc7358b148247)))) (q (q (q (w 0x48e53081231232 0xeec4938d6b15cd 0x5c4512906f0ed2 0xe2458f905306ee) (w 0x390420088090442 0x221c03383151c52 0x249431c891f123a 0x4747ae8e470076)) (q (w 0x289a0e5cafb0abe 0x17d484b89270c36 0x24a43dd8639123e 0x84c1128b1f0cca) (w 0x249408e81cb1232 0x18c444389211eba 0x15b2180cf5d124a 0x3f041b3857b1a72))) (q (q (w 0x100c20283d70522 0x72c48c83011d1a 0x3d7449286390b02 0x474723803b123a) (w 0x17cc30a83d68397 0x45c15785f520ae 0x237408e803b0396 0xd6e76583019c8e)) (q (w 0x6440e28e6705e1 0x176c2d1875488fb 0x315423e8f4f1bd2 0xf5c7468c17033e) (w 0x30e4178447d855e 0x281c6f48b77038a 0x11f44108adb0bb6 0x3a341ad8f3f033e))))) (q (q (q (q (w 0x305c1eb8c5514f6 0x4740e582af0602 0x1a1208ece470076 0x3c1c74141cb8bba) (w 0x31543c98065140e 0x1d541758315182e 0x95c723803b055e 0x3c1c1d74301823a)) (q (w 0xf5407f8a070142 0x47412b8e470076 0x3a8c48f435b80ca 0x3f1c49486391a32) (w 0xe2485389270cca 0xf5c15282e30802 0x6f435e89a106b6 0x17d448e80670102))) (q (q (w 0xc044908e470076 0x1dca171c80902e2 0x4543268b1f17d2 0x385418784010712) (w 0x249c30d86250b56 0x247403386311a32 0x18e448f88090bea 0x391c1eb82a50602)) (q (w 0xc04490902d0076 0xd0466482e886b7 0x23741ad83d501fe 0x95c723803b123a) (w 0x3f1c1718171023a 0x30cc1d742e38602 0x281c0e180371c82 0x391c091818f0322)))) (q (q (q (w 0x3a32091c03b05c6 0x391c09183d902c6 0x39f439541638076 0x10041c481150f76) (w 0x221c033906f061e 0xcd408e8257123a 0x48c1ed82a507b2 0x58c4048e470076)) (q (w 0x3dda08ac3011f8e 0x3e1440441238c62 0x19c5c58171037a 0x58e15787550102) (w 0x95c0b186151eed 0x3c8437e8989023a 0x3a5449081231482 0x19c01d81151182))) (q (q (w 0x5ca0b1ce4711ba 0x58c2ea85dd1a96 0x29047908701151e 0xbac1798123124e) (w 0x230474a8921055e 0xec08e8257022a 0xee03388dd1c8e 0x2ba208acb2f0d09)) (q (w 0x3adc6fc411d855e 0x58e14385ae8247 0x32520b9c50f0cc1 0x16a44d342878432) (w 0xb8e2ff85fb05e6 0x122a174c75d0afd 0x1a12139c5a704e6 0x38ac57443018c56)))))) (q (q (q (q (q (w 0x29c245435b985a 0x2acc2f08844875f 0x3cc223eceb71a06 0xc8c20082971a22) (w 0x13fe01d8923148e 0x147e2f6831d0bfd 0x33f2290c03b1246 0x178415b8c8d0af6)) (q (w 0xf64342868700d6 0x13fc1a0862507ae 0x248c46e829f0a42 0x13fe7238f770076) (w 0x1a14290c5e11e61 0x148403382e28af7 0x186c31089271482 0x23047bb803b1246))) (q (q (w 0x15ec49144ff89fe 0x40201dc4ff0076 0xec7964101899e 0x1bf42b98cfa8077) (w 0xe441188c7a899f 0x9741fd89d10a8e 0x1486336888889ff 0x13b627684f10e1d)) (q (w 0x2242278c66b112d 0x2a5a2bdc89915ce 0x187a2d7c6fd0ed2 0x130430380eb0cce) (w 0x3ae3b2872309be 0x31a224bc4971bf5 0x16de3aa8b8b006a 0x101420182911f81)))) (q (q (q (w 0x138c2188b948b77 0x14d42b28737146e 0x18e430788910d0e 0x223c1a085bb03ae) (w 0x13d401b83db0232 0x31a40178e4f1116 0x220c1ec90470076 0x1f522decd930f5e)) (q (w 0x436127810d1d1e 0x4342db85e11f9d 0xd2463184010d0a 0x220c2de90471a42) (w 0x4361ec80fb07b6 0x139c086806f10dd 0x71c1ed83d901f6 0x84c445820f0f0e))) (q (q (w 0x3b9c44d406f8416 0x10b45ca410d80de 0x2b1c44884e30862 0x28dc08686030c72) (w 0x1bc44d8cb50e6e 0x1f5c0e381d70232 0x84c4458af7040a 0x2092037c20b0f5e)) (q (w 0x4360a6814918de 0x13c405b86391b51 0x31bc2db8893021a 0x220c61d8a67016e) (w 0x18e42bf85a6821b 0x71e6de8a668293 0x226c34485cf1645 0x21fc3d78af707c2))))) (q (q (q (q (w 0x67c10282011116 0x1c4448195040e 0x74c0eb81c70012 0xbbc1798f071b7a) (w 0x30e405b875510fa 0x4347b341c79f42 0x186c21c410d838e 0x37ac6a08c3509c6)) (q (w 0xec3d788831132 0x7542db8874838f 0x220c4448f671876 0x30ec63743e1801e) (w 0xf861f088251ece 0x1c44185b71f41 0x10e61f081d51ece 0x10e621c8b9707c1))) (q (q (w 0x21d2278c6250c89 0x36641eb45b795d6 0x16dc17088751a7a 0x21d2170c889000e) (w 0x10e444482e10eaa 0x3d9a170c10d07c2 0x2c40558825031e 0x2a342b643e185c2)) (q (w 0xabc61544398ade 0x19c43368893112e 0xf8470c887d1112 0xb8405580b1104a) (w 0xb8472e8f6685c3 0x27940e742e19106 0x16de6c981ce87c3 0x46403780fd038d)))) (q (q (q (w 0x216c0e88ce503aa 0x63c6158347055e 0x18ec318888b05aa 0x18e4448843105c2) (w 0x2b1c0868885112e 0x108c03f406f8a42 0xd42e180d900b6 0x180441282690056)) (q (w 0x390c18c82ad05de 0x12643c388951da6 0x221416a885b0936 0x18e4170888b021a) (w 0x1bc29088970c62 0x1e1c82c889480df 0x19a444d849b0932 0x222c08688850ce6))) (q (q (w 0x1be037887d05c2 0x6c16183591571 0xfec0718157050a 0x299200dc1bf02b2) (w 0x115461040fd8bc2 0x1fea086c4890916 0x21a460241c78e8a 0x6c1fb42858bd2)) (q (w 0xb864c683f68037 0xe0417880652125 0xd6681f88c2868f 0x202a1c0c10d0add) (w 0x14862b184e31ede 0x158e45b83951139 0x1f622dec51d1b65 0x16f42b745c98cea))))))) (q (q (q (q (q (q (w 0x13345ee8ed88b7b 0x11ec28685bd1432 0x25c4763856f0e42 0x60c459447b9432) (w 0xe544eb4183926a 0x133644b88d112f2 0x492286cfd51189 0x18dc01245bd9716)) (q (w 0x181e17e82d88be7 0x2d442b28503157d 0x414c4c4825d0e6e 0x1e8a32bc11f0376) (w 0x314a32ec77d0736 0x34d47e746638626 0xa445724665880a 0x100c3328123180e))) (q (q (w 0x17341eb466b880a 0x183430a85810d0a 0x36fc21945818c72 0x13cc2bb8b2912ca) (w 0x13ec52486cd0d96 0x127c227895511ea 0x30b2219c9790932 0x113e5748db5058e)) (q (w 0x19ce4ab88f71d89 0x159233ccef307f1 0xc8469346998866 0x17e02f807e8d5b) (w 0x1b2e18e83231985 0x100c14883671985 0x3ae461646cd880a 0x36dc55985ba8db3)))) (q (q (q (w 0x1ba60c483db040a 0x1be678c85e11ea9 0x3d045db8f351265 0x3f640c48f190bc2) (w 0x18dc63146f98df2 0xb6c52a8b508e1f 0x18d4040862d1eee 0x1c3c63081d5192e)) (q (w 0x305c092829b17aa 0xd8c34484bd0a6a 0x1ba478d83db1e32 0x3f7c10181d70b1e) (w 0x6241ec86f90402 0x372c47044bd9fb2 0x1a122c7c00d002e 0x1be42c78c65097a))) (q (q (w 0x318a25ecfd90312 0x18b6342858f875a 0x2bb237cc4991e81 0x3682387c66d0d86) (w 0x362c17147238cda 0x40844bc861b0c82 0xc7c6618d570d0a 0x1c8c36c8a63185a)) (q (w 0x3b6478c85e10cda 0xf640b889f08e47 0xd8c179829b0e73 0x48c6fc8401022a) (w 0x1c8c78d8685053e 0x3c6476c8fd90bc2 0x19b47818f41012a 0x89c3d047239e82))))) (q (q (q (q (w 0xa6c155807b0d9a 0x3d5a03dc6850bae 0x1a5436a82a300a6 0xfec1f182bf0502) (w 0xb744c486fd07f2 0x171c7ec83c918b2 0xa6c4aa884f1e32 0x1fc40ee81b512f6)) (q (w 0x315439a47458cda 0x122c04e843b0e9b 0x21c04a87a11e82 0xa6c78c8fd90102) (w 0x255c47b8ed91436 0x31644ed87448ebb 0x15543f881dd0eba 0x2ba23a2c66d1db2))) (q (q (w 0x23dc50d89f90b66 0x2a9c1b945b392ae 0x1d767ec896504ba 0x3f643ae8c910e99) (w 0x20458589648e9b 0x1d323aec2db13a2 0x3c643ae829b08d2 0xb5c0df476b912e)) (q (w 0x1dac6aa811f0362 0x26241c9897b0eba 0x1dec37e8a251356 0x3c644fc8973112e) (w 0x64416642d79db2 0x117406e81d101ae 0x206484582111862 0x108c04080950aea)))) (q (q (q (w 0x12d46078c5a859b 0x2ccc27c84e1095e 0x18cc09389791606 0x268412e8965155a) (w 0x1bf437f900f146e 0x39147ef877b0726 0x19b4030895511ea 0xe4c65b44af8892)) (q (w 0x1f2c1548dde8aeb 0xb342578d550aea 0x3c647ec8a6312e6 0x1847a0897b1db2) (w 0x142443644af8cda 0x3c642578a1b0ad2 0x19b476c88f712ae 0x3b642848c08895f))) (q (q (w 0x15a447b89571e32 0x3b6447b89571436 0x1dac61988768a13 0x271c6df86411bbe) (w 0x20646ca87a1060e 0x17744d58a251746 0x1a245e387310fe2 0x1154275893702b6)) (q (w 0x2fb44b98505124a 0x3f7c1d18ed91e32 0x1d7628d89790a3a 0x190444b82d7095d) (w 0x18449b8da312ca 0x146c4bc845b09d6 0x2fb44b9851d1fbe 0x141a22dced91e32)))))) (q (q (q (q (q (w 0x55c1a98103020e 0x69c44b812706ea 0x2e8c32788191866 0x262451289a10d62) (w 0x21dc79086fd0dfe 0x1d742aa87f108b6 0x25e47ef89250746 0x146c28e84550a0a)) (q (w 0xf2478c8ed709d6 0x3b6449b88f71fb2 0x5dc4f8410780c2 0x1d1425341a78fe2) (w 0x129e083850888b7 0x35c40c818f156d 0x2acc0938eaf00fe 0x225c14d82b3065a))) (q (q (w 0xbcc60382912136 0x10142018cdd004a 0x159c28a845d124a 0xb542a880610a0a) (w 0x3d041668f190ce6 0x3f644ab88f71436 0x19cc4b986eb1db2 0x27c2257cf191db2)) (q (w 0x377a282c1770e8a 0x15bc28288190422 0x12bc78d810712f6 0x3d0433982cd12e6) (w 0x18449b8f191fb2 0x23dc76c8a1b0fe2 0x18dc4bc42cd92ae 0x1dec257c3a3112e)))) (q (q (q (w 0x368a284c06113ae 0x25944bc851b89f2 0xdb43208637158e 0x2b543a6456780c2) (w 0x28942b388970726 0x25ec28486fd1356 0x30b2375cf1908d2 0x1d162d986d9169a)) (q (w 0x159c37585b905ad 0x184108874512e6 0x286c2b78f1905aa 0x3b6478d84a70ad2) (w 0xb5a2dcc95711ee 0x122c7ef84570ace 0x2543d08f410782 0x5dc282845b0102))) (q (q (w 0x25cc4bd8061126e 0x1fc44ab88f71436 0x3b6425385690aaa 0x3f7c2dc82cc85af) (w 0x286c16b88191c8a 0x255c25385690aaa 0xb5e78d8ed911ee 0x286c3398c0b0e89)) (q (w 0x178425385690ade 0x255c78c8f1b05ae 0xb5e16a8ed911ee 0xf6430e8f7d14e5) (w 0x2f9c1938c2517b6 0x153450d86730d0a 0xa7c61685550aa2 0x23dc4ab82610bc2))))) (q (q (q (q (w 0xa6c6f4807a88b7 0x5dc35f89f10dbe 0x3c646aa8c93010e 0x1a242aa87f1126e) (w 0x1e8417f8ed91fb2 0x145466e86cc80f7 0x23dc4ab861d0426 0x89c62086cc894f)) (q (w 0x1a242a884a700f6 0x1ee76c8f190d0a 0x301c6df85cd04e5 0x25e401289c7059a) (w 0x155450d84eb08aa 0x12e417983890b8a 0x1014201856d0ade 0x255c1e082271fbe))) (q (q (w 0xb5c22d897311ee 0x3f6476c8f1905aa 0x2f3c33542738bba 0x255c20284030972) (w 0x2f2c1ed42cd91ee 0x1fc40bb89f10536 0x35547ec8061126e 0x3554043821f08ab)) (q (w 0xbfc2f482cd0426 0x116c4b982730f42 0x3b6478c82d505ae 0x25cc1398ddf1fb2) (w 0x3c6416a82d708b6 0x18403d8fd91db2 0xb5416b845b12e6 0x1ee7ec8ed91e32)))) (q (q (q (w 0x20842d180651669 0x87c109901f0326 0xc5c18a8cc90cca 0xf6c1eb8def18aa) (w 0x9ce15788f712ae 0x377c41085a1184d 0x305c80f81931bd2 0x3f6478c82af18aa)) (q (w 0x36646808332859b 0xabc0e28755160e 0x15540ad856885af 0x9cc4b982d7059a) (w 0x37bc1eb8c171db2 0x21dc78c82af11ee 0x1a2216bcfd900f6 0x208222dc5e10b66))) (q (q (w 0x33c80f87550b46 0x116c16b8211043a 0x21dc15788f71bde 0x3b6478c8fd900f6) (w 0x116e1c984ae85af 0xabc17682890ea9 0x12be16b856c894f 0x21dc13981071e35)) (q (w 0x286c7ec8f1900f6 0x255c47b8ed9095e 0x37ba03dc2d70ade 0x3f6478c810791ee) (w 0xc4c1888d2884e7 0x313c03d89471986 0x57a139ced904e6 0x5c417982d7872a))))))))) (q (q (q (q (q (q (q (w 0xf6c6f78979112e 0x92c1278873018e 0xabc47b8ed904e6 0x251c0f58fd91e32) (w 0xe54570427380f6 0x225c282c335095f 0x21cc06383d712f2 0x251c0f58ed9049e)) (q (w 0xbb417984a700f6 0x2043aa8257055e 0x14567ec8f1904e6 0x2f146808a7d14f5) (w 0x9cc04084a70a2a 0xabc47b89571db2 0x3c0a139cfd91e32 0x3d0469e88210cc6))) (q (q (w 0x251c25380ab016e 0x3f6478c82af00f6 0x3b6435c8f1c8a2b 0x2cbc34345679e32) (w 0x9cc40c85150ace 0x3c6476c8fd9055e 0x25cc1ae8d2684e7 0x3c6476c826110e6)) (q (w 0x2064139807b128e 0x1ec1ae89468acf 0x1a7427645a184e6 0x127c1f183e70aca) (w 0x974370813f0e7a 0x18dc561889713a2 0x18cc3f889650a7a 0x213c76c8061097a)))) (q (q (q (w 0x251c49b895511ea 0x9cc092897b00f6 0x13b42d08d2689db 0xa6c40c807b128e) (w 0xaac2b38e1504fa 0x13b64ab8f191fb2 0x385427686d912e5 0x3c6476c8fd90556)) (q (w 0x330a276c56712ae 0x3c6476c86b90db2 0x1e8431b85a08b67 0x1ec4a38a7b0952) (w 0x25cc2768fd91032 0x1402276c5670b66 0x1c8c1ed8c551efa 0x49449b8fd90332))) (q (q (w 0x13b40f581b504e6 0x2492280c07b128e 0x20426e848b087e 0x1cbc0de81bb0a66) (w 0x11865d384611312 0x35c426ec21502d9 0x10fc01b802d124a 0x204043848b0f42)) (q (w 0x1b7c14082dc887f 0x6f415f86bf07de 0xe241aa843f13e2 0x3b5c23086fd07f6) (w 0x25544278fd90792 0x7ac39187f112f6 0xa0603d8947126e 0x1e843e5802d09b9))))) (q (q (q (q (w 0xe2408c870f0916 0xfec0dd8081010e 0x1d0438289cd01ce 0x5c439a82810aca) (w 0x23d442783db18aa 0x1c8c7ec897b12aa 0x1ec4a3893703d6 0x4940ad87f108ce)) (q (w 0x14043f884ed04e6 0x12c21d845e8503 0x10ac66187350b7e 0x44408781090c5e) (w 0x40d221fc8f712ae 0x6cc39a84d301a2 0x85421f8c49035e 0x234049868c81a3))) (q (q (w 0x262435881bd01c6 0x116c28486fd0dfe 0x1e8452480d11fbe 0x128c233815b1e82) (w 0x17844b984990952 0x1ae434486870bce 0x255447a884f1e32 0x7ac139812507e2)) (q (w 0x3b6403d894709da 0x14dc2b0815b9fb2 0x251c49b852b0a72 0x6be28087f100f6) (w 0x1e840688d711581 0x17844b984a90866 0x261435c86890d0e 0x196c52b84670dfa)))) (q (q (q (w 0x1c8c1408e6f07f2 0x3f6428087f1035e 0x24dc78c85c71db2 0x9cc092897b07e2) (w 0x1ec4a384ed03d6 0x9ec0678b18835f 0x1224242842b01e6 0x173c0688627174e)) (q (w 0x12434486870bce 0x9740d887cb17ae 0x330c44b8b0912ca 0x255c76c88730c6e) (w 0xacc09283f111ee 0x25cc7ec81af0556 0x251c27682731e32 0x1332068c4eb00f6))) (q (q (w 0x249438289cf0272 0x10cc2798b290ea2 0xfc42e380d112f2 0x3c6425487a1024a) (w 0x9cc4b984991e82 0x1ec4a384ed03d6 0x1a240408e6c81a3 0x7ac2b2874101ce)) (q (w 0x14f40ad87f081e7 0x344079852b0a6e 0x25cc24f84991e82 0x23d44278f191db2) (w 0x4944bd893712aa 0x1ec4a384ed04e6 0x98476c40d1835e 0x2b1a068c0d11e32)))))) (q (q (q (q (q (w 0x35547ef86c320d2 0x86c10782210fe2 0x251c49b84a90f42 0x75c130897300f6) (w 0x3c6c35c86870d9a 0x3ce76c8f1901a2 0x159449286350865 0x35547ef853d0d86)) (q (w 0x86c10782210fe2 0x1d2c39b84a90f42 0x171c07986bd1312 0x25cc03d8947126e) (w 0x1a1c36681d704c2 0x3c640688f1b0d72 0x195c44b40d19db2 0x3f7c3f883ad02ee))) (q (q (w 0x42cc10d8d55024a 0x10147148def0712 0x24dc47b8fd90802 0x1e8403180d10a6a) (w 0x3b6461689730952 0x3ce78c807b128e 0x3c6c4bd8bbb10ed 0x12643d08f4101e6)) (q (w 0x3f6461689730952 0x1ec4a38f191db2 0x1340d3415b85e6 0x122404080a71aaa) (w 0x12647a084a90f42 0x3f642f085cf12e6 0x251c49b8f191db2 0x4940ad80d100f6)))) (q (q (q (w 0x26e44f841a78536 0x1fc42ad817708ea 0x3c647ec8723009a 0x56c03d8947126e) (w 0x1a1426a829b024a 0x30020d7c0d11db2 0x3b6425e8c0d0ece 0x1ec4a389571e32)) (q (w 0xba4781421b81a2 0x86c7a08b770ba6 0x1ec4a381af1032 0x3f646fc8f190566) (w 0x69c34284d50496 0x41c10dc0d11db2 0x2062139cf191fb2 0x12a43d081af06ba))) (q (q (w 0x61c0d3807b128e 0x3b6408381a71aae 0x3f6415582731c2a 0x3c6a0d3c9571e32) (w 0x1752079c1a701e6 0x18dc53d41a78ece 0x1a62140cfd904e7 0x1bf438189850e7a)) (q (w 0x69405180d88867 0xf6c02487350326 0x10cc28487cb18aa 0x3d0404e828106ba) (w 0x330c25484990f42 0x171c616806312e6 0x49429a807b128e 0x3b6478c80d1020e))))) (q (q (q (q (w 0x31a031c0f31fb2 0x13fa21fc24f0496 0x18cc4b289d1057e 0x1a042878de71356) (w 0x45426687cb0bba 0x171c1e483f90a12 0x56c47b895712aa 0x10fc44b834b024a)) (q (w 0x39bc7ec80d1020e 0xfc403184991e82 0x3c6476c807b128e 0x301c330434b81e6) (w 0x2ebc2ee85f70b52 0x2a3c39e86291aae 0xd2c38087030866 0x1ec4a38f190b8e))) (q (q (w 0x10fc0ad80d10a6a 0x3f6476c80f300c6 0x18e78c8ed9030e 0x3c6c20083ad180d) (w 0x41c09280f300c6 0x1ec4a38f191fb2 0x33c6f4848880c7 0x12643d08f41041e)) (q (w 0x17840cf89730952 0x29ec60381150806 0x34403d89471e32 0x3c6c76c83db00c6) (w 0x331c43b40f39fb2 0x315407983ad1516 0x3c6c031807b128e 0x1ab44b940f39fb2)))) (q (q (q (w 0x18c4ab86cb1c2a 0x3f6478c80f30556 0x41e78d807b128e 0x3f7c1cd850319d5) (w 0x1b344bc8221030f 0x14d43428d570c36 0x225c1558ed901a2 0x3cc1578125075a)) (q (w 0x1ec4a38fd91e32 0x35521a5c1071e36 0x2040538455009a 0x173c24c8f410912) (w 0x3b642fa832d0696 0x56c068807b128e 0xabc09282ab00c6 0x92c7ec8f1901e6))) (q (q (w 0x82c0c3404d820e 0x25e420188190c36 0xa7c23e81af0d0a 0x41c02689730bc2) (w 0xaac09283ad112e 0x3f6478d80f3055e 0x1ec4a38f191db2 0x1f2a026c0d10a6a)) (q (w 0x63c1d1823919f2 0x18a41ec897905c6 0xca470a861b06c6 0x23dc4ab821b0d0a) (w 0x178402683f100c6 0x3f6478c82b31db2 0x3c642f081af1032 0xba42c440f39db2))))))) (q (q (q (q (q (q (w 0x3f640798ae9022a 0x3ce76c8f190bc2 0x376c3d0849b0ca9 0x251c76c80f3063e) (w 0x69a079c06300f6 0x3f641558cdd0bd2 0xa02083cf191db2 0x41c195821b00f2)) (q (w 0x13403183f101e6 0x3df410a811a830f 0x2a14320835d0272 0xe8c10d87cb07b6) (w 0x25e421983fb099a 0xcbc083832b030e 0x494079897300f2 0x251c78c85c71fb2))) (q (q (w 0x56c068853500f6 0x3ce02683f100c6 0xc44166819f02c9 0xd1c54285150526) (w 0x225c3e5833d018e 0xfec1c483950746 0x251c47b85c70866 0x56c068853500f6)) (q (w 0x33744bc804d00c6 0xabc1eb8c171db2 0x1367ec8f1901e6 0x25cc2f081151bf1) (w 0x3cc1578ed9009a 0x1692026cfd91e32 0x3b4c1888755018e 0x12a47a087a10152)))) (q (q (q (w 0x3cc15780630932 0x1ec4a38fd91e32 0x4742f085b080c7 0x3b647ec806312e6) (w 0x13602680f31e32 0xc4c18681151e39 0x3c641578ed90bc2 0x18402640639fb2)) (q (w 0x202c80387e4809b 0x24aa030c1e703e6 0x3a7c63f407b8782 0x24d418a8cc90f2a) (w 0xf5c5348def18aa 0x31e15788e1125e 0x129c032838319e9 0x37bc03189d281a3))) (q (q (w 0x19b47ec88e11e32 0x34463140f3809a 0x37bc35c86870666 0xabc62a83d7182e) (w 0x318c31b862e81a3 0xabc62a83d7165e 0x29ec1a3816a820f 0xccc1258cf70526)) (q (w 0x2a1c08386850bd2 0x15542a8854d0e42 0x304079892b01a2 0x305c76c80c7125e) (w 0x37bc03182af07ae 0x13433688e11e32 0x12c0b740639fb2 0x31e1118a1b0e42))))) (q (q (q (q (w 0x28540d2908d02c9 0xf24606804b042a 0x346026866d1fb2 0x1d54079cd99203d) (w 0x2f540b780cf0412 0x31c068842b09a2 0x24bc60b8d0306c2 0xc2c78e8f3f2102)) (q (w 0x37bc03187950622 0x3b64026866d11c2 0x3f6478c82af07ae 0x9e431f8152820f) (w 0x1143aa816914ba 0x134408380cd01a6 0x420406380d10856 0x378c79f8d0306c2))) (q (q (w 0x1e54188830b1e3a 0x305c1eb8c5500c6 0xabc470892f1bde 0x3b6478c804d0cda) (w 0x208469e40639fb2 0xc44054809b18a6 0x3d0204dc4a7055e 0xbcc6f740c7893a)) (q (w 0x3c64026866d11c2 0x2dc23540cd9fb2 0x32642ed8adf1016 0x95c44488211d22) (w 0x19b41758a5f18a6 0x18c7ef82af009a 0x3f6478c84a7019a 0x5c4700888881a3)))) (q (q (q (w 0x355441e81bd0aea 0x3d0450f80af016a 0x129c04080cd05aa 0x3c6404d879503f2) (w 0x3f7c026866d1fb2 0x1bf424e898900c6 0x3f6478c809b0f2a 0x19b40688313126a)) (q (w 0x9cc49c40d1809a 0x7e406883fb0746 0x19b4125809b0f2a 0x3f6478c82af009a) (w 0x26e06680631fbe 0x15d441086411111 0x2d46aa86d31a7a 0x19441e80b11be6))) (q (q (w 0x18c7ef808105ca 0x19b44708def019a 0xabc62a8c17009a 0x3402068cfd91e32) (w 0x34e6f1826f1042 0x1bf43f281ef07f5 0xdcc4058a25200e 0x34c44483931d22)) (q (w 0xcd4068875504ae 0x24bc76c809b07ae 0x3c64157804d0cda 0x3340318fdf1fb2) (w 0x24d41098c7e80c7 0x67c18a879501e6 0xc5c69a83db1e7e 0xf5c4978c551992)))))) (q (q (q (q (q (w 0x26e15788e11bde 0xbc40328ce70325 0x34d479f819f0136 0x37bc62a83171992) (w 0x18c78d83db07ae 0x3c6476c8fd9055e 0x13433688e1125e 0x26e07f8f4e80c7)) (q (w 0x2224066c643122d 0x764757811f0242 0x17847e7834881a3 0x24ac069c62d075a) (w 0x100420182250442 0x3b5c0688fdf1496 0x18c092804d0cda 0x3f6414d8ed90102))) (q (q (w 0x8847ef40f39e32 0xcfc4cb80d10b76 0xf6c14d80f30012 0x3c643f2809b17f6) (w 0x494026866d125e 0x35547ec808100c6 0x3ce5258b6c81a3 0x24ac08f83ad1111)) (q (w 0x41e0eb821f1d5e 0x46e201835f0b75 0xa6c0798fdf020e 0x3c6476b83db17f6) (w 0x494026866d125e 0x301a083cfd900c6 0x1a1a08ecfd919de 0x87c0cf892b0b1e)))) (q (q (q (w 0x3fc1ea811d0806 0x19b46aa80d1020e 0x2040318125009a 0x274a068ced91fb2) (w 0x41e069833f19b2 0x84c3ca83db1256 0x1004201820f038a 0x134336892f1e32)) (q (w 0x3b647ec8063024a 0xa5c68889d28273 0x1e545fd892b1e3a 0x83c0e283fd0426) (w 0x3f64026866d1e32 0x16ec08e415b9db2 0x34409c835f02b6 0x346026866d125e))) (q (q (w 0x3c7449a82971a21 0x7143ca8bfb05fe 0x1343368f191c52 0x10042028063024a) (w 0x4e67ec8ed905e6 0x3c747ef83ab2151 0x19b476c8fd913fe 0x26a0adc389009a)) (q (w 0x56c5fd86b9033e 0x75c1af81391aaa 0x34417984050802 0x3f640408f19066a) (w 0x18fc49840d19db2 0x61e12e89170273 0x182444489391666 0x38540ad83ab0776))))) (q (q (q (q (w 0x494026866d125e 0x27fc7ef838900c6 0x3c647ec82ab1db2 0x2af4113892a834b) (w 0x1cac17f86090f2a 0xed444489351272 0xb7c0d28d3b08fa 0x1af435f89a10dbe)) (q (w 0x75c1fe89f1037a 0x18c092804d0cda 0xe241ec81710536 0xf5c15589ff1fbe) (w 0x69678c8fd91db2 0x3244958a110fc9 0x27c419681e503b2 0xbcc148847d06ca))) (q (q (w 0x24bc0d284050b76 0x18c092804d0cda 0xf640b8829b0102 0xf5c15589ff1fbe) (w 0x69e78c8fd91db2 0x304148847d0659 0x71455d84050b76 0x19b449781a71016)) (q (w 0xaac1ec8063009a 0x3c647ec8ed907ae 0x7144f88d54834f 0x100420182f303ae) (w 0xf6414d8171034e 0x204031812507ae 0x3c72068c0d11fb2 0x69e78c8fd917f6)))) (q (q (q (w 0x3dba0d7c1e30e55 0x403c2be825d0272 0x144449541399112 0x4e410dc1d71ae6) (w 0x3b646aa81af1fbe 0x3c6c0408063024a 0x134336888901a2 0x9ce0eb81ce84df)) (q (w 0x24aa140c6330785 0xb365a78dd5153a 0x403c12e89310502 0x22240408fd904e6) (w 0x9bc09280d11e36 0xa4414b8d11126a 0x3b6403180ff034e 0x3ec026866d1e32))) (w 0xcd41c4835f0692 0x34f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,239478555724302879372056982676053456799775627191435274),(17,8377647825138995449960361045000223),(18,16644579511),(29,14362787926),(31,693282995252667918627511648273),(38,1982578),(45,842260552030011537),(47,918828892453724301),(48,6899847944986410885137),(49,1982639),(51,14362001441),(55,100067303481398),(56,995394484165582994),(60,1080969475833340078),(61,76472970679705356936675418),(77,806231205188165775),(78,129206508986507),(99,133054732312593),(102,12281659478),(104,16241926287),(105,344405969237706374549358508161595949719599),(106,6493974572909001244807),(113,708186330525489717430808944659),(115,71946493676246668789299004826024402958),(117,123323051700608133906350132),(118,282270278373146871828672757766),(121,7121285480150742540412),(126,9335137998013403193519),(128,121510397894811),(131,1551066594723499218833155001351950448949862417211645616145),(134,1026942225639661710),(138,1139540460647653546),(139,873804443132747949),(141,1026926829926441120),(142,16241860778),(145,1139547061408858297),(146,1425454),(148,76473745411448850015985837),(156,30242229039240902929517245944213790734),(159,19647258394225192691089440),(160,968361341327909006),(163,7158160953350030549130),(164,1053969871657287846),(167,139103321718941),(168,12987070831177367224352),(173,4908821024858329159071106488066062),(174,9039881982802352586920),(175,19647110820264355939172366),(177,2271889873848535090615370587144226),(185,616567892599432052358900023449),(186,85765866643483),(188,711654509138894875),(193,1080966172666748955),(195,405371249154711591),(209,279798327561762288056119066655),(210,73147133363161315359842318),(211,1089972826864509071),(214,8486322025807343861928),(215,19647110851799448935407630),(216,34154552728566677006180377),(227,122114716163302961300955206),(229,16980541549),(269,9334917279297175240737),(278,64684431147822691342467158),(281,215418191336774992334095114254),(283,52896666536813259746492494),(284,873792345753075846),(285,873796743799586950),(286,124804368777350),(288,14905419600110310195234),(289,873791246241448070),(290,873793445264703622),(291,873797843311214726),(297,1117019163707097185),(298,107214464712872),(304,139104396075228),(305,10847144907794660253702),(306,12483428368),(307,1085463728873414795),(313,87421510402081),(314,1035927981531660455),(315,1035937327380496551),(316,1035927981128999046),(317,1035927981531652230),(322,76473524266702093262626986),(323,1026944423119003801),(327,8597218666330316988586),(334,2170465435547780508135207559380998),(335,139104932995265),(336,6862832853051513225232),(337,10994736881380184383498),(340,123708548259985),(346,6862972516324592582815),(347,1053937981860438154),(348,1053944579064422538),(358,6899798440030629666906),(360,130302598029450),(361,12618505269611430862870),(363,299601136580988802734108131342),(368,19647258430245742634549270),(369,72846488039983529633185824),(384,139104060350645),(385,11806461178465904492561),(407,1080969475564880016),(408,31435871654542306642878486),(413,11289920815357093109778),(420,1089971177462849682),(427,62476231120297846563851675032787419202),(428,864778000343449633),(429,91283234518902517702975526),(445,131953878524016),(448,8412728729037641613454),(466,1859799),(470,106115153797167),(471,113812742332561),(480,9335079445720152088721),(481,1116998273120780440),(483,1116994424628682904),(496,55012028466727876987764790),(498,123617277192009961460531234),(500,106114214764697),(503,2515266397298923014271456770277404),(523,133055135768722),(525,14942313105852063088706),(531,626472622171607640906309058729),(538,12027736546106405347334),(539,512565815771121345115649622159),(540,1085491218274975904),(544,127007485706375),(545,963883583378350214),(546,1035941177416278150),(547,139104932995279),(550,76171477234209772585320600),(551,9335137998015013798062),(562,12175328519691929477130),(564,129206509101195),(565,113263389532298),(566,1382800026555699317580573137118768429172752410),(567,128656552321162),(568,968387730009694353),(571,5132063716900395002652669618176157),(573,68917073685218818488737937),(574,76473450263543670596026540),(575,39383004321649422390278953561750642830),(579,65287897906425678936473735),(587,15053052125886106165314),(592,14942371661443848749073),(595,1058448728514699406),(597,247617025176151133020431597584),(599,36572404367797585294180384),(600,9150548933144977547322),(601,1974501),(603,58034306050206611356115008),(604,9335174022963675021472),(605,9335079445720152137881),(611,8560262138231797121159),(612,14905527722240192970804),(615,1445780281935847462),(627,896316391606640786),(632,76473708779194222143520949),(638,123314123386405014953541657),(639,29233400303439875901493617949847202666942040473632),(642,54103894832584708849975328),(643,307044495029234019142147137554),(645,76472970819354333613318338),(646,8265006119717513207839),(647,9187505488733100589209),(653,299615645461887267888804659225),(655,139104395731117),(656,846815671117875965491073966150),(658,2292130182306663800595177550299156),(672,138553498763357),(673,123315045737123898500702274),(675,747805852612901954708832616486),(677,7140032177226189398194071995605024),(679,310374907104527836830436858834743096090760),(681,9187505493130475733149),(689,9150449853946866901047),(698,19647073926776208520060942),(699,194621209395299),(701,931005871429744064899861381174),(702,16926990841650492131688462),(703,16242262243),(704,139104530227387),(708,124806650757288),(709,1053939631262097546),(716,31435871654537908059422734),(719,128106460790951),(727,124528251295934270784405529),(728,1121529364297384163),(731,5903674260600472551478),(733,1026926829993549984),(734,1058448728715903022),(736,1080992019110232232),(737,1117020816129196200),(740,102265051111452),(741,581901340111435754874072531138),(744,26297162157915291007500302),(751,2515288693821595256373964144181282),(753,1085496716705767594),(754,9150666047630171045977),(759,139102986543277),(760,1080994218401956012),(761,1581239),(766,1008893188419747873),(770,931039112868091513011654033446),(771,11142342363015744405542),(777,626470506330030852427186978985),(782,123709555220639),(783,13724936101522781667380),(791,1117027414004367540),(814,9150269686871960772624),(815,4464634531228745654297),(821,42041866003515193070733563157533687952),(828,19647258394216945615585294),(831,888878731603387024313852297264),(839,113810661818503),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,299615645646426766220542205984),(849,3514655),(850,3547439),(851,3285257),(852,3318025),(855,3481873),(856,3449113),(857,3514649),(858,3547417),(859,3416349),(860,139103993299117),(864,9150593972441799458873),(865,3579078225696647274521),(866,14499591230488700059682),(867,14647165183078376472610),(868,14794739135668052885538),(871,788217906391629963),(874,3186987),(876,139104396075177),(877,2629935),(879,3481903),(881,106114617548960),(882,3186995),(884,1026926830463213725),(886,2892087),(887,2548015),(890,3547447),(892,133054732312673),(893,80273610948675),(898,3547457),(899,3318087),(900,2515308503280075497729613917339700),(901,465523393786755840861655188370248951742470),(902,8965991420965225054342),(904,711649014735487006),(905,1035908187906162790),(907,3383631),(909,3481935),(910,3514703),(912,8412728726838417309849),(914,76473708765688922161709228),(915,3449175),(917,16926990841650492131713038),(920,86749762600709384632279065),(924,463043373662804197161042173966),(925,1026923531458674856),(926,3514721),(927,1080944184179867760),(929,702641815480746012),(932,3023207),(933,3449191),(937,968361891486376071),(938,1058448728514674830),(939,1116972981198831736),(941,9150593984536695742522),(943,1053922586415644778),(947,2040035),(950,1859767),(951,68611004897670781668360230),(955,1013423729370775712),(956,122408203798455938494070850),(957,96718234826095207838384153),(961,819754099772031030),(962,113812943519879),(967,139104530301109),(968,8265069192107898028065),(972,810742502202146832),(981,47153715432770366409023521),(982,72846340947973834312057026),(993,10551947454772330766350),(1001,1026919683100868776),(1020,68917073730254814762475673),(1039,11437373169657520209951),(1040,16242229475),(1042,819735405792378934),(1044,16913031354),(1046,864771402066083904),(1047,1085496717645291693),(1048,7896026202252887867535),(1050,927821796849270862),(1054,80273610948698),(1056,1008886590141939808),(1060,10469466140),(1062,1080987069428400270),(1064,7158129427602614665262),(1066,9150422813659485626426),(1068,132504104468526),(1070,1612416774937829414),(1071,8892195431967533416464),(1073,1364647868610920486),(1074,932333094467453073),(1077,11437373169657520111641),(1078,76473229087284363116740802),(1080,7121262956105425625142),(1084,819734304602726454),(1085,1080977172481187894),(1106,8265105217604838694970),(1110,837768498281513018),(1112,963853886832238615),(1139,86441553801710807428620317),(1145,1139543211440201929),(1156,927840490828922958),(1158,15705161806),(1205,626472622171585122908642017474),(1206,9298167937122211668057),(1208,2064618),(1211,16913399920),(1215,1080969473349263407),(1216,1117024664017289336),(1217,9335137963375833579550),(1218,3383655),(1219,2941249),(1220,3383583),(1221,2629919),(1223,132504104575136),(1224,1008905284121591904),(1225,9150621011627119288416),(1226,3088695),(1227,6420237140058287759494),(1228,1950094376537817120),(1229,2941215),(1231,12550815771),(1232,3449209),(1233,1445722007819452472),(1234,1445722008624889912),(1236,8264979067335235330075),(1237,3383599),(1238,3088671),(1240,1697910392007360544),(1241,13872496542763753201752),(1242,29319808829440772280672285),(1243,15839617219),(1245,9335079445720152416409),(1246,36573843430029008950460454),(1247,1080990364070625377),(1248,1080950781651984414),(1249,3427974836415235819003942357270562),(1250,3481959),(1252,13892804747),(1253,129206509478030),(1254,3547423),(1256,11142297321521979711530),(1257,131947905630225),(1258,34156139369243293977493518),(1259,11806425149669892284448),(1260,1080949679992873053),(1261,2482463),(1262,13892698183),(1263,702611024255623227),(1264,932333094467477639),(1265,1917114),(1266,6715331001493094449206),(1267,1008911880251637793),(1268,8965991420966902775942),(1269,932354531118497878),(1270,1013406134097330321),(1271,11437526296992653131814),(1272,14508844018487257410519054),(1273,10551974489564368805902),(1274,139104596893867),(1275,1013416029701980302),(1276,139104396075240),(1277,1139543212648317130),(1278,19647258394216945615552526),(1279,9334921798841869369497),(1280,123708548317337),(1281,136904298463385),(1282,932341340871843994),(1283,963850593868234838),(1284,1116992773347090489),(1286,106692167985821077882535953),(1287,1085473625417785504),(1289,2064570),(1290,707150362641645626),(1291,1134987379708313724),(1292,9335079445720152146073),(1293,9335079445721964413122),(1294,1139531664957218976),(1296,5866722219609308217422),(1297,11843165506083527901201),(1298,3383607),(1300,1445722008624758840),(1301,11843201539279130247199),(1302,19647073926779507122053142),(1303,2810167),(1304,195611453197918226425913270294),(1305,1292580927314640918),(1306,26599578080272879938953242),(1307,3383639),(1308,3088727),(1309,2547999),(1310,1292563332980850710),(1311,7896026205551691227270),(1313,9150593984536427307062),(1314,869297544769192109),(1316,14315123807345938333762),(1317,7121285487298574753916),(1318,2072805),(1319,720663362091032723),(1320,842261101920067731),(1321,12550815883),(1323,29319845722916825407553568),(1324,869290946692645017),(1325,7084265876919165763648),(1326,842260551895662682),(1330,1062978718233223343),(1331,932341340804694166),(1333,1094504467595583658),(1334,19647258394225192422604814),(1335,9335079445721628868802),(1336,2941271),(1337,7637843854910089724038),(1338,1035945575462789254),(1340,26599578080260235488075790),(1341,1089973926376145066),(1343,13208413754460270542886),(1344,19647110820264355939139598),(1345,139104395993293),(1346,121508115734677),(1347,116560246309013),(1348,14508844000472858901004302),(1351,3481969),(1352,102816283877523),(1354,1103483625746464920),(1356,11806208971939372072977),(1357,7084382987553988771984),(1358,79172421296218),(1359,128657693171867),(1360,1695939),(1361,1035877396009836583),(1362,1035927975893524519),(1363,12550750259),(1364,12549775403),(1368,113809588076679),(1369,102816753819802),(1370,31131869222130632009891854),(1373,6899798441129872670736),(1379,7651115062),(1380,36573843362457421347078166),(1381,113811198918791),(1382,1116998270905163831),(1383,1080963971429089297),(1384,13872496542762075086873),(1385,13208332681418425950255),(1388,16980476021),(1389,129207784136843),(1393,96718529974000387191210001),(1394,1067478468093370536),(1396,1139543212648317098),(1397,1058448728581857422),(1399,1139544862318485724),(1400,134700644655253),(1401,1080987066475610142),(1402,7084261359569871495198),(1404,932341339932188702),(1406,9150670556728431075526),(1407,626470506329548899088008151072),(1408,1117027414004408500),(1409,279794095952431733781381193750),(1410,19647258430258388293386262),(1411,96218677321870),(1414,111230510447905627165220912),(1415,132506990731465),(1416,1135030814645682332),(1417,1855617744771940408),(1419,123708816728209),(1422,8855301948225745174700),(1423,963870386419859479),(1424,8412710712439907877058),(1426,864770300876283968),(1427,9150670557827942875336),(1429,139103321710749),(1430,16624574910307145563291670),(1432,8412710712440109154446),(1433,13872496542762007986201),(1434,1058442130840731787),(1435,581900130410798836606309752970),(1436,151046518514938761147261861910),(1437,614090802155988457352766619792),(1438,9150454355355659141272),(1439,87421711687819),(1440,131947435778065),(1442,139104060383445),(1443,1013397337668722827),(1444,1080963972637048849),(1445,1612416766616059942),(1446,7084346957107501006992),(1447,1013412731167121555),(1448,12986944727638752886809),(1449,6715263390866586460175),(1450,6715398548333900587023),(1451,299615645461891771489036132384),(1452,16107651184),(1453,26599578134303431016529942),(1454,29319845722898681519357974),(1455,10551929459065653248025),(1456,123709823656081),(1457,11806479192865420607517),(1458,36574286084320138514333728),(1459,1085497268072095913),(1460,93469629595694),(1461,86441553801713007995387935),(1462,106115221397657),(1463,792340264944765192415425789984),(1464,36573843362462369485094944),(1465,72846488039968136470396960),(1466,569517707961641409315949715604),(1467,121509860958346),(1468,1544765462205054998),(1469,26599578080273431238426646),(1470,4612122915974116933661),(1471,1396214294534086678),(1472,1292563883072307222),(1473,16926990841650492131721238),(1474,1139544312227045589),(1475,927841588460920886),(1476,123708011643033),(1477,1058448728716075162),(1478,10551785325185745502233),(1479,47153494062834282639663137),(1480,7969714103204348854407),(1481,873792346357121158),(1483,102265051635847),(1484,139104597450925),(1485,13097638680886774136866),(1486,1058448728715944075),(1487,4464548965583463874585),(1488,3514711),(1493,1616822506151526422),(1494,15101239456),(1496,113812742332551),(1497,10551929453568162258970),(1500,13208413754460270772294),(1502,102816283877533),(1503,132506923172013),(1504,12618009843415447429145),(1505,11806208971389213605905),(1506,68915929865478614002499726),(1507,15201256648396795215928),(1508,12655605966224877092920),(1510,87971601694743),(1512,1540340479873966102),(1513,1062978719844114637),(1514,9335079443521531822237),(1515,9187505471138766872729),(1516,132504104468625),(1519,1085473625417654417),(1520,2454411750218014255928607238258705),(1521,299610809352780439751368302624),(1522,113643491673817066601381971),(1525,1103515515208163498),(1526,1139543212648243401),(1527,1002758937318736161087940681743),(1528,102815948316811),(1529,129205166907531),(1530,123616354638624696635285538),(1531,9298240006265349996719),(1532,106114214731921),(1534,9335137998014946812064),(1535,932333094467485841),(1536,71335294353922738880110792),(1537,8670987639222433071242),(1539,1089973926577488042),(1541,8892393606853006991505),(1542,123160135016604),(1544,112736502093620529255030818),(1545,792729753027223687),(1546,10551929453568162258958),(1547,129205167055002),(1548,1139543762806857955),(1549,106115221397649),(1551,13893156879),(1552,1026942225639629000),(1553,7121285473553404272764),(1556,932333094467387531),(1558,139104396075184),(1559,8486322025257252274310),(1560,1013412731167154318),(1561,113812742463647),(1563,133603213615274),(1566,1058470171071824010),(1567,106115020095641),(1568,106114483224721),(1569,133603213394067),(1570,138550679658550),(1571,16912924726),(1573,932341891634348177),(1574,36574175471422335722389542),(1576,869295894964723857),(1577,1040428282691272873),(1578,12550750355),(1579,869296444452053046),(1580,10551947455322220896270),(1581,1819518576525467666),(1582,1139543212648046767),(1583,8264843959342521901081),(1584,12550594707),(1585,1103514961828012178),(1587,139104395583661),(1588,873796744135131270),(1589,131956429406352),(1590,66799055198962212339302536),(1592,7158124910807975280774),(1593,968361341193633882),(1594,864774697849143329),(1595,968376734960574611),(1596,1139544861177446556),(1597,11031603344631304355874),(1598,279794095952418218034696757270),(1599,123152886349841),(1600,614090803521052000414050689121),(1601,132504104665261),(1602,1445686270402904102),(1603,76171182131329593450250374),(1604,963870386017198219),(1605,8486511180284925698087),(1606,614092012926716688527108096178),(1607,716156463526002778),(1613,1080987069697228864),(1614,927828394320977935),(1615,16913268832),(1616,138554573062223),(1617,13825450062),(1618,16913121358),(1619,138553499172977),(1620,72543814246069859320078369),(1621,16913006656),(1622,255042247670909129261354000398),(1623,12617969311018801094687),(1625,106115020071065),(1628,67706930240854047609593887),(1629,26296202859679909463449614),(1630,16912728094),(1631,1080977170870575134),(1632,7600923336362504347663),(1634,8412584591307564245134),(1637,132506721837201),(1638,788217906391597191),(1639,788217906391621767),(1640,8412526042313250930856),(1641,8855094756801476567119),(1642,102815747006603),(1643,873801143859667114),(1644,8892357570357997478059),(1645,8892199937224012447774),(1646,1139547061408850093),(1647,864790096045736000),(1648,1080987068757311552),(1649,58034896418080613427060769),(1650,842260551761551502),(1652,1008919579114733632),(1653,36574286124867380446691360),(1654,7084391984856363483200),(1656,9297870667660967288857),(1657,8486466157489234174016),(1658,8670996648620509708426),(1659,101716571013289),(1660,87421443252359),(1663,1139539913509134509),(1666,8264857502583775559738),(1667,1013397337601654926),(1668,6494033124652764766344),(1669,131955220553818),(1670,1116976276981891161),(1671,1008908581582118970),(1672,1139543212648366256),(1673,968361891486474387),(1674,8412728725738905682080),(1675,788217355763310608),(1676,1139544862251368620),(1677,788217356300238983),(1678,123151342755857),(1679,123158389186577),(1681,123154966724687),(1682,1116971880478941263),(1686,102815075917963),(1687,139104933011692),(1688,7600878270131204579382),(1689,684626315781611544),(1690,76473413397078220452782240),(1691,76473561182699992212930731),(1694,8670987641421523443850),(1695,1058470170803527855),(1696,1116998272919207993),(1698,6457072074813548388382),(1699,8892141388779454971934),(1700,932325396946477086),(1701,13577348635934797389872),(1702,111225640025577860217970735),(1703,8892141388778314014750),(1705,1058448727910498350),(1706,16241639454),(1707,139104932954293),(1708,15704768542),(1709,9335174030106943537182),(1710,5801279225698446291890249360736270),(1711,12483543070),(1712,139104597450987),(1713,1008911879848984609),(1714,9150404799260976144438),(1715,74959009283906837427200087),(1716,1117015863091470423),(1717,1117015867252736089),(1718,7896134288640320413774),(1719,1914087023150120998),(1721,864777996384026657),(1722,123709554942105),(1724,8412728719690920362137),(1725,127004197142558),(1726,579425459516324627911827079302),(1727,702645114417979425),(1728,217903743965704388027491803161),(1730,1103511113872875695),(1731,918845935957803149),(1732,7121262966551994310710),(1734,65288783476248604570755208),(1735,7600878300365559554063),(1737,716156463526002742),(1738,123709823377553),(1739,9335137998015013961932),(1740,15235178663),(1741,9150454355355390812312),(1742,1134987379708313691),(1743,1135030265225281660),(1745,299615645461891771488432029721),(1746,108202698242195238399959087),(1747,9298194954321929101383),(1749,7084252339176946802713),(1750,864778000075071521),(1752,886434587192676242981432901662),(1753,8412728726838350250144),(1755,106115221414045),(1756,113812943659143),(1757,8412728714190879137937),(1760,15839289450),(1761,1116991675178483832),(1762,123708011643039),(1763,139104395591853),(1764,711654513434615946),(1766,2398328957001978265617),(1767,1053945129088696492),(1768,188030850195478),(1769,7084387477404552478753),(1770,842260551761551505),(1771,139104395952301),(1772,132504641413265),(1774,107212048482320),(1776,12550815787),(1777,8412557571359201657000),(1778,788217356233130129),(1780,914333540103209116),(1781,9150548930945954291766),(1782,13872496542763753201720),(1783,1058452577610760367),(1784,1085463728873414798),(1786,68915893003520062491336849),(1787,8486430102296889712670),(1788,1139547061408858292),(1790,74961702841849758124449944),(1791,55616380669045303061651592),(1793,7637740263871517638790),(1794,9298240006267967250602),(1795,138554169868318),(1796,13208413754460270772262),(1797,9150269686874108518416),(1798,1013416030842986649),(1799,4464580488031405129753),(1800,8375664084311025746090),(1801,1008893188151312417),(1802,1026919682631098536),(1803,8486430115490425069607),(1805,9150422813660022513722),(1807,9150620988537844391975),(1808,1094476967924981783),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1812,106114684543121),(1815,11806425149670160719904),(1816,26296534901072137126412313),(1817,2398346975798534291481),(1818,23878056036510077672480790),(1819,15033172027),(1820,702640713217318928),(1821,136904298455193),(1823,8486213926217247629345),(1824,106114617442449),(1825,1085463728873529489),(1826,123708548309145),(1827,14362820694),(1828,1860004240370647062),(1829,792729753027199111),(1830,10551749296938616569873),(1832,7895918111459421577231),(1833,873801142785794205),(1835,123617129618052973334986786),(1836,932347937874485393),(1838,1013416581336916125),(1841,788217906391629969),(1844,873804443132616861),(1846,1067482318196007054),(1848,1121520017038639257),(1849,8892366571509669814442),(1850,76473265962755912398971036),(1852,569514986697843049748151656590),(1854,96768768655375),(1860,117570471175457090184601610),(1861,106114617417873),(1864,2398324453952576544793),(1865,123314123386407213305405457),(1867,15237276345301798739990),(1868,139103321694361),(1870,139104933011676),(1871,123708011618457),(1872,139102986379445),(1874,122406174417886809864421391),(1875,139104530170069),(1876,58035339139943329654644769),(1877,586820152796741659992583954464),(1878,9003105606939358675099),(1879,14508844018487257410486286),(1880,132506990272657),(1881,129206173704365),(1883,139104060121269),(1885,12618090908207934758934),(1886,931043344219167655751412285492),(1887,139104396075057),(1888,614091105974093065720967061646),(1889,16913317990),(1892,65288746582760457151651976),(1894,8117346603139205333137),(1895,11142189240628413808657),(1896,138555110015096),(1898,9150404801458388541468),(1899,1982589),(1900,2064626),(1901,16913465464),(1902,37783396393906147640672288),(1903,8965991420966634496134),(1904,16912613392),(1905,10588822942266880737311),(1906,26296202859673312393682970),(1908,1292558934397468686),(1909,14206428078128464511811598),(1910,8855473062466562695215),(1911,932341891634348167),(1912,14508844000472858901004305),(1915,8634040080387332194393),(1916,129205167022126),(1917,96768164479022),(1918,26296202859679909463449626),(1919,215418191336774992334095114257),(1920,1008911880251736097),(1922,108202661326189092844003375),(1924,12987052816778924843040),(1925,1116946039942357079),(1926,138554170064950),(1928,3691789782859409328379071029248014),(1929,16912678936),(1930,138552290705505),(1931,10551893420373096783894),(1932,1982698),(1933,16241918016),(1934,133052987965608),(1935,68915671611059932532818076),(1936,792352656692724705340707766304),(1937,1917111),(1938,106114751733806),(1939,76473450448206100000424093),(1945,67132504457827065467285634022837059613),(1947,15704752156),(1948,74054860457265503704383520),(1949,15705309280),(1950,7158178958401818673286),(1951,139102986346675),(1952,16242032718),(1953,8486367051903113371681),(1954,9150404794861318774800),(1955,792356585258722879859044245536),(1956,7416487435122425118868),(1957,58034269170230913495998497),(1958,16644522104),(1960,121509860958363),(1961,16108044400),(1964,11806208971939774726173),(1965,1916995),(1967,9664552976),(1968,15033909344),(1969,1139539910153076826),(1970,8486466127797655748697),(1971,12483739702),(1972,4316911943906366947368),(1973,12886425664),(1974,139103321694241),(1975,963870381855465495),(1977,240186664156269352916145717279),(1978,9150512907648506642489),(1980,8117346603139205382289),(1982,86871888846983),(1983,58035339135439730027274273),(1984,864793393640513569),(1985,98967590600829),(1987,102264380407942),(1988,6863008500583537827867),(1989,1597499),(1990,1597626),(1991,8117382631936224346265),(1992,8892389096106017382575),(1993,7416311777693990502540),(1994,8264983604474263158880),(1995,702640713217089569),(1996,1080977172749623354),(1997,93698650647388621143105574),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2000,15704965174),(2001,13208332681419566997542),(2002,133603213615258),(2003,1116942189973676087),(2005,74960116241692341310070841),(2006,1876093),(2007,7600716159789227188321),(2009,138553498271835),(2010,15705047104),(2011,626468692683038006252437831874),(2012,76473228925097594745315392),(2013,11437823592292419944470),(2014,864776900026572833),(2015,1085481321395208337),(2016,1026919682966642856),(2017,6862891410292029530143),(2018,1031429878388105249),(2020,1139544862251368629),(2021,16644915320),(2022,15705358438),(2023,1080963428250927248),(2024,113812742463633),(2025,138548129701985),(2027,12483493912),(2028,1982650),(2029,711652310518341665),(2031,16241590296),(2032,98967590600794),(2033,15436562534),(2034,15704719384),(2035,711654513232846881),(2036,139103321989277),(2037,8855473044873370263623),(2038,9150512885652569923662),(2039,6494042131851751071879),(2040,102266662387880),(2042,106114483216529),(2044,128653062021144),(2045,13825949774),(2046,8634085138376321482785),(2047,7600743148397011410975),(2048,1135006073687965787),(2049,927820694115704847),(2050,8855139800492855271457),(2051,102815747006621),(2052,132504104444049),(2053,299615645646426766219938103321),(2054,72846488553454368816849040),(2056,131955221282913),(2057,113812742217867),(2058,106114483200145),(2059,13577312604388730609711),(2060,8855504605810728960144),(2062,1035941171577012321),(2064,9335169526511544615112),(2065,702645114417717281),(2066,968370137823649937),(2067,7600743172038122463310),(2071,8855279415932480438384),(2072,69520134529876093897367686),(2073,1121499123767738538),(2075,8670987616130876784779),(2076,38219483530618670629929661365341126678),(2077,711654512695713825),(2078,702645110793838625),(2079,711654509071835169),(2080,864778000343957537),(2081,123709487841433),(2084,1008911880251195425),(2085,1085466478122246234),(2086,74962293182703810289180872),(2087,123709554925713),(2088,44131105699797614385815567),(2089,16926990787607296603275286),(2090,102264245985359),(2093,648567828726947869),(2094,864776896872398881),(2095,11806425149670160793647),(2096,96723215973969593341706272),(2097,72846045642409129272344609),(2098,15705071707),(2099,9298023790048297885727),(2101,255035295351214087569393582094),(2102,8486322008206566809616),(2103,8966144543353965183130),(2104,1022419930287661190),(2106,1085463728806281351),(2107,86441110935733452277014553),(2108,614076596982460083579682824349),(2110,7158178969948368552070),(2111,9150593953745940783137),(2112,1058467422225785007),(2113,1134986277444395039),(2114,8855473083357954695207),(2115,72544035498842526474166311),(2116,128658296324187),(2117,123709554942097),(2119,8633941003392942563361),(2120,255039526444008785631066185753),(2122,8264961087019841667105),(2123,626472622282310626644432699544),(2124,2454367173192523396179511424000022),(2126,1932092624492609558),(2127,12618036865013211848726),(2128,4340945741489597362302450498011150),(2129,4665484102188652763256395961466894),(2131,75264044855604722401665196),(2134,14508844018487257410486289),(2135,42041460303315733231494202125970423948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d2063c0c70f29 0xdf40d3426f9a22 0x1e5474c8c7e834f 0x33d457480a3126a) (w 0x19404d883d0eda 0x3c6476c83db125e 0x3f641a1804d0cda 0x24d42d589d48503)) (q (w 0x24e46fc85dd0bc2 0xa6c32086371262 0x24d2172c33d0102 0x24e448b89310a36) (w 0x18dc321864115d2 0x3f7c0f182e98eda 0x3c6c1728d550502 0x19b4031812501a2))) (q (q (w 0x3f6476c8f19009a 0x175c2f08b408503 0x288404c80690f2a 0x19b478c8ed9107a) (w 0x2cc67a4069809a 0xb941408069000e 0x3c6476c8fd90686 0x494026866d125e)) (q (w 0x1a60688f1b00c6 0xe945818127122d 0x59449a8c3d1fbe 0x1784059802700c2) (w 0x29740e28abb0392 0xf6c1b0811500ca 0x3c6476c8fd90692 0x34478d8063024a)))) (q (q (q (w 0x1a444481a7066a 0x3f6462a804d0cda 0x27f41b78a6c80c3 0x4e644482fd0272) (w 0x3f7a140cc551fb1 0x35cc17e81650aea 0x24ac49a802f004e 0x67c2aa85e1107a)) (q (w 0x3cfc08a80650136 0xa041a483db06c2 0x3b647ec80611aaa 0x20403181251e32) (w 0x22240d380d11e36 0x186026866d00d2 0x75c0f181651fbd 0x6be1c981ae8137))) (q (q (w 0x5940b4845d1641 0x5ac06581688503 0x2cc06389348197 0x318c11c8d61013e) (w 0x19b403488e11db2 0x18478c82b3009a 0xb347ef40c79fb2 0xb6c4d586fd0ef6)) (q (w 0x3c6c040812505fa 0x9cc14d80691112 0x1841ea80c701f6 0x19b403180d11fb2) (w 0x1b6449a42cd809a 0xcfc00a82cd05cb 0x19b44978ed9018e 0x18478c82ab009a))))) (q (q (q (q (w 0x66c2b240c79fb2 0x4e407389f10e82 0x1b64495893505fa 0x37fc0b287e50446) (w 0x32c02484eb0136 0x3ec07b8015132e 0x24bc76c8009067e 0x49441d88df125a)) (q (w 0xaac14d81a700c6 0x3f7c78c8fd900c2 0x22240638d55035e 0xcd4026866d00d2) (w 0x32e04080d11e36 0x1bf42898fa713ad 0xb6c75789ab1ede 0x24d404d816b05fa))) (q (q (w 0xd846b0802f004e 0x32c1a48c630472 0x31c6aa81af1fbe 0x2224030829b0566) (w 0x3f6419a81a700d2 0x19b44708f191db2 0x2040318125009a 0x492030c0d11e36)) (q (w 0x18404080630e72 0x35540308de11fb2 0x4940688f1b05fa 0x153a034cfd900c6) (w 0x43c2aa81b3018a 0x35cc7ef87951256 0x75c1ac81e303ce 0x24bc76c8fd900d2)))) (q (q (q (w 0x3c6c026866d11c2 0x59a062cd5501a2 0x1c84317802f09b2 0x179c738883d0092) (w 0x1a243438a531fc2 0x1e5449585550d72 0x78c0f38d731fbe 0x3b647ec81d706b2)) (q (w 0x19b4470892f1e32 0x1840688f1b009a 0xa6c4f840c79aaa 0x32e1ec83d702e2) (w 0x355403080811fb2 0x31c03440fb85fa 0xbcc0654069818a 0x18c0928fd9185a))) (q (q (w 0x24d46aa80610102 0x3c64026866d00d2 0x155413040c59db2 0x3141ac8d731256) (w 0x3c6476c8069126a 0x1a6068804d0cda 0x32a062c18b0355 0x35841b480c5207e)) (q (w 0xbcc064904b019e 0x3b647ec85e10bfe 0x204092804d0cda 0x355403080d11e36) (w 0x1a4004800f0172 0x32a034cf1900c6 0x3ec49a40c585fa 0x3c6c026866d00d2)))))) (q (q (q (q (q (w 0x1a6031812501a2 0x35cc7ef8a191255 0x355403481d703c6 0x19b4470892f1db2) (w 0x1a60688f1b009a 0x3d02063c3871111 0x27c3ca80b31a3a 0x3c645ce8a91107a)) (q (w 0x19b47ec806900c2 0x154434340c9809a 0x5940b68af10e42 0x13433688e1125e) (w 0x33e76c8fd90312 0x3ee28b851d10d9 0x1bf44d58de105b5 0x32406783891532))) (q (q (w 0xbec01383d9038a 0x2a4441e809f0f2a 0x1845ce8081191e 0x19b40348fd91e32) (w 0x3c6c0318125009a 0x6243f2402781a2 0x1e54013827303e6 0x323c548883d013e)) (q (w 0x34478d804d0cda 0x3c640348061173a 0x39743f240279fb2 0x238463a81ef1256) (w 0xe241c980c68193 0xb6c4d586fd07f6 0x72414d803105f6 0xf641eb8a5d1576)))) (q (q (q (w 0x3f7c06480318102 0x3c6c0308069004e 0x1343368fd901a2 0xb92013c063024a) (w 0x323c0ea40618952 0x31e319893880d3 0x274a067c2b319a9 0x24ac76c876d15d2)) (q (w 0x33e43ca8c8f1a0e 0x339478c80cf107a 0x3f64026866d004e 0x318c6b089d281a3) (w 0x24ac76c83d701a2 0x33e43ca8c8f1a0e 0x339478c80cf107a 0x1343368fd9004e))) (q (q (w 0x13a4279891681a3 0x18a401684171272 0x13ac1b5816b0c56 0x2bc40898c78805b) (w 0x1a1a016c92b005a 0x11c0b58af100e2 0x19b476c802d1e3a 0x274a016c4eb009a)) (q (w 0x3b645eb81230bc2 0xaac026866d125e 0x24c2023cf191fb2 0xb6c4e890030882) (w 0x1592038c6fd1356 0x13fc370873d1d26 0x24e434e86331262 0x2b8c5e1838b07ce))))) (q (q (q (q (w 0x171c03883fb07f2 0xbec41d88df125a 0x11c01641138f2a 0x6243f283c90226) (w 0x3c6c683892b03ae 0x49464781d30416 0x339441e8cf90f2a 0x3441ea82ab0536)) (q (w 0x3f6478c80cf00d2 0x1343368063004e 0xec41d48fe0805b 0x44e2458f40808f) (w 0x190413682770936 0xb44448047070e 0x24ac06882ab07aa 0x323c67c8d070f2a))) (q (q (w 0x19b46728069107a 0x33c0138063009a 0x24d2016cfd91e32 0xe8c27c8da315fe) (w 0x245c49c8f1b03de 0x190c31b80250fca 0x49476c8de3177a 0x24c40168fdf00c6)) (q (w 0x3f6478c82ab0c82 0x1a6026866d125e 0xf641c3826d14b9 0x3441ea81d481a3) (w 0x19b4470814700d2 0x3c640678027009a 0x402c78d40699fb2 0x24e449a85dd03ae)))) (q (q (q (w 0x2ba42ea81d3004a 0x190441089310c6e 0x3f7c0138063024a 0x315441e814b005a) (w 0x1343368ed900d2 0x967ec8f19019e 0x3241c98c850ef5 0x83c196406987e2)) (q (w 0x61a068c4010806 0x3245818069024e 0x358449a80d11e36 0xcd4631824b049e) (w 0x3b641eb8c5514f6 0x3f6403181251e32 0x94444802d1fbe 0xf62034c04d0cda))) (q (q (w 0x3ce46b0413981a6 0x24ac3ca89d304c2 0x3c6476c89f7041e 0x24e41cd81d7004e) (w 0x94444802d1fbe 0x197a0a3c04d0cda 0x35820a5c6090c16 0x24d451281879626)) (q (w 0x3c6c0a58b0306ea 0x245c09384f9028e 0x75c49c863f0736 0x3c6476c81d30c66) (w 0x3f7c0138063024a 0x19b40128889005a 0x1b6c3034147809a 0x36e4600419b8ef6))))))) (q (q (q (q (q (q (w 0x35842e984d516ee 0x69e06785e10d12 0x2a720d9c1d703a5 0x1004068892b0642) (w 0x6cc0cd8f1b13ee 0x24c412e81a7126a 0x24bc76c81471042 0x3f7c0138063024a)) (q (w 0xa6c0128889005a 0x19b441e80690556 0x3f6478c80cf009a 0x182c51b8bc0828f) (w 0x6ce3bd8b030dfa 0x100c19081c30271 0x6cc78d840101a2 0x18c0928ed9126a))) (q (q (w 0x94444802d1fbe 0x245c08c80690556 0x3c64067814718e6 0x346026866d1fb2) (w 0x34409ccc19034d 0x20f44978ed91256 0x3c64067804d0cda 0x31c49840d19fb2)) (q (w 0x66c581825d0296 0x371478d419b8cda 0x34409c89350336 0x18c092892f1db2) (w 0x94444802d1fbe 0x46441e80690536 0x33c0a38c73122e 0x1343368fd91e32)))) (q (q (q (w 0x3f640648f1a804b 0xb47ef804d0cda 0x3260eb840300d3 0x3460c78c6103a9) (w 0x3f6401380c9004a 0x69c2d88122804b 0x24c2064c92f0bc2 0x48c32085dd1a96)) (q (w 0x274209cc9390786 0x18dc4448c070536 0x2a3c09c86331262 0x275c37e87011356) (w 0x20f4064893505fa 0x3b6478d806901a2 0x18c092804d0cda 0x3f6478c80cf004e))) (q (q (w 0x1a60128389005a 0x2a542b78b310d0d 0x3264fb821306fe 0x139c34285cf0919) (w 0x3460e98a9518c2 0xf1209cce6d0d09 0x4e41b3865900c2 0x301c068820f0f2a)) (q (w 0x3d04064892b075a 0x18c09288e11e32 0x1a4012802d004e 0x19b476c8fd9125e) (w 0x83c691402d809a 0x1a4026866d0426 0xb4406b402d805a 0x3adc7e7802900c3))))) (q (q (q (q (w 0x10142dd8a5d08fa 0xaac01681d303a2 0x3c64067802700c6 0x24bc03486e9004a) (w 0x3b647ec804d0cda 0xa408e80248053 0x7946868b5c804b 0xeac1d38fe08053)) (q (w 0x1a62d58330805b 0x13e40a58b790a41 0x1a449889eb0c7e 0x18c092848d085a) (w 0x3554444811f004e 0x19b449a8939004a 0xcd40ad40c9809a 0x3247a08095034a))) (q (q (w 0x75c68881230b9e 0x16ec14b83bb0522 0x18c092892f1e3a 0x3f7c1c480251aaa) (w 0xb476c8ed71496 0x19b478c8fd90556 0x117403040d1809a 0x286c2aa866b0ade)) (q (w 0xa404a892b034a 0x5c406485351e82 0x2acc1da85cf0d0e 0xd7c23e8eb706ce) (w 0xb4444811f01a2 0x3b5c1c48a4b1fbe 0x13433688e1125e 0x35540138063024a)))) (q (q (q (w 0xaac1598ed9004a 0x156a030cf191fb2 0x272c2e786890602 0x89c7a08fe10912) (w 0x1e5404a8c1b0642 0x19b408f90ad1d5e 0x9c0318125009a 0xaac14d80251aaa)) (q (w 0x75c20082f31e32 0x3b647ec80610806 0x5c408383d88193 0x1e54495808713e2) (w 0x3247ef8221044a 0x18c092892f1e32 0xbcc14d80251aaa 0x18420181d70802))) (q (q (w 0x19b44448ed91fb2 0x48406640c9809a 0x89c7ef8795215a 0x3241d6892b044a) (w 0x100420182f303ae 0x134336829b00c2 0x946aa8063024a 0x12744e48f4080c3)) (q (w 0x64c2eb85e1126a 0x1343368f191bd2 0x18462a83db004a 0xb2064cfd91db2) (w 0x87c2aa84030d72 0xb46038402805b 0x34c49580c9043e 0xf5c03181251e32)))))) (q (q (q (q (q (w 0x3f6476c806118aa 0xb6026866d0f2a 0x245a064c0610239 0x1cdc0148b510c6a) (w 0x2e3479f89890a6a 0x3f7c4448a7b023e 0x8846fa87e51256 0xb40eb8c1b044e)) (q (w 0x5c406484010806 0x3f6403083d707b6 0x134336892f1db2 0x1e2014c0251aaa) (w 0x29ec631802d9ac2 0xd22030c3d718aa 0x2c0a016cc63005a 0x134463c40c9823e))) (q (q (w 0x5ac6ff81650446 0x24d419780c91fbe 0x3c6476c8d610d0e 0x18c092804d0cda) (w 0x3c6c0128d550136 0x272c37c40cd8052 0x2c04111850f1256 0x3247ef816b02ca)) (q (w 0x24bc78c8935065e 0x9c031812511c2 0x26c026866d1112 0xa478d80251aaa) (w 0xa4c06686d90137 0x318419f80f71f82 0x22244978335005a 0xa4030804d0cda)))) (q (q (q (w 0x3f6476c8f1900c6 0x3261ca82e2805b 0x1e548258d571272 0x19b47ec80cb010e) (w 0x35540318125009a 0xbcc0148f1b004a 0x3c646b0861b0bc2 0x155449540d19db2)) (q (w 0x344069c3591ae6 0x3c6476c85e10d12 0xa4012804d0cda 0x3de0cf8c6c81a3) (w 0x3f7a083c9cb0ab5 0xf9c50d8e330552 0x3a9419b8241020e 0x64c6e480e10136))) (q (q (w 0x2547a080f70fca 0x135454280d30196 0x238449786850d12 0x49441d88df125a) (w 0x3c6c0128d55004e 0xf640b882b305e6 0xa4c13e832f00f2 0x222401680d10656)) (q (w 0x184155804d0cda 0x3c647ec8ed900c6 0xdc472441078052 0xf9c1fc813f0dfa) (w 0x47675283370482 0x64c6e480e1019a 0x20ec46f892d0fca 0x18c092804d0cda))))) (q (q (q (q (w 0xa478d80251aaa 0x3f64159829b05e6 0x32c07b81711e32 0x3b643408a8501a6) (w 0x9c092804d0cda 0xf6417980251aaa 0xa4c13e832f00f2 0xaac03180d10656)) (q (w 0x3360148f191fb2 0x35cc7ef8dbb1255 0x12247a0846d03c6 0x3f641e48ed70332) (w 0x20ec49688e1125e 0x35540138063024a 0x19b40148f1b004a 0x26a091c171009a))) (q (q (w 0x2bc406580e1023a 0x1f9481f81931b92 0x173c06686870246 0xcac13e8293020e) (w 0x34449a8079065e 0x24b401683d902e2 0x3554092883b11be 0x19b44448f1b004a)) (q (w 0xacc14d82f3009a 0x18c01480610556 0xb678c8fd91db2 0x2c7454d847d2095) (w 0xaac026866d005a 0x3b64031802900c2 0x1192016cf191fb2 0x12440d1871500ba)))) (q (q (q (w 0x31a011c0231c46 0x3bc43ca405d872a 0xa6431a80491ede 0x1243ca4061877e) (w 0xefc030829903ce 0x18a42f3817280f3 0xdda04dc3b71aae 0x1ec3ca40c78726)) (q (w 0x238449781e71ae6 0x16a42d5826e80f7 0x9c24c81128197 0x3460138112819b) (w 0x15d43ca83c11fbd 0x3b640688095093a 0x946aa88e1125e 0x4940148f1b05fa))) (q (q (w 0x334495888900c6 0x1a22068c04d0cda 0x3f7c3ca80e188fe 0xd640f181e701a6) (w 0x23844978ed903ae 0x3c6c0128d55004e 0x334495802d0052 0x3d8c068804d0cda)) (q (w 0x1343368f191db2 0x30b476c40cd805a 0x2dd2068c02d1e32 0xefc343863509ae) (w 0xe5475541078c4e 0x41a089c9391bf2 0x86c0898fb70a32 0x208449a88e1125e)))))))) (q (q (q (q (q (q (q (w 0x2d2a083c24b1262 0x39c08980790ea2 0x111404a807b0072 0x3b6412581071e82) (w 0x20ec46f892d1e32 0xbf4066842d005a 0x49412e81b11fbe 0x24d40128d5500c6)) (q (w 0x22240148f1b01a2 0x1e6026866d1262 0x41e7f082ab14f5 0x29fc3a8807b1331) (w 0x3342168ed9072a 0x9740d88fdf05fa 0x946aa8063024a 0xa478d80d1126a))) (q (q (w 0x1ee026866d1112 0x24c403d86351271 0x41a089c04d0cda 0x10ec04d827b00c2) (w 0x3c6476c8fd908ae 0x33401688e1125e 0x1ec49c81b11fbe 0x44c7b78e351e82)) (q (w 0xbf4444893104ba 0x13433680d1126a 0x18c09280291e36 0x41a030c0251aaa) (w 0x3f6403c85c10136 0x23844978f191db2 0x49412e81b11fbe 0x24d40128d5500c6)))) (q (q (q (w 0x22240148f1b01a2 0x19b4498807b1272 0x3743ca4079809a 0x116403081d703ce) (w 0x9c026866d00f2 0xa478d80251aaa 0x8a030c0cd005a 0xbf41fd86fd0e2e)) (q (w 0x3dbc75d881e8047 0x8c7a0843d13d6 0xfec37e8a25146e 0x20ec46f8f190b8e) (w 0x10b444480251aaa 0x34449a82fd019a 0xa478d804d0cda 0x1842c88063024a))) (q (q (w 0x1e54070892a8047 0x79c6b980d31fbe 0x3b640eb835903c6 0x355401388e1125e) (w 0xb40148f1b004a 0x1e52016c04d0cda 0x17401140798782 0x22240148f1b005a)) (q (w 0x8e030804d0cda 0x1db4011402d8c6e 0x186320802280bb 0x17842b782232019) (w 0x1a243c28b7680f7 0x9c49582532042 0x1343368023005a 0x2ba415985e10ba6))))) (q (q (q (q (w 0x3c647ec8ed900ba 0x1c8403d406180c2 0x3f6402e80611506 0x23844978f191db2) (w 0x176014804d0cda 0x24bc47080fb14dd 0x3b6478c804d0cda 0x13c1c2816a80c3)) (q (w 0x15540628a871bc6 0x1e542b481e7010e 0x3ec03084250782 0x946aa88e1125e) (w 0x3b640168cdd008e 0x24d40118fd91e32 0x3c6c026866d00ba 0x13e03181250052))) (q (q (w 0x18601387850df1 0x1cb43b98be509bd 0x11dc088816a80f7 0x1ec3828f330fca) (w 0x114245841b085a 0x12a43ca84a3093e 0x12fc321891709e6 0x18424c8f411f6e)) (q (w 0x19044988c810286 0x24bc027892b1ae6 0x20ec46f892d11c2 0x11c49c8025004e) (w 0x3c6476c802d19ba 0x19b402e89350046 0x4940148f1b009a 0x1904410402d80c6)))) (q (q (q (w 0x245a016c023005a 0x190c49c89310a36 0x13433686370c82 0x78c0118063024a) (w 0x946aa802d1fbe 0x32a023c0291e36 0xe8c27c865305e6 0xa6c49c89311d5e)) (q (w 0x268417486370c82 0x3c6476c81bf0d7a 0x18c092804d0cda 0xb47ef81e30046) (w 0xa478d80251aaa 0x355c3208ec08053 0x3d042ff904b13f2 0x24bc04380950f2a))) (q (q (w 0x35540138063024a 0x24d42f08023004a 0x3c64026866d008e 0x190c01140279db2) (w 0x245c09080288047 0xb47ef80270046 0x946aa804d0cda 0x1d443b986048047)) (q (w 0x9e11080de804b 0xa60998a331829 0x1a22016c30d0fa5 0x7946c04047981a) (w 0x7943e2404d8862 0x1432027c8131282 0x36b43df880d03c6 0x250436187c480bb)))))) (q (q (q (q (q (w 0x1864988813123e 0x361a031c49f0e15 0x1544237407b88f2 0x3162a885ee8137) (w 0x2362065cfc5127d 0x2acc70a40cd9542 0x17340a440d18516 0x9ac2da8c530b4e)) (q (w 0x49c27140e196ce 0x74a083c4f501f7 0x44605b8a0501f2 0x172a089c59f0c01) (w 0x67c6f4411d8f0a 0x4861eb83db1e7e 0x3942091c20f10c9 0x286a09cc0871c16))) (q (q (w 0x12cc2b7856d11e6 0x50e7ff8806827f 0x29ea0a3c9a513ad 0x13cc4d94149849e) (w 0x56e64289d68297 0x41aa0b9c5351e11 0x13820cdc2fb010e 0xb820d1c9211dee)) (q (w 0x69640588c306b2 0x29ca0d3c58d15c9 0x10c453f41b1a026 0x20040ed878a8367) (w 0x41720e1d03b0fb6 0x19c47fe421ba11e 0x86c5de8d730497 0x1e72135c9e30abe)))) (q (q (q (w 0x79c136c7c70782 0x278c5de881503c6 0x9b2137c8ef12a2 0x9bc3f681ef03e6) (w 0x3cec4a888ef119a 0x1e47f2426d84d6 0x23843f281ef03e6 0x3fba03cc8c3125e)) (q (w 0x3f943ca8dcf0622 0x189450a82cb15ca 0xf641eb81e303ce 0x1554344880b0d0e) (w 0x24bc4618079177a 0x9ac79d826d0ce2 0x278c1e481d71e32 0x16ec18b8d3480f3))) (q (q (w 0x29341ec806b0b16 0x75c03c83d7080a 0x293a03cc97113c6 0x88c23d426b8402) (w 0x8b60a0822c8447 0x2c9a136c6372065 0x108c826426f8966 0x936126861284e7)) (q (w 0x2f1213bc429084d 0x160c0b1425584aa 0x9ee127847c82c7 0x66a09cc1b50271) (w 0x1c0d8419b83ce 0x9f60f286c28363 0x47210ac215215d 0x13c030411d801a))))) (q (q (q (q (w 0x1860538488809f 0x9ca129c64704a5 0x107c13b42738852 0x21c17d867884ef) (w 0x13847b4864e8527 0xee41d9800a8533 0x2ccc30d8c8c8553 0x3c640d187c7095a)) (q (w 0x392a159c96f09b6 0x4f468d42cd816a 0x132c072850685b7 0x2b440ab837506a6) (w 0x1ad427c81270736 0x28dc3b4872d0dea 0x3c6431c896085cb 0x19c431c893085d3))) (q (q (w 0x30cc486843105d2 0x13e417284e3085a 0x1e430186311f96 0x3c641e489710cee) (w 0xba67918fa1024e 0x3f92175c6710ebd 0x84406f42e985d2 0x2d443ce803d1e76)) (q (w 0x1ad439e8ae302b2 0x3ed43b987710e0a 0x68c20082b30a52 0xf1c27c839b05ca) (w 0xb241658d2f1f96 0x23bc1eb858b056e 0x1e478c86030ce2 0xf2426d89710cee)))) (q (q (q (w 0x3e8409382e9024a 0x68e0c88fe51e46 0x5643ca803d01b1 0x1dcc38286b515c6) (w 0xc4646861b0c9e 0x10042708fb5095a 0xf1c27c839b05ca 0xb241658d2f1f96)) (q (w 0x3c64301858b056e 0xf2426d867700f2 0x3e8409382e9024a 0x25c40c88fe51e46) (w 0xf641eb81a311c2 0x63c1758a5c8063 0x32340808686807b 0x14f4675861b01b3))) (q (q (w 0x1e478c86710fda 0x3c8c7d0839512e2 0x36478c41019f96 0x12944e140d992e2) (w 0xf9c1f185450a92 0x18945b28ceb1c2a 0x1f943ca80d90c36 0x24bc41d88df125a)) (q (w 0x3ed427983950202 0x333c683820b1e76 0xf6401e800d0162 0x2ef426d80791bca) (w 0x3f2c7918fa10062 0x25c415282ad0c62 0x4f417540d99e32 0xab406c8137191e))))))) (q (q (q (q (q (q (w 0x243206cc3d70062 0x2b8c038849b0166 0x13cc080879505f6 0x3e845de84db00f2) (w 0x33e400681251e46 0x3641ec8191007a 0x35d2038cfcb0062 0x1c479d80c50e42)) (q (w 0x64401e800d1b9e 0x34bc01880d907b2 0x1012038c9711e32 0xb2c0388fb50416) (w 0xc44b88dcf149a 0x373a018c29b01b2 0xf5c01880d9058e 0x323420c86188063))) (q (q (w 0x2ce5e484e080e3 0x383a018c03113c5 0x40612e80d98b56 0x373c31283171f91) (w 0x293420282c70b76 0x25c478c89e307ae 0x1a1c2c08eac8347 0x13cc67542b387b2)) (q (w 0x27345d98df6856f 0x2ccc172877309c6 0x3e847e58fe509f2 0x136c58f8f190c06) (w 0x18046fe85f08593 0x2382115cedf0456 0x312c11582e9a0ca 0xa2c14b82c9059a)))) (q (q (q (w 0xc3c20083891496 0x1a2416581a71b9e 0xc433b80791e46 0x5c41eb83c90346) (w 0x1884312861b07b2 0x136c15986390c46 0x2f420d3cf1912e2 0x3f9424284f905ca)) (q (w 0x3c643018fa11f96 0x8ae26d8b1f0cee 0x2ee0cf8f7d0175 0x35a47e58ceb1e75) (w 0xbbc11580bb044e 0x10041c48a4b0516 0x3c8c6e78e15061e 0xf24018867700f2))) (q (q (w 0x186c1eb806b149a 0x3c6415986210c4a 0x69c54f81a30a6a 0x3b9205dc97107b2) (w 0xadc40d88991c3e 0xe2409282251e76 0x92452282a5078a 0x18e40d385350176)) (q (w 0xacc30d86250c42 0x3c641eb83d902e2 0x25c401880791e46 0x3c6205dc9e30346) (w 0x1ff20d1cfcb0c62 0xd3c0b141a795ea 0x193432783f708a6 0xbd417e89a10dfa))))) (q (q (q (q (w 0x32ec35e8989045e 0x25478b8a311502 0x4cc84f41638266 0xb262c984348457) (w 0xc0616480f109c9 0x3b2195c9ad1765 0x207c1f180570042 0xfdc60a8bb31c4e)) (q (w 0x8638289cd0dea 0x3af419d80010601 0x1a5438387650dca 0xd3c1f382410d3a) (w 0x207c1fb83fb04fe 0x262434f86fd1c4e 0xc061ca81330d7a 0xf9c197c27f0531))) (q (q (w 0xc041fb83fb09ee 0x262439687730dfa 0x239c0108efd20a6 0xcce099839502ee) (w 0xd3c161827f07dd 0x262437e83f707f6 0x4cc77e90531766 0x180c19982c3933e)) (q (w 0x25c433b80791e32 0x3e841ca89e30792 0x68c05d8fb51e46 0x253c42380311ab2) (w 0xb0a199c67111da 0xf244b8867700f2 0x2ec7da839513c6 0x3e840188d590346)))) (q (q (q (w 0x253c42383379e46 0x12d4299433d8ce2 0x1de419d853f08c6 0x1b2412082990dce) (w 0xfec1f183e704fe 0x1ccc3b986fd07ee 0x3bf482989890e5a 0xcf40bb88e70042)) (q (w 0x211c4a788ed0666 0x1e478c86030ce2 0x3ed41ca89e30792 0x356409981a30176) (w 0xcce7918fa10062 0x1394218816304c5 0x187c19d800101e2 0x1d9437386d109de))) (q (q (w 0x1a7436486c50532 0x262437e83fb04fe 0x414c5d983e307ce 0x20ec09981a51dfa) (w 0x1dcc3968199125a 0x61ca88df0042 0x3c60b883d913c5 0x1e478c86030002)) (q (w 0x278c1e489710cee 0x2ec7da8f231f42 0xccc0188d590346 0x25c433b80790586) (w 0x3ed41ca89e30792 0xc46ac81a30176 0x24b441d8f231f42 0x20ec19b40018666)))))) (q (q (q (q (q (w 0xfea0b1c333125a 0xc0437e84f7065e 0x414c5d983e71312 0x1dcc07881a51dfa) (w 0x58c0cc80210e5a 0x20ec46f892d0002 0xe546ac81330666 0xf240d18fa11f6a)) (q (w 0x3c8c01880bb13c6 0x19dc03c8f190c06 0xbcc73e400192e2 0xc67af879c8043) (w 0x1e665982170b75 0x3c8c000863b0075 0x293439d40bb9e32 0x58e31e802281e3))) (q (q (w 0x22a20d1c6771425 0x317c3df41a59ba6 0x3cfc3e942639fce 0xb0e70282ec84ff) (w 0xbb63de811f1111 0x5ac0b4822100a1 0x5a615381ac80a3 0x234a0b5c065032d)) (q (w 0x69c40d42a7a0fe 0xcbe2b1887c8603 0x2254467839512e9 0x244c7f68da28667) (w 0xcde485890f0f72 0xcf640b8095121d 0x3b0c12e8c451549 0xd1e31286868687)))) (q (q (q (w 0x8a016c3130059 0x422455243498c76 0x394c6ac434b84ba 0x278c0eb821b03d6) (w 0xbc210dcfb505d2 0xd2c7d0435d886e 0x278c01180bb068a 0x1846d9856e868b)) (q (w 0x10b484e40619622 0x2bbc46a434b8de6 0x8da1b4c5350a76 0x8de3aa818f0072) (w 0x204a1b5cfeb121d 0x2da21b7c8910266 0x1eb21b8c25704ba 0x7cc3cb437d89a2))) (q (q (w 0xdfe7de87e7118a 0x59a1c1c4a904c9 0x165a1c2c0450412 0x38dc0d243879756) (w 0xe967b58fd703fa 0xdba1d3c6310045 0x138426f8caf1a62 0x244a1b7c4df1bee)) (q (w 0xea624c890b1a96 0x2ee21d5c3a71e99 0x15921d6cd4b0e92 0xd0401143b18a86) (w 0xede58b8d14876b 0xc041cd8b890f51 0xeee40d87fd0712 0xefe21881330661))))) (q (q (q (q (w 0x8a1e1cdeb0af5 0xd940b343f99a5e 0x5e43ec416d82da 0x232450d417982ee) (w 0x1f7c50d4365917a 0x229a1fec5550fd2 0x3720bac17502f2 0xcd405d405f80be)) (q (w 0x105e301802282f3 0x932212c4f90b5d 0x2d7a126c5e1170a 0x109e05987310a5e) (w 0x10a646181e70f29 0xf6a219cf891111 0x129c09244359efa 0x206c6fb8db0886f))) (q (q (w 0x14bc0e0443b902e 0x1c644e6872709ca 0x28ec0e0443d8e3e 0x11061ea80ba887f) (w 0x111640d84f90f51 0x25220a1c143117d 0x7dc3e687a30782 0x256c47d81ef03e6)) (q (w 0x106420a85da88a7 0x3c8422cc2af08ab 0xf6c1a085ba88b7 0xd0405d445d87b2) (w 0x155c753445f9e32 0x1efc0fb87b288c3 0x7bc3f344638f4e 0x222c77e880c88cb)))) (q (q (q (w 0xbc43478c2e88cf 0x4dc5c942f1816e 0x37947318e43199e 0x11be29885d088db) (w 0x365a23bc9e91715 0x205a23cc5e117a6 0x11ee467879f03ce 0x4f604f813d0399)) (q (w 0x39a23ec21d1759 0x1faa23fc2fb010e 0x202a1f5c96907d6 0x21c40b44298852) (w 0xbc55844918f3e 0x12b631c8022894b 0x12ce3e681e31035 0x275a25ecb070249))) (q (q (w 0x12fe1d184f91346 0x1f3449c827d1035 0x40c2265c9271292 0x1fa2057c007015e) (w 0x1336464881103ba 0xac146825304f1 0x1c1433d83f68057 0x1b8c45642538e82)) (q (w 0xb0c61b8820851b 0xabc5758317198a 0x1efc70789488587 0x8741db44d39116) (w 0xabc7028bf6876f 0x2e341cd8b8089b3 0x76c72644db823e 0xa5e14b860089bb))))))))) (q (q (q (q (q (q (q (q (w 0x3aba021c0430185 0x30b457482f30536 0x10c427984e28187 0x29ec0908d3489cf) (w 0x13a62f982af1a7e 0x1d52276c4730bbd 0xdda01ac035005e 0x44c24544ff8736)) (q (w 0x13e407d411385de 0x14061578f1881f7 0xb4e35e872705a5 0x1f3a281c2251af1) (w 0x15542b545079ff2 0x2fb45a285268a13 0x14e4524450d8bc2 0x394c1d2450f8a6e))) (q (q (w 0x1efc7ed81d70f6e 0x1c32231c3f108c6 0x335a288c1c50162 0x2b3a220cdef0882) (w 0x10c485145138be6 0x1e1c28980e114f2 0x2934853872b1aca 0x18ec01d83351e22)) (q (w 0x10041c4840503ae 0x18e46fb40e18be6 0xdd43798ba109c6 0x38440d87fd09f2) (w 0x3bbc01990a11e22 0x41bc19a89e91826 0x204173844107b2 0xab420281d70712)))) (q (q (q (w 0x45c853803b19ae 0x17cc58f8401149a 0x189415940338c76 0x34414583d501e2) (w 0x144401940d1949a 0x335c15680d105de 0x292c2028401022e 0xce2008677022e)) (q (w 0x1af42c989a10ca1 0x20140dc8a3520a6 0x2040e288eb0c36 0xf5417786390566) (w 0x10140eb838901a2 0x340098d6711f6 0x1edc09380170c62 0xec20086771496))) (q (q (w 0x5c42f980331106 0x33dc61b87d281c3 0x347c46c411787ae 0x201457c82131a2e) (w 0xf6404083350e56 0x45c06880e105de 0x293433b8a4b0f6e 0x10140eb84010712)) (q (w 0xcc2f98883002e 0xcd477e880481a3 0x41bc1eb820b02e2 0xe2412482a5078e) (w 0x3442f9888303ae 0x100420280330c62 0xce52685f30076 0x3c461b86251a6d))))) (q (q (q (q (w 0xcc18b830f0612 0x120411b848a8067 0x34fc2748b77038a 0x3463438c1715b6) (w 0x305c0328d991669 0x10d2032c2af07ae 0x8ec1388755038a 0x1164068882100ca)) (q (w 0xabc0cf83d718aa 0xcc3438d19182e 0xc5c18780f11a6a 0xd8c6c280ba80cb) (w 0x19618780f100ca 0x10042f98501180d 0x522032c03300ca 0x17cc0198065054a))) (q (q (w 0x5241558f188067 0x18846cd40658be6 0x3462f989f5058e 0x35647e584db1e6d) (w 0x3863108fe51f42 0x17cc0708631212d 0x3fa41eb833502e2 0x38603280d107b6)) (q (w 0x100c20281291679 0x366a08bc24f0be6 0x17cc3448e9d2032 0x37a414241298492) (w 0x89c094819f01c2 0x3441ed83d7022e 0x140a070c0650066 0x155462a81930026)))) (q (q (q (w 0x89422e8a1d0b76 0x314032824f149a 0xa7c1e38c828293 0x3862f9814901c2) (w 0x308400685d90079 0x18442b78e450a06 0x45c16783d70d0a 0x1014696845d0b76)) (q (w 0x3140708213143a 0x316032824f149a 0x156c20f8b9113d1 0x1a1460686230a46) (w 0xef41678a8507ae 0x1014696845d0b76 0x82c3748a1d0806 0x314032824f149a))) (q (q (w 0x226477e881a81c3 0x25220a4c467056e 0x6e640d87a303d2 0x1e1c3278995103d) (w 0x10fa11dc1e909e6 0x1e5c40f8133010e 0x6e4579823b1116 0x1a1419a861b0292)) (q (w 0xb3c0b8853507ae 0x28742dd8389077a 0x10144c7845d1882 0x93c526803b0806) (w 0x17cc09280c500ca 0x6f20dcc0e10066 0x3bf44e6823b96aa 0x193c6eb89c10ee6)))))) (q (q (q (q (q (w 0x119c0a484f30a6a 0xf5c15580ba8293 0xcc01d8149066a 0x8840eb80e1018a) (w 0x17cc1de83890372 0x20340438cba8293 0x14d415b888b0f2e 0xf6416583350d12)) (q (w 0xec0a4817107b6 0x3840198125018a 0xe240dc822103ae 0x3bf411d41498be6) (w 0x3c243a089cd1382 0xcd41ed817108ce 0x2e6415989f50a6a 0xec0a4861b0d0e))) (q (q (w 0xcc2f980c500ca 0x6e411081d701c2 0x18e470f41498712 0x6fc35e869f1c4e) (w 0x206c3d18133010e 0xe241de81491132 0x17cc09280650076 0x8840eb80e10066)) (q (w 0x183c34240e18372 0x3845228401059e 0xe6c7d040e180ca 0x3f2c79d82b71fca) (w 0x156c23a85d90293 0x67c30d86230c22 0x4a43428d2f0a6a 0x1004641831b059e)))) (q (q (q (w 0x31401985f30076 0xf5c1ed811703ae 0x31603280e101a2 0x92412786310789) (w 0x17cc03280e1018a 0x301c7e7840080cb 0x2cea062c5f314f6 0x2aa42be40d18be6)) (q (w 0x3643cd40e19d5e 0x21c3be87a320da 0xe6c3e241178922 0x2a240708e1f04ba) (w 0x40440940e1822e 0x1ea43fe88171036 0x1a7c1c48e268253 0x3bb435e840104ba))) (q (q (w 0x45c07081bf05e6 0x72a070c5f30252 0x2a3c32585f70c36 0xbfc35e86bf1342) (w 0x225444881bf0b56 0x35945aa88990f0e 0x49458f812901c2 0xec06881d70426)) (q (w 0x3462f983a70066 0x373c04d860f0d0d 0x19140d885810186 0x10b42188885090a) (w 0x2d543d7889114f2 0xe9c032803b1aca 0xcc09281d701a2 0x26e2f98213163e))))) (q (q (q (q (w 0x1af414d869f1f75 0x30e12e81bf1dd6 0x1974245834b06ed 0x20409c8c9d010e) (w 0x3362061c25d0186 0xf5c6168d6109e2 0xe6c39583351b9e 0x259c3cd87c5010e)) (q (w 0x293401d809b0186 0x75c06883a700ca 0x84c58f8033024a 0xa7440a409b8be6) (w 0x1604040835b05be 0x10b46fb86450916 0x138c0818105003a 0x2e8401f815702b2))) (q (q (w 0x1bc437986df0d66 0xeec27c825d06ee 0x1f444c187811026 0x203c40187a90ffa) (w 0x84c0928b1f0136 0xcc01d81d7043e 0x3442f983a700ca 0x100c13d8b3c803b)) (q (w 0xcc2f980d1003a 0xacc322401d874e 0x100c59e836706be 0xe9c2f9801d044e) (w 0xd7c1598022803b 0x17cc2018b3d06ce 0xd04159403f874e 0x30e011809b8c4a)))) (q (q (q (w 0x25044a285ab09a5 0x2222068c9491916 0x183c322410384fa 0x2a941bc8888820b) (w 0x28dc0dd84e10a5e 0x1d0439b89cd0dea 0x45e09480d10aca 0x14ac3b4864f1271)) (q (w 0xe2440f8efd144a 0x4a407083210802 0x40c3d740e18be6 0x14d4343861b01c2) (w 0x75c6b58335022e 0x19406180f1007e 0x4a458f801d01a2 0xec1d38033024a))) (q (q (w 0x52c49a40c38be6 0x1a1c30d804f0996 0x1cdc2b285350a52 0x2d6c35e89891342) (w 0x30c1ec81710376 0x75c6b58b1f0252 0xcc09280d1007e 0x17cc01d83a7003a)) (q (w 0xf640e2848a809f 0x17cc08286868187 0x346430d814881c3 0x10845d889e88207) (w 0x40c067860f18f2 0x30c07085350046 0xe9c00e81d700ca 0x293437485f30076))))))) (q (q (q (q (q (q (w 0xdda061c04f007e 0x21c4254825d0cba 0x1592067c20f0be6 0x1bd439b80cf13b2) (w 0x138c4df872d146e 0x75c6b580c3085a 0x74019812501a2 0x1ba42f9803b074e)) (q (w 0xfc027820f149a 0x1f2409388948187 0x34cc0938878819f 0x49406880c3019e) (w 0xec1d3801d0066 0xfc027820f0be6 0xfc027820f18d6 0xa5c200401d803a))) (q (q (w 0x191404d80f10646 0xe9c00e80650be6 0xd8c68c401d895a 0x48201fcdcf0e4a) (w 0x39d4344404f8b9e 0x13e2f085d3009e 0xcb404d85a31e32 0x3cc14480f104ea)) (q (w 0x89420085f30cee 0x27fc201820b0442 0x30e00e803300ca 0x28fc7a4837d00a1) (w 0x17e42d384131efa 0xf5479f8361022a 0x26c322804f1b9e 0x17cc14f832301e2)))) (q (q (q (w 0x100433b80f3149a 0x100c061820b044a 0x74019806513fe 0x265c2448442809f) (w 0xfc53d85a70b9e 0x122c635403f8c8a 0x346204dcadb0172 0x29d404d8dcf020a)) (q (w 0x31aa01fc03f0c72 0x3d42e78f49091a 0x2b6c05c824318aa 0xfc20e84230be2) (w 0x173c426403f947e 0x9b403589970b16 0xcb414a8fcf007e 0x19dc07985f31efa))) (q (q (w 0x82c11082250802 0x1944ff84030186 0xfe027801d0066 0x13e07f860f18c5) (w 0x26dc23a8c0d0855 0x13540278dcf0ba6 0x17cc01f86890d0a 0x89433b80f3149a)) (q (w 0xcc03289ff0806 0x27e47e7403f803a 0x100c11084011bf2 0x74019806513fe) (w 0x17842e680c480d7 0x1d9c410859d00d6 0x88401f85810afe 0xcc03289ff0806))))) (q (q (q (q (w 0x41b4596403f803a 0x12a43c38133095a 0xf6c14d81250be6 0x8ca035c3d9066a) (w 0x17cc03588950922 0x1ae1ed829b024a 0x1ac4458eff0f2d 0xbcc09285f315e6)) (q (w 0x142035c3db0536 0x156c606815309a2 0x35842f5858b000e 0xd8c19f83610d0a) (w 0x1ac1918cd904fe 0x82c01f83db07b2 0x100c0eb82250442 0x7407989ff0802))) (q (q (w 0xec526803300ca 0xb72019c6770be6 0x1a7c12c8e270506 0xfe35f86df0d7a) (w 0x14636e87270e15 0x414a032c349163d 0x41e44c7406b82ee 0x17cc12782491906)) (q (w 0x276c26e409b853e 0x1b1c37b83ec8173 0x3161918e0c8187 0x22c2067c32718a1) (w 0x183401140e18692 0x3d65f5868281e3 0x257a07fc2251405 0x2b2c3ab41039f5a)))) (q (q (q (w 0x4161ed8c551392 0x2405d89e91e31 0x199c1ac4117801e 0x22f4090c3c120ce) (w 0x3c040e19041099a 0x7743ef81208253 0x70c82084cd0252 0xf0465e41219e02)) (q (w 0x70c82084cd100a 0x1eca090c1211e02 0x78c3be412988c6 0x79c3d441398f02) (w 0xea09cc13903f2 0x414441a41498c7a 0x67e535802282af 0x6c6402809511b1))) (q (q (w 0x8a0dcc6250045 0x27a401141c38af2 0x72e3088022838b 0x8a0eec6150045) (w 0x185c011421f8c46 0x8ce5c28022844f 0x8a11dcc430045 0x41bc011426d9c42)) (q (w 0x9d6386802284e3 0x8a038c0710045 0x934011427b9dbe 0x9fe1a38022849b) (w 0x8a141c45d0045 0x3e94011428588c2 0xa2e61b80228513 0x8a14ac4770045)))))) (q (q (q (q (q (w 0x3d401142978f1e 0x8e0a4802281eb 0xeaa0a4cf450f15 0xdfa14ecf67072a) (w 0x41f41ed4185830a 0xac461742ab8476 0x24aa003c0070156 0x28f40e042ad9e16)) (q (w 0x38611280e08563 0x315a159cd9307c1 0x72408642c79d9a 0x7261e08786821b) (w 0x21fc3eb86e91ecd 0x7940fe81f10ffa 0xcc7b342cb911e 0x1e1c3fe908b0a16))) (q (q (w 0x7bc0f681d910fe 0xb2c44585550fae 0xb2e441888f0f5e 0xb3e7fa8c570805) (w 0x7d444585510a05 0x220c44782cf0f0e 0x222a173c2cb03ae 0x7dc0f981c98392)) (q (w 0x7220fbc883111e 0x220c44781df03b6 0x72417387fc8393 0xb9e16581f710fe) (w 0x36dc62b898f1691 0x7a40ff87fd10fe 0x155444582cb03ae 0x3da177c2e70fae)))) (q (q (q (w 0x364a07bc13d013e 0x4f60e680d700ea 0x279409e80990b6d 0x220c5ea804b01ee) (w 0x1dc01340f7911e 0xecc62b8d8900ef 0x3dc84a887f0806 0x155417787870096)) (q (w 0xb2c17387d717aa 0x3de0eb8883111e 0x315c6c4816100ed 0x21fc20183b3058e) (w 0xf0407b81d7212a 0x57203bc883111e 0xe140b286870522 0x1d44f281a11b26))) (q (q (w 0xb3c06e80d7027a 0x26404f82b281af 0x3e3c3c1409f81ae 0x11402489e51ef2) (w 0x3dc0eb8077013e 0x21fc16787fc8093 0x1243eb81f70392 0x15b4445404983ae)) (q (w 0x75c3eb81f100ef 0x27e02487af01ee 0x36dc7148ea11b11 0x7f46ca888a81af) (w 0x1ebc07b80d710fe 0x1da04fc09f0092 0x1ebc04f87fd03ca 0x12607b81d70092))))) (q (q (q (q (w 0x1ebc44587f90ae1 0x223c3fe81e103d2 0x1e1c07b81d71106 0x287462b409f8092) (w 0x15b444581fb0f5e 0x1e1c07b81d71b6e 0x1da04fc09f0092 0x75c04f887f03fe)) (q (w 0x27e024878701ee 0x27c3eb81f500ed 0x75c07b80490f0e 0x109a03bcc470093) (w 0x1554019887f1a82 0x19d443e86671136 0x1ebc44c87fd163e 0x394a04fcdeb0076))) (q (q (w 0x27c7b382071106 0x223c14383491112 0x3f2a04fc3a71106 0x1fca06bcfb50192) (w 0x99207bc8d308a6 0x4f67b58f6103fe 0x93c18e8fc1200e 0x279c6e382510492)) (q (w 0x5760eb898f06fe 0x5760ae831f1b8d 0xff400681f31bb9 0x5862a8842b06ca) (w 0x3ed40b2c1ef1fc9 0x5845fe8a011e6e 0x5742aa85ff063e 0x1a24342821f131e)))) (q (q (q (w 0x5760eb85ed04a2 0x58647086711b81 0xfe20d0cc2d1f69 0xe5415b41c98bda) (w 0xd2479d8fb50076 0x14d40ae81cd86da 0x1a1430d86890aaa 0x7d60e48fcb0bda)) (q (w 0x7de06483d71ed5 0xfec33a838b07dd 0x1d443828f471786 0x387c2fd85a90b2e) (w 0x234c49c89670f46 0x72c0fb895910a6 0x494574819f0ae6 0xbcc18f830d1f82))) (q (q (w 0xdb433b81f5185a 0xaec1288249049e 0x186c0e4819902ba 0x26e04d85ed0d0a) (w 0x22a445289b50ffd 0xdb401d87d9114e 0x92415281ac833f 0x7260e68fca835b)) (q (w 0x147c0ae85ed01ad 0x156c10f8d6083eb 0x26c6eb81f5105e 0x186c5cc41f5874e) (w 0xa7417141f583ea 0x5741b683ab1ed6 0x1a1430d83c90a3e 0x2b6417141f78bda)))))))) (q (q (q (q (w 0x17b445b832f113a 0x33fc7dc876e83f7 0x81e465825d1f6a 0x7ec342861b0192) (w 0x286c5878c67024a 0x17b40ae81f71bae 0xdb40fa83a704a2 0x1cc151421f8a3e)) (q (w 0x1b7c0ce82df0ce2 0x137435d86bf0d6e 0xc0436a8177010e 0xf0472286950f16) (w 0x87c5668399071e 0x230c3ed88cb04ba 0xaec06488c71056 0x319c09285350136))) (q (q (w 0x286c58786850c36 0xe9c0fb82511bae 0xdb40ae851f03ea 0x66c18040738bda) (w 0x2b341e08e450292 0x21744fc40c986da 0x1bf47e5898519fe 0x259c70f80c907ee)) (q (w 0x4940fd807311a6 0x94450d8b0f18ce 0x7dc6eb83a70bda 0xdb40ae851f03ea) (w 0x582039c5ed02c2 0x81c7b540c98bda 0x319c092861b11a6 0x1a140648a1b161e)))) (q (q (q (w 0x17b41fc82510d12 0x133c57441618a3e 0x16a44b38e1f07f6 0x27e417182f31f82) (w 0x944124824f177e 0x5740b080d70bda 0x2c3c63381250c36 0x1a2434280c91436)) (q (w 0xdb42f683f904a2 0x5dc05c40d78a3e 0x3b5449c8e1f05ba 0x21c1b6839507e6) (w 0x19d41cc80c28173 0x231c41588c311a6 0x39140a483010172 0x35c1aa8acd0782))) (q (q (w 0x286c5878c67024a 0x9441b686770192 0xfe428f809b0576 0x1ce2f680730d12) (w 0x1cc2ad882f0391 0xfe429a861b09aa 0x26c28f86890d0a 0xca039c5ed02ba)) (q (w 0x3d2c472409b8692 0x92a05cc00d0026 0x30e06982970bc2 0x52064c31f1a11) (w 0x12c06180c91bb2 0x279c065805d17aa 0x61c01703ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(2,14794586003383372562438),(3,8671005642625087955083),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,239478555724302879372056982676053456799775627191435274),(14,1139528366422450328),(16,96218407903247),(17,1753174),(18,130568453148416927244681254),(19,7121235930108675588232),(20,26297162157928485549760526),(21,1035919732711039073),(22,8892357563211104788655),(24,15704653840),(25,139102583791803),(26,1058448728514551943),(29,14362787926),(30,8633918487047965851782),(31,86743637538542289527496718),(33,370271081194294296269087961412092477669382),(35,1139540463130845340),(36,139100435169313),(38,255044967790932804961032200217),(39,134702389682331),(40,412439344547089440561368749610893110755334),(45,842260552030011537),(46,1008911880251703329),(47,505132735110898818910633697416),(48,623990696873516858675882590353),(49,3813581253694423748267124231403134580783398918),(50,100066162573335),(51,14362001441),(52,299615645461810701747874029590),(53,225322014140726817328243908630),(55,100067303481398),(56,9150684067526239469746),(57,139104395567159),(59,12214255649),(60,1026926829389455513),(61,111611974221965),(77,16980123835),(78,129206508986507),(79,123707273224246),(87,8486434621845811880075),(89,626464155262989654142744985622),(92,8265019652512937033761),(93,1917106),(97,5132046384530808394628969769623585),(98,1085491218207809689),(99,11437274089914821189654),(100,8892109854235006476424),(102,1597518),(103,1085473625417703569),(104,5030631862445970836595770831593519),(106,6493974572909001244807),(108,36574175471421784959795225),(112,8301904116411758010391),(113,708186330525489717430808944659),(115,71946493676246668789299004826024402958),(117,123323051700608133906350132),(118,282270278373146871828672757766),(120,2007267),(121,7121285480150742540412),(122,1139540463869198506),(123,9335169499568207233057),(125,12618117929805699014681),(126,9335137998013403193519),(127,136904298733721),(128,36574175471421784959868953),(129,2064613),(130,9150517408498885935224),(131,12618009843414642122777),(134,68916926156309371844518039),(136,932341340871843987),(137,8892262988718240293006),(138,1139540460647653546),(139,128655881101459),(141,1026926829926441120),(142,581901340111435754874072055943),(144,105563720744993),(145,932351236409311377),(146,1425454),(148,1008911879848075288),(156,711652313672458273),(158,1008911882130685985),(159,9335137992516180656288),(160,968361341327909006),(161,7600923336368410181665),(163,299616552525263421529146122272),(164,9150449851753615007760),(165,113643491678320666228826199),(167,139103321718941),(168,12987070831177367224352),(171,62265066808017147323080719),(173,279794095989347741577211330592),(174,139104395567137),(175,19647110820264355939172366),(177,183),(178,1053925880050753565),(180,71032878224385271357874344),(181,837756402512576655),(182,7969808679346279465096),(185,12987503189936136970272),(186,837756402578743323),(188,1916979),(193,1080966172666748955),(194,67706930164301101020610593),(195,124528694558304812961300536),(207,554661821994100195746759786551),(208,1139543209762226240),(209,1523837),(210,8265006138415116664865),(211,7084369466306188484638),(214,8486344547104082747565),(215,2398324455051618361358),(216,927848736225615887),(217,108203325476538537428508710),(220,16980549813),(225,15772475619),(226,873801144060690566),(227,122114716163302961300955206),(229,16443531443),(230,579423645315551111523802210336),(238,1859763),(266,5132014197182096328222133653192844),(269,128655746146337),(273,8412728721340187746449),(275,1728691),(277,103366957998188231465033759),(278,6899798440030495686742),(281,139104060448981),(283,4766859013517517274544288597885006),(284,873792345753075846),(285,12550619283),(286,124804368777350),(288,14905419600110310195234),(289,873791246241448070),(290,873793445264703622),(291,873797843311214726),(294,76473450479738444486033577),(297,13023964330318157512736),(298,8412526041763293757582),(304,139104396075228),(305,8264852999535111446559),(306,12483428368),(307,1085463728873414795),(309,87421711753363),(310,102258473951255),(311,1117025214578606280),(312,1026923531123097754),(313,1117025214175879373),(314,873801142382968966),(315,9335169526511544410281),(316,1035927981128999046),(317,873801143792410758),(318,436899197472727065),(319,16980345013),(320,4624936620792319960538468557439124),(321,1026926830463221914),(322,16980287645),(323,1026944423119003801),(324,12550840474),(325,12550840490),(326,58337533795945429102493754),(327,8597218666330316988586),(329,19647258389713345988214801),(330,71031550081329411241623686),(331,16980476085),(332,511841506800300719987525046715560516452374),(334,102266795728953),(335,139104932995265),(336,6862832853051513225232),(337,10994736881380184383498),(339,9150593972440189042721),(340,8412584594056007590023),(341,873801143792386182),(342,1117015858930720855),(344,16624574865262352122691598),(346,6862972516324592582815),(347,36574286124867380379582496),(348,1053944579064422538),(353,623992812678263218750029684878),(356,98531328466168114862940166),(358,932341891634372743),(360,130302598029450),(361,10589363421503380185110),(363,299601136580988802734108131342),(365,788217356300263559),(368,19647258430245742634549270),(370,6957173539756478022558477596229657),(372,1917123),(373,1053922586415644763),(374,819738701105192983),(376,8486434619096563007647),(384,9150449851754554531870),(385,11806461178465904492561),(405,13909236874983300653082),(407,9150449853955188408377),(408,31435871654542306642878486),(409,9150666030035837517881),(411,41210936217151951820151936521968410656),(413,11289920815357093109778),(414,8855364983772758269967),(417,1135033562148757543),(418,128658295873575),(420,215),(427,62476231120297846563851675032787419202),(430,62569069307998211073687698),(436,604187585622731814663048880192),(437,8855473096552094556231),(439,846820507706706249576388157522),(440,765690008891220007),(445,131953878524016),(447,1008911880117420065),(448,8412728729037641613454),(449,102264245985377),(451,31435871780642546117820438),(466,1008911882130751521),(467,249),(468,911198830801286066893874798640),(469,1523832),(470,36574175493948582075613232),(471,113812742332561),(472,8276094665860160089353458796740640),(474,12550840499),(475,8412728725738234290321),(479,257522661221303457866307723295),(480,9335079445720152088721),(481,7626800098753644282063944331755574),(498,123617277192009961460531234),(500,106114214764697),(501,9298194926832661831741),(503,2515266397298923014271456770277404),(523,115),(525,14942313105852063088706),(530,124528251295933721028591641),(532,864777999538143265),(537,837769589873172507),(539,1058448728111824942),(540,1085491218274975904),(541,7261716728910819167369514036420638),(542,101250895091998261088796686),(546,9150296712869919252510),(547,139104932995279),(550,76171477234209772585320600),(551,9335137998015013798062),(554,15772180650),(556,129205704024239),(557,96722736381154319414001696),(559,15705006261),(561,1008889883777048600),(562,8264843959344669401113),(564,129206509101195),(565,113263389532298),(566,72844938756699913473695889),(567,225331384312119664761597247502),(568,968387730009694353),(572,9335137998015014084814),(573,8855301933380123099169),(574,123709353599121),(575,8782530966338704681682979587874833),(579,65287897906425678936473735),(587,15053052125886106165314),(592,14942371661443848749073),(594,13892771975),(595,1058448728514699406),(597,247617025176151133020431597584),(598,231),(599,36572404367797585294180384),(600,9150548933144977547322),(601,9150296712871999447073),(603,58034306050206611356115008),(604,9335174022963675021472),(605,9335079445720152137881),(606,93469830922286),(607,299615645498780756036223762457),(611,8560262138231797121159),(612,14905527722240192970804),(620,9298240006267967332527),(627,103367622153040725921095702),(630,307042076882518938999410982946),(638,123314123386405014953541657),(639,11437526291493953937430),(641,8412728719690920632473),(642,54103894832584708849975328),(643,138554169819160),(644,1139534415279685789),(646,76473708761182572614697112),(647,117269494288334069109948482),(658,2292130182306663800595177550299156),(672,138553498763357),(675,747805852612901954708832616486),(677,7140032177226189398194071995605024),(681,9187505493130475733149),(699,194621209395299),(702,16926990841650492131688462),(708,124806650757288),(716,31435871654537908059422734),(734,1058448728715903022),(737,1117020816129196200),(740,102265051111452),(753,1085496716705767594),(754,9150666047630171045977),(761,1581239),(766,1008893188419747873),(771,11142342363015744405542),(782,123709555220639),(783,13724936101522781667380),(831,888878731603387024313852297264),(839,113810661818503),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,299615645646426766220542205984),(849,3514655),(850,3547439),(851,3285257),(852,3318025),(855,3481873),(856,3449113),(857,3514649),(864,9150593972441799458873),(867,14647165183078376472610),(871,788217906391629963),(874,3186987),(876,139104396075177),(879,3481903),(881,106114617548960),(886,2892087),(887,2548015),(890,3547447),(893,80273610948675),(898,3547457),(899,3318087),(900,2515308503280075497729613917339700),(904,711649014735487006),(905,1035908187906162790),(909,3481935),(910,3514703),(915,3449175),(926,3514721),(927,1080944184179867760),(929,702641815480746012),(933,3449191),(937,968361891486376071),(938,1058448728514674830),(939,1116972981198831736),(941,9150593984536695742522),(955,1013423729370775712),(956,122408203798455938494070850),(961,819754099772031030),(962,113812943519879),(968,8265069192107898028065),(972,810742502202146832),(981,47153715432770366409023521),(993,10551947454772330766350),(1001,1026919683100868776),(1039,11437373169657520209951),(1042,819735405792378934),(1044,16913031354),(1046,864771402066083904),(1048,7896026202252887867535),(1054,80273610948698),(1056,1008886590141939808),(1060,10469466140),(1064,7158129427602614665262),(1066,9150422813659485626426),(1068,132504104468526),(1071,8892195431967533416464),(1073,1364647868610920486),(1077,11437373169657520111641),(1085,1080977172481187894),(1106,8265105217604838694970),(1110,837768498281513018),(1156,927840490828922958),(1158,15705161806),(1205,626472622171585122908642017474),(1206,9298167937122211668057),(1208,2064618),(1211,16913399920),(1215,1080969473349263407),(1216,1117024664017289336),(1217,9335137963375833579550),(1218,3383655),(1219,2941249),(1220,3383583),(1221,2629919),(1223,132504104575136),(1224,1008905284121591904),(1225,9150621011627119288416),(1226,3088695),(1229,2941215),(1232,3449209),(1236,8264979067335235330075),(1237,3383599),(1240,1697910392007360544),(1245,9335079445720152416409),(1246,36573843430029008950460454),(1247,1080990364070625377),(1248,1080950781651984414),(1250,3481959),(1254,3547423),(1256,11142297321521979711530),(1259,11806425149669892284448),(1260,1080949679992873053),(1262,13892698183),(1263,702611024255623227),(1264,932333094467477639),(1265,1917114),(1267,1008911880251637793),(1270,1013406134097330321),(1271,11437526296992653131814),(1272,14508844018487257410519054),(1273,10551974489564368805902),(1275,1013416029701980302),(1276,139104396075240),(1277,1139543212648317130),(1278,19647258394216945615552526),(1282,932341340871843994),(1283,963850593868234838),(1284,1116992773347090489),(1286,106692167985821077882535953),(1287,1085473625417785504),(1289,2064570),(1290,707150362641645626),(1291,1134987379708313724),(1292,9335079445720152146073),(1293,9335079445721964413122),(1297,11843165506083527901201),(1298,3383607),(1300,1445722008624758840),(1301,11843201539279130247199),(1302,19647073926779507122053142),(1303,2810167),(1304,195611453197918226425913270294),(1306,26599578080272879938953242),(1307,3383639),(1308,3088727),(1313,9150593984536427307062),(1316,14315123807345938333762),(1318,2072805),(1319,720663362091032723),(1320,842261101920067731),(1323,29319845722916825407553568),(1324,869290946692645017),(1325,7084265876919165763648),(1326,842260551895662682),(1330,1062978718233223343),(1331,932341340804694166),(1336,2941271),(1338,1035945575462789254),(1343,13208413754460270542886),(1344,19647110820264355939139598),(1348,14508844000472858901004302),(1351,3481969),(1356,11806208971939372072977),(1358,79172421296218),(1360,1695939),(1361,1035877396009836583),(1362,1035927975893524519),(1363,12550750259),(1368,113809588076679),(1370,31131869222130632009891854),(1379,7651115062),(1380,36573843362457421347078166),(1385,13208332681418425950255),(1389,129207784136843),(1393,96718529974000387191210001),(1396,1139543212648317098),(1399,1139544862318485724),(1406,9150670556728431075526),(1407,626470506329548899088008151072),(1409,279794095952431733781381193750),(1410,19647258430258388293386262),(1414,111230510447905627165220912),(1423,963870386419859479),(1426,864770300876283968),(1429,139103321710749),(1435,581900130410798836606309752970),(1436,151046518514938761147261861910),(1438,9150454355355659141272),(1439,87421711687819),(1443,1013397337668722827),(1446,7084346957107501006992),(1447,1013412731167121555),(1448,12986944727638752886809),(1449,6715263390866586460175),(1451,299615645461891771489036132384),(1452,16107651184),(1456,123709823656081),(1457,11806479192865420607517),(1460,93469629595694),(1461,86441553801713007995387935),(1462,106115221397657),(1463,792340264944765192415425789984),(1464,36573843362462369485094944),(1465,72846488039968136470396960),(1467,121509860958346),(1469,26599578080273431238426646),(1470,4612122915974116933661),(1471,1396214294534086678),(1473,16926990841650492131721238),(1475,927841588460920886),(1479,47153494062834282639663137),(1483,102265051635847),(1485,13097638680886774136866),(1486,1058448728715944075),(1487,4464548965583463874585),(1488,3514711),(1494,15101239456),(1497,10551929453568162258970),(1500,13208413754460270772294),(1502,102816283877533),(1507,15201256648396795215928),(1508,12655605966224877092920),(1510,87971601694743),(1516,132504104468625),(1519,1085473625417654417),(1520,2454411750218014255928607238258705),(1521,299610809352780439751368302624),(1526,1139543212648243401),(1527,1002758937318736161087940681743),(1528,102815948316811),(1529,129205166907531),(1530,123616354638624696635285538),(1532,106114214731921),(1534,9335137998014946812064),(1535,932333094467485841),(1537,8670987639222433071242),(1541,8892393606853006991505),(1542,123160135016604),(1544,112736502093620529255030818),(1545,792729753027223687),(1546,10551929453568162258958),(1547,129205167055002),(1551,13893156879),(1553,7121285473553404272764),(1556,932333094467387531),(1558,139104396075184),(1560,1013412731167154318),(1561,113812742463647),(1566,1058470171071824010),(1567,106115020095641),(1568,106114483224721),(1570,138550679658550),(1571,16912924726),(1574,36574175471422335722389542),(1578,12550750355),(1580,10551947455322220896270),(1581,1819518576525467666),(1582,1139543212648046767),(1588,873796744135131270),(1589,131956429406352),(1592,7158124910807975280774),(1595,968376734960574611),(1597,11031603344631304355874),(1598,279794095952418218034696757270),(1603,76171182131329593450250374),(1604,963870386017198219),(1605,8486511180284925698087),(1613,1080987069697228864),(1614,927828394320977935),(1615,16913268832),(1616,138554573062223),(1617,13825450062),(1618,16913121358),(1619,138553499172977),(1620,72543814246069859320078369),(1621,16913006656),(1622,255042247670909129261354000398),(1623,12617969311018801094687),(1625,106115020071065),(1628,67706930240854047609593887),(1629,26296202859679909463449614),(1630,16912728094),(1631,1080977170870575134),(1632,7600923336362504347663),(1637,132506721837201),(1638,788217906391597191),(1639,788217906391621767),(1640,8412526042313250930856),(1641,8855094756801476567119),(1645,8892199937224012447774),(1647,864790096045736000),(1648,1080987068757311552),(1649,58034896418080613427060769),(1652,1008919579114733632),(1654,7084391984856363483200),(1656,9297870667660967288857),(1657,8486466157489234174016),(1660,87421443252359),(1666,8264857502583775559738),(1667,1013397337601654926),(1669,131955220553818),(1671,1008908581582118970),(1673,968361891486474387),(1676,1139544862251368620),(1682,1116971880478941263),(1694,8670987641421523443850),(1696,1116998272919207993),(1698,6457072074813548388382),(1699,8892141388779454971934),(1700,932325396946477086),(1701,13577348635934797389872),(1702,111225640025577860217970735),(1703,8892141388778314014750),(1705,1058448727910498350),(1708,15704768542),(1709,9335174030106943537182),(1710,5801279225698446291890249360736270),(1711,12483543070),(1712,139104597450987),(1713,1008911879848984609),(1714,9150404799260976144438),(1717,1117015867252736089),(1718,7896134288640320413774),(1719,1914087023150120998),(1725,127004197142558),(1726,579425459516324627911827079302),(1727,702645114417979425),(1734,65288783476248604570755208),(1735,7600878300365559554063),(1742,1134987379708313691),(1743,1135030265225281660),(1745,299615645461891771488432029721),(1746,108202698242195238399959087),(1747,9298194954321929101383),(1749,7084252339176946802713),(1757,8412728714190879137937),(1761,1116991675178483832),(1766,2398328957001978265617),(1768,188030850195478),(1770,842260551761551505),(1771,139104395952301),(1778,788217356233130129),(1781,9150548930945954291766),(1782,13872496542763753201720),(1783,1058452577610760367),(1784,1085463728873414798),(1787,8486430102296889712670),(1793,7637740263871517638790),(1795,138554169868318),(1796,13208413754460270772262),(1799,4464580488031405129753),(1800,8375664084311025746090),(1801,1008893188151312417),(1802,1026919682631098536),(1803,8486430115490425069607),(1805,9150422813660022513722),(1807,9150620988537844391975),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1815,11806425149670160719904),(1816,26296534901072137126412313),(1818,23878056036510077672480790),(1820,702640713217318928),(1821,136904298455193),(1823,8486213926217247629345),(1824,106114617442449),(1826,123708548309145),(1827,14362820694),(1833,873801142785794205),(1835,123617129618052973334986786),(1836,932347937874485393),(1838,1013416581336916125),(1841,788217906391629969),(1844,873804443132616861),(1849,8892366571509669814442),(1852,569514986697843049748151656590),(1860,117570471175457090184601610),(1861,106114617417873),(1864,2398324453952576544793),(1867,15237276345301798739990),(1868,139103321694361),(1871,123708011618457),(1874,122406174417886809864421391),(1876,58035339139943329654644769),(1880,132506990272657),(1881,129206173704365),(1883,139104060121269),(1886,931043344219167655751412285492),(1887,139104396075057),(1889,16913317990),(1892,65288746582760457151651976),(1895,11142189240628413808657),(1896,138555110015096),(1901,16913465464),(1902,37783396393906147640672288),(1904,16912613392),(1905,10588822942266880737311),(1908,1292558934397468686),(1909,14206428078128464511811598),(1916,129205167022126),(1917,96768164479022),(1918,26296202859679909463449626),(1920,1008911880251736097),(1922,108202661326189092844003375),(1924,12987052816778924843040),(1926,138554170064950),(1929,16912678936),(1930,138552290705505),(1931,10551893420373096783894),(1935,68915671611059932532818076),(1937,1917111),(1938,106114751733806),(1939,76473450448206100000424093),(1947,15704752156),(1949,15705309280),(1950,7158178958401818673286),(1953,8486367051903113371681),(1955,792356585258722879859044245536),(1960,121509860958363),(1961,16108044400),(1964,11806208971939774726173),(1965,1916995),(1968,15033909344),(1970,8486466127797655748697),(1971,12483739702),(1973,12886425664),(1974,139103321694241),(1975,963870381855465495),(1977,240186664156269352916145717279),(1978,9150512907648506642489),(1983,58035339135439730027274273),(1984,864793393640513569),(1985,98967590600829),(1987,102264380407942),(1989,1597499),(1990,1597626),(1992,8892389096106017382575),(1993,7416311777693990502540),(1994,8264983604474263158880),(1995,702640713217089569),(1996,1080977172749623354),(1997,93698650647388621143105574),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2000,15704965174),(2001,13208332681419566997542),(2005,74960116241692341310070841),(2007,7600716159789227188321),(2009,138553498271835),(2010,15705047104),(2015,1085481321395208337),(2017,6862891410292029530143),(2021,16644915320),(2022,15705358438),(2024,113812742463633),(2025,138548129701985),(2027,12483493912),(2032,98967590600794),(2033,15436562534),(2034,15704719384),(2035,711654513232846881),(2036,139103321989277),(2040,102266662387880),(2042,106114483216529),(2045,13825949774),(2046,8634085138376321482785),(2048,1135006073687965787),(2050,8855139800492855271457),(2051,102815747006621),(2052,132504104444049),(2056,131955221282913),(2058,106114483200145),(2059,13577312604388730609711),(2062,1035941171577012321),(2064,9335169526511544615112),(2065,702645114417717281),(2066,968370137823649937),(2067,7600743172038122463310),(2071,8855279415932480438384),(2075,8670987616130876784779),(2076,38219483530618670629929661365341126678),(2078,702645110793838625),(2080,864778000343957537),(2081,123709487841433),(2084,1008911880251195425),(2087,123709554925713),(2089,16926990787607296603275286),(2090,102264245985359),(2093,648567828726947869),(2095,11806425149670160793647),(2096,96723215973969593341706272),(2097,72846045642409129272344609),(2102,8486322008206566809616),(2104,1022419930287661190),(2106,1085463728806281351),(2107,86441110935733452277014553),(2110,7158178969948368552070),(2112,1058467422225785007),(2113,1134986277444395039),(2114,8855473083357954695207),(2115,72544035498842526474166311),(2117,123709554942097),(2120,255039526444008785631066185753),(2124,2454367173192523396179511424000022),(2129,4665484102188652763256395961466894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577069 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa041d983b90029 0x3e452680cb802e 0x384c03e81090356 0x1564061815d17b2) (w 0x1fa2061c00f03ae 0x34e49f881103be 0xc9c215804b004d 0x4ec01985c8804f)) (q (w 0x35c08580ca81af 0x5c03f80270fca 0x17ac2ff40d7801e 0x19d40cf4109864e) (w 0x32c09dc13b0066 0x77c085892b1292 0x5c13180d7004e 0x17f4084807f01a6))) (q (q (w 0xa7c0ae800f03ae 0x30c78085f30092 0x32c09d880a81af 0x20347f380270216) (w 0x42403f80d71306 0x17cc024815d01a6 0x3c0618f010bfa 0x5ba007c1d7002e)) (q (w 0x42024c2a9008a 0xffc061c3b30772 0x135c02487110197 0x12c02f404989a2) (w 0x3f9c024842b004e 0x34c0078805101a 0x75c2fe8109064e 0x1d0a024cf0102ba)))) (q (q (q (w 0x3e7a02fc84103be 0x34022802701aa 0x98c065807f00be 0xc9c084815d0092) (w 0x75c78085fd01a6 0x7a400c4027801e 0x283c00540459082 0x6ac08780450552)) (q (w 0x75c0cb8bd900fa 0x9c0798559001e 0x100a024c15d0cee 0x5740eb80490186) (w 0x17e0eb90628093 0x7ac0d040498092 0x7ac5f68fb480fb 0xd7c6b080ba80ff))) (q (q (w 0x1fc0b780c386ce 0x1f41928cdf021e 0x17402580c903d6 0x1f60eb802713ce) (w 0x1d40b381451081 0x3e540b5407f8352 0x43c0b681ab028a 0x32e410a83251322)) (q (w 0x17402580c900fe 0x10ac4f3807d03ae 0x155c2ac800f0172 0x131a03fc049004e) (w 0x363475b81530bf2 0xc944c88ec902da 0x9c02580c9001e 0xbc42040c983ae))))) (q (q (q (q (w 0x3740d4807502ce 0x75c03f80c91972 0x279c03e805d0096 0x156400780b90856) (w 0x1fe02480270aae 0x1f403f8bed1e75 0x3c02480b90856 0x12601385590aae)) (q (w 0x15642158bed1ab1 0x1240138557100a 0x351424380be80fb 0x3740d480751a92) (w 0x30c6c6407581be 0x12c03e80751a9e 0x3c0eb89e700ba 0x156402488050856))) (q (q (w 0x336a025c0270aae 0xaa438840759966 0x57403a80cb07fe 0x75c024804b00be) (w 0x3e5268027001e 0x2312013c1fd08c9 0x9e09480271b56 0x296a024c6771845)) (q (w 0x264592404b896e 0x12e52d804b105a 0x2ac0588ce31081 0x1d63768f0880bf) (w 0x6442081ff1059 0x1f66b689048033 0x40a03fc4591bdd 0x10c462640ab949a)))) (q (q (q (w 0x4644f640b984ba 0x30e51c8652817f 0x7ac46740c989c2 0x34e4b6897c8197) (w 0x1c4206ac0ab0505 0x7943d84045808a 0x2b461440d78ffe 0x37e05583b6815b)) (q (w 0x286a079c0ab1431 0x2ac00a41038156 0x460558010802b 0x12e2005c0ab0015) (w 0x2ac3e941098156 0x43e05589ba8217 0x154a09dc0ab19a1 0x2ac6dd41458156))) (q (q (w 0x5760558f1e82a7 0x25aa0b0c0ab1c29 0x2ac13841678156 0x5b6055825482d7) (w 0x88a0b7c0ab050d 0x2ac25d41978156 0x67605583c08337 0x47203cc0ab00f1)) (q (w 0x2ac793411d8156 0x18605580608343 0xe02016c0ab0059 0x2ac16141a98156) (w 0x46e055811a8357 0x4320e4c0ab0a05 0x49c27f40ab8156 0x236c0998dd0821b)))))) (q (q (q (q (q (w 0x7d633a88de83bf 0x7de47e866711bd 0x7ee1ca8ebf07f5 0x1bea0fac1f5113d) (w 0x81e08881d3094a 0x81a10ac0b703ae 0xfec45d4207816e 0x16a430082f3062e)) (q (w 0x28dc38287690ca6 0x102c27984df0e5a 0x28dc212421f881e 0x84c3da88bb01f6) (w 0x81c10f88e3041a 0x1c1d388f9042a 0x81e256836d0816 0x1d5444f8b6b11bd))) (q (q (w 0x103c20580290102 0x8563aa81f48053 0x22ec47183170871 0x2a43c681e703d2) (w 0x95c01481d7042a 0x1cb44e686f51c4e 0x81c40181331ba2 0x1e32014c8db0812)) (q (w 0x165404485a91996 0x1ca438d89c50906 0x103420581331ba2 0x12b447488db0822) (w 0x227c33488fc8113 0x2042d4875513f2 0x120c103c59504ae 0x1bd438d89c506ee)))) (q (q (q (w 0x102c6e8872d0e52 0x12b44748411081a 0x120c103859a842b 0x102c394871b138a) (w 0x23e2103c411081a 0x238c279821f874e 0x27e40fb42239a0e 0x1c643a585950b52)) (q (w 0x103411180810906 0x103c10384df0822 0x46409387b50816 0x235c0448803042a) (w 0x12b447488db0052 0x3afc16c40298692 0x19a41e788fd0113 0x1bd41b98aa7113e))) (q (q (w 0x9742cd87510d4a 0xa4430840b0822 0x222103c4ad11d2 0x199c47e82070536) (w 0x166c3a886a511be 0x102c014886104ba 0xa625688e90822 0x1a944e88ebf03ed)) (q (w 0x102c12e859b0ea2 0x22625688e90822 0xabc256836d1ce5 0x22ec1ca821e840f) (w 0x2184103c207062e 0x1ed2044c0290112 0xe541cd88bb17be 0x2f346e842158712))))) (q (q (q (q (w 0x22ea0a0c1410412 0x5043da8393019e 0x20404588030f1a 0xe2420684831c46) (w 0x166c3a78ba10e3a 0x102c208886104ba 0x1bea045c4ad11d2 0x1ed41058a5113c2)) (q (w 0x23e41ca839b1176 0x33e46b8469074e 0x17f43ee8c5911bd 0x1e340e48b6d010e) (w 0xe6c10a88bb0f6a 0x10241d388f9072a 0x200c3a889cd0712 0xa6c46b85e3019e))) (q (q (w 0x9742cd808b0112 0x23a4430840b0822 0xa41038029095a 0x23e2014cf5b03ea) (w 0x12b41d388e91772 0x2742044c4110816 0x1d4435286f51f36 0x1044205825d1772)) (q (w 0x22e01488f105fa 0x23e404584ad11d1 0x22e43088bb074e 0x7d4045809b03ed) (w 0xabc73c87548117 0x19d444f867111da 0x22c05b836d11be 0x1ca44e28088819f)))) (q (q (q (w 0xd24067880303be 0x200a044c02911e2 0x22c0ef8dd1017e 0x1264471849d0f1a) (w 0x235c01488f11742 0xa52014c3490112 0x1c05886fb031e 0x1c6439381df1006)) (q (w 0x10343aa80810906 0x235c045836d0812 0x95c1a481f50112 0x1044014874f0b36) (w 0x12b47ad88e90816 0xa40b188808053 0xfec01081be8053 0x6f2010c705139a))) (q (q (w 0x2852044c08f0302 0x6340c583c91b3a 0x1d5425382788117 0x9240b4408f824a) (w 0x33e60a8888817f 0x1ecc3c581e11001 0xc4409241398272 0x3b8424e89768283)) (q (w 0x3c4c13e894a82d3 0x21ac44d41818cce 0x6f63338f130686 0xa429c85370e11) (w 0x120c296846e83bf 0xf5a0fac095087a 0x6f419a8125055e 0x49c39686f506ea))))))) (q (q (q (q (q (q (w 0xd244948da701f6 0xdb449d8a1312e2 0x6f64be839b02aa 0x7b47708061074e) (w 0x75c47f8e690fea 0x6f2030c4ad1426 0x1fd477081451cb2 0x18446a81ef03f2)) (q (w 0x284c0eb88ff095a 0x1fd473488d480c3 0x1844a581f103fa 0x472030ca1311fe) (w 0x6f4045847d0146 0x2354770814501aa 0x6040f181e1095a 0x24a4030881d19e2))) (q (q (w 0x24ec50989710692 0x1860aa88ff03ae 0xa40df8bef0375 0x47623c82608147) (w 0x8bc11a8fa31085 0x2ecc0b88c168303 0x7b64ca864e837b 0x2d620f8c23b16b1)) (q (w 0x240f881f7a05e 0x2764802856483e3 0x81e12e810c83f3 0x7210ac1a90ad9) (w 0x764bb8b590692 0x15940a8835303bd 0x112c4d087370c9e 0x28d477e86bd1312)))) (q (q (q (w 0x233c19981eb1766 0x87e4ba889512a6 0x5441a9845103bd 0x1cdc32786530aca) (w 0x2e0c35e89891342 0xa43bc41518376 0x88e014869283bf 0x1a6a002c0290009)) (q (w 0xa420d423b8052 0x92e0148a488493 0xd5a127c0290d21 0xa475242518052) (w 0x9860148e8884ab 0x1282076c02901d9 0xa407342638052 0x9c601484fc81cf))) (q (q (w 0x12aa00dc0290035 0xa424b42798052 0xa0e01483b08503 0x143a143c02908fd) (w 0x6d40ba40298052 0xa467548f7e82eb 0x19214fc5f31679 0x8dc60b4065836a)) (q (w 0x13627a804c846f 0x6245de811b07b5 0x1b8c52c87988237 0x32c40b42a99966) (w 0xabe22c82e88197 0x8e2159cc030571 0xb4406d42b985d2 0x6c40ab8c310422))))) (q (q (q (q (w 0x274416f82f30102 0x36e12e87510d4a 0xd2439f81b3140d 0x23ec33388ff13f6) (w 0x105411e83a7107a 0x209412e829b01b6 0x494256871302c6 0xacc15c85d30902)) (q (w 0x36e11c8415047a 0x199c47f89fb19a5 0x210441e8415047a 0x33411c82b901b6) (w 0xabc7c340cd8472 0xfea066c239019a 0x98401440db9452 0x25743518089092a))) (q (q (w 0x92a014c53b10ae 0x3f0c3ff415789f6 0x274437783768363 0x92e7ca8f608367) (w 0x4600580110089 0x3d82022cf431281 0x32c4a242af9f02 0xace7df81248197)) (q (w 0x49215cc4b311a5 0xc64092426784ce 0x12e02588ce8587 0x80c63b80cd200d) (w 0x16e59f805b029a 0x1d4c6898b3f1f0d 0x25c202dc05b0406 0x5364f183490066)))) (q (q (q (w 0x2dfc038421b8436 0xadc3a0861b0dea 0x2df449540718aca 0xb1e3f288c31276) (w 0x2f22152c2a50249 0x19ec15b42cb8a6a 0xb3e1d18edd173e 0x1da437a8e9706e9)) (q (w 0x70c08e42d18ee6 0xb660de81248387 0x492171caff1129 0x81408d42e796de) (w 0x81660b81248237 0x30b2177c14d1f69 0x116c092430f8586 0x1a8c37e801a8623))) (q (q (w 0xc2405f401b8d66 0x26a449543098be6 0x6f44c5845a8633 0x6b618681ac837b) (w 0xc36118822f05bd 0x22da008c0150021 0x54200ac87d033e 0x2fa0a8c133072a)) (q (w 0x6e46b040bf8616 0x6e624c8f74833f 0x1d1a185cee31829 0x235218dc5770476) (w 0xc76770866703ce 0x1f320fac43103e9 0x9fc456432196e6 0x38e43cb427f9bae)))))) (q (q (q (q (q (w 0x252c0a8889a864f 0x34e4be895d01a6 0x1eca0a8c21d029d 0x9c4141432d81f6) (w 0x123c1ce869d04e3 0x22dc78488a88507 0xd062168c1e867f 0x181c425434789c6)) (q (w 0xb14276422f845e 0xe7c1d083f31a96 0x86610c85088697 0x21f2126c2770499) (w 0x1d0438281fb02c6 0x278c1a48e471e12 0x9fa13bc3ab1426 0x9dc4548555049a))) (q (q (w 0x9de4508a1313c6 0x28dc0b18caf10f9 0x391c3ad8f090e6e 0x14bc1d5855f0692) (w 0x2c3213fc8a70a56 0xcbc1fd8701151e 0x37c3c4830702c6 0x12b47f183ab1142)) (q (w 0x215206fca130aaa 0x4cc05984eb0432 0x391c0b1887d065e 0x9fc454855501be) (w 0x14ac29782770306 0xeac0ba8a13114e 0x3dbc14e8b048167 0xf341a481630866)))) (q (q (q (w 0x2ce059867507a2 0x6ea06fc7371e11 0x7ec37e898904da 0x30441fd418390fa) (w 0x268437e834f1d7a 0x4cc35e898905c2 0xd247238bb31dfa 0xcbc0c188b30b56)) (q (w 0x22bc4f1816310fa 0x22ac41388b71172 0x60e0598417095a 0x17844fc845704dd) (w 0x9de1a48f6e8433 0xb8213fc2d10ca5 0x3d9c14e82771672 0x2cc0c1867502c6))) (q (q (w 0x8ec27782808167 0x8ee75881248307 0x2ca050c0a10249 0x1b646e140b38346) (w 0x1b642c441a3833e 0xa062798b7284ef 0xaba059c0b31ed5 0x22e2157c0b3036a)) (q (w 0x22843c487b1033a 0x19dc0a98f8b05a3 0xabc50982651fae 0x78c0f381b50242) (w 0xfea059cf6b0166 0xaa20a9c391060a 0x244a0f3c77d042e 0xc5409d42a9a04e))))) (q (q (q (q (w 0x1b8c6598a590022 0x6a45b0401183ae 0x32cc146413b8152 0x76c3d887d914b2) (w 0x250a0d4c1d703c2 0xf3c77441e18436 0x22b210dc2b10382 0x1e2480a8cb317f2)) (q (w 0x35e0d880d703d2 0x2d640ba8e8b1539 0x9920bac3190cea 0x10b468584a91fa2) (w 0xd2472382ad146a 0x222449583a716b2 0x5d62f9867502ea 0xb7a0d8c2350635))) (q (q (w 0xeac55285ab10c6 0x6dc0d88fe316b2 0x6c46b7412f825e 0x16ac1bc80930de2) (w 0x2d641d58aa5156a 0xf4c09781b79fc6 0x171c0bf817b07a2 0x391a097c6750cde)) (q (w 0xa3609982358692 0x24c04683390361 0x16ac10d83790b2e 0x3f8c5ac83ab154a) (w 0x6ec35e869f0e96 0x171c2f9812f051a 0x12b40ba8125029a 0x17cc7b386750cde)))) (q (q (q (w 0x5d60f385fc825f 0x5d40f3c1d71c81 0x4bc0f281e9036a 0x5d40db812482eb) (w 0x4cc0a685c7095a 0x17cc03b834900ce 0x5fc09786750cde 0xc641e983d102f6)) (q (w 0x384c00885fc82eb 0x24c2008c1b503ce 0x29c453f417b895a 0xab4245842d09c6) (w 0x2547fd8b590756 0x5ec12e821b0102 0x1dc1a480670266 0x4940ba83a70be6))) (q (q (w 0x4609786750022 0x3fc2054c0a90225 0x17840cf85ff0646 0x17cc7b38a1300e6) (w 0x46008814d0227 0xde41bb834d01d9 0x15e02b825d0126 0x2db465983b91159)) (q (w 0x391c00a827d0f62 0x17cc0da88a70692 0xc2400883a71152 0x9b200ac14d095a) (w 0x15c0df40ed8022 0x4be4e686f50376 0x1d6c2708529067d 0x1cb43a083491c8e)))))))) (q (q (q (q (q (q (q (w 0xe9c20b88a7025e 0x5407688af024a 0x12b400885f310fa 0x40546598ff0802b) (w 0x35c00a40ed97f2 0x4600881b51152 0x562f9828d10f9 0x324329852f0655)) (q (w 0x43c3d884b10736 0xd2472388a71426 0x22dc2d585f310fa 0x22cc00a88af074e) (w 0x5600888a1095a 0xe6c064c0c301f5 0x391c45b87b10962 0x296474f8ff081af))) (q (q (w 0x391c21880d7044a 0x22bc00883090692 0xe9c2f9887d095a 0xbb4070904282eb) (w 0x442f98f671ede 0x5ee1cd827e81c3 0x3f5c0bd84f90469 0x3d9c0708011021e)) (q (w 0x19d44708a130be6 0x3f8c1d585ab002a 0x194a00acb59095a 0xa5c7f840e18736) (w 0x284c2f08073049a 0x5400885f31ece 0x27ec414417b874e 0x540bd8419082a)))) (q (q (q (w 0x5ee0d48788802b 0x228c45b85ab02e9 0x5d61d384ad115e 0x3f5c33a81d90fc9) (w 0x75c09d819d02ea 0x445098fe9002a 0x5ec0ed88488277 0x3fa400a813b04ca)) (q (w 0x3f5a09dc0111426 0x49412e8e0f021e 0x284c1d585ab0276 0x442568fe316b2) (w 0x5403b834900ce 0x2ff4137413b8be6 0x284c0bdc5e102eb 0x75c00884ad0276))) (q (q (w 0x278c7c683a7002a 0x25c12786aa8023 0x74c5588c70802b 0x17cc05b8111000e) (w 0x1c7014097895a 0x3b47eb41118222 0x3e41b881951c1e 0x29c5ff809d056a)) (q (w 0xeac7fa8e410246 0x12b47f183491c8e 0xe0c0088d5f13c6 0x3d842568fe30b56) (w 0x3c46b0409d8756 0x25c07cc44f01db 0x278c6af809d16b2 0x17cc7b38a130022))))) (q (q (q (q (w 0x27656d9036812f 0x81a09dc0111abd 0x40420bfc72d0dea 0x3e204bcf61012e) (w 0x28bc07d40f998ba 0x44c04b4195840e 0x33422a409793c6 0x44e00b800d0026)) (q (w 0x105406685db0299 0x10640068013002e 0x82c4e04097812e 0x4604b80110442) (w 0x4ec10783830039 0x3e47b080970022 0xeac0708fd68023 0x1ec407088b6812f))) (q (q (w 0x5340088a1281c3 0x4c20a8b368023 0x2e5c50240f98832 0x3641d541a98222) (w 0x391c12e801d1fae 0x43c0d481251fc6 0x84c2f980f91fd2 0x15b2087c3490276)) (q (w 0x84c30e851d0206 0x33461e41038276 0x10640068013002e 0x440878103036b) (w 0x28dc3b480968207 0x10c427c80fb0b56 0x747fd8fd70756 0x43c0818fe31c8e)))) (q (q (q (w 0x284c4f180110692 0x4ec1098174803b 0x7400889e30bc2 0x7617984388023) (w 0x461d380111425 0x49204bc03703a5 0x9a409240b5816a 0x2c605881248207)) (q (w 0x49205ec2d50179 0xc5c092410f8626 0x5d616a83288277 0x492052c0a50249) (w 0x299409240b7816e 0x6fe6198124836f 0x4920eccc710249 0x351c09241db999e))) (q (q (w 0x7a669e812483cf 0x49210dca670249 0x384409242359be2 0x9a63678124849f) (w 0x492136c2d5089d 0x4204092416b82d6 0xa3616a8b4c84ff 0x492147c28f0249)) (q (w 0x5b409242af9cc6 0xac652c812482db 0x49215acf910249 0x1bc09242d5940a) (w 0xb7e6f7812480df 0x49207ec0fd0249 0x41d409242e1a04a 0xc166f2812485db)))))) (q (q (q (q (q (w 0x49216dc2db0249 0xd7409242cd859a 0xb601681248627 0x49218acc130249) (w 0xbc40924237846e 0xc5e236812485e3 0x49214ac2950249 0x136409240af815e)) (q (w 0x6ae0d581248633 0x49201ac0350249 0x9ec0924105820a 0xc6e83e812484f7) (w 0x4920d6c1ad0249 0x1c09242ab8556 0x17e02f8124800f 0x492010c0210249))) (q (q (w 0xc240924323999a 0x1fe03f81248613 0x4920dec1bd0249 0x44409240a98152) (w 0x2fe05f81248223 0x19a092c1a90249 0x3647eb40678692 0x76c5c740d996b2)) (q (w 0x7420d4c1d71afe 0xd240eb81cf1062 0xcae2f98f668653 0x4619584ad0021) (w 0xcae00880b31abd 0xce612b82f31df5 0x31aa19fc0111935 0x26c4070434d814a)))) (q (q (q (w 0x16c1708d0f1c36 0xac06e405b9152 0xbcc6878efb0406 0x1c1439e83fb0aca) (w 0x22947ce87730ee2 0x12a43c4805b0076 0xdb4197889d1152 0x22bc45b85ab0022)) (q (w 0x442015c32b016e 0xac0eb81a503b6 0xae195836d0022 0x22745ab83490eb5) (w 0x22dc008836d065e 0x3764ee89bc80b7 0xd240ff88a50542 0x16ac015825d00b6))) (q (q (w 0x22cc45b889d065e 0x2cc1b688a9115e 0x3daa015c4810022 0x2f341ba40b38022) (w 0x1dcc3f286f50406 0x3e741ef83cb04ca 0xe542d58b710952 0x3f8c49a84f30cea)) (q (w 0xac33a83490076 0xcac05b836d0166 0x76c1d240e19ec2 0x4407081d70222) (w 0x3f8a070c32b06da 0xd2401d84f316ae 0x2cc5ac839506da 0x3720d2cf6101c2))))) (q (q (q (q (w 0x3f8c09e85ab014e 0xe541b68011154a 0x19c279867516b2 0xcac07081a51ec2) (w 0xae1d580b30056 0x1bd44f7833907f5 0x2dc43b983cb0e0a 0xd2401d84f31f3a)) (q (w 0x16ac1a6839506da 0xac19f8f99203a 0x35ac06440dd8656 0x3d82064c9190f7e) (w 0x76206ecb5901ba 0xc1409e40e180be 0x118c0ed80e1026e 0x6960eb801103fa))) (q (q (w 0x4dc0e783050309 0x10c406481db1082 0x25044a289051326 0x19c19f8395034a) (w 0x4406e81d70692 0xcac1b680070056 0x32601589810226 0x16c4e883cf02b5)) (q (w 0x1bf44d582fd04ba 0xac80e805b93ae 0xcfc1ca8b590192 0x16c4a240dd8056) (w 0xcfc1ca80dd1282 0x27ba02dc0c90056 0x228c82f80dd8796 0x1dcc21887050dea)))) (q (q (q (w 0x16ac12e8f9d137a 0x3f8c5ac84f3072a 0x32402d8067067e 0x2440c141378056) (w 0x16644de812d026a 0x264c17e84310662 0x25044a28c8b120a 0xe5409b883f127a)) (q (w 0xdb402d8067067e 0xac4c080c90056 0x16e10c81be8057 0x30b2048c32b0056) (w 0x231445f849b10be 0x16a40e340c98022 0x124c4fc8b7303be 0x250448287970862))) (q (q (w 0x1bf44c28281127a 0x3241ca81fb061e 0xec2f085c70122 0xdb420b802b0692) (w 0x3e5c52780e08123 0x7f4231831703b6 0x2440598f6103ae 0xac00381130022)) (q (w 0x3492048c36d0656 0x16c48985e10476 0xac19580911292 0xec1408f6080b7) (w 0xe542f0836d0692 0x2461d5802b0166 0x29c064c2190915 0xcac008813d01c3))))))) (q (q (q (q (q (q (w 0x242209bc02b0122 0x4f63c8819f064a 0x4f47828985030d 0x30b41ca806700e6) (w 0x19c00884f31fc6 0xfd209ec26d0ae6 0xbcc38286f501ba 0x24147828c2d0ea2)) (q (w 0x4f445489411916 0x15cc1b68395026e 0x19c015805b04da 0x1cc0d180b30122) (w 0xdfa015ca130056 0x5bc090405b949e 0x376679832c8123 0x15b45d682730ab9))) (q (q (w 0x3ec27c80c2826f 0x194c1a484b08187 0xc1c1fd86ff1342 0x22bc45987890b56) (w 0x16ac27c8b70827b 0x19d44ef8b591fae 0x4f41a4803b1fc6 0xdb40cd81250422)) (q (w 0xac1958b2b0226 0xb4209ec0b3072a 0x10c406b8155093a 0x228c2d583490076) (w 0x19dc1b688af1166 0x13ac845905481af 0x1f942d583df16e2 0xe545958ffb16b2)))) (q (q (q (w 0x2cc09e80d70cea 0x35e7f1832b0056 0x3a445981b11c11 0xddc1e7801f00b2) (w 0x9744e884af05ba 0x1bf44c28a251356 0x9200fc39507f6 0xdec2d589d70e0a)) (q (w 0x7c17e8b58804b 0xe542e3825d004a 0x7e06b8fe30166 0x13e4012c3490075) (w 0x59c5b98e451fae 0x44c7b5829d0466 0xdb4008801f0bc2 0x30a008c32b0056))) (q (q (w 0x44509401f8862 0x2ff42e189f88023 0x3e40da40c3849a 0x3e6595812481af) (w 0x7c7eb819d20a9 0x3fec7f183950b56 0x44c03380b316b2 0xcac00881d701f2)) (q (w 0x44c061836d0056 0x2ce015801103ae 0x3f8c12e819b01b1 0xcac00880b300ce) (w 0x5ec19580d70056 0x4600881d70056 0x72015c0a70429 0x44509401d91d6))))) (q (q (q (q (w 0x8340ed40118756 0x461d380108167 0x2a2061c16f0271 0x12b400840a98586) (w 0x1fd40f987a48023 0x36682d87e481af 0x1d8a07cc2091911 0x16c6b141138492)) (q (w 0x16e05281d700be 0x482008c01113c5 0x408a02fc1d7029e 0x7bc3f741259656) (w 0x10b41d7413d8f92 0x59e6be848a829f 0x4102008c0111ecd 0x3ce0eb8f6d01e6))) (q (q (w 0xcda0bdc2f30bfd 0x4f446741838932 0x6162478270827b 0xf24008c1630021) (w 0x26e04d8010830f 0x205c19981bd1245 0x441f888950692 0x6961da80108347)) (q (w 0x420dacef90021 0x64400841c5838a 0x71e1ea80108323 0x420c6c18d0021) (w 0x63c00841898312 0x62e0c58010831f 0x420ecc3d70021 0xf6400841df87b6)))) (q (q (q (w 0x7fe1ee801083e7 0xcea10ac1870545 0xa940084219830e 0x8ee52880108467) (w 0x42124ca5d0021 0x2fcc0084265969e 0x6de0db801084db 0x3412138cc550021)) (q (w 0x33b40084273830e 0x7a60f48010853b 0x151a150cd530021 0x93c00842a3830e) (w 0xa960c383ee849f 0x42161cf3d0021 0x41c400842d19baa 0xc1672e801085c3))) (q (q (w 0x42173c2e70021 0x9fc008416b82d6 0x46e08d801084ff 0x4213ac2750021) (w 0x2e74008415d82ba 0xc3e2de8010860f 0x4208ac1150021 0x8b400842b5856a)) (q (w 0xb7e16f8010845b 0x4207ec0fd0021 0x61c14c4317886e 0xc960c386968533) (w 0x42172c18705c9 0xc44008403d807a 0xcae22f80108623 0x4211bc2370021)))))) (q (q (q (q (q (w 0xa2c00842898512 0xa5614a80108517 0x42057c0af0021 0x6ac00843198632) (w 0xd601a80108357 0x42019c0330021 0x4140084117822e 0xcb67298010820b)) (q (w 0x42148c2910021 0xc6c008427b84f6 0x35606a80108637 0x420d6c1ad0021) (w 0x396400842ab8556 0x1260248010865f 0x42045c08b0021 0x814008408f811e))) (q (q (w 0xb6616c8010840b 0x4219ccbf10021 0x6f4008407f80fe 0x15e0c380568023) (w 0x5b2097c187025d 0x50418a416d897a 0xc4c05a868e830f 0xb32189c1c5037b)) (q (w 0x8ac48942cd821e 0x290c279881b12ce 0xb5a115c03b06de 0x79c66f87830102) (w 0x43c09d82f302da 0x3e740108772821f 0x8c2d581030266 0x3f3418d8161072a)))) (q (q (q (w 0x3e841778d590692 0x8cc08b832b1ea6 0x860da8fcb036a 0x279c13d818702d5) (w 0x3cea011c09b1e02 0x8601181b50042 0x77a011c1a3119d 0x6d44b840218042)) (q (w 0x77418c41038042 0x40c0ff802112e2 0x40e0e380ba8043 0xc4a0b6c021036a) (w 0x61e05781d904e2 0x61a0d1c1dd03b1 0x2b6c0f4416d82da 0x71e16c8024830f))) (q (q (w 0x1a2c036827f08d5 0x72c1d485dd036e 0x2a3c16f81d905e6 0x61c0da81c70d7e) (w 0x26c0118cbf10f6 0x1624792807e8047 0x61c0da828b0612 0xec0dc801080db)) (q (w 0x21ec0368c9b0692 0x840118977197a 0x3bf401d402382da 0x35641a48335072a) (w 0x3f2c05d82ef1f42 0x840b8802300db 0x3c4c15885888047 0x61c18481e50516))))) (q (q (q (q (w 0xcc0a68cbd036a 0x8c0eb83491952 0xea011c02102da 0xd2436088c50022) (w 0x3cec7d9888b0136 0x6944c8407f9256 0x6d405f831703b2 0x279c12580a11e76)) (q (w 0x3ecc1a480331e02 0x8c406892b00fe 0x812010c3a70042 0x9da011c1bb02e2) (w 0x6d457485e1022a 0x5b6147860080ff 0x9209dc1b50276 0x4646183950022))) (q (q (w 0xea0dbc8890276 0x4ec46a834901a6 0x77c0db81710cce 0x840d6807f082e) (w 0x1fc65e81b5020a 0x1fe1d38021035a 0x1fc15a82b313cd 0xc3a03fc1b50042)) (q (w 0x3f40ee80f51ea2 0x34e0da8ae90bc2 0xa413081570ac9 0x8c0448495091e) (w 0x1bf438189890e7a 0x25f446a83950622 0x215c49d895d122a 0x4449c40239136)))) (q (q (q (w 0x32f401186671112 0x8403f813b01a6 0x1fc1d380d3193e 0xb8414a40118042) (w 0x99c11a81e90142 0x4ec0088f0113ce 0x4601081b500fe 0xa1405a87850341)) (q (w 0xb340ae402384f6 0x2ec1958023038a 0x8400881ad015e 0x1c2011c01112e2) (w 0x13cc1ca84e70596 0x3f347e582270266 0x2ec1778fa1121a 0x8c6ac83490076))) (q (q (w 0x3cec00889710022 0x4122011c3a70022 0x78442c80298ce2 0x84008802303ae) (w 0x8dc0df401182c6 0x8e2408021816e 0x2bc0df809702cd 0x82038c349016e)) (q (w 0x860088481000e 0x17a47598b770d15 0x7640d281cb0b12 0xe5438282e680ff) (w 0x3b6c7848cab0e82 0x15040d58c9f036a 0x8f4058831700fe 0x63c4288021030e))))))))) (q (q (q (q (q (q (q (q (w 0x6d400382050312 0x441a4803b00de 0xdc081821a8043 0x2bc0df82f102ce) (w 0x840088349016e 0x25e17280fa8113 0x2fd2050c2db0555 0xfec4f780eb0302)) (q (w 0x1c1437a8a37130a 0x1cdc1f383e30b0e 0x3c245f181cd0e82 0xbbc1ca80bb066a) (w 0x34e2798fcd0862 0x33e4069849b1c71 0x6240c8803d1e6e 0x10c404b8fe50142))) (q (q (w 0x3e844868fcd1f96 0x22420b83490076 0x4404d86770042 0x844b880211e76) (w 0x22614882728043 0x16c01381d103b6 0x3ae0eb809b065a 0x74402d885918d5)) (q (w 0x840eb82d5055e 0xd4088405b8022 0xd4047407180e2 0x6a405281d312e2) (w 0x16c0c48191031e 0x4401080eb03ae 0x2dc03881d280b7 0x3ac02d8c9e80e3)))) (q (q (q (w 0x460b180110042 0x8140df803702cd 0xd2405b80af0436 0x461d380108043) (w 0x289430d87691bd9 0xcd41ca881f1a32 0x3f347a98fa10076 0x35647e580bb05de)) (q (w 0x25c411981b50692 0x2041764037836a 0xe5418d83351976 0x45c05d82ef1f42) (w 0xd2401d81b51f96 0x6d414481611ab2 0xde0ef80370466 0xe6245803916d1))) (q (q (w 0x64c02785550d0d 0xdc008827103b2 0x321a027c1b5015e 0x6d413881d9037a) (w 0x43a027c0af009e 0x13c0d6816d0516 0xdc0b881b5020a 0xdc0b8806c809f)) (q (w 0x504085404f809e 0x16ac33f405b817e 0x10ec0d38801103a 0x68a047c8131036) (w 0x13c01b8187036a 0xde01b817100da 0x13e1a4803301e5 0x2a415a80c3026d))))) (q (q (q (q (w 0x4401b804f03ae 0x16247928406814b 0x6d4184828b049e 0xb8405a80388153) (w 0x29418c80a90242 0xdc0eb8011009e 0x23a01cc205036a 0x15cc033847b063a)) (q (w 0x16c0168429030e 0xbcc02f81d9034a 0x2a4090818b10a2 0x6d41028039030e) (w 0xb601b81d70022 0x25c201cc1510271 0x532027c1211eda 0xdc016804f005a))) (q (q (w 0xbc2016c3a70022 0x2bc01080230206 0x28b46554021805a 0x95c03f8f13024e) (w 0xa8418b89f71a0e 0x2144058803505e6 0x8140f4818f047a 0x440da800700de)) (q (w 0x8401683490076 0x8e1e18894800f 0x16ac050801f1fc9 0x24347a98fa1072a) (w 0xec7e582ef1f9a 0x84003802d0692 0x13e05882ec806f 0xb401b82ab02d6)))) (q (q (q (w 0x76c1758248806f 0x63c0c88011041a 0x2cc7f2405b805a 0x3e841ca85ab003e) (w 0x3f34486803d1ea6 0xec0088fcb05de 0x64400380210692 0x234a008c02d006e)) (q (w 0x13c085402181ba 0x6b405d803d0656 0x1c01b81910022 0xc3c05d4007805a) (w 0x73c0e880b118d2 0x1c0eb802d04d2 0x8f401a83228023 0x63c02d803583d2))) (q (q (w 0x75c00880710322 0x3cda01bc02d000e 0xdc177804f82ca 0x6440c78071006a) (w 0x1c0eb80110312 0x12b40b183a7005a 0x4651583f6800f 0xc2a016c2ad058d)) (q (w 0x4542c44035872a 0xd2a01bcae90bc2 0x31ec151405b8ec2 0x884024405f857e) (w 0x181c02f8e2e8093 0x20aa02fc2fd02a6 0x2a02037c231045e 0xe6c0f640719d7e)))))) (q (q (q (q (q (w 0x3d6203fc10d09f2 0xf941fb408f873e 0x61417a82f90506 0x29637e87370143) (w 0x160c2c2901712a5 0x2be275904e8153 0x3a7c5fc8c411fc1 0x2f2058c7bd0f2a)) (q (w 0x2ce0e881cf005e 0x2d60e880990585 0x74205bc2030659 0x26604c81d501f2) (w 0x2f670b80c70f71 0xdfc6b1826b0031 0x73c0e8802f014e 0x2f6200cc1d7015a))) (q (q (w 0x83c5ff402f841e 0x30e10589e0817f 0x6240c887ab04e5 0x8445ff40c7831e) (w 0xae108802a81bb 0x428c445804d0f5d 0x421418540eb8afa 0x126440b833d112a)) (q (w 0x350464d80d1066e 0xd2401d84ad00ba 0x232a079c3a7000e 0x231445f87b3009a) (w 0x254038404d9002 0x206c172810680e3 0x1ea440687fd1bee 0x2dcc48940f58cee)))) (q (q (q (w 0x70c02680f500e2 0xd2401d8b1f1ad6 0x1c02e80f30bc2 0x1361d38d41082e) (w 0x21fc45f90911195 0x2a02079c7b31002 0x359404a8a31210e 0x2f207cc4450552)) (q (w 0x2a045128d8f012a 0x3f64eb82fd0dfa 0x25d444a90850069 0x206a081c0fd067a) (w 0x40c40b881316ae 0x3e66a080f301f2 0x8a201cc0390241 0xa5c2aa8589063e))) (q (q (w 0x14342ff856f0ad2 0x3e42f0824d023a 0xd2401d8b1f0072 0xe9c003804d095a) (w 0xe4c442404d82c6 0x1a740c240f98f72 0x40e47758737057a 0xe3408f825d1312)) (q (w 0x232c07989f3072e 0x22fc3d988d51982 0x20ac46388c510fe 0x25a2081c05d1002) (w 0x9743e2894d0142 0x2545408a311916 0x3c5c4c487370dfa 0x1ebc050889a820b))))) (q (q (q (q (w 0xc34082888d1116 0x262436f86fd0e6e 0x2545408f170d7e 0xddc51280a48143) (w 0xe9c50440a5945a 0x1d0433e8b50820b 0x242c48a812f0022 0x24143dc88851c2e)) (q (w 0x4600384170142 0x204c40e825d0149 0x1ea4403880d0ffa 0x1c00887f7101e) (w 0xd2401d8b1f020a 0x134003805d0206 0xc10a4011895a 0x1b1c1bc86d7064a))) (q (q (w 0x1af477582bd0d3e 0xe3483b825d2072 0x232c079839700ca 0x21fc45f87b31982) (w 0x105c400882b118e 0x2d8c3eb4003800e 0x72050c89b013e 0x97483683eb043a)) (q (w 0xfdc0508a31210a 0x373454089890dfa 0x19404a8f1701fa 0xc0268ca5000e) (w 0x32f42e384ad0022 0x12b40018105009a 0x5fc01040038b8e 0x138a00ec7b31196)))) (q (q (q (w 0xddc3798ba1015e 0x7471f825d0862 0x2c7c0a28d410572 0x48403b81390286) (w 0xc0eb834900ce 0xe00384ad0022 0xa008c1e31e25 0xe9c6a0400382c6)) (q (w 0x17400384ad01e6 0x1360bc8b028043 0x414000833501d5 0x2c7c01d8007012a) (w 0x2894046801a8143 0x1f405e830b0de6 0x1ee44428e1701f2 0x2c7c05089071066))) (q (q (w 0x1c25683490076 0x6e010805d0006 0x1cc6ad84ad01e9 0x2c7c0268e07102e) (w 0x1ea43fe83490076 0x105c02e80210036 0x6ba00dc0070006 0xbba010c09502f2)) (q (w 0x847f2404d8006 0x1344868fa1000e 0x37dc04b40218006 0xec1d3881b095a) (w 0x1ea420b86770692 0x381a026ce070ffa 0x6c010804d0072 0xe0018f230006))))))) (q (q (q (q (q (q (w 0x264194800904e9 0x260138d630312 0xe9c46984ad0039 0x21fc00383490076) (w 0x12c14e81d08037 0x6e0b1801a803b 0x25d2010c1fd0251 0x1f24025c36b012e)) (q (w 0x105c19b8499112a 0x25d2026c00701a2 0x1340c187c9059e 0x35ac25680d10042) (w 0x6c1d383490076 0x3b408e4021800e 0x369c2188ca2809b 0xddc3798ba109c6))) (q (q (w 0xd0c7618f13024e 0xec6a08007009a 0xe9c1a484ad1ad6 0x2bfc44d404d8042) (w 0x1ebc4458899059e 0x350400d804d00ee 0xe9c1a48d6b0076 0x10c404b40218042)) (q (w 0x3f347e5890d1fca 0x105c33b84ad009b 0x840048fa112e2 0xc1d383490076) (w 0x3c4c17e8e308013 0x41b2010c9770686 0x1a9c020407d893a 0x39410c81590dce)))) (q (q (q (w 0x422c275852506a2 0x1bfc35884170182 0x16b403e800713ae 0x96c70f8259097e) (w 0xbf45818a2d1c2e 0x1c20b81270096 0x261c6d240418cee 0x1f243e285ab13ae)) (q (w 0x8402087b90f9a 0x422c1464021800e 0x143403980370bfe 0xde00385e1049a) (w 0xbec77082110871 0x1c1a18a2d05e6 0x8401b8f13024e 0x6c25683490076))) (q (q (w 0xe9c0018d410012 0x1f8421880688043 0x19c0f781270fd6 0x1ee405c87c48083) (w 0x4f407b84eb0082 0xc092832d2116 0x1c03381d70036 0x24e42d5801e8083)) (q (w 0x25dc76186671206 0x3c4c00fc06700c2 0x1066a080090082 0x18433383052079) (w 0x3c4c00180090036 0xd242568041006e 0xe9c00480030042 0x368c1a48dea8013))))) (q (q (q (q (w 0x22643d78077000e 0x359457f8c448043 0x22240108895158e 0x1dc44c84ad1122) (w 0x105c1d38d410012 0xcb402740098036 0x75c004801b0006 0xec0268fa08007)) (q (w 0x12b400486770692 0x244b883a7082e 0x230a001c1630006 0x20043d988c504fa) (w 0xddc2948aa28013 0x1cf427080230aca 0x1c0c5128a371342 0x6e01d86fd0dfe))) (q (q (w 0x233c465810111a5 0x316a010c7b310fe 0x130454080e304aa 0x36c40987c509c2) (w 0xddc70f825d1eca 0x1ac4037802306ea 0x26ac5128a371342 0x275c37e86ff1312)) (q (w 0x35040108b1f05fa 0xd0401a40238076 0x1f244ba9085012e 0x840118817112a) (w 0x1c1a4803b074e 0x12b433b841702c6 0x387c74840238006 0x30b45b982f31132)))) (q (q (q (w 0xa0440d40418bc2 0xc82025c5e1101a 0x35ac004804b0082 0x266a0803b0bc2) (w 0x9bc60585550451 0x1434004813f0ad2 0x8c2f08349088e 0xc0b18007095a)) (q (w 0x3f9404b8fca8013 0x2bf42168fa1082e 0xec01184ad074e 0xc0b180090692) (w 0xe402e40098cee 0x8e65580098012 0x268439384f90531 0x1af401f8e1f05ea))) (q (q (w 0x305465d830b1502 0x2b4c07781b08073 0x1d44245842d09ca 0x204049808d0e5a) (w 0xd0c01c812f20a6 0x105c0b18f131d86 0x242e38c47000e 0xd2458f803b095a)) (q (w 0xc0b183a71a82 0x27745bd40418046 0xe427c83350102 0x1c76885070002) (w 0x2c7c0208f0d02c6 0x350400483490076 0x58c1d384ad0046 0x60048cbd0006)))))) (q (q (q (q (q (w 0x8c00080090021 0x92000c009197a 0xe9c0b180070042 0xda45a84009895a) (w 0x1fc379861b0e7a 0xdc01d88c5021a 0x446180090692 0x9741d388d30f66)) (q (w 0x58c43f84ad1196 0x2665582ef000e 0x2dc10386ed03f1 0x275c4bf896312ea) (w 0x3504093801b20c2 0x3446b580010012 0xec00383a7095a 0x1f12008c1630692))) (q (q (w 0x443e687c916ae 0x350425680071ad6 0xd240048163074e 0x387c63e89748023) (w 0x96c38382c88037 0x16b407284c318b6 0x14945818a2d01b6 0x13e409382fd097e)) (q (w 0x28b4015897e8047 0xb942708023210a 0x49c00d84f9012e 0xe9c6a08001000e) (w 0xc2408163095a 0x44a00dc009082e 0x51c1a9861f08e6 0x16ac25784f709de)))) (q (q (q (w 0xbf412e86a116ae 0x1f043e687c90f8a 0xd2401d80110036 0xe9c6a084ad000e) (w 0x19dc004841702c6 0x1e8c17d8a2c8023 0x17840938b731c3e 0xa043df401b8076)) (q (w 0xec6b5801b0f9a 0xd2407080370bc2 0xe9c6a08001000e 0xc0048163095a) (w 0x2d5c171401b8022 0x224444c83491bd6 0xe9c6a080070036 0x6e0048163095a))) (q (q (w 0xdd451284251f95 0xd240b1803b024e 0x35047f280bb066a 0x6c0048163074e) (w 0x58c7d040118022 0x3ea008c01b0022 0xbec5d08ee1029e 0x49c1038a2d0de6)) (q (w 0x3b0c78983431db6 0x400383490076 0xc0b184ad074e 0x58c62380110012) (w 0x12b401040098022 0xcb4013813f0212 0x40018163000e 0x32ac004806703ae))))) (q (q (q (q (w 0x640c480268023 0x15b405581d28037 0x15bc81180a701ba 0x6c00881d7065a) (w 0x600180010012 0x426476d40038136 0x1c08f8343194a 0x42f983a70006)) (q (w 0x19246d24009895a 0xc2c396875109c6 0x25412e8431025e 0x243dc87cd0f8a) (w 0x2c7c01d8417000e 0x12b400085f30692 0x65440d4009874e 0x243d48df71026))) (q (q (w 0xd2401d84ad000e 0x261d380010be6 0x1ebc4488deb1959 0x243fe8d8f110a) (w 0x12b41a4803b074e 0x2600085f3000e 0x13e439683470615 0x3c4c1a1812f0736)) (q (w 0x105c0038ec31db6 0xe9c1a4803b00ca 0x17cc00484ad0006 0x311c0018cbd0002) (w 0xe00085f30006 0x150464f8075040d 0xec7618edb1e26 0x1c25683490066)))) (q (q (q (w 0x4001811b0be6 0xcc2264009874e 0x84c08d83a70692 0xc00480118002) (w 0xd240198c468007 0xe00085f30006 0xbcc14d83890365 0x75c202828b0806)) (q (w 0x1dc12e8349163e 0x1c00085f30006 0x75c256829f1d86 0x400183490066) (w 0xe6c00f4009874e 0x6e03b8f131db6 0x48c05f84a5018d 0x1c0688d7f0036))) (q (q (w 0x46c1a4803300ce 0x42f980030012 0x2200dc3a7095a 0x6e000801b005e) (w 0xcc00d8d7f193d 0xc004811b0692 0x600480110002 0x258c60a899b15a5)) (q (w 0xe40b833d06d6 0x15dc15e838b1735 0xfc7758e351462 0x254c0018133182a) (w 0xcf4425890f210a 0x1c20b8817119e 0x1bf41c5805e8007 0x462798b568013)))))))) (q (q (q (q (q (q (w 0x203440988171036 0xada00dc8010602 0x13cc76e856504a6 0x8602b8bb2803f) (w 0x105c0038989144a 0x1a8c01040238266 0x1c36e86e10d3e 0x17a010c133082e)) (q (w 0x8c37e802100de 0x3dcc54480a90716 0x25dc09782fd0ec2 0x105c64f83431d86) (w 0x3c22013c133000e 0x1cb43a08caf0a52 0xec09984f3025e 0x234c46588c30692))) (q (q (w 0x1c20b887f118a 0x244a015c3a7095a 0xdda017ce1f1c6a 0x1bf404a8a251c2e) (w 0xbc1ca89d71502 0x84004402f85fa 0x25245448f730046 0x25644b388531c3e)) (q (w 0x26099800705fa 0x24c4010c52b1e11 0x8c39e8bb31282 0x2a0437e87031312) (w 0x4cc004839513ae 0x12b42e383490076 0x1c01582fd074e 0x2a0402d89fc8013)))) (q (q (q (w 0xeb201bc2fd01ce 0x295c0d88039858a 0x14ac0be8241085a 0xe7c0dd80a30916) (w 0x290c5ab82d30742 0x24c04683490076 0x171c20b80370102 0x208c00382fd0cee)) (q (w 0xde44c888b111a 0x1dcc784853704a1 0x10b401c403f8e82 0x95424581b10482) (w 0x39c7178081011a 0x128c24f803f0e0a 0x4c45ab83a1073e 0xd2401d8a430256))) (q (q (w 0x22642d5887b006e 0x223444588891122 0xac17e80091046 0x12b400385c7082e) (w 0x92004c677074e 0x12b41d380090036 0x8c06f4009800e 0xec10f830b0a56)) (q (w 0x25141998963210a 0x22544ba85e5126a 0x1c20b88170692 0xd24013803a8037) (w 0x2465e8c471956 0x171c1d384ad0036 0x4cc0fa400982c6 0x22644b389391226))))) (q (q (q (q (w 0xe9c1a4803b000e 0xa04482401b895a 0x1784099839500e2 0x3894296822a8047) (w 0x3afc073871f0e5a 0x208c1d383490076 0x2214448888b111a 0x8c44480071b1e)) (q (w 0x1c1a4803b0036 0x204064401b895a 0x387c099817b1512 0x322a011c5e11132) (w 0x1bf45128e270502 0x9e2f0839503f6 0xe7c7d582bb0549 0x2dcc36c8a570742))) (q (q (w 0x19dc0cf86890a6a 0x223441183a70bc2 0xe60239020806f 0x12b42f080370332) (w 0xe9c1a48a431116 0xec011802702f6 0x1c015801b0692 0x241d384ad0bc2)) (q (w 0xc0402580248037 0x241d3801b1002 0x1d04010893a8013 0xe540979053003e) (w 0x311c20b80070266 0x327c1a18edb1d86 0xd2401d8cab000e 0x32f41d38009095a)))) (q (q (q (w 0x17fa004c1630012 0x1c2f0824d02ea 0xa00dc001033a 0xe0998007005e) (w 0x25fa00dc0730035 0x1b7c16e82f3185a 0x21c3ed8c590d7e 0x1c0ce878b02de)) (q (w 0x230c12e8cab0002 0x12b4003887f1196 0x6c001401f8012 0x12b42e383490076) (w 0xe00f83a70012 0x3b6c65280950069 0xc1a4803b0686 0x7c1d384ad000e))) (q (q (w 0x175c0298b768007 0x1b542f082150d12 0xa6c1a58695112a 0xf9c7678a990606) (w 0x6747a3808f0f0e 0x226c54786df0dfa 0x316433386bf1312 0x22446c788850fae)) (q (w 0x22344448899013e 0x400380031046 0xe9c00484ad0b8e 0xe5470f4003803e) (w 0x1dfa00dca811512 0x1e54836814900d6 0x21c17d801a8043 0x4cc0b781970042)))))) (q (q (q (q (w 0x400383490076 0x7c00484ad074e 0x15402140038006 0x408412f82150892) (w 0x225416e86a90daa 0x1abc36f82410d2a 0xf9c1f183a10696 0x57c4f887610d7e)) (q (w 0xbec14387c30526 0x19dc0ce878716a6 0x208c2e3800102aa 0x1c4488899111a) (w 0x311c04f87d702ee 0x12b400f80031112 0x852001c009074e 0x1b9c36b8219047e))) (q (q (w 0x20c07480050446 0xb744e88377010a 0x12bc37e89ab144a 0xe9c180881b1532) (w 0x40ce878105f6 0x20043fb80090b8e 0x105c6bd881304ba 0x32f400380030ffa)) (q (w 0x702001c1630006 0x1d4419289cd02fa 0x1d1c2bb8597070e 0x161c783991cae) (w 0x52c12884c1195d 0x127c36e89a10e4e 0x1417b82dd0946 0x9742d58ac9082e)))) (q (q (q (w 0x1609984f3000e 0x12d42cb8a71195d 0x9043a382550aee 0xe3c1cc84171cae) (w 0x4cc003825d1592 0x1d6451b80628013 0x1444e8401b8266 0x6c6a582c108e6)) (q (w 0x24c046800905ee 0x13cc09985ab000a 0x3c3444005800e 0x1482440098bc2) (w 0x231c46284ad008a 0x19dc03385c71056 0x2406583a7054e 0x11cc13c40058006))) (q (w 0x1bc42778a8f1a9a 0xddc56483bf085e 0x11464589930662 0x7ac1ca893d095a) (w 0x279c0608133000a 0xe9c153806700ee 0x1c00180090196 0xb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589400),(1,1058452577946157088),(2,626468692535319927477891219487),(3,1589294),(4,9335137998014879350817),(5,98967590600839),(8,2454451367624149532515650976997408),(10,193128923104871765245213884422),(12,8265073695708532654113),(14,72542633447265416302870592),(20,1008911880251334689),(22,623996741465653887476272128048),(24,15704653840),(25,16980295873),(28,626472622171612148355905093788),(29,14362787926),(30,1053929734382108806),(36,139101174177937),(51,704545),(54,9150639002938903887898),(59,12214255649),(60,106114348982425),(61,111611974221965),(68,8265006123571911639073),(69,138549002461318),(72,8301908637060728823841),(76,7896026206101379883147),(77,2072769),(78,1058470167984726155),(86,113810192195723),(88,8301904115864350949392),(89,62265583384414002365939759),(90,58638805925570114976096390),(93,1917106),(97,932351236409335943),(98,1085491218207809689),(101,8855446067260836151329),(102,94018043199622),(103,86444911122660613635170318),(105,2609500285227928575178420257347138530664775709),(106,12953321626),(107,9297861653864643043361),(108,702640712747327521),(120,2007267),(127,136904298733721),(133,98968060395688),(141,12953313437),(142,1139543212648317134),(144,105563720744993),(151,1072090532207275337998464704534),(155,76171477306276167078379676),(163,299616552525263421529146122272),(164,9150449851753615007760),(166,1917121),(173,279794095989347741577211330592),(174,810742502202261660),(177,183),(180,138554572406863),(183,123708078530713),(185,12987503189936136970272),(196,10671595675),(197,10537361555),(198,10537361547),(200,10671579275),(205,1139534413803282585),(206,1139534413803233425),(226,106664641511558),(228,1013422079365095577),(236,1458346),(238,1859763),(248,131952066846832),(249,1458330),(251,1080951332146298992),(278,716156463123382358),(284,873792345753075846),(285,87971601784979),(286,124804368777350),(289,873791246241448070),(290,873793445264703622),(291,873797843311214726),(305,1824019978203594769),(306,123705729687699),(310,15771869323),(311,1117025214578606280),(313,1008893738108371040),(314,106662963789958),(324,1482906),(339,9150593972440189042721),(353,873782999904239750),(355,76170591641843556288233520),(360,87421443268753),(372,1917123),(375,1916992),(384,9150449851754554531870),(387,129204562944139),(403,1008892088102395920),(406,106663366615197),(407,113810125070481),(412,11611119755),(417,1135033562148757543),(418,128658295873575),(420,215),(447,1008911880117420065),(467,249),(471,113812742332561),(500,106114214764697),(523,115),(564,129206509101195),(568,968387730009694353),(598,231),(612,14905527722240192970804),(642,54103894832584708849975328),(672,138553498763357),(677,7140032177226189398194071995605024),(708,124806650757288),(716,31435871654537908059422734),(754,9150666047630171045977),(761,1581239),(766,1008893188419747873),(850,3547439),(864,9150593972441799458873),(905,1035908187906162790),(926,3514721),(927,1080944184179867760),(939,1116972981198831736),(955,1013423729370775712),(1039,11437373169657520209951),(1042,819735405792378934),(1056,1008886590141939808),(1158,15705161806),(1208,2064618),(1211,16913399920),(1215,1080969473349263407),(1223,132504104575136),(1225,9150621011627119288416),(1246,36573843430029008950460454),(1247,1080990364070625377),(1254,3547423),(1256,11142297321521979711530),(1264,932333094467477639),(1267,1008911880251637793),(1286,106692167985821077882535953),(1291,1134987379708313724),(1297,11843165506083527901201),(1298,3383607),(1338,1035945575462789254),(1360,1695939),(1380,36573843362457421347078166),(1393,96718529974000387191210001),(1399,1139544862318485724),(1443,1013397337668722827),(1451,299615645461891771489036132384),(1475,927841588460920886),(1507,15201256648396795215928),(1520,2454411750218014255928607238258705),(1532,106114214731921),(1542,123160135016604),(1566,1058470171071824010),(1567,106115020095641),(1568,106114483224721),(1571,16912924726),(1580,10551947455322220896270),(1589,131956429406352),(1603,76171182131329593450250374),(1605,8486511180284925698087),(1614,927828394320977935),(1615,16913268832),(1616,138554573062223),(1618,16913121358),(1619,138553499172977),(1621,16913006656),(1625,106115020071065),(1630,16912728094),(1648,1080987068757311552),(1652,1008919579114733632),(1660,87421443252359),(1708,15704768542),(1710,5801279225698446291890249360736270),(1725,127004197142558),(1743,1135030265225281660),(1766,2398328957001978265617),(1821,136904298455193),(1868,139103321694361),(1871,123708011618457),(1889,16913317990),(1901,16913465464),(1904,16912613392),(1924,12987052816778924843040),(1930,138552290705505),(1937,1917111),(1947,15704752156),(1949,15705309280),(1985,98967590600829),(1993,7416311777693990502540),(1998,113643491624268673533354039),(2000,15704965174),(2007,7600716159789227188321),(2021,16644915320),(2025,138548129701985),(2046,8634085138376321482785),(2048,1135006073687965787),(2052,132504104444049),(2081,123709487841433),(2113,1134986277444395039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577069 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xb744e880590029 0x4d409684310d4a 0x3e7456489bd0ee6 0xbf4279825d0b56) (w 0x35ec40688130602 0x32c00287f71002 0x1c1d382a70012 0x1dc4f380c1082e)) (q (w 0x32ac002c00300ce 0x7ac0028c9e8013 0x1465e80030012 0x140b78000800b) (w 0xe001812102c6 0x5cc5e3400585de 0x13cc3798a250e7a 0xe5401d8335103e))) (q (q (w 0x3f2c1a480bb1e76 0x3e841d38003000a 0x356400189710006 0xc79140098006) (w 0xa47fe40098012 0x1e52004c0090006 0xe5409981771b9a 0x1b47d08f370076)) (q (w 0x1c00283491f96 0xe9c000819d0006 0x3a6400040058012 0xc4b88009000a) (w 0x404880031ab2 0xe0018f230012 0x33e40fb80990e7d 0x2784044400583e2)))) (q (q (q (w 0x3eba004c1d70032 0x41688cf90132 0x8e411e8c3c801f 0x3c42040158322) (w 0x1400a800f8132 0x467c82d10692 0x80419640198006 0x64635401b8002)) (q (w 0xe542798ac88033 0x1408c825d0b56 0x20943ab801d045a 0x74405682730e26) (w 0xb44053847103a6 0x4003820919f2 0x4200ec4ad0006 0x26fc25487a30292))) (q (q (w 0xd4c13184c88023 0x51c5ab815b098a 0x264c3cb89411916 0x24f444589490d82) (w 0xec33b84170022 0xe9c00e8ce10692 0x7e00c84ad000e 0x25d43f7853d17c1)) (q (w 0x22544a285e50f3e 0x33841a4801f126a 0xe9c0038019003a 0xf200cc0030036) (w 0x33e416880b50322 0x7e00180010412 0x3f2c1a285051f41 0x25fc67080218176))))) (q (q (q (q (w 0x1c1d38019003e 0xd240024019895a 0x2b464340058002 0x967e98c9e8047) (w 0xc00e8ca70009 0x278413a401d8032 0x9e00081890402 0x32ac64f801112ed)) (q (w 0xe9c00e83490076 0x4600c84ad000e 0x2240008cf9001d 0x241a48cf9000a) (w 0x400881d70476 0x440048c6b0006 0xb0a002c0030002 0x33e41a480150132))) (q (q (w 0x7c004c00105a2 0x1ec7c9400f8006 0x2b42448a75048a 0x29c238832f075e) (w 0x82467c82d1001e 0x3e25680030002 0x3c45778c0d04dd 0xe9c00d85e1023a)) (q (w 0x288c57140118006 0xbec76d8ca50686 0xbec333802c8033 0x3b8200ecce91dc2) (w 0x77418340198032 0x62410080b3013a 0xd2401d8d9f003a 0xc00083a70022)))) (q (q (q (w 0x12b4003800f000a 0xbec19380d28023 0x3e840108f3b1e6e 0x6c0088fcb121a) (w 0xd2401d8ce90006 0x1c256800f074e 0x6c2f080388023 0xc00284ad074e)) (q (w 0x8417d8030800b 0x1c1d3800505de 0x32ac002c00f095a 0x3c24506889a8037) (w 0x9c16385410cce 0x3b6c64f82fb09e6 0xe9c00780071dc2 0xd24234803b0036))) (q (q (w 0x25c40018011000a 0x75c1964005800a 0xc007800506fe 0x4001819b000b) (w 0x1471d8000801f 0x6462340118006 0x12b400880091956 0x25c40078003000e)) (q (w 0x8e40ec4011801e 0x664f080ad038a 0x1410682650022 0xb0a008c0010006) (w 0x33e44b88015168e 0x36200ac00104ca 0x5465580d70cce 0x40b78011001e)))))) (q (q (q (q (q (w 0x83400c8003000a 0xc000800504ca 0x1604d800382c6 0x152c3a089cd1ab9) (w 0x310461f815c801f 0x4001822117f2 0x32940028ca08023 0x40240084015800a)) (q (w 0x6e00180150033 0xfa413685891879 0x85c4c78cb300f2 0x2e1a00ec0030002) (w 0x6c64e8c9f001e 0xd2401d8007074e 0x5400e80030be6 0x5400e85fd000a))) (q (q (w 0x64001400f8036 0x140078970802b 0x17cc0048970801f 0x260078003000a) (w 0x240028f15193d 0xc61f80008013 0x8845fc8c410016 0x7ca007c0010006)) (q (w 0x63419c82890216 0x7640c582388033 0x6400781c503e6 0x4001801117f2) (w 0x1f5c099812e801f 0x105c00387d10fd6 0x92008c0030be6 0x140078977000a)))) (q (q (q (w 0x32f48418c9e8033 0x4462c80ce8037 0x15047848741139a 0x17cc1a4803b095a) (w 0xc1d38edb193e 0x5477080870036 0x1c0028cbd0032 0xfa4005808a8023)) (q (w 0x85c4c780d51966 0x6400280010022 0x3e0c50b400b8006 0x2b41228243048e) (w 0x2c10580c30476 0xc00080050012 0x3144c7815c800b 0x1474f822502de))) (q (q (w 0x722004c0010006 0x12742168ca50eee 0x3b6c17f85ab0b32 0x3b0c1a1808712ee) (w 0x1c2568cbd1dc2 0x89400790430066 0x400480ff0be6 0x2c2003c003000a)) (q (w 0x1245fc8c412002 0x3a7c11281550182 0x260008003000a 0x24821803302d1) (w 0xc0008005044a 0x329406180228013 0x53400382650012 0x1411290430066))))) (q (q (w 0xcc09b80030002 0x894256904301fe 0x1c08d8001000a 0xe20c80018006) (w 0x2002c00d0001 0x5c00040078026 0x160038005019a 0xc0008c3d05d1)) (w 0x2001c005000e 0x31542 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,Z804,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u18 Z972 18),Z1958,Z3220⟩,⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,Z2241,Z3617⟩,⟨Z633,Z1381,(R u34 (R u18 Z2551 18) 34),Z3897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,Z820,(R u98 Z1732 98),Z2992⟩,⟨⟨Z332,Z4052,Z332,Z332⟩,Z1039,(R u40 Z2027 40),Z3335⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1225,Z2269,Z3691⟩,⟨Z702,Z1412,(R u123 Z2634 123),Z3915⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4000,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1791,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3465⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,Z1268,Z2339,Z3764⟩,⟨(R (R Z750 u31 31) u47 47),Z1442,Z2696,Z3932⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4020,(R u65 Z225 65),(R u65 Z225 65)⟩,Z938,Z1852,(R Z3123 u128 128)⟩,⟨⟨Z406,(R Z4084 u109 109),Z406,Z406⟩,Z1156,(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨⟨Z605,Z4153,Z605,Z605⟩,(R u82 Z1322 82),(R u40 Z2446 40),Z3832⟩,⟨Z782,Z1504,Z2781,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,Z1659,(R u61 Z2919 61)⟩,⟨⟨Z309,(R Z4040 u109 109),Z309,Z309⟩,(R u82 Z997 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1210,Z2253,Z3632⟩,⟨Z647,Z1394,(R u98 (R u82 Z2577 82) 98),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,Z824,(R u98 Z1740 98),Z3004⟩,⟨⟨Z336,Z4056,Z336,Z336⟩,Z1057,(R u40 Z2031 40),Z3357⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,Z1229,(R u61 Z2282 61),Z3721⟩,⟨Z715,Z1423,Z2647,Z3919⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,(R u82 Z906 82),Z1799,Z3091⟩,⟨⟨Z382,Z4072,Z382,Z382⟩,(R u82 Z1108 82),(R u34 Z2135 34),Z3491⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,Z1285,Z2344,Z3784⟩,⟨Z761,Z1447,(R u61 Z2705 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,Z949,Z1894,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1176 u95 95),(R Z2218 u111 111),Z3560⟩,⟨⟨Z614,Z4157,Z614,Z614⟩,(R u82 Z1334 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3858⟩,⟨Z786,Z1515,Z2788,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,Z812,(R u34 (R u1 Z1669 1) 34),Z2947⟩,⟨⟨Z316,Z4044,Z316,Z316⟩,(R u82 Z1007 82),(R u40 Z2014 40),Z3319⟩,⟨⟨Z498,Z4111,Z498,Z498⟩,Z1214,Z2258,Z3642⟩,⟨Z658,Z1399,Z2594,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),Z1763,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z343,Z4060,Z343,Z343⟩,Z1065,Z2067,Z3434⟩,⟨⟨Z530,(R Z4127 u109 109),Z530,Z530⟩,Z1233,(R u61 Z2296 61),Z3735⟩,⟨(R Z721 u94 94),Z1428,Z2678,Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4012,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z912 82),(R u40 (R u34 Z1811 34) 40),(R Z3095 u59 59)⟩,⟨⟨Z391,Z4076,Z391,Z391⟩,(R u82 Z1121 82),(R u98 Z2154 98),Z3500⟩,⟨⟨Z562,Z4144,Z562,Z562⟩,(R u18 Z1296 18),Z2369,Z3792⟩,⟨(R (R Z774 u95 95) u111 111),(R u61 Z1466 61),Z2745,Z3940⟩⟩,⟨⟨⟨Z244,Z4028,Z244,Z244⟩,Z962,(R u40 (R u34 Z1916 34) 40),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1181 u95 95) u119 119),Z2228,Z3577⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,Z1355,(R (R Z2487 u104 104) u128 128),Z3863⟩,⟨Z790,Z1606,Z2802,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3978,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z816,(R u98 (R u65 Z1695 65) 98),(R Z2963 u125 125)⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,Z1021,(R u40 Z2019 40),Z3325⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1218,Z2265,Z3683⟩,⟨Z671,Z1403,(R (R Z2619 u55 55) u59 59),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z862 65) 82),Z1778,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z347,Z4064,Z347,Z347⟩,Z1075,Z2100,Z3460⟩,⟨⟨Z541,(R Z4131 u109 109),Z541,Z541⟩,Z1247,Z2331,Z3760⟩,⟨(R Z746 u47 47),Z1437,Z2690,Z3928⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,Z922,(R u98 Z1829 98),(R u123 Z3101 123)⟩,⟨⟨(R Z402 u104 104),Z4080,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3524⟩,⟨⟨Z590,Z4149,Z590,Z590⟩,(R u18 Z1305 18),Z2375,Z3826⟩,⟨Z778,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2751 u125 125),Z3945⟩⟩,⟨⟨⟨Z288,Z4032,Z288,Z288⟩,Z967,(R u98 Z1938 98),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,Z2233,Z3602⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,(R (R Z1367 u31 31) u59 59),Z2525,Z3875⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),Z2898,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3967,(R u1 Z12 1),(R u1 Z12 1)⟩,Z805,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2912⟩,⟨⟨Z303,Z4037,Z303,Z303⟩,(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z460,(R Z4104 u109 109),Z460,Z460⟩,Z1199,Z2242,Z3618⟩,⟨Z634,(R u123 Z1382 123),(R u34 (R u18 Z2557 18) 34),Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,(R u98 Z1735 98),Z2997⟩,⟨⟨Z333,Z4053,Z333,Z333⟩,Z1048,(R u40 Z2028 40),Z3337⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,Z1226,Z2270,Z3706⟩,⟨Z704,Z1413,(R u123 Z2635 123),Z3916⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4005,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z901 82),Z1794,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z374,(R Z4069 u109 109),Z374,Z374⟩,(R u18 Z1087 18),(R u34 Z2126 34),Z3467⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,Z1273,Z2341,Z3765⟩,⟨Z751,Z1443,Z2697,Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4021,(R u65 Z227 65),(R u65 Z227 65)⟩,Z940,Z1854,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1158,(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨⟨Z606,Z4154,Z606,Z606⟩,(R u82 Z1323 82),(R u40 Z2450 40),Z3848⟩,⟨Z783,Z1512,Z2782,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3971 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z809,(R u34 (R u1 Z1663 1) 34),(R u61 Z2931 61)⟩,⟨⟨Z310,Z4041,Z310,Z310⟩,(R u82 Z998 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,Z1211,Z2254,Z3635⟩,⟨Z650,Z1395,(R u98 (R u82 Z2583 82) 98),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,Z825,(R u98 (R Z1745 u66 66) 98),Z3010⟩,⟨⟨Z340,Z4057,Z340,Z340⟩,Z1058,(R u40 Z2033 40),Z3384⟩,⟨⟨Z525,(R Z4124 u109 109),Z525,Z525⟩,Z1230,(R u61 Z2286 61),Z3722⟩,⟨(R Z718 u94 94),Z1425,Z2652,Z3921⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,(R u82 Z907 82),(R u40 (R u34 Z1800 34) 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z384,Z4073,Z384,Z384⟩,(R u82 Z1109 82),(R u34 Z2137 34),Z3493⟩,⟨⟨Z555,Z4140,Z555,Z555⟩,Z1288,Z2345,Z3787⟩,⟨(R Z771 u95 95),(R u61 Z1454 61),Z2732,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4025,(R u65 Z237 65),(R u65 Z237 65)⟩,Z950,(R Z1900 u109 109),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1177 u95 95) u119 119),Z2223,Z3561⟩,⟨⟨Z615,Z4158,Z615,Z615⟩,(R Z1337 u94 94),(R (R Z2484 u111 111) u128 128),Z3860⟩,⟨Z787,Z1516,Z2793,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3975,(R u65 Z30 65),(R u65 Z30 65)⟩,Z813,(R u98 (R u65 Z1689 65) 98),(R u123 Z2952 123)⟩,⟨⟨Z317,Z4045,Z317,Z317⟩,(R u82 Z1008 82),(R u40 Z2015 40),Z3321⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,Z1215,Z2259,Z3649⟩,⟨(R Z666 u109 109),Z1400,Z2604,Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3993,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z838 1) 18),Z1768,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z344,Z4061,Z344,Z344⟩,Z1069,Z2076,Z3437⟩,⟨⟨Z531,(R Z4128 u109 109),Z531,Z531⟩,Z1234,(R Z2298 u47 47),Z3741⟩,⟨(R Z723 u94 94),Z1432,Z2679,Z3925⟩⟩,⟨⟨⟨Z194,Z4013,Z194,Z194⟩,(R u82 Z914 82),(R u34 Z1813 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z396,Z4077,Z396,Z396⟩,(R Z1126 u94 94),(R u98 Z2157 98),Z3506⟩,⟨⟨Z564,Z4145,Z564,Z564⟩,(R u18 Z1297 18),Z2370,Z3794⟩,⟨(R (R Z775 u95 95) u111 111),(R u61 Z1467 61),(R (R Z2747 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨Z249,Z4029,Z249,Z249⟩,Z964,(R u40 (R u34 Z1917 34) 40),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2229,Z3578⟩,⟨⟨Z620,Z4162,Z620,Z620⟩,(R (R Z1363 u31 31) u59 59),Z2488,Z3864⟩,⟨Z791,Z1617,Z2805,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3979,(R u1 Z89 1),(R u1 Z89 1)⟩,Z817,(R u34 (R Z1729 u2 2) 34),Z2965⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,Z1023,(R u40 Z2020 40),Z3327⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,Z1222,Z2266,Z3684⟩,⟨Z681,Z1404,(R (R Z2620 u55 55) u59 59),Z3912⟩⟩,⟨⟨⟨Z139,(R Z3997 u109 109),Z139,Z139⟩,(R u82 (R u65 Z864 65) 82),Z1779,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z348,Z4065,Z348,Z348⟩,Z1076,(R Z2112 u109 109),Z3462⟩,⟨⟨Z542,(R Z4132 u109 109),Z542,Z542⟩,Z1260,Z2332,Z3761⟩,⟨(R (R Z747 u31 31) u47 47),Z1438,Z2691,Z3929⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4017,(R u1 Z211 1),(R u1 Z211 1)⟩,Z934,(R u98 Z1839 98),Z3111⟩,⟨⟨(R Z403 u104 104),Z4081,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3536⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,(R u18 Z1306 18),(R Z2377 u109 109),Z3828⟩,⟨Z779,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4033,(R Z295 u66 66),(R Z295 u66 66)⟩,Z969,(R u98 Z1948 98),(R u61 Z3184 61)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,Z2235,Z3613⟩,⟨⟨Z630,Z4166,Z630,Z630⟩,Z1369,Z2537,Z3881⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3968,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z806,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u61 Z2917 61)⟩,⟨⟨Z306,Z4038,Z306,Z306⟩,(R u18 Z982 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z471,Z4105,Z471,Z471⟩,Z1200,Z2250,Z3619⟩,⟨Z645,(R u123 Z1383 123),(R u34 (R u18 Z2560 18) 34),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,Z822,(R u98 Z1736 98),Z2998⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,Z1051,(R u40 Z2029 40),Z3339⟩,⟨⟨Z521,Z4121,Z521,Z521⟩,Z1227,Z2271,Z3716⟩,⟨Z706,Z1414,(R u123 Z2640 123),Z3917⟩⟩,⟨⟨⟨Z172,Z4006,Z172,Z172⟩,(R u82 Z902 82),Z1795,(R u123 Z3068 123)⟩,⟨⟨Z380,Z4070,Z380,Z380⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3488⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,Z1274,Z2342,Z3773⟩,⟨Z752,Z1444,Z2699,Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4022,(R u65 Z231 65),(R u65 Z231 65)⟩,Z941,Z1877,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1161,(R (R Z2196 u47 47) u59 59),Z3553⟩,⟨⟨Z612,Z4155,Z612,Z612⟩,(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z784,Z1513,Z2783,(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,Z810,(R u34 (R u1 Z1666 1) 34),(R u123 Z2940 123)⟩,⟨⟨Z314,Z4042,Z314,Z314⟩,(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨⟨Z491,Z4109,Z491,Z491⟩,Z1212,Z2256,Z3639⟩,⟨Z652,Z1397,(R u98 (R u82 Z2586 82) 98),Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,Z829,Z1746,Z3013⟩,⟨⟨Z341,Z4058,Z341,Z341⟩,Z1063,Z2064,Z3385⟩,⟨⟨Z528,(R Z4125 u109 109),Z528,Z528⟩,Z1231,(R u61 Z2293 61),Z3724⟩,⟨Z719,Z1426,Z2664,Z3922⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,(R u82 Z909 82),(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z385,Z4074,Z385,Z385⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3495⟩,⟨⟨Z556,Z4141,Z556,Z556⟩,(R u18 Z1290 18),Z2367,Z3789⟩,⟨(R Z772 u111 111),(R u61 Z1457 61),Z2733,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4026,(R u65 Z238 65),(R u65 Z238 65)⟩,Z951,Z1901,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4093,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),Z2224,Z3572⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,Z1341,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3861⟩,⟨Z788,Z1522,Z2794,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,Z814,(R u98 (R u65 Z1692 65) 98),(R u123 Z2953 123)⟩,⟨⟨Z320,Z4046,Z320,Z320⟩,(R u82 Z1009 82),(R u40 Z2016 40),Z3323⟩,⟨⟨(R Z509 u66 66),Z4113,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1216,Z2261,Z3670⟩,⟨(R Z669 u109 109),Z1401,(R (R Z2615 u55 55) u59 59),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z840 1) 18),Z1769,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z345,Z4062,Z345,Z345⟩,Z1070,Z2077,Z3439⟩,⟨⟨Z532,(R Z4129 u109 109),Z532,Z532⟩,Z1235,Z2329,Z3756⟩,⟨Z724,Z1433,Z2680,Z3926⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4014,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u123 Z3099 123)⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,Z1129,(R u98 Z2160 98),Z3517⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,(R u18 Z1299 18),Z2371,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),Z1490,(R (R Z2748 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,Z965,(R u98 Z1936 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1184,Z2230,Z3579⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),Z2499,Z3866⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),Z2859,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3980,(R u1 Z92 1),(R u1 Z92 1)⟩,Z818,(R u98 Z1730 98),Z2977⟩,⟨⟨Z330,Z4050,Z330,Z330⟩,Z1027,(R u40 Z2021 40),Z3328⟩,⟨⟨Z515,Z4117,Z515,Z515⟩,Z1223,Z2267,Z3686⟩,⟨Z695,Z1406,(R u123 Z2622 123),Z3913⟩⟩,⟨⟨⟨Z141,(R Z3998 u109 109),Z141,Z141⟩,(R u82 (R u65 Z866 65) 82),Z1789,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z349,Z4066,Z349,Z349⟩,(R u18 Z1077 18),(R Z2115 u109 109),Z3463⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,Z1262,Z2333,Z3762⟩,⟨(R (R Z748 u31 31) u47 47),Z1439,Z2692,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,Z935,(R u98 Z1840 98),Z3113⟩,⟨⟨(R Z404 u104 104),Z4082,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1154 u31 31) u55 55),Z2174,Z3539⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,(R u18 Z1308 18),(R Z2380 u109 109),Z3829⟩,⟨Z780,(R (R Z1499 u95 95) u125 125),Z2753,Z3947⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,Z970,(R u98 Z1949 98),(R u61 Z3187 61)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,Z2236,Z3614⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,(R u123 Z1371 123),Z2538,Z3895⟩,⟨Z796,Z1649,(R (R Z2907 u119 119) u128 128),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3969,(R u65 Z24 65),(R u65 Z24 65)⟩,Z807,(R (R Z1657 u95 95) u128 128),(R u61 Z2918 61)⟩,⟨⟨Z308,Z4039,Z308,Z308⟩,(R u18 Z983 18),(R (R Z2006 u104 104) u111 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,Z1202,Z2252,Z3620⟩,⟨Z646,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,Z823,(R u98 Z1739 98),Z3003⟩,⟨⟨Z335,(R Z4055 u109 109),Z335,Z335⟩,Z1053,(R u40 Z2030 40),Z3355⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,Z1228,Z2273,Z3719⟩,⟨Z712,Z1421,(R Z2643 u119 119),Z3918⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,(R u82 Z903 82),Z1796,Z3071⟩,⟨⟨Z381,Z4071,Z381,Z381⟩,(R u82 Z1103 82),(R u34 Z2134 34),Z3489⟩,⟨⟨Z550,Z4138,Z550,Z550⟩,Z1280,Z2343,Z3774⟩,⟨Z755,Z1445,Z2700,Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4023,(R u65 Z232 65),(R u65 Z232 65)⟩,Z948,Z1881,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1167,(R u123 Z2216 123),Z3559⟩,⟨⟨Z613,Z4156,Z613,Z613⟩,(R u82 Z1329 82),Z2474,Z3854⟩,⟨Z785,Z1514,Z2787,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3973,(R u65 Z28 65),(R u65 Z28 65)⟩,Z811,(R u34 (R u1 Z1668 1) 34),(R u123 Z2942 123)⟩,⟨⟨Z315,Z4043,Z315,Z315⟩,(R u82 Z1000 82),(R u40 Z2013 40),Z3318⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1213,Z2257,Z3641⟩,⟨Z656,Z1398,(R u98 (R u82 Z2587 82) 98),Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),Z1754,Z3015⟩,⟨⟨Z342,Z4059,Z342,Z342⟩,Z1064,Z2065,Z3395⟩,⟨⟨Z529,(R Z4126 u109 109),Z529,Z529⟩,Z1232,(R u61 Z2295 61),Z3733⟩,⟨(R Z720 u94 94),Z1427,Z2670,Z3923⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,(R u82 Z910 82),(R u40 (R u34 Z1810 34) 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z387,Z4075,Z387,Z387⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3496⟩,⟨⟨Z560,Z4143,Z560,Z560⟩,(R u18 Z1293 18),Z2368,Z3791⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1465 61),Z2736,Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4027,(R u65 Z239 65),(R u65 Z239 65)⟩,Z961,(R Z1903 u109 109),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4094,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1180 u95 95) u119 119),Z2226,Z3575⟩,⟨⟨Z617,Z4160,Z617,Z617⟩,Z1349,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3862⟩,⟨Z789,Z1525,Z2799,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3977,(R u65 Z32 65),(R u65 Z32 65)⟩,Z815,(R u98 (R u65 Z1694 65) 98),(R u123 Z2954 123)⟩,⟨⟨Z322,Z4047,Z322,Z322⟩,(R u82 Z1011 82),(R u40 Z2017 40),Z3324⟩,⟨⟨(R Z510 u66 66),(R Z4114 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1217,Z2262,Z3680⟩,⟨(R Z670 u109 109),Z1402,(R (R Z2616 u55 55) u59 59),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z859 65) 82),Z1777,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z346,Z4063,Z346,Z346⟩,Z1072,Z2089,Z3452⟩,⟨⟨Z539,(R Z4130 u109 109),Z539,Z539⟩,Z1239,Z2330,Z3758⟩,⟨Z735,Z1436,Z2683,Z3927⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4015,(R u1 Z205 1),(R u1 Z205 1)⟩,Z917,(R u98 Z1828 98),(R u123 Z3100 123)⟩,⟨⟨(R Z401 u104 104),Z4079,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1141,(R u98 Z2161 98),Z3521⟩,⟨⟨Z588,Z4148,Z588,Z588⟩,(R u18 Z1303 18),Z2374,Z3823⟩,⟨Z777,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨Z287,Z4031,Z287,Z287⟩,Z966,(R u98 Z1937 98),Z3177⟩,⟨⟨(R u65 Z440 65),Z4098,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1186,Z2231,Z3601⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),Z2513,Z3868⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z819,(R u98 Z1731 98),Z2990⟩,⟨⟨Z331,Z4051,Z331,Z331⟩,Z1038,(R u40 Z2025 40),Z3333⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1224,Z2268,Z3688⟩,⟨Z701,Z1407,Z2630,Z3914⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,(R u18 Z894 18),Z1790,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z352,Z4067,Z352,Z352⟩,(R u18 Z1081 18),Z2117,Z3464⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,Z1267,Z2338,Z3763⟩,⟨(R (R Z749 u31 31) u47 47),Z1440,Z2693,Z3931⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4019,(R u65 Z221 65),(R u65 Z221 65)⟩,Z936,(R Z1850 u104 104),Z3117⟩,⟨⟨(R Z405 u104 104),(R Z4083 u109 109),(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨⟨Z598,Z4152,Z598,Z598⟩,(R u82 Z1316 82),Z2435,Z3830⟩,⟨Z781,Z1503,Z2778,Z3948⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4035,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z3195⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,Z2240,Z3616⟩,⟨Z632,(R u123 Z1377 123),Z2539,Z3896⟩,⟨Z797,(R (R Z1653 u94 94) u95 95),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
