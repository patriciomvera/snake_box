import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2395609 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879653543) (lf 132506252353737) (lf 3293523)) (node (lf 43432789794827) (lf 106114751766673) (lf 68725987057749) (lf 12214255640)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 1080994217999302828) (lf 11677417518)) (node (lf 53328528793625) (lf 13490512009) (lf 3424531) (lf 16643981402))) (node (node (lf 4764917767) (lf 11745452171) (lf 1744981) (lf 3309929)) (node (lf 113811198697611) (lf 98968060313746) (lf 123709890961569) (lf 10469457948)) (node (lf 84628054252200188107210760) (lf 105565801316524) (lf 2007157) (lf 12214550582)) (node (lf 123705863954589) (lf 5436448843) (lf 3195173) (lf 16107143280))) (node (node (lf 1138699) (lf 1433647) (lf 14564253847) (lf 3342711)) (node (lf 114910844690577) (lf 9002857885867424759956) (lf 15637995687) (lf 113260301500446)) (node (lf 85772310036618) (lf 106115221553312) (lf 8121032761) (lf 933946)) (node (lf 1400995) (lf 1504246261309063238) (lf 3359035) (lf 1400995))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 136904298930389) (lf 100065222246416)) (node (lf 10403111059) (lf 35737953542169) (lf 9150666052578913616040) (lf 548899)) (node (lf 1288047087694594062) (lf 1468213065706651654) (lf 3260675) (lf 933955)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 3260741) (lf 1026919682631073954)))) (node (node (node (lf 1204359) (lf 12416589993) (lf 8855446076609906966728) (lf 3490139)) (node (lf 43433863667727) (lf 132504104607913) (lf 123709890928797) (lf 13825064984)) (node (lf 12282159251) (lf 35738222026797) (lf 1657386792527724592) (lf 11677679662)) (node (lf 18143888220177) (lf 15638143177) (lf 3424537) (lf 15033319520))) (node (node (lf 10134610055) (lf 7315234829) (lf 7852433429) (lf 3375473)) (node (lf 113811198828687) (lf 7852204085) (lf 123709823778976) (lf 10469720092)) (node (lf 17044376608779) (lf 1441187618913452080) (lf 112434528969722038816768052) (lf 131953610063926)) (node (lf 106113677893777) (lf 7315628109) (lf 3162407) (lf 106113677893777))) (node (node (lf 1812062219) (lf 1360113478899384334) (lf 118761350283414) (lf 3219847)) (node (lf 7674638256168252850316) (lf 3825655831) (lf 15168225446) (lf 131951999451166)) (node (lf 85837127663781805736280084) (lf 598083) (lf 136905574121688) (lf 113262583201856)) (node (lf 434211) (lf 114363102478534) (lf 3326269) (lf 434211))) (node (node (lf 112709673787531) (lf 62125695672337) (lf 50033349713947) (lf 113259361976336)) (node (lf 14161240211) (lf 94300641405253634983526424) (lf 1859787) (lf 737315)) (node (lf 720663361889681550) (lf 13893165191) (lf 3482023) (lf 123159127523406)) (node (lf 11745435815) (lf 123709085573325) (lf 3211591) (lf 11745435815)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 8855446076609906933904) (lf 3408225)) (node (lf 87420906365063) (lf 8855234388183685070992) (lf 123160135041180) (lf 1875992)) (node (lf 12282159239) (lf 68723570860061) (lf 132506990739632) (lf 131953073193006)) (node (lf 53328528777233) (lf 50033081294923) (lf 3522845) (lf 16108003440))) (node (node (lf 13355901063) (lf 15906218155) (lf 14295916693) (lf 3506545)) (node (lf 7600842271574514024582) (lf 12685058227) (lf 893029) (lf 136349911810076)) (node (lf 50031738724379) (lf 106115557171377) (lf 991287) (lf 12885426234)) (node (lf 864779649745649808) (lf 15906480331) (lf 3359023) (lf 864779649745649808))) (node (node (lf 5033385995) (lf 96768768688270) (lf 53332287332377) (lf 3506557)) (node (lf 1543675923) (lf 101717107859607) (lf 13282196222757233557544) (lf 11677319203)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1711436585663037532) (lf 131954281152576)) (node (lf 1417379) (lf 113813011087502) (lf 3440961) (lf 1417379))) (node (node (lf 918820095555379338) (lf 97318524526737) (lf 1558295504352788506) (lf 9664610320)) (node (lf 29138736029715) (lf 136902151184567) (lf 68727060930637) (lf 16107462768)) (node (lf 87421510402190) (lf 4899528713) (lf 3178761) (lf 13825359950)) (node (lf 11745419399) (lf 132505178595529) (lf 3162443) (lf 11745419399)))) (node (node (node (lf 1543626759) (lf 10994466657705893576714) (lf 63228026183699) (lf 3514795)) (node (lf 113810124972175) (lf 63225878437907) (lf 1585320401323098192) (lf 1015832)) (node (lf 48932092846089) (lf 68723839311901) (lf 7852679251) (lf 12214288438)) (node (lf 53330676293657) (lf 13893214411) (lf 3473695) (lf 1015909))) (node (node (lf 22541666230281) (lf 12684992653) (lf 16443482325) (lf 3342709)) (node (lf 82209907429036952849072136) (lf 12416622741) (lf 1941733) (lf 100066161770526)) (node (lf 50029859659787) (lf 869298094524989600) (lf 8121131113) (lf 15033172026)) (node (lf 319523) (lf 15906611405) (lf 3522863) (lf 319523))) (node (node (lf 10403045515) (lf 35737416622125) (lf 16711885013) (lf 85771570872336)) (node (lf 5570453523) (lf 101167352037526) (lf 16712016073) (lf 475171)) (node (lf 18144022454287) (lf 1876181) (lf 3162371) (lf 13825065027)) (node (lf 1876137) (lf 53331750412361) (lf 3547567) (lf 1876137))) (node (node (lf 43431850270727) (lf 132503030849705) (lf 68725987057755) (lf 10603446296)) (node (lf 116560313360530) (lf 864792845495992488) (lf 16175177933) (lf 16644333688)) (node (lf 35736342749213) (lf 99135754527527676485877768) (lf 3326221) (lf 827482)) (node (lf 3825541159) (lf 132505178595473) (lf 3408207) (lf 3825541159))))) (node (node (node (node (lf 286727) (lf 12416524455) (lf 123709085524113) (lf 3342675)) (node (lf 25840603750407) (lf 132504104607917) (lf 68725987057741) (lf 475160)) (node (lf 10256632912558071889926) (lf 1414162721943142426) (lf 1974385) (lf 105564793733166)) (node (lf 35736342749201) (lf 14564335817) (lf 3277077) (lf 1015898))) (node (node (lf 9597689991) (lf 4094009387) (lf 7852433491) (lf 3342697)) (node (lf 96217938911367) (lf 1482805) (lf 123709622460577) (lf 105563585773596)) (node (lf 84628054252200188107194376) (lf 103915929829532) (lf 68727597867123) (lf 123157516910646)) (node (lf 106113677910161) (lf 6241755211) (lf 3227941) (lf 16643981426))) (node (node (lf 1006739467) (lf 26941189349391) (lf 14161600663) (lf 3424633)) (node (lf 6493974569610265067656) (lf 1499191) (lf 15571108038) (lf 10603937822)) (node (lf 86871821664394) (lf 581699) (lf 8120901689) (lf 16643981370)) (node (lf 1466531) (lf 1504246261309063182) (lf 3391803) (lf 1466531))) (node (node (lf 9887797121270329483274) (lf 62126769446959) (lf 136904298930377) (lf 9664151568)) (node (lf 12013723795) (lf 66524816023605) (lf 1941731) (lf 1335363)) (node (lf 1288047087694561294) (lf 13893181639) (lf 3293443) (lf 16643981379)) (node (lf 1368103) (lf 62128917192777) (lf 3293509) (lf 1368103)))) (node (node (node (lf 1335431) (lf 11879653513) (lf 8265082710607389065360) (lf 3539291)) (node (lf 87420906365067) (lf 132503030800529) (lf 123709890863261) (lf 737304)) (node (lf 100615985488007) (lf 35738222026781) (lf 1657386792259289136) (lf 123156980039726)) (node (lf 35736342732825) (lf 14564270217) (lf 3522841) (lf 136354475212896))) (node (node (lf 11208351879) (lf 11879686315) (lf 14564368595) (lf 3408241)) (node (lf 6420178585566483398790) (lf 4094074901) (lf 123709555343520) (lf 123155772080156)) (node (lf 32437673631771) (lf 1441187618913452064) (lf 136905641074869) (lf 12214747190)) (node (lf 123705863938193) (lf 7315496973) (lf 3326247) (lf 123705863938193))) (node (node (lf 2885804043) (lf 1360112928808026126) (lf 14497136790) (lf 3375485)) (node (lf 7674638256168252850312) (lf 3691405335) (lf 1908841) (lf 10604134430)) (node (lf 85837127663781805736280076) (lf 630857) (lf 136905574121656) (lf 12885639232)) (node (lf 368681) (lf 936862535504150670) (lf 3350935) (lf 368681))) (node (node (lf 95118293049483) (lf 62126769446953) (lf 1558296054712647754) (lf 9664413712)) (node (lf 14161436819) (lf 106115288719541) (lf 1859755) (lf 1335386)) (node (lf 87971601793174) (lf 13893165191) (lf 3514795) (lf 13825253454)) (node (lf 12282306727) (lf 132505178595533) (lf 3260743) (lf 12282306727)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 8855446076609772716176) (lf 3440993)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 121510263619740) (lf 16107044888)) (node (lf 819742003734659206) (lf 68723839311925) (lf 132506990543024) (lf 11677876270)) (node (lf 53330676293661) (lf 50033081278475) (lf 3359007) (lf 933989))) (node (node (lf 13356032135) (lf 12685025453) (lf 14832836821) (lf 3539313)) (node (lf 1187857) (lf 12148170901) (lf 958565) (lf 10469998620)) (node (lf 32437673615379) (lf 106115557171361) (lf 942135) (lf 548922)) (node (lf 1008894837821505680) (lf 14832771277) (lf 3408175) (lf 1008894837821505680))) (node (node (lf 5033517067) (lf 96768768655502) (lf 53332287234073) (lf 3539325)) (node (lf 1812111379) (lf 100617327796375) (lf 16712081641) (lf 11678277678)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1711436585663037500) (lf 12885835840)) (node (lf 1482915) (lf 1712209) (lf 3473729) (lf 1482915))) (node (node (lf 918828891648401546) (lf 132503030849709) (lf 1810525) (lf 136349106503696)) (node (lf 46731190542357) (lf 136901614297257) (lf 68727060930605) (lf 933923)) (node (lf 1318945) (lf 5973352521) (lf 3326217) (lf 136353267253326)) (node (lf 12282290311) (lf 114912858284177) (lf 3244363) (lf 12282290311)))) (node (node (node (lf 2617368583) (lf 96218878664843) (lf 12470512450370236071954) (lf 3539297)) (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 84626873552489231146975240) (lf 95509714816837451367415836) (lf 7852679219) (lf 105565330604086)) (node (lf 53330676293649) (lf 13893197963) (lf 3490079) (lf 1876092))) (node (node (lf 40133852274697) (lf 15906349229) (lf 14832803989) (lf 3252619)) (node (lf 97317584773263) (lf 16443187381) (lf 2007269) (lf 10603675678)) (node (lf 50031738740763) (lf 106115490054320) (lf 8121131097) (lf 827450)) (node (lf 352291) (lf 14832738445) (lf 3309875) (lf 352291))) (node (node (lf 11476787339) (lf 26941189365777) (lf 15101272265) (lf 86871082516496)) (node (lf 82814444134824463330082835) (lf 100617260679318) (lf 16712016041) (lf 1335354)) (node (lf 17044242358287) (lf 125358554317000) (lf 3187075) (lf 737347)) (node (lf 1482925) (lf 62128917192783) (lf 3178821) (lf 1482925))) (node (node (lf 25840603766799) (lf 106114751783057) (lf 53332555816989) (lf 286744)) (node (lf 1237015) (lf 1116998273120764072) (lf 16175177901) (lf 1015843)) (node (lf 53328528793629) (lf 14027399367) (lf 3375377) (lf 1876058)) (node (lf 7046766631) (lf 132506252353741) (lf 3457359) (lf 7046766631))))) (node (node (node (node (lf 9518817198302440800262) (lf 11342766217) (lf 132505178546321) (lf 3359067)) (node (lf 43432789794823) (lf 132503030833297) (lf 53332555702301) (lf 12885426200)) (node (lf 100615985488019) (lf 1548349) (lf 1657386792527921232) (lf 11677491246)) (node (lf 53328528793617) (lf 15638077641) (lf 3211543) (lf 15369764960))) (node (node (lf 11208302727) (lf 7315267629) (lf 5704933397) (lf 3244397)) (node (lf 113810124955783) (lf 7852171315) (lf 123709823844560) (lf 10469531676)) (node (lf 1269787) (lf 1581121) (lf 68727597867093) (lf 12214640694)) (node (lf 123705863954577) (lf 7315497035) (lf 3309861) (lf 1015922))) (node (node (lf 2885787659) (lf 1360113478899417126) (lf 14497235142) (lf 3449251)) (node (lf 7674566190327676371080) (lf 3825655859) (lf 15571108006) (lf 123155906297886)) (node (lf 1286173) (lf 614467) (lf 13872496542763149099064) (lf 1015866)) (node (lf 1859747) (lf 1504246261309030414) (lf 3506491) (lf 1859747))) (node (node (lf 9887797121271134789642) (lf 62125695688721) (lf 1117015867454554312) (lf 105562780467216)) (node (lf 14161207443) (lf 35737953443865) (lf 15906660523) (lf 13825064995)) (node (lf 1288046537603203086) (lf 1646791) (lf 3326211) (lf 1015875)) (node (lf 10846928731713944436742) (lf 53331750363153) (lf 3342661) (lf 10846928731713944436742)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 8855378520966094717072) (lf 3318163)) (node (lf 96216999387275) (lf 132504104607889) (lf 123160135106764) (lf 15033171992)) (node (lf 10671546503) (lf 68723839311931) (lf 132507057856689) (lf 11677769774)) (node (lf 53328528777241) (lf 15638012041) (lf 3391773) (lf 15033401440))) (node (node (lf 13355835527) (lf 12684992683) (lf 14832804051) (lf 3457393)) (node (lf 7600770206283894702214) (lf 7852236853) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 50029859676187) (lf 1441187618913386528) (lf 134705476960436) (lf 136351656640566)) (node (lf 123708011454621) (lf 14027432139) (lf 3244331) (lf 123708011454621))) (node (node (lf 5033287691) (lf 97318524477583) (lf 14094483606) (lf 3391869)) (node (lf 7674638256168252833928) (lf 3691307031) (lf 62129453998121) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 136905573990584) (lf 123158187999296)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 3375425) (lf 10773348927599370633250))) (node (node (lf 112710479093899) (lf 62126769446929) (lf 1558296054712647706) (lf 123154966773776)) (node (lf 1220629) (lf 136901614297269) (lf 129757540335786) (lf 15033720928)) (node (lf 87971601793166) (lf 1630343) (lf 3547567) (lf 15369617486)) (node (lf 100617059360903) (lf 114912858316945) (lf 3342663) (lf 100617059360903)))) (node (node (node (lf 1105927) (lf 1400875) (lf 1728595) (lf 3473761)) (node (lf 113809185431687) (lf 1466419) (lf 1843297) (lf 933912)) (node (lf 31337759301641) (lf 35738221912093) (lf 132506722107568) (lf 136351119769646)) (node (lf 35736342700049) (lf 12175202411205714526218) (lf 3408159) (lf 1876082))) (node (node (lf 13745036271623) (lf 11879686285) (lf 16443449557) (lf 3178869)) (node (lf 82209907356971112272592904) (lf 16443154611) (lf 1876195) (lf 10940039198)) (node (lf 50029859659795) (lf 106115557105825) (lf 205616728391734) (lf 13825065018)) (node (lf 1008911880453079184) (lf 15906513101) (lf 3457327) (lf 1008911880453079184))) (node (node (lf 9597722763) (lf 96218677297294) (lf 66526963769369) (lf 3383707)) (node (lf 3422724115) (lf 101167352135846) (lf 16175145161) (lf 12214255651)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1711436585662906428) (lf 136352327729216)) (node (lf 1417385) (lf 53331750412365) (lf 3506497) (lf 1417385))) (node (node (lf 1171471) (lf 106114751783081) (lf 53332555817045) (lf 9664692240)) (node (lf 10182981059645553156114) (lf 136902151184565) (lf 13429734148748914294828) (lf 1335410)) (node (lf 18144022470681) (lf 7047159881) (lf 3195149) (lf 13825441870)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3342667) (lf 6715398561535624495238)))) (node (node (node (lf 4764852231) (lf 11745468587) (lf 14295916691) (lf 3178857)) (node (lf 96217938911371) (lf 100617462112403) (lf 1585320401323032608) (lf 95667980976156)) (node (lf 84628054144109948558278664) (lf 106115557138589) (lf 64329148424243) (lf 12214362166)) (node (lf 88521357631633) (lf 113263389532298) (lf 3522847) (lf 16107061360))) (node (node (lf 9740205152083120300038) (lf 15906218125) (lf 16443416725) (lf 3277175)) (node (lf 114910844559503) (lf 12685058197) (lf 15638225095) (lf 105563719991326)) (node (lf 87421711769747) (lf 106115490054304) (lf 8121131065) (lf 1876026)) (node (lf 417827) (lf 8707854109071898132620) (lf 3326259) (lf 417827))) (node (node (lf 13624270987) (lf 35737416622121) (lf 16711950553) (lf 10939924496)) (node (lf 10134659219) (lf 1515577) (lf 136905372803273) (lf 12885426211)) (node (lf 10551681742394114621454) (lf 1630279) (lf 3195139) (lf 15033172035)) (node (lf 1876141) (lf 53331750412305) (lf 3195205) (lf 1876141))) (node (node (lf 43432789811215) (lf 132504104607919) (lf 51133398229021) (lf 1335320)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 15906480301) (lf 1335420)) (node (lf 18144022437905) (lf 14564270279) (lf 3457297) (lf 16107044954)) (node (lf 3825606697) (lf 123709085556881) (lf 3539279) (lf 3825606697))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 132506252353681) (lf 3391835)) (node (lf 43433863536647) (lf 106114751733905) (lf 68725987057693) (lf 548888)) (node (lf 10671546515) (lf 35738222026805) (lf 1657386792527921200) (lf 113261375242286)) (node (lf 53330676293663) (lf 14027399305) (lf 3277079) (lf 131956428636256))) (node (node (lf 13355786375) (lf 7315365933) (lf 7852466261) (lf 3285391)) (node (lf 113811198697607) (lf 4094107701) (lf 123709823844512) (lf 113260167282716)) (node (lf 17044376608787) (lf 35738222010417) (lf 68727597867061) (lf 15369420854)) (node (lf 123708011454623) (lf 5436448781) (lf 3326245) (lf 16644014200))) (node (node (lf 5033271307) (lf 1360113478899417102) (lf 14497235094) (lf 3187075)) (node (lf 7674638247921714299016) (lf 3825655847) (lf 15570878630) (lf 15369224222)) (node (lf 33537051025429) (lf 680003) (lf 136904835801273) (lf 12885450816)) (node (lf 368675) (lf 1504245711217672206) (lf 3522875) (lf 368675))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 51133398212635) (lf 9664225296)) (node (lf 12013756563) (lf 66524816023577) (lf 1941675) (lf 13825761358)) (node (lf 88521357582479) (lf 1695943) (lf 3350935) (lf 13825163342)) (node (lf 100617059377319) (lf 62128917192721) (lf 3162439) (lf 100617059377319)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 8855446076609906966672) (lf 3375457)) (node (lf 113809185431691) (lf 7084346957107568115856) (lf 123160135106716) (lf 827416)) (node (lf 12282224791) (lf 68723570860085) (lf 132506990739664) (lf 15369355310)) (node (lf 35736342732817) (lf 1663051) (lf 3490077) (lf 16107044965))) (node (node (lf 11208417415) (lf 11611234445) (lf 16443416787) (lf 3482023)) (node (lf 7600842263877932630150) (lf 12416622771) (lf 860261) (lf 10469916700)) (node (lf 50029725442067) (lf 1441187618644951072) (lf 991347) (lf 12214829110)) (node (lf 123708011454609) (lf 14832738507) (lf 3309867) (lf 123708011454609))) (node (node (lf 2885902347) (lf 96768768688294) (lf 1777753) (lf 3416479)) (node (lf 1204243) (lf 101717107957911) (lf 13282160193960214593576) (lf 10604216350)) (node (lf 8117288054694580748428) (lf 1679561) (lf 136904768684216) (lf 15369502784)) (node (lf 1384611) (lf 114363102445710) (lf 3408193) (lf 1384611))) (node (node (lf 112710479126669) (lf 106114751783085) (lf 1558296054712582170) (lf 131951059927056)) (node (lf 15944596496403) (lf 106115288719529) (lf 1941613) (lf 16107044899)) (node (lf 87971601760398) (lf 7047028807) (lf 3383707) (lf 131955220676686)) (node (lf 12282355879) (lf 123709085573321) (lf 3424585) (lf 12282355879)))) (node (node (node (lf 4764803079) (lf 32438747488267) (lf 63228026200147) (lf 3490145)) (node (lf 96217938927759) (lf 32439284441139) (lf 53332555800657) (lf 16643981336)) (node (lf 48932092846103) (lf 68723839311917) (lf 1085497268139327664) (lf 11677958190)) (node (lf 53328528744465) (lf 12175256454401242972170) (lf 3440927) (lf 16644874360))) (node (node (lf 40133852209159) (lf 15906250925) (lf 14564368533) (lf 3309941)) (node (lf 82209907429036952849072140) (lf 12685090997) (lf 1908965) (lf 95668115193886)) (node (lf 32437673615371) (lf 106115288670369) (lf 2039929) (lf 737338)) (node (lf 1008911880453062800) (lf 14027432077) (lf 3506479) (lf 1008911880453062800))) (node (node (lf 10403029131) (lf 1450033) (lf 15101272277) (lf 9663873040)) (node (lf 1812127763) (lf 101167352135830) (lf 16175145129) (lf 12215148598)) (node (lf 1302559) (lf 1876173) (lf 1711436585126035516) (lf 12885917760)) (node (lf 1482921) (lf 62127843434573) (lf 3522881) (lf 1482921))) (node (node (lf 43431850270731) (lf 97318524493969) (lf 53332555817037) (lf 10469212184)) (node (lf 99516339626131) (lf 136902151184553) (lf 13429788191944442740780) (lf 16643981347)) (node (lf 18144022470673) (lf 7047028745) (lf 3244301) (lf 15033172058)) (node (lf 1384489) (lf 123709085573265) (lf 3359055) (lf 1384489)))) (node (node (node (lf 2617434119) (lf 11611234443) (lf 14228807826) (lf 3211625)) (node (lf 113810124955787) (lf 819754100241744018) (lf 1585320401054597152) (lf 100066027552796)) (node (lf 84628054252200188107210772) (lf 106115557073053) (lf 7718199347) (lf 113261912113206)) (node (lf 106113677910173) (lf 1679437) (lf 3178789) (lf 136355548954736))) (node (node (lf 109962438189190) (lf 8707709976289488486540) (lf 14564352151) (lf 3309943)) (node (lf 114910844559501) (lf 16443220149) (lf 15638225063) (lf 10603749406)) (node (lf 87421711769739) (lf 106115489988768) (lf 8121032793) (lf 16107044922)) (node (lf 1368227) (lf 1695823) (lf 3211577) (lf 1368227))) (node (node (lf 11476885643) (lf 26941189333009) (lf 16711885001) (lf 95667175669776)) (node (lf 10403094675) (lf 35737953558553) (lf 136905372803241) (lf 12886237248)) (node (lf 1288047087694594070) (lf 43435608825863) (lf 3227907) (lf 16107044931)) (node (lf 1876149) (lf 62127843434513) (lf 3227973) (lf 1876149))) (node (node (lf 43433863553039) (lf 132503030849681) (lf 68725718605853) (lf 11677319192)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 132507057627309) (lf 100067235512366)) (node (lf 35736342749209) (lf 15638012103) (lf 3522833) (lf 933978)) (node (lf 7046897705) (lf 132505178579089) (lf 3162451) (lf 7046897705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea633682650e15 0x1c0a3d5c4b109ed 0x19923d6c26504da 0x1ebe3d6865f04c6) (w 0xd6a3d8c3db0781 0xd7422247b38706 0x1ede32a85928f6b 0x1eee19687b98b9a)) (q (w 0x1e7c3c384550d25 0x1efe09d815e8f7b 0x17522ebc56d0bad 0x1f062cd832f0ad6) (w 0x1ce2321c6450c85 0xe0c23247c38276 0x1f1e32a85b08f8b 0x183a3e4c187093d))) (q (q (w 0x1f360b187cb8f6e 0xb5a2e0c6550b81 0x81c27047cf85ba 0x1f4e01483ce8fa3) (w 0xf3c3eac3ad0f65 0x1f6632a86288faf 0xfce1f683f306b5 0x18922cec56d0b39)) (q (w 0xd3427b85df0c76 0x1f6e131832e89ef 0x1f763be847b0d59 0x1f7e2da862f0b31) (w 0x127a3f0c30b0d59 0x5823f1c3e7032e 0x1f9e0c387e58276 0x19b23ebc7d707a1)))) (q (q (q (w 0xf3a3f4c1870306 0x6940b747eb87ee 0x1fbe297877e8fdb 0x14423f8c10f02e1) (w 0xfa3f9c515076a 0x1f7c0b04025804a 0x60408081628feb 0xa7e157829e8fef)) (q (w 0x5ba3fcc5c10b99 0x16d412447fb834e 0x1ffe2cc87fd8ad2 0x10ac3ea480182c6) (w 0x200e0f784c48fab 0x201619687b902c5 0x1842403c7cd0939 0x202624e864d0c9e))) (q (q (w 0x185a405c56f0c95 0x203e2ea880d8c32 0x18bc2fd4811893a 0x204e20084aa8bf7) (w 0x1272405c80b0b25 0x5760ae88158f96 0x205e326864f0b9d 0x20662b586170939)) (q (w 0x183c40dc6550c09 0x207e2b585c4903b 0x16542e1c64f0b85 0x207e40f86089043) (w 0x192a375c6eb0025 0x1bf400948239036 0x1b7e36f8012904b 0x4a376c6ed0025))))) (q (q (q (q (w 0x8cc19146db8db6 0xf22413c33d0682 0x8dc19f482986ce 0x20b6407832c9057) (w 0x20be38480a90ecd 0x174a2dac5690b69 0x16c412447fd8ffa 0x2a4385456f8ade)) (q (w 0xfa41ad45b18ed2 0x164e3ec85929063 0x20ce285856d0c65 0x16e236bc6d70025) (w 0x9bc19f48358ada 0x20e60f782da906f 0x166a326c64f0c99 0x27c0b6456b8ad6))) (q (q (w 0x20ee13781e08b37 0x78241ec5db0699 0x169a37ec79b0dfa 0x20ea2b3c1cd0ace) (w 0x1f1c30745a784ea 0xb6a41fc2491077 0x5c2420c1bf0386 0x14bc3a948438152)) (q (w 0x1ff419648458eaa 0x212632a85f6908f 0x21361e2884b8c1e 0xf3a427c64f0c0d) (w 0x17ec2cc485186ce 0xcfa42ac3c510a7 0x70c16a48578506 0x1740554859837e)))) (q (q (q (w 0xd6a42dc3cf0792 0x217625483c9075e 0x217242fc2b105a9 0x217c2d3485d87d2) (w 0x131a2d3c85903de 0x7bc12a485983de 0xc3418586b290bf 0x1abc185874090c3)) (q (w 0x1a7418c871690c7 0x219e3e0816290cb 0x4a434c6d30025 0x1b9c00948419082) (w 0x21ae13987f28dcf 0xa82436c41d088d 0x12ec2a5486f856a 0xe2428a4871896e))) (q (q (w 0xeb420948738706 0x21d61e783d10706 0x142c43bc5690c59 0x1e3423f877690f3) (w 0xed4280487b8d56 0xd54209487d8972 0xdac1e7487f86a2 0x220e130832e9103)) (q (w 0xa3a3fec7fd065d 0x205c195428f8412 0x221e15b8322910b 0x222608681070025) (w 0xbfa445c5cd0655 0x1562446c32b0ff2 0x142cf888f8c8e 0x15640024891839a)))))) (q (q (q (q (q (w 0x193431545598ab6 0x1fe63fc83008ab7 0x171a1f8c3f106b5 0xc442aa456d8ada) (w 0x224e2e0864a8b8f 0x144428983850815 0x17de3ec85f6912b 0x15a631685690ba5)) (q (w 0x176c2ffc6470bfd 0x17c632385f08c5b 0x3323ecc3f50949 0x98433748978716) (w 0x90413188998e22 0x22663d788989137 0xd6a44ec4cb0a91 0x1134223836308ae))) (q (q (w 0x116c1b1844a913f 0x228e1b383d09143 0x1132452c3110d45 0xd6a453c02f0066) (w 0x1f5422548a98866 0x115c22d835a8fab 0x22b61b4844c9157 0xbea231c46306b5)) (q (w 0x22ac22548af83aa 0x22ce216835a9163 0x15242a782bb0a59 0x132c2908548916b) (w 0x22e6265854e916f 0x8342a748bb85ba 0x22fe1108254917b 0x20aa1f7c3ef1061)))) (q (q (q (w 0xf42415c87d0476 0xfd41e448318152 0x16e641985b89183 0xcfa33ec67d0025) (w 0x176a419c341056e 0x176e1a68005111e 0x3cc077803b006a 0x223e0c4811f0242)) (q (w 0x230e223842d094d 0xd6a0e7c1cf0025 0x12ec45a44018802 0x22c0b648c58a92) (w 0x12ac1d984a6918f 0x5b407087fa9193 0xd04119833c9197 0x12a41c184a6919b))) (q (q (w 0x22c0d2816c919f 0x20b6416849a91a3 0x123e24783550921 0x18c2248c3e7093d) (w 0xeec06346318c32 0x1f2c24d43bb8766 0x165246ac15f11a7 0xe4c2ed48d78c9e)) (q (w 0x117422348d98722 0x237618c832a91b7 0x129425381ab0819 0x144246fc35506a2) (w 0x212c24c48e18512 0xfa425c3db0786 0x83c013c0270702 0xe062698514841f))))) (q (q (q (q (w 0x1efc46bc8d70c0d 0x118a471c13b08de 0xfec200446388c2 0x10063e5849e87f7) (w 0x1f41ee87cb82c2 0x239e095815e91cb 0x23a632b81770ced 0x3340648023007d)) (q (w 0x23ae1b3844c8047 0x216a476c47908dd 0x17d2477c3cf0056 0x141ca85650b96) (w 0x185e31886168beb 0x57a318c1810cfd 0xf6c28248f18802 0x7ac26b84c491e7))) (q (q (w 0x23de31886b691eb 0x155a2f2c5e50699 0x175c46e4817902e 0xc422348f98c36) (w 0x23e424d48fb888a 0x23f618882fe91f3 0x23c22fbc5f70a09 0xbcc2a748ff8276)) (q (w 0x240e1ed85089203 0x1292482c45d0949 0xb5a483c3b9076a 0x80c2a7490981ca) (w 0x1312485c4db098a 0x177c1a6490d83d6 0x14142ad85508bbf 0xdae1b584c88ab7)))) (q (q (q (w 0x1f4626187d10991 0x1522487c4d30a91 0xbc416c4911885e 0x1b4c44488f69227) (w 0x222623284468da7 0x23222f1c5e30699 0x18b41a648f7834e 0x2456426849e8c5b)) (q (w 0x1112304c6190c11 0x224c2aa491786ce 0x2466269850e9127 0x1f438181af0cbd) (w 0x16542aa816110ca 0x181c32a864f0c96 0x1a74096846d0c0a 0x582302c1730e2e))) (q (q (w 0xd741e2460780fa 0x219616f832e8cab 0x246e03e885502c1 0x9248ec2f10a99) (w 0x70c1504025840a 0x7d60df81f4840b 0x1382150c4bb0a59 0x12e428044e1896e)) (q (w 0xa7e0e1829e8a03 0x2262296c1c310dd 0x6ec10c486f864a 0x133e25784ce8433) (w 0xe5a1b0c34306c1 0xd141ca4397868a 0x134625784d0872b 0xa6a294c4b30a51))))))) (q (q (q (q (q (q (w 0x12c427a41bd837a 0x106e1a3841a8537 0x22fa0f2c1b903c9 0xcc42d344f5813a) (w 0x226624488de8b4f 0x23622fac3450be9 0xd3c42e48d9868a 0x237e0be87be90bb)) (q (w 0x122b1c5630009 0x157400245658aca 0x157e2af80048abb 0x36a002c5610009) (w 0x167c0e640db8b02 0x16062d081cc8ac3 0x7322cfc5a30399 0x17741a641cd8b4a))) (q (q (w 0xd362f0834c8b43 0x14d21bcc5ef06f1 0x18fc29a45a38c7a 0x14d632085348b4b) (w 0x16222c6c64f0b19 0x191406d45898c8a 0xde6322837881b7 0x163a2bec62f0af9)) (q (w 0x17642bf458f8c32 0x162e2ec858a8aff 0x179a2c8c5d90b21 0x191c2d445d98c8e) (w 0x15d632485748b53 0x16022aec6490ab9 0x19242d045818c92 0x157e31d855e8b43)))) (q (q (q (w 0x177a2cfc63b0b3d 0x189c2f545dd8c76 0x1631380048bbf 0x18021a6c6270699) (w 0x18342b145e18c1a 0x178e30685e28ac7 0x15e22b9c5cb0ae5 0x172c2d545798b96)) (q (w 0x16f62e585bc8b57 0x15922e4c5cb0b91 0x6fc00945658b96 0x74e0e98012837f) (w 0x4a0e2c1c50025 0x70c00941c18382 0x7460e880128387 0x4a2e5c6e30025))) (q (q (w 0x1bd400945e78d6a 0x17be37880128bd7 0x4a300c6f90025 0x2c0f040138cba) (w 0x3e00781e08017 0x2392008c01103c1 0xd5c42e41e1830a 0x18362e182fe86af)) (q (w 0x237a30cc13111f9 0xa7a313c6330b3a 0x2c0e1429f859e 0xc2c195462f801e) (w 0x106c2f085ba8c77 0x78c16c45bb837a 0x183630685948bc3 0x18f61e3885302c1))))) (q (q (q (q (w 0x11c231fc7bf0d6d 0xc5c2b3464191ae 0x191e18f833e8c8b 0xcb2324c80b0aad) (w 0xcb2327c30d0ad2 0xaf407c465d902e 0x5ac0a7815101ba 0xff40d584a881bb)) (q (w 0x159430142bd8916 0x4400588688d6b 0x78c26346e3801e 0x240a046f18996) (w 0x1be603a816e8deb 0x19723e7c2950f9d 0x143c28a84ef04ae 0x444434465d89a6))) (q (q (w 0xdb4226480b8212 0x217620c88d8902f 0x11b2411c82308d9 0x14bc38a48d78c12) (w 0x1b8a46fc71311b3 0x239638782f505ee 0x155247ec4ef0a25 0x208e18881311046)) (q (w 0x155430c851d08d9 0x57c3dc832a923f 0x19fc381818b1243 0x1bfc08782f10d6e) (w 0x1c0418881310a66 0x1a7438980fb05ba 0x1c5c21684470a9a 0x10e446f87090912)))) (q (q (q (w 0x248e387835b0866 0x112a492c15f0d6d 0x2440b7492781f6 0x208e23f88229253) (w 0xd0419e82330521 0x24b632685529257 0x147c28c88930c31 0x15b430c489388fe)) (q (w 0x1814236851b0c16 0x105422346059126 0xc643028700925f 0x1adc381847f025a) (w 0x22640d281af0d3a 0x12943838713081a 0x1c3c1ad8461094e 0x1442302c8df1246))) (q (q (w 0x2396472833709f6 0x68435b813b0c0d 0x19342aa847f0d3a 0xcac2e685cf0f6e) (w 0xb744728703061a 0x243c26985210a9e 0x129c383870102e6 0x129430284070cbe)) (q (w 0x1c3c1ad84611246 0x14842a6460591be 0x1816302871691cb 0x1bfc41182f111c9) (w 0x1a7418885331126 0x244448b48e5835a 0x174c43b850b0996 0x1c0c3d7830d065a)))))) (q (q (q (q (q (w 0x24460b9846111ca 0x247e23f8131123d 0x245a488c9110e21 0x24443804931885e) (w 0x142a488c3f707a6 0x24d619789338ad2 0x18143ec89110e2d 0x248c25284a70e26)) (q (w 0x237c387835b08c2 0x11fc23646058e12 0x37c07c4911825a 0xb422640df82a2) (w 0x24de0c086b69247 0x20b2371c70f0dc5 0x18b420d49398326 0x24ee00e83608c5b))) (q (q (w 0x24f61ed83c30f62 0x12400e85650bd9 0x1ec41e1893d0832 0x24f61ed846b08de) (w 0x119249fc5d70bf9 0xa14371494186aa 0x25160cc832a9287 0x11144a3c0e5083d)) (q (w 0x189414d49498896 0x252e20a846c8537 0xa3419f494d824a 0x144c1c28510929f) (w 0xf0c49d83c092a3 0x254e14685149277 0xf0402680190ac9 0x6a419f4955878a)))) (q (q (q (w 0x256618e800e92af 0x256e0d4828d0681 0xd824aec37d08c9 0x159c311495f8002) (w 0xcac407849a92c3 0x13241bf84c492c7 0x3ec2ce815e92cb 0x24e6185893892cf)) (q (w 0x25024b4c36d0895 0x20540af4941869e 0x25b607382d692d7 0x14124b7c3fb0951) (w 0x129a1ebc3d709e2 0x25224b8c96f08ae 0x25221bdc35106f6 0x24ba4b9c35106ca))) (q (q (w 0x213c488497581f6 0x25d64ba846c92ef 0x152a4bcc3511169 0xcac2aa82dd0a42) (w 0x186c30885d70c9a 0x197632e83d3093a 0x19724bdc10d12d1 0x65c32f465d89a6)) (q (w 0x5b4369867f0116 0x1b4e0b986b702d6 0x7d24bec2f10675 0x25fe26284c30066) (w 0xb6c16c82af0409 0x260e08581f31303 0x26161b2845f0895 0x5c422580750ca9))))) (q (q (q (q (w 0x8244a1840a930f 0xd6a4a1c5110a1e 0x11641ad498989ba 0x4444b4498b88be) (w 0x263e21c88b4931b 0x1eca4c8c4d3121e 0x143a3d9c4330766 0xc34195499389f2)) (q (w 0x265e31084d0932b 0x22d24ccc30d0659 0x26624cdc351070a 0x261a4cec7030f5e) (w 0x25360878447129a 0x14124bac97502bd 0x185443b8551116e 0xa8245bc6110c9a))) (q (q (w 0x242c371499f857e 0xd544a184e309f6 0x243c45a854f0a56 0x25324a1c70f09a6) (w 0x21a24a6c8491036 0x1b4c0b780e900b2 0x2534307849d02e6 0x1bfc4c6810f088e)) (q (w 0x11e438986b70a66 0x206c4ba48698e12 0x127430d860f0b3a 0xf6c434813b0c62) (w 0xefc4b989430e22 0x1c2438b847911be 0x2402318c7010e16 0xd54302486989b6)))) (q (q (q (w 0x4ec48d494386a2 0x68432f86b70e02 0x129434e83d307fa 0x23240b9847308fe) (w 0xeb41d78904929b 0x207e40f846c92eb 0x1adc09688930602 0x197c24581a50d3a)) (q (w 0x237c1e983df120a 0x142a4d0c7130e12 0x16c058464f8c9e 0x69448280270776) (w 0x193c12b87af07fa 0x2394381830d1342 0x25342768701042a 0x1c4c26d836d097a))) (q (q (w 0x5cc1ae84cb0e2e 0xefc26987111192 0xdfc302890712ea 0x1c3c45a87091292) (w 0x2c631888df1286 0x12721bfc3d31031 0x105c42e43bb916e 0x47415380f48c63)) (q (w 0x1adc09681590242 0x113407ac0fb021e 0xdc42aa80050b06 0x146420b841906ba) (w 0x24f400e8049082a 0x212c476846b0782 0x14cc37f86d10e0a 0x206c424861b0b16)))))))) (q (q (q (q (q (q (q (w 0x1264308864d0c1e 0x249208ec47907b6 0xb62090c0fb021e 0x4820acc44d0982) (w 0x11a40ac810f126e 0x3ac20f4121882a 0x43c16b81591033 0x11b4380813b0d6e)) (q (w 0x12fc16c41218242 0x206c090811c82b3 0x126430d860f0b3a 0x151c269871107b6) (w 0x1bfc3848479089e 0x1c4c33f84590a66 0x3d208ec0b111be 0x15542c1883d06e2))) (q (q (w 0x10640028559089a 0x12420a8519082e 0x23b4235835d003a 0x206c32683c10786) (w 0x183c308858b1092 0x1c1438684990c36 0x14cc37f84790da2 0x1c3c4c9898a803b)) (q (w 0x1261e983db0e22 0x76227801d0e25 0xdc1af84cd06f1 0x16b42af85dd0b3e) (w 0xc0c279830f0432 0x147c23485510aaa 0x1c3428c84170832 0xde1c986d10e0a)))) (q (q (q (w 0x1ebc07ac30d1059 0x1b4c0cf819d0e06 0x1a7435b810f02d6 0x11b409281310276) (w 0xe7c29986ff006e 0x1c4c33f870f1316 0x186c2b6861311be 0x1844326860f1036)) (q (w 0x113c38484790932 0x43c31f40378162 0x1b8c15a82d701f6 0xbc447082830a96) (w 0x197c0cb89990e06 0x1444287825707fe 0x1c0401b871109f2 0x126430d859d0bae))) (q (q (w 0x1bfc024801d089e 0x19fc08e84790a66 0x1c3c389898b073e 0x1c5c38480b111be) (w 0x151c0ac401d8e16 0x1261fd8992806f 0x237c058845d0039 0x2c64428554803b)) (q (w 0x127a08ec30d0cb9 0x4040af4159901e 0xde60cc849e861f 0x54a20bc80d093d) (w 0x17f41e2446981f2 0x14660ad846c899b 0x1ada2c1c0070225 0xd0434e85ad833e))))) (q (q (q (q (w 0x95c3d681310276 0x21dc090850b11da 0x183c30a859d1036 0xfb424c865f0c36) (w 0xf24388870107a6 0xd9c26983990cfe 0x14cc37f898b08b2 0x132c22787130e1e)) (q (w 0x48600e87070a8e 0x1c2231fc311123d 0x48638587170242 0x262c32ec3991051) (w 0x16b449546b78e1e 0x26743f2869d05e2 0x7ac38080750c7e 0x1bfc1b384c707a2))) (q (q (w 0x15b440d864d0a66 0x18440cb85d70b3a 0x1c4432f861b0c1e 0xf4c1f583ed0932) (w 0x262c1cc867f0d6e 0x74383844f0e1e 0x197e27c835a8b5b 0x16b638485ad0e25)) (q (w 0xcf234ec3670985 0x16b438b46b7933e 0x21fa090c70b0242 0xe6c1e483d1011e) (w 0x112c217880b121e 0x1bfc48b83671292 0x15322d6c7130a66 0x1f4c22546d18a56)))) (q (q (q (w 0x10bc1ad46d386d2 0x20f42f883948dc7 0x742d68706872b 0x185c28441218242) (w 0xd441b189488b5b 0x99c13585668be3 0x1c4c09088d88e03 0x1c360d4833c8243)) (q (w 0x14a2388c2f10679 0xf3231bc5e30c6e 0x109c31b47ad80ea 0xab62ab8551055a) (w 0x134c41483b10a1d 0xe641e4442787d6 0xfae1f583f08c6f 0xcf21f8c2090a29))) (q (q (w 0x67c19f47d3857e 0x141430b849e9017 0x203e269869c8a0b 0x1c22425c02912d1) (w 0x1c2c090871708f2 0xdae0f9836a8243 0x245a384c42b083d 0x1c2e1b3844b01ca)) (q (w 0x1c5e07480e111d5 0x217626183890fa1 0x142a442c20103e9 0xf9c24888df8c2e) (w 0x12ac15e88aa91c3 0x74383894307de 0x239609081ab0e1e 0x2366090845d11b1)))))) (q (q (q (q (q (w 0x250c1f784a50e26 0x1c3c00e87070242 0x247e082816a91db 0xfbc492c8ab0955) (w 0x1c3c00e87071286 0x24de09088ed0916 0x6841b186d310b5 0x122c30289370942)) (q (w 0x4844a183ef11da 0x2394387801d0e0e 0x124c1d7882886c7 0xfbc46c84a506c6) (w 0x74383870f1286 0x143a00ec7130242 0x153a090c35b0772 0x95c19d436385ee))) (q (q (w 0xee621a82a0875f 0x16b424844a18a96 0x237c24f45ad87ce 0x1c1e04c816e8c0b) (w 0x142a387c13108d9 0x3940df48d98996 0xda422548e5805e 0x3d623c80f491db)) (q (w 0x23e249bc13d0dad 0x213424c48f9890e 0x173442483c48933 0x20444cc484d86ba) (w 0x634340493d88f2 0x25360c586809287 0x9424b4c3110aad 0x24da4bac301042a)))) (q (q (q (w 0x133c2a24937827e 0x4cc09b8564899f 0xb8c189832a9327 0xcac1548554933b) (w 0x9742b042a98626 0x4e42b1456184b2 0x12241ad49a1826a 0x269625289a38916)) (q (w 0xcaa49cc47b1271 0x7324d3c30705c2 0x1b5a4d4c25904ba 0x26ae3938011001e) (w 0x2216015824d1109 0x94a4d5c00b1355 0x9fc12849ad8126 0x26c605083d0935f))) (q (q (w 0x126230804908c5 0x5b24d9c27f04a5 0x1c9c4d549b58342 0x26de1fb84a89357) (w 0xcf2323c2810c8d 0x82c01349b9863a 0x26aa013c0c50192 0x8a105c31f063a)) (q (w 0x84e0668213071a 0x2aa1c6c1a30681 0x34004826f0502 0x26f609681609377) (w 0x15224dfc1e30491 0x2394225498f931e 0x16e412449c1888a 0x1fe63fc832c8b73))))) (q (q (q (q (w 0x70a4e1c7090895 0x1f541e749c581c6 0x271e11188908fab 0x9524e4c1ef05b1) (w 0x7d24e5c1c1037e 0x81e26184c9040e 0x2736185818f0659 0xda4456842b0895)) (q (w 0x1e1c1fc866c86d3 0x5aa4e7c26304c2 0x41c33e49d1820e 0x27561b384c893a7) (w 0x1e5a1b2c36506b5 0x12dc34e49d790e2 0x1f5447549d9896a 0x131a3eac3671146))) (q (q (w 0x15dc03149db86ce 0x3ac22340638abe 0xb5408589c48abf 0x134c262457785b2) (w 0x197e439865e93bb 0x5b2439c23f001d 0x3bc0a449df827e 0x22432d40ef825e)) (q (w 0x1ec334412f80fe 0x142a097c12f0d82 0xf6c28249e187be 0x1af40c286648a0b) (w 0x4ac35349e38e9a 0x126a4f2c7350d82 0x22435e49e7890e 0x9ec3a949e98e92)))) (q (q (q (w 0x2c2f549eb8ce2 0x18ba4f6c795001e 0x1b6a4f7c27504de 0x1b6e39e800f0016) (w 0x93a4f8c0a302dd 0x3c00581c1037e 0x1b6e00886da93e7 0x179a4f9c01113e5)) (q (w 0x44363800b001e 0x4436f49f58d8e 0x27de3a7800b001e 0x27e604e80a30dbd) (w 0x27ee1048203049d 0x1dba4fec0e705b5 0x1aca4ffc3dd07ce 0x19da500c47908f6))) (q (q (w 0x1a2a501c6b108aa 0x1452502c78108aa 0x21241e14a0787f6 0x274609e89d09413) (w 0x122c25483b702a9 0x283608788409417 0xd6a507c1ed05b5 0x13042a44a11883a)) (q (w 0x22c04888409427 0x123c1de4a15821e 0x285e0578170891f 0x107c4444a19938a) (w 0x1e0a444c34f06aa 0x286e50086a9090e 0x198250ec4330925 0xd442494a1f8312))))))) (q (q (q (q (q (q (w 0x286c43d4493869e 0x233e24988ce90f7 0x44a50dc2f70681 0xd6a510c44711f6) (w 0x94a511c3fd0806 0x1042512c029005e 0x102a207c40f069e 0xf6c24e441186aa)) (q (w 0x28a62698510944f 0x1ae240fc131103d 0x19e2515c6cb0a66 0xfec2524a2d8332) (w 0x28c617b854a945f 0xfba519c40506b5 0xe242704a35885e 0x1b0a1c4c5470422))) (q (q (w 0x63433c4a3788f2 0x26c1e64a398d36 0xbc416a4a3b87ee 0xe161c284e0947b) (w 0xd0251fc2f10a9d 0x27f448f4a4185de 0x3ac10249fd820a 0x21dc4f04a43856a)) (q (w 0xd441aa840c948b 0x263c45a84a5148f 0x292e15a82d49493 0x6fa521ca4305ad) (w 0x16c1274a4d801e 0xb540718204949f 0xc744fa4a5185b2 0x293c1294a53863e)))) (q (q (q (w 0xfd4203812e949f 0x295e29786ca94ab 0x153c2a584350cbd 0xc3e0ba830e8cbf) (w 0x1fa432d819b0d89 0x1ca41ed871e8fd3 0xa0414389aa94b3 0x2976044871e94b7)) (q (w 0x3b414a85210581 0x19340a482ff0aaa 0xb06188858d0b86 0x278a52fc3db093d) (w 0x4431747e98fd2 0x278e0888a0e8c5f 0xd5a1bdc38306f5 0xd1c316435786aa))) (q (q (w 0x260e00489828c5b 0x17c21cac3450729 0xc4444945f188be 0x1b6e39e86da9127) (w 0x2602491c0291245 0x1c37a4a0f83da 0x2986406849a8deb 0x298e3ba83dd0ce9)) (q (w 0xe72532c2eb0675 0x12e42884a67875a 0xac416b4a69896e 0x29b601482d894d7) (w 0x1a8a537c13d123d 0x25942704a71831a 0xd7442c4965898a 0x6bc32d4a738996))))) (q (q (q (q (w 0x25b448f4a758d8a 0x2744ef4a77820a 0x29ee11c833e94f3 0xd54216840d0949) (w 0x1e405c4a7d86a2 0x25864b084d094ff 0x272a540c19f1371 0x152a4e5c1050216)) (q (w 0xf7c3b44a83857e 0x25c3f64a858cda 0x29c05085e68fdb 0x2a260cb8678950f) (w 0x2a2e2a582b505ad 0x1802546c1ef05a9 0x1e5c005800f0022 0x25b6082896c951f))) (q (q (w 0x94c52780290159 0x2a4e10e824e9523 0x1e6a54ac48b1155 0x1e6e3cb87950a46) (w 0x1804412852313d9 0x1e6c005800f0022 0x3c00881c48f37 0x6fa54bc4b50016)) (q (w 0x2a6e0078a998022 0x1dc254ec42f0541 0x159254fc67107be 0x1592093c129024e) (w 0x22dc513412981fe 0x11341be88a8916f 0xac53648a9888e 0x7b60f682548057)))) (q (q (q (w 0xb5a536c2650cb5 0x128451f4aa18212 0x2a9629381cc9547 0x2a9e2a583b90a9d) (w 0x2722554c2f709b6 0xbd454b4aab821e 0x2a5a518c54b1462 0x274a556c2ed05e6)) (q (w 0x4433e49d3821a 0x1a440058691001e 0x4400581c0955f 0x3c00586e69563) (w 0xb52559c76d0022 0x4ac3544ab5853a 0x2ae60b087e5156f 0x2ada55dc4d30a95))) (q (q (w 0x134c4bf4ab78276 0x22ce45988fa92ff 0x180247dc07f0ee1 0x1c8255ec5eb0a5e) (w 0x14cc3914abf8a66 0x6440c686569583 0x1e8c299872c8323 0x14bc298872a9587)) (q (w 0x14bc34a4ac39586 0x2b1e297878a958b 0x4ec34d4ac98f12 0x14bc3c04acb8262) (w 0x1a82567c77f159b 0x6043364ad1825a 0x14bc3c44ad382fa 0x27b600889ec95ab)))))) (q (q (q (q (q (w 0xb5a56bc52f0e85 0x2b6e14a8ad9821e 0x2b7651380890f99 0xcfa56fc089078d) (w 0x98c1964ae18346 0x2b960bf868c95c7 0x2b9e16f817f0655 0xd8a0fdc1fb09a1)) (q (w 0x2244004ae989b6 0x98403d886695d7 0x14a42de863895db 0x15220dec2a5037a) (w 0x21ca152c4bb096e 0x1d4202dc05b00aa 0x26ba25dc89b0f5e 0x76c45745bd812e))) (q (q (w 0x4ec03d81608c73 0x22be0d3816c90e7 0x25124d7c4810bc5 0xc4c322494585ce) (w 0x120c24085e48627 0x26be24189ae8c8b 0x914123801b03c9 0x91607d815e8037)) (q (w 0x5b204ac0951101 0xea427b4881812e 0x2bbe23c849c89ef 0xf12578c5650c89) (w 0x24b42e74a7394e6 0x231e09f88c6925b 0x2c4328854314c1 0x14ec4b140b18aaa)))) (q (q (q (w 0x1562058c0b10a7a 0x167c14d453b826e 0x14f620385148537 0x27824b1c3f70955) (w 0x183c5134a6184da 0x2bd61fa838095e7 0x2bba57bc82102c9 0xbd45404aef87ce)) (q (w 0x2bee51184aa95f3 0x34400c83730bb5 0x15541d380430852 0x5840af849b093a) (w 0x2034325814b0292 0x17142e0858f0ad6 0xc44095848705fe 0x4ec23c896a8087))) (q (q (w 0xdce1f784a481a3 0x129a1d3c47b0e1d 0x5522c7c96f08c2 0xb1417f4437886e) (w 0x257c1cb45db8656 0x4ce099853a872f 0x155229dc2f50679 0x118c255464b88f2)) (q (w 0x257e244848b07de 0x12a4255848b08c5 0x2bf60d789b692df 0x91a57fc62913c1) (w 0x26bc4d447df8fbe 0xd361a685a29603 0x144c28a84ff1311 0x26261ff8a3289ff))))) (q (q (q (q (w 0x28a2519c9930a69 0x28944e24b0389f6 0x7bc4e482d5149e 0x2436108890c944b) (w 0x1452582c3db0a15 0xb52202c4d5080a 0x1f9226ac2b1056e 0x180c20d4b078112)) (q (w 0x2c260f38a508c07 0x25ba585c463094d 0x21ca586c48907f6 0x1442587c47911a6) (w 0x8a4031465f8cbe 0x3f407f83ab008a 0x239c0a583010aae 0x16742c8856d0c9a))) (q (q (w 0x4ac188861b0c22 0x1abc29186b2808b 0x148e1ae84c680c7 0x20122abc2530039) (w 0x8cc51446b380f6 0x9843594b118476 0x2c4e26987288d67 0x27fc33483db0cdd)) (q (w 0x235609688d493ff 0x1d9a58ac4db098d 0x126c24f847907ba 0x2c661048252962f) (w 0x148a52eca5d0d71 0x2240b14b1b83c6 0x9dc0f38252963b 0x2b165628696963f)))) (q (q (q (w 0x2ac2590c52f0f2d 0x15742c24ab1801e 0x11ec46a455d8206 0x23563ca89ec8b0b) (w 0xb52481c2631205 0x2c00789ed837e 0x1d2403f86649647 0x240c30b8a26964b)) (q (w 0xf6c46f8a268c2f 0x19d423c866a91bf 0x2c9e1d9840a9207 0x1e8251bca370d9d) (w 0x1df2594c6ad0632 0x2382595c6ad025a 0x7ac5284b2d8996 0x2cc616e82d8965f))) (q (q (w 0x2cce124832f03c6 0x171419682430601 0x134c2a742438baa 0x2cde1898644966b) (w 0x1c6259cc4870d5d 0x18bc5914b3b8276 0x27b60e189ec9647 0xb1e16382c915d5)) (q (w 0x15be2e682cd0add 0x176a59ec52f0ee1 0x16543db85c30b9a 0x11bc318846c8bb7) (w 0x194e32985548c63 0x2ac211dc23b0a21 0x14cc2f5422b8456 0x26ac005800f0022))))))))) (q (q (q (q (q (q (q (q (w 0x2d060958160967f 0x2d0e36088730cd1 0x1aa4044817b1571 0x2d1639b87670d86) (w 0x2d1e23d88151379 0x584536ca6d0d91 0x2d2641a859d0492 0x1b3a5a5c9bd1689)) (q (w 0x2c8a5a6c7450fca 0x76c1484b238022 0x22435d4b4f83ae 0x9943344b518e6a) (w 0x2d2c3504b538ede 0x2c3a5aacab91697 0x10940de4b0f830a 0x244431f855501aa))) (q (q (w 0x213c32681490c32 0x26f42ca858d0b86 0x356188807b02ee 0x6f60c381810d09) (w 0x19e2212c1871459 0x1a243458683160e 0xa1c1758a8e945b 0x2d5e19f833d0502)) (q (w 0x44007800b0dd5 0x6040bd867696b3 0x1dca51cca3916b7 0x19aa5aec68908aa) (w 0x1df25afc663160e 0x2d625b0c73f160e 0x11543a1477b8ef6 0x19cc22a865696b3)))) (q (q (q (w 0x126c24e8b5d07ba 0x2b861408ae096c7 0x64433b81970cb1 0x1a6422a87a68323) (w 0x1aec5a88b4a96cb 0x2d665ac86829697 0x127c24d847914c5 0x2d9e2698a3e94c7)) (q (w 0x1a9c3ba86e50089 0x11630d859d160e 0x1b3c34d82c113e9 0x2b2c2368347008a) (w 0x18445008a2d1696 0x183c40d861b0b3a 0x2d8c23c8b648dcb 0x2cf43b94a0194c6))) (q (q (w 0x298e29788d4945b 0x2cf614381a91435 0x2a925b4c1a90681 0x1b6439987431342) (w 0x58c0b087e501fe 0xf6c3de44b38966 0x125424d849d16ba 0x2a260c28a889343)) (q (w 0x2a2432d81810cad 0x2dae15a8aba954b 0x2db63b3807f0cd5 0x2dbe349818d0d59) (w 0x3e25b8c4d514a1 0x10ee0a681510876 0x234e23c88d30f7d 0x23325b9c9d70c5d))))) (q (q (q (q (w 0xc743bd48cd8352 0x234c3b34b75863e 0x75c59748d38e6a 0xcec14381b2965f) (w 0x7540eb8323067a 0x2d2c3df8b4496ef 0x2b725bcc61b0b3a 0x8d40a94b7b88f2)) (q (w 0x26825bec31f0676 0x2de624a887b16f2 0x2d865af826516c1 0x206c5aa85191689) (w 0x268430d860f0b3a 0x146624a887b16f2 0x2d645b280d11409 0x2d2c0228b4496ff))) (q (q (w 0x26841a3861b0b3a 0x2c5a022c87b0a32 0x28044818783140a 0x2d343c1451996c6) (w 0x4bc3e685189403 0x1dd45ae88d28f9b 0x200418f83ae969b 0x904495812f0366)) (q (w 0x2d76260844c875f 0x2e06141823b0675 0x2dde1438b6916ed 0x16741248b6116a5) (w 0x4bc28c861b106a 0x1d1409d878296c3 0x1b6e06886da9707 0x6a419e831d1499)))) (q (q (q (w 0xe1442d4a4d919a 0x54a5c2c367098e 0x1b6c3bd4b87824a 0x6a432346db8dfa) (w 0x83c1c5844a8c8f 0x4440e2420f807e 0x234c3ba4b898212 0x113c4be825715d6)) (q (w 0x2aec5518a3f057e 0x17ba5c5c2f109a6 0x209437586e716f6 0x6cc18e8a648dcf) (w 0xa460ed892b0522 0xf841f184510729 0x1dbc47188d301a2 0x1cd43b3876b0eea))) (q (q (w 0x146c32543958302 0x165418880430c9a 0x1d7c377878f0d5a 0x1e843be879d0e7e) (w 0xe540448add16aa 0xe560c0849510f6 0x27fc1d782910db5 0x1b9c0208395149a)) (q (w 0x60424a82411716 0xe560f182f110e2 0x134c213898b147d 0x3e41d98b7c875f) (w 0x104c43f81b3001e 0x23c02c892b0522 0x6fc1cd88291146 0x2a841ca85f1075e)))))) (q (q (q (q (q (w 0x90451e8871092a 0x23c45140f985e2 0x28f401780f8872b 0x6a424740f981f6) (w 0x138c14880690182 0x2aec0e9898b09d2 0x247417888710992 0x125412081110882)) (q (w 0x16745a24069923a 0x1c421f1c61b0dca 0xac415a897d00d2 0x3e407182d3040a) (w 0x280c31f87a280d3 0x2d645b28455140a 0x193430780f98936 0x16543db85c3109e))) (q (q (w 0x256c044887b02c6 0x60424a87cd169a 0x58c5bf8400891f 0x228c414807507a6) (w 0x1b6e0df839b0803 0x2bac5bc825716d1 0x1b6c3e68b4d091e 0x44408482d503c6)) (q (w 0x1b6e0c080fb00d2 0x1dec3cd83050c95 0x6a4323894f0dfa 0x1b9443d80f88dcb) (w 0x170c427864d0c1e 0x2240b185950f6e 0x60424a87cd169a 0x2754274840081f3)))) (q (q (q (w 0x3ec0c080f90803 0x1b9e5318a8e8dcb 0x10045bc87cd0c8e 0x1b6c17582d10dca) (w 0x1b6e03480fb0302 0x19ca372c31f12b1 0x1dae33886eb8a5e 0x3ec0c08401091d)) (q (w 0x123e0c08b788803 0x123c1e6839b0385 0xa4406080bb0352 0x125412081110802) (w 0xcf4532806901f6 0x38c10282d309aa 0x1132034c6db059e 0x814167c4c101d6))) (q (q (w 0xb5c14883cd9546 0x1132200c2f105b2 0x24742608459083e 0xb6415a829d1516) (w 0xb641e682f105ae 0x123e17883cd85ae 0x1b6e1788a8b1545 0x1dee3b883dd0ce1)) (q (w 0x1e6e39a8b430ecd 0xc145ba84b30c95 0x95c12f825b0676 0x28043cd8b5f0492) (w 0x20d42ce864d16aa 0x4bc28c861b0c22 0xd9c4e1425b8302 0xb5c14e825f91d6))))) (q (q (q (q (w 0x81407588ea8967 0x123c12d82d70966 0x96e03482d903c6 0x18bc10282cf1701) (w 0xa3419d8a690562 0x1a416b82d904b6 0x2d2c0ad830284b7 0x8542ce856d16aa)) (q (w 0x127c32384ed0c36 0x102c25e80f9073a 0x144c28888eb07a6 0xd54317828309f6) (w 0xdf4227846506b2 0x3ac14a844d088e 0x12544c082db001a 0x1a4247825b05d6))) (q (q (w 0xedc20540f98302 0x8544a88513047e 0x92c14184fb063e 0x20d42ce8b550dce) (w 0x125428c812f0c36 0x112c21583ea82b7 0x23ac1b389d911de 0x56e0f1824102b6)) (q (w 0x12fc061805d09d9 0x13ec11f85110666 0x29a40078067043e 0x1074226421f851a) (w 0x14441ff84c106b6 0x6fc00884fb0a26 0x7cc202820f043e 0x83e1468a6905d6)))) (q (q (q (w 0x1a424780f902b6 0x3e612d82eb0302 0x21240adc3c50f35 0x146430d860f0b3a) (w 0x11210fc12f13fe 0x87c05980458c8e 0x2a5c22688eb06ba 0x3ac0c0849512ca)) (q (w 0x123c4c082db053a 0x268210fc0f900d2 0xcf40d4887b07c6 0x12540ed82eb14d6) (w 0x114373425b8166 0x12545b080b304b6 0x1a424780f903c6 0x1f1441440458302))) (q (q (w 0x112c42e842b09d2 0x114475836713b2 0x3e4034848f092a 0x14bc3ce4045843e) (w 0x21744b987d080d3 0x1e9207cc36713b2 0x7cc420421f8a5e 0xbbc597425b9302)) (q (w 0x1e7a022c045059f 0x28b41ed806980d2 0xe76297879e86fb 0x28221f1c59d1639) (w 0x252220ec60f07ba 0x11961b38917085e 0x2a62259c3670895 0x1132005c00f0016))))))) (q (q (q (q (q (q (w 0x1f5a25fc44712ba 0x20ec58b479b86ce 0x78c32d812f0492 0x197c2638257051a) (w 0x134c51f86db0882 0x11417886cf0d8e 0x1f3652b86cc8f8b 0x2a8a3e2c0450f8a)) (q (w 0x142c14887d18996 0x25f438882570352 0x1b0c31f869b14a6 0x90417886cb165e) (w 0xf6c36786bb092a 0x209602286c10d92 0x206c43b864d0f9a 0x183c30a86110ada))) (q (q (w 0x1b241ed849f0c36 0x1f1602286c10f8a 0x20ee3888b3d14a5 0x125419e8b7714a5) (w 0x191c4fa485d808a 0x11442e82eb05de 0x5cc51c8a890cb6 0x237a3e2c0450f8a)) (q (w 0x1b043648a6d146e 0x21dc326882490bb 0x1854308856d1036 0x1b24513861b0c1e) (w 0x11543668a3f09a6 0x11436087c5089e 0x20ee0d4883a904b 0x2094243869b10ba)))) (q (q (q (w 0x28fc26984cb0d9e 0x1f1422784550d9a 0x20ec32d4825808a 0x209442eca391512) (w 0x1143e284550d9a 0x11436383ae8f8b 0x1f4447043af8f8a 0x904536865b0522)) (q (w 0x11436482f1092a 0x193431f86c28523 0x183c308856d1036 0x1a6c243849b0c36) (w 0x1b2c59782911076 0xebc17886cf0d76 0x11942a64291808a 0x2174148844f05e2))) (q (q (w 0x1143e687c5008a 0x6160c28656808b 0x2ddc557831d1471 0xd0411984950cae) (w 0x186a148c173067a 0xa4424d848f12ce 0x1a2c23c8b0f0276 0xa4602286830d32)) (q (w 0xebe350812d0e6d 0xa4602282911589 0x352247c52f0d2d 0x19cc35887810256) (w 0x2b1206ac7a70e86 0xa442278b67008a 0x1ec1f3815c8d8f 0x100432b818501f6))))) (q (q (q (q (w 0x57634984950482 0x23340d487d3155d 0x1a2c23c813b02ba 0x2cbc34c86830a9a) (w 0x20a41cd867c82bb 0x57424741858e16 0x1b1c148844f0d2a 0xf4c0c2415d808a)) (q (w 0x3ec56e896b0d12 0xa5416a82d703e6 0x19dc243812b0086 0x1a64349815d16b6) (w 0x1a3c33d86870d06 0x1b1c148844f008a 0x2d3c15f897c8087 0x114021867882bb))) (q (q (w 0x10c1788ac48087 0x9944704043808a 0x239c3df86a8808b 0xa463fa8246830b) (w 0x29bc540820515b1 0x43c36d4401833e 0xe6c4f6468f89a6 0x19d430c86588d53)) (q (w 0x1b1e03f8b6d0cc6 0x814006896d1431 0x92412b833b14d6 0x186c41a856d0d8e) (w 0x260c1208b63145a 0x125443d81910086 0xb640f182d7052a 0x112c21588188323)))) (q (q (q (w 0xb5c0c8836711d6 0x1a3c2008191821e 0x43c16c44018086 0x904200892b03d6) (w 0x166a200c043033e 0x43c1e6459b827e 0x64402143cd8086 0x18620c8c3cd0802)) (q (w 0x42c49443cd903e 0x1a3e087816e8803 0x68c53b86c7942a 0x1f520c8c1910086) (w 0x8ec19f47c5813e 0x1c5c420423b8506 0xfa3e8c059015e 0x32606180c9070e))) (q (q (w 0x1e8c1c3c63f0f01 0x1f4e3a187a70d62 0x149c1d385bb0c31 0x2b3c10f87410a4a) (w 0x190c2a2852f00c6 0x184432687d30c26 0x186c2b6860f1036 0x18e24a887b093a)) (q (w 0x281422a863f0d29 0x18c5b28a0316b2 0x15b440d864d0fa6 0x127430d860f0c22) (w 0x144c28883d30996 0x29a4067801109f6 0x2252031c49510f6 0x222400787c509f6)))))) (q (q (q (q (q (w 0x43c0318981037e 0xb7424a82c314d2 0x5cc17782f105d6 0x260c0cf8191066e) (w 0xc44357400f8086 0x87c29785550e82 0x206c32687d30a72 0x183c30880450ada)) (q (w 0x126c034876b0c36 0x1462031c49510f6 0x1c3c1b3881b0c1e 0x2814223844b082a) (w 0x18c2278a0316b2 0x1254007810f10f6 0xbc40b98043033e 0xc7c42b400f8322))) (q (q (w 0x96c09f816a80c7 0x5ba2a2ca6f021e 0x184e087816b0fa2 0x15421d831f0dcd) (w 0x29bc55e813f02da 0x1fd64c186128fa3 0x3e00780430482 0x27f240cc10503a1)) (q (w 0x2064363820f841e 0x221c11c80c90116 0x10040c882ef0a8a 0xa3402181a3129e) (w 0x10043e84819801e 0xdf424c47d18346 0x111c1ae844f145a 0x21ec0748717089a)))) (q (q (q (w 0x1b1c0b5816f00ea 0x68c40c87d1021e 0xbac17882ef001e 0x3e02184950322) (w 0x10e339807f0ee5 0x2a1a0c8c8fb0ce1 0x90425d437d8152 0x12ee0ce88c68933)) (q (w 0x2aa238bc2ed1515 0xd4c4cd47d183ae 0x206615b8a6a86a7 0x29f2257c4af12c1) (w 0x12c414d481f8856 0x12c625884f68537 0x2bb227bc1830d65 0x77427f46b38306))) (q (q (w 0x20961788aa289ff 0x232a32fca690cbd 0xe0c1a9483b834e 0xe0e0bd858486a7) (w 0x2d1a2c2c19311f1 0xbac373417b82f6 0x21761ee83c290af 0x270a208c3510821)) (q (w 0x1962016c923005a 0x2ac244ac66b08f6 0xa1c52042318462 0x29dc0158840850f) (w 0x43c0b5816f00b2 0x134c0248b669083 0x231e13288008093 0x24aa465c4bb0dd9))))) (q (q (q (q (w 0x10dc25348cd965e 0x5f432c44378912 0x1ec0bb89bc8913 0x1b2c338877f0d5e) (w 0x2386474867891a7 0x2a3a471c17511cd 0x1222474c647063a 0x2092244c8e102ea)) (q (w 0x2aea412c1d7041a 0x23be17888e1857e 0x225e25588970045 0x7247cc1ef12c9) (w 0xbac19e48fb944a 0x23e425a8a970b4e 0x126a137c26f04ea 0xc7c41b492388f2))) (q (q (w 0x249e1ae8926906f 0x1ec366810f0ff5 0x75c58447fb80ea 0x122c06f8a0a92a3) (w 0x2bbc3c040df9156 0x6b40d4878b0ce6 0x3c56a495982e6 0x1dac4638a5692b7)) (q (w 0x2e1422581e301f6 0xf2403a802b0946 0xd9c07c84e91146 0x14e44f048c782e6) (w 0x11fc32688770aaa 0x99418885950b32 0x1d0435788d30efe 0x14e6297876b145a)))) (q (q (q (w 0x6bc463821f003a 0x3c5978ac9034e 0xedc03848c7803a 0x8fc45183c900b6) (w 0x13ac27484e3152e 0x16e1b389d901f2 0x16c038c539043d 0xccc56a81a7035e)) (q (w 0x231c17582ef066e 0x165202dc01d001e 0x239c23f81310582 0x295c3f787410d5e) (w 0x294407d821f0a5e 0x169c19b8aab1392 0x23e425a84eb049e 0xb3c0b9805b03de))) (q (q (w 0x4ac17f405b80d2 0x2bac516421f8622 0x1a540ba86ae847f 0x295c11f852f0583) (w 0x1aa41ca8b88847f 0x2a8407d823f01f2 0x78c0f982b11032 0x233400e8b710646)) (q (w 0xcf41a082570466 0x230a11fc05b1082 0xc8e1fe8a231156 0xc8c199c2390045) (w 0x1b9c0ee828115c2 0x43c3098ad5119e 0xbbc175805b1306 0xe5600e800f047e)))))))) (q (q (q (q (q (q (q (w 0x131c1ab82d11161 0x1a229cc36713b2 0x233c270853900e2 0x2154471407195aa) (w 0x1a5435787710e82 0x3241ae80750a5e 0x3ec1688111098e 0x8e444b83d30646)) (q (w 0x298c0ee8281067e 0x138429c82ef05d6 0x2b5452b8071119e 0xbbc00e800f072a) (w 0x2872038c05b047e 0xd9c57e896306ae 0x93c1168886847f 0x7bc1378341067e))) (q (q (w 0x7202dc05b00e2 0x6b456a407192b6 0x74007805b045b 0x14bc132867086af) (w 0x104c1688888872b 0xcfc29c84c71376 0xf2418f838506f6 0x3e42748a971146)) (q (w 0xd6a168c2eb06ce 0x2c1a1c2c8c912e6 0x1a543a0877f02fa 0x15ac297876b145a) (w 0x37c1c244e18b6e 0xc7c19f8235086e 0x37e4b284b5152e 0x37c0f183950491)))) (q (q (q (w 0xb3c46682eb15aa 0x1384034801d001e 0x2334168812f14ae 0xd5c2a2801d059e) (w 0xc74531423580b6 0xd5c1678857067a 0x8d602d82350c8e 0xb4622588c906c9)) (q (w 0x9d617782751449 0x183c46f884914e5 0x2b5428c89ff169a 0xcfe4ff88fe85df) (w 0x1cfc3c387bd0efa 0x54c2398a5705de 0xacc050805900aa 0xb5452880fb1712))) (q (q (w 0x5cc0d6819f1392 0x9bc19b833504f6 0x217c127807504ae 0x9d447c805b09d6) (w 0x1f4a02dc23503de 0x16542e1884f0c9a 0x4ac3fd823582c2 0x6bc35886cd0ce6)) (q (w 0x1d0c0b981ad034e 0x16c38a800f0f16 0x9240f180de8567 0x213c32685b50fa6) (w 0x5842ca85990b86 0x1fd4366813b02fa 0xbac13287fb0d2e 0xb3c3cf88cd0ce6))))) (q (q (q (q (w 0x1e2c15987810e86 0x37e02d8715001e 0xcc44678333110d 0x43c42085450646) (w 0x224c4bb42ef859e 0x4ec198c1610b2a 0xccc0ba86968667 0x1ac411f87730112)) (q (w 0x1e043a187a30f4e 0x1e2c5ab82ef0d9a 0x23a402d8797001e 0xb3c15980df16ae) (w 0x1f4a06fc05b0e2a 0x213c326860f12b2 0x1f942ca87b70b86 0xcdc0b98aab0d9a))) (q (q (w 0x1d0c3c0807504de 0x1e9c275885f049e 0x9d40f789650f3e 0x24ba02dc0df00b6) (w 0xbac4dc40df889e 0x3c0d38ad4847f 0x2954428812e84df 0x9bc00e42b380ea)) (q (w 0x149429385ba84df 0x11fc07789110aaa 0x213c326821f0efe 0x5842ca858d0b86) (w 0x1d0436583110256 0x14bc3d286950d5e 0x1c40d782b305df 0x5cc02d82c304de)))) (q (q (q (w 0x74007822d003a 0x1d0c0958234845b 0x6bc35886cd0566 0x3c3c581ad034e) (w 0x16c0b9822d0e2a 0x1fd4107825a845b 0x21040b5816f00b2 0xbba107c2cf021e)) (q (w 0x295c16182b30912 0x144c11e8886846b 0x101420383410046 0x8d411ec94f051a) (w 0x8b410782cf00e2 0x8fc531407180b6 0x8b4167807100c6 0x8f406a407180b6))) (q (q (w 0x1e5c4b884730586 0x35602d800f0f16 0x354031823f151d 0x83c00e80710d9a) (w 0x18e02d82cf045a 0x2894175821d13e5 0x29a40f7824f04ea 0x16e02d806304fa)) (q (w 0x18e5658ab70d85 0x322038c411097d 0x1af206ac251045e 0x19920dec1bd084a) (w 0x67448f420f832e 0x8be4068a5e845b 0x8d616d80eb1301 0x1f6a11ec097036d)))))) (q (q (q (q (q (w 0x181430d85410bae 0x1f6a137c263093e 0x14fc2a1850b0ad2 0x83c342427584c6) (w 0x73c0e982fa841f 0x15b44ba41cf93da 0xb3e08288428567 0x8f60b5823d02e1)) (q (w 0xbbe23c830d0161 0x79e13c81e7049d 0x2422199c99d1601 0xfac1e4433581d6) (w 0x66c0cc8656866f 0xcac3e782fe86af 0x22b21b2c5d50b8a 0xda60048369083e))) (q (q (w 0x293a016c0090059 0x284444f438584ae 0x117415243959142 0x12261a9840c886f) (w 0x1c2c4e081c513a9 0x1b1c30944bf86ce 0x14661cc88aa89c3 0xd6a292c39b097d)) (q (w 0x116e22e845b0f2e 0x24a229cc18f0cad 0x65432c4541821a 0x14e433b45438316) (w 0x19bc0ca86928a73 0x15a60ca80128a8b 0x1c7c3308a610e51 0x14ac17c854e8b77)))) (q (q (q (w 0x1aa6487890b09a6 0x245a373c9a3094d 0x24d238ac45d085a 0x1c623dec26d05be) (w 0x1f3e39787290c9e 0x14e23e9c85f0039 0x44c22545398a86 0x1fbe48e81b08a87)) (q (w 0x19623fac00d1441 0x11b23fdc18302f2 0x2b4c36248418276 0x14ea42acaa50d1a) (w 0x5d435e453b863a 0x19da42bc6a30d0a 0x9b4432488782fe 0xf1458d824890cb))) (q (q (w 0x107620e849c9113 0xd5c34681950cd9 0x227e1448a1a86af 0x742e687b7160d) (w 0x22b626f89009143 0xa7a458c17f0cad 0x22400e429f81c6 0xbdc45e8a1a9187)) (q (w 0x221e0bc8886917b 0x187a463ca6f0d8d 0xf6c3be45758aea 0x2c1c36248cd8ece) (w 0xe9c35348cf8eee 0x2b9436248d38ece 0x1012471c1bd0e9a 0x88400e48e984fe))))) (q (q (q (q (w 0xd5c107874c91f3 0x23fe40d8af2841f 0x1a6a3f0c7e10ea1 0x215c44386790316) (w 0x221e0f889ac90af 0x1322480c1e91629 0x10ea484c36d03e2 0x8845c4490b860a)) (q (w 0x24be0d284aa9253 0x9b4433494f8806 0x63c32d495980fa 0x61c366495b8d36) (w 0x219c360495d8f16 0x1ee457149618e92 0x1fee3fd895a92c7 0x256e29885330f45))) (q (q (w 0x259e4d18a9512e5 0xb6c4f181090381 0xb7414a888c92db 0x25d60f789c905b6) (w 0x24120f6c02903d9 0x25de3ca845d1322 0x1b421b1c4df06c5 0x12841b146d185ea)) (q (w 0xd8e0eb84df05ee 0x2b2250c17d0cc9 0x9440d381f10fea 0x8c4217823b049e) (w 0x118c368890f13e6 0x14541da8a07080e 0x134c3e88a2915ea 0xbd44f941f194d2)))) (q (q (q (w 0x1efc568423185ee 0x290c48e425182be 0x1f40b142f785e2 0x142411384ae8feb) (w 0x4b43bf499b8a16 0x2541e9896b92d6 0x404385844b0226 0xb0c1b386951456)) (q (w 0x113c1c1877e812b 0xb0c5158101012a 0xf6c4b540958d2a 0x1a5408080950ee2) (w 0x6a43c48a2b0d5e 0x5cc16181af0346 0x1fcc1bd840a812b 0x134c13e81f10a2a))) (q (q (w 0x14842e386ae83e3 0xa0c59f8a3115f2 0xd8c3ca84e31452 0xb0c3a087a509a6) (w 0x16f40f8438392b6 0x9f451484e7101e 0x1e220f8c36312fe 0xfac0b9844f162e)) (q (w 0x14ac19e854f07f6 0x2cfc51882f5057e 0xa34141880d0ce2 0xe0c514850f0ca2) (w 0x134c3d281f109c6 0x256c161879506c6 0x69c577878883e3 0x262c25f438382e6))))))) (q (q (q (q (q (q (w 0x20a41f6808f07f7 0xa401644e79146 0xbc27484c8805b 0x262a2e3c36706d2) (w 0x14944ad87950732 0x44c47545c78b8e 0x27c2a18459083e 0x228c1b38007001a)) (q (w 0x150e4ad82c30b8e 0x922328c84b097d 0x1c4c13286050de2 0x16743fb86cb0152) (w 0x65c3f1861b106a 0x1a541f6879d0ce2 0x11644c58789066e 0x256c3ca844f08ba))) (q (q (w 0x1d441483d306ce 0x194219bc5c71146 0x171c45183370a86 0x1f6c2b78866866f) (w 0x22413182c704c6 0xb341f18632858f 0x2a7c13285b90a16 0xcdc3b880890ce2)) (q (w 0xf6c2558788859b 0x11ec3bf43e387a6 0xb2c164888c8a87 0x218c09585db11ce) (w 0xf12164c7410d5e 0x10b4168456f924e 0xaec54e42d1894e 0x17aa2e3c90f166a)))) (q (q (q (w 0x5bc0b580e900b2 0x132c49983288bb7 0x98c2a6854905ba 0x1f8e3ca89668e17) (w 0x10bc3dac7b50789 0x16644878a2f0bf6 0x1f44ac87f50f3a 0x12940d583d30ce2)) (q (w 0x1dc43ca87e3094e 0x5fc16f8101066e 0xb244ad845d0d2a 0x1e92164c69502fe) (w 0x12743e48453166e 0x183c28a8ae707a6 0x134c12b825d0b9a 0x2c743ce88670f6e))) (q (q (w 0x1d843c982c70112 0xcdc3b8895b0de6 0x1a540bf82df0202 0x27ea163c2c90f12) (w 0x1aa429582f909ca 0x262c1ad890f166a 0x9fc5148515076a 0x256c3ca84d311d2)) (q (w 0x28ac163801d064a 0x54c357480f8586 0x47c18280ed028e 0x186c2eb858b15ce) (w 0x23c424f83b7024a 0x1e54227898b0f66 0x5fc16f810112b6 0x3c408d40ed8d2a))))) (q (q (q (q (w 0x15cc3808565007a 0x21422884530bca 0x20343fb87c90102 0x17442ea87b70b12) (w 0x5fc16f81010b9a 0x17920a3c26b07b6 0x2242446c45108a6 0x20404282ab01a6)) (q (w 0x16742c587f7023e 0x404478849f0c36 0x23a618987a49123 0x51c5738891111a) (w 0x1d843c9826704d6 0x1a540bf82df0de6 0x1dc4164878907b6 0x22d2493c39f066e))) (q (q (w 0x132c40687c9089e 0x249c19789350baa 0xb7c4ad879506aa 0x1e241ed869502fe) (w 0x249e19b87710592 0xbe42f181f7132d 0xaec1d4845108a6 0x15242848a270f92)) (q (w 0x132c43b880d0a9e 0xcbc49a85d30baa 0x7de1ed817f064a 0x51c44688e915cd) (w 0x262c0fb826b0de6 0xb243c48795124e 0xcdc3b8869505be 0x1d84161895b0a62)))) (q (q (q (w 0x26543a041478f26 0x1a5416f87a511d3 0x191427883ba9267 0xe9447943bb8626) (w 0x185442488771276 0x24ea4b5c3db0c1e 0x289c1d183a90bee 0x17b431184d112d6)) (q (w 0xeec3d245ed87b6 0x5fc13583db15ce 0x1e544c581f70de6 0xb7c16487890f3a) (w 0x14c419b87710d2a 0x1e4c3b082c312b6 0xf4069811a8777 0x57c04080850aca))) (q (q (w 0x17443db85890fee 0x17b42b983bb0b9a 0x4043798453028e 0x262c0fb826b02fe) (w 0xb243c48795124e 0xcdc3b8869505be 0x1d84161895b0a62 0x2b9a069c79d0f26)) (q (w 0x127c448861b0bae 0x7dc133826b01a6 0x1e741ed89271316 0x1e4c3ca80b3101e) (w 0x14c44ad86f30ec2 0x5fc16f83370ee2 0x28ac16487890d2a 0xaec17c40d38586)))))) (q (q (q (q (q (w 0x243c59a89010237 0x14541e280ed06ba 0x166412b84d30bf6 0x25643fa88670f3a) (w 0x34c338877b00fa 0xb243c482c7003a 0x256c19282df02fe 0x28ac08083370ee2)) (q (w 0x1dfa069c6950586 0x51e24e80ed88f2 0x1e9419b877107ba 0x171c1e987b483ef) (w 0x7dc3c4845d12ee 0x16643db85fb0c1e 0x256c03e817d02c6 0x1a5408083370ee2))) (q (q (w 0x1b4427d8b3e83ef 0x28a41ff835b1316 0x19c41468953080a 0x1e54269836303ee) (w 0x1ad20fbc2c312b6 0xf1420d804d010a 0x213c2fd846d08de 0xd7418785950b32)) (q (w 0x44c222812d019e 0x11cc459842d0efe 0x108419184a70d5e 0x10241ad81af1132) (w 0x1dc437987610f2a 0x1d4c0fb8695066e 0xf4c1618a2b01a6 0x27ac44380c8809b)))) (q (q (q (w 0x19c403a8089003a 0x17cc2f48396858f 0x11e422985dd0b42 0xf0c513849f0902) (w 0x1edc2fd860f078a 0xb260c081630b32 0xc3e0d48b390129 0xedc3c482c9058e)) (q (w 0xd4c026839f07fa 0x1dc43b0879307a6 0x1e7434a8101066e 0x2ba43388a2b03ee) (w 0x34c3a982c312b6 0x354118404d8f4a 0x744f58341110e 0x1d4c3ca80750112))) (q (q (w 0x84c4bc42318ce2 0x267c19c40238046 0x2cfc17a86d10a9a 0x2ba43ca802314f6) (w 0x1532011c2c312b6 0x2cfc17a86d10d6e 0x2ba43ca80230502 0x1d4c33882c312b6)) (q (w 0x6bc18787888047 0x1e743d2804d0046 0x28ac069875303ee 0x1aba011c6710586) (w 0x8c40d480950a86 0x744f5825303d2 0x16743fb8b1d00ea 0x6041ed849f0c36))))) (q (q (q (q (w 0x8c227845d0f12 0xcdc3b8895b0ce2 0x7dc3ce86950202 0xb0c51580d30ea6) (w 0x2d413480648047 0xd8400080170172 0x17942d085790bd2 0x51422884530746)) (q (w 0x1e240d9849f144e 0x2cc34a87610f26 0x207c4a3400187be 0x5e22e84450896) (w 0x1abc41b853b167d 0x1e240008a270a86 0x256c3ca8901002e 0x1edc307857d0166))) (q (q (w 0x17ec1e2835d0786 0x4040be81630b32 0x8c1ef807d0d2a 0x34c3a981f70f3a) (w 0xcdc3b882c31456 0xb343788aea8003 0xd74000871304ca 0x58c2cc85fb078a)) (q (w 0x2cc03e83df02fa 0x1d4c0fb879d0046 0x40419b877101a6 0x634a82c31456) (w 0x1dc430d80ed144d 0xb7c4744017866e 0x41c2f540238d2a 0x67c4ef816f021a)))) (q (q (q (w 0x15942148602809b 0x186406c85550292 0x1dfc3a0846d0622 0x41c09285eb0082) (w 0x1d840b7816d021a 0x223a05ac0010de6 0x13c41628565111a 0xc444b4861901de)) (q (w 0x34e30c82cb090e 0x19c403b877f0e82 0x206c32680b5012a 0x121c24e860f0c22) (w 0x8c3a9804d0d5e 0x175c2c585910ada 0x1bcc3b08793002e 0xf6c03a80010d2a))) (w 0xbc3370ee2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10604134455),(2,14794586003383372562438),(5,1026919682631073959),(7,106115153797167),(8,1026919682631073939),(9,657604719695413264),(11,309519468376605125717191155718),(13,91284746309640615218200616),(14,1425454),(17,11806479219804059656224),(18,13423141001),(19,7674741838959682371724),(21,101167351849095),(22,1171591),(27,9187528012229667905686),(33,9150512881256066572303),(34,34155991763778151293124625),(36,9187564041576979636407),(38,869282149794168946),(45,16644579511),(49,86871888060443),(52,16644964464),(56,74961665903322865249468560),(88,37783396411922745173442592),(90,34714522342970133797227224418321932765313238278150),(100,53198934889708114599313542),(104,309514329630138465305336471574),(105,10491712741873227663538000956057837570539463867571353350193102716860973062),(106,435807790716392139002450395270),(109,127242468005662085500534803),(110,66498742218955219549765772),(111,10067058771),(118,68727127941213),(119,703177750965524787600633831443),(122,309514329630174497402702397472),(124,136355549823183),(141,1103487474238668968),(142,616566981956874076480680189984),(144,72846340947973834312122568),(147,123615100178952994481725446),(148,1012654900665982928595003260938),(151,927828394320977935),(153,117570471193471488694116358),(163,12987070840523618648096),(172,1445708812606111776),(173,55501070103245936139949264476014116878),(174,616568195125877223662843969680),(189,3579078221848289452046),(194,10552240204141474078742),(200,927820695726317583),(222,105563720261665),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(230,14905419600110310195234),(231,9150449852303505703046),(232,95117554827398),(233,99515601338502),(240,3579064710499651502097),(242,1324087979945549830),(243,1085468127255675049),(246,824254950485975175),(248,8892199925674911957047),(250,819750800968704134),(253,1621361843598065703),(258,12081062034),(259,1017922379652120710),(261,7121294492848293650486),(263,123158188392481),(268,1342097980676988938),(271,11585118260681968443421),(277,1026919682966642856),(278,6752224489640446550161),(279,15827815375332908326944),(282,116010759012502),(285,1085495066498539680),(286,67706930236360894685855894),(287,869295345544462493),(289,1059696320886729280101571313679),(290,1288112508703596570),(296,10552240221733660123158),(301,100615381467274),(303,13892763794),(311,299615645240530850851462701088),(314,36574175408367542557073440),(323,869295344739156113),(327,7084382987553988771984),(328,14508844018487257410519054),(333,33853944681719847509622818),(335,12416606359),(336,16443408564),(338,16711983320),(340,114859759342597481028821024),(342,517249969341432039186687935647780430217282),(345,130872714015405558066536474),(350,123708816728209),(352,85769557647391),(359,7637776301465502171283),(360,8412728726289130979478),(375,37783396411922195417620512),(379,9187451442238298972310),(393,123617277192009961460531234),(401,8412728722437417648273),(408,2535585954170733696622377113436174),(409,29231426707906249435325580566021436396928479019040),(410,116010826260627),(411,13892468791),(415,39881018406481879554240489490697412630),(422,297140067504077441804152619062),(425,16711819465),(427,123154966519841),(432,179225227747334),(433,136905372475561),(434,1059731987518848873676346228762),(436,13892763783),(437,124258706972807),(441,8412728728488490205391),(444,12986944725439260139545),(445,1712329),(446,932341339932188702),(447,1932159145617358880),(448,136905372598448),(449,7139886074005683013132440602107921),(450,96218408640561),(451,7708172398804647232075067671666717),(452,131957033476281),(454,869295894964723857),(458,8412728721340858810515),(462,136355548913776),(467,12765583798204147130397),(471,85765799534619),(476,16443449524),(486,37782326473739374294351901),(491,13577366650333038239821),(497,7969714078462652325967),(501,1085492868750647503),(503,1026944424327389391),(504,1085495067505270953),(505,1026937277300465809),(509,9187505483235541991558),(512,824246703410520199),(514,132504641470609),(519,1080987069898670224),(520,1008923428546789520),(523,1932097572362125344),(525,1522279351851835410),(526,240188175867049786649616719886),(530,86867928686625),(531,136905372590285),(539,16711983329),(541,56826155070416369027793036),(557,1013429227398725752),(561,1121521666642092236),(562,16443441359),(564,544757697290793402271590924428),(580,9187559527530716823696),(583,16643940376),(584,12987016787981636993041),(585,14832705692),(588,1080969473349263407),(592,7084198277837396107289),(599,36271648728982117673140258),(600,37480722217142522764345388),(601,14497210518),(605,87421711687819),(607,118761148465286),(614,1945599024791339022),(615,7627077364375599745621268613234728),(616,1621361843598065704),(618,103916131229862),(624,6752292045284460085382),(627,9187505483235407831174),(634,96218408804491),(635,2398346971400487747601),(639,9187564032779745624237),(640,131957301805228),(642,34156139369260888915304480),(652,1026944424662917323),(657,15570616391),(658,118761148997766),(660,13724918087124272185396),(662,16443138194),(666,224308426063926),(668,85771571175457),(670,1085495068646047889),(672,87971601719431),(674,1080943082922844193),(683,96768164479022),(684,14351864145614343323654),(685,37783212016548400826384464),(686,163424406938721689829441093638),(687,118759269515411),(688,117269494144196338226946082),(689,14942159955973048975366),(690,15089733908562725388294),(691,15089887040847405711394),(692,44131105699797613446176793),(693,3514655),(694,3547451),(695,12323397862743259406350),(698,2957581),(699,828762947891486858),(702,3481873),(703,3547409),(704,14499591230488700059682),(705,819742003734659211),(706,4612122915974116999197),(708,3449113),(709,3547417),(710,3416349),(711,9187564041576979857568),(712,3547421),(713,3023135),(717,932333094467510411),(718,3547423),(719,14647165183078376472610),(720,14499591248083033849922),(721,219910379552822),(722,222109402808374),(723,8412584596255769239727),(724,3186983),(725,3350823),(726,34156139337730741036646417),(728,8264857495984155508782),(730,3481903),(732,34155991687194967395319822),(733,911196412064095052748571549750),(734,1085463728873529489),(736,3383611),(737,3416379),(739,136905372664019),(740,3350845),(741,80273610948675),(747,3547457),(748,3187015),(749,7785246662467051896946),(751,3285319),(752,101167351906343),(753,14942313105852063088706),(754,15052993570294320398402),(755,711649014735487006),(757,80273610948722),(759,1080944184179867760),(760,16711803081),(762,23576857725373137717116934),(765,3481935),(767,3187027),(768,1116972981198831736),(770,34155991763778153507848224),(771,10551893412126692425745),(772,3514715),(774,1292566082363998234),(777,6752292045284460068998),(779,279807093454708262015361998880),(780,11585118278274758623261),(787,111526764432600378628030481),(790,34458075586179676921987090),(791,1026919683100868776),(792,57491443542417847953778846112267059206),(795,114363102503110),(796,136352328261805),(797,11806208973589243494429),(798,23879015370781403396653070),(799,940939013525403965817992208413),(800,1292583126337929242),(801,3449209),(802,123315045737123898500644930),(803,106114483200145),(804,1292601819780579388),(805,14020088509750865256508),(806,3416445),(807,309519165813032273038830600224),(808,118761148506250),(809,1945623766286172220),(810,1504311682318065678),(814,13960339661),(815,1121528813937164464),(830,80273610948632),(839,100616052662414),(846,15571108047),(852,75264524619586471466631350),(857,2398328957001978265617),(867,824246703410528401),(872,1121515068766822581),(873,118761216139399),(875,819735405792378934),(877,1121523863517585558),(879,864771402066083904),(881,1103507267192979656),(882,8412584596254762442891),(883,8412728726288392781981),(885,136349106462736),(886,1008886590141939808),(890,10470252679),(892,87971601760271),(894,98967590600828),(896,123616834470152191827386402),(899,932333094467453073),(900,14564352146),(901,616567892008618259864667783215),(902,869298094524833937),(903,12765561280206010277917),(904,1121502422705299616),(906,1121520017106182351),(907,1121523862846480534),(949,16644177936),(957,927820695726727249),(973,1026940026280861838),(980,8264925050529462878257),(981,1639378441399271468),(982,114363102478351),(983,864786795631353905),(984,12322934001327489499206),(985,125359158403281),(987,3383583),(988,2629919),(989,1292568831210160160),(990,279805883901577738493769228305),(991,10551947470165694996502),(992,1292568830941724704),(993,1008859099196284955),(994,1026934525165486219),(995,3383599),(996,12986944725439260139551),(997,29319698112917294823981070),(998,16644292638),(999,594266228819058088618557308960),(1000,16711688361),(1001,100616723611694),(1002,125358218330254),(1003,8412692695292820635790),(1004,1085491220020134095),(1005,11806425149669892284448),(1006,1080949679992873053),(1007,1292559484488859662),(1008,8855301932278463569979),(1009,123709890470002),(1010,10551947470165694996494),(1011,86441775180659589822799886),(1012,1008911880251637793),(1013,1013423728900579470),(1014,1013406134097330321),(1015,616567892008933556375046553744),(1016,100615985512590),(1017,132506722082992),(1018,10551893412126692392977),(1020,19647258443765338347929626),(1021,711654512695713825),(1022,19647110820272602746191886),(1023,1292559484488826894),(1024,14508844000472858901004302),(1025,127558516924591),(1026,19647258394216945615552526),(1027,29319845686869884500361230),(1028,1715924790516776992),(1029,869298093987979421),(1030,3514721),(1032,1445708812874547232),(1033,1085491219751575712),(1034,1292586425543950368),(1035,14094090375),(1036,103916131229846),(1037,3383643),(1038,2892123),(1039,8855450582408893153424),(1040,2580767),(1041,4612208486017445355549),(1042,1121502422369706153),(1043,869295895233167516),(1044,13960339658),(1045,1080994216724144288),(1046,29319845722916825407553568),(1047,716150961873731630),(1048,932356186829086879),(1049,106115020226720),(1050,3547439),(1051,869290946961080477),(1052,100617260753046),(1053,1013416029701955726),(1054,14315123807345938333762),(1055,1589797059895279630),(1056,12765561280206010277919),(1057,932341340804694166),(1058,16644571200),(1059,19647258394225192422604814),(1060,3383631),(1061,14496686215),(1062,1445764887162249230),(1063,3416411),(1064,13960339598),(1065,2744607),(1066,123155906691105),(1067,105563720744993),(1068,127556637876399),(1069,62871780463815627174445190),(1070,12322861933837510909966),(1071,100617059385486),(1072,85766269542459),(1073,85769557909565),(1074,96718234826095206831693841),(1075,19647110820264355939139598),(1076,136903694672041),(1077,1085495067303862445),(1078,118761551216787),(1079,1080959577744744497),(1080,16711983288),(1081,86441553675605619815735313),(1082,72543814295617704243101838),(1083,3481969),(1084,1914091971019407408),(1085,15033663581),(1086,131957301846188),(1087,1080987070167130256),(1088,788217906391629969),(1089,11806208971939372072977),(1090,100067437764751),(1091,96768768483463),(1092,827035228701664509740657795086),(1093,1855518784631537696),(1094,123314123386405014953541657),(1097,4612203982417885093917),(1098,702640713217318928),(1099,68009751991583458383241356),(1100,8855450584058294812829),(1101,1080943079768596527),(1102,136905573990505),(1103,1121528811319795872),(1104,97022716900882642953830431),(1105,13893189774),(1106,7084252354570109820987),(1107,14094229639),(1108,1026942225169875094),(1109,125359426838732),(1110,1121528812863414441),(1111,1013416029702013070),(1112,648554082684100624),(1114,1121523865866666196),(1115,41376602678799061265625369024492331040),(1116,136903694680169),(1117,136903694032953),(1118,1121515067424448672),(1119,96218408665227),(1120,1085491219147604166),(1121,95662813470735),(1122,136904768684244),(1123,824246703410618513),(1124,123709555318944),(1125,67705712670180088998838368),(1126,1080977166776877137),(1127,708169408146739452767197585440),(1128,1013397337668722827),(1129,104579684157838665634660411),(1130,98967590600818),(1131,1932094823784398874),(1132,1657452763560935472),(1133,136904298872982),(1134,11806479192865420607517),(1135,34155991763780352463994912),(1136,1121528811051483317),(1137,123158188507169),(1138,116009685147786),(1139,10551803340134145040406),(1140,11806479219804059664416),(1141,14094557334),(1142,118761148563591),(1143,9187564022333110149301),(1144,29319698112917294823981078),(1145,13577312604388730871887),(1146,132506319249577),(1147,1013428677173059743),(1148,11476754478),(1149,101167352119342),(1150,132505111232621),(1151,12802549347244810297376),(1153,79171347521552),(1154,136904298954960),(1155,130307229155533),(1156,15168036999),(1157,54407565547911713609842749),(1158,124257230577833),(1159,136905574195416),(1160,12765709898993713274909),(1161,1121502422369616022),(1162,29319698112943135964528654),(1163,14497235151),(1164,136905372827856),(1165,24181431293125797785845777),(1166,1121530462130938039),(1167,824246703410593939),(1168,19647258430245742634549270),(1169,12987070831177367224352),(1170,1026944424058912928),(1172,1022417732472496279),(1173,72542670448848202592682128),(1174,1445724207648178236),(1175,1013428677374107793),(1176,134704671662287),(1177,1441214557283868704),(1178,34155991687204313848217632),(1179,6715331001493094449206),(1180,29319808829428677921341469),(1181,12323893258702270578760),(1182,309514329630138468605683433504),(1183,2744641),(1184,136354476007629),(1185,819708462119526429),(1186,11806461196059701379097),(1188,14497251526),(1189,1558361475721682970),(1190,819690869933482013),(1191,1013428676904345745),(1192,101167352111273),(1193,1085495067505336465),(1194,8296332496021207130562548075782162),(1195,869298093987963025),(1196,279798327561762279809043578897),(1197,2031671),(1198,9150593953745940783137),(1199,75264044999739703767072925),(1200,4178651795082777512440015679045646),(1201,10588940040805330313248),(1202,1117024664151195814),(1203,125359426871453),(1206,6752310067930112245898),(1207,9187505493131415257245),(1208,1085492869623152800),(1209,1769673),(1210,453138950417373309717425946650),(1213,14496817287),(1214,1121502422705299632),(1216,100616455241874),(1217,12282224775),(1218,16711753878),(1219,100953275647418391828496463),(1220,1085492868750647441),(1221,136904500256972),(1222,14497013895),(1223,1121523865866707160),(1224,1121528813669032152),(1225,123615100291544634567647238),(1226,11806479192865622130720),(1228,11806479192865622065184),(1229,61146921975057198405520127935715278882),(1233,1026944424931295389),(1234,8412728726288929980573),(1235,11806208973589042167833),(1236,122105197422654854925770786),(1237,819754099772031030),(1239,122408351372412926619615298),(1240,932356186829086859),(1241,1085463728604979342),(1242,1013397337870123150),(1243,1013430876330262673),(1246,10551947455322220896270),(1247,1360178899908419598),(1249,116011765514386),(1250,98416425255046),(1251,16616688737389691836617105506075492358),(1252,101167352111254),(1253,6752296548333794738314),(1254,11806208973588706598929),(1255,67707557569739948162424879),(1256,87971601817747),(1257,87421308977176),(1258,15168299174),(1259,15369437304),(1260,1876175),(1261,15570952358),(1262,136905372745894),(1263,720663362090942603),(1264,13577312602188029493265),(1265,100617260753031),(1266,927828395126538267),(1267,12987070831177165439005),(1268,7600923336362504347663),(1269,797233348962942992),(1270,828762946549137542),(1271,68915892971992665942253714),(1272,788217906391597191),(1273,8412526042313250930856),(1274,810742502202261534),(1275,864790096045736000),(1276,7084337941660231131200),(1277,101716571013289),(1278,824250002012627091),(1279,1080977169931051089),(1283,8892375604000980631728),(1286,824246152782233734),(1287,824254949143756935),(1289,1121530462130987175),(1290,824246152782291087),(1291,510083890325488161882828259462),(1293,1121502421899878560),(1295,6715263390865646919705),(1297,1026944424327389329),(1298,101167352119471),(1299,12987016787981905813536),(1300,136905372827824),(1302,16644685902),(1303,8892357587952868196564),(1305,2434171422716610500231499920662534),(1306,9039931540541940572367),(1307,86867928915998),(1309,1013423729169260689),(1310,1121502422369714342),(1311,1121523865061171383),(1314,15680241426590918377489),(1315,1080981022584717456),(1316,616566683673612449276073984144),(1317,1103483076057931942),(1318,4624867290104531573915252033724550),(1319,96768768655499),(1320,101167352152230),(1322,8892344068353730928655),(1324,8855364996965891448886),(1325,7121262966551994310710),(1326,7600878300365559554063),(1327,12987016787981637378080),(1328,13577312602188029632529),(1331,114912791191690),(1332,16175112368),(1335,824246703410618515),(1336,7084252339176946802713),(1338,7121168378859754864656),(1340,788217906391654539),(1343,673463562802440916150167601159),(1345,1121523863249158325),(1346,8265069165717538734161),(1350,101167352135855),(1352,62266173752288553118916752),(1353,96768768712870),(1354,1026944424931434653),(1355,124806650757288),(1357,8412526040113757872262),(1358,16443400372),(1359,927820695726858321),(1360,101167352135827),(1363,136904768422068),(1365,101167352111263),(1366,1121521114201645228),(1368,1026919682631098536),(1369,927840490828922958),(1370,828762948898177171),(1371,85765866643483),(1372,10552240204141474078734),(1373,136905574195384),(1375,12214755418),(1376,123157517066336),(1377,2031798),(1378,2031640),(1379,136354475171936),(1381,711654509138894875),(1382,16643940442),(1383,2031706),(1387,16643940410),(1389,101167351980083),(1391,12322780866295170981919),(1393,11806425149670160719904),(1397,23878056036510077672480790),(1399,106390084321065885076029457),(1400,20771215915288153484462596383238602758),(1403,1418650926796947470),(1404,1121502422235340957),(1405,8412728726289198088337),(1407,15200626080674470035473),(1409,136905372336301),(1410,13577312602189237706800),(1411,86441553765684210439553055),(1413,9187505493132220924064),(1414,75264524628598619060306077),(1416,136905372442797),(1417,1121524412534620214),(1420,833262149673730190),(1422,10551893420373096783894),(1423,824254950418817166),(1424,16644874355),(1425,8412544060560386654376),(1426,7600923328665922953231),(1427,8265136755452319170704),(1428,1080949679992610877),(1429,1080949679992332315),(1430,70424098393610353373347857),(1432,100616455241785),(1433,6491118844266153468700924303376398),(1434,136905372663992),(1437,819705163584626715),(1438,1121502421430018193),(1439,1026920782679605416),(1440,10551803340134145040398),(1444,8782877617357913024862267493269518),(1447,1080963428250927248),(1448,927828388549615631),(1449,8855364976073895190575),(1454,128107198865558),(1459,1121528812863496375),(1461,1121528810715914419),(1463,1080949679992872993),(1464,103916198355110),(1465,6789212565475876470904),(1473,8321753115),(1475,8117414155483744403483),(1476,124806851911818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395609,get4 s2395609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c41980d5167d 0x8c3a989eb0fa2 0x3b424e861b0bae 0x1e40438671003a) (w 0x256c3ca8017002a 0xf6c03a80010586 0x1d4a00bc3370ee2 0x5c3d240778f7a)) (q (w 0x23dc24484aa802f 0x29242658077034e 0x1dc43ca80b307be 0x140c0008695066e) (w 0x256c00b878908ba 0x1d4c41584ec80ef 0xc440b6870b00be 0xe3c27a87130e82))) (q (q (w 0xd7426084bd0782 0x41c35784450bd6 0x263c21c89a3085a 0x129c3d28a230646) (w 0x6944a783e30956 0x11744bd80770ce2 0x256c3ca80170f12 0x140c00083370ee2)) (q (w 0x21c389401780ea 0x32423f89eb016a 0x41c2f580570efe 0x1abc0b7816d021a) (w 0x1d4c3e8804d0346 0x1dc44ad87a50046 0x175c03a8001066e 0x213c2fe856d0b22)))) (q (q (q (w 0x19c400b85f90c9a 0xe0c23f80b48047 0x183c326856d0b22 0x1abc3d280791092) (w 0x21943a98075009a 0x1a542fe85d70046 0x400b85f9109e 0x5e3bf83370ee2)) (q (w 0x11ec3c4845d094d 0x8e4ad84730efe 0x19c140808b0185 0x1b440838b3f0bd6) (w 0xd6c2068323007e 0x12ac4bd88bd12e6 0xb0c3ca845d11ee 0x1de4ad8001066e))) (q (q (w 0x14a420d85ff0c69 0x1554077829701e6 0x4c430c83a70292 0x19343d287410622) (w 0x18442c8856d1036 0x1e24513861b0c1e 0x1dc4298877f00ee 0x8c2818695066e)) (q (w 0x1e632a84c68047 0x237c30784cb1092 0x1dc3c4847915de 0x202c13288850efe) (w 0xc7c3898671153e 0x1f4459f88370c8e 0x1dc416187950f4a 0x13400b8503066e))))) (q (q (q (q (w 0x401186af15f2 0xd7c316402392b6 0x34c2aa80ef0846 0x1e943a08311074e) (w 0xf141e183930722 0x15b4424881b0c9a 0x183c308858b0b22 0x1e4c23d8a270c36)) (q (w 0x1a543b886f30ec2 0x19c40cf86af002e 0x1e2419b81a3153e 0x1dfc0008023034e) (w 0x1e2422e892e802f 0x1dc41e98a9f07b6 0x95c02b80c88047 0x17ac49a808b11a2))) (q (q (w 0x263c08384cb09b6 0x69425584a70646 0xb7c19b80230f2a 0x25ec34a80170ea6) (w 0x136000895b08ba 0x9b449a84cb1491 0x1e5422e804d0ce2 0x5c3a982df0a06)) (q (w 0xcdc00080230d2a 0x11e43d2404d92b6 0x17544068a27012b 0x1e2419b877f0ee2) (w 0x24cc3a9404d809a 0x129a00bc04d002e 0x1e24357845d0fc6 0x1360b981990316)))) (q (q (q (w 0x1d4c0b9850300ed 0x256c34a8017009a 0x2cf43238b3e80ef 0x63433886af15f2) (w 0x1d4c03b8789032e 0x256c3ca8017009a 0x5e00086950586 0x1e943bf847903e1)) (q (w 0x13600b879d0002 0x1e7423c811d0e81 0x1d4c0cc895b002e 0x1dfc3d28695009a) (w 0x8242718a28809b 0x25c40d382f90d52 0x2cd415d8991116a 0x1343c4845d121e))) (q (q (w 0x400b879d09a6 0x63ca82c312b6 0x1f1c00bc8491111 0x6440ca832f0b9a) (w 0xa141e987130ce2 0x28a448c825704e6 0x1f6434a877109f6 0x1d4c16e82bb11aa)) (q (w 0x153c48788ad1322 0x4395879516ce 0x2652026c45d09a6 0x247203bc7e50f72) (w 0x20a40d883ef085e 0x245c328805d011e 0x1174000872b0f2a 0xfdc23287ee816b)))))) (q (q (q (q (q (w 0x43958367079e 0x269205ac0b508ba 0x34e22e87950be2 0x35616e84cb1269) (w 0x245c217854d0a92 0x9b406983d307de 0x6b40d587530ce2 0x1e743ca8173016a)) (q (w 0xfba05ac45d009a 0x2d425384ab0e2a 0x23ea05ac79508ba 0x23ea069c2dd04ae) (w 0x1c4a06cc25704ca 0x25f45128b71137e 0x3be000872b05e2 0xcb457180d30655))) (q (q (w 0x3ce0bf869481a7 0x5e425387e30d5d 0xc64402410182e6 0xc8c3f180fb0d5e) (w 0x129c46487a50912 0x1dc404487950956 0x1343ce8263016a 0x526365845d0202)) (q (w 0xa9c18a82e50acd 0xa420d9c80510ce 0x15941ae863d00a6 0x3fc07e844b024e) (w 0x1a5404481b301f6 0x1e4c3f180538d5e 0x2d43b886f30ec2 0x14d4026879d04c6)))) (q (q (q (w 0x117408080010a6e 0x1e4c02941278d96 0x2d43b886f30ec2 0x14d4026879d04c6) (w 0x117408080010a6e 0x88c19640538d96 0x175c41a85670036 0x24d431982e105ca)) (q (w 0x6e2d5826314c2 0x2124225835d12a9 0x1acc2e680fb01fa 0x132c2a782dd065e) (w 0x6ac34a86710036 0x49c48283d300a6 0x117429a81010292 0x1bcc3b0879304c6))) (q (q (w 0x1343ce85370002 0x6e05a87710d96 0x1fd2029c45d1491 0x16744e4810181f6) (w 0x298449a863305ba 0x19c454f80530996 0x1e74000872b0f2a 0x2d43b886cb009a)) (q (w 0x14b2093c01b003a 0x27242a682d50212 0x4242af414983de 0x293c12785eb12da) (w 0x23520d9c0010e56 0x49c0a4827105da 0x263443481b304ae 0x6c00e81ef08ba))))) (q (q (q (q (w 0x153200dc0010e56 0x6a093c2ed1496 0x166200dc6cb01e6 0x152c0b184cb148a) (w 0x27ac15a807d02fa 0x294451e80fb04ae 0xbc40f789c9144a 0x3ce000872b0ea6)) (q (w 0x152c3e384cb15fd 0x3645a7815d01de 0x1cac178879d0166 0xb0457540ef8002) (w 0x95c0f1881901f6 0x1c441a0823f09aa 0xbc40778671035e 0x1a5407987130112))) (q (q (w 0x6c000872b0ea6 0x2d43b8804d0f3a 0x8cc46a40ef8d96 0x6bc14387110682) (w 0x40416c41e985e2 0x16e431981e30b3a 0x28fa080c08913c2 0x40608084cb08ba)) (q (w 0x19c454f80d902fa 0x3cc38980ef03d2 0x6c3a982f10d2a 0x1343ce80010e56) (w 0x6e05a87710d96 0x132c2608b311269 0x1d4c338826d00a6 0x5cc0d381a50046)))) (q (q (q (w 0x112c22382d106ce 0x1e743ca845d021e 0x6c000872b009a 0x24d40ca86948037) (w 0x16e2011c26d05ba 0x27240f187130322 0x1cac136802305b2 0x8e54f86710002)) (q (w 0x7bc38981910491 0x136000872b03c6 0x1343b8819100f1 0x212443b8a610996) (w 0x1dc42e685d30f8e 0x14e338826d153e 0x1d0417f81310efd 0x211c0f182db052a))) (q (q (w 0x1d405481670e26 0x17342e080010e56 0x1abc4318173065a 0x1c4c3b581a104c2) (w 0x2a404c80a50bb6 0x1d4c3ca87d511d6 0x4395810f00b6 0x138c28840b58036)) (q (w 0x13ac40140ef898a 0x1e74029801d13f6 0x1d4c108820901de 0x43c16c80b500b6) (w 0x3ce000872b0036 0x1c4c0d286f9108d 0x1d4c0f181ef009a 0x4395810f00b6))))))) (q (q (q (q (q (q (w 0x1b1a05ac0b50036 0xbea0c8c1a513fa 0x64416c82af01e6 0x17343e380b505b6) (w 0x43c34a82e7065e 0x4395805b0ea6 0x285205ac01b0f46 0x5ac33886af027a)) (q (w 0x5cc0ca818b02de 0x16c3a98695016a 0x6c000872b021e 0xabc26b89f2816b) (w 0x2aac16d80ef0c72 0x9843ce801d03de 0x16c3a9879504da 0x6c000872b021e))) (q (q (w 0x281c3ce40ef84ae 0x113413184570982 0x6442ed8713088e 0x19c40d284010fda) (w 0x1d4c3ca825701de 0x4395810f00b6 0x29bc43140ef8036 0x184a079c1a50d8e)) (q (w 0x64600489fd03de 0x5bc0b5805904b6 0x3bc05a80f3021e 0x1cac00d805b0ea6) (w 0x68443140f38002 0x1d4c07780b501e6 0x4395801b00b6 0x17344ca87a4816b)))) (q (q (q (w 0x2d436581830f6e 0x1d4c34a82e70e82 0x1e8c000872b00b6 0x2b458c40ef8036) (w 0x2400688eb05f6 0xb6c4c08235055e 0x1dfa079c1ef1392 0x60c079871310e6)) (q (w 0x1d4c3a080b50d96 0x3bc000872b00b6 0x1dfa079c01b0ed6 0x3bc07980fb0f7e) (w 0x1d4c3b581830e82 0x4395801b00b6 0x1e72077c0b50d96 0x1ff412b82630a7a))) (q (q (w 0xd9c26087710112 0x2d4365817f01de 0x1e8c02d875305ce 0x6c0f7871303c6) (w 0x144a079c0010e56 0x95c131879d09f2 0x7bc389805b0ea6 0x288c45580010e56)) (q (w 0x112c3ca80ef08ae 0x7a600d869501e6 0x1d404487d50ee1 0x5fc3ca81e90ffa) (w 0x1a5417380b50d96 0x78c3d1805b0ea6 0x1cac00d81ef0e26 0x1fac3b841e98002))))) (q (q (q (q (w 0x218a0f8c0750112 0x32e06581f78356 0x32c02a81f7112d 0x1014203832b004a) (w 0x98c3db879d0b9a 0x7c43fe816304ae 0x7a407d81090bd6 0x7cc0f5871301e6)) (q (w 0x5fc07781e303de 0x1a5417380b50d96 0x4395805b0ea6 0xcaa065c01b0f46) (w 0x26f43bf40f390c6 0x1abc07985cd0f6e 0xb9c05a86cb02fe 0x4395805b0ea6))) (q (q (w 0x25c2079c01b0f46 0x1e5407981ab0fc6 0x12a20f4c69501de 0x3cc07781ab0fc6) (w 0x15bc0b140f38d2a 0x720fbc7b71092 0x7dc2e687db0366 0x2f422b87711096)) (q (w 0x3cc1e98a2307ee 0x1e5403a81e90f3a 0x2d4365817f01de 0x16c3a9869505ce) (w 0x6c3d180010e56 0x95c2ab40bd8196 0x7dc2e6832f0fb6 0x288c1fb84570ee2)))) (q (q (q (w 0x7a4079879d07a6 0x1b2c0bf80ef0f2a 0x1d4c34a82e7016a 0x1e8c000872b00b6) (w 0x3ce05e80cb0036 0x2240f883670ee1 0x96c14e896c8367 0x259446a82211712)) (q (w 0x217c129827f04e2 0x3cc0d9801d163e 0x439580cb017a 0x3bc05a86cb0036) (w 0x2f6084886c816b 0x1cac00782630ea5 0x32e05a87890002 0x18a424e83a90a11))) (q (q (w 0x23b2077c3e10c1e 0x1e543ea40f38222 0x2243b880750367 0x1d8451941e98d96) (w 0x3ec0af80830de6 0x1cac0078753030e 0x1d0405a87890002 0x1b2c29b87b703d2)) (q (w 0x89c45c850683d3 0xb7417082e5039a 0x3bc3ed8ae30bc6 0x1d843c985cd0c52) (w 0x1cac00787530de6 0x3be05a87890002 0x174c0fd83e110f1 0x1564197861d107a)))))) (q (q (q (q (q (w 0x3f407f8117009e 0x58c1248161048e 0x3bc3db87c703d2 0x1d843c985370d2a) (w 0x1d4c0c3844f0de6 0x1b2c000872b001e 0x1a520f4c0b50f12 0x7a40f8c7a308aa)) (q (w 0x1e220f4c0b50f12 0x1b8a108c0b503e2 0x84e2a7854d09ba 0x11dc23583a10939) (w 0x175440d880d0efe 0x84c16e832f0b9a 0x1d4c0c38795073e 0x1e24000872b001e))) (q (q (w 0x84e2238415016a 0xd32118c0890789 0x113c29b86cb0426 0x40f4879d0422) (w 0xe02109c7930ec2 0x224142877107f2 0x1acc43388d50ce2 0x1d4c0c382dd05da)) (q (w 0x1e24000872b001e 0x84c59a80fb016a 0x84422788ad0d96 0x439581e90f3a) (w 0xf5423b849c83d3 0x111c0f782348423 0x3ec000872b089e 0x2d43c4818702c6)))) (q (q (q (w 0x2cb42a542138d96 0x294438882b502e6 0xb5412b89eb0b4e 0x743ca81ef144a) (w 0xbc405a8789001e 0x113c000872b0ea6 0x3c0a4801c84b7 0x1d4c17880b50f12)) (q (w 0x52612d80010e56 0x4395805b0ea5 0x28920a4c14904b7 0x9f412d826985e2) (w 0x3c00e81490f3a 0x1e24000872b0ea6 0x4242f54149816a 0x2e408c849e84b7))) (q (q (w 0x9b44ac857d0c1e 0x1dec3b885990f6e 0x23405081630ce2 0x52405a878900ea) (w 0x44e4872a8233 0xa46000872b021e 0x132212dc11104b5 0x271401881ed09d6)) (q (w 0x1cac0f782d50063 0x110442c41ed8002 0x217a14bc4d3166a 0x1e7408c82b58442) (w 0x5243658187052e 0x7b434a80b50f12 0x4395829101f6 0x466000872b1392))))) (q (q (q (q (w 0x4395825b05b5 0x217c39541ed83de 0x86c42f42918002 0x46417982ed11aa) (w 0x1aba10dc0010e56 0x66446e832b1216 0x52405a87890d2a 0x3fc2298af0852f)) (q (w 0x1fd424f849d01fa 0x17342ea87b7101a 0x1dc43bd86cb052e 0x15404e8671036a) (w 0x86c04680a100b2 0x1d843c9800d0082 0xbb416e83250de6 0x1cac08c86950332))) (q (q (w 0x52405a87890002 0x3f42b240418f4a 0x14422986450437 0x127c24e816102c6) (w 0x1dc43bd86cb0786 0x5405380a30126 0x66437987610f26 0x1d40a480b50f12)) (q (w 0x20342e688490f6e 0x84c0a440158baa 0x2f2049c5cd0f6e 0x1e7413984ff08b2) (w 0x24c3e4849107a6 0xbcc17688d50d96 0x1cac08c86950332 0x52405a87890002)))) (q (q (q (w 0x17ac2ea880d00ea 0x113c4c340938ce2 0x4143b8877b093e 0x1a540cc8093059e) (w 0x2d43c480010e56 0x20342e688490292 0x1592053c5eb0baa 0x12741e1864500a2)) (q (w 0x1e7447e82ac8427 0xf4c24b83db07aa 0x1d843c984530426 0x1a540cc85370de6) (w 0x1e940a480b50f12 0xf644d785a48427 0x3fc10987c90936 0x1dc4365816102c6))) (q (q (w 0x1e4c04d809704e2 0xbb446a85370ec2 0x2d43c4819905e6 0x21243db80750292) (w 0x20342e7864d0b9a 0x542f580cf0baa 0x1cac08c86950f4a 0x127204dc0410002)) (q (w 0x2a409e877b10f6 0x17ac04d8093014e 0x6642ea880d002a 0x52405a87890d2a) (w 0xb7447480410f4a 0x1e2408c86950332 0xa443d28149016a 0xbf414a81ec802b)))))))) (q (q (q (q (q (q (q (w 0xc344ca85cd0b82 0x10400a82150e82 0x1a540cc82dd0f4a 0x1e24000872b0232) (w 0x254200ac149016a 0xb9c43340418412 0x3ec36581bd0d2a 0x2d43c489c91556)) (q (w 0x1d43d18149064a 0x7bc127825710be 0x24e000872b002a 0x43c36581bd10cd) (w 0x1e24000872b01f6 0x26e0a48325016a 0x24d42ea853f082d 0x19c40cd83e7065e))) (q (q (w 0x235413982710f3a 0x26c16d8209055e 0x1d412b809305ba 0x2d43c4885f049e) (w 0x540f787a30292 0x243200ac0010e56 0x7bc16c801509d6 0x2352049c0010e56)) (q (w 0xabc00a8093043a 0x1cac0f782d905b6 0x88412d40938002 0x439580150126) (w 0x1ec3ef8162802b 0xbb45258aba8127 0x33e0cc8694814f 0x4660a480b50f12)))) (q (q (q (w 0x4395810f0d95 0x6f617286948337 0x96c0f6c39b1145 0x1dc403a80010e56) (w 0x54389819b0112 0x114c22881e88427 0x5438980b50f12 0x127c3ce80cb03d3)) (q (w 0xd9c1e783d307f2 0x1c4c05a8789011e 0x1a5412d8157002a 0x1edc30780010e56) (w 0x46407d821302c6 0x11441a642158336 0xe8c22a845304b7 0xa461e1849f093a))) (q (q (w 0x26a212dc45504b5 0x251404d811f0556 0x52437985a505ce 0x165c2c480150e26) (w 0xf641ea825b0b9a 0x17ec3db860f0522 0x66c07d81630b32 0x8543b881190426)) (q (w 0x405a87890d2a 0x1e9204dc7930ec2 0x126c04d811f935e 0xa441ec83d504b6) (w 0x1d843c982150ee2 0x434a80b50f12 0x1edc30785990bf6 0x46407d821302c6))))) (q (q (q (q (w 0xf9408f409b8336 0x1a540f4849f0936 0x55c05a87890ec2 0x20040fc82a7039a) (w 0x24c11186f30d66 0x1e4c0a484f704c2 0x1ec0b187b70c1e 0x54389809b0ce2)) (q (w 0x24e0cd811901f6 0x13c00f81f9138d 0x584124824701ae 0xa9c2ce883502c6) (w 0x46604981b28137 0x26c03a80890ee2 0x1d843c9832f065a 0x5438981490de6))) (q (q (w 0x1e2424f861b0bae 0x1f9c3bf411f816a 0x1e243a0811900ea 0xf208cc149016a) (w 0xcac155812306e2 0x15842c3810305c2 0x1442ac80050ae2 0xf0c0b080d70042)) (q (w 0x1dc40448b1d0462 0x47c130825d0232 0x175c2ce858b1092 0x1e4c24f861b0c1e) (w 0x1e2400086f30ec2 0x543898149016a 0x5241838740800b 0x13c0f2824a8043)))) (q (q (q (w 0x35c41a80890ac6 0xf62d4859d163a 0x158401e80ff0d29 0x1e4c19580211352) (w 0x97400086f30ec2 0x1c4c2ce8b1d0292 0x2c2010c771002a 0x1d843c987a50c8a)) (q (w 0xf60a480b50f12 0x158c02785e10495 0x16fc01e82e901fe 0x1e4c4d485670b02) (w 0x439586f30ec2 0x1c4c12c825d0126 0xc9c16e80d7002a 0xb8434a403d8292))) (q (q (w 0x167458e8021007a 0x1c4c0448149106a 0x143b883d9002a 0xe02010c0b50f12) (w 0xccc3d2403d84ae 0x186c24d803d0f46 0x1bcc3b087930042 0xf4c00a87130292)) (q (w 0x1e24002877107b2 0x149c2674021816a 0x26bc2b3862105c6 0x1e4c3d187a50c8a) (w 0x2d43c486f30ec2 0x1c4c12c825d0a06 0x126c1c08149002a 0x1754321880d007b)))))) (q (q (q (q (q (w 0xf641e980210ba2 0x2d43c480050ee2 0x183c01e402184ae 0x5842cb87b70c86) (w 0x2241e982570042 0x1dc41ec80150e26 0x8605a8789000a 0x35c00f804f0ac9)) (q (w 0x2c740b08249048e 0x7e04487b70f8e 0xcbc19681bd0625 0x1e94322801f0b9a) (w 0x52437987610f26 0x1dc41ec80150e26 0x8405a8789000a 0x175c04d832e800b))) (q (q (w 0x1424d882d0c36 0x1e4c3b880890042 0x2d43c486f30ec2 0x1600a87130292) (w 0x126c30d859d0231 0x1600280b50f12 0x1dfa010c4e913a9 0x1405a8789012a)) (q (w 0x24c25940058d96 0x1a5201ec005089e 0xe040f8404f83d2 0x2d43c4804f04ae) (w 0x183c0a34051800a 0x22405a878903ee 0x113c36580150e26 0x1401e877107a6)))) (q (q (q (w 0x7c2002c7a500a2 0x2d43c484470b8e 0xe0201ec44f0126 0x23a2028c919046e) (w 0xf4c24f861b0bae 0x1c5c16e88d500a2 0x1e242698b35115a 0x1cac0498149016a)) (q (w 0x2563d2803d0002 0x494076846d0efd 0x183c424881b130e 0xf405a8789093e) (w 0x1dc422384150f4a 0x24c002844b06ce 0x1abc17385848163 0x2c43bd819d0d2a))) (q (q (w 0x112c22385db06ce 0x1e2404a87a312f6 0x140498149016a 0x220a002c7a5007a) (w 0xf6420b409582b2 0x4744cc89af0baa 0x109c12b87710f4a 0x134c4c585a50fe6)) (q (w 0x1d843c987950a6e 0x40a480b50f12 0x1dfa002c005007a 0x52405a878905de) (w 0x1e943a080050f46 0xd2c4cc87aa800b 0x167c25787410c4a 0xcb415381ff044e))))) (q (q (q (q (w 0x16b430d85d7065e 0x1bcc3c98491008a 0x32c0a480b50f12 0x5438980050f3a) (w 0xf422784b2807b 0x2c633885370126 0x266a06bc27504dd 0xdd40ff87c70c52)) (q (w 0x1bcc16c8023009a 0xb7404980010e56 0x14c196832f054e 0xf9c06b87a30162) (w 0x32c05a87890ce2 0x5438980050f3a 0xf9c06b803d0292 0x52405a87890ce2))) (q (q (w 0x5438980050f3a 0xf60ff84ae8047 0x1dfa026c0750fa9 0x2d43c487a501ea) (w 0x143ce80cb0292 0x14e3a080150e26 0x1dc2058c1e30ff9 0x9d41ed80d78966)) (q (w 0x1c4c0a480b50f12 0x143ce8093002a 0x24ea076c053089e 0x12144248617074a) (w 0x114c228825b01de 0x176c0ce86af0d2a 0x25ec2d184470bbe 0x24c0a487610f26)))) (q (q (q (w 0x3b43d1844f0046 0x5438980cb009e 0x2d43c483db00a6 0x35c00080050f3a) (w 0x60498053089e 0x175c197809b0659 0x175c41a8b32800b 0x5240678000802b)) (q (w 0x552000c0b50f12 0x28fc02d4023817e 0xfe1c5803e809f 0x70a029c3db1229) (w 0x44436f40938142 0x2d61ee841c8137 0x1b7a05fc2490039 0x19043f240cb81c2))) (q (q (w 0x94439b40cf8276 0x9b428440d7830a 0x3b652380dc81c3 0x2a0a077c4d70a29) (w 0x46c2a74103856e 0xf9c24e41198a92 0x47e2dd871a8237 0x2dc24f857d0c29)) (q (w 0x51e5a7833a8247 0x5260f7891300b5 0x293c12a808d0525 0x5660bf869282ab) (w 0x5fe08481110bdd 0x6163be813b0e7d 0x2bda0cdc821043d 0x10220d9c21f0256))))))) (q (q (q (q (q (q (w 0x30401141bd9132 0x70e03d88008047 0x73613687bb0c0d 0x2c2a0f2c2730c5d) (w 0x7a64d182bd0356 0x7c61e784a310e9 0x7de3a88b290659 0x1b120fcc45d0a99)) (q (w 0x214c56f41ff946e 0x2a143c34213963a 0x19c064421593fe 0x27fc4034067800e) (w 0x32645f80a100ea 0x14dc17889d71645 0x1ea442a81c2846f 0x20020e1c1570cda))) (q (q (w 0xa9457d4247825e 0x9660d286c684a3 0x272a12dc3df0789 0x1da212ec0a9056a) (w 0x59c22e86c1067e 0x1324275885f0ece 0x1c44227844102e6 0x9ec4f784d5024e)) (q (w 0x38c07d82f110e2 0x7bc512805b147a 0x52402d82f10e6a 0x9d6134805a84df) (w 0x24a148c36703e1 0x1c4409382910052 0x28f45b88a5101c6 0x9ec02d82f103de)))) (q (q (q (w 0x24e0a4826f04ea 0x5261e883ad079d 0x24742a584c103e1 0x1e6a0f8c05b05e2) (w 0x24c41ad426f886a 0x9d626c84c10292 0x1c440f8826f009e 0x80454d82330502)) (q (w 0xbc02d82f110e2 0xe340d387a88503 0x9d448e42918682 0x16c1788871009e) (w 0x118415081f0809f 0xd040278275835e 0xa4e02d82f10502 0x70c06383ed1315))) (q (q (w 0x78c00782930d8a 0x13c01f833b0472 0xa0407d88711536 0xbc0f5805b05e2) (w 0x9bc0f8403f803a 0x13c1a0803f071a 0xa0402d82f110e2 0xfc13a8786807f)) (q (w 0xd0400e800f009e 0xfe02d82f10502 0xbc40ae81f11255 0x1f5a027c1d700b6) (w 0x24742a584c108b2 0x21420e1c2f110e2 0x21c40e1852b07e6 0xfc027805b05e2))))) (q (q (q (q (w 0x1ea440086c4807f 0x28d448b404f8f0e 0x13c22e81f91052 0x5cc0b380ab00ba) (w 0xbc443881eb1256 0x1d401781e301f6 0x1c42027c01d001e 0x1bb20b3c97d0176)) (q (w 0x70e00781af0212 0x23c017810903a5 0x75e02d803f009e 0xa1c1a082331535) (w 0x23c0b381d70386 0x21c4017803f009e 0xfe00e805b05e2 0x13e014808f1389))) (q (q (w 0x1e6a0b3c2f114a1 0x59c093898b06aa 0x28f402782f110e2 0x59e5b88710809f) (w 0x59a0e1c2f10346 0x13c02d416785e2 0x66e0cd88e6809f 0x25f40ebcb4f14a1)) (q (w 0xfc027805b05e2 0xfc02d82f116e2 0x13e1198b72807f 0x16c22e82f7088d) (w 0xd04100892a83e3 0x9be01f81f08473 0x18642e2889311ad 0x21ec3bb87890262)))) (q (q (q (w 0x67c00786ab0f1a 0xb5c14a82d90472 0x1ce402d82f1007e 0x9d600e800f04de) (w 0xfc13a81a30e0d 0xa1c158804e84eb 0xbc429b87110682 0x15ac0268160809f)) (q (w 0xa543c6821f0b8a 0x1b14355812b05ae 0x5cc13a88710e72 0xfc16b804f0352) (w 0x3c137805b05e2 0x21cc3bb404d803a 0x1ec12485b70ad6 0x8e433687a902e6))) (q (q (w 0x1e1c13a86c5009a 0xb640f1826f0e72 0x3c02d82f1007e 0x78c528403f803a) (w 0x2d042cc85b50492 0x69c35386c1025e 0x16c1788173035a 0x2d4c00787690e6a)) (q (w 0x136049801d007e 0x134388823916e1 0x13602d809305e2 0x2794097860d1681) (w 0x69c18286a70d82 0xd0419d8173035a 0x132027c73505e2 0x16c14a804f169e)))))) (q (q (q (q (q (w 0x7401f800f0ed2 0x91c360404d8126 0x78c11c8173034e 0x13416b8a3d01f6) (w 0x1da402d82f116a6 0x24c00e800f007e 0xafc22e891c809b 0xa1c1198ab3009f)) (q (w 0x1340d787110682 0x74007803f0ed2 0xfe02d82f10126 0xb6414a80fb0335) (w 0x2aea026c2f1147a 0x28f416c80e30a5a 0xfc02d82f10127 0x91e1788b6a8473))) (q (q (w 0xfac087844110b5 0x2aec29582f110e2 0x91c16b802f16ce 0x25f2123c2f1051a) (w 0x91e178824711c2 0xb5c0178b111535 0xbc5888b72805f 0xbc4438853712fa)) (q (w 0xbc141800a805f 0x16c12382f110e2 0x16a017c03f0472 0xbe01f802f06c6) (w 0x1db401f804900b5 0x3c3b44239805e 0xbe00e802f0472 0x8e6420851d0c95)))) (q (q (q (w 0x170c427864d05fe 0x11e43f2813b0b2a 0xbc13e8268848f 0x51a017c03f00b6) (w 0xbac18e823f0352 0x1af40bb8664807f 0x116a0a3c7fb0d46 0x4f4116417788ae)) (q (w 0x19e0ea8066845b 0x6f20eac2a5131d 0x95c14841bd86a2 0x6f61aa81bc847f) (w 0x1ec13087bb02c1 0x9a6269865e80f7 0x592137c1ad094d 0x15421d42758ffe))) (q (q (w 0x8de11b805a8503 0x8da143c07f0cdd 0xbc41a08233009e 0xd04412805b0e22) (w 0x208a027c05b05e2 0x1df400d85211126 0x1cfc3d0845d123a 0x13c0d6805b0d5a)) (q (w 0x155423f86c28037 0x1fd434d86cf0622 0x18cc315859d0c9a 0x3ec29084cb13c2) (w 0x7c448e854f01b2 0x16c178802f08ba 0x13c0d681a702e6 0x40400e41f18036))))) (q (q (q (q (w 0x6c06c83df02e6 0x69c35d805b05e2 0x49a00dc02f009e 0x289407189ef08ba) (w 0x6c0f78a8d1392 0xbc429b89d703e2 0x224c420401b80b6 0x182c335800108fe)) (q (w 0x7bc00e812f1692 0x29d4095804d03c6 0x6c32c86630cea 0x16c24a802f077e) (w 0x6b40d781a702e6 0xfc528401b809e 0x1b1404481b30d56 0x15dc14a873901f6))) (q (q (w 0xbc40178a3d05b2 0x74007878d00b6 0x2d7436d403f8036 0x16c178833505a6) (w 0xfc0f986ed1542 0x16c178801d001e 0xc44e4403f8036 0x16c17881ef151a)) (q (w 0x66c3554031807e 0xa5407d81a914ea 0x28f416c81670386 0x1ce4059805b05e2) (w 0xfe02d816702e6 0xfc02d82f103ad 0x6c00e800f0f1a 0xfc5b8897c807f)))) (q (q (q (w 0x278201fc05b05e2 0x1a3436287770c4e 0x1363c387390cda 0x13446f80c90d91) (w 0x262c02a83bd08e6 0x138c27484f5117e 0x5cc22084cb0992 0x1c4420781270a96)) (q (w 0x169c13d89ef0a5a 0x3ec01f8a2504ae 0xbc1df8a3d05b2 0x16c178853713ae) (w 0xfe018800d0036 0x152c51f815d0771 0x2a1403f85b90996 0xbc41df87a90cda))) (q (q (w 0x1e1c01781e300b6 0xfc0f7801d001e 0x1ffc5a0404d8036 0x5cc0d186c50112) (w 0x2240958274809f 0x2cc36386c48167 0x13c388881901f6 0x1c0f58a4d0d56)) (q (w 0x14dc4eb8031001a 0x3c39c804d05e2 0xfc0f181ef003a 0x209c02d802f0036) (w 0x1ce40f1802f009e 0x7ac0268a4d0d56 0x275c018800d000e 0x3c02d82f10a6e))))))))) (q (q (q (q (q (q (q (q (w 0x6c01f81ef003a 0x1e2431f8776809f 0x16542e1884f0c9a 0x1b140b980891682) (w 0x13c12b823f0682 0x1ce43c68787005e 0x7ac0268a4d0d56 0x275c018800d000e)) (q (w 0x3c02d82f10a6e 0x6c01f81ef003a 0x6c17882688037 0x2b6c30c403180b6) (w 0x1ddc467819f0d56 0x1e340b982f1005e 0x170c2b5873900b6 0x1fc12485b30b6e))) (q (q (w 0x95c0f1802f0cda 0x8dc4778711051a 0xc400d82830512 0xbc4049800f00b6) (w 0x2892007c01b00b6 0x16c178801b04fa 0x122007c00f003a 0x16c178853713ae)) (q (w 0x11b2007c01b001e 0x24f4335401b91fe 0xbe33186650cea 0xc655c83af02c1) (w 0x2b201fc0590285 0x1d52024c009001a 0xf4c028404d92ba 0x19b44ff802e809f)))) (q (q (q (w 0x1b24136865a805f 0x11e43ba405b8d7a 0x1b24044876e8127 0x1a8418c87448167) (w 0xfc0a940c990c2 0x24c3b3403f80aa 0x36613c81e48127 0x482071c19d0801)) (q (w 0x1d22080c4330f66 0x552090c75107b6 0xb9c36641438442 0x43c33c41558cf2) (w 0x9c413b89f482bb 0x25bc20181e882cf 0x288c20381bc8337 0xaf449288ab07ee))) (q (q (w 0x134c0808990835b 0x4b456586a08367 0x732096cab70e6e 0x2cec39041bd8306) (w 0x1b240bc86ac8387 0x3861ef80e082f3 0x20a41e7805d097d 0xed41c041cd8da6)) (q (w 0x60c03d41d79452 0x1a340c9868483cb 0x62c35541e98cee 0x7ce297875483e3) (w 0x12fc1b3839b1361 0x8de09d84708467 0xdac0038b8906d1 0x26543dc87be800f))))) (q (q (q (q (w 0x9a60048a0e847f 0x1d3433284910ea1 0x9de131860484eb 0x9ee15283230955) (w 0x1ac213ec00f10ad 0x2643ea42838a5e 0xa3629980008513 0xa461e989050429)) (q (w 0x99428581fb0491 0x2c54b89dc83f7 0x5260a4835a8527 0x153a14bc45d0955) (w 0x19d2150c4df07e2 0x265419787a104da 0x2764054879a854b 0xd9c4ec81488557))) (q (q (w 0x22c0d180668293 0xab60d08a6e80cf 0x1e2158c1a51101 0x1bd203cc075049a) (w 0x4340b78171033e 0xad60cf89d0849b 0x6b201ac03514fd 0x20fc08d41ad8356)) (q (w 0x115404a411b84ca 0x20e204ac19905ce 0x86c44642b7855e 0x1de03e80768437) (w 0x8061068201098d 0x32a106c3e90c6d 0x259c0da40cb80b2 0x135415c814d007e)))) (q (q (q (w 0x27e454681ef0e9e 0xfe02a808d001e 0xf7c4f084cb00f1 0xfc4fb82730ea2) (w 0x21dc2fd863f0d46 0x16642e1884f0c9a 0x1d2c09d81650b2a 0x1d2433280010eae)) (q (w 0x1b7c35e80a1011a 0x27ec07d873113f2 0x93c12b8075151a 0x20e442f80cb03de) (w 0xfe41c8109001e 0xfc11081ef12d9 0xe242af403f93c6 0x9cc5288205053e))) (q (q (w 0x1434276408d83b6 0xa740e9814300ba 0x200c484808d0c5e 0xfc0f7800f0e9e) (w 0x2112046c85f0082 0xac4e28143014e 0x18bc14e82af1302 0x3c01f81ef0e9e)) (q (w 0x12f41c484488057 0x1174029874c8197 0x111c0b98845089e 0x1d2442c819106ba) (w 0x3ac47580cb015a 0x1d4414f8009001a 0x9cc1388a51040a 0x1d4046802b03b6)))))) (q (q (q (q (q (w 0x3c01f81ef10be 0x26c4c0402b8082 0xac110822b053a 0x7bc007874f0082) (w 0xbcc422402b807e 0x93c157821d0c5e 0x1d3c01f802b144a 0xae007870303de)) (q (w 0x5b201fcb110641 0x14bc000408d8502 0x2b622e8ac48137 0x1fd434281a70cf1) (w 0x5cc2eb859d11ba 0x50e1b381cc8197 0x2644247414d87ea 0x2b434884a50002))) (q (q (w 0x5b614a8a8c82cb 0x32c32983110d05 0x1dc34140cb88fe 0x9bc0d086850cf2) (w 0x53434480cb0cee 0x1a640b284070cae 0x3ec05684a702e6 0x171c16e852111b6)) (q (w 0x2b1459a890f1322 0x1de34580ad0d22 0x1a02065c97b0cf9 0x11fc34c4165851a) (w 0x27342e6881b0e1e 0x1054345867704da 0x964223813f0cae 0x1a140b2810f0fe2)))) (q (q (q (w 0x1dc349800d0d06 0x542fe4191815a 0x43c0b5898702e6 0x19fc43783df02ca) (w 0x27402c86570d12 0x64403a808b013e 0x1a1403b8693015a 0x19440d280ae8117)) (q (w 0x274c056884b02d6 0x261a0c8c2410116 0x19dc4e685cd1092 0x195c34481a107be) (w 0x74158884302d6 0x1dc34980ad0322 0x22c4e986830d0a 0x1a4c13681710323))) (q (q (w 0x22c4e9868500ee 0x5a41318190834f 0x195c3f681a50cfe 0x1a1403b8693034e) (w 0x32a0c8c08b13a6 0x22c4e9844701d2 0x129a045c191015a 0x1a440b9885712ce)) (q (w 0x1572065c08b015a 0xc0400c804b0532 0x4ac4738b41043e 0x15244988a488033) (w 0xf4c32784cb118a 0x259c32b84a504da 0x170400c8677035a 0xc3406985cd0f6e))))) (q (q (q (q (w 0x1a44343867b0d32 0x1a1403b8693015a 0x14cc340808b0cf2 0x4065852f0d2e) (w 0x15bc3fa40198d06 0xecc244404b80fa 0x64007816480ef 0x4fc09e81c08117)) (q (w 0x11d423b883c8197 0x15044e8867c8257 0x7a421281730976 0x5961ab868d064a) (w 0x646330807d0e3d 0x69e339807d0ee5 0x22ba0e6c61b0921 0x1a120e9c83b0282))) (q (q (w 0x22c432d41e982ca 0x6540c18678843f 0xc3417f421f843e 0x9cc54942718276) (w 0xa5618682468503 0x942143c2870edd 0x6be0d7845d0da2 0x1cfa05fc7af017d)) (q (w 0x4144e442518fc2 0x28e051809d0dda 0x41416d80e702e1 0x24fc12d429d83de) (w 0xd744358787054a 0x111c22685471316 0x1d4082883901d6 0xb7433682410b62)))) (q (q (q (w 0x1ce4007874d06ae 0x1e1417982ed0022 0x28e14e80970146 0xa76006800907f5) (w 0x107a14fc0a90fa9 0x283436b42a5903e 0x95c159861a8573 0x54a159c82d0936)) (q (w 0x6640b240f781ee 0xaf62a088ca82cb 0x2b0a15fc5330e31 0x262c56142c188ba) (w 0x18fc39042c38e4e 0x18442b6881b0c9a 0x1cbc4f3861b0c1e 0x1c6434f844f031a))) (q (q (w 0x63634082c10e46 0x1c6a162ca1f0d01 0x12ec36b42c7929a 0x1a0215ac541056a) (w 0x1c8a0bac6b902ea 0x23da164c69f1286 0x9ea165c2c90582 0x74c04886d7020e)) (q (w 0x118c50d89ab00ce 0x20cc16582c90e4e 0x26c396406782e6 0x2b0a033c0670123) (w 0xb240338a5b035e 0x1a7c0ba869f058a 0x6b2033c69f058e 0xd4c37341758e4e))))))) (q (q (q (q (q (q (w 0x268c26c81d4835f 0xb0439381af095a 0x246048817300ce 0x1ae40cb82b50cc1) (w 0x66438d81730302 0x19c34080910e46 0x24649b816880cf 0x2b0c4b782c1035d)) (q (w 0x3520b4c7270342 0x1ca42a6854904da 0x245c0a68373085e 0x24141e980670e4e) (w 0x1edc424804a81ab 0x132c269811e8097 0x1cbc4ca87188303 0x18a40c0854f05ba))) (q (q (w 0x35438f804b0b9a 0x198413783d30e36 0x2b0c0ba8967120a 0x5a435c80670e4e) (w 0x4c43c040d58582 0x150436f41698d62 0x7c20bac9d10976 0x29c43a641978332)) (q (w 0x25020cbc1e9032e 0x19720d7c2c30582 0x5a0e9c35507e6 0x186c307807f106a) (w 0xf4c1ff849f0cc2 0x13e438f82571232 0x1ca4589842703ae 0xb043918067089e)))) (q (q (q (w 0x5e0d786ff0586 0x7d4124854114b9 0x181426584c703c6 0x1bfc12b80c10402) (w 0x186c41a83db077e 0x131a060c06714be 0x1c6c01282770996 0x29740ce82b50186)) (q (w 0xf6c1df806700ea 0x1c6c105870c8187 0x132c1c484db04ee 0x7a62818067089e) (w 0x1c6c3e8820b12ad 0x131c0f1824904c6 0x1bfc1a780c10186 0x19c52f861b106a))) (q (q (w 0x67404840c1876e 0xdb41e2807514ba 0x7a4060835d0882 0x1bfc161818d081e) (w 0xf6c1df8503035e 0x1c8c52f860f1092 0x113c03380170582 0x31401284c68123)) (q (w 0x940664027804e 0x14c1ae84c7110a 0x12013c02700ea 0x1c6c35c8a5d04c6) (w 0x7a401381a9033a 0x1c7436a872500de 0x186c1ed83bf069e 0x9e227806714be))))) (q (q (q (q (w 0x11c032857503f5 0x2e442e837709e6 0x9942d6807f016e 0x2440138661008a) (w 0x20d42bf884910ee 0x297c30d860f0c2a 0x514033844f07b6 0xe7c1608723031a)) (q (w 0x14dc39786ff0586 0x276a013c017035e 0x186c2658835137e 0x1984248804504ca) (w 0x113c3cd81d300ea 0xb04391872700ce 0x5c37f82c306aa 0x5c013871e802f))) (q (q (w 0x9e13f81d6802f 0x862022c4790e5d 0x147c17f83030446 0x158c2d780451082) (w 0x183c07e856d1036 0xf6c52f88f10c36 0x21404080270e52 0x1d43cd871f0322)) (q (w 0x1c9c033871d0daa 0x1c64340813b06aa 0x1c8c16182410d72 0x9e00b844f0582) (w 0x1edc30789230e5d 0x19c22780270fca 0x1c6435c82c10e46 0x250416140278e42)))) (q (q (q (w 0x205a013c2c1004e 0x9c004810d0e12 0x13ac2748060808b 0x110415c84c300da) (w 0xf2023c171020e 0xdbc19781230452 0x1ca408f826d01c2 0x1d403c83c503ae)) (q (w 0x21dc4d38181008e 0x183c30a85d71092 0x1c7c1ee849f0c36 0x19c36a844f0556) (w 0x1c6429b83550e46 0xb0c00b89410d02 0x198402289370582 0x6340cf871b033a))) (q (q (w 0x274415c4047804e 0x634022804714f2 0xa4a00bc017004e 0x9cc59a890f0576) (w 0x22943ab402784f2 0xc343a540458192 0x10dc04d8796808f 0x196401801c80c3)) (q (w 0x12d429988030e4d 0xde4348406f896e 0xb7419485d5101a 0x2c844628871089e) (w 0x1843c284b706b2 0x76437e89f7061a 0x95c00081df03ba 0x12dc2878a6907a6)))))) (q (q (q (q (q (w 0x9a203cc73d0972 0x66411740918222 0xca4348876d0baa 0x231416e869d089e) (w 0x4297879713ae 0xd6425a801d04c6 0x1e440308785096e 0x27dc37e830d00f2)) (q (w 0x1cf40ee81df03b2 0x184037800080c3 0x3c146872680c3 0x21fc4a4406180c2) (w 0x1b341b384950b8e 0xf4c32d815d012a 0x1af42f3805d1052 0xdf4014843f003a))) (q (q (w 0x50a037c00f01ca 0x1e6030843f07de 0x25616e81f902a9 0x14bc49a889d0d99) (w 0xfdc10f805b012a 0x1f6436484a507a6 0x1e4000842f085a 0x16e21f800f0d7a)) (q (w 0x104c03cc08f03d9 0x14bc3668143121e 0xd441aa8001085e 0x39407985e700b6) (w 0xe6c2f34095887e 0x26e072843f01e6 0x16c362806f1145 0xfcc1e5405b8136)))) (q (q (q (w 0x25404d805b011e 0x10fc07984430bce 0x12fa02dc06101ca 0x10fc07988a3011e) (w 0x25646c89da80df 0x1e9a04dc43f1291 0x7e435887811222 0x219c18282dd02a6)) (q (w 0x16544278415100a 0x2de07d805b02c6 0x230405b80950ea1 0x58c2cc8877001e) (w 0x14bc00e880103c6 0x10b44d8805900aa 0x1d402d8431085e 0x25604d800101f6))) (q (q (w 0x1d2c3a6817b0d45 0x2dc0648804816f 0xf4c04a81b5029e 0x10b402c8055001e) (w 0x3ec037809b0862 0x10fc0a1807500b6 0x5cc0a78146812b 0x98444a849c8183)) (q (w 0xf4c0a780b7139e 0x183c46083c9036a 0x58c04a87b70932 0x16402a801d0182) (w 0x1bc00780fb1362 0x10b4218807500b6 0x95c43340958136 0x26e4f6824f05ba))))) (q (q (q (q (w 0x70436f80ab043e 0x3ec03a809511ca 0x10fc079800f01ca 0x1be451805b00de) (w 0x22a04ac13b0c81 0x2de3f4821f0942 0x10fc07981ed097d 0x25604a87be8183)) (q (w 0x70436f809b0155 0x30403a805d11ca 0x3c07280fb016e 0x1bc21f80f300b6) (w 0x10fc07984be80b7 0x17403c805a80bb 0x324398405b8886 0x240c24e4045808a))) (q (q (w 0x14cc397405d8cda 0xa402d811280df 0x841e8407981ca 0x160c22188e500f2) (w 0x43c010c0e500b6 0x43421f852480b7 0xa410340798042 0x71202dc05b07a2)) (q (w 0x16c1e88029013e 0x1e4221883101ca 0x34439740218042 0x19c39187210e32) (w 0x18437240298d72 0x1e603081ac80b7 0x22aa04dc06106b5 0x18400840b780c2)))) (q (q (q (w 0x30603089908023 0x25c2061c0611315 0x1843d940c580c2 0x33603087d48193) (w 0x288a070c0610c5d 0x18451740e580c2 0x44e03083ea81e7 0x257a08fc0611151)) (q (w 0x184558412380c2 0x51603087c48287 0x14620a3c0610729 0x18454a414f80c2) (w 0x55603089a282a7 0x139a0aec0611311 0x184492418d80c2 0x666030822a8323))) (q (q (w 0x402005c0610015 0x1840cd410180c2 0x36603080d88337 0xa4a0d4c0610365) (w 0x18414441ad80c2 0x6ce030858e835f 0x2c320e9c06112cd 0x18414e41d980c2)) (q (w 0x77e030829e83bb 0x1d8a013c061004d 0x8425940618a5e 0x7a60618021922e) (w 0xd1411b41f1884e 0x117401041f5868e 0x7ee10680b683f3 0x49409889b50d49)))))))) (q (q (q (q (q (w 0xd140fa84710d7e 0x11e43b241f5868e 0x60c33342018eb6 0x2d20c1c6bf019e) (w 0x5cc0ce86670402 0xd143f8816b00ea 0x2d6146871d021e 0x172c45380331385)) (q (w 0x43c09f813d1302 0x2d4019c28d0e3a 0x109c248875e816b 0x1d8c01081dd089e) (w 0x98400a861b0a5e 0x27c05287050b96 0x1d1c05a87590152 0x1fc403a8001001e))) (q (q (w 0x5ac0ce866702e6 0xa3438e810f0066 0x2ec0eb40338eba 0x5ac11e80c3015e) (w 0x3ac07384470fe2 0x134c38b8205001a 0x260c0878033001e 0x34a04fc28d0e3a)) (q (w 0x27c3af87b1127e 0xd0c3ac87330616 0x64c2978763068a 0x3c3a380330d4a) (w 0x43ae828d0e3a 0x51407585ca813f 0x43c04f800711d6 0x1ff204fc28d0e3a)))) (q (q (q (w 0x1c1403a866704c2 0x1d1c41c80cd035e 0x78c16b82dd001e 0xa3438e810f05b6) (w 0xf04027875e814b 0x18ec2e688490f62 0x1d8c176800b0e66 0x80c05287590a5e)) (q (w 0x27c16b82db05ba 0x41a28343021e 0x1d1c01986a50326 0x1d74146871d001e) (w 0x3ec03a80cc8017 0xd1c1a28095019e 0x1d1c00586bf030e 0x1d74146871d001e))) (q (q (w 0x1d6a019c7330eb6 0xcc3ac8089019e 0x61c1a383450e66 0x3c3a3800b0d7e) (w 0xce146871d0eba 0x13e01080c91051 0x1d6204acb89006d 0x217c03a80a1078e)) (q (w 0x1c741a283430442 0x2544ed409f851a 0x2560f789d50042 0x1d43af89b30ccd) (w 0xf1c3d8807d014b 0x1d8c04f80950eb2 0xd141a185fd0a5e 0x2c35f875d0002))))) (w 0x1c14146871d03de 0xf7405240958066 0xd0c1e083c70f62 0x9f868a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(2,71946493676246668789299004826024402958),(3,13893034119),(5,15033688131),(7,1581239),(8,98967590600851),(9,657604719695413264),(10,1072111387911702669827462397966),(11,119309226369078),(12,15101067288),(13,279803768724232379098615513114),(14,1425454),(15,8377647825138995449960361045000223),(16,1769679),(17,66498631664601462463430801),(18,13423141001),(19,1121528812863365295),(20,8264961087020848300054),(21,12281446446),(22,1171591),(23,594278926303804279850212261904),(24,1288115257482665998),(25,15032934447),(26,673463562802440916150704545799),(27,9187528012229667905686),(30,36271648728984866989113378),(31,1121528811252850868),(32,100617193644201),(33,9150512881256066572303),(34,12886179901),(35,864759853972168763),(36,927828394523099279),(37,124829560228981707861385233),(38,9150593972440189042721),(39,14832754890),(40,136905372598445),(41,34155733468823776454246414),(45,869298643206905995),(46,12987516713378261499920),(48,16643940419),(49,86871888060443),(50,127558516924462),(51,12214255649),(52,16644964464),(55,12214829171),(56,74961665903322865249468560),(59,9187559534127987933328),(60,15100780689),(61,19647258389713345988214801),(69,1843224),(70,465519862336859903924739653771),(72,12282355847),(73,113256207982670),(74,28992864323),(77,14228750536),(79,12323213262438745628739),(81,75263897236610637752328288),(83,1121528810648805542),(86,15101272088),(88,50475051297868320851886094),(89,8855364983772758269967),(91,15101272268),(94,118761551487123),(95,91280983714334314741415950),(96,136905372704984),(97,16711885004),(98,132506252443808),(101,770202957992124550),(102,13892763790),(104,309514329630138465305336471574),(105,11806740428032691372064),(106,123707273224246),(107,1288115257482666006),(108,1085466478256726191),(109,127242468005662085500534803),(110,66498742218955219549765772),(111,10067058771),(112,98968060395688),(113,824246153520488583),(114,123709286916241),(118,39881302521181481559280850763831705740),(119,132505111232681),(121,1085491220020134100),(122,309514329630174497402702397472),(123,66497856869814173953056908),(124,136355549823183),(128,1085495068377948360),(129,136904768463029),(137,132505379938511),(140,9187523502581048852648),(141,279803768724034196522601160718),(142,616566981956874076480680189984),(143,121510129402006),(144,8855365002463449587776),(145,9187491980133442781341),(147,1121515066753458342),(148,1012654900665982928595003260938),(149,117269494288334069109948482),(150,86871887831067),(151,927828394320977935),(153,117570471193471488694116358),(161,98967590625448),(162,113810125013131),(163,1013423729303273619),(164,116562125717646),(166,132506252411087),(167,123709622444235),(169,123709890961565),(170,123709890822301),(172,1080925487582421023),(173,55501070103245936139949264476014116878),(174,132505379938449),(178,123151812403233),(179,6641625099887354978334),(180,1116978477548396571),(182,101167352111155),(186,7084270387666558787648),(187,123709622419576),(188,8855148809891133005857),(189,3579078221848289452046),(191,1080964526017429616),(192,911199133143421478429101522998),(193,3204977271614366112066949169504270),(194,131948911779867),(198,1121510120225906822),(200,123709018439840),(203,123158188490785),(204,98967926169768),(205,1121520013012082833),(211,9150512881256066441231),(212,136905372704968),(214,1121528810447405224),(215,113810125013137),(217,1121528813467697312),(222,34155069282443883503108113),(223,91819019944070),(224,94018043199622),(225,100059182260251),(226,124804368777350),(230,15938495839775165251601),(231,9150449852303505703046),(232,95117554827398),(233,15101304989),(234,136904768725208),(235,136905372573872),(236,9187564039927443488925),(239,113811198828694),(240,3579064710499651502097),(242,2398346971400487780369),(243,1085468127255675049),(244,16711803084),(246,13892698251),(248,16712081615),(249,136352327688256),(250,12766160286994601107515),(251,96722920871102612439957536),(252,16711950543),(253,123709622444230),(255,123155906273310),(262,123708951339206),(263,123158188392481),(264,12986944727088460570656),(265,23879015370789649801011222),(266,1080987069696835665),(269,136129065463146919049809389030130734678022),(271,86871082803233),(278,824246153520504977),(280,12322785372643577421855),(281,118761148768390),(282,116010759012502),(284,517286689366230118061172669833153459150879),(285,1085495066498539680),(287,309512515282083774287235506198),(289,1059696320886729280101571313679),(290,1288112508703596570),(291,2535585955985303143781221217329166),(294,106113543553159),(296,1080969474155085885),(300,1013410532143808657),(301,12322933991431280402446),(302,932345739924988055),(303,13892763794),(312,94905288935630121780789279),(314,871582331471090706600543387680),(317,9187491977381509513361),(318,100615918420001),(320,132502896615590),(321,136349911769116),(323,8855364976076176875535),(326,55),(327,7084382987553988771984),(328,9187559533578030284881),(330,2535585955985303166299219354181646),(331,136904298856608),(333,33853944681719847509622818),(336,1121528812863619241),(338,8855450581309045489808),(340,114859759342597481028821024),(342,1013410532143898771),(344,1013406134097363089),(345,29079742750146929419105613692732178458),(347,833266548525621398),(348,716152614362857526),(350,67705749572681483053834336),(351,12214755386),(352,15101272246),(408,2535585954170733696622377113436174),(410,116010826260627),(425,16711819465),(432,179225227747334),(434,1059731987518848873676346228762),(445,1712329),(447,1932159145617358880),(448,136905372598448),(450,96218408640561),(451,7708172398804647232075067671666717),(462,136355548913776),(467,12765583798204147130397),(486,37782326473739374294351901),(491,13577366650333038239821),(512,824246703410520199),(520,1008923428546789520),(564,544757697290793402271590924428),(585,14832705692),(588,1080969473349263407),(599,36271648728982117673140258),(600,37480722217142522764345388),(605,87421711687819),(614,1945599024791339022),(616,1621361843598065704),(624,6752292045284460085382),(634,96218408804491),(640,131957301805228),(642,34156139369260888915304480),(657,15570616391),(668,85771571175457),(672,87971601719431),(674,1080943082922844193),(683,96768164479022),(684,14351864145614343323654),(685,37783212016548400826384464),(690,15089733908562725388294),(692,44131105699797613446176793),(694,3547451),(703,3547409),(710,3416349),(713,3023135),(717,932333094467510411),(718,3547423),(720,14499591248083033849922),(734,1085463728873529489),(736,3383611),(737,3416379),(739,136905372664019),(740,3350845),(747,3547457),(748,3187015),(754,15052993570294320398402),(759,1080944184179867760),(760,16711803081),(762,23576857725373137717116934),(768,1116972981198831736),(772,3514715),(792,57491443542417847953778846112267059206),(795,114363102503110),(796,136352328261805),(799,940939013525403965817992208413),(802,123315045737123898500644930),(804,1292601819780579388),(806,3416445),(807,309519165813032273038830600224),(839,100616052662414),(857,2398328957001978265617),(867,824246703410528401),(875,819735405792378934),(879,864771402066083904),(885,136349106462736),(896,123616834470152191827386402),(900,14564352146),(907,1121523862846480534),(982,114363102478351),(987,3383583),(991,10551947470165694996502),(992,1292568830941724704),(993,1008859099196284955),(995,3383599),(996,12986944725439260139551),(997,29319698112917294823981070),(998,16644292638),(999,594266228819058088618557308960),(1001,100616723611694),(1005,11806425149669892284448),(1006,1080949679992873053),(1008,8855301932278463569979),(1010,10551947470165694996494),(1014,1013406134097330321),(1016,100615985512590),(1018,10551893412126692392977),(1020,19647258443765338347929626),(1022,19647110820272602746191886),(1025,127558516924591),(1026,19647258394216945615552526),(1028,1715924790516776992),(1030,3514721),(1032,1445708812874547232),(1033,1085491219751575712),(1034,1292586425543950368),(1036,103916131229846),(1037,3383643),(1038,2892123),(1041,4612208486017445355549),(1044,13960339658),(1046,29319845722916825407553568),(1047,716150961873731630),(1050,3547439),(1052,100617260753046),(1054,14315123807345938333762),(1056,12765561280206010277919),(1058,16644571200),(1059,19647258394225192422604814),(1060,3383631),(1062,1445764887162249230),(1063,3416411),(1065,2744607),(1067,105563720744993),(1068,127556637876399),(1071,100617059385486),(1075,19647110820264355939139598),(1078,118761551216787),(1079,1080959577744744497),(1083,3481969),(1085,15033663581),(1086,131957301846188),(1088,788217906391629969),(1091,96768768483463),(1092,827035228701664509740657795086),(1093,1855518784631537696),(1094,123314123386405014953541657),(1097,4612203982417885093917),(1100,8855450584058294812829),(1101,1080943079768596527),(1103,1121528811319795872),(1104,97022716900882642953830431),(1110,1121528812863414441),(1115,41376602678799061265625369024492331040),(1117,136903694032953),(1118,1121515067424448672),(1121,95662813470735),(1122,136904768684244),(1123,824246703410618513),(1126,1080977166776877137),(1129,104579684157838665634660411),(1133,136904298872982),(1134,11806479192865420607517),(1137,123158188507169),(1141,14094557334),(1144,29319698112917294823981078),(1145,13577312604388730871887),(1146,132506319249577),(1148,11476754478),(1154,136904298954960),(1155,130307229155533),(1159,136905574195416),(1164,136905372827856),(1165,24181431293125797785845777),(1167,824246703410593939),(1168,19647258430245742634549270),(1169,12987070831177367224352),(1172,1022417732472496279),(1174,1445724207648178236),(1180,29319808829428677921341469),(1182,309514329630138468605683433504),(1188,14497251526),(1189,1558361475721682970),(1192,101167352111273),(1193,1085495067505336465),(1200,4178651795082777512440015679045646),(1201,10588940040805330313248),(1209,1769673),(1210,453138950417373309717425946650),(1213,14496817287),(1216,100616455241874),(1217,12282224775),(1218,16711753878),(1222,14497013895),(1225,123615100291544634567647238),(1226,11806479192865622130720),(1228,11806479192865622065184),(1241,1085463728604979342),(1243,1013430876330262673),(1247,1360178899908419598),(1252,101167352111254),(1254,11806208973588706598929),(1256,87971601817747),(1258,15168299174),(1261,15570952358),(1262,136905372745894),(1263,720663362090942603),(1264,13577312602188029493265),(1268,7600923336362504347663),(1270,828762946549137542),(1272,788217906391597191),(1274,810742502202261534),(1275,864790096045736000),(1286,824246152782233734),(1289,1121530462130987175),(1290,824246152782291087),(1291,510083890325488161882828259462),(1298,101167352119471),(1299,12987016787981905813536),(1300,136905372827824),(1302,16644685902),(1309,1013423729169260689),(1320,101167352152230),(1322,8892344068353730928655),(1324,8855364996965891448886),(1326,7600878300365559554063),(1327,12987016787981637378080),(1328,13577312602188029632529),(1331,114912791191690),(1335,824246703410618515),(1340,788217906391654539),(1352,62266173752288553118916752),(1353,96768768712870),(1355,124806650757288),(1358,16443400372),(1363,136904768422068),(1365,101167352111263),(1366,1121521114201645228),(1370,828762948898177171),(1375,12214755418),(1376,123157517066336),(1377,2031798),(1379,136354475171936),(1382,16643940442),(1383,2031706),(1387,16643940410),(1393,11806425149670160719904),(1399,106390084321065885076029457),(1404,1121502422235340957),(1409,136905372336301),(1410,13577312602189237706800),(1411,86441553765684210439553055),(1416,136905372442797),(1417,1121524412534620214),(1426,7600923328665922953231),(1427,8265136755452319170704),(1428,1080949679992610877),(1429,1080949679992332315),(1434,136905372663992),(1440,10551803340134145040398),(1448,927828388549615631),(1463,1080949679992872993),(1473,8321753115),(1475,8117414155483744403483),(1476,124806851911818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa8c3af803d1609 0x26cc1968309065e 0x1ccc02082570332 0x1f442f82530cce) (w 0x61c1a486e100ea 0x2542eb87470d7e 0x27c29788490c52 0x1d74019870503de)) (q (w 0xa3438e800f0016 0x95c54940418002 0xabc179832f01c2 0x3ec41c89c905ba) (w 0x14bc3b1804102c6 0x2c35f81870002 0x7bc3ae800f0e8e 0xcc382828d0e3a))) (q (q (w 0x10604a859d0bae 0x1c140f7823511d5 0x1d64146871d0066 0x7b45c4409f8082) (w 0x58c03a89d5014b 0x1043ac809f01f6 0x1c140f780950b3a 0x2c35f81870066)) (q (w 0xa3438e800f0e8e 0xe04030400b8eba 0x98c333875f080e 0x1d1c00a825704c2) (w 0x1c74007800b0002 0x84c07d8033851a 0xd141a183c70bfa 0x1afc08780328083)))) (q (q (q (w 0xd0c1e385fd0082 0xce146871d068a 0x1afc33381a50d1d 0xcc03a808900fe) (w 0xce146871d0016 0x1d64010845d00c1 0xce00580010066 0x63c087827b0ccd)) (q (w 0x129c0e986a504fa 0x1c74007874708ba 0x1060058173051a 0x1c14019800100c2) (w 0x2560a788288067 0x34a030c0610001 0x7d204fc5d70082 0x212440d83c700ea))) (q (q (w 0x1043ac80d30b9a 0x1d1c1a2834313aa 0xcc0f7800b001e 0x60a020c28d0e3a) (w 0xd1c1a28a3b0152 0xa3438e800f0e8e 0x2e03a80330016 0x1d641e3809f0bf9)) (q (w 0x13a442f80750016 0xd141a1804109d6 0xa3438e800f0e8e 0x2ab4553400b8066) (w 0x277414084d3014e 0xc343ad800b0ebe 0x18400787470eca 0xa3438e81ef0e66))))) (q (q (q (q (w 0x4e40b0400b8066 0x3f409440338102 0x12ec36f40418016 0x2a9a030c22d01c6) (w 0xcc204fc4db05e6 0x1af409d86a310ae 0x48445b40b58e62 0x22643a688e308f2)) (q (w 0x13bc4b9809b016a 0x1d2427d87510eae 0x8401589e90002 0x26e3a584fd0186) (w 0x112c11a8a9d1425 0x30c04d810f088e 0x26e04f89f709fa 0x4842ad84790e95))) (q (q (w 0x132c29089070e9a 0x153c2a687510a02 0x1d5c2778021166a 0x2d604d82ed03b6) (w 0x83c537840109c1 0x2ee0b9819711c6 0x15442a98479008d 0x18442a5864d0a42)) (q (w 0x2ec282849f0996 0x1d4441487490242 0x1d3427c83b1076a 0x2d4227845d0186) (w 0x13bc398809b05da 0x11e3ab802b0482 0x231a04dc7c102c1 0x10b408f40b5833a)))) (q (q (q (w 0x5f435e40bb891a 0x32610f86850cca 0x34004822d142d 0x2312067c105027a) (w 0x2942071c3810822 0x19240b040e7956a 0x1e8436481791652 0xaa41d5829a81d7)) (q (w 0x2ca437780eb0296 0x7f42ca864d0b1a 0x7dc35687a111ba 0x1b240b087b70b9a) (w 0x7dc0758225064a 0xc940b087b70b9a 0x20e400e40eb8d92 0x1f745b7849a81fb))) (q (q (w 0x4a60ce8880823f 0x4e623c88111329 0x2c209ec5330e51 0x1514437807505ba) (w 0x6bc0668335046a 0x1d440ef801d11d6 0x41c000813d001e 0xb7409c87a08163)) (q (w 0x1d443be80cf1556 0x5cc1468729001e 0x6740d082150f0e 0xe9a09cc9d10162) (w 0x1df43c3811f01be 0x2bc3f840df8d5a 0x2422380e912ea 0x4c412880b1001a)))))) (q (q (q (q (q (w 0x1ab400787510316 0x4e4082877d0d26 0x2c422e80688163 0xd94304880d01be) (w 0x1d440c5813104a2 0x1df434986ad001e 0xe72058c139020a 0x247c074800111b6)) (q (w 0x203406f80b1034a 0x9440c583650c12 0x1a4c00781050ea2 0x1df409c86ad0262) (w 0x2c414687288163 0x1ec00e40b18e7e 0x5fc03c89750cde 0x1d4405886c9001a))) (q (q (w 0x1cfc0c2830d001e 0x3c3a880b10d92 0x3c3a881590f42 0x409e80b10d92) (w 0xe643d680ea80f7 0x1b24595814707d2 0x2c4007875102f2 0x1ab43be87a108fe)) (q (w 0x14cc394800d02fe 0x25d400e40df80f6 0x2cac07580b3023f 0x2ca405881790d92) (w 0x1e8423f800f0ea2 0x340bf86ad0efa 0x1ca403d873f01be 0xcc020407b8a66)))) (q (q (q (w 0x1ec00040b382be 0x37e005856480f7 0x1792075c00b1079 0x2c2d041398016) (w 0x51e0058558827b 0x19120a5c00b1325 0x2c099414f8016 0x56600584b08267)) (q (w 0x2232002c00b0009 0x2c00f41798016 0x4ae005812a803f 0x4b2005c00b0435) (w 0x3c030412d82ae 0x5f60ec81b280c3 0x2320bfc00f039d 0x79400e408d801a))) (q (q (w 0x29e0f780a68307 0x17e02f809d10bd 0x17e02f828d0e5d 0x276269802701c5) (w 0x38e39881870d75 0x61623c88150fc9 0x297c15383750079 0x1734307832d065e)) (q (w 0x63e4048550830f 0x64e0eb80c3121d 0x3ba0e7c2b71391 0x45405c40ef8516) (w 0x72418d4115865e 0x11dc0bc800b0b92 0x3aa0e4c0ff08f2 0xf0c1b083910bb2))))) (q (q (q (q (w 0x12743078849078a 0xcbc19582670392 0x1f940b180ff022e 0x11442eb859d0066) (w 0xce1ed817b08a6 0x99c268815911e5 0x89c0c340ff84d6 0x3fc196850b0a12)) (q (w 0xd843db80030b9a 0x119c2ec861f02c2 0x1274075813d08f2 0x18cc1e283c30422) (w 0x114401985fd0c36 0x1422001c3db08a6 0xc6a019c63302b2 0xcbc17081170f7e))) (q (q (w 0xcc2eb859d065a 0x142c2c9815e8067 0x10406f84d1026a 0x187c01981c70396) (w 0x11dc0bc813d0b92 0x114c228847908f6 0xc042808107b6 0x127440e86308067)) (q (w 0x3c406d859681bf 0x13bc23c818e81b7 0xa8451483d30e5e 0x2cd408c85210412) (w 0x3ae3948b13121e 0x19a078c00f1585 0x45e00780ff851a 0x37209ac9d10579)))) (q (q (q (w 0x113206ec45702a6 0x2409ec44b0e12 0x1a8a004c36d021a 0x43629c86650312) (w 0x56642b80790191 0x45c4718009022e 0x38c39c40098012 0x45c0ac88e281c7)) (q (w 0x954104819882b3 0x45c0cb415f84a6 0x5ee227802082c3 0x4d60b081730269) (w 0x45c0b9816502e9 0x45c107813502c2 0x129c1bd8154826b 0x4340454161816e))) (q (q (w 0x5cc08b8161021b 0x43608b810c82c3 0x3720b2c1730321 0x1b7a036c13f00da) (w 0x12b4056806d0ad2 0x45c0b9848b13a2 0x1b608681650012 0x1b7c00981950031)) (q (w 0x5cc4e88009022e 0x2b606280ec8027 0x154056848b02c1 0x4c09f859b13be) (w 0x4d4086806d02e6 0x1b60b984aa8027 0x12a2056c5bd0039 0x62c14140dd82e6))))))) (q (q (q (q (q (q (w 0x45c06e815303e6 0x22c036800108ba 0x22e36380fe80db 0x13b206ec10710d9) (w 0x7140e081d110fa 0x101c00480e501ba 0xfdc1fe8a67016e 0x26009813500da)) (q (w 0x240b9800d0115 0x214c11840098026 0x2600481588027 0x1b5a036c27f0039) (w 0x15044e880b5051a 0x232045c4bb033a 0x16e0cf805b027e 0x23659a82bb121d))) (q (q (w 0x1dda05bc3090659 0x6e412540dd8f86 0x57c4e440e58376 0x69a076c1ef039e) (w 0x1e9a07fc0751366 0x7bc07f810d852a 0x2240864117877e 0x1343a18117003a)) (q (w 0x7cc56187810f16 0x13600081570a5e 0x42440283850c01 0x25d407f80fb0222) (w 0x18fc35840ff83de 0x170c427864d00f2 0x2c1c0f285950dd6 0x1e9c18680ff003a)))) (q (q (q (w 0xefc29781f31586 0x240268ad70276 0x3fe07d8974809b 0x35a026c04d0001) (w 0x2b3a086c12d01fe 0x1244c0404d809a 0x9c416e816c8223 0x1efc2ca85c3047e)) (q (w 0x3fe09d830d01fe 0x90a026c04d1459 0x741238923101a 0x4ec07f830d089e) (w 0x1e2c3a187a70042 0x13408bc52f03e6 0xfd404a814c82b3 0x136561804d02b2))) (q (q (w 0x275204ac0ff0039 0x134000414d837e 0x4b40228920809b 0x240268ace825b) (w 0x3b4494885e809b 0x3fc29787a682b3 0x1e9c1ed818482c3 0x596044852f073a)) (q (w 0x28b40b281610039 0x2b5c5668ac7009a 0xdbc01e41619586 0xc24183887714c2) (w 0x246c0de85990136 0x19cc3f2826d07be 0x26e37b813b034e 0x1edc583810d0039))))) (q (q (q (q (w 0x1ac418580d30b9a 0x14bc3cf809b00f2 0x5840268ad7145a 0x332026cacd1586) (w 0x45c3c04079814a 0x3e204dc04d0a5e 0x8340bb407980f2 0x26c297802106ce)) (q (w 0xd9c0fd404d809a 0x11f42fa409b8042 0x240268ac2814b 0x142a026c00103e6) (w 0x3b2066c3db030e 0x3b207cc07501f6 0x1272086c1ef0222 0x332088c3d50906))) (q (q (w 0x2de2e680b70c52 0x3360f780e713d9 0x7404482630009 0x5cc4db80c881cf) (w 0x193411c82708193 0x17342e785c11036 0x24b41954117861a 0xa3c59a416189de)) (q (w 0x246427c80c3013a 0x78204ec0510702 0x1e343ba86751706 0x1f408a87f482cb) (w 0x15fc4cc86630d06 0x60a03ec5d70b3a 0x1ddc06e80ff061a 0x17602e87c90e72)))) (q (q (q (w 0x175c03e89990e69 0x5c0b2805d0c36 0x75c4628257089e 0xf4c1a9840b0822) (w 0x1342698533013a 0x6b4061808c80bb 0x14448c80ef09f2 0x8c58181ac80fb)) (q (w 0xa4096803f115a 0x3ec16e82bb087a 0x171c2238b35121e 0xd4c0ae81a908b2) (w 0x55c299807d07a6 0x8e000805d009a 0x1202ec84904b5 0x2962002c83501ca))) (q (q (w 0xa6406d407d8a66 0x51c05987010832 0x11dc09581390016 0x20404280df0066) (w 0xe229800308a2 0x91a005c21d0285 0x1cfc18680ff1186 0x34a019c3db0f42)) (q (w 0x1dd4049830d022e 0xcc040c76f0e6a 0x22840694033919a 0x1e343c3830d01fe) (w 0x23639c87690eee 0xf5c38081790d05 0x27636c873b0a16 0xf4257826b065d)))))) (q (q (q (q (q (w 0x1b6429b809d06ea 0x2a01ec0d3062e 0x95c512824f05da 0x7bc26584db0a16) (w 0x56403a80528017 0x2c401885906ba 0x193415480e7007a 0x185430885d710ee)) (q (w 0x1cfc23c849d0c36 0x1cec36c87370e8a 0x61407f88c28017 0x1f2a01ec77d0f42) (w 0x1a6204ec8f101f2 0x1e6437d809d0006 0xe09d853701fe 0x24f43db86fb016d))) (q (q (w 0xc00e8263160e 0x2140b140038a6e 0x10609b814b0082 0x5e4020824512e9) (w 0x1063bc86e90d16 0x8c4327836f029d 0x10400e8263003e 0x20343e4849d0222)) (q (w 0x17342ea87b71092 0x1de43c1830d01a6 0x2c01e80030dd2 0xc04087668007) (w 0x252a001c08d0066 0x5c30784471036 0x344299849d01f6 0x1bc55f813b08f2)))) (q (q (q (w 0xc560807d057e 0xe0008023009a 0x2e0d4845f0181 0x64c0618a9d088d) (w 0xbcc4a8401f83ae 0xce0b08a288047 0x9c18682dd0a42 0x5c3978b35121e)) (q (w 0x11fc28d83cc804f 0x1054397803d9046 0x1a7c39082c1088e 0x106007871901aa) (w 0x213c326863f0e5d 0x3ec06b85950b86 0x1c8438c869f0082 0x4007853301aa))) (q (q (w 0x11e400d87288083 0x105400b872f0b8e 0x5c38f8721088e 0x254c330401b801e) (w 0xf4c52c83dd09a6 0x3ec014800f0e3e 0x1c8c0e180f10036 0x55c0078001051a)) (q (w 0x7140a6401b8082 0x8422c81488053 0x14cc00b80208083 0x6c03ec00f00df) (w 0x132c291401b8002 0x9244f0825b03c6 0x6e004801a8103 0x198c3a28aef0e7d))))) (q (q (q (q (w 0x1f400040858e6e 0xb6016824c80fb 0x6b417a81030679 0x23644f84d30476) (w 0x2be44e8805b0dad 0x206c326863f0d3e 0x183c308802d0ada 0x2b0c51388bd0c36)) (q (w 0x5c397872108f2 0x6c35c871f0e32 0xa3400787230e52 0x2b0a016c00100fa) (w 0xb6016800f011a 0x1e9a020c5f10081 0x55202dc743070e 0x23606281531026))) (q (q (w 0x2ba04ec21d0039 0x90405540af8482 0x2ce127801c8157 0x7205bc1ef0039) (w 0x28400e4097812e 0x2a6054801c8143 0x72061c4f50039 0x79c00e40c58fda)) (q (w 0x35e12084e081a3 0x7206dc8870039 0x36400e40dd84ba 0x37e0b3801c81b3) (w 0x72072c9b30039 0x29e400e40e78466 0x3c6158801c81df 0x2fa07cc2810039)))) (q (q (q (w 0xacc00e40bf8482 0x28e051801c81ff 0x72067c241019d 0x17c00e41038252) (w 0x29e053801c80bf 0x72088c15f0039 0x73c00e411593e2 0x436086801c822f)) (q (w 0x72011c0230039 0x3b400e41299522 0x336066801c81db 0x72048c0910039) (w 0x18fc000401d804e 0x18442b6881b0c9a 0xf7424e861b0c1e 0x11ec397807d0e3e))) (q (q (w 0x1a7c39187190e42 0xb40d18661033e 0xa3400d86b900ce 0x224c01e401b801e) (w 0xb6390872f004f 0x35434f87190002 0x3e00d800f051a 0x66a00dc0270e41)) (q (w 0x48c064403d8356 0x102033c85702e6 0xc35d407d80ea 0x38c064c00f0e62) (w 0x3c03340e3801e 0x48e0d0817c80cf 0x4ae0e281bf13b9 0x136007804d0f99)))))))) (q (q (q (q (q (q (q (w 0x2a403780dd01d9 0x332054c001009a 0x155c47c819905da 0x33605b80230fa6) (w 0xa44ed8109006d 0x2dc00380e713aa 0x1bc00380cd0142 0x2014c0010152)) (q (w 0x734339403780de 0x1d404c844f002a 0x1e2c03c8021021e 0x7cc1ce852f04c6) (w 0xa400780370002 0x206407b406f809a 0x6dc31c82fb00e6 0x7ac0b586370176))) (q (q (w 0x8d419a80e90226 0x10ac0a281af04be 0xd9c010810f11d6 0x1bc01b804d001e) (w 0x212037c0090136 0x1d404780050c36 0x1cc439f82630e76 0x612002c029001e)) (q (w 0xd9c03a863707a6 0x1d5c3a581e90082 0x3c39886bd0e9a 0x634055407380de) (w 0x7a40208399000a 0x1c01486bb0e72 0x112002c06f006e 0x3ec402830502a2)))) (q (q (q (w 0x6d4006805904be 0x63402783b70156 0x1d40f483990c6e 0x3c131804106ce) (w 0x1bc01b80070052 0x1f4123400780e6 0x1e1c3d0877d061a 0x14039806f000e)) (q (w 0x98c0bd80f4800f 0x1b2436286c30d9e 0xa40398005000e 0x238c002c09b0002) (w 0x1bc0028067001e 0x1e4068274800b 0x14027c1f100dd 0x1ff400385b6800b))) (q (q (w 0x2c40f182dd017e 0x1d424c8235066a 0x6bc475813d089e 0xd9c010810f0082) (w 0xdc0028029001e 0x1bc0fc804f00de 0xc35c40058012 0x14146800f0e36)) (q (w 0x289a010c02b000f 0x34c2ea880d03fe 0x1b2436286cf061a 0x3c06480030d82) (w 0x1e0108007000a 0x1d5c010c1850e95 0x1af43a6812113d2 0x1400380e3001e))))) (q (q (q (q (w 0x1b3c49e86c28053 0x1b2436283db04c6 0x38c01480030d82 0x1e0028007001e) (w 0xa34007802b0e35 0xd740298a2c8053 0x111c22680b1089e 0x3b411a898100ea)) (q (w 0x2b0c002810f016e 0x22c34f4037800e 0x24f413680270cc2 0xa3438c872f0e42) (w 0xa4394800514b2 0x20ba020c28d000e 0x95c39a8775127a 0x113c1ae80b300a6))) (q (q (w 0x384223844d013a 0x3f408b823500ea 0xa400280b7019a 0x43c04880370046) (w 0x332027c041000e 0x140278215012e 0x1040488037000e 0x43c05b8980806f)) (q (w 0x10401b80b1009f 0x28c5634037800e 0xdc1468723009e 0x24f43904037800e) (w 0x296413187190e5e 0x3c38d8729000a 0x26fa020c28d006e 0x20d44c08499164a)))) (q (q (q (w 0x1a8c30d80cf00c2 0x1cc423c8027144e 0x1d2c00780050e92 0x43c01b800f0eae) (w 0x1332027c041000e 0x234c39a4015802a 0x20342238a27082a 0x17342ea844f1036)) (q (w 0x21ec0228ae3105a 0x14e1318005001e 0x1d408d80150125 0x78c09f835d0fe2) (w 0xae409e8215005e 0x14c06780b51302 0x43c02782631306 0x1401b828d001e))) (q (q (w 0xe74017c0070082 0xd941bf80c6809f 0x1f843ee812500ae 0x226c50a80b50fe2) (w 0x43c058875104ae 0x854143801480a7 0x114c31840578ede 0xd9449c80870c12)) (q (w 0x1ab43ee8125108e 0x285405a87f10fc2 0x1a4c012805300ae 0x17bc3be813d06ba) (w 0x26040f18983130a 0x1e3c3778037021e 0x2c439f800f0ea2 0xbc002876f000e)))))) (q (q (q (q (q (w 0x52012c041009e 0x1da410a866d00fe 0x1e32017c78704c6 0x1063bb86ab004e) (w 0x2d409e835d005d 0x1ce40878041019e 0x1c1468723000a 0xdc012800f0e9a)) (q (w 0x42c08a40078002 0x68415680ef02fe 0x3c01e8044804b 0x5a408f402f800e) (w 0x1d0c358810f0616 0x134012802b0a5e 0x965618001000e 0x1ac201bc00f1089))) (q (q (w 0x202020c0b500b6 0x21dc02086eb0086 0x1704424881b0c9a 0x17342e785d30f8e) (w 0x98c56187a71332 0x14bc3a18005145a 0x9402680370002 0xb438c402580d2)) (q (w 0xa3406a802d8d3e 0x2ca01bc001000e 0xc406f89f5013a 0xbc06985cd0f6e) (w 0x1d4011802b007a 0x11740938a510222 0x1c0128037016e 0x173402e865a805f)))) (q (q (q (w 0xcbc433896106ba 0x4a41528257088a 0xbc086804901f6 0xb740158005001e) (w 0x49c528811100ea 0x2dc003802508ba 0x258c5a0402b806e 0x1ae452e869f0616)) (q (w 0x3c38d871901aa 0x1d5a017c005051a 0x1a8c398874b004e 0x34a01bc03d001e) (w 0xc43db85cd008a 0x1400786bb16a2 0x294238402f805e 0x20c3b386a71082))) (q (q (w 0xc600280310112 0x1b0c34d80270d9d 0xbfc14c851f0062 0x85c3db85c11036) (w 0x2b8c3fc85cd0376 0xbc022806304c6 0xac01b803d001e 0x246a017c007004a)) (q (w 0x18742ec813306c2 0x278401d803909a2 0x15ec31480b9006a 0x1d2433283df0096) (w 0x3c39886dd0d7a 0x1dc2534031800a 0x142a01ac45d052e 0x173431487db1176))))) (q (q (q (q (w 0x25241ae815a806f 0x1edc4248005025e 0x74c44c8291006e 0x4bc01880350362) (w 0x117400c802f0932 0x9429b8005001e 0x6600080070056 0x1ca43be80950f41)) (q (w 0x1cfc0078751051a 0x1e82015c0190d92 0x170c01e86ad0c7e 0x2c1c2ca864d109e) (w 0xac3b780010e7e 0x94364877d000a 0x1e82017c0070032 0x173401784991332))) (q (q (w 0xac3be8b070f6e 0x1d4439f876f0d92 0x66002800f0032 0x17c34f801b0e31) (w 0xf408781070282 0x6e14680c501e2 0x236a015c28d0059 0xac08780b7046a)) (q (w 0x1400d80350342 0x6e00380250032 0x212443b81811111 0x27342e685d30f8e) (w 0x198434f83df00fe 0x3c38d87190e3e 0x1f3a015c005051a 0x43c265871b04c6)))) (q (q (q (w 0x129c13d83d303aa 0xa3400781a5052e 0x1c012845d0032 0x2bc3f8402d8036) (w 0x236c152800d01d2 0xd40d0802b021e 0x25ec00d802d0932 0x94002800f08ba)) (q (w 0x6e0008019000e 0x1ca4003807b04b1 0xae00c828d0036 0x14152810f11b5) (w 0x6c394807b0056 0x1c14680250032 0x8b425d817e800f 0x1e00480068033))) (q (q (w 0x32200dc0f9152d 0x8c00d4025800a 0x6e03280a7016e 0xa340128029003a) (w 0x82011c00709a6 0x1c6c023891907a6 0x1c0078757051a 0x38c007874d13d2)) (q (w 0x86002804d0046 0x84002800f0005 0x7438c40038002 0x6c0148007051a) (w 0x222a00dc00709a6 0x2d0459a87b705ba 0x297434f80170616 0x3c38d871901aa))))))) (q (q (q (q (q (w 0x6c0038005051a 0x1ac5c3891a803b 0x6c4095803f06ba 0xbb40d684450cca) (w 0xf4c20380bd087a 0x2cd448788ad0b8e 0x26340d9890501e6 0xc00e800b08ba)) (q (w 0x3c0028749000e 0x4c334401d809a 0x3ec1ae86b302c6 0x295416e88db088a) (w 0x2cd42e383d3080e 0x14005845d120a 0x1c02680030036 0x472001c001003a))) (q (q (w 0x4e36786c503fe 0xb74222884d1329 0x2cd42e383d314aa 0x2c009845d120a) (w 0x134003801b0d9e 0x1b0400786bd0d76 0xc36580050006 0x215c0be88e28007)) (q (w 0x3c026800302e6 0x32c0814003800e 0x11ec09880fe8017 0x1a0434f84550616) (w 0x1c64391872d0e42 0x36c00580e5016e 0xa34056809700da 0x2e0148003000e)))) (q (q (q (w 0x23d427280710a2d 0x4406c80d109ae 0x41408b80fd046a 0x1407c80c302fe) (w 0x2dc0018983000e 0x7ca005c00b1586 0x9c3d34011801e 0x1d0c3c080138d62)) (q (w 0x260c00c801d8a5e 0x5200cc0031586 0xf74067813d06ba 0x74021810f04c2) (w 0x442978a2d0dd6 0xc561800b000a 0x232005cac70032 0x2c00180070342))) (q (q (w 0x14bc3a187810026 0x4d400d400b8012 0x2c00180070246 0x3c07587208023) (w 0x48c39181350a06 0x5c003800b0006 0x2c9c2344013851a 0x6b40288b110822)) (q (w 0x7ac0b8871700aa 0x260409f84d3130a 0x1c045810f141a 0x1c0918005019e) (w 0x4400180130016 0x4600180131306 0x2600580090035 0x46410480330e5d))))) (q (q (q (w 0x2cd448782dd0a42 0x1c6400b869f0616 0x134c146800f0e36 0x340574013800e) (w 0x3c0db80d702de 0x171a002c10f000a 0x6b2006c8db08ba 0x1c5c00f809f050a)) (q (w 0x4c00384d3021e 0x3e001800b0022 0x43c007800d0009 0x2c00180131306) (w 0x160048011000e 0x6cc06084930201 0x134c0028173026a 0xc003800b0022))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h76 h95 h97 h107 h111 h115 h117 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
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
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2395609 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z997 82),Z2054,Z3704⟩,⟨Z315,Z1222,Z2341,(R Z3923 u76 76)⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R Z2805 u126 126),(R Z4018 u93 93)⟩,⟨Z784,(R u98 Z1829 98),Z3405,(R Z4131 u109 109)⟩⟩,⟨⟨(R u1 Z103 1),(R u117 Z1065 117),Z2117,Z3799⟩,⟨Z342,(R (R Z1286 u93 93) u121 121),Z2474,(R Z3945 u93 93)⟩,⟨Z590,(R (R Z1548 u93 93) u126 126),Z2965,(R Z4040 u109 109)⟩,⟨Z807,(R u34 Z1906 34),Z3489,(R Z4164 u126 126)⟩⟩,⟨⟨Z194,Z1129,(R u107 Z2205 107),Z3857⟩,⟨Z399,Z1337,(R u115 Z2630 115),Z3969⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z1657 u95 95) u128 128),(R u59 Z3080 59),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z3589,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z244,Z1190,Z2261,Z3901⟩,⟨(R u65 Z443 65),Z1406,Z2699,Z3989⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1770 u43 43) u51 51),Z3323,(R Z4097 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z3637,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),Z2058,Z3739⟩,⟨Z320,Z1226,Z2368,(R Z3928 u76 76)⟩,⟨(R u107 Z554 107),Z1502,(R (R Z2883 u55 55) u64 64),(R Z4024 u109 109)⟩,⟨Z788,(R u98 Z1839 98),Z3434,(R Z4138 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1095 18),(R u34 Z2137 34),Z3826⟩,⟨Z346,(R u18 Z1303 18),(R (R Z2485 u111 111) u128 128),(R Z3951 u109 109)⟩,⟨Z620,(R (R Z1628 u31 31) u64 64),Z2989,Z4046⟩,⟨Z817,(R u34 Z1922 34),Z3498,Z817⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1154 u31 31) u55 55),(R (R u107 Z2220 107) u123 123),Z3868⟩,⟨Z403,(R u59 Z1351 59),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3977⟩,⟨Z694,(R u34 Z1714 34),(R (R Z3118 u123 123) u128 128),Z4067⟩,⟨(R u18 Z887 18),(R (R Z2005 u111 111) u119 119),Z3604,(R u18 Z887 18)⟩⟩,⟨⟨Z277,Z1198,Z2294,Z3906⟩,⟨(R u65 Z450 65),Z1418,(R u125 (R u117 Z2743 117) 125),(R Z3997 u109 109)⟩,⟨(R Z772 u111 111),(R u107 Z1790 107),Z3335,Z4105⟩,⟨(R u115 Z950 115),Z2039,Z3644,(R u115 Z950 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),Z2062,Z3759⟩,⟨Z331,Z1231,(R (R Z2379 u109 109) u126 126),(R Z3933 u76 76)⟩,⟨(R u107 Z558 107),Z1510,(R (R Z2907 u119 119) u128 128),Z4030⟩,⟨Z792,Z1854,Z3458,Z4146⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u98 Z2152 98),Z3831⟩,⟨Z352,(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨Z628,Z1643,(R u63 (R u59 Z3025 59) 63),(R Z4050 u93 93)⟩,⟨(R Z824 u76 76),(R u98 Z1937 98),Z3536,(R Z824 u76 76)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1179 u95 95) u119 119),Z2236,Z3878⟩,⟨(R u1 Z408 1),Z1375,(R Z2671 u51 51),Z3981⟩,⟨Z721,(R u98 Z1736 98),(R (R Z3198 u61 61) u64 64),Z4075⟩,⟨(R u82 Z902 82),(R (R Z2010 u111 111) u119 119),Z3616,(R u82 Z902 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1211,(R (R Z2302 u47 47) u61 61),(R Z3915 u121 121)⟩,⟨Z462,Z1427,Z2767,Z4010⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1803 34),Z3351,(R Z4111 u121 121)⟩,⟨(R u115 Z962 115),Z2043,Z3661,(R u115 Z962 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1046 u53 53),Z2083,Z3763⟩,⟨Z335,Z1254,(R (R Z2456 u47 47) u64 64),(R (R Z3939 u76 76) u126 126)⟩,⟨Z585,Z1516,(R u59 Z2915 59),(R Z4034 u93 93)⟩,⟨Z796,(R u117 Z1881 117),Z3464,(R Z4151 u126 126)⟩⟩,⟨⟨Z158,(R u82 Z1119 82),(R u98 Z2160 98),Z3849⟩,⟨Z378,(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3964⟩,⟨Z633,(R Z1653 u95 95),(R u59 Z3073 59),(R Z4056 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3543,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1184,(R u107 Z2252 107),Z3896⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R u115 Z2681 115),(R Z3985 u93 93)⟩,⟨Z726,(R u98 Z1742 98),Z3317,Z4079⟩,⟨(R u82 Z909 82),Z2016,Z3620,(R u82 Z909 82)⟩⟩,⟨⟨Z307,Z1215,Z2332,(R Z3919 u76 76)⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1441 u76 76),(R u117 Z2782 117),Z4014⟩,⟨Z780,Z1824,Z3380,(R Z4125 u109 109)⟩,⟨(R u18 Z972 18),Z2047,Z3682,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u82 Z998 82),Z2055,Z3706⟩,⟨Z317,Z1223,Z2343,(R (R Z3924 u76 76) u93 93)⟩,⟨(R Z536 u43 43),(R (R Z1473 u31 31) u61 61),Z2859,Z4019⟩,⟨Z785,(R u98 Z1836 98),Z3417,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1081 18),(R u34 Z2125 34),Z3800⟩,⟨Z343,Z1288,Z2479,Z3946⟩,⟨Z591,(R (R Z1551 u93 93) u126 126),Z2966,Z4041⟩,⟨Z811,(R u34 Z1910 34),Z3491,(R Z4165 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),Z1132,(R u107 Z2211 107),Z3860⟩,⟨Z400,Z1341,(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3971 u109 109)⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 (R u1 Z1663 1) 34),(R u59 Z3081 59),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z3591,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1191,Z2266,(R Z3902 u93 93)⟩,⟨(R u65 Z446 65),Z1407,(R u125 (R u117 Z2731 117) 125),Z3991⟩,⟨(R (R Z749 u31 31) u47 47),(R u107 Z1777 107),Z3325,Z4099⟩,⟨Z917,Z2028,Z3639,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1008 82),Z2059,Z3741⟩,⟨Z328,Z1227,Z2370,(R (R Z3930 u76 76) u109 109)⟩,⟨Z555,Z1503,(R (R Z2884 u55 55) u64 64),Z4025⟩,⟨Z789,(R u98 Z1840 98),Z3439,Z4139⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u98 Z2145 98),Z3827⟩,⟨Z347,(R u18 Z1305 18),(R (R Z2486 u111 111) u128 128),Z3952⟩,⟨Z621,(R (R Z1629 u31 31) u64 64),Z3007,(R Z4047 u121 121)⟩,⟨Z818,(R u34 Z1924 34),Z3506,Z818⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3873⟩,⟨Z404,(R u59 Z1357 59),Z2647,(R Z3978 u121 121)⟩,⟨Z695,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),(R Z4069 u109 109)⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),Z3613,(R u18 Z890 18)⟩⟩,⟨⟨Z281,Z1200,(R (R Z2297 u47 47) u61 61),(R Z3908 u109 109)⟩,⟨(R u65 Z452 65),Z1421,(R u125 (R u117 Z2744 117) 125),(R Z3998 u109 109)⟩,⟨(R (R Z773 u95 95) u111 111),(R u115 Z1791 115),Z3337,Z4106⟩,⟨(R u115 Z952 115),Z2040,Z3647,(R u115 Z952 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),Z2063,Z3760⟩,⟨Z332,Z1234,(R (R Z2380 u109 109) u126 126),(R Z3936 u76 76)⟩,⟨(R Z559 u76 76),Z1513,(R (R Z2909 u119 119) u128 128),(R Z4031 u121 121)⟩,⟨Z793,Z1867,Z3460,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u98 Z2154 98),Z3832⟩,⟨Z353,(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),(R Z3960 u126 126)⟩,⟨Z630,Z1644,(R u63 (R u59 Z3031 59) 63),(R Z4051 u93 93)⟩,⟨(R Z825 u76 76),(R u98 Z1942 98),Z3538,(R Z825 u76 76)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1180 u95 95) u119 119),Z2241,Z3879⟩,⟨(R u1 Z411 1),Z1381,(R u115 Z2678 115),Z3982⟩,⟨Z722,(R u98 Z1737 98),(R (R Z3199 u61 61) u64 64),(R Z4076 u121 121)⟩,⟨(R u82 Z903 82),Z2011,Z3617,(R u82 Z903 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1212,Z2329,Z3916⟩,⟨Z472,Z1429,Z2768,(R Z4011 u121 121)⟩,⟨Z777,(R u34 Z1810 34),Z3359,Z4112⟩,⟨(R u115 Z963 115),Z2044,Z3665,(R u115 Z963 115)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1052,(R Z2088 u43 43),Z3764⟩,⟨Z336,Z1259,(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z586,Z1525,(R u59 Z2916 59),Z4035⟩,⟨Z797,(R u117 Z1894 117),Z3465,(R Z4152 u126 126)⟩⟩,⟨⟨Z159,(R u82 Z1120 82),(R u98 Z2161 98),Z3854⟩,⟨Z387,(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),(R Z3965 u93 93)⟩,⟨Z634,(R (R Z1654 u95 95) u128 128),(R u59 Z3074 59),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3560,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1185,(R u107 Z2254 107),Z3897⟩,⟨Z429,(R (R Z1393 u95 95) u123 123),(R u115 Z2682 115),(R Z3986 u93 93)⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3318,(R Z4083 u109 109)⟩,⟨(R u82 Z910 82),Z2019,Z3632,(R u82 Z910 82)⟩⟩,⟨⟨Z308,Z1216,Z2333,(R Z3920 u76 76)⟩,⟨Z512,(R Z1446 u76 76),(R u117 Z2783 117),(R Z4015 u126 126)⟩,⟨Z781,(R u98 Z1826 98),Z3392,(R Z4126 u109 109)⟩,⟨(R u18 Z974 18),Z2051,Z3684,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z999 82),Z2056,Z3733⟩,⟨Z318,Z1224,Z2344,(R Z3925 u76 76)⟩,⟨Z550,Z1500,(R (R Z2880 u55 55) u64 64),Z4020⟩,⟨Z786,(R u98 Z1837 98),Z3424,Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1089 18),(R u34 Z2126 34),Z3813⟩,⟨Z344,(R u18 Z1297 18),(R (R Z2482 u111 111) u128 128),Z3947⟩,⟨Z618,Z1606,Z2977,Z4042⟩,⟨Z812,(R u34 Z1911 34),Z3495,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1151 u31 31) u55 55),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3861⟩,⟨Z401,(R u59 Z1345 59),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3972⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R Z3097 u64 64),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z3595,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1192,(R Z2275 u76 76),Z3903⟩,⟨(R u65 Z447 65),Z1411,(R u117 Z2733 117),Z3993⟩,⟨(R (R Z750 u31 31) u47 47),(R u115 (R u107 Z1780 107) 115),Z3327,(R Z4101 u126 126)⟩,⟨(R Z941 u51 51),Z2029,Z3641,(R Z941 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),Z2060,Z3756⟩,⟨Z329,Z1228,(R (R Z2376 u109 109) u126 126),(R Z3931 u76 76)⟩,⟨(R u107 Z556 107),Z1504,Z2898,Z4026⟩,⟨Z790,(R u98 Z1841 98),Z3452,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u98 Z2148 98),Z3829⟩,⟨Z348,(R u18 Z1306 18),(R Z2487 u128 128),Z3957⟩,⟨Z622,(R (R Z1630 u31 31) u64 64),(R (R Z3016 u121 121) u126 126),Z4048⟩,⟨Z819,(R u98 Z1932 98),Z3521,Z819⟩⟩,⟨⟨(R u1 Z207 1),Z1161,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3874⟩,⟨Z405,(R u59 Z1361 59),Z2666,Z3979⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),Z4070⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z3614,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z282,Z1202,(R (R Z2299 u47 47) u61 61),Z3909⟩,⟨Z459,Z1424,(R (R u117 Z2749 117) u119 119),Z4000⟩,⟨(R (R Z774 u95 95) u111 111),(R u115 (R u107 Z1792 107) 115),Z3339,Z4107⟩,⟨Z960,Z2041,Z3651,Z960⟩⟩⟩,⟨⟨⟨Z88,Z1023,Z2064,Z3761⟩,⟨Z333,Z1235,Z2435,(R (R Z3937 u76 76) u121 121)⟩,⟨Z573,Z1514,(R (R Z2910 u119 119) u128 128),Z4032⟩,⟨Z794,(R Z1875 u53 53),Z3462,(R Z4148 u121 121)⟩⟩,⟨⟨Z146,(R u82 Z1114 82),(R u98 Z2157 98),Z3842⟩,⟨Z375,(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3962⟩,⟨Z631,Z1646,(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z4053 u93 93)⟩,⟨(R Z828 u76 76),(R u98 Z1943 98),Z3540,(R Z828 u76 76)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1181 u95 95) u119 119),Z2242,Z3881⟩,⟨(R u1 Z414 1),(R (R Z1389 u95 95) u123 123),(R u115 Z2679 115),Z3983⟩,⟨Z723,(R u98 Z1739 98),(R (R Z3200 u61 61) u64 64),Z4077⟩,⟨(R u82 Z906 82),Z2013,Z3618,(R u82 Z906 82)⟩⟩,⟨⟨Z300,Z1213,Z2330,(R Z3917 u126 126)⟩,⟨(R Z484 u2 2),Z1433,(R Z2776 u53 53),(R Z4012 u121 121)⟩,⟨Z778,(R u34 Z1813 34),Z3373,(R Z4113 u126 126)⟩,⟨Z964,Z2045,Z3670,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u117 Z1053 117),(R u107 Z2094 107),Z3793⟩,⟨Z340,Z1264,(R (R Z2459 u47 47) u64 64),Z3943⟩,⟨Z587,Z1538,Z2922,Z4036⟩,⟨Z805,(R (R Z1900 u97 97) u109 109),Z3467,(R Z4162 u121 121)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1121 82),(R u98 Z2163 98),Z3855⟩,⟨Z389,(R u82 Z1331 82),(R u115 Z2623 115),Z3966⟩,⟨Z645,(R (R Z1655 u95 95) u128 128),(R u59 Z3075 59),(R Z4058 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,Z3561,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R u107 Z2255 107),Z3899⟩,⟨(R u65 Z434 65),Z1394,Z2690,Z3987⟩,⟨(R Z746 u47 47),Z1746,Z3319,Z4085⟩,⟨(R u82 Z912 82),Z2020,Z3633,(R u82 Z912 82)⟩⟩,⟨⟨Z309,Z1217,Z2338,(R Z3921 u76 76)⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),(R u117 Z2789 117),(R Z4016 u126 126)⟩,⟨Z782,(R u98 Z1827 98),Z3395,(R Z4129 u109 109)⟩,⟨(R u18 Z981 18),Z2052,Z3688,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),Z2057,Z3735⟩,⟨Z319,Z1225,Z2345,(R Z3926 u76 76)⟩,⟨(R u107 Z551 107),Z1501,(R (R Z2881 u55 55) u64 64),Z4022⟩,⟨Z787,(R u98 Z1838 98),Z3427,Z4137⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1094 18),(R u34 Z2131 34),Z3823⟩,⟨Z345,(R u18 Z1299 18),(R (R Z2484 u111 111) u128 128),Z3949⟩,⟨Z619,Z1617,Z2978,Z4043⟩,⟨Z813,(R u34 Z1918 34),Z3496,(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1153 u31 31) u55 55),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3866⟩,⟨Z402,(R u59 Z1350 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3974⟩,⟨Z677,(R u34 (R u1 Z1668 1) 34),Z3117,Z4065⟩,⟨(R u18 Z886 18),(R (R Z1984 u47 47) u55 55),Z3596,(R u18 Z886 18)⟩⟩,⟨⟨Z276,Z1197,Z2285,Z3904⟩,⟨(R u65 Z449 65),Z1413,(R u125 (R u117 Z2735 117) 125),Z3994⟩,⟨Z755,(R u115 (R u107 Z1789 107) 115),Z3328,(R Z4104 u109 109)⟩,⟨Z948,Z2031,Z3642,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),Z2061,Z3758⟩,⟨Z330,Z1229,(R (R Z2378 u109 109) u126 126),(R Z3932 u76 76)⟩,⟨(R u107 Z557 107),Z1507,(R (R Z2906 u119 119) u128 128),Z4027⟩,⟨Z791,Z1852,Z3456,Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u98 Z2151 98),Z3830⟩,⟨Z349,(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),(R Z3958 u121 121)⟩,⟨Z625,(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3019 59) 63),(R Z4049 u126 126)⟩,⟨Z823,(R u98 Z1936 98),Z3524,Z823⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),Z2223,Z3875⟩,⟨Z406,Z1370,(R Z2670 u51 51),(R Z3980 u126 126)⟩,⟨Z719,(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),Z4072⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),Z3615,(R u82 Z901 82)⟩⟩,⟨⟨Z288,Z1210,(R (R Z2300 u47 47) u61 61),Z3914⟩,⟨Z460,Z1425,Z2753,Z4009⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1802 34),Z3341,Z4110⟩,⟨(R u115 Z961 115),Z2042,Z3654,(R u115 Z961 115)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1037,Z2070,Z3762⟩,⟨Z334,Z1236,Z2446,(R Z3938 u76 76)⟩,⟨Z575,Z1515,(R Z2911 u128 128),(R Z4033 u126 126)⟩,⟨Z795,(R Z1877 u53 53),Z3463,Z4150⟩⟩,⟨⟨Z150,(R u82 Z1115 82),(R u98 Z2158 98),Z3848⟩,⟨Z377,(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3963⟩,⟨Z632,Z1649,Z3071,(R (R Z4055 u93 93) u109 109)⟩,⟨(R Z829 u76 76),(R u98 Z1944 98),Z3542,(R Z829 u76 76)⟩⟩,⟨⟨(R u65 Z225 65),Z1182,(R u107 Z2250 107),(R Z3895 u76 76)⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u115 Z2680 115),Z3984⟩,⟨Z724,(R u98 Z1740 98),(R (R Z3201 u61 61) u64 64),(R Z4078 u126 126)⟩,⟨(R u82 Z907 82),Z2014,Z3619,(R u82 Z907 82)⟩⟩,⟨⟨Z304,Z1214,Z2331,(R Z3918 u76 76)⟩,⟨Z491,Z1438,(R Z2778 u53 53),Z4013⟩,⟨Z779,(R u34 Z1815 34),Z3375,(R Z4124 u109 109)⟩,⟨Z970,Z2046,Z3680,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u117 Z1059 117),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3794⟩,⟨Z341,(R Z1282 u93 93),(R (R Z2460 u47 47) u64 64),Z3944⟩,⟨Z588,Z1540,(R u59 Z2928 59),Z4038⟩,⟨Z806,Z1905,Z3488,Z4163⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1126,(R u107 Z2200 107),Z3856⟩,⟨Z395,(R u82 Z1332 82),(R u115 Z2624 115),Z3967⟩,⟨Z646,(R (R Z1656 u95 95) u128 128),(R u59 Z3079 59),(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z3582,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1188,(R u107 Z2257 107),Z3900⟩,⟨(R u65 Z437 65),Z1400,Z2691,Z3988⟩,⟨(R (R Z747 u31 31) u47 47),Z1753,Z3321,Z4095⟩,⟨(R u82 Z914 82),Z2021,Z3635,(R u82 Z914 82)⟩⟩,⟨⟨Z310,Z1218,Z2339,(R Z3922 u76 76)⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),Z2795,Z4017⟩,⟨Z783,(R u98 Z1828 98),Z3399,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u18 Z985 18),Z2053,Z3697,(R u18 Z985 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
