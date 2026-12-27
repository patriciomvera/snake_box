import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 1761367) (lf 3440955)) (node (lf 1204243) (lf 1396146674501828646) (lf 139103053766869) (lf 3383707)) (node (lf 50031738740763) (lf 1532063) (lf 68727060930667) (lf 136350046027806)) (node (lf 811043) (lf 1679563) (lf 1693419988130136120) (lf 138550948364346))) (node (node (lf 10134610055) (lf 11745452175) (lf 48934106603545) (lf 3260747)) (node (lf 10182981059645553156114) (lf 35737953558553) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 8043618172539944263818) (lf 1679561) (lf 876647) (lf 15436374118)) (node (lf 1026919682631073954) (lf 1843401) (lf 139104597409980) (lf 15704342595))) (node (node (lf 9597722763) (lf 132503030849705) (lf 136904298930377) (lf 3318163)) (node (lf 87421443301523) (lf 1531963) (lf 128108608413863) (lf 133051108442136)) (node (lf 10805829787) (lf 15503777927) (lf 1666395641519816754) (lf 15369355310)) (node (lf 7046832169) (lf 63228026183699) (lf 3383707) (lf 131956025983066))) (node (node (lf 25840603750411) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3424627)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 8855486620552901755048) (lf 133051376877596)) (node (lf 35736342700049) (lf 1663051) (lf 136905641320629) (lf 131953610063926)) (node (lf 129204361715851) (lf 1744981) (lf 3260709) (lf 16108003440)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 1540279456911376406) (lf 3375425)) (node (lf 5570224147) (lf 12416639155) (lf 139103053766813) (lf 10939924496)) (node (lf 120407060603027) (lf 102266796621982) (lf 132507057873069) (lf 12214255651)) (node (lf 1859747) (lf 1941709) (lf 136905574121688) (lf 827456))) (node (node (lf 13355901063) (lf 35737416622125) (lf 123709622509781) (lf 3359063)) (node (lf 117108525703317) (lf 66524816023605) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 85837127663781805736280084) (lf 1876173) (lf 1974385) (lf 16107462768)) (node (lf 127005338443943) (lf 1843345) (lf 3162371) (lf 14362124374))) (node (node (lf 11476787339) (lf 32439284441139) (lf 9150593986187843240136) (lf 3260771)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 127558852591782) (lf 10940022812)) (node (lf 10671546511) (lf 5973286983) (lf 134706483585203) (lf 133052584837166)) (node (lf 12416589993) (lf 118211795902611) (lf 3522841) (lf 1835109))) (node (node (lf 9731956871) (lf 4094074901) (lf 1810525) (lf 3252619)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 7315742795) (lf 100066161770526)) (node (lf 123705863954585) (lf 129207314784459) (lf 139104933028053) (lf 12482773050)) (node (lf 3288703019) (lf 7852433429) (lf 3309867) (lf 16913309820)))) (node (node (node (lf 1105927) (lf 3288719403) (lf 119311441649815) (lf 3506497)) (node (lf 10403111059) (lf 12282388647) (lf 123709890863261) (lf 9664200720)) (node (lf 120407194820755) (lf 1441187618913452064) (lf 139104396091597) (lf 1335360)) (node (lf 1417379) (lf 1663175) (lf 1121530463204868280) (lf 16107044928))) (node (node (lf 900812294115631238) (lf 35737416605713) (lf 136904298930391) (lf 3539287)) (node (lf 30238650343447) (lf 136901614297257) (lf 1876195) (lf 10201071640)) (node (lf 8117414157133615939732) (lf 12027736542807803314182) (lf 1657386792527921200) (lf 16912769148)) (node (lf 127005338427527) (lf 16174915729) (lf 3285391) (lf 131955757547606))) (node (node (lf 13624500363) (lf 133602945179827) (lf 1558296054712647706) (lf 3309933)) (node (lf 118209782145171) (lf 12550824107) (lf 132506789404873) (lf 10469507100)) (node (lf 18144022470673) (lf 14564270279) (lf 134156727763122) (lf 12214337590)) (node (lf 15637749897) (lf 133605361377491) (lf 3359007) (lf 16107962480))) (node (node (lf 11745222795) (lf 16443154611) (lf 51133398229021) (lf 3539321)) (node (lf 1269787) (lf 139100906021037) (lf 129207851638955) (lf 117658348077086)) (node (lf 123705863938193) (lf 129207314768011) (lf 9298276040563618513076) (lf 15033909306)) (node (lf 4094042157) (lf 14295916693) (lf 3277107) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 3154468879) (lf 972895731106496662) (lf 3293509)) (node (lf 14161240211) (lf 1515577) (lf 8265136760400524181660) (lf 15369109520)) (node (lf 120409073868947) (lf 614467) (lf 9298240007367613317292) (lf 14631067738)) (node (lf 1876137) (lf 13557612686) (lf 1711436585126035516) (lf 14362001475))) (node (node (lf 2885804043) (lf 62126769446929) (lf 136903762043033) (lf 3490139)) (node (lf 47830836371475) (lf 833265998702641304) (lf 1892455) (lf 15369175064)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 132506990739632) (lf 11677491246)) (node (lf 8486322024707295297670) (lf 16175079569) (lf 3449251) (lf 15034171482))) (node (node (lf 1171471) (lf 133603213598867) (lf 121510733439131) (lf 3309935)) (node (lf 7895918115861830975622) (lf 1548349) (lf 136905372803273) (lf 15369207836)) (node (lf 35736342749201) (lf 1646729) (lf 112434528969722038816768052) (lf 15033876534)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3522847) (lf 15436914790))) (node (node (lf 6420178585566483398790) (lf 16443220149) (lf 123709890978005) (lf 3391869)) (node (lf 32437673615379) (lf 851282596235411612) (lf 129758144315562) (lf 126454441230366)) (node (lf 1008894837821472912) (lf 5167996941) (lf 2039929) (lf 128655343566906)) (node (lf 7315234829) (lf 16443482325) (lf 3506487) (lf 136355146301546))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 48934106587159) (lf 3506491)) (node (lf 1543675923) (lf 1396146674501828630) (lf 121510733455517) (lf 83572547584016)) (node (lf 87421711769747) (lf 1499311) (lf 110016382146554406048989228) (lf 138549069316126)) (node (lf 1368227) (lf 14832738507) (lf 1693419987324829752) (lf 14362001472))) (node (node (lf 11208351879) (lf 11745419407) (lf 66526426882121) (lf 3342667)) (node (lf 86321931657363) (lf 66524816023607) (lf 133606435250403) (lf 136349106503696)) (node (lf 8043618172539877081226) (lf 1745097) (lf 876591) (lf 15704342563)) (node (lf 1368103) (lf 1974473) (lf 139104597278908) (lf 16107044931))) (node (node (lf 10403029131) (lf 797232803100295312) (lf 123709622395033) (lf 3514795)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 127008828350631) (lf 136349643374616)) (node (lf 10805829783) (lf 127008023044231) (lf 1666395641519685682) (lf 126455514972206)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 3211529) (lf 133055537627226))) (node (node (lf 25840603750407) (lf 8929061901273685835922) (lf 120960977617050) (lf 3506547)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 9150634525732254580904) (lf 138548935098396)) (node (lf 88521357631633) (lf 12175328511995280900106) (lf 139104664576213) (lf 133053121708086)) (node (lf 129205167022219) (lf 5973385299) (lf 3326245) (lf 16242221170)))) (node (node (node (lf 1335435) (lf 15906218125) (lf 1540278906820018198) (lf 3408193)) (node (lf 3422773267) (lf 101717107957911) (lf 139103322218709) (lf 95667175669776)) (node (lf 120407060603019) (lf 35738222010417) (lf 139104127639757) (lf 12215148598)) (node (lf 368681) (lf 1679501) (lf 136905574121656) (lf 1876032))) (node (node (lf 13356032135) (lf 35737416622097) (lf 136903762043093) (lf 3408215)) (node (lf 954862087519248530) (lf 66524816023593) (lf 827491) (lf 95667712540696)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 7584194665) (lf 16241680498)) (node (lf 127005875314855) (lf 1974417) (lf 3187075) (lf 15369683030))) (node (node (lf 13624270987) (lf 63225878470707) (lf 8265118743802991411352) (lf 3309923)) (node (lf 118207768879239) (lf 12685107379) (lf 127008761233574) (lf 95667980976156)) (node (lf 720663361889681550) (lf 7047159881) (lf 133605898215603) (lf 136351119769646)) (node (lf 15637815465) (lf 133605361361107) (lf 3391773) (lf 1876192))) (node (node (lf 10671497359) (lf 7852236853) (lf 68725718605909) (lf 3375481)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 7315742763) (lf 102265185058846)) (node (lf 123705863954577) (lf 15772377291) (lf 139104933028021) (lf 12482797626)) (node (lf 4094009387) (lf 14564368595) (lf 3326251) (lf 128658296356966)))) (node (node (node (lf 1006706695) (lf 3288719399) (lf 118211661586583) (lf 3522881)) (node (lf 12013723795) (lf 12282388631) (lf 139103322218653) (lf 117657408552976)) (node (lf 102815008776331) (lf 1441187618913386528) (lf 139104396091565) (lf 1335363)) (node (lf 1482915) (lf 1663119) (lf 2072701) (lf 16241279040))) (node (node (lf 1138699) (lf 62126769446957) (lf 123709622509721) (lf 3359067)) (node (lf 47830836387863) (lf 136901614297241) (lf 1908965) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 14430052551) (lf 16175177961) (lf 100067235512366)) (node (lf 127005875298439) (lf 16175079625) (lf 3293443) (lf 133055269191766))) (node (node (lf 42333143965709) (lf 133603213615283) (lf 1558296054712582170) (lf 3342701)) (node (lf 118208171532423) (lf 12550824091) (lf 132506789404841) (lf 117658213859356)) (node (lf 35736342749213) (lf 15638012103) (lf 133605831098546) (lf 12214362166)) (node (lf 1400875) (lf 120410953375891) (lf 3408159) (lf 16242180210))) (node (node (lf 10671480967) (lf 12685090997) (lf 68725718605853) (lf 3187075)) (node (lf 32437673631771) (lf 139100906021021) (lf 129758144512202) (lf 119857371365406)) (node (lf 123705863905425) (lf 1053962173263995018) (lf 9150688575524852891828) (lf 12483076154)) (node (lf 3288702989) (lf 14832836821) (lf 3359031) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 3154436111) (lf 118761685827734) (lf 3342661)) (node (lf 14161436819) (lf 35737953558581) (lf 9298167940976408625308) (lf 126453501706256)) (node (lf 120409073868939) (lf 680003) (lf 925803) (lf 1835043)) (node (lf 1482925) (lf 1843405) (lf 139104664395965) (lf 14630469699))) (node (node (lf 5033287691) (lf 91882494582086001678942224) (lf 136904298930389) (lf 3539291)) (node (lf 30238650327047) (lf 1116994424628740264) (lf 6913024071) (lf 126454038577176)) (node (lf 1288047087694594062) (lf 127007083520135) (lf 1990771) (lf 117659421818926)) (node (lf 7046766631) (lf 1080987069563076752) (lf 3482023) (lf 15369715802))) (node (node (lf 17043571204107) (lf 6863008549520194945170) (lf 121510733373595) (lf 3457393)) (node (lf 7896026202252887867526) (lf 35738222026805) (lf 136905372803241) (lf 126454307012636)) (node (lf 18143888220177) (lf 15638143177) (lf 112434676557187076642734132) (lf 15369420854)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 3178789) (lf 15704342629))) (node (node (lf 1187857) (lf 16443154581) (lf 123709890977997) (lf 3416479)) (node (lf 50029859659795) (lf 1135011022429913260) (lf 1062978719843958954) (lf 128653464518686)) (node (lf 319523) (lf 7315628109) (lf 66528306077785) (lf 131953878499386)) (node (lf 11879686315) (lf 14832803989) (lf 3522871) (lf 138554169589866))))) (node (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1540279456911474758) (lf 3522875)) (node (lf 1812111379) (lf 1396146674501730326) (lf 139103053766861) (lf 85771570872336)) (node (lf 87421711769739) (lf 1499295) (lf 139104396091627) (lf 11677319203)) (node (lf 1400995) (lf 15906480331) (lf 136905641238745) (lf 14630469696))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 48934106505241) (lf 3375437)) (node (lf 117108257235091) (lf 66524279136297) (lf 1053968771944571042) (lf 138548129792016)) (node (lf 1286173) (lf 1876169) (lf 843823) (lf 15704809578)) (node (lf 56628540203047) (lf 1646737) (lf 139104060407996) (lf 119861129461846))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 136904298930329) (lf 3162467)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 127558852821190) (lf 138548666662936)) (node (lf 87421577519247) (lf 1035945575462789254) (lf 1666395090623021106) (lf 128654538260526)) (node (lf 12416524455) (lf 120410953392339) (lf 3244303) (lf 136354072559706))) (node (node (lf 9961448974183116652550) (lf 4094074931) (lf 120960977551514) (lf 3539315)) (node (lf 101715631349911) (lf 68723570860061) (lf 9150666052578913616040) (lf 10940039198)) (node (lf 123705863954589) (lf 14698520779) (lf 139104664576181) (lf 136351656640566)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 3309863) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 1433647) (lf 119311441748167) (lf 3440961)) (node (lf 12013707411) (lf 12416639143) (lf 123709890928797) (lf 100065222246416)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 139104127639725) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 136905573990584) (lf 15435874368))) (node (node (lf 9740205152083120300038) (lf 62126769446959) (lf 119311441764505) (lf 3424599)) (node (lf 1237015) (lf 66524816023577) (lf 893029) (lf 100065759117336)) (node (lf 103914654638235) (lf 125358554317000) (lf 7584194609) (lf 16643981347)) (node (lf 127004935774343) (lf 16175079629) (lf 3195139) (lf 126458199326806))) (node (node (lf 11476885643) (lf 92484965266054652776169490) (lf 1794139) (lf 3342691)) (node (lf 118209782161559) (lf 12685107355) (lf 1908841) (lf 100066027552796)) (node (lf 1318945) (lf 7047028745) (lf 134156727894226) (lf 138550143057966)) (node (lf 12416524425) (lf 120410819158163) (lf 3490077) (lf 15436873830))) (node (node (lf 11745239183) (lf 12416622771) (lf 51133398294557) (lf 3424633)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 7181459531) (lf 10603724830)) (node (lf 88521223381137) (lf 14698504331) (lf 136905641074869) (lf 117660227125306)) (node (lf 3020251149) (lf 14832804051) (lf 3211569) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 3288719375) (lf 118761685926086) (lf 3547567)) (node (lf 14161207443) (lf 12282290327) (lf 139103053717661) (lf 119856431841296)) (node (lf 120407194820747) (lf 1441187618644951072) (lf 8855504637150434525356) (lf 14362001443)) (node (lf 1417385) (lf 1630351) (lf 1711436585663037500) (lf 16643981376))) (node (node (lf 1006739467) (lf 35737416572945) (lf 136903762043081) (lf 3391835)) (node (lf 47832447000599) (lf 136901614280857) (lf 1941733) (lf 119856968712216)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 16175177905) (lf 102266258800686)) (node (lf 6715398561535624495238) (lf 15101141137) (lf 3326211) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 133602810945683) (lf 1558295504352788506) (lf 3244399)) (node (lf 118209782145159) (lf 12550758555) (lf 136904835915977) (lf 119857237147676)) (node (lf 18144022437905) (lf 1777865) (lf 2007157) (lf 117659958689846)) (node (lf 58827831894059) (lf 133605092909203) (lf 3440927) (lf 16644833400))) (node (node (lf 11745222791) (lf 12416622741) (lf 12839352759550854397980) (lf 3219847)) (node (lf 50029859676187) (lf 139100905971869) (lf 129758144512170) (lf 15033679902)) (node (lf 725166411895472272) (lf 6241755211) (lf 9298262528114529304756) (lf 15369453626)) (node (lf 7315267629) (lf 16443449557) (lf 3408183) (lf 131957099724906)))) (node (node (node (lf 4765048839) (lf 11879702699) (lf 118211594469526) (lf 3211591)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 123709823844512) (lf 128652524994576)) (node (lf 6862900449933387776138) (lf 811075) (lf 925799) (lf 1835171)) (node (lf 1876141) (lf 1974477) (lf 139104127525053) (lf 1835075))) (node (node (lf 2885902347) (lf 97318524526737) (lf 123709622493337) (lf 3244381)) (node (lf 47830836371463) (lf 1116994424628740248) (lf 6913024039) (lf 128653061865496)) (node (lf 1288047087694561294) (lf 15503909063) (lf 64329148424243) (lf 119858445107246)) (node (lf 3825606697) (lf 1728595) (lf 3514795) (lf 126458467762266))) (node (node (lf 17043571204103) (lf 8929061901273753084066) (lf 120410684874907) (lf 3359091)) (node (lf 7896026205551422750854) (lf 35738222026797) (lf 132506789159081) (lf 128653330300956)) (node (lf 35736342732825) (lf 14564270217) (lf 139104933028083) (lf 126456051843126)) (node (lf 129204227498123) (lf 1089990970819895442) (lf 3195173) (lf 15705350250))) (node (node (lf 11879587985) (lf 9002857885867424759956) (lf 139103322218715) (lf 3441021)) (node (lf 32437673615371) (lf 1532087) (lf 129207784521898) (lf 131951999451166)) (node (lf 352291) (lf 7315496973) (lf 66528305946681) (lf 133053390143546)) (node (lf 12684992683) (lf 16443416725) (lf 3359035) (lf 133057014022256))))) (node (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 1540279456911474710) (lf 3350935)) (node (lf 3422724115) (lf 1396146124410372118) (lf 121510733389981) (lf 86871082516496)) (node (lf 120407194837147) (lf 1433759) (lf 132507057873101) (lf 11678277678)) (node (lf 1466531) (lf 1810637) (lf 136904835801273) (lf 1835072))) (node (node (lf 11208417415) (lf 1450033) (lf 66526426882073) (lf 3342675)) (node (lf 117108525670547) (lf 66524279136281) (lf 1089997568963535010) (lf 85772107743256)) (node (lf 51131384569877) (lf 1745101) (lf 1648379043383132206) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 1974497) (lf 1139544861982818492) (lf 15034138710))) (node (node (lf 10403045515) (lf 1466419) (lf 136903761928345) (lf 3228003)) (node (lf 118208171548823) (lf 1414163272302936090) (lf 127558852821158) (lf 86871887822876)) (node (lf 10671579287) (lf 1646665) (lf 134706483716275) (lf 131953073193006)) (node (lf 15637749927) (lf 133605092925651) (lf 3277077) (lf 138553095848026))) (node (node (lf 9731956875) (lf 7852204085) (lf 120410617757850) (lf 3342709)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 1925227) (lf 95668115193886)) (node (lf 88521357598865) (lf 15772262603) (lf 134706483601589) (lf 138550679928886)) (node (lf 1417261) (lf 6241853525) (lf 3244331) (lf 16912449637)))) (node (node (node (lf 89070240874630) (lf 26941189349415) (lf 119311441748119) (lf 3473729)) (node (lf 14161191059) (lf 12416639127) (lf 139103322218701) (lf 102264245534736)) (node (lf 102815008776339) (lf 1441187618913452080) (lf 130307900154029) (lf 524323)) (node (lf 1384611) (lf 15906480269) (lf 136904768684216) (lf 15704342592))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 123709622509769) (lf 3490135)) (node (lf 17044108140563) (lf 136901614297269) (lf 958565) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 1630279) (lf 7584161841) (lf 16912449571)) (node (lf 127005875364007) (lf 15101173905) (lf 3227907) (lf 128657222615126))) (node (node (lf 13624369291) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3244397)) (node (lf 118208171532435) (lf 103916399648939) (lf 136905372803303) (lf 102265050841116)) (node (lf 18144022470681) (lf 1646791) (lf 134156727894194) (lf 102266795671606)) (node (lf 15637881001) (lf 133604958691475) (lf 3522845) (lf 15705309290))) (node (node (lf 10671480971) (lf 12685058227) (lf 68725718605901) (lf 3449251)) (node (lf 7969822190145161560200) (lf 139100906021045) (lf 130307900137643) (lf 10603749406)) (node (lf 123705863938201) (lf 15772246155) (lf 139104664330421) (lf 119859250413626)) (node (lf 7315234859) (lf 16443416787) (lf 3244337) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 3154468903) (lf 118761685926038) (lf 3227973)) (node (lf 12013756563) (lf 828762948696850582) (lf 139103053652125) (lf 15033565200)) (node (lf 120409073901723) (lf 581699) (lf 9298226494919463764140) (lf 14362632278)) (node (lf 1482921) (lf 13624729743) (lf 1711436585662906428) (lf 16912449600))) (node (node (lf 2885787659) (lf 62126769446953) (lf 119311441666201) (lf 3440987)) (node (lf 30238650327059) (lf 136901614182553) (lf 2007269) (lf 15033630744)) (node (lf 1302559) (lf 127008023060679) (lf 16175145137) (lf 11677466670)) (node (lf 8486322021408760414342) (lf 16174882961) (lf 3350935) (lf 138552827412566))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 121510733439179) (lf 3285391)) (node (lf 6715326495144419672198) (lf 846779546229620890) (lf 136904835915945) (lf 15033663516)) (node (lf 35736342749209) (lf 1908937) (lf 68727597867123) (lf 119858981978166)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 3490079) (lf 16913268860))) (node (node (lf 11745353871) (lf 16443187381) (lf 12839492372788570325020) (lf 3375485)) (node (lf 50031738724379) (lf 139100905906333) (lf 1062978719843958954) (lf 15369224222)) (node (lf 1008894837821505680) (lf 7315497035) (lf 9298276040562678857908) (lf 126456320278586)) (node (lf 7315365933) (lf 14564368533) (lf 3424567) (lf 133056611369066)))) (node (node (node (lf 11208302727) (lf 11745452199) (lf 1777753) (lf 3342663)) (node (lf 1220629) (lf 35737953558569) (lf 1859683) (lf 131951059927056)) (node (lf 8043618172539944263826) (lf 11953940565911115726914) (lf 925743) (lf 1876131)) (node (lf 1876149) (lf 1679505) (lf 139104597410012) (lf 15435874371))) (node (node (lf 5033517067) (lf 132503030849709) (lf 136903762026649) (lf 3277149)) (node (lf 47832447049751) (lf 1116994424628641944) (lf 128108608643271) (lf 131951596797976)) (node (lf 1288046537603203086) (lf 14430036103) (lf 1666395641519816786) (lf 15033810990)) (node (lf 3288670217) (lf 63228026216531) (lf 3547567) (lf 128657491050586))) (node (node (lf 25840603766799) (lf 8929043885775664726162) (lf 120960977617098) (lf 3391859)) (node (lf 48932092911641) (lf 35738222026781) (lf 136904835670185) (lf 131951865233436)) (node (lf 35736342732817) (lf 15638012041) (lf 136905641320661) (lf 128655075131446)) (node (lf 129205167055019) (lf 1089990970954113170) (lf 3227941) (lf 16107044965))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 123709890977949) (lf 3539325)) (node (lf 50029859659787) (lf 1532079) (lf 1941613) (lf 133051511095326)) (node (lf 417827) (lf 12249124504285601153036) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3391803) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cda404c3d10829 0x1a42117c22f0472 0x8be117868b045a 0xe62405c3550659) (w 0x147c3a1480d869e 0x14943a347438fda 0x17423a1c7430a3a 0x2046304880f8d02)) (q (w 0x1a0430448138272 0x205e4088312902b 0x1e240cc1010271 0x16fc309481b8092) (w 0xc542de86108c27 0x19bc33646118bae 0x1dc240ec60d0cdb 0x128c262481f8202))) (q (q (w 0x208e28e87cc9043 0x1be221bc4370659 0x1a0433548258a3a 0x17f634085fc904f) (w 0x3a411c8230fa1 0x147c39d482984ae 0x20b628e87ac9057 0x117a413c8270be5)) (q (w 0x128c416482f86d6 0x20c60e384e4905b 0xcb2419c3811015 0x1fc241ac39f074a) (w 0x176241bc7ff0a3a 0x2fc40c45d98b7e 0x20ee16f86de9073 0x20f637381df0dd5)))) (q (q (q (w 0x20fe3bb851d0ef5 0x21063c8851d0f19 0x1fb2421c0cb0835 0x4ea422c51b0a42) (w 0x20cc1cc48478202 0x212e0ac86969093 0x3a426c51b0ef5 0xa02427c18704b2)) (q (w 0xb8418748518546 0xd3c1aa841a90a7 0x215e136825a90ab 0x21660fe81ff0b41) (w 0xb0c42dc5fd0c11 0x217e1f5883290bb 0x21862328463093a 0xc7c31e86690c2d))) (q (q (w 0x21960d784c690c7 0x13ca433c55d0aa1 0x204409e48698a0a 0x5bc37a486b8626) (w 0x21be2e0867690db 0xa142dcc5b90bed 0x174643785d08bef 0x21be33c867b0c15)) (q (w 0x1a0431948718626 0x21d62de860290e7 0x174c2ffc67b0bfd 0x21d643a863890ef) (w 0x19da38cc719001d 0x12243eb487990e6 0x1cc6398800e90f7 0x3a388c711001d))))) (q (q (q (q (w 0xe84196471d8e3a 0x21fe247848b10fb 0x11ec43e4881893a 0x220e1cd832c90fb) (w 0x2204442c443087a 0x123c245832c910f 0x10de21684369113 0x47e0908009023d)) (q (w 0x486196871f001d 0xa1238fc6810be5 0x20742c0488b904e 0x223e38f8608911b) (w 0x91c1624891850a 0x22562de85f89127 0x167a44bc5d7050a 0x18b244cc4b5096e))) (q (q (w 0x226e2ea862d8cde 0x1a04314489d8812 0x1752450c66b113f 0x225414348a38b72) (w 0x1c2c00748a58bae 0x1d5415187b48e17 0x121419648a78f06 0x19e633d86789153)) (q (w 0x16322dec5bd0bad 0x205431445d78872 0x1e1c15187d48c53 0x16c42f848158eb2) (w 0x6822d8c5e1049e 0x168238bc7ab0e2e 0x178a455c4b5096e 0x118a2dbc18d0b6e)))) (q (q (q (w 0x15742c645e3812a 0x22be2ff85f4915b 0x153a458c287058a 0x128c27a48b38aba) (w 0x22de1d98888916b 0x18ac45cc67b0c69 0x200245ec4511177 0x114245fc7f3099e)) (q (w 0xe9c40048c1877e 0x23162ae85889187 0x231e3d884cf0f59 0x23260d484d30991) (w 0x1bea465c36d08bd 0x1b8a466c6fd0a36 0x1b6a371c2e105be 0x1df2467c77705be))) (q (q (w 0x1d32468c6e105be 0x4f2469c6cb05d6 0x1c1c00748d58c22 0x1b5c07a87b891af) (w 0x76428784f691b3 0xf2420b48db86ce 0x138a46fc42d11bb 0x1fd2271c53906ae)) (q (w 0x196a470c5210a3a 0x148c3a345bb8b76 0x146c3a2465b8fea 0x1f3a32dc65b0a3e) (w 0x238e39f87458a46 0x23960fe820909f1 0x239e25a83890a31 0x23a619183270775)))))) (q (q (q (q (q (w 0xaf615f81970579 0x198215fc22b0629 0x19be30086618cde 0x1972475c38106e5) (w 0x1a06304865d8d02 0xaee0ca819b0575 0x165c437c86f0621 0x197c33d85f491db)) (q (w 0x145e25a851691df 0xb12478c6090621 0x19cc2d448f390b6 0x23d60c680010bb6) (w 0x1c0247bc4cd0afd 0x19ec32f48f98aae 0x23ee1fb80aa8cbf 0x1e3a1aec35d0061))) (q (q (w 0x1c0a47ec7f90546 0x16a400048f991f2 0xd3c1a245a98b56 0x17042f982828b57) (w 0x23fe2ab85428be7 0x1b0a2d5c5ab0731 0xb1a361c2a10546 0x7543a5490190b6)) (q (w 0xa8c39b49038efe 0xe8c19649058e66 0x16fe2df8604920f 0x129a302c5570b2d) (w 0x19da253c1890962 0x13c27e49098bfa 0xdac1cc490b809a 0x12402584fc921b)))) (q (q (q (w 0x24461518314921f 0x168a489c50509e9 0x167a48ac55505b2 0xa8c37649178a0a) (w 0x246e12585449233 0x117c454c4811151 0x247e4478282923b 0x22bc16149218622)) (q (w 0x169413c859e915f 0x249612582c49247 0x1452493c3ef07b5 0xfe42d249298a6a) (w 0x21f623c887c9257 0x24b6039807711ad 0x168a497c36b08cd 0x8ac34f49318ad2))) (q (q (w 0x83411689338e8e 0x24ce1178932926b 0x1e52280c5010b31 0x10a41964937854e) (w 0x24e620e84170666 0x24ee21783330835 0xe6249ec3d108cd 0x11ec196493f867a)) (q (w 0x250e17286d09283 0xcb2445c88b0afd 0x251642a841707e6 0x106a122c19b0489) (w 0xfd4196485f90be 0x10a4217832c928f 0x252e19f841c9293 0xcb24a6c4410659))))) (q (q (q (q (w 0x1cc1cc494f86a2 0x254e1f6832c92a3 0x16242c782770ae9 0x255e23c894092ab) (w 0x13820a1c1430939 0x25662c4858d039e 0x131a4adc5550afd 0xe84441495d836a)) (q (w 0x257e03b83989107 0x17062e086770b31 0x258620b83ed0939 0xcb20c7c18f001d) (w 0x12dc4aa49638766 0xe1c24e49658b12 0x25a616c85a492cf 0x1aaa4b5c3f50b3d))) (q (q (w 0x12924b6c7330542 0x13c1cc44a58962 0x25c61e8841692df 0x25ce242836908c9) (w 0x1532421c4371085 0xf2c231897587f2 0x25e623e85a292ef 0x25ee2c481cf0b19)) (q (w 0x25f620e8351082d 0x101a2d8c5b10319 0xe0c231497f9136 0x2cc09c498188ce) (w 0x261626184a69307 0x4ea4c3c67b0ba5 0x564162898990ee 0xd3c264498b85c2)))) (q (q (q (w 0x128c2a6498d86ae 0x264643b82c6931f 0x167a4c9c431082d 0x228c09e49958412) (w 0x8240d049978506 0x16344bd859f04e6 0x266e17583109333 0x18ca446c88d0621)) (q (w 0x1d9a2e0c44f0b82 0x261c31a463385c2 0x110c21e832c8c6b 0x253621d894c930f) (w 0x13da4b1c3ad12c5 0xd54419832d0712 0x2676079813889ef 0xc24cfc33d0839))) (q (q (w 0x181c31141cd839a 0x268600083630b6a 0x268e1b3850b09e5 0x157c0d0850909c9) (w 0x53418849a58ace 0x225644a862e934f 0xa0a4d4c2470505 0x26b609c89ab9146)) (q (w 0x101c4d7c89b0279 0x227644e81389363 0x134c26349b3817e 0xc7a4dbc1ab136b) (w 0x6b44da461b8c36 0x131a4dac1a10a32 0x6544d284c50056 0x15342b38563136a))))))) (q (q (q (q (q (q (w 0x1d0a4dac3270946 0x26ee39f89b9874e 0x16224dec06f0731 0xb8439a49bf8a66) (w 0x270637383010e6e 0x213a317c6430c5d 0x240f249c383c6 0xdbc00749c584b6)) (q (w 0x17ee30a85fa938f 0x272620a8029082d 0xcfc4e5c0210731 0xe9c39f49cd9296) (w 0x274617282c4939f 0x131c0da836f1051 0x6540ff89a509fa 0x273c28c48298946))) (q (q (w 0x1d044da83271052 0x15342b185530e0e 0x2562414c9bb0946 0x141c3a149a58862) (w 0x26d63a08829065a 0xac0d589c31389 0x15dc26b84c5098e 0x154c27e82710342)) (q (w 0x143c4da84a30a9a 0x20a419683850a16 0x1aaa414c7410e0e 0x2fc09c49b58566) (w 0x274e1c4832c938b 0x7142c749d5878e 0x6824ebc4d7098e 0xfbc2b0832d0a1e)))) (q (q (q (w 0x276625189d70b1a 0x276e26b81ab098d 0x27762b082510a9d 0xfac1f689990b45) (w 0x2666285855d065a 0x274a4dac9b50e65 0x277e414874107de 0x17024f0c74113a5)) (q (w 0xd8436588d308e6 0xae427e873702de 0x27640cd81ff0512 0xfb428c849d13ae) (w 0x26c1ec832707d6 0x13fc22689df0a9e 0x26643a684a3077a 0x1cfc4ea89bb0e0e))) (q (q (w 0x7922e0c7411052 0x13f4232804d05aa 0xcb41c2838d0a1e 0x1c1c2e0873d0796) (w 0x26ec25188290e82 0x170630b831e85ab 0x1314263802b138d 0x6540ff84e509fa)) (q (w 0x26661a084ca8c2f 0x20c626288310995 0x8bc0e9885d0625 0x1cdc1c883a909fa) (w 0xb64165814d0e6a 0x146412385a3093a 0xfbc1f686170a9e 0x278419383cf07d6))))) (q (q (q (q (w 0x20c439f88290e0e 0x26ec3a387410946 0x133c2c442d585aa 0xb564e782d48c2f) (w 0x117a414c55d0b3d 0x165a42ec36908f6 0x9442a849c78aaa 0xacc22549cf8ac2)) (q (w 0x2766080845293ab 0x117a18fc619063d 0x9c42bb461986d2 0x16324efc54d0aa6) (w 0x190c31c49e1887e 0x278e08d84668c73 0x279639a83010dcd 0x27924f3c0bf0505))) (q (q (w 0x167a4f2c0f501ee 0xb8416149e98902 0x207640e831093d7 0x158c4f6c48b0b3d) (w 0x27c623c882e93df 0x25724f9c8890b3d 0x79412b819509ca 0x20c41a0884f001e)) (q (w 0x1442a9854d0abe 0x1c1e3a08707074e 0x1d0438383810659 0x26ec45a84a309e6) (w 0xcf420a470785aa 0x26ee484859692bb 0x260a383c7070e7d 0x62425249f5829e)))) (q (q (q (w 0x9860c38260894b 0x6e20dac1830369 0x12dc2b941b98306 0x15d625b85748ae7) (w 0x97a254c1890951 0x6140f2425f830e 0x6de0c181b683cb 0x15c2131c18704c5)) (q (w 0x61c12e4571896e 0x96e0c3825a84bb 0x14522bbc4b70aed 0x12cc2704515896a) (w 0x139625984e489c3 0x215a28cc4b50a31 0x1bc4964857830e 0x75e0be81d6925b))) (q (q (w 0x156a1b1c31906c5 0x12bc2ac455b895e 0x93e0bf824e8ab3 0x140a0bfc17f0499) (w 0xc6c1e1424d895a 0x69e0bd81a68787 0x1282198c3170661 0x30c46f44a18302)) (q (w 0x237e25a89288a07 0x2494c3191341 0x16d400045b38b66 0x16b62d680008b6b) (w 0x632000c5af0001 0x17740c645af8bb6 0x17762ef818c8bb7 0xdfa0c6c5e10319)))))) (q (q (q (q (q (w 0x1954293437f8c4a 0x149e32c85268bbf 0x17322e5c67b0b95 0x18542e445cd8c86) (w 0x173e30a85ce8b93 0x16b22f0c6730c89 0x19d42ed45ad8cea 0x185633486468bb7)) (q (w 0x1772000c6690001 0x19a42e045dd8cd2 0x189632b86488b83 0x632310c6570c41) (w 0x19042d9418d8cae 0xc7e320831e8b67 0x16d22f5c6070bd5 0x60c00745b58c0e))) (q (q (w 0x64e0c9800e8307 0x3a0c4c189001d 0x61c0074185830a 0x6460c8800e830f) (w 0x3a303c713001d 0x1c8400746418dca 0x1916395800e8c87 0x3a323c729001d)) (q (w 0x1c9400746498d92 0x3e344800e8cab 0x682003c0070341 0x340d0400b8016) (w 0x12ac18e84a0801b 0x128625884a88343 0x215a254c38911bd 0x132c2c681b305a2)))) (q (q (q (w 0x153c1d383411062 0xf3c1f583ef030a 0x22d41c08051065a 0x128c27987410e0e) (w 0x274232bc9b905aa 0xa2c42b465981ee 0x2c00381868517 0x1b9c08089828cd3)) (q (w 0x5340b781650d56 0x19d616f83108ce7 0x101a33dc6350275 0x2712344c5811142) (w 0xfb44ba46c981ea 0x153c1f785528dcb 0x195c1d3865a8e0f 0x1c4e31a84548caf))) (q (q (w 0x168c390c2090a29 0x185a394c9ed0e4b 0xf1c4ae472b8abe 0x25d604d83d891bf) (w 0x4ea4d0c5b50c99 0x205a2e8c5990ba2 0x19ce39a867305c2 0x2c006800711ad)) (q (w 0x91c1de855093a3 0xb84086873493db 0x27de4cd83110d96 0x11424fcc43b0e55) (w 0x22ec20349fb90f2 0xefc21380b308a2 0x27fe4f2845093fb 0xefc500c95d0e75))))) (q (q (q (q (w 0x165c33b887313fe 0x1d34234873711a6 0xfb424683f30d96 0x1d2c2ab84790e7a) (w 0x122c3a686570e92 0x26e64dc8741065a 0x1662344c0b50d11 0x184c33b830f0a5a)) (q (w 0x2794228863b10e6 0x11a41df873711a6 0x280414c86cb0e9a 0x122c1f987430b1a) (w 0x1cf424683f907da 0x1d243a0832d08f2 0xe9c3a389b90cae 0x27fe31a84509373))) (q (q (w 0xb9407b89fb0b2d 0x2806408831093f7 0xc52501c2fd0e69 0xab405984070c52) (w 0x1cdc35586e7084e 0x5c40b78165045e 0x3d44fe4629829a 0x5ac0b986e70d56)) (q (w 0xb7c501890482d7 0x18ec3098313062a 0x27942288737045e 0x18a4365814d02d6) (w 0x195c3a48747077e 0x1b9c30889c482d7 0x1cdc1178733120a 0x24160a682fd0602)))) (q (q (q (w 0x2e405e805b1251 0x1cca4fec99d0276 0x92c501c6e7060a 0x21cc162845513fa) (w 0xc4c304880f0bfa 0x1cd439b822f05be 0xea434589e5120a 0x18a4365816b08e2)) (q (w 0x26e4382849d029a 0x1d241df84e70e8e 0x102a0b5c74b0cae 0x13ca482c399065e) (w 0x26b24fec49f09fe 0x21c42cb4a058496 0x21c62ab847305d6 0x1b9a503c95d0e85))) (q (q (w 0x106c05681430272 0x18244078743067a 0xfbc2d182d90626 0x8bc438874d140e) (w 0x5343a389e50e6e 0x168a4f2c3a9093a 0x1cd43a68a0785e6 0x2b429f88190aae)) (q (w 0xfbc418841b093e 0x1d0c4ae833d077a 0xc54304880f0cba 0x8bc35586e7055a) (w 0x1b2c0b781650e6e 0x12740a683a913ca 0x1d2c4dc8741065a 0x1cec3a386570e92)))))))) (q (q (q (q (q (q (q (w 0x7fc28c416b82d6 0x13cc504c4fd13cb 0x25741c884a71417 0x5ac32d4a0d882a) (w 0x283e011818282d7 0x1a2c11781610629 0x160433886130752 0x284639b82ad0aae)) (q (w 0x101c05980b51405 0x8bc1878609113e 0x1d342d182d90752 0x26e439b82ad1422) (w 0x1aac1fa841f0e8e 0x10a439d83bf087a 0x195c3a48741065a 0x1a220b5c16b0e96))) (q (q (w 0x155429f4689854e 0x26e424e4a03893e 0x5ae1d3816a9423 0x19ac18889150b01) (w 0x284e318889f0c26 0x2856126831f0ca1 0x196a4d0c9a10341 0x27f42ca4a17905e)) (q (w 0x182c32e86790a7e 0x196c189836b0c12 0x27f60a6855705d6 0x2f405c805b1341) (w 0x15ec09c813b0a7e 0x119428e853101e2 0xdac407865d0b76 0x1454304860f09ce)))) (q (q (q (w 0xb6410484ff0626 0x27f43a689790b3e 0x1b2c50b83bd07de 0x1cdc117868b0dce) (w 0x1aac0b9816902de 0xcb43828739084e 0x195c3a489b90e82 0x235a298c14d0e8e)) (q (w 0x13c20b89c90122 0x15ee1e2845f08c6 0x16ee4dc8741065a 0xcbc09d80590731) (w 0x227c232840501e2 0x1454304836b101e 0x167c16c82090626 0x1b9c4fe874d12f2))) (q (q (w 0x5340b48737045e 0xef431486cb0752 0x196a307c747142e 0x260c078846506d6) (w 0x2cc20386310bb2 0x1454197890c9343 0x167c5098209080a 0xab44fe874d12f2)) (q (w 0x1b9c4968737045e 0x1b2c30786ab1342 0xef41f783cd0c52 0x1cec29883a9142e) (w 0xcb424e814d0b76 0x195c3a489b90e82 0x5ac39e874b0e8e 0x5544c14531874e))))) (q (q (q (q (w 0xfac1d38a168b77 0xcb40b5873d0a62 0x24a20b5c9b90e82 0x11cc4fd453186ee) (w 0x5ac21d8a108c1f 0x1962314c741065a 0xc4412586090bfa 0x1cdc39a873312da)) (q (w 0xc0418289c10d96 0x53409b816502d2 0x143413989d08e6b 0x25ec2c6859f0b46) (w 0x14c23a5c7410ad2 0x166402e805b0782 0x19e409d845108a6 0x1824305880f10e6))) (q (q (w 0x234c23980f50626 0xf063a687050d96 0xef41df8a0d0e75 0x187c19846cb8e92) (w 0x101c07d83490b6a 0x203c44f89830816 0x2354304805d00b6 0x19ca469c0b3062a)) (q (w 0x1ce4469896d05fa 0x5bc355814d0e0a 0x4cc07881388ce7 0xc3048057101e) (w 0x35c18a819b05da 0xa3c14c82b90612 0x106c4bd858d015a 0xcf41f783f10792)))) (q (q (q (w 0x1474339873b141a 0x8bc1e0816f0e86 0x1cd437387370e8e 0xea434584e70e9a) (w 0x1d2c3658749029a 0x1cf432d843b074e 0x26e41d386570c52 0xa3e3a0832d02d6)) (q (w 0x15a4176c7250b3d 0x195e07884648783 0x203c2dd89c51369 0x1b9c39b89f70c12) (w 0x163407881410532 0x1d2c1f784650e9a 0x1cec0a689f106d6 0x10ec1d4868b0af6))) (q (q (w 0x19ce2b4859e8af7 0x18a41d3857b0cb5 0x1d0419689b9051e 0xdac505416b82d6) (w 0xa642aa858c851f 0x3d423984508af7 0x1a2e13c85728c53 0x1692365c0250839)) (q (w 0x13ca345c59f0d16 0x31c20b47058702 0x125424b832c8e4b 0x151239ec5a50e6b) (w 0xd842274747893e 0x1d361f9896a8e97 0x2541ee48d38d16 0x932496c41b082a)))))) (q (q (q (q (q (w 0x1344262464f8c9e 0x25b61ab853892d7 0x277a4d0c0c70835 0x128c27949b58946) (w 0x158c1e3854c9373 0x27462b2854e9383 0x13ca4fbc37108c9 0x131a4fdc50706d2)) (q (w 0x16921a9c4cb06a6 0xd0c20d42cd859a 0x119404c83da93fb 0x154407888929417) (w 0xaac429489388c6 0x2cc20442ab846e 0xc8c1a7892c941b 0x285e1de85429423))) (q (q (w 0xcb250cc5110d15 0x2792241c4870906 0x121e27984fd071a 0x179e2ee85e703ad) (w 0x167a4f2c02b0369 0x27942624a1b8a22 0x163c14689e5898e 0x13ca146c4c713ae)) (q (w 0x10ac1964a1d8a0e 0x13542624a1f886a 0x288e06a89fc9443 0x2896223843f0659) (w 0x185c513c3f912a9 0xe1c4054a29899e 0x28b65148a2b87e6 0x28be19184d912a9)))) (q (q (q (w 0xb842cb857b0621 0x282e505845e8af7 0x239628688e50b49 0xc42518c50b0659) (w 0x4242314a3385c2 0x28de1708312946b 0x162a51cc4cf0519 0x169251dc56b055e)) (q (w 0xb3251ec50d05e2 0x1692166c9730a16 0x28fe286897385ee 0x135c520c2b10b1d) (w 0x14e40e4858e9487 0x90a522c50509b6 0xc9c0b54a4783f6 0x65c2ba416b8646))) (q (q (w 0xf5c2a944e189c2 0x292e45488289493 0x25c14482d304b5 0x2c409c4a4d84da) (w 0x29461c3832c949f 0x195a529c4690b31 0x128c146465788d2 0x295628985a0851b)) (q (w 0x295e19685111051 0x153a52cc3cb1152 0x13124bac54d12ea 0xfac4174a5b867a) (w 0x297e515859e94bb 0xcb2530c3651415 0x7fc0f24a6386ce 0x8ec2ed85ec94cb))))) (q (q (q (q (w 0xc8c2b489588bdb 0x29a6033839894cf 0x235a535c3ef0659 0x20ba46bc06900ce) (w 0xcb2536c3f907de 0xc9c53043c18782 0x26fe53689be94df 0x19ce45486730659)) (q (w 0xcc2538c48308c9 0x6e20384050036 0x29ce196850b0d15 0x287252ec3f314b9) (w 0x29404e4a1d86ce 0x29de191849894eb 0x29e611982370b6d 0x4f229ec53d0505))) (q (q (w 0x8c0da4a7b817e 0x29fe2af854c94fb 0x4642334a81878e 0xe744834a8387ae) (w 0xa36267828c920f 0x14141aa874d0659 0xc841938448950b 0x2a1e137825a8893)) (q (w 0x11424a9c38312a5 0x133c52d467b8cf6 0x2a2e1a083989513 0x2486170824b1241) (w 0x28d2546c1b31331 0xd042644a3587ae 0xfac1ee4a8f8366 0x106c04a895c9523)))) (q (q (q (w 0x70c2644a93867a 0x264048899e952b 0x13d41b781e4952f 0xd6c4184a9989e6) (w 0x18bc3314a9b898a 0x28661938a18953b 0x135c54fc2b70b1d 0x288619a8a209543)) (q (w 0x168c2cf83890e41 0x135c158858a8e43 0x2a9648387429547 0x2682553c3bf080d) (w 0xefc20249a1886e 0x22362ab888c880b 0x2aa619983d50829 0x26c605983bf1361))) (q (q (w 0x1052530c47b14c1 0x29ca555c3d10666 0x5ac4414a739112 0x163239fc73f0e82) (w 0x28ac2c447418ad6 0x2c44cb4aad8b3e 0x2abe1cd894c932f 0x20c2558c0f708a1)) (q (w 0x2540c148318946 0xcfc20d4ab3804e 0x2ade28e875c956b 0x13f255cc2ad0ec9) (w 0x147c3b04abb8946 0xe641cf8372957b 0x106c1f58848957f 0x1d424a5c94b067e))))))) (q (q (q (q (q (q (w 0x146c3af4ac182c2 0x2b1628f87329587 0x1d7a563c5250eb9 0x3f42da4ac98a46) (w 0x99c2cb45b581f2 0x28da133c2e70622 0xcb2173c2e11202 0x24c2565c491091a)) (q (w 0xfac2a64acd892a 0xc1c3744acf87ea 0x1604156875095a3 0x2b561d3875895a7) (w 0x147c56bc3070e65 0x2b3a56ccad50ec2 0x1d45624adb8946 0x2641ce870b0ec2))) (q (q (w 0x1194424832d008e 0xd5452e836b105e 0x1d62562c75b1456 0x2b7e3ad8add9106) (w 0x25fe1df897f1031 0x2b6c17f87630e9e 0x554059875d0e66 0x1d54356851d0a3e)) (q (w 0x10a421e87610d1a 0x1d6420f83a70752 0x2b143ab8adf15c3 0x1d82562cad90dd2) (w 0x1d7c28d8ad995aa 0xe62562cac515bf 0xfac4654ae380e2 0x28ac1aa839d065a)))) (q (q (q (w 0x128c27b4ae58eb6 0x78452e882f07b6 0x146c3ae875f067a 0x28ac57287610a3a) (w 0x13de0048ac50eb6 0x13e2572c3eb07b1 0x2ba61968ae78712 0x2ba41838ae10dd1)) (q (w 0x1d8428d875f03c2 0x13dc3ab83550eb6 0x9bc2d144f795aa 0x2b141c884f695c3) (w 0x1ccc28f8ad889ef 0x2b4a27bc4f715d3 0x2b4e3b286ad0aae 0x22f620283bf1179))) (q (q (w 0x2b763ad832715b9 0x1d644a6898715a5 0x1d5c202889f0cd6 0x2b14197841f14ba) (w 0x2b74196874d0ece 0x1d8c569c75b06aa 0x2f401d892895d7 0x4e409d808108de)) (q (w 0x53438588bd08aa 0x4cc09a834101e2 0x147410582090eba 0x1b3456a87610a32) (w 0x13dc38485930c52 0xefc1fb83f309ce 0x18ac45c86310bb2 0xcb452e8757080a))))) (q (q (q (q (w 0x107c3ad835515ba 0x2bac562832f0ec6 0x18fc23b40bd8eaa 0xdd401f83630c42) (w 0x40445e8455058e 0xefc09282f30e9e 0x18ac45c86310b7e 0xbce16c8767080a)) (q (w 0x1d644c389f50d59 0x168c17986cd01ea 0x18c42ec80bd0ece 0xcbc20f8755080a) (w 0xfcc1f084e7158a 0xcb452e875707ea 0x1d8c3ad835515ba 0x2f44a48758817b))) (q (q (w 0x2b5a05ec75b15ba 0x2b1419e875d0a4a 0xf8605e8ad085e7 0x155c3ac894d0ec9) (w 0xb8456984ff0b2a 0x1d9c180874f0ea2 0x1ccc28f8761150a 0x1014315867907c2)) (q (w 0x2f437482f30eaa 0x2b14197841f0ec6 0x2b741968a5d0eae 0x1ab205ec75b06aa) (w 0x25244c38755141a 0x2b14197841f0eb6 0xb14301862f0eb2 0x1d3c12382e10202)))) (q (q (q (w 0xbfc2a886e90ea2 0xcb41f583f5060e 0x2a143b3875b06aa 0x147429287610e66) (w 0x1d5c05e8adb0eba 0x1d6c56e832d14ba 0x14ec4c240bd86aa 0xb1c275859485e7)) (q (w 0x13de1f9894087c3 0x1886232809908bd 0x168a31fc75b1455 0x2f456f48bd85ea) (w 0x25060d484c6817b 0x6da446c2e11119 0x128c5044985838e 0xd6c19649f59372))) (q (q (w 0x94c2b0854e9413 0x4c41038056941b 0x3d409d4207825e 0x2b464548462958b) (w 0xe64515804708c1 0x289c2c4446186da 0x2b4e1258540944f 0x13864aa84e112b1)) (q (w 0x65410081b70449 0x2acc20d495585f2 0x8fc2714ad7882a 0xfcc2314add832a) (w 0x24041894adf865a 0x2bae44883149203 0x1c72576ca910835 0x24c0c34aef81a6)))))) (q (q (q (q (q (w 0x11941f68a5095e3 0x9c412d4a5188ce 0x2bd62a9854d15e7 0x154a57bc3d10aa5) (w 0x2be61e8854d04e2 0xf4457c825b0aa5 0x2b7e4c08ade95f3 0x6d2575c2a115d5)) (q (w 0x2bee26284cb038e 0x2bf616f815f0625 0x1a5a57fc3f101d5 0x8ac3e88b018756) (w 0x2994279422d845a 0x25f456f4a6589fa 0xcf42654adf882e 0xe641a78a509607))) (q (q (w 0x2c1e19b832c960b 0x13f2584c33d15f5 0x92c2a14b0b86d6 0xd8427f84f8961b) (w 0x2c461c383ba961f 0x1f62589c24b0501 0x2c5625884b314b6 0xcf449f885f133d)) (q (w 0xfac206884890bf 0xc7425588f4962f 0x8c01284ca8957 0x2c6e19b841a9633) (w 0x11921cbc39714c9 0x278e4f183db07da 0x2c76001800901b5 0x1f321edc3ed07b5)))) (q (q (q (w 0x133c26341a5834a 0x2c862468882963f 0x19a2591c2a10f09 0x12cc16884f50a1a) (w 0x25ec2c4885704da 0x287c4ba4b258b1a 0x13f42d184b508ae 0x153c16882cb09ea)) (q (w 0x162a593c55d0a9a 0x96c42b819f1412 0x26c5928b271413 0x2c962ae854f0a9a) (w 0x9bc27d82cf04b5 0x142c2cf85a10706 0x143417885a0859f 0x215c13684b30cd2))) (q (q (w 0xe0e2c6897b0b12 0xb3c1c18acf1649 0x15742a7854d0136 0x13f425a8832859f) (w 0x26c50482d109ea 0xe0e567854f0a9a 0xe1627a838509f9 0xe0e1c183890e09)) (q (w 0x101a0d2c1a50eb1 0x14743ec44fb817e 0x1bf407986de8e0b 0x142427a4a098ef6) (w 0x231c4e286fc964b 0x147c3c84b278ec2 0x2c9c45182809653 0x132c0d1851f0ec2))))) (q (q (q (q (w 0x91c1b781870682 0x3d436f48a38972 0x228c28f87c10dfa 0x2acc00f80e9029a) (w 0xdbc0c383410996 0xb4c16a82b90266 0xf2c1f8830105fe 0x25641968a810dca)) (q (w 0x13f41c28b250532 0x76c27a820b0412 0x1634136866910ae 0xe0c2c484b312f6) (w 0x7e2a7854d0136 0x215c16ac2ff0e85 0x13542a7854d0136 0x215c0ed8b25003e))) (q (q (w 0x25ec2c6826d0cd2 0x26c1c185890966 0x191200fc54f0a9a 0x9b63f1800b000e) (w 0xe0e22c83ed07b9 0x1bdc003800b0c81 0x1c42451c6f7001a 0x1e2c003800b001a)) (q (w 0x14e41c4851692b3 0x2a0625184ca8a2f 0xf62593c4a3098d 0x24ac2b94b2b87da) (w 0x24ae2898adc8ae7 0x764596c50d09e9 0x15c62b98570965f 0xcb22b9c5050a71)))) (q (q (q (w 0x23ec0734b318792 0xe3428a48fb81da 0x127228ac5a10b46 0x2cce2c08469083e) (w 0x2cd620b89c901ad 0x2cde1d783b50659 0xe1c44488a90931 0x2c9259cc3f90e6a)) (q (w 0x72429c4b3b83b2 0x13741a784c4967b 0x168459c85a489bb 0x2cfe26785389673) (w 0x4725a0c3a70de9 0xbbc2d04b43809e 0x148437c4b458ad6 0x2d2629086fa968f))) (q (q (w 0x15a44834b4b8ae6 0x2d1a5a7c97b169b 0x1bec25081c5098e 0x157426d8a450b1e) (w 0x1be40e48b4a968f 0x136c5a386170b22 0x2d2e2b58588968f 0x2d225a8c8890b45)) (q (w 0x2d4437a4b53922e 0x13642b586f704e6 0x2d5628285a096a3 0x15ac5a58b510b19) (w 0x2d4a5a3cb471146 0x28ac26786f90b0a 0x1bd25a8cb470dee 0x2d4e37b874d12c6))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a5abc5230df5 0x253437a4b538a6a 0x1bdc5a985390a22 0x167a5a3cb51168e) (w 0xedc1964b518ad6 0x73c1ad84e496a7 0x147c37345878b0e 0xd6c1a8882096b3)) (q (w 0xd9c1c489b896b7 0x96c0048a6496bb 0x131a5afc1ab0352 0x2d044fa4b6189ae) (w 0x2d9628f86fc96c7 0x7843738b630a0a 0x19041b789b909fa 0x131a5b1c4a3079e))) (q (q (w 0x270c45184d316be 0x26e427e89f503fe 0x159c2b183910946 0xcb43838b630a9a) (w 0x1bdc1a0833516ba 0xdc432049c38946 0x109c3444b5d87ae 0x141c268832c8d13)) (q (w 0x139419089f496bf 0x15845b1c56516be 0x228c128854f0e0e 0x7840ee89b915f6) (w 0x71c37b800300a2 0x270c41084a30996 0x26c0d8864083bb 0x28342a6854f03ca)))) (q (q (q (w 0x6c40f24a0d8ac2 0x153c04d82530c82 0x159c5b14b678a9a 0x13bc4518a0d16ce) (w 0x132c0e386f703fe 0x7744e188210946 0x6bc17e81e496c7 0x147c48386fc96d3)) (q (w 0x2d9c2b386e70dee 0x270c26581dd0336 0x21b40984b6b8946 0x113c07b84690d8e) (w 0x24642bf486d88aa 0x1aa443686370cda 0x26437986f10d12 0x20f43208b5d07aa))) (q (q (w 0x1ba45b5820d0362 0x15944ef83bd16d2 0x15542b3827904f6 0x66c5068b670e02) (w 0x133425184cb0dee 0xd840ee89c31042 0x2d920eecb631372 0x764373827b9682)) (q (w 0x132c0e381dd1146 0x7764e188210946 0x1b9c0d8836f0c81 0x132c28286fd0a3e) (w 0x77427a84fd1386 0xbfc12d46418946 0x6be5ac819b035e 0x139419185770a9e))))) (q (q (q (q (w 0x270c41084cb038e 0xe1428c819b0dfa 0x128c0ee84f50c82 0xcb40d787068dcf) (w 0x1bf428c86e709aa 0x270c26588210dee 0x128c0ee838509ea 0x1c1a0d7cb410c82)) (q (w 0x2c945af88a304aa 0x208426581c70dee 0x128c0ee84f51386 0x157c4184641835e) (w 0x135419646e78646 0x228c28686e713be 0x1bdc04d82550a9a 0x270c41084cb038e))) (q (q (w 0x128c0ee838509ea 0x15da0d7c641035e 0x1462373c8a30a1a 0x1354373819b0aca) (w 0x6bc2a78707065a 0x77427a83850c82 0x270c41084cb038e 0x106a0d7c6f70946)) (q (w 0xbdc2d341dd852a 0x109c35742958e6a 0xd5c27246418efe 0x1f5421386b68dcf) (w 0x152404d8260907b 0x20f43d3486d84e2 0xe3e1c780569387 0x1534049829315e5)))) (q (q (q (w 0x1c1c56783c7082e 0x28360d786fe93bf 0xefc5538a9d0a89 0x293e0a78a4e953b) (w 0x1bd2311c5eb0c45 0x142c2d2484b9096 0x2d6623f886095e7 0x261c573c38115cd)) (q (w 0x15bc1964b5d893a 0x239c1c485a316c7 0xfe424e4b678336 0x251a5b4c43b0b1a) (w 0x28ac59c85a30712 0x10bc27b494786aa 0x12a610284a8885f 0x235a1c1c0990705))) (q (q (w 0x212c3c344f780da 0x235e2b189e89097 0x24aa334c00d0cd1 0xd54508492b833a) (w 0x28be1928a2e93d3 0x2d7a0c0c1810955 0xcac53344ab896a 0xa560ce829494cf)) (q (w 0x28425afc4b516cd 0x67456e4a11886a 0xb3624282cc95bb 0x600085c500c9) (w 0x19638385770a9d 0x4722bbc0210d95 0x118a2e2c003000a 0xdac58246cb88d2)))))) (q (q (q (q (q (w 0xac260898496cf 0x12cc25a85388057 0x131c1a984e48983 0x9e613c858a930b) (w 0x14625b5c2e50c09 0x16aa5b6c4f5070a 0x1e9a5b7c00306de 0x1eda5b8c7b9154e)) (q (w 0x165a5b9c7b30aae 0x295243cc62910f2 0x6225bac5130ae2 0x12c4003800b001a) (w 0x2de6006818296ef 0x1ff22bac3ef0ae9 0x2a2a5bdc8010aae 0xf444e44a8b80ea))) (q (q (w 0x2dfe086846496fb 0x13f25c0c2eb0dd9 0x15c42d04b8386de 0x2e1e2138aa6970b) (w 0x2e26218844501b1 0x2e2e5b6820509e9 0x1bfc5c6c1af0df5 0x2e461258282971f)) (q (w 0x2e4e15782b116ed 0x19524cac9950b45 0x1f74006800b000e 0x340038184972b) (w 0x149429187ea972f 0x2e6e07986d49733 0x17525cec4cf13c9 0x15742c54b9f8cc2)))) (q (q (q (w 0x2e6e0808b9a9743 0x2e8e05f80b10d65 0x2c00680070e39 0x4c40218056974b) (w 0x4043634043826a 0x3d43674ba781ee 0x1ab405987549753 0x55434b4bab9746)) (q (w 0x2ebe005800e975b 0x190a5d8c7cb1749 0x1f64005800d000e 0x9b6006826c9767) (w 0xa1256fc3d115bd 0x2bc420b4bb5817e 0x2ee612989d0976f 0x2712596c1db1659))) (q (q (w 0x55c1884bbb9022 0xf40eb4bbd8542 0x1f425dfc2c3058a 0x2f0e3e78bc18a36) (w 0x23525e2c5250f99 0x2c325e3c22b00be 0x12cc2c44b0d877e 0x8bc3c84bc9896e)) (q (w 0x12444c3422f926a 0x24d6004825a8923 0x2f2e35d81570df1 0x21e6175847310f1) (w 0x28125e6c093082d 0x4ea5e7c7551756 0x9325e8c10100be 0x14743d846518ca2))))) (q (q (q (q (w 0x26660d8899897a7 0x645df818b034d 0x1c7c5c8824b1626 0xa742db418b8bfa) (w 0x2dcc569429d854a 0x128c3d642a58f66 0x2efe0ec88b495a7 0x1925eac36b0c41)) (q (w 0x70c4f24bd78336 0x2f6e29087ae97b3 0x18125eec4cf0b15 0x1ed44538b731666) (w 0x1632599c7b30b26 0x6a45b04bdf888a 0x193a5f0c4a316c3 0xe9c5e9464f8bba))) (q (q (w 0x153c2518bd38f5a 0x258c4c24be38f5e 0x1eac5e984a3043e 0x65c2b085670f5e) (w 0x128c5f080648acf 0x164c2b3871717a6 0x1ebc3d38be303b2 0x229c4d38b328acf)) (q (w 0xad45ef49858f06 0x19dc300866d130a 0x17f43048bbd0d66 0xb843d9824b0586) (w 0x25ea4d3c7550f06 0x18043368985088a 0x18245de86b30cee 0x1ecc12582c30bfa)))) (q (q (q (w 0x2cce3aa878305c2 0x269e59989a70e2d 0x14b4599c14d0625 0x131c22288c7093a) (w 0x127c234821f130a 0x15542a085950b2e 0x1acc5e984b9134e 0x19843048677177a)) (q (w 0xb0c30085fd0cda 0x1e9c2b387b30496 0x1bc43c182e10eaa 0x159e3d781d903a6) (w 0x146c4c2c3a70f61 0x1db42b389a78f4e 0x2f8e1d387a68acf 0x1ec44168bd716d9))) (q (q (w 0x1ec2416c59317c6 0x1eb428e8bd797c6 0x2f9e1b384f897cb 0xe143838a210659) (w 0x1eac4168be50946 0x16d4326482d8f5e 0xb1415280190342 0x17f432e88511722)) (q (w 0x164c38a87990e3e 0xa963d9824b05c2 0xd2c1bd852d1429 0x18142ca81f507ce) (w 0x19dc42985810afe 0x2dcc15286090cd6 0x1ea43cc87b5114e 0x1ecc3c182e10b26))))))) (q (q (q (q (q (q (w 0x17a40c542a58eaa 0x2dc01e85b30bca 0x2e4416182c50032 0x92c38f85fd0502) (w 0x14b45298b5c8033 0xc4442986b3029a 0x643048677177a 0x1e645f187b10f4e)) (q (w 0x1ecc17087150f56 0x663d78be50972 0x62e283836909f1 0x4041de892f0f49) (w 0x1974162854301e2 0x2ccc5ae45078bfa 0x165c2ca84690a5a 0x155428386090cee))) (q (q (w 0x11142c7858d118e 0xa6415086b30f4e 0x2f9425c82a50032 0x1ebc3c182e10f56) (w 0x1bc43aa87b30496 0x2cda00cc20d105a 0x261c152c49d091a 0x1a4c369848d875e)) (q (w 0x159c4d380188a0f 0x141c3d340198eda 0x1eac0a6815902a6 0xf62283c1570d66) (w 0x622b3c5530e0e 0x78427e4019860e 0x1ed64fc89628bd3 0x1e9a416c32714c1)))) (q (q (q (w 0x12e4463498782de 0x1a4c5e9858f0472 0x229c3d38173088a 0x182418883130532) (w 0x1b4c07982c50bfa 0x1e0c1708247130e 0x247c5de48c78eda 0x1d543598bab0542)) (q (w 0x261e2838782923f 0xa7c14d823111e9 0x4e41888313016e 0x17402d85bd0c12) (w 0xb144c586030bfa 0x2d643d2498b85c2 0x1a4c4c580f10202 0x1eac3d48799091a))) (q (q (w 0x2da459b49a78e2a 0x18241888299114e 0xb144c585fd0d26 0x1e9c4d386d301e6) (w 0x1ea43cc8987118e 0x247c3aa87150f56 0x91c3c182e10de2 0x16a200cc76d0032)) (q (w 0xc1c00c46938176 0x1ebc59387ac8033 0x70c3d8851b0a3a 0x1c5a463c2410396) (w 0x15ca4c3c2f505ee 0x25b439a498b89a6 0x2efa4d3c5130b4a 0x14743d787ad0a1a))))) (q (q (q (q (w 0x1eac4d387b10a36 0x23de2aa88f6934f 0x1eb40d484a306a5 0x294e4b688a893f3) (w 0x1c5a4c3c8c7130d 0x168c1028565118e 0x1e9c24989870b4a 0x203c52748c78f6e)) (q (w 0xb7c079830d0c12 0x1bc411388c70da6 0x2f6a186c7550542 0x1eb428e87b10ae6) (w 0x1eb22b9c1a9038e 0xcb43d78521131a 0x1eb63d585110a0a 0x1ebc4fc8af30659))) (q (q (w 0x1eb43d8851b0a3a 0x158c2b287170ae6 0x15ce3d585a30b4a 0x1eac3d3816f110d) (w 0x15ca3d6c0190f6e 0x124c3d34573934e 0x147456987ae918f 0x261e2a789850a36)) (q (w 0x1e9c4c385631105 0x261e00c87b70f56 0x156a4d3c9470939 0x28942c743e587ca) (w 0x156e15b851109b6 0x8ea4fccbdf0f4d 0x17bc02d87af0a36 0x7f42ee818109ea)))) (q (q (q (w 0x1ea42d282f903ce 0x1c5a0c0c49f0e2a 0x79e3d5855b0a26 0x147453c864d0341) (w 0x6040f387b10a36 0x27e42aa856b0a82 0xa7c14d80b70176 0x267409d8299114e)) (q (w 0x1c543d483110626 0x198400c87b7041a 0x16f42fe86090c02 0x1ecc12582c50c06) (w 0x1b4c16f80f30eaa 0x1eb40c0c76d0f06 0x27e20f3c9870de2 0xc4414c88a70aba))) (q (q (w 0x3cc16285fd0c12 0x1db43d686d30302 0x1bc43c180190f6e 0xe3a0c0c1e7048e) (w 0x4c409985a702da 0x25c046819b04e2 0x8ee131825d0012 0x4cc0b6820b071d)) (q (w 0x2404b808d0262 0x16942a3886d15ea 0xb7c369823b0b46 0x1db40f3818105b2) (w 0x4c63c180190f6e 0x91c12589870f65 0x1bc20c0c7550eda 0x155450b41e7923e)))))) (q (q (q (q (q (w 0x197c3d2897908c6 0x2f3c2fa80f10202 0xc343d987a71722 0xa843788bab0f6e) (w 0x79c16c87550d66 0x15cc3db423b8f06 0x79c16f86d305b2 0x604098823b0f06)) (q (w 0x118a11dc76d0032 0x20643d28bcf01e2 0x150c1de85f90b7a 0x2e442fa865f0aaa) (w 0x168c3b687551756 0x79c16c823b0f66 0x1d5409886b30542 0x1bc43c180190f6e))) (q (q (w 0x3cc47941318302 0x2ec01a85a883cf 0x3cc4ce813b016e 0x16f409581f30b5e) (w 0xa6c16286030b9a 0x1e641898311053e 0x1e0c3aa87150f52 0x1b4c0f380f308d2)) (q (w 0x1b4a01ac6f1118e 0x1e0c01a82df118e 0x1edc3b681810262 0x1e0c37885070032) (w 0x258c21d849c8033 0x661838018806b 0x2cda05dc555122d 0x168a098c49d087a)))) (q (q (q (w 0x17f449241818aba 0x203458841e78c12 0x8ee28f898483e7 0x6600c87a70e76) (w 0xcb2131c0b70d25 0xf942a2430d8a22 0x178433381a10a82 0xb3a1c7c5af0b6e)) (q (w 0x26c12d42cf8946 0x151e2b185a287cb 0x2c122adcbab0de1 0x15ce27e890f009a) (w 0x13e22d4c36b14ca 0x2d4a102c1fb040a 0xc0c39d45cd8762 0xd6c39a45e18032))) (q (q (w 0xd6e4568ba10302 0x1cf22f7c25113a1 0x8ec3d34693876e 0x253424e423b8bc2) (w 0x4c60b981308bc3 0x1faa359c35901d1 0xc42369c84511c2 0xefc47f47158546)) (q (w 0x150e1df85428e77 0x1cf632185210ca9 0x1d5636e851b0dbd 0x1fe23b6c51d0dbd) (w 0x204409d47a78a42 0xc5c18d840a8f53 0x1eae28d87c0862f 0xc523d6cac90e7d))))) (q (q (q (q (w 0x1cfa3d7c29f046a 0x6bc41247b78a4a 0x1cfa0d7c8cd0dfa 0x26ac4e247eb8a46) (w 0x2fc2f9486d817e 0x14943f945f38c12 0x231e02f886a914f 0x7a287c50f09f1)) (q (w 0x2cfa2a4c5490a96 0x1e422a5c2090402 0x1fac3c7491f8a36 0x261e28d87ce930b) (w 0x18a2463c22b118d 0x135c26449ab877e 0x285e291878e93f3 0x293e3618ab90d59))) (q (q (w 0x24de36189370d61 0x10045d580b50d51 0x29e60ed8b2494c3 0x2e5a55cc3030e7d) (w 0xad42c64ad38016 0x142c5f34b118ad6 0x298e53184f2964b 0xbbc5d84a319462)) (q (w 0x18741984b3385e2 0x1bf428286fa8c3b 0x9b25a9c51f0a46 0xa8c346426d8fc6) (w 0xc441158b5d8d46 0x11a44b44b698626 0x1b7c175880092d3 0x1b7c07a87c096e7)))) (q (q (q (w 0xb1c1088312972f 0x174c40785ff0c12 0x24943378b0c8423 0x2efe5c786f88cdf) (w 0x211c10a821905cd 0xb9e17081010422 0x2f3e10a82191201 0x8425e9c2110276)) (q (w 0x133c2c74bdb85be 0x1e9405f875697c7 0x175410985f68f4b 0x2eba2fbc13d11aa) (w 0x196a5d7c007001a 0x1d3a5f2c7430946 0x15a42c64be78202 0x2fae5ed813a97d3))) (q (q (w 0x2d12481c9030ff1 0xfec0744b458a0a 0x343244bed87e6 0x4d2324c00b000e) (w 0x343234bef8152 0x15125f8c00b000e 0x145a5f9c24b077e 0x215a5fac5390412)) (q (w 0xadc5bb4bf78136 0x2fe6292878c856f 0x2fee33285d9027d 0x133c2c7843f120d) (w 0x7ec5694bfd8566 0x19a4006856683f7 0x1bec5e8869c97ff 0x19a42b34bd18ef2)))))))) (q (q (q (q (q (q (q (w 0x2f465e887be9803 0x3002280c6770a01 0x1c62600c00d16ee 0x1c66006800b000e) (w 0x1c625f8c7e117e1 0x1a645d747198f76 0x2aec0ff89b8975f 0x30161b58a649807)) (q (w 0x301e07880591609 0x2a62604c6691165 0x4043e34c0b8a0a 0x4043474c0d8f02) (w 0x4f409c805f0d2a 0x30461b78a68981f 0x1312609c6e714b5 0xfbc4964c158966))) (q (q (w 0x106a60bc33d12ba 0x78c27e4c19867a 0x2c0038b7883c7 0x306e19e884896f3) (w 0x30764ce88190da9 0x192260fc18509f9 0x83411746498db2 0x298613f8a60845f)) (q (w 0x1ca2271c4c109c5 0x66c5ba47298916 0x28562568a1496eb 0x1232327c4ad0c9d) (w 0x564463448d82da 0x2f1e0ac8bc6918f 0x1ca2610c19d0b99 0x9457647298ac6)))) (q (q (q (w 0x7fc56945778aee 0x1bf40a786de95db 0x20ce4198a0a9847 0x309624e843d12c5) (w 0x1ef218bc3170f31 0x1dda613c6db01ee 0x1efa614c7790a42 0x1a72615c7bd0a42)) (q (w 0x308c35f4c2d80be 0xb144f68ab09847 0x304a4f6c5fd10e6 0x304e52d8b03038e) (w 0xb12617c3d108bd 0x30ce1728c3181e6 0xebc59b894912c1 0x106c4b38b0692c3))) (q (q (w 0x2dae2398b6a92cf 0x30d65d38b9b0de5 0x190a5b6c18516d9 0x188261bc6470a3a) (w 0x29c261cc36b090e 0x2e0c3694c3b8216 0x30f61e385509707 0x39a61fc48908c5)) (q (w 0x1d0a073c0eb06ba 0x95c524435d8606 0x31065cc873e9493 0x14943bb4c438606) (w 0x311e29186bc988b 0x302c48981fd16e9 0x61c48980649893 0x312e0c481850326))))) (q (q (q (q (w 0x302e48981fd1815 0x2eca626c5250c85 0x16745294bb38a42 0x2b861388ae094a7) (w 0x1be2627c2df058d 0x5e40214b499692 0x13c02385aa98a3 0x25c04c855298a7)) (q (w 0x315e1f5832c98ab 0x129a62cc36b14a1 0xdac4868a650682 0x4b44bc4c5b8006) (w 0x15de0028576825b 0x25e6190850b13e5 0x24e261ec5631879 0x31761cd8883078e))) (q (q (w 0x317e12b83d50aa5 0x278e004811b13c5 0x24e649d8b311271 0x2a6a49dc3f101d1) (w 0x6245814a9b982a 0x2a4e19e8a9315ae 0x10c44a4838911a5 0x30561e288829663)) (q (w 0x2522437c86f0b29 0xdb44f14c6186ca 0x156e530855a93c7 0xe9c1cd87291105) (w 0x318e56187608e53 0x1a12632c15f0d05 0x52a633c15d02c2 0x31943534c6980de)))) (q (q (q (w 0x1a7c0b086be98cb 0x6240c88b6c98d7 0x27de08a89f696db 0x1272404cb071011) (w 0x44c3234b0782d2 0x1f84196410f821e 0x3b413a80aa8227 0xe2427940ab81d2)) (q (w 0x1eae3d587be98db 0xc3a632cc6718c9 0x1d42479c6e311e6 0x247c3c74937926e) (w 0x1af428d86be98cf 0x106a638c2a118df 0x1a12012c0250042 0x1142639c15902a6))) (q (q (w 0x206431a8c758202 0x1adc5d686f48c6b 0x1ac40a786ec975b 0x55c353414f8da2) (w 0x31e61738ab898ef 0x31ee5de80b11025 0x31f635b81610d2d 0xa2a63fc4db0e31)) (q (w 0x8e434d428b8126 0x162425f854c9903 0x31de0a98c769907 0x1cfa642c3070e7d) (w 0xce44214c87843a 0x66425989e48673 0x54c37a4c898962 0x154a645c7870dae)))))) (q (q (q (q (q (w 0x323620b8af50126 0x4e2647c1dd1319 0x14144b64897912e 0x29de1908a769923) (w 0x29da649c3870931 0x28044ce4a778766 0x31f43c34a0185be 0x325e29187f4992b)) (q (w 0x20ec3c84c998a3e 0x326e52783149077 0x1b1a4f6c0f713d9 0x53c63b86a902ba) (w 0x21364268778829f 0x27e259acbcd1669 0x6c426549f98352 0x57c34341b18686))) (q (q (w 0x141459c4bcd8d8e 0x302264ec8ab18ef 0x31cc5e64c0996ee 0x2dac4848658979b) (w 0x295e44c8a569213 0x156e5d5855b0dd1 0x2dae4ba856117fd 0x2ac244dc89b0815)) (q (w 0x20645d44bff90ea 0x287c5494ba98272 0x31ce49f839f00ce 0x2a4a2bbc0210aed) (w 0xfb44b34c9f804a 0x2f8c13b857492cf 0x15409745758c2e 0x328e13b82b89943)))) (q (q (q (w 0x1ea607987a915f9 0x10cc24e8967082d 0x5ce0b98967819a 0x2ad246ec0d111b9) (w 0x13645354ab581aa 0x4ca535c58f0b1a 0x3cc09d420b8416 0xc00480d8994b)) (q (w 0xf4e1e9899e994f 0x2cfa654c5690c2d 0x21409c4cab8a12 0x1ff2042c0af01c2) (w 0x32b63a480af8a3e 0x269a657c51f0e91 0x2c8437049a78926 0x1e4c3e987e302be))) (q (q (w 0xc1c6574cb18d42 0x123437081530dfe 0x32c43c987d30fc6 0x1b841dc87fc8dc3) (w 0x2212370ccb10fa6 0x1b840a6849d0fc6 0xee405746e18fa6 0x1b040b086a10fa6)) (q (w 0x1bfc64287930dc2 0x1e4c37086c102ae 0x32be03a86448dc3 0xe62658c1550d61) (w 0x3cc4364cb391d6 0x21b265bc24b196b 0x18bc2024cb98496 0x32ee1df8454880b))))) (q (q (q (q (w 0x15ac2c682730b45 0x10944318476997b 0x218e43b89c488ef 0x25c17c8009040d) (w 0x7bc1634cbf84b6 0x293c49b41ef83ee 0x24de125828683ef 0x293e24981650939)) (q (w 0x12824b9c51312e5 0x136c46289d7148a 0xa542b48c2093af 0x2d2c5ca42958a26) (w 0x241a522c5050a66 0x2d2e30b8ca9096e 0x1c56989130e79 0x30865bb800d0016))) (q (q (w 0x24a2654c8a90b45 0x16c02980830a42 0x4ac09489d9002a 0x23643b88ba9158a) (w 0x1f3436b86f50d2e 0x172c38d8b330f72 0x1824305880f10e6 0xb6442587870622)) (q (w 0x2b1629087ce93b3 0x19cc4ec4b338f9a 0xe9c1ce83a31792 0x2912339cb4b0756) (w 0x2ec24ecc5131766 0xe9c4ec867305ee 0x244c56246739696 0x2ec43e681fd13b3)))) (q (q (q (w 0x19cc14c88ad094e 0x1b5a339cb4b074e 0x29163c387710cea 0x241c29985690b11) (w 0xe8c4558ac59672 0x241c39a89309767 0x19cc5d949318746 0x19cc0cc8b4e8ce7)) (q (w 0x2d3e5d4876e8ce7 0x15ac5d9c2730b19 0x2d3e60e8b4e9983 0xb7c3e78b450ee1) (w 0x1adc46c8c7b0a42 0x1e1c3e686d70eb2 0x32a42c682b5055e 0x15ac5a38cc11262))) (q (q (w 0xe8c339819b033e 0x2d2c1d583a71096 0x236625b8b4c8ce7 0x11a45d285130b3d) (w 0x16341d3827312f6 0x226423488d90b46 0x1642339c67308d2 0x30822c8c4db167a)) (q (w 0x16441d387cb1766 0x27622c8c59d0b36 0x23c22cec7cd094e 0x1674456829913da) (w 0x1dc4454815f0f72 0x7f43c386970dae 0x166c2c882f705e2 0xe9c1d187cb05b2))))))) (q (q (q (q (q (q (w 0x1f2c1d18ac50756 0x236448b4591874e 0x166e183873f1732 0x11a42cd45918b22) (w 0x16465a586730b22 0x166e058815715d5 0x75a2cec15718f5 0xdd41b1c3630c46)) (q (w 0x31d422a81eb007e 0x16fc31c82c9058a 0x4042a286650cc6 0x7ae0ab8982807f) (w 0x147c311c2ff0e7d 0x8ec18086f091e3 0x3092283c7830a0e 0x4ea1d9c3b31596))) (q (q (w 0x28c09746118c22 0x9e613982788f07 0x24c62c48ca30b1d 0x23524c1c169110d) (w 0xed444449d98542 0x15ac28a49ed8262 0xbfc41545158336 0x5bc1d940198032)) (q (w 0x6600c8bd68767 0xfac29c83550619 0x2e8446285510392 0x17c2186c55d09b6) (w 0x13a422944db8c4a 0x15f458644e98b32 0x17ec05f84fb1722 0x18dc330862d0c76)))) (q (q (q (w 0xf5c5074625877e 0x18de5288467131a 0x1e42a883f91069 0x2bec0c48111012e) (w 0xe64644863708b2 0xfe416985508cc3 0x2634241832d0b8a 0x116433080730046)) (q (w 0x32241c383990c6e 0x29441d18be48c6f 0x18dc001804715f6 0x1d8231bc3991912) (w 0x155c3074661956e 0x7c413488f48c1f 0x21407081bf0026 0x4e09e80e3062a))) (q (q (w 0x21622f8b4308c5 0x2fc20dfc1530ce9 0xc42134c2ef05e2 0x204c18840138026) (w 0x34406a864685df 0x35628e87bc81a3 0x204e3bf82a30ed1 0x1d8c37f86e114f5)) (q (w 0x1f04080877a9057 0x65428984e291eb 0x283e43b8c3289c7 0x2d420488951721) (w 0x2ade5428590912b 0xf0a562c3a90fa5 0xf0e204840b07c6 0x1f4a1f1c3071959))))) (q (q (q (q (w 0xf8e1f18b3d874e 0x7f62d281fd09e9 0x2be39f8b3d015d 0xb8440284930fa5) (w 0x1eca3e9c77d11a2 0x20e4056805910be 0x1b843f18819108e 0x327a5a1c3e30dfe)) (q (w 0xcf449f8ae31456 0x2714603882a968b 0x1f0c1b58b450f66 0x203c18187631686) (w 0x18243a487f70fde 0xc4c28f851b0a3a 0x1bfc37087e30fa6 0x4e23e9c77d07c6))) (q (q (w 0xef4197882b9136 0x119422f839901e2 0xdac28d87f6968b 0x1d8c05f8b45168f) (w 0xf8c37f86e10606 0x2d1628f873e87c7 0x18821f1c7d307c6 0x1c403a8645168e)) (q (w 0x1f4c1f1851f0e92 0x24fc5718cae87c7 0x1fbc1b5833d0c42 0x146c28e87490fee) (w 0x1f4c1f187b30a3e 0x2c44550826c87c7 0x200c5798a3f144a 0xa8c16c88d10d82)))) (q (q (q (w 0xc5418988050542 0x2d0c4078609146e 0x1fdc3f783030ec6 0x147c28d851d0e92) (w 0x1f0c3be86e10fc6 0x1a82136c7d307c6 0x9b61368239158a 0x1ff21f1c36f0bd1)) (q (w 0x9b63c9826d167a 0x241c4548a6d122d 0xdac2b945e98746 0x178e04885e28ae7) (w 0x2352322c36b1019 0x265a350c2a10162 0x29ca360c2a102ae 0x163a21ec43d0886))) (q (q (w 0x162e2c58569129e 0x1b8605f889b14f5 0x1d262188bdf01b1 0x1adc37a81570f0d) (w 0x1df628f87d08ec7 0x2b2c1d781710bc1 0x1e4e55788808bc3 0xc4a1eec3ef07b9)) (q (w 0x16323d9c79116e6 0x2fa23e1ca9107ba 0x1d242c6443b8876 0x1be4463869a8e93) (w 0x77c27a47d38f1a 0x1ed60ce87b483bf 0x1f8e157856117b9 0xfd41aa89630895)))))) (q (q (q (q (q (w 0x1fbe2608bdd17c6 0xe623fbc00318a5 0x283c4ce47fd8702 0x201628d878e9007) (w 0x2a7a468c48514dd 0x2cc441944df89be 0x2bb2419c49d07ea 0x30fc645494f896a)) (q (w 0x1bb40a88690932f 0x1532507cbcd0da2 0x121450c4a918aba 0x25e619489789433) (w 0x1a8219cc3210671 0x130451546a182ae 0x289e5e48a268983 0x179a54fc8ab1671))) (q (q (w 0x54c3d445e782fa 0x10f6222843c8f53 0x13820b1c1630549 0x9bc65f44e19792) (w 0xce61928338958b 0x4ea186c1990619 0x205e02f822b102e 0x1ba2576ca13080d)) (q (w 0x306c56b49199232 0x2c0c58c833d0006 0x20344e94af39612 0x2cc607b86d693a7) (w 0x1bf259cc3bf0c69 0x1cec3804825904a 0x12c5284b3d8de6 0xa2c2a8404b808e)))) (q (q (q (w 0x2d0e2af8c828517 0x154a49ac93503c9 0x48a12cc3d504b2 0x24643804b47808e) (w 0x204e409874e9697 0x1d843c882a30ffd 0x6041048828969b 0x2e961518a329053)) (q (w 0x23ea5d9c2e10b39 0x2ecc3c348fb82ee 0x1b3c175878097af 0x159445e46e38dc6) (w 0x1045a3813297d3 0x11941ed8466968f 0x13cc4a784fc87b7 0x301e1b68c3a929f))) (q (q (w 0x92c22a88750591 0x14743f94c21877e 0xc1c3a14c259002 0x1e1c0af86969877) (w 0x25342c74c538dae 0x31ee21c841698eb 0x7a641c6e30ed1 0x154a2b0c56113ba)) (q (w 0x118c57880910312 0xf444e48371082e 0x8f44254ca3985e 0x15862b0894e847b) (w 0x32b604c809710cd 0x15945708c570aa1 0x34383812098af 0x2c334800716ee))))) (q (q (q (q (w 0x7a42f3400798ae 0x2e16282c3007a 0x1bb4363814f1335 0x28ac52088a2801b) (w 0x6bc3f184cf0f6a 0x147c55c403d8dee 0xf451686fd0243 0x3201ec6f71112)) (q (w 0x3637686a9055a 0x1a1c39f822b10e1 0x259c0b98303029a 0x5fa0b9c6ed0dee) (w 0x22c27681a109b6 0x183c228844f0a7e 0x1c0437983bf167a 0x22c0b986f08117))) (q (q (w 0x9fc25c86f30552 0x181433b865d10e6 0x22e37682eb0e02 0x14bc5e683b90df9) (w 0x5ce2bf830f0622 0x184c336800d0116 0x23e4302867f0cfa 0x1c0c36386ed05d6)) (q (w 0xc0c3f5400d8e02 0x3437f8b8d0117 0x255c4448acb007a 0x6ba006c4690dee) (w 0xfb4441403d874e 0xaa6218895c82ff 0x2e9c55888751249 0x23c41df86eb05ca)))) (q (q (q (w 0xaa636382a90de2 0x1baa175c24b1211 0xaa438082eb11e2 0x255c379846902fe) (w 0x1bfc3748acb0d8e 0x2224381800d007a 0x1bb20bfc6fd0dee 0x184c56588f902e6)) (q (w 0x181433e866d0cfe 0x28b438084690dfe 0x2224381817f007a 0x28b45a58b810dee) (w 0x1c0c006803d02fe 0x1bdc56586c71112 0xf61d386fc801b 0x3437c81738a3a))) (q (q (w 0x5fe1598bde801b 0x233a154c51d1901 0x44a159c2df0eda 0x123c24588890e0a) (w 0xc0c3b041138742 0x114617f8c28889f 0x1e2a089c3a70225 0x136e00686d902a6)) (q (w 0x1e3c3af89110ff1 0x8ec17e80188a5f 0x3b413a80e88a7f 0x19f60a983148c0b) (w 0x3d607a8ba70d9d 0x2222378c78b1111 0x54c37fc4930db2 0x1dba382c00d0de2)))))))))) (q (q (q (q (q (w 0x4e207acb9b01ea 0x1354444476d93fe 0x1f8e2ae897a8f6b 0x17fc49289151619) (w 0x2c8c35a48718cbe 0x25c046812e90eb 0x2f9c3ab408d84c2 0x2426120898a9147)) (q (w 0x1b7a488c3b9141d 0x1aa248ac6fd02a6 0x28ba213c701084e 0x14340fe49678a76) (w 0x262e1c48b3e83fb 0x16324ffc327120d 0xf2c52e8551149a 0xe8c4838a510abe))) (q (q (w 0x9cc6044a2f86d6 0x60445687e31792 0x29062518c548fc7 0x29361e3842d082d) (w 0xcdc5ad8ad706a5 0x2b3c5db43378946 0x151a558c3c70e0e 0x22ac4a34547892a)) (q (w 0x251e0ae86d69157 0x2c8e3ac886d0de9 0xb1a405ca5d1015 0xed44ab49bb9376) (w 0x2e061d38786967b 0x2e723f1c8290fc5 0x70e58f8b3f0386 0x2e361d483a7045d)))) (q (q (q (w 0x1bf25cdc5250d35 0x2e9e3c8869f02b2 0x1e2c34883b31961 0x1a0c34c83b2976f) (w 0x1a665db815702b2 0xcf45dbc36f15c5 0x155c5864bc99526 0x2b6c5ad832c979b)) (q (w 0x2f9e241882e96b7 0x17124c2c3031309 0xc8c5b383cb17ce 0x3026080845497cf) (w 0x1cfc28f8b810f21 0xfac0744c578606 0x148629087cc9903 0x1a54351873b0d49))) (q (q (w 0x32be10687428e77 0x32c634f805f0df9 0x1dea65fc3030cb5 0x7ac35f4cc18a3e) (w 0x2a3a0f5c6fd11ea 0xc0c5f24cc3899e 0x2352662ccc3151a 0x1afc5d382990166)) (q (w 0x147c2c6817f0dfa 0x29bc493880b0776 0x1640028c570476 0x330c03a873f045e) (w 0x1714241882f00d2 0xd04486807318b2 0x2a3c25984d505fa 0x29be5468cc50942))))) (q (q (q (w 0xa5c0f2819b0119 0x10e40bc8ae70716 0x27f4218832d0b0e 0x120c4178a6f078a) (w 0x1cc03a80210b8a 0x243462c82fd00d2 0x6cc0018cc50942 0x330c26a8a8d0682)) (q (w 0x2b32046ca8f0966 0x205c36f88bf05b2 0x23d465887a905ce 0x1dec3e086fd0d3e) (w 0x161e39f89330a3e 0x1cfc2c3851f174d 0x12e41d488830606 0xc1462b8a8f0966))) (q (q (w 0x236661808d05fa 0xc0c2c3c77d0e7d 0x236661808d0b8b 0x22fe51988111031) (w 0x29be1d3808d06b9 0x1ef637c82e70f79 0x14943de4acd914e 0x33165e2873e9987)) (q (w 0x2345378cc78606 0x29be1f88c80811b 0x32062d1899505f1 0x332604a8091125d) (w 0x11c62c8355191d 0x31661b5893f067a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163421989087055435124835434502),(3,5132051337499854574891833459310760),(5,52174349017582079009859655311515041832),(6,1013431425616298014),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(12,14362787926),(13,103375185313602399407587400),(15,9187577560622870315190),(18,118761685377159),(21,128106460790951),(26,9187564041576979857568),(30,123705662242846),(31,2332739577330310856679650824142879),(33,544755279439118145865691332752),(37,1026941124986658955),(50,9298276039463032750258),(66,66499000698567076326113426),(69,1499243),(70,16711606407),(85,534854175943384603354314457224),(87,16241770610),(93,1139543212648267893),(94,14564114486),(104,8855405529915917942896),(106,126458467852378),(115,455612715245090992391564951686),(122,8043618172539943247899),(135,8855279415932480438384),(137,139103657795805),(143,981886983952629915),(144,1499249),(150,76473561115163589048770715),(152,1026944424863801489),(161,1013430876934234263),(167,86871888822305),(177,8412728726285641293969),(181,123709353738286),(185,123705662169118),(191,1121530462734835865),(192,1139547611231649980),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,1085496717511073962),(198,14794739135668052885538),(199,92918531571846),(200,95117554827398),(201,99515601338502),(208,194620672491619),(210,1035951071811723303),(211,10847144907794660253702),(215,133606770196510),(216,1040455773166362759),(218,819750800968704134),(219,1035927981128999046),(220,1035927981531652230),(223,11806208973589243486237),(225,75264524664630714949877934),(230,900821639964467334),(235,10994736874783114616842),(238,972895730301067431),(239,1062978719843836079),(241,1058470170803527819),(242,837765199746654346),(243,11843327642267988451354),(245,5801363423756554793225886947270721),(247,1414190210337841178),(249,8855446083206707806350),(251,136351656902713),(253,1026919682966642856),(254,1139539913509404845),(258,129206173704365),(259,544755278406032920444406988938),(261,71636972226331059042861204),(264,86742825904327641916506138),(278,123149664788527),(279,131951059410991),(285,14362820694),(286,8264938578374802260001),(290,1080963428250878096),(294,13429734148749316948012),(295,11289920815357093109778),(300,1094498968694907027),(301,837769598330101906),(302,1089973376620331187),(303,1089971177462849682),(304,1089973376486105234),(305,117570471175457090184601610),(307,114859759342597481028821024),(308,9335133469124001595504),(310,16241868914),(316,136904768463029),(317,10603585566),(325,9003105598140916899991),(326,75264598474127207284015278),(327,9298240006267967594700),(330,76473745654651475627057297),(334,123617129618052973334986786),(338,8412728726285708402833),(340,1035907086716248113),(341,96718677800186443045756969),(345,72544035516906953836568635),(347,9187500967539676381337),(349,136351858475181),(350,136351858475160),(351,11806208971939372072977),(358,1139539913039519931),(359,9335174031210683621558),(362,16108011707),(371,37782289463144991374442527),(373,37783396492986988307603485),(374,9335151511563212128460),(375,19647258430245742634549270),(377,124807925784691),(390,9335174031211085840553),(395,188030850195478),(399,14942313105852063088706),(408,1468229558448218118),(411,8966176092743297212554),(412,118210990121095),(425,127008761258150),(429,76473745663674069051441309),(430,16108011703),(433,32039338462682140754927626),(447,15200603556079129411596),(449,133055739748507),(450,129207784546474),(455,4125806661722910743014263376384913609589063714),(459,71032730726999372837544074),(473,1085492869622636697),(480,626472924366164552817562976456),(481,846853145309220564801958363154),(489,1040451924875460755),(493,8929210537655118545042),(494,1103514964244193426),(496,940929335145937252125610827802),(497,129207784300683),(498,950361788171845811),(514,15827824379233628250182),(531,9150296712869919252510),(535,8412728729038447386839),(539,1026940026482163865),(541,1139547610023633080),(542,76473487373228242582053017),(548,1117015867454570701),(551,131953140301878),(552,128658296922170),(560,8412701705241055772811),(571,20605062405910310313730373769880633369),(577,1026942225773822109),(579,9298240006267967611082),(582,1026944420635943057),(584,8412728729038312677529),(592,16242262243),(594,15705358563),(595,16242229475),(596,15906717873),(597,8892398125847945208020),(608,132505983983792),(621,69219305203176168966291489),(622,1085494518957547689),(623,1121515067961319577),(624,623997044361407791259610415304),(625,9335169526511208628397),(626,1117024664621220008),(628,940939006552453628518105317402),(635,80274080784430),(637,12617969311018801094687),(640,15200680128819680215100),(641,118211795427475),(643,14362001441),(647,1058458625931321514),(650,9335174029561348718773),(651,9298244509318241452204),(652,1135039063399170220),(656,15436873835),(659,1819515829223211054),(663,96723216208173269390852128),(664,32947139632030936394186758),(670,93696068076206599713513494),(671,1753174),(673,13651113095329869389874),(675,1139544310683238557),(676,9187573052623585460403),(677,1121528813870096557),(684,13724918087124272185396),(685,963870386419859479),(688,9187573052624592257192),(691,8966135553199758000274),(696,9150688575525389566132),(697,1058471271926030475),(698,76171514204273961841918163),(699,1089990971020664967),(701,7708108006276379231926934898696224),(707,16107962542),(709,76473745614134474224230584),(712,139104932995288),(717,2398324453952576544793),(718,2398346975798534291481),(724,8670996659618042036398),(725,1035945575596540038),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,123615100291544634567647238),(731,15089887040847405711394),(732,3449143),(733,10551929440373620023313),(734,3514655),(735,3547451),(736,14647165200672710262850),(738,16107962551),(740,3547417),(741,3416349),(742,132506453704849),(743,3547421),(744,309517654212945806846964482062),(747,1121530462063755417),(748,3547423),(749,14499591230488700059682),(750,14647165183078376472610),(751,1783487032204247086),(752,9187505493130878361745),(753,120960977133715),(755,262473513392659557448776220682),(756,1139543212648333531),(757,3350827),(758,2271877479334687806636249575604240),(759,1139544311555612853),(761,11843201539279130345503),(763,160949132097927575430135726094),(765,3547447),(766,3383611),(767,3416379),(770,7969808679346279465096),(771,80273610948675),(775,37783396492986989851140125),(776,19647110820264355939172366),(777,3547457),(778,3252579),(779,1121530463808970968),(780,1058466873409683661),(781,15052993570294320398402),(782,1765467133854670854),(784,120960977551507),(785,1531950),(786,859166961513258265664530341919),(788,12765709898993713274909),(790,3449175),(791,3514711),(793,9297978704020017471542),(794,27808651527885493341773846),(795,601708682713224838397793058990),(796,3514715),(799,121510598983734),(800,9150422813659485626426),(801,1035908187906162790),(802,129207314751630),(803,1080944184179867760),(804,810742502202245148),(807,277331515939561726010775109666),(808,14905473674646081077292),(810,1053922586415644778),(811,120410079993883),(812,11585118278274758623261),(813,16108044462),(814,3383667),(815,3416435),(816,131956831862838),(820,1026919683100868776),(822,3449209),(823,287236849089221411937397956634),(825,1139547611097399454),(826,11806208973589243494429),(828,3416445),(829,27808651527870649867649038),(830,11806208971939439173661),(832,3039553),(836,4464634531228745654297),(837,9335169527061367455956),(841,76473450484243692306800785),(844,8892344039765488967711),(848,2398324453952106733582),(857,7969898751338826875028),(864,2398324455051618361358),(865,1116976274834137143),(868,86441553801710807428620317),(869,120410617364573),(873,16108044518),(880,26297162157928485549760526),(881,1135009371148263485),(882,133605831188693),(883,136355549880488),(888,1139534415615557696),(895,1139534415615557660),(898,9335065932722649415713),(899,133605831123122),(901,819735405792378934),(904,80273610948672),(905,1292583126337929242),(906,11806461178467179749408),(907,963869287847886934),(908,981883686357368922),(910,123155101335686),(911,3383607),(912,1139544862251368668),(914,972895731106177177),(916,1139544312092852449),(917,9187573055923462799573),(920,1134987379708313724),(922,1139536064882999453),(925,7505115550092362133623752429551632),(926,1053968766440915078),(927,1425454),(928,1139547609419415733),(929,16108011694),(930,15705309231),(931,1666456664415027250),(932,616567892340979451651708567686),(933,1558357077675171922),(934,139104060383445),(938,131957100085276),(945,123155906756641),(950,27808651527870649867649046),(958,16107962415),(961,66496823744058005826723980),(969,1139547610225057952),(978,8043744286519219970071),(979,136355146301543),(980,19647221500728248306376718),(981,131957100593242),(982,128655075688502),(983,11806208971389213605905),(985,96723363809133163582980128),(986,76473745618639724729868509),(987,1425511),(990,4665493998454194643506903682244640),(993,9187568539678109270162),(1001,69519064447542895225200662),(1009,1139547611231650008),(1013,1425515),(1015,75264524642103368145567896),(1019,126458199761035),(1022,13758939278),(1025,37781108803955435071840278),(1026,15704399936),(1028,601708682971479263127449272524),(1029,1058471271456252108),(1030,13557637262),(1031,3383583),(1032,2629919),(1033,1116994974383554617),(1034,136354475720761),(1035,19647258389713345988214801),(1036,10551947470165694996502),(1037,6420237140058287759494),(1038,1697892797673570336),(1039,1008908577219534875),(1040,1094503917638443206),(1041,16108011744),(1042,131956831666206),(1043,3088695),(1044,1139547611231649965),(1045,26297162157915841098891286),(1046,1089994819580379341),(1047,129207382008018),(1048,614091710584585833374241325254),(1049,626471715514104891236194934944),(1050,15302557841),(1051,136355549855864),(1052,86441553801713007995387935),(1053,1080949679992578107),(1054,1117015863091470423),(1055,131956831895610),(1056,16108011584),(1057,8412683683694915035271),(1058,16108011627),(1059,10551947470165694996494),(1060,1026940026280788110),(1061,123155906691105),(1062,131957100331066),(1063,1094477525801844870),(1064,11437526296992653131814),(1065,11806479192865622130736),(1066,14430052502),(1067,837771247731761298),(1068,139104596893867),(1069,2629947),(1070,1058469622188753101),(1071,1040456872677785742),(1072,8412728728488691105946),(1073,11621840609843316252698),(1074,1044962122311065775),(1075,1139547611231568050),(1076,1139543212648317130),(1077,19647258394216945615552526),(1078,26296202859679909463449626),(1079,37783211994006760236449824),(1080,8458391268877788209022059355234330),(1081,3383643),(1082,981868287690743863),(1083,2580767),(1084,37783211917454912755327005),(1085,1008927827263987836),(1086,125359426871515),(1087,139103523578077),(1088,1139536065151565984),(1089,15302664404),(1090,125359426838681),(1091,1139536065151107225),(1092,1139536065151606984),(1093,36574286156372784414244886),(1094,309521584070535900715809177632),(1095,2629943),(1096,1445686270402805782),(1097,777500098112323837167787278395),(1098,284752808613717738307371589657),(1099,16926990787607296603275286),(1100,16980418780),(1101,1292580927314640918),(1102,26599578080260235488083990),(1103,3383639),(1104,3088727),(1105,8043618185727237677083),(1106,1292563332980850710),(1107,138553901154351),(1108,1139536064883155144),(1109,16980320444),(1110,1139547611231617208),(1111,1400652473420890154),(1112,18136064257745605194104854),(1113,1139547611231699122),(1114,1094504467595583658),(1115,1139543212178546909),(1116,3416411),(1117,2842967),(1118,1139544860908757149),(1119,309512515282083774287235506198),(1120,12765664863547799822362),(1121,138553565610096),(1122,1139547611231748312),(1123,2398346971400487747601),(1124,1085494517078286505),(1125,120960977617035),(1126,131957100101662),(1127,8486340029205837258813),(1128,1139543761330290893),(1129,9335169527061367455961),(1130,19647110820264355939139598),(1131,1139544312226996437),(1132,139104933028081),(1133,1058470171004756141),(1134,972895731307700371),(1135,1094501717541314773),(1136,16108044391),(1137,15705309358),(1138,1139539913106604205),(1139,138554573168812),(1140,131956429463696),(1141,128657491845258),(1142,37783211921949166198521888),(1143,3039543),(1144,1532017),(1145,623968930305139101836910133274),(1146,8855419042361449373723),(1147,1693488165703065656),(1148,9298275992726473170974),(1149,37222116291050888817349565011710836872),(1150,1117021357562339383),(1151,13651153631026661179442),(1152,19647258443765338347929626),(1153,9150639005139001606187),(1154,12618482751613226860566),(1155,16175104212),(1156,9335137998015349252265),(1157,129207784136843),(1158,129207314727054),(1159,129207784038539),(1160,1085491215858892833),(1161,1139543212648317098),(1162,8855148809891133005857),(1163,1139544862318485724),(1164,819742001720664094),(1165,13651108582383788974135),(1166,9335079442422691348680),(1167,16107003968),(1168,309519768837001462063827255318),(1169,139104060407989),(1170,11585073225236054728730),(1171,1103514963975757970),(1172,32039338462675541940060166),(1173,9335169526511208620205),(1174,8929206035155875692742),(1175,129207314825370),(1176,9187523502580377649304),(1177,1080959577744744497),(1178,56221766037669437796352171),(1179,11437499272096353927190),(1180,8412728725738905321619),(1181,65289853522512868277403784),(1182,1094495120404332698),(1183,127008023068814),(1184,1044962122311000233),(1185,702630265642000443),(1186,8412710711340798935190),(1187,1008892082800304153),(1188,1026944424662982860),(1189,1026938922607952007),(1190,1121521666642092236),(1191,1058470170803470504),(1192,111063963263111),(1193,1026942225236975816),(1194,38219138714800128892264596842663231622),(1195,1026944424931451080),(1196,98967590600768),(1197,1693488158186733624),(1198,127008090284242),(1199,111063963394207),(1200,8412728725735952531601),(1201,132506453811412),(1202,9298280542513307254996),(1203,9298280541962477576307),(1204,139104059367485),(1205,1085494518957547718),(1206,132506990485680),(1207,108862054187147),(1208,1094495120471548054),(1209,1139543211641249949),(1210,9003105606939157643476),(1211,1094498968963555482),(1212,1139544861915750605),(1213,136905573990569),(1214,118211594494102),(1215,284753715345052498618726211606),(1216,120410617782426),(1217,1139536065151099033),(1218,15704973376),(1219,15705309297),(1220,1418651476888338446),(1221,1121528813870227632),(1222,15503794342),(1223,1099011915513651410),(1224,1292566082363932698),(1225,1121520016703504534),(1226,139104597278893),(1227,76472823218374094898806817),(1228,127008761045127),(1229,11806479192865420607517),(1230,10551803340134145040406),(1231,127008023134358),(1232,8412683683694915084441),(1233,139103993348301),(1234,616567892894588977933727752392),(1235,9335079445719749492893),(1236,1396214294534086678),(1237,104576695600647841765384221),(1238,16926990841650492131721238),(1239,1544752266454679566),(1240,284753715345052483775252078606),(1241,26599578080272879938953242),(1242,623996742166823858302160109778),(1243,1085494518957400233),(1244,1094504467595583690),(1245,37783211921946417352228890),(1246,111063963263115),(1247,75264524669136513131020501),(1248,1139544311555875029),(1249,1117015867252736089),(1250,10551929453568162258970),(1251,1711502556964552764),(1252,118761685926023),(1253,111063963197575),(1254,118211594502279),(1255,1121529911972389045),(1256,1139544311555596466),(1257,1067478470241108110),(1258,616561847416868611005405929655),(1259,9335174030110903435433),(1260,160948829608150700196339302414),(1261,1121523315976364201),(1262,1121529913046130869),(1263,1094498968695120058),(1264,1121530461929537689),(1265,1089991520709730443),(1266,8560329705972183711912),(1267,11437373169657520209951),(1268,133055538454729),(1269,11585118263981107462186),(1270,1139536065151049873),(1271,1139544312227045589),(1272,1058469622188777682),(1273,9335151509363786260680),(1274,76171292834334579537576138),(1275,1058466873409265803),(1276,1121523314097250473),(1277,1085496717980950733),(1278,1040450275608019079),(1279,16175104205),(1280,19647221536757595215470614),(1281,1666466567536140370),(1282,284744042757759830836367278102),(1283,1139544860908806301),(1284,8855274911783164182555),(1285,8929215044004330766538),(1286,1058472916629209118),(1287,86871888756769),(1288,1121529362753708233),(1289,849303339624973870246088081440),(1290,277331515939597768003812868140),(1291,15703998511),(1292,9335169527061702992077),(1293,1139544862318362829),(1294,132506923581645),(1295,1121521666105204940),(1296,136904701657289),(1297,1040450275608289415),(1298,1121521666105114777),(1299,9298280542513307295960),(1300,623997044361412295409798979800),(1301,15302631641),(1302,76171514204273961842016477),(1303,9187573055923731333339),(1304,9335110972568959090888),(1305,11806479192865622130720),(1306,1094495670428213395),(1307,11806479192865622065184),(1308,9187564043226314375342),(1309,1139547610493149365),(1310,1139539913106481325),(1311,1139539913106366621),(1312,1094503917570711699),(1313,1121523315305275561),(1314,11806925115755694850080),(1315,797232803033186448),(1316,1094498968963309715),(1317,76473745663678469782593736),(1318,1094492921246458006),(1319,1139534415279677597),(1320,1026941125121343642),(1321,76473450448211049077776560),(1322,1139544862318100653),(1323,76473745663681218024734920),(1324,626472924476876542457144828104),(1325,127558852821207),(1326,129207314882773),(1327,1139544861982884057),(1328,711652309847171095),(1329,8707921674062834335944),(1330,8670987639222433071242),(1331,9335174029561080512725),(1332,111063963148427),(1333,75264524628593670587252920),(1334,134705946779861),(1335,7859263322892843270280),(1336,8412701696994047139994),(1337,626472622208501129055070486728),(1338,64383048328715367900954771),(1339,1085489020862537884),(1340,1085496717980688557),(1341,10551929453568162258958),(1342,819750800968704143),(1343,1121529913046376658),(1344,1094503917571063974),(1345,1094495119531794579),(1346,9335137998015148269772),(1347,851282596369686674),(1348,1121528813870399703),(1349,127007150432391),(1350,127008761110663),(1351,127558852468871),(1352,1139547611231699154),(1353,1040450275607920774),(1354,1044962120431968425),(1355,127008022683795),(1356,8707921672960638042284),(1357,9150666051479267909830),(1358,34760233285634986286137366),(1359,139104060244156),(1360,1121523315305160857),(1361,1121530463137489065),(1362,126459139752110),(1363,12618090910408166268950),(1364,1094493471136882835),(1365,1094495120471548105),(1366,9335174031760506552548),(1367,136904500322521),(1368,8966135551550423122054),(1369,116009685147786),(1370,118761685704839),(1371,9335174030111171969228),(1372,1499182),(1373,1094503917571096746),(1374,131953609588783),(1375,8634058120076220022922),(1376,819684821210177553),(1377,128655075188790),(1378,36557907963641888061528085297779343504),(1379,126456051449903),(1380,128655074705455),(1381,1026944424931295389),(1382,5111736738430579021288643240517664),(1383,133605831155925),(1384,9335079442422691332250),(1385,1026919682631098536),(1386,16174727222),(1387,972895730300936330),(1388,12214730806),(1389,1094503917571219669),(1390,9150670557827942441133),(1391,8966144560948835467414),(1392,139102986346675),(1393,111063963394187),(1394,981904030141407378),(1395,15772262570),(1396,12215238710),(1397,19647073926779507122053142),(1398,42041297796418856933272514776873041942),(1399,8265109706363072823434),(1400,98416425255046),(1401,69823878815974173909106862),(1402,8966135548799832473746),(1403,1094498968963571890),(1404,73450582456316567458594962),(1405,8523413684433464967302),(1406,11806208973588706598929),(1407,65289853522526062886723734),(1408,16175071248),(1409,127008761372838),(1410,1026941125120966798),(1411,1013430876934234265),(1412,8523413693779313803398),(1413,129207784661162),(1414,111829918476942290041921591),(1415,129204025663563),(1416,1139547609419391129),(1417,11437499272096421175334),(1418,15369691238),(1419,1026940026482221198),(1420,127008760782983),(1421,1040450275608436886),(1422,963870386017198219),(1423,1121528813870399654),(1424,125359426871453),(1425,554652149554205800031737610266),(1426,139103993176234),(1427,1094503917638443174),(1428,16106651695),(1429,995415378779332754),(1430,1139539913509134509),(1431,1139539913509036205),(1432,1008892084545347611),(1433,15705358560),(1434,65289927304997659861041304),(1435,125359426797713),(1436,284754017687187866718277197846),(1437,1085496717980590253),(1438,1026944424931451025),(1439,1121528814205984944),(1440,16174530590),(1441,75264598429080764441837767),(1442,1425521),(1443,36558191914900458220800452084559372427),(1444,128658296782878),(1445,1116992773749678110),(1446,1117024661197946937),(1447,86446239720617418101612566),(1448,1139547610761887925),(1449,1139541008456212510),(1450,1139544862318485692),(1451,128653464035358),(1452,8412728727934975844506),(1453,8966176092744169758924),(1454,9150404794861318774800),(1455,8855504629451973951669),(1456,1121523315976298665),(1457,9335156008563756302517),(1458,131951998918686),(1459,1058471271455735950),(1460,792356585258722879859044245536),(1461,5050921699085469258634026959601832),(1462,9298240006262598221958),(1463,1058472370631721099),(1464,103371422700298190545682454),(1465,9298239962829606625341),(1466,9335169527061702738093),(1467,124806650757288),(1468,1026919682631073959),(1469,9298249016208954138736),(1470,1094495120471548039),(1471,990912328102273181),(1472,1974336),(1473,1080990369574109323),(1474,9335169527061367193780),(1475,103367622207080622914215958),(1476,75263934283211826116313222),(1477,9298240006267967250602),(1478,15099895855),(1479,1040418382992457758),(1480,11437499272096421175318),(1481,1121521114201645228),(1482,1053941280395296874),(1483,8855419025868774957083),(1484,15705358383),(1485,126453501255696),(1486,75264524642109965081100456),(1487,3039519),(1488,1139547611231748280),(1489,963853886832238615),(1490,96718677800160054364004384),(1491,1080950781652107297),(1492,86445058993852977741291542),(1493,963870386016215063),(1494,1008893188151312417),(1495,810742502202146832),(1496,123157383315624),(1497,37781330205429360616488985),(1498,11437373169657520111647),(1499,129205905252491),(1500,1139544311555645621),(1501,11843201538727830872090),(1502,11806208974138932191257),(1503,711631420401696798),(1504,16107962475),(1505,16108044512),(1506,15436873775),(1507,2398328957001978265617),(1508,8671010164919097483398),(1509,8486213926217247629345),(1510,916113412467674390415538610231),(1511,19647258443764787920977935),(1512,5801348568476083368658189708288032),(1513,19647258443764787921018906),(1514,129207382007955),(1515,67704457850180277836660761),(1516,70126220951324129169359015),(1517,86742825899817444212711450),(1518,1121530463808970936),(1519,1121530462734844057),(1520,9187573052624927580329),(1521,1121528813870317752),(1522,133606770761902),(1523,4929207434422672393055518208409735),(1524,1139544311152943261),(1525,160950038497076826678363373582),(1526,8154420235271450837128),(1527,66498779238544706291048588),(1528,1080962878159519856),(1529,111829881506892948957519927),(1530,9298244509318241558704),(1531,950361788373188787),(1532,15435563055),(1533,1670852505929695246),(1534,9187564043226448322713),(1535,11621863147636018077725),(1536,73450656238788712510881960),(1537,1094503917571096749),(1538,8670987648568281907338),(1539,1026941124986773643),(1540,12765556771658043711519),(1541,76473450479738993235148974),(1542,9298140900131283918875),(1543,708167595791243854139286085654),(1544,129205905006731),(1545,1117024664487215319),(1546,1026944424797200595),(1547,9039994594235728462039),(1548,127008090284182),(1549,8523422702080295075982),(1550,86446239585456102966550550),(1551,8670987639219748421766),(1552,284753715308100463677694885914),(1553,8855148809893817745441),(1554,138554573111420),(1555,8486484144393913065499),(1556,128658297012282),(1557,128658297274458),(1558,8633724803119682150415),(1559,1094495670428688586),(1560,11584825526706189361181),(1561,11585118260681968443421),(1562,981871590654828571),(1563,1080990364205138054),(1564,9298240006267967594643),(1565,16108011679),(1566,1139544310817661106),(1567,1139531116342124698),(1568,15705358510),(1569,15705358519),(1570,126456319918127),(1571,128653061382168),(1572,626472622208528154501192302766),(1573,74962367019223544285446278),(1574,1035908187906162735),(1575,11584848044703789326362),(1576,37222846517226809697148522232261279888),(1577,123155772473377),(1578,133605830647955),(1579,1499200),(1580,71032915325062643820454027),(1581,73148683042790293212610695),(1582,1094500068877852822),(1583,1094498968694874259),(1584,8412728727938801524939),(1585,131957100298294),(1586,702645114417717281),(1587,16108044352),(1588,720663361889681547),(1589,8855121781696299016225),(1590,129207784546506),(1591,131957100052504),(1592,8855491081260635725879),(1593,75264155693711646035943558),(1594,9187523509180333392056),(1595,9335137998015148130492),(1596,55312968343251016309014559),(1597,1121514518809354390),(1598,1008889889078911009),(1599,75264524651112766155096154),(1600,9335151500564874297500),(1601,1135009371148230714),(1602,1302574),(1603,11879669806),(1604,127008962429102),(1605,123155906789409),(1606,73450582442805770187129014),(1608,1139543212648112304),(1609,1008927827197329564),(1610,123155504037921),(1611,131957099724847),(1612,16108044335),(1613,96723215973969593341706272),(1614,1139543212648104124),(1615,1040450275607961738),(1616,66496823744058005491163275),(1617,8966176086696251818199),(1618,10551803340134145040398),(1619,963857191877664907),(1620,9335151504965135564988),(1621,9187564045425672847533),(1622,1139547611231117459),(1623,16108011567),(1624,8855148803294063091727),(1625,1053962172860842122),(1626,215419400557778545337688121373),(1627,284752505349182113926925770781),(1628,284752505349182113926925770778),(1629,12765664862997775466522),(1630,1139547609688113333),(1631,16108044471),(1632,131953878057007),(1633,569518310358178036727345963040),(1634,15436873902),(1635,15436873911),(1636,129207314342035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed424e84db12c1 0x53c2198a0f029a 0xea464544db9916 0x65c1224961941e) (w 0x323e17e86e2848b 0x1392665c5250db5 0x23fa0e8c35f03a2 0x248430484030cba)) (q (w 0x2216442849c86bf 0x2bd2666c06b10bd 0x1e3a667cafb0826 0x2c7a668c69d0472) (w 0x296a669cb7916ee 0x9c4a545378a6e 0x29f65818b0914fa 0x237a66ac7fd0659))) (q (q (w 0x163246fc9071456 0xf1c2af84170516 0xcf458a8cd48517 0x105425f8c8c962b) (w 0x12fc049841c991b 0x96266ac54d0aa2 0x161420a8c8d097e 0x9442b34c8d99aa)) (q (w 0x335e28d87f899ab 0x9b266cc51b0ffd 0x3c440b426d85fe 0x2be13680ae99b7) (w 0x9b661988771949 0x75c12685eb0ca5 0x7b401b805309d6 0x172c33c812b0b32)))) (q (q (q (w 0xdc029836283af 0x4ac163845303da 0xde2e585ff1172 0xe620f6cc9118ed) (w 0x9361b5833f00ea 0xfa0e5c1cb1529 0xc0c39b4363877e 0xbee2a582fa8bd7)) (q (w 0x17aa07bc0f70da1 0x1ae444145eb8a3e 0xfb42a846538852 0x147c355473787f2) (w 0x1f8c3da88c48d57 0x1aec5e4873e8f6b 0x146c28e851f0d7a 0x1afc18386aa918b))) (q (q (w 0x124c24e46ab874e 0x1ad4125803e952b 0x9341de86ad093e 0x1cfc4e48a230362) (w 0x147c46286bd0d76 0x1afc329851b0a3a 0x2bc35586a9074e 0x128c0d846ab8d5e)) (q (w 0x231435e86bb0e7e 0x1aac28d851d0a3e 0x6c632983a70d7e 0x6c2329c3ef05d9) (w 0x6c61d386bf11e2 0xb0a355ca81015d 0x83e1258b13041e 0x1d82462caf7015d))))) (q (q (q (q (w 0x1bd24e4c6bf016a 0x2c40d849b39366 0x2a0623e84629447 0x2ba57bc3bd1325) (w 0x2f6426345538aa6 0x21c643885d297b3 0x2fc0808bfb17e5 0x219e43380ae97f7)) (q (w 0x1fc2511ca231745 0x73c07747a78f4e 0x13a2077c1d109ca 0x1ada0e8c8b90cf2) (w 0x5643c644e9816a 0x7ac3c84ba38d36 0x4d41c5804283d7 0x1a0a021c27504e6))) (q (q (w 0x1aa209ac68702ae 0x4d609a816102b2 0x9d608082e10589 0x6f4125829b0015) (w 0x1a0e1f185a88017 0x1c0a343c8b5015d 0xf4405748b585ca 0x98629d826087a3)) (q (w 0x2ba128c251015d 0x954057425384a6 0x15962b280ae84ab 0x2ba2a7c54f015d) (w 0x1544057454d8a9a 0x128e25180ae8aa3 0x1282427c84f015d 0x14ec12f44a18a76)))) (q (q (q (w 0x15762ae80ae84bf 0x2ba2b1c563015d 0xf2c05743c7878e 0xf3e1e780ae8797) (w 0x2ba1efc53b07bd 0xf5405743d787ae 0x97629d825c87ab 0x2ba2afc55f015d)) (q (w 0x24f4057425784ae 0x249e29d8926927b 0x2592253c53b094d 0x25dc05749658a76) (w 0x273e4e780ae92ef 0x2ba4f7c9ef015d 0x14ec34549b5936a 0x24b629d892c8d17))) (q (q (w 0x2ba395c72b015d 0x208405749c19382 0x1b9637280ae9043 0x2ba383c707015d) (w 0x14ec51448d791ae 0xa3614680ae9453 0x2ba4dcc9b9015d 0x14ec50548939126)) (q (w 0x27a629d89e89417 0x2ba52cca59015d 0x2a0c057497592ea 0x29ce29d8a729507) (w 0x2ba469c53b11a5 0x2b3c05748319062 0x2aa655480ae959f 0x2842555caab015d)))))) (q (q (q (q (q (w 0x2b6c0574a118a76 0x28d651a80ae95b7 0x2ba57ccaf9015d 0x27d4057401f803e) (w 0x138629d84e093eb 0x15c2513c53b144d 0x14ec1c145718a76 0x22ce45980ae8707)) (q (w 0x2ba032c065015d 0x14ec5ba4b7d96fa 0x2dee29d8b7a96eb 0x2ba4efc9df015d) (w 0x14ec5c249d193a2 0x2e865d080ae970b 0x2ba57acaf5015d 0x2b7c0574a4b9496))) (q (q (w 0x2ee65dc80ae95bf 0x2ba0c0c181015d 0xd6c05748ad915a 0x17be2f780ae86b7) (w 0x2ba4eec9dd015d 0xb3c05745678ace 0x20b629d882c859f 0x2ba55dcabb015d)) (q (w 0x6bc0574be197c2 0x2f965f280ae835f 0x2ba601cc03015d 0x14ec60b498f931e) (w 0x30ce62f80ae982f 0x2ba524ca49015d 0x14ec6244c3d987a 0x286629d8a189893)))) (q (q (q (w 0x2ba2bbc53b0aed 0x31740574c4b9896 0x316e29d8c5a98bb 0x2ba4f1c53b13c5) (w 0x30bc0574c5598aa 0x202640480ae985f 0x15d22a4c549015d 0x300405745758a76)) (q (w 0x2dae5b580ae9803 0x2ba548ca91015d 0xc340574a5794ae 0x2c9e59380ae861b) (w 0x2ba31bc637015d 0x14ec3e147298e52 0x234629d88d08f87 0x10f2419c53b1065))) (q (q (w 0x14ec1ee443d8a76 0x2d0e5a180ae87bb 0xf6a53fca7f015d 0x20a405743db8a76) (w 0x317e65680ae9053 0x2ba651cca3015d 0x28bc0574be997d2 0x96612c80ae945f)) (q (w 0x2ba003c007015d 0x237c05745618ac2 0x151e2a380ae91bf 0x28b219bc337015d) (w 0x3354057453b8a76 0x290652080ae945b 0x2ba5adcb5b015d 0x1f8c0574cad999e))))) (q (q (q (q (w 0xa2e14580ae8fc7 0x2ba558cab1015d 0x2934057497192e2 0x2f9e5f380ae949b) (w 0x2ba646cc8d015d 0x1ed405747378e6e 0x1ed65ae8690815f 0x1dea59ecb3d0261)) (q (w 0x2ffc32c4b5d9076 0x182438f8b908cb3 0x168c2888b6297ff 0x1f125b1c19f0b4a) (w 0x229409f4ccf90a2 0xc842188a72914b 0x12145054a73864e 0x282a242c32706d2))) (q (q (w 0x2d6266ac45f07d6 0x1d42083c165020e 0xea43464b5982ae 0x1b343a8875902be) (w 0x337e04b855099bb 0x5343ad88850eb1 0x1d6c590875899c3 0x1a32670cce119ba)) (q (w 0x2d643564ac19582 0x58c5604b5999c2 0x33743ad8b590dd2 0x1d6405e8ce10d5a) (w 0x2f40b882a482c7 0x2f1c31142a58eb6 0x2b063ad8b208d5b 0x2d660568c190ab5)))) (q (q (q (w 0x16417f8b671145 0x4e446a8cdd81e2 0x1d74304880f16b2 0x8e428e873f1936) (w 0x1d8463186e90a3e 0xe9c3a881f702ca 0x1a340b1875b093a 0x2b0656080bd054a)) (q (w 0x1d6c670cb210939 0x1982671c0bd02ca 0x337409c4ce5874e 0x33840b78b59027a) (w 0x338c37481630eb6 0x1ccc6318ce5017a 0x203c1d387610a3e 0x28dc2968594827b))) (q (q (w 0x10ec319452d85c2 0xc5417f82990e9e 0x1d4456082390626 0x3384346888302de) (w 0x1ccc09e8609054a 0x2f41d387610a3e 0x338209ec1630eb6 0x2b040b788850922)) (q (w 0xbfc39942a58eb6 0x241a248c7610a3e 0x18ce0ce851311ae 0x1642399c20109c5) (w 0x2b060ce88d79456 0x161629c85850b21 0x2b042d289950402 0x1ccc5ba4ac18a26))))))) (q (q (q (q (q (q (w 0xc3a399c6331582 0x1cfc48182a3041e 0x16fc16185fb0c26 0xc1c64549038496) (w 0x218c00c4cdd874e 0x2140788a97124a 0xc1c5a0827f15a2 0x1a2c1f7886399ba)) (q (w 0xb640ce88a9132a 0x144c4b682f705e2 0x2b045ba87330402 0x256c4ca468b8c66) (w 0x19c43fc8a530546 0x67434589030fd6 0x14e426682f105b2 0x2b045ba82010a26))) (q (q (w 0x218c39f46718c66 0xcb4291899507de 0x674338878f14a6 0xbdc17882d91432) (w 0x804289873312da 0x19c63198ac116ea 0x19c4345c3a70ee1 0x18cc5608b7505e2)) (q (w 0x241a338c19d0bd2 0xeac6294733833a 0x240e17b8b7490c7 0x256e48183a710c5) (w 0x25b60cd82f11709 0x144c2d085630e65 0x123c1964a1992b6 0x6744f7896294a7)))) (q (q (q (w 0xbdc4318ac18a26 0x169a4adc95b1432 0xeac42546ff8dfe 0x53445b80349433) (w 0xa561db8294806b 0xede3e785231909 0x2b4614a884b147e 0x2b4424b8a250b21)) (q (w 0x218c14a878718fa 0x256c01a895b033a 0x15a43994035833a 0x2e7214ac5130b4e) (w 0x218e0ca8b3f047e 0x67446b82f70529 0x256e1a7896a852b 0x1cca14ac2951205))) (q (q (w 0xa5617b82950a8e 0x2cb417bcb990c45 0x2cec22847338eee 0x129c39985250e7e) (w 0x161452f859088a3 0x149439f823f15ba 0x241a2c2c513033a 0xa8c3f885910e9a)) (q (w 0x24942fe86090cea 0x309c36d878d05be 0xd4289819d0b0a 0x11462288671052a) (w 0x1e122c2c8151489 0x29dc2d240f781ee 0x218c2a584a118ee 0x1dc2399c513033a))))) (q (q (q (q (w 0x15fc2aa859f116e 0x1da4188860d0cda 0x14e4266877f1026 0x240e59887b88fe3) (w 0x291430485fd124a 0x1fc445b827f102a 0x25b45ba82d90402 0x114433882950e66)) (q (w 0x9fc0ce8513006a 0x207640e857e916f 0x333a4b5c66f0f71 0x19741618543042e) (w 0x2da4304871f0bfa 0x30d407b83070e7e 0x305c1d5801912d6 0x234c4ca8555074e))) (q (q (w 0x8043f8824b116e 0x1ccc5ba896d05b2 0x144c0ce827f08a2 0x3de14a80350ce2) (w 0x1642228c2a31039 0x1e1a399c8290982 0x14e426687d508a2 0x20a23f8c0350a26)) (q (w 0x3dc0ce87f111ae 0x16841fc8c928fe3 0x8042d282950ce2 0x1dc23f8c5130fe2) (w 0xedc59142f185e2 0x237c00c88151206 0x154412384e30d0e 0x6741c3849907da)))) (q (q (q (w 0x19c4178820110b2 0x2954289859f052a 0xd407b87f10aaa 0x2954100873304fe) (w 0xd607b87f10aaa 0xd2100c19d12c5 0x80201ac0f71582 0xb642d285a107f2)) (q (w 0xfe46498513006a 0xd416c85a50b42 0xd62898671052a 0xfec07581cd17d9) (w 0x8061d387cc81ef 0x12f43c684d5098d 0x1e2c54e832d093e 0x21d40fb80df0346))) (q (q (w 0x9fc5c882870542 0x28843e640df8496 0x2fcc205849f0976 0x1f2c3dc832d077e) (w 0x18bc32f8b711386 0x13a406f85f90bea 0xc140b140df8a0e 0x125c35b877101be)) (q (w 0x124c3b184950912 0x37c180876281bf 0x33c57740df8926 0x1f2c4f4832c850f) (w 0x1254244849701be 0x251c3c340df8926 0xed434842958d6e 0x1b4435886f102b6)))))) (q (q (q (q (q (w 0x1b62178c0df052a 0xa5459b86b902ba 0xa5424582f118ca 0x57c32440df81be) (w 0x22020aec959175e 0x664178ca530886 0x122c06f814d02ba 0x67c443415d98a6)) (q (w 0x53406f8c5302ba 0x5740ce82f082bb 0x314c24580df029a 0x5741da870482bb) (w 0x2a044cb42f19916 0x31540498ade87f7 0x2df2245caf9118a 0x2f44b84497817a))) (q (q (w 0x13c24b870b0122 0x125e1e88c2f08c6 0x255c3ac44bd8c7e 0x12f424b875b1556) (w 0x12f6137825c892f 0x138e58988ef17e5 0x2f8c30b827719a5 0x1e5a11fc241047e)) (q (w 0x15ea13bc6e31286 0x2262274c6130cee 0x1bfc3f4457b88fa 0xc9416c82e105be) (w 0x1f62192c4b5096e 0x147c28e873f10ca 0x1f8231fc4b30962 0x18fe31f8649874e)))) (q (q (q (w 0x25d2338c51d0c91 0xc9408088b10496 0x12dc25881df0eea 0x2fc3dd84b50656) (w 0x6640cf819d0e2e 0x1f7428d864883bf 0x6644ac8a5b03be 0x18fc3ad819d033e)) (q (w 0x12c425984c70346 0x18fc33887d91912 0x67e2198724833b 0x19c43ec830713c9) (w 0x66431f84b10966 0x1f720ccc19d0dee 0x12c43f0851b051e 0x6642bd83a70652))) (q (q (w 0x6764f681998f96 0x77e42580670e39 0xc9620388a10b05 0x1cfc01ec51f0079) (w 0x220a194c6f50606 0x664483432b8332 0x13dc5498c4c8963 0x2ad404a839900ce)) (q (w 0x66455244b3881e 0x12de55d865a896b 0x103c55a881b096a 0x66448384b30606) (w 0x1d0c62c865a896b 0xc0c03c84b5125a 0x12cc2078ab5120e 0x245c64744b58332))))) (q (q (q (q (w 0x4bc471878710d6 0x1ffa27bc1790776 0x235414c82ad0e92 0x13dc0d883a70f22) (w 0x1cfc06680ad0a3e 0x12cc2078ab5012a 0xc9c19180590652 0x12d41f683ef07e2)) (q (w 0x336020804715c6 0x13de0a6812f141d 0x8bc1d3822d0f0d 0x10439f84f7019a) (w 0xfc42598ae3008e 0x1e2066c4b507da 0x2ad4066822d8606 0x3361cc84b3081e))) (q (q (w 0x303c259c1010e25 0x190a25ac6950d1e 0x15ee2928b9906de 0x18fe32d83a711c5) (w 0x1fac34e4649841a 0x2a4c1b786488ce3 0x103c55a80cd0af6 0x12cc40c40cd812a)) (q (w 0x3360668ab88967 0x15ee3c284b30ed1 0x364010890d1885 0x1cf2324c0cd012a) (w 0x3240c481851616 0x229a324c0950c92 0x1d0c3bb87bd122e 0xc0c39f85251732)))) (q (q (q (w 0xfbc5958c5705fa 0x334324809507b2 0x1ae61b983988c93 0xf641ef83270d56) (w 0x26341e5832c8db3 0x132c48687fd0942 0x1b64371c1990042 0x192426581890042)) (q (w 0x192655980cd012a 0x1b663b183a90269 0x32438e83a9001d 0x315c32481590db2) (w 0x2212064c329012a 0xe62324c19908fe 0xdb44b0864903be 0x4ba36cc14d0006))) (q (q (w 0x77c425805512de 0x1564b0814d0006 0x106023804109ed 0x4be022804f025d) (w 0x1541d480410731 0xfc40a68961025e 0x15636c8b2b07b2 0x13de3dc84b30ee1)) (q (w 0x313a36cc16f025d 0x1efc3b786d503aa 0x17fc45c84550f0a 0x7565a780f50ba6) (w 0xb6425a88c70af5 0x754097813302da 0x11402783030e7e 0xef4056836106de)))))))) (q (q (q (q (q (q (q (w 0x2cac1948ca700aa 0x32417e83d907e2 0x1de2022c095019a 0x2d1c1cc41d58fd6) (w 0x1fac3c788c705b2 0x2b8c3388ae30e7e 0x14943e944b594d2 0x206c5a38abb05b2)) (q (w 0xc53484b50732 0x1f4a25acae30e7e 0x2aec292878d119e 0xc1cc80671036) (w 0x1b722bdcae30e7e 0x1fac3c7877917b6 0x2d3c07a857b0ce3 0x114571873f096a))) (q (q (w 0xf641ef83f105fa 0x329c02a80ad1656 0x25419480cd0192 0xdb4571863e808b) (w 0x2f9202ac0c9008a 0x12c02383a307b6 0x2b8c02a890d0d06 0x324022836d05fa)) (q (w 0x1160cc8095019a 0x2c142058059135d 0x8ec1b6832f077a 0x301a025c19908b2) (w 0x6640258961069e 0x42c4b0882a8097 0xef4025846501e2 0x12e11d836d065e)))) (q (q (q (w 0x15639f87eb1859 0xca405682fd0095 0x3282025c0450826 0xbf45a740c982da) (w 0x33609c80f10192 0x238a22cc2fd0475 0x13455d84b58606 0x5344b0812f0192)) (q (w 0x102c31885d9019a 0xcbc1de84590752 0xd141ef83f11656 0x2ae2066c3d90646) (w 0x146c34e4459981e 0x15ec0ac89848af7 0x2e9c097888713ea 0x15ee0cc814d12c2))) (q (q (w 0x8ec2bd889b08b1 0x2cac1de83a705fa 0xf641f8832707be 0x1cfc44d8c0e88b3) (w 0xcbc1de83030476 0x24cc189457b9096 0x116417e857a8c7f 0xf641918345019a)) (q (w 0xcbc19480ad0096 0x104c04a802901b2 0xf7c600404b808a 0x64c0c88413031e) (w 0x25402280290096 0x1fac32a40cd8332 0x362194cb6701b3 0x62417e8303180a))))) (q (q (q (q (w 0x114014804b019a 0xe9c3694045812a 0x3740108029121a 0x9c3718045012a) (w 0x11404a80dd0052 0x33613b8c828097 0x24343e7804b0a41 0x37402580210052)) (q (w 0x9c3718045012a 0x11404a80dd0052 0x35606a87c08097 0x12740a680d98966) (w 0x6bc3a182ff107e 0xdcc3558361077a 0x2b45728b2b0732 0xc1ec83270042))) (q (q (w 0xa402583df004e 0xeec022809501ba 0x12c1ec83270646 0xd8427b4277812a) (w 0x2b417f83991096 0xef466280210052 0x9c3558277074e 0x374014804b07be)) (q (w 0x1ae21ddc045012a 0x116601080290006 0xe9c22c83bb0de9 0xc9c02280dd04ee) (w 0x9de04a804b07b2 0xdcc01386ab1045 0xe6400183d9064e 0xea41d580210052)))) (q (q (q (w 0x37402583df04ee 0x20d2025c045012a 0x9de0cc804b078e 0x6140c4839309f9) (w 0x12c40388be48727 0xeee1e38393121e 0x11665e484a315f5 0x12c06580950775)) (q (w 0xdbc4838c368777 0x32c22c83bb0732 0x104c2078045012a 0xeee0cc804b078e) (w 0x241c01386ab0e85 0xeec06b83c70826 0x6640258095008a 0x6bc06c883e88b3))) (q (q (w 0x241c1b0845905fe 0x9c01086ab0732 0x9dc1dd80d7175a 0x2541de80ad078e) (w 0x6640258413008a 0x1bac150892081b3 0x1bb437487030d52 0xef405682ff09ee)) (q (w 0xf7448b8361175a 0x8ac4ec4277812a 0x1a5c35b878700be 0x9dc39f86f50eb2) (w 0x2eb4010839911d2 0x25402280ad01ae 0x104c06c892d07da 0x205213bc04b081e)))))) (q (q (q (q (q (w 0x23540cc829914d6 0x1a5c02f87870456 0x1cfc5db871c8457 0x23a449683270456) (w 0x32c42586f5125a 0x25402280ad04ee 0x12c207841301b2 0x254065871c81b3)) (q (w 0x23c427b422b8096 0xef437a80ad0fa2 0xe641b080d90756 0x11411580d70042) (w 0x9de0258413012a 0x304413b822b0ec5 0x366025841301b2 0x13f2115cbb70b0d))) (q (q (w 0x241c11581850312 0xf14486836b0042 0x12c209809501b2 0x2c0c36940d98332) (w 0xf44250822b9566 0x12c1e2890701b2 0x2b8c32d42778332 0xf14209890704ee)) (q (w 0x9de0cc80d90096 0x128413b836d0455 0x241c02583d101b2 0x8ae0cc804b078a) (w 0x2c5213bc0d91691 0x12e45598c9f131a 0x241c46643bb881e 0x66402580d9078e)))) (q (q (q (w 0x2d2c490870288b3 0x1bac2cf884b0dda 0x2a241d5853305fe 0x13140138b09119a) (w 0xf7425083ed1606 0x1ba413b8459125a 0x103c0228095015a 0x8ac06c804b0826)) (q (w 0x1e14151892084ef 0x222a22cc4b30f8a 0x11643bf88130aae 0x1f1c259878088b3) (w 0x1d5c259874e8af7 0x167c425857b08b2 0x14cc57182ff06c2 0x13145848a89099a))) (q (q (w 0x30aa22cc3ab0942 0x212c2bdcc290966 0x6e417f8ae306c2 0x2b5c0d183ab08b2) (w 0xbfc58481b888b3 0x322c27b41b9804e 0xd8402780c90372 0x116447480670732)) (q (w 0x2b456b802701ae 0xf7413b8045077a 0xfc406c84a1012a 0x103c209892d07da) (w 0x322a027c22b0096 0xd842bd814d025e 0xef40568c4115c6 0x24b41f683f104ee))))) (q (q (q (q (w 0x2c0c115840f0826 0x364250804b009e 0xdcc4e5873c8193 0x24b419380950192) (w 0x2c0c115840f0826 0x364250804b009e 0x12840278b0305ee 0x196a027c0d90096)) (q (w 0x12c406c80c985fe 0x6e6027804b078e 0xd843d584b31099 0xf1c25883bd15c6) (w 0x8ac05681b90cb6 0xf1c258827701b2 0x6e60258413009e 0x212c13bc1991069))) (q (q (w 0x12c02783c70372 0x1cf40108cb28373 0xeec11580d90826 0x12c0dc804f078e) (w 0x327c39e404f812a 0x12c20780950042 0x36460a8cb281b3 0x664027804b0826)) (q (w 0x6e60cc8c1481b3 0x36404a80210725 0x2545498c368457 0x12c02783a7081e) (w 0x20944478bbc85ef 0xb6441f88411722 0x2e2c64085a3054a 0x6c411281f7048a)))) (q (q (q (w 0x6644d284a705fe 0x92c4578b908727 0xa9409982d9107e 0x15c24e817503ee) (w 0x26941c981d303b2 0xe844a983a70752 0x220c1e383ef07e2 0x1b9a02bc19905fe)) (q (w 0x9140e582b90b1a 0x132458184f1044a 0x243417f812300ae 0xe9c1d487fd0732) (w 0x15e0cc888307de 0x1a7c091cbc70f21 0xa64099c51f0dfa 0x4ca152c3a70752))) (q (q (w 0x16341d383a903ee 0x32c02b873f054a 0x8ac44183ef05ee 0x2540568ab301b2) (w 0x12c209840f008a 0x48a02bc199009e 0x2d9428f869f169a 0x2b439f83a9074e)) (q (w 0x127206cc04f008a 0xf1c1f687c301ca 0x103c06c8883078a 0xc06b804f0096) (w 0x66404a804500ae 0x283c36c839881b3 0xbfc2bd40418082 0x3942eb8c13119a))))))) (q (q (q (q (q (q (w 0xfbc2508041093a 0xe9c4a983c707e2 0xd841d083a91106 0x3645db8ae30372) (w 0x13c02b800301ae 0x114025840f0826 0x66404a83bd015a 0x1041f581428083)) (q (w 0x1160cc888307da 0x102025c3ab1929 0x13fc5c2404f860a 0x49c1bf824f0fae) (w 0xb402982df1336 0x17c42e1861b0142 0x176c2db827d0b8e 0xfa41238087031a))) (q (q (w 0x7c4135834d013e 0x38414181c105b2 0x17ec64d871501c6 0x227c2aa86130b92) (w 0x101c34483250c62 0x2b441e82bd0faa 0x1f243ce871b077a 0x1d6435b87870542)) (q (w 0x25420080db0022 0xb622b8b2a8023 0xfac1b584b11785 0x114200809515ca) (w 0xfbc30b852080a7 0x1f3c28d87d10962 0x331202bc04506d6 0xdcc3558087860e)))) (q (q (q (w 0x15c1ef83d9064e 0x9c014801100a6 0x25420080db163a 0x11402783610082) (w 0x14e1838afa8023 0x12c41e384a11666 0xdbc3e7851b0fa2 0x640698413050e)) (q (w 0x13c02280410022 0x63c0c98c008023 0xdac1b783df0322 0x4406380c5012a) (w 0xeda008c1990082 0x4402bc041008a 0x51c0a48b048023 0x2c1204fc1990082))) (q (q (w 0x2e52050c1990022 0x6244a780d98fd6 0x1bc0c8818f0326 0x254050802100ee) (w 0x2bea050c0110082 0x36e02783990042 0x1040a280110731 0x16a406c40e18142)) (q (w 0x6240c8818f0326 0x4540708029060e 0x10404a80a1022e 0x14cc5af40a18332) (w 0x96c543819713ca 0x6140f0870703c6 0xc8c55d84a31372 0xc8c1a2805701b3))))) (q (q (q (q (w 0xa459583df07b2 0x4402780950826 0x1bc0c440578142 0x25406d83990042) (w 0x104008805712be 0x1cfc04a8c4c8043 0x104008805712be 0x15c4de40218042)) (q (w 0x82050c0410022 0x4402080a112a2 0xc1c3db401180ae 0xf7c2b340218082) (w 0x51c0a483290312 0x13c01086431612 0x6245788041060e 0xdca010c199012a))) (q (q (w 0x1b8c26583df0946 0xe640698ab3012a 0x8403980290ffa 0xeac61d40298082) (w 0x440628045192a 0x8601080290082 0x20d44a983f1025d 0xe6464a8295074a)) (q (w 0x13c0228b1d0826 0x840378011029a 0x196a014c1990082 0x4bc1838c530756) (w 0x1bc0a6839906de 0x286183865a80af 0xd141c880d9076d 0x2cac19183f100ae)))) (q (q (q (w 0x11404a83df07b2 0xa406380210006 0x4602780110082 0x84008836d013d) (w 0x104421688488023 0x66419640218332 0x1060cc88868053 0x2222022c1991101)) (q (w 0x66421b40578332 0x27e0cc8860812b 0x210a062c1991151 0x6644a440db8332) (w 0x38e0cc896281c3 0x2692072c1991091 0x6644a641178332 0x49e0cc89b48247))) (q (q (w 0x28a2097c19913e5 0x66450f41338332 0x5160cc83c08287 0x28aa0a3c1991509) (w 0x66452c41498332 0x63e0cc8482831b 0x28920dcc1991559 0x66441841c18332)) (q (w 0x8ae0cc8aae83e3 0x1cd2127c1991341 0x664230426b8332 0xa0e0cc894a84fb) (w 0x2942143c19910bd 0x66458242a58332 0xc960cc866885ef 0x2c5a194c1991239)))))) (q (q (q (q (q (w 0x66459b432d8332 0xdce0cc887c869b 0x292a1bfc1991289 0x66456f43938332) (w 0xd6e0cc835a8777 0x2c821e0c1990d25 0x66409843dd8332 0xf7e0cc848c8263)) (q (w 0x2b4a1f4c19914c5 0x6645fe44018332 0x10460cc8c1a881f 0x3172209c19914e1) (w 0x66449c44378332 0x11660cc8c6088af 0x255a230c1991011 0x66456544838332))) (q (q (w 0x13c60cc85cc891b 0x31ca27bc1991951 0x66460045218332 0x161e0cc89a68af7) (w 0xeca2e1c19916d5 0x6644c143b38332 0x7ee0cc81fa8b8f 0x15ca2e6c1990bd1)) (q (w 0x66455b45738332 0x176e0cc8a308baf 0x2de22f0c1990bc1 0x66439445e98332) (w 0x162e0cc858a8be3 0x20ca30dc19915e5 0x6643c946438332 0x10f60cc843c8cab)))) (q (q (q (w 0x31d2334c19913a5 0x6644ff46838332 0x1a4e0cc8a2e8d13 0x1a35cc19916cd) (w 0x66446f40078332 0x14ee0cc853a8db3 0x29f2371c19916b5 0x6640f646f18332)) (q (w 0x1bde0cc8cd283db 0x221237fc1991999 0x6642d447058332 0x1c2e0cc8be68b53) (w 0x2ba389c1991015 0x66459e40af8332 0x1c960cc8a728e2f 0x21fa083c199020d))) (q (q (w 0x66467047298332 0x122e0cc848a8e67 0x8fa217c199085d 0x20444ce41998332) (w 0x54c05f8a00847f 0x1f440a4859082a7 0x6063e781810a36 0xd443f589f90571)) (q (w 0x2b12223c7cf088e 0xfdc18683ab02f2 0x286c52b8bb10382 0xedc3e881490a96) (w 0x15742c487cf0a36 0xb042ae8589088e 0x133c5e0430d84e6 0x6060c087cf061a))))) (q (q (q (q (w 0x12942a68bf70a9d 0x6062ae82c10302 0x1cfc3f58525177d 0x1e6405f83168583) (w 0x25740088c18861b 0xe741dbc143062f 0x164618386ee888f 0x1e7239ac39d0129)) (q (w 0xbfc3b5473d874e 0x89c16c81ec8e93 0xa8c18a87150eb7 0x9ac05d84508ed7) (w 0x7b464884cd05b2 0x246a05dc5050a72 0x1b8a18ec31b063a 0x12c2228c4a3143a))) (q (q (w 0xc64604453994ba 0xfb425843198636 0x14e418b431b88ca 0x1dd61c88aba8a73) (w 0x1dde18b839d028d 0x163218cc3190b21 0x6b4355478b8abe 0x1e6621883168f27)) (q (w 0x128c18b8acf0c35 0x1e8c28f87388c37 0x1d414147398e7a 0x1e8c28e879e8f6f) (w 0x22ec186479f8e7a 0x24c3cd899f0632 0x22e418c47bb925e 0xf5c186879b0c56)))) (q (q (q (w 0x154a18cc73907aa 0xc1c37783190f76 0xf8c4cc86071482 0x1e7c39c831d0946) (w 0x1e8c28d87a10cc6 0xc6639c87490e7a 0x18bc39c830d0b21 0xe6c070430d8632)) (q (w 0xc3418b879d0633 0x1144146430d8f3e 0xc7616f8c30851b 0x13c09c80f1125d) (w 0x52418b404f815a 0xc5c21480e488a3 0xc0c39c40e5867a 0x1b9a186c30d0ea6))) (q (q (w 0x1a1c284832b0abe 0x2bd413882d1064a 0x20840e3854d0aa6 0x1aac0d984a3000a) (w 0x15241d381f084e3 0x10a625183230e0e 0xcdc01483ad03e1 0x14138842907b2)) (q (w 0x9c635581b30006 0x15842af83810051 0x128c138801f09aa 0x1aac0d98821038e) (w 0xe141ab802884e3 0x1aac17f821f13be 0x9c42518afb1042 0xd5e1e78a7e866f))))))))) (q (q (q (q (q (q (q (q (w 0x60c19583a70dce 0x10a41ec43ad838e 0xbfc1d6800915ea 0x128c57d88210d56) (w 0x154a19bc33704e2 0x10a635584a30522 0x1aac25182910e0d 0x7741ec4291866e)) (q (w 0xe1437184290522 0x2419b86ab0946 0x139419089f483bb 0x27742f787070956) (w 0x1444dc894f04a2 0x20840e384a303ba 0xeb20eec3370d56 0x1aac13888210946))) (q (q (w 0xd3c01441dd83ba 0x9c63ba81dc84a3 0x182416183130ed1 0xa462e9880f0bfe) (w 0x2e34148851f03d5 0x784182816f02d6 0xb640c280d905f2 0x2b844c785a3079e)) (q (w 0x15c29f814d0ac6 0xcd419e80450052 0x74c12382d10682 0x141413881ff09de) (w 0x3660ee850b0dc6 0x142c06c870704a1 0xcaa06cc1dd0946 0x26e206cc0d913de)))) (q (q (q (w 0x27d20b5c1dd0722 0x13bc06c8327074e 0xa20eec27102d6 0x7740b581e18712) (w 0xc8407189f483ff 0x9c40b584ef01b2 0x24c206cc1ff03ba 0x14043cb416b89aa)) (q (w 0x23cc2fe87910f1e 0xdac63641dd858a 0x188408e41ff851e 0xf544be411d88ca) (w 0xa0e039828284e3 0x29d2147c36b1279 0x264409c42918792 0xcde5f0873e85a3))) (q (q (w 0x1ac434881550dd9 0x157c2254135826a 0xeb608082d0869f 0x192214ccd90ff1) (w 0x2174070444b8946 0xafa255c3d11946 0x23dc2a7416182c2 0xa43718b1a857f)) (q (w 0x2c6456d841089df 0x26e2208c4a313fa 0x2704277850b0702 0x2ac409345018946) (w 0x14fe251800907aa 0x1d843ff8ba50ef5 0x105a2a4c8010f22 0x1b8c277854d878e))))) (q (q (q (q (w 0x1441c489b889df 0xe14208853f030a 0xa1a028c4a309de 0x24d229fc4a3121e) (w 0x95410f81b5032a 0x30cc6468553164e 0x14fc0c283d504b2 0x13bc1c2841100a2)) (q (w 0xa1a028c5010946 0x2ed41428019015a 0x85418a86090e3e 0x1f420dac0590436) (w 0x6460c821f8866 0x2b405880bf0d7e 0x1d840da85f70ec2 0x20020daccaf169a))) (q (q (w 0xd0c355425986b6 0x24fa013c411004e 0xcf454d435b91d6 0xc5c21c8c128823) (w 0x24545b985d089df 0x193a280c8010dfa 0x4ac133837d86fa 0x2dcc39385010a7f)) (q (w 0x6f42e986790b96 0x1ecc36f88011336 0x1bf409d880f0c12 0x18243d9850103ea) (w 0x7d637e813b101e 0xec0fc85b30ca1 0x1664044801506ee 0x4e431484530256)))) (q (q (q (w 0x203c43985cb0cf2 0xc3423986090c16 0x114c04485308077 0x14fa044c4730c52) (w 0x18ec43985cf0cee 0x24a2044c4730112 0x4a4229808306f2 0x19dc2e788730256)) (q (w 0x11cc04485990cfe 0x99c1be85988107 0x174c2e586790256 0x18c03080830272) (w 0x6f417f873f0452 0x7d401d899b0f66 0x1c9c4008b7308e6 0x1f0436f86fd09ce))) (q (q (w 0x1f440ce869e80c3 0x1b7c37e8c2302a2 0x20e1e986d280c7 0x2263c88b5d0b39) (w 0x31ec5a641298dfa 0x18244e281bf0f62 0xc7430185fd0b7a 0x4a435f8791122a)) (q (w 0x1bf404c809101e2 0x92c08486df0222 0x4ae3b081190ef6 0x32920dec9c50f61) (w 0x1bf40788211179e 0x4645ae86df0ef6 0x4240888791122a 0x1644c441bf8e7e)))))) (q (q (q (q (q (w 0x13cc0e986690592 0x20bc031848109fa 0x3c43698c3906d6 0x44437e81090132) (w 0x1d8408c877b0496 0x174a031c4a706ba 0x2fc4e282d103ae 0x1a7c13882e50f62)) (q (w 0x11f41d484831002 0x1dec37e809101e2 0xd743b086df0232 0x20bc23487ed0a4a) (w 0x18c4b086d30132 0x18e3e881110212 0x1ffc3c88b5d0e29 0x1d84084811918be))) (q (q (w 0xb941f041d78606 0x19e430481d71002 0x27142e9880f0bfe 0xc0c3d885550ec2) (w 0x1fd432d80830aa2 0x25c04880f11482 0x1dec08886fd0132 0x18c08486df0232)) (q (w 0x6fc181812a80c7 0x24543c8406380c6 0x44408480630123 0x2aa421787d080c7) (w 0x24c2a883f90052 0x18c23189810776 0x24bc050409787ae 0x154204cc3d700c6)))) (q (q (q (w 0x174c1238679138e 0xb9405f899d1006 0x44623f87d08143 0x1b7c04880a11001) (w 0x1dec234847f1502 0x18c23187d10dfa 0x25e04b87b107ae 0x25a095cc3f16b9)) (q (w 0x2f9204bc7610132 0x25c52480998606 0x154c17f8be4812f 0xf5c04b8005109e) (w 0x2d342c040978012 0x1b7c0488802837f 0x24578808283af 0x26c031892f000a))) (q (q (w 0x7e64978cbe8107 0x1dec08881d70df9 0x1d8437e80bf08c6 0xbba088c7b103f2) (w 0xfec5048791169a 0x200461f85150256 0xc1c37e80bf0222 0x12f412e8c970e7e)) (q (w 0x24bc12381f90ec2 0x1ec404b809b00c6 0xcac3e840838106 0x196c497809b879a) (w 0xbfc3bd411180c6 0x75e18381108257 0x2d34510818f0bc5 0x16e40fccb910da6))))) (q (q (q (q (w 0x26c49784a10c02 0x25c3bd827f00c6 0x17d40fc4229815a 0x18c04d892f0942) (w 0x2b404b877b04fe 0x13ac365859883f3 0x30fc400879105c2 0x19e43bd892f0fea)) (q (w 0x92c11482c303f2 0x20043c882e1012e 0x1dec031809b187e 0x2c40ab892083f3) (w 0x28c35f82298542 0x25c3c881f9013a 0x20c0eb86fd0ef6 0x18c04d8c3f1002))) (q (q (w 0x27650481288107 0x180c27785bd0379 0x1afc3c8831d0da6 0x1b7c0488a09013a) (w 0x92c0eb86fd0106 0x18c04d892f0942 0x444227877b012e 0x26c497865b05fe)) (q (w 0x2ffc33a406380c6 0x25e0b487d08107 0x1d0a04dc3010ef5 0x123204ec65b01b2) (w 0x44638287330886 0x1fb4251839715f5 0x24002865b0a4a 0xe5c02941298e7e)))) (q (q (q (w 0x25c24f814b00a7 0x1d0c180877b17e6 0x2400285230fea 0x1d8406080630f82) (w 0x6f632e873f0f62 0x1ae0b3806b0295 0x2bf436f81110fa1 0x1dec09481bd0c12)) (q (w 0x24cc34f83010296 0x25c060879100d6 0x30643a1406b860e 0x1ac183821f0182) (w 0x171c3e8406b860a 0x18c3e084731002 0x25e03581030dbe 0x290412583bf0cb1))) (q (q (w 0x18c3e087430cb6 0x2a5c3a140c18ef6 0x10440080c10f62 0x140878169060e) (w 0x1d8403581030dbe 0x1ae3e88097060a 0x1f4204bc0cf00a1 0x3063a1865b01b2)) (q (w 0x582087c063060e 0x4a630987910542 0x1ccc20f8aa70c62 0x1d8403187c10d7e) (w 0x1cfc03583051392 0x43c34f8165060e 0x1f441d487b10fa2 0x59e1d487d082c3))))))) (q (q (q (q (q (q (w 0x56c3c882a10105 0x272404d87610d3e 0x1ec403586bf060a 0x43c0b081670dbe) (w 0x2c241de87468137 0x1a7a0b0c743133e 0x58437f86650252 0x92c183873f0e86)) (q (w 0xc143b083010ef6 0x14087809b019e 0x105a035c06b0d7e 0x1ec406183d50866) (w 0x1c544088a7a8137 0xb842c388008187 0x1dec47a859d05b2 0x36406440cf8d7e))) (q (q (w 0x33c3c840c985aa 0x1ac37e80630192 0xfd42a840c98222 0x1d8412b832b079e) (w 0x2ae2064c7330192 0x1bf417080cf902e 0x124c414410f80d6 0x1dec47a810f1002)) (q (w 0xabc15882fd17e2 0x53403586fd00c6 0x3240b8869f0f22 0x23d416c859c821f) (w 0x124c2ae8a070b46 0x4a63c8816f0d7e 0x5863bd88f51765 0x1cfc094880105fe)))) (q (q (q (w 0x43c3b08a23178e 0x1afc03586fd00c6 0x5c434f879102de 0x1842087c2990192) (w 0xc0c39f893300be 0xaf417e88f50253 0x1bf40318299021e 0x1e440b7814d00d6)) (q (w 0x43e06481710d3e 0x1afc3ff82ad0251 0x1ac37e88f50d3e 0xb8412c412980c6) (w 0x23d409480cf05b2 0x1ac37e80630ef6 0x1a7c3c8816f029a 0xbf408780c902e2))) (q (q (w 0x1afc15086ac821f 0x288c0b8869f0f22 0x3240b7810f0ec2 0xcaa094c06b0dfa) (w 0x200416c81698a8e 0x4a447a81610b3a 0x1afc3c8810f0ec2 0x1bf403180c902de)) (q (w 0x5bc08840c980d6 0x1f0463c877a821f 0x18c03581118dfa 0x1842094c2fd0f22) (w 0x1bf439f89331962 0xc0c03c80e4837b 0xd74004806b000a 0x101c210847683af))))) (q (q (q (q (w 0x18d4259862d06ea 0xefc0f580b30baa 0x1dec37e87c10fbe 0x75a0f5c30d0d7e) (w 0x18c0f587b10752 0xbf4064812500d6 0x5bc02041258252 0x4960948801024a)) (q (w 0x55c35f83df174d 0x1e4403586fd024a 0x4a632f8b0c824b 0x19ac0208b7b037d) (w 0x1ffc1df84fb113e 0x107c21984450f62 0x1ac37e80630f82 0x5bc06481250ec2))) (q (q (w 0x1cca0dfc16f0e66 0x29c10341d78632 0x16ec1cd832b01e2 0x107c55386310bb2) (w 0x75c3d883dd093a 0x18c3e080090d3e 0x6fc51186bf0192 0x4943b0806b0dfa)) (q (w 0x23d450240a78752 0x1ab434f41d78ef6 0x1e4415081d702e2 0x288c053814d0d7e) (w 0x3240928761037e 0x29e031806b0dfa 0x184c2ec85c90025 0x2a9c4d8863100b6)))) (q (q (q (w 0x12ec2934013861a 0x2fec09540c989da 0x16403c820d0192 0xd2418f83a90732) (w 0x11b42388361065e 0x230465d8aa70816 0x1f7c0048005077e 0x174c45c86df0f82)) (q (w 0x2e5c09c85d50c5a 0x1ac37e8063014e 0x20ec49240c9861a 0x29c5cb82ff0ef6) (w 0x17fc031806b0dfa 0x29c5cb81390ba6 0x49603586fd00c6 0x39407083af00f1))) (q (q (w 0x1ec40928743062e 0x1ac00480050192 0x32603580a70122 0xbfc12e811f0521) (w 0xf2405283ff0ade 0x1d0c08984330656 0x2a4c056827f00c6 0x1ec40048a230866)) (q (w 0x1bf400280c9017e 0x1ffa052c0a700d6 0x92c175865915ee 0x1f04400812b08e6) (w 0x29405f87b1015a 0x18c05386df0e86 0x2451184331526 0x1bf406480bf0f62)))))) (q (q (q (q (q (w 0x442052c00500d6 0x1ac3c88801122a 0x2943b082fd00c6 0x2d7406740c9814e) (w 0x1d843c88915019f 0x18c0538b97014a 0x2cc35f819d0d3e 0xbf4064806b0dfa)) (q (w 0xe62088c0a50ec2 0xd8419783a9045a 0x22e43168cbb0816 0x44409c85d30baa) (w 0x1f040048005077e 0x245403186fd172e 0x29c05287610f22 0x1044369411180d6))) (q (q (w 0x10c407087250942 0x47e08887b10192 0x24068848f08ad 0x2943b081110f62) (w 0x23741a640c98192 0x1ec40528761023e 0x32424e40d18222 0x29c035811f02ea)) (q (w 0x140c19540c981a2 0x32608887b10192 0x29c5cb82fd019d 0x1e44031806b0dfa) (w 0x18243d785b0819f 0xbbc407826505d2 0x2fc3648153135a 0x33c068c761169a)))) (q (q (q (w 0x1f7c39380810fc6 0x29c5cb86df0f82 0x324031806b0dfa 0x4463c8849d029a) (w 0xa645a6878b0655 0x5343b080bf05de 0x1cfc1818791093a 0x1e440888b73102e)) (q (w 0x4c424e869f029a 0x1bf40538b970136 0x446064806300d6 0x5443ef872701a1) (w 0x1a7c0a880cf0f22 0x10cc22287b10262 0x1b7c3e080810222 0x1ac37e80a7172e))) (q (q (w 0x2d32040c0c900c6 0x744305899b0606 0x2dcc40086df0fea 0xec2a440cf8f22) (w 0x139c181806103ea 0x1c9c4008b73019e 0x1bf45cb86df0f82 0x27439489610f22)) (q (w 0x324040806308d2 0xbba01dc0a700d6 0x1d8414c8061817e 0xcaa067c17f0b1a) (w 0x2e5c5b980cf0abe 0xbfc5ae40d18292 0x157414c80cf037a 0xec068819d115a))))) (q (q (q (q (w 0x1e444b08149172e 0x29c06480810136 0xee031806b0dfa 0xc0c3b082ff0111) (w 0xec35f8b97013a 0x29c06480630dfa 0x2d34030403b80d6 0x1f42030c7910ec2)) (q (w 0xc342d940818076 0x26e18685c08113 0x16b2053c30d063d 0xc342da40cf861a) (w 0x4461868a1481a3 0x208fc30d04c5 0x2f942794001861a 0x1c432341258cb6))) (q (q (w 0x3d609b80f48257 0x322a021c19b0085 0x55400941519222 0x73c13082968027) (w 0x2a3c0aac6e7032e 0x23418187430366 0x5fe3e082fd00c6 0x42c48a8b5d17a5)) (q (w 0xf6c39f86fd01e2 0x1dec3c88303060a 0x5fc323836d05fa 0x1a7a0bfc7c100c6) (w 0x1bf45ae881704ee 0xc0c39f80f10f22 0x25841e582fd0a3e 0xc0c39f83050216)))) (q (q (q (w 0x32920dfc3cb0962 0x3cc5f541cf8422 0x2fe41608ccb188a 0x12c20e8c73f12c2) (w 0x7ae1b684670796 0xbda0fac5eb0f21 0x27d43a141f986da 0x12240fc80710cb6)) (q (w 0xc841b6846503d6 0x1c425b81d0840f 0x7e417e80590092 0xc141b681eb040e) (w 0xc0c1c6812483a3 0xf2c0f581d10052 0x7461b6846508ce 0x744023836d1019))) (q (q (w 0x241c3808483d7 0x42c17e81bf060a 0xa4c1bf420783a2 0x1b9439b84a516de) (w 0x7ac02382070052 0x6fc004810b010a 0x81e18282fd03a2 0xe1c01480990dc9)) (q (w 0x24085808503d6 0x7440df830505fa 0x1a7440b878e810b 0xeac29180998df6) (w 0x2aec181873f010a 0x7ac19480cd040e 0x13408581bf12c2 0xbf418281d101e2)))))))) (q (q (q (q (q (q (w 0xc0c0ea408586da 0x22c1d387ce837f 0x12c41f5827c83a3 0x283a0eac33d062e) (w 0x1bd20f5c84b0d32 0x81e3c38697102e 0x33450783a70e7e 0xf6c078810b0606)) (q (w 0xc1425381d513c6 0x241d581d10ae6 0x2d920e8c08506da 0x147c34f41d5822a) (w 0x7560ea80f1102e 0x84449f804f02fd 0x1bf429287ed0cb6 0xdb4226851f0ef6))) (q (q (w 0x11c07881d1010a 0x334181873f022a 0x4544b081d103ea 0x1b7c3d4869e809f) (w 0x147c0bfc7910ef6 0x1c439f822f16ca 0x74402c806700de 0xf6a027c04f03f2)) (q (w 0x42c042836d0012 0x1144232421f809e 0x42c1818743043e 0x13e0e8836d009e) (w 0x278c22881d10e85 0x46c1b68465010a 0x1c417b41d1809e 0xdb4027811b03a2)))) (q (q (q (w 0x4442a80c4809f 0x241ed846708ca 0x746027808506da 0x31419983550829) (w 0x754594421f8706 0x12c413b8a9f05b2 0xf1426d880d0cd2 0xdb410f845f0022)) (q (w 0x1cfc0278305010a 0x7560e880470216 0x54404cc7eb0131 0x130c2d482ed0756) (w 0xb641378273052e 0x1cfc18285a31902 0xfbc468810b01e2 0x443fb83991416))) (q (q (w 0xbf40ea804f08be 0x744023836d010a 0x21440680c4810b 0x13c1b681d1008e) (w 0x25542d2404f8606 0x3141e286691246 0x42c17f880d0652 0xdb449f804f009a)) (q (w 0x2cca042c0710006 0x15cc5c181d1874e 0xdb449f804d094e 0x14d411241d580e2) (w 0x65c0cd81b70a32 0x126c27c873704b6 0x122c2418387094a 0x42c04281d5185e))))) (q (q (q (q (w 0x20340048003009a 0x1c41b6893f05fe 0x1c41b682f7009e 0x6de41e889c810b) (w 0xbba0eac8fb1756 0x318c28d80bf11fa 0x318a10fcc6700c2 0x8b614c884d1972)) (q (w 0x5d4466821f17be 0xfac176849d019a 0xe6c22f83cb124e 0xe9c1d484830656) (w 0x13c00c880d0012 0x3c41b68071010a 0x42c08a89610236 0xfac116858c82eb))) (q (q (w 0x77210fc019124e 0x89c4268c630496 0x16340158299044a 0x11a40a483f9144e) (w 0x3c4004821f1196 0x46c08580cd009a 0x232c0a48b428057 0xac46641dd8796)) (q (w 0x2712015c11503ba 0x318c10fc0bf1136 0xe1c22f83bd119a 0xcbc406802b0052) (w 0x16ac027801915c6 0xdb40018071010a 0x42c08a896101e2 0x117c66a85748057)))) (q (q (q (w 0xac25881dd0a76 0x1c404285ab15c6 0x19ca015c36d0006 0xe4a0c6c18d19aa) (w 0x6340a2838911a2 0x20340158329018a 0x454042836d00e2 0x5162ad81b68057)) (q (w 0x65415d803103a9 0x248c2d288cd05f2 0x374406866904ee 0xc9c32940318032) (w 0x227437a40318062 0x39c0c6c55b107a 0x168c6408273032e 0x12c40bb83ef07e2))) (q (q (w 0xca406280310756 0x1c4571832f101a 0x37408d80f106da 0x4544b080030012) (w 0x6401581750216 0x3aa018c04f010a 0xfac1f88a6f039a 0x6437a814501cf)) (q (w 0x26cc3ac414582ee 0x232c0a480f7107a 0xeac2588177028a 0x1c4571832f101a) (w 0x2406e80f106da 0x5d408a89610006 0x13c04280190056 0xbbc37d40f78216)))))) (q (q (q (q (q (w 0x1f4428d88fd0f1e 0x2fc56141458eb2 0x640a286f500c2 0xac01880cd01ee) (w 0x3c4027808502ea 0x42c08a89610236 0x1f4075818c8057 0xfc413982450752)) (q (w 0xca406285a31902 0x14d410285890a32 0x19a4112871314da 0x2aec25f82f30712) (w 0x2584015857309f2 0x64571832f101a 0x3c41b680710b56 0x37408d810b009a))) (q (q (w 0x13c0018009022a 0x2fc631402b810a 0xac17b4031919a 0x9b2015c36d00e2) (w 0x1bec36e824b00aa 0x1fac3fd875f0ef2 0x2400181de80e3 0x4d203ec1f900de)) (q (w 0x7e403780670c92 0x19c507807d029a 0x2e62033c1f900de 0x119422884a70ae6) (w 0xac39f836d127a 0x2160158c4080fb 0x18dc19786e11591 0x164015873f010a)))) (q (q (q (w 0x13c00c806703f2 0xef403e800907b6 0xb041b6846708ca 0xf6c0fc806f0056) (w 0x19e1b6807d0012 0x1d0c1b6831b08cd 0xf6c03380491576 0xac0fc807d0012)) (q (w 0x17c452404986da 0xeac1608697034a 0x96c056819b11ce 0x120439b837f048e) (w 0x125c61783d113e2 0x2dbc25386690712 0xdb4004857309f2 0x3c4015873f009e))) (q (q (w 0x45408d8047009a 0xac39f8b990092 0x454085815080cf 0x147c048407d8092) (w 0x42c015873f00fa 0x22d203ec049022a 0x19942df892516a6 0xef44f886f4810b)) (q (w 0x127c33480850a8a 0x92c37d857309f2 0x3c4015873f0a46 0xdb402786e9009a) (w 0x1bac08586c7008e 0xb04024811b022a 0x21602481150056 0xac33484b10249))))) (q (q (q (w 0x246024804706da 0x1d7c3fd80a10db9 0x148c3bc40a18a46 0x232c23480a101bb) (w 0x1cfc04883cb0652 0x203408d810b0056 0x13c023893f0032 0xdb455d808500fa)) (q (w 0x2460338049009a 0xca41de821f0f59 0xcbc40680f10056 0x64042807d0732) (w 0x11c1b68067127e 0x1c2050c049009e 0xac050865b0756 0x1f408a811b0216))) (q (q (w 0x1c602780490122 0x1dc43eb824b1005 0xef419489f10dae 0x42c07880bf043e) (w 0xe64197880d0236 0x64048808500fa 0x13e4334804f127e 0x11c1b68071009a)) (w 0x23c0670092 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13903901385238838151036934),(3,626464158805286995980201558130),(5,427413762655321143917864083924467887513646),(6,1013431425616298014),(7,657604719695413264),(8,1728663),(9,1282428976984032725543442498211747406125645841),(12,14362787926),(13,103375185313602399407587400),(15,9187577556224219463794),(16,977399326908276878),(18,118761685377159),(19,1058472920454586482),(20,14228750536),(21,14698274955),(22,995413179554685074),(24,8855491097759551512599),(26,139104395567159),(27,567608602161276513951392656056229189337105),(29,131956496031856),(30,123705661710366),(31,2332739577330310856679650824142879),(32,139103321718937),(33,8117400657879807271056),(34,139103322177696),(35,14697979959),(37,132506184777761),(39,14698340491),(40,1058472920454709362),(41,39050758172405466825419785308021538950),(42,1053937979980242959),(43,139103322218696),(48,5030631847934728502655163365056538),(49,131956093378672),(50,9298276030114096889970),(53,131952066846832),(64,16107331696),(65,284745856257174233466464870422),(67,15436873887),(68,1823976541990764550),(69,1499243),(70,16711606407),(74,119311441690777),(75,8671010164365583343730),(76,579408532488530883648952729626),(77,1787984033285242952),(78,1080987620258201714),(79,1013430877135569050),(82,8855450546118566215735),(83,1824012830304206920),(85,534854175943384603354314457224),(87,9335174024612942643314),(93,5132046387853694033956232042569760),(94,14564114486),(96,1080983769014222960),(97,299607786041985620508739362830),(98,139103053766856),(100,1080987615492989040),(102,138550948626493),(103,1769933346462318598),(104,15089702383366206349318),(106,131956832157786),(108,1058472921126355058),(109,968386083359498375),(110,128655343173679),(111,1139532211961094177),(112,123709622509772),(113,16175079636),(114,127008694263950),(115,527426234951974958342899630214),(119,614090803631881119930512515220),(122,981886983817388059),(131,123709756268701),(135,15100780697),(136,33853944816845430664527916),(137,139103657795805),(139,75264635363109005894017224),(142,66499000662538279307149450),(143,14351814606019314769930),(144,1499249),(145,136904298930380),(147,76171477279255118197964914),(148,126034796857414182844719159),(149,8855225365589321105520),(150,76473561115163589048770715),(151,1139544861982859464),(152,123709823328401),(153,76171514199764863985320051),(154,86871620321313),(158,123707273224246),(161,136903762043084),(163,1139543212648243404),(164,1810649),(167,86871888822305),(169,26296534919090934823247901),(170,5030631863351263253268440619827315),(174,9335047882586253582369),(176,4868318102953192130084776423186457),(177,12214255649),(179,16107315312),(180,1139534413400612978),(181,75264155639660752584114328),(185,123705662169118),(191,594267439663627343127797555214),(192,626472924144758564294723780667),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,1085496717511073962),(199,121510733349021),(200,95117554827398),(201,99515601338502),(204,9187564043225642967215),(206,139103321661585),(207,1013428127752511641),(208,194620672491619),(211,10847144907794660253702),(215,131951999467550),(216,123709487775768),(218,614090801749844775826272550943),(220,1139547611298889960),(222,4868209155767955255592982107389978),(223,128655344197690),(224,136903761952921),(225,75264524664630714949877934),(229,127006882013353),(231,1318505194875462800580500705722382),(232,16175153382),(235,39881261899389527615064919489227513878),(240,15906537672),(241,1058470170803527819),(242,837765199746654346),(243,11843327642267988451354),(245,1085454381278830623),(246,1139543212648005808),(247,1414190210337841178),(248,74962256311735308865028210),(249,8855446083206707806350),(250,16107626560),(251,136351656902713),(253,98967926169768),(254,1139539913509404845),(255,1135039063265132763),(256,16175120486),(259,67705675718097860846419994),(261,71636972226331059042861204),(263,6369444173129812637842476311650351),(264,86742825904327641916506138),(271,26297162157928485549760538),(276,37783174906860529969782809),(277,16711950553),(279,131951059410991),(285,14362820694),(286,8264938578374802260001),(287,11843075425293813653526),(294,1058466323385147527),(295,968386083359547545),(296,14228750535),(297,102816485367922),(298,99517816004722),(299,100617327632498),(301,837769598330101906),(303,819754100241612915),(304,837768498751094899),(308,9335133469124001595504),(309,139103053611165),(314,94905288935630121780789279),(315,1736849),(316,136904768463029),(317,10603585566),(321,118208171524231),(323,127008022642830),(325,9187451444438664429682),(326,9187564045425672831090),(327,1058466323384975474),(330,123155772538913),(334,123617129618052973334986786),(338,120410080870554),(340,1035907086716248113),(341,96718677800186443045756969),(345,72544035516906953836568635),(347,9187500967539676381337),(351,113647624244424871515144248),(352,95668115750942),(358,1139539913039519931),(359,9335174026812368273522),(371,37782289463144991374442527),(375,19647258430245742634549270),(376,9335047883686570516513),(381,76171514199764861837590708),(395,15503917271),(396,15101272279),(402,98968060395688),(405,1843412),(406,119311441748110),(408,1468229558448218118),(411,9187537021624724111406),(412,118210990121095),(422,15101231249),(423,616568194535689516738900328562),(425,127008761258150),(427,1121520566324584562),(429,8634116677871189737610),(430,16108011703),(431,3579439765654531617179110517549393493321203744),(433,2332739577330310879197648960995359),(441,15101305051),(450,129207784546474),(455,4125806661722910743014263376384913609589063714),(470,27505276271257128777539606),(473,132506251927705),(475,136904701567180),(480,9335137998562219237521),(481,846853145309220564801958363154),(483,118211795902578),(485,120410819158130),(488,120410953375858),(490,118211661160562),(491,120410684416114),(493,8080637785666051260531),(495,123705595469969),(497,129207784300683),(498,950361788171845811),(500,1062978719844040904),(512,98967590625448),(514,15827824379233628250182),(519,1121528813870047385),(521,986399382491603098),(531,9150296712869919252510),(532,136355549888632),(535,1013431426891849943),(539,123709487759474),(541,1139547610023633080),(542,9335110970919087186035),(547,136905372786903),(548,1117015867454570701),(549,76171477279255116050219122),(552,15503958231),(556,1013430327245988043),(560,69823546729544850863652978),(578,9335110967620351402099),(579,9298240006267967611082),(581,8338914727845095194738),(582,123709890822301),(584,131953946181686),(587,986406528108871734),(592,15705333875),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15906717873),(597,8670983145520625279090),(600,1974484),(602,15705309367),(608,132505983983792),(622,1085494518957547689),(623,1121515067961319577),(624,623997044287575771271648575603),(625,284755831075917288663650066470),(626,1117024664621220008),(628,8783303496237146274366720655712288),(631,1080990919330291865),(632,16174973073),(635,1139544860841803964),(637,12617969311018801094687),(641,118211795427475),(643,14362001441),(647,1058458625931321514),(650,9335174029561348718773),(651,9298244509318241452204),(652,1135039063399170220),(656,9187518998432336453766),(662,940931148534666677368243314720),(663,96723216208173269390852128),(667,1085494518957662385),(668,1085496718316495063),(669,9298280541963484373107),(670,93696068076206599713513494),(673,13651113095329869389874),(675,1139527816330846322),(676,792357796619945124310748626976),(677,1121528813870096557),(678,972895731307430002),(680,134154512908402),(681,124258908258418),(684,13724918087124272185396),(685,963870386419859479),(686,139104933027954),(687,136905641074802),(689,139104664330354),(690,139104664068210),(691,8338910223695174844530),(696,9150688572223633391731),(698,76171514199764863649734771),(699,981902925864427635),(701,8043744285425212391538),(706,96723216163139477241561120),(707,1139534413400637597),(709,9335174025161289031864),(717,2398324453952576544793),(718,2398346975798534291481),(724,1058470171944370350),(727,14315123789751604543522),(731,15089887040847405711394),(732,3449143),(734,3514655),(735,3547451),(737,616562451916671906465533198450),(738,16107962551),(739,139103321710745),(742,139104396075227),(747,1139547611097555148),(748,3547423),(749,1139539913509339336),(750,14647165183078376472610),(751,1783487032204247086),(752,1121520015696437393),(755,262473513392659557448776220682),(756,98967590600871),(757,12281847872),(758,2271877479334687806636249575604240),(760,139103926231154),(761,11843201539279130345503),(763,160949132097927575430135726094),(765,3547447),(766,3383611),(767,3416379),(770,7969808679346279465096),(775,37783396492986989851140125),(776,19647110820264355939172366),(777,3547457),(778,3252579),(779,1121530463808970968),(780,1058466873409683661),(781,8671010164367127068786),(782,1765467133854670854),(784,120960977551507),(785,1531950),(786,859166961513258265664530341919),(788,12765709898993713274909),(790,3449175),(791,3514711),(793,1139543211574141042),(796,3514715),(799,96722920790031218923503648),(800,9150422813659485626426),(801,76473598008652290116026483),(802,129207314751630),(803,1080944184179867760),(807,277331515939561726010775109666),(810,139104932864160),(811,120410079993883),(812,37782326473739374294351901),(813,16108044462),(814,3383667),(815,3416435),(816,131956831862838),(822,3449209),(823,287236849089221411937397956634),(824,710648311573228241118994628634),(825,1139547611097399454),(828,3416445),(829,27808651527870649867649038),(830,11806208971939439173661),(832,3039553),(833,1121523865665241272),(836,1974477),(837,16174759994),(841,1121528814138777714),(848,2398324453952106733582),(853,1058472919313989746),(857,7969898751338826875028),(860,129207314366606),(864,2398324455051618361358),(865,1116976274834137143),(873,16108044518),(876,1085494518622118002),(881,1058472920589369458),(883,136355549880488),(888,8523413693779313803432),(891,9187564043223227007144),(895,1040449722094108817),(899,124259109585010),(901,581898015011903361951812608114),(904,80273610948672),(905,129207314882764),(906,11806461178467179749408),(907,123709756219537),(908,981883686357368922),(910,123155101335686),(911,3383607),(912,1139544862251368668),(916,16980386013),(917,9187564043225643262066),(920,1134987379708313724),(921,123709554950301),(922,132505715531929),(925,7505115550092362133623752429551632),(927,1425454),(928,1139547609419415733),(929,16108011694),(930,15705309231),(933,1558357077675171922),(934,139104060383445),(938,131957100085276),(941,1139543212646965297),(945,123155906756641),(949,792358098593123057195991621664),(950,27808651527870649867649046),(955,1139543212648358103),(958,16107962415),(961,66496823744058005826723980),(969,8671010155020405497970),(972,136904701649111),(978,8043744286519219970071),(979,136355147202680),(980,19647221500728248306376718),(981,131957100593242),(986,1116992772810154000),(987,118209245266055),(1009,1139547609688113266),(1015,75264524642103368145567896),(1022,13758939278),(1025,37781108803955435071840278),(1026,15704399936),(1031,3383583),(1033,1116994974383554617),(1034,136354475720761),(1035,19647258389713345988214801),(1036,10551947470165694996502),(1037,6420237140058287759494),(1039,1008908577219534875),(1040,1058473471284658290),(1041,16108011744),(1042,131956831666206),(1043,3088695),(1044,1139547609687761010),(1046,1013430327044579443),(1047,129207382008018),(1051,136355549855864),(1052,86441553801713007995387935),(1053,1080949679992578107),(1055,131956831895610),(1056,16108011584),(1058,16108011627),(1059,10551947470165694996494),(1061,123155906691105),(1062,131957100331066),(1063,842271545871089778),(1064,11437526296992653131814),(1065,11806479192865622130736),(1066,14430052502),(1067,837771247731761298),(1069,2629947),(1073,75264524664630714949877933),(1075,1139547609016713330),(1076,1139543212648317130),(1077,19647258394216945615552526),(1078,26296202859679909463449626),(1079,37783211994006760236449824),(1080,5821678020403071053908916688052250),(1081,3383643),(1082,981868287690743863),(1083,2580767),(1084,37783211917454912755327005),(1085,1008927827263987836),(1094,309521584070535900715809177632),(1096,1445686270402805782),(1097,777500097263769101223275757627),(1098,284752808613717738307371589657),(1099,16926990787607296603275286),(1103,3383639),(1105,8043618185727237677083),(1107,138553901154351),(1109,16980320444),(1110,1139547609419415666),(1112,18136064257745605194104854),(1113,1139547610090455154),(1116,3416411),(1118,1139544860908757149),(1119,309512515282083774287235506198),(1121,138553565610096),(1122,1017933926738837618),(1123,2398346971400487747601),(1124,1085494517078286505),(1125,120960977617035),(1126,131957100101662),(1128,1139531116610953331),(1132,139104933028081),(1133,1058470171004756141),(1136,16108044391),(1138,1139539913106604205),(1139,138554573168812),(1142,37783211921949166198521888),(1143,3039543),(1146,8855419042361449373723),(1148,9298275992726473170974),(1150,1117021357562339383),(1151,13651153631026661179442),(1152,19647258443765338347929626),(1153,1008926173767884827),(1154,12618482751613226860566),(1156,9335137998015349252265),(1157,129207784136843),(1158,129207314727054),(1161,1139543212648317098),(1162,8855148809891133005857),(1164,819742001720664094),(1167,16107003968),(1168,309519768837001462063827255318),(1169,139104060407989),(1170,11585073225236054728730),(1171,1103499570611110003),(1172,32039338462675541940060166),(1173,9335169526511208620205),(1175,129207314825370),(1177,1080959577744744497),(1179,11437499272096353927190),(1181,65289853522512868277403784),(1184,1044962122311000233),(1191,1058470170803470504),(1197,132506655146185),(1200,10604478497),(1202,9298280537014675341427),(1203,9298280541962477576307),(1204,139104059367485),(1208,986407080079573106),(1209,1139543211641249949),(1211,1017933926604423282),(1212,1139544861915750605),(1213,136905573990569),(1215,284753715345052498618726211606),(1219,15705309297),(1221,1121528813870227632),(1222,15503794342),(1225,1121520016703504534),(1226,139104597278893),(1228,127008761045127),(1231,127008023134358),(1233,139103993348301),(1236,1396214294534086678),(1237,104576695600647841765384221),(1238,16926990841650492131721238),(1243,1085494518957400233),(1245,37783211921946417352228890),(1247,75264524669136513131020501),(1248,1139534964968824946),(1250,10551929453568162258970),(1252,8855256894083166822423),(1254,118211594502279),(1255,1121511768218574962),(1256,1139534962686836850),(1258,616561847416868611005405929655),(1259,9335174030110903435433),(1261,1121523315976364201),(1264,1121530461929537689),(1266,8560329705972183711912),(1267,11437373169657520209951),(1269,11585118263981107462186),(1271,1139540463198052466),(1272,1058469622188777682),(1275,1058466873409265803),(1277,1085496717980950733),(1281,1666466567536140370),(1282,284744042757759830836367278102),(1285,8117553798412569755763),(1286,1058472916629209118),(1287,86871888756769),(1288,1121516168412733555),(1289,849303339624973870246088081440),(1291,15703998511),(1292,132506184826913),(1294,132506923581645),(1296,136904701657289),(1297,1013393482733314071),(1299,9298280537015010918515),(1302,68312352552513623454531698),(1305,11806479192865622130720),(1306,990912325082046578),(1307,11806479192865622065184),(1308,9187564043226314375342),(1309,1139547610493149365),(1310,1139539913106481325),(1311,1139539913106366621),(1312,1058472916428152946),(1313,1121523315305275561),(1315,797232803033186448),(1318,968391028141899890),(1319,1139534415279677597),(1325,127558852821207),(1328,711652309847171095),(1330,8670987639222433071242),(1331,9335174029561080512725),(1334,134705946779861),(1335,7859263322892843270280),(1340,1085496717980688557),(1341,10551929453568162258958),(1345,986399381619105906),(1349,127007150432391),(1350,127008761110663),(1351,127558852468871),(1352,1139547610090717298),(1354,1139534415279685789),(1356,8707921672960638042284),(1360,1121523315305160857),(1361,1121530463137489065),(1363,12618090910408166268950),(1372,1499182),(1373,1058472919582457970),(1374,131953609588783),(1375,8634058120076220022922),(1379,126456051449903),(1380,128655074705455),(1382,5111736738430579021288643240517664),(1383,124259378307186),(1386,16174727222),(1388,12214730806),(1395,15772262570),(1396,12215238710),(1397,19647073926779507122053142),(1398,42041297796418856933272514776873041942),(1400,98416425255046),(1402,8338874179505261527154),(1405,8523413684433464967302),(1406,11806208973588706598929),(1407,65289853522526062886723734),(1408,16175071248),(1409,127008761372838),(1411,1013430876934234265),(1412,8523413693779313803398),(1414,111829918476942290041921591),(1415,129204025663563),(1416,1139547609419391129),(1417,11437499272096421175334),(1418,8523364152535352983654),(1420,127008760782983),(1423,1121528813870399654),(1425,554652149554205800031737610266),(1426,139103993176234),(1427,1058473471284396146),(1428,16106651695),(1430,1139539913509134509),(1431,1139539913509036205),(1433,15705358560),(1434,65289927304997659861041304),(1436,284754017687187866718277197846),(1437,1085496717980590253),(1439,1121528814205984944),(1440,16174530590),(1442,1425521),(1445,1116992773749678110),(1446,1117024661197946937),(1448,1139547610761887925),(1450,1139544862318485692),(1451,128653464035358),(1452,8523368639639487447063),(1454,1080966175620202557),(1456,1121523315976298665),(1457,9335137989766931775669),(1458,131951998918686),(1462,9298240006262598221958),(1465,9298239962829606625341),(1466,9335169526508390031475),(1467,124806650757288),(1469,9298239943588489093232),(1471,990912328102273181),(1472,1974336),(1475,103367622207080622914215958),(1476,75263934283211826116313222),(1479,1040418382992457758),(1480,11437499272096421175318),(1481,1121521114201645228),(1484,15705358383),(1485,126453501255696),(1486,75264524642109965081100456),(1487,3039519),(1488,1139547610493157490),(1489,1035907085977788447),(1490,96718677800160054364004384),(1491,1080950781652107297),(1492,86445058993852977741291542),(1494,1008893188151312417),(1496,123157383315624),(1498,11437373169657520111647),(1500,1139534963089514610),(1501,11843201538727830872090),(1502,11806208974138932191257),(1504,16107962475),(1505,16108044512),(1506,15436873775),(1507,2398328957001978265617),(1509,8486213926217247629345),(1510,916113412467674390415538610231),(1512,5801348568476083368658189708288032),(1514,129207382007955),(1515,67704457850180277836660761),(1516,8560329705972183736494),(1518,1121530463808970936),(1519,1121530462734844057),(1521,1121528813870317752),(1524,1139531664151781490),(1527,66498779238544706291048588),(1528,1080962878159519856),(1529,111829881506892948957519927),(1530,9298244509318241558704),(1532,15435563055),(1537,1058472919582482546),(1541,76473450479738993235148974),(1542,9298140900131283918875),(1545,1117024664487215319),(1550,86446239585456102966550550),(1551,8670987639219748421766),(1552,284753715308100463677694885914),(1554,138554573111420),(1559,990912328974811250),(1562,981871590654828571),(1566,1139528917520367730),(1567,1139531116342124698),(1571,128653061382168),(1572,626472622171607639805522198643),(1573,74962293205176722878677106),(1576,37222846517226809697148522232261279888),(1577,123155772473377),(1581,71032472414028946530689139),(1585,131957100298294),(1586,702645114417717281),(1587,16108044352),(1588,720663361889681547),(1589,8855121781696299016225),(1591,131957100052504),(1592,8855491081260635725879),(1596,55312968343251016309014559),(1599,75264524651112766155096154),(1600,9335151500564874297500),(1602,1302574),(1603,11879669806),(1605,123155906789409),(1610,123155504037921),(1612,16108044335),(1614,1139543212648104124),(1621,9187564045425672847533),(1622,38386042735230309766337391595998986354),(1623,16108011567),(1624,8855148803294063091727),(1626,215419400557778545337688121373),(1627,284752505349182113926925770781),(1628,284752505349182113926925770778),(1629,12765664862997775466522),(1630,1139547609688113333),(1632,131953878057007),(1633,569518310358178036727345963040),(1635,15436873911),(1636,129207314342035),(1640,1053921485226065969),(1643,136355146301553),(1645,46848273857038281074794513),(1647,1098993768202395762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba2024c3a71579 0xae027802b008e 0x11e39f85a91731 0x6240158bd5183d) (w 0x52a026c6210056 0x147c400404f9216 0xa8c29e858080cf 0x1f441ef86be80e3)) (q (w 0x1bf448a8ba702ae 0x137c014407d8f22 0x216588856917e2 0x3b4051802f0c8d) (w 0xc4a048c16d01d6 0x2c40eb40a183ce 0xa1c11d40a38542 0x75c43680eb815a))) (q (q (w 0x3de47a877b0496 0x163201cc0390bcd 0x74c59281c1010a 0x242042c4a7165e) (w 0x4e411d80ad0872 0xb2430185bd138a 0x2d7440083e3010a 0x23d43bd824b05c2)) (q (w 0xa6405186bf094e 0x191a085c27f169a 0x105c01480330792 0x28443db8001073e) (w 0x8ec05680b70872 0x4ec4e28139002a 0x42c49286030b7a 0x1afc47a877b0e4e)))) (q (q (q (w 0x2d3403d820d0146 0x63f688e104fe 0x1afc25084ef0da5 0x23d4436823b0146) (w 0x200ac77b0496 0x164118869f050e 0x4e405689c50476 0x1cfc2fe86090622)) (q (w 0x180c2de813b042a 0x23d43bd80a1124a 0x1ee02d811e8003 0xa6c00085af0bda) (w 0x4e41888215053e 0x17f42de86090276 0x1f7c49280a10c06 0x647a877b0e4e))) (q (q (w 0xcc02d80910d3d 0x8ec056811f0872 0x1c9c09d89c50272 0x1afc04287428067) (w 0x197c164838f0972 0x16bc01985d30bfe 0xa6414f8b4d0546 0x92c13f87270fbe)) (q (w 0xb6c05186bf11ea 0xb844008b5d05ba 0x63bd84e70002 0x3212019c36b0099) (w 0x14a042c7910a3e 0x13a029c301060a 0x128c57a404f80de 0x2465bb894e80df))))) (q (q (q (q (w 0xa9c05bc0b11359 0x216c38a410b8496 0x9ac5b1411b924a 0x4043b4411f85ea) (w 0xbc30241258f0a 0x2a401441458196 0x5b6215828a82a3 0x27920bac1b10d6d)) (q (w 0x24ec20b41778946 0x8418b40ab8156 0xf5466f4021850e 0x6240c38064831b) (w 0x1fe1c5807e80cb 0x1b42069c0d30505 0x56e632869102b6 0x12720cdc3a90269))) (q (q (w 0x212c5078433091a 0xd64069814d026a 0xbc1d48762834b 0x66a0d2c0d3034a) (w 0x2a4195419b81a6 0x53421980cb01d2 0x10cc055819b034a 0x140a6819b0196)) (q (w 0x13e43e740ab834a 0x7ec1c483810a36 0x1fc0a280ed0392 0x1f401283390052) (w 0x32c07480a909e2 0x212c6458763034a 0x9606980ab029a 0x212c012842d04ed)))) (q (q (q (w 0x9606980ab0ec6 0x1fe0a78717141d 0x1cfc29286ff0f99 0xa540638c53060e) (w 0x147c1d587d08153 0x1e0a055c3070e7e 0x41463440cb8206 0x149422887cc81a7)) (q (w 0xa2074c3070e7e 0x93c20b833301ce 0x2540638025029a 0x1c741c580ca81cf) (w 0x31c07480d301ce 0x53405480ab192a 0xc9c1954025804a 0x1cca055c0250153))) (q (q (w 0xfb401440cb81c2 0x31e063819f10aa 0x32c063815b0361 0x2ac0a680e1093a) (w 0x9601283a9004a 0x1a72055c0a50c8d 0x1cfa063cb8f02b2 0x157c2a840cb844a)) (q (w 0xc5c41140d3878e 0x212c1cf83ab012a 0x283a070c0250ec6 0x39e1d48135021e) (w 0x1cfa012c0e1004a 0xc0c0b140e180da 0xccc01440e98e7e 0x40e12f82d681db)))))) (q (q (q (q (q (w 0x4163da81591695 0x1072032c19300c9 0x2afa0a2c41b065a 0x1542001c0030682) (w 0xb6438a415b9352 0xc0c5ac41938b46 0x20e45cf8bcc8337 0x87c25d803e833f)) (q (w 0x29e053864a834b 0x101a0d8caa70f89 0x19b42dc862d00e2 0x6de40f87b880e3) (w 0x2e5c8830b0015 0x1c631680710361 0x28da0d8c4690ed9 0x184c2fd85bf0016))) (q (q (w 0x160c4138b128017 0x2fc49b41c9899a 0x7560318646839b 0x18720ebc0bf12fd) (w 0x26ac36640cf819e 0x1b320eec13d0eae 0xb84307811b027a 0x200428d87fa83bf)) (q (w 0x159417a8b5483cf 0x7ee16f811a83f3 0xf042b881970485 0x14145ba81ed16aa) (w 0x201c170892483db 0x46a102c7950eca 0xee40f5422d85c2 0x2fc028823a8463)))) (q (q (q (w 0x25a41084243815a 0x84608088470cf6 0x1a141fc839f0931 0xb7c0f68b550b4a) (w 0x86402f890105b2 0x1cfc2828211042a 0x1dc4108c7870202 0xc0c3bb823b077e)) (q (w 0x1561d58054848b 0x2f42122c2450969 0xe9c122424f8ce2 0x19041d98ba8848b) (w 0x1834038880f0ee2 0x1d3c3b580bf0c12 0x1c611d87690efe 0x68401f824b0eb1))) (q (q (w 0x12e410685df0c2a 0x8441df84e70a52 0x8ec03883a7077e 0x248a038c2450eee) (w 0xd429985e90982 0x2c0c52d80bd09a6 0x84625083170a6e 0x1d6412582a31645)) (q (w 0x976080813704b3 0x8ec1d387d50f0e 0x914038868b0422 0x1e1c63c87d680e3) (w 0x31e43fd4211874e 0x22e04582458f1e 0x84603882110d15 0x20e4075c05901d5))))) (q (q (q (q (w 0x180c2de88471032 0x8160808765040a 0x1ac212fc7350d89 0x42c12f822d0e6a) (w 0x21b212fc317017a 0x77c3b3824b0546 0x77e1df810104ba 0x77c3a8819f0f2d)) (q (w 0x404102825f0476 0x1c603882110d16 0x67e4b98be916ed 0x256c0efcc0b1939) (w 0x125425842118946 0x1c104874c84bb 0x1e1ce84b11156 0x8420efc3a303bd))) (q (q (w 0x148c12742098606 0x1cfc080813704d6 0x168c16c80988423 0xeac25885630422) (w 0xc0c39f81010746 0x1c410481370d16 0xd5446480068133 0x1e18b833d0db2)) (q (w 0x312c104c25513a1 0x2cec1f189990af6 0x84600384a31212 0x203c127c6090b09) (w 0x95611d87591072 0xeb412fc0bf0eb1 0x23241ca822503a6 0x15ec16c84a90352)))) (q (q (q (w 0x47c4b985470b3e 0x12c42b1825504ba 0x8ec34583a70746 0x4dc1848211000e) (w 0x242003c0710132 0x241b78a2d1806 0x134441040918946 0x95c3838029066a)) (q (w 0x1b8c18b80911896 0x128c4db8a8d143a 0x22c03881bf0123 0x22e03880070122) (w 0x267c05688bf0fad 0x12c404a83c703ee 0x2e041d38317073a 0x22c00380710d16))) (q (q (w 0x3d406682ee80e3 0x2fc40a88be8123 0x1e1c3eb80998eb2 0x1c411d868b074e) (w 0x1ee2003c08b000e 0x722003c007074e 0x2c0c52d841f0346 0xeac0f54071862e)) (q (w 0x1e00381370117 0x161a08fc1210ef5 0x1c08f41bf82e2 0x72600385c4823f) (w 0x1afa0f5c1210f81 0x17c156817f021e 0xc0c39f81bd1266 0x1ffc08081370d3e))))))) (q (q (q (q (q (q (w 0x72408f81210752 0x47e00381eb000e 0x18442ef82350bb9 0x1b402c84e70d3e) (w 0x3dc00a82dd05b6 0x1ffc5a6811b0e7e 0x1c9c3ef88f5036a 0x1c25c87610ef6)) (q (w 0x1ec40c4015823e 0xe3c33285d9108e 0x184203dc24b0b5e 0xa7c43689ad01d6) (w 0x28416e82db00f6 0x92c08084b90472 0xa1c12f823a80f7 0x1644078819015a))) (q (q (w 0x8e418a86110c12 0x1dc408088150d2e 0x2f40568a048143 0x8ea075c317050e) (w 0x1b440a80eb04b2 0x1dc408087d50142 0x4dc00a851f0e7e 0x1ea050c7b9023e)) (q (w 0x1dfc39687e50a36 0x288c4d640eb8eca 0x1a8c0ce81f702ff 0x404125859301d6) (w 0x3ae3bf8765040a 0x33a0dec319062d 0x3ec205801d0846 0x2fc5da84fb01fe)))) (q (q (q (w 0x6f411d83bf138a 0x1824407871f113e 0x1c3425c8239062a 0x3fe1d4868e803b) (w 0x3ac3a78813003a 0x7608f80a1002a 0x32ec23880b91251 0x203c43980371032)) (q (w 0x17402d86090c16 0x8ec16f87a915fa 0x4f411c81bd0d9a 0x3ac15187b50e12) (w 0x3ae28d851f0202 0x2f4219824b02fd 0x11c4494417f862e 0x2e443980371976))) (q (q (w 0x17402d86090c16 0xb7c3d4867d05de 0x4f434686cd0472 0x8ec65c81010e12) (w 0x147c28d80eb02fe 0x5400e83a90202 0x2e4200ac0a1023e 0x18240de871f0f4a)) (q (w 0x1d5c3e08239062a 0x741d48694803b 0x1dbc3e287570546 0x1c08f80a1002a) (w 0x1c09b807c802b 0x241200ec121002a 0x1cfc1b0862f00da 0x2e4428f84550bf2))))) (q (q (q (q (w 0x58c40a80bf0c4a 0x6dc3e883bf0b8a 0x1dc43ea87b91096 0x942838007026e) (w 0xea45d34037802a 0x2e44477873a80fb 0x53409a81050082 0x58c12580250a0e)) (q (w 0x58c05f80ff0752 0x5642838137003a 0x5601b8015004a 0x21b42e9857d0251) (w 0x6f411d81d71072 0x1e1c2f587510496 0x763b481250f0a 0xde00a800703e9))) (q (q (w 0x6844f3829d0c99 0x1994171803f0bf6 0x155c5e6866f0a36 0xea409a80410f2e) (w 0x58c125851f0f0e 0x9428383bf006e 0x1e543c8801d029a 0x1e243c281250ed2)) (q (w 0x12e409b80150e1e 0xc0c04e4015800e 0x7600a80070392 0x841ad800901ad) (w 0xe0368003050e 0xde00a80d90ee1 0x1f52020c0070fa1 0x2052036c01501b2)))) (q (q (q (w 0x28600a801d01b2 0x91c593866d057d 0x20e443681a30baa 0x128c3ac8243112e) (w 0x304c050823b0202 0x364251803700da 0xde00e8015000e 0x1b601b80071099)) (q (w 0x102050c2a318c5 0x4aa020c037130e 0x17c4400407580ea 0x39411d806105c2) (w 0x2040da873f00ea 0xdc00e8015000e 0x186020806d0202 0x1cfc28d800319a1))) (q (q (w 0x28402c851f0c22 0xe080813701ca 0x18240df8cd10629 0x203c3aa87fb05b2) (w 0x54c28d88bf05de 0x28463180bf1072 0x18466b80030476 0xdc03681010082)) (q (w 0x1ee2001c01d000e 0x1c00187ab01b2 0x3643c34003802a 0x20140018037802a) (w 0xe00380030f22 0x2c9c1a9815101dd 0x15ea020c6e30946 0x1862518b2f0412)))))) (q (q (q (q (q (w 0xb1c11982490071 0xb84155885304ea 0x182409f80610fae 0x17d438f85bd0bfe) (w 0x68c0d48bb50bf2 0x26641f180410e3a 0x205428f873f073e 0x212c3e881b70f92)) (q (w 0x1d8c3b887d50f72 0x1c27380d90946 0x5409b8961029a 0x141c00e8163017e) (w 0x1f200ec003004a 0xea40634039826e 0x745e180390a36 0x5409b8003000e))) (q (q (w 0x1e4440280370007 0x1e2001c0070006 0x3c435c83db000a 0xdac09b86a3102e) (w 0xc0c1d5873f0056 0x173440382e10a72 0x8640e740078efe 0x47407984691376)) (q (w 0x1dc417081370dae 0xeac10340158aae 0x1cfc00a841301e2 0x1f5c3b882e10606) (w 0x4dc00383a30b9a 0x1714001802b06d6 0x1f5c05f8920800f 0x14e42e6823b002b)))) (q (q (q (w 0xc3b88759102a 0x147c0da401d800e 0x248443d86d6806f 0x114411d80bf196a) (w 0x147c39f8a8b009a 0x1f443ac88150496 0xdac003801d0ee2 0x290449740078006)) (q (w 0x16a44cc818507ae 0xac00384a31576 0x1e3c3800306d6 0x11e4243802d024d) (w 0x2904037401d8946 0xb625189770796 0x119408e8a6d0259 0xdac23e80450656))) (q (q (w 0xe9c0aa40398056 0x2a3c417801117aa 0xdac1b9804d0366 0x2a2c0f8873f006e) (w 0x1341d08341074e 0xc003836b06e6 0x2a2c5a287908083 0xdcc3108711074e)) (q (w 0x1c020836b0056 0xbc53740078006 0x20bc0268a0b0022 0xc1b583a5031e) (w 0x322c3b18025029a 0xbe09b80071096 0xe94545818f0099 0xbc251836b0b52))))) (q (q (q (q (w 0xc09b8c8b1096 0x4dc118402f800e 0x2a2c5a2807c8083 0x11fc020836b009a) (w 0x1c017813700fe 0xf2c19540078006 0x2f41518070805f 0xf342584045862e)) (q (w 0x1a8a030c109187e 0x12d440a406d8756 0x249c0c94071800e 0x12240308c3f0c12) (w 0x279c36b80f10e3e 0x1d641258cb71646 0x8ec0388045026e 0xc25a8771008a))) (q (q (w 0x18600384a10faa 0x18403880150eb1 0x1f543b880450476 0x5600384b50942) (w 0x26643e7851b03a9 0x1c25080150cb6 0x286200ac0030056 0x2f0400a8045826e)) (q (w 0x563c380070f9e 0x122418488c9033d 0x1c61a088c880c3 0x231203fc3310785) (w 0x28d446581870312 0x182040c3d10912 0x18624580810686 0x8fa040c0070969)))) (q (q (q (w 0x267c2c286d7015a 0xc09b83d100c2 0x1863b88081002a 0x2fa438e80711761) (w 0x54c36b8489146a 0x18cc18480610476 0xc0158015026e 0x20440a87590ee2)) (q (w 0x2b42aa815a80c3 0xf4420f899f0b02 0x108c2c14071862e 0xf0c0d383310376) (w 0x22430f86270bca 0x5c07e80f901a2 0x2fc06189c5176a 0x227c33680710476))) (q (q (w 0x1824306880f0e3e 0x148c3eb82e1174a 0x1c6c3ac881500c2 0x113425c87cf0ee2) (w 0x543ea8081000e 0x1c63140158006 0x1c00a8bc280c3 0x1f3c0228bc0802b)) (q (w 0x563c38007002a 0x11e423d842f08c1 0xe9c3218720808b 0xe9c00a407188fa) (w 0x1c181865b0103 0x1c040884c8113 0x1824668852e8143 0x1d5438f851b02e2)))))))) (q (q (q (q (q (q (q (w 0x266465b8b910156 0x2fc214865b0546 0x304c11d80a118c6 0xac25080710102) (w 0x5400380890006 0x1c400385f080e3 0x11646174071802a 0x20404480608173)) (q (w 0x2d341518cd680c3 0x31c49081e6818f 0x8ec03080bf0142 0x22425080811826) (w 0x2e2050c00700e2 0x1d52022c317008a 0x334177884d01e6 0x187c21183308173))) (q (q (w 0xef406884fb0816 0x2ed4231817b002e 0x30c38f889f01e2 0x2e94170860905de) (w 0x11fc426842903ce 0x8ec05f80c70172 0x2841d38061008a 0x1c00184b900e2)) (q (w 0x247a001c089002a 0xc003878f0102 0xc09b80e68007 0xc0c6244003802a) (w 0x87405d4015894e 0x18600a8758808b 0x3d416485fd049d 0xef41c8841880e3)))) (q (q (q (w 0x18e409c8455015a 0xb2411d86030b7a 0x244c0e981011842 0x21a450e814706c2) (w 0x1f12040c24b094e 0x92c0388081008a 0xdac3b8801500c2 0x3124489886903a6)) (q (w 0xc5998003094e 0x1160018822802b 0x195c2cc4015802a 0x182c2fe8679058e) (w 0xc0c3ac40618c12 0x1f5c3ea81b7045a 0x149439f8771002a 0x2052038c0030f9a))) (q (q (w 0x74c0308a330606 0xdac27984fd09fe 0x1494170873f00e2 0x129c3b887cd0fae) (w 0xc59980150006 0x20dc030c3a7002b 0x5bc54a40718006 0xe2040c6db087a)) (q (w 0x28c3b040398e26 0x20ec08783030d7e 0x268c01c8743107e 0x22609b86d3094e) (w 0x42c050c35d0cc1 0x1aea051c83f0202 0xb7c044851d0102 0x282040c6d3107e))))) (q (q (q (q (w 0x40405180810236 0x4dc4d1803901aa 0x3094369883f094e 0x1c400a800300c2) (w 0xce23f8032802b 0x193a038c4330475 0xc0c33040818e4e 0x2263a188370546)) (q (w 0x18f408080f308e9 0xd2c088809b03de 0x17f4336857f0a56 0x182430684ad06f6) (w 0x28cc476886f07ce 0xb844228089111a 0x18441b8557107e 0x210200ac003002a))) (q (q (w 0xc00a80619702 0x12944e084b0802b 0x51c2a680288113 0x2240a2839d0666) (w 0xe61cd80388137 0x28625784ad0b29 0x155425584690b2d 0x91c4628551094a)) (q (w 0xf442ff8679058a 0x31e345883e8147 0x31a06bca4d0961 0x15540c640e58006) (w 0x16404d40eb91da 0x27bc071409b815a 0x20dc3d385050faa 0xe9c1ae40e3900e)))) (q (q (q (w 0xc40a80ef998e 0x2ec120871881e7 0x40407a88a303f2 0x4e404d813a8177) (w 0xc443ad83148137 0x2ec04d880f0c12 0x394077808901e6 0x226001892b002a)) (q (w 0x2ec3ac8bbb0ed5 0x24ac00a80e501de 0x2ccc044823b0006 0x3bc09b83090006) (w 0x3b2044c3a70006 0x74c0a28c3d164a 0xb141638059048e 0x2b440785fd0276))) (q (q (w 0x26e18882ef0c12 0x2ee16c81690565 0xbba04dc6d30136 0x26c11d80bf0176) (w 0x198408082a3008a 0x38c077808901aa 0x116001801501ca 0x1fcc28e88c30fad)) (q (w 0x11600180450113 0x11400185cd03a1 0x1b4c01c88228137 0x11400181370136) (w 0x5d2022c0030112 0x22fc2ce80ad01ae 0x1ee40db8759102a 0x330c39f82e10606)))))) (q (q (q (q (q (w 0x4dc00180e5008a 0x2643dc4089802a 0x114661873f0606 0x8ec09b800301ca) (w 0x208c044c3a70112 0x10dc11d40998006 0xa8c45f80ad017e 0x20dc04c83030cc2)) (q (w 0x330c39f808901aa 0x39400a8003026e 0x16435c4089808a 0xa8c23480ea8133) (w 0x93424b8c2f1896 0x26e1b5802b051e 0x29ec04cc0f10131 0x18244078759138a))) (q (q (w 0x26c11d88151466 0x2243ea82e10606 0x26e00a80e5008a 0xe8c34d8cdb0549) (w 0x1cfc292836b0756 0x11404482e10136 0xc599800301ca 0xc411809b874e)) (q (w 0xa3c07880a28177 0x30c04c89c48147 0x182c40780a30476 0xc0c3308ba50c12) (w 0x1d0c36988370176 0x11417080890136 0x5600a800301ca 0x5400188411702)))) (q (q (q (w 0x212c1d58822802b 0x11600a8003026e 0x1f2044c3a91745 0x114044851d0082) (w 0x5600a8003026e 0x1062298b0f0b31 0xc52022c5690051 0xa2044c29f046e)) (q (w 0x10d44b3409992ce 0x2ee28d87228137 0x2c52061c1ad0bd1 0x35e25c83170856) (w 0xf2c00d83470051 0x118c30f8365077a 0x6e07880d108ca 0x5da071c55f13c1))) (q (q (w 0x1b8a072c4d109ba 0x2bc42a940eb8892 0x24c03740ed8022 0x147c06040118022) (w 0x29c0d040938e7e 0x10ec19540a78692 0x1c4c2ba882e8183 0x1962077c6890a76)) (q (w 0x20041df80f388e6 0xbc207ac7c10dbe 0x23c35940fd8912 0xd541d2892f175a) (w 0x33240a6818f0212 0x39625180e4811f 0x128c01689fb0051 0xa4385834481ff))))) (q (q (q (q (w 0x1c2082c645121a 0xf6a038ca23017e 0x26004811506e2 0x191a084ca1101ad) (w 0xf94548410b9332 0xac08e41119166 0x1cfa08ac37306d6 0x83403c411b83b2)) (q (w 0x476106881a80f3 0xc2208fc20d03c9 0x88439f4121841a 0x4ae111873e8253) (w 0x1cfa03bc0770e7d 0x8344f2412d91b6 0x4ee1068a38826f 0x2bea09fc20d14c9))) (q (q (w 0x8345844145841a 0x54659d873e828f 0x2a620a9c20d1739 0x8342d44155841a) (w 0x56e1068c5a82b3 0x1cfa0b1c20d03bd 0x834523416996c2 0x5c6597873e82df)) (q (w 0x1cfa0bdc3e30e7d 0x8340e1417f9282 0x63610686f0830f 0x2f620c7c20d1959) (w 0x93439f4193841a 0x686106863e833f 0x1cfa0ccc1990e7d 0x83416041a79332)))) (q (q (q (w 0x6ce106861a8353 0x2720ddc20d0519 0x834023409d841a 0x6fe11e873e808f) (w 0x1cfa0bbc20d02ed 0x834029419b8336 0x24e106809280a7 0x7b203ac0750e7d)) (q (w 0x83402a41c3841a 0x39610680e480ab 0x1cfa085c10b0e7d 0x9428341c99516) (w 0x75647c8b0c839f 0x16320ecc4d90051 0x128a022c4d5008a 0x22c20efc49f17e6))) (q (q (w 0x5437a41e58346 0x5cc043c08703d7 0x25820b9c0150df2 0x5ca0f6c14d152a) (w 0xe9c6574173990a 0x13f2043c08702e6 0x28441b586450252 0x268c0a18a670052)) (q (w 0x4044384173894e 0xe441280d51072 0x6441f88230226 0x21c0b98c8504fe) (w 0x48c1d781348073 0x19520b9c1ed088a 0x208c0438039029a 0x48c08987e28073))))))) (q (q (q (q (q (q (w 0x21c01c855d12f2 0x1fca01cccaf1046 0x42ff851d04ea 0xe409c89ad0ba6) (w 0x606a81010496 0x264c08b83ef09c1 0x2fc03880191422 0x7fc4128001015a)) (q (w 0x208c253803904fe 0x321441f8841010e 0x407388228003 0x8ac3994001990a) (w 0x32bc000411382ca 0x1c44b880188003 0x1c613f80ad017e 0x164051839b0209))) (q (q (w 0xb84189886b0c16 0x624385832a8147 0x28c154803b00ea 0xea401581ff00e2) (w 0x6bc420883f1046 0xee01c8c250002 0x2b405f84370031 0x202038c00104fe)) (q (w 0x199c2ac85950a5a 0x11bc23581e90b6e 0x182402080a1146e 0x5f40e988b90cf2) (w 0x174c407829f0536 0x1c440c88bf075a 0xb8401d80d50202 0x20fc42081af184a)))) (q (q (q (w 0xe4043857909ce 0x321465788230002 0x32140734001995e 0x60008823195e) (w 0x12c201cc9a30bad 0xcfc06d403b82da 0x259c4df80288083 0xe41b5871309e6)) (q (w 0x332420b4071894e 0x67c1e284fd030a 0x1cc2040c02b06d6 0x2da050c5030082) (w 0x303436280a38542 0x2863cb87030142 0x10628180410e39 0x1bd43c382290d6d))) (q (q (w 0xe404d80290082 0x50c01480810142 0x1dc412580390136 0x5ec0438001073a) (w 0xefc0d24041894e 0x1c0c3f987c7181a 0x21dc13a40818496 0x15b463f409b9072)) (q (w 0x1ad40e0858d0b1e 0x26c35a81c10132 0x2fc11489210532 0x1e1c0a886f50496) (w 0x10400c80710102 0xe4273827f073a 0x1dc40438001094e 0x11c566878c8083))))) (q (q (q (q (w 0xe43b880410a4a 0x32140438001094e 0x7642c74041978a 0xa6435b81c101c6) (w 0x6dc05f88bf17ae 0x1dc43dc87870dea 0x175c64286930fae 0x1041ce803b0032)) (q (w 0x2f1413f80870002 0x106642884a8077 0xec5e280478756 0x2fc59c403b8002) (w 0x1e32038c6ed0f0a 0x229c040c5251986 0x41d3803a810f 0xee16c8b548003))) (q (q (w 0x26615080b51241 0x200a050c5f30621 0x321437a40ad817e 0x205ac001000e) (w 0xca05bc0b5037a 0x2bb2019c36b0392 0x124c08784270ab6 0x2e9206ac7010032)) (q (w 0x35438181d50d02 0x6401986f3077e 0x1b1a019c70104fe 0xcc08a8c3503f6) (w 0x1c0448c86eb0dda 0x2dc05a8001000e 0xdcc026403384fe 0xce6428032816b)))) (q (q (q (w 0x1bd2047c08f17a9 0xcc0738001000e 0x10f45274033990a 0x6740ae8b06816f) (w 0xd7c44640d5887a 0x416660803281b7 0xca08bcb290065 0x147c3ff41518efa)) (q (w 0x284c5c387c082bb 0x107c08386bf1392 0x41e2498a4f016e 0x1b7c04185c71391) (w 0x147c151827f020e 0x200406d85488107 0x147c0de80190106 0xcc5b2827f0546))) (q (q (w 0x4141258001000e 0xcc0ae811702a2 0x2de05b80d48107 0x2de05b83a918d5) (w 0x214a06ac36b07b5 0x184c2fd85bf041e 0x127c0ac40db85c2 0x150c2a087c1020f)) (q (w 0x20045bd80db0cca 0x414125851f016e 0xcc5b282a302a2 0x20c0e78001000e) (w 0x20e019815d022e 0xec16140b79702 0x21442a082170aaa 0x182438f85fd0cba)))))) (q (q (q (q (q (w 0x127c3ea824b0ed6 0x20c3b880b702c6 0x22343eb403b8066 0x4161518317083e) (w 0x36c201866511fd 0x643eb888d1242 0x413f82a3020a 0x56a082c0330496)) (q (w 0x4143ea407380e6 0xe9c05b87710076 0x70c481403b8106 0x85c18782c905b2) (w 0x1ee412584e30426 0x184c2df88150b9a 0x17343dc81df0cca 0xcc0b1849f0f0e))) (q (q (w 0x20c01d8771039e 0x1ee205bc27f0002 0x19945e68541020e 0xa8c3eb855701b6) (w 0x2dc3c3824b039e 0x1f5401d80330ee2 0x2832019c083074e 0xcc0008007190a)) (q (w 0x14404b818e8077 0x5da013c4a3004e 0x96c191819709ca 0x564037856707b2) (w 0x9c251851f00d6 0x58c041c007141a 0x4019803b0946 0x20c642403b84fe)))) (q (q (q (w 0x1c0198a0d04fe 0x96c22540838002 0x13441eb8137032e 0x128c01680ff024e) (w 0x25e0038a0d190a 0x17f416182170501 0x1c1c30482470e3e 0x1f5c25882e1174a)) (q (w 0x128c3c382a30ee2 0x20c0038a0d190a 0x1f5401d80010066 0x6b43738820816f) (w 0xda401483530676 0x744fb813f00ca 0xb404b812707ae 0x321401380b701b2))) (q (q (w 0x128c0038a0d0076 0x9e019827f0002 0x1c1c037885715fd 0x14c0a5406f8946) (w 0x53402780051482 0x1bc025404f8946 0x12c43838011009e 0x2834642814d0946)) (q (w 0x9c01280eb000e 0x9fc00080330106 0x4fc22e809e8023 0x49c1eb801d13ee) (w 0x4406c802d012e 0x534012803b190a 0xcc50684a3004e 0x1e000827f000e))))) (q (q (q (q (w 0x62008c439062d 0x704588401d86c6 0xb600389a3004f 0xa2019c089071d) (w 0x1142c7403b866a 0x142c2d040458382 0x13e2b582f5004e 0x1322029c74b09f1)) (q (w 0x135419a86450256 0xdac0e4804d018a 0x9fc00380010242 0x5c40168bb080df) (w 0x1adc000800702d2 0x92c3c381b70146 0x44000402d8ee2 0x6dc05186b7000e))) (q (q (w 0x20e3b8824b0f0e 0x1ee4016849f003a 0x1dc437a824b00de 0x7613f812109ce) (w 0x147c03580730c8d 0x7142c540098012 0xb626b84c7098a 0x7600e877d1909)) (q (w 0x133c28288d90371 0x4003801d00d7 0x11451f82b6803b 0x13c012848501fa) (w 0xa5406f88bc809f 0x1be4d1856b004e 0x5c2039c9a30059 0x1bc0398bb10a3e)))) (q (q (q (w 0x1f4400e8001000e 0x1d8c0278c8a80df 0x13c0048c84809f 0x740128001000e) (w 0xfc37a400980de 0xefc28f8c85004b 0x1bc24f80090f72 0x139c3b887d10496)) (q (w 0x1c035801d039e 0xe4426540098002 0x15a00ec5e9129e 0x32f42c4804f89aa) (w 0x48c016801d0ad6 0x248c0b48400803b 0x142c247838502aa 0x13c09b401d803a))) (q (q (w 0x740ca817103fa 0x248c2858122805b 0x2634014404f997a 0x1a0c4bd81c50ad2) (w 0x5aa035c4d70246 0x123c02b8123004e 0x22037cb77009e 0x2a4000800700d6)) (q (w 0x1c016806f0012 0xb6004827f0002 0x2654035c5690655 0x1ca40038009005a) (w 0x3bc0ff80098012 0xb60008009000e 0xac1b5811f09f1 0x1ce0478c8a80df))))))))) (q (q (q (q (q (q (q (q (w 0x13448684bf144d 0x1c4c27c81c90252 0x24016851906d6 0x14640378001000e) (w 0x4cc22f402d8012 0x3bc01640898aea 0xb600080070012 0x724026812903e5)) (q (w 0xb41b484f9073e 0x1bc00488e70002 0x72a037c00911ce 0x5bc30c8a0b081a) (w 0xec429d8089190e 0xda4037818b1316 0x4003802d064e 0xd8c3e3402d8012))) (q (q (w 0x26c3dc406f8e06 0x1e1c03786f50113 0x92c13f801909ce 0x40437a408f893e) (w 0x127c01240979842 0xefc04b81d309ea 0x321412584e70f72 0x6401683610ee2)) (q (w 0x3214375402584fe 0x1bb42df89ea812f 0xefc0ef803f0cca 0x92c642806f0f72) (w 0x13e424f81d30ee2 0xedc00c802509e6 0x400384e704fe 0x960048519005a)))) (q (q (q (w 0x1be084812915cd 0x1bc04788e709e5 0x1dc41b380070002 0x3214004802d004a) (w 0x96012839f0082 0x20043e082e70df9 0x3304016c51f0f22 0x963be80248083)) (q (w 0x2f8c55082b50ded 0x26435b406f8382 0x6403787d70f0e 0x9fc22386890ee2) (w 0x400380250012 0x1a24037804a811f 0x1c0008025011e 0x1664005867e804b))) (q (q (w 0x1f5c37a82e1017e 0x11a43c387710f92 0xedc642804d0032 0x13e428781c909fe) (w 0x4273827f06d6 0x9408d8009000e 0x321404186f48017 0x92c044404b8016)) (q (w 0x1f5c37a827f0032 0x1dc43c3800b0012 0x2e3be8c850096 0x182432e8bf30f71) (w 0x1dc43c387d7146e 0x218c1138019093e 0x3bc2848cab088e 0x4003827f0016))))) (q (q (q (q (w 0x642005c0250012 0xac0e48c8500e6 0x4077877d06d6 0x2c0128009000e) (w 0x6dc0f280ca8097 0x6fc37a80e1017e 0x1dc408d81cf1096 0x92c3eb82e1190a)) (q (w 0x9400487870ee2 0x314a025c04b0016 0x80c29d8c9517de 0x32ac2a584b10756) (w 0x4003804b0efa 0x2c0a680250012 0x50409081c88017 0xdcc232849d009a))) (q (q (w 0x1e64416836b0246 0x155443c86ce804b 0xa843578bdf021e 0x12e3b480070532) (w 0x4e420580fb019d 0x16c304880f113e 0x10943508315002e 0x1abc11c80130b36)) (q (w 0x2442f0810f0d1e 0xe8425c80bf0096 0x1e043b487730e1a 0x943b783bf0012) (w 0x1c00587990032 0x1dec04b827f0002 0x11bc053821e8027 0x75c092803f08d6)))) (q (q (q (w 0x1e143768071077e 0x12e427387890f2e 0x943cc80190012 0x9fc00080070016) (w 0xea435240178496 0x20043e3870300f6 0x15e4273872f0fce 0x1c00580250012)) (q (w 0x4c00b827f0002 0x1ad408786d4807f 0x1b1a025c09b015a 0x1aa41df810f01e6) (w 0xfc04c804b0de6 0x943cc8019002e 0x9fc00080070016 0x4e64280130496))) (q (q (w 0x2401640179982 0x4003800b004a 0xb600b801304fe 0xb4089851f01e9) (w 0x2400980170496 0x2c01287990032 0x2613f8001000e 0xea436f815f0d3d)) (q (w 0x21464281130a3e 0x1c005800901ce 0xa2004c00b074e 0x1441ab85c3025a) (w 0x69c0bd8b6d01da 0x128c51081ff066e 0x400382cf0efa 0x362005c00904fe)))))) (q (q (q (q (q (w 0x128c167800b03fe 0x2413f8001000e 0x28742af82508017 0x2c267801f1042) (w 0x400380090946 0x1e369800184fe 0x2332004c00118cd 0x40038003190a)) (q (w 0x23343608c6e8007 0x13bc06b805900ee 0xca005c4a11442 0xb6c16e865f0c12) (w 0x279c05085f50e3e 0xe7c34e40138496 0x164c46887ab00f6 0xc00588cd0af2))) (q (q (w 0x1c004884d0496 0x428d87230fb6 0xa8402286bc802f 0x1c8c0098299002e) (w 0x164c25c851b0fb6 0xc00580190af2 0x1c004884d0496 0x4e00088cd04fe)) (q (w 0x30200bcc850fa2 0x1d401580f70532 0x233400980a50156 0x1c00184a1034e) (w 0x4e64280170002 0x233400a81731785 0x4e0008013190a 0x5e01580630215)))) (q (q (q (w 0x146c4c3810f0d79 0x26c3aa87ab002e 0x2c1148019015a 0x128413f88cd002a) (w 0x92c00981e7000e 0x32140008c67109a 0x2e0738bc2800f 0x32640008007190a)) (q (w 0x9bc28a40078002 0x413f88b30222 0x1ff41db4013800e 0x44264017867a) (w 0xb60008bc2804b 0x11040918389025d 0x4c2ae84a5015e 0xb400380010006))) (q (q (w 0xa64071832a8027 0x1fa019c10f0172 0x6c30f8627084a 0x1743d5889f01a2) (w 0x21ac45f860901f2 0x1a741508bbd0b3a 0x146c05d86bd19a2 0x6e0f382e111c2)) (q (w 0x1674078802f08c5 0x123400d86bf02c2 0x79c17083a10752 0x1e6400c80310066) (w 0xc466827f0da6 0x9401680090026 0x2e200dc001000e 0xc4019801b18e2))))) (q (q (q (q (w 0x233436987990032 0x24016800704fe 0x321400180010026 0x400580011932) (w 0xe0008c99190a 0x32140f54007874e 0x1d12004c003074e 0xc1d380090002)) (q (w 0x1140a187ee8013 0x64c28889d7038a 0x133c263818702a6 0x2c4c14c8bdc8017) (w 0x131c37b81a30ad6 0x133c01a84a102d2 0x6e0008b328027 0x22542fc84050d69))) (q (q (w 0x50c00c87710026 0x13dc0a48b510a22 0x107c1a88299056a 0x15ac13c861717ba) (w 0x13140bf832f0dee 0x413f84a10016 0xc00484cf006a 0x2e840c087708027)) (q (w 0x9fc00d84cf0026 0x1c00480030002 0xc00081d08027 0x145c5fa820a8037) (w 0x6644b283fd167e 0x1024078841f0c2e 0x17e42de862f138a 0x2c7c0d180bf039a)))) (q (q (q (w 0x133c25084c5065e 0x111c00c87710dea 0x4c00d80090a76 0x9613f80010006) (w 0x1a9c14c81c117c5 0x26437a80ad0142 0x3343b8824b0fae 0x64009839d004a)) (q (w 0x6c0018009088e 0x2c7a012c78704fe 0x3142016c1890306 0x10c17d82b9032a) (w 0x6c009800304fe 0x1bd2017c1790012 0x203c2fe8893183a 0x3343b883110c12))) (q (q (w 0x2f745308299005e 0xfcc21f83f707d6 0xe74258872b0abe 0xeac00c8787004a) (w 0x24009827f088e 0x26642801b0006 0x1d1400480470005 0x1984000c0070002)) (q (w 0x66c0d840039572 0x1e3a082b5197a 0x2ae4004c0010eb1 0x1c0358c808027) (w 0xe843a78c3500ae 0xefc3748015017a 0x4f408a80d90eae 0x4c00181bd0476))))))) (q (q (q (q (q (q (w 0x21cc27440078002 0x1d9c0ee84730c76 0x3643ab80bd000e 0x1d443748115002a) (w 0x8ec09e86cd0e9e 0x40098003037a 0x2ae40008c63190a 0x22001c00101d2)) (q (w 0xe55c8003074e 0xf40014007995e 0x4e00a86f5002a 0x1d8400ac51f0005) (w 0xc14009401b8002 0x12400140258012 0xa000c001004a 0xc14000402581ba))) (q (q (w 0x48400140018026 0x19141d280788027 0xac1b5804d018a 0x2c94290811c805f) (w 0xbc1db810906ce 0xc600a87d0805f 0x6ac5218b89052d 0x239400e8b9317e2)) (q (w 0x324323826106de 0x23402b804f002a 0x400383a10026 0xdac05a40158062) (w 0x760008013011a 0x7400180150081 0x1c00e80d90062 0x39c01840078062)))) (q (q (q (w 0x5244144007800e 0x273c1448325115a 0x562ae8aa310ce 0x1e00180071931) (w 0x1c01c88a70005 0x31c0408001094e 0x2e64253800302b2 0x1a242eb401d8006)) (q (w 0x152c46c85a68063 0x2c7c4ed85e90a26 0x28ec0a480310942 0x1d12019c4cf0ce6) (w 0xc00e803301de 0xd60008013000e 0x2cc46383ab0d29 0x1f5c63c82e10d6a))) (q (q (w 0x8ec20787710f0e 0xc00e8033088e 0xd40008013000e 0x148c12287be803b) (w 0xc40034025804a 0x2b3c25840338002 0x43398033094a 0x1a4c0004033800e)) (q (w 0x21c0634035800e 0x740198003006a 0xcc5cc80028067 0x15442af84b08067) (w 0xac016825707ae 0xfac4ea402d811a 0x19cc00a8ba106aa 0xb40128447099e))))) (q (q (q (q (w 0xc00e81bb0026 0x1bd400380010066 0x1a000c007074e 0x407380011432) (w 0x4182801a8003 0x2418280008007 0x2f8c1a78bdc8003 0x41d38002800f)) (q (w 0xed400681308003 0x2612980008007 0x2006c1db0001 0x4640004013909e) (w 0x6e0868000802b 0x200ec2fd0001 0xc0400040258c46 0xce1698000805b))) (q (q (w 0x201ac2cb0001 0x2a0c0004039859a 0xfe51e8000807b 0x2020cbb90001) (w 0x78c000404396fe 0x11e5968000808b 0x2024ca790001 0x9a4000404b8922)) (q (w 0x60818000809b 0x802027ccaf0049 0x146012804f0a4a 0x2c0202bc5250049) (w 0xa1202cc05f074e 0x2c415086a10426 0x9402a8c9880b7 0x1ae64c802480bb)))) (q (q (q (w 0x845818023028d 0x2c405f86bd0032 0x148c3c788fd0bee 0x9402e806b0016) (w 0x945ab84a100a2 0x92005c0251592 0x116c27c402184f6 0x3401f850d0002)) (q (w 0x9c550804d17e2 0x15da000c0630382 0x5c1db802f0072 0x2ca40124017804a) (w 0x2013c0310047 0x11a40294001890a 0x2fc4006803f0a1a 0x2a9c20f8b111542))) (q (q (w 0x1afc00087c1077e 0x16e4316851f00b6 0x29ec2e985d51172 0x600c80bf004a) (w 0x166c35f819d0fa1 0x147c658821b042a 0x5c01880270002 0x84028800b004a)) (q (w 0x1440de87868003 0x2c0128777006e 0x36000802100a2 0x9200bcb810045) (w 0x5c0108001006e 0x1dac1d387d4804f 0xbe53d880f0c12 0x1b415188910ed5)))))) (q (q (q (q (q (w 0x9c017805f0436 0x3400c80bf002e 0x2c01280210002 0x2b6428f80248003) (w 0x19c01240018002 0x1a841cf822e8017 0x9400883b70d7e 0x1a40d0400d8f22)) (q (w 0x6c1a08b730732 0x7fc03180d50312 0x1f42008c36b0056 0xefc31486df021e) (w 0x16c35f80110f82 0x203c45c85b90c12 0x6453d85d30baa 0x147c3c881b5001a))) (q (q (w 0x9464c800b004a 0x147c0b38cb08017 0x144000800b004a 0x17dc05881748017) (w 0xe7404a87870d86 0x940de8317088e 0x185a006c0510016 0x2a9c20f813b1406)) (q (w 0x7042c74011877e 0x1e142fb829910ea 0x133c34480ef0022 0x174c32f80bf004a) (w 0x4653d85d50c5a 0x2fc3c388150bed 0x6400883a70032 0x40058025001a)))) (q (q (q (w 0x2c012805900a2 0xeac00a800e8003 0xac48686b90682 0x296c0e3818c801b) (w 0x1d14012400f9606 0x400583a70023 0x45b280248003 0x2c0008b408017)) (q (w 0x456a804b0003 0xdbc0224001803a 0x563be80248017 0x4012851f00f9) (w 0x22c0004027802a 0x2864013402f804e 0xc50740398002 0xee409a4003829e))) (q (q (w 0xe401380030766 0x6016802f0002 0x4d400d89770699 0x406c84a312c2) (w 0x6e2928bca8007 0xcd41a980c30289 0x274438380470bb6 0x400e80250946)) (q (w 0xc941a08792804f 0x10400580470026 0x9e00084a3004e 0xd461e402f809e) (w 0x41d184b1193a 0x2f1c1d58b9a806b 0x7dc2ad8bf90dea 0xbc01a8031074e))))) (q (q (q (q (w 0xbe00e8025004e 0x42018ca170049 0xbc00085f1005e 0xd625181fe805f) (w 0x401780251932 0xe404980248073 0xeac34e40398002 0x1c14c8bc70a46)) (q (w 0x940dd83a3088e 0xc41d381a90002 0xe40dd84470ab6 0x1e000801d004a) (w 0x13a018c3d11399 0x43494039800e 0x1060038060807f 0xf1c069842b1669))) (q (q (w 0xe4000801d0962 0x85410d8aea8073 0x1aec15080458bee 0x940d480250a4a) (w 0x2b1c000801d0ab6 0x9400380410072 0x2c640324007803a 0xd41b5800d007a)) (q (w 0x3601580010946 0x4c0a287070075 0x4e000801d004a 0x1aac00481c70649) (w 0x141a085671042 0x12450e80058026 0x15405885f68013 0x740d986bd0ebe)))) (q (q (q (w 0x4e01285230002 0x148c35e80450ebd 0x3400580088073 0x156c5e380390946) (w 0x9428f81b50026 0x7400381f7005e 0x940d48001002e 0xc462540098002)) (q (w 0x1aec0588044801b 0x7dc01285250eba 0x740038009002e 0xc50b40078042) (w 0x2fe40038763004a 0xc6234009804a 0x240ab8763004a 0x1c012801b000e))) (q (q (w 0x401281a90012 0xcc3834003805a 0x9c01a400792ee 0x39401440098002) (w 0x128c003802513f6 0x1e00e80090002 0x4e01f8009809e 0xdac01e802b0019)) (q (w 0x2f1c580400d8002 0x9405f8787102a 0x24010800d0032 0x1c0128ac70026) (w 0x7841f44007803a 0x128c00f855f1442 0x260128caf0002 0x2401280370045)))))))) (q (q (q (w 0x946578001141a 0x2c0024009803a 0x128c024800f143a 0x240038001004a) (w 0x1402b87cc800b 0x404e4005803a 0x27c2003c3a7004a 0x14000832b0796)) (q (w 0x52002c005000e 0x1e002884b0756 0x1c23f836b0085 0x9404e800512c2) (w 0x144b080070766 0x44000c0030002 0x941d38c988007 0x1680030002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h55 h59 h61 h95 h96 h97 h103 h104
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2170,Z3593⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),Z2361,Z3881⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),Z2755,Z3979⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u98 Z1932 98) 104),(R (R Z3094 u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1169 95),Z2227,Z3666⟩,⟨(R Z484 u2 2),Z1400,Z2511,Z3915⟩,⟨Z668,(R u98 Z1735 98),(R u63 (R u55 Z2817 55) 63),Z4006⟩,⟨(R u82 (R Z916 u66 66) 82),(R u104 (R u103 Z2042 103) 104),(R (R Z3225 u125 125) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z221 65),Z1215,Z2266,Z3756⟩,⟨Z539,Z1447,Z2630,Z3937⟩,⟨(R u95 Z753 95),(R u103 Z1791 103),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨(R u18 Z983 18),Z2083,Z3341,Z4129⟩⟩,⟨⟨Z314,Z1286,(R Z2324 u111 111),Z3837⟩,⟨Z588,Z1504,Z2696,Z3958⟩,⟨Z794,Z1852,Z2995,Z4046⟩,⟨Z1065,Z2117,Z3493,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨(R u1 Z421 1),(R u95 Z1368 95),Z2365,Z3899⟩,⟨Z651,(R (R u95 Z1600 95) u96 96),Z2783,Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1943 98) 104),(R (R Z3118 u123 123) u128 128),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1184,Z2250,Z3716⟩,⟨Z498,Z1407,(R Z2539 u97 97),Z3919⟩,⟨Z694,(R u98 Z1740 98),Z2859,Z4010⟩,⟨Z950,(R u104 (R u103 Z2046 103) 104),Z3317,Z4116⟩⟩,⟨⟨(R u65 Z232 65),Z1236,Z2270,Z3771⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3942⟩,⟨(R u95 Z767 95),(R u34 Z1801 34),Z2948,Z4031⟩,⟨(R u82 Z1007 82),Z2094,Z3439,(R Z4133 u48 48)⟩⟩,⟨⟨(R u103 Z333 103),(R u18 Z1305 18),Z2329,Z3854⟩,⟨Z613,Z1514,(R u55 Z2703 55),Z3964⟩,⟨Z810,Z1886,Z3003,(R Z4050 u96 96)⟩,⟨(R u18 Z1077 18),(R u34 Z2137 34),Z3524,Z4152⟩⟩⟩,⟨⟨⟨Z88,(R u55 Z1133 55),Z2205,Z3618⟩,⟨(R u65 Z443 65),(R u95 Z1378 95),Z2370,(R Z3903 u96 96)⟩,⟨Z657,(R (R Z1629 u31 31) u64 64),Z2793,(R Z3988 u96 96)⟩,⟨(R u82 Z902 82),(R u104 (R u103 Z1985 103) 104),(R Z3123 u128 128),(R Z4075 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z1196,Z2255,Z3724⟩,⟨Z518,Z1429,(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨Z720,(R Z1769 u39 39),(R (R Z2885 u40 40) u64 64),Z4016⟩,⟨Z962,(R u104 Z2053 104),Z3324,Z4120⟩⟩,⟨⟨(R u65 Z239 65),Z1265,(R (R Z2299 u47 47) u61 61),Z3816⟩,⟨Z554,(R u95 Z1484 95),Z2679,(R Z3946 u96 96)⟩,⟨Z779,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨(R u82 Z1012 82),Z2102,Z3460,(R Z4137 u48 48)⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1323 82),Z2338,Z3864⟩,⟨Z618,Z1535,Z2745,Z3970⟩,⟨Z818,Z1898,Z3013,(R Z4056 u48 48)⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3559,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u55 Z1145 55),(R Z2220 u123 123),Z3639⟩,⟨(R u65 Z450 65),Z1394,Z2377,Z3911⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),Z2805,Z3998⟩,⟨(R u82 Z909 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R u1 Z206 1),Z1202,Z2259,Z3739⟩,⟨Z525,(R Z1441 u96 96),Z2594,Z3933⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R (R Z2907 u119 119) u128 128),Z4020⟩,⟨Z969,(R u104 Z2057 104),Z3333,(R Z4124 u48 48)⟩⟩,⟨⟨Z300,Z1280,Z2309,Z3824⟩,⟨Z560,Z1500,Z2690,Z3954⟩,⟨Z785,(R u104 (R u98 Z1838 98) 104),Z2989,(R Z4041 u48 48)⟩,⟨Z1053,(R Z2112 u97 97),Z3467,Z4142⟩⟩,⟨⟨Z347,(R u82 Z1332 82),Z2356,Z3874⟩,⟨Z630,(R Z1547 u96 96),(R (R Z2750 u119 119) u125 125),Z3975⟩,⟨(R Z828 u96 96),(R u34 Z1912 34),Z3071,Z4060⟩,⟨(R u18 Z1095 18),(R u98 Z2160 98),Z3578,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),Z2174,Z3595⟩,⟨(R u1 Z408 1),(R (R Z1364 u31 31) u59 59),Z2362,Z3895⟩,⟨Z645,(R u127 (R u95 Z1597 95) 127),Z2776,Z3980⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1172 95),Z2231,Z3670⟩,⟨Z486,Z1401,Z2525,Z3916⟩,⟨Z670,(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),Z4007⟩,⟨Z917,(R u104 (R u103 Z2043 103) 104),(R (R Z3226 u125 125) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z225 65),(R Z1229 u96 96),Z2267,Z3763⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2636,Z3938⟩,⟨(R u95 Z756 95),Z1792,(R (R Z2935 u59 59) u61 61),Z4028⟩,⟨(R u82 Z997 82),Z2089,Z3352,Z4130⟩⟩,⟨⟨Z317,Z1287,(R (R Z2325 u111 111) u125 125),Z3840⟩,⟨Z590,Z1509,Z2697,Z3960⟩,⟨Z805,(R Z1875 u39 39),Z2997,Z4047⟩,⟨Z1069,(R u34 Z2119 34),Z3496,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1121 82),(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨(R u1 Z423 1),Z1370,Z2367,Z3900⟩,⟨Z653,Z1617,Z2787,Z3984⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1944 98) 104),(R (R Z3119 u123 123) u128 128),(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,Z2252,Z3718⟩,⟨(R Z510 u66 66),Z1412,(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨Z695,(R u98 Z1742 98),(R u55 Z2860 55),Z4012⟩,⟨Z952,(R u104 (R u103 Z2047 103) 104),Z3318,Z4117⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2271,Z3773⟩,⟨Z547,(R u95 Z1474 95),(R (R Z2646 u119 119) u123 123),Z3943⟩,⟨(R Z772 u111 111),(R u34 Z1813 34),Z2958,Z4032⟩,⟨(R u82 Z1009 82),Z2096,Z3452,(R Z4134 u48 48)⟩⟩,⟨⟨(R u103 Z335 103),(R u18 Z1306 18),Z2335,Z3858⟩,⟨Z614,Z1516,(R u55 Z2704 55),Z3965⟩,⟨Z812,(R u103 Z1892 103),Z3004,Z4051⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3525,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u55 Z1136 55),Z2211,Z3619⟩,⟨(R u65 Z446 65),(R u95 Z1379 95),Z2371,Z3907⟩,⟨Z658,(R (R Z1630 u31 31) u64 64),Z2794,Z3991⟩,⟨(R u82 Z903 82),(R u104 (R u103 Z1988 103) 104),Z3177,(R Z4076 u96 96)⟩⟩,⟨⟨Z194,Z1197,Z2256,Z3733⟩,⟨Z519,Z1430,(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨Z722,(R u103 Z1777 103),(R u104 Z2897 104),Z4017⟩,⟨Z963,(R u104 Z2054 104),Z3325,Z4121⟩⟩,⟨⟨Z262,Z1268,(R (R Z2300 u47 47) u61 61),Z3817⟩,⟨Z556,(R u95 Z1485 95),Z2680,Z3950⟩,⟨Z780,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z1023,Z2103,Z3462,(R Z4138 u48 48)⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1325 82),Z2339,Z3866⟩,⟨Z621,Z1536,(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨Z821,(R Z1903 u97 97),Z3015,Z4057⟩,⟨(R u18 Z1088 18),(R u98 Z2154 98),Z3572,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u55 Z1148 55),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨(R u65 Z452 65),Z1395,Z2381,Z3912⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2808 55) 63),(R Z3999 u48 48)⟩,⟨(R u82 Z910 82),(R u104 (R u103 Z2039 103) 104),Z3222,Z4083⟩⟩,⟨⟨(R u1 Z207 1),Z1205,Z2261,Z3741⟩,⟨Z529,(R Z1442 u96 96),(R u55 Z2606 55),Z3934⟩,⟨(R (R Z748 u31 31) u47 47),Z1782,Z2912,Z4023⟩,⟨(R u18 Z974 18),(R u104 Z2063 104),Z3335,Z4126⟩⟩,⟨⟨Z302,Z1282,Z2311,Z3829⟩,⟨Z562,Z1501,Z2691,Z3955⟩,⟨Z788,(R u98 Z1839 98),Z2991,Z4043⟩,⟨Z1058,(R Z2114 u97 97),Z3488,Z4143⟩⟩,⟨⟨Z353,(R u82 Z1334 82),Z2357,Z3875⟩,⟨Z631,(R Z1548 u96 96),(R Z2751 u125 125),Z3976⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3085,Z4061⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3579,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),Z3596⟩,⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),Z2363,Z3896⟩,⟨Z646,(R u127 (R u95 Z1598 95) 127),Z2781,Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3111,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1178 u119 119),Z2232,Z3671⟩,⟨Z489,Z1403,(R Z2537 u97 97),Z3917⟩,⟨Z671,(R u98 Z1737 98),(R u63 (R u55 Z2824 55) 63),Z4008⟩,⟨Z935,(R u104 (R u103 Z2044 103) 104),(R (R Z3227 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u65 Z227 65),(R Z1234 u96 96),Z2268,Z3765⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3939⟩,⟨Z761,(R Z1796 u97 97),(R (R Z2938 u59 59) u61 61),Z4029⟩,⟨(R u82 Z998 82),Z2091,Z3385,Z4131⟩⟩,⟨⟨(R Z323 u39 39),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3841⟩,⟨Z597,Z1510,Z2699,Z3962⟩,⟨Z807,(R u103 Z1880 103),Z2998,Z4048⟩,⟨Z1070,(R u34 Z2125 34),Z3505,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,Z2198,Z3616⟩,⟨(R u65 Z440 65),(R u95 Z1372 95),Z2368,Z3901⟩,⟨Z654,(R Z1627 u31 31),Z2788,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),(R Z4073 u96 96)⟩⟩,⟨⟨(R Z164 u2 2),Z1191,Z2253,Z3719⟩,⟨Z512,Z1413,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z700,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2863 55),Z4013⟩,⟨Z953,(R u104 Z2051 104),Z3319,Z4118⟩⟩,⟨⟨(R u65 Z237 65),Z1256,Z2276,Z3774⟩,⟨Z548,(R u95 Z1476 95),Z2647,Z3944⟩,⟨Z777,(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125),Z4033⟩,⟨(R u82 Z1010 82),Z2097,Z3456,(R Z4135 u48 48)⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1316 82),Z2336,Z3860⟩,⟨Z616,Z1532,(R u55 Z2712 55),(R Z3966 u96 96)⟩,⟨Z814,(R u103 Z1893 103),Z3007,Z4054⟩,⟨(R u18 Z1082 18),(R u98 Z2148 98),Z3546,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1139 55),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨(R u65 Z447 65),(R u95 Z1384 95),Z2374,Z3908⟩,⟨Z659,(R (R Z1631 u31 31) u64 64),Z2802,Z3995⟩,⟨(R u82 Z906 82),(R u104 (R u103 Z1991 103) 104),(R (R Z3199 u61 61) u64 64),(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1199,Z2257,Z3735⟩,⟨Z522,Z1436,(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨Z723,(R u103 Z1778 103),(R u104 Z2901 104),Z4018⟩,⟨Z964,(R u104 Z2055 104),Z3327,Z4122⟩⟩,⟨⟨Z275,Z1271,(R (R Z2302 u47 47) u61 61),Z3821⟩,⟨Z558,(R u95 Z1487 95),Z2681,Z3951⟩,⟨Z782,(R u104 (R u98 Z1836 98) 104),Z2965,Z4039⟩,⟨Z1038,Z2106,Z3463,(R Z4139 u48 48)⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1328 82),(R Z2351 u48 48),Z3868⟩,⟨Z622,Z1545,(R (R Z2748 u119 119) u125 125),(R Z3972 u48 48)⟩,⟨(R Z824 u96 96),(R u34 Z1910 34),Z3016,Z4058⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3574,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1157 95),(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨Z455,Z1398,(R (R Z2484 u111 111) u128 128),Z3913⟩,⟨Z665,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2811 55) 63),(R Z4000 u48 48)⟩,⟨(R u82 Z912 82),(R u104 (R u103 Z2040 103) 104),Z3223,(R Z4085 u48 48)⟩⟩,⟨⟨(R u1 Z211 1),Z1211,Z2262,Z3745⟩,⟨Z530,(R Z1443 u96 96),(R u55 Z2607 55),Z3935⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1789 103),Z2922,Z4024⟩,⟨(R u18 Z981 18),Z2064,Z3337,Z4127⟩⟩,⟨⟨Z305,Z1283,Z2320,Z3833⟩,⟨Z564,Z1502,Z2692,Z3956⟩,⟨Z789,(R u98 Z1840 98),Z2992,Z4044⟩,⟨Z1059,(R Z2115 u97 97),Z3489,Z4144⟩⟩,⟨⟨(R u104 Z399 104),Z1337,Z2358,Z3876⟩,⟨Z632,(R u127 (R u95 Z1592 95) 127),(R (R Z2752 u119 119) u125 125),Z3977⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3087,Z4062⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3589,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1119 82),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨(R u1 Z414 1),(R (R Z1367 u31 31) u59 59),Z2364,Z3897⟩,⟨Z648,(R u127 (R u95 Z1599 95) 127),Z2782,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1942 98) 104),Z3117,(R (R Z4070 u48 48) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2233,Z3706⟩,⟨Z492,Z1404,(R Z2538 u97 97),Z3918⟩,⟨Z690,(R u98 Z1739 98),(R u55 (R Z2829 u39 39) 55),Z4009⟩,⟨Z940,(R u104 (R u103 Z2045 103) 104),(R Z3229 u128 128),(R Z4115 u48 48)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2269,Z3769⟩,⟨Z545,(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨(R u95 Z762 95),Z1799,Z2947,Z4030⟩,⟨(R u82 Z1000 82),Z2093,Z3417,Z4132⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3849⟩,⟨Z612,Z1513,Z2700,Z3963⟩,⟨Z808,(R u103 Z1881 103),Z3001,Z4049⟩,⟨Z1076,(R u34 Z2128 34),Z3521,Z4151⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1130,Z2200,Z3617⟩,⟨(R u65 Z441 65),(R u95 Z1373 95),Z2369,Z3902⟩,⟨Z656,(R (R Z1628 u31 31) u64 64),Z2789,(R Z3987 u96 96)⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),(R Z4074 u96 96)⟩⟩,⟨⟨Z172,Z1192,Z2254,Z3722⟩,⟨Z513,Z1424,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z719,Z1746,(R u55 Z2866 55),Z4015⟩,⟨Z961,(R u104 Z2052 104),Z3321,Z4119⟩⟩,⟨⟨(R u65 Z238 65),Z1260,(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z551,Z1478,Z2678,Z3945⟩,⟨Z778,(R u104 (R u98 Z1826 98) 104),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨(R u82 Z1011 82),Z2100,Z3458,(R Z4136 u48 48)⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1319 82),Z2337,Z3861⟩,⟨Z617,Z1533,Z2736,Z3967⟩,⟨Z816,(R u103 Z1894 103),Z3010,Z4055⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3547,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1142 55),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),Z2375,(R Z3909 u48 48)⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),Z2804,Z3996⟩,⟨(R u82 Z907 82),(R u103 Z1997 103),(R (R Z3200 u61 61) u64 64),(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z200 1),Z1200,Z2258,Z3737⟩,⟨Z524,Z1440,(R u98 (R u82 Z2587 82) 98),(R Z3931 u48 48)⟩,⟨Z724,Z1780,(R u104 Z2904 104),(R Z4019 u96 96)⟩,⟨Z967,(R u104 Z2056 104),Z3328,Z4123⟩⟩,⟨⟨(R Z296 u66 66),Z1277,Z2307,Z3823⟩,⟨Z559,(R Z1498 u125 125),Z2682,(R Z3952 u48 48)⟩,⟨Z783,(R u104 (R u98 Z1837 98) 104),Z2966,Z4040⟩,⟨Z1046,Z2109,Z3465,(R Z4140 u48 48)⟩⟩,⟨⟨(R u103 Z346 103),(R u82 Z1329 82),(R Z2355 u48 48),Z3873⟩,⟨Z628,Z1546,(R Z2749 u119 119),Z3974⟩,⟨(R Z827 u96 96),(R u34 Z1911 34),Z3017,Z4059⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3575,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u95 Z1166 95),Z2223,Z3651⟩,⟨Z459,Z1399,Z2488,Z3914⟩,⟨Z667,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),Z4004⟩,⟨(R u82 Z914 82),(R u104 (R u103 Z2041 103) 104),(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨(R u1 Z213 1),Z1212,Z2265,Z3746⟩,⟨Z531,(R Z1445 u96 96),Z2623,Z3936⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1790 103),(R (R Z2933 u59 59) u61 61),(R Z4025 u48 48)⟩,⟨(R u18 Z982 18),Z2076,Z3339,Z4128⟩⟩,⟨⟨Z308,Z1285,(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨Z584,Z1503,Z2693,Z3957⟩,⟨Z791,(R u98 Z1841 98),Z2994,Z4045⟩,⟨Z1064,(R Z2116 u97 97),Z3491,Z4145⟩⟩,⟨⟨Z400,Z1341,Z2359,Z3879⟩,⟨Z633,(R u127 (R u95 Z1594 95) 127),Z2753,Z3978⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1929 u40 40),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨(R u82 Z1109 82),Z2166,Z3591,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
