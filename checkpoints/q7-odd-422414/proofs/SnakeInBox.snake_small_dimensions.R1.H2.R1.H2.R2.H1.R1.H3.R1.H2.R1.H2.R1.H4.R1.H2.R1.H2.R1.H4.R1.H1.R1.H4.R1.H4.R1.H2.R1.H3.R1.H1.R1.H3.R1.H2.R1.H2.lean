import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1966192) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 13758980237) (lf 958549)) (node (lf 81605370723237347941498886) (lf 62126769446929) (lf 119860996235410) (lf 3522833)) (node (lf 10671546503) (lf 11584834534455804051482) (lf 53332555817045) (lf 3244363)) (node (lf 10551960982613777367054) (lf 1745097) (lf 7584161865) (lf 3359103))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 114912858300559) (lf 1693423836420833336)) (node (lf 7600770206283894702214) (lf 8855234388183685070992) (lf 16443482325) (lf 3326245)) (node (lf 32437539397651) (lf 35738222026781) (lf 123709890978005) (lf 3244381)) (node (lf 12953297049) (lf 7047094345) (lf 15839617194) (lf 123154966773776))) (node (node (lf 1812062219) (lf 1433647) (lf 62127843418129) (lf 1139544861982818492)) (node (lf 5570224147) (lf 12416622771) (lf 6510288969) (lf 3309875)) (node (lf 120407060603027) (lf 106115557187757) (lf 8265136760400524181660) (lf 3457387)) (node (lf 1482921) (lf 58829979639883) (lf 139104127639757) (lf 102265050841116))) (node (node (lf 774704907479523466) (lf 96768768688270) (lf 132505178579089) (lf 3187075)) (node (lf 46732801122323) (lf 4362543129) (lf 12765570287955625001034) (lf 3440961)) (node (lf 51131384569877) (lf 4228341807) (lf 12987084341976316444752) (lf 3473779)) (node (lf 7046832169) (lf 981897982156300426) (lf 13577380161131920359472) (lf 131951999451166)))) (node (node (node (node (lf 9799024774) (lf 119859250413626) (lf 9799024774) (lf 9799024774)) (lf 10994736881380184383498) (lf 15906480269) (lf 8389566517)) (node (lf 113809185431687) (lf 132503030849709) (lf 7852433491) (lf 3375389)) (node (lf 48929945346057) (lf 103916399648939) (lf 51133398294557) (lf 3457359)) (node (lf 87421510402190) (lf 5302198343) (lf 7584161865) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 123159932829786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 936862535504150670) (lf 68726792364093)) (node (lf 26939175854093) (lf 3959857203) (lf 1777875) (lf 3162411)) (node (lf 32437673615379) (lf 68723570860077) (lf 139103053766869) (lf 3408225)) (node (lf 15101075613) (lf 15638012103) (lf 68727060930667) (lf 85772107743256))) (node (node (lf 5033385995) (lf 25841409253391) (lf 62128917192721) (lf 210015311609918)) (node (lf 10403094675) (lf 12685090997) (lf 15101272277) (lf 3359035)) (node (lf 102815008776339) (lf 139100906021045) (lf 6510338127) (lf 3309933)) (node (lf 3154452519) (lf 12175256455500821782538) (lf 139104127393965) (lf 123155772080156))) (node (node (lf 17043571204107) (lf 35737416622125) (lf 8265082710607389065360) (lf 3293443)) (node (lf 117108257235091) (lf 106115288604825) (lf 12765570287405265141786) (lf 3547567)) (node (lf 10478164998020038606868) (lf 1581121) (lf 123709823844560) (lf 3424633)) (node (lf 15637749927) (lf 1679437) (lf 132506990739664) (lf 105564793733166)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 44535523139599) (lf 16913440948)) (node (lf 96217938911371) (lf 106114751783057) (lf 7852499029) (lf 3473695)) (node (lf 12416393353) (lf 846779546229620890) (lf 68725987057749) (lf 3277139)) (node (lf 15100797085) (lf 113812943986823) (lf 15638003880) (lf 85771570872336))) (node (node (node (lf 110511187370119) (lf 128657893703776) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 1712209) (lf 14020102025498287898684)) (node (lf 10035389090457605750796) (lf 102816485367955) (lf 1728711) (lf 3359023)) (node (lf 50031738740763) (lf 68723839311917) (lf 139103053766813) (lf 3514795)) (node (lf 15101075601) (lf 14027399305) (lf 68727060930637) (lf 113259898847256))) (node (node (lf 11476787339) (lf 11142112670088899641358) (lf 114912858316945) (lf 8658067521)) (node (lf 12013723795) (lf 16443154581) (lf 14564270233) (lf 3522875)) (node (lf 120409073901723) (lf 139101174472877) (lf 6375989279) (lf 3408241)) (node (lf 95668787273862) (lf 129206509478091) (lf 1135039063399170220) (lf 95668115193886))) (node (node (lf 25840603766799) (lf 62126769446959) (lf 6107603027) (lf 3449251)) (node (lf 17044108140563) (lf 101716906541208) (lf 120410684874907) (lf 3260741)) (node (lf 14832345237) (lf 11806492703664705568816) (lf 7047012391) (lf 3219847)) (node (lf 12416524425) (lf 5167996941) (lf 7852417075) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 128655746220096) (lf 9597689991) (lf 9597689991)) (lf 837765199746654346) (lf 12322848423588720623630) (lf 7852466233)) (node (lf 113810124955783) (lf 106114751733905) (lf 16443416787) (lf 3195173)) (node (lf 17044376608787) (lf 102816283967642) (lf 68725987057693) (lf 3391835)) (node (lf 12953313425) (lf 1646665) (lf 1630362445917274154) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 138554169589866) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 53331750412305) (lf 139104597409980)) (node (lf 7674638247921714299016) (lf 4094107701) (lf 1777753) (lf 3522863)) (node (lf 87421711769739) (lf 95507501207548606221221916) (lf 123709890863261) (lf 3457383)) (node (lf 1008911880251736208) (lf 1663051) (lf 13429788193594314162220) (lf 138548666662936))) (node (node (lf 13624500363) (lf 97318524477583) (lf 132506252353743) (lf 8657969249)) (node (lf 14161436819) (lf 4362543157) (lf 1794139) (lf 3277119)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 106390194929471084095537232) (lf 3506545)) (node (lf 3288670247) (lf 120410416439435) (lf 62129454063665) (lf 113260301500446))) (node (node (lf 43432789794827) (lf 62125695672337) (lf 14698586323) (lf 3383707)) (node (lf 10268893331) (lf 33539064487963) (lf 120960977551514) (lf 3342663)) (node (lf 10551816850382935736334) (lf 12953526449) (lf 196819561267238) (lf 3441021)) (node (lf 1400875) (lf 7315628109) (lf 203417436438578) (lf 1687630))))) (node (node (node (node (node (lf 1138823) (lf 2064508) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 14832771277) (lf 958517)) (node (lf 96216999387275) (lf 91880723694654925561987088) (lf 1744981) (lf 3211543)) (node (lf 711652314142883974) (lf 11584834534455803985946) (lf 53332555817037) (lf 3342667)) (node (lf 10671579287) (lf 1745101) (lf 7584161833) (lf 3383707))) (node (node (node (lf 13355835527) (lf 128656685744206) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 114912858267791) (lf 1693423835615526968)) (node (lf 7600842263877932630150) (lf 8855301943827363070096) (lf 16443416725) (lf 3162407)) (node (lf 50029725442067) (lf 68723839311931) (lf 123709890977997) (lf 3211615)) (node (lf 15100780697) (lf 99135754527527676485877768) (lf 129758144315562) (lf 128652524994576))) (node (node (lf 2885804043) (lf 26941189349415) (lf 62128917192777) (lf 1056863)) (node (lf 3422773267) (lf 12685058227) (lf 53332287234073) (lf 3326259)) (node (lf 102814874558603) (lf 106115557187741) (lf 9298154428528259072156) (lf 3506539)) (node (lf 1482925) (lf 50033081278475) (lf 139104127639725) (lf 105563585773596))) (node (node (lf 918828891648401546) (lf 96768768655502) (lf 132506252353737) (lf 3195139)) (node (lf 29139004497941) (lf 3825541145) (lf 12765570287955625000986) (lf 3473729)) (node (lf 51131384569869) (lf 4228341791) (lf 15101305049) (lf 3252619)) (node (lf 7046897705) (lf 1053955576194228362) (lf 132507057856721) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 8707854109071898132620) (lf 7852433461)) (node (lf 96217938927759) (lf 106114751783081) (lf 5704933397) (lf 3490077)) (node (lf 48932092846103) (lf 103916399648923) (lf 68725718605901) (lf 3490127)) (node (lf 10671595673) (lf 5302181895) (lf 7584161833) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 128657491050586) (lf 13745036271623) (lf 13745036271623)) (lf 3288702989) (lf 114363102478478) (lf 14020102025498824900700)) (node (lf 44531361898509) (lf 3557187603) (lf 1777863) (lf 3244331)) (node (lf 50029859659795) (lf 68723570860061) (lf 121510733455517) (lf 3440993)) (node (lf 12953264273) (lf 13490512009) (lf 62129722712109) (lf 86871619387416))) (node (node (lf 5033517067) (lf 11142112670088899674150) (lf 101553901283135817486237712) (lf 1056893)) (node (lf 12013707411) (lf 16443187381) (lf 14564368537) (lf 3391803)) (node (lf 120407194820755) (lf 139100906021037) (lf 6510338079) (lf 3342701)) (node (lf 3154436103) (lf 12175328513094859710474) (lf 1135039063399416012) (lf 128653330300956))) (node (node (lf 43431850270731) (lf 62125695688749) (lf 8855378520966094717072) (lf 3326211)) (node (lf 954848893111279762) (lf 864792845361676440) (lf 121510733439179) (lf 3178821)) (node (lf 10478164998020038606860) (lf 35738222010417) (lf 876643) (lf 3449251)) (node (lf 12416589993) (lf 5436448843) (lf 132506990739632) (lf 113261375242286)))) (node (node (node (node (lf 2617434119) (lf 113262583201856) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 44535523106831) (lf 16443408564)) (node (lf 113810124955787) (lf 132504104607919) (lf 102762974726248130400632852) (lf 3490079)) (node (lf 14564139161) (lf 103366643826858) (lf 53332555767837) (lf 3342675)) (node (lf 10671562897) (lf 13490512007) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 53331750412365) (lf 139104664527069)) (node (lf 11879456911) (lf 12081062034) (lf 1728663) (lf 3408175)) (node (lf 85231410240267290920763402) (lf 68723839311901) (lf 139103322218709) (lf 3539297)) (node (lf 864778000343957648) (lf 15638143177) (lf 68727060930605) (lf 119856968712216))) (node (node (lf 13624270987) (lf 11142112669538808283150) (lf 123709085573321) (lf 1056881)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 123709622493337) (lf 3244349)) (node (lf 120409073868947) (lf 139101174472861) (lf 12913153249393756454942) (lf 3441009)) (node (lf 11678318759) (lf 129207314784459) (lf 1974385) (lf 1294366))) (node (node (lf 43432789811215) (lf 62125695688721) (lf 5704933395) (lf 3482023)) (node (lf 17044108140551) (lf 105565532782744) (lf 120960977617098) (lf 3293509)) (node (lf 14832607389) (lf 11806492703664571351088) (lf 6644359207) (lf 3375485)) (node (lf 15637881001) (lf 6241787981) (lf 6644457523) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 12322848423588720590862) (lf 7047159865)) (node (lf 113811198697607) (lf 132504104607913) (lf 14295916693) (lf 3227941)) (node (lf 17044376608779) (lf 1548349) (lf 68725718556701) (lf 3473755)) (node (lf 15100797073) (lf 5973286983) (lf 1630361895557480490) (lf 105562780467216))) (node (node (node (lf 900812294652559497) (lf 138554572243056) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 62127843434513) (lf 139104597278908)) (node (lf 1204243) (lf 3825639445) (lf 6510288981) (lf 3211569)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3359083)) (node (lf 1008911880117485712) (lf 50033081294923) (lf 139104396091627) (lf 86871887822876))) (node (node (lf 15944059559947) (lf 96218744414351) (lf 123709085573265) (lf 8657969217)) (node (lf 7748434236364146507923) (lf 3825639449) (lf 51133398278219) (lf 3350935)) (node (lf 8043618171440365453450) (lf 4362592315) (lf 12987084341976450695256) (lf 3359091)) (node (lf 3825541159) (lf 129206509461643) (lf 13577380161132188991568) (lf 119857371365406))) (node (node (lf 25840603750407) (lf 35737416572945) (lf 14295916691) (lf 3211535)) (node (lf 10671562903) (lf 33539064422427) (lf 990912328639266970) (lf 3424585)) (node (lf 10551960965571011592206) (lf 106115490054320) (lf 196819158614054) (lf 3473789)) (node (lf 58827026571307) (lf 14027432139) (lf 203416228479026) (lf 1785946))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 10994520702001000833034) (lf 15906513101) (lf 8389566549)) (node (lf 87420906365063) (lf 91882494582086001678942224) (lf 5973385299) (lf 3522841)) (node (lf 1253401) (lf 11584825526706189451290) (lf 68725987057755) (lf 3359055)) (node (lf 10671579279) (lf 14228750536) (lf 860233) (lf 3408255))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (lf 3020251149) (lf 113813078204559) (lf 2072701)) (node (lf 7600842271574514024582) (lf 1466419) (lf 9003002018649834406036) (lf 3211559)) (node (lf 50029725442059) (lf 33539064504349) (lf 139103322218715) (lf 3318163)) (node (lf 12953297041) (lf 14027399367) (lf 15772237994) (lf 131951059927056))) (node (node (lf 5033287691) (lf 26941189349391) (lf 53331750363153) (lf 1056831)) (node (lf 5570256915) (lf 12148170901) (lf 6510288921) (lf 3391797)) (node (lf 120407060603019) (lf 139101174472891) (lf 9298167940976408625308) (lf 3178861)) (node (lf 12081004712) (lf 58829174300683) (lf 139104396091597) (lf 113260167282716))) (node (node (lf 918828892453707914) (lf 96218677297294) (lf 132505178546321) (lf 3227907)) (node (lf 46731190542357) (lf 11511056563710483300376) (lf 12765570287955624935450) (lf 3506497)) (node (lf 10478020865789331144716) (lf 4228243487) (lf 15101305041) (lf 3375481)) (node (lf 11879653543) (lf 1053962173263995018) (lf 132507057856689) (lf 1425454)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 1695823) (lf 139104664330421)) (node (lf 113810124972175) (lf 97318524493969) (lf 6241853525) (lf 3522845)) (node (lf 10330573028832560971784) (lf 103916399583387) (lf 51133398229021) (lf 3539279)) (node (lf 10671595665) (lf 1468216364308684806) (lf 132506789159081) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 131956025983066) (lf 40133852274697) (lf 40133852274697)) (lf 7315267629) (lf 114363102445710) (lf 14020102025498824900668)) (node (lf 10035244958226898321416) (lf 3959840787) (lf 14564253847) (lf 3309867)) (node (lf 32437673615371) (lf 68723839311925) (lf 139103053766861) (lf 3473761)) (node (lf 15100747921) (lf 14564335817) (lf 68726792478797) (lf 1245208))) (node (node (lf 13624254603) (lf 11142049619144025096206) (lf 123709085573325) (lf 8658067569)) (node (lf 14161191059) (lf 12685058197) (lf 15101272265) (lf 3473723)) (node (lf 102815008776331) (lf 139100906021021) (lf 6376087631) (lf 3285391)) (node (lf 1324083581899038726) (lf 12175328519691929477130) (lf 1080994218401956012) (lf 131951865233436))) (node (node (lf 17043571204103) (lf 35737416622121) (lf 8855446076609772716176) (lf 3350935)) (node (lf 954862087519248530) (lf 105565532881064) (lf 121510733439131) (lf 3195205)) (node (lf 12684861595) (lf 11806492703664705601592) (lf 7047241799) (lf 3539321)) (node (lf 11879653513) (lf 6241755211) (lf 132506990543024) (lf 119858445107246)))) (node (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 43435743043599) (lf 7852597337)) (node (lf 113811198697611) (lf 132503030849681) (lf 14564368595) (lf 3522847)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 68725987057741) (lf 3391829)) (node (lf 12953313433) (lf 13893165191) (lf 1630362445917470794) (lf 95667175669776))) (node (node (node (lf 756688309946753158) (lf 138553498501216) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992683) (lf 53331750412361) (lf 139104127525053)) (node (lf 14026940559) (lf 1482805) (lf 1630359) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 68723570810909) (lf 123709890928797) (lf 3359079)) (node (lf 1008893188419813520) (lf 15638012041) (lf 13429734148749316948012) (lf 128653061865496))) (node (node (lf 11476885643) (lf 97318524510375) (lf 132505178595529) (lf 1056865)) (node (lf 12013756563) (lf 1515577) (lf 123709622395033) (lf 3277117)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 1843297) (lf 3457393)) (node (lf 11275657350) (lf 120410282221707) (lf 62129722695729) (lf 102265185058846))) (node (node (lf 43433863553039) (lf 35737416605713) (lf 6107586579) (lf 3514795)) (node (lf 1252013892092182534) (lf 1531963) (lf 990912328639266970) (lf 3342661)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 196819561496646) (lf 3391869)) (node (lf 15637749897) (lf 7315529805) (lf 203417436569682) (lf 1523770)))) (node (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204810) (lf 12322848423038629232654) (lf 1693423836420964440)) (node (lf 113811198828687) (lf 132504104607889) (lf 14832836821) (lf 3260709)) (node (lf 32437673631771) (lf 35738222026805) (lf 68725718491165) (lf 3490139)) (node (lf 15101075615) (lf 7047028807) (lf 130307900137643) (lf 113259361976336))) (node (node (lf 1138699) (lf 15906349229) (lf 62128917192781) (lf 139104060407996)) (node (lf 1812127763) (lf 7852236853) (lf 53332287332377) (lf 3162419)) (node (lf 120407194837147) (lf 95509714830349899516968988) (lf 139103053717661) (lf 3391851)) (node (lf 160532187676712) (lf 58829174317131) (lf 132507057873101) (lf 95667980976156))) (node (node (lf 24740957921293) (lf 792729753094504590) (lf 132505178595473) (lf 8657838145)) (node (lf 1220629) (lf 35737953443865) (lf 51133398212635) (lf 3375425)) (node (lf 1286173) (lf 4362592303) (lf 12987084341976450695248) (lf 3391859)) (node (lf 7046766631) (lf 129207314768011) (lf 13577380161132188991536) (lf 123155906297886))) (node (node (lf 43432789794823) (lf 62126769446953) (lf 120410819158163) (lf 3244303)) (node (lf 10268893319) (lf 32439015923739) (lf 120410617757850) (lf 3162443)) (node (lf 10551960982613777399830) (lf 178126521466952) (lf 1908841) (lf 3506557)) (node (lf 58827831877675) (lf 14832738507) (lf 2007157) (lf 1835104))))) (node (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 10994736874783114616842) (lf 15906611405) (lf 8389566549)) (node (lf 96216999387271) (lf 106114751783085) (lf 6241820755) (lf 3244315)) (node (lf 31337759301653) (lf 11584834533905444192282) (lf 53332555816989) (lf 3408207)) (node (lf 10671546511) (lf 1630279) (lf 860201) (lf 3441023))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 114363102478534) (lf 68727329235005)) (node (lf 1187857) (lf 32439150206995) (lf 14564352199) (lf 3309863)) (node (lf 50031738724379) (lf 33539064438813) (lf 123709890977949) (lf 3375457)) (node (lf 15100780689) (lf 14564270279) (lf 1941613) (lf 138548129792016))) (node (node (lf 2885902347) (lf 26941189316623) (lf 62127843385361) (lf 778303)) (node (lf 5570453523) (lf 16443154611) (lf 5973286937) (lf 3211577)) (node (lf 120409073885339) (lf 103916399665309) (lf 6510338139) (lf 3244397)) (node (lf 1368103) (lf 58829979607051) (lf 139104396091565) (lf 119857237147676))) (node (node (lf 1171471) (lf 1450033) (lf 132506252353681) (lf 3260675)) (node (lf 99516071190675) (lf 106115288703129) (lf 12765561280206010400794) (lf 3522881)) (node (lf 10478164980977407000588) (lf 11732417495893935505438) (lf 15101272273) (lf 3408249)) (node (lf 12416524455) (lf 1053962173398212746) (lf 132507057660081) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 44535523139655) (lf 16913440980)) (node (lf 113811198713999) (lf 132503030849705) (lf 5973385237) (lf 3408159)) (node (lf 12416393367) (lf 102816351084699) (lf 68725718605853) (lf 3260753)) (node (lf 12953313437) (lf 13893181639) (lf 16108036264) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 138553095848026) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 113813011087502) (lf 14020102025498824769596)) (node (lf 10035389073414974177288) (lf 1378133375302656018) (lf 1777815) (lf 3326251)) (node (lf 50029859659787) (lf 35738221912093) (lf 121510733389981) (lf 3490145)) (node (lf 15101075609) (lf 15638077641) (lf 68726792478765) (lf 105563317338136))) (node (node (lf 10403045515) (lf 11142112670088899674126) (lf 132505178595533) (lf 8658067553)) (node (lf 10403111059) (lf 16443220149) (lf 15101272217) (lf 3506491)) (node (lf 120407194820747) (lf 139101174472885) (lf 6376087583) (lf 3375473)) (node (lf 96218610196615) (lf 120410416455883) (lf 1135037413930401964) (lf 138548935098396))) (node (node (lf 43431850270727) (lf 35737416622097) (lf 1728595) (lf 3416479)) (node (lf 1237015) (lf 105565532881048) (lf 121510733373595) (lf 3227973)) (node (lf 14832345243) (lf 11806492703664705601584) (lf 7047241767) (lf 3187075)) (node (lf 15637815465) (lf 7315497035) (lf 132506722107568) (lf 123156980039726)))) (node (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 12322848423588720623686) (lf 7852597305)) (node (lf 96217938911367) (lf 132504104607917) (lf 14832804051) (lf 3178789)) (node (lf 1269787) (lf 103366643761306) (lf 53332555702301) (lf 3359067)) (node (lf 15100797081) (lf 113263121064070) (lf 1630362445917470762) (lf 1179664))) (node (node (node (lf 900812294115631238) (lf 131957099724906) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 62128917192783) (lf 139104597410012)) (node (lf 14027202705) (lf 4094074931) (lf 118761350283414) (lf 3506479)) (node (lf 87421711769747) (lf 68723570745373) (lf 139103322218701) (lf 3424615)) (node (lf 1008911880251736216) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 131951596797976))) (node (node (lf 13624369291) (lf 97318524510351) (lf 114912858284177) (lf 1056833)) (node (lf 14161240211) (lf 35737953542169) (lf 1008925627771322520) (lf 3309885)) (node (lf 6862900449933387776138) (lf 9298010295745849426076) (lf 53332690051161) (lf 3482023)) (node (lf 1384489) (lf 129207314800843) (lf 62129722499121) (lf 105563719991326))) (node (node (lf 25840603750411) (lf 62126769446957) (lf 1522266157712302098) (lf 3547567)) (node (lf 87421443301523) (lf 33539064487979) (lf 120960977617050) (lf 3211591)) (node (lf 1302559) (lf 12953559217) (lf 196819561496614) (lf 3416479)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 203417436569650) (lf 1572928)))) (node (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 1053944579064422538) (lf 114912858300615) (lf 1693423836420964408)) (node (lf 6420178585566483398790) (lf 7084346957107568115856) (lf 16443449557) (lf 3309861)) (node (lf 50029859676187) (lf 35738222026797) (lf 105181121517887267174711324) (lf 3539291)) (node (lf 10537345169) (lf 5973352521) (lf 15839617226) (lf 119856431841296))) (node (node (lf 5033271307) (lf 15906218125) (lf 53331750395921) (lf 1139544861982818492)) (node (lf 3422740499) (lf 93091568025198314593337364) (lf 5973385241) (lf 3277107)) (node (lf 102814874558611) (lf 106115557187765) (lf 139103053652125) (lf 3441003)) (node (lf 1417385) (lf 58829979623499) (lf 132507057873069) (lf 1277980))) (node (node (lf 42333143965709) (lf 96768768688294) (lf 132506252353741) (lf 3162371)) (node (lf 15944596496403) (lf 4362543145) (lf 50033349713947) (lf 3408193)) (node (lf 51131384569883) (lf 4362592287) (lf 12987084341976450662480) (lf 3424627)) (node (lf 3825606697) (lf 1053962173398221003) (lf 13577380161132188794928) (lf 128653464518686))) (node (node (lf 43433863667727) (lf 62125695639569) (lf 14698569875) (lf 3457297)) (node (lf 10671546515) (lf 11584834534455804051498) (lf 1810525) (lf 3195211)) (node (lf 10551960982613777399822) (lf 1679561) (lf 925801) (lf 3539325)) (node (lf 58827831894059) (lf 15906480331) (lf 1024117) (lf 1917034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f63d082730fdd 0x1fa613982810fd1 0x1fa43ca82710f35 0x10dc2a484168fd3) (w 0x21061d68384907f 0x210e21783a50855 0x1cd2422c071049d 0x211e36e87358f06)) (q (w 0x1eda424c7830db9 0x27a425c833098a 0x1144215484d80a2 0x1b9e33b86e6909f) (w 0x1b84428c76b0ed1 0x1da43b5875290a7 0x215614083708ea7 0xe1242bc1311015))) (q (q (w 0x1e0c35844d189a2 0x216e1ae87e490b3 0x21763b4876b0e55 0x2186310885f8abe) (w 0x1922431c57f0c39 0x1e02432c6790f02 0x192439388678f06 0x1b22435c55f10d3)) (q (w 0x11243c946c98f06 0x1bcc392869e90db 0x21c61be886f837a 0x15ec39cc6730e71) (w 0x219e433876490e7 0x212435848758c92 0x21e61eb84f290ef 0x1d3a43dc3fb1081)))) (q (q (q (w 0x21fe3c0887d8f06 0x114622884570709 0x1d1a22bc6770d29 0x16dc34d88818ec6) (w 0x16dc44086ee9107 0x84c132488186fa 0x221e1388370910b 0x222641685070f99)) (q (w 0x1e323c5c78b0c91 0x1a5634a86490cee 0x222e35a87570d21 0x157a446c3210f99) (w 0xd6c3fa488f8892 0x224e098817e9123 0x22562a3854b0fb5 0x2254414854f0fb9))) (q (q (w 0x225e0ff824e912b 0x178244cc7d10faa 0xdc42af889b8c36 0x227636e87270e9e) (w 0x164235ec76f0d79 0x1d4c2ee489f8752 0x113c1c248a18c46 0x22961d283971147)) (q (w 0x1b72453c88b02fd 0x16ec2f448a98d92 0x22b62dd859e9157 0x22be40e83431021) (w 0x2012458c2e70389 0x22be4578353069a 0x22ce3ba87770e51 0x1fe245ac34d0629))))) (q (q (q (q (w 0x2245bc7e5013a 0xdba45cc7e50122 0x1cc439748bb86b6 0x1c22372c6e5117b) (w 0x1cc438547098eae 0x1dd43bb86de8e17 0x22460c36f117f 0x1c5a0a0c141028a)) (q (w 0x230e39387178f06 0x1b2a367c6750d9d 0x1b3c38e46cb8eee 0x231622983848d9f) (w 0x2312463c47f0011 0x1e1c32448c58a46 0x14dc29983848f0f 0x22c617488b09193))) (q (q (w 0x232e29683cf09f1 0x207a265c4cb09a1 0x207a268c7ed013a 0x1ad23f6c0090126) (w 0x24c41046b58ce6 0x109425b48cd8012 0x208404e87ee919f 0x231e46384fc91a3)) (q (w 0xe12469c4b5085d 0x53c00448d5889a 0x151c41748d78296 0x214c31048d9906a) (w 0x184c202863691b7 0x19dc35c48dd870a 0x237e29683848d73 0x1a4a470c7770ee9)))) (q (q (q (w 0x1cbc2ae46938cea 0x1bac1be46758cea 0x6f433686a091c7 0xdf415d886e8cdb) (w 0x1a861ec84f88577 0xc52437c0d309ed 0x1b941b748e5868a 0x239e0a881888dcb)) (q (w 0x1faa474c0930011 0x22475c0930122 0x22da476c14d0292 0x168a477c7f706ba) (w 0x2740c448f18426 0x23d6149837a91e7 0x1c12441c8830379 0x23de39387058f06))) (q (q (w 0x118c46448f98836 0x23f63bb871891f7 0x200247fc38f0859 0x1a4247dc80311f6) (w 0x19543ee49018e12 0x241632a87fc9207 0x10b42138053013d 0x1f441b187e6920f)) (q (w 0xd941b087d48fa3 0xf6427947d18fa2 0xc8c19087ce8fab 0xdbc42487808fcf) (w 0x242619987818c92 0x242e3de83330fe5 0x1f7a2bcc57f0af1 0x15ac418490d8ad6)))))) (q (q (q (q (q (w 0x2541088260921f 0x229645285ee9223 0x1642489c1e90bdd 0x24562f685eb075e) (w 0x17ba34ac6950301 0x11b248bc3ad0766 0x10b421783ad07f6 0x246e33987549233)) (q (w 0x1f2441a850f1051 0x247e20285d0923b 0x24861c0838308d9 0x1d94491c7830e75) (w 0x249e0ff8302924b 0xb2417749298656 0xbba495c31506ea 0xbc2177c2f30382))) (q (q (w 0xdc2179c1bf0386 0x11bc25b492d84de 0xaca498c387125f 0x24ce189831701aa) (w 0xf923afc76b0ebd 0x24de217893587f6 0x1d6a43ec87d0e75 0x24e636e87838f06)) (q (w 0xd6409d81471129 0xc6416482ed037e 0x169c2f5493b8626 0xb240c58358927b) (w 0x173a49fc151062a 0x25062f785eb080a 0x16442f7494383e6 0x173c1bf8405128b)))) (q (q (q (w 0x25264a18947922a 0x207c4a5c3950859 0x25360a888ed09a2 0x241ca809b0859) (w 0x152444a87d902a6 0x15242a3894d0a96 0xe5449b494d8482 0x54447684d1103e)) (q (w 0x176c43e8596929f 0x24343f085a90afe 0x10c44a7887d8fbe 0x15410d8241129a) (w 0x152c2a485470c86 0x190c43e495183f2 0xdb4424873a90fb 0x1f5c3f085a90b2e))) (q (q (w 0xd640c587df121a 0x254418a831b0592 0x152c16a86470c86 0x11e425b484983f2) (w 0xe1426580fd072a 0x54c22a844f0012 0x25344a788950fb2 0xc5402a821b0482)) (q (w 0x25240f582ed0592 0x1ff42a585490a8e 0x24fc3f1494d85de 0x152c4a6884911b2) (w 0xbb2424c2ef0ffa 0xf8a46cc1bf0386 0x24fe27b84fd07fa 0x904268894d813a))))) (q (q (q (q (w 0x21f4047886c929f 0x253c3f187d90fc2 0x79c10d894904c6 0xc3c176800703d6) (w 0x212416082b301b2 0x1ff42a585490a8e 0x10ba424c8d903f2 0x1f64436c4fd0962)) (q (w 0x21f62a58549112a 0x14443e80fb0311 0x212410e805500b2 0x21263fe82ef11b2) (w 0x21f60c4810f05dd 0x12dc278842f0ff1 0x754002802702b6 0x74a44ac26503ce))) (q (q (w 0xe5401448d983ce 0x254e0a587fa92a3 0x1fe446c89510012 0x1ff42a48547112a) (w 0x44c0c581111092 0xaca088c2ef01f6 0x225649d81490582 0x2254088814f0ff5)) (q (w 0x44642487fd0a8e 0x1fe4424c0990011 0x44402787fd0a92 0x4463fe854712a6) (w 0x11fc27e8113119d 0x24c42482ef01fe 0xdb2088c11110fa 0x21263178113917e)))) (q (q (q (w 0x1f1443ec5190666 0x209c177818b0bfe 0xb5432386431026 0x4443fd48958a92) (w 0x4463fe8547112a 0x109444ac4cb096d 0x11fc07c84fd079e 0x191c321887c917f)) (q (w 0x152c08887d290fb 0x12c427e41118ffa 0x23661ca842e919f 0x152c3e9493b8012) (w 0x23a24aac7fd12a7 0x255e4aa88e98132 0x10942a2849d096d 0x11fc27e84f7079e))) (q (q (w 0x1fec4acc0ff0296 0x25544ab87fd0a8e 0x255e4aa8111031e 0x1de24adc7650c45) (w 0x25763b4862f0ce2 0x1ff42a489570ff1 0x257e1ba831492af 0x224b0c5490ff1)) (q (w 0x2596080896381fe 0x259e27e818907b2 0x18bc0a8832b0fe9 0x1efc237851912ce) (w 0x25a6321856b0bea 0x10c422485ed106d 0x146431585610b4e 0x25a432187cb0f46))))))) (q (q (q (q (q (q (w 0x19c43ad87750e56 0x1d9c3b486790cde 0x158632186210eca 0x17bc2f5844f0b9d) (w 0x24541bf85ce8cdf 0x250c33786718b22 0xb542ff85608cdf 0x25840cc8379031e)) (q (w 0x25543fe811112ae 0x1da63fe84c50ac3 0x250e16082c90629 0x187c31588e10ecd) (w 0x212c2bf85a90ecf 0xde42b0866f0aae 0x1da43da82f30bfe 0x4444b082d50c86))) (q (q (w 0x255408881950ffa 0x4463fe85470ff6 0x264004818f12b1 0x44440145578126) (w 0x62425989668223 0x246427884b68ac3 0x1da611a821a8cdf 0x1da24abc3150632)) (q (w 0x1da618a831900a2 0x259e410854d1051 0x1a5c4b4c76f0cbd 0x8044b5c1bd0002) (w 0x1804310496d83f6 0x1d763bb875c92df 0x52c4b8c47f127d 0x24404b88290012)))) (q (q (q (w 0x23443f7840d0a9a 0x52c23f894e8fdf 0x13443f580970012 0x1d6c2fb44d191d6) (w 0x36c36e82a50cf2 0x9bc27b817106e2 0x52c07f847f12b2 0x15ac3cb80090fee)) (q (w 0x23404c85570bfe 0x1f4c3ff88b70126 0x190c40187fb0ff2 0x152c2a485470c8e) (w 0x1d6e0ff825282e3 0x1f620b8c1710ff9 0x17fc3f144d189a2 0xb8445f87ac8fd7))) (q (q (w 0x155c00487f70296 0x1fec3fc80990126 0x21dc1b745578fa6 0x152c2ab4877849e) (w 0x5c43fe85470a92 0x198432f800082e3 0xd04119837a8aaf 0x165a10fc21f0436)) (q (w 0x1d4232fc6790e76 0x21bc0c4466191c2 0x17fc2fc473b8296 0x21be119821c8ea3) (w 0x98a468c7770d65 0xc0a475c26510de 0x190c191836d1152 0x17fc43e494f8c8e))))) (q (q (q (q (w 0x1fdc170894f0f82 0x1ff443ec8030f5a 0x874437823506f6 0x2462437c11103f2) (w 0x98405b81bb0526 0x10b427884b710de 0x4f40048395085e 0x45c0a781510296)) (q (w 0x21be0b885610306 0x74c4a883b10075 0xa6c1ab837a8077 0xea0e9c1bf0382) (w 0x10b40e9810108ba 0x5440a58009072a 0x63c4378111029e 0x5c42b0411182e2))) (q (q (w 0x10bc0cc866e8763 0x4440048101072a 0x5c41d8814f0296 0x1f940ff87f48223) (w 0x4f43fe887d0ffe 0x444437811702a2 0x2252088c1710ac2 0xe5421783cf09e2)) (q (w 0x6240a7814b0012 0x4460b8811101f6 0x13da0b8c9610ff9 0x16427e43b182a2) (w 0x44608881708cdf 0x259c2a38549103d 0x21f62a387fa90df 0x44608888958ffa)))) (q (q (q (w 0x255248cc3cf085d 0x11541c241118222 0x101c21385d112a3 0x13f427c84b108f2) (w 0x19de33b86d092b3 0x231a368c5ff0c5d 0x2362463c3d70132 0x52c10c8009013a)) (q (w 0x8dc4ac815100aa 0x1fec3fc83d70b3e 0x254c2a485470222 0x2586364877292a7) (w 0x16944b3c3d702e1 0x151c3fd89530222 0x15402b85a48223 0x44608887fc92a7))) (q (q (w 0x25624b9c3d7085d 0xf5c2d2859f046e 0x17b41d7846892b3 0x14c2d249758bd6) (w 0x12cc0c4497780a2 0x25ee25984fc92f3 0x25f622482730bc1 0x15fc311497f8c86)) (q (w 0x260e2dd85a09303 0x22524c2c6730dc5 0x17f431b496792ce 0x26260138262930f) (w 0x262e31e84a10a81 0x1d524c6c21304c1 0x262c31c4755930a 0x17f418d863a930b)))))) (q (q (q (q (q (w 0x263e22485e09317 0x231a4c8c5bb0c6d 0x24ea463c5610126 0x231c4a9814b030a) (w 0x259c3fe85490ff2 0x11b2463c89512aa 0x259e217842b071e 0x237a4c9c6150be9)) (q (w 0x265627988df8a52 0x265e21583a50962 0x235c27e4999885e 0x25e246bc4b10726) (w 0x11fc27e497989da 0x184a4cec1531337 0x50427b499f893e 0x3e425b49a18a62))) (q (q (w 0x15f41db49a38996 0x17d42d38986934b 0xc5c1a482b2930f 0x54c27b47698ed2) (w 0x26a61ca8008934f 0x12c41c788df0fa9 0x1d024d5c3d9085e 0x26be36689ad8eae)) (q (w 0x26c631e82cf0c6d 0x26ce11b823b04c1 0x26d611a823904c1 0x9824d9c9b30c7a) (w 0x940ea49b783ca 0x26e6130826503ca 0x22524ddc2c70c25 0xe124cbc111132e)))) (q (q (q (w 0x13cc294852d11ae 0x2554088899710de 0xb3c30948d78962 0xffc4cbc63d0c6e) (w 0xf8c2778383137b 0x15c463811110de 0xe0c1fe89bc937f 0x26f6463811107ca)) (q (w 0x26f40a589a9137d 0x12d40c488d700ae 0x26bc18148d792aa 0x249a4d4c1ff0b32) (w 0x98433987e50d9a 0x165410e85e70e82 0xc6c2d3823d0b9a 0x21ec24f863b0c6e))) (q (q (w 0x1fd44b2856b096e 0x26fc1e7842d0ffe 0x26f40a884ef09e2 0x444323811700ae) (w 0xee446b8955118e 0x1ff42b0887c8ce7 0x1cf22b0c95502e2 0x19cc2b046cd8eee)) (q (w 0x19ce4bd81888ac3 0x235c2b0842f02e1 0x21ee22a842c8ac3 0x18f243ec5e70b99) (w 0x19dc17f48d78b4e 0x1cf6468873c85ff 0x2346323859b049e 0x19e42bf874f12fd))))) (q (q (q (q (w 0x191c139824f0d62 0x22fc1a281ba8cf3 0x23b418b834d0ff6 0x1ff43fa808d0a8e) (w 0x2554088800502e2 0x23a40b846b18ac2 0x201c2a4880a82e3 0x2402780930ed2)) (q (w 0x15844aa88c70222 0x23342a387ec91d3 0x1fb6437840d0132 0x23a42a48099100d) (w 0x21be2b089551016 0x1fb443781510ed1 0x15844aa88c70222 0x23445f81ba8ed3))) (q (q (w 0x13f427b83fd07c6 0x25540038561118e 0x90435887688fdb 0x1da62d385948d63) (w 0x1ffc0fc81ff0d61 0x231c3ff46b1918e 0x23362d385e890df 0x234440082670bdd)) (q (w 0x135c2b586790766 0x19c3f681950f2e 0xee400289a10d62 0x108404681110a52) (w 0xff41f18425096e 0x158400388c709ee 0x11fc4aa80ff09fa 0x44644a886f0ffa)))) (q (q (q (w 0x2554088814b1129 0x19e6250863c8223 0x15844aa811102e1 0x1fbc2a488b68223) (w 0x15844aa88c70222 0x5c63b786fc8223 0x23122b0c5ff104d 0x11642b446b18a42)) (q (w 0x191c32188548dfb 0x1fbe1a2863a8fdb 0x1e9242ac2670bbd 0x9c4437c7f104de) (w 0x1fa443748958482 0x2316321898090df 0x177a463c5a90c61 0x1dac39b48d18b52))) (q (q (w 0x23a6027842a8e6f 0x1f0a493c5230709 0x27421549558656 0x25ee29184f292cb) (w 0x6224bfc38f084d 0x70c15149a18296 0x17b40f78590935f 0x13341c249bd8bd2)) (q (w 0x11642f649bf8992 0x270e4df84b69383 0x26fc2b449c589d6 0x27161fe89c4938f) (w 0x27164e2818509ed 0x249a4e4c4970709 0x108c0c449cb8a42 0x261e4c385948847)))))))) (q (q (q (q (q (q (q (w 0x23524e6c3dd09f9 0x27421748d588a6 0x44b486ea939f 0x118c1c246eb86fa) (w 0x1fec2a687f892d3 0x274e24f863693a3 0x1d62372c6e50ab5 0xf5c21347598e62)) (q (w 0x275e292863a93ab 0x1f944ecc0710f2d 0x13f41fe84f693b7 0x1a3e3bb868e93bb) (w 0x219e32488670c41 0x21a42ad49df8bfe 0x278647e878490d3 0xeee1dd83c30dd5))) (q (q (w 0x13dc279805707c5 0x1944199836c93c7 0x195c46d836c93cb 0x279e20385ce91b7) (w 0x17ea4f4c1510629 0x15624f5c59b05fa 0x16522acc41911ee 0x1a3c38c49ed8b52)) (q (w 0x135426983848d1f 0x135622f896889a7 0x1c661e0811f09c9 0x17bc2f4823b13cd) (w 0x1d043ab871a92d3 0xf042cd84e10e83 0xb1c167831293df 0xd8c08e817c93e3)))) (q (q (q (w 0x131442f862293e7 0x13924fac57f10bf 0x26dc13249f78a0a 0x23a602b88e8936f) (w 0x27e627188c30ab5 0x27ee1e885c10b3d 0x1cba4fec08d0859 0x10dc2ed472f8eb2)) (q (w 0x27fe21a855e8eb3 0x21a2500c7850c91 0x14144344a038a32 0x1dd43bb8784940b) (w 0x1e1631587758c92 0x18b237ac6f506f9 0x24c0c44a078ee6 0x282e33b878c9413))) (q (q (w 0x109a506c649060e 0x1164507c42b0046 0x21d643a88629423 0x15a2509c8c30ab9) (w 0x192250ac407080a 0x15fc2ba487f90fe 0x1bbe377837c942f 0x28662ed86610c55)) (q (w 0xc1a50dc90b06d9 0xf4c4bd43078262 0x287609884e492f7 0x2202379c6f306f9) (w 0x217430e4a1f845a 0x106447b855c9443 0x157a512c0731447 0x1cc438e48f991f2))))) (q (q (q (q (w 0x282e50586488e3b 0x16842cf805907c1 0x282e5058300944f 0x278632489e109c5) (w 0xc52514c52110f1 0x25843174a2b8686 0x28b6039817e92c3 0x218a437c36910dd)) (q (w 0x151c4fb48638ca6 0x223e32c888e93ef 0x1b923e8c7d11131 0x151c50246e58cba) (w 0x27e62a389f89133 0x27d2484c6511211 0x195c44e49f58caa 0x19a63348000913b))) (q (q (w 0x2335c66b0001 0x199400046638cc6 0x633380008ccb 0x6f2333c6970379) (w 0x1a6c0de46978d32 0x1a6e34e81bc8d33 0xafa0dec69f0379 0x1b641b342bf8d8a)) (q (w 0x1a76376837c86cf 0xe8a1bec6f106f9 0x1c5424943a38df6 0x154e39185528927) (w 0x192234fc78d0c91 0x1ddc15f46498f12 0x124e3bb8492857f 0x19fa1d1c76b0745)))) (q (q (q (w 0x1cc4345467f8eae 0x1a0637486808d17 0x1a32342c6e90d09 0x1dbc351468d8dd2) (w 0x1aa63b786a88d47 0x198a362c7710dfd 0x1dc434b46638ee2 0x1a763b8869c8d2f)) (q (w 0x1a62332c7630cc9 0x1d8c37746998ec6 0x1ba63a6870e8db3 0x1a6a000c74d0001) (w 0x1d341be469b8e9a 0x19a6392866886fb 0x1aba376c7250de5 0x1b6c36146af8db6))) (q (q (w 0x19ae36d866a8d87 0x26ea36dc1e9113d 0x101443e46ef8932 0x1bce1b089288de3) (w 0x1c1a37dc64f1131 0x6fc4a246ff91fa 0x26f4387c5cf0476 0x1c8e190836c8e2b)) (q (w 0x21c2392c4070bd9 0x161c4384731873e 0x15410d474d8b0a 0x1c06b89568eaf) (w 0x1dae43286dc8ec7 0x26f23b7c8510c45 0x14c1f247718b8a 0x173a3bbc42d084e)))))) (q (q (q (q (q (w 0x1e262f485ef0476 0x1e3631d823d0b99 0x21c243ec3310cd9 0x1c6244cc58b0b12) (w 0x1cc20c489f8a1e 0x2516028821a9253 0x18b2502c1e10cd9 0x188a517c5df0cc2)) (q (w 0x15f4518c37110a6 0x28ce2f685e904ce 0x13da51ac3450c79 0xfec2794a3788de) (w 0x1e2c349817c9473 0x198633085da9477 0x28f6037838b0835 0xdb251fc4750775))) (q (q (w 0x1dac1b64a418dce 0x29162f8862e9487 0x18ea42ac5a710a9 0x23043174a478932) (w 0x23062ff850f0666 0x1742524c58b10e1 0x167c2d28a4b846e 0x293e0108008949b)) (q (w 0xccc4aec95d0c41 0x1d22528c5ff0a1e 0x8bc2da8a538dda 0x218c49289ec94ab) (w 0x22492c5ff0ad6 0x295e27888e9141e 0x1fca52cc0fd0011 0x16c44384a5b8bfe)))) (q (q (q (w 0x16bc4384a5d8b66 0x298643f85da94bf 0x18da531c5a90bb5 0xf5c526478d8f1a) (w 0x299e3aa85e094cb 0x299c1b74a6986e2 0xb3e167863c94cf 0x16e2535c3fd0b3d)) (q (w 0x1be2536c595044e 0x14fc1c246f98cd6 0x19b43a54a6f8a7a 0x274e24e89d294e3) (w 0x16a43154a73932e 0x16d63a385b494eb 0x1874315857d1199 0xea41d285e8919b))) (q (q (w 0x17b41d785ea94ef 0x29e614e85ee875f 0x29ee1f983ed082d 0x147a53ec3ff07c5) (w 0x11da28fc6d90e42 0x1c862fb85f5018e 0x29fe2de83d30b3d 0x106c20b80450799)) (q (w 0x17841fc8a1e879b 0x165250fc57f0bb6 0x156a540c3f907da 0x29d2541c62f1166) (w 0x19d43c54a858bfe 0x2a1e1a283168ceb 0xaca544c1470629 0x2a3618b8a8b8586))))) (q (q (q (q (w 0xecc4554a8f8632 0x50c18b4a91875a 0x1b741b84143842e 0xc8c3b588ba9527) (w 0x186630c862e952b 0x17423b1c0d90ec5 0x2a5e2d2859f041e 0x2a661a0820f062d)) (q (w 0x18ba54dc5b10bb5 0xee427c4a9d8eea 0x2a862e28996953f 0xdb2551c5bb144d) (w 0x10624c5c8671316 0x14ac1c249019202 0x101c525452b8a5e 0x81a297c59f0b4a))) (q (q (w 0x18c2525c6990d56 0xcac2ae8aa59166 0xee44c34aa78a32 0x261e27b84f908de) (w 0x2102554c5bd0b3d 0x17a2420c49d0806 0xc8c1b64aab8b7a 0x2abe19188ba955b)) (q (w 0x2e2558c3530c79 0x1aa41024ab380ca 0x1d7c2fa4ab58cce 0x8cc14f4ab78f0e) (w 0x28fe2388a3e853f 0x1392372c3230dc9 0x2aaa55cc55b1186 0x169c31c4aab89aa)))) (q (q (q (w 0x101c1ff84f29577 0x2afe45e855e957b 0x298a560c4030709 0x171c31c4a63886e) (w 0x2b161a0837a9587 0x862563c49510f1 0x1a5c35d4ac9846e 0xf2a142c2850d77)) (q (w 0x21e2565c8e302e2 0x177a566c4a10932 0x2b462ae8acf8e5e 0x265a569c52b09f1) (w 0x10aa56ac3850b82 0x12745634ad780a2 0x18fe377863e958f 0x295a377c3d11551))) (q (q (w 0xf5c43c84f901ae 0x295e07480da90f3 0x1bda42ec85d0ab5 0xe042a04aa98d3a) (w 0x9dc13e866c95b3 0x2b761a2831295b7 0x10aa56fc3870ae9 0xf444274ae180ce)) (q (w 0x2b8e1ff85e8909f 0x25fa4a8c44f12a1 0x274c1c24ae588aa 0x1dda4e9c5bb1522) (w 0xffc3874ae7871e 0x2b8e57187888e1f 0x18ea387c70f1379 0xff44e4453d8a7a))))))) (q (q (q (q (q (q (w 0x2ba635f82ae9393 0x1cbe2ed872f0abd 0x15d2575c57d0f11 0x11f427b4aed8742) (w 0x2bc6101859a95df 0x2a82510ca210abd 0x7940e84aa18706 0x2bce16c866c83a3)) (q (w 0x178257ac3830b99 0x17fc46d4af78afe 0x1b3e367830295f3 0x2b5257dc4cd0ad1) (w 0x2bf62668ad59192 0x26fa57fc71709c9 0x26fa1d9c3b30ee2 0xece1d985e90b8a))) (q (q (w 0x2322580c70b0e85 0x19dc1814b03899a 0x2c1e29286fc960b 0xdea584c23b0c71) (w 0x2a942ad4b0b84ce 0x2b3c4474b0d8a32 0x19145174acf8892 0x2c3e2008062945f)) (q (w 0x19142c582e30c45 0x2c4e09384e29623 0x1efa58ac1010311 0x14142838803069a) (w 0x1b9628286e4962f 0x8ac1fb848f0575 0x8ae0b5816903be 0x1eb215dc1370011)))) (q (q (q (w 0x84c18c43f7898a 0x2c660fc8260891f 0xc6209cc1390575 0x3fc0c442bb842e) (w 0x1d563aa88d09637 0x19aa58ec3c10ff5 0xdb258fc129025a 0x199a590c2d9065a)) (q (w 0x19a2591c26904da 0xe12592c12b025e 0x16e2593c5390a6a 0xb5c1b64b2987ea) (w 0x9b40de4b2b863a 0xb0c18c4b2d84d2 0x14cc31e4b2f862e 0x2cce21c87969663))) (q (q (w 0x74259ac147062d 0x98a0e8c02104b2 0x157c3fe4b37810e 0x2cee14a82609673) (w 0x169259ec213062d 0x7541324b3f8426 0xb0c31d4b41936e 0x2d1601382649687)) (q (w 0x13ca493c49d124d 0x26fa5a3c4f901ae 0x125427b4b498b7a 0x2742164b4b893a) (w 0xf8c0b98b3c969b 0x27404580910376 0x13f40c489c50996 0x12bc25589dd09ee))))) (q (q (q (q (w 0x22441b481510952 0x6ee1af87d310b6 0x138249bc9371699 0x200a461c55b1186) (w 0x271627f850f0c76 0x159c05b85e708d9 0x10bc2d083ad07f6 0x5240048027169a)) (q (w 0x6244c68265029a 0xf825a7c213013a 0x2d462d285a107fe 0x2d4404880570311) (w 0x2d3e1098b4f0b4a 0x20042b384cd1379 0x156c2bf85a70ffa 0x26b439385770b2a))) (q (q (w 0x139438d87170e72 0xa8a5a9c56b0972 0x26cc4df819b1542 0x143c28388030ffa) (w 0x1fe41e08b5309fe 0x7940e389370f7e 0x99408b814d0276 0x12ac3fd818904c2)) (q (w 0x7962578b4f0ffe 0xa041b988470aed 0x1eb440082e10afe 0x15ac2b384cf0bde) (w 0x22c3cb8b4f0ffe 0x23b418b831b095e 0x7540f481d1038e 0x22440dd81e5012e)))) (q (q (q (w 0x216c1b486450c8e 0x15620e8c35f0fa6 0x156625c8439162e 0x1b7453989230ed1) (w 0x99c11c837306b2 0x7443d6825f05c2 0x1ff426785630322 0xc5c158831b0ab2)) (q (w 0xf043cb88ed0632 0x22dc04580971172 0x19141b481e500ce 0x15ac3fd835d0c8e) (w 0x6ec2578b4f0ffe 0x224442d835f0fa6 0x1cfc2bf876e83a3 0x200c2e2859b1002))) (q (q (w 0xf9c528840b0782 0x2d343df80610ff2 0x159c2b181910336 0x12ac3fd86450972) (w 0x12bc5a787ff0ad6 0x7e41af87d30376 0x216c0e8820b0422 0x1eb417089bf1122)) (q (w 0x2afc3a14061899e 0xf043cb859b0872 0x79625c88b70116 0x141c2cd874109c9) (w 0x4ec3fc87bf0782 0x7940c48937022e 0x7e410880610ffa 0x2d3c3ff856b03a2)))))) (q (q (q (q (q (w 0x6ec3fd84af0956 0x22441ae885b0fa6 0x186322864706be 0x6ee1af865d0f15) (w 0x746138857f1461 0x7120f2c1e903a9 0xc4a1f3c341067e 0x1f4a205c31701aa)) (q (w 0xf5c0a887f91252 0x191c08b89f70ff6 0x12be38b87050772 0x14643fd81470f7d) (w 0x12bc393855d0a0a 0x97a257c6470c8a 0x9cc3f282610042 0x10643fc455984ce))) (q (q (w 0x1d0632380670136 0x1da63cb84390ff9 0x1f9445b808b1665 0x200421d87968edf) (w 0x47c2a7817e908f 0x28c624c86129253 0x10b2528c1c704c9 0x13da55fc3950112)) (q (w 0x169c2cb4b3391be 0x2d4e16382b2969f 0x177a380c6990e01 0xa2448a4b558b4e) (w 0x1ae41274b57837e 0x109c57288a296b3 0x268607f89a09147 0x225adc2c306b1)))) (q (q (q (w 0x125c5604b5d81a2 0x872560c4fd09f2 0x23ac5a081d5037e 0x10b25afcb4100aa) (w 0x16bc3164935926a 0x2d8e428861e96c3 0x6f25b2c22312d5 0x8445474b6784f2)) (q (w 0xa043aa8aae96d3 0x2abe0f381d48eab 0x1645a04b6b84c6 0xc8445d4b6d8856) (w 0xc6419f82b29177 0x17425b8c31716df 0x2b242cf4b73880e 0x1cf42cc4ac98b4a))) (q (q (w 0x2dd61eb85a48e7b 0x2dde0e581c912d5 0xe325bcc56b0be9 0x1d742fc4aa99552) (w 0x2df635c824a96f7 0x17425bfc2971589 0x10c42ef4b81847a 0x21ee1c8887a9707)) (q (w 0x1e245c2c3a90859 0x291c599478988aa 0x2572294c3810a52 0x18f24aec5ff098a) (w 0x15ac2cb4a478b92 0x2e262ff882e970f 0x2e2e02d805d12d5 0x16925c6c56b0bed))))) (q (q (q (q (w 0x17825c7c5a107fe 0x216c3fb4b918876 0x196421b872e9727 0x2e561b287d28e5f) (w 0x1f225cbc07f0d29 0x4743e24b998666 0x1f225cdc8070fb2 0x14642ad4b9d823a)) (q (w 0x2e862df85a0973f 0x2e8e2b4816f0a85 0x1d625d2c4370831 0x2e0418b47598cb2) (w 0x1a7a5c0cb8f0b42 0x284c27242ff85fe 0x284e32386450a0e 0x814356c6690d59))) (q (q (w 0x169c27f8a34974f 0xa2c14381c49753 0x10ec2f688009757 0x1bfc20c4bad8862) (w 0x75237fc64709ca 0x2ebe130825f0042 0x13c5274bb18416 0x712527c26104be)) (q (w 0xb9e17482e71762 0x654174cb950fc9 0x1fd2173c2e71767 0x6543e94bb586c6) (w 0x1bfa173c2e7176a 0xf0450946ff8782 0x2ee61598312976f 0x13fc287863d1005)))) (q (q (q (w 0xb9e1bc82e69777 0x293a5dacbb50fa5 0x1f4a5dec3170816 0x2f063fb8bbf86be) (w 0x125e27684970901 0x2d8a5e1c289149d 0x2f023bcc7790afe 0x25c0044b6385ce)) (q (w 0x3dc0a48188978b 0xf0421c8a1281ef 0x2f2617387f6978f 0x2f1a5e2c0911789) (w 0x21743104bcb824e 0x2f3606c84fc90bb 0x191421c83c11445 0xb241894a238c8e))) (q (q (w 0x7ac0f3825e979f 0x19c51188ee97a3 0x2f561a5893297a7 0x2d5a33cc6790c25) (w 0x170c2d04bd78b8e 0x26d418b45c3841a 0x84c5a84bd98416 0x141c5e987ff16a3)) (q (w 0xd6c3fa82e709b2 0x2d8c42d809d0122 0xee44cd4bd39792 0x2f6e03386470832) (w 0x157427f847f09ed 0x1fec5ed87050e4e 0x1efc3cb88b917a6 0x64c04b88ef0ede))))))))) (q (q (q (q (q (q (q (q (w 0x191c32281890316 0x216c1ae8b6305ce 0x65c3fe48b99792 0x43e0878b631172) (w 0x24da45cc2c1179d 0x1ffc5e387f9072a 0x25c0a681170426 0x65c3fe81930f2e)) (q (w 0x4ec3df88ed10b6 0xd6c3fa81510ff6 0x23be5e4810f16c6 0x2f241ad88b90fe9) (w 0x79c12e4bcf91de 0x2f3c17681eb83d6 0x1fd4476809711de 0xd6c5b182e710b6))) (q (q (w 0x1842087c10f1792 0x112441242e78cf2 0x141c3e742ed8872 0x9cc56746798a0a) (w 0x1ea242dc6470c8a 0x13143d948ef898a 0x2f2621d89f496c7 0x23e25e7c4d50bdd)) (q (w 0x23e632386450872 0x1fda4fac44913e9 0x197c39348919122 0x2f4e38284188cbf) (w 0x20025edc5bb0bd5 0x25c1304bdd93ea 0x2f7c557825e97bf 0xd843f2889106f2)))) (q (q (q (w 0xcac28c895c955f 0x169c5c387fe92bb 0x188c2be85eb17b6 0x1c9c395892310a2) (w 0x1b6c5a64bdf8c8a 0x10e42f782630ff2 0x2f863f284310ede 0x157c5ef895d1005)) (q (w 0x7e44fa880117c2 0x1e5c3fe84c5155e 0xde40cc819d0f7e 0x19141b087ad031e) (w 0x224408782d50c8e 0x1bb45b3495d8fea 0x1914588858911a2 0x2d9e1e08416955f))) (q (q (w 0xc425f0c3c10831 0xde417582c10592 0x2410881eb04c2 0x257408781010306) (w 0x43c17741eb978a 0x1c9c1e08afe85d7 0x131449b855b0f3a 0x84c3d18263004e)) (q (w 0x53408b86470c8a 0x1e7c09d87910a0e 0x1e3c3d0826102a2 0xbac1bc8199033a) (w 0x6240a6810f0012 0x7ae4ae8bc503d6 0x3fc0c4808b0f2d 0x7ae4ae81eb0292))))) (q (q (q (q (w 0x2bfe08080970311 0x2423f894d1341 0x84c108815115fe 0x20b449e8596929b) (w 0x1ecc39389f51246 0x191c3228a230aba 0x288e21c810f05aa 0x18ec1c3899f096d)) (q (w 0x1464262882f11f2 0x1ece27f87c70f66 0xf042cd8b010831 0x191c21c8a230f66) (w 0x248c5a747b3821e 0x156c41287270bd6 0x1f1426289f50a0e 0x19143d987b109a2))) (q (q (w 0x19c08782d50c8e 0x10ec2f7883289a3 0x1d0c38584190862 0x208441483c10b36) (w 0x19c323856b09a2 0xbc40ce81f30ffe 0x9040bb810f05de 0x253410981f903d6)) (q (w 0xc2412b809d12ba 0x62408789431256 0x84457f800901fe 0x36449544d192ba) (w 0x844087800909a2 0x166a268caff12ba 0x2f1c3fc47b38ad6 0x1ff43df87fb0ffe)))) (q (q (q (w 0x7ac1318027126e 0x25744a682130422 0xbac1bc819d0012 0x134408b81850292) (w 0xbba0f5c95d0422 0x7ae08781eb031e 0xdd41308185062d 0x25740f582eb06f2)) (q (w 0xbae0a8831683d7 0xc52177c1eb1725 0xdd4268c9430566 0x24ae4ae814d05de) (w 0x1cac42885ff0c41 0x24ac0044a238ab6 0x1e5c5ee87ac9257 0xbc410d81f317b6))) (q (q (w 0x250c18b82f30ffa 0x1c08782d50c8e 0x14642628a2295ff 0x19143d687bf1006) (w 0x288e08782d50c8e 0x24ac0a48aff0ffa 0xde40c781eb12ba 0xbbc0ce83750332)) (q (w 0x1f1c28c882e83d7 0x17fc3d346798cf2 0xbbc0c78a229257 0x288e177819d0ffa) (w 0x2f7c0fc88b91771 0x141c4fa855b1002 0x1e5c3d687bf098a 0x191c32287fd0ff6)))))) (q (q (q (q (q (w 0xde40c7810f05aa 0xbbc0ce83750332 0x257451181eb000a 0x288c0a884d09447) (w 0x25741ba81eb000a 0xbbe17481eb85de 0xc424aec4070b99 0xa2c0e2833f0562)) (q (w 0x150a188c257050e 0x24722a1c37f0702 0x257431d491d8cf2 0x288e165895d8c72) (w 0x2bfe12f82131281 0x2cda567c4c5159d 0x941314b01839e 0xa240e24b37803e))) (q (q (w 0x237c2a04bb9851e 0x128453784031192 0x2f7e1068ba097bb 0x77c15c83f30e61) (w 0x18b431585db0452 0x1572398c64d0bba 0x15fc2ee4be3886e 0x2cd25f3c27117cb)) (q (w 0xd141bd4b35869a 0x16ec167899097d3 0x18e45ee863c859f 0x1e2c385841897bb) (w 0x15a25f5c54d0782 0x16ec31c4bed89aa 0x2fc622e81b497df 0x2fce16088f505d1)))) (q (q (q (w 0x13925fac3c10fb5 0x51c27b4bf78782 0x19342d48a6097f3 0x155408886e494c3) (w 0x2fee0ff85968dcb 0x4325fec5050fb5 0x19b416a86f5005a 0x436133827f06f6)) (q (w 0x10aa5ffc3d70855 0x21cc3244c01811e 0x6743fe48738ad6 0x1fdc5da84c51807) (w 0x30161ad82f50f5a 0xdea603c23d1229 0x97a604c28706a2 0x10c42b44c0b80a2))) (q (q (w 0xbd40ca8890981b 0x30161b187d3180a 0x98a5b6c09516d9 0xa5c0e24c0b9816) (w 0x7a41314c0f8536 0xdfc3c44c1183de 0xdfc1f288428f13 0x13fc27b891c9827)) (q (w 0x235e46b85de982b 0x305e40084370ff1 0x1fe260cc04d00c9 0x1dc3354c1b80fe) (w 0x18341c24c1d8dea 0x1bc611d86f0983f 0x2c3a24bc0d7092d 0x9c0ea4b0f809a))))) (q (q (q (q (w 0x28762a78a1c9843 0x1b42468c64d11a1 0x193446346d18c96 0x1c662a68718918f) (w 0x227a516c5511459 0x153c449489f8a9a 0x2c863258b209127 0x6ea595c35b1655)) (q (w 0x152439741bb8a96 0x2f8e32c8be28e5f 0xdb25f3c65317cd 0x19645314c238cba) (w 0x2db60018b6c94c7 0x21d23aac65b0ea9 0x192c4ef48758ca6 0x27be2a689ee93bf))) (q (q (w 0x230250cc64d1431 0x194442448c18c96 0x21de1ae88769093 0x28821adc35b1529) (w 0x19545674a218caa 0x7461ae81d0952b 0x224a519c6571465 0x15245d2436386c6)) (q (w 0x2b3e2a48be29127 0x2da2542c6531509 0xb0c5f94b69800e 0x2a9e3278aa6974b) (w 0x24da5f1c37f1545 0x19441ad4937813a 0x74632d81d086b7 0x1e0250fc653143d)))) (q (q (q (w 0x8dc2e64bf38642 0x199433e8080984b 0x30a61798ac4984f 0x30ae02b84ef07c9) (w 0x2044616c3331091 0x19140ce8b38985f 0x1c9c59ccc050c8e 0x30c617a8891176a)) (q (w 0x17bc2f5840508d1 0x15f42c088010526 0xe6420683890746 0xd843f28c05005a) (w 0x1e5c0ca87ad033a 0x2ed459c872b0332 0x21c2016c2f51122 0x5942898517045e))) (q (q (w 0x48609080df02ce 0x99c1498af71001 0xd843f281678c8a 0x224459c872d1236) (w 0x25aa1d1c2f5176a 0x17c20c812100d6 0x9e40de86ed07de 0x28f45c8872f0c02)) (q (w 0x2c442bf886305b6 0x301432386451792 0x6543d68c310e0a 0x6743fe81990f2e) (w 0x1ccc346818f0f7e 0x1cac428872d1236 0xbd44488bb51672 0x23741ab402d805a))))))) (q (q (q (q (q (q (w 0x17b40e083830806 0x24545ab8975075e 0x7e40c2826080d7 0x15ac3fd8597130e) (w 0x18d42dd87ff1796 0x1ac2d38aa71006 0x30c43c189230c8e 0x6743fe81990f2e)) (q (w 0xdec206818f0f7e 0x2ed444881eb0746 0x1f94016880105ea 0x15fc400402d86c2) (w 0x4862b5857680d7 0x221abc3d710d9 0x11a65da89ab1342 0x1742f8874d1441))) (q (q (w 0xc1423880e300be 0x49c4fc816902d6 0x7140e784690ff6 0x26d43688803069e) (w 0x19140f5837b0636 0x30c43648c050c8e 0x6643cb81950f5a 0x63c3df819d0ffa)) (q (w 0x1ca447087330d1a 0x7e413188911672 0xbd45da88b704c2 0xd843f2802d0ff2) (w 0x2ce4396891b02ce 0x1f9417a8bb51122 0xbcc1bd405d86c2 0x9c1eb89ce80bf)))) (q (q (q (w 0x59e5da8009043a 0x26cc0b383a304c1 0x146440189ab0fca 0x141c3fd873b0ff2) (w 0x6743fe818f0f7e 0xd8401688b71122 0xbd45da805d09fe 0xddc46b880082cf)) (q (w 0x59c13182670526 0x17427f85191006 0x1cb448d802d116e 0x63c59c87fd0f7e) (w 0x1f944488645033a 0xb617a8bb506c2 0x1e5c40084491805 0x98c02ec2910526))) (q (q (w 0xa44149884682cf 0x1f940b38890860b 0xb417a8bb506c2 0x6640ce876882cf) (w 0xb417a8bb51122 0x1e5c22487fc8747 0x17bc4008199033a 0x10c421686db1122)) (q (w 0x2ed41d187f9005a 0x224402e816705ea 0xd843f282f5176a 0x1dbc601405d805a) (w 0x22445da802d00ba 0x2c32016c36105ea 0x1e9a02ec6470c8a 0x1f120b3c8270872))))) (q (q (q (q (w 0x8721b0c7910872 0xe8e12f8c0b046e 0x17b2234c57d1281 0x6c43c946c9816a) (w 0x1cbe21b843b0fba 0xb9634b86c705c9 0x16842cf80590431 0x1b1e35281cc8433)) (q (w 0x208239dc5071571 0x223b4c7a10876 0x159431d48b7812a 0x16845c785d091af) (w 0x25d61e0859a91bb 0x1cee32386450e75 0x109a4c3c381072d 0x1c3c50a89cf8956))) (q (q (w 0x28422c85ed0e2a 0x27e600282930362 0x3a406d84950229 0x181c3048a5e892b) (w 0x18bc3188389077a 0x1c14470841b0832 0x10e42ae87270e52 0xef632386450a32)) (q (w 0xc5a303c2131779 0x297e002820b1786 0x6d422a8a6f02e9 0x171405a80a100c6) (w 0x32c2f585ef04c6 0xbc400481f303ce 0xc5c4a183150422 0xea425b4063821e)))) (q (q (q (w 0x158c2998497070a 0x71416589430c76 0x562299c37503e6 0x169c5524aa7819e) (w 0x2a9621c85eb0aba 0x27e255cc31b11e9 0xc642c68c110426 0xa4c47a8be907ce)) (q (w 0x17bc4af89f9800e 0x240257bcbb50526 0x47c3ff817b0782 0x1cc13087fb0426) (w 0x15943fc80a1134e 0x1e5c57b843108b2 0x3bc3e986470362 0x33c0038293166e))) (q (q (w 0x24065da80d301a2 0x1fea57bc11f176d 0x1ffc1f18af709fa 0x117413087f90426) (w 0x1c0da8461016a 0x1efc5da80d3019e 0xa4c07c84310ffa 0x34e3e987bf1202)) (q (w 0xc6c40184c500b9 0x17614988f517d2 0x169c07c87ad12be 0x24043fe80d30bda) (w 0x34406782930f7e 0x33c5da8a2b176a 0xed401c40d381a2 0x293c5b788f48073)))))) (q (q (q (q (q (w 0x240818211021e 0xa4c59b80d3176a 0x1fe40f48aa481a7 0x191c32289111816) (w 0x1efc28c86d0876b 0xc6c5f488030342 0x6bc3fe810f11ea 0x1fea480c293176a)) (q (w 0x5a41c28abd023e 0x45406e80cd01d2 0x17bc2f681f50b1a 0x156c2ae84b90862) (w 0x1dfc3be868d117a 0x191c32280091202 0x1efc28c83b501a6 0xf9c5f488030342))) (q (q (w 0x1ff408788f50636 0x2ed40d58797035e 0x1fe2066c2930fa6 0x19c04d87ff077a) (w 0x73c12f82630426 0xf9c40181d7019a 0x1e5c3fe87bf0636 0x6bc0d088f517d2)) (q (w 0x2ed4149810f0356 0x1c6427c87fa819b 0x18c438787730e2e 0x19142d385e313ce) (w 0x1bfa06ec8030ffe 0xf8c56087fb023e 0x3742f68bad08be 0x1c3a06ec7f90ffe)))) (q (q (q (w 0x13e41f180e987f6 0x37427f850f0ff6 0x200c3df81b50b1a 0xd141a1830d03ee) (w 0x6fc066831b06ea 0x19c5da825f0426 0x1f4c3cb829304c6 0x18ec51889c281bb)) (q (w 0x17ac2f784050aca 0x1d042988b1c83ef 0x1c9c2fe87050c76 0x6d4262855f10c2) (w 0x2bfc21881f70ffa 0x23d416a81f30bde 0x8c3ff87f901ba 0x84c04d8019010e))) (q (q (w 0x6fc0e7825f04c6 0xa4c32386450382 0x3343d68bb501a6 0x5bc0da40dd8006) (w 0x2bfc31d89430aca 0x217a0fbc2cb0bde 0xed632386450872 0x24544eb8a150b9d)) (q (w 0xc25c894302b2 0xef617882cb000a 0xf043fd89d70ce1 0x169c5d646718ffe) (w 0x248c33885990e82 0xef431187650e0a 0x15f41da87fd0352 0x21c3ff879703ee))))) (q (q (q (q (w 0x97c13181f90426 0xb2c16a87ad0c8a 0x3341498a5f05e2 0x2ed406e83e711ea) (w 0xdfc29985ce810f 0x7de14989150b22 0x7dc2f788d71281 0x1fea1dec8f50526)) (q (w 0x119431d8af711be 0x1ffc2f789410862 0x178c1bf8ab28a67 0x1efc0da85330b22) (w 0x197a2f1c7fd122a 0x191447c855f0ada 0xed426284390c8e 0x178c0d2879700e6))) (q (q (w 0x84c3ff83bd0ffa 0x245413085a703f2 0x34c04380210036 0xb2c16a80030f5a) (w 0x3341498a5f05e2 0x2ed406e83e711ea 0x14f44a840878fa6 0x164229ec5ef1282)) (q (w 0x14f45f8456d90f6 0x84c1de856d0bde 0x21c3fc809b04c2 0x23d452f82f10596) (w 0x34c14980dd07ce 0x6d2043c0cd176a 0x19206ec45d08b2 0x23c05c40658812)))) (q (q (q (w 0x98c36d842c877b 0xef40fb81b48a7b 0x17bc2f6803900ca 0xa4c06680d301ba) (w 0x23d410580870422 0xc52069cbb507ce 0x7145d280d3027e 0x844004820b07ce)) (q (w 0x2502069c087176a 0x4fc47a81f300c6 0x82c14983430352 0x21c5da82110012) (w 0xc244fc87fc83ef 0x169c47a805d061a 0x3742f785ed03e6 0xa4c06981f70f7e))) (q (q (w 0x84400480cd0f5a 0x752069c087176a 0x6c405082631822 0x1c620fbc0870526) (w 0x54c38b87fb138a 0x131431189430eca 0xdd40f981c50596 0xdd62be864505aa)) (q (w 0xf9c2d386c91821 0x6d41ba88f500ba 0x2ed414981f70ffa 0x21c00480cd0f5a) (w 0x1763e987bf0ff2 0xe140a9847d09f5 0x14cc23287fb0c66 0x1ffc3fe81b515ee)))))))) (q (q (q (q (q (q (q (w 0x17bc20284310f7e 0x7de5da89410bd6 0x7dc0d880a116d5 0x10145f4834507c6) (w 0x1742f585ef1282 0x82c3ff80cd0526 0x21c5da82110012 0x1763e980d30ff2)) (q (w 0xb5403184690769 0x4fc47a87970ffa 0x1741a181a50352 0x82c00480d30ff2) (w 0x1eb45da82930422 0xc5a02ec087019a 0x752031cbb5009e 0x2ed41a188f517a2))) (q (q (w 0x34e149825f010e 0x37409fc1e50bdd 0x7a44a041f78526 0x18c54383e70682) (w 0x98412f8bb5009e 0x4fa031c29300ba 0x7dc03180a1016a 0x17412f826101a6)) (q (w 0x17604380cd0526 0x17bc20581e907cd 0x21c04180b50012 0x174109826104be) (w 0x2da2031c293176a 0x84c1498261009e 0xf9a041cbb500ba 0x28420580dd1226)))) (q (q (q (w 0x34c03180830012 0x174109825f04c2 0xa4c5da80cd010e 0x17b4210859e80bb) (w 0x20e067831480c7 0x28d2043c2e310e1 0x16ec51a40cd8a4a 0x171c1738ac281a7)) (q (w 0x17602e82e881bb 0x188430f84c71491 0x424086413f8c8a 0x1cc0bd80af0162) (w 0x26fa057c6470876 0xcd444c40b18a72 0x18b42ee851b0a3a 0x6f2084c6450c56))) (q (q (w 0xa1c562410d866e 0xdd62ff883a83ef 0xce21dac2231569 0x4241dec6990da6) (w 0x1e0c3b9862d005a 0x1d8448d85dd0b16 0x2a543d644658c8a 0x6840d487fd0f2e)) (q (w 0xcdc3df81a508d3 0x200432382290b66 0xaca19bcbc100ba 0xc5406c8339056a) (w 0x1bb40a38bf90dae 0x13fc28285150ff6 0x223c2ae84c3097a 0xc6c01686470c8a))))) (q (q (q (q (w 0x13fc54243398892 0x16a42cc83b909f2 0xc5c0fc82130ffe 0x1a6c36a447d828e) (w 0x9fc15e83bc89f7 0x19142d488d10c56 0x2d5447843bd805a 0xc5c00484af0ab2)) (q (w 0x1ffc10981430816 0x11f43fd8505077a 0x112418d82e90c8a 0x1cb448d87271246) (w 0x1eb419c872911c2 0x1ff40d287970342 0x200419b87bf0352 0x2ed45e0836900ba))) (q (q (w 0x1cfc3af85f88287 0xa941dc846f0b32 0xc5427c84f703f2 0x17e219ccbb5062e) (w 0xef6279846f08ca 0x1d844d6856b13d9 0x99c1de83b9171a 0xda418982a5177a)) (q (w 0x1dcc08443bd8ffe 0xee42cc89230e9e 0x126c24c82d28213 0x3ac30782d288cb) (w 0x2eac08484f308ca 0x574312826706f2 0x10ba075c1f9035e 0xee4084c09b1312)))) (q (q (q (w 0x248c05785990ff2 0x1d9422b86810d0a 0xdec16a813f0eda 0xef40fc830f01d6) (w 0x243e987970f5a 0xba419c815502a6 0xcdc18d805d1002 0x146c28e84ff066a)) (q (w 0x189c0af816302c2 0x2f040d781b10c52 0x2ed43ff850f0ff6 0x2be0a185190ffa) (w 0xf4c075c5d10b41 0xc5c5278287167e 0x1fec05782130816 0x2ed417486250a1e))) (q (q (w 0x50c18d8bc100ba 0x293c14380ea815f 0x174174862507a6 0xc143fc40eb9782) (w 0x26fa09fcbc105d2 0x15a409f815f879e 0x1dec48d85df0862 0xdec13385ff0c56)) (q (w 0x13bc05786451172 0xc5c07587ff0b52 0x20045da831b0816 0x102c1598bc100ba) (w 0x3ae18d8bb50626 0x1dcc09fc5ff0c55 0xee40b0c5991246 0x20043ff85a903f2)))))) (q (q (q (q (q (w 0x2f04057864500ba 0x2ed417480eb0426 0xc5c02b815881d7 0x16a40b040578816) (w 0x15c0fc82130ffe 0x2004174864501d6 0x50c0ae831b00ba 0xee45da8bc1015e)) (q (w 0x99c5c1842a81d7 0x5863228911012a 0x58e5e0805d108d 0x169c2d488f10ffd) (w 0x102c0fc8b86860b 0x177c13381090012 0x1dec491891b02c2 0x2a5c31587ff0ee6))) (q (q (w 0x1914218844d0bfe 0xc14057831b0c4a 0x2f0402e880101d6 0x187a084cbb505d2) (w 0x1de431541618afe 0x17440086450bfe 0x95c1bd82d51782 0x10ac04a80090816)) (q (w 0x2bc18d8109141e 0x17440080eb060a 0x4265da82e91782 0xce60a98bcd0629) (w 0xc14057857f1431 0xba402e880101d6 0x6c408487f902c6 0x3ae2ff8bc1176a)))) (q (q (q (w 0xc14084cb0b0bbd 0x43c03988930772 0xba432281b50f2e 0x10dc0a1815d0636) (w 0x1cb448d87270e0a 0x20040578bb5159e 0x3ac3fe8bc100ba 0x78435d8282860b)) (q (w 0x19143ac85df0507 0x181c3ff43bd886e 0x29c14883bd0b52 0xda45ca82e9060a) (w 0x50c19a83370636 0x2ed4567872d1236 0x2f0402e8801015e 0x1f7a182c0eb0ffa))) (q (q (w 0xef414885a90c0e 0xda45ca82e90f26 0x50c19a83370636 0x2ed4567872d1236) (w 0x2f0402e8801015e 0xef618280eb0ffa 0x1f7c1e9c2130b41 0x2ed417485a70b52)) (q (w 0xc145e0805d1002 0x29c0da810f0212 0x2b3c396891b077a 0x1744008645086e) (w 0x50c0ae831b1782 0x42607587fd015e 0xa443cb844915a1 0xc16323864504ce))))) (q (q (q (q (w 0xc6c0da810f06f5 0x1ff4182814302ba 0x2f0402e880101d6 0x176a1dec0af05d2) (w 0xa0e32285df0506 0xa0c232c4310855 0x84c3ff85990772 0x29c047826103f2)) (q (w 0x1cb4491891b077a 0xcdc1b48b950e4e 0x1ff41828143066a 0x17440080af01d6) (w 0x1fe45da82e91782 0x6ac1fb40a78212 0x156c2ae84490f2e 0x20043238645014e))) (q (q (w 0x1ff40578bc100ba 0xf5c02b40a781d6 0x16a43ff821311e2 0x4243fc80a70b4e) (w 0x2ed418d814302ba 0x2f0402e880105d2 0x2ed42d383d2814f 0x17440085a90ffe)) (q (w 0x28ba057c2e91782 0x6c43fe40eb8bfe 0x200421b81630213 0x23720a1cbc100ba) (w 0x23720b1cbbd0682 0x2f0402e82e9050e 0x2ed4174862502c6 0x1ffa0b1cbc100ba)))) (q (q (q (w 0x1abc37a42838ad6 0x15dc1028581066f 0xfc2458597044a 0x5a427284e307e2) (w 0x1c5c39a892302d6 0x231c3bf87730d1a 0x45c0a987fb0a1e 0x2ed45ca802d0c8e)) (q (w 0x29c5e0805d1002 0xcdc102403f815e 0x5a427182250916 0x12c016864702d6) (w 0x12c26f85fa8097 0x1e0c2bb8581077e 0x1dcc34687170e6a 0x1fec28788c70efe))) (q (q (w 0x20045ca83b909fa 0x12e0538bc100ba 0x13fc28789a70ff5 0x12c4f64225976a) (w 0x231c3b989230b2e 0xc6415280d9044a 0x1744008283007e 0x58c3ff80af014e)) (q (w 0x26c004825f038e 0xd0c3df891104c2 0x102c1748bb51782 0x2444130809b0012) (w 0x11a201fcbb505d2 0x2bc02e88010c8e 0x2f04174829104ce 0x89628c83048097))))))) (q (q (q (q (q (q (w 0x37c072800b0dd5 0x5ac0b4800900b6 0x102c18b811711d2 0x177421883a10882) (w 0x1dec346891b0bbe 0x29c32288c70efe 0xddc13381630ffe 0x6bc3d682910f2e)) (q (w 0x12c3df82250ffa 0x17440080af007e 0x58e5da8bc105d2 0x9c216843101d5) (w 0x554004809b04ca 0x143c3fd840b062e 0x29c02e880102c6 0x2ed41bb8267015e))) (q (q (w 0x12c3df82e91782 0x38c5c5403f807e 0x12e0b5816901be 0x1982071c5ff0c59) (w 0x19142ff862d0afe 0x2bc053805d1002 0x2f0401f87f90286 0x11246008796807f)) (q (w 0x15741dc87f90862 0x248c45e8599159e 0x191446387730efa 0x2f0402e88010c8e) (w 0x1ffc0fc80af014e 0xba45da803f0426 0x248c54f859881d7 0x248c23e41638ee6)))) (q (q (q (w 0x58c262855f0e4e 0x51c3cb87ad0892 0x1fec1a181a50342 0x13fc28c85050f7e) (w 0x2004323864501d6 0x7e40578bc100ba 0x2ed401f82130ffe 0x185455740eb85d2)) (q (w 0x58e32285db0c12 0x2404d84ab0859 0x143c2b487fb02a6 0x6a43df821109fe) (w 0x10ec3fc803f0862 0x3ac3fe81b10f2e 0x2f0402e8801176a 0x3cc335422585d2))) (q (q (w 0x3940bd86f5060b 0x5a4055805b01be 0x1dfc22b868d02d6 0x16e2208447118e) (w 0x29c3238117044a 0xba401f82130ffe 0x1eb40d487bf0fa6 0x2ed40d88797035e)) (q (w 0x1ff45e0805d1002 0x12a427b40ab81d6 0x13fc28785690ff6 0x2f0421881a90f7e) (w 0x37e05580eb0ffa 0x16641dc88cf084d 0x1dcc08f89230ff6 0x2ac06f88c700b6))))) (q (q (q (q (w 0x191c218843b0ff2 0x2bc053805d1002 0xfc10987ff03f2 0x6a43df87d305d2) (w 0x6bc3d681b10f2e 0x2ed45e080eb0ffa 0x5ac054817a80b7 0x248c14185968153)) (q (w 0x17440088c70ee6 0x1ffc0fc80af014e 0x2f04174803f0426 0x1dcc07140ab976a) (w 0xee42cc8923014e 0x143c3fd84ff09f2 0x1ff40d487bf0156 0x84c3ff81f901d6))) (q (q (w 0x2bc1748bb5007e 0x177a055cbc10c8a 0x115c346891b0152 0x1914463877f0ef6) (w 0x58c31640a98c8e 0x248c428874f0ee6 0x146c14185970e7e 0x17440086450a3a)) (q (w 0x1ffc0fc80af014e 0x6c43cb81a90f7e 0x1ff402d81af0f5a 0xfc1098bc101d6) (w 0x177a06fc2e9176a 0x1a3448d804b04fe 0x2a43bf877b01e6 0x2ac08b80df118e)))) (q (q (q (w 0x1efc3cb87ad00b6 0x1ff40d481b1035e 0x200432287d301d6 0x2bc0538bc100ba) (w 0x2ed401f82130ffe 0x51c27c403f85d2 0x29e48d88d080b7 0x288a054cadb0de9)) (q (w 0xb9c31c40ab8386 0x2bc57a8612815f 0x13bc02b40df92ba 0x237411d85a081c7) (w 0x58e139879281d7 0x13f20b4c6970d8d 0x1dd4368416b8772 0xa6c4e0417b8c96))) (q (q (w 0x9fe0a98a4e844b 0x299a19bc3490629 0x191c32183330502 0xef62b2811086ef) (w 0x1f1a1f8c20b0815 0x5fc1b18469823a 0x7fc39e889688fb 0xb44d4448b805a)) (q (w 0x20841e088288937 0x137e01687f4895f 0x18e2234c13108d1 0x7fc3ff4533868a) (w 0x195433a45598fea 0x160632a886a8adb 0xc010821d04c1 0x49c09887ba8b17)))))) (q (q (q (q (w 0x1ffc5f087f88bc7 0x93c44583628bf3 0xee42cc4609805a 0x1c430446158b4e) (w 0x18865be869e8c13 0x1922311c45d0bdd 0x282a313c02d0c9a 0x9c41b74629805a)) (q (w 0x102620485d08c67 0x20822e8c0f914b1 0x1fa440d465f80fe 0x22c59d4661912a) (w 0x16ec14e85ec8ce3 0x1a1636784e48d03 0x182234dc1cf04c5 0x1444376460983fe))) (q (q (w 0x1b261708c228d77 0x2cd2367c32d10f9 0x10f454d46d38426 0x1bfe11e8bbc8dab) (w 0x1cf628a85110de9 0x27fa3a0c3dd0b49 0x145435d47618982 0x1dd60478bfe8d77)) (q (w 0x165a3bcc3f91101 0x14142ae477b935a 0x1fa61eb8b468efb 0x211e25d84c114b9) (w 0x155a42fc3d7141d 0xf5c508487d825a 0x16d634c85b49103 0x189e2d4877b0c4d)))) (q (w 0x1a7a34cc4670bd9 0x152c521488b960a 0x225e2be893c8a97 0x15d244cc2811721) (w 0x99c130440f881e 0x19c58c48cf83f2 0x11a3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,516155),(28,1049431082355728518),(29,4239536166933935209913535662506119),(31,10604224575),(37,5760432126539666074735619711574022),(43,65893947393870761792094364),(45,990912328102273181),(46,132504104452159),(47,869298093988094104),(48,14563156031),(49,8892393622246572556431),(50,1067447680156934282),(53,1966185),(65,846779546229465235),(67,25390246441296929262764057),(83,15680295474736128458800),(84,34155253799430815851380785),(85,9335133493863080468661),(87,139104060145844),(88,123709890961565),(102,9335115474518849102011),(105,9335137998014611202235),(110,1139543209493823661),(111,9335133493863080427692),(113,547230857286301562250231775387),(116,9298244509316429734088),(117,1135039063264731306),(123,842260551761551502),(132,12953198688),(134,14905532195049333653533),(135,12416393279),(136,1835103),(137,14056995480657270898744),(144,196819762872358),(156,87421711769734),(159,1711438235534458972),(160,120407060603014),(161,86866855059519),(175,1013430327245922507),(176,1693423836421038136),(177,5829819707764255350814),(179,9298086833846011830353),(180,1918668573440592896006),(181,120410617364555),(184,3187019),(189,563001636642340924),(221,235301998436383),(222,222104838832168),(232,508955140767023151),(233,76171218835662161023672476),(242,15637733510),(245,12416442431),(251,869297544769167533),(268,1062978717159375020),(271,8633945522390900760714),(274,8892393616749014556841),(277,47189460052425859839010432891090083866),(319,8080516174183870578843),(321,1917027),(322,33851841631294956146851856),(335,7084346957107501006992),(349,1058448728715903115),(351,126034796609696959604080660),(359,1139543212648267957),(370,2361439975203838165016),(371,134706013634740),(372,11678236735),(373,986391685037899935),(374,1080977166776803345),(375,12416565311),(377,12416557208),(383,38689094494810157191938090),(386,15089576277628300705802),(387,94904034426425421198606367),(392,58337570675922776699854991),(411,1139513522210095258),(412,986399381686542483),(427,1058466322848104590),(429,563001634830377008),(432,7600761199081552486428),(433,1288079525166702606),(435,14757683523982301970462),(442,138554572185712),(443,309519165813099835279980863505),(446,220457719136328),(465,8744810635517526139046),(471,132506990485680),(472,990912328639144095),(473,1139543211977154768),(474,18438258805648117498970122),(477,27506161805062804009533446),(478,14832771167),(486,6775141880085588885621298107613254),(489,129758144192687),(499,106115557187752),(504,846779546028318867),(507,10201342041),(516,1135039063398908045),(517,103366643761299),(519,13208337185018791714891),(529,7711671377345536802966),(552,116562259992721),(555,3547423),(562,113813010628689),(564,981870484633411611),(574,708167594684214037983493611534),(581,32644945066125572801159182),(583,1058448728716075162),(585,126034796753829742013726740),(586,527418073891008798754985894024),(587,14832787611),(589,32644945066126123295170586),(599,8265123242997524987979),(613,14564294809),(616,846779546699251858),(617,123709622419609),(618,132506252378321),(623,1523775),(637,174276083023912),(655,37480131907821365445066780),(660,1139531116543705242),(661,121510733349021),(663,1135039063265091786),(665,1139544861982597307),(670,8597119600882410184846),(673,1135028616763613340),(677,38689205188786497910145055),(681,14462679751585358790686),(683,213856219643910),(684,128655343083563),(688,138552290484302),(694,436900847076114494),(700,196820165247014),(704,436900846807679038),(709,70729023428980979902242951),(730,33853944816841031007174696),(737,139103992930477),(744,10268893322),(753,711654509138894875),(764,100953939941841238550511630),(771,1058449279075877039),(772,32342123247851515010080785),(778,1630433370859986986),(780,114852675792873178171670585),(784,38689094494803559316799526),(785,1085495067438088337),(787,37783101309056862575353898),(788,4722789854223926706202),(793,96718788444595699803717679),(799,9335115471769533120691),(804,233105055793214),(815,8265069139324829949967),(816,8855301942176215605295),(817,216055242899462),(818,218254266155014),(819,213308745809960),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,986403778591932555),(824,1085463728873529489),(825,986399379740115086),(826,4722803383716721328190),(827,3547451),(828,1135026963334570077),(831,3481873),(832,9335137998013805895825),(834,1906774311216278323433512003518490),(837,3514653),(838,3547421),(839,2842911),(841,3514655),(842,4722789855321559056398),(843,216057524879400),(844,1085497267669303441),(845,792729753027199111),(846,216059672625224),(847,237503102304318),(848,990912328437547147),(849,3186983),(852,3186987),(854,164378196393990),(855,3350827),(856,1013431426891784399),(858,3481903),(860,3547439),(861,1824026575072108616),(862,3186995),(865,3350835),(866,3219787),(867,1765436345381347334),(868,11806353092076257116185),(869,3416379),(870,3416427),(871,1842040971433844776),(872,208915598639164),(873,9335110967618539217053),(874,111225898334040836526579789),(876,218258695880776),(877,15637995687),(882,309514329630174497402903814192),(883,3547457),(884,3285329),(885,3099395317538511470598),(886,222656742391880),(887,132506923425997),(888,130307833077937),(889,94905289007684416478355482),(890,224306009833544),(892,179771359182854),(893,563003285842886718),(894,1085491220020134095),(895,8744598960837414461610),(896,181972664418344),(898,3383631),(900,3481935),(901,3514703),(903,9298244509316631060680),(906,9298244509316631068872),(907,3383643),(908,104576031414278396255133725),(910,3514715),(912,13652112894997371240532),(913,96718788228421268221132829),(914,1085489020191482032),(919,7121154843320854896670),(920,63145794036037720617211347521329856569),(922,3383655),(923,3449191),(924,3481959),(925,29319808829433625991946266),(926,1837537373954220104),(928,129207314497675),(934,472924145462968364),(936,203418040418354),(937,3088753),(938,37783101309046965024546833),(939,1053937981860438171),(940,13577312604388730871887),(941,91277847263391892178780174),(942,3416435),(943,3449203),(944,12987084341976450588745),(945,1053958323832209555),(947,38690238436163498361454648),(948,8265069165717538734161),(949,176480206962750),(951,716150962343518254),(952,1139543210836205768),(954,8670956117324985655441),(955,8634058125577939419334),(956,37480722275694266527842348),(957,1914089222441812010),(958,106390195055573523063595088),(960,4722789856972907184176),(961,3383667),(962,38690238436163497690366014),(963,230906032537662),(964,9298244509316563935374),(965,235304079048766),(966,9335151511563212128460),(985,199018785882154),(1000,747772005199160331514836926478),(1002,990912328639307915),(1011,1134992872366907451),(1012,1058466873409659027),(1013,138549069258782),(1014,11806425166163170754577),(1015,1139544860908855483),(1054,8264925050529462878257),(1055,12322934001327489499206),(1056,14832836817),(1057,113813011112078),(1058,91276186993368266130579473),(1059,37783101318063511738679336),(1060,37783211921949166332772408),(1061,1080987066072694873),(1062,6420237140058287759494),(1063,1058459725644046478),(1064,3449209),(1065,3088705),(1066,13577871088677286715472),(1067,8264979067335235330075),(1068,3383599),(1069,34156139337730742043402257),(1070,38689906309194081282752568),(1071,1058466322915647623),(1072,38689906309194081014251576),(1073,206715971575896),(1074,227057741840446),(1075,4722888952109372784696),(1076,4722803383716721393726),(1077,4722803383716452892734),(1078,986402131404865678),(1079,1080959577744744497),(1080,3099395317540793450536),(1081,4722848419711518490662),(1082,522479685490901054),(1083,38688024574640084908064782),(1084,1058466873409667279),(1085,1085481323139809415),(1086,14351832618768288333830),(1087,202868486029374),(1088,8892389113150192607367),(1089,37480722275684918531293224),(1090,1058448728514674830),(1091,96718788444595699803684911),(1092,8855419025868775497821),(1093,38689094494810157191872538),(1094,8855139778499468304443),(1095,12987016787982040104977),(1096,12886425663),(1097,12322934001327489499150),(1098,1080943079768596527),(1099,132502963200105),(1100,111225898279992691517825041),(1101,111225898279984445247660080),(1102,1020096748104649192440517345328),(1103,104576695564619044209549341),(1104,38689795678274732215959600),(1105,1085484072322023622),(1106,8892375595203142484102),(1107,11179150281119902154766),(1108,2629947),(1109,1139543212648366288),(1110,139104396075210),(1111,851266649557827642),(1112,106115288629401),(1113,3121505),(1114,1139513522008596634),(1115,932341339932188806),(1116,102816753819818),(1117,11806492703664504176669),(1118,3514721),(1119,8080606234080313499791),(1120,4612095881731767664669),(1121,316941969976585272188461531210),(1122,1693415588674338872),(1123,14020088508102268911676),(1124,139103322218696),(1125,1139531116141191322),(1126,7708246653142632420912230145163352),(1127,96216797290539),(1128,96768767647759),(1129,113813010702478),(1130,123709286916303),(1132,113813010628743),(1133,4280040977606113722424),(1134,1135039063264690346),(1135,139103053766856),(1136,3416445),(1137,213310893555784),(1138,1139516821147631770),(1139,986391133402873998),(1140,114363102093451),(1141,8633913992245169733770),(1142,102815008776326),(1143,702645111263797276),(1144,1062978718233223343),(1145,932341340804694166),(1146,1085473625686343855),(1147,2892111),(1148,29319698108434588064948238),(1149,1013431426219999344),(1150,3416411),(1151,114363102470286),(1153,123155906568222),(1154,1835137),(1155,62871780463815627174445190),(1156,4612109392530649776157),(1157,9297942725251046023214),(1158,128653464461342),(1159,128657893646432),(1162,132506990280872),(1163,132505715417264),(1164,986402131606552718),(1165,3481969),(1166,1135030266030686301),(1167,1135039063399211180),(1168,1080987070167130256),(1169,3383659),(1170,563012083009650762),(1171,1013431426891849928),(1172,10551947471814895312910),(1173,138548129734672),(1174,96718788228421268019732497),(1175,118760544583763),(1176,118757322809415),(1177,103366643843242),(1178,70730204160228680669446282),(1179,70730204160225930347012234),(1180,3039553),(1181,932356183339155594),(1183,8634062630277010899082),(1184,9298244509318241452204),(1185,102816753819802),(1186,1053937981860438159),(1187,9298244509314483323048),(1188,9298244509315087335596),(1189,114363101986951),(1190,986391134476787871),(1191,37782437037097581654917146),(1192,132505379938511),(1193,15771852939),(1194,7084252354570109820987),(1195,8633918497494601515146),(1196,1135036313412165786),(1197,1855553422200864824),(1198,9335151511563211866284),(1200,11622025295916583059516),(1201,87421308977286),(1202,936862535503962271),(1203,72543814250580058970390670),(1204,9298244509318241820880),(1205,1918659564040838266886),(1206,32340684347767820887670790),(1207,1693423834541760568),(1208,8634062628074497925258),(1209,1058466322848465038),(1210,13355924648408021327914),(1211,15771754635),(1212,995415928333394062),(1213,1058469622188753101),(1214,111225898279992692725637137),(1215,114363102478537),(1216,1693423836219506744),(1217,139104396075178),(1218,76473265962754263198695580),(1219,117111814414470),(1221,6490997537324055806756441469468728),(1222,1058448728581857422),(1223,111225898279992692725645329),(1224,1139544862318485724),(1225,1666389593064939602),(1226,1139531116342493384),(1227,139104060408020),(1228,1139531116141166734),(1229,120410080493715),(1230,120410080764051),(1231,16443449524),(1232,120407194755214),(1233,945868085222645907),(1234,7969930299079226622057),(1235,990912328639144083),(1237,1139531116140675211),(1238,3481963),(1239,8855301946026721869968),(1240,139104060407989),(1241,1139531663749259406),(1242,103915594293390),(1243,96218677321870),(1244,96218677174414),(1245,16443408563),(1246,132506990543048),(1247,15101272268),(1251,123709823779020),(1252,121510196502728),(1253,123709890977992),(1254,1058466323049431179),(1255,119310971953354),(1256,14631419999),(1257,1139543212648243404),(1258,1058466322915647686),(1259,1139544861244612796),(1260,79167991570447),(1261,95667175546895),(1262,120410617782426),(1263,563001636373905464),(1264,38689094629935189986885658),(1265,8634067138824709456076),(1266,11806479192865823457309),(1268,986391685037965471),(1269,916185040805901156987932467227),(1270,13356005721448725102666),(1271,32342381650910976496230442),(1272,134702725243050),(1273,10551960980964509982742),(1274,4169401061503018410001),(1275,12765709902292852490266),(1277,139103993192653),(1278,936862535235395729),(1280,228707009282110),(1281,38690238350587407786033181),(1282,1842029975445053484),(1283,15200693646216236204092),(1284,932332544376094859),(1286,38689094494809606832078874),(1287,114363102478471),(1289,29319808793404828972982298),(1290,130307229155533),(1291,196820165476422),(1293,6490995047542363481205526642491438),(1294,12765561280205473407007),(1295,911161349783889529181959749704),(1296,4280113052794485407824),(1298,2596388618048186500223332623048721),(1299,1062978719307120844),(1300,8670983144970466771151),(1301,869297544366366874),(1302,10551893428619366842385),(1304,16443400372),(1305,72846488431781304051679288),(1306,1139540462862344379),(1307,120960977158227),(1308,990912328639324365),(1309,4722789855321559089174),(1310,12322848423588720156679),(1311,3357681263619953197062),(1312,15975456864323064266808),(1314,114852675792873177769017395),(1315,1139531665762648237),(1317,32038452888361113923944458),(1318,1135039063264952522),(1319,792729753094414482),(1320,96218677100583),(1321,200666509836360),(1322,33853944816845430664527933),(1323,64383048328715367900954771),(1324,84122774159498),(1325,138550143000622),(1326,37783101318056363772248104),(1328,37783101309060161110409278),(1329,111225787599529900205940815),(1330,9298240006267497734348),(1332,316946806048744554688426737712),(1333,129758144471245),(1334,7383693401798483610300883088785451),(1335,139103053611165),(1336,200664362090536),(1337,139104060408025),(1338,114852675792886373922201692),(1339,132506990485703),(1340,1085495067505336465),(1341,12322848430735546228806),(1342,1067481768373346442),(1343,132506923524301),(1344,1630361895557636173),(1345,316950433269001833483577524284),(1347,1139516821147566234),(1348,986391685037965469),(1349,12685041810),(1350,842271548018737298),(1351,102815746965650),(1352,1139543212648243401),(1353,15200693613227263066160),(1355,9298240006266491060411),(1356,1058452027854921882),(1358,38690238436155800974508092),(1359,120960977158219),(1360,139104395952333),(1361,9335137998014477091020),(1363,8043492070650799120522),(1364,3099404326940413845510),(1365,8892389116998885998797),(1366,96718788498638895332155448),(1368,1139540462862344349),(1370,17531343052985563827470346),(1371,4722888954308798857278),(1372,1085473625417834557),(1373,139104597016685),(1374,130306826453197),(1375,114363102011527),(1379,1058466323519676623),(1380,1058456975590146186),(1381,32039633624114613744893962),(1382,1103511116020621519),(1383,1585329197751697487),(1385,986399382491603098),(1386,1139539913442230472),(1387,936862535503929483),(1388,8265136760399987286172),(1389,1842034374364004401),(1390,1139516821147631786),(1391,196825936887906),(1392,114363102478351),(1393,9298244509318241714379),(1394,132505044336841),(1395,8634058125577939419337),(1396,1801471740275482642),(1397,9298244509316631068777),(1398,1612342548104814662),(1399,990912328840200339),(1400,13355924648406880313355),(1401,1842007985548001320),(1404,4612082370932885651512),(1405,123709823779017),(1406,1139539913442271444),(1408,792729753027223687),(1409,139103322218713),(1411,9335137992516986142927),(1412,1139544858761240749),(1415,111611974123661),(1417,104575551798932480008347677),(1418,87421510336647),(1419,851283140420542555),(1421,87421510377614),(1423,1842004685268148230),(1424,1441220604597878837),(1425,1747432393037717551),(1426,1824007878944710662),(1427,123709890822301),(1428,13429788193594314203180),(1429,11806492703664504217625),(1430,1819489987075645487),(1431,102816485294234),(1432,1139540463198052540),(1433,1139531116342476954),(1435,96768768532615),(1437,1085463728873414798),(1438,1058449279075868826),(1439,129206173786287),(1440,96218677100678),(1441,1139544860908757171),(1442,896312544523829383),(1443,120960977551507),(1444,1085497818096607449),(1445,120411087610010),(1446,936862535235526815),(1447,1630433364417462314),(1448,8670951612624504479882),(1449,16443138194),(1451,132506990272685),(1452,15975159617400802197518),(1453,9298023808193931870364),(1454,98416425255046),(1455,8633913992244431536262),(1456,114852675792886373519163437),(1457,981868288160776281),(1458,18438037404183536125165574),(1459,100949253964441708053258310),(1460,102816082509963),(1462,114363102257291),(1464,869297543829471378),(1465,1135039063399309484),(1466,129207314800810),(1467,1918673077040152985610),(1468,203417436643410),(1469,229255959691314),(1471,1085473625619234989),(1472,9298240006265349947546),(1474,1049453076279795854),(1476,138553095790682),(1477,15717511525130361974661126),(1478,203417436643378),(1479,15772262570),(1481,12886327359),(1482,10603716655),(1483,38689094571372449563402262),(1484,8264843975289668640829),(1485,7600896314770914394139),(1486,8264843959344266731547),(1487,106390195055573523063570461),(1488,132506923147434),(1489,623989789920938291659305222299),(1491,17531121683048928624328710),(1492,1139516821147066461),(1493,106114953126063),(1495,96768768688296),(1496,842269899086995624),(1497,106114550276159),(1498,12483543103),(1500,132503232192687),(1501,1062952872394317853),(1502,846779546095444138),(1503,10603733055),(1504,12886196287),(1506,96217938935951),(1507,264948488215860274008162517009),(1511,1085495068646342832),(1513,15237433987234829778958),(1514,1139513522142945450),(1515,139104395583661),(1516,842269349196808334),(1517,1139543212648366256),(1518,1139540462124204220),(1519,132506923163821),(1521,9335137998014477091017),(1522,1657395039200706608),(1523,1657386792527601711),(1524,1139516821147680944),(1525,38689574240771459292577806),(1526,1085491220020134100),(1527,1139544862318485692),(1529,38689094508322055585660957),(1530,8043492043707663343646),(1531,104576031423286146071388186),(1532,990912328639144093),(1533,13355929156955920621615),(1534,8043492053604476100638),(1535,1058466322915647630),(1539,1085471425857691816),(1540,1139516820946280621),(1542,123709823844433),(1543,132504104632497),(1544,128104850071694),(1545,8634058125027780444298),(1546,9298167934925336166493),(1547,131955220553809),(1548,918845935957803149),(1549,113252852031503),(1550,207996898847059396977672445958),(1551,1139545409590984885),(1552,13356040359),(1554,1080994218401956011),(1555,23575750664013640577925126),(1556,869297544232280216),(1557,1053963822531436699),(1558,37783211921949166332739613),(1559,5111627768877078370798842954579997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df632684490ef9 0xb0e16182c111e9 0x1c62054c43d0151 0x237a46bca2d0d1e) (w 0x840f24901875e 0x79601688648043 0x582488c8d50ad1 0x101c1c241618ca6)) (q (w 0x188a489c5ed122e 0x4a443e493d853a 0xbfa4afc66710fb 0x19a217fc02d03fe) (w 0x19b24c4c07b00ee 0x16ec2f649a98c06 0x244e24e89129383 0x21b24e1c4590bdd))) (q (q (w 0x27162d2897700aa 0x16e24f3c2df1105 0xee421449f994e2 0xfbc3a585b893ff) (w 0x282e2c683848e97 0x1f3a053c0a70dc5 0x82c4a04a118bfe 0xc6411a83589433)) (q (w 0x1a1c09a4a23862a 0x10c405c41358cca 0x290e04d8262945f 0x91c524c2630fc9) (w 0x297e1338067038e 0xdc2533c3870851 0x13ec19d4a7184f6 0x13ee25c81148677)))) (q (q (q (w 0x1e92542c09b04c9 0xbb6176879d086e 0x207a54ac03f1005 0x156c2af85050872) (w 0x2a6e2828a9c903f 0x1eb254ecc1b0fa5 0x9c43c04aa585c2 0x21fe43f85e0955f)) (q (w 0x12141f5807b1839 0x138c272892908ea 0x21a447e839f08ae 0x141c50086750d3e) (w 0x9bc3cb4ab3823e 0x29f2561c36f1583 0x3b253ec0590b3a 0x1e7a562c0c90946))) (q (q (w 0x1f8a568c7a70a0a 0xccc41d4af597fa 0x155c3a24af78f9a 0x145c28986f495ff) (w 0x2c2e0988a3a960b 0x2952586c6931251 0x2956315862f07ea 0x19d447e83eb09c9)) (q (w 0x562588c5031402 0x1cf20acc003000a 0xb1c0e246cf8d9e 0x2c7609887f49633) (w 0x3d259ac26f0c11 0xc843c840f58d06 0x2abe32d8aae8d07 0x31433286870265))))) (q (q (q (q (w 0x139451f84e28267 0x208c2d4882489c7 0x2ce632e8bf28d0f 0xc1a457c8af0f85) (w 0x141c38c430783fe 0x8ce11981c496ab 0xd4406e4b6b83de 0x70c1a7895c96df)) (q (w 0x58e0b187e096fb 0xa860e081c30541 0x225c1c11d1459 0x13143d843dd87ba) (w 0x10e4262878e8f63 0x2e1e2ad855d0f62 0x209a5c8c4c50f71 0x59a5d2c7c50a32))) (q (q (w 0x2eb62af855b0a0a 0x2ede41d85190f99 0x2eb45c385051721 0x1ec421b884a975b) (w 0x1ec62aa855b0aba 0x2dba343c687104d 0x16ec10c484b8386 0x2f0e21b886a96df)) (q (w 0x2b444178b63103d 0x135a40fcb87175a 0x10dc5db4bad8706 0x1c9c21c8bd2976f) (w 0x256e432895a9793 0x256a584cb0912b9 0x12644f14bcb8afe 0x18ec31e86130b92)))) (q (q (q (w 0x1f0408f88088c27 0x25f62bf897c979b 0x2f9243fc57f10fd 0x1e9c3d187a50b52) (w 0x2f4e2d4878497a3 0xd82453c8a7049d 0x1f325f0c1670a32 0x30aa5f8c7910892)) (q (w 0x7d401c4bfd87fa 0x19611f80648073 0x2b1211fc23f0811 0x904330440985a2) (w 0x2b165d98b928cc3 0xc0a180c02d0601 0xb41b34303805a 0x2ae16480aa86cf))) (q (q (w 0x22625b3c54d16cd 0x34404148998cb6 0x221e32d88868107 0x1d8236ac64d0da9) (w 0x194c5f245498a92 0x1df62a3877c8ec3 0x25f2496c35d1259 0xb4372497d8ca6)) (q (w 0x3760e180dc8dcb 0x1a1223ec02d08f9 0xb45064685805a 0x218632a8860941b) (w 0x2a6a2a5c65d0a95 0x15445cb4a9b8c9e 0x222e016888a972f 0x2fca071c0e3062d)))))) (q (q (q (q (q (w 0x151c5594bb3805a 0x221e1ae88869567 0x2fda2a4c6550a91 0xb41834be58a9a) (w 0x152e1af854a860f 0x2e5a2a3c5471535 0x15342714a9b86ca 0x2e5e21c841889c7)) (q (w 0x307a5f9c2370389 0x237e46f863b1542 0x2fde3cf897d1059 0x15a2600c5a91061) (w 0x13fc6064c038a4a 0x20d448e817a980b 0x1f3c03889289817 0x2e543f187a7105e))) (q (q (w 0x1e2c349847c981b 0x307611e88dc9837 0x1d4e3b0875310c5 0x187a431c00115d1) (w 0x111c3764ae98e62 0x74c6038946888f 0x20ca603c29311ea 0x5c554483d907a)) (q (w 0x7ac5ca4c1f8aee 0x30ae2b588389847 0x1f22223c441088d 0x29743984c3191de) (w 0x30ce08e830094bb 0x18f23e8c7d10fbd 0x2aec3b04c359192 0x1be637c838c9577)))) (q (q (q (w 0x2f4261bc387142d 0x7424c7c57f131e 0x10c45334bd185c2 0x10ac11d891e94cf) (w 0xf6c04a82610b46 0x14bc5a343db842a 0x232c1c24c3987ae 0xc6c43b4c3b871e)) (q (w 0x21de18c831503f2 0x1d0261ec3d71591 0x14c427b4741842a 0x31061d28396987f) (w 0x1dae1ae876b1259 0x2b5a5a7c1f9169d 0xb7c5384ad780b2 0x310e3b8838494e3))) (q (q (w 0x2dbc4c1823501b9 0xdfc1ff89bc846b 0x310a5b7c777084e 0x262a227c383089e) (w 0x2a0a4c5c8650dba 0x18d44804a838bfe 0x2d0e1638b429203 0xeae1d383ab0229)) (q (w 0x310e40e85190f85 0x1f62622c42107c1 0x25d2623c7df17ca 0x312e4098c498ad6) (w 0xc0a626c8151032 0x275a454c8bb1152 0x242c57c49d782da 0x15344124af98fe6))))) (q (q (q (q (w 0x15343cf482d905a 0x15842a68b88989f 0x191c61787c09713 0x31460a78a08985f) (w 0x2122629c2110631 0x29a2617cc2f0fce 0x191c321857f05c2 0x444464856898ab)) (q (w 0x1fb4341879898af 0x1dcc574468386da 0x1cfc49188510e9e 0x190c49289ed097e) (w 0x1cfe2b585a90afe 0x17340e1823d0c25 0x14944f18479132e 0xd41db423d8222))) (q (q (w 0x11bc5bc40358b1e 0x191c1708c2e8c27 0x2bbe0a58aee95d3 0x1a0a617c14f0d41) (w 0xeca341c6470c86 0x101c38a43b388b2 0x31665b7838f137a 0x315a62dc5ff15d1)) (q (w 0xece08884590766 0x13e262ec33311b5 0x209a1eac3d502aa 0x269a62fc82f0a9a) (w 0x313c3ce4c6188fe 0x1f142a687c6989f 0x26fc2028a728a9b 0x1f4c2a887f88f8f)))) (q (q (q (w 0x190c089862c8aa3 0x28e44f141138c8e 0x265c50a823c9473 0x12a455e423d8222) (w 0x318e08889bf14e6 0x25ea11ec4d50479 0x4424bdc9bf0952 0x129c2134c6582be)) (q (w 0x15a42a88c6509e6 0x26fc0884c658222 0x200462a87ac98cf 0x23ac635c86f18d3) (w 0x68c3fb8103004a 0x33c08881570352 0x1eb42ff873e8207 0x1cfe40087ff1006))) (q (q (w 0x33c52c811108b2 0x13cc1dc841f096e 0x113463387d509ee 0x319e2a8811118ca) (w 0x3194633847911a9 0x2992633c5510222 0x3194633844d08b2 0x1732633c1110aa2)) (q (w 0xd1451a86f100be 0x40c5fc8a590366 0x28a43ea845b0862 0x33c210844d08b2) (w 0x1f1c279841f096e 0x319c46a847909ee 0x17e2a8811118ca 0x33e3e9854f0ff5))))))) (q (q (q (q (q (q (w 0xf444df405f80be 0x13345a489bc8207 0x40c4e741b38dfa 0x1f562648afc8a9f) (w 0x301a4e7c5630221 0x6c404f88f507ce 0x2407c87ac9453 0x7c51487f705c2)) (q (w 0xf6457184b70b1a 0x2b944ea842d09d6 0x17c2938525071e 0x148c1c2811105aa) (w 0x28a6088805f0a42 0x7c39f89a30011 0xee427583d9096e 0xe141c78427085a))) (q (q (w 0x1cfe2928a650a42 0x273c51481110a46 0x17a514c55100be 0x5c37c49cf939e) (w 0x15d42bb859b008e 0x115c39a892302f2 0x2ec30f876d0eca 0x1ffc00485ff0ad6)) (q (w 0x191c32187d31006 0xee41cc8a29081a 0x2754571857d00ce 0x10b400f80ef0a4a) (w 0x273c1c784eb096e 0x148c1c28ae507b2 0x1544088805f0a42 0x148c4e785510e7e)))) (q (q (q (w 0x4442b2805f0222 0xe3c464405f80be 0x17e02f80ce82f3 0x33e464853715cd) (w 0x1d9a291c0570b49 0x10ec3aa45518c86 0x1fe43ff87970fea 0x236a37cc8011006)) (q (w 0x644323837515ee 0x44402f819d0fee 0x231442986828e6b 0x1fdc0cd81910e6a) (w 0x1a0e088805f033a 0x1fdc0cd81510df1 0x1be6088805f033a 0x1cfe140843b18a9))) (q (q (w 0x20043fc87970f5a 0x17c0ce87f70336 0x2e2462e47678222 0x28ca429c64718be) (w 0x6743fb86470b8a 0x28ca46dc11100be 0x12e408886471692 0x28a62648ad4939f)) (q (w 0x2af463189bd0df1 0x1be625484f713c6 0x1fdc25c89cf0d05 0x28a4088805f033a) (w 0x12a427b81510df2 0x17c0ce87f7154a 0x2282341c111099e 0x20b42d3857f0502))))) (q (q (q (q (w 0x26fc42988db14e6 0x2a94341854d189e 0x6440cd819d0fee 0x133c25c805f0c86) (w 0x153608885630222 0x1a0e02f819d0221 0x1be632185ff0c3d 0xa043f6843b014d)) (q (w 0x1f3c3e287910f96 0x15a408840a78f9a 0x153608889cb0a9a 0x2742416cc030221) (w 0x2a944f2454d8a9a 0x17c0888647032e 0x16a42bf855090a7 0x21241998af70f96))) (q (q (w 0x316440186470bfe 0x1fdc552819109fe 0x44402f8197033a 0x22862558b6e8aa3) (w 0x24943d348db8a9a 0x25943f683b90f46 0x7443b68af90dce 0x12e446d8735118a)) (q (w 0x1fdc55285510ad2 0x6440cb819b033a 0x153402f81110c8e 0x1b8442888c48aa3) (w 0x191c321886f06e2 0x23cc0a48b5e8e6b 0x2db41ca84ad0012 0x1cd402f809d169a)))) (q (q (q (w 0x1fdc1d98aa51002 0x12e4267819b033a 0x153402f811118ae 0x16745a043b38aa2) (w 0x2745a68965072a 0x30b43c844ad80be 0x1546323892b0f4e 0x17c1ca8101096d)) (q (w 0x4fe09f88028e6b 0x1f9449686df11c2 0x190c4de85a7095a 0x2a942a68c570aa2) (w 0x17c0c8819b032e 0x1fdc088856909fe 0x200a256c3b30d06 0x2745a0821318b6))) (q (q (w 0x1fdc088805f0322 0x1fec46087be8fdb 0x1cd43f6886f1006 0x191c256852f1392) (w 0x1fdc0cd819109fe 0x17c0cb87ad0d06 0x315c1d981110ad2 0x153c2a644ad8a9a)) (q (w 0x6743fb454f8222 0xecc2a784ac8fdb 0x4444e585688767 0x61421444ad8766) (w 0x17c27984f9094e 0x1534088815f124e 0x200a1d9c4ad0766 0xd2c0e244a78bfe)))))) (q (q (q (q (q (w 0x8d42c68315066e 0xac2ab44ad9156 0x1ef41188125015a 0x154c43b85b709ce) (w 0x1a7447182190e92 0x110425f85a7088e 0x200462a88c50ec2 0x17c0bb81110aaa)) (q (w 0x214436e87170b26 0x1b8c33f891b0dc2 0x1e5c323864306e2 0x12b44378035037e) (w 0x11bc24080d90176 0x2a942a184b70c4a 0x19c04c8187030a 0x1eb40c8819b0772))) (q (q (w 0x109c21687f709fe 0x1a0c2b48b4d0eee 0xe041bf84cd071e 0x65c4e8840d0732) (w 0xae1d9811100be 0x20ec57b83750c5d 0x2144253861e806b 0x191c32183710dc2)) (q (w 0x44402f8197154a 0x242c52d8848815b 0x26e4056826f0fe6 0x61c00484fd00b2) (w 0x3fc08084b30306 0x65c55285510c8e 0x44402f81910336 0x8665e2805e815b)))) (q (q (q (w 0x1db4373892d1435 0x25e410c84a70c3e 0x154405684b708fe 0x13fc0cd86470c86) (w 0x17c0c88197154a 0x15f41d480ad8222 0x22118c111099a 0x60c0c389b90cde)) (q (w 0x17c07f81010966 0x53c1c98008888f 0x26844bc8189096e 0x120608884cd00be) (w 0x61404889710431 0x111e02f84470902 0x1d842bf88990d0d 0x1b7c4708551006a))) (q (q (w 0x190c1b886e31236 0x25a4223886f0c8e 0x66c0c8882d0462 0x1fdc02f8197154a) (w 0x13342b484ff0d06 0xd61d9802b0222 0x12cc0c189cd0011 0x8c602f80ff0202)) (q (w 0x13b40048393096d 0x444266805f0296 0x18ac1998a10888f 0x238440186430c62) (w 0x169c13383710dbe 0x12dc1d48a77114a 0x62410c809708fe 0x191c3218741088e))))) (q (q (q (q (w 0x65c55284cd0702 0x44402f819109fe 0x53c2778ac88433 0x2694056448182a2) (w 0x25dc05183930032 0x8c40cd84810312 0x1fdc2b4805f006a 0x444266882d0d06)) (q (w 0x3152056c3b30056 0x1cfc1ba44818502 0x253418b44a78ac2 0x191c4248ae90636) (w 0x1cfc41d44e780be 0x111c25384e7104e 0x154405687410432 0x8c40c88aa50336))) (q (q (w 0x17c0cb87ad006a 0x1a0c3fb856909fe 0xac08884cd105a 0x13ac2b440358766) (w 0x109c2168187096e 0x444266802b00be 0xae1d98035071e 0x1ffc3df86f30fe9)) (q (w 0x1e5c44c8800806b 0x6fc61040ad8ff2 0x120210cc8eb043a 0xaa118c02b0862) (w 0x65c08843b3877a 0x15fc53443bd80be 0x191c32184478502 0x1206552802b0862)))) (q (q (q (w 0xac4e884591001 0x8c43cb44a78222 0x4444e8845b094e 0x65c3db84a78056) (w 0x4444e8845900be 0x111c3c744e78056 0x65c55284e7094e 0x10c402f86470c86)) (q (w 0xac08889d108b6 0x111e088805f0fda 0x214a253c2111681 0x1f341ba8b791272) (w 0x11bc23c84d5106e 0x4442b281911472 0xdd6223802b00be 0x135429084791471))) (q (q (w 0xac08883751076 0x17c08887ed088e 0x21442bf86f886eb 0x2a9405388530dc2) (w 0x17c0cd81970322 0xc62053c5d30222 0xdd2273c2eb1516 0x17c08887ed014e)) (q (w 0x1f1c11e40a79006 0x29c2928a3908f2 0x29e223802b0222 0x8f601586b10221) (w 0x1cd46178aef0011 0x17c1c289bf08f2 0xac0888453089a 0x29e22380a7047a)))))))) (q (q (q (q (q (q (q (w 0x16842d385ff0225 0x13dc08b894f03f2 0xc8c3b384d508f2 0x2a941d989d1014e) (w 0x200c3fa81110056 0x44e02f81110fda 0x1fc211eca370ea1 0x216412787950462)) (q (w 0x19c43783710dba 0x2e0447381f90426 0x191c32184d50966 0x44402f81510056) (w 0xdda118c479014e 0x1ee43d4878f0afe 0x2a9426a82310f6e 0x6440cd819d0fee))) (q (q (w 0x44402f802b0862 0x17c0a884f708f2 0x44e08989d10766 0x29c21883db18d5) (w 0xac089845b08b2 0x44402f819d0fee 0x70c48f42318012 0x129420f86110b3e)) (q (w 0x60c06480d7096e 0x159422c80a702b6 0xac2b3805f0322 0x2640c440c98222) (w 0x12da0c1c10101af 0x8c407f847b0846 0x159c089805f0306 0x322118c1110056)))) (q (q (q (w 0x29c089823112a6 0x44c229844d070a 0x29c532802b0222 0x4440898459089a) (w 0x3ac4c640c98056 0x10c463442318426 0x2a5c210823110de 0x116405380c9089a)) (q (w 0x1fdc015811308b6 0xef4088805f033a 0x44e202859e8193 0x8d41738bd706a9) (w 0x3244c882cf0b76 0x6740c88767014e 0x444064852500be 0x1674273423193a2))) (q (q (w 0x13dc23c847f132e 0x17c118815109f2 0x4444e88525014e 0x200202fc3bd0192) (w 0x116c22c87970902 0x1fdc015811100be 0x2194015c3bd0d06 0x29e1d185ec80bf)) (q (w 0x1a12064c02d1559 0x44601581270656 0x1572118c10116b9 0xac21c80751792) (w 0xdd63478be485cf 0x21a42a588e10c31 0x1c921bbc02b1402 0x300441943b38806))))) (q (q (q (q (w 0xf6e47e8be4877b 0xac4148b6310d1 0x101614a82628807 0x2b62211c5bb075d) (w 0xac434444786fe 0x1206446881a889b 0x235a252caa506e1 0xd7431944e7823e)) (q (w 0x13b621c8a2489d7 0x2f94020806f0265 0x1c1438b841909c2 0xf0421c855d0e4e) (w 0xac27640418056 0xac1ba817e80df 0xdd6147869a8267 0x221dec3bd1069))) (q (q (w 0xc6c5de44ed8422 0x23c22a1c36d04ce 0xcea203c40707fa 0x150c1b8433b857a) (w 0x25745848c288a87 0xac4f0454d868a 0x15465fa87de8a9f 0x154e2dd8bdd1379)) (q (w 0x5f22b0c02b10b9 0xac0c0417d8056 0x157e015855e8303 0x5fa2adc02b0ab5) (w 0xac447417f8056 0x139601584e48b6f 0x1572270c02b09c1 0xac274455d8056)))) (q (q (q (w 0x1846015889c89d3 0x106a20cc02b0831 0xac20b441b8056 0x1076015841c882f) (w 0x242230cc02b0d29 0xac4ef46318056 0x190e01589f28c67 0x1a7a323c02b10cd)) (q (w 0xac3c3466f8056 0x1a0e0158a008cff 0x1922347c02b0f15 0xac1e646498056) (w 0x1a560158a0c879b 0x28f234fc02b1475 0xac53d46e18056 0x79601581e48dc7))) (q (q (w 0x21aa1adc02b06b5 0xac58946f38056 0x1c960158a608df3 0x2ada39ac02b10e5) (w 0xac510473f8056 0x1d9e01588608e93 0x2eca3b6c02b13e9 0xac33a47878056)) (q (w 0x1e2e01588748ceb 0x1e122fcc02b0bf1 0xac23e47858056 0x5ee015817a88fb) (w 0x1a12314c02b0c51 0xac2c046858056 0x15b6015856c8b03 0xbfa313c02b0c4d)))))) (q (q (q (q (q (w 0xac3c042ff8056 0x188601586208f03 0x222a3cac02b1621 0xac5c347bd8056) (w 0x1ec601587b08f8f 0x2aba3f6c02b1671 0xac45347f18056 0x209e0158bca8fe7)) (q (w 0x302a416c02b17a5 0xac60d483b8056 0x214e0158b969093 0x207a42cc02b173d) (w 0xac4ad481f8056 0x21860158a0290bb 0x1daa432c02b1505 0xac5e1476b8056))) (q (q (w 0x21a6015887e90cf 0x262a435c02b1615 0xac461486f8056 0x21ce586868e8057) (w 0x17ba43ac71d0d1d 0x4421bcc56706f2 0x49c34241118a1e 0x97c01082608d0b)) (q (w 0x148e10985228043 0x130e25e84c30de9 0x21de21985030ab9 0x19aa43fc11d02fd) (w 0x314375488b81e2 0x76c5b240c5890e 0x93c05e80470026 0x1ae40c0817f04a2)))) (q (q (q (w 0x1572009c2b908ae 0x4c1b7488d91ee 0x19ba009c6e706e2 0x53415d488f88ae) (w 0x2266373866e8577 0x1fc244ec213136d 0xe5c25b47f186ba 0x23061fd8c44914f)) (q (w 0x2752461c4c50ab5 0x21121d6c3ad074e 0x9ce0bb8b9504e6 0x22da422c15109f1) (w 0x24d421748c5950a 0x157447b885291af 0x12da46dc6450872 0x16fc5c048e7892e))) (q (q (w 0x31042b448f18b42 0x108c61a48f7896e 0x47c45749098b76 0xb2431d48af8262) (w 0x242e57f85b88593 0xeda48fc3fd07c1 0x24960ea801b1842 0x1c36386845702fd)) (q (w 0x10ac05c804d00c9 0x22e645c8932809b 0x242a493c71d17c9 0xc0a485c20303fa) (w 0x1fda495c22f044e 0x14dc5504935954a 0x253e32b87f69273 0x1c2c5f28c050831))))) (q (q (q (q (w 0xf0435986b711fa 0x1ade27f8be48d67 0x256e2928be31191 0xee408b870d0831) (w 0x1062279c4f31666 0x13fc38485690862 0xf040bf81330d22 0x1a4602f8a928267)) (q (w 0x2f72384c07102fd 0xfec513470d8b76 0x84c2a149778b3e 0x163e0f7858e92f3) (w 0x1924348891b1135 0x262e5bd86829137 0x19ba4d2c45d0bd9 0x25e43f249c99482))) (q (q (w 0x24b61b4894f125a 0x156a4e6c3d709f9 0xf0403749cf8a0a 0xd041438bbc80df) (w 0x26b432443418416 0x193402f8a0693a3 0x36415949df8b52 0x27ce224855c93c3)) (q (w 0x11244f98ba90bbd 0x257416380de93eb 0x18e2501c20b1403 0x260a503c34913e2) (w 0x1bfc4a04a0d8426 0x1c2c34746ff8bd6 0x286e30685329423 0x1d5e18a87570625)))) (q (q (q (w 0x1fda37fca190dfd 0xf0427440ad815a 0x16ec4ad863c9433 0x1f42510c8031002) (w 0x158c2f186090d66 0x1e5c3fa8075033a 0xa5c14e87e50eae 0x1fec2f682670526)) (q (w 0x2cc44dd852511f6 0x200c0d486390c7a 0x241432988010c96 0x1f4a14bc7ff129e) (w 0x6c40ce879709ce 0x1fec27f81a90f7e 0x5e43bb44e78a4a 0x23ec27387f902f3))) (q (q (w 0x24144a786450a4a 0x192c40185c50ffe 0x1fd2273c6531002 0x1f943ab83b90916) (w 0x99c14988a313b6 0x67448b83a70fa6 0x1bf424f83851376 0x1ffc482894f0362)) (q (w 0x20042e285c70b4e 0x200c273863b0ca6 0x4743f9448b8c96 0x1fd40ce81ff0fa6) (w 0x1f943ab879700ea 0x303c149829d1686 0x1ffc0d487bf04ce 0x47c099449f8b8e))))))) (q (q (q (q (q (q (w 0x7cc4f183790ff6 0x1f4c0e28a3100e6 0x6c40ce82cb0f2e 0x122c3fc849f06f6) (w 0x171c2e284e70c76 0x200c0d487bf0c8a 0x241432988010c96 0x23221bcc7ff129e)) (q (w 0x23ec3fc877714ee 0x18f414b85250a6e 0x194c400890506f2 0x12b214bc64b1006) (w 0x29dc0ce890702b2 0x14944dd86810526 0x2cc422c89091192 0x16ec51086390c7a))) (q (q (w 0x192c40181a9052e 0x253c48286531002 0x2a8c03984f2852f 0x264424c819d0fa6) (w 0x23ec1c287f90f2e 0x894218846708be 0x200c2dd89c10846 0x4cc3fd43799002)) (q (w 0x1f4c4f1811d00e6 0x18dc0ce85671462 0x117c47d87f90f2e 0x1efc2f6822508ce) (w 0x1ffc1a287f50352 0x303c1a881c506f2 0x20044018297069e 0x253c48286530c96)))) (q (q (q (w 0x1cc09942258c8a 0x17bc3cb87d30ace 0xe8c0f481b1033a 0xf04093849b0fca) (w 0x1ffc3fa81a90f7e 0x11e426a41338b4e 0x1fe409987fb13c6 0x171431a831b068a)) (q (w 0xd440e28379044a 0x200c14b834f181e 0x2414329864b1002 0x24144e38645129e) (w 0x18d432988010b8a 0xa5c3258803044a 0xd464df86fc8267 0x8942e286350266))) (q (q (w 0x192c4008803052e 0x1efa099c9050ca6 0x6a43e987971706 0x1baa112c19d0362) (w 0x28740608485008a 0x3438e87950df2 0x1a7c347869302fe 0x19d4226839f023a)) (q (w 0xde61f583c8852f 0x10c00681fd12d5 0x1a4c34f817f0606 0xb434186cb0d1e) (w 0x7fc52787e48747 0x1e1c181826703f2 0x19dc11287f70642 0x1fd4347866f0d26))))) (q (q (q (q (w 0x260222fc1170ffe 0x11fc159448b8ca6 0xd1411883148937 0xf0446d844c893f) (w 0x1fec09980750a0e 0x19cc3f287ff0ff2 0x1641088217085e 0x61c54384b5093e)) (q (w 0x63c3df81990f2e 0x1eb40ce87fd098a 0x2e343ff449f832a 0xc5c18a8217054a) (w 0x8c42ff86d10636 0x1c9c3c1872911c2 0x193c3d684c510b2 0x1efc0ce87fd0a32))) (q (q (w 0x65424f8803031e 0xc5418d88648463 0x1eb426285190462 0x6743fe864f032a) (w 0x127c401818f0f7e 0x127e099855a8463 0x95c21644ad898a 0x13561c7842308aa)) (q (w 0x22273c88f02fd 0x13ce08080ff16d2 0x23ca304c8ed11e6 0x11b44b246818202) (w 0x17042ce85bb1086 0x131437288030c7a 0x62c3fe87f70f5a 0x5bc0c7818d02da)))) (q (q (q (w 0xc3fd815b0322 0x99c5428681000a 0x27444287f504c6 0x5b41ca897282db) (w 0x1fbc075416d813a 0x2eac49089f10a82 0x56c109898d0526 0xc0c7819d0332)) (q (w 0x1c5c272446d800a 0x1ff4283855d0e4e 0x1fec21883b9022e 0x10bc1e8846d129e) (w 0x1a0409d87bf12e6 0x2740b68027169a 0x70c4da89328a83 0x2dc2a084590546))) (q (q (w 0x11b40e78213131a 0x2d344b9842f07a2 0x274340816d004e 0x1eb426286f28a83) (w 0x22440c8818b0ffa 0x11b44a7854102b6 0x2d344b983d10862 0xc0b68027085e)) (q (w 0x5b604e8681000a 0x11b632785190ce9 0x7142c586f11361 0xc47581cf1366) (w 0x20043aa87f68a83 0x66c22c819d0f2e 0x1504401846d0ffa 0x13bc218813d0f7e)))))) (q (q (q (q (q (w 0x9c2178b4d11ae 0xc3fa88eb005a 0x5b43ff809d0d02 0x5441ca8936827b) (w 0xc340816d027a 0x5b604e8b40827b 0x86402a84b51411 0x4f4304809d02da)) (q (w 0x23ac0df81d480ab 0x10bc02c8219843a 0x4f4304809d00aa 0x15609e809d1682) (w 0x15b20b6c13d02d9 0x1fec3fa802d0a0e 0x4e43df86090296 0x1540b682150012))) (q (q (w 0xc84454414b827a 0x20044a787f70502 0x66c22c819d0f2e 0x4e43df814b0ffa) (w 0x7e430487f5022e 0x52e218813d02da 0x240a580ff11e5 0x4f402a816d042a)) (q (w 0x200c18d89848297 0x1efc28381110d0a 0x23ca088c7fd0ff6 0x1fd4088813712c6) (w 0x85400481f90c12 0xf441dc8bff027a 0x2740a5842b0b3a 0x1ef2088c05502da)))) (q (q (q (w 0x6443df81270642 0x4440ce894f0fee 0x7e40a58bff0ff6 0x18243fa805502da) (w 0x1c8a02ac09d027a 0x2764a78197126a 0x49c5a081f90f79 0x253c3fa83210223)) (q (w 0x49e3fd819d0fee 0x268409388ed1635 0x26e402c8672824f 0x1fea09bc14f0312) (w 0x49c00481370222 0x1fd43fb8321129e 0x23b45b44111833a 0x44609380090222))) (q (q (w 0x4040884127962a 0xa043c041378f7e 0x1fd41908891129e 0xd5431e413d8fee) (w 0x4f440085bb059e 0x4f63df85251366 0x200c1ad88cf0f79 0x56c190845f027a)) (q (w 0x1543fc87f51122 0x45c08880050006 0x66c3cb87bf024e 0x4f60ce87f7129e) (w 0x2f942cc85a71775 0x52e1e087171246 0x1fdc4a7893506e5 0x17f43a6861e829f))))) (q (q (q (q (w 0x1424286863b126a 0x56e15a894f09fe 0x1a0c2748061125d 0x1ecc3a186cd0e3a) (w 0x9843ff81f90782 0x24920b6c117131a 0x1bc42f288c90ac6 0x27c41a48a070c76)) (q (w 0xeda10ec1c50546 0x163c2b288c90ac6 0x95410e82891366 0xdcc16e804a843b) (w 0x1c7c373868d0097 0x200c287833317ca 0x253c3cb87ff043a 0x5b45a882670fee))) (q (q (w 0x1fe40e7801b004e 0x253c08b800b0006 0x5b63fd87ad0fee 0xcbc3a1815b124d) (w 0xf043fb814f0f66 0x53e0a587650dba 0x12e28783330095 0x169c3838bbb07b5)) (q (w 0x10ec2ef838716ce 0xa3c0f688010052 0x12c401814f0466 0x52c36e86890e9e) (w 0x7e418682670ffe 0x5b41328263110a 0x1eb409e81510ff6 0x65c3cb894f0fee)))) (q (q (q (w 0x45c09b819b033a 0x1fe4088800b024e 0x614014c7bf00aa 0xb444c809c8097) (w 0x2760ce87f7129e 0x25342b589750ff5 0x24b42a187ff03f2 0x192402f89ad0dba)) (q (w 0x2292088c0550ff2 0xe5c1d488010702 0xdcc25b82670502 0xc5c18c831b01b2) (w 0x13fc23789ee824f 0x10c41c38569096e 0x1d0c38585f9083a 0x15ac3fc83c112ea))) (q (q (w 0x25343fd82130ffe 0x1840c3806703f2 0x1fd40cb89350222 0x253c02a87bf013a) (w 0x1fdc014808b0f2e 0x29dc4004137833a 0x106c401843b0c6a 0x13fc1c383970da2)) (q (w 0x23dc25b870511c2 0xc6c06c86dd0dbe 0x4dc18b8319024e 0x24033811100c2) (w 0x253c0c380970122 0x12c04e87f50fee 0x1efc014808b0f2e 0x1fe40ce8197126a))))))))) (q (q (q (q (q (q (q (q (w 0x265a014c19100aa 0xc84364404b8b76 0x64c0cc87ad0fee 0x9ec579409d805a) (w 0x1fdc45d872304ea 0x131458287ad032a 0x1e5c21c86f30aba 0x1b743938549013a)) (q (w 0x276099802d03ca 0x7e440086710f2d 0x1a0c2cd8acf178e 0x1c5c47e89ad0e4e) (w 0xf042b58be50e36 0x1fec5a885070ffe 0x4cc04e87f502a2 0x1543fc80290ffa))) (q (q (w 0x4040c481170006 0x10e42c04111812e 0x22443cb84c5024f 0x4ec0c7818d0f5a) (w 0x62408887bf0316 0xa43fe80970202 0x2d3a04bc0550ff2 0x1ffc18b86390ad6)) (q (w 0x200c3fa8a0d069a 0x17f42ff892303ca 0x20042af87670e4e 0x1e5c262876d0872) (w 0x63409c87ad126a 0x1ff4099818b031e 0x25c02a87f90052 0x1fec23f83b08223)))) (q (q (q (w 0x17e209bc4ff0a0e 0xee44cd87fb16a2 0x1574393870510a6 0x1dbc0458797026e) (w 0x13cc004818900ce 0x2743fa88ed16d2 0x90404b81110f7e 0x1ff409980550ff2)) (q (w 0x17fc3c240298052 0x5dc5df872280ab 0x25e05580de8117 0x2764a78bc10d05) (w 0x16d2088c9d10b35 0x85c546413787f2 0x171c48a41398576 0x9c4125413d837e))) (q (q (w 0x4de11681368297 0x2f520a7c3d71389 0x1d8c49f415b8386 0x16a0b6c00702a6) (w 0xc408a41878a62 0x27040f788aa8063 0x73c14f89c0839f 0x108c38641cf9306)) (q (w 0x14c46041ed9382 0x7be041818880a7 0x289a10ec07f0839 0x16ec4e08461134a) (w 0xa7e42089128467 0x1f643f08a630fc5 0x100460c42bb8fbe 0x14dc1a58a4685bb))))) (q (q (q (q (w 0xd564578814865f 0x1a3c1b9c35d0fed 0x2e6440b43b1929e 0xbb43b48832876f) (w 0xf6e199879085db 0x20443e7887f0fc5 0xd8e44783628877 0x141c3fd83d71089)) (q (w 0x17fc466445f89fe 0x25f440089d31006 0x1fec015846f096e 0xf5c1e884250842) (w 0x246c26286450772 0x214439488e10e5a 0xae3d684ad0e56 0x169c40085bb027d))) (q (q (w 0x1ff4322859f12fa 0x1ca448d88e10056 0x1e5c22f84ad0e5a 0x1eb40c787bf0332) (w 0x6240ce87fd158a 0xdcc01687f50462 0xae3e987e50ff2 0x305418d88651005)) (q (w 0x87c3b18317150e 0xbbc0c786450056 0x1314003802d0fea 0x6743fe8ac50f5a) (w 0xae3e987e506e6 0xac00482311411 0x1fe401687f506e6 0x1fe40c187d30fca)))) (q (q (q (w 0xee446c402b8fa6 0x6143fd84c50e76 0xac08b88ed02a2 0x6740c787fd0f7e) (w 0x2b143fa87f90f5a 0x1f4c01687e506e6 0xac01487d28057 0x2d0c0b780e28057)) (q (w 0x38e1a28add150e 0x43c05581e705e1 0xd1412a821306f6 0x38c2d2895c8157) (w 0x2b745de8bab058e 0xd041a2805d0156 0x22da055cbc1152a 0x43e54282650816))) (q (q (w 0x210c21586f117b9 0x28d41ff8c24827f 0xb1c18a813f17fa 0x84c4ae82631756) (w 0xdea09fc3450682 0x84c09f8257012e 0xd1402e80ab021e 0x5dc5e08a950682)) (q (w 0xb43fa83650fca 0x10b2015c02b0ff2 0x10b2055c42f07f6 0xc3413f410f811e) (w 0x79e5a182b2830b 0x2a8210fca0b179d 0x26fc5f642318a5a 0x56c2e642ef8a4a)))))) (q (q (q (q (q (w 0xe5448c42f1984a 0x11e459943418136 0x3f401843fb8702 0x11861a68a8888bf) (w 0x200402ec05d1781 0x50e0a1802a895b 0x2e82279c3831555 0x19440644509841e)) (q (w 0x13ae32d84ea8193 0x273a286c65913e5 0xb443f45378c9e 0x162e47c802a8a83) (w 0x52a2c7c02d0e45 0x195c538414b86ba 0x171e01687ec8b33 0x6ca304c02d10d5))) (q (q (w 0x19542b041b388b2 0xbc617885ca8ac3 0x21822e5c64d1059 0x192c432464d8c9e) (w 0x194632d8a688c9f 0x2b0a32dc65310d1 0x1c09c435d86ba 0xdde32e83768273)) (q (w 0x2aca32ec655131d 0xd7c009436586ca 0x19c61098a028027 0xa5a32bc65710dd) (w 0x253c1b74297805a 0x904562436f86d2 0x194e32988268d03 0x219a02ac64b00a9)))) (q (q (q (w 0x84c478464b8cb2 0x1a3601688488cb3 0xd921afc35f06ed 0x1bc02043658caa) (w 0x1be04d869a8083 0x2d821bbc15518a5 0x131432746b38652 0x11e417746cb8a32)) (q (w 0x1bcc5f0844c85df 0x1f7448188c28dbf 0x2ed43f78a948dcb 0x2d0c0e246eb9782) (w 0x1be607582608de7 0x25dc2f68b6b0bd1 0x28622decb8f0b7a 0x8345d745e98262))) (q (q (w 0x11f45e6817e841b 0x1400380a088fb 0x19d621c86748e0f 0x1c3631e885506f5) (w 0x2a8a14bc507052d 0x22f434745bd8b7a 0xa043c9471b8f62 0x197c3ee471f8fc2)) (q (w 0x3e607c80da8cbf 0x1f9c3e083331021 0x1cae46282648e47 0x17842ee84370d0d) (w 0x43615c810c8bbb 0x12fc26382db010d 0xae657d89bc810f 0x156c2af84350e79))))) (q (q (q (q (w 0x156e1108a4a886b 0x18f2115c39f0455 0x171653783850b8a 0x173238fc71f0f01) (w 0x21d45f245cd942a 0x1cee1e084188e5b 0x202408f85e30f81 0xc84409446988d2)) (q (w 0x7fc3de45e38f8a 0x1d5658e87fa8e87 0x2f044a7871f0fad 0x1d9e13885de8e3f) (w 0x15d2279c4f3137d 0xb2c1644769983e 0xfac1fa85948593 0x1db62b5880c87d7))) (q (q (w 0xeb656383ad0709 0x2a8a3b7c9610605 0x2b7a3c3c5bb14d6 0x1c041e447938afa) (w 0x4a380c3ef045e 0x167a038c26f00e2 0x19ba11fcb0f047e 0x25445b747b180e2)) (q (w 0xc04a84a68f67 0x1f0638e84e4894f 0x26ba3e8c2710d21 0x226c2c047e78382) (w 0x1fb6138836906e6 0xb6416f861b14b9 0x202660e85a08fe7 0x1c963f187250fc1)))) (q (q (q (w 0x2e4c31280291529 0x3943028492904f 0x28fc09183bb097a 0x10e4370838909c6) (w 0x1d43d687bf0836 0x1c143948ac505ce 0x10e42ae87270e2e 0x247401581990f2e)) (q (w 0x1ff432284d9031e 0x209c3128a95033a 0xa4c37c40e58fca 0x2d42173c213131a) (w 0x136426f82e70122 0xac2068625152a 0x284a048c0e5104e 0x49601583c3024a))) (q (q (w 0x189454a81990f2d 0x1043e542e7904e 0x41b340418f22 0x1cec5f280110246) (w 0x1ffc0bb802b16ce 0x104092824106d2 0x1c5c382802d0332 0xac21c855d0e4e)) (q (w 0x2a540ce818f123a 0x394173864509b2 0x1ff441386250122 0x209c3128a95033a) (w 0x2460df8bb08083 0x396418872d1041 0x6040be806d10f9 0x211c3a4406d805a))))))) (q (q (q (q (q (q (w 0x1f92091c5d50bae 0x2cac4af412584be 0x2024075860684bf 0xa841bd40eb8426) (w 0xd9e0a78c3c85cf 0xf0e27f8a9f1125 0x4ac34f80c109d1 0x1062095c68f0e3a)) (q (w 0x13dc1dc84ff111a 0xee44fb449389fa 0x138e23f89cc897b 0x2724115c68b0455) (w 0x1464347864d08da 0x18160018b408baf 0x84c59f80e31265 0xfd61fa88828c8b))) (q (q (w 0x96012801f1109 0x2642345c21313e1 0x2f742f646e19202 0x82c0ad43af875e) (w 0x10bc02c88d68df3 0x1cb60fc825c8e53 0x113239dc88b0985 0x6f435d86ed0976)) (q (w 0x166413a8445087e 0x209e02f86dd1642 0xf5c1ca809b085d 0x14f629e85ee905b) (w 0x1dc22f2c5e50041 0x185c4e4477186fe 0x13e2420c369129e 0xee44f548438a4a)))) (q (q (q (w 0x30fc298846f09f2 0xaac23985fa908f 0x1d143a385570db2 0x7842ea85b913f2) (w 0xe740228011045a 0x1ae409082530c42 0x1d7432487390cde 0x15ac08883ef0d06)) (q (w 0x11ce195817a8557 0x25da2eac5ff13bd 0x28445b3462188b2 0xc6c1b58aba8ebb) (w 0x253c49a89c89093 0x27d242cc7af10ab 0x1fe2430c74f0e4e 0x216a432c79700e6))) (q (q (w 0x1ff4400879707ee 0x2406c89cc90b7 0xbac62880d70436 0x1d5a06bc15113d2) (w 0x19542af42eb9402 0x19560d787ac8abf 0x4541d5801d006d 0xee4217401d896e)) (q (w 0xeae29284f6806f 0x1d5a433c4590855 0xea43d94869868a 0x7123d9c5910702) (w 0x15f449e434f869e 0x21be425875690d7 0xc9619282a90601 0x12da43ac29d1349))))) (q (q (q (q (w 0x228450a487d81de 0x220e31a8c6090ff 0xe2c36c8aed0eb9 0x4441028ba70d56) (w 0x4cc33f87370782 0x153c3b98a448d57 0x18a6099805f0c52 0x139e099807f09cd)) (q (w 0x1e122dac22d0b69 0x1c0c1e686e307de 0x106c022807d0cd6 0x4cc347870b082e) (w 0x142c2d88784879b 0x1d43fc44178266 0x66454e450b8f2e 0x4cc1b846e38a16))) (q (q (w 0x1876099861c86e3 0x177a30fc1330c3d 0x4cc2ed45df8266 0x18ae099862a8bb7) (w 0x1572316c1330c59 0x4cc317455d8266 0xdb6099836c8c5f 0x18622f0c1330bc1)) (q (w 0x4cc4b746198266 0x1136099844c8ebb 0x191a02fc13300bd 0x4cc33746478266) (w 0x19fe099867e8cdf 0x1a3a341c1330d05 0x4cc324468f8266 0x1a5609986948c93)))) (q (q (q (w 0x79234fc1330d3d 0x4cc5f541e58266 0x1cd609987348f0b 0xbfa39fc1330e7d) (w 0x4cc3c042ff8266 0x222e0998a548f03 0x1e52446c1331535 0x4cc3de47958266)) (q (w 0x1f1e09987c68f7b 0x207a346c1330d19 0x4cc42e481f8266 0x1dae099876a90bb) (w 0x100a304c1330c11 0x4cc25244038266 0x150e0998542894b 0x21da2a7c1330a9d))) (q (q (w 0x4cc00948778266 0x1a4609986908027 0xe8a045c1330115 0x4cc2c743a38266) (w 0xd76099835c8b1f 0x21ca447c1331135 0x4cc08848738266 0x224609989788223)) (q (w 0x1b7a14bc133052d 0x4cc4c546df8266 0x1ace09986b29133 0x272238dc1330e35) (w 0x4cc53a489b8266 0xd8e09983629147 0x177221ac1330869 0x4cc38645dd8266)))))) (q (q (q (q (q (w 0x1ec609987b08e1b 0x3923a1c1330e85 0x4cc3e840e58266 0x19d609986748fa3) (w 0x1fb23b7c1330edd 0x4cc03847ed8266 0x1d9e099876680e3 0x124a12fc13304bd)) (q (w 0x4cc2eb44938266 0x4ae099812a8baf 0xaaa413c133104d 0x4cc43042ab8266) (w 0x1206240880e8267 0x20d2430c7531001 0x2052452c8290082 0x229441d48a99896))) (q (q (w 0x22965c888349077 0x22de3fd80411005 0x10428789270d1d 0x22ee33a88128083) (w 0x1dea460caa50d21 0x208c3bdc6490ad6 0xb5455c48c38056 0x23362bf8120918b)) (q (w 0x1132054c4430151 0x2c0c3fe84b909fe 0x19342b187fc919f 0x1efc25c88cf1006) (w 0xdfc56284d6919f 0x127454a85450052 0x12a424948db8ac6 0x6643cb843900ea)))) (q (q (q (w 0xa40a887e51726 0xbcc04b48e18056 0xa441a28be90c0e 0x1741748bc1036a) (w 0x127426b844711c2 0x233c46d85630ffa 0x1f4c38c87fe85e7 0x14b401484070ff6)) (q (w 0x236c17984cb158a 0x1c9c38b802b0f7e 0x13fc2b187fd093e 0x267a179c8cf0972) (w 0x1fbc5f480d30542 0x21143fd88b70bf2 0x1c9c38284190772 0x1ff421c80750abe))) (q (q (w 0x308c0cc819d0f2e 0x12e43f282e91726 0xac206802d0fea 0x2fa4133875281a7) (w 0x17f44cf85a70596 0x12b45e086eb146a 0xbcc0698029152a 0xbce25c802d0fea)) (q (w 0x1a2c0fc877b0ffd 0x28d44cf85a713e2 0x1bb408644078fde 0x17542c4851d0a36) (w 0x2502086c1e31146 0x434400829316fe 0x15f416a88030ffe 0xc6c2d3862c821b))))) (q (q (q (q (w 0xa4c47a85eb03c7 0x18742be810d01d6 0x17c16a87650ee6 0x101c40185ff0c66) (w 0xbcc46787bf0972 0x2a9426787fc821b 0x1efc25c86330c9a 0x3184004440785e6)) (q (w 0x10c43fd8b6d0682 0x192c2c085070ff2 0x1ff440084b9089a 0x233c26584cf1542) (w 0x1efc203880305e6 0x195a223c10d0fee 0x101c4018447154a 0x233c25c810d0fee))) (q (q (w 0xf54004410d85e6 0x276c43987fb18c2 0xf560d8819d0fa6 0x101c40089391005) (w 0x4343f284b917a2 0x111e4df84cf0f5a 0xcbc1a2893905d5 0x46443142eb95aa)) (q (w 0xa0c38485f70236 0x15f40ce84f30fa6 0x1a4c3af88010c3a 0x19fc3c582db0eca) (w 0x17fc319805f0d1e 0x1e5c00582eb1006 0x111c3fb81b107aa 0x133c26684c90f5a)))) (q (q (q (w 0xbd43df84b9137e 0xbcc08687e5119e 0x1efc25c864c8017 0x1724434411985e6) (w 0x274c43042db8b82 0x70c5f4875704ce 0xb1c2d382cb05b6 0x1fbc51a85fd133e)) (q (w 0x12e408c8803068a 0xb2e49a86568233 0xb6e3fb84b90996 0x1fc43a785fd1091) (w 0x20040e8805f0f16 0x101c40182db1542 0x2c3fe81190fee 0x12e4467810d0fca))) (q (q (w 0x8c4400400b85e6 0x141c28987fb0152 0x171c226858105b2 0xc8417984b91136) (w 0x2a600587bf0fea 0x2a43fe84cf10a9 0x1efc190836905e6 0x2a6401800b0fea)) (q (w 0xda417984cb10a9 0x2c3fa87bf0642 0x43420380a8821b 0xa0c0fc81108153) (w 0xee41e88b410ffe 0x276c055842b072a 0x1f4c3fc854100ce 0x6c42b3819d044a)))))))) (q (q (q (q (q (q (q (w 0x1efc4df868f0d26 0x1fdc00587f505e6 0xdfc5d640a98152 0xde43a6840e821b) (w 0x165410181fd0c06 0x1cdc141877b0e42 0x19244d6867f0ebe 0x238c0b8837d0e22)) (q (w 0x192c40041198b26 0x16020e8c7f902e3 0xb6e1cc84b90232 0x1ffc4e989d503a1) (w 0x160421883a705b6 0x74216dc7fb0972 0x74625c8ac713a6 0x7443ff82830b29))) (q (q (w 0xe1423c89950772 0x29cc2d3810d05b6 0x141c28b85130ff6 0x11344d6880309fe) (w 0xbcc25c86490c9a 0x1ff4082800b0fea 0x11ca082c7bf0152 0x13fc24f41d18a32)) (q (w 0x1c9c05487fd0972 0xb6e00587f503ca 0x1ffc2c084430231 0x200453985a70b82) (w 0x141c28987fb0462 0x74440182db093e 0x132c1f481e50e4e 0x2a43fe81050f5a)))) (q (q (q (w 0x1efc25c800b0fea 0x6a449a400b85e6 0x2c25c8633099e 0x2f04165403f807e) (w 0x14ec25c81a90fee 0x133c005803f1006 0x18ca01fc00b0322 0x1a42054c4b9126a)) (q (w 0x185c37a831f140a 0x41630086031082 0xdb208cc7270abd 0x7463fb89350646) (w 0x16c23c815f1221 0x226a02dc52717f2 0xb2e3fa88030646 0x12e414086fd1001))) (q (q (w 0x103401586570d22 0x1fdc49a82cb05b7 0x16c0d4840d0056 0x16e0d387970a4e) (w 0x1e5c165853b05b5 0xb2e206802b034e 0x2004140857f0ca1 0xfc2b486fd0862)) (q (w 0xb6e206802b0f2e 0x5cc3f28b3d0eed 0x114c1c78ba30ed6 0x2c9c29c85350162) (w 0x24d416582db0a76 0x1e5c02d81a90fee 0x6a45e0405b834e 0x68c14088c08163))))) (q (q (q (q (w 0x69c0d487970fee 0xb2e0c880b11002 0xe241fd83bb0ff5 0x28b420c841b022e) (w 0x3cc07886930e16 0x219424186190d1e 0x1bf45f684310ff2 0x2c43e9853b0ad2)) (q (w 0x1eb40d387970322 0x7441dd813485b7 0x106420d80490712 0x15a45f684310906) (w 0x1b74349870b145a 0x17c34780f301e2 0x1bf43fc88650c32 0x4d63d687970fa6))) (q (q (w 0xd8c0e8cb3f0fe9 0xbae20680730bf2 0x1f4c1758ae50ff1 0xf7a175c68f0e16) (w 0x28743fa8b3d15ce 0x1aaa179c7fb0772 0xfac2ca87f90b5e 0x2cf43ff828315ca)) (q (w 0x13843fa812f08e2 0x1c7450e812b09ca 0x1f9432489ad0d1e 0xd8c0e887fe865f) (w 0x2b943fc88650782 0x1f9417982eb065e 0x1f4c34787b10e3a 0x5bc0b987fb0f2e)))) (q (q (q (w 0x2c9c29c85270aca 0xb6c401813509fe 0x5740d481a30fee 0x69c01f81910162) (w 0x68c02d40b18596 0x4d6282856c80b7 0x1b6c2e783ff0851 0x98c22e8623134a)) (q (w 0x8e409e41d1811e 0x13fc386423981ba 0xb2e324856d1236 0x1fd43fd83630fa5) (w 0x17fc575861c85b7 0x19fc42886250972 0x12e4218858085d7 0x1fda179c03f0ffa))) (q (q (w 0x18602e818f00c2 0x63c197c0291725 0x1d242fe854c86f3 0x50c265857f0c8a) (w 0xba402e84ad1782 0xfc3fe84b906f2 0x2c01687f5069a 0x274c4504399916e)) (q (w 0x112421c88010ff2 0x160400581a50f2e 0xe6437d880305e6 0x12e43fd803f0ffa) (w 0xe84082833a874f 0x217432381e10452 0x1eb449a84a50d92 0x1b741d387f70996)))))) (q (q (q (q (q (w 0x17c2c086fb0a06 0x12e43fd8399089a 0xfc3fe800b02ba 0x21741d0851e820b) (w 0x57405489350eba 0xfcc33f88510016 0xfc3fe844d0b02 0x121c39f40a98972)) (q (w 0xa0c175851f0922 0x111440087f9075a 0x6943cb84490872 0x2c0ae84cb0152) (w 0xfcc179810509b2 0xfc3fe844d0b02 0x1b4c17840a98972 0x2a54174853114e6))) (q (q (w 0x1fd4005806106f2 0xb608280a9005a 0xfc086819f0015 0x2a844004061805a) (w 0x160403087970892 0x14fc01f87fd0972 0x200c26f802d0016 0x112403087968153)) (q (w 0x171440080d30b02 0x200c29f80a9069a 0xfc3fe800b0972 0x186016838306fe) (w 0xdf4388856b0e41 0x1604428861d0742 0x144433f875f07d2 0x1ff437d85ff089a)))) (q (q (q (w 0x2a601f802d0972 0x2a43ff8a7f00d5 0x19fc3fd88510c3a 0x4342ff86810df6) (w 0xb401f87fd0972 0x432030c0610fca 0x2c0148bc10342 0x186030802d007e)) (q (w 0x1ae016803f0219 0x200c367882706dd 0x1fe4400844f0b32 0x1b7421c8449088a) (w 0x12e4226805f0b02 0xb41bf803f0ffa 0x1fdc0cf879700c2 0x2e005806b0342))) (q (q (w 0x1ff2016cc110389 0x207201fc7f902e2 0x1dea030c72312aa 0x10c42ed406b8b52) (w 0x18439188048153 0x2bd42e587e280c3 0x416394826481a7 0x43623c88d50859)) (q (w 0x1fec3df85070a19 0x5c63fe88010f2e 0x2d620cfc56d0ff9 0x2fb20f0c66f0a16) (w 0x8a61c085251522 0x732175c3211865 0x4bc0bf41dd83ba 0x3c4182412f80f2))))) (q (q (q (q (w 0xc16140869085e7 0xcee2ba89310bf5 0x29941eb811310bd 0x21604281888227) (w 0x46620c87050231 0x55a1bcc3d71331 0x7520abc4f9168e 0x26521bec885113a)) (q (w 0x7121bfc38508f2 0x84c44e8bd9165e 0xe8623d8a568733 0x1eaa1d3c45d157d) (w 0x131422643ad8dca 0x6fe0df820c8777 0x141429b88b30c55 0x9c413689f8841b))) (q (q (w 0x13ac40043d1845a 0xdce1b9805f0dba 0xf56337807f0025 0x10dc05681ad0ff9) (w 0x192448d865b0afe 0x1f4449a87f904e2 0x6b449a40ad86d2 0x2b6056880087bf)) (q (w 0x16142ba839b0c39 0xfce014805c87d3 0x1eb21ffc1eb00b9 0x15c43a44407958a) (w 0x93440185ff0b16 0x157c39986b900ea 0x99c3f2802b0872 0xcfc597837b03f2)))) (q (q (q (w 0x1ff40cc8797038a 0x5441ff8b7f033a 0x1741f988b709be 0x1740ce87fd098a) (w 0x124a126c3f3080e 0x1fec2fd815108de 0x21bc14185f9054a 0x1c9c45687050f06)) (q (w 0x131408c855f0772 0x1e5c21c840d00ea 0xac0ce87fd0332 0x137c02e8345080e) (w 0x9341f987e507e6 0x200c36587be8233 0xa6c1bd8be90636 0x1ff41ff84070232))) (q (q (w 0xfcc26f819d031e 0xc6c365405d80ba 0x1efc24989e113d2 0x54401580751006) (w 0x63c20384df0fca 0x174015840d05da 0x6743fe81990f2e 0x19c0f7407585d2)) (q (w 0x239424d82b30926 0x137c0a88075068a 0xac206819905da 0xba40ce87fd00ba) (w 0x1d419f82e680eb 0xba426f81eb0332 0x11bc00e407580ba 0x6d43c180fd0bea))))))) (q (q (q (q (q (w 0x4cc16881530012 0x714472837708c2 0xa2c2fe8b190f2e 0x2fa44ae82670522) (w 0xa0c00584ad1812 0x2a5402e83450c8a 0x3f62aa80750052 0x17445c820b012d)) (q (w 0x4660148a95068a 0x3f43fe85cd0199 0x2c32281191812 0x1740148a95068a) (w 0x1f9203ac4df00ea 0xa8405785a710b6 0x7ac0cc819d17d2 0xd1402e82e9158a))) (q (q (w 0x33603a84df116e 0x7e43a7892312e9 0x257413389f10bc2 0xa0c0fb8be901be) (w 0x19142bf81190ffe 0x22dc1a2805d0056 0x1d43fd8143095a 0xae26f80cd0052)) (q (w 0x260a02ec787059d 0x29f44cb4075842e 0xac1978bc0819b 0x19d426e88528057) (w 0x3f6015868f0e16 0x17ba02ec05d0b79 0x9142a04119851e 0x17e015805e8267)))) (q (q (q (w 0x25d20a1c02b0899 0x9420f5c3c114da 0xac12741f78056 0x92e015824a849b) (w 0xdc2127c02b04a5 0xac1b742518056 0x5f6015817c84a7 0x5fa0c0c02b0301)) (q (w 0xac1b6417f8056 0xb9e01586108537 0x18c2174c02b0c31 0xac4f2432f8056) (w 0xdbe01586fa86db 0x19ba1b8c02b0c8d 0xac33f43778056 0xffe015868287e7))) (q (q (w 0x1922203c02b0d1d 0xac34f440f8056 0x10a60158a2c8837 0x24a2222c02b1641) (w 0xac2c044478056 0x113e0158784889b 0x1cfa229c02b0e69 0xac2b644738056)) (q (w 0x124e015878a8923 0x1e020bdc02b02f5 0xac2a3449b8056 0x13260158794895b) (w 0x2172266c02b0ca5 0xac32544cf8056 0x1376015865a89af 0x1292201c02b0805))))) (q (q (q (q (w 0xac2a144a58056 0x13ae015854e89bf 0x152281c02b0d21 0xac44740558056) (w 0x144e01585988a17 0x44228bc02b10e5 0xac44841118056 0x89601582248a37)) (q (w 0x10ea236c02b08d9 0xac36f443b8056 0x147e01588988a3b 0x226a293c02b0e35) (w 0xac1b145358056 0x11f6015847c86c7 0x39229bc02b0f61 0xac3e840e58056))) (q (q (w 0x14fe01587088a73 0x49a2a1c02b0e49 0xac2eb41278056 0x4ae015812a8a8f) (w 0x105a2a6c02b0c51 0xac15544178056 0x153e01588268557 0x1aaa273c02b09cd)) (q (w 0xac42c45558056 0xf3601583cc8ac7 0x23022b2c02b0ba9 0xac0f045678056) (w 0x15b601588ba83c3 0x34a035c02b00d5 0xac16d40d38056 0x67e015819e85b7)))) (q (w 0x4d2165c02b0595 0xac3bd41358056 0x1626015875a8b03 0x4ba01fc02b007d) (w 0xac182412f8056 0xeee01583ba860b 0x1eac02b07a9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,217),(9,15975173128199684218894),(14,534853572365972554773314044048),(16,128104917229738),(18,1058448728514551943),(20,1433759),(21,63),(22,1049437680969285774),(24,65289410679054060817121415),(26,94909310753730187271462938),(27,113812742193227),(28,128103306305670),(29,4239536166933935209913535662506119),(31,131956429406296),(32,4612167953620597448730),(37,1139543212648267988),(38,586846450401634976841080094856),(41,119860794843279),(42,8389492828),(43,65893947393870761792094364),(45,15101190301),(46,1139543212648251598),(47,413),(48,1135012671697158205),(49,8892393622246572556431),(50,130302598029450),(53,68727060914218),(54,14352854951277132693521),(55,932341891634372743),(56,1950094375933698065),(58,1139543212647997579),(65,103366643605651),(66,716157013214765191),(67,400862152103395353),(69,11806208973589243486237),(72,102816149790893),(75,9335133493863080468652),(78,27918860446),(83,72846414644858892733243558),(84,1657439569421631592),(85,113813212414094),(86,1080977164629164079),(87,139104060145844),(88,1843357),(98,28110587807869520008265734),(100,1441220604597854264),(102,9335043409777113260203),(103,76473192180283218194989263),(105,623987672086694262817761796126),(107,542280306054979657979772788886),(110,139104395690157),(111,9335133493863080427692),(113,76472048338016765945921694),(114,70730425516595134570651674),(116,9298244509316429734088),(117,1135039063264813231),(122,1765424249612419078),(123,842260551761551502),(124,7748434236364347834515),(126,3579078221298265104398),(129,1058469622054510795),(130,70730204160225930347069582),(132,12953198688),(134,8302021237500062253198),(135,936862535235526801),(136,58830449360938),(137,9298240006267497734279),(140,1085495067505189033),(144,196819762872358),(145,309520072839568999318393593896),(146,96768433111086),(147,53332220174353),(149,50032745373715),(151,1288079526508879883),(153,86440373038948906868924445),(154,68725987041360),(155,33853944816850376856051752),(156,1058448727440834699),(158,139104395591853),(159,5132043903511762050329466895646862),(160,120407060603014),(161,6510313560),(165,11142342363015744405542),(167,129207314800779),(171,66499000662538279307149450),(172,981871590655615111),(173,139100771688618),(175,1013430327245922507),(176,206715971575864),(177,8855148803289835233310),(179,9298086833846011830353),(180,1918668573440592896006),(181,120410617364555),(182,8634062628076712738963),(184,12987588814962026578064),(188,626468390340880123453352042700),(189,8389361724),(190,157232243359766),(191,157232243359758),(192,157232243326990),(193,113810125045895),(194,8080525187430506422427),(195,1139531115805499549),(207,15033139280),(217,1085496717913850063),(221,235301998436383),(222,222104838832168),(223,129204428857517),(231,76473450479729097831727248),(232,623994626214472008344639209617),(233,76171218835662161023672476),(238,1324116017894711302),(240,927820691297132586),(241,1711498163213279348),(242,3383355),(243,139102986330258),(245,7383693401798483610300884095459404),(246,1139543212648005808),(247,6936818032266620067982),(251,1360113478899384334),(262,4612208495364301086808),(268,70729023424475179238113414),(270,12322780866295170981919),(271,8892344070006086434985),(274,1288153201438744635),(276,9335137998014946959561),(277,8701381527835383251056709337325594),(280,139104395944141),(281,9335137998014476845201),(282,1139543212647989422),(284,16980517037),(286,13651581526869948735538),(287,9298240006264343101581),(293,1360113478899417126),(294,1360113478899417102),(295,1360112928808026126),(296,175926222979120),(297,175926223011888),(303,6490532023206920968054153402327046),(313,11142342353119804121105),(319,8080516174183870578843),(321,1917027),(322,33851841631294956146851856),(331,436899195593678877),(333,175926223011896),(335,132505983983792),(336,1080963428250927248),(341,37480722280185769044033574),(348,1085497267669663952),(349,7464550728467797728603775821422622),(351,126034796609696959604080660),(353,1085473625216540847),(356,139102986379445),(357,76471679380615639786594384),(359,1139543212648267957),(365,119859250970638),(366,111611974221965),(370,2361439975203838165016),(371,15200626076826246586416),(372,2080555022),(373,11584848044704326213661),(374,1080987069696835665),(375,9335137992516986101964),(376,1080994218401956027),(377,1841989291702673418),(383,481918149437308975),(384,1414163272303001626),(385,1414163272302936090),(386,62126769504273),(387,94904624852840169098043423),(392,58337570675922776699854991),(402,1414162722144362522),(407,68723839205405),(411,1139513522210095258),(412,986399381686542483),(413,111838847155969964563513394),(416,986402131606364295),(423,1139516821281800360),(424,1085491220020060364),(426,65893541569970098078474267),(427,1058466322848104590),(429,68723839295536),(430,1441231049958326319),(431,4612122918173140287519),(432,7600761199081552486428),(433,50031738740750),(434,436899194788372509),(435,1058466322848366766),(438,1441220604597829661),(439,68725987041368),(440,7785349176),(441,1080969468047753263),(442,1085463728806281351),(443,432),(444,1139539913039536270),(446,1058448728514478214),(447,1139531115939840200),(460,1058448728514576526),(464,7859114700806605160595),(465,264937304471315608136696676370),(467,132505043869831),(469,1139534415481421978),(470,12987516721079675224094),(471,1139543212715114672),(472,28724166703),(473,132505983885488),(474,18438258805648117498970122),(475,8265006121920630620221),(477,6510313497),(478,9298240005718076661856),(481,827010140613364059372920627214),(486,2535588434585428005269529453387794),(488,37480722140570882396266543),(489,129758144192687),(490,355820107911782431),(493,5756032738067560767504),(494,1058466322579603590),(495,123707944214585),(499,106115557187752),(500,1693550280258109513),(501,1630361895557537869),(504,846779546028318867),(505,420),(506,37480722275687667310362664),(507,10201342041),(509,139102919499930),(511,416),(513,1008926173499719770),(514,1085463728604979342),(515,428),(516,134700644655253),(517,103366643761299),(519,424),(523,563013732679770189),(524,1504246261309063182),(525,2080587798),(526,1504245711217672206),(529,1139543212648112304),(532,1288072926217846801),(538,15054128499941815550031),(541,86447494099215538185011214),(546,175930249584693),(547,1288079523287638030),(550,6510280784),(551,481935193277063182),(552,116562259992721),(553,7181221926),(555,3547423),(559,7969898764532966391943),(560,1139531114798792861),(562,113813010628689),(564,8043618172539943247899),(566,68725986951197),(569,7785431122),(574,10552519497145680912398),(576,8855301948774091194429),(581,206715770044472),(583,1058448728716075162),(584,6510313552),(585,7785554008),(586,527418073891008798754985894024),(587,14832787611),(589,4362567728),(591,193520556802136),(594,175932061524016),(595,113812004266123),(598,563013731606028348),(599,8265123242997524987979),(606,12766061198457352970266),(609,1837521980254421017),(612,53332421484570),(613,14564294809),(614,7584022584),(615,6980042808),(616,846779546699251858),(617,123709622419609),(618,76473450479728548679901355),(619,62128917250127),(622,7583957040),(623,11806758476523107786808),(624,1558296054712647754),(625,1058466322848104595),(626,1558296054712582170),(627,43433863667738),(628,1558295504352788506),(629,50583642456090),(630,842269349062525062),(633,1085496718383653081),(637,6789090952341407989849),(641,4362534960),(644,132506923262125),(645,508955691529543728),(646,1585329197751697425),(649,175926222856209),(651,50029859676174),(653,11806974655902626881592),(654,9298086840444423774296),(655,7785300018),(657,71032435529555147406688412),(659,1080977170467922012),(660,1139531116543705242),(661,121510733349021),(663,1135039063265091786),(665,1139544861982597307),(666,4362567736),(667,35737282273297),(668,62126769504303),(670,8892267506061763010702),(671,1288055334031802385),(672,1288061931101593614),(673,76171181784504590567866398),(675,37782510824074425779068954),(676,193520556695625),(677,436884902009831455),(678,4612100399624912068634),(679,4612122912125826244625),(680,8634058098081557733406),(681,1139543212648104124),(682,145657137931017299319758459804868308779018),(683,213856219643910),(684,128655343083563),(685,32038452901873012317683722),(686,193520556802128),(687,193520556769360),(688,522470889263661112),(689,105563317305368),(690,68727060914236),(691,10201079856),(694,7600923302829278887953),(700,196820165247014),(704,7248633898),(708,11142315338119445266446),(711,1441187618846343197),(730,33853944816841031007215656),(731,1585329197751664657),(737,139103992930477),(739,436884901942657053),(744,10268893322),(749,1657386792527921232),(750,7464550728467797728579036809797680),(751,1657386792527724592),(752,1657386792259289136),(753,7600923335263932358715),(754,1085497817961980074),(756,104576031409769848825667615),(770,96218677100683),(771,1058449279075877039),(772,50031738740758),(777,203423812059243),(778,1630433370859986986),(782,206715971502168),(783,206715971502136),(784,8892393622247780860113),(785,1085495067438088337),(787,4612194984015730008106),(789,1711436585663037532),(790,1711436585663037500),(791,1711436585662906428),(799,9335115471769533120691),(801,1288061931101593622),(807,563003285909995580),(810,15101075480),(812,9298217461878128746650),(814,911200040096166680829572685872),(815,8265069173412978876431),(816,1080969473349263407),(817,216055242899462),(818,218254266155014),(819,213308745809960),(820,222652312666118),(821,224851335921670),(822,224853617901608),(824,76473413374560222181712043),(825,986399379740115086),(827,3547451),(828,1135026963334570077),(834,27808651491857247890653213),(835,9298240005716868702286),(838,981870484633411598),(841,3514655),(842,32438948806682),(843,216057524879400),(844,1085497267669303441),(845,792729753027199111),(846,216059672625224),(848,990912328437547147),(849,3186983),(852,3186987),(854,164378196393990),(855,3350827),(856,1013431426891784399),(857,14020088509751536082989),(858,3481903),(859,12766142253354638237722),(860,3547439),(861,1824026575072108616),(862,3186995),(865,3350835),(866,3219787),(867,1765436345381347334),(870,3416427),(872,208915598639164),(874,13577366650333038387277),(876,218258695880776),(880,76473561187229983072297136),(881,113262650056719),(883,3547457),(884,3285329),(887,132506923425997),(888,130307833077937),(889,1139531664017686696),(890,224306009833544),(892,139100771705005),(894,1085491220020134095),(895,76171219020335034714685615),(896,269898132273184108093777444874),(899,927828394523099279),(901,3514703),(903,9298244509316631060680),(906,9298244509316631068872),(907,3383643),(910,3514715),(911,8855301933380122673182),(916,8634058125027579355278),(917,932341341542989970),(918,792729752825872427),(919,7121154843320854896670),(920,63145794036037720617211347521329856569),(923,3449191),(924,3481959),(925,240187269024894923367306575878),(926,1837537373954220104),(928,129207314538635),(929,481918149437284378),(933,15053101672080754696236),(936,203418040418354),(938,119859249930267),(939,8633923006042299809964),(940,13577312604388730871887),(943,3449203),(944,202317723697200),(945,1053958323832209555),(947,13577312604387119996975),(948,108202698219675590928728136),(949,35737886384145),(950,128655343509562),(951,37783211921946417352228890),(952,139104395854029),(954,8670956117324985655441),(956,37480722275694266527842348),(958,12987070839973862924305),(964,9298244509316563935374),(966,9335151511563212128460),(969,196828219367522),(985,8892384613948544639144),(990,32989308600346),(992,1932094823784333338),(995,12987435652987310841948),(1002,139103993340121),(1011,1080969475833340048),(1012,1058466873409659027),(1013,138549069258782),(1014,508960089576054831),(1016,62126769537071),(1017,63145794036037720617125768132152533049),(1028,1135039063264829610),(1039,106394770266998495654314081),(1046,1058466322848276615),(1053,9298167939323382202428),(1054,8855446057364291846193),(1055,12322934001327489499206),(1057,1139534415481356442),(1059,61484137663792735386492117807066996763),(1061,139104395731117),(1062,6420237140058287759494),(1063,1058459725644046478),(1067,8264979067335235330075),(1073,2140056527769685803014),(1074,113259361591311),(1075,1085491219147604110),(1076,76473192036149335736828076),(1077,1085481322602963049),(1078,986402131404865678),(1079,626470506292979725097529393326),(1080,3099395317540793450536),(1082,1085497266461483153),(1083,1585320401255915597),(1084,1058466873409667279),(1085,1085481323139809415),(1086,118761350283287),(1087,596758736424455115552935502029),(1088,8892389113150192607367),(1089,9335119974817928274067),(1091,1441214007528063023),(1092,8855419025868775497821),(1093,7707625169460437423097580949741640),(1094,43433863667734),(1097,12322934001327489499150),(1098,1080943079768596527),(1099,132502963200105),(1102,1058448728514699406),(1103,104576695564619044209549341),(1104,8892384605702140330191),(1106,1135030261601239129),(1107,7969939309027394764934),(1108,109415830383387161211174954),(1109,1139543212648366288),(1110,139104396075210),(1111,58035412769258448464633883),(1112,106115288629401),(1114,1139513522008596634),(1116,103366643884202),(1118,3514721),(1119,8080606234080313499791),(1121,1053955569750753322),(1122,1085473624812920889),(1123,14020088508102268911676),(1124,139103322218696),(1125,1139531116141191322),(1126,196820165550118),(1128,96768767647759),(1129,113813010702478),(1131,8634058125027579117706),(1132,113813010628743),(1134,1135039063264690346),(1135,9335137989217175961781),(1137,213310893555784),(1138,1139516821147631770),(1139,995414278193504406),(1140,114363102093451),(1141,8633913992245169733770),(1142,102815008776326),(1143,702645111263797276),(1146,1085473625686343855),(1151,114363102470286),(1152,9335137990317962666160),(1156,9335137998014946705584),(1157,2515296122368783587787465577086982),(1158,128653464461342),(1159,128657893646432),(1160,1013430876934668495),(1163,132505715417264),(1166,1135030266030686301),(1167,995415378242396298),(1173,1414190210337841178),(1177,103366643843242),(1178,12886147129),(1180,139104395993293),(1181,932356183339155594),(1182,1085495067438227601),(1183,8634062630277010899082),(1184,9298244509318241452204),(1185,102816753819802),(1186,1053937981860438159),(1187,9298244509314483323048),(1188,9298244509315087335596),(1189,114363101986951),(1192,132505379938511),(1193,15771852939),(1195,8633918497494601515146),(1196,1135036313412165786),(1197,9335137998014946975950),(1198,9335151511563211866284),(1203,72543814250580058970390670),(1204,9298244509318241820880),(1205,1918659564040838266886),(1206,32340684347767820887670790),(1208,8634062628074497925258),(1210,13355924648408021327914),(1213,129207717552345),(1215,114363102478537),(1217,139104396075178),(1219,117111814414470),(1220,1823983689688825871),(1222,1058448728581857422),(1224,1139544862318485724),(1225,1666389593064939602),(1226,1139531116342493384),(1227,139104060408020),(1230,120410080764051),(1233,945868085222645907),(1234,1085497266461343889),(1235,990912328639144083),(1236,224857979977768),(1237,1139531116140675211),(1238,3481963),(1240,139104060407989),(1243,96218677321870),(1246,132506990543048),(1247,15101272268),(1248,1139543212648169648),(1249,1085495068646301872),(1253,123709890977992),(1254,1058466323049865370),(1258,1058466322915647686),(1259,9335151503315867771035),(1260,79167991570447),(1261,95667175546895),(1262,120410617782426),(1264,14161445043),(1265,8634067138824709456076),(1267,307042076882410859756052185132),(1269,916185040805901156987932467227),(1270,13356005721448725102666),(1275,12765709902292852490266),(1277,139103993192653),(1278,936862535235395729),(1279,936862535235256395),(1283,1139540460647653546),(1284,932332544376094859),(1286,1139543212647997615),(1287,114363102478471),(1290,130307229155533),(1291,196820165476422),(1293,9335115467920034455733),(1294,12765561280205473407007),(1295,911161349783889529181959749704),(1297,76169411027718040785748122),(1301,869297544366366874),(1303,6493907013966452818001),(1311,3357681263619953197062),(1313,932341891634348167),(1316,96768164479022),(1317,32038452888361113923944458),(1318,1135039063264952522),(1320,96218677100583),(1321,200666509836360),(1326,4237642504136466491769222900821201007961079848),(1327,3288653839),(1329,111225787599529900205940815),(1330,9298240006267497734348),(1331,932356183070220359),(1335,139103053611165),(1339,132506990485703),(1340,1085495067505336465),(1342,130305953980587),(1343,132506923524301),(1344,1630361895557636173),(1346,932341341542989959),(1347,1139516821147566234),(1349,12685041810),(1351,102815746965650),(1356,1058452027854921882),(1358,113260301246479),(1363,8043492070650799120522),(1364,3099404326940413845510),(1368,1139540462862344349),(1370,17531343052985563827470346),(1375,114363102011527),(1376,79169199677487),(1381,32039633624114613744893962),(1382,1103511116020621519),(1383,1585329197751697487),(1384,9298140877039728304144),(1385,986399382491603098),(1387,114363102224523),(1389,1842034374364004401),(1390,1139516821147631786),(1392,114363102478351),(1393,9298244509318241714379),(1394,132505044336841),(1400,13355924648406880313355),(1408,792729753027223687),(1410,1837521980522823709),(1411,9335137992516986142927),(1419,851283140420542555),(1421,87421510377614),(1423,1842004685268148230),(1425,1747432393037717551),(1426,1824007878944710662),(1428,13429788193594314203180),(1430,1819489987075645487),(1431,102816485294234),(1433,1139531116342476954),(1434,32342123274879160088256529),(1435,96768768532615),(1437,1085463728873414798),(1438,1058449279075868826),(1439,129206173786287),(1440,96218677100678),(1441,139102986346675),(1442,896312544523829383),(1445,120411087610010),(1448,8670951612624504479882),(1449,16443138194),(1450,104576031436796394391986205),(1451,132506990272685),(1453,9298023808193931870364),(1454,98416425255046),(1455,8633913992244431536262),(1457,981868288160776281),(1460,102816082509963),(1463,8892384605701536342214),(1464,869297543829471378),(1465,1135039063399309484),(1466,129207314800810),(1467,1918673077040152985610),(1468,203417436643410),(1470,9335151511563211907253),(1472,9298240006265349947546),(1474,1049453076279795854),(1477,15717511525130361974661126),(1479,15772262570),(1480,1134990677303369817),(1485,7600896314770914394139),(1486,8264843959344266731547),(1490,9298086840441269624910),(1491,17531121683048928624328710),(1495,96768768688296),(1499,76171181775491893016797263),(1500,132503232192687),(1502,846779546095444138),(1516,842269349196808334),(1517,1139543212648366256),(1518,1139540462124204220),(1519,132506923163821),(1522,12765628834750780792858),(1523,1657386792527601711),(1524,1139516821147680944),(1526,1085491220020134100),(1527,1139544862318485692),(1528,8855139796093801996316),(1529,130304208887976),(1531,111230030823565154772009007),(1533,13355929156955920621615),(1534,128657693171867),(1535,1058466322915647630),(1542,708177872841365309530366246959),(1543,132504104632497),(1544,128104850071694),(1545,8634058125027780444298),(1546,9298167934925336166493),(1547,131955220553809),(1555,23575750664013640577925126),(1557,138554169589859),(1560,1008892088639234076),(1563,196825936961634),(1564,9298240006267497734291),(1565,9335038906177552965786),(1567,1139531116342124698),(1569,9298023790046486437952),(1571,856725236946700783730016108570),(1572,1630361895087759402),(1574,109416420733248417730920490),(1584,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2015c02b0159 0x170c32c40ad82ee 0x162e1a2886e88d3 0x19722ccc3450ce1) (w 0xbec12645bd8ba6 0x1b9c35c817f04a6 0x170e1d883770d26 0x1e5a2e2c11d0f79)) (q (w 0x53c5af45c98502 0xf6400184a710da 0x14343cb4095812a 0x25fa2e5c8010ffa) (w 0xf6435089cb0d62 0x109c218819e8b9b 0x17341ec84f909fe 0x67e1ec84fd0962))) (q (q (w 0x1f743dd846d0fc5 0x1a4c4ed817e87b3 0x26ac40145cd880e 0x13c0a28117006a) (w 0x67c0aa83770cee 0xd604a87e5029e 0x13e01a87e90011 0x2e9a04ac3a31071)) (q (w 0xf044ba8595044e 0x3f607e8428828b 0x53e0908739081d 0x140c19882df0ccd) (w 0x17c36e84450936 0xf161e28af0833f 0x182c07082a7057d 0x1a7434b831d05b2)))) (q (q (q (w 0x3860e686a50cc6 0xc8c18e83d10b01 0x2fec31785b8854f 0x187c1b8856f091a) (w 0x1d1447182d90c16 0x1d0c061855716ee 0x26b402f877305fe 0x10c52540c3881e)) (q (w 0xaae1558580857f 0x126a17fc50500a9 0x126a1b8c3330a8e 0x50c248854b0456) (w 0xf1c33541bb8376 0x139400684750dea 0x145c20d84eb0992 0x8ae203871d023e))) (q (q (w 0x10cc20c83ed0921 0xa6a1e3c4070e16 0xb5e15782d7056e 0xfb603e838b0839) (w 0x1f9220ec66301e9 0x1144215448d91d6 0x3fc23d88a689d7 0x97612e87e48a8f)) (q (w 0x1f922dcc08f0fc9 0x15ac0884295852a 0x9c400983768bab 0x3c00884528baf) (w 0x11c0248110801f 0x77c0ed824a8023 0x82e10587e483b7 0x1f92125cbd90fc9))))) (q (q (q (q (w 0xd3c0f645eb913a 0x137c3f2434f9096 0xe661cc87e489bf 0x1f922fcc01102fd) (w 0xa1c0df451b8a36 0xa1e59f87e4837f 0x242300c8571051 0x110c22640918512)) (q (w 0x160444b814e8513 0x94a305c1f9038e 0x9843f245c98b92 0x133e25c84ce8c23) (w 0x1fd43df82970ff5 0x124420884e4852f 0x163e170858e8823 0x155a14bc2970ff9))) (q (q (w 0x1ffc47183c10256 0x15242038693025e 0x22f443b84110a02 0x101c349817f00fa) (w 0xab4170841c8823 0x18661e5812a8c2f 0x18a6140844905cd 0x1572318c0b10f7d)) (q (w 0x2cca219c4330a2a 0x108c1c286e10932 0x81a211c23103da 0x2b344eb42078d5a) (w 0x149448884f902ae 0x1242319c03507ae 0x201c405880f086e 0x191e16f82848c8b)))) (q (q (q (w 0x10d2324c65f0bad 0x10cc2a486f50976 0x192e43285408867 0x1d0a072c0e51051) (w 0x10422f1c4e70bc6 0x1fec3fe87f90eaa 0x104602e84070e3a 0x1ef22e2c3210b89)) (q (w 0x126418d8c3f022e 0x14c402589910c7a 0x7e43fa85c50f7e 0x126620885bb1306) (w 0x152415381cb0185 0x1f2c13481ff0b12 0x47409683c70b86 0x1d9439384e700fe))) (q (q (w 0x1fe1bb86b900be 0x5dc4118b9b0bc5 0x139c03f8b9c8187 0x10a4323407f8186) (w 0x22c19285c50442 0x1efc03f85c7023a 0x101c349805f0dba 0x1fe43fe83770cee)) (q (w 0xb7c17e83a280ff 0xc6c2d3854b0b02 0xaa42fe863b0c6e 0x11bc2fd85f5055a) (w 0xa0c03f853113c6 0x1d7c3fa87fd0ffe 0x1044118849907e6 0xc84342407f8ba6)))))) (q (q (q (q (q (w 0xb45ed408b8a0e 0x7144de828f00a6 0x16ec02582cf0702 0x29ba016c8ad17be) (w 0xf5c4c1802d09aa 0x1fec04587bf115a 0x260c0fc82350ffa 0x1fd445683d70772)) (q (w 0x2b941bf402d80fe 0x242a045c3b90097 0x3408885950256 0xfe4061c60906c6) (w 0x238a153c595143a 0x144c2c281cd0d46 0x120c2298575166a 0x11744a883870f42))) (q (q (w 0xee41df842b085e 0x3439b86cd054e 0x27438e86e700ce 0xddc1b1860907e6) (w 0x243c4148831080e 0x264a153c5d302ee 0x1244226857509b6 0x10ac2178431070e)) (q (w 0x1d7c36680c30772 0xfcc04e84c90e6e 0x1ffc14182db00ce 0x5dc15387fb0eaa) (w 0xb403f85d30c4a 0x11bc4f540c38fea 0x3bc0058283096e 0x30ec21680670302)))) (q (q (q (w 0x1a4c08b83fb12a2 0xa9e1f9875f080e 0xbac2c782ad0839 0x7141ba8140859f) (w 0x14c44cb89b107f6 0x1f945ab82cf0f7e 0x16540ff82030b4e 0x3403382830222)) (q (w 0x1b74153841b02fe 0x19dc203869300be 0x8c404587ff06ee 0x30c0bb809d0d9a) (w 0xb603f802d0fea 0x45c08e88470f91 0x12ec21b8a1e80ff 0xfc4008acf0a92))) (q (q (w 0x1c9c01686250ff2 0x30e3fe805f0e9e 0x17cc2f883e90ed1 0x287427486950a02) (w 0x17c3b280450086 0xfcc39b84070e3a 0x19ec36283ca854f 0xb3e61380810256)) (q (w 0x2f9c18e831f13cd 0xa9c16783730a72 0x18242648629001a 0x1d54400857f06c6) (w 0x103402f874f0ff6 0xb431280c30ffa 0x287a1bfc7f50b26 0x135c3a784bb0982))))) (q (q (q (q (w 0x201c21b805f0c8a 0xb42c98625101e 0x1e642188774877f 0x17c3a786290bb6) (w 0xd9c1eb859f0b4e 0xdfc407857f077e 0x12ec50f43bf805a 0x10dc26b8acf0a92)) (q (w 0x2004208c7f90797 0x1c9c01685930c4a 0x12661df81e50e9e 0x21e4047853117e1) (w 0x15fc2ed843117fe 0x169c0fc85c51002 0xd9c1eb859f0b4a 0xefc0f2874f0932))) (q (q (w 0x19221bfc02d06fe 0xdfc3fe43bf82ee 0x1266016880086ff 0x15d4540838b01c1) (w 0x15ac13b827d078a 0x2b3c466850b0afe 0x30c24c843709ae 0xac3fc85490fea)) (q (w 0xfcc39b805f0e4e 0xb40bb809d0d9a 0xee40958c268187 0x90446b842f007a) (w 0x185a01ec067081a 0x1f9429c830700ee 0x285c0078387007a 0x1fec14182db0c12)))) (q (q (q (w 0xfcc39b81770ffe 0x200431483770cee 0xdfc02f80c30fea 0x11c4471400f805a) (w 0xe24540812b0aae 0x39425783c50bd2 0x20a4203871d1042 0xab45bb40e19062)) (q (w 0xc1c03b85ab063a 0x1f921c4cbe70fe2 0x71c0708389020a 0x23341c3801700ce) (w 0x202c4198a1706c6 0x243c41486011062 0x1cdc02f874f001e 0x1b341bb867707e6))) (q (q (w 0xb41bf8177013a 0x13045408aa8801f 0x114422684910906 0x1c02070c40d0862) (w 0x724088831d00ee 0xdcc2eb8be7020b 0x38408787e50ab2 0x233450b8387002e)) (q (w 0x1d3c3ff87970506 0x10340bb809d0d9a 0xfcc39b805f0c52 0xdfc06187f51002) (w 0x30e00784d9005a 0x17842cd82670e59 0xefc20984150fca 0x19c02f874f1042))))))) (q (q (q (q (q (q (w 0x7fc08287f081c3 0x123402f874f17ce 0x19c070840d006a 0x23342bf817f038e) (w 0x202c419807f142e 0x1364061890f1062 0x1cdc3af86cd001e 0x101c1f9809d0d26)) (q (w 0x3e0bb802d06fe 0xb631682df0b69 0x18bc31682df026d 0xc8c064835b088a) (w 0x1fe40588350bfe 0xdbc25d84c11115 0x17c3b98505026a 0xb7c28a85b48187))) (q (q (w 0x324222835f0c5a 0x200c2ff832306b6 0x1fd402f87730dba 0x1b743b9807f0b26) (w 0x174c2c9800f00be 0x13043f9861e80ff 0x1d3c3b287730976 0x15fc2ff805f0926)) (q (w 0x1fca070c80f1022 0x144440084930982 0xd7c29a874f0ee6 0x200c2ff832300be) (w 0x1ff403f800f01c2 0x16b42a7844a80ff 0x10cc0cf80550922 0x1b0c35e86e90d76)))) (q (q (q (w 0x31c15786bf0d82 0x1d7c22283e90bee 0x1b9c45e87650e6e 0x11cc02f83f30ba6) (w 0x3841bb85ff080e 0x38640688110eda 0xb2082c00f1005 0x14d43b9851505b2)) (q (w 0xc8c02f835b06be 0xa0c1f48870805b 0x144416c82df0d66 0x1d943b987370a2a) (w 0xfcc1af8535005a 0x4142ff832300be 0x3c03f80e10ba6 0x4160918836805b))) (q (q (w 0x414438856b07d1 0x18b428a8511045a 0x77c2ff844506be 0x200c191835b0192) (w 0x1b743b287730e6e 0x384016805f07e6 0x21c2016c07f001e 0x77c54080c9890e)) (q (w 0x5ec22283e90d66 0x1dcc39b86cd0a6a 0xd6c23986dd0eca 0x7941f9809d0646) (w 0x20c440588350bfe 0x3c03f802d121e 0x8b42cb400f82ee 0x7640a7402d83fa))))) (q (q (q (q (w 0x29dc216891e80ff 0x18f412b822908c6 0x8542dd89090aa6 0x2704211862081c3) (w 0x126c3de8267022e 0xc6c4c181f90b76 0x260c45687f501c2 0x5fa070c00f046a)) (q (w 0x97c334810580d2 0xa1403680f301e2 0x1e9a036c1bd0cce 0x48e13d80f3834e) (w 0x48c036853701e5 0x68c3dc82e10a06 0x174c030831d063e 0x1a4c02f86dd1022))) (q (q (w 0x10c2ad4061880e 0x1f3c21d85c5048a 0xb8416f87b90346 0x18429a849b05b2) (w 0x20440bb84070d26 0x386007859301c2 0x149429484d317d9 0x10a423e81170462)) (q (w 0x33a079c1a300e6 0x1dc426986fd160e 0xbbc4f140cf88b2 0x4de11885250247) (w 0x1e4407980cf0f89 0x1eb4067c1a3035a 0x1e42079c4070d26 0xb8407941c9835a)))) (q (q (q (w 0x3ce190831b001e 0x1ea4036858700fd 0x1b742e980b10f96 0x140c203869300be) (w 0x101c34980cf0482 0x2fec3a5811080ff 0x33e2b581ff0cda 0x33c3d141d98f96)) (q (w 0x9bc13681d9034e 0x3cc281807f0fca 0xc6c190831d063e 0x1b3407085d3001e) (w 0x1fe3fa8177013a 0x1efc2e288d10a81 0x33e13384070d26 0x9a40ec81330b89))) (q (q (w 0x1a4c2e980cf0fca 0xb7c16c849b080e 0x2c400740cf8a6a 0x1b343fa807f019e) (w 0x1fe0708177013a 0x47417582ad0129 0xb7c3dc81a30f9e 0x18429a82d905c2)) (q (w 0x1fc40883770cee 0xfd2030c00f01c2 0xdac3b085e1045e 0x1fe2bf82d905be) (w 0x120204ac2e10f6e 0x164c04a81a300fe 0x161c44a806c812b 0x58430f81a70f6e)))))) (q (q (q (q (q (w 0x1efc29d863b0bfa 0x1a4c02f87650dba 0xc74190831b080e 0x722067c503063e) (w 0x3860d18481060a 0x1d3c1908095019e 0xafc2a0409580be 0x33e20386930b8a)) (q (w 0x1efa054c5a70151 0x9dc3c780cf034e 0xb643db828104e2 0x722067c2df05c2) (w 0x81a079c7cd0502 0x884021800d055a 0x190c2a082eb048a 0x19dc20386930b8a))) (q (q (w 0x68c079413386ee 0x14d424d80cf0266 0x3c0308593012a 0x14dc0e640958fea) (w 0x285c00b87910d4a 0x15ac46681ad0d2e 0xfcc39b84810f96 0x68c17082df0f5a)) (q (w 0xc7419082e10f5a 0x5c36340cf863e 0x15ac34b85750393 0x15fc443827d119a) (w 0x1b20e6c4810f96 0x69c44a87a504f6 0x2a4320406d8f6e 0x58425c85fd0ad2)))) (q (q (q (w 0x14ec036857f099a 0x1d943a786dd039a 0x1cdc203869300be 0xc74190831b07e6) (w 0x3840678503063e 0x285a036c321019e 0xb413886970392 0x1ed43db856b119a)) (q (w 0x4cc15683a2805b 0x19dc079811d05d6 0x14d416f82d906ee 0xb7c01681a30936) (w 0x14d424d82d905c2 0x3c3fa809500da 0x1b341f9873700c2 0xb64018177013a))) (q (q (w 0x1861ad81330c61 0x15ac23983e90191 0x18b41fc822d00c2 0x1dcc39b81df05b2) (w 0xd6c29a817b0eca 0xc8c2ff805f07e6 0x1fdc016800f0fea 0x2ca425d8a52801f)) (q (w 0x12440a183eb073e 0x186528814e805b 0x1f92036c5010db1 0xbe411e409584ca) (w 0x17fc02a862d09fe 0x7e43b74055822e 0x2a64a8842c813b 0x32622888ff0709))))) (q (q (q (q (w 0x16ec45583a91379 0x3864648910819f 0x219a079c43110f1 0x4ce22c87890e1e) (w 0x26242ab8b2d033d 0x17c36e844500ee 0x67e033817e829f 0x2c7c179807d0301)) (q (w 0x13fc27a41c9825a 0x76629784f8839b 0x21920efc3b90439 0x1fec14b8363034a) (w 0x189c40142078fea 0xa0c3ff88010ab2 0x8a62988ab0842b 0x55c3d684ff0775))) (q (q (w 0xee43cb82290356 0x16042cd82730b4e 0x7fc14187fd1002 0xffc36683770d72) (w 0x1ffc01a8177042a 0x169c11487be82af 0x5dc54e85810a82 0x101c349815703fe)) (q (w 0x1b5a0abc7ff042a 0x2fc154833d0cd2 0x1d0c495807b00ee 0x16040ae8609060e) (w 0xa5c3fd875505b6 0x19dc0ff817706d2 0x854312815706ee 0x185427c41578ffe)))) (q (q (q (w 0x1f920aec5310452 0x11bc0e6415782ae 0xbec1dc85fb118e 0xa0c03589ed05fa) (w 0x1dcc40087ff022e 0x1b341f9875f00be 0x2d020e6c80307fe 0x298a10ac42f168a)) (q (w 0xee410a87f90afe 0xa0c03589ed03f2 0x20040ab87fd0ffe 0xffc366805f0e9e) (w 0x200c0e6817f00ce 0x147a0e6c4070d26 0x18ec23782fd0bfa 0x14c41a98c3f02ba))) (q (q (w 0x1b3408b811d0f7e 0x1cec0a1421587fe 0x11431e841d09fe 0x169c1f780bf0636) (w 0x160434a87bd0b36 0x5fc00683ff0d9a 0x11620d84070d26 0x30415e858312d5)) (q (w 0xc042fd85f70676 0x19dc1f9875f0e6e 0x182114c0ef06ee 0xaa417b83a30b06) (w 0x80c0fe8229017e 0xa0c005804503f2 0x1a4c0bf800d00ce 0x73410a841b080e)))))))) (q (q (q (q (q (q (q (w 0x20040ab87fd0ffe 0x1cec0d087ac808b 0x6943cb85b700d2 0x18242648727001a) (w 0x5dc02f829705b6 0x1d543fd88010ffa 0x122423b4045808a 0x202030c5fb0bee)) (q (w 0x19f439e8acf0a1a 0xf22040c6650cd6 0xe6c040415787de 0xfc449807d107e) (w 0x7641dc83d70ff2 0x1c2c40087551006 0x9040f284070e4e 0x4a40968117008a))) (q (q (w 0x1fe44328418807f 0x1e5c1dc83d70892 0x1efc29881a509f2 0x1c2c08e81171002) (w 0x1fec022803f080e 0x3d201fc7fd0262 0x12ec04384c10d3a 0x15fc30e81610daa)) (q (w 0x1ef405f83290bfe 0x237440181f90d2a 0x7943b2874f037e 0x1a4c0bf8801001a) (w 0x11401f841b080e 0x164c1bc841080fb 0x19c400807d0c4a 0x1c9c3a7869302fe)))) (q (q (q (w 0xfc02281e5080e 0x9e43bc407d8ffa 0x17842ed85010982 0x11243be850d0b6e) (w 0x15fc20682a7059e 0x7943a78727040e 0x1ff43fd84c9001a 0x106c203869302fe)) (q (w 0x11440085930482 0x2b3a01fc07d007e 0xd9c3fc8a9d0786 0x1f940bb81170eaa) (w 0x206260828880fb 0x1bd4565812b0cd5 0x132406484830102 0x1dc42783670ff6))) (q (q (w 0x1fe43cb806700f6 0x1f4273853f02fe 0x101c39386930e16 0x20043f2859303ca) (w 0xfe022803f0ffa 0xf1c09381c90985 0x1a4c3cb87f910ca 0x55c0884045880e)) (q (w 0x1c4c03082fd0b02 0xfcc3af82f30e06 0x186094812d0262 0x7e401380370221) (w 0x19c13082630432 0x103401a806105d2 0x1efc0d087ad008a 0xa0c149811d0eaa))))) (q (q (q (q (w 0xfbc1ce8aa8806f 0x44422981210906 0x7e40e389510b02 0x219413082630a7a) (w 0x5fc2148067001a 0x1a4c39b80370836 0xa0c3cb840707e6 0xde01f82930ffe)) (q (w 0x19c202860b1675 0x1a4c0d287bf0a82 0x14f2030c293080e 0xda03ec45d011e) (w 0xde3ff803f00c2 0x48454e886b13b5 0x1863f281770b12 0x223421a873b0839))) (q (q (w 0x1c0c0ae83c91006 0x4a43aa8b1f0f7e 0x45c08e8131025a 0x16041f781e50e4e) (w 0x23e1ff86cd03fe 0x139c2e688750ff1 0x1ae403081cb011e 0xddc08885a70e6e)) (q (w 0x7fc141858107e6 0xfc3ff80370fca 0xf5c0258958806f 0x694022404b94fe) (w 0x6843d681170096 0xdc3aa811d0f7e 0x10cc4014045807e 0x2fc18d866b03da)))) (q (q (q (w 0x9840fc86950606 0x5fc033800d00f2 0xddc39386930cee 0x1dba030c05f080e) (w 0x200c27f85ff0656 0x22b402781f90f7e 0xf5c4168b750282 0x18420d404b8096)) (q (w 0x12e149804b0ff2 0x18632788c50ac1 0x74c195809d175d 0x1eb40d088b10f7e) (w 0x14142ff8061098a 0x3042030c2931006 0x16ec1a78bdb00c6 0x1fec10380610526))) (q (q (w 0xdc0df803f0096 0x77c2cf4045808a 0x15458f85a7002a 0xd9c3fc888d0866) (w 0x7943b987270eaa 0x101c38582351006 0x12e3f283f30ebe 0x11743fd84bd0855)) (q (w 0x1fe43cb806706ce 0x12c273853f02fe 0x101c40186930e3a 0xfc02287e5046a) (w 0xde3fa87fd006e 0x1e40bf80491125 0x11608d8104807f 0x2992025ca5f0bc1)))))) (q (q (q (q (q (w 0xf5c2cf8633142a 0x15601b817712f6 0x238c2bc84410095 0x15fc26384bf071a) (w 0x199c19381648097 0x122c17181071716 0x155c33186f70096 0x6c4078879700d2)) (q (w 0x3419281af0f5a 0x1d3c3b287370cee 0xfcc1bb868d0d12 0x2c43aa87bf00be) (w 0x10343fa80371002 0x6a4056404b80aa 0x154025841b006e 0x1a340d889da8097))) (q (q (w 0x6c432540558162 0x8943fc40618f7e 0xdc031c4070d26 0x270a025c04b0fea) (w 0x6c41d4809f0526 0x2ffc4ea88791396 0x1e622c80351102 0x1e4031c0630fe9)) (q (w 0x1e60bb80370096 0xd8c14980670a79 0x1e43fd845900aa 0x15601b804b0fea) (w 0x1532047c8f50fc9 0x1efc401832b0a1e 0x1fd405887fb0eaa 0x15403c805d006e)))) (q (q (q (w 0x6a401b404b8096 0x23ac0e388cc80ab 0x20043df854100ce 0x101c34980350ffe) (w 0x1fd402583f30e6e 0x1fd402a806100aa 0x18601b84070d26 0x156403cc2730f2d)) (q (w 0xddc35c81b11002 0x1843f2804b006e 0x14f412d802080c3 0x12c14980a71386) (w 0x150204ec03708b2 0x6a43fa87bf13b6 0x27420386930362 0xdc031803700c2))) (q (q (w 0x235c394860480c3 0x114c0ee857480c7 0x19a41c386a70506 0x344ed80f100c6) (w 0x1eb429f804500ce 0x1ffc16d87bf0f2e 0xfcc20d86930e6e 0x5dc056804b080e)) (q (w 0x15401b81b1035e 0x21941b1404580c2 0x6c402287f50ff6 0x124201bc03700c2) (w 0x17fc061404589fe 0x8c4045859a8097 0x99c0f040558506 0x11342368b9080c3))))) (q (q (q (q (w 0x13fc079891c80c7 0x101c45e849f089a 0x11bc0b581108117 0x2761f9875f0bf6) (w 0x1e4461881270f89 0x2e4428c87c6813f 0x22f404fc51d013e 0x15fc3978542814f)) (q (w 0x2b63f087df0fb2 0x1f92078c2910fc9 0x26c3f240f38426 0x28e12080a28137) (w 0x1f9207ac2411099 0xa4c3f24105851e 0x476120821a820f 0x1f92090c2110fc9))) (q (q (w 0x9643f241298516 0x29612080a4825b 0x1f92098c2570fc9 0x9543f24141851a) (w 0xee120803a82af 0x1d8a0aec9b70fc9 0x2d043f241658482 0x5de5b487e482d7)) (q (w 0x1f920d0cbbd0fc9 0x2d443f241af9772 0x72618887e4837f 0x1f920e6cb3b0fc9) (w 0x30443f241d3966e 0x77634d87e483b3 0x1f920efc3f10fc9 0xb0c3f241fd84fe)))) (q (q (q (w 0x80e54287e483ff 0x2512103c2410541 0x9041b342118482 0x8563a087e48427) (w 0x1f9210cc24112ad 0x148c3f240218042 0x89659e87e48437 0x1f92114c48f0fc9)) (q (w 0x9043ab422d88d2 0xa601487e4845f 0x1f9211ac3d30fc9 0x181c3f2423d941a) (w 0x95e37f87e484ab 0x1f920b6c24102d9 0xdd43f242598b32 0x6160c287e484b7))) (q (q (w 0x1f9212fc98d0fc9 0xd043f2413f827e 0x1be03787e484c3 0x1f92131c72b0fc9) (w 0x9040e742659602 0x9b625387e4839f 0x1f92075c0eb0fc9 0x943f242739486)) (q (w 0x9de37c87e4804b 0x1f9213cc2410b15 0x14f43f2427b8bca 0x35e12080d684ff) (w 0x1f92140c24110d1 0x2443f2428589da 0x7460e887e48123 0x1f92144c37d0fc9))))))) (q (q (q (q (q (q (w 0x90441e41198232 0x1f603e87e48483 0x1f9201ec03d0fc9 0x84c014410f821e) (w 0x1c9a109c0370fa6 0x1fd4262855f03ca 0x1fe421c81950f5a 0x1f4c0cc87970426)) (q (w 0x7963ff87fd006e 0x84e3fd85070775 0x1ff40ca87ad03ca 0xdc3e9818f0f7e) (w 0x16dc02a880083cb 0x1ff401484c50ab2 0x6543d681990f2e 0x17c39380370fa6))) (q (q (w 0x7942c983ff0d9a 0x63c3df87fd0426 0xdc3e981950f5a 0x200c28c83ba80ab) (w 0x1eb40c787bf00aa 0x1ff401b87d3032a 0x1eb4262812680ab 0x1e5c02a87f9032a)) (q (w 0x1ff401b87d30332 0xde01b87d3033a 0x10b202ac31b0935 0x33e22e808d019e) (w 0x13a093c1c70129 0x13e1eb81130a5e 0x1e6a03ec29500f9 0x27f2089cc430ada)))) (q (q (q (w 0x66c0e741e588ba 0xf2c411421388b2 0x1d3c3938831106e 0x1a42fc428b80be) (w 0x1f4a034c37708ae 0xa4007c037001e 0x2474248883a851b 0x17c3a7807e851f)) (q (w 0x1daa148c3730a72 0x6340c58797126a 0x1eb20c5c0370fee 0xc842c7835d0326) (w 0xdc3fb818b0f7e 0xa3402f86dd0fea 0x10c4570400f801e 0x62e571842a806f))) (q (q (w 0x3a146c2d907a1 0x220c205429385ea 0x3cc10a82350012 0x1d8440d4297801e) (w 0xa840f38adc8543 0x2a3c0fe84ef04ce 0x16940758297000a 0x3c11a85a701e6)) (q (w 0x79a14bc05f0e9e 0x2a1c56e80d509de 0x186c26b42a1801e 0x20043fc87fd0eb2) (w 0x17c36e874f0a36 0x16942d383d7001e 0x3c14b80f3046a 0x3c1eb8286852f))))) (q (q (q (q (w 0x209421487a4850f 0x4fc3e982ed0596 0x45c09880f102ae 0x96404b88e517d2) (w 0x3c1a287fd0416 0x4fe5a9895c81e3 0x3c40ad8add0816 0x37a078c00f068a)) (q (w 0xd3423085311686 0x17543d14157801e 0x10c4213810f0772 0x265c27f84910a1a) (w 0x232c1fd82f11876 0xa9e007805f0e4e 0x10bc17884ef132d 0x18341ca809b04c2))) (q (q (w 0x54c4ae80df0012 0x3c090820b061a 0x200415387fc8553 0xa9e14b81f90552) (w 0x265c27f8acf0ff1 0x17c39385810b4e 0x132c01842ad87f6 0x13fc29685270ba2)) (q (w 0xee42378997132a 0x160408885f50b4e 0x7e41f9875f0ad6 0x242fe860d0812) (w 0x54c04b895d01be 0x55c40082ad061a 0xa2c3fe800f03f2 0x29f431f40978c4a)))) (q (q (q (w 0x61c2308531187e 0x55e0078147069a 0x82c14b82a7012d 0x49a04bc00f0242) (w 0x1ffc3cb88cd0b72 0x1fdc3fe88010c52 0x3c4207873900be 0x5a2093c37708ae)) (q (w 0x126c29a827d05b2 0x16ac50389330636 0x1fe20b4c00f0b4e 0x285c00b81690eb2) (w 0x17c3a7857f119a 0x20042b5840f0e72 0x189414587f70ffa 0xb9c56d8b0482d3))) (q (q (w 0x20602f808105b2 0x3c404b812702d1 0x25e14b837708ae 0x200a0b4c56b0139) (w 0x1ffc0c3c80100d6 0x1602153c1f904fb 0x99c2de42ad877a 0x71c04a81250b72)) (q (w 0x1d3c15ec801119a 0xafe207873900be 0xba405e8011174d 0x88412e806702fe) (w 0x17740e3801704ce 0x15fc4668a170576 0x115c02f874f0ad6 0xa4c207873906ee)))))) (q (q (q (q (q (w 0xafc00bc801030e 0x25c15387ff0ffa 0x15944014097852e 0x5dc4f0893e830f) (w 0x9760078b2f0632 0x3a14bc2ad1061 0xcfc00742ad8562 0xaee1a4800e8563)) (q (w 0x3a15fc347001d 0x85c007420f841e 0x3ce079800e842f 0x3a0aac155001d) (w 0x51c007415382a6 0x5460a8800e828f 0x3a0a6c14d001d 0xc2c00742c3861e))) (q (q (w 0x4ee09d800e8597 0x3a0a4c149001d 0xc4c00742cf8686 0xb7e18b800e85b7) (w 0x3a170c315001d 0xc6400742e3869a 0x826149820885cf 0x812157c293055d)) (q (w 0x82c00742058526 0x486090800e8417 0x3a175c345001d 0xd2c00742ed8612) (w 0xbce186800e85df 0x3a17ac8ed001d 0x59400742f79286 0xbe654c800e82cb)))) (q (q (q (w 0x3a17dcb17001d 0x102c00742fd934e 0xc0e5c0800e8603 0x3a182cb71001d) (w 0x2a1c007417782ee 0xc261498ba6860f 0x3a185cbe9001d 0x3dc00741a18342)) (q (w 0xc36268800e81ef 0x3a0dfc1bf001d 0x724007424b8496 0x20e041800e8393) (w 0x2ad202bc057001d 0xa4c1da430f8526 0xc4e1f3800e8623 0x3a18ac339001d))) (q (q (w 0xcdc00743178a66 0x77e0ef800e8633 0x3a18ecadd001d 0x137c00741fd83fa) (w 0xc86511800e863f 0x3a10cc219001d 0x24cc00743239172 0x86e10d800e864b)) (q (w 0x3a112c225001d 0x8b400742298452 0xc9e503800e845b 0x3a194ca2b001d) (w 0x8d4007422f845e 0x8f611e800e846b 0x3a12ac255001d 0x17ac007425784ae))))) (q (q (q (q (w 0x5b60b6800e8657 0x3a12cc259001d 0x286c00741398272 0xbc6178800e866f) (w 0x3a19ccc61001d 0x97c0074185830a 0x7be0f7800e84bf 0x3a19dca8f001d)) (q (w 0x38c007433d8a12 0x56e0ad800e81c7 0x3a19fc8e5001d 0xa4c431426d84da) (w 0x3ae075800e8683 0x3a012c025001d 0x9e4007427784ee 0xd0e597800e84f3))) (q (q (w 0x3a1a2c2930aa9 0xa0400740d781ae 0xa16142800e8503 0x3a048c091001d) (w 0xa240074347933a 0xd261cc800e8513 0x51203ac075001d 0x22d400741458526)) (q (w 0xa4e14982d6801f 0x17ea16bc15d0389 0x2fe05f80c10506 0x992060c24b05ad) (w 0xdc43df424b8282 0x762132c8030fee 0x7444a081b5117e 0x41c17583290626)))) (q (q (q (w 0x24020dac2e10122 0xaec0e28339020a 0x163408c41d18122 0x71419c852b08aa) (w 0xc4e1428091057e 0x3e40a184c50ac5 0xc84166847f182a 0xa140e8831b0626)) (q (w 0x25c14281b505c2 0x10c402240f981e6 0xe5423c842d09ee 0x1be082806e808b) (w 0x21b41e780450709 0x3e4022c09b10f6 0x240427c40f9812e 0x8c40e283e3020a))) (q (q (w 0x6d609080f30576 0x163456980e90709 0xafc0e2810504ae 0x484079893f08f2) (w 0x3a604882e1036a 0x99c14a849b0225 0x200c2ff85f48227 0x44c4a341d18506)) (q (w 0x3cc18d81c50562 0x22c400c84fa8463 0x7740e9851d013e 0x414125835901da) (w 0x6d407482310382 0x1c9c23f84790012 0x1ff407c893f00be 0x48404b809105c2))))))))) (q (q (q (q (q (q (q (q (w 0x21f420d401981e6 0x10c422683d90972 0xe541c2842d08f2 0x26c43d809b04c2) (w 0x41c4a340e9812e 0x237c07487fc81db 0x26c037887b038a 0xb22037c0970122)) (q (w 0x23c0e9891711ce 0x6da07cc393020e 0x18ec16482d1022a 0x245c52488e70036) (w 0x237c07c839303a6 0x4840a9800905e6 0x6e200dc097028e 0x2de43ef4115852a))) (q (q (w 0x18ec237817f0bfa 0x6c47384b700ce 0x3e408a81d3122e 0xddc22b88df0726) (w 0x54c00483f30ebe 0x45c17981470242 0x1f7a00dc09701e6 0x169c033817f0b02)) (q (w 0x6c0e280af04b6 0x115c0fc80970122 0x4840a9800906ee 0x6e079811705e6) (w 0x12dc3f586130fbd 0x19c01184b902fe 0x92c0ee81d30a3a 0x1d7c1bb8457020a)))) (q (q (q (w 0x3b4132402387e6 0x25c048801b0046 0x4840a9800900de 0x3cc08b82f3028e) (w 0x9fa00cc0190ffa 0xa7c25b8425083e 0xc5417e893f035e 0xa145ae80d9055a)) (q (w 0xbb41618121012e 0x11400dc0f30032 0x8e04b80190586 0x116418890f0139) (w 0x12a42598031036d 0xbb4186815711be 0x24fc15982c503fe 0x3cc1618121000a))) (q (q (w 0xc42ff8c2a8063 0xfcc28f875f0bf6 0x114011893f08de 0x3cc0fc80970036) (w 0x6416182a50242 0x126c08988168033 0x51c0c28267020e 0xa1c16d82e70636)) (q (w 0x5cc1ac401b847a 0x36417e80b514f2 0x89419d83430e0e 0x7404f40238692) (w 0x147402f84b90e4e 0x208421487a0803b 0xddc00e84570fba 0xa540828025058a))))) (q (q (q (q (w 0x13c400482b30646 0x51c0a982cb03fa 0x9ec00d8023022e 0x8d411e82150b4a) (w 0xa1c00c80970122 0x8421081188037 0x6bc0e282d709fa 0x9741a182e701b2)) (q (w 0x2200ec0910676 0x45c0d782bb01d2 0x7f40a98155028e 0x1ff404b8019003a) (w 0xaec0e240238036 0xc6c3fe80230226 0x41408381470122 0x6400d801d03fa))) (q (q (w 0x12e422f4023812e 0x17c39381430f8e 0x24437988df09fe 0x1bc3fe8265058a) (w 0xc8c16d83250012 0x41c14a81050046 0x51c0aa815303fa 0x6404b801d022e)) (q (w 0x2c25b40198036 0xcec21289e101a2 0xd2411485a50686 0x100405c401b81e6) (w 0x125427580c908a2 0x24d42dc85d10066 0x71414d85c905aa 0xb8418c831b1002)))) (q (q (q (w 0x82c1bb86e702ee 0x8e15680de803b 0x82c00e802585da 0xddc22b80f10fee) (w 0x235a018c2850036 0x26c1398033804e 0x6400d81770062 0x82c01182848063)) (q (w 0xc6c17083950047 0x115c07887f70936 0x4c446b826706ee 0x5dc00c801b0062) (w 0x2b3a00dc01b024e 0x1efc3fc84370102 0xb8c3fe829b1002 0x1c9c1bb86e70636))) (q (q (w 0x189414588a900be 0xb82018c40f135a 0x3c40fc80310046 0x5dc0df837708ae) (w 0x4fa011c0190036 0xb841058023000a 0x115c07881f90062 0x6c0bb81bf06ee)) (q (w 0xfc18740238032 0x88440087f905b2 0x1fdc3e982530536 0xc6c0eb80310ffa) (w 0xd0c16f815b038a 0x115c38580f10046 0x6fc1bb84070dce 0x6e00c81770036)))))) (q (q (q (q (q (w 0x20bc26084bb0455 0x19e43df86d10286 0x61c4004023859e 0xfe07582a68063) (w 0xc6c16f40458036 0x2063ff803100df 0x6e00d804501d6 0x1efc17d811f0375)) (q (w 0xb8c3fb87d30ff6 0xe5446b40458636 0x1fec09a8802812f 0xe1c01e409d982e) (w 0x5fc20d8a17001a 0x115c3e987fb0506 0x18a4207873906ee 0x2004079805f022e))) (q (q (w 0x115c00c80f10fee 0xf6079801b06ee 0x19c2b58c3711ad 0x1ce41bb845702fe) (w 0x1fac06940e9881e 0x34c13680e881a7 0xf4069c7ff1002 0x3cc00d81170032)) (q (w 0xbac0718324807b 0x9c05b810e81c7 0xc9413180090fce 0x9b402282550602) (w 0x9e07585a501c6 0x115c3ff80f10579 0x1ce402f874f06ee 0x6401e8027081e)))) (q (q (q (w 0x24096803281d3 0x11418081a104c6 0x9c07480d304da 0xf400d81170032) (w 0x1fec62487f8804f 0x9f4312828b007b 0x103c4d681f901e6 0x6fa069c0270032)) (q (w 0x3c400b40e992a6 0x34c1bb84570ffe 0x6400d802701d2 0xc0409f82da802f) (w 0x34c0ad804501e3 0x6400d802701d2 0x9c00c809d002e 0x5dc0df40178ffa))) (q (q (w 0x1a1c461401b81d2 0x45c0338348804f 0xd22022c17d0302 0x11bc08b84b7084a) (w 0x3bc1dc84e109ca 0x1dcc22b8717008a 0x83431584b90efe 0x1fec40185ff0a0a)) (q (w 0x8f42d085a50b4e 0x1f4c00c801701e6 0x11600c801b0ffa 0x6842d381f90b01) (w 0x41c17587ff075e 0xb5a04ec017008a 0x189415d88af033e 0x2f7417d849081a7))))) (q (q (q (q (w 0xee457289bd0862 0x26b42cb859b0b4e 0x9d424d40e9881e 0xc7c16c830f0622) (w 0x1b9c28980e903f2 0x1fdc3cb806906ee 0x1f43ff87fb0506 0x11404e80190fa6)) (q (w 0x8a034c7fd002e 0x1ffc4a4808f0636 0x8e02f8773020e 0x27604880211281) (w 0x1b9c22285130cd9 0x16bc26084bb0dea 0x4d421f83770fee 0x1e5c01182ff06de))) (q (q (w 0x1f4c3ff87fb1006 0x1a400b809100fa 0x8e3fe8019008a 0x7e43df82e30341) (w 0x1ffc3fc803d16aa 0x26b4203871d0ff6 0x1140118019081e 0x1e5c03980fc80d3)) (q (w 0x1a414a87fb0ff2 0x641bb8457002e 0x1b401640698046 0x16540f582270e8e) (w 0x31242a483c110ee 0x1f7c3ed87d9121a 0x103c39389ad00d2 0x5c2e9801900be)))) (q (q (q (w 0x5e31280450046 0x12b411186af0409 0x17fc01e812f0866 0x1fec3ff87f91006) (w 0x17c393837708ae 0x5c3e9840f135a 0x1ff402280230032 0x62c3c9842c802f)) (q (w 0x71417781de8033 0x15ac1f681448047 0x2f92016c12f0782 0xa400b40458a0e) (w 0x5ec17487e2802f 0x19c07780830636 0x272c1c7842d096e 0xeac0af84ff0d62))) (q (q (w 0x5c23f83470672 0x1b444014069850a 0x13dc1d5877309fe 0xb9c18d89e100be) (w 0x5c0348343064a 0x43435884f680d3 0x1a404d8395085a 0x25c41424069802e)) (q (w 0x50410f406d81e6 0x2841d5852116e6 0x8b423f8339038a 0xd0c1a48b8f046a) (w 0x5dc036825d0676 0x13e2036c069002e 0x11e40e88525019a 0xfcc3af846f002e))))))) (q (q (q (q (q (q (w 0x5dc19d80f3127e 0x1a6036800500d2 0x15a2036c3430181 0x270a039c6350206) (w 0x1cc07581af0042 0x169411a834300a6 0x3cc00d8349044a 0x23c0f981188043)) (q (w 0xab412c81c508b2 0x1f610582eb067e 0x18f425182ed01b5 0x24441c182f10f1a) (w 0x232425884b50956 0x20e0908c130e52 0x1894170801d06a9 0x1f43e9817f0262))) (q (q (w 0x101c349808300ce 0x9403480170042 0x5c10580690042 0x24e40bc8350803b) (w 0xe54394407d88b2 0x1f400e82850136 0x7600b80690042 0x20e2e483df0535)) (q (w 0xb8419f831b189a 0x103c4d6805f0dba 0x7e44008025011f 0x24d41cb89a2804b) (w 0x87c14d838108f6 0xc6c0e28c4d020a 0x7e41708319067e 0x103c4d6805f0dba)))) (q (q (q (w 0x82c14280251272 0x87a060c0170042 0x6bc066c4b7130e 0xab406c8b5d038a) (w 0x9449c89bf0182 0x82c00b8021050a 0x23c40040258242 0x23c545813e811f)) (q (w 0x1efc22387fa811f 0x71412d87d300ce 0x1a4c1058319001e 0x16043ff400f880e) (w 0x2a2c5a986390b4e 0x94002808f001e 0x5c0348021003a 0x1fea007c20b03f2))) (q (q (w 0xc43ff401d8a2e 0x20aa018c31b004b 0xa9a035c82f00d6 0x1a400b8021001e) (w 0x17b443f85ce811f 0x23c22c81330262 0x82c00b80690042 0x31243ff40c1801e)) (q (w 0x7e4013880100d6 0x250405081d8804f 0x1ae08380ed0362 0x25044a381e91491) (w 0xb4c1d0860e8143 0x39c16a831b055a 0x94424d81c50ba2 0x82c1338105094a))))) (q (q (q (q (w 0x36e02f86dd0242 0x1c5449a84cf1429 0x1c1c2338699035a 0x251c050857d0b1a) (w 0x313406d80171282 0x7e4142808f00d6 0x26b400781210416 0x5c01080c1081e)) (q (w 0xbdc1bd406b80d2 0xb041bd408f8562 0x9a06dca8b0566 0x9e010840f135a) (w 0x1f6a00ec01d0f7d 0x39e3ef87d91892 0x6a405080670039 0x312441740e9820e))) (q (q (w 0x68c3fc87bf065e 0x17c36e84a50ffe 0x3b620789ad189a 0x70415980b10641) (w 0x3a40768267128e 0x1ac002802701ce 0x3c060840f135a 0x1a401081f90416)) (q (w 0x23343ef400f802e 0x71c40081a9003a 0x5c2078739024a 0x22013c16b00ce) (w 0x9b40b580270392 0x26c0198202804f 0x252013c26d004e 0xce308812903aa)))) (q (q (q (w 0xcc03381a90039 0x74002833a803b 0x3c1838027015a 0x7603480170042) (w 0xc6c2e480d31029 0x1c7c13b82df1002 0xb7c036831b0b72 0x17c36e800f0102)) (q (w 0x5c01084070d26 0x20a013c01d00d2 0x2062019c05f0dba 0x204c40a87d7005a) (w 0x2ec400831b0066 0x1a4c007833b05be 0x103c4d684070e16 0x7403480170042))) (q (q (w 0x1f4066401d804e 0x3640688023035e 0xd0c17389bf000a 0x5c01089390676) (w 0x25a400586fc8047 0x145a013c4590f66 0x1fec05887bf10ca 0xa5408280270fa6)) (q (w 0x3c00e8023013a 0x3e03480170042 0x1efc401833304a5 0x1fe200ec7f70162) (w 0x1ffc3df8803113e 0xaa2010c7fb0162 0x7e4007827d01e6 0x12ac070402381e6)))))) (q (q (q (q (q (w 0x48407988d71826 0x19c0bf87d2804f 0x37c3068027005b 0x82c08b801712ba) (w 0x101c349800f05e6 0x8e01f802301e6 0x1c52013c09b1295 0xe3c37e81310766)) (q (w 0x1f45b788a10266 0x1164013828502a6 0x3c07980170046 0xbc40058a148047) (w 0x2e13e85250c7a 0x28413381070039 0x17c36e817f00ce 0xfe3e984070d26))) (q (q (w 0x45c00b800b026e 0x3c179820b03f2 0x1ffa034c0f30046 0x26b4034803d807a) (w 0x7e40798023081e 0xf7400f84b68047 0x11ac15183a50656 0xa843ea8569016e)) (q (w 0x16941438017047a 0x7e11a823b171e 0x9ec2f384f30ad1 0x13bc278801f01d6) (w 0x5c2d2823503fa 0xcc3fb401f82a6 0x1a600b80339002 0x1a449c83510245)))) (q (q (q (w 0x79c18e82db0636 0x7c0a980170a4a 0x92034c00f0046 0x2c02183090446) (w 0x106c05f800d0062 0x1a4c08b801702fe 0x7c1f9875f080e 0x1f4c00780690046)) (q (w 0x2c048803e8017 0x45c00b801f00d2 0xa8a005c023001e 0x57412f8159034e) (w 0x14ec10d400d8512 0x3402980730ad2 0x3ac07182770206 0x12da006c2350b4a))) (q (q (w 0x125c0b78425154e 0x9c27981b302d6 0x8d4006845904f6 0x3613680170b4a) (w 0xb4136809702d5 0x45c00684070d26 0x360058023001e 0x5c18d82eb0065)) (q (w 0x6c011827701e2 0x5a00fc00b001a 0x6c203871d0042 0x1f4c00f800b001a) (w 0x19c0e68864803f 0x101c349811702fe 0xae4218844e8043 0x169c11383450086))))) (q (q (q (q (w 0x13fc1fc847108ea 0x311c48684e90b2a 0x1f643ed855101ce 0x26b400f80210fbe) (w 0x6c203840f0e3a 0x5c011800b001a 0x2072005c00f022e 0x204c40a87c30082)) (q (w 0xa4005400d9032 0x54c0aa80088017 0x20d41db883a801f 0x23bc2838b62802f) (w 0x187a00dc491089a 0x9ac2ec86f51352 0x2004241843d0886 0x19c1c7824d070a))) (q (q (w 0x6c218842b084e 0xa643fe830b05aa 0x1d940eb81ab034a 0x2c20786b500be) (w 0x7c07a8966803f 0x176a00fc1f90016 0x3d421584310afe 0x1400f88010362)) (q (w 0xbac18a805f0e9e 0x7c4517401f8016 0x1ff4032830b0036 0x6e0d581a50532) (w 0x7840b180791001 0x6a010c40f0d6a 0x7c05280210362 0x4742ce85c1062a)))) (q (q (q (w 0x2bc2d38bf3046e 0x1417581f90016 0x6e19f82b3000e 0xbc04482990171) (w 0x2fdc08f89f6803f 0xee416e801f181a 0x24742488431141e 0xc6c3df87d31076)) (q (w 0x1d3c203871d0d26 0x116c55f401f80be 0x1b4428787fa8047 0x8c013cc0d004b) (w 0x17c3498773003e 0x7143df831b080e 0x13c194800905c2 0x6c0058217041e))) (q (q (w 0x116c147401f8566 0x86456b80350862 0x8e170831b059e 0x8643df8035004d) (w 0x101c349831b059e 0xb84011805f0ee6 0x6c00582b3003e 0xeb41b28402803f)) (q (w 0x1ff40d287bf123a 0x6c40d58407117a 0x9c3df40239872 0x101c349831b059e) (w 0x172a013c05f0ee6 0x101c45e817509fe 0xa448e85ca8053 0x2972014c407117a)))))))) (q (q (q (q (q (w 0x5842bf84bf098e 0x942ff83350926 0x6a432a87bf181a 0xb8406580291002) (w 0x1dcc011823f004e 0x17c349874f0eca 0x30e40e281d7080e 0x2c00f827d041e)) (q (w 0x2e9200fc01b03f2 0x1ff42938063176e 0x8e0d887bf0356 0x960fc81a50041) (w 0x940fc80230041 0x6e005801b003e 0x7e00d83070605 0x6c18380310649))) (q (q (w 0xdcc3fb401b803e 0x1fda00fc31b0016 0x8e00580218056 0xac3b380370025) (w 0x169c2ce87f704e2 0x17c3a78377015e 0x7c00d800b0fa6 0x37a012c8010036)) (q (w 0x7c013c0af046e 0x8a00fc01b004a 0x105c30c4025809e 0x1dc2ff87031312) (w 0x9343fd866d037a 0xa441388331065a 0x103c35a87f706e6 0x1f4c010840d1002)))) (q (q (q (w 0x83c0e281d7004a 0x7e400d800b0b26 0x7e00f81f904fa 0x2c3fb806f06e5) (w 0x47200dc01f0036 0x303c15981ed000e 0xc1c19f82eb1096 0xd742118232803f)) (q (w 0x17c24d86dd04ce 0x2bc18d87f70016 0x2c00d801f0b76 0x126c146829a8043) (w 0x169c1f780af0636 0x1b7431285810222 0x90c009402580be 0xa4c2fb40298492))) (q (q (w 0x420e86030d7e 0xba405f801512da 0x1d7c02f86dd048a 0x15ec3ff820107e6) (w 0xddc01485770b0e 0x620787390506 0x1fe4033845d0859 0xe1c00083d50026)) (q (w 0x1e5c01280290af6 0xddc14187ff00e2 0x6005840f0e72 0x7c01087f70fa6) (w 0x132010c00b0036 0x24f41d381a50072 0x960d5845d134a 0x26940e281f50099))))) (q (q (q (q (w 0xae0d2862308ba 0xb62d081e305bd 0x145c3fe805b0f7d 0x164c4ac87fb0186) (w 0xf32017c8030bfe 0x15f42b885ef0862 0x46c3df40318b26 0x42c1bd841d059e)) (q (w 0x2f430f861d05aa 0x11cc51f821c8067 0x16142b785710062 0x101c38581cb0066) (w 0x1fe405e805f0eca 0xba40bf802f049e 0x1a4c40185ff0ba6 0xbe20786b5080e))) (q (q (w 0x19c54e802b13b1 0x1dcc01681f9005e 0x303c40185ff00be 0x6c19e80210016) (w 0x27343fc402b8fa6 0x2c9402487fb043a 0xb60e58b770ae6 0xb412780470411)) (q (w 0xabc28f85f708de 0x2cb459186a90d7a 0x5fc00980bd04d2 0xddc3fb859305d2) (w 0x1ad4203870b0d26 0x4e1f9875f081e 0x1fec21583b90255 0x53c016c35708ba)))) (q (q (q (w 0x4c033807b153a 0x14dc36e8797088a 0x200c3fb85ff00be 0x6c005802b0fa6) (w 0xfe4062402b8042 0xd0415b817b0c5a 0x54229402f818e 0x5fc008802f0396)) (q (w 0x1dcc203869305d2 0xfa41f9875f0bee 0x17c3b2840f0e72 0xadc39e817a805f) (w 0x4cc1a0866b0ffa 0x19c03d8077153a 0x17dc1f480c7005e 0x200c14185ff0ffe))) (q (q (w 0x1ce43af87d303a2 0x17c20783f30eca 0x6c005802b005f 0x2afc371401b8042) (w 0x99c103824d016e 0xb92010c1f90616 0x1cc42d885b3010e 0x58424981db090a)) (q (w 0x200c2ff857f0ea2 0xa9415680090042 0xbdc17081f9042e 0xad41b482b10686) (w 0x17c3b987650e9e 0xfcc3af840f0d6a 0x219002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335137997462169985055),(5,46),(6,623992510003987377580067520538),(7,14698111110),(8,58830448975883),(9,581889852585589852252747849742),(11,9298167939325798613088),(12,886441239347352598669689995362),(13,12080890010),(14,1441290434324725808),(15,9335137974922182344751),(16,8855495607408036888623),(17,16107815104),(18,8892262994765554000014),(19,9335133493863080427691),(20,15975173127649660035103),(22,596758130965101332547884015635),(23,1135039612953280559),(26,14698537099),(29,4239536165119956175670735270895663),(30,1630431722599989290),(34,104576031436796394391969818),(37,563011533186801755),(39,1135039063265075407),(42,12684107824),(43,8043694750227223527580),(46,1139543212648251598),(47,413),(48,927838839681441834),(58,139104396075147),(63,111225750706041200413483065),(66,716157013214765191),(69,76170997614356407949992024),(71,106115020226714),(75,8634058125023820988551),(79,871585958248612607484216082529),(81,7600707155339020124207),(83,1062228724298561169818681213025),(84,1085484072321990798),(85,113813212414094),(87,139104060145844),(95,203425354801171),(100,954876934147416206),(103,9335137998013738508433),(107,66196326422718761686712367),(109,106114886008978),(110,139104395690157),(114,70730425570698803507068954),(123,87421443268750),(132,12953198688),(136,58830449360938),(142,1053936882281431087),(149,50032745373715),(153,9298244509317771944078),(156,129203287834763),(157,10671595675),(158,139104395591853),(161,6510313560),(164,10671579283),(165,11142342363015744405542),(166,10671579275),(168,14698143899),(169,14698111123),(178,128657021624367),(179,9298086833846011830353),(180,986372987970535466),(182,1053962723153567791),(184,12987588814962026578064),(189,8389361724),(191,157232243359758),(193,113810125045895),(231,76473450479729097831481391),(242,1085481322938622097),(243,139102986330258),(246,1139543212648005808),(247,846764151456030862),(251,1360113478899384334),(259,1080963428250681391),(264,1053936882281472047),(265,626470506330017338878720204847),(268,1053940179675463727),(279,1053945678844493871),(284,16980517037),(288,8855446040868395819055),(294,1360113478899417102),(316,9335137997463043325999),(318,138554573144106),(320,9335106449724656681007),(321,1917027),(331,9298240005718076555306),(341,4575274454475914690598),(342,12148170899),(344,12953559221),(349,16980091061),(353,12013887643),(367,12617859226),(371,11946770586),(372,2080555022),(373,16980123837),(377,12684976283),(378,10671579270),(379,12416622746),(380,129205569691802),(384,12617859219),(386,106114281848978),(387,139101174317210),(390,103366509412498),(395,139104597409985),(398,139101174382762),(402,12617941162),(403,139104060088490),(411,1139540462392582325),(412,14765744275),(413,11409768594),(415,139101174382746),(417,12148097178),(419,14698496147),(424,1085491220020060364),(427,1058466322848104590),(430,1441231049958326319),(432,7600761199081552486428),(438,1441220604597829661),(441,1080969468047753263),(443,432),(472,28724166703),(477,6510313497),(493,5756032738067560767504),(505,420),(507,10201342041),(511,416),(513,1008926173499719770),(515,428),(519,424),(553,7181221926),(555,3547423),(562,113813010628689),(584,6510313552),(606,12766061198457352970266),(622,7583957040),(625,1058466322848104595),(626,1558296054712582170),(627,43433863667738),(666,4362567736),(667,35737282273297),(668,62126769504303),(671,1288055334031802385),(675,65289853500016860775735430),(681,1139543212648104124),(686,193520556802128),(691,10201079856),(747,508942495175139342),(749,1657386792527921232),(751,1657386792527724592),(816,1080969473349263407),(820,222652312666118),(825,986399379740115086),(841,3514655),(858,3481903),(859,12766142253354638237722),(870,3416427),(881,113262650056719),(883,3547457),(887,132506923425997),(888,130307833077937),(910,3514715),(923,3449191),(924,3481959),(943,3449203),(949,35737886384145),(952,139104395854029),(992,1932094823784333338),(995,12987435652987310841948),(1014,508960089576054831),(1016,62126769537071),(1028,1135039063264829610),(1039,106394770266998495654314081),(1057,1139534415481356442),(1063,1058459725644046478),(1091,1441214007528063023),(1092,8855419025868775497821),(1098,1080943079768596527),(1106,1135030261601239129),(1110,139104396075210),(1118,3514721),(1126,196820165550118),(1129,113813010702478),(1132,113813010628743),(1135,9335137989217175961781),(1140,114363102093451),(1166,1135030266030686301),(1167,995415378242396298),(1178,12886147129),(1180,139104395993293),(1181,932356183339155594),(1182,1085495067438227601),(1189,114363101986951),(1192,132505379938511),(1193,15771852939),(1197,9335137998014946975950),(1217,139104396075178),(1220,1823983689688825871),(1238,3481963),(1240,139104060407989),(1248,1139543212648169648),(1260,79167991570447),(1262,120410617782426),(1270,13356005721448725102666),(1275,12765709902292852490266),(1277,139103993192653),(1279,936862535235256395),(1284,932332544376094859),(1291,196820165476422),(1318,1135039063264952522),(1331,932356183070220359),(1339,132506990485703),(1343,132506923524301),(1358,113260301246479),(1376,79169199677487),(1384,9298140877039728304144),(1421,87421510377614),(1430,1819489987075645487),(1445,120411087610010),(1449,16443138194),(1453,9298023808193931870364),(1454,98416425255046),(1467,1918673077040152985610),(1470,9335151511563211907253),(1474,1049453076279795854),(1480,1134990677303369817),(1522,12765628834750780792858),(1527,1139544862318485692),(1534,128657693171867),(1535,1058466322915647630),(1543,132504104632497),(1560,1008892088639234076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2dda015c62500fd 0x7e41dc814b0256 0x200c1a18a4d0662 0xd5c42787fb0056) (w 0x19c03b8a9d13b2 0x1fdc3f885d7110e 0x164c3e988010042 0x1d3c36e801b056a)) (q (w 0x2c20786b500be 0xa041638b7c8043 0x7e416f402b8386 0xc6158802b04fa) (w 0xe1c21889ff0221 0x233450b84dd0492 0xce033840f0e72 0x1fdc2eb8271153a))) (q (q (w 0x200414187ff0062 0x6c00580210fa6 0x103c35a824c8043 0xa744ec824c8063) (w 0xb7c17b81f906f6 0xd5c3fd40378562 0x1ff40338a9d0096 0xad401b801d0026)) (q (w 0x1b743e985930ba6 0x2c20786b500be 0x262201cc8030bfe 0x19c54e89d9005a) (w 0x23c3fb8013165a 0x200c2ff803904ce 0x1f4c010801b056a 0x29dc05440138016)))) (q (q (q (w 0x9342a98067153a 0x2fbc0fc82670c1a 0xaec4c185bb03da 0x2c20786b50026) (w 0x2dda009c0210036 0xba410081fb017e 0x103c35a803103ee 0x114a016c3f30ebe)) (q (w 0xee41c3859b0052 0x1fdc22e842b085a 0xdc0338a9d13b2 0x1ad41bb82b5005a) (w 0xa0c3e9840f135a 0x542bd40298ffe 0x2fc008866916ee 0x101c34982e902fe))) (q (q (w 0xfcc3af840f0e72 0x914155857a8023 0x9a45968011048e 0xa4133808f0fee) (w 0xa0c3ff802f0c4a 0x4c20787390fa6 0x6c15a800b0042 0x11745c285908023)) (q (w 0x5fc3cb8067127a 0x101c3fc86930a7e 0x45c00587d309ce 0x1e5a009c1c10022) (w 0x19c60787f9004a 0x45c273853f02fe 0x101c34980130022 0x422009c7d30016))))) (q (q (q (q (w 0x1fec52683b913ee 0x1fe43cb804f109e 0x14fc0bf80671006 0x101c27386930e3a) (w 0x2c0098011022e 0x5640483248027 0x1ff2009c0130fa5 0x13944fb84ff06a2)) (q (w 0x2ffc21587fb0772 0x1bbc22e817f00ce 0x1fe43cb86930e3a 0x1fdc27385370762) (w 0x45c00587d31006 0x293200dc0130022 0x213c3fe87fb097a 0x2a744ec801d009e))) (q (q (w 0x1fdc2eb827100ce 0x1b743e988031002 0x6c1d8805f0e3a 0x4c00881170016) (w 0x6e03380308027 0xe144a88a77085a 0xff448f84a104ce 0x18f431c81ed09de)) (q (w 0x1d445681f905e6 0x7600589830b76 0xbac2d281a500ad 0x54c1eb893a8043) (w 0xcdc057402592a6 0x11942ed402985d6 0x15fc01485a70b3a 0x200401280c90042)))) (q (q (q (w 0x864fd8011003a 0x1fdc29c807f0fe1 0x5fc3cb80670042 0x1fe4349874f0a7e) (w 0x45c273840700be 0x2c3e986250b26 0x44009801d1002 0x1bc421586e28027)) (q (w 0x79c06d832717fa 0x9e406a82c30566 0x9c4019402180ce 0x237c1c8800e804b) (w 0x10b421582bb07ca 0x117400088e90ee2 0xa0c3fb80251002 0x1fe429f87970ffe))) (q (q (w 0x45c0bf806709ce 0x2c1bb84570022 0xc92000c7d30026 0x3e175802b004e) (w 0x115c0bf80010042 0x45c00587d306ee 0x15ea000c0130022 0x9142ef83b914ce)) (q (w 0x9f42d489ed0492 0x1cdc02f874f1002 0xa0c1ff86cd07e6 0x8640180670ffe) (w 0x4010845d0031 0x5fc3cb87f900ce 0xa0c3e9853f09ce 0xddc1f984570e6e)))))) (q (q (q (q (q (w 0x2c0088013022e 0x4608080848003 0xb7c0f781f90035 0xacc0e1811c8027) (w 0x2200cc2190676 0x4e400580a31636 0x28c07b401b8002 0x2002010c0070326)) (q (w 0x282407d89350a72 0x20041388012804b 0xdcc18d80250012 0x1fdc01180010016) (w 0x8e00080230306 0x1572013c7ed0ff9 0x22f401388331112 0x11243cb4027880e))) (q (q (w 0x9c42b387fd0326 0x4ec3fb80271002 0x4005802302a2 0xffc366803c8047) (w 0xa61998360804f 0x2402c80510ce5 0x22016c0010676 0x1eba017c0010272)) (q (w 0x2294618836d0776 0x207c0c6891d0286 0x1b9c20388bd126a 0x7e4013403386ee) (w 0xb6016802f0676 0x15141c0849d0a8d 0x2704019833914fe 0x47418d8300806f)))) (q (q (q (w 0xcc3fb813d0a6a 0x2cc49a803702da 0x1c051818d016a 0x3fc0c487fd0042) (w 0x8c000800b005a 0x1e5c13787f68043 0x624033802d8062 0x7e400581010022)) (q (w 0xde00080050676 0x5ec0b340218042 0x10840e740398922 0x3fc0678189115a) (w 0x8c010802f0016 0x12c40e403d8002 0x1fea01fc817102a 0x174c3fe88030096))) (q (q (w 0x8401784e30b26 0x4a01ec03d0046 0x60c01e404180aa 0x62201ec0210002) (w 0x10e04681e5096a 0x2824023c05911a5 0x37416f811d0422 0x1fdc021835d0636)) (q (w 0x10e02180008093 0x1fdc00c8ac10081 0x1360058001006a 0x1e843c78ad10775) (w 0x3ec49a87f70ed6 0x1b9c0248043009a 0x8c005800106ee 0x4a026c021007a))))) (q (q (q (q (w 0x1fdc1ae831b1582 0x10c0268a090032 0x400583770dce 0x4e01e80230042) (w 0x2c01a8b5d0431 0xe401481668043 0xfc2ae80330326 0x22f400e891d002e)) (q (w 0x54409d85d3080e 0x164c00080230026 0x1fec02287fe8053 0x1c743fe87f90f7e) (w 0x45c0a8813b080e 0xa600080130052 0xce00082f50025 0x7448e855d002d))) (q (q (w 0x101c1f28431117a 0xe54055842f085a 0x4ec0a680330132 0xa4000801302a2) (w 0x66400d40138046 0xcfa00bc0130002 0x200ec02b0566 0xa5a011c0130332)) (q (w 0xc140c781f9013e 0x101c45e8001032a 0x8c0058013003a 0x664030401d802e) (w 0x9e418380db03f2 0x1ff2011c0010016 0x40c78029813e 0x6640098407117a)))) (q (q (q (w 0x65400b801d0046 0x28a00bc0130002 0x1c07f81890332 0x4c000800b002e) (w 0xdec10382b2802f 0x76175833f061a 0xc420380a70481 0x7e40c78011003a)) (q (w 0x4040c480670676 0x5c0ca800b000a 0xc5a00ec0130002 0x8e2dd833f16a6) (w 0x8c20388bd0051 0x440c78019003a 0x4c000800b032a 0xe00b80050006))) (q (q (w 0x22f409d805d02e1 0x6640018151080e 0x1ff2002c0010026 0x1448e81950f8e) (w 0x54420388bd0276 0x400981990006 0x1fec35b87f8800b 0x45c007827903ce)) (q (w 0x1f1a007c4070e3a 0x3c48e80e5032a 0x22f40cc80050ffe 0x45c009800b080e) (w 0xc0a881490276 0x22f40b840038002 0xab400f8005880e 0x664175833f01ae))))))) (q (q (q (q (q (w 0x461eb8346801f 0x164c045804b1721 0x174c3fe891d0806 0x6640078011000a) (w 0xbc17c818f01fe 0x60c00981950016 0x5a2002c0010006 0xcfc152830703f2)) (q (w 0x28240498046801f 0x5c2008c3070012 0x3c00882ad003e 0x40c7833f0332) (w 0x1ffc20388bd0006 0x12da007c0130016 0x27742a284251696 0x6240b28339068e))) (q (q (w 0xd4010818f0012 0x50a008c1830016 0x63c48e87fd07ee 0x60c002800f0022) (w 0xc0098001032a 0x3e17a8000800b 0xbac18e859d015d 0x101c3e084028023)) (q (w 0x7041598011123a 0x236421683b90076 0x4041ca8199032a 0x4c005800f0132) (w 0x52409d81170006 0x3e000800502a2 0x3c17a8099012d 0x4002814d02a2)))) (q (q (q (w 0x66c00d40038006 0x622002c0030002 0x2254020400f8146 0x66c00587f70426) (w 0x2d6a008c0010006 0xc942d080150b7e 0xb2009c34305ce 0x2c008801303f2)) (q (w 0x62403380030336 0xbc002800101fe 0x1600080030322 0x7e402c8843004d) (w 0xc00280090676 0xc0cd80008023 0x14d41ed87a68027 0x24d43fb80158ed6))) (q (q (w 0x440058013002f 0x4600180010322 0x1c07f819b001d 0x2c00180010022) (w 0x19842b387f6800f 0x1b9c0cd8049001f 0x943fb401186ee 0x2404980110266)) (q (w 0xc00380050016 0x1043fb40098002 0x1b9c0cd80490cc2 0x2c0c8801706ee) (w 0xc003819b000a 0x65c01b80090002 0x2002c0030002 0x160028003033a))))) (q (q (q (w 0x168a003c00105ea 0xf844d880af05e6 0x3c49c85bb12b6 0x140a8814d0016) (w 0x2600180130002 0x4c004813b002d 0x2600080050016 0x8e411784ff03cd)) (q (w 0x1e743cf831b17ca 0x1fdc3b585350f46 0x24d41d8871d001e 0x240a88149022e) (w 0x400280130016 0x24d400a800c8023 0x2c00480130022 0x1409d8151022e))) (q (q (w 0xc00081970002 0x160008003033a 0x260058013001d 0x400380991295) (w 0x14001800908b2 0x65c0008003033a 0x10006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h55 h60 h61 h80 h95 h107 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u51 := (R (R (R Z4044 u27 27) u91 91) u115 115)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4046 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,(R u98 Z1938 98),(R u60 (R u57 Z2968 57) 60)⟩,⟨Z323,Z1202,(R (R Z2115 u97 97) u121 121),Z3399⟩,⟨(R u107 Z556 107),(R Z1470 u61 61),Z2330,Z3665⟩,⟨(R Z749 u16 16),(R u98 Z1736 98),(R u51 Z2653 51),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z1988,(R u60 (R Z3094 u59 59) 60)⟩,⟨Z348,Z1231,(R u98 Z2160 98),Z3496⟩,⟨Z624,Z1503,Z2356,Z3745⟩,⟨(R u80 Z815 80),(R u34 Z1811 34),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3909⟩⟩,⟨⟨(R u1 Z205 1),Z1129,Z2027,(R Z3229 u128 128)⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R u60 Z2240 60),Z3560⟩,⟨Z651,Z1528,Z2377,Z3806⟩,⟨(R u82 Z907 82),Z1866,Z2787,Z3945⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1179 u95 95) u119 119),Z2053,Z3318⟩,⟨Z469,(R u60 Z1413 60),(R Z2297 u61 61),Z3616⟩,⟨Z690,(R u63 Z1568 63),(R Z2461 u16 16),Z3839⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),(R Z2884 u55 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4055,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1048 u17 17),(R u98 Z1950 98),(R u60 Z2978 60)⟩,⟨Z333,Z1212,(R u34 Z2125 34),Z3451⟩,⟨Z574,Z1478,Z2336,Z3684⟩,⟨(R (R Z776 u95 95) u111 111),(R u51 Z1752 51),(R u60 Z2664 60),Z3884⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,(R u18 Z1087 18),(R Z2006 u111 111),Z3197⟩,⟨Z356,(R u57 Z1242 57),(R u123 (R u107 Z2199 107) 123),Z3517⟩,⟨Z630,Z1509,Z2361,Z3759⟩,⟨(R u80 Z819 80),(R u98 Z1828 98),Z2755,Z3918⟩⟩,⟨⟨(R u1 Z212 1),Z1141,Z2031,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),(R u107 Z2250 107),Z3589⟩,⟨Z656,Z1533,(R u63 Z2390 63),Z3816⟩,⟨(R u51 Z924 51),(R Z1874 u33 33),Z2799,Z3952⟩⟩,⟨⟨Z302,Z1184,Z2059,Z3325⟩,⟨Z489,Z1437,(R Z2302 u61 61),Z3620⟩,⟨(R Z694 u16 16),Z1606,(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨(R u82 Z1000 82),Z1905,(R (R Z2906 u119 119) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,Z1962,(R (R (R Z3013 u114 114) u121 121) u124 124)⟩,⟨Z340,Z1216,(R u34 Z2134 34),Z3464⟩,⟨(R u80 Z608 80),(R Z1494 u95 95),Z2341,Z3703⟩,⟨(R u80 Z807 80),Z1779,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3896⟩⟩,⟨⟨⟨Z176,Z4136,Z176,Z176⟩,(R u18 Z1095 18),Z2011,(R Z3201 u61 61)⟩,⟨(R Z377 u16 16),Z1267,(R u123 (R u107 Z2210 107) 123),Z3536⟩,⟨Z634,Z1515,Z2365,Z3763⟩,⟨(R u80 Z823 80),(R u98 Z1838 98),Z2767,Z3928⟩⟩,⟨⟨(R u65 Z232 65),(R Z1154 u55 55),Z2041,(R u63 Z3268 63)⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R u107 Z2258 107),Z3596⟩,⟨Z660,Z1541,(R u63 Z2402 63),Z3827⟩,⟨(R (R Z964 u81 81) u91 91),Z1881,(R Z2805 u114 114),Z3963⟩⟩,⟨⟨Z308,Z1191,(R u57 Z2070 57),Z3333⟩,⟨Z513,(R (R Z1444 u91 91) u124 124),Z2320,Z3637⟩,⟨(R u80 Z710 80),(R Z1631 u16 16),(R u51 Z2604 51),Z3868⟩,⟨(R u82 Z1010 82),(R u34 Z1912 34),(R u57 Z2922 57),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1070 u81 81),(R Z1982 u55 55),(R u60 Z3087 60)⟩,⟨Z344,Z1225,(R u98 Z2151 98),Z3489⟩,⟨Z619,(R (R Z1499 u95 95) u125 125),Z2345,Z3735⟩,⟨(R u80 Z811 80),Z1799,(R (R Z2724 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4161,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z2020,(R (R Z3225 u125 125) u128 128)⟩,⟨Z402,(R u18 Z1299 18),Z2223,Z3543⟩,⟨Z646,Z1521,Z2370,Z3789⟩,⟨(R u80 Z827 80),Z1852,(R Z2779 u50 50),Z3939⟩⟩,⟨⟨(R u65 Z239 65),Z1161,Z2045,(R u63 Z3272 63)⟩,⟨(R u65 Z452 65),(R u60 Z1407 60),Z2276,Z3610⟩,⟨Z666,Z1552,Z2456,Z3831⟩,⟨(R u18 Z971 18),Z1893,Z2878,Z3969⟩⟩,⟨⟨Z315,Z1198,(R u107 Z2091 107),Z3341⟩,⟨(R u107 Z542 107),Z1453,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨(R Z745 u16 16),(R u80 Z1649 80),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3876⟩,⟨Z1023,(R u34 Z1922 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4038 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4049 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u98 Z1942 98),(R u60 (R u57 Z2969 57) 60)⟩,⟨Z329,Z1203,Z2117,Z3424⟩,⟨(R Z559 u91 91),(R Z1471 u61 61),Z2331,Z3670⟩,⟨(R u80 Z751 80),(R u98 Z1739 98),(R u51 Z2654 51),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4109,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z1991,(R u60 (R Z3096 u59 59) 60)⟩,⟨Z349,Z1234,(R u98 Z2163 98),Z3498⟩,⟨Z625,Z1504,Z2357,Z3752⟩,⟨(R u80 Z816 80),Z1824,(R (R Z2750 u119 119) u125 125),Z3913⟩⟩,⟨⟨(R u1 Z206 1),Z1130,Z2028,(R u63 Z3235 63)⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2241,Z3561⟩,⟨Z652,Z1529,Z2380,Z3808⟩,⟨(R u82 Z910 82),Z1867,Z2788,Z3946⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1180 u95 95) u119 119),Z2054,Z3319⟩,⟨Z471,(R u60 Z1414 60),(R Z2299 u61 61),Z3617⟩,⟨Z691,(R u63 Z1569 63),(R u80 Z2474 80),Z3854⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),Z2897,Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z1051,Z1955,(R u60 Z2981 60)⟩,⟨Z334,Z1213,(R u34 Z2126 34),Z3456⟩,⟨Z575,Z1479,Z2337,Z3686⟩,⟨(R u80 Z804 80),(R u51 Z1765 51),(R u60 Z2665 60),Z3885⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R Z3198 u61 61)⟩,⟨Z357,(R u57 Z1245 57),(R u123 (R u107 Z2204 107) 123),Z3521⟩,⟨Z631,Z1510,Z2362,Z3760⟩,⟨(R u80 Z820 80),(R u98 Z1829 98),Z2757,Z3919⟩⟩,⟨⟨(R u1 Z213 1),(R Z1151 u55 55),Z2034,(R u63 (R u60 Z3265 60) 63)⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R u107 Z2253 107),Z3591⟩,⟨Z657,Z1535,(R u63 Z2392 63),Z3817⟩,⟨(R u51 Z936 51),(R Z1875 u33 33),(R Z2800 u114 114),Z3956⟩⟩,⟨⟨Z304,Z1186,Z2060,Z3327⟩,⟨(R Z507 u66 66),(R Z1441 u91 91),Z2307,Z3632⟩,⟨(R Z695 u16 16),Z1617,(R u57 (R u51 Z2499 51) 57),Z3861⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4067,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z1965,(R (R (R Z3015 u114 114) u121 121) u124 124)⟩,⟨Z341,Z1217,Z2140,Z3465⟩,⟨(R u80 Z610 80),(R (R Z1495 u95 95) u125 125),Z2342,Z3706⟩,⟨(R u80 Z808 80),(R u107 Z1781 107),Z2700,Z3897⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,(R u82 Z1103 82),Z2013,Z3220⟩,⟨(R u80 Z387 80),(R (R (R Z1285 u81 81) u91 91) u121 121),(R u123 (R u107 Z2212 107) 123),Z3538⟩,⟨Z639,Z1516,Z2367,Z3764⟩,⟨(R u80 Z824 80),(R u98 Z1839 98),Z2768,Z3930⟩⟩,⟨⟨(R u65 Z233 65),(R Z1155 u55 55),Z2042,(R u63 (R u60 Z3269 60) 63)⟩,⟨(R u65 Z447 65),Z1337,Z2262,Z3601⟩,⟨Z663,Z1542,(R Z2404 u43 43),Z3828⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z1886,Z2859,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨Z309,Z1192,(R u57 Z2074 57),Z3335⟩,⟨Z517,(R (R Z1445 u91 91) u124 124),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨(R u80 Z713 80),(R Z1632 u16 16),(R u51 Z2610 51),Z3873⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R u57 Z2932 57),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),(R Z1983 u55 55),(R u60 Z3091 60)⟩,⟨Z345,Z1226,(R u98 Z2152 98),Z3491⟩,⟨Z620,Z1500,Z2348,Z3738⟩,⟨(R u80 Z812 80),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4164,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),Z2021,(R (R Z3226 u125 125) u128 128)⟩,⟨Z406,(R u18 Z1302 18),(R u60 Z2235 60),Z3546⟩,⟨Z647,Z1525,Z2371,Z3801⟩,⟨(R u80 Z829 80),Z1854,Z2781,Z3940⟩⟩,⟨⟨Z249,Z1167,Z2046,(R u63 Z3273 63)⟩,⟨Z455,(R u60 Z1410 60),Z2281,Z3613⟩,⟨Z669,(R u63 Z1557 63),(R Z2458 u16 16),Z3833⟩,⟨(R u18 Z972 18),Z1894,(R Z2880 u55 55),Z3971⟩⟩,⟨⟨Z317,Z1199,(R u107 Z2094 107),Z3384⟩,⟨(R u107 Z545 107),Z1455,(R Z2327 u125 125),Z3654⟩,⟨(R Z746 u16 16),(R (R Z1654 u95 95) u128 128),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3877⟩,⟨Z1027,(R u98 Z1932 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4040 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u17 17),(R u98 Z1943 98),(R u57 Z2971 57)⟩,⟨Z331,Z1205,(R u34 Z2119 34),Z3439⟩,⟨Z565,(R Z1472 u61 61),Z2332,Z3680⟩,⟨(R u80 Z752 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 (R u51 Z2655 51) 60),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4110,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1082 18),Z1997,Z3177⟩,⟨Z352,Z1235,Z2166,Z3500⟩,⟨Z627,Z1506,Z2358,Z3756⟩,⟨(R u80 Z817 80),(R u98 Z1826 98),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3914⟩⟩,⟨⟨(R u1 Z207 1),Z1132,Z2029,(R u63 Z3236 63)⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),(R u60 Z2242 60),Z3564⟩,⟨Z653,Z1530,Z2381,Z3810⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z2793,Z3949⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1181 u95 95) u119 119),Z2056,Z3321⟩,⟨Z472,(R Z1415 u27 27),(R Z2300 u61 61),Z3618⟩,⟨(R Z692 u16 16),(R u63 Z1573 63),(R u80 Z2476 80),Z3858⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z2898,(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,Z1958,Z3010⟩,⟨Z335,Z1214,(R u34 Z2128 34),Z3458⟩,⟨(R Z591 u16 16),Z1481,Z2338,Z3688⟩,⟨(R u80 Z805 80),(R (R Z1768 u33 33) u43 43),Z2692,Z3886⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R Z3199 u61 61)⟩,⟨(R Z374 u16 16),(R u57 Z1254 57),(R u107 Z2205 107),Z3524⟩,⟨Z632,Z1513,Z2363,Z3761⟩,⟨(R u80 Z821 80),(R u98 Z1836 98),Z2761,(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1152 u55 55),Z2039,(R u63 Z3266 63)⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R u107 Z2254 107),Z3594⟩,⟨Z658,Z1536,(R u63 Z2396 63),Z3823⟩,⟨(R (R Z938 u17 17) u27 27),(R Z1877 u33 33),(R Z2802 u114 114),Z3957⟩⟩,⟨⟨Z305,Z1187,Z2063,Z3328⟩,⟨(R Z510 u66 66),(R (R Z1442 u91 91) u124 124),Z2309,Z3633⟩,⟨(R u80 Z700 80),(R Z1629 u16 16),(R u51 Z2597 51),Z3864⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z1971,(R u60 Z3085 60)⟩,⟨Z342,Z1218,(R u98 Z2145 98),Z3467⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),Z2343,Z3708⟩,⟨(R u80 Z809 80),(R u107 Z1790 107),(R (R Z2721 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4140,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1107 82),Z2016,Z3223⟩,⟨(R u80 Z388 80),Z1288,(R u123 (R u107 Z2216 107) 123),Z3540⟩,⟨Z643,Z1519,Z2368,Z3784⟩,⟨(R u80 Z825 80),(R u98 Z1841 98),(R Z2776 u50 50),Z3935⟩⟩,⟨⟨(R u65 Z237 65),Z1156,Z2043,(R u63 (R u60 Z3270 60) 63)⟩,⟨(R u65 Z449 65),Z1394,Z2267,Z3602⟩,⟨Z664,Z1547,Z2435,Z3829⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z1887,Z2872,Z3965⟩⟩,⟨⟨Z310,Z1196,(R u57 Z2083 57),Z3337⟩,⟨(R (R Z536 u27 27) u43 43),Z1447,(R Z2324 u111 111),Z3641⟩,⟨Z722,(R u80 Z1644 80),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3874⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4034 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1074 u81 81),(R Z1984 u55 55),(R u60 (R Z3092 u59 59) 60)⟩,⟨Z346,Z1228,(R u98 Z2154 98),Z3493⟩,⟨Z621,Z1501,Z2349,Z3739⟩,⟨(R u80 Z813 80),(R u34 Z1802 34),Z2736,Z3906⟩⟩,⟨⟨Z194,(R u82 Z1120 82),Z2025,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2236,Z3553⟩,⟨Z648,Z1526,Z2374,Z3803⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1855,Z2782,Z3943⟩⟩,⟨⟨Z261,(R Z1176 u95 95),Z2047,(R u63 Z3274 63)⟩,⟨Z459,Z1411,Z2285,Z3614⟩,⟨Z671,(R u63 Z1562 63),(R Z2459 u16 16),Z3835⟩,⟨(R u18 Z974 18),Z1898,(R Z2881 u55 55),Z3972⟩⟩,⟨⟨Z318,Z1200,Z2097,Z3385⟩,⟨(R u107 Z547 107),Z1464,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R Z747 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3878⟩,⟨Z1032,(R u98 Z1936 98),Z2965,(R (R Z4041 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u17 17),(R u98 Z1948 98),(R u60 Z2977 60)⟩,⟨Z332,Z1210,(R u34 Z2122 34),Z3445⟩,⟨Z568,(R Z1473 u61 61),Z2333,Z3682⟩,⟨(R u80 Z755 80),Z1746,(R u60 (R u51 Z2656 51) 60),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z3196⟩,⟨Z353,Z1241,(R u107 Z2198 107),Z3505⟩,⟨Z628,Z1508,Z2359,Z3758⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),Z2753,Z3917⟩⟩,⟨⟨(R u1 Z211 1),Z1135,Z2030,(R u63 Z3246 63)⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R u60 Z2243 60),Z3582⟩,⟨Z654,Z1532,(R u63 Z2385 63),Z3813⟩,⟨Z917,Z1872,Z2794,Z3951⟩⟩,⟨⟨Z300,Z1182,Z2057,Z3323⟩,⟨Z488,Z1432,(R Z2301 u61 61),Z3619⟩,⟨(R Z693 u16 16),(R Z1574 u27 27),(R u80 Z2479 80),Z3859⟩,⟨(R u82 Z998 82),(R Z1904 u97 97),Z2901,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z1959,(R (R (R Z3012 u114 114) u121 121) u124 124)⟩,⟨Z336,Z1215,(R u34 Z2132 34),Z3462⟩,⟨(R u80 Z597 80),Z1490,Z2339,Z3692⟩,⟨(R u80 Z806 80),(R u107 Z1777 107),(R (R (R Z2695 u114 114) u115 115) u124 124),Z3895⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61)⟩,⟨(R Z375 u16 16),(R (R Z1256 u17 17) u27 27),(R u123 (R u107 Z2206 107) 123),Z3525⟩,⟨Z633,Z1514,Z2364,Z3762⟩,⟨(R u80 Z822 80),(R u98 Z1837 98),Z2762,Z3925⟩⟩,⟨⟨(R u65 Z231 65),(R Z1153 u55 55),Z2040,(R u63 Z3267 63)⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R u107 Z2256 107),Z3595⟩,⟨Z659,Z1539,(R u63 Z2398 63),Z3826⟩,⟨Z949,Z1880,(R Z2804 u114 114),Z3960⟩⟩,⟨⟨Z307,Z1190,Z2064,Z3331⟩,⟨Z512,(R (R Z1443 u91 91) u124 124),Z2311,Z3635⟩,⟨(R u80 Z701 80),(R Z1630 u16 16),(R u51 Z2598 51),Z3866⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,(R Z1979 u55 55),(R u60 Z3086 60)⟩,⟨Z343,Z1223,(R u98 Z2148 98),Z3488⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2344,Z3733⟩,⟨(R u80 Z810 80),(R (R Z1795 u97 97) u115 115),(R (R Z2722 u55 55) u61 61),(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4158,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2019,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 Z399 80),(R u18 Z1293 18),(R (R u107 Z2218 107) u111 111),Z3542⟩,⟨Z645,Z1520,Z2369,Z3787⟩,⟨(R u80 Z826 80),Z1850,(R Z2778 u50 50),Z3936⟩⟩,⟨⟨(R u65 Z238 65),Z1158,Z2044,(R u63 (R u60 Z3271 60) 63)⟩,⟨(R u65 Z450 65),Z1406,(R Z2275 u124 124),Z3603⟩,⟨Z665,Z1551,Z2436,Z3830⟩,⟨Z970,Z1892,Z2875,Z3966⟩⟩,⟨⟨Z314,Z1197,(R (R Z2086 u33 33) u43 43),Z3339⟩,⟨Z539,Z1452,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z724,(R u80 Z1646 80),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3875⟩,⟨Z1021,(R u34 Z1918 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4035 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1075 u81 81),Z1985,(R u60 (R Z3093 u59 59) 60)⟩,⟨Z347,Z1229,(R u98 Z2157 98),Z3495⟩,⟨Z622,Z1502,Z2354,Z3741⟩,⟨(R u80 Z814 80),(R u34 Z1810 34),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3908⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1121 82),Z2026,(R Z3228 u125 125)⟩,⟨(R u1 Z420 1),Z1311,(R u60 Z2239 60),Z3559⟩,⟨Z650,Z1527,Z2375,Z3805⟩,⟨(R u82 Z906 82),Z1860,Z2783,(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z262,(R (R Z1177 u95 95) u119 119),Z2051,Z3317⟩,⟨Z460,(R u60 Z1412 60),Z2294,Z3615⟩,⟨Z681,(R u63 Z1563 63),(R Z2460 u16 16),Z3837⟩,⟨(R u18 Z981 18),(R Z1899 u97 97),(R Z2883 u55 55),Z3976⟩⟩,⟨⟨Z320,Z1201,(R u107 Z2103 107),Z3395⟩,⟨(R u107 Z551 107),(R Z1469 u61 61),Z2329,Z3663⟩,⟨(R Z748 u16 16),(R u98 Z1735 98),(R u60 (R u51 Z2652 51) 60),Z3879⟩,⟨Z1038,(R u98 Z1937 98),(R u60 (R u57 Z2966 57) 60),(R (R Z4045 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
