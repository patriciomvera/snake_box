import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2386894 : Store4 := (node (node (node (node (node (lf 155655) (lf 129207314784459) (lf 66528440295481) (lf 155655)) (node (lf 954862087519248530) (lf 118211795902611) (lf 85771570872336) (lf 954862087519248530)) (node (lf 7046832169) (lf 121510733389981) (lf 2031736) (lf 7046832169)) (node (lf 12013854871) (lf 58830516477995) (lf 12013854871) (lf 12013854871))) (node (node (lf 9740205152083120300038) (lf 15906611405) (lf 8255266907) (lf 9740205152083120300038)) (node (lf 1269787) (lf 6241820693) (lf 1245208) (lf 1269787)) (node (lf 15704875146) (lf 1843297) (lf 15704875146) (lf 15704875146)) (node (lf 1548349) (lf 131957302051020) (lf 1548349) (lf 1548349))) (node (node (lf 86321394720907) (lf 62128917192783) (lf 1056865) (lf 86321394720907)) (node (lf 1318945) (lf 14430027926) (lf 1687630) (lf 1318945)) (node (lf 401453) (lf 1892455) (lf 401453) (lf 401453)) (node (lf 56630151028807) (lf 4722875450107657584688) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 2951695242168969052172) (lf 123709085556881) (lf 3342661) (lf 2951695242168969052172)) (node (lf 88521156264080) (lf 4501428942383386017818) (lf 131956428636256) (lf 88521156264080)) (node (lf 16308936883) (lf 62129453998121) (lf 16308936883) (lf 16308936883)) (node (lf 7047159881) (lf 133605831098546) (lf 7047159881) (lf 7047159881)))) (node (node (node (lf 1204363) (lf 129206509461643) (lf 4722911483303528562776) (lf 1204363)) (node (lf 10268893319) (lf 120410953375891) (lf 123154966773776) (lf 10268893319)) (node (lf 15637749927) (lf 995415378645057692) (lf 15637749927) (lf 15637749927)) (node (lf 3825639449) (lf 130307900137643) (lf 3825639449) (lf 3825639449))) (node (node (lf 1138699) (lf 4058707078566841466894) (lf 1056887) (lf 1138699)) (node (lf 745499) (lf 16443482325) (lf 123155772080156) (lf 745499)) (node (lf 11879686315) (lf 123709890896033) (lf 11879686315) (lf 11879686315)) (node (lf 12685050028) (lf 7584211047) (lf 12685050028) (lf 12685050028))) (node (node (lf 918820095555379338) (lf 62128917192777) (lf 3350935) (lf 918820095555379338)) (node (lf 6509830169) (lf 66526963769431) (lf 131955757547606) (lf 6509830169)) (node (lf 925745) (lf 65427854647335) (lf 925745) (lf 925745)) (node (lf 113812943986823) (lf 132506990543024) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 114910844690577) (lf 132505178546321) (lf 3211609) (lf 114910844690577)) (node (lf 1482921) (lf 990912328639266970) (lf 131956831289446) (lf 1482921)) (node (lf 4094107701) (lf 132506789404873) (lf 4094107701) (lf 4094107701)) (node (lf 15638077641) (lf 136905641320629) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 11208302727) (lf 1053962173263995018) (lf 16712106216) (lf 11208302727)) (node (lf 963853893275631750) (lf 1089988771796639890) (lf 136349106503696) (lf 963853893275631750)) (node (lf 12416524425) (lf 6510338127) (lf 12416524425) (lf 12416524425)) (node (lf 16711622837) (lf 1062978719843958954) (lf 16711622837) (lf 16711622837))) (node (node (lf 13624254603) (lf 114363102478534) (lf 1007711) (lf 13624254603)) (node (lf 119857237680274) (lf 4353854988144777773126) (lf 136349911810076) (lf 119857237680274)) (node (lf 15906349229) (lf 123709823778976) (lf 15906349229) (lf 15906349229)) (node (lf 70372771102752) (lf 7449960527) (lf 70372771102752) (lf 70372771102752))) (node (node (lf 5301739535) (lf 114912858316945) (lf 3309861) (lf 5301739535)) (node (lf 2214830097) (lf 66526963769417) (lf 123159932829786) (lf 2214830097)) (node (lf 7583703057) (lf 128108608413863) (lf 7583703057) (lf 7583703057)) (node (lf 127007486173319) (lf 134706483716307) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1204243) (lf 8855446076609772716176) (lf 3342691) (lf 1204243)) (node (lf 6912548903) (lf 1810525) (lf 131957099724906) (lf 6912548903)) (node (lf 16443154611) (lf 136905372803273) (lf 16443154611) (lf 16443154611)) (node (lf 50033081294923) (lf 8121147507) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 13355835527) (lf 14832738507) (lf 16712007864) (lf 13355835527)) (node (lf 101715631349911) (lf 5973385299) (lf 123155503644696) (lf 101715631349911)) (node (lf 876587) (lf 778331) (lf 876587) (lf 876587)) (node (lf 8254890027) (lf 132507057873101) (lf 8254890027) (lf 8254890027))) (node (node (lf 11476885643) (lf 113813011087502) (lf 8658034785) (lf 11476885643)) (node (lf 8117288054694580748428) (lf 4353854987594686316566) (lf 126457662455886) (lf 8117288054694580748428)) (node (lf 60476361097230) (lf 133606435250403) (lf 60476361097230) (lf 60476361097230)) (node (lf 1745097) (lf 909391) (lf 1745097) (lf 1745097))) (node (node (lf 113809185431691) (lf 132506252353743) (lf 3350935) (lf 113809185431691)) (node (lf 88521223381137) (lf 1794139) (lf 136354072559706) (lf 88521223381137)) (node (lf 131953275011216) (lf 127558852591782) (lf 131953275011216) (lf 131953275011216)) (node (lf 1035945575462789254) (lf 134156727894226) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 14161207443) (lf 50033618214931) (lf 3342711) (lf 14161207443)) (node (lf 15503532199) (lf 123709890978005) (lf 136355548954736) (lf 15503532199)) (node (lf 1515687) (lf 1117020816129196200) (lf 1515687) (lf 1515687)) (node (lf 12175328519691929477130) (lf 7986896983) (lf 12175328519691929477130) (lf 12175328519691929477130))))) (node (node (node (node (lf 141838208024582) (lf 120410282221707) (lf 66528440164409) (lf 141838208024582)) (node (lf 1237015) (lf 133605361361107) (lf 113259361976336) (lf 1237015)) (node (lf 7046897705) (lf 123709890928797) (lf 7046897705) (lf 7046897705)) (node (lf 1368215) (lf 4501501009324950700074) (lf 1368215) (lf 1368215))) (node (node (lf 110511187435657) (lf 1695823) (lf 1007723) (lf 110511187435657)) (node (lf 237595) (lf 14832804051) (lf 113260167282716) (lf 237595)) (node (lf 1417261) (lf 4722803383716721393696) (lf 1417261) (lf 1417261)) (node (lf 499765) (lf 130307833036972) (lf 499765) (lf 499765))) (node (node (lf 95117487743115) (lf 53331750412305) (lf 3162371) (lf 95117487743115)) (node (lf 270365) (lf 118211594469526) (lf 119861129461846) (lf 270365)) (node (lf 401449) (lf 65427989127239) (lf 401449) (lf 401449)) (node (lf 56630687948871) (lf 132507057856721) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 88520417992841) (lf 132505178579089) (lf 3162443) (lf 88520417992841)) (node (lf 123156108083344) (lf 121510733439179) (lf 136354475212896) (lf 123156108083344)) (node (lf 16308920467) (lf 13282160193960348811304) (lf 16308920467) (lf 16308920467)) (node (lf 14027399367) (lf 2007157) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 9799024774) (lf 129207314768011) (lf 4722911483303528431672) (lf 9799024774)) (node (lf 14429659287) (lf 133605092909203) (lf 126453501706256) (lf 14429659287)) (node (lf 12416589993) (lf 1008927826794610844) (lf 12416589993) (lf 12416589993)) (node (lf 8120639541) (lf 129758144512202) (lf 8120639541) (lf 8120639541))) (node (node (lf 9597722763) (lf 4058707078016750108686) (lf 1056879) (lf 9597722763)) (node (lf 120407060603027) (lf 16443416725) (lf 126454307012636) (lf 120407060603027)) (node (lf 15906218155) (lf 15101296848) (lf 15906218155) (lf 15906218155)) (node (lf 12685050012) (lf 7584211023) (lf 12685050012) (lf 12685050012))) (node (node (lf 1171471) (lf 62128917192721) (lf 3293449) (lf 1171471)) (node (lf 270353) (lf 53332287348761) (lf 133055269191766) (lf 270353)) (node (lf 7583703057) (lf 4353927054535982596166) (lf 7583703057) (lf 7583703057)) (node (lf 127008023060679) (lf 132506722107568) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 7674566190327676371080) (lf 132506252353681) (lf 3293529) (lf 7674566190327676371080)) (node (lf 1482925) (lf 120960977617050) (lf 133056342933606) (lf 1482925)) (node (lf 7852204085) (lf 132506789404841) (lf 7852204085) (lf 7852204085)) (node (lf 15638012041) (lf 136905641074869) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13355786375) (lf 6241755211) (lf 136905574121656) (lf 13355786375)) (node (lf 1253401) (lf 1089990970819895442) (lf 1179664) (lf 1253401)) (node (lf 15637881001) (lf 794719) (lf 15637881001) (lf 15637881001)) (node (lf 16711622825) (lf 129207784521898) (lf 16711622825) (lf 16711622825))) (node (node (lf 10403045515) (lf 936862535504150670) (lf 974959) (lf 10403045515)) (node (lf 119857237680266) (lf 3468384250458863616022) (lf 1277980) (lf 119857237680266)) (node (lf 8707709976289488486540) (lf 1859683) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 70372502667296) (lf 909419) (lf 70372502667296) (lf 70372502667296))) (node (node (lf 122891) (lf 123709085573321) (lf 3326245) (lf 122891)) (node (lf 6509830173) (lf 66526963769369) (lf 126458467762266) (lf 6509830173)) (node (lf 132503030833297) (lf 127008828350631) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008023044231) (lf 134706483716275) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5570207763) (lf 1728595) (lf 3211625) (lf 5570207763)) (node (lf 6912532487) (lf 53332555817045) (lf 136355146301546) (lf 6912532487)) (node (lf 16443187381) (lf 136905372803241) (lf 16443187381) (lf 16443187381)) (node (lf 58829979639883) (lf 8121147495) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11208417415) (lf 15906480331) (lf 8255332459) (lf 11208417415)) (node (lf 101715631349897) (lf 6241820755) (lf 126454038577176) (lf 101715631349897)) (node (lf 129204227498123) (lf 6376054863) (lf 129204227498123) (lf 129204227498123)) (node (lf 67074236235802) (lf 132507057873069) (lf 67074236235802) (lf 67074236235802))) (node (node (lf 13624369291) (lf 1712209) (lf 1056889) (lf 13624369291)) (node (lf 8117414157133615939732) (lf 118211661586583) (lf 128656685744206) (lf 8117414157133615939732)) (node (lf 60476361064462) (lf 15705358563) (lf 60476361064462) (lf 60476361064462)) (node (lf 1745101) (lf 1974385) (lf 1745101) (lf 1745101))) (node (node (lf 113809185431687) (lf 123709085573265) (lf 3178821) (lf 113809185431687)) (node (lf 123705863938201) (lf 4501428942933745877066) (lf 1785946) (lf 123705863938201)) (node (lf 131953274978448) (lf 127008761233574) (lf 131953274978448) (lf 131953274978448)) (node (lf 1646665) (lf 134156727894194) (lf 1646665) (lf 1646665))) (node (node (lf 12013756563) (lf 12470512453668838203410) (lf 3187075) (lf 12013756563)) (node (lf 15503515783) (lf 123709890977997) (lf 1966192) (lf 15503515783)) (node (lf 1515671) (lf 1117024664621220008) (lf 1515671) (lf 1515671)) (node (lf 120410416455883) (lf 7986798679) (lf 120410416455883) (lf 120410416455883))))) (node (node (node (node (lf 1138823) (lf 129207314800843) (lf 66528306077785) (lf 1138823)) (node (lf 5838675991) (lf 133604958691475) (lf 117657408552976) (lf 5838675991)) (node (lf 11879653543) (lf 123709890863261) (lf 11879653543) (lf 11879653543)) (node (lf 101167016493206) (lf 4501501008774590709802) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 756688309946753158) (lf 4058707078566841499718) (lf 1007707) (lf 756688309946753158)) (node (lf 6107144219) (lf 16443416787) (lf 117658213859356) (lf 6107144219)) (node (lf 4094042157) (lf 4722803383716721328160) (lf 4094042157) (lf 4094042157)) (node (lf 499757) (lf 131957301805228) (lf 499757) (lf 499757))) (node (node (lf 112709673787531) (lf 62127843434513) (lf 3293443) (lf 112709673787531)) (node (lf 2214797329) (lf 53332287348821) (lf 123159664394326) (lf 2214797329)) (node (lf 7583703081) (lf 65427989127207) (lf 7583703081) (lf 7583703081)) (node (lf 118211393167559) (lf 132506990739664) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 97317584773263) (lf 132506252353737) (lf 3162451) (lf 97317584773263)) (node (lf 160532187676712) (lf 121510733439131) (lf 1835104) (lf 160532187676712)) (node (lf 133052988022930) (lf 13282196222757367775272) (lf 133052988022930) (lf 133052988022930)) (node (lf 15638012103) (lf 1675403390463148084) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 2617368583) (lf 981897982156300426) (lf 4722911483302723125304) (lf 2617368583)) (node (lf 14429642899) (lf 133605361344659) (lf 128652524994576) (lf 14429642899)) (node (lf 11879653513) (lf 6510338139) (lf 11879653513) (lf 11879653513)) (node (lf 8120639529) (lf 129758144512170) (lf 8120639529) (lf 8120639529))) (node (node (lf 10403029131) (lf 114912858300615) (lf 1007735) (lf 10403029131)) (node (lf 120407060603019) (lf 65426915254355) (lf 128653330300956) (lf 120407060603019)) (node (lf 12685025453) (lf 15101296800) (lf 12685025453) (lf 12685025453)) (node (lf 12684984476) (lf 925807) (lf 12684984476) (lf 12684984476))) (node (node (lf 139279) (lf 123709085573325) (lf 3178789) (lf 139279)) (node (lf 6509830161) (lf 48934106505241) (lf 136353804124246) (lf 6509830161)) (node (lf 7583703085) (lf 4353927054535982366758) (lf 7583703085) (lf 7583703085)) (node (lf 127008023109831) (lf 1990771) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 7674638247921714299016) (lf 8265082710607389065360) (lf 3318163) (lf 7674638247921714299016)) (node (lf 12081004712) (lf 120960977551514) (lf 136354877866086) (lf 12081004712)) (node (lf 7852236853) (lf 136904835915977) (lf 7852236853) (lf 7852236853)) (node (lf 1044949476249747592) (lf 134706416484532) (lf 1044949476249747592) (lf 1044949476249747592)))) (node (node (node (lf 10134610055) (lf 6241787981) (lf 16712106168) (lf 10134610055)) (node (lf 2066179465188917542920) (lf 1089990970954113170) (lf 85772107743256) (lf 2066179465188917542920)) (node (lf 15637749897) (lf 6376087639) (lf 15637749897) (lf 15637749897)) (node (lf 16711622809) (lf 1941613) (lf 16711622809) (lf 16711622809))) (node (node (lf 11476787339) (lf 114363102478478) (lf 576527830432464990) (lf 11476787339)) (node (lf 119857170497674) (lf 4353854988144777773078) (lf 119860592590926) (lf 119857170497674)) (node (lf 7449485355) (lf 63229100089443) (lf 7449485355) (lf 7449485355)) (node (lf 178126521466952) (lf 7449927759) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 122887) (lf 132505178595529) (lf 3211559) (lf 122887)) (node (lf 6509830169) (lf 103972048106303450790821912) (lf 128657491050586) (lf 6509830169)) (node (lf 132503030800529) (lf 127558852821190) (lf 132503030800529) (lf 132503030800529)) (node (lf 963883583378350214) (lf 134706483585203) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 10403111059) (lf 50033483997203) (lf 3342697) (lf 10403111059)) (node (lf 1324114368224616454) (lf 53332555817037) (lf 1917034) (lf 1324114368224616454)) (node (lf 1515699) (lf 136904835670185) (lf 1515699) (lf 1515699)) (node (lf 50033081278475) (lf 8121147479) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 13355901063) (lf 14832771277) (lf 8255332443) (lf 13355901063)) (node (lf 828746454143238280) (lf 6241853525) (lf 128653061865496) (lf 828746454143238280)) (node (lf 11544125578) (lf 778327) (lf 11544125578) (lf 11544125578)) (node (lf 67074236170266) (lf 130307900154029) (lf 67074236170266) (lf 67074236170266))) (node (node (lf 13624500363) (lf 53331750412365) (lf 8657969249) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 14430126278) (lf 131955220676686) (lf 8117414155484147122316)) (node (lf 60475958411278) (lf 16242229475) (lf 60475958411278) (lf 60475958411278)) (node (lf 14228750536) (lf 4722875450107926216752) (lf 14228750536) (lf 14228750536))) (node (node (lf 79174434898054) (lf 132505178595473) (lf 3195205) (lf 79174434898054)) (node (lf 123705863938193) (lf 4501428942933745877018) (lf 126458870415456) (lf 123705863938193)) (node (lf 1466419) (lf 1908841) (lf 1466419) (lf 1466419)) (node (lf 5973286983) (lf 134156727763122) (lf 5973286983) (lf 5973286983))) (node (node (lf 14161240211) (lf 120410953392339) (lf 3219847) (lf 14161240211)) (node (lf 126455112851590) (lf 123709890977949) (lf 136355683172466) (lf 126455112851590)) (node (lf 1466535) (lf 1925227) (lf 1466535) (lf 1466535)) (node (lf 129206509478091) (lf 13798705064518622167126) (lf 129206509478091) (lf 129206509478091))))) (node (node (node (node (lf 1204359) (lf 120410416439435) (lf 66527500640313) (lf 1204359)) (node (lf 10268893331) (lf 133605361377491) (lf 119856431841296) (lf 10268893331)) (node (lf 12416524455) (lf 1008927827197329612) (lf 12416524455) (lf 12416524455)) (node (lf 1515577) (lf 130307900334283) (lf 1515577) (lf 1515577))) (node (node (lf 900812294652502150) (lf 4058707078566841499662) (lf 1056891) (lf 900812294652502150)) (node (lf 6107144219) (lf 14295916693) (lf 119857237147676) (lf 6107144219)) (node (lf 4094009357) (lf 4722803383716452892704) (lf 4094009357) (lf 4094009357)) (node (lf 499741) (lf 7584211051) (lf 499741) (lf 499741))) (node (node (lf 95118293082253) (lf 62128917192781) (lf 3326211) (lf 95118293082253)) (node (lf 270361) (lf 53332287348809) (lf 126458199326806) (lf 270361)) (node (lf 401425) (lf 65427854876711) (lf 401425) (lf 401425)) (node (lf 127007486189767) (lf 132506990739632) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 114910844559501) (lf 123709085524113) (lf 3293523) (lf 114910844559501)) (node (lf 1417385) (lf 120960977617098) (lf 128658296356966) (lf 1417385)) (node (lf 4094074931) (lf 136905372803303) (lf 4094074931) (lf 4094074931)) (node (lf 13490512009) (lf 136905641320661) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 9597689991) (lf 1053955576194228362) (lf 136905641238713) (lf 9597689991)) (node (lf 14429642887) (lf 981902380739747986) (lf 131951059927056) (lf 14429642887)) (node (lf 15637815465) (lf 6510338135) (lf 15637815465) (lf 15637815465)) (node (lf 8120639513) (lf 129758144315562) (lf 8120639513) (lf 8120639513))) (node (node (lf 11476770955) (lf 114912858267791) (lf 1007727) (lf 11476770955)) (node (lf 85772310036618) (lf 65426915254343) (lf 131951865233436) (lf 85772310036618)) (node (lf 15906250925) (lf 15101198496) (lf 15906250925) (lf 15906250925)) (node (lf 70372771168288) (lf 7449960551) (lf 70372771168288) (lf 70372771168288))) (node (node (lf 5301739535) (lf 132505178595533) (lf 3195173) (lf 5301739535)) (node (lf 794657) (lf 66526426882073) (lf 1753174) (lf 794657)) (node (lf 7583703081) (lf 128108608643271) (lf 7583703081) (lf 7583703081)) (node (lf 118211393151111) (lf 4501537042520553046098) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 7674638256168252833928) (lf 8855378520966094717072) (lf 3309923) (lf 7674638256168252833928)) (node (lf 1368103) (lf 120410617757850) (lf 1884262) (lf 1368103)) (node (lf 12416622771) (lf 136904835915945) (lf 12416622771) (lf 12416622771)) (node (lf 1663051) (lf 136355885252788) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11208351879) (lf 14027432139) (lf 136905574121656) (lf 11208351879)) (node (lf 3246879176145877778452) (lf 1744981) (lf 113259898847256) (lf 3246879176145877778452)) (node (lf 1400875) (lf 6376087631) (lf 1400875) (lf 1400875)) (node (lf 136901614182553) (lf 62129722712141) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 13624270987) (lf 114363102445710) (lf 8658034801) (lf 13624270987)) (node (lf 1286173) (lf 4353854988144777674774) (lf 123159127523406) (lf 1286173)) (node (lf 60476361097254) (lf 194621209395299) (lf 60476361097254) (lf 60476361097254)) (node (lf 1679561) (lf 909415) (lf 1679561) (lf 1679561))) (node (node (lf 647183) (lf 114912858284177) (lf 3162419) (lf 647183)) (node (lf 6509830161) (lf 103972048137830297449857048) (lf 131956025983066) (lf 6509830161)) (node (lf 97318323159184) (lf 127558852821158) (lf 97318323159184) (lf 97318323159184)) (node (lf 1035941177416278150) (lf 133605898215603) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 12013723795) (lf 63228026216531) (lf 3309941) (lf 12013723795)) (node (lf 11342766215) (lf 53332555816989) (lf 133057014022256) (lf 11342766215)) (node (lf 12416606375) (lf 1080992019110232232) (lf 12416606375) (lf 12416606375)) (node (lf 12175328513094859710474) (lf 7986896999) (lf 12175328513094859710474) (lf 12175328513094859710474)))) (node (node (node (lf 13356032135) (lf 15906513101) (lf 1007731) (lf 13356032135)) (node (lf 828750302635278472) (lf 7852499029) (lf 131951596797976) (lf 828750302635278472)) (node (lf 15704883371) (lf 778319) (lf 15704883371) (lf 15704883371)) (node (lf 67073565081626) (lf 132507057627309) (lf 67073565081626) (lf 67073565081626))) (node (node (lf 7453250302387237781643) (lf 53331750412361) (lf 1056881) (lf 7453250302387237781643)) (node (lf 8117414157133615890572) (lf 14430126230) (lf 136353267253326) (lf 8117414157133615890572)) (node (lf 1450033) (lf 16242262243) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 4722875450107926020144) (lf 1630279) (lf 1630279))) (node (node (lf 1187857) (lf 132506252353741) (lf 3293509) (lf 1187857)) (node (lf 123705863905425) (lf 4501428942933745811482) (lf 128657893703776) (lf 123705863905425)) (node (lf 1378164161628233746) (lf 66528037642343) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 7047094345) (lf 1099011914909499570) (lf 7047094345) (lf 7047094345))) (node (node (lf 14161436819) (lf 133605092925651) (lf 83572547584016) (lf 14161436819)) (node (lf 3288670247) (lf 121510733455517) (lf 1982578) (lf 3288670247)) (node (lf 1466519) (lf 59930564976683) (lf 1466519) (lf 1466519)) (node (lf 113813212455051) (lf 2039929) (lf 113813212455051) (lf 113813212455051))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x892281c2870579 0x141612083ab0622 0xea61d483ab0971 0x141e11c81e30469) (w 0x14261db83ad09d1 0x6ca285c04d0271 0xb4c24d450d828e 0x14460d381b08a1f)) (q (w 0x13e427082d3093d 0x145601a805c8a27 0x137228bc2510469 0xd52287c4ed0a1e) (w 0xc4c19345198672 0x10d228ec0cf0a37 0x92c245451f884a 0x814173452189d2))) (q (q (w 0x1496084837a8a47 0x6f2293c015046d 0x6ca128c25104ae 0x69c25742578292) (w 0xfcc1fa84c68a53 0x13b41fd84cc8a57 0x46409c452b8a56 0x33c06584888a5b)) (q (w 0xc9c20383c08a5f 0x11ec22b44078366 0x57e072815f089a 0x4da22bc17307dd) (w 0x78c16045318292 0x75c12781bc8a67 0x994197453583c6 0x14e618983248a6f)))) (q (q (q (w 0x8c229dc2530379 0xbec29d453d839a 0x2cc00480b08a77 0x2ce12681bc8163) (w 0x140218ec31d099d 0x138a29fc4cf07ea 0x6d22a0c4c507ea 0x1124229454388b6)) (q (w 0xa2415f444981ca 0x151619c838c88a7 0x151e277836709f5 0x152621b843d09c5) (w 0x8c42a5c03700b9 0x109426a454d846e 0x81c173454f8846 0x154e0d384b28aa3))) (q (q (w 0xf2a2aac1a70955 0xa0415f45358a6a 0xfec1fb84ca8503 0x138421c84f88aaf) (w 0xecc27845498a92 0xecc26f4559875a 0x6e40dd82708ab7 0x15760e8823684e3)) (q (w 0xefa2afc10b02ad 0x158e12585618296 0x110a2b2c1190279 0xc226844388f6) (w 0x78c0ec444d81ca 0x15a600e82368acf 0x159e11c85670469 0xe122b5c13f0365))))) (q (q (q (q (w 0x13d427784ff066a 0x15b612a81bc870b 0x15be01c803b0725 0xe4a2b8c2050471) (w 0x6ba2b9c035006e 0x12c09c4575834e 0xefe1ca83be8aef 0xa422bcc28305cd)) (q (w 0x4fc1e5457b854a 0x116c23d84648afb 0x118e23d846288cb 0xcaa23dc2f90a75) (w 0x814177453b84b2 0x5240a3848e8aff 0x160e0e282c08b03 0x8e22c2c28705dd))) (q (q (w 0xcc11a4587839a 0x162e17d81bc8b13 0x8c22c6c08d057d 0x43c1bc458f838a) (w 0xbaa1bcc3c50792 0xa8c0de45918432 0x10640b983ec8b27 0xbe42c545958822)) (q (w 0x56c07381588b17 0x56e028813882b3 0x165e0c3835d0831 0x104420a811306ed) (w 0x2ce12980b286ef 0x116a2ccc2590461 0x110e0da80030886 0xcb222dc2650379)))) (q (q (q (w 0xc9a2cdc32f043a 0xec11c459d8496 0x168614382be8b3f 0x8c22d1c2a907b1) (w 0xb2c19145a5840a 0xc8a218c431084e 0x16a617385a785e2 0x110a2c8c59105dd)) (q (w 0xd620f8c1f103ea 0xf620fac1e903c6 0xec10744438672 0xe8a2d5c2eb05ce) (w 0x10fc21a45ad8442 0xeac12082268b5f 0x4c0f380268b63 0xd9c1e540138222))) (q (q (w 0x44605482de804f 0x103409f835d0795 0x116a2d9c18f0366 0x4bc2d6445b84be) (w 0xf7a2d6c3cb078a 0xb0a1efc411069e 0xec2c445b5839a 0x3e41b583568b13)) (q (w 0x16e611f83268b6f 0xafa230c4610369 0xf9c1ee85bb82fe 0x16fe1e184108b7b) (w 0xafa2e0c3330695 0x6411845c3811e 0x65420a45c5846a 0x5be0b784148b8f)))))) (q (q (q (q (q (w 0xaf22e4c2590b89 0x7622e5c5c303ae 0xcaa2e6c2310b8a 0x6f42e7c21f0442) (w 0xdbc07c83568ba3 0x175605482dc8ba7 0xf6a2ebc1750829 0x5841ed45d982ea)) (q (w 0x7c0ea45db87d2 0x14941ad45dd86ae 0xd9c208452586aa 0x178600b82368bbf) (w 0x17322f1c0a9033d 0x6f405985e583fa 0x117e22f81b48bcf 0xf641f0817107dd))) (q (q (w 0xfcc21b84088bd3 0x5bc1ee443786be 0x17ae027822882df 0xf72232c4650369) (w 0x17b61f385d78bae 0x442282c1c30a09 0xf41064111884a 0xcaa2f7c38d0716)) (q (w 0x17ce10c85f1842e 0xf122fac1cd0579 0x110428e45f786ce 0x167621e859c8a3b) (w 0x17aa2fcc4410645 0x10ec20345eb863e 0x11162228002880f 0x392001c4470005)))) (q (q (q (w 0x11440724447889e 0x6d622e81b481cb 0x111a1fec47907f9 0x11f40da444788fa) (w 0x112e236844a836b 0x11aa227c46d08cd 0x11b4222445188da 0x1176236845e888b)) (q (w 0x16c2001c4590005 0xc6408844598622 0x117e1d685308223 0x744233c0fb06b5) (w 0x119e0e9846688d7 0xf22236c33b07b1 0x1fc1ed44798442 0x7ec2e6447d851e))) (q (q (w 0x168e15185a28a63 0x16c61ed82a507c1 0x8dc11880370421 0xf2c09783a28bf7) (w 0xf9c2ef43a3878a 0x10540ba83de8bfb 0x17fe1f783dc87bf 0xb0a300c3670b59)) (q (w 0x29c16e460383a6 0x181609583a4814f 0x11cc1b146078726 0x61c0d94609888e) (w 0x183600c82c28c17 0xa4a1b1c10306c5 0x183e16082bd00f2 0xda41aa46118396))))) (q (q (q (q (w 0x72c16046138396 0x185e19c86128c2b 0x18660f281e30789 0x186e1e481e9078d) (w 0xe2a30ec3390bd1 0x5ac1f2461f8672 0xb020b5c409081a 0xd8c20543e58116)) (q (w 0x8041c543638812 0x23c30146218732 0x11d622484748c07 0xd62311c1cb0579) (w 0x72c1b482bf0306 0x189e05685848c4b 0x82c17680390725 0xd6c0f283568c53))) (q (q (w 0x18b612083268c57 0xce430f82190bdd 0x18c60e982c08c5f 0xd52319c45b0655) (w 0x6e43084635837e 0x6dc1b483a28c23 0x1f410782ec8c6f 0x83e2d582910012)) (q (w 0x18e618082ff0379 0xe2c1c982210c09 0x18ee12083248c0b 0x18f61ab81790831) (w 0x6f231fc3990715 0xe408e464186e2 0xe761c58393073a 0x18c2321c36d06a9)))) (q (q (q (w 0xaa42ca4645811e 0x19261b385df0c8f 0x192e0dc83710b29 0xbaa326c3990789) (w 0xd9c31e464f8156 0x6e40f485948ca3 0x19560c884148ca7 0x193232bc1930831)) (q (w 0xfa432a464d88b6 0x196614683e08cab 0xf7231ec3390c79 0x86c173417582ea) (w 0x8740de465b8442 0x11f623e83d88cbb 0x38232fc0c10365 0x9dc1584661832a))) (q (q (w 0x1996095811c8cc7 0x149e0e785270581 0x7da333c0590471 0x148a0fbc54308c6) (w 0xbb2334c2a9054a 0xd411a466b8c72 0x19be10483930cdb 0x18fa338c1c70461)) (q (w 0x53c224463f83fa 0x6fc1a5414d829a 0x19ce1048234829f 0xf622c6c28b0b19) (w 0x7f428b467587ce 0x19de10d83c48a2f 0x15b233cc1fd0461 0xdc41d1456d849e))))))) (q (q (q (q (q (q (w 0x163a33dc1bd04aa 0xd9c31e467d84aa 0x17960db85e48c7b 0xf2a33fc28307b1) (w 0x19dc1d146818216 0x164e10c85928cef 0x193a341c0fb06b1 0x7441ac464f851a)) (q (w 0x1e42fa468581f6 0x8e2343c1cd0582 0x71c32146898066 0x1a2e10f81bc8c87) (w 0x5ae22e847702d5 0xad20e4c1c9046d 0x14ac21a447784ee 0x1a3e14582bc8d1b))) (q (q (w 0x11de1fc808508ed 0x198a348c0b30655 0x5e41ac466387f2 0x1a560e282bc8d27) (w 0x149234bc2a90379 0x1e400545258672 0x73c160401b8036 0x1a662d382ec839f)) (q (w 0x101a34dc1170271 0xce41c944078292 0x1a7e0a481b08d3b 0x1a8618283030379) (w 0x6240d746a38656 0x50c07246a58346 0x1f417346a78282 0x110421a46a985da)))) (q (q (q (w 0x187c19c86068d57 0x1ab60f982de8c0f 0x2a357c1c70379 0x1d400546b1811e) (w 0x1ad603a82be8d67 0x1042358c08d0d61 0x95411846478c8e 0x1ae618984e48d6f)) (q (w 0x2a35dc0590015 0xa8c32e46bd80ee 0xf8232ec2ef05da 0x34428846bf850e) (w 0x138412e848881a3 0xe2a288c149028e 0xd6a332c3930cca 0x78c32e46c1839a))) (q (q (w 0x6f2361c239046a 0x3c422646c58396 0x734160444d81e6 0x1b260e683588d8f) (w 0x4e2090c0350241 0x1a6c1c746cb8292 0x1b3615182908d37 0xf12367c1470361)) (q (w 0x86c1c946d186e2 0x13424146d3871a 0x9141e046d580ae 0x18b621e862c8daf) (w 0xe3236cc0a30945 0x10fc27d46db8736 0x1b7e2c081b30dbb 0xd6a370c2430649))))) (q (q (q (q (w 0xce41ab46e38672 0x1b9e151828e8dcb 0x1ba6121824b0979 0xc22375c45b0795) (w 0xc222cdc32d0b36 0x6f2376c1b70372 0xf02130c26104ce 0x6ec13646ef875a)) (q (w 0x1bce2d1832a8de3 0x18da37ac3d30679 0xf1a31bc1b908b6 0xec05743c786ce) (w 0x29e21280a68def 0x75a37cc2690379 0x75e149860f000e 0xb022ecc3390bb1))) (q (q (w 0x3ac0d646fb8306 0x110427241ab8356 0x11060f4837a835b 0x5c41ea807f02c9) (w 0xf5617b80a680ff 0x1bf615e81e50b95 0x16ee2d8827f0b75 0x14b237fc43d0ddd)) (q (w 0x954368452d8766 0xc4e18986aa8e03 0x1b5a31dc43d0c75 0x6dc29846ab8756) (w 0x1b5e18a82e08a63 0xac223bc31908ed 0x10e419347038636 0x16ce21d85b28e0b)))) (q (q (q (w 0x18ea18ac3150cc5 0xc44316463b8622 0x95e21f82568c5b 0xf6e2d883ef07b5) (w 0x2ba306c0150c19 0x1772331c005000e 0x1b0a2eec5190672 0x90c2494707840a)) (q (w 0x70c38142438982 0x13040e184ee8e07 0xd5c315837a8e13 0x13bc1af85008e17) (w 0xe2c01e811c8e1b 0x11d41b2438d871a 0x122412284b686cb 0x1b5e13b86d688eb))) (q (q (w 0x1c3e00282090acd 0x1261d080490265 0xf62099c2a507d9 0xa1c2e143a1850e) (w 0x1c4e0f484188e23 0x3b238ac2050b99 0x16120c9c1910326 0x1aaa38bc039007a)) (q (w 0x10942f584350686 0xecc2734343848a 0x28c25346ab876e 0x1c6e026813a8e33) (w 0x1c6238ec4230339 0x7cc08847198152 0x31406484888223 0x11de1678476818b)))))) (q (q (q (q (q (w 0x1c7e1d981190a15 0x140a390c1e50a05 0x81c37e472383c6 0xf741a780770016) (w 0xaa42d187110a06 0x16842c28721037a 0x1de14382eb0b22 0xafa115c31f0455)) (q (w 0x15c25b45918d7a 0x7de10981f68e4b 0x12ea393c3b70869 0x8a2394c3b90766) (w 0x16e2395c1c3076a 0x16c2ae42d185a2 0x1cb610286a88b73 0x171222cc1ef08b1))) (q (q (w 0x81c11a472f840a 0x8142e4473180b2 0xe640fe838e8e67 0x1cde12d832e8e6b) (w 0xcbc196830304c1 0xf842d8828e8e73 0x1cf612685308e77 0x1baa39fc43f0365)) (q (w 0x8ec2fb474186e2 0x1d1611081bc8e87 0x11123a3c0570279 0x1b0a222c05500a6) (w 0x1d261c985730072 0xb523a5c2050cca 0x19fa0dac1b508d2 0x4bc1c742d587ce)))) (q (q (q (w 0xa0c2eb44698252 0x19022ebc1bd07ce 0xe7e1e483cb073e 0xe7c131c2630df1) (w 0x132e1f884ca873f 0x1bba320c0870015 0x37c197467f86be 0x19660b186588df3)) (q (w 0xcb23a6c3450275 0xfe427e474f81be 0xab416e475187ea 0x51c28542ad8646) (w 0x1c9e39384ee85bb 0x4b6098812d078d 0x4c61d883a70979 0x1ba42418241091d))) (q (q (w 0x136c20e84fe8dd3 0xee41db84b8883b 0x92c16484f88ea7 0xf2a125c3250646) (w 0x1aac21a475582aa 0xc560df83148eaf 0xab621a842d0559 0x12f20adc14702b5)) (q (w 0xab23acc3b9075a 0x6c2156c0a9084a 0x4d6217819d026a 0x3b23adc3670831) (w 0xce42ac475d82e2 0x51c38f475f8a12 0x1d8621284da8e3f 0xf2a3b1c11909e5))))) (q (q (q (q (w 0x104035436b86d6 0x1a7e21f869e80d7 0x133209ac42b0269 0x13aa265c7510996) (w 0x131e2ab84c707f2 0x19fa011c02300d5 0x4642f1406b8482 0x155e0ca875a899b)) (q (w 0x13d22f1c12901d9 0x108c25d441b8836 0x1d4608c84f08cff 0x13fa3b2c3f709cd) (w 0xb4c25f4767883e 0x10843564497892e 0x1a74095861e8d5b 0x128416985008ed3))) (q (q (w 0x128416584ce8ed7 0x125c12085128edb 0xc961908323064a 0x32606680c908fd) (w 0x133c066c3fb09dd 0x144e165849a892f 0x130e26c83f50985 0x1dbe25883f50949)) (q (w 0x1dc626483f509f1 0x92410a829f02d5 0x15cc387416b886e 0x106e20d84fe886f) (w 0xbb417783d70c09 0x1dd621184f48ee7 0x115a273c42309cd 0x19a41f747778cd2)))) (q (q (q (w 0xb0e1a982c287df 0xf221a9c0a909b5 0x10c036421b8436 0xfc41f984ea8087) (w 0x13f61fb84fc89d7 0x13d2174c0ad05d1 0x13f427646698232 0x13b621a84eb89d6)) (q (w 0x59227ec4eb0ead 0x1914005477982e2 0x1c140b583228ef7 0x2a0b5c35f07e6) (w 0x1d9c21a40ab8156 0x130403584ee86bf 0x3f2035c4fb0a02 0x43c1ab4705803e))) (q (q (w 0x19a41c2410f81f2 0x127c16584c886af 0x13a41fd84c8870b 0x12ac1fd84a48993) (w 0x124c2ce84fa894b 0x1df613980a68b3b 0xf5218dc31b0e55 0xc44168430d861a)) (q (w 0xc460dc874085a3 0x14321eac0cb0d9d 0x1084266472b8196 0x92e187824a8843) (w 0xb42187c3ab0685 0xc5c35642d18872 0xe7e0a9839e8687 0x1bc2187c317061d)))))))) (q (q (q (q (q (q (q (w 0xbdc24043178372 0x4ac07642f7890e 0x12141fa8490899b 0xb9c0b186f6890b) (w 0x1032356c3e105d6 0xed425e46f18e1a 0x13ea1d4c3a909d2 0x5ac27743b58de2)) (q (w 0x13a614382e682d7 0x17a2311c6230379 0x17a614386ad0b46 0x57c22a800101e9) (w 0x4940b380ff088e 0x14b4210871d027a 0x605483b30232 0x207ac42309bd))) (q (q (w 0x234229400180ae 0xed40c784a081ff 0xf340b584fa824b 0x61407480fc827b) (w 0x4920afc77707de 0x49609e84eb0ed6 0x49209ec3f309dd 0x13b2092c76b019e)) (q (w 0x16ba0b3c7670a12 0x164387416b827a 0x21c005806b076b 0xf72043c7750116) (w 0x2c0b1828d02be 0x1ac102856700b2 0x21c2d087610eea 0x5ac3b081490b3a)))) (q (q (q (w 0x33c09281670a12 0x21e056866a80d7 0x5aa035c06b09f5 0xafc14387610a12) (w 0x1ac16484cf0116 0x1ae27d812502ce 0x133a092c0590ce5 0x67a0b3c2c9057e)) (q (w 0x9cc2d4416b82ba 0x6cc20083c0833f 0xe061c0834a87df 0x14021f9c7630339) (w 0xf4336406b80d6 0x1086355868c8803 0xebe28783af0939 0x114e3b0813d0e4d))) (q (q (w 0x12e410284370cc9 0xcf421a83b70772 0x1156105800a886f 0x169c17582ed0512) (w 0x114c27584fd086e 0xb04202814e886f 0x128419a808b079e 0x9cc27784ff09ea)) (q (w 0x1aac1ab414f85de 0x13ac355814f03de 0x53e16484cf05a6 0x133c07f845505dd) (w 0x1b0c25c43358592 0x15cc21a83b70772 0x3fc0a7800b0416 0xcf421b82c9099e))))) (q (q (q (q (w 0x6720a7c45309d6 0x11543554357834e 0xa34143852b086a 0x114c0a782eb05da) (w 0x101609e8434879f 0x59c267808b075d 0x169c16482d3066a 0x1a62169c4530642)) (q (w 0xb8c26783af8592 0xf3c20282d3050e 0x1d9c0a7c453029e 0x53e3ba814e85a7) (w 0x53c17583350b4d 0x15b4118433588a6 0x133c10583ae879f 0xcd414682870016))) (q (q (w 0x53e0a782d308a6 0xd7c169c3b709dd 0xcc2b3433589d6 0x153c3ab435f8076) (w 0xbc417343af827a 0x67c158440584e6 0x19fc0e1803b033f 0x108400584e706be)) (q (w 0xebc0a784cf0592 0x1f41f0435f8a56 0x2b42f4442180f6 0xebc210835f0016) (w 0xd7e0a783350676 0x67a1d7c0570981 0x133c38782c90e12 0x5fc1ee419f8a56)))) (q (q (q (w 0xb9c18582bf0552 0xe3c1cc819f050e 0xec0198039015a 0x1ac0a783210016) (w 0x1ae229833506be 0xa6c13d821508c9 0xac4191832703be 0xb640af87090812)) (q (w 0xafc29584cf07c6 0x1d403e83dd02ce 0x53c035807100f6 0x114c19a835f079a) (w 0x168c183406b819e 0x53e12e873080fb 0x1220b3c06b0a01 0x19742d240498356))) (q (q (w 0x23c0e7419f840a 0x13020e7c31d0357 0x73e0e781df863e 0x8da10ac31909b5) (w 0x1a8c070429b806e 0xc7e1f383768633 0xf82191c27f057d 0x2a193c1630516)) (q (w 0x85418e80ff039e 0xcd60fe8664839f 0x9f435c80b30b11 0x81c18e855105da) (w 0x163c0de435f839e 0x81c18e86b90166 0xd7c17c82fb039e 0x80c17341cf8d72)))))) (q (q (q (q (q (w 0x8540e781de863b 0x77e329826e839f 0x8d41e480650a29 0x54c02142158e6a) (w 0xbb2021c05901da 0x2a137c2070b12 0x8dc01b835f8d0e 0xc7618e85aa87c7)) (q (w 0x72c204c6fb06b1 0x7a4204442186d2 0x8641108214886f 0x6ec14185aa842b) (w 0x1156025852c88a7 0xf2c0f6810d0049 0x11963628502821b 0x172a24ec3870461))) (q (q (w 0x139e2fe84b984fe 0xaf2275c2110471 0x197c19641e383c6 0x10d60e7843489db) (w 0x13d4260834309b5 0x4c41d584f08687 0xd0e38c834289e3 0x13d4260811109b5)) (q (w 0x32c061848089fb 0x143e0e785d48903 0x136c15e854f84e6 0x116c2d686a103ca) (w 0x12622b3c30305e2 0x120a062c0c9018a 0x1252064c4b701ae 0x1df42e540d7818e)))) (q (q (q (w 0x8842d18308892b 0xd0a2c7c62f0672 0x644076459d85e2 0xdcc1e88129082a) (w 0xde41c5838f0792 0xca42e782190c9a 0x172c151859b0612 0xca6376859d0b1e)) (q (w 0x17fa1bcc7610acd 0x55c0bf80e90cae 0x1bf430c85350736 0x9cc15f82bd0b86) (w 0x1d8417884db0a1e 0x14dc06e83030c2e 0xca619483790d42 0xc1e0db81b9060d))) (q (q (w 0x177a1bcc1cf0dc1 0x88403e453587d2 0x172a03ec62f0672 0x87423c45678a9e) (w 0x166e10c846908f3 0x195a27ec2f109f9 0x1f42b3459d86e6 0xc1c3b082f109fa)) (q (w 0x12ea194c4db0652 0xd0a098c13109e2 0x188a278c2f10b1e 0x13c418183050a9e) (w 0xc1626d876105e2 0xc1403e811109e9 0x1f626d84c105e2 0xbc437684950965))))) (q (q (q (q (w 0x4460e7807d09b6 0xc162498151061d 0xc12187c43f01ba 0xc0c187832f04c2) (w 0x10fc26d84c10222 0x1f4277832909f6 0x172c13985d48223 0x1d841788111060e)) (q (w 0x1f60e7807d09b6 0x35a088c3790925 0x90426b40d78186 0x45c2854305896a) (w 0x99e13386f8860f 0xc92187c21d0789 0x30c2544325839e 0xec426f4329819e))) (q (q (w 0x73c28f4379896e 0x10fe212850e8763 0x172a21dc43b0a01 0x160409c44958546) (w 0x30c25944b58daa 0x44608884c089e3 0xb6a27ec50d0911 0x61c12b42db839e)) (q (w 0x147e37485388a1f 0x1f42e5849503ad 0x125630886a083af 0xb7a158c1cf0561) (w 0x73c15b42df839e 0xae60e782b8856f 0xb8215ac1cf0569 0x73c15942e1839e)))) (q (q (q (w 0x89e0e782268567 0x892114c1cf0451 0x73c2fc4225839e 0x29e0e780a68a9f) (w 0x16ba156c1cf0559 0x73c0354567839e 0x101e0e7840680d7 0xb7a0b3c1cf02cd)) (q (w 0x75a0e7c42703de 0x9cc15841d78b16 0x163e33481388563 0x10641f4810b01d9) (w 0x1b441b8812f0822 0x11a41e445a78622 0x65425045a98736 0x340f845af810a))) (q (q (w 0xc6c1128279059a 0x128415c82b7069a 0x10ac21485af032a 0x10441ae8415052e) (w 0x13bc11d81c307ce 0xcac26784c10bfa 0x18cc0dc853b09ce 0xa0c0ba400d89fe)) (q (w 0x105400684db03e3 0x3627f863307ce 0x10441e283e70e89 0x10a42e085a284f3) (w 0x195407642cd8856 0xb340de83430b36 0x133c17884c10386 0x13bc27f800d0d42))))))) (q (q (q (q (q (q (w 0x164c2f683088687 0x1a841a185cd0432 0x9e41b3837306ba 0x13fc2d384ff001a) (w 0x16a40b780ec8687 0xc240e783e70546 0x149c1788215014a 0x1bb413c8373065e)) (q (w 0x136c1a1807d016e 0xb7a0b7c4ff001a 0x12c05281390702 0x8c411a813f037e) (w 0x1bcc0de85f308f2 0x109c0b7833b09ea 0xd74178842b0852 0x1bb413c854706ce))) (q (q (w 0x136c1a1807d016e 0x2961dd84ff001a 0x36c1b881c50219 0xaf205bc6a101ba) (w 0x12ca086c5990b26 0xcbc29380b7014a 0x341a184ff00fa 0xd7416684ee814b)) (q (w 0x13bc0e183e70822 0x139c26085fd099e 0x294132825908b6 0x3b2052c00d09fe) (w 0xc44368810b025e 0x3c0f640b784ca 0xfa405b416f8032 0x162c1b884110832)))) (q (q (q (w 0x3600684ff014a 0x29617381ef044d 0x2de12f83c30bdd 0x73e31984790611) (w 0x177c3ad81730265 0x85617885388267 0x125213cc0410171 0x16411b42cd85fa)) (q (w 0xa06046828085bf 0x6121a1c0570451 0x3b21c0c41500fe 0xbd429c43c387d6) (w 0x2404843eb847a 0x10cc1c14429800a 0x6443ad4383885a 0xa242da449581da))) (q (q (w 0x17dc097802689cf 0x16be1cd83c68b4f 0x2fa081c10306c9 0x37c198406780ce) (w 0xb3e16785b28663 0x8921b2c3ad0acd 0x91411445678476 0xb6e13b82da8b67)) (q (w 0x14ea2e0c2590b4d 0x10ec00683cd0c8e 0xb6a2e7c1ad0dba 0x162c2e684db03de) (w 0xbc432485cf06e2 0xf3421382590a76 0x6b421d86dd001a 0x29c25942db899e))))) (q (q (q (q (w 0x1b7400684db04ee 0xcac17881ad0876 0x162a053c1ad099e 0xf3419580a70c96) (w 0x10ec36e81ad001a 0x29c32586a0814f 0x6b400683cd0656 0x8a2053c43b0dba)) (q (w 0x8ec16d84c10856 0x1a4c3ad45cd814e 0x17340df843b06ce 0x29c1358493009e) (w 0xb6c26081ad0dba 0x13c2e681c309de 0x124c16d84c1099e 0x6b436e80a704d6))) (q (q (w 0x7cc0278226814f 0x9ac249823b0856 0x172c13e84db0982 0x96400683cd0c96) (w 0x29c0d686dd08b6 0x17bc27a404f8876 0x9f415285bf009e 0xf34325833d0b96)) (q (w 0x97c21d80a7001a 0x6b436e845b04b2 0x6fc21585ea809f 0xf340278133057a) (w 0x8ec21d80a7001a 0x964260826b0926 0x2a027c1ad0dba 0xcac32481d70a4e)))) (q (q (q (w 0x1b7400683cd0c96 0x13c053843b035a 0xdcc14081910086 0x75c08680130c8e) (w 0xafc04c80e10c92 0xaa420a832f0546 0x192c02786a30656 0x10ec00683cd014e)) (q (w 0x55a009c1ad0dba 0x19420a83ed01d6 0x17cc11a80650cc2 0x162c00981cf037a) (w 0x19240eb832f0d46 0x13c195864706e6 0x341e680a70c96 0x3636e843b035a))) (q (q (w 0x15b40de85f70bc9 0xdcc34040138e02 0x21415a40438832 0x26605482e0809f) (w 0x17ba053c00d0869 0xcb2086c38b042e 0x1aba0c8c5370d42 0x94411a823703f6)) (q (w 0x4060808608835b 0x10d20c8c0db0321 0xedc21a41cf8766 0xb14163846083e7) (w 0xa06006851a84bf 0xbaa162c2650b15 0xcaa16dc2e70dee 0x26c01241d783ae)))))) (q (q (q (q (q (w 0x8dc0838063001e 0xcbc20c81ed06b2 0x15d2007c36d038e 0xa6413d40258186) (w 0x4a031c2b70572 0x340e740138732 0x30e0e386b68137 0x6c2083c42f0271)) (q (w 0x109c02b81070332 0x7b61df838a839f 0x1d2213dc149039d 0x52437743bf840a) (w 0x10ae044864087db 0x8d221dc4270a71 0x8ec2ae45378aee 0x19e03480668aeb))) (q (q (w 0x1a606780c70931 0x10d224cc3f909fd 0x126421a4577883a 0xe161c284e08b7f) (w 0x13ea149c2a50525 0xa4c20a45cd8292 0x1ba423a84e08527 0x161c104833e88eb)) (q (w 0xf5424545cf8d82 0xabc11445d5801a 0x342e686ee8453 0x173606e8736855f) (w 0x72605981c90bcd 0x85e11c8217046d 0x1796334850b0925 0x178607e87050bc1)))) (q (q (q (w 0xcea2f3c1cd0d1d 0xb0e35f82870586 0x193216fc2df0a99 0x94c00745e98376) (w 0xd0e1dc8342801f 0x1aa2d9c3ab0b65 0x154418e406b8872 0x10962128098863b)) (q (w 0xc7a06fc0df0e6d 0x1416f431f8372 0x10e600681b085bf 0x2da035c3ff00d5) (w 0x10cc1f740b784b2 0x10f621e856287df 0x8d22a8c13f0871 0x19722b1c5070d16))) (q (q (w 0xf7a01bc033006e 0xb405f43df87ce 0x136a016c0b50162 0x2fe26084f50002) (w 0x147a05ac0330169 0x2d405e451f8a5e 0xb405d40b58056 0xbb436682ee805b)) (q (w 0x2cc23d85788177 0xe4a2bcc5a5040a 0x21a1c5c38b099a 0x1a5c1954087840e) (w 0x9642f485df001e 0xe6c076400f86ce 0x1064368810b099b 0x1d841b882c50622))))) (q (q (q (q (w 0x89406443118eea 0x133c38484e50876 0xf140f7823b0e46 0x4bc23485450e02) (w 0x42c07685e302a6 0x1d841b88767085e 0x109c08840c98eea 0xf2c06484188217)) (q (w 0x4461b881b90ada 0xe7c134875501d9 0x186a134c3710372 0x10640648197099a) (w 0xdc4088810b018a 0xc4413484e50eea 0xfa420840c985e2 0x1d9c1b880c90217))) (q (q (w 0xc2c110830e8193 0x10442c5863907ce 0x3b2088c7610ece 0xf9c1f481bd0b36) (w 0x4441b987750ece 0x1dd42cd81928223 0x64c0f881bc8327 0x1d9c0888761082a)) (q (w 0x35421840c98192 0x1d8439084cf05e2 0x25206ac4a10ece 0x38402f80210312) (w 0x112c227806300e6 0x3cc23784710892 0xd2c1a6833701e2 0x108c3b383cd085e)))) (q (q (q (w 0x12840ed876105b2 0xd7421682b90182 0x7942d2870909de 0xdb43b08721099e) (w 0xdd41f480ed0246 0x1d9c3ba81e9065e 0x35427282fd010a 0x1d8439084cf0942)) (q (w 0xb5a010c767082a 0x20c15c82b70532 0x11bc0408451013a 0xd2c19983370cb2) (w 0x10b4217832105fa 0x6e421183cd07fe 0x13bc0f5835d03b6 0x7940f485a50e12))) (q (q (w 0xdb43b08721099e 0x1054010809307d2 0x147a02fc7670eea 0x82c1c84063884e) (w 0x22409785e30016 0x364023809f00de 0xd2c199865900c6 0x1dd43b0842d085e)) (q (w 0x17c18584e501da 0x6e40db80c905e2 0x13bc1ba81eb06ba 0x1dd40f485a50e12) (w 0x1d8439084cf03ca 0x10543b383e906da 0xd2c27740218042 0x10b421783330672))))))))) (q (q (q (q (q (q (q (q (w 0x140c26740478eea 0x6fc28c805f8e12 0x18e3ba87610ece 0x1062037c20b0c4d) (w 0x110c1bb40218042 0x1d9c18582830552 0x162c31c80c90eea 0x1ad400540738ec2)) (q (w 0xe3c14387170b0a 0x20630f87150b8a 0x20426080d30c75 0x1cc1008221043a) (w 0x18e42c584b309ca 0x1dd43b082f10ece 0x1392039c0c909f6 0x6fc02f4081819e))) (q (q (w 0x94259405f8ec2 0x840c3842705fa 0x143a012c76100e6 0x1cc01080250102) (w 0x9a2010c0c909f6 0x963b383710216 0x1ce19c85d30715 0x13ea023c35d008d)) (q (w 0x1acc17540858482 0xa1c2e1820b057e 0x1414272409389d2 0x7bc04984cf0656) (w 0x81427780210982 0x159c3b387610eea 0x17c26081ef085e 0x1d843ba8767040a)))) (q (q (q (w 0x2563ba87670672 0x25427d85670da1 0x10bc1ee83e7037a 0xe1c260820103de) (w 0x1dd4102833900be 0x104204ac7670ec2 0x17c04a83d3008e 0x1dd410287670672)) (q (w 0x9404240958ec2 0x144195849309ca 0x10bc112822b0476 0x81426081ef0042) (w 0x18a012c7610eea 0x24c267870906da 0x1d9c01087610eea 0x19d4012c1bd004a))) (q (q (w 0x8141008767012a 0x92031c7610eea 0x8043b380630506 0x963b08775040a) (w 0x9421682b105cd 0x24c26784e50596 0x1d9c01087610eea 0x1442d940638942)) (q (w 0x2cc27d84930982 0xb9c141863304c2 0x843b080630656 0x1ca031c0250ece) (w 0x15e438483390bb6 0x1d843ba8093099e 0x6fc01287670042 0xd9c1ce860680e7))))) (q (q (q (q (w 0x146a04ac3390a32 0x169411d8251018a 0xb9c141809500be 0x6fc012842705da) (w 0x18c03984e50596 0x1d843ba8093099e 0x18e25087670042 0x10f40a583950d35)) (q (w 0x12c04fc4fb0926 0x169411c856d04a2 0xb9c141809500be 0x6fc03984e505da) (w 0x843b08775085e 0x139202fc0250ece 0xf3c128804b013e 0x10bc2d282390af2))) (q (q (w 0x1dd2039c7750ec2 0x105a04ac0250cca 0xb9c1e8805f008e 0x1d9c3b08021004a) (w 0x18c04a8047832a 0xe41c9877480bf 0x9401082ed00be 0x8603180470ec2)) (q (w 0x19f2012c5db0715 0x11e0e2856d0536 0x17e1648711099d 0x18e20d83f10869) (w 0xf8204ac3b7014d 0x58c14585e70676 0x31600686ce813f 0xb0415f83510701)))) (q (q (q (w 0x1202064c08b032a 0x128a069c0c10e6e 0x46425d40d5834e 0x42e0d3869e81e7) (w 0x14f2088c2450ac1 0x9a091c52707c6 0x4a097c3c7043e 0xd1408140138376)) (q (w 0x9fc2c885b08297 0x64e16482b48313 0x1c0a0cbc2870c19 0x99c2c541eb87f6) (w 0x89613f85bc83e3 0x32c2474267837a 0x198c31c852284d3 0xa660dc87070506))) (q (q (w 0x10d214dc2190b89 0x1aac158c4cf019a 0x10541e9846b066a 0x6140028021001a) (w 0x105215ac1950112 0x1c15a816502e2 0xad60ca8089030a 0x142415bc0cd014d)) (q (w 0xb5e0de82c186e2 0x5941e983e708d6 0xad420c841502e2 0x61401084cf000e) (w 0xa6a0b8c1950112 0xaac0de429b843a 0x85c04e8713082a 0x654044809d8bc2)))))) (q (q (q (q (q (w 0x7c07b80fb002e 0x29a0b8c1710022 0xd9c34242b58042 0xd742ba86fe861f) (w 0xc4624b81490d0a 0xf72190c30f09f5 0x85c0de828307ce 0xdb40e8801502fe)) (q (w 0x146c270417f8d0a 0xdb410b85d68667 0xcca19bc1d10d0a 0x61c39f8333870a) (w 0xf5c0b88069030a 0x1714173823b049a 0x16042eb829b03f6 0x5fc19b805b032e))) (q (q (w 0xc3c1b6846b001a 0x182a0bfc68501f6 0x15ec377841504d2 0x8ec1ae800d000e) (w 0x16c18785810b4a 0x67c33186390a46 0x1a141b681d10ae2 0x18c4235817f067e)) (q (w 0x5fc19f8571002a 0xfb20bfc46b03a2 0x65e342835d001a 0x105400a83d30309) (w 0x143c23580fb0aba 0x5c403481970476 0x17ea0cbc3210c8a 0x13b20fdc32b0536)))) (q (q (q (w 0x5642c080490606 0x105411c81870242 0x2cc12683e70422 0x195407681fb04b6) (w 0x3ec00686e3032e 0x14342836f03a2 0x151a024c30f02fe 0x96c1ae85810dde)) (q (w 0xc3c3428341001a 0xfb419941218476 0x8ec090817100d2 0x1914342835d001a) (w 0x12641b24121861e 0x19140108049099e 0x127c13b804e82b3 0x5641c284f709ae))) (q (q (w 0x133c024849902e2 0x13e187817f0c8a 0x1a8c15485c701c1 0x16e40de832f0656) (w 0xcfc090804f0cf2 0x1a14235836d0092 0x4404e404983a2 0x61400b80f7003e)) (q (w 0x460ca80890092 0xcac06d82190611 0x19d405985c5065e 0x4437a807f0ef2) (w 0x1240038195082a 0xcac10c82d68023 0x2cc26780210832 0xf9c05985c50092))))) (q (q (q (q (w 0x16c0b78318802f 0x1aac15b404f865e 0x5c207804f0392 0x8402483e70166) (w 0x11b200bc4cf0022 0xa3c00b80490392 0xb043504007800e 0x1044197832b01c2)) (q (w 0x124059800700b6 0x5c26780110042 0x14ec2c98174800f 0x6e41bb84150b92) (w 0x1e00b8049000e 0x1b5c0f785c90a11 0x3421a84cf09fe 0x2a40108049098e))) (q (q (w 0x12426382b48023 0x442694017800e 0x5a003c0070092 0x1e0d58007076e) (w 0x1424010800d0561 0x19ea008c1ab0092 0x1ccc29d873d05f2 0x1240d580070022)) (q (w 0x814298867a800f 0x15a2008c0490b8a 0xb5424c4017802a 0xcec2678011056a) (w 0x1242e282050d56 0x136c1db83b08023 0x4424b804f89de 0x460d58049001a)))) (q (q (q (w 0x146c165850d08fd 0x97411d800d09fa 0x5c403484cf0022 0x126a03fc0070356) (w 0x27626782cb03e6 0x131c04e81f309b9 0x84006841507ce 0x13741fd81f2813b)) (q (w 0x61c04e851b0042 0x5c4034856d00fe 0x4411d81ab099e 0x460038049001a) (w 0x6ac26781710a25 0x1484006851b0092 0x133a03fc0490022 0xad403f83fb0356))) (q (q (w 0x1fe02480110a12 0x6ac15a83110991 0x142402d80110092 0x1fe03f80490022) (w 0x6ac26283fb0569 0x1424003807f09ba 0x5c2008c0490022 0x1c00880690356)) (q (w 0x460cc86ce800f 0xb242a740498922 0x126083804900ff 0x1d9c14182150a45) (w 0x974297856d09ca 0x1ccc10285c50476 0x2763ba8761001a 0x1ca054c1490dfd))))))) (q (q (q (q (q (q (w 0x16c00c857904e2 0x1d8439782050ece 0xe3c0a883068033 0x10bc12885630926) (w 0x64397820509f6 0xa643ba809d0ec2 0x2743b387610032 0xce40af40198eea)) (q (w 0x84146865907ba 0x6400581630eea 0x1c3a02dc7670ec2 0xe401987750d3a) (w 0x1ce10384e905da 0x139417e85530361 0x124c0a380cb0092 0x12c02c85a1099e))) (q (q (w 0x1261788021001a 0x1c1c38782e5057d 0x1dd41df83390092 0x1d843b3805b00e6) (w 0x824200838e8093 0x1e403a857e80b7 0x1d400c800a80eb 0xb7200cc0490ec2)) (q (w 0xed424980cb0022 0xefc19c842f001a 0x11ec29c84e48023 0x1bc06b85890476) (w 0xbc4008808b0b0a 0x814024800d00e6 0x67a008c0190ec2 0x73429e8033086e)))) (q (q (q (w 0x1d9a00cc2050b0e 0xca2008c7750022 0x100401f404981a6 0x1642c481ff008a) (w 0x1be1dc80a6808b 0x1ce11d832b08e9 0x48a03ac2170379 0x16a408e409d839a)) (q (w 0x34e127873503fa 0x12e2021c3730085 0x12e206bc45b04ca 0x78c2e540f78372) (w 0x9fc0e68074820f 0x58439d40758bea 0x37606e87388243 0x89c0f7821505cd))) (q (q (w 0x4b609681a88247 0x41a031c06309fd 0x14ec195863304fe 0x11e0dc804682a3) (w 0x13fa0acc21d03bd 0xbfc232415f8dc6 0x1afc27f416f8602 0x124412584e282e3)) (q (w 0xdfc11341758a92 0x65e12c823482ff 0x162a0ccc3e109fd 0x13fa0cfc07d0e42) (w 0x14d407641a98c5e 0x1bc26041b18b4e 0x11fa0e6c7610393 0x1772063c0cb018e))))) (q (q (q (q (w 0xba205bc339016e 0x13fa0efc2070c72 0xa1c27f41e38a8a 0x5961e6816483e7) (w 0x13fa0b0c16109fd 0xf6427f41fb87d2 0x8461ee84fe83ff 0xcfa10ac33909fd)) (q (w 0xf4427f4219879a 0x6ce00681b28497 0x1032126c00d0815 0x9fc27f4265801a) (w 0x9c614184fe84d3 0xa4213fc28509fd 0xf3414a4283879a 0xa1e14684fe850b))) (q (q (w 0xef2145c28b09fd 0x3429c428d801a 0xa561f384fe8523 0x6ba0b1c16309fd) (w 0x341e041af801a 0xa6e2c284fe8533 0xcf2158c3cd0af5 0xf342ca42b7879a)) (q (w 0xb2e30e84fe8583 0x13fa16ac3cd0c1d 0x185c27f42d78bfa 0xbfe28c84fe85d3) (w 0x13fa180c00d06c5 0x16c427f43038b46 0xc461e68648861f 0x13fa18cc63d09fd)))) (q (q (q (w 0xf3410743218c3e 0xca623e84fe841f 0x13fa199c58d09fd 0x149427f43378caa) (w 0xcf600686a48673 0x13fa19fc64f09fd 0x34068434b8c0e 0xd361e6864681a3)) (q (w 0x1bba1a8c00d0761 0x176427f4363801a 0xdce37984fe86df 0x13fa1bac3db09fd) (w 0xe8427f43778bba 0xe062dd84fe86ff 0x13fa03bc07709fd 0x176c27f43858b42))) (q (q (w 0xe4639d84fe870f 0xab21c9c69d09fd 0x1d7c27f42ad801a 0xe8600683d4873b) (w 0xc921d8c00d0e55 0xf342654325801a 0xef61e684c6876b 0x1d9a1e0c76909fd)) (q (w 0x1dcc27f43c5879a 0xc7e18f84fe878f 0x13fa193c32709fd 0x341f743cb8cb2) (w 0x59e006816687a3 0x13fa03ec07d09fd 0x13a427f43d388a6 0xf5e23284fe87ab)))))) (q (q (q (q (q (w 0xfaa099c3cd0265 0x1b9427f43d9801a 0xf3400685be87b7 0xa4e1e6829287bb) (w 0x1072161c2c309fd 0xf342e743e1879a 0xf9e2f384fe87c7 0x13fa1efc3df09fd)) (q (w 0xf3405d43e98cea 0x24e04984fe8177 0x13fa088c00d0221 0x27c27f405f80be) (w 0x9601284fe813f 0x13a1f5c00d0ad5 0x48427f404f801a 0x35e06b84fe8243))) (q (q (w 0x13fa03ac07509fd 0x62427f4225844a 0xc8e19184fe8313 0x13fa0f6c00d03d9) (w 0xf342bb40f781ee 0x3409143ed801a 0xb361e682cc8247 0x361e6800d00c5)) (q (w 0x562031c15109fd 0x99c27f4151879a 0x5be0b784fe82b3 0x13fa0cfc19f09fd) (w 0x2dc27f41b18362 0x7c60f8874e816f 0x29a064c0c90831 0x8ec14842678262)))) (q (q (q (w 0xfbe39480a6879b 0xc36271830d0961 0xd42205c2f10a9d 0x1564053440d87ee) (w 0x104620f80a6881f 0x6ca03dc07b0421 0xbf403e441b830e 0xde61bc80a6883b)) (q (w 0x29a211c6ab014d 0x8ec14044278eb2 0x122406884a8885f 0x10d600880a68863) (w 0xa3221bc6bb0a5d 0x944119443b872a 0x1aec11c423380b2 0x10ea221c1ab00f2))) (q (q (w 0x1794277838f068a 0x145409d80a7075a 0x440258581075a 0xf3c27d83cf0356) (w 0x1b241ae82988877 0x4ec09c80ef0ea2 0x2741c9823b0ab2 0x6ac28a804b0876)) (q (w 0x10ee1e784430b02 0x27604e81f50cb9 0xadc3a581190ec9 0x29c077809d0897) (w 0x276008813b0272 0x27428480190ab1 0x160421d803305aa 0x110c0d583cf00ba))))) (q (q (q (q (w 0x154c21c40198096 0x13e204ec0e30172 0x6cc0c3818f082a 0xeb404e84a10b32) (w 0x1054280409d8116 0x29c1f881b3030e 0xa8c019802b013a 0x4422182a7054a)) (q (w 0x120204ec01904d2 0xa4216ac0c10172 0x2e4288814705ee 0x166411880e30476) (w 0xac16a809d0b02 0x9f4221808b0066 0x17400c82a3054e 0x6611c84430356))) (q (q (w 0x81c015c099090d 0x1760f780110016 0x52a04ec52d0ec9 0x76c3a8829907a2) (w 0x27413481bd0ada 0x824005409d8476 0x1c6c053809d01c7 0xec40b4801105ba)) (q (w 0x8ec0268061024e 0x1aaa030c3a1028e 0x18402e409d81c6 0x1d202ec09d04e6) (w 0x1bec030c3e303ea 0x8dc063805d06be 0x6ac0458019042e 0x640d5854b00f2)))) (q (q (q (w 0x1840b384e480bb 0x94413481830526 0x6ac03c823704b6 0x81c02e805902f6) (w 0x1e40d5800b0032 0x14ac2b884228033 0x1e40488007002a 0x17621580190022)) (q (w 0x244003852b009d 0x13e00c805d00f2 0x1e402780890015 0x6ec0af84ea809f) (w 0x6f202ec28f050a 0x85c10c81f504e2 0x541ad8571002e 0x13c005801500ba))) (q (q (w 0x5600d801900f2 0x8e200bc2fd0659 0x81c0248017086e 0x2e200bc0c1000a) (w 0x10dc29780410b3e 0x6e27880c1000a 0x13e018803b0171 0xa9c060832d0035)) (q (w 0x5e00b86e7051e 0x1354253811906ad 0xaa00dc71905c2 0x2f406c81a10742) (w 0xc401d801b009e 0x4413981ef0412 0xa3c15386e70852 0x6e03c8019002a)))))))) (q (q (q (q (q (q (q (w 0x199c249871f09e9 0xc61fd80948057 0x2d41c981a10baa 0x199c01582390a2a) (w 0xae26780050022 0xe4c01885550ba9 0x1411c80590a2a 0x13e18684d88063)) (q (w 0xa941fa85c70a01 0x6421484cf051e 0x4d202ec01500f2 0x1861d984ad034e) (w 0xc4030805d014d 0x133c00d802b0e32 0x1b9c1478285054e 0x6400a80170022))) (q (q (w 0xa44218401b80f2 0x160416f823b0166 0x1a2417682f1079e 0x14aa015c2070466) (w 0x7a40c180a706b2 0xb7a018c01105be 0xc402ec1950e26 0xf3c2ac802b010e)) (q (w 0x1e4214801704e2 0x5400d82070032 0x14ec0c9855a8057 0x29c1d9855909e6) (w 0xac41fc82a30b8e 0x9cc041802b0506 0x5426784290022 0x5d2015c01900f2)))) (q (q (q (w 0xbc4053805d07ea 0x95417680bb073a 0x16401b803304a6 0xac2b885a50e96) (w 0x5c00d8207099e 0x1e400c80150852 0x1d8c16e40158022 0xfd429584850726)) (q (w 0x16042f24017899e 0x13bc1c986010033 0xd405383fb002e 0x81c0088059045e) (w 0xb9410386c3099e 0x5c21982b8802f 0x5e26781bf04e6 0xe4c137856d0031))) (q (q (w 0x10cc1fd84ef035a 0xbb401980390572 0x6fc1398271002e 0xae200bc4cf040e) (w 0x20c267801707f2 0x5415d81bf04e6 0x6606c8278802f 0x105c1ae82af09f5)) (q (w 0xb40d083f3032a 0xe4c06c823b04ba 0xec01c80b10b12 0x6e1fa80110142) (w 0xe440ae85530335 0x13c0ca8417069e 0x4400d80190e32 0x96c198401987ea))))) (q (q (q (q (w 0xa9415382730032 0xa3c0dc81d9099e 0x6fc15c86e7050a 0x124a00cc4cf04e6) (w 0x36c016401b8196 0x1a7c0d081a70ede 0xae43b884cf0572 0x14ec2e384cf0036)) (q (w 0xa9415386e704e6 0xb1c0fb402b851e 0x150421f80990e3e 0xacc15c84c3090a) (w 0x441398223099e 0xc614b8029037e 0xc201bc5810871 0xa9400c802b0b8e))) (q (q (w 0x6fc0418017051e 0xaec03c801d0122 0x5400e800b002a 0x1dd4053401580f2) (w 0x663b080a6802f 0x1b9a00ec3cd0461 0x5434a402b85c6 0x17d400a86c68063)) (q (w 0x6f415480928073 0x854174862106fe 0x13e10a874a8077 0x1762ce833701d9) (w 0x57a030c58b0a75 0x9fc1f4407581f6 0x8540be819880f3 0x5f4187408982be)))) (q (q (q (w 0xa3a048c15f042a 0x57c04480910df6 0x3ac1ba40898012 0x854005811d02c6) (w 0x17c2048c08900ea 0x5f40cc81bd0b26 0x42410a836d004a 0x9617f815f0122)) (q (w 0x24618781630015 0x1a4418480dd0a99 0xe4c369820d0166 0x1d40448091004a) (w 0x10641654025842a 0x1b4c0de862b02ee 0x241c8828f042a 0x71c0f281cb041a))) (q (q (w 0x8543698393037a 0xdbc20a4089804a 0xdda048c089052a 0xdec00f800b0412) (w 0x8541d280e70e16 0x83400281d4803f 0x9fc134801f0a76 0x94369839303c6)) (q (w 0x85404483030372 0x16dc3ae40998122 0x7fc044830f0db6 0x1c2a04ec099042a) (w 0x7c07382bf0302 0xe4c0f1809d074a 0xc3c0dc80250da6 0x26404882150112)))))) (q (q (q (q (q (w 0x83411683728123 0x1b4c1c980910012 0x22610a8089004a 0x6f2048c0b30219) (w 0xcaa04cc1c703fa 0x85404880990352 0xcaa048c321004a 0x6ec18185ef045a)) (q (w 0x9410a83210122 0x26610a83728123 0x14ec04c8381016d 0x6e40dd83030696) (w 0x2240488389042a 0x58407c838a8133 0x24204ec21507b6 0x472058c0990ba2))) (q (q (w 0x4143ae83910012 0x72c1a586eb0652 0x8540db862b03ca 0x2440958389004a) (w 0x9605880990112 0x48a044c2610655 0x9f40de40918476 0xbb435480ae8133)) (q (w 0x2c61d482b4815f 0x6f2046c08d09cd 0x74c03a40b58c2a 0xa2c0c482ca80eb) (w 0x2d205bc2150012 0x1b425a40b58646 0x3b404e810f022a 0x1d6410a857306ea)))) (q (q (q (w 0x3bc3a384c0813b 0x1d6404e80e90e16 0x87c337802f0732 0x2c01e811b0642) (w 0x1b4c08b8075016e 0x3b2017c215016a 0x46c10a85d3070e 0xbc10a80b50da6)) (q (w 0xbc193800a805f 0xa02017c21500ea 0x6ba01ec0a70452 0x944092409d830e) (w 0x2de0b68100816b 0x4c205cc135014d 0x442063c3a9004a 0x96406b40cb8756))) (q (q (w 0x36e1fa82ce81af 0x3a408981650309 0x9442c440e98882 0x3ae29480c5091e) (w 0x3ac077c5530d3d 0x3ae13880ad09e2 0xcc075856d0469 0x1212075c271040e)) (q (w 0x51c06840f9818a 0x29c1d984ad091a 0x21c278855301f2 0x441c98601038e) (w 0x10040a7829b05da 0xbbc13883cf0ada 0xfec05340f9840e 0x69c06281350916))))) (q (q (q (q (w 0x25425541018146 0x13c42678101094a 0x33416980a6812b 0xa6c07c84cf0022) (w 0x94401140cd840e 0xbf42978069086e 0x1406084f1010e 0x4a408f40238012)) (q (w 0x1040f3803f00da 0x16412880b50466 0x81c361403f840e 0x125c0e3801c80d3) (w 0x15642728011014e 0x6140c386de803b 0xf1c1d280e701fa 0xd400e838f0696))) (q (q (w 0xa6c002803f00d2 0x8c06682f1002a 0x81c17682ef04e2 0x9c40db830b036e) (w 0x1610382ed05de 0x154c3618059006d 0x8c0668005010e 0x81c17682ef04e2)) (q (w 0x2540e382de800b 0x2cc2c5806900b2 0xa6c138800505fa 0x4410382ef05da) (w 0xcc1038506800b 0x440cd401d800a 0x8440ae85530142 0x8d410e81bd0552)))) (q (q (q (w 0xb6c00e82070066 0x140758009015a 0x76062848c800b 0x8e27a80110135) (w 0xe401183f9099d 0x10d201fc005006f 0x25601f806d8d56 0x25405ac3f709dd)) (q (w 0x124a01fc03f000a 0x154c2408095818a 0xadc01c80bb015a 0x240a7803f077e) (w 0x13ba01fc005040e 0xfe41fb84cf0b0e 0x4405c8033040e 0x1242a980a1000a))) (q (q (w 0x12601c84ce8067 0xd9409c83f90896 0x2861d680050022 0x28425780d1091d) (w 0xfc02580590b02 0x2e61ee84ce8143 0xce01980a100d1 0x8c2034c69503bd)) (q (w 0x5404381c50a66 0x29a034c20700d2 0x442848069077a 0x2405d4069800a) (w 0xcc0568005040e 0xfc01980690072 0x14396800a800b 0xfe0f982ea8067))))))) (q (q (q (q (q (q (w 0x13c406780dd09c9 0x74c341401b8036 0xe6402d80d280d3 0x1d341b14087849e) (w 0x2ee1b284fa8143 0xe9c27d85470745 0x10c1e140c189ea 0x169c0e381bd0bbe)) (q (w 0x31424e8354818b 0x30427d85470bee 0x1cbc01940c18682 0x3361208122818b) (w 0x18b40b481e10205 0xdaa067c4390366 0x52414c40d182aa 0x3ae101866a81a7))) (q (q (w 0x84203dc28b00f5 0xc42c140f9852a 0x3260ca80c88063 0x10e207ec3b5014d) (w 0xa8422e4101834a 0x25c2a783d90d4e 0x73204bc33d0366 0x61c1f541038866)) (q (w 0x3d607a8378820b 0x42631d807f097d 0x29c086c3f10a01 0x25a089c3e10223) (w 0xb443b584a1031e 0x133c01780830116 0x2fc272850107ea 0x6408982230682)))) (q (q (q (w 0xd4200cc4db0036 0xd0405f4083821a 0x6404180250446 0x154c0d7401989b6) (w 0x661dc8018812f 0x7bc11d83150461 0xb2413b84250502 0x6442a98094817f)) (q (w 0x2fc27284a101be 0x25601c84cf08ee 0x140205fc3b309e9 0x20e0418103012a) (w 0x3b200cc0190981 0x2410481210782 0xda417f4095842a 0x58c18781bd038e))) (q (q (w 0x18fc01c80950016 0x25610a85b708d6 0x26a06fc0390031 0x1d8406f84f50a7e) (w 0x136c0418019012a 0x1d6420340198036 0xd4204ac2410107 0xeb41f6409b875a)) (q (w 0x37e086801909f6 0x13ea081c0390769 0x33c14c410d8032 0x97c1fe40cf8482) (w 0x6940d180cf029a 0xa4414082f50d3e 0x138c12084330682 0x22c2504113897e))))) (q (q (q (q (w 0x95c26f818f005e 0x133c1a080950002 0x1172000c11307ea 0x6342a780e505e6) (w 0x95c12382490806 0x1a7c0d281a30106 0x60898001096e 0x136426883050105)) (q (w 0x20c04d80010107 0x608680df0032 0x4340a480570b1d 0x37c00080c7004a) (w 0x122000c4c10032 0xd84054408387ea 0x20c28040958492 0x6405d40838002))) (q (q (w 0x6c04180010022 0x661dc84c08003 0x33a041c3c50222 0xa24005409b8756) (w 0x52422c81ec8153 0x33e1fa806e818f 0x1174180829f00fd 0x11cc140823f047a)) (q (w 0xd040c586a7088e 0x5040a183f50592 0x99405b81ae81bf 0x37c140823f049a) (w 0xfd406781cf0282 0xeec1a085010592 0x20c000803b099e 0x13e412080c68077)))) (q (q (q (w 0xe0416540b780ae 0x13ea063c21503e6 0x133c06780df84f6 0x43ac80b7018e) (w 0xee01d8083042a 0x1392041c1010135 0x15bc03b403b8076 0x5c40c086bd07b6)) (q (w 0xbe10a802f00ea 0x31201dc03b0981 0x2ba03ac639085e 0x133c16480750816) (w 0x81406180050072 0xec000850109ca 0xe41da836480eb 0x1d401d801109f2))) (q (q (w 0xfc400880ba80ef 0x13c01d807500ee 0xb9a01dc0010076 0x10842c5863304fa) (w 0x82c07f877a809f 0x107c213404f809e 0xec28083f1009e 0x107c0e4404f8002)) (q (w 0x1baa027c04f076a 0xbf41b485530aa2 0x29203ac58b05f2 0x18cc19582710476) (w 0x13041dc805700ea 0x1d6000803b009e 0xbe4302802b0595 0x39c1c6402b842a)))))) (q (q (q (q (q (w 0x57c315870b003e 0x1994005820101f6 0x18a410a83cb005e 0xbc1e580750056) (w 0x13c10a80010076 0xae0618060803f 0xbe2c5847b0ce1 0x314396802b01d1)) (q (w 0x3ec3428523002a 0xce4102802f0066 0xcc12981d104b2 0x7c102802f018a) (w 0x5600d80010076 0xfc425880a307e5 0x1ca4208401f883e 0xae00a8553003e))) (q (q (w 0x86430983b507dd 0xc9201dc015083e 0x13e0e584e507ca 0x139403f810909f1) (w 0x18e401d804f099e 0x20417880010056 0x154c00f80a68057 0x83a00fc015083e)) (q (w 0x26201dc1b90c26 0x13e05682eb01d6 0x2a430180ab05d5 0x8641da8467009e) (w 0xac00f841f014e 0xea00fc001002a 0x864000801f036e 0x20a00fc02b002a)))) (q (q (q (w 0x138c27c802b8292 0x541a0800d097e 0x6c00a8729003e 0x2c04680fc801b) (w 0x1420f821908d6 0x2fc00680150002 0x1ac42da400d802a 0x16aa00fc00503e6)) (q (w 0x153c17883d50436 0x8ec09f81af0806 0x154c02b81230872 0x10cc0f98501002a) (w 0x67201dc001001a 0x12ec36c80d50232 0xee21680150076 0x13e19f831d0015))) (q (q (w 0xec0f9860302de 0xee0068001002a 0x543948015002d 0xc4a01dc4e50076) (w 0x133c1fa80150eea 0x5439485010076 0xec26783f501ea 0x48a01dc501002a)) (q (w 0x12f203ac057010a 0x4c403a80d50d3e 0x2061fa826680ef 0xbc415f808b0649) (w 0x7cc3018077009e 0x543ba8081099e 0xec280800d0002 0x1c9408c86ca80ef))))) (q (q (q (q (w 0x4c403b84df09c2 0xee00d80150076 0x5405f83f50869 0x34000801f099e) (w 0x442006c03b0a02 0x54394803b883e 0xbe417d83d680ef 0xb0c22b81848103)) (q (w 0xb6c358816300f6 0xf4c01f831d009e 0x14fc0f986030102 0x403b800d002a) (w 0x543948015002e 0x431b8060802f 0x3600b8015001a 0x440068103081d))) (q (q (w 0x14fa01fc017002a 0x5c01f8435003e 0x3400a85590002 0x3601d82d30003) (w 0x29a00ac2fd0065 0x5e0008501027a 0x23c035401f8ec2 0x15f40e74033870a)) (q (w 0x139404982c5033e 0x1dd400884c10066 0x1fc20281ea8067 0x124a01dc06b00be) (w 0x12840e781f1028e 0x7bc01d84e501b6 0x70c18d822b0476 0x13042778033099e)))) (q (q (q (w 0x37c00883af0022 0x400885010982 0xb4c00b801f001a 0x1d6a000c01b0002) (w 0x362d380270abe 0xd9c00683170581 0x34424a40118002 0x16bc07640178b4e)) (q (w 0x25c096859d00ce 0x177c0c381730556 0x5c13183110eb6 0x1942008c0110002) (w 0x4600080110432 0x400fc0430361 0xee082875a8067 0x4bc136817903e9))) (q (q (w 0x44019875b0076 0x106c20940338002 0x34409f80ed03f6 0x441b385a7004e) (w 0x98a01dc0330002 0x44019803b05ae 0xffc01540118002 0x139426084fb0682)) (q (w 0x13ba008c0110002 0xe7c02e402b881a 0x1a9a019c0f70486 0x6d422e813b067a) (w 0xa0417983490382 0xf6401982910686 0xffc1fd849700ae 0xac1a884ef0982)))))))))) (w 0x4626d80010022 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,248),(1,224851335921670),(2,14698537099),(3,16711803015),(6,1121528813870252176),(7,9187564045425673248975),(8,72846045755024405502369824),(9,9187564045424532250829),(10,8670983144970063683718),(11,1121528813870252177),(12,1687663),(13,33),(14,1053921484755927072),(15,1121528813870252146),(16,2039931),(17,15705170038),(18,1058472921126355058),(19,1121528813870252208),(22,66498963705985443386523794),(23,8523409193480704614602),(24,14430101705),(25,616566985831221819391167176785),(27,128658364293235),(28,15503909071),(30,302090618624732396830691950606),(34,936862535705043083),(35,1085485721589457035),(36,15503843414),(45,1062978718636040331),(49,8892366595152122929266),(52,127558852731015),(54,128658297184374),(55,8188248143),(57,1080984870673580113),(58,72543629796598436663517216),(60,1121520566324584562),(62,995415378846400626),(65,36271944012020027207581728),(66,131947905556559),(67,132506923425997),(68,123709823811729),(72,542281213523760800538707623950),(74,62128917127209),(78,12415631392),(79,1053960524197421170),(80,35969712593148465534861326),(83,8188248174),(87,990912328102019210),(88,1121528264047313014),(89,123709286916303),(90,15436013683),(92,117655932395630),(93,16107126902),(96,75264155603635255575969903),(100,136904701567129),(101,62129655373841),(102,542281209981985938386473713678),(105,62129789796432),(107,8892366595151787335794),(110,15100780689),(113,1058459725509836934),(114,222104838832168),(119,10469908512),(121,128656685514795),(124,1121513419297931378),(131,1035946125889773774),(133,7583563805),(135,127008761061545),(145,542281209871246917803211751438),(151,1121528813870227632),(153,1121528813870276723),(168,75264487703576477149823091),(172,1121514518407086194),(173,60478441472017),(175,1058472919313989746),(177,12013690994),(181,98414478311450),(191,33249481911539516882378766),(203,1085491219147604110),(207,8597196169775274377330),(214,8523382166934332252302),(228,13825425526),(235,8486515702034012422344),(249,120410953375858),(264,134154512908402),(266,129208120270962),(268,15705333875),(274,136903627808882),(275,495439944778072078),(293,134705409843314),(296,116562259992721),(299,7583760416),(312,120410819158130),(323,120410684416114),(326,508967238281003056),(328,53332488618016),(330,136905641074802),(342,4058720595963598790688),(346,16711073902),(347,15436898419),(358,8523409193480435769459),(361,1884271),(363,1121528813870293106),(387,94015626543121),(392,1121528813870358643),(396,1121528814138876018),(399,1121528264047370354),(409,14429610098),(410,1058470171139219594),(411,16711590002),(417,5369356358),(422,136904768725107),(425,1785883),(433,62129386946608),(449,535987736466440234),(451,136904365744242),(453,1058470170803470504),(468,131956832059503),(472,458769),(485,124259511984242),(495,9187518997333362139250),(499,1040449725315309682),(516,127558852731078),(518,63229301416027),(526,8302030246898272804978),(535,114905475383328),(538,13892501614),(540,4026925088),(542,508967238280945681),(543,6174761042),(546,27179237391),(548,224853617901608),(550,3800263490556664102922),(554,9597444144),(557,132506252378321),(559,7583645734),(560,224306009833544),(561,3187019),(572,132505983885488),(587,15436791927),(594,1035945572509343772),(612,1080990368768385136),(643,113813011112078),(644,16108011631),(645,60476361097233),(651,1058459725644046478),(654,6510280784),(667,7674777890844095938602),(673,213310893555784),(678,936862535235272838),(681,1278013),(683,136905372786841),(684,16108044399),(689,1067469673812541582),(690,60480320487438),(704,16107307057),(708,114363102093451),(715,16710967353),(718,16712081577),(726,1085496168627806416),(736,9187564043226247192749),(742,123708950945937),(745,136904701657257),(751,136905574195431),(761,15101173963),(786,1085494518219423945),(789,127008761258150),(794,127558852821063),(801,1121523315976560841),(808,136905372786914),(813,130306826453197),(827,1085496168627699915),(829,9187564044874642219212),(840,123709823811791),(849,123709018407069),(853,15705358447),(855,1040448076048335047),(874,13825605647),(895,508963939007725616),(896,1121528814205788361),(911,876561),(929,1121528814205984849),(933,129207784661199),(937,15436726383),(940,16107815023),(941,136905372786872),(950,117657945514073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2386894,get4 s2386894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2386894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x9040a480a10105 0xffc037805709f6 0x4400080210982 0x92c048401189ca) (w 0x1022015c5df003e 0x3201dc343037e 0xd9c01d823b002e 0x130400080210172)) (q (w 0x5e12080d2801b 0x150a01dc35d09f6 0x84c0fc829d08c6 0x89c28e829103ba) (w 0xa2400580290686 0x21427d8057019a 0x3416c803b00d2 0x13ea01dc01106fa))) (q (q (w 0x5e1ae8017001a 0x13ec12086350685 0x3401d80170432 0x130400080210172) (w 0x196c3a18122801b 0x7cc312815900ae 0x5e00081f300ea 0x18ac0de827107bd)) (q (w 0x82c00580fb02be 0xf2c1c3838b0402 0x194201dc2150ba6 0xf2015c0570056) (w 0xac02b84fb0482 0x5c26780010042 0x362608011001a 0x401080b5014d)))) (q (q (q (w 0xcc03a4017801a 0x125c02b81f30246 0x34000802100de 0x13942608011002e) (w 0x81400280ae801b 0x6f2008c205005e 0x260048079066a 0x32c028824502fd)) (q (w 0x5e27a849302b6 0x2d4015c5090869 0x42838158805f 0x124c1ca843c8067) (w 0xcc01a8059071e 0xccc00582090a12 0x125c2728001000e 0xce27d802f0056))) (q (q (w 0x158c2498307071d 0xd60fe81bb0a2e 0xe5409d83450519 0x12c09c8117071e) (w 0x5240fe84ef006a 0x13ec01985090056 0xe41d680b88067 0xd6000802109f6)) (q (w 0xfe4024403d8066 0x24071838a807f 0x8542e98643070e 0x40038033007a) (w 0x564110805a8013 0xc434880b30016 0xac24b831f0666 0x40048007005e))))) (q (q (q (q (w 0x1c00a80108057 0xd401540118002 0x240158011004a 0x462ac84348013) (w 0x5600080210175 0x1c00283cb0015 0xbc004833b0002 0x11140a280e48057)) (q (w 0xce2268565026e 0xd622f83470705 0x11841798275087d 0x3c422486ff0492) (w 0x117c0198397068a 0x52408c8029006a 0x136c21c81a3034a 0x4003800b0292))) (q (q (w 0x1394277809f0ab2 0x44015849709ea 0xa627d8009005e 0x24014803f0021) (w 0x1340d684928023 0x13d408c81390096 0x58c1438211052a 0x400380050016)) (q (w 0x10ba002c1490ab2 0x2f406c85890eda 0x10414782a7005a 0x8dc02286ae8057) (w 0x5ac00080f904a2 0xab424982f10056 0x12c02681a10aa6 0x4e421c84db099e)))) (q (q (q (w 0x46427283530072 0x1c01084f50016 0x140a485590002 0xae00480290022) (w 0xbd4179809508c1 0x694156800301ca 0x15402984450346 0x139409c843909b6)) (q (w 0xf9c26784f50232 0x524002802b00e2 0x4401480090ab2 0x1734249400389f6) (w 0x13d421c871f0aa6 0x13ec0a480030012 0xedc20640038036 0xadc3a584db09de))) (q (q (w 0x1435582b4800b 0x10d2002c0b50002 0x1401c84cf07f2 0x1db421780c08013) (w 0x401c83bb09ca 0xe42ab80130012 0xdc0008003000a 0x11c0054009800a)) (q (w 0xc00381590666 0x125c21a40118002 0x2400180870022 0x89433d401385a6) (w 0xae009806c8053 0x13d438f80450925 0x11400e402d8016 0x93c016400b8016)))))) (q (q (q (q (q (w 0xac24b809f0052 0xc00080070026 0xc6401140138012 0xc00080130012) (w 0xc6416b867a803b 0x4c00180010012 0x4fc33b85368047 0x8c1b3812f049e)) (q (w 0x7421984f50232 0xc00480130632 0x1940ab40098002 0x8640878197065a) (w 0x3c01386770b5a 0x400283670b82 0x16001800904b2 0xf240ec81530a99))) (q (q (w 0xcdc076839b0e02 0x1c04380110b3a 0x3e00182590002 0x65c09f84550015) (w 0x1a8c2f984790aa6 0x27c19580290062 0x3c3558435092e 0x2412c8001000e)) (q (w 0x1400f80050006 0xc00482590002 0x1d6400640038036 0x165c1b140058006) (w 0xc079400784ae 0x2e00180b08013 0x3e18f807d0111 0x2d4005c00b0001)))) (q (q (q (w 0x4e15a80008023 0x125c0f981070655 0xc008800b05fa 0x42c2524011800a) (w 0x4407784fa803b 0x37400e84c88023 0x2d40028003001e 0x3e008800b0002)) (q (w 0x1f403980a109dd 0x4400580b50752 0xc00786d50b02 0x2e005849709f6) (w 0x3e00280dd01dd 0x4619781510659 0x3841668073000d 0x32400785810022))) (q (q (w 0x2c00183f9099e 0x1e0028001002a 0x120a008c03b0049 0x5c00180090a16) (w 0x5400785810866 0x2c00080070022 0x1600d84fb000a 0x1d4c003c0030019)) (q (w 0x1d4c15a40098006 0xd32005c0010006 0xcac0eb841d06e2 0x1062006c0050006) (w 0x340cf8553013a 0x2c05a80d700c6 0x2400180050002 0x1d4c24b80128013))))) (q (q (w 0x1a004c0090006 0x120a003c0030032 0xaf40df83b10686 0x4cc11d826b030e) (w 0xc188832b0eb6 0x140008009000e 0x133c1fc81c88017 0x401080030016)) (w 0xb5c22d801e8007 0x2400080070006 0x1b000a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h62 h91 h95 h97 h108 h126 h143
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u23 := (R (R (R Z4033 u62 62) u87 87) u126 126)
  have u29 := (R (R (R Z4064 u62 62) u93 93) u126 126)
  have u32 := (R (R (R Z4078 u62 62) u96 96) u126 126)
  have good : Claims4 f s2386894 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1886,Z3080,(R u1 Z9 1)⟩,⟨(R Z510 u66 66),Z2094,Z3896,(R Z510 u66 66)⟩,⟨(R u18 Z983 18),Z2364,(R (R Z4167 u62 62) u126 126),(R u18 Z983 18)⟩,⟨(R u91 Z1381 91),Z2719,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R Z164 u2 2),(R u98 Z1948 98),(R u63 Z3138 63),(R Z164 u2 2)⟩,⟨Z618,(R u34 Z2135 34),(R (R Z3939 u62 62) u126 126),Z618⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2435,(R (R (R Z1075 u81 81) u87 87) u93 93),(R (R (R Z1075 u81 81) u87 87) u93 93)⟩,⟨Z1500,(R (R Z2800 u114 114) u126 126),Z1500,Z1500⟩⟩,⟨⟨Z275,Z2019,(R u63 (R u32 Z3274 32) 63),Z275⟩,⟨Z777,(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z4113 u62 62) u126 126),Z777⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2594,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1752,(R Z2884 u184 184),Z1752,Z1752⟩⟩,⟨⟨(R Z377 u136 136),Z2052,Z3641,(R Z377 u136 136)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2302 u173 173),Z4137,(R (R Z824 u79 79) u96 96)⟩,⟨(R u91 Z1265 91),Z2666,(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1894,(R Z3092 u188 188),(R u65 Z28 65)⟩,⟨(R u91 Z546 91),Z2103,Z3909,(R u91 Z546 91)⟩,⟨(R u82 Z1000 82),(R Z2380 u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 Z1406 32),Z2736,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨Z194,(R Z1983 u167 167),(R u63 Z3233 63),Z194⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2160 98),Z3952,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u82 Z1103 82),Z2476,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R Z1548 u93 93) u96 96) u126 126),(R u63 Z2811 63),(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z1548 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R Z295 u66 66),Z2028,Z3328,(R Z295 u66 66)⟩,⟨(R u15 Z784 15),Z2229,Z4120,(R u15 Z784 15)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2614,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1779,(R (R Z2909 u119 119) u128 128),Z1779,Z1779⟩⟩,⟨⟨Z399,Z2056,Z3726,Z399⟩,⟨(R u82 Z907 82),(R Z2324 u111 111),Z4154,(R u82 Z907 82)⟩,⟨(R u18 Z1299 18),Z2679,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1837 98),Z2995,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1903 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u65 Z117 65)⟩,⟨(R Z560 u79 79),(R Z2114 u97 97),Z3916,(R Z560 u79 79)⟩,⟨(R u82 Z1010 82),(R u63 Z2390 63),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u91 Z1424 91),(R Z2751 u125 125),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z2005 u111 111) u119 119),(R u63 Z3239 63),(R u65 Z227 65)⟩,⟨(R (R Z667 u79 79) u93 93),(R Z2191 u171 171),Z3959,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1120 82),(R (R Z2487 u108 108) u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u160 160),(R u63 Z2820 63),(R (R u32 (R Z1630 u31 31) 32) u160 160),(R (R u32 (R Z1630 u31 31) 32) u160 160)⟩⟩,⟨⟨(R u23 Z310 23),Z2041,Z3495,(R u23 Z310 23)⟩,⟨(R u32 Z791 32),Z2240,Z4124,(R u32 Z791 32)⟩,⟨(R u32 Z1202 32),Z2630,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1791,Z2946,Z1791,Z1791⟩⟩,⟨⟨Z406,Z2063,Z3774,Z406⟩,⟨(R u23 Z924 23),Z2329,Z4158,(R u23 Z924 23)⟩,⟨(R u82 Z1323 82),Z2690,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1854,(R u63 Z3019 63),Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1936 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z127 65)⟩,⟨Z597,(R u34 Z2119 34),Z3931,Z597⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u63 (R u15 Z2398 15) 63),(R u29 (R u23 Z1038 23) 29),(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u29 Z1456 29),Z2782,(R u29 Z1456 29),(R u29 Z1456 29)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2010 u111 111) u119 119),(R u63 Z3270 63),(R u65 Z237 65)⟩,⟨Z719,(R Z2196 u171 171),Z4108,Z719⟩,⟨(R (R (R u23 Z1153 23) u31 31) u151 151),Z2525,(R (R (R u23 Z1153 23) u31 31) u151 151),(R (R (R u23 Z1153 23) u31 31) u151 151)⟩,⟨(R u98 Z1736 98),(R u63 (R u23 Z2826 23) 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z330,Z2045,Z3613,Z330⟩,⟨Z814,Z2276,Z4131,Z814⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z2645 u119 119) u123 123),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z1796 u97 97),(R (R Z2959 u123 123) u125 125),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u65 Z447 65),Z2077,Z3857,(R u65 Z447 65)⟩,⟨(R u91 Z952 91),Z2356,Z4163,(R u91 Z952 91)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z2697 u114 114),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R Z1877 u33 33),(R u63 Z3030 63),(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1887,Z3081,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,Z2096,Z3906,Z512⟩,⟨(R u18 Z985 18),Z2368,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z2722 u181 181),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩⟩,⟨⟨Z185,Z1958,(R u63 (R u29 Z3139 29) 63),Z185⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z2148 98),Z3949,(R u29 (R u15 Z621 15) 29)⟩,⟨Z1076,(R Z2458 u176 176),Z1076,Z1076⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2804 u114 114) u126 126),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨Z276,Z2020,Z3317,Z276⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z2222 u111 111) u123 123),Z4114,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2602,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1763,Z2897,Z1763,Z1763⟩⟩,⟨⟨Z384,Z2053,Z3661,Z384⟩,⟨(R (R Z828 u79 79) u96 96),Z2307,Z4139,(R (R Z828 u79 79) u96 96)⟩,⟨(R u91 Z1277 91),(R Z2670 u50 50),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R u98 Z1826 98),Z2965,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1898,(R Z3094 u188 188),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u91 Z548 91),Z2106,Z3912,(R u91 Z548 91)⟩,⟨(R u82 Z1007 82),(R Z2381 u126 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u32 Z1407 32),(R (R Z2747 u119 119) u125 125),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1984 u167 167),(R u63 Z3234 63),(R u65 Z221 65)⟩,⟨Z651,(R u98 Z2163 98),Z3955,Z651⟩,⟨(R u82 Z1109 82),(R (R (R Z2482 u108 108) u111 111) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1549 u93 93) u96 96) u126 126),(R u63 Z2814 63),(R (R (R Z1549 u93 93) u96 96) u126 126),(R (R (R Z1549 u93 93) u96 96) u126 126)⟩⟩,⟨⟨Z300,Z2031,Z3357,Z300⟩,⟨(R u32 (R u15 Z785 15) 32),Z2230,Z4121,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u23 Z1192 23),(R Z2615 u179 179),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1780,(R (R Z2910 u119 119) u128 128),Z1780,Z1780⟩⟩,⟨⟨Z401,Z2057,Z3730,Z401⟩,⟨(R u82 Z910 82),(R (R Z2325 u111 111) u125 125),Z4155,(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),Z2680,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1841 98),Z3007,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),(R u65 Z118 65)⟩,⟨Z565,(R Z2115 u97 97),(R (R Z3917 u62 62) u126 126),Z565⟩,⟨(R u82 Z1011 82),(R u63 (R u15 Z2392 15) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u91 Z1429 91),(R (R Z2752 u119 119) u125 125),(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z231 65),(R Z2006 u111 111),(R u63 Z3241 63),(R u65 Z231 65)⟩,⟨(R (R Z668 u79 79) u93 93),(R Z2192 u171 171),(R (R Z3960 u62 62) u126 126),(R (R Z668 u79 79) u93 93)⟩,⟨Z1126,Z2488,Z1126,Z1126⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u160 160),(R u63 (R u23 Z2821 23) 63),(R (R u32 (R Z1631 u31 31) 32) u160 160),(R (R u32 (R Z1631 u31 31) 32) u160 160)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z2042,Z3496,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u32 Z793 32),Z2242,Z4127,(R u32 Z793 32)⟩,⟨Z1224,Z2636,Z1224,Z1224⟩,⟨Z1792,Z2947,Z1792,Z1792⟩⟩,⟨⟨(R u1 Z415 1),Z2064,Z3794,(R u1 Z415 1)⟩,⟨(R u23 Z936 23),Z2330,Z4160,(R u23 Z936 23)⟩,⟨(R u82 Z1329 82),Z2691,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1866,(R u63 Z3023 63),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1937 98),(R u63 Z3135 63),(R u65 Z128 65)⟩,⟨Z608,(R u34 Z2122 34),Z3934,Z608⟩,⟨Z1059,(R u63 Z2399 63),Z1059,Z1059⟩,⟨(R (R (R u29 Z1470 29) u31 31) u157 157),Z2783,(R (R (R u29 Z1470 29) u31 31) u157 157),(R (R (R u29 Z1470 29) u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z238 65),Z2011,(R u63 (R u32 Z3271 32) 63),(R u65 Z238 65)⟩,⟨Z720,Z2211,Z4109,Z720⟩,⟨(R (R (R u23 Z1154 23) u31 31) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R u23 Z1154 23) u31 31) u151 151),(R (R (R u23 Z1154 23) u31 31) u151 151)⟩,⟨(R u98 Z1739 98),Z2859,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z333,Z2046,Z3632,Z333⟩,⟨Z816,(R Z2297 u173 173),(R (R Z4132 u62 62) u126 126),Z816⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z2646 u119 119) u123 123),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1799,(R (R Z2960 u123 123) u125 125),Z1799,Z1799⟩⟩,⟨⟨(R u65 Z449 65),(R Z2089 u33 33),Z3866,(R u65 Z449 65)⟩,⟨(R u91 Z963 91),Z2357,(R (R Z4164 u62 62) u126 126),(R u91 Z963 91)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z2699 u114 114),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z1880,(R u63 Z3035 63),Z1880,Z1880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1892,Z3085,(R u65 Z24 65)⟩,⟨(R u15 Z519 15),Z2100,Z3907,(R u15 Z519 15)⟩,⟨(R u82 Z997 82),Z2370,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z2726 u181 181),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1979 u167 167),(R u63 (R u29 Z3140 29) 63),(R Z188 u66 66)⟩,⟨(R u15 Z622 15),(R u98 Z2151 98),Z3950,(R u15 Z622 15)⟩,⟨(R u18 Z1087 18),(R Z2459 u176 176),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z2805 u114 114) u126 126),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨Z277,Z2021,Z3325,Z277⟩,⟨(R u15 Z782 15),Z2224,Z4115,(R u15 Z782 15)⟩,⟨(R u23 Z1189 23),Z2603,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z1777,(R (R Z2906 u119 119) u128 128),Z1777,Z1777⟩⟩,⟨⟨Z387,Z2054,Z3697,Z387⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2309,(R (R Z4140 u62 62) u126 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1286 u81 81) u93 93),(R Z2671 u50 50),(R (R Z1286 u81 81) u93 93),(R (R Z1286 u81 81) u93 93)⟩,⟨(R u98 Z1828 98),(R (R Z2990 u50 50) u62 62),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1900 u97 97),(R Z3096 u188 188),(R u1 Z100 1)⟩,⟨(R u91 Z554 91),Z2109,Z3913,(R u91 Z554 91)⟩,⟨(R u82 Z1008 82),(R u63 Z2385 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u32 Z1412 32),(R (R Z2748 u119 119) u125 125),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z225 65),Z1985,(R u63 Z3237 63),(R u65 Z225 65)⟩,⟨Z653,Z2173,Z3956,Z653⟩,⟨(R u82 Z1113 82),(R (R (R Z2484 u108 108) u111 111) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R (R Z1550 u93 93) u96 96) u126 126),(R u63 (R u23 Z2815 23) 63),(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R (R Z1550 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z2039,Z3488,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u15 Z786 15),Z2232,Z4122,(R u15 Z786 15)⟩,⟨(R u32 Z1197 32),(R Z2619 u179 179),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1789,Z2912,Z1789,Z1789⟩⟩,⟨⟨Z402,Z2059,Z3756,Z402⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2326 u111 111) u125 125),Z4156,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1306 18),Z2681,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z1850 u108 108),(R (R Z3016 u114 114) u126 126),(R Z1850 u108 108),(R Z1850 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1916 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z125 65)⟩,⟨(R Z586 u140 140),(R Z2116 u97 97),Z3918,(R Z586 u140 140)⟩,⟨(R u82 Z1012 82),(R u63 Z2394 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u91 Z1430 91),Z2753,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2008 u111 111) u119 119),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u65 Z232 65)⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2193 u171 171),Z4104,(R (R Z670 u79 79) u93 93)⟩,⟨(R u23 Z1133 23),Z2499,(R u23 Z1133 23),(R u23 Z1133 23)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2823 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z2043,Z3500,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u32 Z796 32),Z2247,Z4128,(R u32 Z796 32)⟩,⟨Z1227,(R (R Z2641 u119 119) u123 123),Z1227,Z1227⟩,⟨(R Z1794 u97 97),Z2948,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z443 65),Z2071,Z3800,(R u65 Z443 65)⟩,⟨(R (R Z941 u17 17) u27 27),Z2331,(R (R Z4161 u62 62) u126 126),(R (R Z941 u17 17) u27 27)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z2693,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z1867,(R u63 Z3024 63),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1942 98),(R u63 Z3136 63),(R u65 Z129 65)⟩,⟨(R Z615 u108 108),(R u34 Z2128 34),Z3935,(R Z615 u108 108)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R u63 (R u15 Z2401 15) 63),(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u157 157),Z2789,(R (R (R u29 Z1471 29) u31 31) u157 157),(R (R (R u29 Z1471 29) u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z239 65),Z2013,(R u63 Z3272 63),(R u65 Z239 65)⟩,⟨Z722,(R (R (R Z2217 u108 108) u111 111) u123 123),Z4110,Z722⟩,⟨(R (R (R u23 Z1155 23) u31 31) u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R u23 Z1155 23) u31 31) u151 151),(R (R (R u23 Z1155 23) u31 31) u151 151)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2881 u184 184),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2047,Z3633,(R (R Z347 u79 79) u87 87)⟩,⟨Z818,(R Z2299 u173 173),Z4135,Z818⟩,⟨Z1235,Z2647,Z1235,Z1235⟩,⟨(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2091,Z3868,(R u65 Z450 65)⟩,⟨(R (R Z966 u81 81) u87 87),Z2359,Z4165,(R (R Z966 u81 81) u87 87)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z2700,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z1881,(R Z3042 u27 27),Z1881,Z1881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1893,Z3091,(R u65 Z25 65)⟩,⟨(R u91 Z541 91),Z2102,Z3908,(R u91 Z541 91)⟩,⟨(R u82 Z998 82),(R Z2376 u126 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1394,Z2732,Z1394,Z1394⟩⟩,⟨⟨(R Z191 u66 66),(R Z1982 u167 167),(R u63 Z3232 63),(R Z191 u66 66)⟩,⟨(R u29 Z628 29),(R u98 Z2152 98),Z3951,(R u29 Z628 29)⟩,⟨(R u18 Z1093 18),(R Z2460 u176 176),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R u63 Z2808 63),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨Z287,Z2025,Z3327,Z287⟩,⟨(R u32 (R u15 Z783 15) 32),Z2228,Z4118,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2609,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1778,(R (R Z2907 u119 119) u128 128),Z1778,Z1778⟩⟩,⟨⟨Z395,Z2055,Z3704,Z395⟩,⟨(R u82 Z906 82),(R (R Z2323 u111 111) u125 125),Z4153,(R u82 Z906 82)⟩,⟨(R u18 Z1293 18),Z2678,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u98 Z1829 98),Z2994,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1901 u97 97),Z3112,(R u65 Z115 65)⟩,⟨(R u91 Z558 91),(R Z2112 u97 97),Z3914,(R u91 Z558 91)⟩,⟨(R u82 Z1009 82),(R u63 Z2388 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1413 32),(R (R Z2750 u119 119) u125 125),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z226 65),Z1991,(R u63 Z3238 63),(R u65 Z226 65)⟩,⟨(R (R Z665 u79 79) u93 93),Z2178,Z3957,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1115 82),(R (R (R Z2486 u108 108) u111 111) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u160 160),(R u63 Z2817 63),(R (R u32 (R Z1629 u31 31) 32) u160 160),(R (R u32 (R Z1629 u31 31) 32) u160 160)⟩⟩,⟨⟨(R u15 Z309 15),Z2040,Z3489,(R u15 Z309 15)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2233,(R (R Z4123 u62 62) u126 126),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u32 Z1200 32),Z2623,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1790,(R Z2933 u185 185),Z1790,Z1790⟩⟩,⟨⟨Z405,Z2060,Z3773,Z405⟩,⟨Z917,(R (R Z2328 u111 111) u125 125),(R (R Z4157 u62 62) u126 126),Z917⟩,⟨(R u82 Z1316 82),Z2682,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1852,(R (R Z3017 u114 114) u126 126),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1932 98),(R (R Z3121 u108 108) u123 123),(R u65 Z126 65)⟩,⟨(R Z588 u140 140),Z2117,Z3928,(R Z588 u140 140)⟩,⟨Z1023,(R u63 Z2396 63),Z1023,Z1023⟩,⟨Z1440,Z2756,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2009 u111 111) u119 119),(R u63 Z3269 63),(R u65 Z233 65)⟩,⟨Z671,(R Z2195 u171 171),Z4105,Z671⟩,⟨(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R (R u23 Z1151 23) u31 31) u151 151)⟩,⟨(R u98 Z1735 98),(R u63 (R u23 Z2824 23) 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z2044,Z3553,(R u23 (R u15 Z320 15) 23)⟩,⟨(R u32 Z797 32),Z2249,Z4129,(R u32 Z797 32)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2642 u119 119) u123 123),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z1795 u97 97),Z2958,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u65 Z446 65),Z2076,Z3848,(R u65 Z446 65)⟩,⟨(R u91 Z951 91),Z2333,Z4162,(R u91 Z951 91)⟩,⟨(R u91 Z1369 91),(R Z2696 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z1875 u33 33),(R u63 Z3029 63),(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1943 98),(R u63 (R u29 Z3137 29) 63),(R u65 Z130 65)⟩,⟨(R Z616 u108 108),(R u34 Z2134 34),Z3936,(R Z616 u108 108)⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),(R u63 (R u15 Z2402 15) 63),(R (R (R Z1071 u81 81) u87 87) u93 93),(R (R (R Z1071 u81 81) u87 87) u93 93)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u157 157),Z2795,(R (R (R u29 Z1473 29) u31 31) u157 157),(R (R (R u29 Z1473 29) u31 31) u157 157)⟩⟩,⟨⟨Z244,Z2016,(R u63 (R u32 Z3273 32) 63),Z244⟩,⟨Z723,(R (R (R Z2219 u108 108) u111 111) u123 123),Z4112,Z723⟩,⟨Z1182,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1182,Z1182⟩,⟨Z1746,(R Z2883 u184 184),Z1746,Z1746⟩⟩,⟨⟨Z353,Z2051,Z3639,Z353⟩,⟨Z821,(R Z2300 u173 173),Z4136,Z821⟩,⟨(R (R Z1259 u17 17) u27 27),Z2652,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R u34 Z1811 34),(R Z2962 u123 123),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2093,Z3895,(R u65 Z452 65)⟩,⟨(R u18 Z971 18),Z2362,(R (R Z4166 u62 62) u126 126),(R u18 Z971 18)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z2710,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z1882,Z3071,Z1882,Z1882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
