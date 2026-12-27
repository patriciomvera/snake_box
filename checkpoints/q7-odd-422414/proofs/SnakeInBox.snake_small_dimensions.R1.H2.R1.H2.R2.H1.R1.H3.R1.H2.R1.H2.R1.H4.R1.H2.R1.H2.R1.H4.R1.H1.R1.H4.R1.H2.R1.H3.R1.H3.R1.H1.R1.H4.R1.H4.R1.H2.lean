import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 155659) (lf 12416639155) (lf 129758144315562) (lf 155659)) (node (lf 1812111379) (lf 1035945575462789254) (lf 942139) (lf 1812111379)) (node (lf 10537361555) (lf 8855446076609772716176) (lf 3359079) (lf 10537361555)) (node (lf 15637881001) (lf 1663131) (lf 123157516910646) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 101717107875993) (lf 1657386792527921232) (lf 7305658333200028598407)) (node (lf 117108257235091) (lf 13893214411) (lf 3440927) (lf 117108257235091)) (node (lf 1288047087694594062) (lf 16443416787) (lf 3539321) (lf 1288047087694594062)) (node (lf 12685025453) (lf 16980385949) (lf 1835104) (lf 12685025453))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 133605898215603) (lf 13624270987)) (node (lf 87421443301511) (lf 1695823) (lf 3309875) (lf 87421443301511)) (node (lf 53328528777241) (lf 118761685827734) (lf 85772107743256) (lf 53328528777241)) (node (lf 132503030800529) (lf 16242262243) (lf 128657893703776) (lf 132503030800529))) (node (node (lf 5301854223) (lf 1745101) (lf 1135043461982617780) (lf 5301854223)) (node (lf 1253401) (lf 62128917192721) (lf 3490127) (lf 1253401)) (node (lf 3691323431) (lf 136903762043081) (lf 100066161770526) (lf 3691323431)) (node (lf 3825639475) (lf 132506789404841) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 1204363) (lf 100617327796375) (lf 139104396091627) (lf 1204363)) (node (lf 5570453523) (lf 14564270279) (lf 16980484285) (lf 5570453523)) (node (lf 10671579283) (lf 14430150867) (lf 3539303) (lf 10671579283)) (node (lf 10994736881380184383498) (lf 1843405) (lf 136351656640566) (lf 10994736881380184383498))) (node (node (lf 92919001391241) (lf 136901614182553) (lf 132506990739664) (lf 92919001391241)) (node (lf 1237015) (lf 13893197963) (lf 3195173) (lf 1237015)) (node (lf 10671579287) (lf 2007253) (lf 83572547584016) (lf 10671579287)) (node (lf 15906349229) (lf 1843297) (lf 1982578) (lf 15906349229))) (node (node (lf 86321394720907) (lf 139100906021037) (lf 133605831098546) (lf 86321394720907)) (node (lf 118209782161559) (lf 1504245711217672206) (lf 3506487) (lf 118209782161559)) (node (lf 88521223381137) (lf 53332287348809) (lf 1245208) (lf 88521223381137)) (node (lf 32439284424723) (lf 1612345848116068390) (lf 138553498501216) (lf 32439284424723))) (node (node (lf 113809185431687) (lf 12027736546106405347334) (lf 1693419988130136120) (lf 113809185431687)) (node (lf 7969714099905612644488) (lf 132505178595529) (lf 3424599) (lf 7969714099905612644488)) (node (lf 100066833784966) (lf 123709622493337) (lf 117658348077086) (lf 100066833784966)) (node (lf 12685058227) (lf 136905372803241) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 31339772813337) (lf 139104127639725) (lf 9597689991)) (node (lf 10403111059) (lf 15638077641) (lf 3326211) (lf 10403111059)) (node (lf 6862900449933387776138) (lf 16309215443) (lf 3482023) (lf 6862900449933387776138)) (node (lf 129205167022219) (lf 1745053) (lf 123157785346106) (lf 129205167022219))) (node (node (lf 1812062219) (lf 3959840795) (lf 1085497268139327664) (lf 1812062219)) (node (lf 47832447000599) (lf 7315497035) (lf 3326245) (lf 47832447000599)) (node (lf 1318945) (lf 1540279456911474758) (lf 102264245534736) (lf 1318945)) (node (lf 166029477330958) (lf 193520556703776) (lf 126457662455886) (lf 166029477330958))) (node (node (lf 1171471) (lf 1532087) (lf 139104933028083) (lf 1171471)) (node (lf 118209782210711) (lf 114363102445710) (lf 3547567) (lf 118209782210711)) (node (lf 1008894837821505688) (lf 53332287332377) (lf 128653061865496) (lf 1008894837821505688)) (node (lf 133603213615283) (lf 127558852821158) (lf 138553901154406) (lf 133603213615283))) (node (node (lf 7600770206283894702214) (lf 127008023060679) (lf 136905574121656) (lf 7600770206283894702214)) (node (lf 1269787) (lf 132505178595473) (lf 3318163) (lf 1269787)) (node (lf 11879653543) (lf 136903761928345) (lf 131951999451166) (lf 11879653543)) (node (lf 16443187381) (lf 1117020816129196200) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 13355835527) (lf 66524279136281) (lf 1080994218401956012) (lf 13355835527)) (node (lf 14161240211) (lf 15638012041) (lf 3514795) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 1089988771796639890) (lf 3252619) (lf 6936696433977169445004)) (node (lf 3288703019) (lf 16980386005) (lf 136351925076026) (lf 3288703019))) (node (node (lf 5033517067) (lf 103916399648939) (lf 63228563054643) (lf 5033517067)) (node (lf 47830836371463) (lf 1712333) (lf 3457327) (lf 47830836371463)) (node (lf 18144022437905) (lf 119311441748167) (lf 128652524994576) (lf 18144022437905)) (node (lf 7583703085) (lf 194621209395299) (lf 138552290541646) (lf 7583703085))) (node (node (lf 2080497675) (lf 696397) (lf 139104664576181) (lf 2080497675)) (node (lf 7896026205551489900690) (lf 62127843434573) (lf 3342667) (lf 7896026205551489900690)) (node (lf 1482921) (lf 136903762043093) (lf 1277980) (lf 1482921)) (node (lf 133603213598867) (lf 66528037642343) (lf 138554169589866) (lf 133603213598867))) (node (node (lf 7674566190327676371080) (lf 127007486173319) (lf 1024115) (lf 7674566190327676371080)) (node (lf 32437673615379) (lf 132506252353737) (lf 3490145) (lf 32437673615379)) (node (lf 12416589993) (lf 9150593986187843141784) (lf 102266795671606) (lf 12416589993)) (node (lf 1396146674501828646) (lf 130307900334251) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 141838208024582) (lf 101717107957911) (lf 1062978719843958954) (lf 141838208024582)) (node (lf 1812127763) (lf 1646665) (lf 876603) (lf 1812127763)) (node (lf 102814874558603) (lf 1728595) (lf 3424615) (lf 102814874558603)) (node (lf 15637749897) (lf 14161633435) (lf 126456051843126) (lf 15637749897))) (node (node (lf 84122371432583) (lf 136901614297257) (lf 1657386792527921200) (lf 84122371432583)) (node (lf 99516339658901) (lf 129206509478091) (lf 3473695) (lf 99516339658901)) (node (lf 1288047087694561294) (lf 14295916693) (lf 3187075) (lf 1288047087694561294)) (node (lf 11879686285) (lf 16980287645) (lf 1884262) (lf 11879686285))) (node (node (lf 11476885643) (lf 103916399665309) (lf 134156727894226) (lf 11476885643)) (node (lf 118208171548823) (lf 1504246261309063238) (lf 3359031) (lf 118208171548823)) (node (lf 53328528777233) (lf 118211594469526) (lf 86871619387416) (lf 53328528777233)) (node (lf 97318323159184) (lf 1892455) (lf 131956428636256) (lf 97318323159184))) (node (node (lf 87420906365067) (lf 14228750536) (lf 2039929) (lf 87420906365067)) (node (lf 84628054252200188107210772) (lf 132505178595533) (lf 3539279) (lf 84628054252200188107210772)) (node (lf 6912663591) (lf 119311441666201) (lf 102265185058846) (lf 6912663591)) (node (lf 7852171315) (lf 136904835915977) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 9799024774) (lf 12282290327) (lf 132507057873101) (lf 9799024774)) (node (lf 10134659219) (lf 15638012103) (lf 139104597409980) (lf 10134659219)) (node (lf 10671579275) (lf 133605092925651) (lf 3211625) (lf 10671579275)) (node (lf 102815948431499) (lf 2072801) (lf 138550679928886) (lf 102815948431499))) (node (node (lf 110511187435657) (lf 833265998702641304) (lf 132506990739632) (lf 110511187435657)) (node (lf 17044108140563) (lf 129206509461643) (lf 3227941) (lf 17044108140563)) (node (lf 10671579279) (lf 1745045) (lf 85771570872336) (lf 10671579279)) (node (lf 8707709976289488486540) (lf 53332287299617) (lf 2031736) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 2007157) (lf 95118293082253)) (node (lf 118208171532435) (lf 114363102478534) (lf 3522871) (lf 118208171532435)) (node (lf 123705863938193) (lf 66526963769431) (lf 117657945423896) (lf 123705863938193)) (node (lf 11289920815357093109778) (lf 1612345298024710182) (lf 128658296356966) (lf 11289920815357093109778))) (node (node (lf 113810124955787) (lf 118211393167559) (lf 1693419987324829752) (lf 113810124955787)) (node (lf 7969822186296669536392) (lf 114912858284177) (lf 3473751) (lf 7969822186296669536392)) (node (lf 126456052383911) (lf 136903762026649) (lf 123155906297886) (lf 126456052383911)) (node (lf 16443154611) (lf 132506789159081) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208302727) (lf 66524279136309) (lf 130307900154029) (lf 11208302727)) (node (lf 12013723795) (lf 14027399305) (lf 3350935) (lf 12013723795)) (node (lf 86322065875085) (lf 14430134419) (lf 3506545) (lf 86322065875085)) (node (lf 102266125508746) (lf 2072781) (lf 126456320278586) (lf 102266125508746))) (node (node (lf 5033287691) (lf 3959775259) (lf 1990771) (lf 5033287691)) (node (lf 47830836371475) (lf 14027432139) (lf 3244331) (lf 47830836371475)) (node (lf 18144022470681) (lf 1540279456911474710) (lf 1179664) (lf 18144022470681)) (node (lf 166029074677774) (lf 1585320401054597152) (lf 128656685744206) (lf 166029074677774))) (node (node (lf 2080514063) (lf 1532063) (lf 136905641320661) (lf 2080514063)) (node (lf 118209782145159) (lf 113813011087502) (lf 3178821) (lf 118209782145159)) (node (lf 1008894837821505680) (lf 53332287234073) (lf 136349643374616) (lf 1008894837821505680)) (node (lf 133602810945683) (lf 127558852591782) (lf 131957099724906) (lf 133602810945683))) (node (node (lf 927820697673220230) (lf 118210990497927) (lf 136905573990584) (lf 927820697673220230)) (node (lf 17044376608787) (lf 132506252353741) (lf 3375457) (lf 17044376608787)) (node (lf 12416524455) (lf 9150593986187843240136) (lf 133051511095326) (lf 12416524455)) (node (lf 12685058197) (lf 1117024664621220008) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 11208417415) (lf 11511025036863824265240) (lf 1135037413930401964) (lf 11208417415)) (node (lf 14161436819) (lf 8560262142083443769480) (lf 3547567) (lf 14161436819)) (node (lf 1302559) (lf 5973385299) (lf 3375481) (lf 1302559)) (node (lf 11879686315) (lf 15101239453) (lf 138550948364346) (lf 11879686315))) (node (node (lf 9597722763) (lf 12550824107) (lf 134706483716307) (lf 9597722763)) (node (lf 47832447049751) (lf 15906513101) (lf 3506479) (lf 47832447049751)) (node (lf 53328528793625) (lf 118211661586583) (lf 131951059927056) (lf 53328528793625)) (node (lf 7583703081) (lf 133606435250403) (lf 123159664394326) (lf 7583703081))) (node (node (lf 2080497671) (lf 178126521466952) (lf 139104933028053) (lf 2080497671)) (node (lf 7896026202252887867526) (lf 62128917192783) (lf 3359055) (lf 7896026202252887867526)) (node (lf 1482925) (lf 119311441764505) (lf 113260167282716) (lf 1482925)) (node (lf 837769598330101906) (lf 13282160193960348811304) (lf 138554572243056) (lf 837769598330101906))) (node (node (lf 7674638256168252850316) (lf 127008023044231) (lf 1024107) (lf 7674638256168252850316)) (node (lf 32437673615371) (lf 123709085524113) (lf 3514795) (lf 32437673615371)) (node (lf 11879653513) (lf 9150593986187708924056) (lf 1490998) (lf 11879653513)) (node (lf 1396146674501828630) (lf 130307900137643) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1138823) (lf 12416639143) (lf 129207784521898) (lf 1138823)) (node (lf 5570224147) (lf 5973352521) (lf 2072701) (lf 5570224147)) (node (lf 10537361547) (lf 47834460741651) (lf 3457383) (lf 10537361547)) (node (lf 8560118009301034123400) (lf 14094516378) (lf 128655075131446) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 136901614297241) (lf 1657386792527724592) (lf 110510650499207)) (node (lf 117108525703317) (lf 15772262603) (lf 3490079) (lf 117108525703317)) (node (lf 1288046537603203086) (lf 1777877) (lf 3219847) (lf 1288046537603203086)) (node (lf 15906250925) (lf 16980222109) (lf 1917034) (lf 15906250925))) (node (node (lf 13624369291) (lf 139100906021045) (lf 134156727894194) (lf 13624369291)) (node (lf 100615582834823) (lf 1504246261309063182) (lf 3424567) (lf 100615582834823)) (node (lf 53328528744465) (lf 1777753) (lf 100065759117336) (lf 53328528744465)) (node (lf 131953275011240) (lf 1612345848116297798) (lf 133055940280416) (lf 131953275011240))) (node (node (lf 113809185431691) (lf 1630279) (lf 1693419988130267224) (lf 113809185431691)) (node (lf 119307817394325) (lf 114912858316945) (lf 3342675) (lf 119307817394325)) (node (lf 127004935774343) (lf 136903762043033) (lf 1294366) (lf 127004935774343)) (node (lf 7852204085) (lf 136904835915945) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 132507057873069) (lf 1105927)) (node (lf 10403094675) (lf 13490512009) (lf 3285391) (lf 10403094675)) (node (lf 12550627475) (lf 118211795902611) (lf 3375473) (lf 12550627475)) (node (lf 129205167038635) (lf 1843357) (lf 1523770) (lf 129205167038635))) (node (node (lf 110512261243017) (lf 1116994424628740264) (lf 132506990543024) (lf 110512261243017)) (node (lf 30238650343447) (lf 15772246155) (lf 3260709) (lf 30238650343447)) (node (lf 10671546511) (lf 1761367) (lf 86871082516496) (lf 10671546511)) (node (lf 166029477363750) (lf 193520556769360) (lf 2064508) (lf 166029477363750))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 66528306159701) (lf 112710479126669)) (node (lf 118209782145171) (lf 936862535504150670) (lf 3211577) (lf 118209782145171)) (node (lf 123705863905425) (lf 53332287348761) (lf 123155503644696) (lf 123705863905425)) (node (lf 133602945179827) (lf 128108608643271) (lf 131956831289446) (lf 133602945179827))) (node (node (lf 113810124955783) (lf 127007486189767) (lf 136905641238745) (lf 113810124955783)) (node (lf 7969822190145161576584) (lf 132506252353743) (lf 3490135) (lf 7969822190145161576584)) (node (lf 126455112851590) (lf 136904298930377) (lf 126454441230366) (lf 126455112851590)) (node (lf 12685090997) (lf 136904835670185) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 10134610055) (lf 31339772715033) (lf 139104396091597) (lf 10134610055)) (node (lf 14161207443) (lf 15638143177) (lf 3449251) (lf 14161207443)) (node (lf 10537361557) (lf 133605092909203) (lf 3539313) (lf 10537361557)) (node (lf 128654404575370) (lf 1679517) (lf 128655343566906) (lf 128654404575370))) (node (node (lf 2885902347) (lf 12685107379) (lf 7852679219) (lf 2885902347)) (node (lf 47832446984211) (lf 1679563) (lf 3359023) (lf 47832446984211)) (node (lf 18144022470673) (lf 1540279456911376406) (lf 113259361976336) (lf 18144022470673)) (node (lf 1450033) (lf 123709555343520) (lf 131955220676686) (lf 1450033))) (node (node (lf 43432789811215) (lf 1499295) (lf 136905641320629) (lf 43432789811215)) (node (lf 6715326495144419672198) (lf 1712209) (lf 3342661) (lf 6715326495144419672198)) (node (lf 160532187676712) (lf 66526963769369) (lf 138548666662936) (lf 160532187676712)) (node (lf 133603213631667) (lf 127008761233574) (lf 133056611369066) (lf 133603213631667))) (node (node (lf 927828394254614662) (lf 127008023109831) (lf 136904768684216) (lf 927828394254614662)) (node (lf 17044376608779) (lf 123709085556881) (lf 3440993) (lf 17044376608779)) (node (lf 11342766217) (lf 8265118743802991411352) (lf 136350046027806) (lf 11342766217)) (node (lf 9002857885867424759956) (lf 1925227) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 13355901063) (lf 101717107974297) (lf 1135039063399170220) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 1663051) (lf 3522841) (lf 7748434236364146507923)) (node (lf 17044242358287) (lf 14564368595) (lf 3424633) (lf 17044242358287)) (node (lf 12684992683) (lf 16980385997) (lf 1687630) (lf 12684992683))) (node (node (lf 10403045515) (lf 12550824091) (lf 134706483716275) (lf 10403045515)) (node (lf 100615582834835) (lf 1941709) (lf 3522863) (lf 100615582834835)) (node (lf 53328528793617) (lf 118761685926086) (lf 136349106503696) (lf 53328528793617)) (node (lf 7583703057) (lf 15705358563) (lf 136353804124246) (lf 7583703057))) (node (node (lf 43432789794823) (lf 1679561) (lf 139104933028021) (lf 43432789794823)) (node (lf 7896026205551489900678) (lf 53331750412305) (lf 3440975) (lf 7896026205551489900678)) (node (lf 12081004712) (lf 123709622509769) (lf 123155772080156) (lf 12081004712)) (node (lf 1089971177462849682) (lf 136905372803303) (lf 138554706460786) (lf 1089971177462849682))) (node (node (lf 7674638256168252850312) (lf 963883583378350214) (lf 1024059) (lf 7674638256168252850312)) (node (lf 10671595675) (lf 132505178546321) (lf 3539297) (lf 10671595675)) (node (lf 15637815465) (lf 1728715) (lf 113261912113206) (lf 15637815465)) (node (lf 1396146674501730326) (lf 129758144512202) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204359) (lf 12282388631) (lf 1941613) (lf 1204359)) (node (lf 3422773267) (lf 14027399367) (lf 16980549869) (lf 3422773267)) (node (lf 12550643867) (lf 1522279351851835410) (lf 3506535) (lf 12550643867)) (node (lf 1400875) (lf 1843413) (lf 131953610063926) (lf 1400875))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 1657386792259289136) (lf 110511187370119)) (node (lf 954862087519248530) (lf 15772278987) (lf 3522847) (lf 954862087519248530)) (node (lf 10805829787) (lf 16443449557) (lf 3383707) (lf 10805829787)) (node (lf 12684992653) (lf 1135030265628426396) (lf 1966192) (lf 12684992653))) (node (node (lf 13624500363) (lf 103916399599773) (lf 134156727763122) (lf 13624500363)) (node (lf 118207768879239) (lf 1504246261309030414) (lf 3473719) (lf 118207768879239)) (node (lf 88521357598865) (lf 53332287348821) (lf 102264782405656) (lf 88521357598865)) (node (lf 1466419) (lf 1612345848116297766) (lf 136354475212896) (lf 1466419))) (node (node (lf 87420906365063) (lf 56630687948871) (lf 1693419988130267192) (lf 87420906365063)) (node (lf 6789122479188201341064) (lf 123709085573321) (lf 3359063) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 136904298930389) (lf 113260301500446) (lf 127005875298439)) (node (lf 12416622771) (lf 136905372803273) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 1515577) (lf 139104127639757) (lf 1543626759)) (node (lf 14161191059) (lf 14564335817) (lf 3293443) (lf 14161191059)) (node (lf 12550627467) (lf 16309199059) (lf 3457393) (lf 12550627467)) (node (lf 129204227498123) (lf 2072789) (lf 113262180548666) (lf 129204227498123))) (node (node (lf 1138699) (lf 1531963) (lf 132506722107568) (lf 1138699)) (node (lf 47830836387863) (lf 5436448843) (lf 3309861) (lf 47830836387863)) (node (lf 720663361889681550) (lf 48934106587159) (lf 100065222246416) (lf 720663361889681550)) (node (lf 166029477363726) (lf 193520556769312) (lf 123159127523406) (lf 166029477363726))) (node (node (lf 918828892453707914) (lf 851282596235411612) (lf 13724936101522781667380) (lf 918828892453707914)) (node (lf 118208171532423) (lf 114363102478478) (lf 3350935) (lf 118208171532423)) (node (lf 725166411895472272) (lf 66526426882073) (lf 126454038577176) (lf 725166411895472272)) (node (lf 102816485367955) (lf 127558852821190) (lf 136354877866086) (lf 102816485367955))) (node (node (lf 711647915559436422) (lf 113812943986823) (lf 136905574121688) (lf 711647915559436422)) (node (lf 7969822190145161560200) (lf 123709085573265) (lf 3539287) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 123709622395033) (lf 128653464518686) (lf 3825606697)) (node (lf 12416622741) (lf 1080992019110232232) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 11208351879) (lf 66524279136297) (lf 139104396091565) (lf 11208351879)) (node (lf 12013756563) (lf 14564270217) (lf 3482023) (lf 12013756563)) (node (lf 12684861589) (lf 16309182611) (lf 3309941) (lf 12684861589)) (node (lf 1417261) (lf 2072733) (lf 133053390143546) (lf 1417261))) (node (node (lf 5033385995) (lf 12685107371) (lf 7718199347) (lf 5033385995)) (node (lf 30238650327047) (lf 15906480331) (lf 3440943) (lf 30238650327047)) (node (lf 53328528793629) (lf 1540278906820018198) (lf 123154966773776) (lf 53328528793629)) (node (lf 3288702993) (lf 1859683) (lf 136353267253326) (lf 3288702993))) (node (node (lf 5301739535) (lf 12483739806) (lf 139104664576213) (lf 5301739535)) (node (lf 7895918115861830975622) (lf 53331750412365) (lf 3342663) (lf 7895918115861830975622)) (node (lf 1417385) (lf 123709622509781) (lf 86871887822876) (lf 1417385)) (node (lf 133602945163411) (lf 1908841) (lf 136355146301546) (lf 133602945163411))) (node (node (lf 6493974569610265067656) (lf 118211393151111) (lf 1121530463204868280) (lf 6493974569610265067656)) (node (lf 32437673631771) (lf 132505178579089) (lf 3473761) (lf 32437673631771)) (node (lf 15637749927) (lf 9150593986187843240088) (lf 138549069316126) (lf 15637749927)) (node (lf 1499191) (lf 130307900334283) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13356032135) (lf 136901614297269) (lf 1974385) (lf 13356032135)) (node (lf 86321931657363) (lf 1486246156249423882) (lf 3359007) (lf 86321931657363)) (node (lf 1288047087694594070) (lf 1745107) (lf 3449251) (lf 1288047087694594070)) (node (lf 15906218155) (lf 15101173917) (lf 1753174) (lf 15906218155))) (node (node (lf 11476787339) (lf 12550758555) (lf 134706483585203) (lf 11476787339)) (node (lf 118207768879251) (lf 1679501) (lf 3277107) (lf 118207768879251)) (node (lf 18143888220177) (lf 118761685926038) (lf 138548129792016) (lf 18143888220177)) (node (lf 132503030833297) (lf 16242229475) (lf 126458870415456) (lf 132503030833297))) (node (node (lf 5301723143) (lf 1745097) (lf 1117027414004367540) (lf 5301723143)) (node (lf 7896026205551422750854) (lf 62127843434513) (lf 3457359) (lf 7896026205551422750854)) (node (lf 1368103) (lf 123709622509721) (lf 138548935098396) (lf 1368103)) (node (lf 1482805) (lf 132506789404873) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1035941177416278150) (lf 942187) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 8265082710607389065360) (lf 3162467) (lf 102814874558611)) (node (lf 12416524425) (lf 1728667) (lf 117659958689846) (lf 12416524425)) (node (lf 1396146124410372118) (lf 129758144512170) (lf 1396146124410372118) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14da2efc3110679 0x6f429945e1837a 0x179616d82c28bc7 0xb3a2f3c28f04c5) (w 0x14022f4c2d3050e 0x149c24f45eb8a4e 0x17b628f851c893f 0xf3a2f7c28f06f5)) (q (w 0xd8c13145f18776 0x12d629384b48be7 0x147628e851f09e9 0x17de23485f58766) (w 0x13ca2fcc3d908c9 0x17f609185fb893e 0x13ca2ffc5270a35 0x17ac28d46018a4e))) (q (q (w 0x146e1ec85f9078a 0x17e62b882e10a59 0x130a301c4970a09 0xacc2f345ff8bfe) (w 0x1432303c2d10c0b 0xbac13146098a4e 0x126c25342e585ca 0x6b60b181ac894f)) (q (w 0x128a25ac4b50a19 0xd02305c4b90a22 0x181c169460d818e 0x183e0ec800a8c0f) (w 0xd02308c1f108c1 0x1402309c287051e 0x182c09046098c12 0x4ec05681228c2b)))) (q (q (q (w 0x18660f381da8c2f 0x186e0ce819f0915 0x18762d0838b0b59 0x11d230fc4090851) (w 0x1144223462186ca 0x189620483fc8c47 0x137a313c4fb09f1 0x13ec27046298a22)) (q (w 0x1312315c4bb09c3 0x17ec1d844c5892a 0xb9e17382628c5b 0xb2a317c39d0732) (w 0xe24173463184ea 0xe741cc826285cf 0x17ce1ad85f28733 0x132225cc4970971))) (q (q (w 0x12940fe84998932 0x13a628f84e88c67 0x18de19a86358942 0x128231cc52709cd) (w 0x126c28a463b898a 0x12640ff4515884e 0x126c25e4499894a 0x129627484dc8937)) (q (w 0x162231ec39304c5 0x18fe2c0857f0696 0x12fa320c63909e5 0x123625681cb091a) (w 0x12c2256c4d304b5 0xcd2249c1550926 0x114423944b189ce 0x134e129858c897f))))) (q (q (q (q (w 0x2a273c313067d 0x1112321c59d00d6 0x149c26d464588a2 0xb1c323c4f309b7) (w 0x192e28183c88c93 0x192a326c45108dd 0x180c2754495892a 0xcac08b80a68c97)) (q (w 0x104037411783e6 0x13720f9c2d10596 0xf641e4464f8a3e 0xcac08a80a68ca3) (w 0x182c0914115811a 0x5dc217432b8362 0xa441f8465382e2 0x10ba32ac42d0856))) (q (q (w 0x143a32bc28f052a 0xaec20e450f892e 0x196e13c82d08cb3 0x19760ab815b0459) (w 0x5aa32fc1790385 0x9dc169466182e6 0x199616a82d08cc7 0x11a2233c3d708cd)) (q (w 0xd54234444d889a 0x19a6084800a8ccf 0xb42335c2870501 0x17fc235466d803a) (w 0x19ac16745ff83fa 0xc7c1d3466b85a6 0x19c617482628cdf 0xf2a333c2190ccd)))) (q (q (q (w 0x125c26343cb82c6 0x10c0228404892f 0x19ce15382d2898f 0x19d601f80410809) (w 0x6ba33bc40907fd 0xe3c31e467980a2 0x43418983848cf7 0x125e24b85048cfb)) (q (w 0x10a2282c2e905a1 0x12d40d7467f87be 0x1a061c382e6896b 0x16aa341c2a70709) (w 0xa2413f46858432 0x1a261a1833f0d0f 0x140a345c3110709 0x9d4169451f8a3e))) (q (q (w 0x1a3e1c482628d1b 0xcfc348c32504c5 0xb2a349c2b90c26 0x1b4321469584d6) (w 0x5f41f846438b3a 0x98a1f8c429085a 0xd0a1abc35706ba 0xdb4131469784ee)) (q (w 0x1a6e1c3868e8d33 0xf261e4849703f9 0x11bc239818107dd 0x125e25a842487df) (w 0x12f225ac2ed0595 0xc7c19f44bd8a2a 0x1a7617c82628a2b 0x144a34fc2e10765)))))) (q (q (q (q (q (w 0xc4419f451389f6 0x18362f9860c8d43 0x1a8e18783290885 0xeba352c2a70595) (w 0x60423946a7869a 0xa2419f46a988de 0x12340aa46ab8686 0x1ab62fd83ae891b)) (q (w 0x47a357c2b50709 0x75422446b1815e 0xa4414383d28d67 0x7ec31d81228d6b) (w 0xb1432383ac8d6f 0xf7421746b985b6 0xcd432083b28d77 0xdbc1b482628d7b))) (q (q (w 0xd9e1b3869886d3 0xeca179c2f30d39 0x1a7609086998bf6 0xf641aa85f508d5) (w 0x2bc1a686368beb 0x9d41a146b18d62 0x11401e82ce8d7f 0x1b0e20783fc8d83)) (q (w 0x48a27cc51309f1 0x47a289c3330c6a 0xb6c21046c58d32 0x2ec31b811e8d8f) (w 0x1b260b8816c8c6f 0x96a258c5270961 0x1804261425b89aa 0x13b2261c1fb075e)))) (q (q (q (w 0x134426544d589f6 0xcf400e833e8997 0xb3c00c82ca89db 0x9dc00a82d289f7) (w 0x9fc19e45278d2e 0x13ec140427f89da 0xaf413146cb8596 0x1b3e05d811e8d9b)) (q (w 0xcca368c3d90789 0x11d2369c4f509d2 0x1b561f283d102e6 0x111236bc2010889) (w 0x9f20e6c455039a 0x1b661e783d1003e 0x1b2a36dc3dd08dd 0x1b7613182e70546))) (q (q (w 0x110c22481eb08c1 0x1b8628e84648dbf 0x1b8e16286470761 0x137c28884a30241) (w 0x144632483b289bf 0x140a324c10f0709 0x180428045038c9e 0x179613385e48a03)) (q (w 0xcf2300c2a504c5 0xf74214464f84ea 0x123e24780028dcb 0x552001c4910005) (w 0x12ac0aa44918952 0x55625781548953 0x13fa24ec4d10939 0x149424844ab8a46))))) (q (q (q (q (w 0x12a628c84a88923 0xa247c4f1091d 0x4ec3584003899e 0x133e32583c4895f) (w 0x1862268c2a507f9 0xaf421642038406 0x13fe24784c089e3 0xb2228cc2a10d95)) (q (w 0x10541f844a5894a 0x111419084488a47 0x149626f82c88643 0x10a421781a50835) (w 0x1ac628784248c97 0x107226fc4df0589 0x99433946e7833e 0x1bae00c83428dd3))) (q (q (w 0xcfa320c6410661 0xe9413146ed8186 0xf7c1e743a38746 0x1bbe1dd8271074b) (w 0x1bc614582870851 0x1bce21682910855 0x110a37ac3bb0dbd 0x111237bc4570616)) (q (w 0x3c00146f988b2 0x3e16382c30066 0xcd4042830709ca 0x102c26840858662) (w 0xb0c019829e860f 0x9c433d44e5858e 0x1bf6082868a8df7 0x136237fc0c90d41)))) (q (q (q (w 0xf42007c4e5001e 0xeba380c3d50516 0x1bc419e46d38da6 0x1c16316811e8e07) (w 0x1c1e14782950c3d 0x1112381c4090e06 0xcc2384c45903a2 0xf7c325470b84ce)) (q (w 0x22c053470d84ba 0x98a045c0ed01de 0x1b9a1c8c3950722 0x1b9e1fe8405057a) (w 0xf441e7801f02d1 0x1b5423a8205003f 0x102c1fe420587a2 0xd841ac82628e1f))) (q (q (w 0xf3c14486d88e23 0xdc41b582628e27 0xc9415c85e686d7 0x1c5620782628bcf) (w 0x1c5e22e821f08e1 0x1362361c2a50d85 0x88c23a47198006 0x10ac0bc84748e37)) (q (w 0x70a38ec40907d2 0xc5c224471f8336 0x10c60df84308e43 0x98a386c28f0e19) (w 0x74422347238572 0xe4c388472588aa 0x1ca638c829e8e4f 0x812395c4170915))))))) (q (q (q (q (q (q (w 0x9d41e742058776 0x1cbe1b8867a8e5b 0x64a398c2a304c5 0x116c1f74733833e) (w 0x13e4212473584be 0x1ce601f82ce8e6f 0x272151c2a30e1d 0x14741d7409d8142)) (q (w 0x147605d81228143 0x110a387c01702d1 0xad4348473b8622 0x1cfe15582ce8e7b) (w 0xe123a0c4530885 0x19ea3a1c317021a 0xadc214474587c6 0xade17183dd0c62))) (q (q (w 0x192a171c2e30ce1 0x19c613182e907ce 0x1a42102c3dd0409 0x5e421747078e0e) (w 0x97413083728e8f 0x1d2627c83b284c3 0x19923a5c34b0765 0x1b841d9466584ca)) (q (w 0xf9411484748dc3 0x1d3e15d82628e9b 0xb8434f84f9084d 0x1d4613782d08d3f) (w 0xcf23a9c3d9084d 0x11ba3aac31104d6 0xaf421447578bce 0xee41e2475984c6)))) (q (q (q (w 0x1d6e04a800a8773 0x9dc1a0475d8036 0x1d861af83408ebf 0x1d8e15383170709) (w 0x181a3b2c3bb0809 0x1a5c13b8341063a 0x1da615482ce8ecf 0x16123b5c2a7059d)) (q (w 0x3ec001476d88f6 0xe6c13140f981f2 0xc74221476f873e 0x47435e4771864e) (w 0x1dce1dd8770823b 0xb12347c3250d1d 0x97c1bc46478c8e 0xa54131437786ee))) (q (q (w 0xeec3b9871306f3 0x74422a84448eeb 0x1de627983ae8eef 0x1dee1c9826d04c5) (w 0x145c0e5847d089d 0x10820f1c1e30982 0x138416c82c30562 0xac62f5850d0a0e)) (q (w 0xb2a16cc1430aad 0x12f40d8442185d2 0x12f6049800a889f 0x13061c2831f0e45) (w 0x112422181eb03b5 0x145e18884488a1b 0xc4422181eb0891 0x7ac0ed844883d7))))) (q (q (q (q (w 0x1abc34841eb8622 0xf540bb81688aaf 0x42c3344723879e 0x101439983fc8cd3) (w 0x1df614a83d28e67 0x155e19f86ab0aad 0x3a23bfc27507a9 0xa1c2604781851a)) (q (w 0x98a3c1c2d3059e 0x9d4391478584e2 0x1e2615384048f0f 0x1a1a180c2b90601) (w 0x1a1e1a1833f0032 0x1e2e15282bd0805 0xf520d4c1a90839 0xd023c6c0170032))) (q (q (w 0xc7c18c478f84e2 0x1400480da8f23 0x1e4e0b185be81b7 0xf42282c26f0a09) (w 0xe6c173479587ba 0x9b43be4797876a 0x1e6614582808efb 0x10a2140c2890501)) (q (w 0x10440ae479b87ce 0x18640f3823b07fe 0x10123cec4730d52 0x110c222823b06fa) (w 0xde4238479f88a2 0x1e743cf83798c32 0x114422284430136 0x100c11c81da8f3b)))) (q (q (q (w 0x103c24582b503d2 0x1044124848a83d3 0x1aa430c81e702ba 0x1dc43ce423988e6) (w 0x110c04d81e90472 0x10720f4c451088a 0x8ac0ab8179085e 0x98c302829508e2)) (q (w 0x1ddc1ff840506d6 0x26c0f483790476 0x8e63b884450886 0x16b21bcc47d0b71) (w 0xaf4268440388fa 0x18429642398472 0x14c29a441d80ae 0xb1a20ec41d0ace))) (q (q (w 0xb7c21344d184ce 0x1e4e3c985808f3b 0x191e16d86470765 0x14ca3cfc0bb0665) (w 0x1e862d08565027a 0x163c2b380f70ab5 0x164423e85c88ab7 0x1e9620683fe8f47)) (q (w 0x1e9e098807f0f41 0x110a3d4c0bb0d6d 0x18640c6840506fa 0x1aa423981e702ba) (w 0x1114221809b0472 0x8e616d82c48137 0x179424ac49509b9 0x1842b245e584ce)))))) (q (q (q (q (q (w 0xca422f47ab8b3a 0x106a3d6c48b08bf 0x106e215842f0576 0x9f2050c0a108d1) (w 0xeec1ea427d8e02 0x168c133859e8f5f 0x1ece1dd83d08f63 0xffa1e3c5eb078d)) (q (w 0xb842da47b58822 0x136c16245b585ba 0x1ee6204842a8f6f 0xb22344c3150d11) (w 0x114424547bb89b6 0x1efe133857c8f7b 0x1f0624582bd0831 0x1f0e19f84ed01a9))) (q (q (w 0x1f1617a82fb04c5 0xec23e3c19f02b9 0xf6421147c985b6 0xf3c14386528847) (w 0x5721f5c3eb07a2 0x3a23e5c1bf0382 0xf7421547cd8056 0x15ce24085728f9f)) (q (w 0xb8a17fc2b905fd 0x91424547d1871e 0xfa43a347d388ba 0x1f5617e82628e8f) (w 0x1b5e1dd86d70135 0x1f5e14a82890be1 0x2a3ecc0470325 0x18ac0d847db855a)))) (q (q (q (w 0x1f7e23e85768fbb 0x158a105c20b0681 0xd3c2a647df8fbe 0xd342e3454d8696) (w 0x152a2a6c54d0aa6 0x15342de85bb06aa 0xcf4145827e8a9b 0x154e1a585aa84ff)) (q (w 0x15f220dc3e90835 0xed22ddc58705b6 0x1842be45bd86ae 0x1f8e16d83b28fc3) (w 0x78a1aec35d0d1d 0xba43cd41e3886a 0x1a3e08d87a6886b 0x146220dc1570835))) (q (q (w 0x1c06e451984ba 0x67c20c40d981b2 0xb7402b82c681bb 0x54375419f84ce) (w 0x1400381108833 0x1bae15387828223 0x1e6e2dc82dd0a7d 0x1e9e2dc82670ba1)) (q (w 0xff23f2c1410ab1 0x16ba1ffc3ff0fb2 0xf523ecc53705be 0xaac335427d84fa) (w 0x11041c242ab800a 0x117c39547e78782 0x1cae18884ec88bf 0x3ce07a80f30005))))) (q (q (q (q (w 0x192207ac4d5066d 0xa243484649855a 0x11d2348c33f0686 0x14b23f4c291051e) (w 0x99c2b347eb837a 0x21613380848fdb 0x8641a780b10bfd 0x87c111815c869f)) (q (w 0x10c023868a8bff 0x1fc61ee801e8fdf 0x16523f9c45108e1 0x152a3fac48108fe) (w 0xf222a5c0bb015a 0x50429443c982c6 0x2bc2bf41418286 0x1372294c54b0a8a))) (q (q (w 0x58c1954545898a 0x6bc31582c48a97 0x16240b185ce8aff 0x155e18885568c57) (w 0x1fde14582950bbd 0x1fe6143828f0bbd 0x24c00582a904fd 0x1cac2ef8447079a)) (q (w 0x98c39e83290d46 0x1abc2ab868b0fee 0x1842fe427f8622 0x18416443cd8f92) (w 0x7f23fec2670ff7 0x6343da47ff8176 0x7260e481fe8f6b 0x200605f80c70015)))) (q (q (q (w 0x17122d7c0610b5d 0x178c2d345c58902 0x20160bc81c49007 0x712403c39f06d1) (w 0x1ee03d807902f6 0x5ee113822902b9 0x13ea0e2c05105a1 0x1943b44809854e)) (q (w 0x202e1ee84708ed3 0x102c406c2a50801 0xe6e1cd87c4901f 0xec2408c15f03fd) (w 0x112c233481385c2 0x205604f80de88cf 0x122440bc6f30cf5 0x206e0af81f89033))) (q (q (w 0xb3a40ec48708dd 0x17d2180c5e90602 0x195c36645f585b6 0x102440b46cd885a) (w 0x207e20a8262902f 0x19fa410c3bb03d1 0x16424748238d6a 0x14a42b4405980b6)) (q (w 0x1b3619286cc891f 0x9f2412c2ed085d 0x10c3c1427d8776 0x1002413c4050cea) (w 0x1f52414c19b034a 0x7b424542f785ee 0x15c16241ed83e2 0x20ae17e867e8fab)))))))) (q (q (q (q (q (q (q (w 0x1c82416c397049d 0x13fc0e5472183ae 0x13fe3b6858a8397 0x15ea2c5c47b0b49) (w 0x17f41d9476d8a3a 0x18ee31d87fe8bfb 0x182e091860b0365 0x1702417c47f0bb1)) (q (w 0x14c195483188f6 0x21e04381ca9067 0x17520e5c4130801 0xf2a209c47b08f2) (w 0xfb423a483584ce 0x6340e5483784c6 0x20e61a583ae8397 0x16d429a82db0a75))) (q (q (w 0x16d641785dc8a6b 0x11c4192829506e9 0x704217447188e6 0x1582417c2f107d2) (w 0x11ec2b747e18fc2 0x1a142a445778aee 0x14a405885428d0b 0x6343d2483b865a)) (q (w 0x20f603081228f4b 0x89c239483f815e 0x8a4075484188ba 0x1cc41fe48438052) (w 0x5c400f47158e2a 0xf1e1e384f28e63 0x14ca358c6b10945 0x1b1a422c59d00ae)))) (q (q (q (w 0x1ac227cc7c909f2 0x1f7426846b1880e 0x1841bc46c782c6 0x1f761ee847486f3) (w 0x165a209c4130b69 0x12403c45b588f2 0x63420681aa908f 0x115423941ab8096)) (q (w 0x18e40424849844e 0x3d4264408589b6 0x132639a883681eb 0x156239ac47b0b59) (w 0x11f42c64837826e 0x2136240858c9097 0x15b2427c19b02b9 0x17522b3c56709a2))) (q (q (w 0x165e3fa85970906 0x17562e5819f0a71 0x120c2c9819f0a61 0x120c2d945318baa) (w 0x120c2eb45d58b1e 0x120c2b148518b32 0x4f4295456f8ade 0x159c2b4413d826e)) (q (w 0x13cc25384db0242 0x1fac2b8456789fa 0x165623e85948ad3 0x1fae241847b0b35) (w 0x214e2bc84830b09 0x4f609e82d90a59 0xb662c780610ac5 0x14b6240847d0bb9))))) (q (q (q (q (w 0x14b629685b50b35 0x125e0c38407092d 0x15222aec1350ab9 0xb6c34c459b8276) (w 0x163424185a48b6b 0x15040a2852a8bbb 0xf642d141418282 0x150642585ac8a57)) (q (w 0xffa2cac7eb0b29 0x110437343ff8812 0x16542ec4855870a 0x120c2e545958fd6) (w 0x1842ad45d98b26 0x1b7a2adc123023e 0xca430847eb8ee2 0x215e19484608c23))) (q (q (w 0x17f242cc2a70dcd 0xb743db45fd85b6 0x9d41a047b789e6 0x21760c8840490b7) (w 0xcfc1a1828906f5 0x181e13a860686f7 0x6ba34fc1bd0d3d 0x15c2db46158c2a)) (q (w 0x7dc41d485f8a7a 0x6ae0df81aa9077 0x6aa22fc15b08bd 0x1fb42b641ab848e) (w 0x164c133858e8fdb 0x218e240854690c3 0x21962a884830a8d 0x4f429b855d0ad5)))) (q (q (q (w 0x1f141ab8514827b 0x1a8c36f42f585ea 0x15cc2b145158622 0x15ce2e285908abb) (w 0x1af22e2c4810b31 0x163c36fc26705b6 0x1b7c2e0458f8b22 0x163e2c784830b66)) (q (w 0x16462c884830b81 0x13422d9c0cd09cd 0x166c2b245c185b6 0x5160a285328dbf) (w 0x11aa433c7ab0365 0xecc27a85ed0a56 0x21a6128852c8a57 0x215c106815902d9))) (q (q (w 0xca4223416d8c22 0x184634883a7040e 0x1502435c0650555 0xbac166486d84a2) (w 0xaa41c2833b0cf6 0x9ac31e486f80ca 0x18f6086800a84d7 0x1eac2fe4871821e)) (q (w 0x1a7c299886f0b3a 0x15242b283d906aa 0x95406b80a90b46 0x1b4a06bc00910da) (w 0x163a2fec3850606 0xaa42ec834b0752 0x167c1a585fd055a 0x94405480d70192)))))) (q (q (q (q (q (w 0x109e3a4842681af 0x159a2c7c0650e7d 0xebc2ac82db01ee 0x21ac1cb87ab0b3a) (w 0x12042d285a90aae 0x159434f85330906 0x1b4e24085a88acf 0x159c1a5859f0aae)) (q (w 0x9542d1858d07b2 0x35e128886d01ae 0x15620a2c1450a91 0x159409b8567872e) (w 0x35e43680d704aa 0x167c2a480c909cd 0x1cfe1a2834b06aa 0x12042d287630b51))) (q (q (w 0xc5c2d447498906 0xa7424083850ec7 0x1d243d5859d0c8e 0x2c2c682550e7e) (w 0xe8e01583a28c8f 0x574025824d0231 0xe8c073821d0442 0x2f409b8559013e)) (q (w 0x95436f87a10aca 0xea400586470262 0x2f606b825110da 0x35e04f814901cd) (w 0xb5416d858f0b39 0x1334055821a81cf 0x554248812100b2 0x7940dd81b9094e)))) (q (q (q (w 0x14ac21386c509fa 0x14cc07383b30dc2 0x39e2d183d90d3e 0xd542cf86ff0a91) (w 0x159407383450696 0x12042d285a90216 0x163407881f70906 0xd2c19f859e81cf)) (q (w 0x1a942ce4155868a 0x146c16a82db04ca 0x111c1db844b0dc2 0x12042d285a90892) (w 0x24404c81550906 0x1634073800b012e 0x1562073c5a307b2 0x9542b28137020a))) (q (q (w 0x20dc2b2413781ce 0x2c084810102ab 0x94405e80e7026e 0x39e3568120817b) (w 0x2f42d3413780c2 0xef43908596817b 0x2f605e85aa83cb 0x98a023c0470e71)) (q (w 0x67422f421b8a46 0x8320cec3ff0cee 0x1ee432a81770302 0x83436481818812) (w 0x16cc3ed8384841b 0x8761a2834b0b3e 0x886144828d01d5 0x1eec1d1c7b10b39))))) (q (q (q (q (w 0xebc279859d0f56 0x9440ce8596884f 0x67643483bf017a 0x10a2266c2510b29) (w 0xf5c298851b85fa 0x13d426d85ed08ca 0x148e1a583af09e6 0x21942ad83550d59)) (q (w 0x95405480c90ade 0x1754291859f0aae 0x2c22584870552 0xe1422183970cf6) (w 0x148e12881e5077a 0x99c2ea84210cf5 0x13cc31c833104ca 0x9542b7452b875e))) (q (q (w 0xcc427586290ffa 0xa7415485d504ce 0xc0c188859f0a56 0x133405e82510bb2) (w 0xc442cf834b0016 0x2f412881e50a46 0x70a0f2c19d099a 0x56c1eb86550a36)) (q (w 0x1184232826302b2 0x111c1fb844b0652 0x13d40eb85ed0892 0x87415683af0016) (w 0x2f40f286af070a 0xb8c1654461833a 0x1e9c23e8860899b 0xcc413284cd0a37)))) (q (q (q (w 0xd2c1d784f30c72 0xc3c005859f055a 0x118418183170622 0x7940ce80bd04a2) (w 0xa74381842688c3 0xe1410e86830cf6 0x2f40f2846104aa 0x122c0f6824e843b)) (q (w 0x10ec220818f041a 0xff420083970152 0x167c156834b0bfa 0x87418b83110016) (w 0x794230840904a2 0x18f20c7c0bd033a 0x104c1df818f098e 0x21c40c7419d8a5a))) (q (q (w 0x11401e866a83cb 0x7960f28596843b 0x93e204838107f9 0x2f41df819d03ca) (w 0x264224419d831e 0x4dc2b741e5812e 0x8742ea80f10216 0x9442cf834b0016)) (q (w 0x47c2b74137831e 0x104e1d784fd094e 0x324209835510c9 0x14541c986910152) (w 0x4dc18882550d66 0x6741de81e501e2 0xde416c4137831e 0xd2c3ef80e70fbe))))))) (q (q (q (q (q (q (w 0x1842073c59f0556 0x102420580e70622 0x10c08581050802 0x9440058045007a) (w 0x2f40c780f10752 0x20a2022c19d026e 0x6040bc815d0702 0x111c0b68459041a)) (q (w 0x11404b80910132 0x67409b818f017a 0x266369858c808b 0xe5c2d640bd84a2) (w 0x4de2c680e788fa 0x11412a825102aa 0x15640a18532808b 0x60617887688287))) (q (q (w 0x63e15384c10d49 0x3a20cec25d0731 0xc24173420d8646 0xd5e150835685e3) (w 0x5a21bcc83b091d 0xf4c14d86530026 0x68c027401387be 0x177a03ec07900fa)) (q (w 0xf7438941a38f0a 0xf440b8841a8703 0xcf2209c7f107ba 0x9e4339441b850e) (w 0x3b40f780a6884f 0x1a142bd445981d2 0x168c2a5857a88c3 0xd02247c5650f56)))) (q (q (q (w 0x159228ac019002a 0x4ce2ac85490266 0x14fa291c7b70761 0x14ae2dc879b0faa) (w 0x20a4278c2b909e1 0xfa438d4531856a 0x80e04982028ab7 0x163e09d80ad0799)) (q (w 0x53617d814d0769 0x10a2139c2730c19 0x5542d042fb8572 0x165e319811e82ab) (w 0x16ce04f80bf01d1 0x1b5a2eac4090de5 0x5142d045d988a2 0x184616d85a6828b))) (q (q (w 0x20f231ec1870c29 0x58c2c34647815a 0x18cc41e45cd8b9a 0xb7c02b844e8c67) (w 0x15e2d385331006 0xf1a16fc0ad0c65 0x58c16f43c7876e 0x194e1f48428889f)) (q (w 0xde629483790ac1 0x1862267c4cf0661 0x20a421642018402 0x8f41004529881a) (w 0x18d419b4619812e 0x15602a81228cab 0xd461a8835304b5 0xb420f8c1f10455))))) (q (q (q (q (w 0x34c3af435380ca 0x1ab607b81208d3f 0x1b6a2dac5b51079 0x69435d46b388b6) (w 0x20408f41a58dca 0x14b2040c0ab01c6 0x179c03f40ab872e 0xaec20040e381d2)) (q (w 0x1b4e25381228d93 0xeba288c2db0a21 0xa2435246d786aa 0x1142d546ff851e) (w 0x1ce633d85ac8e37 0x2a291c2dd0a45 0x49239fc0cf0196 0x69c03f47498caa))) (q (q (w 0xf9c40e407f8342 0x15ea0d3c67b086a 0x3a221ac5490162 0x6c40a40a7814e) (w 0x18840c280ef01da 0x156c0e082290052 0x1c741e040ef87d2 0x6161f4864d0daa)) (q (w 0x16720a0c1410b41 0xa1c1e7455b834e 0xf8421742878db2 0x97c14780a6879f) (w 0x11bc0f88474814f 0x10be1b584be83e3 0xa9c36cc5e90cf5 0x5361b7814c8e3b)))) (q (q (q (w 0x11743e0475f8732 0xdac23b476982b6 0x1e6e192837488ef 0x10243d685e70309) (w 0xefc1f0861f02b2 0x54c05347a78782 0x179c36640a78526 0x10ac32b881e8d9b)) (q (w 0x19342238179063a 0x10ae22883e90fe6 0x96a17cc2f90d35 0x77212dc3470692) (w 0xeca1a3c3130622 0x12042bc4349869a 0x964182800e8af3 0x136c31c80850662))) (q (q (w 0x99c1d984f30906 0x2162cd85a0801f 0x156a12cc8310b91 0xe2c29643058e0e) (w 0x166e0fb82568ab7 0x1ccc2e4c2a7104d 0x5243e64733854e 0x25404780ea8f63)) (q (w 0xdac11486210632 0xfb412f825d005a 0x23e15385e8805b 0x462075c25d04e5) (w 0x103c23b427381fe 0xfb611387d308ba 0x117605d86550a39 0x15aa23bc66f0709)))))) (q (q (q (q (q (w 0x1b22310c6df010a 0x1f642e142b38566 0x11e42d645358a6a 0x164c23e85d08cab) (w 0x195c17983748b27 0x202c3ee86bb064e 0xd34058833485e7 0xb9c3a886dc864f)) (q (w 0x19be04b800a8caf 0x15aa10ec0050439 0x170e2e185e10656 0x19ea2c5c58b0b59) (w 0x13f441c45e184be 0x1b2623f85a48d77 0x1a9c2d046dd8b52 0x1ede12885dc8dbf))) (q (q (w 0x145c2ef86fb0779 0x1ee618784468df7 0x5520f9c35303e5 0x19ec2ca4353872e) (w 0x1de631c87788f77 0x14ca3e0c25302a9 0x4d62ac8565026a 0x17741cb838b0f81)) (q (w 0x1f3622884428f83 0x7ca042c0e10109 0x52407740e1800a 0x116231804481df) (w 0x162a0a4c7c10b15 0x94c2ee41f38716 0x58c1ec834e8f83 0x1f561a580a0869f)))) (q (q (q (w 0x1f66124824502b9 0xdfc15e80dd0481 0xef41ee87d90f7a 0x1914228864d0d52) (w 0x1f762ee858b0dba 0x98c40ac2bd0f79 0x20761f283e30fb2 0x10ac1e9800502d1)) (q (w 0x186c06e8289032a 0xdfc15e824104c6 0x207422887b70f7a 0x19141de87dd063a) (w 0x37636e858b0bba 0xa24131839d06e9 0x1f640b9822907a6 0xc7440e87f301ba))) (q (q (w 0x16ac32287dd077a 0x1774196858b0dba 0x65631185aa81bb 0x37636e858b01ba) (w 0x18427e84a70ed9 0xe2c2d085651072 0x1f042c581490f6e 0x2ec2bd422981ba)) (q (w 0x129c029851c8513 0x7cc2d0883909fa 0x15ec06e81490a66 0x99416841f38f6e) (w 0x18e428e833500a2 0xd2c27e84f3094e 0xe3c30e883905ca 0x3742c584850292))))) (q (q (q (q (w 0x16743db857b0176 0x1f042b281f30452 0x167c37d858a83e7 0x282114c6dd03e6) (w 0xe4c30e85f308c2 0x118c2c584850292 0x111c2258229068a 0x1edc0f9859f0622)) (q (w 0xc440ca40a18dba 0x1b742c581f30b3e 0x1d3c16740a18142 0x125426841498bd2) (w 0x104260419584ce 0x146c1e24229807a 0x126c33c43758bd6 0xc540ec8448873b))) (q (q (w 0x21e0f080868857 0x16ca06bc0bf01ad 0x18f420041e18be6 0x16be2d7856a892b) (w 0xe122d9c2190be9 0x1a0435245eb8f22 0x186e35884008beb 0x18f61fe87c70809)) (q (w 0x19e616385030ca1 0x1e8207ac0f503fd 0x2ec2b646b184aa 0x1c1c2ee46fb8b06) (w 0xf9c12e80990c9a 0xb0e161859c84bb 0x1d6212ec25d0a81 0xbea3a7c3250bce)))) (q (q (q (w 0xe4422983a7057a 0x2643a7846f0d36 0x98c298815c85f7 0x165404c845308aa) (w 0x15221d3c2fb07d2 0xdd409884f30d4e 0x10c01f859f025e 0x95c0c087ef01b6)) (q (w 0x17fc0c9817b0386 0x14c4183880f076e 0x164c1f483d709e2 0xbec34d87a307ba) (w 0x36e12e80990b2a 0x79c3e5884b0a55 0x138416182d5085a 0x146c14e83c50a0e))) (q (q (w 0x10342cf868308ee 0x8040ae833f012e 0x111c1db820303ce 0x36c131830f0e82) (w 0xe441f483d708e6 0x1a6c3d183dd0b26 0x2642ca83a705f6 0x146c26740db84ba)) (q (w 0x1abc181859f0b26 0x64c02387ef0086 0x20a4183880f076e 0x1b3439e85e704c6) (w 0xf7406d8345064a 0x2642ca82fb07ae 0x11e12e867b04ba 0x36e31181e702b9))))))))) (q (q (q (q (q (q (q (q (w 0x141c26a8435066d 0xedc2d18267078a 0x87c113859d03d2 0x167c352830302ba) (w 0xf8c148828b01b6 0x12fc35483d70fee 0x79e04c84510c9a 0x13cc2d086110759)) (q (w 0x2c42a742038c72 0x80c38583330b06 0x36c058c3030b3a 0x11c04c81590e2e) (w 0x25c10040db8716 0xfdc0588623070a 0x36c0ae822303d2 0xa5437f859f08e2))) (q (q (w 0xd143eb837106c2 0x1144023841103ce 0x17741c5867b0132 0x20b2058c0990f7a) (w 0xcd206dc48903da 0xe8c0acc2db001e 0x1bfc31c85a30b3a 0x17742c684f30bb2)) (q (w 0x10cc2d086df0b4e 0x167c1b683450132 0x1fc0a041e786c2 0x79c2a441418262) (w 0xa5c06d824d0282 0x11c1b8828f06da 0x56206dc0b10cf6 0x13cc2ce83a30c72)))) (q (q (q (w 0x168c353834d0d4a 0x169c30e85dd0b1a 0x11c21981410a92 0xa2c14883e3090a) (w 0x1aa40ae824d0532 0x2c424481ed08a2 0x19ec3fb859f0716 0x50604c80db0c9a)) (q (w 0xe8c3e485010789 0x7a435283b70b3a 0x169c30e85dd0b46 0x26432683d7090a) (w 0x50e0a185a082b3 0x8940ac813100fe 0x11c1c587f70282 0xa64145829107c6))) (q (q (w 0x1aa40ae824d0c9a 0x12240f6845101b6 0x11e05880990cf6 0x11c3f98295097d) (w 0x151a023c0990cf6 0x150203fc55508fa 0xb6c2ce4047808e 0xab437e40b18b4e)) (q (w 0x5062ef859e81b7 0x26e22a81cd0135 0x3a20acc5450ffd 0x18f20e6c023028e) (w 0x1efc37d409b8136 0x1fb419983310f3e 0x182436841e78662 0x53434d41ed8846))))) (q (q (q (q (w 0x80604f8272829b 0x80e1cf839b0b79 0x87e13380bb0791 0x169c2d187530b55) (w 0x3b40f780e88447 0x8961f1839883df 0x574126c4510d51 0x9ce003868884bb)) (q (w 0x28205ac0b50391 0x11ca0e4c6dd03a2 0xc3c19284470c32 0xba417184c108a6) (w 0xeec0f24295854e 0xbee1c987068587 0xcce19286ff04c5 0xd861d480850dad))) (q (q (w 0x199c226805903c5 0x17b430b808103f6 0x13d4253849d0996 0x214056836109fa) (w 0x15241aa80598752 0x206230857b0b56 0x16aa042c3f50f81 0xebc41c8345097e)) (q (w 0x1ea424f820f09e6 0x2142b281550a3a 0x167c30e838b072e 0x75434585ad0af6) (w 0x2842ee847b038e 0xf402080510b4a 0xc5c0848682810b 0x20aa084c59d0c86)))) (q (q (q (w 0xb242d383a30812 0x19a20eac2c10472 0x78e34583110832 0xeec01f878d00e5) (w 0xb040f183a30eca 0x78e23e84d280e7 0x8e60a183970b5a 0xb1c26d84f30762)) (q (w 0x14cc16e805100e6 0x8e429140738b42 0x1442998073053a 0x1f2c2ea40738b42) (w 0x167c1a586b90b4e 0x74e0e980930aae 0x167c0ea85031069 0x75439f855683ab))) (q (q (w 0x11241db83bb0b46 0x19ec0e982550af6 0x11c23e85ab0b5a 0xe1414e82530b1a) (w 0x18c0058669062e 0x1684028807300ce 0x78c30e40638212 0x11a031c0630752)) (q (w 0x15ec2d5807384a2 0x74e12980468213 0x63a0eac1b50d1d 0xd1437f869d01e2) (w 0x15ea0f1c6a505aa 0x143c28e822300e6 0x200c27e84f7094e 0xa9c0c784210762)))))) (q (q (q (q (q (w 0x177c2cf86a505aa 0x78e2fa85a103c6 0x88e078862d0241 0x1a942d082d503c6) (w 0x159402885f500d2 0x5c00c87af00c6 0x13441a281408473 0x48425186290d3a)) (q (w 0xb1e18884188283 0x14a408a884302b9 0x16ac1a280470e4a 0x4561c28839075e) (w 0x1c2c22e834b0211 0xa742a481150606 0xb7429987fd095e 0x13cc0a082d50162))) (q (q (w 0x128c24f84e90c52 0x5402881210942 0x168c2cf80630aca 0x1ebc16383a30b3a) (w 0x42611c80170032 0x96c14f84a50e15 0x11c2a9411589b2 0x134426e84e90e16)) (q (w 0x3e407d811505ae 0x11742bd82510b1a 0x48c19783ae81f3 0x138c26d84a709e6) (w 0xc0c1c2829d0592 0x14408480f101f2 0x18c2b2800d07ea 0xe8c2ce85a30b3e)))) (q (q (q (w 0x5c00c87af058e 0x9443b640f98472 0x11f4271858d094e 0xe1414e861d0592) (w 0x3ee163859f00a2 0x9442c6847d0c39 0x442084c45d0af6 0x18dc2bd8251071a)) (q (w 0x42418180fb01e2 0xb1c2cf856500a2 0x12ac1dc41158b42 0x1a6c14d84ad07ae) (w 0x134416a82af050a 0x128c292851f0c52 0x3ec09180f10942 0x144181832f0636))) (q (q (w 0x159400883f50866 0xd142d085a30b3e 0xb1c1d180f9022a 0x1ebc03182390b3a) (w 0x3e408480170032 0x159402882390746 0x1ebc163859f00c6 0x116207cc0170032)) (q (w 0xe3434d813306de 0x21a07dc131070e 0x4943ff80f5006e 0xe1405d81630606) (w 0x163412881070af6 0x18a4164847d053a 0x13bc27584a70996 0x167c006843300a2))))) (q (q (q (q (w 0xe5c4364109858e 0x13441078158822b 0xcd41a283ab01da 0x4542bd80bb02c6) (w 0xe8c1cb85ad0212 0x55431080690b3a 0x4c407d85a10f42 0x1594163859f01f2)) (q (w 0x643d785a300c6 0x1c00a80170022 0x404005401180a2 0xb0403a40f9807a) (w 0x406341859d0022 0x3e403183850082 0x7540d841098022 0x18a4268816305aa))) (q (q (w 0x13bc275802b0936 0x117419b87a10c42 0xee01d80510176 0x4562bd80730e35) (w 0x442ce83a30076 0x16841e1832d0aca 0x99422e81148077 0xec03287a103c6)) (q (w 0x2c1c8838d0b42 0x3e40848303062e 0x18c2b2801100a2 0x154c30e403b8786) (w 0x13a423e8331008e 0x9442c686ad0942 0x78c132845d0af6 0x15940288065026a)))) (q (q (q (w 0xec2ac83c300c6 0x3e602083850606 0xa7c31482af09a1 0x3dc35685250946) (w 0x456015869a8213 0x42409a815501f6 0x2e42a4800309b2 0x1d2405480af0166)) (q (w 0xe2ac856501ee 0x4d40aa814d0265 0x9442bd845d015f 0x16741d180030b1a) (w 0x1041c2830301f2 0xfd40288009005e 0xf0c19680630aca 0xc5c08040038076))) (q (q (w 0x18c00880030016 0x187441c85aa8007 0x127c279847d008e 0x2ce2c6802f8d5a) (w 0xe241b4811501d1 0x2cc09881550266 0x15642b2805100e2 0xda43c0869a80e3)) (q (w 0x55409985f50712 0x1634038802f0262 0x2c086808d0122 0xec2ac8003007a) (w 0x18c2b2801100a2 0xb0c34180748007 0xeec33a800b062e 0x18c00880030b46))))))) (q (q (q (q (q (q (w 0x24c16185568007 0xeec33a85170016 0xbe001859f0022 0x1a1c23e86ff0e71) (w 0x434048858d0d42 0xc44008803d0016 0xbe01780030b3e 0x1a2c341804100e9)) (q (w 0xc2cf8311005e 0x1fc2001c01100c6 0xbe3ca87cf02e2 0xee17782ed1005) (w 0x10bc25f836708e1 0x125c202406388a2 0x1f5c131407187fa 0x1fe417f40758ee6))) (q (q (w 0x13ec1508262811b 0x2ce03482e50ea2 0x97c37583910221 0x1a405987b701f3) (w 0x2ce005825104aa 0x195a07dc2a70f6d 0x40600883c301f2 0x52407888030929)) (q (w 0x1ac407c878305c6 0x4407d84fb0202 0x14c12880bd0f6e 0x4612a85650a66) (w 0xf5412883bb0131 0x442d1827902ce 0x9442ee800b0166 0x26618e80e88023)))) (q (q (q (w 0x1b72059c0150cd9 0xc8c04c40fb8622 0x40616387668133 0xdca084c2550221) (w 0x1a5a080c3250202 0x17bc1bb831d01a6 0xc94173411580e6 0x45406281008283)) (q (w 0x1ce039828f0282 0x1a7c00280070021 0x4242f5401180e6 0x2ac3db82a7000e) (w 0x63c036811080e7 0x34c13b87670c26 0x1edc00880ab00e6 0x4612887b71012))) (q (q (w 0x1ce33d8003011d 0x31605e81d70142 0x31442b815b0325 0x9440238317088e) (w 0x4400580bd03ae 0x1004243816c817b 0x1c8415384470776 0x75c0508047062e)) (q (w 0x4412880bd0016 0x4063138838818b 0x95435282e500dd 0xe3c33d826d0292) (w 0xa9c2008405077e 0x2f406286dd0a5a 0x17aa05ec2510022 0x23c37f803d10b6))))) (q (q (q (q (w 0xefc33d82a90012 0x94436e852d0b92 0xdfc34940c5817a 0xc37582cf0556) (w 0xaa43db85c90776 0x1a0a05ec0c5017a 0x2a048c0950122 0x4605e80910022)) (q (w 0x17241dd80030555 0x42638287a2818b 0x3c436082d50d02 0x1a2c06d87df0266) (w 0x1cc06280d10192 0xa9c05e80a904a2 0x82c35a40738022 0x18c401e818f051e))) (q (q (w 0x316153868d04ea 0x3142f5803d0e39 0x1724039852d077e 0x94415380910022) (w 0x81c05e4011817a 0x1172008c0110142 0x13b2039c26500a2 0x60c1f940918fd6)) (q (w 0xcec28640bd8532 0x6c3b340c58e46 0x3263bf87870e1e 0x1b72068c14b0405) (w 0xb5440441118d06 0x99c1a58334822b 0x52e33f867a8283 0x5661c2829d0dc5)))) (q (q (q (w 0x89c0fa41678446 0xcd433283b282db 0x128424f84e909e6 0x155423d85508307) (w 0x64e19487b8831f 0x1a6a0eac2250c99 0xc1c3ba41d78ff2 0x1ebc2d441e38776)) (q (w 0x80e40a85a883eb 0x16a20f4c1e90b51 0xd3c2b642078a2e 0x150c2b085710aea) (w 0x2ec02985c28417 0x88e2c087930a6e 0x5843ff816f0361 0x128c25c84a1098a))) (q (q (w 0x217c36385ce82c3 0x15220b7c5890b6e 0x6f42a54225815a 0x89e02985db0ba2) (w 0xedc21c84490b51 0x1cc41e842398606 0x9d638884c884b7 0x1b7202ac49900a9)) (q (w 0x2400380a10c1e 0x9ce13985a8850b 0x16a2147c3110b51 0x11142d441d183a2) (w 0xa7e22185a88537 0x16a2160c4470b51 0x183c2d442c38776 0xbbe21983c085db)))))) (q (q (q (q (q (w 0x16a217fc43d0b51 0x10ec2d443118882 0x77621981dc862f 0x16a218dc4510b51) (w 0xc2c2d4431d88ae 0xc3e18785a88617 0x16a218cc4330631 0x10fc2d44315862a)) (q (w 0xcb622985a88647 0x16a20ecc1d90b51 0x10cc1df432f8d16 0xd8635185a88663) (w 0x16a21b4c6f50b51 0x1bbc2d443738dee 0xe662f885a886eb 0x16a2190c3210b51))) (q (q (w 0x1d0c2d44205840a 0xe7e3b885a88737 0x16a21d3c7550b51 0x1ddc2d441eb83d6) (w 0xeae32285a88753 0x16a21d9c72b0b51 0x10cc22f43b98e76 0xefe3de85a88777)) (q (w 0x1eb21e0c6f90b51 0x1c942d443c58866 0xf563f785a88793 0x16a213fc27f0b51) (w 0x155c2d443e98ff2 0xfde38485a887e7 0x16a21fec7f70b51 0x20842d4440d897e)))) (q (q (q (w 0x10be3b285a88847 0x15ca21ac8550b51 0x10cc2ae44398866 0x7960f285a88877) (w 0x16a20d1c1a30b51 0x19342d4443d8f9a 0x1106219855a887f 0x1e9a221c7b30b51)) (q (w 0x10cc01644458866 0x111e3a085a8805b 0x16a2224c4330bd5 0x9342d4425d84ba) (w 0x2ae21980aa849b 0x16a206dc0db0b51 0x10ac2d44295852a 0x26e04d85a88857))) (q (q (w 0x16a2031c0630b51 0xc2d4407580ea 0x21604285a88007 0x16a2062c0c50b51) (w 0x2342d4444d8d42 0x24604885a8811b 0x16a2088c4330221 0x9f42d442c7858e)) (q (w 0x64e0c985a884fb 0x16a20ebc1d70b51 0x78c2d441d583aa 0x10ce42485a883c7) (w 0x1092228c5e30361 0x10962b8856b0bf2 0x2032092c4990249 0xccc364440f881e))))) (q (q (q (q (w 0x20fc1a6869888a7 0x1e417b880488ab 0x25c160407780ee 0x115e40387968583) (w 0xefc22fc1a11031 0x10a223bc417077f 0x14ca1fec3fd07d2 0xd2c370859d05ba)) (q (w 0x121e21483d70b42 0x14f42db82dd02dd 0xef435284870b8e 0x1bcc0da86f10cfe) (w 0x5bc16181f285bb 0x564093815282df 0x1a142ce88450116 0x5bc2d081430faa))) (q (q (w 0xb5417185e70526 0xbfc1fe859f05ba 0x50c245844b062e 0x6d40df81a1045a) (w 0x55c0ad81f70de6 0xe2c1cb8417071e 0x14c2b2408b8cf6 0x17740b182530362)) (q (w 0x1244232850b07b6 0x14cc109849b0bda 0x1f5427e84f5042e 0x65c2d0834b1072) (w 0x57c411862a824f 0x94c2ba80bb1066 0x14f42eb84830b32 0x19dc245844b024e)))) (q (q (q (w 0x6fc42781a10286 0x56c0fb841f036a 0xe2c1cb841702ae 0x105c2cf86f30506) (w 0x19ec1fe808b0cf6 0x22e20b83bf082e 0x11a093c2fd0861 0x22c19886c90f4a)) (q (w 0x6c0e980a682a7 0x179c0f88169000e 0x7dc0a986e51046 0xf9c093815702b6) (w 0xe5c1c584170cf6 0x29c22f83ba814f 0x1bc41d2408b8116 0x15243f285a0814f))) (q (q (w 0x54e1cb838b024f 0x54a0acc38b0285 0x5660aa8159029a 0xfca0b7c38b06a5) (w 0x24e10381e50126 0x29c131419783d6 0xb0c1838409071e 0x1e84032800a814f)) (q (w 0x11ec113853e8343 0xdf416941bf89fe 0x37c00a81d3803a 0x20ca0f2c011012a) (w 0x14e42e58163037a 0x15920f5c5d30b0a 0x15a421240818102 0x13dc253850f0246)))))))) (q (q (q (q (q (q (q (w 0x4f42e183b109fa 0x5a40ab8659072e 0x100435a840702be 0x172401f82290662) (w 0xb543398051054e 0x1334172800b0d4a 0x19cc15386a5002a 0x254054828f0612)) (q (w 0x55e0f2833b0022 0x3ee0ab80fb03c9 0x55e00a84bd0141 0x55c18482e705a1) (w 0x55e07d81e50676 0x19cc04a80150015 0x560f2833b02ae 0x5419d82f101c1))) (q (q (w 0x1e0a00ac1e501f6 0x25600a8129025a 0x543ad806d03a5 0x541548094802b) (w 0x1b618386c8802b 0x216a04ac3390501 0x1c4400ac64f002a 0x2a438240fb856e)) (q (w 0xb0c15180748253 0xee41948262825b 0x55e1618375060e 0x1a4a0b4c0f10dd5) (w 0x5940fa41298252 0x796161873283a7 0x7c633d86ff074d 0x78a094c2d50251)))) (q (q (q (w 0x18c20f1c205025a 0x16210bc0150bce 0x94c42640598432 0x8a61be8690844f) (w 0xa9c399868d0661 0x14424086c905b2 0xa94114422d844e 0x54403e42298d92)) (q (w 0x3ac0128051083a 0x1784131838b0c26 0x89c331841d072e 0x19541c980510452) (w 0x8b4114867d0016 0x89e33e800a804b 0x54403d85e70835 0x1443da804f0e06))) (q (q (w 0xe5c1c580bf0626 0x1f2027c41d0cf6 0x54419e8605052e 0x1074027833104e2) (w 0x17841c583970cf6 0xa9c0058313017e 0x19543648227054a 0x13e129802500a2)) (q (w 0x218c21c835500b1 0x2fc1c585790ac6 0x171400580cd0196 0x13c32a8481008e) (w 0x103c364404f804a 0x19cc06787aa80b3 0x1b240288025003a 0x94c3d5401d809e))))) (q (q (q (q (w 0x74116810f0dd6 0x27200ec6c900a2 0xc941bd4025861a 0xc4043404f867e) (w 0x1b3c28e81ff0ffe 0x159203dc4a70996 0x1f62a485330272 0xb0c22184670535)) (q (w 0x7f40e3815f0142 0x27626285ed03f6 0x9ec005810f0f75 0xfcc3558343012e) (w 0x1e3a04bc0a1051e 0xd0a066c26300ea 0xcfa09cc27b051e 0x33603a80cd0616))) (q (q (w 0xf541f9866f040d 0xb0c09c80cd0f16 0x71c225829a819b 0x2fc1b284e682a3) (w 0x8a6355867a844f 0x4e400d827b03e9 0x1bac03986a48037 0x4e605f869080e7)) (q (w 0xcfa065c0cb0199 0xd74226422d817e 0x4ee09d845484f7 0x14ba070c26d01c1) (w 0xa062c385811026 0x15aa14bc2a90f05 0x140d042238446 0x68614b806b0012)))) (q (q (q (w 0x1ac032845700f9 0x4d40d08131052e 0x68614b806b00ca 0x38634d868101c1) (w 0x12d41bc85130415 0xd1404a836f06da 0x7aa04ac3030b3e 0x2ec27f41bf837e)) (q (w 0x15dc0dfc59f037e 0x4415484b50d4a 0xe2c34081a100ca 0x7ae14b806b01c2) (w 0x100421a81a90481 0x16220d4c5770fbe 0x101c0de846f03da 0x14bc2c383b7062e))) (q (q (w 0x11742e484010b06 0xfc03281a9037e 0xc0c2cf838b0712 0x99400483870632) (w 0x38404a81eb0516 0xa5c028806b0342 0x1a6c00282a90022 0x90408b82208353)) (q (w 0xc440a782570cbe 0x192c41285c90a52 0xed40f5828b0352 0x1441548319012a) (w 0xe340d0803f00ca 0xe241c386810d36 0x2406f80e10716 0xa5c0358011000a)))))) (q (q (q (q (q (w 0x1a0434a82a9070a 0x1b2204ac2a90d36 0xcbc10b83310b92 0x21414b40df8552) (w 0xaa406f80090892 0x18fc3208838810b 0x9943cc846f0b12 0x167c17184cd00e6)) (q (w 0xc5c15e83330aca 0xfc200842f0b92 0xe14181831f010a 0x25406f80090892) (w 0x4414b806b0342 0x18b2002c0050552 0x386039851d05aa 0xa0417081bd0e6d))) (q (q (w 0x14070852f0b0e 0x10042b284070b3e 0xe141818085007e 0x1ac0d0809501be) (w 0x4414b805100ca 0xb8c03940058552 0x159400285810446 0xc0c18f8085085e)) (q (w 0x37c2cf83850892 0xfc03581a1012a 0xaa4004829700ca 0x14c09240058022) (w 0x1f7c09485370f26 0x56c32c8181027a 0x1a440e381db0152 0xa3c1c3838f0326)))) (q (q (q (w 0xcc40a482bb0af6 0x1724200876b0556 0x3c400882a90012 0x43c01e81050086) (w 0x87201fc0050216 0x43c00887f5032e 0xfe01f83bd000a 0x140858105015d)) (q (w 0x43c085843a80cb 0x10bc2b7406b800a 0x42c087804300d6 0x1ae1548005007e) (w 0x18bc31b834b0b21 0x1654429804710a2 0x43c02180f1085e 0x44346859f059e))) (q (q (w 0xaa401f82d304ca 0x1ac0328005007a 0x1cc08787f480e7 0xe1c0844085800a) (w 0x43c07880bb0cf6 0x19416782d50bd2 0x524346859f00d6 0xaa404280430802)) (q (w 0x15e401f8005007a 0x44002810f00e6 0x462158196800b 0x59a01ec4210d95) (w 0x7041e7403f85b6 0x14fc09f855e8087 0x1ae161801e80cb 0x1ce22c820d067d))))) (q (q (q (q (w 0xb02042c3651081 0x2ac1f94095862a 0x4ac12987610286 0x6606780670032) (w 0x6409780fd0285 0x1a6a055c131019e 0x11c32e40df81d6 0x1cc04c811300ee)) (q (w 0x1c37681cd01da 0x37c0558023025e 0x33c00c825504a6 0xafc03c40778262) (w 0x8c03b85f30572 0x4c400c80df0156 0x1de06680968033 0x25e00c81530ca9))) (q (q (w 0xbd404cc35d0769 0x2ac07e81268157 0x33c0988067025e 0x9ec0a240678032) (w 0x33c00c809700ce 0x55407583908033 0x4c404c80190c42 0x1e843b7813480cf)) (q (w 0x25e03382930032 0x8c31080d10265 0x1f204bc019012e 0x1f600c813301a2) (w 0x31c1af838d00e5 0x25c003813100fa 0x3ac1ca826280e7 0x4c406380e9014a)))) (q (q (q (w 0x1cc0aa8621012e 0x6603385e70032 0x192033c16f0b59 0xe1c0eb87c508f2) (w 0xd742a48131076a 0xb3a032c38d0716 0x1aac131407385ca 0x25e05f827280fb)) (q (w 0x1960328137024d 0x30c00c866907e5 0x2ba032c84d00ca 0x11f40334099871a) (w 0x19603280a58b1a 0xac1f48041108d 0x1abc09c83910016 0x4c4083828f065e))) (q (q (w 0x1e840aa86210032 0x90c08c402b80ca 0x77412040418146 0x62c055c2510147) (w 0x91c100800b0206 0x64098815b0096 0x1e840aa862100ca 0x104055404b8056)) (q (w 0x1952055c13100ca 0x2401580ab0496 0x19431081550206 0x240c886c88013) (w 0x38a004c02b00ca 0x57401480d702f2 0x3fc05f809f0082 0x6409880090016))))))) (q (q (q (q (q (q (w 0x1e840aa862100ca 0x73c01240098096 0x1ec4014826302ba 0x78407f80bf013e) (w 0x124026800b0be6 0x5543d0804b0012 0x19400c81310c42 0x661c681328013)) (q (w 0x94c057838d0011 0x5f41e9400980ca 0x71c261402582e2 0xa61aa82190142) (w 0x8e2015c745087d 0x58c41a81ff038e 0x12604085a08083 0xc9a025c00f0d79))) (q (q (w 0xc3c223404d8ef2 0x20631d851c80cb 0x2a405d80cd0b3d 0x2ae1388012813f) (w 0xeba05fc2d70761 0x13cc41c40c386a2 0x131c13f40cf893e 0x81c10484bd0886)) (q (w 0x34616180cd0036 0x2134053c0a70805 0x57c43340d78b1a 0x994119849b03ea) (w 0x1d2c288869d09fa 0x3443d5859f0696 0x2c42d5858d0236 0x167406b85a70b42)))) (q (q (q (w 0x20440fa40d1909a 0x13f413282310996 0xd2c3a586bd0d8a 0x15ec0cb809f0b3e) (w 0x2c442682c301a2 0x16842d5858d01ae 0x34642681e4813f 0x35e220809f813e)) (q (w 0xbe434d835d0155 0x1b9c1be83688157 0x37e1c582c3070e 0x1632071c2c306c1) (w 0x35c04f80df014e 0x29e1c58402813f 0x35e13682eb0595 0x27c052c11b0149))) (q (q (w 0x2de05b8122813f 0x4e13682e90025 0x196a06fc09f0bb9 0x144c00582e300a2) (w 0x141818763061e 0xe241ae81a281d3 0x34c02240fd870e 0xb6c08e8510808b)) (q (w 0x1141f940d38696 0x187c14583f0808b 0x1c0c1f840ff8812 0x1c0c33d41038812) (w 0xc74282821a820b 0x412084c29f0016 0x2ec0a04105851e 0x23604681028217))))) (q (q (q (q (w 0x1ca2089c0a90451 0x134416482af006e 0xa3c04640378172 0x1f44378803c811b) (w 0xa9c0f884090cf6 0x47c07885fc807b 0x163407b85668173 0x484067859e822f)) (q (w 0x45c2d58061020a 0x16342ce847d0b5a 0x34a067c5a1109a 0x4162ce859f0746) (w 0x15ec40085b300fd 0x1141f980db072e 0x3c407b8559020a 0x1162ce85a30b1a))) (q (q (w 0x46c14787ab007d 0x1fe2ce85a7109a 0x3e1a5800f0d89 0x114007807f0b3d) (w 0x167406785a70162 0x168c2d5858d109a 0x2a007c5a101be 0x3e4194866b012a)) (q (w 0xc37582a7000a 0xb8c1728300808b 0x46c153876b008a 0x37c426800f0006) (w 0x3c053858c801f 0xbda007c0a50bba 0x11630f875708b6 0x10c0ae87170fe1)))) (q (q (q (w 0x1aca021c3dd034a 0x10c17b828706b2 0x116c131404387ba 0x17602e80b680ff) (w 0x19dc1ff819b102d 0x29614e87fa812b 0xf7402282ef0085 0xd0418487848087)) (q (w 0x5940ae4045867e 0x2de2fd80b8814f 0x181c27e80510da5 0x541a28325075e) (w 0x2e614786bf0152 0xa9c41c834b016d 0xf7c1f5806a816f 0x36e2f98044819f))) (q (q (w 0xe4203ac26100e9 0xb0c06740df8e02 0x38618180e0819f 0x16c0ff808703f9) (w 0x47c091803102c6 0x1a92018c4a70996 0x1f4433d84090de2 0x21e189822c80b7)) (q (w 0x3de3e483c7032d 0x167a025c2670095 0x1fc23940f98012 0x1c34009407f87c6) (w 0xd3400a859e820b 0x9943284117868a 0xa9c00186d88233 0xd2c025411b909a)))))) (q (q (q (q (q (w 0xf640b180f70b3e 0x16842d380b10b3a 0x21340fb858d0b46 0x2d438c404b8236) (w 0xac426584e109ca 0xcc02f85090a0e 0x58c2f281950ca2 0x2c42ce83a307b2)) (q (w 0x16342d185a10b4e 0xfd4025800901f2 0x40a019c5ab0236 0xe3c046828f05ee) (w 0x20d408085068097 0xf42ce804b0b3e 0x21342d185ab0b42 0x12e0198095076e))) (q (q (w 0x5ac33482990041 0x4bc30f80ff07e2 0xe3c40b82f70382 0x50429980a90006) (w 0x141c27084d5033e 0x168401e859d106a 0x166c0fb85a30b56 0x2541db8409109a)) (q (w 0x12c07c81310066 0xe840ac40338a82 0x15041c580328097 0x17e13a815c8067) (w 0x1bac341805101c1 0xc37483ca811b 0x3c404640b58b46 0x11c01940e18d9e)))) (q (q (q (w 0x33406580c48067 0x206a062c2c30036 0x98c14d8701038e 0x38c361844b0996) (w 0x2c43f185f709fa 0x2542d381e50b3a 0x167c2d0834b0586 0x213404f8565018a)) (q (w 0xca065c1f70066 0xa3439140d181a2 0x1c8a013c0ed004e 0x2a4060833504ca) (w 0x51c42284508183 0x1c040af80c1004e 0x1b0c24d863904c6 0x1f8c27e84f301c6))) (q (q (w 0x83c23080d10b3a 0x169c2d0834b0196 0x1d42cf82c3012a 0xcc04f8565018a) (w 0xe2c2d5884d03ee 0x54423440c58a82 0x13d426585ed03f2 0x30401340cb89fa)) (q (w 0x13cc0658639041e 0x57c07383ad024e 0x1b0c05882630e02 0x27c2b281e501c6) (w 0x1d416180950262 0x21340fb80330012 0x3e42d0834b0b1a 0xf5c2214027818a))))) (q (q (q (q (w 0x5d400f403382be 0x7e16180bd0886 0x572013c0270b55 0x3b40f7865d02e6) (w 0x15041c58026812b 0xdac03f8474804f 0xf9438986d480ff 0x9e0238026813f)) (q (w 0xd02003c0070891 0x9c2ee40bd84ca 0x1fc38882f2804f 0x96c20a818502e6) (w 0xf741e8802f0fe2 0xb8c28c8670805f 0x23c06b806e80ff 0x23e00282a70cf6))) (q (q (w 0x1592060c12d0409 0x64310400f801e 0x2fe05f80c28033 0x15ea007c047001d) (w 0x3e0078255004e 0x7440074027845e 0x30e122800e808f 0x3a062c18d001d)) (q (w 0xbb400740cb8322 0x35e087800e81a3 0x3a071c10d001d 0x90400740e7820e) (w 0x3de013818881db 0x3a07fc251001d 0x8ec007410184a6 0x41e11e800e8207)))) (q (q (q (w 0x3a086c23f001d 0x8dc007410f846a 0x4760ec800e8237 0x3a08fc249001d) (w 0xea400741278736 0x4ae3e9800e8253 0x3a096c649001d 0xfdc007412f8792)) (q (w 0x4d60e5800e8267 0x3a09bc1ab001d 0x1f64007413990ba 0x4fe3da800e827b) (w 0x3a0a1c0270919 0xfb400741458f4a 0x5260e4800e828f 0x3a0a7c285001d))) (q (q (w 0x9c03d41518cfa 0x3e051800e80f7 0x2a013c0270061 0x4614780110122) (w 0x15ec2ce810b0b45 0x1742ce40318b56 0x10f202ec0bb00f6 0xcb41f7407b86fe)) (q (w 0x1124075800a8123 0x28e06581510092 0x3ae2b2845d0af5 0xb9402886a504ca) (w 0xe8c075410b8dd6 0x42c075c59f0f56 0x5bc18180a30b3e 0x98c1fd838b070a)))))))))) (q (q (w 0x46c1c9838f078a 0x145400340a38d92 0x1e375845300de 0x1c29a841d00e1) (w 0xcc41e283fb0716 0xe4c06580a31006 0x195436485a70236 0x17cc05e8650800f)) (w 0x12dc2a4859f0a3e 0x219c05480ad0176 0x15ec3d581630c16 0x1be2b285a30b56)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15771754610),(2,1695883),(3,5030631862444421301096829496279155),(4,1761313),(7,56826228947471803238989939),(8,76171477238713923444752498),(9,8892371093803075444918),(10,127008090284239),(12,10604445729),(13,1058472920454586482),(14,14429347855),(15,74962256311735307656568946),(18,127006882013353),(19,130870426294833414276374550),(20,70726624996401047004192790),(21,1139547610426310770),(22,9187428918740993122419),(23,9335174030110903517366),(24,846825948758446330531533217823),(25,1058472913676345383),(27,454634856566621551944209781992469311930382),(29,123709085573169),(30,9335137998015282405490),(31,63472774930821286742712334),(32,886458763679773548575596142614),(33,76473745654668520271782003),(34,1040450275608461462),(35,12148170866),(36,9150593966942631166067),(37,139103321702433),(38,29319698144463384547164185),(39,9150593985088062685334),(42,195611150781955346336275677201),(43,1080943082386087974),(44,139101979623539),(45,139104396075215),(46,8782991522347530490732017082433567),(47,5132066196407472384173293635535020),(49,9335174015265684258930),(50,136904366006386),(51,10604216353),(53,8671014676762847412338),(54,132506319429747),(55,5030607096390892341542849094172704),(57,954876934013198478),(58,74962071826276326110314610),(59,127008022642802),(61,1139547610090266738),(62,968390482211733654),(63,623997044324487281514292871375),(64,26296202859673312393682958),(66,1139547609352282265),(67,118761685459091),(69,139104395567159),(70,581894386057327857961223323679),(71,9335110974216951021702),(72,75264487744112722557075570),(73,124259243548786),(74,614083548195174838264646516872),(75,8486470661086244921458),(76,15100788769),(77,9187537018878160076914),(78,127247965455200005283831830),(79,9187519004480456212649),(80,1917106),(82,1504313881274138655),(83,1040430481513177223),(85,1085494518890553526),(87,10604478497),(88,131955220553809),(89,114363102060679),(90,108207531861165676025364535),(91,581894384839842749094849404950),(92,69823399115004331484774431),(95,15054128484547444342809),(96,9187564045425673101426),(97,16980091061),(98,15772000427),(100,8523413693780991590568),(101,15771984011),(102,1058472920454709362),(103,8892389116447519326322),(104,98415552807026),(105,2454451365810391832186183173267483),(107,1269899),(108,963870386419859607),(109,1040449725114032278),(110,128654806810711),(111,127008760971421),(112,708172734500528820218369409055),(113,1269907),(115,1286299),(116,40047679132112296902944665977103835158),(117,69521130762146314634018848),(118,103366039781530),(119,616566985314505793359047762065),(121,1841989291971141638),(122,26297162157928486757777430),(123,1342130966025822218),(124,704545),(125,1121528813870309583),(126,127008694263922),(127,183),(128,159),(129,1466539),(130,76171219020334486301253814),(131,1466523),(132,2821381867769768285201828621824797949308256370),(134,1400987),(135,1548467),(136,115462613713011),(137,139102651039767),(138,129206508904529),(139,1040445319886348313),(140,13208765039629923311654),(141,1548459),(142,12013690994),(143,16980091053),(146,16624574865262352122691598),(147,13557194866),(148,136904365744242),(149,139104932954293),(150,15772303499),(151,136903292002418),(153,139103388999794),(154,129206375235757),(155,1085496714423672977),(156,129207784521867),(157,3579060207453001211929),(158,16980091048),(159,139103993348269),(160,103367622153040725921095702),(161,4206091864026900660242),(162,132506923581613),(163,9335174026812435374233),(164,1917109),(165,1139543212715466960),(166,15100747921),(167,1917075),(168,14430060691),(171,1085496718316462194),(176,10588822941716185341966),(180,129206508961819),(182,75264635128894884081246356),(183,16979836961),(189,136901614207129),(193,710640149700285549333606301718),(199,138554169819160),(206,16980385997),(209,8523368657785053610098),(211,1139547611097399503),(214,1360143716006101034),(226,114363102445583),(233,8671010155020405497970),(234,9335174024612942643314),(241,9187564045425673158770),(243,846820507706706249576388157522),(244,9335174026812032729202),(248,1139539912771100786),(249,15704932439),(257,1139547608681250930),(258,9187564045425673175154),(259,124259243802738),(271,31435871731116144759070751),(273,4868347825001033401583770371022880),(274,83566574952471),(275,136903627317395),(294,1139547609419292786),(295,1139543212648317083),(300,138554170409056),(302,9335174016363585175666),(309,1139528917453496519),(314,626472924366146531271154008233),(318,71032915262005098922950770),(324,100061396852759),(327,14430134386),(330,9187564045424196706418),(345,129206643695786),(353,129208120270962),(355,118207097659506),(367,23878351220444054044270617),(369,132505379938511),(370,116562259992721),(381,139104396075225),(383,134705409581170),(386,9335174030111171772494),(387,132506923581645),(392,124808731189362),(397,139104933027954),(400,124259109585010),(401,134704335839346),(405,1771058585456223633422),(408,15436898419),(419,968389930576674995),(420,12986944724889504055321),(423,4464621029226292109337),(427,1013429227600077003),(432,15168348274),(435,136904298930380),(436,76171477279255118197964914),(437,136903761952921),(441,1139534964968824946),(443,1117015867454570648),(444,963870386419859479),(448,75264524642109967430238414),(460,1058473471284658290),(462,238053864374314),(463,124259378307186),(465,126458200178759),(469,1139547610090455154),(473,118761685311602),(476,134155586953330),(480,1139534962686836850),(482,9335169523759611019379),(485,1612345298024710199),(486,4169401053255070638102),(487,1085494517749383337),(505,118207835979890),(518,1139547609419415666),(521,76171514199766513923932342),(524,118211594018951),(526,113260302041103),(529,9335174026812368273522),(531,1058472919917772935),(537,1121515066619011186),(542,1139547610090717298),(543,1139547610493419634),(546,9335137993614417010803),(550,118761685434482),(551,31132754692872165208088601),(552,1360166259886702606),(560,136351656902713),(568,9187577550176100221080),(571,1139547611097047154),(583,69520835506141542702383126),(585,224853617901608),(588,1292563332980850710),(589,3547439),(591,3383583),(595,3547423),(596,218256548134952),(600,1860035030454681622),(604,3481903),(608,114912522731674),(610,3449143),(613,3547447),(621,3383631),(623,24181431311140196295327758),(624,3514703),(628,3449175),(636,4169450606599229530144),(637,114363102478471),(647,3481969),(654,10551929453568162258958),(655,3449191),(659,968389382498762887),(678,1117015867252736089),(681,136345952133207),(703,2951834876849242325006),(709,2064618),(711,4169401053256614141977),(715,16926990787607296603275286),(727,1008919576832638991),(730,34155733468823773904101398),(733,8855364996965891448886),(736,100949475365906288218857486),(740,129207784562827),(742,1080990366620844071),(746,1139543212648112304),(752,2072789),(755,1777873),(761,119311441690777),(766,61056435924611024069853206),(768,129206845006024),(769,3481959),(773,1549697656571709014030),(774,968386083359498375),(778,1771076599854733148174),(779,10551974489564368805902),(781,86749098436884877575585840),(782,1015904),(784,123155906756641),(786,1139543212648317130),(787,3514721),(788,3481935),(792,1040449725382910154),(793,23878351220444054044270614),(794,2810143),(799,9150593984536427307062),(803,10551893424771143295001),(809,1121528814205796521),(810,2064499),(815,101716705247376),(816,126456253825191),(827,1139543212648317098),(828,299615645461855750389538013198),(829,2072776),(832,15101206735),(834,136349642858551),(843,968389382498336903),(845,1843400),(846,29319698112917294823981070),(850,129206576603334),(851,1585320400987095065),(855,14094540954),(858,127007620407462),(859,16926990841650492131688462),(861,1945621565987807264),(865,139103993348301),(866,29319698112917294823981078),(868,1917043),(871,10551929453568162258970),(877,1121530463808970968),(882,1121528814205984976),(883,1135039063265132746),(885,129206509060238),(896,127008761258150),(897,9335137998014275797193),(904,136903762043084),(906,9335110971468507898056),(910,139103993192590),(911,97318256050320),(913,1040455772025569414),(915,139104932798679),(918,1044962122311327951),(919,139104932798617),(922,2064491),(926,14564286664),(931,1121528812326559913),(933,12987052816778589241376),(934,1121523315305160857),(939,136905574121681),(942,116009685147786),(943,139103321661585),(948,9335174029561348718773),(949,129206576603278),(957,1139537713546518727),(958,1040450824827379878),(959,1040455773166624934),(964,129207784562858),(973,1008925627905540248),(974,13577312602188029493265),(976,123155906691105),(981,13825720335),(987,1917111),(993,65289927304997658451706002),(996,1585329197751590944),(999,1121528814205984944),(1005,129206240559238),(1008,927841589400092687),(1011,1053967120931905690),(1012,136903225057464),(1021,1504245711217672223),(1022,12322888959833657655327),(1024,118207768879242),(1025,16107307057),(1028,129206576603271),(1029,1121530463808970936),(1031,132506923409578),(1035,139104396075184),(1045,1085497268072161425),(1047,1121528812259319953),(1049,1771058585456223633425),(1050,13208332681419566997559),(1052,1585333595798167584),(1054,1288072926284996630),(1056,1139547609419391129),(1068,1135039063265132751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x168413282db0cf1 0x2a43af85f30682 0x87c31985490b3e 0xf642bd816305be) (w 0xe401a84de80e3 0x21c3ed8404806b 0x994075860d0be6 0xfc16d83030cf2)) (q (w 0x1c4230875f0b42 0x16740b183d900ae 0x168c2d5857b0f56 0x1c3c480590aca) (w 0x5bc36485a70662 0xb42a440078caa 0x144305867b015a 0xe636481110dd6))) (q (q (w 0x15242cf817b04e9 0x1eac30580ad0176 0x61c062815d0072 0x15943648393000e) (w 0xe62bd85a302c6 0x98c08f802d02b9 0x89c2f0833f001e 0x2ec2a4859f06d6)) (q (w 0x15ec1c980a9015a 0x3ac08f805e801f 0x7fc0e3843701da 0x18cc250820f098a) (w 0x1e242ce800f107a 0x168c2bd81630072 0xe4c00383310aca 0x19a003c6550d92)))) (q (q (q (w 0x1e003800f88f2 0x5742dc882f0a7d 0x102408d83c4805b 0x1b242d683310cee) (w 0x6d42bf403988f2 0x194c14e85d505aa 0x189433d818702ba 0x51433b8409060a)) (q (w 0x166364806d0caa 0x18402983050059 0x11e4036803900b2 0x159419886c9028a) (w 0xf5c0a34007800e 0x16743fe859e805b 0x6b425d84e10e06 0x61c33d829d06fa))) (q (q (w 0x195433b862500b6 0x16aa01cc5650d92 0x17cc42083410232 0x147c2cf85a70a92) (w 0x12dc05480ad0176 0x19541c981b10656 0x1bac2ce405382c6 0x14c02cc05100c2)) (q (w 0x168c01c85650d92 0x195201cc331000e 0x167a029c6c9102e 0x23417286a504d6) (w 0x13e4016854880b7 0x187402d859d0b1e 0xb609585e1080e 0x16e1c7805b0c39))))) (q (q (q (q (w 0xd43af80b10b41 0x1bc03880f70d0a 0xb42d5805b0b3a 0x6ec0dc84a90966) (w 0x200c1c981df0b4e 0x14c32a80590b46 0x1c364847f08f2 0x15ec2b28039036a)) (q (w 0x10419b4007801e 0x1a42f08072805b 0x189407886151006 0x1e240058187054e) (w 0x1c7201ac0d701c6 0xd6198803500a2 0x58c092843701d5 0x2ec32a80350b46))) (q (q (w 0x1eac00380f10b3e 0xe60038655006a 0x167419e82650ff5 0x183434240418e22) (w 0x169c2d5800b00e2 0x1042ce87fb04ca 0x61c202829d0706 0x58c0d881b31006)) (q (w 0x128c25c86290b46 0x1b0c01c801d0242 0xd406b80e301e2 0xcc40038655049e) (w 0x1e364857b0aca 0x11200ec427011d 0x100201ac39305f6 0x12201cc2ad0196)))) (q (q (q (w 0xe401a88010156 0xb540a540358812 0x61c200829d058a 0x18a440b81b5035e) (w 0x167c28e84a30972 0x1594003859d006a 0x19ea01ac6c90812 0x1c01a841d1056)) (q (w 0xaca01ac6c90812 0x11143f482630236 0x1d5c0e1865f08b6 0x1f3c37283dd0086) (w 0x22c2048035005e 0x36a01ac0070d92 0x2a405685490726 0x10e1c585a08083))) (q (q (w 0x127c27987c90c39 0x159424280410246 0x1c01a85a70b3a 0x1874058874a8083) (w 0x167c28e849f09e6 0x159424285ab0082 0xe2020c7ab006a 0x1d34400815d0822)) (q (w 0x163c0214039810a 0x1c4402280390a92 0xf3402140398726 0x169c01c859f0176) (w 0x159400386c90b3a 0x19ea01ac041006a 0x7440480170d6a 0xd400386c9011e)))))) (q (q (q (q (q (w 0xec2003c6550af6 0x5e002800b022a 0x1dfc39681770191 0x1e07f8006803b) (w 0x50201ac0c30ed1 0xda01cc83d0c6a 0x1a01bc08304ce 0xbc2094007801e)) (q (w 0xbe1538150801f 0x3b2003c101000d 0x11c09783f906fe 0x93409e822b0916) (w 0x1060f4831b081a 0x352021c19d06cd 0x11616180cd0126 0x129c02e87e10245))) (q (q (w 0x57c132833509de 0xb0c2b2827d0e46 0x112023c59f000e 0x113c2d140458036) (w 0x15242b2857b0b3a 0x1524058813a8093 0x167c2b285a10b3a 0x812029c007008a)) (q (w 0x11416180530702 0x2742504053800e 0x15ec2ce85ab107a 0x118402cc0070aca) (w 0x1141bc862100a6 0xf8c3004053800e 0x16e04f806b0136 0x17600382c300ca)))) (q (q (q (w 0x174230809900b1 0x1c022837900a6 0x66424980be808b 0x127c247860b09e6) (w 0x85410880ad02c6 0x1eac2d180490c2e 0x16842bd859d0a92 0x203a029c6210aca)) (q (w 0xa3c1f9807d021a 0x14e022805280b3 0x12cc0a1800101ed 0x66426284a903fe) (w 0x58c24784a10c16 0x85411282110c8e 0x15243d585a30092 0x1c2b2857b0b3a))) (q (q (w 0x14c04c804507ea 0x1c9c230400181fe 0x71c1a381fb0f86 0x40508149029e) (w 0x191c25084c5015a 0x15242ce857b0aca 0x114353859e808b 0x191c24f84f30b42)) (q (w 0x15242ce857b0aca 0x42d287350c42 0x12618d8470808b 0x162a022c38b0089) (w 0x43db80450002 0x83c02440018202 0x132c0e385ad03f6 0xd2427e81f308f6))))) (q (q (q (q (w 0x1162d285490b42 0x10600380430081 0x2ca021c00703e1 0x13c3e180d50bce) (w 0x1c08e80ff0622 0x10e0218000809f 0xd34001818301c1 0x15942a4857b0b42)) (q (w 0x407f83790b3e 0x29c3914053800e 0x4fc38a826d0e02 0x3fc16183c10642) (w 0x9e40e9405d800e 0x172409f80d102ba 0x1c161805d0266 0x14e021805280bb))) (q (q (w 0x169c2d1834f0b55 0x10402fc5490af6 0x3fc021859f00a6 0x17401e800100ba) (w 0x168201ec0070002 0x1c00085650172 0x80a020c00701fa 0xc6c1dc4043821e)) (q (w 0x1c01e8041077a 0xd54290846a80a7 0x16ac056802707b2 0x15242bd85a10b46) (w 0x1c07f84610aca 0x169c02080530716 0x7402780a080a7 0x14c01e80ff01f6)))) (q (q (q (w 0x179c31883570002 0x69a00ac001002a 0x1064068401d8e4e 0x1414782070212) (w 0xdcc04982e3003a 0x1c0298015077a 0x1e6a00ac03d0002 0x8ac0b9824d0efa)) (q (w 0xd400080ff0092 0x10c06e401d800e 0x118c00e81d506ce 0xf400380150b3e) (w 0x168401485aa803b 0xde407f85490af6 0x3fc00a801d007a 0x17f4111401d8716))) (q (q (w 0x934010834500d2 0xdf4330822b02fe 0x19ec137838b00c6 0x1403d80d10726) (w 0x167c01a83ab087a 0xf41de80d906f2 0x1c00080ff003a 0x167c00e805f002a)) (q (w 0x1d1a00ec0ff002a 0x4bc022815d05aa 0x3fc2cf857b01d2 0x11dc18d880b0716) (w 0x15941a280070002 0x541bc803d034e 0x86000801d01fe 0x741bb80130cf5))))))) (q (q (q (q (q (q (w 0x407f80150042 0xb8c3a340138716 0x4a41cf80490456 0x407f81a70716) (w 0xef400e8015000e 0x202010c03d0026 0x1340b18265038a 0x15242bd85a10b46)) (q (w 0xe3c17184610aca 0x3fc009801d0b3e 0x8400a854d0002 0x12c31040138716) (w 0xb0c42c40138026 0x4009858b002b 0x4c2c5401d800e 0x17f439e86da8043))) (q (q (w 0x96408382ff022e 0x3ec2cf800f03e6 0x1c07f80c1020a 0x3e00380c1031e) (w 0x3fc06081050d35 0x3ec1bc800f000e 0x407f801d0026 0x761478526801f)) (q (w 0x168c05a80270a11 0x1c07f85650af6 0xedc005801d06f2 0x3fc1538859024e) (w 0x400280070026 0x179c1664029801e 0x1c4413b82c70542 0x24c10387c301a2)))) (q (q (q (w 0x1400380ff051e 0xa60148020806b 0xa5409388090015 0xf60038005054e) (w 0xef4032803500fd 0x40038029007a 0x5a2007c00f0026 0x169436780298006)) (q (w 0x15ec04e847b0942 0x1042cf800701fe 0x16b400785ab08c2 0x3fc2bd80ad0026) (w 0x4e2b285490002 0x58c01080290b2d 0x15ec05680130b46 0x3c23085650a92))) (q (q (w 0x6003800101fe 0x2007c01d0015 0xfa000c1010032 0x16c42df801380c2) (w 0x14435b40198ada 0xdf423982cd041e 0x3a00ec1c70646 0x1c00282a7005e)) (q (w 0x127c2798016801f 0x68c15a86e6802f 0x194000836502ae 0x16a010c0070586) (w 0x19401081e3002a 0x1c16180ff0846 0x6c09680d08043 0x1c161828f040e))))) (q (q (q (q (w 0x16841e6859c8037 0x1682014c5650b4e 0xbe2cf80470aa6 0x15f42dd80d30d39) (w 0x162431f85870fc2 0x99401780bb0b02 0x5740bb81650732 0x4fc099867b0e02)) (q (w 0x1c161856500ba 0xa2017c01b0b3e 0x159401780150512 0xbe00d859f000e) (w 0xd8418380cf04c5 0xbc01ac0070586 0x2002017c0ff0042 0xd94147844d025a))) (q (q (w 0x242020c0070002 0x2ec2b2404384be 0x15ec020859f0052 0x3ac181803e8053) (w 0x186a01fc7ab0b3a 0xa9c04680e1021a 0xb9440182230aca 0xbc020859f0086)) (q (w 0x1400584fb05aa 0xa41538007024e 0x13040868400808b 0x41b583710576) (w 0x14ec05d8832808f 0x167c02285710b9a 0x10c17288030082 0x2c27d802f008e)))) (q (q (q (w 0xa9c0038127000a 0xb2014c57b0052 0x12842778509098a 0x168c1d1851d004e) (w 0x2ec00387ab0b3a 0x1042cf803d0087 0xbc07f80290aca 0x13bc1ce80788053)) (q (w 0x8c0b681e701ca 0x1c7c2368303057e 0x10a4357815d036a 0x46c0058653085a) (w 0x61c0658103021a 0x203c09a8127008e 0xd141b5840b054a 0x167c01e80070002))) (q (q (w 0x15ea011c0ff0082 0x1132014c0ff0052 0xa3c09680011002 0xebc2d7403d800e) (w 0x129c31385650242 0x9941e585090a0e 0x2c1db80c70686 0x1abc33d80f10022)) (q (w 0xf41a285f306c6 0x169c04b812d0032 0xa40008007051e 0xfc2d04011805e) (w 0xbc00885a70aca 0x2dc2d540118af6 0x3c2cf85a10176 0xa400885650af6)))))) (q (q (q (q (q (w 0x31c1ad80588023 0x25c096800b0766 0x660008007051e 0x16742d580390b45) (w 0x4400c859f0176 0x15942d0802f0052 0x136c01b8120807b 0x20e427e84f3094e)) (q (w 0x15f42c187e10072 0xf42b085810b12 0xbc1fa80190b3e 0x382008c0110052) (w 0x1c1538127002e 0x1594007859f0b42 0x3e07f857b0022 0x20ca008c2ad0271))) (q (q (w 0x2ec3b581630076 0xc2d185330086 0x40a680070af6 0x3c01080410b3e) (w 0xa61c5800e802f 0x200c22880330f39 0x5342d380070a66 0x143c25c859d0002)) (q (w 0x16743d5883d0946 0x6c2cf857b0176 0xa40078035002a 0x53402b4015800e) (w 0x58c00085a707b2 0x50a00dc57b0b46 0x58410981b70112 0x1474040848f00aa)))) (q (q (q (w 0x167c07585330176 0x1eac00d8019029a 0x3c00080070b3a 0x168c0b180170b56) (w 0x1daa00ac57b002a 0x1c00180150d02 0x3e07f8565001e 0x1d7404a401582de)) (q (w 0x441b080df06d2 0x7c03a82c30002 0x2bc0048131000e 0xd40078021002a) (w 0x13a428f802c8023 0x170427184dd0996 0x242ce87ab0746 0x262d185a101f2))) (q (q (w 0x1c00180e70dd5 0x2ec05780090007 0x3c2bd801101f2 0x3bc219815c8013) (w 0x4dc0118001000e 0x1e8405780090b4e 0x1012004c011001e 0x20d40c3829d076e)) (q (w 0x18a430181b30ffa 0x1eac27784eb0936 0x58c07c859d0062 0x24001800f0af6) (w 0x2bc2d080110b46 0x3fc1c68565001e 0xaa001c00f015e 0x1cd400080070e5e))))) (q (q (q (q (w 0x72004c0030b4a 0xdc4132843f0522 0xfc05d867b01ea 0xee40e383030b3e) (w 0x1c18d83ab087a 0x58c00183bd0002 0x169439a85a70b46 0x1cbc12e400f8006)) (q (w 0x1c09480010116 0xef42d2800f0e6a 0xfcc2cf400f8006 0x3a008c0a90176) (w 0x15942bd85a10012 0x4c002859c8013 0x1c03b828f1002 0x1a4299400f8002))) (q (q (w 0x1b3c362818305c2 0x9a425840138176 0x3cc41c84d709e6 0xe5c33d85590506) (w 0x2c00680130696 0xd2c2da859d000a 0x53c007859f0176 0x16842d385ab0786)) (q (w 0x162c2bd80030012 0x2943f3400d8006 0x57c1e983d104ca 0x128c262862903fe) (w 0x3e0e3883d0942 0x1dec1718025079d 0xe3c1f0800f0b3a 0x524083815d0022)))) (q (q (q (w 0x22c00380030142 0x162a006c57b001a 0x20f2006c00d0006 0x1c14781130932) (w 0x1a5c005400f838e 0x3c2ce80051002 0xa3c00085a302c6 0x1c0498207000e)) (q (w 0x60068003077a 0x16ac2d180270d75 0x167c05d80070b42 0x15ec004800d0002) (w 0x62b280030b16 0x600080030f6d 0xc05783970b15 0xc2c5838b0002))) (w 0x202 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h32 h59 h61 h95 h96 h97 h109 h110
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u95 Z1368 95),(R (R Z2750 u119 119) u125 125),(R u1 Z12 1)⟩,⟨(R u1 Z411 1),(R Z1796 u97 97),(R u63 (R u61 Z3137 61) 63),(R u1 Z411 1)⟩,⟨(R u109 Z651 109),Z2063,Z3784,(R u109 Z651 109)⟩,⟨(R u82 Z1011 82),(R u110 (R u109 Z2311 109) 110),Z4041,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,Z1428,(R (R Z2880 u55 55) u64 64),Z139⟩,⟨Z489,(R u109 Z1880 109),Z3463,Z489⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2151 98),Z3864,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R u110 Z2371 110),(R (R Z4070 u32 32) u96 96),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1498 u125 125),Z2958,(R u65 Z233 65)⟩,⟨Z543,Z1958,Z3560,Z543⟩,⟨Z790,(R (R Z2221 u111 111) u123 123),Z3918,Z790⟩,⟨Z1227,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4136,Z1227⟩⟩,⟨⟨(R u23 Z320 23),(R u98 Z1739 98),(R Z3017 u114 114),(R u23 Z320 23)⟩,⟨Z565,Z2031,Z3686,Z565⟩,⟨(R u23 Z922 23),Z2257,Z3964,(R u23 Z922 23)⟩,⟨(R u18 Z1290 18),Z2680,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1381,Z2781,(R u65 Z28 65)⟩,⟨(R u1 Z426 1),(R u98 Z1827 98),(R u110 Z3223 110),(R u1 Z426 1)⟩,⟨(R u109 Z657 109),(R u109 Z2091 109),Z3792,(R u109 Z657 109)⟩,⟨(R Z1048 u17 17),(R u110 (R u109 Z2357 109) 110),Z4048,(R Z1048 u17 17)⟩⟩,⟨⟨Z184,Z1440,(R (R Z2906 u119 119) u128 128),Z184⟩,⟨Z512,(R u109 Z1893 109),Z3489,Z512⟩,⟨(R u95 Z762 95),(R u110 (R u98 Z2160 98) 110),Z3895,(R u95 Z762 95)⟩,⟨(R u82 Z1120 82),Z2435,(R (R Z4076 u32 32) u96 96),(R u82 Z1120 82)⟩⟩,⟨⟨Z275,Z1535,(R (R Z2964 u123 123) u125 125),Z275⟩,⟨Z548,(R (R Z1984 u47 47) u55 55),Z3578,Z548⟩,⟨Z814,Z2228,(R (R Z3925 u32 32) u96 96),Z814⟩,⟨Z1247,(R (R Z2619 u55 55) u59 59),Z4140,Z1247⟩⟩,⟨⟨Z333,(R Z1769 u33 33),(R (R Z3094 u59 59) u64 64),Z333⟩,⟨Z613,Z2043,Z3719,Z613⟩,⟨(R (R Z964 u81 81) u87 87),Z2262,Z3970,(R (R Z964 u81 81) u87 87)⟩,⟨(R u82 Z1319 82),Z2691,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1397,Z2788,(R u65 Z115 65)⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),Z3327,(R u65 Z443 65)⟩,⟨Z665,(R u109 Z2102 109),Z3830,Z665⟩,⟨Z1069,(R u110 (R u109 Z2362 109) 110),Z4056,Z1069⟩⟩,⟨⟨(R u1 Z205 1),(R u61 Z1466 61),(R Z2911 u128 128),(R u1 Z205 1)⟩,⟨Z522,(R u34 Z1911 34),Z3496,Z522⟩,⟨Z777,(R (R Z2191 u47 47) u59 59),Z3902,Z777⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R Z2459 u46 46) u47 47) u64 64),Z4108,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u127 (R u95 Z1592 95) 127),Z2992,Z300⟩,⟨Z557,(R (R Z2009 u111 111) u119 119),Z3620,Z557⟩,⟨(R Z826 u96 96),Z2236,Z3935,(R Z826 u96 96)⟩,⟨Z1268,(R (R Z2642 u119 119) u123 123),Z4157,Z1268⟩⟩,⟨⟨Z348,Z1780,(R (R Z3119 u123 123) u128 128),Z348⟩,⟨Z618,Z2047,Z3756,Z618⟩,⟨(R u82 Z997 82),Z2269,Z3977,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R Z2697 u114 114),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1404,(R Z2802 u114 114),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),Z3337,(R u65 Z450 65)⟩,⟨Z718,(R Z2114 u97 97),Z3854,Z718⟩,⟨(R u18 Z1077 18),(R u110 Z2367 110),Z4063,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1478,Z2932,(R u1 Z213 1)⟩,⟨Z530,(R u110 (R u98 Z1942 98) 110),Z3540,Z530⟩,⟨Z782,Z2198,Z3913,Z782⟩,⟨(R u23 Z1186 23),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4113,(R u23 Z1186 23)⟩⟩,⟨⟨(R u23 Z314 23),(R u34 Z1723 34),Z2998,(R u23 Z314 23)⟩,⟨Z561,Z2014,Z3670,Z561⟩,⟨(R u82 Z907 82),Z2252,(R (R Z3946 u32 32) u96 96),(R u82 Z907 82)⟩,⟨Z1280,Z2652,Z4161,Z1280⟩⟩,⟨⟨Z401,Z1791,(R u63 (R u61 Z3125 61) 63),Z401⟩,⟨Z630,Z2054,Z3762,Z630⟩,⟨(R u82 Z1007 82),Z2274,Z4034,(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2733,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1370,(R Z2751 u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z417 1),Z1799,(R u63 (R u61 Z3139 61) 63),(R u1 Z417 1)⟩,⟨Z652,Z2064,Z3787,Z652⟩,⟨(R u82 Z1012 82),(R u109 Z2320 109),Z4044,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,Z1429,(R (R Z2881 u55 55) u64 64),Z172⟩,⟨Z497,Z1881,Z3464,Z497⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2152 98),Z3866,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R u110 Z2374 110),(R (R Z4073 u32 32) u96 96),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1532,(R (R Z2959 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z545,(R (R Z1979 u47 47) u55 55),Z3572,Z545⟩,⟨Z792,(R (R Z2222 u111 111) u123 123),Z3919,Z792⟩,⟨(R (R Z1229 u87 87) u96 96),Z2594,Z4137,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z328,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,Z328⟩,⟨Z588,Z2040,Z3688,Z588⟩,⟨(R u23 Z935 23),Z2258,Z3965,(R u23 Z935 23)⟩,⟨(R u18 Z1297 18),Z2681,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1384 95),Z2782,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z434 65),(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),(R u65 Z434 65)⟩,⟨(R u109 Z659 109),Z2093,Z3794,(R u109 Z659 109)⟩,⟨Z1057,(R u110 (R u109 Z2358 109) 110),Z4049,Z1057⟩⟩,⟨⟨Z185,(R Z1441 u96 96),(R (R Z2907 u119 119) u128 128),Z185⟩,⟨Z513,Z1894,Z3491,Z513⟩,⟨(R u95 Z764 95),(R u110 (R u98 Z2161 98) 110),Z3896,(R u95 Z764 95)⟩,⟨Z1126,Z2453,(R (R Z4077 u32 32) u96 96),Z1126⟩⟩,⟨⟨Z287,Z1536,Z2965,Z287⟩,⟨Z551,(R (R Z2005 u111 111) u119 119),Z3579,Z551⟩,⟨Z818,Z2229,Z3929,Z818⟩,⟨(R Z1260 u17 17),(R (R Z2620 u55 55) u59 59),Z4153,(R Z1260 u17 17)⟩⟩,⟨⟨Z341,Z1777,(R (R Z3096 u59 59) u64 64),Z341⟩,⟨Z615,Z2044,Z3721,Z615⟩,⟨(R (R Z965 u81 81) u87 87),Z2265,Z3972,(R (R Z965 u81 81) u87 87)⟩,⟨(R u82 Z1323 82),Z2692,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1398,Z2789,(R u65 Z117 65)⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),Z3328,(R u65 Z446 65)⟩,⟨Z702,(R u109 Z2103 109),Z3831,Z702⟩,⟨(R (R Z1070 u81 81) u87 87),(R u110 (R u109 Z2363 109) 110),Z4059,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z207 1),(R u61 Z1467 61),Z2912,(R u1 Z207 1)⟩,⟨Z525,(R u98 Z1932 98),Z3521,Z525⟩,⟨Z778,(R (R Z2193 u47 47) u59 59),(R (R Z3903 u32 32) u96 96),Z778⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2460 u47 47) u64 64),Z4109,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z308 23),(R u127 (R u95 Z1595 95) 127),Z2994,(R u23 Z308 23)⟩,⟨Z558,(R (R Z2010 u111 111) u119 119),Z3632,Z558⟩,⟨(R Z827 u96 96),Z2241,Z3938,(R Z827 u96 96)⟩,⟨Z1271,(R (R Z2645 u119 119) u123 123),Z4158,Z1271⟩⟩,⟨⟨(R Z349 u87 87),Z1781,(R (R Z3120 u123 123) u128 128),(R Z349 u87 87)⟩,⟨Z619,Z2051,Z3758,Z619⟩,⟨(R u82 Z998 82),Z2270,Z3978,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R Z2699 u114 114),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1415 u32 32),(R Z2804 u114 114),(R u65 Z128 65)⟩,⟨(R u65 Z452 65),Z1850,Z3339,(R u65 Z452 65)⟩,⟨Z724,(R u34 Z2119 34),Z3858,Z724⟩,⟨(R u82 Z1103 82),(R u110 Z2368 110),Z4064,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1484 95),Z2946,(R u65 Z221 65)⟩,⟨Z531,(R u98 Z1943 98),Z3542,Z531⟩,⟨Z784,Z2211,Z3914,Z784⟩,⟨(R u23 Z1189 23),Z2525,Z4115,(R u23 Z1189 23)⟩⟩,⟨⟨(R u23 Z317 23),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3003,(R u23 Z317 23)⟩,⟨Z562,Z2019,Z3680,Z562⟩,⟨(R u82 Z910 82),Z2253,Z3949,(R u82 Z910 82)⟩,⟨(R Z1282 u81 81),(R Z2670 u50 50),Z4164,(R Z1282 u81 81)⟩⟩,⟨⟨Z403,Z1792,(R u63 (R u61 Z3126 61) 63),Z403⟩,⟨Z632,Z2055,Z3763,Z632⟩,⟨(R u82 Z1008 82),Z2275,(R (R Z4035 u32 32) u96 96),(R u82 Z1008 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2736,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1372 95),(R (R Z2752 u119 119) u125 125),(R u65 Z24 65)⟩,⟨(R u1 Z421 1),(R u34 Z1810 34),Z3177,(R u1 Z421 1)⟩,⟨(R u109 Z653 109),Z2068,Z3789,(R u109 Z653 109)⟩,⟨Z1021,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4045,Z1021⟩⟩,⟨⟨Z174,Z1430,(R (R Z2883 u55 55) u64 64),Z174⟩,⟨Z498,(R u109 Z1886 109),Z3465,Z498⟩,⟨(R (R Z750 u31 31) u47 47),(R u110 (R u98 Z2154 98) 110),Z3868,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R u110 Z2375 110),(R (R Z4074 u32 32) u96 96),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1533,(R (R Z2960 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z546,(R (R Z1982 u47 47) u55 55),Z3575,Z546⟩,⟨Z795,Z2223,Z3923,Z795⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2615 u55 55) u59 59),Z4138,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨Z330,Z1746,(R (R Z3092 u59 59) u64 64),Z330⟩,⟨Z604,Z2041,Z3706,Z604⟩,⟨Z953,Z2259,(R (R Z3966 u32 32) u96 96),Z953⟩,⟨(R u18 Z1303 18),Z2682,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1391 u123 123),Z2783,Z88⟩,⟨(R u65 Z437 65),(R u98 Z1829 98),Z3324,(R u65 Z437 65)⟩,⟨(R u109 Z663 109),Z2094,Z3826,(R u109 Z663 109)⟩,⟨Z1058,(R u110 (R u109 Z2359 109) 110),(R (R Z4050 u32 32) u96 96),Z1058⟩⟩,⟨⟨Z187,(R Z1442 u96 96),(R (R Z2909 u119 119) u128 128),Z187⟩,⟨Z518,(R u109 Z1898 109),Z3493,Z518⟩,⟨(R u95 Z767 95),Z2170,Z3897,(R u95 Z767 95)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z4078 u32 32) u96 96),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1546,Z2968,Z288⟩,⟨Z554,(R Z2006 u111 111),Z3582,Z554⟩,⟨Z821,Z2230,Z3931,Z821⟩,⟨Z1265,Z2623,Z4154,Z1265⟩⟩,⟨⟨Z344,Z1778,Z3111,Z344⟩,⟨Z616,Z2045,Z3722,Z616⟩,⟨(R (R Z966 u81 81) u87 87),Z2266,Z3975,(R (R Z966 u81 81) u87 87)⟩,⟨(R u82 Z1325 82),Z2693,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1402,Z2793,(R u65 Z125 65)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z3333,(R u65 Z447 65)⟩,⟨(R u110 Z704 110),Z2106,Z3832,(R u110 Z704 110)⟩,⟨(R (R Z1072 u81 81) u87 87),(R u110 (R u109 Z2364 109) 110),Z4060,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1474 95),(R u61 Z2919 61),(R u1 Z211 1)⟩,⟨Z528,(R u110 (R u98 Z1936 98) 110),Z3536,Z528⟩,⟨Z779,(R (R Z2195 u47 47) u59 59),Z3906,Z779⟩,⟨Z1182,(R (R Z2486 u111 111) u128 128),Z4110,Z1182⟩⟩,⟨⟨Z309,(R u127 (R u95 Z1598 95) 127),Z2995,Z309⟩,⟨Z559,Z2011,Z3641,Z559⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2242,Z3939,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),Z4159,Z1274⟩⟩,⟨⟨(R Z352 u87 87),Z1789,(R (R Z3122 u123 123) u128 128),(R Z352 u87 87)⟩,⟨Z620,Z2052,Z3760,Z620⟩,⟨(R u82 Z999 82),Z2271,Z3979,(R u82 Z999 82)⟩,⟨Z1337,Z2700,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1423,(R Z2805 u114 114),(R u65 Z129 65)⟩,⟨Z455,Z1852,Z3439,Z455⟩,⟨Z735,(R u98 Z2145 98),Z3860,Z735⟩,⟨(R u82 Z1107 82),(R u110 Z2369 110),(R (R Z4067 u32 32) u96 96),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1485 95),Z2947,(R u65 Z231 65)⟩,⟨Z541,(R u110 (R u98 Z1948 98) 110),Z3543,Z541⟩,⟨Z786,(R (R Z2217 u111 111) u123 123),Z3916,Z786⟩,⟨(R u23 Z1192 23),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4122,(R u23 Z1192 23)⟩⟩,⟨⟨Z318,(R u98 Z1735 98),Z3004,Z318⟩,⟨Z563,Z2020,Z3683,Z563⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2254,Z3952,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1285 u81 81),Z2678,Z4166,(R Z1285 u81 81)⟩⟩,⟨⟨Z404,(R Z1794 u97 97),(R u63 (R u61 Z3128 61) 63),Z404⟩,⟨(R u109 Z648 109),Z2056,Z3764,(R u109 Z648 109)⟩,⟨(R u82 Z1009 82),(R u110 (R u109 Z2307 109) 110),Z4038,(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1379 95),Z2753,(R u65 Z25 65)⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),(R u110 Z3220 110),(R u1 Z423 1)⟩,⟨(R u109 Z654 109),(R (R Z2089 u33 33) u45 45),Z3791,(R u109 Z654 109)⟩,⟨Z1023,(R u110 (R u109 Z2356 109) 110),Z4046,Z1023⟩⟩,⟨⟨Z176,Z1436,(R (R Z2884 u55 55) u64 64),Z176⟩,⟨(R Z510 u66 66),(R u109 Z1892 109),Z3467,(R Z510 u66 66)⟩,⟨(R u95 Z753 95),(R u98 Z2157 98),Z3881,(R u95 Z753 95)⟩,⟨(R u82 Z1119 82),(R u110 Z2381 110),(R (R Z4075 u32 32) u96 96),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1534,(R (R Z2961 u123 123) u125 125),(R u65 Z239 65)⟩,⟨Z547,(R (R Z1983 u47 47) u55 55),Z3577,Z547⟩,⟨Z808,Z2224,Z3924,Z808⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z4139,Z1235⟩⟩,⟨⟨Z331,Z1763,(R (R Z3093 u59 59) u64 64),Z331⟩,⟨Z612,Z2042,Z3716,Z612⟩,⟨Z963,Z2261,Z3969,Z963⟩,⟨(R u82 Z1316 82),Z2690,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1394,Z2787,(R u1 Z99 1)⟩,⟨(R u65 Z441 65),(R u98 Z1836 98),Z3325,(R u65 Z441 65)⟩,⟨(R u109 Z664 109),(R u109 Z2096 109),Z3829,(R u109 Z664 109)⟩,⟨Z1059,(R u110 (R u109 Z2361 109) 110),Z4053,Z1059⟩⟩,⟨⟨Z194,Z1447,(R (R Z2910 u119 119) u128 128),Z194⟩,⟨Z519,(R u34 Z1906 34),Z3495,Z519⟩,⟨(R Z772 u111 111),Z2174,Z3901,(R Z772 u111 111)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R Z2458 u46 46) u47 47) u64 64),Z4105,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1547 u96 96),(R Z2990 u50 50),(R Z298 u66 66)⟩,⟨Z556,(R (R Z2008 u111 111) u119 119),Z3613,Z556⟩,⟨(R Z824 u96 96),Z2233,Z3934,(R Z824 u96 96)⟩,⟨Z1267,(R (R Z2641 u119 119) u123 123),Z4156,Z1267⟩⟩,⟨⟨(R Z347 u87 87),Z1779,(R (R Z3118 u123 123) u128 128),(R Z347 u87 87)⟩,⟨Z617,Z2046,Z3724,Z617⟩,⟨(R u18 Z981 18),Z2267,Z3976,(R u18 Z981 18)⟩,⟨(R u82 Z1328 82),(R Z2696 u114 114),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1403,Z2794,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z1840 98),Z3335,(R u65 Z449 65)⟩,⟨(R u110 Z716 110),(R u109 Z2109 109),Z3848,(R u110 Z716 110)⟩,⟨Z1076,(R u110 (R u109 Z2365 109) 110),Z4062,Z1076⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1475 95),(R u61 Z2931 61),(R u1 Z212 1)⟩,⟨Z529,(R u98 Z1937 98),Z3539,Z529⟩,⟨Z781,(R (R Z2196 u47 47) u59 59),Z3909,Z781⟩,⟨(R u23 Z1185 23),Z2488,Z4112,(R u23 Z1185 23)⟩⟩,⟨⟨(R u23 Z310 23),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2997,(R u23 Z310 23)⟩,⟨Z560,Z2013,Z3651,Z560⟩,⟨(R u82 Z906 82),Z2250,Z3940,(R u82 Z906 82)⟩,⟨Z1277,Z2647,Z4160,Z1277⟩⟩,⟨⟨Z400,Z1790,(R Z3123 u128 128),Z400⟩,⟨Z621,Z2053,Z3761,Z621⟩,⟨(R u82 Z1000 82),Z2272,Z3980,(R u82 Z1000 82)⟩,⟨Z1341,Z2732,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1424,Z2859,(R u65 Z130 65)⟩,⟨Z486,(R (R Z1877 u33 33) u45 45),Z3460,Z486⟩,⟨(R (R Z747 u31 31) u47 47),(R u110 (R u98 Z2148 98) 110),Z3861,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R u110 Z2370 110),(R (R Z4068 u32 32) u96 96),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1487 95),Z2948,(R u65 Z232 65)⟩,⟨Z542,(R u110 (R u98 Z1949 98) 110),Z3559,Z542⟩,⟨Z788,(R (R Z2219 u111 111) u123 123),Z3917,Z788⟩,⟨Z1224,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4135,Z1224⟩⟩,⟨⟨(R u23 Z319 23),(R u98 Z1736 98),(R Z3015 u114 114),(R u23 Z319 23)⟩,⟨Z564,Z2021,Z3684,Z564⟩,⟨Z917,Z2256,Z3960,Z917⟩,⟨Z1288,Z2679,Z1288,Z1288⟩⟩,⟨⟨Z405,(R Z1795 u97 97),(R u63 (R u61 Z3135 61) 63),Z405⟩,⟨Z650,Z2059,Z3765,Z650⟩,⟨(R u82 Z1010 82),(R u110 (R u109 Z2309 109) 110),Z4039,(R u82 Z1010 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
