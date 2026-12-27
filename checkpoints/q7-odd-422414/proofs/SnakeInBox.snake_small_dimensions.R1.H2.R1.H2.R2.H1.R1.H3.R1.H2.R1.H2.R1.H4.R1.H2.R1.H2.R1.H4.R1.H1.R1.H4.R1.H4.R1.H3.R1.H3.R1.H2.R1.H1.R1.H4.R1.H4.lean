import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548875) (lf 1417379) (lf 680003) (lf 134706483601589)) (node (lf 10671497359) (lf 26941189349415) (lf 1728595) (lf 8658034801)) (node (lf 118208171548823) (lf 4094107701) (lf 1720474) (lf 126454038577176)) (node (lf 18144022421519) (lf 549472143847800858) (lf 136905372803273) (lf 138550143057966))) (node (node (lf 10134560903) (lf 127004935774343) (lf 127008023044231) (lf 7986896951)) (node (lf 97316510998665) (lf 11745419407) (lf 6241820693) (lf 3227941)) (node (lf 252219172996694036) (lf 252231819058266134) (lf 139103322218701) (lf 133051376877596)) (node (lf 1318945) (lf 68723570860077) (lf 16175177901) (lf 12483076154))) (node (node (lf 900812294652502150) (lf 11879653513) (lf 14027432077) (lf 8389615675)) (node (lf 12013707411) (lf 132503030849709) (lf 14430134471) (lf 3342691)) (node (lf 32437673615379) (lf 66524816023605) (lf 15101305041) (lf 136350046027806)) (node (lf 53330676293661) (lf 139101174472877) (lf 132507057856689) (lf 15033172035))) (node (node (lf 112710479126669) (lf 12550758539) (lf 16174948557) (lf 1139544861982818492)) (node (lf 17044108140563) (lf 32439284441139) (lf 16711852185) (lf 9664503824)) (node (lf 3394471143134332141588) (lf 136901614182553) (lf 4353927054535982366758) (lf 16107044899)) (node (lf 123708011454621) (lf 1433759) (lf 133605898215603) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 1482925) (lf 1745097) (lf 139104664330421)) (node (lf 10671480967) (lf 61026049810471) (lf 16309199059) (lf 8657969217)) (node (lf 100615985488019) (lf 12685058227) (lf 68725987057693) (lf 138548666662936)) (node (lf 423355959239458838) (lf 12685107355) (lf 1080992019110232232) (lf 117659958689846))) (node (node (lf 13355835527) (lf 6715398561535624495238) (lf 14027399367) (lf 2039929)) (node (lf 7674566190327676371080) (lf 26941189365777) (lf 14295916693) (lf 3244331)) (node (lf 10268893333) (lf 531454995955236886) (lf 139103053652125) (lf 10940039198)) (node (lf 53328528793629) (lf 68723839311901) (lf 139104396091597) (lf 136351925076026))) (node (node (lf 9597722763) (lf 8560118009301034123400) (lf 1062970472298815628) (lf 68727731888189)) (node (lf 14161207443) (lf 132503030849681) (lf 118211594469526) (lf 83572547584016)) (node (lf 87421711769739) (lf 136901614297269) (lf 1859683) (lf 12215148598)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 132506990739632) (lf 16241279043))) (node (node (lf 918828892453707914) (lf 4094042157) (lf 14027399313) (lf 1056863)) (node (lf 47832447000599) (lf 133602945179827) (lf 16711753881) (lf 136349106503696)) (node (lf 103914386186381) (lf 33539064487979) (lf 127558852821190) (lf 16644333688)) (node (lf 123708011454609) (lf 292766964886405152) (lf 133605831098546) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 56628540153895) (lf 12027664485213765386246) (lf 1135041812513849524)) (node (lf 1187857) (lf 495422350444249102) (lf 14430134419) (lf 3227907)) (node (lf 118208171532423) (lf 12685058197) (lf 15101304989) (lf 100066027552796)) (node (lf 88521357615247) (lf 12550758555) (lf 1933538) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 3825541159) (lf 1712329) (lf 576527280676700216)) (node (lf 1204243) (lf 35737416622097) (lf 16443482325) (lf 3350935)) (node (lf 12416393367) (lf 1515577) (lf 6376054815) (lf 105563719991326)) (node (lf 35736342749201) (lf 103916399665309) (lf 7584211047) (lf 123158187999296))) (node (node (lf 11476787339) (lf 10994466657705893576714) (lf 1704078) (lf 4722929499900524331068)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 15101255881) (lf 10939924496)) (node (lf 12550643867) (lf 136901614297257) (lf 133056343859362) (lf 12886237248)) (node (lf 123705863954585) (lf 1581239) (lf 1990771) (lf 14362124374))) (node (node (lf 25840603750411) (lf 12685025453) (lf 132506252353741) (lf 974959)) (node (lf 47832447049751) (lf 133602945163411) (lf 1117010369560772760) (lf 10939990040)) (node (lf 6936696433977169445004) (lf 67624059232299) (lf 1908841) (lf 105564793733166)) (node (lf 417827) (lf 576496490189815840) (lf 68727597867061) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 96218610196615) (lf 127008023060679) (lf 8121147479)) (node (lf 114908697059469) (lf 11879702695) (lf 1744981) (lf 3162391)) (node (lf 7895918115861830975622) (lf 1499191) (lf 14832738461) (lf 117658213859356)) (node (lf 10671579287) (lf 35738222026797) (lf 1851562) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 12416524455) (lf 15638012041) (lf 16712114361)) (node (lf 3422773267) (lf 62126769446957) (lf 423386199232135190) (lf 3342663)) (node (lf 12416393353) (lf 35737953558553) (lf 576514084926357536) (lf 10604027934)) (node (lf 35736342732825) (lf 139100906021021) (lf 62129856946257) (lf 133053792796736))) (node (node (lf 86321394720907) (lf 12550774955) (lf 62128917192781) (lf 139104597410012)) (node (lf 117108525703317) (lf 7084346957107568115856) (lf 14430052505) (lf 105562780467216)) (node (lf 12550627475) (lf 136901614280857) (lf 1892455) (lf 14362632278)) (node (lf 106113677893785) (lf 1532079) (lf 4501537042520552914994) (lf 136353804124246))) (node (node (lf 9731956875) (lf 15906349229) (lf 123709085524113) (lf 8658067577)) (node (lf 100615582834835) (lf 8929061900174174208146) (lf 1802450) (lf 105563317338136)) (node (lf 8117414155484147122316) (lf 67623924949019) (lf 132506789404873) (lf 126455514972206)) (node (lf 1466531) (lf 12953526449) (lf 136905641320661) (lf 138554572243056))))) (node (node (node (node (lf 9518817198302440800262) (lf 1482915) (lf 811075) (lf 139104933028053)) (node (lf 11745239183) (lf 61026184060971) (lf 63227757748243) (lf 8658034785)) (node (lf 100615582834823) (lf 7852236853) (lf 1810525) (lf 131951596797976)) (node (lf 17044242358287) (lf 549471593488007194) (lf 136905372803241) (lf 102266795671606))) (node (node (lf 13355786375) (lf 127005875364007) (lf 1035945575462789254) (lf 7986798679)) (node (lf 114910844559501) (lf 792729753094504590) (lf 1745107) (lf 3309861)) (node (lf 252219172996694024) (lf 531455546046693414) (lf 123709890863261) (lf 136349911810076)) (node (lf 18144022470681) (lf 68723570860061) (lf 16980484301) (lf 126456320278586))) (node (node (lf 1812062219) (lf 15637815465) (lf 15906611405) (lf 8255332411)) (node (lf 14161191059) (lf 97318524493969) (lf 14430134423) (lf 3342709)) (node (lf 32437673615371) (lf 66524816023593) (lf 15101304993) (lf 138549069316126)) (node (lf 35736342700049) (lf 139101174472861) (lf 132507057660081) (lf 827459))) (node (node (lf 112711552868493) (lf 6862972516324592599178) (lf 14027432081) (lf 1056891)) (node (lf 17044108140551) (lf 32439284424723) (lf 16711950537) (lf 126453501706256)) (node (lf 103914654638235) (lf 9150449853405433594024) (lf 4353927053985891008550) (lf 16107462768)) (node (lf 106113677861009) (lf 864793395251757214) (lf 134156727894226) (lf 133055940280416)))) (node (node (node (lf 1204363) (lf 98967590600866) (lf 1745101) (lf 1135043461982863572)) (node (lf 11745222791) (lf 216198623455920142) (lf 14295916691) (lf 8657838145)) (node (lf 118208171532435) (lf 16443154611) (lf 15101305045) (lf 86871887822876)) (node (lf 423355959239458830) (lf 103916399648939) (lf 1117020816129196200) (lf 123157516910646))) (node (node (lf 11208417415) (lf 8486285992611741450374) (lf 1646791) (lf 66528440393785)) (node (lf 7674638256168252850316) (lf 62125695688749) (lf 1810645) (lf 3309867)) (node (lf 10805780631) (lf 12416639155) (lf 9298167940976408625308) (lf 95668115193886)) (node (lf 18144022437905) (lf 106115557187757) (lf 139104396091565) (lf 138550948364346))) (node (node (lf 10403029131) (lf 1400875) (lf 14027382927) (lf 4722929499901061333084)) (node (lf 12013756563) (lf 106114751766673) (lf 15101255893) (lf 85771570872336)) (node (lf 10671595675) (lf 106115288719513) (lf 13060754226330580041762) (lf 12482723875)) (node (lf 88521357631633) (lf 9298023808194401697964) (lf 132506990543024) (lf 16643981379))) (node (node (lf 1171471) (lf 11879686315) (lf 16175079633) (lf 1007735)) (node (lf 30238650327059) (lf 102816485367955) (lf 1117015867253227720) (lf 138548129792016)) (node (lf 103914386137229) (lf 33539064487963) (lf 127558852821158) (lf 16912769148)) (node (lf 8265006124671624741008) (lf 576496490458316848) (lf 2007157) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 30239724199943) (lf 14430052551) (lf 1135043461982617780)) (node (lf 2951695242168969052172) (lf 495421800352890894) (lf 133605092909203) (lf 3293443)) (node (lf 118209782210711) (lf 16443220149) (lf 16980353237) (lf 102265050841116)) (node (lf 10805829787) (lf 846779546229620890) (lf 15839543466) (lf 133053121708086))) (node (node (lf 84122371432583) (lf 3825606697) (lf 15638077641) (lf 576527280676601912)) (node (lf 1812111379) (lf 62126769446959) (lf 14832803989) (lf 3178821)) (node (lf 101715094446217) (lf 35737953558581) (lf 1843297) (lf 10603749406)) (node (lf 53328528793617) (lf 139100906021045) (lf 7584210991) (lf 12885729344))) (node (node (lf 11476885643) (lf 10994520700901422022666) (lf 13960265870) (lf 139104664527069)) (node (lf 1220629) (lf 132504104607913) (lf 16711950551) (lf 95667175669776)) (node (lf 10671579283) (lf 136901614297241) (lf 827491) (lf 548899)) (node (lf 123705863954577) (lf 1581231) (lf 64329148424243) (lf 126458199326806))) (node (node (lf 25840603750407) (lf 11879686285) (lf 123709085556881) (lf 974943)) (node (lf 47832446984199) (lf 133603213598867) (lf 1117015867253129368) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 67624059232283) (lf 66528037642343) (lf 11677491246)) (node (lf 811043) (lf 12953559225) (lf 112434676543674628493180980) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 127005338443943) (lf 15503909063) (lf 8121147447)) (node (lf 97316511015049) (lf 97318524477583) (lf 6241820755) (lf 3293463)) (node (lf 7896026205551422750854) (lf 31339772698647) (lf 16980353181) (lf 123155772080156)) (node (lf 10671579279) (lf 35738222026781) (lf 1941613) (lf 12482797626))) (node (node (lf 110512261177481) (lf 11342766217) (lf 6241787981) (lf 16712016057)) (node (lf 5570256915) (lf 35737416572945) (lf 531476438915366934) (lf 3318163)) (node (lf 6789122479188201341064) (lf 66524816023607) (lf 4722803383716721328160) (lf 126454441230366)) (node (lf 53328528777241) (lf 106115557138589) (lf 62129856913457) (lf 136352327729216))) (node (node (lf 112710479093899) (lf 11611234443) (lf 62128917192777) (lf 139104597409980)) (node (lf 954862087250813074) (lf 8855301943827497320616) (lf 16711868569) (lf 9664225296)) (node (lf 12550627467) (lf 106115288604825) (lf 61029808365607) (lf 15033172003)) (node (lf 123705863938201) (lf 1532063) (lf 4501537041969656250418) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 15906218125) (lf 132505178546321) (lf 8658067569)) (node (lf 118207768879251) (lf 8929061901273685835922) (lf 14765670554) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 67623924883483) (lf 132506789404841) (lf 131953073193006)) (node (lf 1859747) (lf 12953460897) (lf 136905641320629) (lf 136355683172466))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 11953940565911115726914) (lf 139104933028021)) (node (lf 10671480971) (lf 61026184060967) (lf 14430150867) (lf 8658034753)) (node (lf 118207768879239) (lf 4279914871868140961812) (lf 53332555767837) (lf 133051108442136)) (node (lf 52228882915351) (lf 12685107379) (lf 132506789159081) (lf 105565330604086))) (node (node (lf 10134610055) (lf 127005338427527) (lf 1646665) (lf 7986798647)) (node (lf 114910844690577) (lf 1450033) (lf 14832804051) (lf 3326245)) (node (lf 84122774184073) (lf 531455546046693398) (lf 139103322218653) (lf 138548935098396)) (node (lf 18144022470673) (lf 68723839311925) (lf 16980484269) (lf 131953878499386))) (node (node (lf 2885804043) (lf 15637881001) (lf 14832738445) (lf 2072701)) (node (lf 10403111059) (lf 132503030849705) (lf 14430036119) (lf 3252619)) (node (lf 10404098780955983101962) (lf 66524816023577) (lf 15101206689) (lf 11678277678)) (node (lf 53328528744465) (lf 139100905971869) (lf 132506789224625) (lf 15435874371))) (node (node (lf 112711552966797) (lf 3288703019) (lf 15101206729) (lf 1056887)) (node (lf 30238650343447) (lf 63225878470707) (lf 15101141145) (lf 131951059927056)) (node (lf 86322065875085) (lf 9150418326558640242840) (lf 128108608643271) (lf 16241279011)) (node (lf 123705863905425) (lf 1581121) (lf 134156727894194) (lf 136354475212896)))) (node (node (node (lf 1335435) (lf 1368103) (lf 14228750536) (lf 1135043461982863540)) (node (lf 11745353871) (lf 495422350444281894) (lf 133604958691475) (lf 3162371)) (node (lf 118209782145171) (lf 12685090997) (lf 15101305037) (lf 10940022812)) (node (lf 423355959239426062) (lf 103916399583387) (lf 1117024664621220008) (lf 12214640694))) (node (node (lf 13355901063) (lf 8486322024707295297670) (lf 15638012103) (lf 576527280676700264)) (node (lf 7674638256168252850312) (lf 35737416622121) (lf 2007253) (lf 3162419)) (node (lf 101715094462601) (lf 12282388631) (lf 6510338135) (lf 100066161770526)) (node (lf 35736342749209) (lf 106115557187741) (lf 132507057627309) (lf 12885450816))) (node (node (lf 11476770955) (lf 32438747504683) (lf 1704134) (lf 4722929499901061333052)) (node (lf 14161240211) (lf 132504104607917) (lf 16711868629) (lf 86871082516496)) (node (lf 10537361555) (lf 136902151184567) (lf 13060808269526108487714) (lf 12483584058)) (node (lf 123705863954589) (lf 9298010295745849426076) (lf 132506722107568) (lf 16912449603))) (node (node (lf 17043571204103) (lf 12684992683) (lf 15101206673) (lf 1007727)) (node (lf 47832446984211) (lf 133603213615283) (lf 1008923978503880856) (lf 85772107743256)) (node (lf 121508719730837) (lf 67624059232307) (lf 127558852591782) (lf 100067235512366)) (node (lf 319523) (lf 576496490458316832) (lf 68727597867123) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 56628540203047) (lf 15503794375) (lf 8121147507)) (node (lf 79724190736521) (lf 11879702699) (lf 16309182611) (lf 3326211)) (node (lf 118209782145159) (lf 16443154581) (lf 14832803997) (lf 105563585773596)) (node (lf 10805829775) (lf 1548349) (lf 1933482) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 7046897705) (lf 1908937) (lf 16712114409)) (node (lf 1812127763) (lf 62125695688721) (lf 1761367) (lf 3293509)) (node (lf 10268876937) (lf 66524279136309) (lf 576514084926357584) (lf 117658348077086)) (node (lf 53330676293663) (lf 103916399599773) (lf 7449927727) (lf 126456722931776))) (node (node (lf 765696608578928779) (lf 11745468587) (lf 1622158) (lf 139104664527037)) (node (lf 86321931657363) (lf 132503030800529) (lf 15101255833) (lf 100065222246416)) (node (lf 10671579275) (lf 106115288703129) (lf 860261) (lf 1335363)) (node (lf 123708011454623) (lf 1581215) (lf 4501537042520553046098) (lf 131955757547606))) (node (node (lf 87420906365067) (lf 15906250925) (lf 132505178579089) (lf 909407)) (node (lf 84023517438318590189256710) (lf 6863008549520194945170) (lf 1117015867118911640) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 32439015923739) (lf 66527500754985) (lf 117659421818926)) (node (lf 1368227) (lf 12953559217) (lf 112434676557187076642734132) (lf 133057014022256)))) (node (node (node (lf 4764917767) (lf 100616656707719) (lf 14430036103) (lf 7986896999)) (node (lf 114908697059465) (lf 11879702671) (lf 7852433491) (lf 3244315)) (node (lf 1253401) (lf 30239992635415) (lf 139103322218709) (lf 126454307012636)) (node (lf 10671546511) (lf 68723839311931) (lf 16980517101) (lf 117660227125306))) (node (node (lf 110512261243017) (lf 15637749927) (lf 14832771277) (lf 136905574121656)) (node (lf 10134659219) (lf 62126769446953) (lf 531476438915268630) (lf 3162467)) (node (lf 1269787) (lf 66524279136297) (lf 576514084926259232) (lf 131951999451166)) (node (lf 35736342732817) (lf 139101174472885) (lf 62129856716849) (lf 138551351017536))) (node (node (lf 112711552835723) (lf 12550791339) (lf 62128917192721) (lf 139104597278908)) (node (lf 954862087519248530) (lf 8855234388183685070992) (lf 16711950549) (lf 117657408552976)) (node (lf 6862900449933387776138) (lf 136902151184553) (lf 4353927054535982596166) (lf 15033720928)) (node (lf 106113677893777) (lf 1499311) (lf 134706483716307) (lf 15033213024))) (node (node (lf 96216999387271) (lf 8707709976289488486540) (lf 132506252353681) (lf 8658067553)) (node (lf 87421443301511) (lf 1482805) (lf 14765670554) (lf 117657945423896)) (node (lf 1302559) (lf 549472143847866410) (lf 136904835915977) (lf 133052584837166)) (node (lf 10773348927599370633250) (lf 869298094524989600) (lf 139104664576213) (lf 138554706460786))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 1679561) (lf 136905641074869)) (node (lf 11745222795) (lf 61026184060943) (lf 133605092925651) (lf 8657969249)) (node (lf 118209782161559) (lf 12416622771) (lf 53332555702301) (lf 136349643374616)) (node (lf 144132232251097102) (lf 12685107371) (lf 1117024664621465800) (lf 12214362166))) (node (node (lf 11208351879) (lf 127005875298439) (lf 5436416009) (lf 7986667575)) (node (lf 6493974569610265067656) (lf 35737416622125) (lf 16443416787) (lf 3162411)) (node (lf 101715094462613) (lf 531455546046595094) (lf 139103053717661) (lf 10603487262)) (node (lf 35736342749213) (lf 35738221912093) (lf 15906480301) (lf 133053390143546))) (node (node (lf 2885902347) (lf 15637749897) (lf 15906480269) (lf 68727732084829)) (node (lf 12013723795) (lf 106114751783057) (lf 118211661586583) (lf 3187075)) (node (lf 87421711769747) (lf 101717107974297) (lf 123709823778976) (lf 12214255651)) (node (lf 53330676293657) (lf 139100905906333) (lf 132506990739664) (lf 16107044931))) (node (node (lf 918828891648401546) (lf 4094009387) (lf 16174948553) (lf 1056879)) (node (lf 47830836387863) (lf 92487031319405306755432466) (lf 16711950489) (lf 133050571571216)) (node (lf 103914386186389) (lf 1531963) (lf 127008828350631) (lf 16241680498)) (node (lf 123708011454617) (lf 35738222010417) (lf 134156727763122) (lf 138553498501216)))) (node (node (node (lf 1335443) (lf 30239724216359) (lf 1630279) (lf 1117027414004367540)) (node (lf 6420178585566483398790) (lf 495422350444281870) (lf 16309215443) (lf 3187075)) (node (lf 100615985488007) (lf 16443187381) (lf 16980386013) (lf 95667980976156)) (node (lf 423355409148067854) (lf 12550824107) (lf 15906660523) (lf 126456051843126))) (node (node (lf 13356032135) (lf 1384489) (lf 13490512009) (lf 4722911483303528562744)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 1745045) (lf 3309875)) (node (lf 10268893321) (lf 828762948696850582) (lf 6510338079) (lf 102265185058846)) (node (lf 53328528793625) (lf 139101174472891) (lf 1135039063399170220) (lf 117660629778496))) (node (node (lf 10403045515) (lf 32438747488267) (lf 13960265870) (lf 4722929499901061201980)) (node (lf 14161436819) (lf 132503030833297) (lf 14430150809) (lf 9663963152)) (node (lf 10537361547) (lf 101717107875993) (lf 16309346531) (lf 12885426211)) (node (lf 88521357598865) (lf 1581243) (lf 1085497268139327664) (lf 123159664394326))) (node (node (lf 25840603766799) (lf 15906218155) (lf 16174948497) (lf 1007711)) (node (lf 30238650327047) (lf 133602810945683) (lf 1117015867253227672) (lf 86871619387416)) (node (lf 121508719730829) (lf 33539064422427) (lf 127008761233574) (lf 102266258800686)) (node (lf 352291) (lf 576496490458251296) (lf 66528306159669) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 56628003266567) (lf 13490512007) (lf 8121147495)) (node (lf 97316511015053) (lf 97318524510351) (lf 1089988771796639890) (lf 3350935)) (node (lf 6715326495144419672198) (lf 9002857885867424759956) (lf 16980353229) (lf 10469531676)) (node (lf 87421577519247) (lf 35738222026805) (lf 15839543466) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 11879653543) (lf 1646729) (lf 136905641238713)) (node (lf 5570224147) (lf 35737416605713) (lf 531476438915366982) (lf 3342661)) (node (lf 12416393365) (lf 35737953558569) (lf 436900847076114464) (lf 123155906297886)) (node (lf 18143888220177) (lf 139100906021037) (lf 1974385) (lf 131954281152576))) (node (node (lf 1155085) (lf 102815948431499) (lf 1712209) (lf 139104127525053)) (node (lf 99516339658901) (lf 132504104607889) (lf 16711868617) (lf 102264245534736)) (node (lf 12550660251) (lf 136902151184565) (lf 958565) (lf 14362001443)) (node (lf 88521223381137) (lf 1532087) (lf 4501537042520553046066) (lf 133055269191766))) (node (node (lf 96216999387275) (lf 12684992653) (lf 132506252353737) (lf 576527830432464990)) (node (lf 87421443301523) (lf 8929061901273753084066) (lf 14832787611) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 67623924949035) (lf 136905372803303) (lf 123156980039726)) (node (lf 1400995) (lf 12953559201) (lf 139104933028083) (lf 136355548954736)))) (node (node (node (lf 9597689991) (lf 127005875314855) (lf 15503777927) (lf 7986896983)) (node (lf 97317584773263) (lf 11745452175) (lf 7852499029) (lf 3178789)) (node (lf 31338296188951) (lf 65424633258023) (lf 123709890928797) (lf 131951865233436)) (node (lf 720663361889681550) (lf 68723570860085) (lf 16175177933) (lf 123157785346106))) (node (node (lf 900812294115631238) (lf 12416589993) (lf 15906513101) (lf 8389615731)) (node (lf 10403094675) (lf 62126769446929) (lf 4353854987594686316566) (lf 3309923)) (node (lf 32437673631771) (lf 66524279136281) (lf 576514084792041504) (lf 133051511095326)) (node (lf 53328528777233) (lf 106115557073053) (lf 132507057856721) (lf 14362001475))) (node (node (lf 95118293082253) (lf 11745452171) (lf 15101206733) (lf 139104060407996)) (node (lf 1237015) (lf 1466419) (lf 15101239449) (lf 123154966773776)) (node (lf 1286173) (lf 136902151184537) (lf 4353927054535982596134) (lf 15436374118)) (node (lf 123705863938193) (lf 1499295) (lf 134706483716275) (lf 126458870415456))) (node (node (lf 9731956871) (lf 1433647) (lf 8855446076609772716176) (lf 8658067521)) (node (lf 100615985504407) (lf 3825639475) (lf 1802394) (lf 123155503644696)) (node (lf 18144022454287) (lf 549472143847866394) (lf 136904835915945) (lf 136351119769646)) (node (lf 1384611) (lf 581699) (lf 139104664576181) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200636f82b50eed 0x200e15a82bf0ee1 0x200c36982b30db1 0xffc201855c9007) (w 0x201e218840c900b 0x1142404c45708a1 0x1572405c4550852 0x16cc3bc480d8c2e)) (q (w 0x16d43bd480f8fda 0xa3a407c80f0b62 0xac41f8481180de 0x205610a85629027) (w 0x114240bc051011d 0x206e041881988c6 0x15a240ec43109e9 0x1364206481f8a9e))) (q (q (w 0x15cc30b862c9043 0x20961a283f09047 0x209e0da852f0a79 0x20a63f6845d0dc5) (w 0xc8a415c5b10ced 0x8f42c6482d8676 0x118c234840c905f 0x20ce20784b69063)) (q (w 0x14f241ac2150519 0x17742c8483788ae 0x20ee15983f09073 0x14f241ec40f08a5) (w 0x1f4a41fc45d038a 0x1f62420c6170c32 0x210e42087f10c46 0x211630c86270f29)))) (q (q (q (w 0x21143ec861b0f11 0x185c30d878e908f 0x1e5431287f09093 0x6c436f48499092) (w 0xbcc008484b836a 0x11b4229484d83f2 0x1ab636386ac909f 0x184a428c39d07d5)) (q (w 0xacc1464853861e 0x215e2b9863290ab 0x63242cc4610819 0x21760d7885b81ca) (w 0x196a42fc30705e9 0xfb2430c26d04de 0x19f40da8863873a 0x219e2ce85c690cb))) (q (q (w 0x179a111c2230ad5 0xeb43d548698bee 0xee43cc486b8f7a 0x1caa435c86b0786) (w 0x42436c3d507a6 0xd3c09d486f8eb2 0x5340a78010869f 0x21ce33f87e690e3)) (q (w 0x21d60a8874d10e1 0x4243bc76b0021 0x1d7400848798ea2 0x1d363a6801090f7) (w 0x113243ec4650819 0x143443e487f8836 0x148422f854690fb 0x220627284df081a))))) (q (q (q (q (w 0x220e290851d0819 0x2082442c51709fd 0x143c27f4821899e 0x2226042887a910f) (w 0x14b43ac80850021 0x2343bb488b9112 0x1ec429687ae911b 0x14b40468774911f)) (q (w 0x117c206488d911a 0x1cc429887ae9123 0x54c0aa80109127 0x225e28784f8912b) (w 0x1034307843f0cb1 0x226e062811a9133 0x1f623a4c7490021 0x22763d787890676))) (q (q (w 0x103244fc6270f2d 0xcec3f248a18a2e 0x193a451c78b0f62 0x1d6410548a58c7e) (w 0x1dae3b5820a8eb3 0x229e39a86190e81 0x1a5e0fe86970d49 0x1a96298852d0e6d)) (q (w 0x1e72454c4c708a9 0x21e2455c79f0a5a 0x186c3dd48ad810a 0x186c3f248af8f0a) (w 0x187c3dc48b18f16 0x17dc2f248b38f5e 0x22de2a78592916b 0x1d0a45cc1530021)))) (q (q (q (w 0x19e43dd48bb8cf2 0x1a143a048bd8cfe 0x11ac3fc48bf8e62 0x1a0434487ba9183) (w 0x1f542bb87d29187 0x19f433c87e4918b 0x1cdc3418740918f 0x1a0434387e49193)) (q (w 0x23362d485ca9197 0x233e3d886830f75 0x233c34586850fc9 0x1e2c3418794919f) (w 0x1c2433d870291a3 0x12cc0b680dc91a7 0xe6c392416d8622 0xe6c3d344b3873a))) (q (q (w 0x1d1400848d58e42 0x1f3c297873491af 0x14bc39446a58d4a 0x14640b9475d8eba) (w 0x1f7c34187f091b3 0x8ae0fa822a91b7 0x237611b823d0b99 0x172c2e484330b15)) (q (w 0x188c30e87d691bf 0x1cec09f871c91c3 0x1a0c3fb48e38f46 0x1732465c8cb0fc2) (w 0x1652472c431086a 0x16ba473c26d04f2 0x107c22948e9887e 0x23b61d483ec91d7)))))) (q (q (q (q (q (w 0xd96102820906c9 0xdfa477c6691025 0x91446f48f185ca 0x814104836291e7) (w 0x23de11f82d891eb 0x175a47cc1c911dd 0x107422a48fb85ca 0x444085801091fb)) (q (w 0x2406363868c91ff 0x240e0fe80030d3e 0x1b5a482c5710c5d 0x1d02483c72f0102) (w 0x26c09d49098bda 0xfe21b803e9217 0xa484c9090e85 0x108a346c68f0d1a))) (q (q (w 0xcfc318468f8852 0x243e0168452921b 0x1762488c5eb0c99 0xb941be49138bda) (w 0x245e0a9887a922b 0xc9a48cc33f064d 0x1a3c228491b8672 0x92c1c0468f88aa)) (q (w 0x247e44e83ec923b 0xfba490c4a50a55 0xe541f64923854a 0x249e15283f0924b) (w 0x24a619c833b0e0d 0x24ae3b6833b0ee1 0x544438808b04c5 0x119c206487180a2)))) (q (q (q (w 0x24be1728382925b 0x1bf2498c2150525 0x1542499c88f0672 0x14c2cc455183f6) (w 0x24de2cd864c926b 0xa4249cc0510b31 0xcec1f8493b842a 0x24fe2ce8592927b)) (q (w 0x19a44a0c39b07d9 0x251617283229287 0x1cc24a3c59d0cb1 0xb942ed49498676) (w 0x253615a828e9297 0x13e4450c5131141 0x25462488500929f 0x1d74008495382b2))) (q (q (w 0x255607283248ebb 0x1caa4abc2e50649 0x19624acc7770a5e 0x176a4adc65f0626) (w 0xb44053495d8902 0x25862bc85c692bf 0xfba29fc45d0a7d 0x12c432f4963872a)) (q (w 0x21f6285887c92cb 0x259e044808d11ad 0x19724b4c5710c65 0xac4372496b8c06) (w 0x9fc159896d8ef6 0x25b6401896c92df 0x13fc066815510f1 0x1194226497189f2))))) (q (q (q (q (w 0x25ce285850d081a 0x10324bac08908a9 0x142c28689778856 0x25ee19f87ba92f3) (w 0x132420984cb0819 0x25fe251840c92fb 0x11524c0c48f0a01 0x119444849838836)) (q (w 0x2246027845088cb 0x13e24c2c50d0819 0x25f64be89878a1a 0x18ba4c4c3a30e29) (w 0x132c232498b8ae6 0x263e255840c931b 0x11324c8c43d0862 0x22445649938826))) (q (q (w 0x2656268840c915b 0x171c2e582430b15 0x2666256840c932f 0xf224cac4cb1329) (w 0x1074264499b84e2 0x267e0e68546933b 0x10324d0c46b0b95 0x17b42ea49a389c6)) (q (w 0x1cc424888ac934b 0x119422649a78a5e 0x22b24d4c4c9090a 0x113422a84650916) (w 0x26a444984f91357 0x1cc445684549353 0x1ec4264852f0922 0x10324d4c9a9111e)))) (q (q (q (w 0x10f42648431094a 0x26524d6c44d1352 0x25cc44749af8a1a 0x25f24b9c9a9135a) (w 0x225443c8893019a 0x1d442288029009e 0x142c4c2497d92e6 0x13fc4bc8972930b)) (q (w 0x128c27c497992fa 0x26444bc846512fb 0x264427f497992f2 0x11444d385009353) (w 0x1cc420e88951352 0x25cc3d887510a5e 0x22a24b9c979111e 0x1cc43a888ff010a))) (q (q (w 0x14044b987b10a5e 0x14bc39888ff02aa 0x26bc4b987510f62 0x130c4b948a989f2) (w 0xb44d548a99152 0x223c449897109f2 0x114247fc9731152 0x11944b980c9115a)) (q (w 0x224c44788ff0a16 0x65c48749719152 0x25c42804979912a 0x23fc285846512f2) (w 0x224c44789730ea2 0x11ac22647519152 0x1bc63788010911f 0x1aca449c5eb0c61))))))) (q (q (q (q (q (q (w 0x1ace20280031202 0x22a617082e31205 0x10320ffc1ff0021 0xad414848ff88ee) (w 0x25c62f5864e9203 0x19624b9c4310a8d 0x8541944979895a 0x26ae10a8700934f)) (q (w 0x1ef201dc03b0819 0x14f24d6c67d0d16 0x21422a49b188ba 0x26d625885e29367) (w 0xfb24dbc39b07dd 0x143c32e49b98cc6 0x26f621584c89377 0x1db44dfc06f0da9))) (q (q (w 0x190c24787f49383 0x271633781889387 0x271e4c0813d0311 0x622486c61b1219) (w 0x15424e4c53101ce 0xe741bf45678ace 0x7a423985469397 0x273e30a8676939b)) (q (w 0x274621984290ad9 0x19624e9c54f0bc5 0x19fc47649d584f2 0x275e34283ec91db) (w 0x17224ecc6890ced 0x10bc02049db85a6 0x15dc2e649dd8046 0x27864e0818c93bf)))) (q (q (q (w 0x278e27284df0819 0x23fa4f2c4dd1345 0x4fc0c448ff88e2 0x1b240d286ec93cf) (w 0x2ac00f804093d3 0x106c264401f815e 0x27b630b867693d7 0x16424f7c80f0ef2)) (q (w 0x20422949f18b46 0x12f607884bc93e7 0x6224fac1af1391 0x15ec2b549f781e2) (w 0x27ee281853893f3 0x1c3a4fec2370455 0x142429c49ff8352 0x1c3c39581a91403))) (q (q (w 0x1ade35b84049407 0x4ea502c6410ced 0x27fc0c44a078066 0x27e2504c13d02a2) (w 0x27e610585af0442 0x2032411c8230ef5 0x21b43b8480d8ae6 0x283622b853a9417)) (q (w 0x2132507c1e71101 0x203c33b484d84c2 0x208e41187789423 0x284e22880290899) (w 0x115250ac4570a69 0x267420e8a17804a 0x286e502876e9433 0x284a50ec4ab09f1))))) (q (q (q (q (w 0x19ec33b4a1f88d6 0x1b4c040872a9443 0x113450984229447 0x289e22184f8944b) (w 0xdf2514ca1d081a 0x6d43954a2b873a 0x123c21f8a24945b 0x28be5148489081a)) (q (w 0x1132518c9c90e55 0xe441314a338982 0x169c2cc84ff00a6 0x1d14244840d0886) (w 0x28a6517854f1452 0x15ba517c41f0add 0x114a417c569105e 0x28d620f856f004e))) (q (q (w 0x196251bc1c70a79 0x8141154a398bee 0x18e41eb832f04c6 0x28ee178810d0bce) (w 0x28f60d981c91415 0x1db44e380e50de5 0x256451d81a909b6 0x165444a80110e56)) (q (w 0x14cc3a28a191122 0x13e428c843d0e1e 0x22562068a290a02 0x225644a84d30eed) (w 0x14e251dc0e50311 0x220c51c4a3f8352 0x19ec34387810eee 0x290e51e86d29483)))) (q (q (q (w 0x55c39580f11411 0x140433b86410ede 0x1dd4311880f0a5a 0x2892504c76d0ef2) (w 0x261c3bb4a4588ca 0x22542068a09148f 0x2826514877b1482 0x1e04524c8a11471)) (q (w 0x286a504ca291412 0x188c407852d07ae 0x1dec52088950eea 0x1de650487791452) (w 0x28262fd82e90bcd 0x1de62068779148d 0x28e450dc43d1449 0x225420687790f02))) (q (q (w 0x82430947799452 0x56406582630bce 0x165428080530022 0x191451487451432) (w 0x101635a8404912b 0x184a35ac7791129 0x1de62f185e90616 0x103435a8a1b09f1)) (q (w 0x185c340862c8d6b 0x286e2f588958ae6 0x1ad635a894f0f01 0x282e0d781c71415) (w 0x136c520c6f30a72 0x6d40e48a22948f 0x98c13585ca9447 0x13e41c88053087a)))))) (q (q (q (q (q (w 0x1ad42ca87450a02 0xc9235aca29081a 0x56c280474581e2 0x1ad650e86b49497) (w 0x1962508c6171421 0x92c1be4a1d8a26 0x17f428e8658949b 0x2946281853a949f)) (q (w 0x151a529c2df06f9 0x142c27c4a558956 0x29660d4818894af 0x98a52dc8830cb1) (w 0x164252ec38b04da 0x28a435a8a5f8a9e 0x29862bb85c68d6b 0xbe2531c33907e1))) (q (q (w 0x7d411442f983f2 0x8b60fa822c8453 0xbea131c1f704c5 0x7e417b42fb83f2) (w 0xbd60fc82f485ef 0x25b242fc1f910bd 0x2144b3496d87ca 0x29760fc8a5c92cf)) (q (w 0x17ca128c1ef04a1 0x1a2c41345f38aae 0x94e0f78252904f 0xb9a2fac5570be9) (w 0xffc20842e783e2 0x152e0f9854a8823 0x21722a6c1f30a99 0x2234352485d8a5e)))) (q (q (q (w 0x222e44586a4911b 0x20fa486c6831219 0x1da445c483f8d0e 0x26c634389b09173) (w 0x14e2438c1f710e1 0x19044e54a658d16 0x299e29781889397 0x12f2534c6870a69)) (q (w 0x1a0c42b44bd8c4e 0x27e600489f890af 0xa29fc6870a7d 0x1a5400146938d26) (w 0xe34880028d2b 0x7f2348c69f03f9 0x1a8c0fe469f8d42 0x1a8636386bc83fb))) (q (q (w 0x1a9a34cc6c70d31 0x1b1400146a38d8e 0x1a7e362869e8007 0x1a4a34dc6bb0d35) (w 0x1aec20246938d76 0x1a563588694880b 0x420fac1f50021 0x7ec00842038406)) (q (w 0x7de0fb801083f7 0x420fcc1f90021 0x1d5400842018402 0x1ac639480108d4f) (w 0x4235dc75f0021 0x1d8c00846bd8ece 0x1b1e38680108d8b 0x42386c7690021))))) (q (q (q (q (w 0x2410540118da2 0x36006820a8013 0x152a007c00f0415 0x100c2a6420b8806) (w 0x82e2a9820a8a97 0x21422a5c5530a95 0x186c416454d8cfe 0x1ca629889f68da3)) (q (w 0x12f23aac5b310a9 0x185c42b44bd8a62 0x1d8e4bf86b48ebf 0x102c35a848f1489) (w 0x28a452f47638ec6 0x240fc47638ec6 0xd144a04767801a 0x20b622185ca8ed3))) (q (q (w 0xfba428c5a9132d 0x1a4c3574855873a 0x215e09e84fe8d5f 0x17a24bfc4a51369) (w 0x1caa4dac5e5094e 0xd141f649f78316 0x29b60c984fc94d7 0x11cc537c1df0a8d)) (q (w 0x249c2e54a718a46 0x3c00488d694e7 0x37c0cf4a75801a 0x29e630d867694ef) (w 0x272253dc06b0315 0x248c2e64a7d835a 0x3c40c64a7f8aee 0x2a0e24784f89503)))) (q (q (q (w 0x197c2bd827105b1 0x2a162d485c70b96 0x1c3c1ce81510edd 0x1caa543c8ed07da) (w 0x6e40d6870f0296 0x2a1e1a28a871513 0x13f2545c06b08a1 0x29d2546c13d0902)) (q (w 0x12ea547c35706ba 0x9bc2d74a9181ce 0x164454ac5991527 0x2a66035883c952f) (w 0x235a54dc40f08a9 0x62254ec8911426 0x19da54fc0e70346 0x2a241f64aa18c86))) (q (q (w 0x2a1c3c089bb072a 0x6ac4e44a87868a 0x2a241ea872a9513 0x1dc42a3846d0da6) (w 0x2a8e27e813d150e 0x2a1c3b881d51461 0x13f409e8aa30342 0x137c25687750de6)) (q (w 0x263c20684cb0946 0xe744eb4a318efe 0x2a8e073818c950f 0x2a963ba861f0ced) (w 0x1032553c6030cb1 0x1ca2518ca3109ba 0xc4c32f4aa9827a 0x2ab6189860e9557)))))))) (q (q (q (q (q (q (q (w 0x5ec0bb80bf01b5 0x1964556865e955f 0x2ac60e08a64955b 0x2ace29385290819) (w 0x25e255ac5490bb5 0x2ade55689798956 0x15a255cc5ed0c95 0x175a55dc4190af2)) (q (w 0x10a42e34abd8a92 0x10cc2e44abf885a 0xb5c2e64ac18b96 0x2b162a787789587) (w 0x179220cc4190ad9 0x2b261748ac78bfe 0x1ad2565c14b09fd 0x167c2c84acd8912))) (q (q (w 0x2b4616b83fc959f 0x98a569c1b507d9 0x20dc5394ad584da 0x1dc4495872b036a) (w 0x16741e783d707b6 0x190c3b7863f0f02 0x2b5e0ad84fe9257 0x28a413784070b5d)) (q (w 0x28a62a78a5f0b32 0x3f40a5807b033d 0x2b6e49a84fe95b3 0x2b762b7842d0ad5) (w 0x1caa1c4c3890cbd 0x55c5014a3f947e 0x4fc52c4a0382a2 0x2b7e21a886694b3)))) (q (q (q (w 0x3540684ae18862 0x13fc066849695c7 0x102c286898715cb 0x2ba647f854695cf) (w 0x16642c882590b5d 0x2bae2658ae88b5f 0x2bb621f840b1559 0x1032577c5a91559)) (q (w 0xcc41f64af189c2 0x1454274840c95e7 0x14542064af58a32 0x110c5494af78a32) (w 0x29fa549c5910b32 0x1aa41284a0d941a 0xbc1144a7f8d3e 0x2bee2d4865895f3))) (q (q (w 0x2be62b58af90ad1 0x171a57ec13d0315 0x103257fc59f08ea 0x13342064b018b02) (w 0x14c1314b0389ae 0x16442cc85a7160b 0x2c262be8568960f 0x201a578c4e915e1)) (q (w 0xe445824807887a 0x2c362cf85c69617 0x13e2587c13f0701 0x239c32f4ae595ca) (w 0x168c20648e78b4a 0x13a42708b118cbe 0x239c58585989627 0x2c560a684fc9617))))) (q (q (q (q (w 0x18f258bc3c30cbd 0x13fa58cc6050692 0x168c1c44b0b9616 0xf1c32f4389910a) (w 0xb6258ec5a51637 0x102c5184b1f84d6 0x23fc4334b218812 0x2c960e38a649647)) (q (w 0x17a2586c8ff1619 0x145c51c4b27892a 0x123c5138b029653 0x2cb621e840c9657) (w 0x2ca65818b2b1651 0x196a595c05f014d 0x16a451c4b2f8b56 0x12244508b31881a))) (q (q (w 0x152c35086909667 0x1544567880e966b 0x2cde5818a1510fe 0x2b92552ca471549) (w 0x2a5c5498b398816 0x13e42518ae49677 0x27fa59fc991167b 0x167c2064b418a32)) (q (w 0x10345a08ae49687 0x1bcc3b884e110da 0x10ac29c8a0b1446 0x2cdc59f844d08a2) (w 0x1ddc3be863f154a 0x10ac5124aa58f02 0x264432c4b37889a 0x13844508ae4967f)))) (q (q (q (w 0x1ddc5238a4109d2 0x9bc1314a47954a 0x1fc03c88d6954b 0x2d162d2865a9683) (w 0x129e25884a709f1 0x2b9427c848b1681 0x2a9c2064b4788a2 0x2bdc27f4aa79142)) (q (w 0x29064108a409693 0x2ab2419c8330899 0x1142556c40d0b46 0x2d362cc8b4b80a2) (w 0x17b44118a1510fd 0x2ab25a7c77f0efa 0x10c44c884f90946 0x104c4508b0a96a3))) (q (q (w 0x2d4443f844d0aa2 0x25f25a7cb4f0f02 0x10542264b518956 0x21b457b89fe96a7) (w 0x288c3698771168e 0x114420a8539147a 0x208c4ffca15089a 0x1dda411c77d0bda)) (q (w 0x20451f4b4793fe 0x115c22e84510da6 0x2c2c28d8a690e1e 0x208c3c08b470aa2) (w 0x1dfc3bb877b169e 0x208440e4823948e 0x28fe43f846116a2 0x16743c0863f1571)))))) (q (q (q (q (q (w 0x28fc2a885910b36 0x208c3be8a470efe 0x167455c8780947f 0x27fc2a885910b36) (w 0x1ddc4118a3f1256 0x208e3be8a470efe 0x13fc495c0cd1539 0x17b445249ff89f2)) (q (w 0xf041de8a74914b 0x15d4108855e947f 0x14d42dc864a8423 0x28fc32e45758bda) (w 0xf7c51687708b73 0x1204419464b87a2 0x13a43ba86b50c4e 0x115c379876d09b6))) (q (q (w 0x14e429a8a0b0c96 0x192e41187770efe 0x2d02419ca291045 0x140422886d3092a) (w 0x14d4501845708ba 0x1dec4f786410ede 0x208c3bb87811066 0x10d4417476f8c96)) (q (w 0x207c219844c9067 0x146c58a49ef882a 0x125439581a90e1e 0x1b4c2288b410102) (w 0x14e429a845708ba 0x208c3b7877b0eee 0x1dbe216844c8e57 0x280e24a81590a01)))) (q (q (q (w 0x1dda505c46110fd 0x28cc35a4a298a72 0x24b6230892c8d6b 0x28924c9c4671325) (w 0x12242f14a2d880e 0x29a64bc840c948f 0x1ad254ec59d15c2 0x1ddc5208823080e)) (q (w 0x13aa35ac777142a 0x13aa520c4070816 0x2b0c5214ab9959a 0x10d42298a230ee2) (w 0x1ddc5148ab90856 0x192c314872b1046 0x192e3bb8a150d6a 0x179a35ac57b13b5))) (q (q (w 0x1674560472b8bd6 0x140c41b89fe9047 0x115250ac7770c96 0x2d442064a23883e) (w 0x290e23084671453 0x2a0a55cc5031595 0x125458a4ac38a06 0x89c20f856c959b)) (q (w 0x2d1e11b856c9617 0x2d3e06680c513d5 0x2bba419c8330ad1 0x10545844aef8816) (w 0x1ac0cd89f69613 0x8a24fbc4fd027a 0x10fc2064b55846e 0x221449584f896af))))) (q (q (q (q (w 0x2d4e5a9840c9257 0x192e325850313fd 0x27fe23184691451 0x1ddc50a8a3d0da6) (w 0x11bc228464b8c96 0x28560a3819e8da7 0x5c251ec5110a8d 0x13044fb4b598776)) (q (w 0x151c22684510342 0x2c8423289950a1a 0x10ac22649f78c96 0x192a518ca3116b7) (w 0x119451885d115ce 0x27de4fb864b1642 0x2d6a518c4150aa1 0x1df43b18b2108ca))) (q (q (w 0x2ab2325c64b13ee 0x140c29b49f79106 0x160c31a85b88a6f 0x28fc302865c8b73) (w 0x17342d582d314ea 0x196a556c5b90b8e 0x18d42068a3f0886 0x28fe25584350b06)) (q (w 0x2a3c590c4ad0c79 0x196a5aec5ab081a 0x181431e4b5f8c0a 0xb341698a8f14ea) (w 0x2d8626e88fe951f 0x151c5b1c4e31105 0x2d9e31a865896cb 0x19725b4c2e512a9)))) (q (q (q (w 0x17fc32d4b6b8bfe 0x103422185c696db 0x2dc65308b3696df 0x2d9c2e34b738886) (w 0x1d8c5734b678b52 0x1ddc27189e509a6 0x2a3c4724b758cfa 0x1dec55688a1147e)) (q (w 0x1e0434586870ee2 0x143c3b18ae4947f 0x1ddc27184d309ba 0x192c5ba8781147e) (w 0x28fe22f89e48ec7 0x11842dc8b5d154d 0x19f43b8877b0f02 0x28fc3bb868b0d0e))) (q (q (w 0x192c3b184311322 0x1d8e4be840c8b73 0x24ae287846b1256 0x151c49583fb11c9) (w 0x1dc43bd850f08d6 0x1a1434087770f02 0x16e43bf86830cf2 0x12b430845b98c96)) (q (w 0x1792325c63d0c23 0x15242af47718a9e 0x1e0609b817a8ef7 0x24ae21a82430b19) (w 0x7d2417c54f105d 0x13f2547c02b0192 0x27ec27f4aad93f6 0x211c20d884896bb))))))) (q (q (q (q (q (q (w 0x2dde0a3874896eb 0x14025bcc24b051d 0x26c43c84b7b892a 0x2dfe2848a6496fb) (w 0x16625c0c3450f29 0x5245bb4b838a9e 0x2e16296853c96ef 0xfba5c3c6410f05)) (q (w 0xe941f64b898566 0xab434843a58682 0x147c2064b8b854e 0x11d44664b8d8a46) (w 0x2e3e30e8aa0919b 0x2e46007800d0e91 0x1a5a5c9c51d0cbd 0xa642b64b958686))) (q (q (w 0x9c14d8b54972f 0x10ac218844c8537 0x2e460048b9096ab 0x1cb25ccc4ad148d) (w 0xac442a4b9b87c2 0x2e7e2a78b98973b 0x1e4404585b30ed9 0x13c06684610e92)) (q (w 0x13e427f8455081a 0x11344c88b5516a2 0x2e8e04384549743 0x172a5d2c3090cb9) (w 0x11842cf8595052a 0x16c42da87910eda 0x15942e34ba78f1e 0x2ea656784610b3e)))) (q (q (q (w 0x16545d5c29f08a1 0x106c2a78b38975b 0x2eac2cc4baf8886 0x16cc3b68bad175e) (w 0x2e845d38ba90f22 0x10fc52f8ae49753 0x2e9c20d8ba91322 0x2d545148ba10816)) (q (w 0x159e2e885669743 0x13e25d3cacf1525 0x2eb627f8ba9819a 0x27925d7c3c50cb9) (w 0x209a5d8c4dd161a 0x1024279482788ae 0x11b42a344ef89de 0x2ece53889e289e7))) (q (q (w 0x2a4055824113b9 0xefc1dd8b9093bb 0x5dc05f817a976b 0x91c21c801e817f) (w 0x9d432f401f815e 0x1e43a4443984e2 0x153c54a4bb780fe 0x10d42064a9594be)) (q (w 0xbb42fd85e49773 0x2ef613885ca9777 0x5cc0ba827700cd 0x3144488748977f) (w 0xd541ad8b909783 0x2f1620a840c9787 0x165439e824b1299 0x25642068461087e))))) (q (q (q (q (w 0x22c24284310d9a 0x13c3ae8a1900fe 0x21fc20d845500d6 0x14bc3528675169e) (w 0x16442188b56929b 0x6fc3854b4f889a 0x2f260478450978f 0x11425e5c99109f1)) (q (w 0x1fc2274bcd80f2 0x24742ca4bcf883a 0x2f4e45084fc97a3 0x2d325eac4670899) (w 0x104c3ae840d087e 0x2f5e2c886a5083a 0x10fc47489930819 0x16641378bd7089a))) (q (q (w 0x123c24285510b22 0x11325ecc6a50922 0x2f425edc4f91322 0x12ac1d1840d144e) (w 0x22443ae81590e5e 0x104c57b870b1796 0x2864280813d17b6 0x19bc3a18bd909f2)) (q (w 0x253a513c5590d4a 0x2d3a5e8cbdb0826 0x123c242855117ae 0x2d3e3528bd10922) (w 0x2f461f783950cb5 0x2d3a5ebc5710abd 0x2f6a513ca270ab2 0x25344d44bdd8836)))) (q (q (q (w 0x1cec39b86a510fe 0x2f74352494d944e 0x179c1d189709353 0x1d740ac80cb0f3e) (w 0x10f457b88910e36 0x253c27c87e70a06 0x14bc33786690a02 0x2f6c209841d129a)) (q (w 0x2f6c2098a290d4a 0x2e9c27c49718d4a 0x26a44b88551129e 0x2f6c2098b51081a) (w 0x2de42ca49718d4a 0x10fc4ac88011353 0x1d74206808b00fe 0x1134035804f0862))) (q (q (w 0x2534297867508aa 0x1a9426084850922 0x21623aec4ff12e2 0x1d743f0844d1326) (w 0x12144a6852f0982 0x2f623aec6a512e2 0x1a944b8887f169e 0x2164242880690b3)) (q (w 0x1a9635289710eba 0x19a43aec33907d9 0x7e242cc39b100f 0x1294596494d818e) (w 0xbd24acc50109fe 0x25c62f485e30616 0x1d7248dc91b0ea1 0x123c2f4475d8736)))))) (q (q (q (q (q (w 0x178c18585e8944f 0x99c4814b2d891e 0x2cb417a85e8969f 0xafc42a4b79891e) (w 0x2f661f086a4974f 0x15a42b7823d0451 0x2f760a4819e97b7 0x26da5efc1b910b1)) (q (w 0x128c4ce4be1837a 0x1f8423786de97c7 0xc9a5f2c2b30562 0x2245114be78ce6) (w 0x5540a9887b17d3 0x245a5f5c6a512b2 0x27445f5491782aa 0x1ddc10682150fbe))) (q (q (w 0xf7c3524beb97b2 0x2fb45f5878a97db 0x110c245840c97d7 0x165427f8501082a) (w 0xac4147824b089a 0x20404486df1112 0x1f7c352867500d6 0x1ddc5f6878b042a)) (q (w 0x2fac2288beb17b2 0x245c04488ea9113 0x8543ef8beb1112 0x1e2c5ec87770d4a) (w 0x284c48b488997da 0x19a41f74beb8d4a 0x6f44ff86de97df 0xe6c5f58be517de)))) (q (q (q (w 0x55c0a5879f0e36 0x27fe5ec87770d4a 0xce437f84e912b1 0x2fb43c583e51146) (w 0x1ac53b4beb93fe 0x2f945f58291064e 0x1ddc35286730cea 0x22245f6878b17b2)) (q (w 0x146c27f488993fe 0xe6c3f3871b14ef 0x27fc33483eb0a9a 0x2bc428c84fe97cb) (w 0x20436f8be10e36 0x228c19c86ff08a2 0xf94352866917ca 0x22244ff8bed0f16))) (q (q (w 0x2f96040845093ff 0x22244ff82b10dbe 0x1e7c5ec87770d4a 0x2bda3bbc6a507b6) (w 0x2a942c8488989b2 0xf543d849ff8b32 0x15b23bbc6a50eee 0x42c3784aa5886a)) (q (w 0x106c2b74beb8dfa 0x259c477801097db 0x1a940448081010a 0x259e26d870c91df) (w 0x1ddc0e488ef0676 0x22444580810022 0x1d42445c6a5010a 0x1d244458bef87aa))))) (q (q (q (q (w 0xf7c3528089010a 0x1a9404480850de2 0x2fc644e83f09117 0x2fce3a882b10cd2) (w 0x19a6158866910a9 0x19a43ed888515e1 0x1132334c75117e6 0x2fd62038bf392b2)) (q (w 0x22ac0e486690df9 0x1d444a8888d0dba 0x54c1ef83d507b6 0x2043bb852d1116) (w 0x24cc47c46698d4a 0x223436e87890ea2 0x54c1ef895107aa 0x1a9404087770a5a))) (q (q (w 0x23ba445c669023a 0xf543a487510672 0x1a94044808507be 0x19a44458011038a) (w 0x1a9404280810112 0x259c37846698eee 0x250a445c3390676 0x1d34363888b0382)) (q (w 0xf7c3bb88fd0e92 0x67c0aa814b07b6 0x1a9433483d50ea2 0x22362c4863c9117) (w 0x2894103831508c2 0x4ec2708af101ba 0x115420f8023082e 0xf54198889d1266)))) (q (q (q (w 0x67c0aa886f0296 0xf7c3bb852d0f12 0x1c640e089430d4a 0x52c3a8888b1156) (w 0x1a940cf83d507b6 0x8e33487770a5a 0x1a941ed88591155 0x1a945f787770376)) (q (w 0x1a941ea893281bb 0x2f9a445c7770a5a 0x1dd44e887d3042a 0x5d41ca880691df) (w 0x2bdc20684fd0952 0x2fd43a881c711de 0x1c640a583d508a6 0xb437e888b01ba))) (q (q (w 0x19a435280fd0056 0x1ddc2968bd901be 0x1144214895881bb 0x222e0aa84a988aa) (w 0x21bc08780dd0f11 0x1ddc29686a51116 0x246a06ec0230cd2 0x1d2410a867307aa)) (q (w 0x7d40fd856f0d76 0x2bdc36346739116 0x1d3427e81c710b2 0xf541ed81990ea2) (w 0x37c3398413098e 0x1d24296810117d6 0x235c088888b0226 0x8c06e81111116))))))))) (q (q (q (q (q (q (q (q (w 0x19a43bb8bd90d4a 0xe7428d87da8047 0x71c42c88070e32 0x22ac3c486fd09fa) (w 0x42c07b80c90ea2 0xf7c0cf83d507b6 0x1a94334802302a6 0x2f6a011c7770a5a)) (q (w 0x1a8c34840dd8836 0x14b61598a628227 0x240a334c43d08fd 0x15b2339c4030aa6) (w 0x54c4a847518836 0x9c014856e8eef 0x21660a58a76900f 0xa32445c9b70e31))) (q (q (w 0x2c1c27f48ab841a 0x125a46bca971526 0x8543ef48ef894a 0x64c0ca84a891f3) (w 0x2f4a011c6a50046 0x15aa0c9c40d0912 0x8e459041958aee 0x151a352c56b15f2)) (q (w 0x278c232891b8a46 0x3a448c493389be 0x250e20a8aa49233 0x2d924b3c2b107dd) (w 0x23945a149b7947e 0x151a552c5cb14c7 0x108a583c023147e 0x10ac2114b43885a)))) (q (q (q (w 0x2f9e19d854c97b3 0x16625f7c5810b8d 0x17dc2f2838f871e 0x217c5dc863c97eb) (w 0x178c0678bf51773 0xbd25fac5f70bca 0x196c18485970716 0x2e645fa438b8b46)) (q (w 0x17942f180cf0716 0xe3c5dc438b8bee 0x2e642f285e3019e 0x165e33d8a04871f) (w 0x2d340678a1303ed 0xe3c2c88599087e 0x1e2a1c7c5e50bc6 0x1a241f748f991f2))) (q (q (w 0x2fd61d48b889773 0x6cc36c4bf78cf6 0x1c7a5fcc7b10e62 0x2fee3d2873d027e) (w 0x1fe25fec5a10b25 0x2a4c27f4bff8d12 0x19045154c0180a6 0x3400486bc9457)) (q (w 0x34004874c9807 0x343584c05801e 0x21e2603c00f0012 0x3026004800d001e) (w 0x15ba605c41f0061 0x153c2b54c0d8a9e 0x18344b2860e981f 0x18e03180ae8c1b))))) (q (q (q (q (w 0x17322c5c4350b15 0x16742e4496591fe 0x151c220817a9823 0x17b43734c138a46) (w 0x17dc32d4c158dd6 0x2b42208068982f 0x15cc2af4c19814e 0x11cc23c840c9837)) (q (w 0x11e60a784fe88e7 0x307603c807f0d61 0x307e16782d5180d 0x14f2610c5df0aa1) (w 0xff2337c66f0cc6 0x1032611c239046e 0x2aac4a34c25936a 0x228432f4aab8b3a))) (q (q (w 0x30a62bb85c8984f 0x30ae30283b30cb5 0x2c92616c68b0ced 0x1cc2617c5330046) (w 0xd741b086ef164a 0x2d8c39b80230a06 0x18f432985c686c3 0xd862c1899106c2)) (q (w 0x196a5b1c68b07d9 0x18d44a34c318b3a 0x1cda619c5811142 0x140c2d489e5185e) (w 0xd6437783570e62 0x26442e386050c7a 0x30d41b08c06986b 0x25e449643619866)))) (q (q (q (w 0x28da61ac8670b86 0xd7431e4a378d16 0x180c51b8731186f 0x103437780230e6e) (w 0x17242d48af113ca 0x219c2188457186a 0x18f251bcc33180e 0x28dc302865d061a)) (q (w 0x10321b0cc3306c2 0x54427e4a3788f6 0x91421a858c9867 0x2c4ff463b8c76) (w 0x301c10f821b05ea 0x178c2f485fb109a 0x30043584c358a9e 0x2d343584c01819e))) (q (q (w 0x166461a8b4d892a 0x297c2d3843f0a9e 0x179261acb9f081a 0x15aa600c5e31802) (w 0x168c6008635186a 0x2e7c2068acf14be 0x166420a841f0a9e 0x15fc2b54c018a9e)) (q (w 0x168c5a68778986b 0x153c2058a5f087e 0x30e65cf840c969b 0x107c20a8c01169a) (w 0x30061ee8262969b 0x30ee2f282e9071d 0x167c61ec5790819 0x16342038a94987f)))))) (q (q (q (q (q (w 0x17ec620c5ff187e 0x301c17485e5136a 0x97c12d8a5f17b6 0x153c2b7823d000a) (w 0x1ac212dcb4d103e 0x179413180cf044a 0x310e2fd8bbb0bc6 0xbb4358822504c5)) (q (w 0x178e2f185e5019e 0x310c2f186011881 0x15bc11e826f180e 0x96c5a6881f0a9e) (w 0x96e2a7859914be 0x11422f1c3dd0455 0x31062368b4d8106 0x310e39786410e85))) (q (q (w 0x231c3f386830ffd 0x26b443987b0918f 0xefc1dd8c0690e7 0x12c2238066935b) (w 0x31160ba817b0cbe 0x301a623c40713c5 0x301a624c2d3059a 0x1cfa625c35d06ae)) (q (w 0x313e39d8c4d84b6 0x298a628c6170c2a 0x28ea531c63d095a 0xf7c3974a3b8346) (w 0x72439b4c5387ae 0x2082425c84b0d9a 0x16cc5024c5580c2 0x2ebe2ff8bae98af)))) (q (q (q (w 0x19dc32187930a36 0x1e0c2d98c570f2e 0x211401188d1079e 0x2e443c489e315e2) (w 0xb4462a87910eda 0x18402f82d7058e 0x2a4012889a908b 0x226e27584370276)) (q (w 0x2f3c5e0890b08a1 0x304c4f1490b9322 0x2644255890b1136 0xff4422817102f6) (w 0x21140bd8af507aa 0x2bdc0bd489b87fa 0xb440308b9101ae 0x242e1fa83fb0596))) (q (q (w 0x6cc29b8afd02e9 0x2bd62238b708a6f 0x1e4457a8b7302f5 0x2bc426d853708ba) (w 0x14de273878b0046 0x2bd616982cd1721 0x6cc29b80d716fa 0xfec48589c10daa)) (q (w 0xf5439683f507a6 0x1e2c0118af109d2 0x168c32f453789ce 0x6a409f818a95fb) (w 0x14dc3888a8b16e3 0x1cb427380230f16 0x14de1e7878307aa 0x1cb409f81a30315))))) (q (q (q (q (w 0x1bd41e7878307aa 0x62a5bec5371516 0x1e2c0d78af710ae 0x2a2c5be87111236) (w 0xf5439683fb080e 0x1e225bec5370dea 0x1e2c0d78b031546 0x14dc37a8b7d13ca)) (q (w 0x14de54583d50e5a 0x1e225bec06b08a9 0x2f06011853109a6 0x1b5407381ab13c1) (w 0x139c4f289cd0dea 0xf543968bc107a6 0x6cc0c549e19322 0x5dc485813d0daa))) (q (q (w 0x11042768b710e22 0x1cb41fa83fb0816 0x26441e7878307aa 0x632485c78b0862) (w 0x2bc437a80e7035e 0x1e244f0878b1216 0xf543968bc10a6e 0x299c09f87109217)) (q (w 0x12bc07381af02f6 0x118c578840d0dea 0x1e2c48589c10146 0xfd41fd878913c2) (w 0x26441e7878307a6 0x1cb45e085370862 0x19f429e490b87aa 0x1e2c0d7865f0f2e)))) (q (q (q (w 0x2c0c26986f5087e 0x115c4c8890b09b6 0x1cb41fa8bc10a6e 0x5dc388453787aa) (w 0x62c09e813f1217 0x1b5416e81b304e6 0x117452849e19382 0x1c4457b817496e3)) (q (w 0x2f060c5813d027e 0xb2c36a8b7113c1 0x278657a87911722 0x278416889b10da9) (w 0x242a4f0caf50f22 0x15c09e813f0a06 0x15e049818b0a76 0x24e16582d11721))) (q (q (w 0x2bd43c8868113c1 0x278628884fe9217 0x62c09e813f0e22 0xfd41fd890b0f16) (w 0x14dc3ca83cf0f06 0xf4c1ea872d1382 0x10fc2ca490b8126 0x2dc629189e295eb)) (q (w 0x151c62bc4df08c9 0x1bd4499871098b3 0x6cc0d581a50f16 0xf5439683fb1216) (w 0x151a485c0930daa 0x1e244d7898d931a 0x1bd262dc0230a62 0x278c09f8789153e))))))) (q (q (q (q (q (q (w 0x14442868711132a 0x1cb462d83cf0f06 0xb7254fc3fb07aa 0xdfa62ec8ff08e6) (w 0x19041d18c5f827e 0x318e2f5831698c3 0xdfc32780d305be 0x58632083a302c2)) (q (w 0xf543968c5b0a71 0x23443c5850307f6 0x226a632c537153e 0x1b5437a871101ae) (w 0x31940d981af0352 0xfd41fc8a9f0f16 0xf543968c5b1216 0x284c5e4489b87f6))) (q (q (w 0x2a7e44883d507a6 0x1adc5e4c0710d29 0x116c07080e30316 0x14e429e81890876) (w 0x13d2070c499035e 0x1e42071c4af01ae 0xb5c37a84f501c2 0x5ec09e8a9f108a)) (q (w 0x1d1c3c380e302ea 0xf4c3b683f50f1a 0xf543968c5b1216 0x226c2a388d10f16) (w 0x582070c53707f6 0xc5432e87970a12 0x316c48583f507f2 0x1e0c09f853711a2)))) (q (q (q (w 0xf5439681a9079e 0xfec44d85470f16 0x38c5458bc081c7 0xfd407087110352) (w 0x1cb462d83cf0f06 0x226c2a3878b07aa 0x10ac22940e187f6 0x4fc070818b00d6)) (q (w 0x316c2a3878b0352 0x226c1fd83d50e5a 0x1e220b0c3cf0f06 0x104e229841313ea) (w 0x19c04b88450dea 0x5d40bd813d0096 0x8241fa81610e22 0xf543968c5b1216))) (q (q (w 0xfec44d85470f16 0x104a0b0c0e1080e 0x1bd40d780e114f6 0x242c071871101ae) (w 0x151c3c5816118b6 0xf5439683fb1136 0x1032070c89b10ae 0x23a421f865d0c12)) (q (w 0x137c62e40e38412 0x6cc0d5878b0dea 0x242c104820707a6 0xfec1ea872d18b6) (w 0x234402b416181c2 0xb740b0846b0f16 0xf4c1fa82a50daa 0x81c29b83cf0f06))))) (q (q (q (q (w 0x1cb462d890b0412 0x38422b83fb07aa 0x2dd4417879280af 0x190433b86151092) (w 0x23442d9865f0f2e 0x11a4236879101c6 0x1db41fa805705ae 0x1e541e7878307a6)) (q (w 0x1cb462d890b0a6e 0x38444d83fb07aa 0x21244c1884680af 0x197c3cb86410cee) (w 0x1e4407188d10b66 0x270416b846908da 0x226c070805700d6 0x1e0c29b8c5b1216))) (q (q (w 0xf3c1fa876d0e5a 0x15e1fd83d307aa 0x309c32e843f1331 0xfba070c4311322) (w 0x1d22071c39b0382 0x151a0b0c0f701fa 0xf4402b441383a6 0x12660418b4080af)) (q (w 0x2fe21a5c34b1785 0x20460e44af9096 0x58607f81608a6f 0x2152417c5fd1439) (w 0x3c3b348458cfe 0x212e2338bee8ecf 0x84244dc6791149 0x19e41d242118c36)))) (q (q (q (w 0x22962988a80874b 0x2e9a339c1f30ce5 0x7045bf490b8d12 0x273e33c89ce9333) (w 0x193a4fac5311521 0x1a0c5354a1d8cfe 0x29ee2988aa294d7 0x15d2540c6830a79)) (q (w 0x1a1453945758cea 0x2a7e33f8b9c9523 0x273a296c6890a59 0x18644fa49cf8c7e) (w 0x2156345885493eb 0xe22535c1c714d5 0x1a2441d43898a2e 0x15d633385749547))) (q (q (w 0x1c92506c68b1419 0x17925a0c7e70352 0x5725bac9b50c26 0x20325bfc005000e) (w 0x140c27e480d8b62 0x2e9e1d1889a973b 0x1c525e0c6c10a95 0x2b742c64bc38376)) (q (w 0x140c44d4bef8ad6 0x3076189863c97f3 0x316e04580870d61 0x24006800f0e19) (w 0x3196002868e98bb 0x319e3eb85ed0fb5 0x13f2634c0c5022d 0x18345974c6b9322)))))) (q (q (q (q (q (w 0x148c4ca460d8b56 0x3400781fa98db 0x3c0fa4c6f8012 0x31ce2f6879498e3) (w 0x10ce2c484330edd 0x288a2a2c545166d 0x54427f476f8116 0x31de02786b098eb)) (q (w 0x31e6264842b131d 0x31ee26984e70231 0x2e7263bc02518ed 0x226c3a04b9d8902) (w 0x31fe2d8873a98fb 0x192a640c63f1899 0x175a641c35d0afe 0xd5c6374c858c7e))) (q (q (w 0x31ba61bc63d186e 0x25da643c34906a2 0x2602352c5770d4a 0x14345a94c8980a6) (w 0x1032645c9910a16 0x14342858c8d96b6 0x323e011887d0046 0x2fae25a811117d5)) (q (w 0x426084810f0de1 0x7da087c9d50cb9 0x17224eac00f0012 0x1732648c63d0caa) (w 0xb4c2c18c9381c2 0x10342d48c26992b 0x16a44c74c978c06 0x160464b865b0cba)))) (q (q (q (w 0x170431e4c939926 0x2be264bcc930cb6 0x7dc49f4c998aee 0x31bc007800d0012) (w 0x325464b86051937 0x29d2649cc93059a 0xf0464d4a7587a6 0xa4264acc93077a)) (q (w 0x17dc31e4c9780de 0x23c632188f0993b 0x324264fc4750819 0x324c64a82d30b06) (w 0x324e1fc85c89923 0x301431282151289 0x1aec45a8c03079e 0xd345c8833103f2))) (q (q (w 0x32441ab835d18de 0x32441ae83570012 0x32441ab835d001a 0x32441ae8357001e) (w 0x31bc1a6827f1932 0x29d4648835706ba 0xd36648835d06ae 0x32442e48637165d)) (q (w 0x16741a683c1059a 0x18de31287ee869b 0x29d607880e50df9 0x324617286210649) (w 0x21ea64ac6830a75 0x3286006800f0012 0x5ec0ba804b00cd 0x328e31089448097))))) (q (q (q (q (w 0x29d437a80e70f11 0x6ac0d786de994b 0x32a60068010994f 0x3400780090d75) (w 0x32b634186769957 0x1732601c00f1805 0x1145a74caf88de 0x28ea658c291051a)) (q (w 0x152c2af4cb3827e 0xfb265bc6c1196b 0xca265cc339035a 0x32f605a8cbb85c6) (w 0xdf41bf804704a1 0x21cc30288ce84a3 0x2be45678c3c997f 0x3306037818c987b))) (q (q (w 0x24b42e3859f1919 0x219a646c6070aee 0x1132661c60b125a 0x10345678cc58aca) (w 0x24b4661859d12c2 0xf4461e4cc78c16 0x81c6468cc70a9e 0x146c32e4c3d87a6)) (q (w 0x332e3ed87191993 0x333631086270fad 0x1eda667c0230ced 0xb6a401c96f1006) (w 0x1a143fb42db847e 0x2c17a496f8d12 0x1cea52eca5d19a3 0x13c2669c701035a)))) (q (q (q (w 0x9d40554cd5895a 0x1a2c528427b84f6 0x335e345896294a3 0x1b7423587cf0392) (w 0x25dc4474cd988de 0x336e037873492ef 0x2cd266ecc670c5d 0x94a59ac6430732)) (q (w 0x337e1468291008a 0x28ba670c24d0519 0xe5c5ca4225844a 0xacc1f7883b0732) (w 0xcf419a8696945f 0x338e02c8170972b 0x23ea672cadd0819 0x1f6c32087d718ce))) (q (q (w 0x11745a686dc99cf 0x1e40fd4ce988ae 0x117436e845100fe 0x2eb40fd4ceb88ae) (w 0x33342a787d299db 0x1ac2294cef8c4a 0x33ce03f88ea99e3 0x1c62128c6a904a1)) (q (w 0x1aa62818509159a 0x21ba128c69f04a1 0x92c455469f9426 0x33d611b8af89157) (w 0x33de045808710dd 0x193a315c62b07d9 0x1a32315c62b0cd6 0xe043488cf98286)))))))) (q (q (q (q (q (q (q (w 0x28ac15c82bd05c6 0x1d5c3e887bf108a 0xae60da839d0c82 0x165a67dc2a51089) (w 0x15dc31e4cfd8b62 0x237c67e87d499ff 0x172a67ec7d3040e 0x18f421a8589106e)) (q (w 0x19fc29781b519fa 0x291241bc2070f5e 0x1eba67ec80b0912 0x24543eb4d019456) (w 0xcc414a8836922b 0x153c2c787af10ca 0x163e3c485e519de 0x1f5441bcce90a79))) (q (q (w 0xcc444e863d0b06 0x19fc2c7875910ca 0x1ebc0da852f04aa 0x1f6444e89d68b1f) (w 0x1ebc0da839d19d3 0x153c10d8c349a07 0xe7433f83ec986b 0x4c15c87d49a0b)) (q (w 0xa7c228868f125a 0x30d412588650666 0x340c2fd85f90eb2 0x9543d787890b1e) (w 0xe743208789122a 0x1bf2009c24b0f5e 0x1c6215cc7891972 0x163e09e813f13c2)))) (q (q (q (w 0xe74432c6410702 0x340e12587350f5e 0x1f3a683c4ad0c25 0x4e39a80131a06) (w 0x2812681c13f0e31 0x4c3ce4d098cfe 0x13fc0a7869e8027 0x25da34fc5030d52)) (q (w 0x1aa62358a250812 0x153c2cd89110bc9 0xe7433f8641116e 0x11ac51686a89a17) (w 0x1cd456987cf1a1b 0x342e685867f073a 0x33de24a8cf719f9 0x2b4c3e7862f0e56))) (q (q (w 0x16642a787d30ae6 0x1f6444e8d0b0faa 0x1cd43d7839d0cfe 0x33f62cf85948e57) (w 0x342e19c86fd15e2 0x2b4c3e78cf70bcd 0x33de33f839d0e6a 0x2b4c3e78cfd13c9)) (q (w 0x342c39a839d0cfe 0x17e42718a449a17 0x19fc56987cf19ee 0x20da67bc735073a) (w 0x139c01187cf036a 0x190466748378cfe 0x1bf2687c67f199f 0x1f5467b8339106e))))) (q (q (q (q (w 0xe3a41bc7351a16 0x22dc2a7859b1222 0x19043c4872b106e 0x1cae3d7839d0cfe) (w 0xe3c2c985eb126d 0x1e24395884719de 0x1ebc1ce867f0c82 0x15244ae85008b27)) (q (w 0x19041bf813d0b32 0x1204280472b873a 0x20de1bf85d9027a 0x1eba488c4e70f9d) (w 0x1f5c1728ccd0e56 0x6141bf472b8f12 0x994128418592ae 0x1f3c51581b5108a))) (q (q (w 0xe7432087570fa2 0x164e2c9872a84a3 0x1c6249bc1b11215 0x6124aec6dd1766) (w 0x19fc320867705ca 0x333439a87af073a 0x164a0c2c7890fae 0x1f3a009c79d0026)) (q (w 0x6d40d881a712ba 0x13e22c9c1ad0dfa 0xcec682495d94a2 0x4e1f080129457) (w 0x28b2528c85d0df9 0x19041bf4cf788be 0x344662f87189a17 0xfba009c3d30025)))) (q (q (q (w 0xe7433f82a50b26 0x344e39a879d0f5e 0x2bda68ac20d0da1 0x16642f084f911ca) (w 0x178616f8d010496 0x1e72680c14d0a01 0x2eaa2f0c0130bc2 0x2a5452f8599087e)) (q (w 0x1f542d887d30a9e 0x344468986450bc2 0x1cd43d7839d0c82 0x17863ce801305be) (w 0x2a564e5813d13c1 0x19042f08a4d0e55 0x1ebc1ce801305be 0x3bc34645e18f3a))) (q (q (w 0x3bc036818c8e57 0xadc19986910d1a 0x19fc4228ad30576 0x272c0a08143073a) (w 0x75c01187cf0dba 0x1d5c3e887bf03b6 0x1e7400982df0f12 0x92c151406d8342)) (q (w 0xe7433f82b88547 0xadc0368d10856f 0xe7400982df0c82 0x1b63ce87350f5e) (w 0x1eba15dccfb0f39 0x2bc2526c5331a1e 0x15dc61485cd087e 0x242e485879c9757)))))) (q (q (q (q (q (w 0x5dc0b9831105e9 0x2bc457b8061159a 0x211c48586dd09d2 0x4f44e543118026) (w 0x242e00982df0f3a 0x242c1888bab0fa9 0x293442386250fa6 0x1e7403682bb0f12)) (q (w 0x190468887af0bc2 0x1ebc1ce801305be 0x3442036c79d0e6a 0x190403687cf152a) (w 0x1ebc1ce801305be 0x1ebc2c9879d0e6a 0x1ebc3ce82b70e6a 0x139c128406d8e6a))) (q (q (w 0xae444e83370666 0x1cd42f0806d030a 0x4c16f827f0f12 0x1e743d7839d0cfe) (w 0x211c33b401387c2 0x4e1e9801280db 0x6161e283c70eb1 0x9463e7868b1245)) (q (w 0x241215bc57b1821 0x1dc43e942bb8bd6 0x1a2448f43118ae6 0x168c4f145e18f5e) (w 0x86c2a78adc8ee3 0x168c206898b0fa6 0x248e342893c9217 0x19642e08c9d0fb2)))) (q (q (q (w 0x1f524c5c5ff054a 0x1a2c1f749cb9772 0xe6c54ac7cf149b 0x2eae56088a0959b) (w 0x16744a3843d0b95 0xfb444e85f715e2 0x17dc48687d89773 0x1f3c37e87890bd6)) (q (w 0x28ee5ef8a3a9a1f 0x16c45efcc110fa9 0x86e10d823d0fa6 0x62c1c0806b0545) (w 0x1f3a151c6750cda 0x278a33ac39516c6 0x76c2a38b63887e 0x1f6233ac6590cea))) (q (q (w 0x1ebc33a85f713ae 0x168c5784675872a 0x146c33a889d1472 0x1f5448587588ceb) (w 0x242e342859d163a 0x242a688c1db1101 0x17fc3ec8847113a 0x197c2f585f70bfa)) (q (w 0x19d428d87af0cba 0xfc233ac0130fb6 0x343c32e490b8d12 0x1f3c3458cb9072a) (w 0x1cd2687c7890dfa 0x2792689c3950572 0x1f643ea8a390b52 0x343c68986850d12))))) (q (q (q (q (w 0xa8422a4d138e6a 0x2cdc278842b1286 0x19742fb85fd08ca 0x1cd43ed8d0f1a26) (w 0x1ebc33a851b0026 0x1eba33ac0130fb6 0x2b363ce8719159a 0xf24186898b1395)) (q (w 0x1e7438c839b0f12 0x262e21c82a50f5e 0x262c32e85f719d1 0x1c641cd80130fb6) (w 0x262e3d7879d0cea 0x1ebc3e7868b1771 0x1b7440d8af09397 0x272c3ea85e1057e))) (q (q (w 0x1c643d7839b159a 0x17863ce80130fb6 0x1e7438c839b123d 0x1f6434286750f5e) (w 0x262c2f087af09ce 0x1a2c07145e18cea 0xfb4274889c9317 0xe6c3e7868b1142)) (q (w 0x1f6c2f0850f0f5e 0x1e7433a87190026 0x272e07085468bc3 0x1c6437e813f1475) (w 0x19d42f087af0e6a 0x1eba2f0c7890f3a 0x1eba51dc2a5152a 0x139c3ec4a9587de)))) (q (q (q (w 0x28ec54a8685159b 0x17d251dc2a50f5e 0x2c743ac449d893a 0x156c3e9856b0486) (w 0x62a2adc549041a 0x19cc0a18383008a 0x156c19480eb01de 0xb943218ccd0bae)) (q (w 0x19742f586050fae 0x1e241f8889d066e 0xe641ca82a50fb6 0x1f3c3458023072e) (w 0x1f3c34586770f5e 0x1f5c3218ccd0046 0x19da022c7af0f12 0x1f5c3218143999a))) (q (q (w 0x1f6c68880448ab7 0x344401140458e6a 0x1a1456687ce8beb 0x11451d46738d16) (w 0x86c42b82a2808b 0x17620c2c65d030a 0x17ac321837f151a 0x333400987db030a)) (q (w 0x1e743c487d705ca 0xfc42dd862e830b 0x199c3d787d9113a 0x86c2ce87d48437) (w 0x17ac32f8789199a 0xe5458983950cba 0x61600987db030a 0x1140c286730ab5))))))) (q (q (q (q (q (q (w 0x1f6c3c4879d0bea 0x178439a87af0026 0x1c641cd8c5e808b 0x190c39a87af008a) (w 0x1e242f087d705ca 0x17843eb40458f3a 0x6163c4879d05ca 0xce415c86650649)) (q (w 0x1bf43c48735194a 0xa8e65987188437 0xae63eb8ccd12ad 0x86c1cd86750e31) (w 0x1e740c280450f5e 0x1bf465283390572 0x1ebc3c4879d008a 0x244444e40458e6a))) (q (q (w 0xa941f783e90d16 0x14e43e741858f5e 0x86e28184e70046 0x227215cc50f0045) (w 0x86e3d783ed0436 0x220c28e858112c9 0x1a243e787d90faa 0x61410d868b0d0a)) (q (w 0x146c38c41858f5e 0x6163d781850736 0x61437e851b0545 0x1e243ce80450572) (w 0x164c39a80130fb6 0x4e1f087af0e6a 0x11ca022c4ad0cb9 0x19720c2c54709be)))) (q (q (q (w 0x38c38c421b8bee 0x202c334845081c7 0xae632187d68547 0x305a2adc3c10eb1) (w 0x190c3eb85bb8b4a 0x4e1e980128bc3 0x17d631285b50ced 0xdf2334c2b31089)) (q (w 0x19d61468673863e 0x24461ce867f15e5 0x1f544628a631851 0x13744b249578fa6) (w 0xf8a4b2c7d5118a 0x24e42544a3b8026 0x1f6a546c9ff02aa 0x2f9254ac79d1a0a))) (q (q (w 0x72436e8acd88de 0x1dd42d987d5152a 0x152c2b14a958f9e 0x1a8434c80f5003a) (w 0x251417082e31716 0x1a6610a8323064e 0x8c589cd090fb5 0x28ec423889d152a)) (q (w 0x2a563ce80130f5e 0x153c40f8acf0d49 0x142456587188d4b 0x2bfc5784acb8a06) (w 0x71c0e486fd0dba 0x1f4c4628acb141a 0x1dd42d985b50faa 0x32f41bf4acb873a))))) (q (q (q (q (w 0x18946844bb985c6 0x19043274be58fa6 0x1c6455c839d0cfe 0x255a55cc8450382) (w 0x2ae415282b30c72 0x1564677838f0bd6 0x2b2c5898ccd17ca 0x2ae63c487750fb6)) (q (w 0xe7433ac6410ce9 0x1f3c55c8a949597 0x1ebc009879d0046 0x2e645e24a959476) (w 0x2ae62a78acf17b6 0x11f4552ca551549 0xac43ea86dd03a6 0x1dd42a682a50566))) (q (q (w 0x1f6c3d78a3b152a 0x2c4e44e879d0026 0x172c47284430819 0xce427386fc91cb) (w 0x173a5e2c54d1733 0x139c2218445003e 0x74c23e854713ca 0xacc15887d50dba)) (q (w 0x2c4c5e28be5854a 0x1e243d78a3b152a 0x1e743ed80130eea 0x2c3e3208b0e952b) (w 0x2dd2589cca5064d 0x153c4da85e5187a 0xb7c17287d7136b 0x294c4da4bc5864a)))) (q (q (q (w 0x1f6c54a879d0c82 0x16d43e985b30faa 0x1e2448a80130eea 0x24563ed879d0c82) (w 0x2e0c529c9450fad 0x245412582890ce2 0x16d43e9879d0f12 0x1c62614c0130eea)) (q (w 0x339a587c1d9161e 0x2e54360820b1706 0x30a448a824b049a 0x1e743c487570fa2) (w 0x1dd42da87d30ce2 0x2f1248ac7d90026 0x76437e8ca5067e 0x16cc3ea86710f12))) (q (q (w 0x2f163ec85b50fa6 0xa2c1068add1871 0x16d43e9854f159e 0x98a145c5b30faa) (w 0x2ac2e5827b009a 0x1b745c182d708de 0x1f54145806b00de 0x2f142da87d30b66)) (q (w 0x1f6c48a83a30e32 0x4c3ba8a950e6a 0x82c673404d8f3a 0x1d5c3e886970d82) (w 0xe7c1d085b50ce2 0x83c19140ab8fb6 0x1f5c17280ab04f7 0x19c43c4879d009a)))))) (q (q (q (q (q (w 0x24543ec80130eea 0x297c2e08af8809b 0xb4c1058ce70a9e 0xcc45ca83fd0d82) (w 0x1e243ab87d1009a 0x1f4c2d987d50ce2 0xe841ca87d90b6a 0x24541d18719178a)) (q (w 0x1dd454a87350fb6 0x240a026c79d0026 0x251407580ef067a 0xda45c187d70652) (w 0x1341258289049e 0x1efc48a83a1073e 0x1e243ce87570fa2 0x1f4c33887350fb6))) (q (q (w 0x1f6400987750b6a 0x2ae1d18718809b 0x1e244da82df0645 0x16cc3ea8671152a) (w 0x4c3ba85b50fa6 0x2f140558b0e8513 0x29745c140ab8fb6 0x2ac4da83fd0612)) (q (w 0xa24198833f0dfa 0x1f5454a87890f3a 0x1dd42da87d30b66 0x2512144c7d90026) (w 0x1f5c145c2850ce2 0xff41ca8836922b 0xcc419f86fd0156 0x1f5c63382e5122a)))) (q (q (q (w 0xa9414182850512 0x19043c487d9009a 0x1f6c39a8a950f3a 0x13600987750ce2) (w 0xd7c67f8c8d0c21 0xb5c65740ab8d4a 0x1bc0558a508507 0x1f3c14186dd0eea)) (q (w 0x13446287890fa6 0x1dd42d985b50faa 0x13639a8a950026 0x1b2055c33d04f5) (w 0x1f6c3e7867d0c82 0x1b6026879d0046 0x9ee149831d031d 0x1f6c33e8a050f39))) (q (q (w 0x19043398292850b 0x231465742898fb6 0x22a41be46738faa 0xa9433982ab055e) (w 0x19043ab87d10f7e 0x1cc03786dd0cea 0x4c3ba828900e2 0xa14312879d0fb6)) (q (w 0x50467c42898f12 0x83c34883830283 0xa4c109831f863e 0x1dd43ab87d10f7e) (w 0xe7c1d087890c82 0x329445483208ceb 0x19cc198835f055e 0x1efc14682a507fa))))) (q (q (q (q (w 0xabe3c487570fa2 0x1d5c3e887bf063d 0x77415780730c82 0x1c4039806f0dba) (w 0xe841cf87190cea 0x189414483950746 0x4c3ba8789050a 0xa1654a879d0fb6)) (q (w 0x1f6c3e7867d199d 0x27bc20642898f3a 0xa246778598855f 0x8c3c482850496) (w 0x1cd4026806d0f9e 0x153c51a8ab8809b 0x148c4bb406d88d6 0x1c640f08a550a8e))) (q (q (w 0x1dd42d987d508d6 0xa2609f88f0850b 0x1cd43ed82850746 0x1f543e9806d0fae) (w 0x1dd43c485b30b6a 0x1cd4432804c80db 0x1192142c7db0f3a 0x14442a3831f96a2)) (q (w 0xa141d1871903c2 0x13454a87db0f3a 0xc86075872a850b 0x8543548c1b0fa9) (w 0x16643e98cf70a92 0x211c142824b1706 0x1b43ba87890fb2 0x1e740098a95009a)))) (q (q (q (w 0xa9410a8964850b 0x1e221d0c28f0526 0x29c44f2427b84f6 0x9ec03786dd0ceb) (w 0xe0c1c083a30e32 0x9ee39a858f0c82 0x2c1c395c50d13c9 0xad41d0483783d2)) (q (w 0x144458343a1851e 0x1bc1d0486583c2 0x1e2413d88370dba 0x83c454427b8e6a) (w 0xe86126824f0426 0x24560c784e71949 0x13414287350b1e 0x20644f249658f3a))) (q (q (w 0x26d6035806f0dba 0x85435489010fa9 0x2e0c36e87d319ee 0x92c4da8965106e) (w 0x1dd43c4828504f6 0x13403687350fb6 0x1b63ce8013152a 0x1f6c320858f0705)) (w 0x1f5c3c482e50e6a 0x4f7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,963872587053916246),(15,70427603630808318149271692),(17,1835103),(29,954875282531164297),(31,92368641532038),(34,139102986608828),(37,544755279439118145865691332752),(38,76170591740939246939390038),(43,12953460790),(49,62871706577759590912499848),(54,76171292717214047902351446),(73,7121262966551994310710),(85,4464643520833666801705),(95,8117414157133615882380),(110,8523413693779313803398),(112,16980254908),(113,529885489643911107511501414448),(132,6752224486891466080280),(135,139104597278893),(137,11031603344631304355874),(160,117570471193471488694116358),(161,73147907869676442653278263),(176,716156463526002742),(182,121508719665298),(194,1013430873176088721),(201,1139544310079357082),(202,1121528813870399654),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,23757373539),(264,4464607518428148195369),(269,1139547611231649980),(273,1044962122311065775),(274,127008761045127),(276,819750800968704134),(277,1035923583082487942),(278,1035927981531652230),(296,67707741902067198878777376),(297,1342104577746755594),(301,133606166216734),(305,837765199746654346),(317,5111766451109208450416196637384746),(321,132506721984657),(324,4243021385370123362333),(325,34760712756848120325087279),(333,100067437764751),(337,1080987070703468686),(343,133606166659276),(347,1139543212379472041),(348,1089988765822926907),(349,9039954005207722934328),(365,8855301948225745174700),(371,11289920815357093109778),(378,837769598330101906),(379,1089973376620331187),(380,1089973376486105234),(381,1089973376620322962),(392,604188189310815333682533703766),(399,1843409),(400,117570471175457090184601610),(421,869296444452053046),(422,139104932995265),(423,55314591967526261657600136),(432,9335174030106943537182),(434,1116994424628682904),(452,16980222139),(453,1139547611231699126),(455,1121530463943147702),(464,2028404386284037923464322595741730),(466,563016478237302816),(514,14942313105852063088706),(520,1468220762355195910),(521,1013430876397363345),(524,1044962121573015718),(537,131957033582760),(540,139102986313901),(562,15101231313),(569,123709286916241),(572,14765236363),(588,80274080784430),(590,13724936103172250427444),(595,2007253),(596,1261710),(599,1008911880251637793),(601,1134992872366907451),(606,47833453879327),(631,136354475983000),(633,123709823385745),(662,4169256924873861890073),(667,80274080784414),(671,508960090381090833),(674,126458938441889),(677,23757471843),(678,562985691509096496),(680,16242229475),(685,76472454166387487000559702),(691,124807925784691),(698,309521886523473356839325540444),(709,136355080093864),(711,8301998650772515184667),(713,963817603619627039),(715,4612217505313207337019),(727,1135039062660972731),(732,11677712430),(733,1139547611231387821),(752,626472923406726665158726959163),(753,1035928530884812934),(761,13724936101522781667380),(762,4722915978655341928495),(774,76473708765689468830515373),(776,138554908754100),(789,316950433453568352311151394848),(795,1089997561647743031),(797,16108036281),(805,9298280542513306992820),(820,4612194960923368480800),(823,67626475323424),(825,75263528270187470340800598),(826,136904298438801),(838,14351864145614343323654),(839,126458199654534),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,88308131893364985625371397767021339051166326382116888),(845,3318039),(847,601703544298596864792478851158),(848,3187043),(849,3186987),(850,75264598474125558016295086),(851,80273610948675),(852,1085493969134731468),(854,3186995),(855,11326598117525976858630),(856,711649014735487006),(857,2028448957264014187361744988487686),(858,1085497268072095913),(859,15052993570294320398402),(861,1035908187906162790),(862,1089951383434608754),(866,1080944184179867760),(867,702641815480746012),(872,544971292731129894),(873,16174424206),(888,684627416971264024),(902,1116972981198831736),(916,391843406298734618),(917,16711950557),(930,4353823445353052389407),(932,819735405792378934),(934,837749804301860922),(936,127558852731046),(938,508942495175229478),(940,963869287847886934),(942,38688024570140332564652057),(943,544997684231807032),(945,14765621448),(947,98968060395688),(948,38690090632500384821911577),(949,1135006073687965820),(951,15503581319),(952,139104127557785),(955,14429708435),(956,9298276039463033012434),(957,8375353294700285845542),(960,66497856887830221931356300),(1024,8264925050529462878257),(1025,8855301942176215605295),(1026,531485236149411907),(1027,127008760782983),(1028,1163345),(1029,1646734),(1030,544997684231815238),(1031,131956831797359),(1032,4058499894839557218321),(1033,4722659247634904252433),(1034,35667370426252419142180911),(1035,6420237140058287759494),(1036,13758505102),(1037,13758750865),(1038,1117015867118985368),(1039,133606233923782),(1040,14430077081),(1041,139104395796656),(1042,4722911454161906434073),(1043,114905475194911),(1044,8855473062466563088465),(1045,4722915986902954598494),(1046,1085489020191482032),(1047,139104530301141),(1048,14228791441),(1049,1117024664487215302),(1050,4058747597217511890986),(1052,134706483790035),(1053,4722875425365424463904),(1054,13959807047),(1055,508960090515251217),(1056,126458199482487),(1057,136354878636151),(1058,562985691509030944),(1059,136353804632183),(1060,136354878374007),(1061,136905372827849),(1062,1094477525802115206),(1063,123708346867854),(1064,76473708761179823231574216),(1065,1135043461982617785),(1066,4612122903329330561056),(1067,1802267),(1068,16979845277),(1069,3468235601431167705102),(1070,436879402505281550),(1071,837771247731761298),(1072,139104596893867),(1073,4722929468561154310176),(1074,1121520015226675295),(1075,139104396050640),(1076,1139547611231568050),(1077,851266649557827642),(1078,12952387614),(1079,963850593868234838),(1080,774713154689261711),(1081,138553499058305),(1082,86322065752122),(1083,1134987379708313724),(1084,864771402066083904),(1085,1008886590141939808),(1086,15101305041),(1087,15503909072),(1088,139103321718937),(1089,139103322218696),(1090,16980222106),(1091,16980385946),(1092,121510464561305),(1093,529885489643861556370325504032),(1094,75264635363109004216041640),(1095,16175079622),(1096,13959913611),(1097,1103452285571088440),(1098,66528239034471),(1099,16980386002),(1100,626472622208433566263493066932),(1101,563016481593065532),(1102,9150548936445525671993),(1103,1135007169977966679),(1104,16980353224),(1105,9150593972441799458873),(1106,391843406298734606),(1107,1117010365936230430),(1108,16616688732438838669006218255830958086),(1109,770207352883642415),(1110,864778549428609088),(1111,1116998272918937664),(1112,1117015865104982112),(1113,1089988770453708864),(1114,1139547611231699122),(1115,133606502359210),(1116,9150301218122102784120),(1117,1134993976173994014),(1118,136352327803005),(1119,1116998271308406814),(1120,1135030815182258288),(1121,136352327802993),(1122,9187528005075795230806),(1123,138555109933185),(1124,1117015863494451230),(1125,136355549806721),(1126,1139543210634641553),(1127,136354475802753),(1128,1117015865105063990),(1129,1135039057694302232),(1130,8929061886975671803965),(1131,1135039062660825262),(1132,7563885732483294199948),(1133,1117019166458519654),(1134,132505111175335),(1135,9150670557827942449320),(1136,133055269232743),(1137,8486340030308973068315),(1138,1085489020459942064),(1139,16980345005),(1140,1135039063399211180),(1141,127007552815239),(1142,562985691307573277),(1143,1089992620221554834),(1144,517946946456313882),(1145,74962293209728157436289200),(1146,1116998273120780461),(1147,7084382987553988771984),(1148,8486511180284925698087),(1149,36876591452328370553446455),(1150,14429569159),(1151,132506252378321),(1153,2028404384168011861222355525255174),(1154,8596759265629327753272),(1155,837748149664858128),(1156,9298275992726473170974),(1157,508942495779258400),(1158,544999333096251417),(1159,114359343890567),(1160,833234654902837280),(1161,37783433413511580656222258),(1162,616562149537498870149837701134),(1163,1008893738108371040),(1164,4464643538426188316697),(1165,1013424279126278301),(1166,770182610516664346),(1167,5030567478077582940749641472770080),(1168,9298167940976341516444),(1169,544971292731113504),(1170,851250702679736352),(1171,797207507151290400),(1172,1116976274834137143),(1173,136355549880497),(1174,16174973137),(1175,4501523500381562552346),(1176,4058747597217444741134),(1177,123705796829337),(1178,15167873163),(1179,4612194960923368349713),(1180,15167774859),(1181,4058747597217511890958),(1182,4722911454162376327200),(1183,139104396001450),(1184,4722659249284775673885),(1185,15503794342),(1186,4353949547791953354790),(1187,139104597450972),(1188,7084261359569871495198),(1189,36876591447815424003498039),(1190,98416425255046),(1191,16980263112),(1192,14429667475),(1193,14429937811),(1194,4353683833214512390169),(1195,75263528306233309789995094),(1196,14027391130),(1197,139104060407989),(1198,7748069411804282363936),(1199,58336906516558436010918024),(1200,1085497268072218825),(1201,851250702679670816),(1203,4722659249833927507985),(1204,1049409090042642488),(1205,1139547609688088764),(1206,1080959577744744497),(1207,136355549028417),(1208,8966135548799832473746),(1209,123709823721632),(1210,13288857735),(1211,132506252378316),(1212,16980476117),(1213,9150449786876590481433),(1214,1802453),(1215,133605831188693),(1216,16309215386),(1217,15503909006),(1218,15101305032),(1219,15101214925),(1220,7084252354570109820987),(1221,436884901942657053),(1222,123709823836320),(1223,14832730312),(1224,1810641),(1225,16174997705),(1226,15101255884),(1227,9150670557827942711496),(1228,563003286044024861),(1229,7084401006900703273116),(1230,118211594076295),(1231,1013430876397363357),(1232,132506990682288),(1233,136904298889420),(1234,37783433413511580656353362),(1235,4353895502396998934550),(1236,1062909988420575246),(1237,8486186851289478258712),(1238,7121294485151041167390),(1239,15101305047),(1240,508960090515308561),(1241,13288857739),(1242,75263934269661437835337743),(1243,139104932864160),(1244,553978492321464352),(1245,139104597319868),(1246,118211594494102),(1247,6715263390866586460175),(1248,6715398548333900587023),(1249,8855405545307201470523),(1250,553960348433203222),(1251,8966085945421920985110),(1252,391830761847865369),(1253,1139534415548350624),(1254,1013430876196315281),(1255,563016481593213022),(1256,127007620407462),(1257,134156727935186),(1258,810742502403670154),(1259,544971293066723360),(1260,4501537040870950027329),(1261,1085497268139204777),(1262,62871485144761566481203340),(1263,1121528813870252208),(1264,15100780698),(1265,15101165721),(1266,16711950540),(1267,3468253615829677219862),(1268,5756068777307792465944),(1269,127008023134358),(1270,4722915988552020713566),(1272,16980394189),(1273,114362498146449),(1274,544983389170819097),(1275,9335169527060629192904),(1276,623993417178057513059625566343),(1277,995365892903387168),(1278,1035925232752582790),(1279,124257297612938),(1280,4722929486155688968221),(1281,16308986003),(1282,4722929497701635309627),(1283,55616491349509745386070151),(1284,1121529911972389045),(1285,132506655056077),(1286,5050916748227246663339448310661152),(1287,139103321989273),(1288,594280738511653838610682929246),(1289,1704071),(1290,5903674262249538740366),(1291,13288792199),(1292,14430126215),(1293,134698295500903),(1294,4612235521359776063548),(1295,16175079559),(1296,4612235522460697346142),(1297,15503310983),(1298,126458200195272),(1299,133605831139506),(1300,1671368),(1301,4612230989720387510304),(1302,126458200195277),(1303,67959377732548736767129122161207558176),(1304,133056142319815),(1305,14430134480),(1307,1085484072456257681),(1308,1139547611231781084),(1309,7896071256942939717718),(1310,123709018079389),(1311,16711950545),(1312,136354475983053),(1313,1974481),(1314,1035951623716372680),(1315,134156727894229),(1316,1139547611231781064),(1317,14094393483),(1318,436884902009765920),(1319,1139544312227045589),(1321,599227660899292379114782515238),(1322,123709354016928),(1323,15101239506),(1324,3579091721102299471894),(1325,1139544861982859464),(1327,16309387495),(1328,1121528814205984976),(1329,9187564046525251649712),(1330,436900847075991584),(1331,436866758121570326),(1332,139104060276936),(1333,544988885588344857),(1334,120960373235871),(1335,1013430876397346961),(1336,123708816728209),(1337,72846488431803294284185632),(1338,963853886832238615),(1339,16979828890),(1340,4722915988552020639799),(1341,391830761847857166),(1342,391848903789723673),(1343,247603725590029681966163705866),(1344,544988887534665760),(1345,16309256407),(1346,5132046386646391757549858316468368),(1347,4612230989720387518496),(1348,391830211756498961),(1349,1703951),(1350,124257297612959),(1351,116009685147786),(1352,72846488431799445993488416),(1353,138554573078749),(1354,9298122889035471306838),(1355,138554573078732),(1356,13959225359),(1357,1163335),(1358,16980517068),(1359,4611978784841914384401),(1360,4722897970854976274491),(1361,508942495779250208),(1362,1085491219214500000),(1363,1139547610761756872),(1364,698105774689484831),(1365,139104395952309),(1366,7748326135675881242656),(1367,544757697290793403921059741836),(1368,436900847075991581),(1369,139103053611165),(1370,8375371313497579864114),(1371,1139547061408858332),(1373,1085494518957662409),(1374,8375371313497647243314),(1375,132506990485703),(1376,132506990485680),(1377,16309215325),(1378,9298276039463368556754),(1379,1139544311555596466),(1380,1139544311555612853),(1381,2535595863433667105373334754680874),(1382,16174538897),(1383,16175087821),(1384,8892199941622528737425),(1385,4722803367771655045151),(1386,851282595832750218),(1387,14765482123),(1388,5903674262249740050567),(1389,15168405643),(1390,127008761258150),(1391,139104395854025),(1392,16980517065),(1393,63475173277808086433841299),(1394,133055672664276),(1395,133056008208589),(1396,1085491220020101280),(1397,1085491220020125856),(1398,9335169527060293624013),(1399,9335169527061703000269),(1400,16711778457),(1401,833236304170287136),(1402,14027432106),(1403,14832697501),(1404,8560329705972183711912),(1405,1139544862318362829),(1406,139102986543292),(1407,132506722082961),(1408,1121528814004502732),(1409,16711868620),(1410,837765199746654363),(1412,136904701657289),(1413,127558852468871),(1414,1085495068646342861),(1416,1139531666232508604),(1417,529893348547276877238024585247),(1418,120960373203091),(1419,1139540462862344349),(1420,1139547610493149365),(1421,1139540462862180509),(1422,139102986281117),(1423,7084346957107501006992),(1424,136904768659640),(1425,1139543212446982356),(1426,436900847075991577),(1427,133605830836371),(1428,139104933011671),(1429,53199119357155448965939336),(1430,133605831139509),(1431,1139544862318100653),(1432,76473745663681218024734920),(1433,9335174031211086110920),(1434,2494983999180324925144162401320994),(1435,15436792016),(1436,133055672664269),(1437,1135040163112304854),(1438,16242147542),(1439,139104597410001),(1440,9298167905236373741599),(1441,1049465171377447046),(1442,139104597016749),(1443,1044962120431968425),(1444,13423059098),(1445,13960044683),(1446,13960077457),(1447,16616688737389691836617105506075492358),(1448,213),(1449,127007821791436),(1450,201),(1451,130306356682952),(1452,58337349238422802915295372),(1453,1704137),(1454,693624717869563936),(1455,1139547610761625781),(1456,136905372737745),(1457,130307229098137),(1458,1139547610023592096),(1459,9335174030110165172429),(1460,35667554695511681882382361),(1461,1139544311153000629),(1462,1139544312226742453),(1463,8892375600151817486536),(1464,123709890470041),(1465,9187564037727950864589),(1466,9298276039463032750258),(1467,6715331001493094449206),(1468,8966135551548611543186),(1469,16308715667),(1470,1622031),(1471,837756402579759239),(1472,9150404751430072582169),(1473,16309346474),(1474,576514084456497184),(1475,837769594638655542),(1476,4722875425365692899360),(1477,117269494144196338226946082),(1478,123709890822301),(1479,4722884457306845331515),(1480,819754099772031030),(1481,1139540463198052540),(1482,123617129618052973334986786),(1483,1044962120431968431),(1484,75263934269661439043510327),(1485,100067302621214),(1486,10335526995),(1487,16309346517),(1488,12214722614),(1489,13288988811),(1490,1139544860908757171),(1491,4612231017210392829981),(1492,14765219987),(1493,1139543212715385008),(1494,1802387),(1495,1139544311152943261),(1496,136905372795105),(1497,123705595469969),(1498,7121294492848293650486),(1499,819735406262214710),(1500,36876591200096002209267731),(1501,1121529913046163637),(1502,1085497266528559277),(1503,544755278406032920444406988938),(1504,27381350499),(1505,7084252339176946802713),(1507,5829873742162616893457),(1508,1012654901145611788608533028870),(1509,1720529),(1510,13959831691),(1511,118211459817607),(1512,76473561164653150727438368),(1513,139102315413658),(1514,16174883014),(1515,8596714223584733315110),(1516,126458200121478),(1517,8523413684433464967302),(1518,5903674262249538699403),(1519,9335097454070139322454),(1520,4722659249284238778385),(1521,118211795402887),(1522,616562149537395282962643558447),(1523,4612230989720387510320),(1524,15503450247),(1525,7932816107608877383704),(1526,127008761372838),(1527,9150666051479267508390),(1528,5030567478077582940749641472671776),(1529,13423394970),(1530,38690238422629056153649181),(1531,4612194960922563051549),(1532,995364245246730300),(1533,8855274911783164182555),(1534,132506319167658),(1535,1135039056150757441),(1536,837770147548979338),(1537,1089970077414260850),(1538,837768498281513018),(1539,810742502202261534),(1540,864790096045736000),(1541,8523143442064859005063),(1542,133606166544550),(1543,133606233923750),(1544,139104396050608),(1545,8301958174457740894356),(1546,9298248963432396005392),(1547,1139547611231781052),(1548,435806883542358030672054009992),(1550,1121523863249158325),(1551,8892141388778314014750),(1552,134705611301043),(1553,869298093518282912),(1554,1094498967956816050),(1555,139104060244156),(1557,1139547610761617589),(1558,4501537039220810170433),(1559,53332488495129),(1560,139104597450940),(1561,120960373448861),(1562,1121529913381609641),(1563,9187577554575019221164),(1565,1121530463943147701),(1567,1085497817962438868),(1568,15100928145),(1569,1135009371282956318),(1570,626464157735231702525732356240),(1571,15101141145),(1572,8892199937224012447774),(1573,9187347845151808798750),(1574,127004197142558),(1575,86869069840414),(1576,86869539741726),(1577,12281397278),(1578,968360241816281229),(1579,15101206681),(1580,123709823385753),(1581,788216806007496734),(1582,1116991675178483832),(1584,562982392370028573),(1585,6936804533563976482933),(1586,126458199654539),(1587,9298249001915302977622),(1588,6715326496793754263686),(1589,14094573722),(1590,123709890945181),(1591,124806650757288),(1592,6641602578041531351174),(1593,9150404784419448447030),(1594,14765482141),(1595,5829869268257387700254),(1596,995413729243398294),(1597,9187491945495068295302),(1598,74959230550247482564509726),(1599,1035914783298019358),(1600,1040418383730794526),(1601,76171514204268461733347497),(1602,4612217506962810355762),(1603,1121521114201645228),(1604,133605092581515),(1605,15503991005),(1607,1810527),(1608,517946396499173398),(1609,1085497268139204793),(1610,4464548966684787605536),(1611,4058499894839288782865),(1612,75264524642109965081100456),(1613,1139543208956887208),(1614,1139547611231748280),(1615,1085484072456224913),(1616,1008905284121591904),(1617,517946396499173414),(1618,963870386016215063),(1619,1008885483583037465),(1620,54408008319304680359378960),(1621,1035926881885814886),(1622,4501550554418611232862),(1623,132506721845393),(1624,1226677109833320969141501487879933566155636742),(1625,3468253628474060939289),(1626,106994288980966915055607846),(1627,123314787545764408914141222),(1628,4722659249834464370713),(1629,4353697344012589121555),(1631,1103505066894467201),(1632,3468199572634148716561),(1633,9150688575525725470932),(1634,128108608643280),(1635,9150688575525725462740),(1636,139104597016733),(1637,9002974981652933689372),(1638,133055269232695),(1640,837769598330101899),(1641,8486213926217247629345),(1642,1117027412125221016),(1643,851233660249440288),(1644,72845676779601187205292080),(1645,7895918079570966880271),(1646,5111766447781489331753722070089784),(1647,90069032106221259437998118),(1648,4058549434985549766694),(1649,56825417187140972093513867),(1650,1040455772965273766),(1653,68614436127181427865993297),(1654,124809334833286),(1655,1022434771143934007),(1656,13960265743),(1657,127007552839815),(1658,70126220951324129169359015),(1659,126458938441933),(1661,797205857883873312),(1662,16174915754),(1663,1121530463808970936),(1664,14094147731),(1665,7895909072372517560347),(1666,562985691509096480),(1667,138555110105268),(1669,562982942729977882),(1670,132506588029142),(1674,752167662586880050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319c2cc85491909 0x1f5c1728ccd0fb6 0x1cd42c7837e850b 0x20dc1b78914906f) (w 0xb9439a87db0c82 0x1f644da87890fae 0x9ec3c4824b050a 0x23c241bc7750e6a)) (q (w 0x21942c787190746 0x92c14287d9106e 0x13403687d704f6 0x4c3c4879d0e6a) (w 0x842026ca950fb6 0xb8c45486951782 0x151c29189e480db 0x2a541ea804c8423))) (q (q (w 0x9ee3458ad2809b 0x1a2c535869907d5 0x64a142c5b50c4a 0x16740a58ac1110a) (w 0xacc0e087d50e32 0x1a2c1f583ed054a 0x227413d828485c7 0x1f3c3ab87d10fb2)) (q (w 0xe2a13dc7890f5e 0x18f42b8855f0a92 0x18942da82150bee 0x8c2fa42858f12) (w 0x17d63c487cf0d16 0x167460885811491 0x20de15282b30faa 0x13a457885a31491)))) (q (q (q (w 0x20dc1f583390dfa 0x9ec2fa86430fae 0x4c3ba87890f3a 0x1f3c3d7868b009a) (w 0x17d62ce8a5e84f7 0x4c3ba85b30faa 0x167445b4837809a 0x3d400a82930496)) (q (w 0xb843ea81fd0d36 0xc9c15982ad054e 0x2ee453583eb0da2 0x1d5c3e8883715a6) (w 0x4c3ba87890f3a 0x294c3e7868b009a 0x1cd207ac7890f3a 0x134153cad305c6))) (q (q (w 0x4c3ba87cf0d16 0x1a6e14083ea85c7 0xb8c3eb82e506fa 0x1dd43c4879d01ea) (w 0x1f4c3e7868b0026 0x1f5c34582a681eb 0x1f6442380f50c86 0x1f3c3d7889d04f6)) (q (w 0x1e740098775009a 0x10342fe8a4681eb 0xe2a153c20d15ba 0x33bc1c542e38a9e) (w 0xb8c3e948658f12 0x24b248ac04d1203 0x16745308b3f0c06 0x1f4c2d987d512cb))))) (q (q (q (q (w 0x175c24e85da936b 0x1a5c35086c30416 0x127619b83330d22 0x93424e869b0645) (w 0x1f5c66682e506fa 0x1e743ab87d1122a 0x191400987750f12 0x18a43e7868b009a)) (q (w 0x190c17187d6893b 0x9ec3e980f5093a 0x3d63d7804d0f3a 0x2434592849f0be5) (w 0x1a5c03886c30d32 0xa3400a82ad1152 0xc9c4a283690526 0xe642da82150da2))) (q (q (w 0xaec2b5427b872e 0x19da15dc54f0bca 0x9ec3e9868b106e 0x3d43ec8847113a) (w 0x191401187cf0f5e 0x1e240098775009a 0x1efc3e887570f3a 0x2acc2bc8cc2893b)) (q (w 0x167432f865b0a4e 0x127433b85b30faa 0x1f443df827b0fa6 0x4c3ba87890eae) (w 0x1a2c011804d0c8a 0xe6c38c83950f9e 0x1f643d7879d01ea 0x1b4213dc89d108e)))) (q (q (q (w 0x345456e449d842a 0x103424e87d30a9e 0x197432f85fd0b46 0x190c1b687d70a36) (w 0x1dd43c487d904f6 0x1c641ca804d0026 0x1ebc3ce80f50736 0x127628d821a84f7)) (q (w 0x2dc2ec85eb1995 0xa4412780150d26 0xcdc1f381fd051a 0x1f5c17289450652) (w 0x18942da8215093a 0x19143ab87d10f7e 0x1c641cb8399072a 0x26d433b40b78736))) (q (q (w 0x8c05b849d199a 0x1c641ca87cf0d16 0x17dc3eb40b78736 0x9ec05b86431996) (w 0x1ebc07a83950736 0x4c3ba87890f3a 0x1cd205bc04d0c8a 0x60e0c180f587aa)) (q (w 0xf0c38c813f01e9 0x764681873484f7 0x1bf413d83fd07aa 0x60c1938331067e) (w 0xe041468293054a 0x2f7a13dc2150b6a 0x158415285710ae6 0x16d400a801d0522)))))) (q (q (q (q (q (w 0xa441528c10802b 0x15c42b980190faa 0x1b042a5855f0ac6 0x1b400a8327172a) (w 0x1efc13d824f049a 0x8542da87570fa2 0xcd400a89028033 0xc8c194824f049a)) (q (w 0x1f443df837d0156 0x6200ac2150eae 0x8545dc801505ca 0x661de855a802b) (w 0x197c32d84b1198d 0x1f542ce86b50032 0x4c3ba85b3106e 0x175a00ec0b7009a))) (q (q (w 0x1afc0fe820b0bde 0x1f4c00e867680db 0x1dd43c4879d002a 0x2dc011804d0026) (w 0x1f3c3ec8683108e 0x2b044178c9e84f7 0x1f5436e859d0b96 0xaa615282ab0552)) (q (w 0x3042155c07101e9 0x15c42b987d505a6 0x1d642ce8b6c893b 0x15cc24e87d50032) (w 0x127e3418632893b 0x12743ea82cd1821 0x1f6224ec5710ae6 0x1cc07a449f893e)))) (q (q (q (w 0xa3415582a91152 0x1d5c3e887bf0526 0x127c10a87d9067a 0x190c3eb849d06ee) (w 0x1f3c05b88470cda 0x1e740098775009a 0xc8a155c7890fb2 0x1dd43c48215108e)) (q (w 0xaae13d82ab0026 0xaa419ecb95196d 0x1f5c3ab87d1051a 0x93419e42a9842a) (w 0x85424e82ab0552 0x1dd43c487570fa2 0x1f6405b804d0026 0x190c3eb866d108e))) (q (q (w 0x27fa154c79d04f6 0x1ac5c184a900a6 0x92c5c142ab8a9e 0x190c3eb866d0526) (w 0x1f4c1558775067b 0x1e7432187d70552 0x27c4153801304f6 0x1f5c15487d30a9e)) (q (w 0x1343ce827b0c86 0x642dd875884f7 0xa16142835706ba 0xdf4153c24b0b31) (w 0xa143eb855105ca 0x2dc48087890ab2 0x1e740098775009a 0x8c3c4814304f6))))) (q (q (q (q (w 0x1a1c00987750b66 0x13413d834d0faa 0x1a4a0a1c7cf016e 0x1d62142c07300e2) (w 0xd5c1ae80190bc2 0xaa45eb8c9c8553 0xb8c2a487d3042a 0x19ac32187d70716)) (q (w 0xd343ea85b30286 0x1dd43c4879d04f6 0x50e05b804d0026 0x32d213dc26919c1) (w 0x1f621bbc5d1093a 0x1a1c33b438b995a 0xe2c1a687d5093b 0x1dd43c486250b6a))) (q (q (w 0x1f3c011804d0026 0x741c5449f816e 0x1f3c423849f0fa6 0x17f432e401d8046) (w 0x156e450840d0717 0x1f4c00e82e30099 0x8c24e4561893e 0x4c3ba849f136a)) (q (w 0x13400e834d0faa 0x333200ec7cf016e 0x763c4801d0ac2 0xc8c5ca86c106ed) (w 0x1d5c3e8821504f6 0x156a13dc7d70f12 0xaac19e820d15ba 0x9ec3e9854f13e2)))) (q (q (q (w 0x2dc02680130eea 0xdb4335866d072a 0x7432187d70286 0x10d4450427b8f3a) (w 0xaa410d8c9d0557 0x190c3eb827b0fb2 0x2dc0a18395003a 0x172a00ec04d0f3a)) (q (w 0x1b7423e80b78b3a 0xa9415982b10faa 0x9ee34283eb0287 0xda42da81430519) (w 0x151a154c27b042a 0xcf60e9832388fa 0xaa610a82a90da1 0x1f643d7889d04f5))) (q (q (w 0x4c3ba804d003a 0x1f4c2d182ae84f7 0x1dd43ec889d0552 0x19742fe865f0026) (w 0x1ebc1cd87190a4a 0x1f5c13d8395003a 0x1343ce878905ca 0x153c2fe8ce486d3)) (q (w 0xddc2eb87d686ef 0x83c34886a10416 0x1d5c3e886d1041a 0x19742d185eb0fa6) (w 0xaa629282a90cbe 0xaa224ecca50e69 0xe6c1cb871906d2 0x227413d83950732))))))) (q (q (q (q (q (q (w 0x1dd43c4879d0f5e 0x1f6400e804d0026 0x20dc3e9427b908e 0xaa600987750b6a) (w 0x60e1c08183064d 0x167405b8a4f11fd 0x60e0c1829286d3 0x83410a82bb0fa5)) (q (w 0x79c24e43978fae 0x19543ac8c2303aa 0x22dc56385e50b4a 0x1f4c193854f0576) (w 0x1e241cb87d7002a 0x645b68758802b 0x16741b482cd05a6 0x60c12580148033))) (q (q (w 0x1e2417282df072e 0x60e25588e4802b 0x5434080190fa9 0x563c482e50fae) (w 0xf5439a8a0f1949 0xe5444989ba8577 0x17f45744369802a 0x79c62388830cba)) (q (w 0x3d45898788872f 0x3d61ca8397108e 0x1d642bc82d30b99 0x17f42ff88ff081a) (w 0x197c32e85ab0b52 0xe66215856c872f 0x1f4c1cb88830af2 0x1f5407a820d042a)))) (q (q (q (w 0x541ca83690d02 0xb943eb88470fb2 0x283c37e40158f12 0xaa400a80f5867e) (w 0x1e243ce82e50fae 0x7402680130eea 0xc9200ac27b0fb2 0x1e2407a87890576)) (q (w 0x211c3ec801d009a 0x2ada00ac01504f6 0x3d6287854716c6 0x1b7213dc46b0b99) (w 0x6840e18b6508fa 0xfac34487d507d2 0x36a154c4e70dfa 0x10fc05f86610c0a))) (q (q (w 0x139c26e8c130882 0x14940e6821113ca 0x2fe1ca839b0e32 0x2fc3ba8be50551) (w 0x1e743d78a3b1732 0x7402680130f12 0x6ac0c340bf802a 0x11b45b240db80de)) (q (w 0x329406d86dd03d2 0x1cd42c784e70dfa 0x1e7400a80bf07aa 0x7402680130eea) (w 0x1cd42c983f0802b 0x543d781430cc6 0x4c3ba804d003a 0x198c1f540bf913a))))) (q (q (q (q (w 0x153c54640db8286 0x1dd43c482150fa6 0x5432187d70026 0xdb436841438f3a) (w 0x227405f814301b6 0x543d787890fb2 0x1dd4026801d0f3a 0x168c4f240138026)) (q (w 0x1f5c00980bf9472 0x54026850f0c86 0xc42009c01d0f3a 0x1f5c31886330bd6) (w 0x26ec1de82f481b7 0x18c406d85eb0196 0x643ea866b0cc6 0x5432187d70026))) (q (q (w 0x13fc026801d0f3a 0x296c41c88968033 0x1f5c0f3877112e6 0x6206dc50f0c86) (w 0x143c3c487d9067e 0x5400980db0dfa 0x2fc3ce804d003a 0x5432187d70a1e)) (q (w 0x4e3ce804d003a 0x19a43ea401587ba 0x761ef87348033 0x12a2026c62b0ced) (w 0x36e2cc893900a6 0x61e2a7814393fe 0x8463ba85b50fa6 0x1f5436e846f0d3d)))) (q (q (q (w 0x1c6442282b30562 0x8c320804d0a12 0x1f3c345839d0fb2 0x5410887750fb6) (w 0x1f3c3ce8735036a 0x2cf2026c01307be 0x1e741ce889b0a06 0x1f6c02687d70fb2)) (q (w 0xd241a88758809b 0x1d642448a088423 0x167c2c18581081a 0xaa62e585cd0b42) (w 0x1cd43e781b519f5 0x257215dc79d0fb6 0xaa422b892d0912 0xaec3e780230026))) (q (q (w 0x1f3c39a81b5009a 0x9ac13a85948553 0x1a2c1ce8b888577 0x1f6c154801885eb) (w 0x1f3c39a81b50f3a 0x2c02154c0150eea 0xc462e585cd0b5a 0xc441b4c475146d)) (q (w 0x1f3c3458af286db 0xe5e3ce87db073a 0xfa616a82cf0eb1 0xaa600983df0551) (w 0x1e743ed839d04a1 0x4c1ee877484a3 0x94612887ae893f 0x255c2adc5b5171d)))))) (q (q (q (q (q (w 0x1a2c0118251072e 0x1f5c026879d0f9e 0x2e243d7849f0552 0x1f6c1ce87cf0d16) (w 0x1363d7849f0f3a 0x13400ec1b50039 0x1363e787af0026 0x946187830d0cb5)) (q (w 0xaa63eb86151541 0x1f5a1cbc68b124d 0x10d455945618c2a 0x1f5a2c7cc9d0436) (w 0x10cc58c45bb971e 0xe5e19883968bb3 0x16741cb88f31821 0x1d64138860c872f))) (q (q (w 0x94411f8a5f0bc3 0x249461345ef8b3a 0x16741cb85ef1582 0x1f521cbc3310d16) (w 0x1a2c19883971076 0x17fc5e843978f9e 0x15442c845ef8d16 0x237c15285ef0be7)) (q (w 0x16743d787cf040e 0x335c3e745ef809a 0x3252330c7af0c57 0x115c330865f0a06) (w 0x8c3ac824310ce 0xa94026859d0f9e 0xa44106832e8d33 0x38a34dc18d01be)))) (q (q (q (w 0x1bc34d40e38a36 0x1b742ef83df0e6a 0x9c4167893f165e 0x8c152869904d6) (w 0x127c3e985b5009a 0xac433045df8026 0x17f420684750dba 0x309c1e48ab3128e)) (q (w 0x2dc46f8ac1040a 0x1ebc1cb87d90bbe 0x17bc24f804d0b3a 0xe5e026859d0be6) (w 0x222a2efc54f1591 0x11ec4b045ef9566 0x1ebc15282d90bde 0x115c64a45f38b3a))) (q (q (w 0x2aac28185f3016e 0x8c3ce82070412 0x9fc3d787cf0d16 0x309a2f9c04d093e) (w 0x8dc43389d112c6 0x16743e7868b0af6 0x17862fa85e1054a 0x3364158846f0db9)) (q (w 0x178405b8ac1184e 0x1f642ce83970be6 0xe5e3d7804d093e 0x14ec1ca85030cb9) (w 0x2b1c24a8ceb07de 0x4c17485ff0bce 0x18aa174c2b30d16 0x127c3d785e18566))))) (q (q (q (q (w 0x17d6071865e8be7 0x1042071c68b01c5 0x2cd4146855d042e 0x28bc1f786b906e2) (w 0x20ec2068341084a 0x197c32e85a30bfa 0x1d642f9822f01c6 0x190c3eb82e90d16)) (q (w 0x1d5c2d982b3185a 0x127c2b9879d0fa2 0x1ebc01187cf009a 0x169466b85f481c7) (w 0x1e743e9884301c6 0x1343ec87cf0d16 0x1ebc1cb87d50566 0x168c1bb40e3893e))) (q (q (w 0x1c64559865f0cba 0x2b741f783950736 0x1a2c3ce8759043e 0x4c2ef854f0566) (w 0x2fbc45588b6842f 0x153c10b82050b4a 0xaa43ea82b30b66 0xe5c3ea85b301c6)) (q (w 0x1f3c34580230f3a 0x1f6424f804d0f5e 0x15e423d85cc81c7 0x1a2c4b18c16842f) (w 0x1a2c3ce85bb0b3a 0x11d4553422f8fa6 0xac405b8ac10dba 0x16d42ce822f054a)))) (q (q (q (w 0x1f3c01189650fa6 0x8bc2f087d4845f 0x13424f87af01c6 0x1c642c785ba8553) (w 0x1e741088a4d0736 0x4c3e7868b0046 0x305c2dd42e98fa6 0x1e743e982e90b4a)) (q (w 0x16cc3e7868b0046 0xba611787d50566 0x1d642be821f0731 0x196c32f86050bde) (w 0x13b21bbc79d0026 0x180c578821f0732 0x84458c863d0eb2 0x1034559896a8423))) (q (q (w 0xddc2d182110afa 0x1e741f7839b0e32 0x8463e7868b0026 0x8442d289fb0cbd) (w 0x1a2c01182a905d2 0x8bc3ea82b30f9e 0x127c3d7804d01c6 0x1ebc3e78013003a)) (q (w 0x33dc3548018803b 0x1ebc3ce81870fb6 0x13624f827f003a 0x25da071c51114dd) (w 0x6400e8ae716a2 0x127c3d7879d0fb6 0x15dc5d84019809a 0xacc33986dc809b)))))))) (q (q (q (q (q (q (q (w 0x8462c2840c830f 0x272a10fc2f1164d 0xd1438c86fd03b6 0xfbc1f883950736) (w 0x1da438c422f8d0a 0x151c4f181df0dfa 0x1f5436e88cd08fa 0x8bc15282b30562)) (q (w 0x1a1400a87750a1e 0x743d7879d0fb2 0x143c05f40158032 0x8be57389e4817f) (w 0x5400c801d017e 0x661ef8012802b 0x279200ec9690b99 0x7940c240bf99ee))) (q (q (w 0x164c00c8734830b 0x5ea00ac7af002a 0x298c2e4401980be 0xba619d83ec8553) (w 0x1fea1bbc33b0e21 0xb9a1cbc6190c3e 0xac449e44118d5e 0x127e2bd8cae88f7)) (q (w 0x15761ff8401097d 0x10460f880b90821 0x96e39e825b18fd 0x1e5a2c7c5a70b29) (w 0x189c3a245bb8e52 0x17be03588a48bc3 0x1e3a2f9c67b0fc1 0x13b22fac6270c46)))) (q (q (q (w 0xb542e6462b886a 0x1fd2330c46f0b06 0x14b439e46738a5a 0x1ac53d46998e5a) (w 0x24a45c086f48d37 0x24a44bd86f88d3f 0x329407486ee8d43 0x15dc35246a9896a)) (q (w 0x1abe00689d48d4b 0x165235cc7290f09 0x16d449d46bf8b46 0xd041d381fc8d87) (w 0xacc41d83ef0686 0xb3c16a87668683 0xe9e19d883a8687 0x17323a2c2b30fc1))) (q (q (w 0x1fe23b4c40d0b0a 0x1f5a3b8c71f0752 0x141435b48378c7e 0xba43a046b78a0e) (w 0x186c39148398e5a 0x19244eb488b8e22 0x1fc1138c0a8c93 0x5da449c0330206)) (q (w 0xdc053489780be 0xfb441d87709157 0x240078ca88ee3 0x23961ca827c9077) (w 0x23ce3fc86410f49 0x225a480c06102e5 0x28143d24897878e 0x245625881749207))))) (q (q (q (q (w 0x5d2492c0d70275 0x1732494c0d7078a 0x1a141d3493b8af6 0x127e16a849e874f) (w 0x2e2249ec0590151 0xdc09d49458d12 0x7040e486ca92af 0xe5c2b087d892bb)) (q (w 0x158607c86b0872f 0x1a2c4b4c33b0c65 0x25de4c8817292d7 0x1c8a1d8c3b10eb1) (w 0x227c3ed437786ee 0x1f4c3128788913f 0x3c36345f58bea 0x30124bdc00d0012))) (q (q (w 0x1fba4dac3c7078a 0x238647087d30c3e 0x27563a086170e75 0x34004800f0d89) (w 0x28262fd863c93df 0x1c52517c54911f5 0x16a45304a358352 0x28ee3218798946f)) (q (w 0x1e3a135c26b0d5d 0x1e4a523c6210c3a 0x1c4a31bca470c6e 0xf043064a4d8352) (w 0xf041de8c6e94a3 0xd2c30d8c5c94a7 0x1b2a52ec35506b6 0x1fe2531c1a90366)))) (q (q (q (w 0x1d0a535c6870cfa 0x186c3ff4a6f9682 0x82416e4a8d8f2e 0x2f1c3664a95840e) (w 0x190c39f4a6394c6 0x3014320876a9543 0x190c32087fc954f 0x1eac31f87a6956f)) (q (w 0x69438d4ab9956e 0x6d40d786f8958f 0x6d40e386ee9593 0x1bd4312870095a7) (w 0x6bc0d486ec95bb 0x1bbc0dd870a95e7 0x167435a4af395e6 0x2e0c1378a5e9603))) (q (q (w 0x2c3e2848722960f 0x2c4e16582d713dd 0x1d62587cb0f0ffd 0x7143774b258c32) (w 0x6bc3644b278366 0xff2593cb270d9a 0x300a59ac1dd0596 0x1d9c45a4b3f8776)) (q (w 0x29461048a50916b 0x299a5a0c59d0b21 0x129c4294b63827a 0x2e5626b85889703) (w 0x1ea259ac3bf1669 0x1025ccc7a30c2e 0x102c27a4041886e 0x43408a81fa89eb)))))) (q (q (q (q (q (w 0x185430b87ee821b 0x2f0630e87fa9773 0x2f1637386150dd1 0x1ea43ff8c610e45) (w 0x20ce20d8832978f 0x2ee65dc8bc10fe1 0xff25e0c61d0fd9 0x1ba25e8c3ad03ba)) (q (w 0x246384bdf9022 0xf045a24be5801a 0x270e4e187a4968b 0xb720eec1dd02e9) (w 0x2c3c29c4c0b84ea 0x306e55c8676961f 0x8aa5e3c2df178d 0xae43ce4c23805e))) (q (q (w 0x2b5c4778a4a8573 0x292e0fb85988f3b 0x1cd2614c63f0fb5 0x188c3ea4c398c3e) (w 0x26c43d24c3d8fda 0x26c43fc4c5f8dae 0x5544c04c718dd6 0x2360468c5a98ff)) (q (w 0x31da401c27f1005 0x4045f54197832e 0x42607f81088203 0x2972354c3190d51) (w 0xb445894a5d86be 0x26d61dc89b49627 0x2942297c52f14b1 0x81c6414a51869a)))) (q (q (q (w 0x2ae30d80aa94b3 0x25aa432c865108d 0x2c3ce496b8c36 0x1836104860c8f3b) (w 0x2b2a48cc61b1231 0x7c41d04acb8ce2 0x2fae0d88cc08743 0x22a262dc6830c61)) (q (w 0x185c31948a983e2 0xd06344834098ef 0x1b2510c63f1441 0x3140cb406d8c2a) (w 0x1e763ce8ab8832f 0x15d223dc68508f5 0xb3c1b645758cda 0x9be13786ae86db))) (q (q (w 0x1b5a592cb2518b9 0x1bda641c6e70c86 0x32363828c858c86 0x1b2a64aca5509e1) (w 0x27a43774c9f8356 0x1cf40d1871e93d3 0x32b61dd8ca09953 0xff265ac1a313cd)) (q (w 0x68c64f4cb78776 0x137c5744c9f93d2 0x220c44c8546997b 0x15762ae87be9133) (w 0x1f92660c50f0a8d 0x2eb435e4b0f961e 0x1b7c56387369987 0x21c6324ac794c6))))) (q (q (q (q (w 0x32a66548702998f 0x1fe2400c8010fc1 0x68c38d4ccb8c7e 0x165414b8450999f) (w 0x123c4c38994852f 0x336630b859699af 0x1c8215ac2b51021 0x1de2670c7050346)) (q (w 0x220c32f477992fe 0x2f4e09e8bd299cb 0x27a438581b70d99 0x16c43d149e9993e) (w 0x16c43ef4c9f8f4a 0x2a843974ce78fc2 0x1e7c32187e29543 0x33ae32187a499d3))) (q (q (w 0x1fec677c6430f51 0x340e16883fc99f3 0x34263fb85b10fe1 0x1bc4687c3451545) (w 0x1cc2378c8790d8a 0x1b62688cac915a6 0x203c60d41c5838a 0x344e42183d71837)) (q (w 0x344a68ac34518b5 0x117436c4d1387ba 0x200c62f88451502 0x1a3a62fc5b918e2) (w 0x2ab2638cb5d009e 0x81c1154aad892a 0x8ae5c08d07065e 0x12542f38aad018a)))) (q (q (q (w 0x16e463886f105e2 0x1bc61ee8d1307a2 0xf4437883df1a21 0x2ab65dc8c1a8de3) (w 0x306e36285b10d75 0x14e2638c3dd1559 0xf5c3788c711586 0x1bc61e883df1a22)) (q (w 0x2ab2323c64714c9 0x1e62556c3dd07ae 0x2b0e3da87bd19b2 0x2e6430b82f50fe5) (w 0xbd61e88ac30cee 0x6d44f683df0e75 0x16e41e88ac305ea 0x191c44a87a285eb))) (q (q (w 0x1e463246478c82 0x3e608380f910ee 0xbc424a822b0bcd 0x235c347807903f6) (w 0x235e2818a64820f 0x3e4083848f09f2 0xbd45618c5f0c8e 0x1bc455683d1101e)) (q (w 0xf7c3a140f987ae 0x3e40da8c530c82 0xf5c4078ac305ea 0x2d2207cc3dd07a2) (w 0x203c4814107829e 0x1fe41ee87ed0c2e 0x338a07cc3d701f2 0x3fc2b042f583ae))))))) (q (q (q (q (q (q (w 0x7160e286f88ac3 0x1cc40d48a770e29 0x29dc385464787be 0x191c0e081b507be) (w 0x191e07c83d116ba 0x1bc606a81d70275 0x240e0fc81f5065d 0x2f32556c55113fd)) (q (w 0x26c436c853d08ae 0x317e50d85e69587 0x3344f686430f72 0x1e6456188790196) (w 0x53c38a4ac38f6a 0x2b0c1ef87310352 0x28d43984c71901e 0x21e40a9814d146b))) (q (q (w 0x2b0e4078ac318e2 0x191c02788090a79 0x1aec46b8bac98e3 0x191c561880f13da) (w 0x336663883d107ae 0x31408489c50d61 0x2ab2084c13d01be 0x57406580cd18be)) (q (w 0x317c0a6890298bf 0xcc41a2810907be 0x235c5d441099546 0x33642dc81090d76) (w 0xf5c3238ac318e2 0x53c385410987a2 0x53438546bb87be 0x6d435d83df0d62)))) (q (q (q (w 0x191c56181090382 0x1fb2084c3d707a2 0x270c4a746479422 0x191c2288c650862) (w 0x42407c8b5d009e 0x2dec3fa40f987ae 0x1b143d289ed0c86 0x14e428184f88c8f)) (q (w 0x1b1432386bb819a 0x1fb41eb880f01f2 0xf7c39e40f98212 0x4243db80f9036a) (w 0x97c2cc40f987a2 0x97e24385e68213 0xfc2243c1d702e1 0x16f633b853d0b7a))) (q (q (w 0x191e0e081b50e15 0x146c27e48d7946a 0x1ed40da873a9207 0xfe01f813a9387) (w 0x284643c81b50d61 0x1fda07cc3dd01f1 0x26045dc4a359056 0x3e43f88a351086)) (q (w 0x2b0e28d8722946b 0xacc3bfc3dd0efd 0x13fc28d87231316 0xf5c3d486410ffe) (w 0xf4407c87f70f76 0x2dee0ad8a35946a 0x1c8c1cd8b890fed 0x2dec3d4814f0efe))))) (q (q (q (q (w 0x28d41e880f90f76 0x16c44218c2c96f7 0x253c5874ba98fe2 0x5345d484c90856) (w 0x2dec38680c5019a 0x3e43dd87f70a66 0x271a587ca3507a2 0x13e42038c7901be)) (q (w 0x1d04632848f129e 0x1dfa4e3c04f02aa 0xe6c1e887bb1712 0x271c386814d0e46) (w 0x1ea467c86410ffe 0x1fdc51a8b0f07ae 0x1dfe1e880f90f76 0x1dfc0da83df0e81))) (q (q (w 0x3e61e880f90f76 0x2dd23bfc8510819 0x7dc10181f9127e 0x914197485183f6) (w 0x167460888df047a 0x271e19789fd047b 0x1ee232bc6571755 0x2e922adc7990ab6)) (q (w 0x12c4429430b8616 0x20de41b87da90a7 0x292a4fec92d0899 0x154449a86bb0aa2) (w 0x3342f446bb96ba 0xcb42f34a358196 0x13e42958c790962 0x16742cf8c65091e)))) (q (q (q (w 0x13c029814f0b2a 0x3e45ae853310a2 0xaec637432d8d76 0x17fc4e3823d047e) (w 0x33451a85e70456 0x3e419680cb018a 0x8ae1ee86bb16ba 0x8f60e481c70d91)) (q (w 0x1b1a196c46f1799 0x11bc22646bb8382 0x156c4e149c7881e 0x8ac1ef83d70b72) (w 0x2e3c397455b87a2 0xf5c2ad81b50e7e 0xf7c2dc89c30b6a 0x12da2adc3d10456))) (q (q (w 0x12042478015138e 0x185c29984af0a02 0x3e42ad83d71386 0x156e1e8822b07be) (w 0x53c4e3c14d1421 0xf441ef88d70ab6 0x6fc36c422b8456 0x8aa0dfc95d0e2a)) (q (w 0x1224232422b87ba 0x25761a288128ab7 0x11544ff841f0aa1 0xc7c5094b0f800a) (w 0x123c4ce4b7b8046 0x98a5d4c115174b 0x2eae2e585950576 0x296e20385a314b5)))))) (q (q (q (q (q (w 0x1ac212fc5fd04bd 0x27fa298c86f0a62 0x55427f4bcd87ba 0x132c268877e9823) (w 0x13fa62fc46b09a6 0x2eb42984c719122 0x2f52298cb7b18e2 0x2bb44ca4b7b882a)) (q (w 0x122452b4aed89a6 0x3946484cd988ca 0x2cf451984f899c7 0x2a0c519c023063e) (w 0x1276354849c967b 0x2cf427c855b0a61 0x14c66478a330046 0x1434206887d16b5))) (q (q (w 0x335c4fb450b8a16 0x70c381450d8996 0x644227455b8dca 0x14c427c84ff0982) (w 0x113e01189850a8e 0x29b2354c3db0025 0x151c0e884f10946 0x261422780230a62)) (q (w 0x644228444f8046 0x17320c8c53109fe 0x7ec5254531924e 0x249e34f83f090fb) (w 0x8a227cb5b089d 0xce440945438a86 0x6462a181909467 0x138c2a1c9850a8d)))) (q (q (q (w 0x113c011819114db 0x113e0748c908323 0x164259ec47113c5 0xc7c0c84b5b887e) (w 0x6e438940238046 0x8c33b41918dee 0x1a8635087848cef 0x323e34086790ff1)) (q (w 0x344e33c867b0fed 0x1b2e0d881a70d95 0x29e63c58a790fc9 0x2c9c37f8ca70e6d) (w 0x1be40d18730964f 0x6b43764ca78e2a 0x165e01185969a2f 0x27ea29cc0230a71))) (q (q (w 0x70c36f49fb8046 0x172a11ec23d0dfe 0x10f44164d1999f6 0x19fc3db482d8576) (w 0x323c3ff4d1b8cf6 0x14ee011853a991f 0x165a68bc1a71a2d 0xf7c3c24d1d8c2e)) (q (w 0x22c61e888b09a3f 0x1eda408c24b1021 0x1cda461c8c312de 0x235c3d8871b034e) (w 0x626011818892df 0x30b2690c2c9042d 0x1dc5084c2d8046 0x1a1c34587b680ef))))) (q (q (q (q (w 0x8f40e287b09a47 0x3496312878a838b 0x349e650868318b9 0x1cf2694c2d3059a) (w 0x1032695c7410d02 0x3940c44d2d95c2 0x1ffc34287bc9a5f 0x6e438548bd917a)) (q (w 0x329e6538d170dde 0x323a4d4c8031351 0x8c4154c8f9a26 0x344e0d18d2e9057) (w 0x345e37182150da9 0x62a53cc02314f1 0x34943ef418b8046 0x34c609e818a9a4b))) (q (q (w 0x2ffe68d8bff0f79 0x346e3f682150f21 0x17ce53585f30fcd 0x216a535c12702e1) (w 0xa94491485b8046 0x14742908d2c9247 0x1c2c0de86cc8a3b 0x1c7c0e087e09a5b)) (q (w 0x34d61d387e09a67 0x34de3c581b50e59 0x22d269cc59d184d 0x1b2c69648b598de) (w 0x186c31087fa8d97 0x1e4c30a87949a5b 0x8c0c64d3b9a5a 0x12de01184b6831b)))) (q (q (q (w 0x63a29ec0230a79 0x8c41f418f8046 0x14d60118534907f 0x12ea25fc023097d) (w 0x8c25c44bb8046 0x29960118a648973 0x273a4d8c0231361 0x8c4f349cf8046)) (q (w 0x28360118a0c93cf 0x16e25c7c023171d 0x8c4cc45b98046 0x2a060118a809333) (w 0x32ca558c0231561 0x8c5104cb38046 0x28160118a049443 0x27625f5c02317d5))) (q (q (w 0x8c4f649d98046 0x32d60118cb493db 0x1572500c0231401 0x8c115455d8046) (w 0x3e601180f88457 0x2d722dec0230b79 0xd343fe40238046 0x2d76343867d0fea)) (q (w 0x11ac2698b7313c9 0x29ec0ea873e96e7 0x114433f806b0f72 0x68423585a90ffa) (w 0x34fe5308a2c9a7b 0x1f5c27387051a7a 0x2dcc26989e50a8e 0x2d9c4f24b7388d6))))))))) (q (q (q (q (q (q (q (q (w 0x34f61ea873e96cf 0x192a6a0c13f0315 0xd34103858306ba 0x350e4c389e48c97) (w 0x1276652849d0e59 0x35163ed867f0f5d 0x291627184d31489 0x1e146a3c0e90975)) (q (w 0x1e5a6a4c6650df2 0x352433f87091a8e 0x30dc6438d450cca 0x29842bb8cff0b5a) (w 0x134c47f89e5148a 0x12042718b3109ce 0x107c0fa45ad9a86 0x15ac2b4846b18e2))) (q (q (w 0x134c6864a458aee 0xcae195885e9663 0x17940678a451661 0x12da067c5ad1a86) (w 0x120425d45ad8902 0x291624e818c90bf 0x33e06786351761 0x172a5d8c481097d)) (q (w 0x33a61bc5a10576 0x632067cb7309ba 0x1cac0674b7381be 0x321e1e88012819f) (w 0x632686c3d30b71 0x336c36e4d4380de 0x35162318b0299b7 0x118c3fa883f0dcd)))) (q (q (q (w 0x2c0c3f189fd0e0a 0x34b426984cd09b6 0xc6431b887f0836 0xf842dc4637999a) (w 0x34b6281853a907f 0x14f26a3c3d90b71 0x6ac0c64d498cca 0x35361ea87b89a97)) (q (w 0x1e9a51bc471146d 0xf7c39f4d4f87ae 0x13426988e09aa3 0x355609e81889aa7) (w 0x29b26abc3dd0b71 0x1ac0c64a3f947e 0x18dc1e8879294db 0x1e4c1eb88d49ab3))) (q (q (w 0x2e246ab4d5b8c6e 0x35643dc8d5b1abb 0x1fd431b87930cca 0x354e51f81a11aa6) (w 0x356631b83dd0f25 0x39c6ac8beb0ef9 0x77c3dc87050dce 0x28fc6a981e103b6)) (q (w 0x28fe39f84d30fae 0x1c826a9c3d10f71 0x2a8c3be4d5b91da 0x18dc1ef87929abf) (w 0x1df251fca3f1ac3 0x25743824d639026 0x1fec1ee877d09aa 0xf443dc8bc50362))))) (q (q (q (q (w 0x1e4c3328a3f072e 0x25766b0873f0c6e 0x358439f81ad07e1 0x1ee426a8705068a) (w 0x1e4c332839707a2 0x2f1651f87fb0c6e 0xfb26b2c18315d5 0x11f46b281df11aa)) (q (w 0x2f1415282b30fea 0x135438281ad068a 0x25741eb83dd0efa 0xf443dc8d610e7e) (w 0x199451f83970ff6 0x2c0a4aec6370f26 0x1df415987f50b3e 0x1e4c1e887b907ba))) (q (q (w 0xacc3dc4a3f8c6e 0x2f1631b879307a2 0x1e4a6b2c3d70f25 0x1c826a9c6371aa6) (w 0x33ec3fe498b9316 0x35a622b853c9acf 0x35ae002800b0231 0x71c39f80ff0e09)) (q (w 0x1f8c31b8793036a 0x1cfa07fcd5312ba 0x35a42e64d619ac2 0x3fc4ae87e30cca) (w 0x111c221817a9adb 0x4ae276840d0256 0x15b41068cf10521 0xda4530812b0856)))) (q (q (q (w 0x181c18a89990e42 0x2c6467f87fd0626 0xb3c16a8c030692 0x19c42bb8d6d054a) (w 0x25743f186370f26 0x23846ac877d1aa6 0x2ec359412b872e 0x20f425c40bb8936)) (q (w 0x1ac03980710176 0x1f243f48189031a 0x35643be80df0eca 0x14f422c845b0a72) (w 0x1f8c07f8d610cca 0x4ac3fa8d6912ba 0x25743f186650fae 0x19946b440bb81fe))) (q (q (w 0x3fc095c95d0fc6 0x128405986b28693 0x1ac26284528167 0x37c0c683490176) (w 0x1b9a05dcd6101fe 0x3fc6b080bb1a86 0x2ee6ac877d01be 0x11c00d8231169d)) (q (w 0x62c148828f016a 0x1b9a00dc301031a 0x1df415880b58da6 0x27aa07fcd531ab2) (w 0x35243f143018922 0x28fc2e5434992ba 0x111e15289df11c2 0xfba22cc5a91605)))))) (q (q (q (q (q (w 0x1fa400dc3f10036 0x19c433287650f92 0x199429c449b9aa6 0x1ff2250c95d0fc6) (w 0xf5c3d388450b3a 0x354c31b879314c2 0x12e443f83968973 0x197a25cc34908ae)) (q (w 0x11665dc88e108b2 0x11643fe88451a9d 0x19941f783950972 0x140c6a986370f26) (w 0x16ac5de44598942 0x277c18083968943 0x2ee205dc6bd0176 0x1e403f80bb088e))) (q (q (w 0xa9415880ff0dce 0x354c1a4845708b2 0x173205dcd590efa 0x9d44ef40ff8b02) (w 0x2f1424d427594c2 0x35643be80bb0fea 0x18dc3c983df0e7e 0x354205dc12b1516)) (q (w 0x1f8c6a980bb036a 0x2ee31b879312ba 0x51c095c081033d 0x70439081c90dce) (w 0xd260da873f0342 0x111e03d80750d79 0x19da22cc3690151 0x12e63fa849b8b66)))) (q (q (q (w 0xd24223814b033d 0x70439081c90dce 0xd260d081b50e7e 0x1a2c303c0bb0ced) (w 0x1ace3be87f50b66 0x116241ec8591571 0x114222cc12501b2 0x11640b984ab06d2)) (q (w 0xf6c1f0883d0d66 0x111c35e80590292 0x1b9c1a480f701fa 0x72439f87050e42) (w 0x6840da81c70382 0x111e34185348693 0xeec0b4895f1805 0x19f433b4459877e))) (q (q (w 0x1ace1a48d4c8a6b 0x300a41ec0bb0935 0x35c0538b3505a2 0x300a093c125024e) (w 0x26440bd48e186aa 0x1fba4aec1270152 0xc5c2f5856d112a 0x1fec495815105f6)) (q (w 0x1fd4601835515e2 0x17c22c82d705a2 0x24ae390816500c2 0xff4470c35b11c1) (w 0x11644ae805f1256 0x40c0158021005a 0x3140a786bd004a 0x1c8437387050f72))))) (q (q (q (q (w 0x13ac25184fc88b3 0x4140568af10862 0x13f2010c5330042 0x84495c6bd0192) (w 0x18402c83fd02de 0xbea010c05f11c2 0x182c18b80c7079e 0xf440ee84ab0a36)) (q (w 0x300c06b83bb15e2 0x184470802105a2 0x22aa010c72100be 0xefc1dd8c0305a2) (w 0x1c84010812702e2 0x2f403c86bc8043 0x2f601280af12ee 0x2f4024816f1255))) (q (q (w 0xff41dd8c03006e 0x2d6205ec8e1004a 0x25c1688c0301ae 0x29ac59a40bd817a) (w 0x8405e805f077e 0x1c14373872108b2 0x1cfc0d781b30352 0xd243dc81a10d66)) (q (w 0x2bc22b84468043 0xd7c28181330ff6 0xefc59a817702e2 0x2ba05ec2cb00be) (w 0x300c16880371062 0x31e05e80d901ae 0x4ec0b88037167d 0x31e05e88e1018e)))) (q (q (q (w 0x35c0b58d031805 0x32dc601412791c2 0x49c09d80370142 0x1c8405e88e1018e) (w 0x1cfc0d981a90dce 0xd243dc81a107aa 0x28409d40bd8042 0x31e0b4816507fa)) (q (w 0x63a093c991015d 0x4e4093444780d6 0xefc59a813702f6 0x300a359c2cb00be) (w 0x23841dd816712ae 0x5ec01c8af69157 0xb4460180d70276 0x238406388ab07fa))) (q (q (w 0x6a437387210d66 0xd243dc81a10366 0x1ee469e80bd0042 0x6bc69e40218692) (w 0xd243dc80210e0a 0x2f6051817a8043 0x2ae21a4c49b0ef9 0x11b43f146b39866)) (q (w 0x1f8c0d08a3d0042 0x6ac69e48ab8042 0x22ae38288ab0dce 0x22ae4558ce11a79) (w 0xb5c37381a51a79 0x151c5c687210306 0x843f181a1188e 0x843f18b3d1156))))))) (q (q (q (q (q (q (w 0x14944e548e19156 0x2ec2cb87fc9257 0x1df42d983cf0f4e 0x220447087f507a6) (w 0x22ac01087e30342 0x22ae27288829103 0x181a470c0210fc6 0x2dc439049578cfe)) (q (w 0x1ee401087e3037a 0x24f24aec6e71102 0x2ae41a4493d80f2 0x69c39f83db07c2) (w 0x1f8c05d8bb30e42 0x23843fe867f0042 0xd264ae88810f72 0x171c3c9857112d1))) (q (q (w 0x278c22180bb07be 0x19fc23e84e70ff6 0x69c39f88e10ffa 0xd243fa8bb30e42) (w 0x22043dc80210fc6 0x4d4057434992ba 0x6143f1413582e6 0x1ff2470c3490042)) (q (w 0x22643c987a717ce 0xafc06b83df07b6 0x11c422087f502e6 0x6f439081b10e7e) (w 0x278c4b988e10dce 0x68427387fb09be 0x1ee401087e30692 0x1f8c0d085471102)))) (q (q (q (w 0x1c840a583490042 0x1b9c0d8873f037a 0xd2644087b911c2 0x226644089570f71) (w 0x2e34239842b13e5 0x1cfc01087e30a3e 0x1c840e186e7035a 0x1ee41a487050372)) (q (w 0x16cc44c451f9102 0x1cfc28f833d0fea 0x1b9c01087e3035a 0x1ee41a487050386) (w 0x1a2424d48999102 0x149419e87f511c3 0x1cfc05d88990ffa 0x1b9c01087e3035a))) (q (q (w 0x1c140dc87210386 0x20fc44087b90692 0xd2438281ad0e7e 0x5ca19ec8810f72) (w 0x240a44cc0590292 0x128c19e86b30296 0x1c8428f854708e6 0x70c0dc873f0dce)) (q (w 0x1ee41a48705035a 0x68401087e31102 0x12144f8840c8043 0x1fd219ec8a109f2) (w 0xacc00d43499546 0x1ace01085388a3f 0x2c8420648818a06 0x15fc2b58b090472))))) (q (q (q (q (w 0x257604586bc92af 0xad24afcb551451 0x2d743fd42b58b66 0x6ac37c49698d06) (w 0x27ce11587ba9397 0x2a02514c8a10f79 0x34b427f4a3d88ae 0x16744118ce4947f)) (q (w 0x2c342bd877e94d7 0x11c6203840b08e2 0x2ba108c2111645 0x1d0213bc27104ee) (w 0x81c308436186c2 0x1744269822e9517 0x22f45ff822f819e 0x1a2c650487390e6))) (q (q (w 0x1a243d848bd9812 0xb62584cd230fc2 0x160c4a3882d052e 0x16a42e585c70c6a) (w 0x13345848b03125a 0x2a12416c87309a6 0x260c2d485cb053a 0x13443bf8883081a)) (q (w 0x233c461846b0996 0x10323bfc873105a 0x20b6425892d1a7e 0x22f22f0c2e50bc1) (w 0x21cc32f895b0942 0x230c2718b089097 0x31743428c08950b 0x10ac4fe8a849633)))) (q (q (q (w 0x17dc52d4a858812 0x143c26e8ae5081a 0x2a143bf88c31612 0x2ccc24b4b2190e6) (w 0x22844a78bad0946 0x2c844398a850efe 0x7fc1018b188eff 0x287c6388bad0402)) (q (w 0x1dfc467846b0a1e 0x1be23bfc8731642 0x1cc2542c7070d0a 0x1be2590c73d0d12) (w 0x2212591c7030d12 0x1f52599c873027a 0x2ccc4e487af0d12 0x28dc590cb211646))) (q (q (w 0x68443984d313ca 0x1dfc2a381e503a6 0x13c404f8982946f 0x101c20585a90b96) (w 0x29a64b08a689647 0x85c215809f08a9 0x27245424b33881a 0x19741d9801517a6)) (q (w 0x2ccc20484ad0946 0x265453485ab1632 0x230c45f849f1646 0x74c0d08873146e) (w 0x22fe3bf854703ca 0x230c4398c5f0a89 0x10322a2c8bf0a8e 0x138c26e8b671642)))))) (q (q (q (q (q (w 0x74c0f2854509a6 0x21cc3bf85470342 0x21cc2ce884a83a7 0x233c3bf8b090cc2) (w 0x11b458441d383a6 0x21ca0f2c77f08de 0xf8a2a2cb090b3a 0x13146118081065e)) (q (w 0xc2459b844d08a2 0x29841288c2b0cb6 0xb2445e8cbf0a8a 0x1984255818306da) (w 0x1dfc43988cf1612 0x74c28781e503a6 0x1a820e9c87303ca 0x148457741e58d3e))) (q (q (w 0xb261ef879084a3 0x2c6a1b6cabf184d 0x74c33b45458b56 0x1a7e037818a8cc3) (w 0x19da350c8a10cb9 0xf6c39a477f8c86 0x21ce23785ca9097 0x14ea45ec8470ced)) (q (w 0x115c1ed8735036a 0x204c6a348bf8d16 0x62a461c3e503a6 0x52467c73519b6) (w 0x164e1f285931096 0x164c3d783cf190d 0x212e29189008b27 0x24066238b8d1979)))) (q (q (q (w 0x524e4c3df0d51 0x40c1a74015990e 0x54400a434f806a 0x2986035818a946f) (w 0x29a631c830f06c5 0x25da1d8c3b50761 0x11d405743b58132 0x3641b4447580c2)) (q (w 0x227400e81d7076a 0x11d457887d9108e 0xf3c0e9803703ae 0x1dd200eca370026) (w 0x1d5c3e883d90a3e 0x164c2de866d0f7e 0x1845788847113a 0x1ebc0e98bb30f9e))) (q (q (w 0x1cd40358013079e 0x2ba00ec01d0faa 0x1f3c0eb801d104e 0xf3c3d780371766) (w 0x5ca00ec7350026 0x16cc00d451f81aa 0xb0c16a87750faa 0x1f44035801d054a)) (q (w 0x74c2c987bf0eae 0x1cd400983cf0f5e 0x1845788bf0803b 0x164c29e84570152) (w 0xdc5d987cf03ae 0x4c1e787af03a6 0x2b2161c2a5003a 0x1f3c0eb82c3104e))))) (q (q (q (q (w 0xf3c3d780371766 0x272400e87350026 0xb0e1ec8012803b 0x15216ac8310151) (w 0x5c406a886f04ae 0x4c00e83b100be 0x2b202ac1d7146e 0x22741f882a5117e)) (q (w 0x140c3e7859315e2 0x1ebc0e98175088a 0x1d6406b8171079e 0xec40eb8bb3146e) (w 0x95e02a8013003a 0x129418b812d01a1 0x95c01c840d0962 0x111402c886f05d6))) (q (q (w 0x1d6406b817502e2 0x4c00e83b100aa 0xb5202ac1d7146e 0x36406b875900be) (w 0x1a0c4fd412d83ae 0x5c42228af10fb2 0x154019812d02ea 0x741d887cf0b26)) (q (w 0x75c5d98a370026 0x1cd42c98b7280ab 0x4b602a806b1392 0xd5412bc1d30a71) (w 0x17c04a87590276 0x164c0ba81710a06 0xec45d987cf03ae 0x4b402a8013003a)))) (q (q (q (w 0x4b62c9853a803b 0x35403f807910dd 0x7602a8a37003a 0x61a02ac30d1839) (w 0x1bf20c3c2a50562 0x7438c42d5803a 0x14b45fa8cdb0dfa 0x1efc3ab87d10036)) (q (w 0x19c433287890b26 0xf3c3d783db0e6a 0x1f5400983d90b72 0x17d443286a5113e) (w 0xf642dc8187199a 0x189400983cf0f5e 0x1f3a0c3c8470f12 0xbae22b847d0a7a))) (q (q (w 0x2fc2222c3571411 0x9c116452d8b26 0x1a961e780128a77 0xb52413c63f0ced) (w 0x114216ac7190672 0x227e5a888659062 0x164c52248bf80d6 0x22fc00d49fb8e6a)) (q (w 0x164c3df87570fa2 0x74c35487350b66 0x1dd435287af0566 0x22fc66d801a917f) (w 0x1a940e987af0566 0x1d5c3e886a90e6a 0x1dd42d985930f7e 0x22fe45581848d53)))))))) (q (q (q (q (q (q (q (w 0x1aa2504c3cf0f5d 0x23b2354c01307b2 0x18a42c987af113a 0x24060ed8900946f) (w 0x309c1b482d91045 0x2a162ce8594948b 0x29ca584c6a90faa 0x1d64302889d148a)) (q (w 0x12c43d781d30b26 0x1f542ce865b0cbe 0xdb42b64a458d52 0x29142bd82b7046e) (w 0x1f542ce83cf070e 0xdb600982590d52 0x4c3ac83b31489 0xb0c1b68b08948b))) (q (q (w 0xcfc62d436d8aa2 0x233e09e88ce9613 0x275a308c61119fd 0x11ec36e49d78676) (w 0x1f3a00ec01d1633 0x1e2419d818718b6 0xdb463386a50f5e 0x11f440986dc9637)) (q (w 0x1aa43ea8b1b0b26 0xcec0e982c30eea 0x2c6e35287af0f12 0x16843ac89231275) (w 0x164c19d8b1b14e6 0x1a943d781d30aa2 0x248e3c486a90faa 0x1b72467c3db119d)))) (q (q (q (w 0x35a44ef48c39186 0x1f3c461859307d2 0x1f643088331009a 0x1aa43ea85931246) (w 0x74c1b685510026 0x27ea308c6a50f5e 0xaa41ac83db19b6 0x154435487d50aee)) (q (w 0x82410382d90026 0x1a9416187750c22 0x184423d87d88c23 0x1dd43c485930dba) (w 0x184635287af0586 0x14c40e981871209 0x1f6444e8c671636 0xdb435487d50b26))) (q (q (w 0x14c635287af03a6 0xfbc1f883a905a9 0x1f6c16ac7890b26 0x1a943d781d306da) (w 0xbac2e6436d8c22 0x14c42bb836d054a 0x154435281d30c22 0xbae35487d50b26)) (q (w 0x140c2848c750e31 0x14c657b8c7486db 0x11ac3e784570259 0x1f6a096c6a90faa) (w 0x16442ce812d06da 0x1f54009846b0f9e 0x2912096c2eb0d52 0x219c12c8243079e))))) (q (q (q (q (w 0x1f5441b893f016e 0x4c17582c30d52 0x4b40c3836d8cee 0x14b629687ae8c23) (w 0x1a9429689571931 0x18442da87d3159e 0x1aa43ea85cd054a 0x4b417582c30eea)) (q (w 0x14b62c98a7285d7 0x2274296859d19b9 0x15c409681870f5e 0x1f5417585770fb2) (w 0xdb2175c6a50d52 0x4b417587d30b6a 0x4b61618775030e 0x4b4175c3cf03a5))) (q (q (w 0xda458c412d8026 0x17321b6c59314e6 0xfc436e82a506d2 0x10342c2859308f6) (w 0x22742c18c9c88f7 0x4b435487d50662 0x22741b6452d8d4a 0x2cbc60b85fd0fb2)) (q (w 0x1f543c483b70b56 0x1ebc0e9812d0d52 0x4c1ec87750d4a 0xdb42d4847a876f) (w 0x17f43ac87d9113a 0x1f543c485ff0bee 0x1ebc0e9812d0d52 0x4c1ec87750d4a)))) (q (q (q (w 0x1aa43ea8c31076e 0x1d6429683ec86db 0xedc1b683950766 0x164c35281d30f5e) (w 0x160c48f436d8026 0x1aa43ea82eb0b26 0x23b21d9c7af0026 0x1c643d787db0b26)) (q (w 0x28043e743b78762 0x227419c86fd09ce 0xecc1d88719076e 0xbac3c485930f5e) (w 0xe54009836d0fb6 0x28dc3ed43b18d4a 0x7438c43b386da 0x1ebc3c485930766))) (q (q (w 0x7600983d90eea 0x6244aa80b905cd 0xe944938b8b0d5a 0x1dd400e86fd093a) (w 0x1f441ed83d90e6a 0xd9c3c485930eae 0xbac09685d1030e 0x1f64009836d0fb6)) (q (w 0x76352889d0f5e 0xe3a05cc5b50ced 0x110413e42e78ef6 0x103412c85a10622) (w 0xb9c2fd85f90eb2 0x15c4009812d030e 0x1f542c085830762 0x23143c482150b6a)))))) (q (q (q (q (q (w 0x4c6a386a9003a 0x16d43bd8bba85cf 0x8542da877a8623 0xc443ac826b17fa) (w 0x23141ec8775042a 0x4c09681870f12 0x1f5417382430ae2 0x16d441a41878d52)) (q (w 0x760c3801c85cf 0x1f4c0c3c54f15f1 0xc46161801d025a 0x81c10482d505b1) (w 0x4c1b687db05d6 0x1a943d782c3054a 0x164c4678392874b 0xe4c12582e68727))) (q (q (w 0xe4e3ea83e9054a 0xc442a782370ad5 0x8de00e812d0fa6 0xbac2c989630725) (w 0x1aa41d287af054a 0x1e2411b86a50026 0x336a188c2c30eea 0xd0c36183939392)) (q (w 0x1dd411b831105da 0x4b43c482a50586 0x8de00986a90faa 0xbac36182d50725) (w 0x1e24009836d0fb6 0xac465786dc8587 0x7435487d50586 0xb0e0098a09046e)))) (q (q (q (w 0x30920c3c207030d 0x10fc40f854f0852 0x172216ac5cd0b92 0x7435487d50b42) (w 0x21342cc42ed846e 0xb54176854f13f2 0x17342e4843f0026 0x9fc16187d3030e)) (q (w 0x4b41b6801d046e 0x1dd200ec6a90faa 0x4e009801d07b2 0x280200ec8bb0e81) (w 0x61e3cb812d8cfa 0x14f211bc9931691 0xf9433042c383a6 0xe74320865085ab))) (q (q (w 0xc4623b898485db 0x14321a1c3d503a5 0x62c39e436d89a2 0x1ea419d87988727) (w 0x6142728984874b 0x1ee41d387fa8763 0x2b243d843b38f26 0xfa628182ec876f)) (q (w 0x11de10285ab11bd 0x2ea23dc6210ced 0xcec3af450d8c3a 0xf4c3fd87b90a5b) (w 0x31043f183dd0f26 0x160c4c187ee8b07 0x351422845838106 0x1fd22c1c0830b06))))) (q (q (q (q (w 0x160e04185830da6 0x20b22c2c0bb0cc1 0x60c4cf45a98b3e 0xfc44a082a50e42) (w 0x74c1ed87a70042 0x1e4c19d83d50f72 0x18461ea87b907be 0x8430883a70fe9)) (q (w 0xf7c3c983e10b72 0x1fd2308c3d50f72 0xf842dc80210766 0xece31483d507be) (w 0x1c84330c14b1691 0x218c3fe46a58a12 0x1ab62878ab88d53 0x35a4548859d0d51))) (q (q (w 0x74c1ed87a70042 0x1ee41ef87930676 0x1f8a354c3b307aa 0x1b9a308c6a90c22) (w 0x1f8c308847d1026 0x8419d83b30d52 0xf7c3c983e10b72 0xece1ea87b903a6)) (q (w 0x18461d98b610ff5 0x734382875d0e41 0x1e4c0108b6503a2 0x74c1ed87a707be) (w 0xecc3fd83d50f72 0xfa420946a98c22 0xac42e586e70b36 0x1aa43fe8845054a)))) (q (q (q (w 0xf842dc80210c22 0x1ee40e983db0f4e 0xf542c243e987aa 0x2f52209c3db1572) (w 0x1fbc50686a50856 0x1ff41ce84130b6a 0x1e9c1f085b90042 0x1fec1ea87b907b6)) (q (w 0x104e1f487e30766 0x842bb8d6910cd 0x104c1f487e303a6 0xece1ea83b30ff6) (w 0xecc1f4c5511681 0x2c3c35e43b38826 0x304427f8bad0336 0x1f8a0cdc3db07c2))) (q (q (w 0x1e9c356851b1316 0x16cc0cd89d90827 0x1fd433487fd0566 0xf6c3d380210766) (w 0x1ee405d83e10b72 0xdc4173419b87aa 0x1acc3f142e787de 0x23541ce87fd0a4a)) (q (w 0x140c1f281d30f4e 0xece4c187d686e3 0x74c010837107dd 0x355427f437187ca) (w 0x1e4c352c0f10c23 0x66c39f802107ba 0x1aa424d85b88d53 0xdc41f281d30176))))))) (q (q (q (q (w 0x1ace1f285848d53 0x2eb44c18ba312b9 0x16c43be87ef0836 0x1aa43eb86b30b66) (w 0x4f4254437186e2 0x20c3eb87290d53 0x1b9c1ee87930b06 0xdc415982bf0efa)) (q (w 0xdc60cd873f0042 0x359a2c1c46f1699 0x15442b28caf10ce 0x1e9c01089ff089a) (w 0x1ace196858308de 0x1fea36ec3710fea 0x1bf619d870515e2 0x277a1d9c0f10765))) (q (q (w 0x2b3c410471988c2 0xecc3eb87050aa2 0x840c4872901ca 0xf743c9819b0e7e) (w 0x66c39f806f0efa 0x84354818b0d52 0x1b74373819b0e7e 0xfa2354c3710fea)) (q (w 0x197c559846712c2 0x1ff439083950b3a 0xac454f8be107de 0x74c3d380210b72) (w 0x32e437e475787ca 0x2a143fe839d10c6 0xf7414f879319fa 0x1b7437386a90eae)))) (q (w 0x1e9c0cd873f0042 0xdc43fa83e503a6 0x1aa60f0892a86e3 0x33c3fd46dd8786) (w 0x33e33d86790fea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,14362787926),(10,14362820694),(12,66497856833787026402869393),(13,174242850776866923983668606799832529756174),(14,1135043456143466526),(15,70427603630808318149271692),(16,16241279009),(17,84670986068000),(29,954875282531164297),(31,455612715245090992391564951686),(32,92369178402950),(34,139102986608828),(37,544755279439118145865691332752),(38,136905372786913),(42,136904768463029),(43,12953460790),(49,62871706577759590912499848),(54,67128488540726146973396103713404551202),(59,3894655970672827581642032573849633),(70,96217066496030),(73,7121262966551994310710),(85,544965794837422121),(89,16617236399593237087901235419493253126),(90,1090003610505199632),(91,139104395854000),(92,576527830432407599),(93,16241320050),(94,544756790596415182150296567953),(95,136904634540246),(99,3914960663802055172129359112839309),(103,1089994813539852402),(109,1851531),(110,8523413693779313803398),(112,16980254908),(113,123709018054801),(122,9335169527060628766873),(124,74962256289190918019350625),(127,1121528812326690992),(128,968361341193633816),(131,13423059083),(132,15168037003),(134,1022435325195247754),(135,139104597278893),(137,11031603344631304355874),(147,8154253602084701175944),(149,720663361889681553),(150,68725986557981),(154,4462645149058349939759838223540364),(160,117570471193471488694116358),(161,15168127150),(176,716156463526002742),(182,121508719665298),(193,132505983910064),(194,123709823328401),(195,9297978721611733532701),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,6862891440529069260833),(201,1139544310079357082),(202,1121528813870399654),(203,85222285762590),(205,16241647730),(223,864776900026572833),(226,1008911879848984609),(233,1572993),(238,66498041368780108440174737),(242,1116998272919207993),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,23757373539),(264,9335137992516516282537),(267,1085494517279621265),(269,1139547611231649980),(271,133605830877331),(273,1044962122311065775),(274,127008761045127),(276,819750800968704134),(277,74961887142613322904313953),(278,1035927981531652230),(279,136905372737665),(283,132505580839066),(286,1008889889078911009),(296,9335169527061703041229),(297,1342104577746755594),(299,105559626580000),(301,1094506661450473502),(303,1139544310817661106),(305,837765199746654346),(309,98967926169768),(311,130304208887976),(314,1121528813870252205),(315,7674696810111240904840),(317,132506722246832),(321,132506721984657),(322,122406174417886809864421391),(324,4243021385370123362333),(325,34760712756848120325087279),(331,129756332171439),(333,100067437764751),(337,1080987070703468686),(339,1851435),(340,1121528813937164464),(341,16980451549),(343,133606166659276),(346,508932599234945041),(347,1139543212379472041),(348,1089988770051088470),(349,1450157),(353,105559626481696),(356,131952066560054),(362,67078129041473),(365,8855301948225745174700),(369,1139547611231740086),(371,2596452993649316215361774645796896),(372,4722911454162711928864),(373,1532033),(374,4722929492202868973627),(378,56825306493165181198278795),(379,1089973376620331187),(380,1089973376486105234),(381,1089973376620322962),(384,127008022642835),(389,139102986346675),(392,132506252452049),(399,1843409),(400,117570471175457090184601610),(401,1085491220019675281),(405,102266997989522),(406,16174424203),(414,139103389278408),(416,8194393095520625958989047787683869),(417,1302657),(420,73148867037286541061120032),(421,869296444452053046),(422,139104932995265),(423,6752269527285920596103),(432,9335137963375833579550),(434,1116994424628682904),(436,132505379938449),(438,139104865755351),(440,1089973372593258561),(443,9150404801458388541468),(452,16980222139),(453,1139544311153205436),(455,1121530463943147702),(457,8855148785696508166158),(459,136355683942519),(460,127558852616358),(464,247607957310063223079140941863),(466,9150449853946866901047),(467,4464621008333423632416),(472,15100747921),(473,73148535122020941823205399),(474,63172277740117775260721295),(475,8265006119717513207839),(500,139104463233254),(514,14942313105852063088706),(520,282270278373146871828672757766),(521,626470808044787721901955358768),(524,1044962121573015718),(537,131957033582760),(540,139102986313901),(546,1121529913448865973),(547,78617161973782),(551,4243142982560129671193),(556,4908739311747722504505887106990096),(562,15101231313),(568,9335169526510873321641),(569,123709286916241),(570,72845344589573134576918664),(571,9335169526511208628397),(572,14765236363),(573,576527830231138359),(579,56825306493165181198278796),(588,80274080784430),(589,576527830432489519),(590,963870386419859479),(591,132506654679185),(592,1139543210836074669),(595,2007253),(596,1261710),(599,1008911880251637793),(601,1134992872366907451),(603,64877025181766),(604,73148867100368276086997039),(605,64877025181718),(606,47833453879327),(607,531472590289027094),(631,136354475983000),(633,123709823385745),(634,1117015866649149592),(645,1843421),(646,16241320039),(654,139104395993309),(655,66496823744058005826723980),(662,4464621029226963279927),(663,436881601528569878),(664,13423304861),(666,563017031550353505),(667,80274080784414),(668,70375254491168),(669,1035927981531652239),(670,70375254392864),(671,508960090381090833),(673,123709018407072),(674,1139543211641249949),(677,23757471843),(678,562985691509096496),(680,16242229475),(685,8855121781696299016225),(686,117655663566870),(688,6752197464743073595422),(691,124807925784691),(698,37783396492999086425514076),(705,16174669969),(706,1089976671128141934),(709,136355080093864),(711,13758734506),(713,14362001441),(715,563014832191553595),(724,1121528812729434317),(726,116006396289094),(727,1135039062660972731),(732,1425454),(733,76169041809058652980764698),(734,316949526648496158048027869216),(748,76473745650164369345388712),(751,1139544311891157173),(752,4243142982560129671199),(753,1035928530884812934),(759,644062579161038879),(761,138554573062273),(762,126458199982199),(771,1089941486756053102),(774,9335169527061702738093),(776,120948426792982),(789,1049461872842670232),(795,133048893849655),(797,16108036281),(803,711654509541597217),(804,37783470306985980824322080),(805,1121529364297031849),(811,1139543211708489904),(816,13423075485),(820,4612194960923368480800),(823,67626475323424),(825,599235518769451343822939488281),(826,136904298438801),(827,70376932425838),(838,14351864145614343323654),(839,126458199654534),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,594266230811238884687697133593),(845,644062577617526809),(847,211686776753045521),(848,139104597115068),(849,3186987),(850,990839750468567071),(851,80273610948675),(852,1139534413736411293),(854,1089994819714367611),(855,98967590625448),(856,711649014735487006),(857,8929309601449932374081),(858,1085497268072095913),(859,123314123386407213708361757),(860,58035154348193384763744282),(861,47153494035810483368894497),(862,1089951383434608754),(863,16980222122),(865,463901001410535438),(866,1080944184179867760),(867,702641815480746012),(869,711654512695713825),(872,544971292731129894),(873,16174424206),(878,139103321989277),(888,55616380669045303061651592),(902,1116972981198831736),(908,1121528813870227632),(916,391843406298734618),(917,16711950557),(930,8855446014478036377647),(932,819735405792378934),(934,837749804301860922),(936,127558852731046),(938,508942495175229478),(945,14765621448),(947,98968060395688),(948,8892285521011907362985),(949,1135006073687965820),(951,15503581319),(952,623994321104969183787210891296),(955,14429708435),(956,9298276039463033086162),(957,8375353294700285845542),(959,576525631207882811),(960,66497856887830221931356300),(974,1135040161366761595),(1024,8855446057364291846193),(1025,1080969473349263407),(1026,531485236149411907),(1027,127008760782983),(1028,1163345),(1029,1646734),(1030,544997684231815238),(1031,131956831797359),(1032,6309281895559110844433),(1033,4722659247634904252433),(1034,35667370426252419142180911),(1035,6420237140058287759494),(1036,13758505102),(1037,13758750865),(1038,1117015867118985368),(1039,133606233923782),(1040,14430077081),(1041,139104395796656),(1042,4722911454161906434073),(1043,576529479699947630),(1044,8855473062466563088465),(1045,576527830432489575),(1047,139104530301141),(1048,14228791441),(1049,1117024664487215319),(1052,614073271440088705760091176990),(1053,810742502202146832),(1054,8928800659505587036207),(1055,1302574),(1056,126458199482487),(1057,136354878636151),(1058,562985691509030944),(1059,136353804632183),(1060,136354878374007),(1061,68009641239055374371422353),(1063,123708346867854),(1064,9150679567770338803846),(1065,1135043461982691513),(1066,4612122903329330561056),(1067,1802267),(1068,16979845277),(1069,247715573772001294),(1070,436879402505281550),(1071,116006396289046),(1072,139104596893867),(1074,14228267150),(1075,139104396050640),(1076,1139547611231568050),(1077,851266649557827642),(1078,12952387614),(1079,963850593868234838),(1080,774713154689261711),(1081,132506990280849),(1082,86322065752122),(1083,1134987379708313724),(1084,864771402066083904),(1085,1008886590141939808),(1086,9799024774),(1087,15503909072),(1088,1089992614449397857),(1089,139103322218696),(1090,16980222106),(1091,16980385946),(1092,121510464561305),(1093,1116992773615968284),(1094,75264635363109004216041640),(1095,16175079622),(1096,13959913611),(1097,1040432129505370247),(1098,66528239034471),(1099,76472675437228434505547921),(1100,66496823753066854013345931),(1101,563016481593065532),(1103,1187982),(1104,16980353224),(1105,9150593972441799458873),(1106,391843406298734606),(1107,1117010365936230430),(1108,2028404386284037923462673126735878),(1109,139103322218649),(1110,864778549428609088),(1111,1116998272918937664),(1112,1117015865843179616),(1113,1089988770453708864),(1114,9335174031206992150696),(1115,133606502359210),(1116,9150301218122102784120),(1118,9150548930944343949422),(1119,139103321661585),(1120,1135030815182258288),(1123,138555109933185),(1124,1117015863494451230),(1125,136355549806721),(1126,1139543210634641553),(1128,1117015865105063990),(1129,1135039057694302232),(1130,8929061886975671803965),(1131,864778000343506977),(1132,7563885732483294199948),(1133,1117019166458519654),(1134,132505111175335),(1136,549504033309073455),(1137,8486340030308973068315),(1138,8707655931444491026493),(1139,16980345005),(1140,1135039063399211180),(1141,127007552815239),(1143,1089992620221554834),(1144,517946946456313882),(1145,1135039059975954544),(1146,1116998273120780461),(1147,7084382987553988771984),(1148,8486511180284925698087),(1149,36876591452328370553446455),(1150,14429569159),(1151,132506252378321),(1152,132506251927705),(1153,139102315061402),(1154,8596759265629327753272),(1155,837748149664858128),(1156,9298275992726473170974),(1157,508942495779258400),(1158,544999333096251417),(1159,114359343890567),(1160,833234654902837280),(1161,37783433413511580656222258),(1162,74054565611136138632970388),(1163,1008893738108371040),(1164,544983387358937113),(1165,1013424279126278301),(1166,770182610516664346),(1168,9298167940976341516444),(1170,55617266144289887205113992),(1172,76472675473257231524511897),(1173,1139534413400637597),(1174,16174973137),(1175,4501523500381562552346),(1176,4058747597217444741134),(1177,123705796829337),(1178,15167873163),(1179,4612194960923368349713),(1180,15167774859),(1181,1085494517749383337),(1182,7674566196924947456136),(1183,139104396001450),(1184,4722659249284775673885),(1185,15503794342),(1186,508942496047685664),(1187,139104597450972),(1188,7084261359569871495198),(1189,36876591447815424003498039),(1190,98416425255046),(1191,16980263112),(1192,14429667475),(1193,14429937811),(1194,4353683833214512390169),(1196,14027391130),(1197,139104060407989),(1199,204),(1200,1085497268072218825),(1202,139104932995303),(1203,4722659249833927507985),(1204,1089977221353717857),(1205,544992736026566711),(1206,1080959577744744497),(1207,1008911880251736097),(1208,8966135548799832473746),(1209,123709823721632),(1210,13288857735),(1211,7711459685072970612876),(1212,16980476117),(1213,810742502202245148),(1214,1802453),(1215,133605831188693),(1216,16309215386),(1217,15503909006),(1218,15101305032),(1219,15101214925),(1220,7084252354570109820987),(1222,123709823836320),(1223,14832730312),(1224,1810641),(1225,16174997705),(1226,15101255884),(1227,9150670557827942711496),(1228,68725986828317),(1229,7084401006900703273116),(1230,118211594076295),(1232,132506990682288),(1233,136904298889420),(1234,37783433413511580656353362),(1235,4353895502396998934550),(1236,72544256904850842065428494),(1237,8486186851289478258712),(1238,7121294485151041167390),(1239,15101305047),(1240,62128916791313),(1241,13288857739),(1242,1139514620849135674),(1243,139104932864160),(1244,553978492321464352),(1245,139104597319868),(1246,118211594494102),(1247,6715263390866586460175),(1248,6715398548333900587023),(1249,8486367051903113371681),(1250,553960348433203222),(1251,475416733448436576376001929249),(1253,7084234306634415071249),(1254,1013430876196315281),(1255,68727597850734),(1256,127007620407462),(1257,134156727935186),(1258,1117019162029252638),(1259,544971293066715168),(1261,1085497268139204777),(1262,62871485144761566481203340),(1263,1121528813870252208),(1264,15100780698),(1265,15101165721),(1266,16711950540),(1267,265729972281516054),(1268,711654513233231905),(1269,127008023134358),(1270,576527830633791591),(1271,1080962878159519856),(1272,16980394189),(1273,614087779804550414239657631808),(1274,544983389170819097),(1275,9335169527060629192904),(1278,16174973126),(1279,124257297612938),(1281,16308986003),(1282,576529479699906619),(1283,55616491349509745386070151),(1285,132506655056077),(1287,139103321989273),(1288,58034269170230913495998497),(1289,1704071),(1290,5903674262249538740366),(1291,13288792199),(1292,14430126215),(1293,134698295500903),(1294,4612235521359776063548),(1295,16175079559),(1296,563014832325795950),(1297,15503310983),(1298,126458200195272),(1299,133605831139506),(1300,995405481697574976),(1301,4612230989720387510304),(1302,126458200195277),(1303,68611041800172726217302071),(1304,133056142319815),(1305,38688024552121536008626193),(1306,133605830647955),(1308,1139547611231781084),(1309,864793391291850816),(1310,114907086069792),(1311,693624717869449248),(1312,136354475983053),(1313,1974481),(1315,126456051982451),(1316,1139547611231781064),(1317,124254612963462),(1318,6862891410292029530143),(1319,1139544312227045589),(1320,1139543762806513837),(1321,1139535513248047272),(1322,123709354016928),(1323,15101239506),(1324,9298280542513239957673),(1325,139104597319885),(1326,869296444452053111),(1327,16309387495),(1328,78617229123610),(1329,711654512695975969),(1330,53332488495136),(1331,436866758121570326),(1332,1103487474238668968),(1333,1139543211976917168),(1334,78617229123606),(1335,9298167906338033598497),(1336,123708816728209),(1338,963853886832238615),(1339,16979828890),(1340,74961665777177539824697440),(1341,391830761847857166),(1342,391848903789723673),(1343,247603725590029681966163705866),(1344,66526963695648),(1345,16309256407),(1347,4612230989720387518496),(1348,391830211756498961),(1349,138554908754089),(1350,1135043457754038391),(1351,116009685147786),(1353,138554573078749),(1354,1080963428250927248),(1355,138554573078732),(1356,13959225359),(1357,1163335),(1358,16980517068),(1360,1089973375009251358),(1361,508942495779250208),(1362,1085491219214500000),(1363,9297996781647895527547),(1364,698105774689484831),(1365,139104395952309),(1366,1089997566144528522),(1367,544757697290793403921059741836),(1368,53332488495133),(1369,139103053611165),(1370,8375371313497579864114),(1371,138554706452539),(1372,138554706968699),(1373,1085494518957662409),(1374,8375371313497647243314),(1375,132506990485703),(1376,132506990485680),(1377,1139547059998621724),(1378,9298276039463368556754),(1379,1008893188419747873),(1381,309520977762821076142776508458),(1382,16174538897),(1383,16175087821),(1384,8892199941622528737425),(1385,711652310518341665),(1386,851282595832750218),(1387,14765482123),(1388,5903674262249740050567),(1389,15168405643),(1390,1035927980054863896),(1391,139104395854025),(1392,16980517065),(1393,63475173277808086433841299),(1394,133055672664276),(1395,133056008208589),(1396,1085491220020101280),(1397,1085491220020125856),(1398,9335142496116680614097),(1399,9335169527061703000269),(1400,16711778457),(1401,711654513232846881),(1402,14027432106),(1403,14832697501),(1404,8560329705972183711912),(1405,1139544862318362829),(1406,139102986543292),(1407,132506722082961),(1408,1139543212379611305),(1409,16711868620),(1410,837765199746654363),(1411,16309346477),(1412,4464643554371925631001),(1413,127558852468871),(1414,1085495068646342861),(1415,1089973376083148935),(1416,1139531666232508604),(1417,869293696008462448),(1418,120960373203091),(1419,1139540462862344349),(1422,139102986281117),(1423,7084346957107501006992),(1426,9150548929847785488503),(1427,1008893188151312417),(1428,139104933011671),(1429,53199119357155448965939336),(1430,133605831139509),(1432,136905372778721),(1434,869295894763380881),(1435,15436792016),(1436,133055672664269),(1437,1135040163112304854),(1440,16980517090),(1441,1049465171377447046),(1442,139104597057709),(1443,1044962120431968425),(1444,13423059098),(1445,13960044683),(1448,213),(1449,127007821791436),(1450,201),(1451,130306356682952),(1453,15168315597),(1455,1139547610761625781),(1457,698111270704111638),(1460,35667554695511681882382361),(1461,1139544311153000629),(1462,1139544312226742453),(1463,8892375600151817486536),(1464,123709890470041),(1466,9298276039463032750258),(1467,6715331001493094449206),(1468,8966135551548611543186),(1469,16175128777),(1470,1622031),(1471,837756402579759239),(1472,138555110105273),(1473,16309346474),(1474,576514084456497184),(1475,837769594638655542),(1476,4722875425365692899360),(1478,123709890822301),(1479,576523981604839483),(1480,819754099772031030),(1481,1139540463198052540),(1482,9187559540726467059880),(1483,1044962120431968431),(1484,1117019163908300858),(1485,100067302621214),(1486,10335526995),(1487,16309346517),(1488,12214722614),(1490,133605092409479),(1491,4612231017210392829981),(1492,133605092679815),(1493,8892393607401756278922),(1494,1802387),(1495,1139544311152943261),(1496,950324398400258070),(1497,123705595469969),(1498,7121294492848293650486),(1499,819735406262214710),(1500,136355684073591),(1501,1121529913046163637),(1503,544755278406032920444406988938),(1504,1080990362393010288),(1505,7084252339176946802713),(1507,76171477058550145395654687),(1508,1012654901145611788608533028870),(1509,1720529),(1510,124257297686666),(1511,118211459817607),(1512,7121285486749087408273),(1514,16174883014),(1515,8596714223584733315110),(1516,126458200121478),(1517,8523413684433464967302),(1518,5903674262249538699403),(1519,614061785242768743040991707167),(1520,4722659249284238778385),(1521,118211795402887),(1522,98967590600871),(1524,15503450247),(1525,292759816382890001),(1526,127008761372838),(1527,9150666051479267508390),(1529,13423394970),(1531,4612194960922563051549),(1532,995364245246730300),(1533,8855274911783164182555),(1536,837770147548979338),(1537,1089970077414260850),(1538,837768498281513018),(1539,810742502202261534),(1541,8855504605810728960144),(1542,133606166544550),(1543,133606233923750),(1544,14765252747),(1545,8301958174457740894356),(1546,9298248963432396005392),(1547,1139547611231781052),(1548,435806883542358030672054009992),(1549,8855473063568490938479),(1551,8892141388778314014750),(1552,134705611301043),(1555,139104060244156),(1556,1135024762096869462),(1558,549504033108009025),(1559,53332488495129),(1560,139104597450940),(1562,1121529913381609641),(1563,16174940333),(1564,963857189662777374),(1565,1121530463943147701),(1566,1080990368768385136),(1567,1085497817962438868),(1568,15100928145),(1569,1135009371282956318),(1570,626464157735231702525732356240),(1571,15101141145),(1572,8892199937224012447774),(1573,9187347845151808798750),(1574,127004197142558),(1575,86869069840414),(1576,86869539741726),(1577,12281397278),(1578,968360241816281229),(1579,15101206681),(1580,123709823385753),(1581,545000433883291704),(1582,1116991675178483832),(1584,562982392370028573),(1585,6936804533563976482933),(1586,126458199654539),(1588,6715326496793754263686),(1589,14094573722),(1590,123709890945181),(1591,124806650757288),(1592,14765654155),(1593,9150404784419448447030),(1594,14765482141),(1595,576527279737069624),(1596,995413729243398294),(1597,9187491945495068295302),(1598,74959230550247482564509726),(1599,133605092483211),(1600,1040418383730794526),(1601,1089973374069727248),(1602,837753101829955608),(1604,133605092581515),(1605,15503991005),(1606,1089973374606598168),(1607,138555110064257),(1608,517946396499173398),(1609,1085497268139204793),(1610,74961702814824861019668632),(1611,4058499894839288782865),(1613,1139543208956887208),(1614,1139547611231748280),(1615,1080990366889271354),(1616,1008905284121591904),(1617,517946396499173414),(1618,963870386016215063),(1619,864778000343957537),(1620,8855148809893817745441),(1621,1035926881885814886),(1622,67706967192906584519057504),(1624,1226677109833320969141501487879933566155636742),(1625,265742616665235481),(1626,265729422391451670),(1628,4722659249834464370713),(1629,4353697344012589121555),(1630,1085491220019675289),(1632,139103322112160),(1633,1089992065364836466),(1634,128108608643280),(1635,126458199924875),(1636,139104597016733),(1637,1135039055748030576),(1639,8264843959342521901081),(1640,837769598330101899),(1641,8486213926217247629345),(1642,1117027412125221016),(1643,16309297367),(1644,16309297361),(1647,90069032106221259437998118),(1649,4243016880121228550169),(1651,1080990369439408224),(1652,1089994267609227360),(1653,1080966173405634672),(1654,124809334833286),(1655,1116994970424639603),(1656,13960265743),(1657,127007552839815),(1658,70126220951324129169359015),(1659,126458938441933),(1660,1117025760978100344),(1661,797205857883873312),(1662,16174915754),(1663,1121530463808970936),(1664,14094147731),(1666,562985691509096480),(1667,138555110105268),(1668,1117024664419237999),(1669,562982942729977882),(1670,1581102),(1671,4464621008332886638617),(1672,864778000075071521),(1673,247715023881977881),(1674,4464643554371925712921),(1675,8486322008206566809616),(1676,72846488431801645016768544),(1677,8855473083357954695207),(1678,4612231016112089522235),(1679,105563787100214),(1680,1085494517279613073),(1682,1035951071812313184),(1683,9150593965844059193473),(1684,74962293155662968319778945),(1685,1117024659587473438),(1687,247715573772009497),(1688,85214298890254),(1689,8855446047466539458593),(1690,594278923167425398325121507360),(1691,8264961087019841667105),(1692,139104395788476),(1693,136355683680375),(1696,265729972281516046),(1697,211686776753012753),(1698,136903627776145),(1699,1531950),(1700,65427452067872),(1701,139625333820366862),(1706,85214298890262),(1707,1499182),(1709,73145768033848692396458016),(1710,6752084853856768852000),(1711,73146432067095200283426848),(1713,599215572010157218385327554577),(1714,133053457252406),(1717,963857191877664907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e34228829b1285 0xf440f085470306 0x2984228429b88d6 0x4fc23580210dfb) (w 0x1c123abc19b0e7e 0x1d5c39047599966 0x16d43fa87ef0536 0xf4c2dc86070b66)) (q (w 0xa6e3d383710f72 0x66c39f8a0f0eb1 0x1b7439083d10f26 0x1ee414d80cf0ffa) (w 0x62a067c7a706e2 0x1adc07580ef1792 0x16e214dc52f027e 0x1f8c4b483d30972))) (q (q (w 0x2ec1b887b9019e 0x1ac03780b4819f 0xf4c2dc819b0e7e 0x2d606783710f72) (w 0x63407882370fad 0x8409e813f0e42 0x2d40c5819b0e7e 0x1ee41e88793019e)) (q (w 0x66c39f802106e2 0x119c61340b58f4e 0x1ad41318a531696 0x15442ca83d314a2) (w 0x2d455c859d0b22 0x22842538946819f 0x205a11bc467125a 0x8dc2288a13053e)))) (q (q (q (w 0x165406787b90d66 0x2d455c859d0336 0xdc6336828e819f 0x14e2303c3f501c1) (w 0x1fa43e487650536 0x1c1422c80c68537 0x1c84486817b02ea 0xc5420684250536)) (q (w 0xf9401085eb0c12 0x181444087fb0122 0x2bf421c8c0b1806 0x1df4440865d0cbe) (w 0xfec1e8879307a6 0x62a048c3f907ea 0x1bc15a829b86f6 0x1f8c04882d10dce))) (q (q (w 0x33c3fa86071982 0x2a84331802107f6 0x2adc1e9877d0336 0x1a2048c0b50f4e) (w 0x12605680af0092 0x114463880291985 0x2d43318881089a 0x11fc01389d080d3)) (q (w 0x1afc2a88b0f00fe 0x2adc13189ff0d7a 0x299a1bdc0b50f4e 0x24d402785510766) (w 0x1e4c550802106f6 0x2eb4034853307a2 0x220427f813d11ce 0x198c3d38ab707a6))))) (q (q (q (q (w 0x63a034c19b016a 0xecc373837b80de 0x13c2a8845108da 0x13fc5d6815d126a) (w 0x143c36e8721027e 0x66c55080690fc6 0x1e9c55b83d30efa 0x1a61e88793016a)) (q (w 0x309c2a886b514a5 0x1a42ce88231682 0x2d43d38ab70122 0xcf435287d680d3) (w 0xa7c3c9880b1142 0x166406d89ff07ba 0x2a843d38ab70042 0x1842048c0b50336))) (q (q (w 0x8440583b31142 0x104c0438cec867b 0x22c04186e7057e 0x2adc1ee8793067a) (w 0x1ee40cd8aa10f4e 0x154406787f500d2 0x2e2219ec0b50122 0x2c3c0fd847911aa)) (q (w 0x2eb409e818b00d6 0x1df4159841309fe 0x2adc3318021067a 0x2d40cd8aa10f4e) (w 0x33c3fa80690f72 0x22943eb40918122 0xf3c03440b58922 0x33e0cd873e80d3)))) (q (q (q (w 0x66e05b824310cd 0x2c4219ecd151919 0x11628d80450a36 0x4ea1fdc51b12f9) (w 0x32341238245020a 0x154465c84210ada 0xf7410c89f10f06 0x2b942ca8aa104c6)) (q (w 0x21d40a5816702c6 0xfec20685a3110a 0xe541e3886b136a 0x146c3228663008a) (w 0x1652022c0910c86 0x32e43c183dd04c6 0x101c3318821191a 0x52c550840915ca))) (q (q (w 0xe5428d8045163a 0x244321864510d6 0xf7465c87828433 0x146c10c84fe848f) (w 0x19c0eb833c8433 0x33e4335817902ea 0x33e4335833c82f3 0x146c10c865e867b)) (q (w 0x21d42188a128433 0x25ca0bcc40702f2 0x15b43d143fb83b6 0xb40158895086a) (w 0x31140bd8875018e 0x5e43cc81d902ea 0x146c58e83fb19d2 0x244321859d0f4a)))))) (q (q (q (q (q (w 0x33e410c86550bd6 0x10243078315061e 0x2c243c140c7808a 0x19ac19e879907a2) (w 0x33e42f580910c86 0x20920bcc0c7191a 0x7846418799057e 0x33a44b981df0342)) (q (w 0x33e40638c8d02f2 0x1e9428d80450cc6 0x86404886430b3a 0x5e65818ae4818f) (w 0x31c28d8409080e 0xc5666480c7808a 0xae219ec4071041 0xd3c3c1833d0e52))) (q (q (w 0x4f443a816702c6 0xfec67481b5136a 0x13fc322886b0a36 0x190c022851b062a) (w 0x198c1f740458122 0x198c1234163835a 0x21ac0b182b30b72 0x16743d28645072a)) (q (w 0x323404886430432 0x31c28d865d008a 0x11442c8aa0808b 0x31e037801a808b) (w 0x263a0b1c8231a71 0x27da10cc13b086e 0x2f2123c4df09ca 0x78c05740a5814a)))) (q (q (q (w 0x13fc4908500817b 0x60e4c881828573 0xc5639e86870e6d 0x1c021fdc80f0ced) (w 0x104e39d87df035e 0x1cdc1dbc1ad076d 0x12ea212cd110dfe 0x1c1221bc539173a)) (q (w 0x2ea22cc7090c7e 0x16cc3f044df8c3e 0x182630b882a8c0f 0x1fca307c5b11a39) (w 0x1d0a32ac7a30c82 0x32c0fb46a58cfa 0x27bc3408c5c8d67 0x317433c876a8d6f))) (q (q (w 0x1b7c34186e88e7f 0x1d662358cc08eaf 0x1af23aec5171671 0x22c47e475f82b6) (w 0x1d7e0ac875e8eeb 0x180e20486030d41 0x2b92174c66305d1 0x1a8666084ad15da)) (q (w 0x39e073866b0975 0x1e26168835b07f9 0x1c5439881a50db1 0x188431b47d18d96) (w 0x1f4e2058b0c8c6f 0xeda2b0c1030ac1 0x78c3c443b7823a 0x1f5e28b8aee8f13))))) (q (q (q (q (w 0x212a3ecc1cb1131 0x1a0c11547db83be 0x205e2218b388457 0x216a411c6151225) (w 0x1a1c29e4825835a 0x193e33e864e9057 0x27ca416c5b51261 0x7bc53f483583a6)) (q (w 0x212e31289a6906f 0x18ca123c4e7048d 0x1a246ae484d8d02 0x16f634585bc8d13) (w 0x19da345cc1b0ced 0x74c1f746858d0a 0x18a4115486387ca 0x18a631f88228457))) (q (q (w 0xbb2304c6810c11 0x134c1b642ed8cfe 0x15062a08aec86db 0x329a173c66305cd) (w 0x2233fc98509ca 0x305a411c35b06aa 0x1cb2435c65d0886 0x4f453048819292)) (q (w 0x54c21081fa912b 0x123c63f89810992 0x22764188bce9133 0x22ee06e88071305) (w 0x230e4058b5708a1 0x1ea2462c15709fd 0x2fec3408723027e 0x1a0437248cf82fa)))) (q (q (q (w 0x19e437448d58dd2 0xef45b548df8dd6 0x1ea433c87aa91cf 0x1c8c340871e91db) (w 0x1e9434087a8921b 0x1c9433d871e9227 0x1f9c320879e923f 0x13fc43a87129243)) (q (w 0x1cd2491c5030a12 0xb0a493c73b0c46 0x13c4ac42c387a2 0x2bcc66786fe9263) (w 0xc2e1858766928f 0x1d9e37b83450f51 0x98a4a4c61b0ced 0xbcc2f4495799a2))) (q (q (w 0x1a9439b42f38926 0x257644087408d4b 0x1fda1d2c3a50f05 0x258e3c887b70676) (w 0x1e8a4b4c0e51095 0x28e24c5c7830c4a 0x1b324cfc21b04f2 0x1bc215fc73d057e)) (q (w 0x257448546f181f6 0x26d639e82b30e62 0x12cc38983a90f55 0x13fc47785008753) (w 0x23be66c844c8967 0x16624e4c06b1059 0x12ba137c59104de 0x16c43da49d987be))))))) (q (q (q (q (q (q (w 0x16c43f949f38f6e 0x190c3c949f98ff2 0x1141e449fb8f06 0x197c4ad805304da) (w 0x168c28b88850b2a 0x11e40224a019572 0x2c0a022cab90a36 0x14c57285950b46)) (q (w 0x282627c84ff0946 0x197c506cad50b29 0x145c5048a378b46 0x103450083d31413) (w 0x291655c8b5116aa 0x280402983d3146d 0x168c2ca8517110a 0x190c3dc4a019572))) (q (q (w 0xf841314a378f32 0x2eb427f805302ba 0x29ce5c3879694cf 0x2dba53fc6410f79) (w 0x98a542c4ab1322 0xaec67e82951696 0x12ac0c18991081a 0x177c1714a9196aa)) (q (w 0x162610380550b12 0x1b7a2efcb551141 0x6fc38d87b1037a 0x1c2432086f6837f) (w 0x54c5798538953f 0x136c4c0889110fa 0x2bdc4c88b371426 0x29143318a930a9e)))) (q (q (q (w 0x24845aa8a910a06 0xd7c54f4a918bbe 0x2d544c28a90956f 0x6bc55b87989523) (w 0x6d453f4ab7836a 0x29cc07889c5156e 0x1baa4e2c35f06a6 0x29fe3de8a6f166a)) (q (w 0x1e643898b350dad 0x6d40d98a7f0c82 0x29fe0be89210352 0x1124032805d02b9) (w 0x271453f866f08ae 0x2eb42d3892102fa 0x17654884ff027a 0x80425b840f12e9))) (q (q (w 0x120402e8c4302aa 0x19ac27c8bad09fe 0x139c26d80151522 0x30d4663405d95e2) (w 0x12da2d3caa7148a 0x22c22a866f881e 0x2a4427c84810cd6 0x2a9c00a85a703fe)) (q (w 0x28b22d3ca91175a 0x25d600282631706 0x29144ba889103fd 0x25d654884ff175a) (w 0x25d421f8b050b29 0x17455384ff0b4e 0x17657884db1522 0x17ec103892d1119))))) (q (q (q (q (w 0xd6421f8a4514be 0x284c638820286b3 0x2bc402e8359175a 0x17654884e909c2) (w 0x11445c1887114cd 0x1034276845f145a 0xd665aa8b5109fe 0x33da2d3c5fb1875)) (q (w 0xd64276840d160e 0x17425a8b5516a2 0x1baa02eca451522 0x521acc6d70c82) (w 0x2a44522805d1506 0x1c4c320872480bb 0x22362d3826e89db 0x216427c849d10bd))) (q (q (w 0xd741a883c90cd6 0x2bc4103821b133e 0x28e42d18b03002a 0xd4602e8a91148a) (w 0xd4464e84350ec5 0x291402e8a390b46 0x10d42c443519522 0x16741a888b500aa)) (q (w 0x1744cf8a390436 0x213202aca451522 0x99441b405d8ae6 0xd461bf837d008e) (w 0xebe1d783b9194d 0x27821dcc3d30849 0x13942a1458982a2 0x20de53889948a87)))) (q (q (q (w 0x21361f281d312cd 0x329a4b3c5771509 0x24142e6497589ce 0xa7614e85b8920b) (w 0xee168803b0091 0x1262ce8a4f0421 0x8463c281b10da9 0xbe406580c102e5)) (q (w 0xbe616282b68183 0x152417282230e21 0x2652111c5d50c52 0x22fc3f247d38fa6) (w 0x6f40e087070dd2 0x72437449c58372 0x3b465d4a458fca 0x8d4118855e81db))) (q (q (w 0x8d620585a88463 0x3fe206892d01fd 0x28d22d4c06f1a81 0x149c1c54a4f8a9e) (w 0x1bfc0e086f88717 0x6e438d45278dda 0x1f5e3eb8a9c94cf 0x39464883d90f31)) (q (w 0x29fe37c81e50f0a 0x5c03884270165 0x6240918121064e 0x14f429c843b10ba) (w 0x1d3c3d687b303a6 0x16e40728533076e 0x7943c286f914fe 0x2dc0cd82d8802f)))))) (q (q (q (q (q (w 0x12540a985008167 0x22c2dc4121915a 0x28fa091c7b50b6a 0x23bc3d8844d08ae) (w 0x1cc40358d3103a6 0x19fa1dbc0290242 0x1fc25744278a22 0xa409083b711de)) (q (w 0x13c0a688788053 0x10ee0148501076f 0xf5c41a80550ced 0x16e42da88a50f0a) (w 0x1ec403c8087095e 0x125443c84790a22 0xa40e9806b0876 0x188c2ac81210e62))) (q (q (w 0x19fe6a087988877 0x3504213c42712dd 0x22923d9c7150e62 0x1e641eb8785084e) (w 0x1cc403584ff0f66 0x278a213c43b0242 0x19fc4b78ca7130e 0x56438a873100d6)) (q (w 0x109c0278879092a 0x48609080290876 0x21e424a8a4f0a01 0x4843da854f1272) (w 0x26043d741218052 0xe8c32744278242 0x228428187b10f7a 0x257c5aa84f9130e)))) (q (q (q (w 0x32c3cc85e70bd6 0xedc43c871502b2 0x123c0148427009e 0x13e21dbc1210f5e) (w 0x1e643208b551452 0xa4027887902b2 0xedc09087af091e 0x4843d7848f0a02)) (q (w 0x8542da85628243 0x1b940d8873c876f 0x84439644278f6e 0x1b6448089ca8423) (w 0x6c448086c88877 0xaba21dc43b035a 0x3f40cf42af973e 0x107c606456380f6))) (q (q (w 0x188c3da867f844e 0xf4443c87af1166 0x1ece57b84f88f5f 0x2dfa42ec8311425) (w 0x102425484890f66 0xf7c03f885d0f67 0x1fc587485d87ae 0x21e41eb885d07ba)) (q (w 0x28dc33b485d87a2 0x16d41e883d703a6 0x26a2459c3dd0b72 0x284c3d9892d1186) (w 0xf5c2da88b30052 0x1b641ee85b900de 0xa61e883df0e62 0x22ce0c5813d0965))))) (q (q (q (q (w 0x6ac4ec8c570df1 0x1b642dc806f1166 0xf7c50983d10e62 0x89c2b7854f07ba) (w 0x217401487b5083e 0xa61e888790f5e 0x1cf2063c2b1018d 0xfea2b7c6e500de)) (q (w 0x21aa3d7c3d103a6 0x2644509485d8bee 0x9de13b83ca90d7 0x98c31e82050865) (w 0x27fc2ca8a5f1842 0x14509892d087e 0x40c19783dd07ae 0x2bc459c840b06a6))) (q (q (w 0x9c22a435390d6 0x1fca017c353005e 0x30f431187a30cd2 0x23843f04353802a) (w 0x1541ee87ae8867 0x15dc58547af87ae 0x20ac22b88ea90d7 0x32745a8862a9167)) (q (w 0xa42db88b306a6 0xbc26f8005000e 0x5429983dd0b72 0x109c53d435387ae) (w 0x126c273873d0e06 0x5459c84df08fe 0x113402a806b03a6 0x1fc435808b0b72)))) (q (q (q (w 0x2fcc5bf8af707a2 0xf5c20f84550112 0x11fe33f8b0b0afa 0xcbc13182090181) (w 0x136c0f58af50882 0x1214269840d0c76 0x2dfc57b84f908fe 0x1fc044808b004a)) (q (w 0x11545f983d7089a 0x89c1e880050cfe 0x2c2c435857d083e 0xf441ef84248183) (w 0x89e03786ea83d7 0x11fe26980c1017d 0x2c0a26fc025121d 0x2e2315ca1308c2))) (q (q (w 0x14f402a87df0c46 0xf7401785b903d6 0x115c31583d7002a 0x3041e881d31426) (w 0x20a416140b988fe 0x52315c0c10172 0x188c28683d71752 0x30405c87af0c56)) (q (w 0x1ebc5518c3c8a1b 0x18ae19880c10172 0xfc41f682a511c9 0x1fc47e862a8c77) (w 0x1fc47e462b8a1a 0x1ebc1a98c3c8cff 0x1fc05c80c10cfe 0x1cda1a9c50d0c56)))))))) (q (q (q (q (q (q (q (w 0x1b7c47e8089018e 0x203c1e881d30cfe 0x1d6c06087dd0f82 0x16e405c847f06a6) (w 0x188c3d7450d87ba 0xd4c3ef850d0f9e 0x2e41ee85b908fe 0x117429e40c18182)) (q (w 0x4545f1889d0db2 0x30401487b70f62 0xf440e98007000a 0xba05cc0b908fe) (w 0x11fc05c81eb09b6 0x40c5f1889c805f 0x3061e889d88173 0x2921a3c3471249))) (q (q (w 0x2a441880d90956 0xd4e595805f04e2 0xc406c841709d5 0xd4c004821d069e) (w 0x2e41ef896f068e 0x684060807f0066 0xc6081802f07a2 0x19413e844302ed)) (q (w 0x1e7c14d83708173 0x1ac4b682570e6e 0x2e9427540c18b72 0x4544ce421d96a2) (w 0x207427784a3022b 0x40c10e4257805e 0xbc218831f04ae 0xb0c01881ea843b)))) (q (q (q (w 0x115c10e831f19d2 0x2eb2018c3d71426 0xc455c81f70bbe 0x1d1414741eb87ae) (w 0x48415d847701f2 0x202c2dc826300d6 0x74c4a7850f07ba 0x154018866d07a2)) (q (w 0x87c2a7824b07ae 0x3e60f58495175a 0x3e468382091801 0xf5c02a84950bce) (w 0xc40fb81eb05e2 0x7ae0fd859881f3 0x2e0410385e3065d 0x153c2ca86531a0e))) (q (q (w 0x125410f84f90bce 0x3e40f582f100aa 0x23a10ec03107ae 0xf741ef844d1062) (w 0x144c45084151186 0x16542cc8bad0aa2 0x3e40f5821d1572 0x5207cc3d70062)) (q (w 0x13c4c184550cde 0x253c450848109fe 0x2ae406d855116aa 0x7ae07c83d70cd6) (w 0x14c0278b8318c9 0x30210eca8309fe 0x146c287859d0d96 0x21c04280790a06))))) (q (q (q (q (w 0xfba060c0510b2a 0x299449085110752 0x310c1ac82b10362 0x21c09085b90182) (w 0x140c0e98079010a 0x95e4c884508183 0xf5c1e8821d0182 0x3e60f580f90183)) (q (w 0x14020f5cb4b0b29 0x2f3210ec0c9018a 0x8741eb803103f6 0x306060803181f2) (w 0x21fc027843117e5 0x253a13ec9830836 0x1154405840f1762 0x9f400a84b3009e))) (q (q (w 0x36c0608ab90aa2 0xf5c335821d0062 0x173a018c0f901be 0x25ba060c43d0886) (w 0x26141e88ca709ca 0x329c0c283d112de 0x3e61e887d112de 0x25ba13ec1a70d8d)) (q (w 0xa6e3e88ca70762 0x238213ec27d10f1 0x185451042b19a92 0x15ac1228bee8587) (w 0x18542b88222863f 0x16cc38785ed0c7e 0x1c4c31685b10e3a 0x1c3c27c848107b2)))) (q (q (q (w 0x185434082c30b66 0x88e39185030bda 0x1c6c11185750ced 0x1c8c31f86150d02) (w 0x295c2328b528447 0x2cec2a485d50902 0x1c8a1a3c5d115ce 0xf7438742c38586)) (q (w 0x23ec389434f8b66 0x15241a7871107b2 0x1c3c39186151066 0x16c438e85b70b66) (w 0x18543228346869f 0x1c742db85ed0c7e 0x88c161834f0b62 0x88e391863f0bda))) (q (q (w 0x446088810b0e19 0x22640a9815716f1 0x55428042c39302 0x4c24782c30222) (w 0x212431080bb0c4e 0x67a088c61b0632 0x1d020a4c14900ea 0x1402088c61b0222)) (q (w 0x2ec24782c30332 0xc6431380130c42 0xd1e5058b028587 0x6521a7c7191605) (w 0x2ea1a9cbe518de 0x15aa1b8c6210a9e 0xd3c2bb837119ea 0xfbe18c86270026)))))) (q (q (q (q (q (w 0xc1c2f384c1172d 0xb041a985fb19fe 0x15dc1a783ef058a 0x2ec18c86270026) (w 0xb5c5ef434f8c42 0x10642064353915e 0x17fc4ad8afb0b82 0xa641858c5d04be)) (q (w 0x317214cc439058a 0xa641f182d311ce 0x2b2c1a942998872 0x19c414c8a8d054e) (w 0x2ec18c86270026 0xd3c3a083670c42 0xdc415282c30c36 0x22843bc42998b72))) (q (q (w 0x188405d8299091e 0x4c1b88abb069e 0x317214cc3190c4e 0xa6416282c1165a) (w 0xc64313801306e2 0x186c1a786210176 0xa9e12583828533 0xc643138a830025)) (q (w 0x60a160c6210176 0x2b7214cc2c10532 0x189c00981bb09b6 0x2bda161c3191092) (w 0x134c3ef430b89ae 0x189c00986250586 0x1f7a1a7c3191092 0x1c741a784d30a72)))) (q (q (q (w 0x212431286650616 0x189c00985030532 0x98a14cc2c10632 0x167c61b85cb052e) (w 0x4b2160c46119fa 0x2a0c57b871d0586 0x212426b8b290fe6 0x2ec18c86270026)) (q (w 0x134c31287df0c42 0xc6442486270026 0x124c08589ea825b 0x260c044808503f6) (w 0x5260e581488217 0x21dc362866910f1 0x15a431a838e8587 0x2be21a7c9710982))) (q (q (w 0x98c4e982050c6a 0xd3c00584930b32 0xeec1df800e869f 0xd4e1ec8090801f) (w 0x32f21b8c0e51a85 0x357a1c1cc47130a 0x1a43dc8345038e 0x105e5098cc287df)) (q (w 0xcb420cc5390a06 0x1ee40e381d308de 0x1c141f787f500d2 0x74c41e877c8873) (w 0x30bc382445d80d2 0x105a23fc0690f72 0x244255cad708de 0x24226bc47f0a06))))) (q (q (q (q (w 0x135c25c409187ae 0x1a40e9877d0176 0x15428184aa8973 0x10e43fd847f0972) (w 0x1df404887930ce6 0x1a43dc8705038e 0x24604887928873 0x359223fc0690b09)) (q (w 0x204c03487b90672 0x11741f787fb00aa 0x1ee438281c703a6 0x10e4373877d00d2) (w 0x219c54582d887df 0x277c2bb827519fe 0x1ee419883450ff6 0x1df42da87ef00d2))) (q (q (w 0x74c22b881304eb 0x1a43dc8705038e 0xfbc3fa84390dce 0x71c0e9853d0efa) (w 0xb6603487b90e0a 0x11fc0188a330f25 0x1c140e381d305b2 0x1a43dc84390dce)) (q (w 0x74c6b142d98efa 0x1ee438286e70386 0xc433b43ef80d2 0xce413a84398f26) (w 0x74c05d846b07de 0x1f8c03487b90e0a 0xce421c427585b2 0x204c3dc81d30176)))) (q (q (q (w 0x74c13a87f50b66 0x1c1437381c30efa 0xfc213ac0690f72 0x1a43dc802103a6) (w 0x10e60ef8d5a87df 0x10e416c8aa50fc5 0xfbc15280b70ffa 0xb643f1802108fa)) (q (w 0xd2413a80690f72 0x1a43dc80210efa 0x9d419c809084eb 0x24603487b90e0a) (w 0x2444f184d515cd 0x105c25188308123 0x140213acad709f2 0x2d63af86bd016a))) (q (q (w 0x62c03583b30a5d 0x1e9c0a1813f0aa2 0x1e4c04880210fc6 0x1e405a42d98062) (w 0xb6444f806b00fe 0x2d601080310f26 0x146c2268a310b5d 0x14c413a840708d2)) (q (w 0x16dc05a8721008a 0x1df405d85b30cee 0x4d205ac06903a6 0x74c20c40bb83ae) (w 0x2443f180690042 0x2d43fa832d08de 0x2d6567895e8123 0x4d64ac813d0d3d))))))) (q (q (q (q (q (q (w 0x1b9c010877d08ce 0x16cc06342758122 0x1f243b282750fea 0x1ee401081d30fd2) (w 0x1df404886e700d2 0x1f243b280c684eb 0x840e9877d0fd2 0x24437380690f72)) (q (w 0x2c44884b28043 0x1144509887f011e 0x9d401085b50fde 0x86048817d0efa) (w 0x1a605984a10c19 0x861a98021019d 0x2d1a048c1e718b1 0x74c65c40b38486))) (q (q (w 0x13044c340c787ca 0x132c2328995089a 0x15cc3408c76819f 0x9d654f86768487) (w 0x1674570897909e1 0xd26606802085b3 0x27721a9c85d0041 0xece231845500c2)) (q (w 0x149c0a580810951 0x8f437f8ad307ca 0x328c140837c847b 0x166c176428185ca) (w 0x12a455a893887df 0x323431b848105ca 0x53c4c085010042 0xf3c37b83d10dea)))) (q (q (q (w 0xf3c50286f6882f 0x1bd4384867d0c6e 0x19f413a441987a2 0xd3c38342758e12) (w 0x9d456e861b0a9e 0xf4c1e886f50832 0x11bc43f4275879e 0x16d43818701069f)) (q (w 0xf4c37982750b66 0x123c18584f884eb 0x1bd430d87070c6e 0x10e65418aac8833) (w 0x9d222eca270041 0xf3c1e984390a36 0xd343814417882e 0x10e634186870e0e))) (q (q (w 0x32342eb85490285 0x2bf4157802105ca 0x146c1e1865d0bd6 0x2c9c20c841704ea) (w 0xf5437b86ef128e 0x1bd437f83d3079e 0x9d611e86f907a2 0x105e33e84390e11)) (q (w 0x1e2a20cc8f10041 0x1bfa21cc7910d0e 0x6cc3f24417882e 0x1b9223fc7410dd2) (w 0x1e42255c6eb0cf6 0x74c1e887970cf6 0x328433e876a8973 0x1d0c33d873c8997))))) (q (q (q (q (w 0x1e44340879489af 0x1fca275c1d307a2 0x1c1a277c7df0cfa 0x79c278c7090cf2) (w 0x1b7a286c1d3118e 0x74a293c6eb0cfa 0x19f43cb4417882e 0x15a60e983d10f16)) (q (w 0x1e522b5c9e30939 0x27922bac7970cf2 0x25542ba458590ba 0xf44332801d0a1a) (w 0x2a92286c1d303aa 0x148401d45af83d2 0xee0e984730a8e 0x14860e983d10ae9))) (q (q (w 0x13f22bac3d50039 0x19f43d545cf8a1e 0x19f438d45d58f3e 0x19e43f845df8e4a) (w 0x11ac55245e38fe6 0x18ae23584508c1b 0x349a2f4c5e90041 0x18b60e983c1077a)) (q (w 0x18de3d286870f3d 0x19be38f86870e35 0x19ce4f786871941 0x19f6465813d110d) (w 0x19fe255806f09ad 0x1bc36f86870add 0x1a1c3f6456f862a 0x15bc6a046838fbe)))) (q (q (q (w 0xf54396456f8cde 0xf041de86b68cdf 0x6ac1b8468783a6 0x39433f818c8d7b) (w 0xf5426b84ab0356 0x1eaa255c4b903a6 0x247a33dc7a50cf6 0x19ec25586751966)) (q (w 0x74c1ea84d7079e 0x24aa255c8d30972 0x26dc25544b98786 0x19944d344ab845e) (w 0x1bbc24e8d428cf7 0x6841e880cf0d92 0x12ac0e981d503d2 0x155c2a985d68d8f))) (q (q (w 0xb8c57389a28aa7 0x134c0e983d109ba 0x19fc42d84d68aaf 0x7a40d0855709af) (w 0x12ac11781d303aa 0x27c44d145578d8e 0xfdc26e85850aa2 0x7a40d0855709ae)) (q (w 0x12ac11781d303aa 0x35043c1422f8d8e 0x1c4439689c105d6 0x68413f83d1045e) (w 0x74c0ea81e103d2 0x1af446f422f8956 0x148464781d305ae 0xb5c64b88de87ef)))))) (q (q (q (q (q (w 0x323c0e98667054a 0x74c1ea801d0c1a 0x72255c22f191e 0x7a40ea88df06e2) (w 0x148427884ab0342 0x34ba255c22f03a6 0x7840b184eb119e 0x135e0e983fd0342)) (q (w 0xd9c26b830f1375 0x244a26bc1d3077a 0xef426b83cf14d6 0x29ac69544d783a6) (w 0x1a0438144dd8686 0x135c3838a6b0aaf 0x74c1de822f09ba 0x154447f896089af))) (q (q (w 0x2aac5b68b931106 0x1a043818b410b3a 0x74c1de822f0e0e 0x147628e8aaa8b0b) (w 0x143c255460d8956 0x19744ca8cd48cff 0x8bc33f89cd12e6 0x183454a81e9077a)) (q (w 0x74c25584d704fe 0xf541fb801c8957 0x135e11784f103a6 0xf544768b690039) (w 0x14840e98665079e 0xc442e5460d8042 0x23042e5431189ae 0x23b226bc6790b6e)))) (q (q (q (w 0x4c07488c51922 0xfdc00e81d515d6 0x148419f81d307a2 0x135c010822f09e2) (w 0x8542f18a5f0622 0x4a074c22f0a42 0x74c1e88aeb089e 0x1142188c521067e)) (q (w 0xfde03585b71182 0xc44227c3cf11d9 0x74c5748b9f0042 0x7418e818c8623) (w 0xc440d081d50a1a 0xcfc10a85e303a6 0xfdc11784f10a42 0x25fc61f43118cf2))) (q (q (w 0x2a921fbcc0f0a9e 0x2a1226bc5bf0b82 0xfdc30643998732 0x83419f80e90622) (w 0x148410a85e309e2 0x3a628e822f0956 0x8341cc897d15d1 0x12ac29082150bc6)) (q (w 0x72188c22f0a3a 0xc440d081d510b6 0x147429084f103a6 0x1ac3154311845e) (w 0x32cc22743118622 0x7840ea8723003a 0x14840e9831109ae 0x8bc28e80e909e2))))) (q (q (q (q (w 0x7418d89e68623 0x7840ea850d0e46 0xc6e29081d30342 0x2e341fe85c50a8d) (w 0x255439183310776 0x8bc0e986651966 0x14840e9857505ca 0xb9418d822f09e2)) (q (w 0x842bc83cf11da 0x148410a85e314be 0x171a18dc22f03a6 0x12ac28e831b08d6) (w 0x2432074c0e90622 0x34ac07286a9196a 0x1614175891307aa 0x3a464784eb0d0e))) (q (q (w 0x197a074c22f03a6 0x3a435b85a50a1e 0x58a188c22f0d0e 0xc4464d82cd0782) (w 0x2682188c0e903a6 0x323c39f82cd0b42 0x8bc0e980e90622 0x74c23e85ae81d3)) (q (w 0xf5435e801c8623 0xc4446f84f10a42 0x323c07481d305a6 0x1af426e401d845e) (w 0x1c1a188c22f003a 0x38452a431b8aae 0x23540f484b90076 0x13ac18d82050622)))) (q (q (q (w 0x74c074801d1602 0x27a41b84311845e 0xc6c1ea86a91a56 0xc4416884eb11aa) (w 0x3a400e8b01045e 0xdc4695431183a6 0xc6c46a81b707aa 0xc441e1890d09d6)) (q (w 0x3a400e8b01045e 0x2e7c20c41b783a6 0x6dc0f4803b0cfa 0x13ac18883950786) (w 0x74c1758b011226 0x740748205045e 0xf3c65989128077 0x13ac0e983d51a56))) (q (q (w 0x6dc36e890c836f 0x6de117801d03a6 0x7a6238804907d1 0xec0f481b70635) (w 0x7611780e9003a 0x74c00e8a0f191d 0x74c0f383828077 0x278a01dc03b003a)) (q (w 0x139c01d40e98b3e 0x2644516401d803a 0x136c31a857f0cb2 0x742f98af10b46) (w 0xec64e8a088077 0xf3c578835f0ce6 0x742f9827f03a6 0xf0415d83fc8077))))))))) (q (q (q (q (q (q (q (q (w 0xec1de8b5e836f 0x17cc57885a3036e 0xee0e9835f003a 0x136c01d823515e1) (w 0x18dc2b783148077 0x6841e783d5003a 0x74c01d81d903c6 0x149c2d485de836f)) (q (w 0x6dc1a686a50baa 0xec0d081e303b2 0x74c1e783d5003a 0x1bc23785268077) (w 0x25a418a41b7803a 0x74c20b83d10872 0x2af457c41e3803a 0x8417281e30d06))) (q (q (w 0x2d142f586350bee 0x9fc33286630ce6 0xf541e786370be6 0xec0e983d10872) (w 0x168c4c741e3803a 0x18f432d865d086a 0x74c1ab83bd0c0a 0x7a6155863c83cf)) (q (w 0x194c0108a2f0b21 0x198c0f485eb0bee 0xf4421c86370cca 0x17cc0f381e306ba) (w 0x7a60e983cf003a 0x19943318abd0b21 0x10e41e7863705ca 0x8be0e983d1003a)))) (q (q (q (w 0x8411785a302f1 0x17cc2f584ad0bee 0x820bcc1e9003a 0xb7c172822f90d2) (w 0x103410a84a30652 0x10d42bf85a30d06 0x7a40bc863d0cb2 0x3940f381e306ba)) (q (w 0x10e42f98637062a 0xf3c1ea83d10cca 0x7401d841703a6 0x33fc4d384ee82f3) (w 0x192c17284cb06ae 0x3942ea86650042 0xd342b483d50d4a 0x168400e803b082e))) (q (q (w 0x78e0e983cf02f2 0x111431e835d0995 0x16fc59b41e783a6 0x2c0c0f182af03ce) (w 0x5e41a685a10b3e 0x2c9a0f1c01d03a6 0x2f5a0f3c1a115a2 0x8542a486670cca)) (q (w 0xf441c7854f09de 0x74c0bc834d0ad2 0x324c31e41e9803a 0xb9433d42ab83a6) (w 0x15dc0f484ef0042 0xf3c2ea81e30556 0x15a41ea86a501ca 0x105c0e98179069a))))) (q (q (q (q (w 0x6320f1c01d0076 0x171c1fa81b703ce 0xf5435280e50b92 0x7420b856903a6) (w 0x8542b684ee836f 0x10ac6788291041a 0xaa420682a50b86 0x12b431a81b70b3e)) (q (w 0xd342b481e30c72 0x74c333803b02f2 0x2044464403b803a 0xa9433383430b2a) (w 0x16740b182d70eae 0x74c4658b010c5a 0x5e600e803b118e 0xec4638b411195))) (q (q (w 0x2f5c4ed41b7803a 0x1674333866514a6 0x236c10a88cb118e 0xf4400e803b11a2) (w 0x5e40db854903a6 0x58c5b68d2883c7 0x5e40db855103c6 0xec46588c70b3a)) (q (w 0x29d200ec1d3003a 0x74686403b819e 0x5e645e801d83a6 0x1f420dbc01d0ced) (w 0x78e65381d38762 0x25ba0f3c01d1409 0x8f437c41e992ea 0x1b8c0d887b48557)))) (q (q (q (w 0x1b340d686c885d7 0x70c0d886ee8623 0xe7447843118622 0x2b1430089d2862b) (w 0xb9419983508637 0x7423d42338466 0xd3645b80208687 0x169a1a8c01d0efd)) (q (w 0x7441343718a9e 0xe3e00e89488707 0x821ccc48f0041 0x17ec01042ef85de) (w 0xfde2ff802087d3 0x8220bc5e50041 0x153c01044198bce 0x10d62e8860a8857))) (q (q (w 0xfc221cc5dd0041 0x741f543f1803a 0x113e00e853c87d7 0x8223dc01d0a71) (w 0x17f4010448f8bee 0x12b600e86308957 0x18ba265c01d0c65 0x122401044d7803a)) (q (w 0x123624680208913 0x8224bc5d1092d 0x124c0104495892a 0x137600e86508927) (w 0xbea275c01d0c99 0x174417b42fb8ba2 0x13be2fc802085ef 0xfb2178c2f10041)))))) (q (q (q (q (q (w 0x260401043ed803a 0x14362e8855089e3 0x82290ca390041 0x20bc0104527903e) (w 0x14f652f80208a73 0x822a7c5d115c9 0x17444fb45519406 0x15a600e8b8e8aaf)) (q (w 0x822b7cb790041 0x64c01045759776 0x161600e8be08327 0x822d2c5d11829) (w 0x305c01045a796ea 0x16be2e88a588b53 0x822dbcc890041 0x174407a45bf9492))) (q (q (w 0x86e10d802081eb 0x2b9a171c2e30041 0x2e0c01045c38ba2 0x177661a80208bab) (w 0x20e212dc25b0041 0x17441cb45df803a 0x178e00e89ec872f 0x822f2c5d11771)) (q (w 0x7434545e793a6 0x17de2e88ab88be7 0x29422fcccd70041 0x17443ce45fb8ba2) (w 0x17fe2e88ce88bfb 0x8210fc21f0041 0x74011425f84be 0x18062e888168047)))) (q (q (q (w 0x2a82302c8510041 0x1744587460b8ba2 0x15062e885408c1b 0x34ea316ca350041) (w 0x2a0c010462f8ba2 0x18ce2e8864a8c63 0x6a128c5d104a1 0x1744356401b803a)) (q (w 0x18e600e89408c6f 0x2e1231ecc0f0041 0x1114010464b803a 0x19362e88b38888b) (w 0x1d7221bc01d086d 0x174435046518ba2 0x91e2e882468ca7 0x1dc222cc5d108b1))) (q (q (w 0x17442594659803a 0x196e2e88a008967 0x82331c99f0041 0x1240104665916a) (w 0x199e47380208093 0x27ea339cbaf0041 0x7448246778ba2 0x19ee00e8a788cf3)) (q (w 0x82022c5d10089 0x174450442f385e6 0x19fe44680208cfb 0x821c5c38b0041) (w 0xabc0104681949e 0x42e0858020855f 0x126a090c1210041 0x741fd449b803a))))) (q (q (q (q (w 0x1a62e8806887f7 0x8200ec01d0c75 0x17443eb463b8f66 0x1a0e5b680208ba3) (w 0x8218dc31b0041 0x75c46c402186e2 0xdc630a81b683af 0x1762343c62f036d)) (q (w 0x187c0db45d9840e 0x1a86281847a8d17 0x661e180190695 0x1e2a352cba10d0d) (w 0xf6c39646a98d42 0x11ec3c546ad8352 0x1af62cd84ea8d6f 0x1e54363cba1139d))) (q (q (w 0x61c1c48b028d93 0x134c37a878b0376 0x20aa365c71109b6 0x10141a0445b88b6) (w 0xf3c3c8878508b6 0x1e1c3a3878d0ba2 0x141c28287970f2a 0x16e4388847b0a12)) (q (w 0x1c4435686cb07b2 0x1b241c487968683 0x1b2c1a0878b132a 0x101c26985568683) (w 0x9b435f44058816 0x1aa44ad865f0792 0x7042d183e50682 0x1e5c38884050f16)))) (q (q (q (w 0x7940e083ec880b 0x265458188210f16 0x1e0c388839b07ca 0x2664388445b8682) (w 0x1b22282c45b080a 0x1014282878b09a6 0x18bc1a8440588b6 0x1e0c5d084d308b7)) (q (w 0x101c27a45058682 0xd0433b86a489eb 0xd041e9867c8a0f 0x141c58184050f0a) (w 0x1e2c38881bb030e 0x14245d341878a0a 0x1bd426d845a8377 0x2e841a08783030e))) (q (q (w 0xd06326895e830f 0x1e12202c503030e 0x19ba22dc72d07aa 0x1c4423d85058352) (w 0x2ac43c24507880a 0x101620287110a0e 0xd02283c8bf0da9 0x61c202878b0a1e)) (q (w 0x7540e881e4880b 0x10141c1879683a3 0x2e840c380130c3e 0x75602b83fc830f) (w 0x1b54544813d09f5 0x187c25d84810cea 0x4c65285230dea 0x1e5426989e509ce))))))) (q (q (q (q (q (q (w 0xe0e39681870d8e 0xe0c3cb865113c9 0x31d4022440589a6 0xf0c4dd44fb8a4a) (w 0x29f40d087850ca6 0x120427e813d0312 0x1cb40098ca513ea 0x10143ca86f50a4a)) (q (w 0x155e0c383830f2e 0x151c0f086850f09 0x1e542928ba10a82 0x155c20284fb0c5e) (w 0x10160c383830f2e 0x101427381db01e9 0x3d60c383830f2e 0x61c1c1c14b13c1))) (q (q (w 0x22144af40f581ea 0x18fc0a88797080b 0x1ada27dc187008a 0x7522a0c50301ea) (w 0x6d437a878506be 0xdc05e4547835e 0x5bc1dd8bb50126 0x151c37a87850daa)) (q (w 0x15040d781b50366 0x1cb407a878b030e 0x13ec5d086871322 0x18441880bc89f7) (w 0x2ed401b8af109c2 0x6a4388835f07fa 0x2f60d083d50e5a 0x13860d781c708b5)))) (q (q (q (w 0x1bd4270850f0f15 0x141e283878a8a83 0x141a2a3c1c1037a 0x1e1433781a9034a) (w 0x15062a085078a8e 0x67c054805902c1 0x150428d87108a8f 0x3545db8b2a8a83)) (q (w 0x641a580930266 0x1e141e181d506aa 0x22fc2a081a11a6e 0x2ddc28f87488033) (w 0x26604c807500f6 0x147e04c8129033d 0x147e28f816701c1 0x5845c8823f0275))) (q (q (w 0x5ec3ec83c5078e 0xf1e04c80a70a3e 0x5840cf816901c1 0x26604c83c700b2) (w 0x4ec32e823f14d1 0x1640b2816902c2 0xf5405680a90a8e 0x2e4204cc0810132)) (q (w 0xdc5bb88971252 0x68400c80990066 0x141c38840198a82 0x68c22d40198032) (w 0x6437a87110372 0x71c1c1878a8133 0x6437a83d50f0a 0x12e43c243c78132))))) (q (q (q (q (w 0x1cb40d781ad0f16 0x6437a8099078e 0x4dc60940198342 0x1bd43c581d513c6) (w 0x8440d581b30786 0x6436a81a10e5a 0x6f422d409990b2 0x1b5404c8711034a)) (q (w 0x14143c540198032 0x1e2c0c286d48133 0x68c0d481a50dea 0x61638883d50e5a) (w 0x150a04cc0990e21 0x68c37a81851322 0x26438883d50e5a 0xec437a40998342))) (q (q (w 0x1e2c0de86d50372 0x1c4404c87850382 0x34dc02b87848133 0x15e0d0813b02c2) (w 0x24c2a38d370f09 0x278c02b80d702ca 0x2a4056806100b2 0x34da02bc0990342)) (q (w 0xff43a487850ac6 0x6840b5816501aa 0x31aa0b2c09900b2 0x128c3c283fd02d2) (w 0x10c40b0840d1a6e 0x11040d081650276 0x278c051809900b2 0xeec04940a38882)))) (q (q (q (w 0x34dc3ec816082d3 0x264405281690f0a 0x61604c81a10276 0x68e13883db0795) (w 0x2640d0899102ed 0x1e1469b81a30296 0x2ecc0c280d70126 0x68402b80a3014e)) (q (w 0x1d2202bc0990032 0x20c203dc07500f6 0x1d220c2c09901b2 0x4ec02780c5004a) (w 0x684051818512ee 0x278a051c0570132 0x5a424341858fb6 0x5a604c81a1015e))) (q (q (w 0x25c1fe816f09f9 0x61469b878502d2 0x5843a480c9018a 0x4ec01280a30132) (w 0x13c204bc0570342 0x13c08d817309f6 0x25c005807500b2 0x2640d0813b004a)) (q (w 0x2ecc69b402580ae 0x264049878500eb 0x1844f18164812f 0x28c04c81a1015e) (w 0x35c04b40a3804a 0x35403d80a30132 0x9604c8057004a 0x24c5da812702f5)))))) (q (q (q (q (q (w 0x2640d0835506b6 0xda416d4057826e 0x75a04bc0a70152 0xf8404b807b028e) (w 0x15c3c288f51a6e 0x133c26d882100c2 0x4dc04c81a109aa 0xc3413b40a3804a)) (q (w 0x51c0cf8487076a 0x49e09b813107b6 0x1d2065c0cb0831 0x26400c81a1024e) (w 0x2e4203ac785004a 0x2bc0bd823f061a 0x19d4239852311ea 0x49e20580990342))) (q (q (w 0x25c4c882710149 0xf8403d80a70152 0x102c03a81271a6e 0x9409b80990342) (w 0x29cc0db40758f0a 0x34dc42383db012f 0x1d4052c9e315e2 0x1e140518ba10032)) (q (w 0x1d403080a480eb 0x2e8404c80190f0a 0x17c02b40758146 0x9404c80750696) (w 0x9e4224840c804b 0x140c0b9817701b2 0x13c202bc0990342 0x643cb83951136)))) (q (q (q (w 0x1d2402880b880eb 0x5c406c80d5081a 0x2902051c0990342 0x5cc03ac21900ea) (w 0x34dc03d80f701aa 0x28c5da878506c6 0x2640d0820900ae 0x3dc03a40578f2a)) (q (w 0x140c3c28d3700f6 0x121c0b9830d0776 0x68402b8b9101ae 0xff202bc7950132) (w 0x34dc3c28bb50272 0x2640d0805716ee 0x27401b80330072 0x15e01280950136))) (q (q (w 0x2ddc06a8af702e5 0x2f43c28d3700f6 0x2640d0878b00ae 0x25404d80330072) (w 0x15e04c8bb3004a 0x26203ac30d06c5 0x4bc0cf407b9766 0x2ed43c28d3716ee)) (q (w 0xdc01980990342 0x25603d8057004a 0x67c09282f502c1 0xcc04c81a116ee) (w 0x15e04a8057004a 0x9401c8af70131 0x4cc04983fc8137 0x24e04c81a101ae))))) (q (q (q (q (w 0x17c050834b07f9 0x1e14049809b02f6 0x1ec04a80571a6e 0x9604c81a1004a) (w 0x1cb40d980910f15 0x15e01286d507aa 0x1e140e48c590f15 0x9436a81a100ae)) (q (w 0x7245b8878a80af 0x9436a80990f0a 0x6cc337407b80ae 0x15c03d8b710f16) (w 0x9601286d50132 0x26441b867502f1 0x162453940579742 0x15e04c801900ae))) (q (q (w 0x1b540d581c308b5 0x15e01286f500ae 0x1bd402b84e10f15 0x17d40db4025804a) (w 0x19744b98cd480af 0x1cb203dc1e10786 0x13e442c848101ce 0x1e5403d87850d0a)) (q (w 0x25c28880130dea 0x34143cb407b8b12 0x7941b68783004a 0x7844c640938f0a) (w 0x14442c48093012b 0x31b404a407b80f6 0x265422f887e8127 0x1ec4238849012b)))) (q (q (q (w 0x2e6c3b6407b9742 0x2661ca8162812f 0x139c269849d0c21 0x2e341c1872d004a) (w 0x76c499409b89c6 0x1b5203dc07b013b 0x26c03d40a1926e 0x212426985f480f7)) (q (w 0x16a413886568137 0xe9462d40a38cc6 0x72052c7a90f3e 0x11ec18c87b11146) (w 0xb341358273037e 0x16ac1028209059e 0x2b04287851b0a06 0x128200ec8a10b56))) (q (q (w 0x14e400e865f125a 0x762d580a30b56 0x171a051c055036d 0x16ac45085811322) (w 0x2e631a85c8814f 0x2e205ec13d11e1 0x29c32f810f04e2 0x17ac26b40a78b56)) (q (w 0x43e45280128173 0x7600e80a70ba1 0x29e3dd89c50e45 0x1e7a092ca450f75) (w 0x49e3cc87130382 0x192a097c5710995 0xe54431413188ae 0x2b1c16b818282c3)))))))) (q (q (q (q (q (q (q (w 0x6cc008416592de 0x146c0b2416990f6 0x5be24d873c82cb 0x16e40b9c5b30685) (w 0x5de2ff87e107a6 0x146c0be850f128d 0x68e2d9886c82f3 0x299a0dcc3df0049)) (q (w 0x2f0c3d841bd838e 0x146c28782ab037a 0x70e5798736837b 0x5e428d850f07aa) (w 0x6f64558179837a 0xf4400c81a902ed 0x190c0b94177879e 0x1c4c38f8d0d03ab))) (q (q (w 0xf3c1e8801902ee 0x5be305816e82ef 0x5dc1e783d30b72 0xf4400c862102ca) (w 0x1c7200cc1bd12de 0x6f63ef87b50382 0x75e2b7862d09e1 0x140c01289af0d6d)) (q (w 0x279c38841db8c62 0x41c5d6874883c3 0x61c28c84071426 0x84622b844e830f) (w 0x113c22b818712bd 0x3d607a878b004a 0x4ea0c3c6bb10f1 0x26243de4035806a)))) (q (q (q (w 0x16c40db423f8752 0x9c60e4853e84d7 0x21ea139c927036d 0x12bc03c82779422) (w 0x16d42618272859f 0x2342dc80310e76 0x12cc626408d8192 0x23426180c9032e)) (q (w 0x65e2da81b6811b 0x1cd424080df0975 0x229c25d4273924e 0x120406f8119005e) (w 0x115208cc0c90e6a 0x12fc207808d811a 0xb6e39a848101be 0xf742dc884d0d99))) (q (q (w 0x1c2c1cd87370c8e 0x9cc0468415020e 0xf5c39783d10e62 0x2192046c1190ac2) (w 0x1224046807980f2 0xb6c61c81190ac2 0x40c16d88a718f6 0x23626180c90232)) (q (w 0x46606f8b7d0319 0x11b40714273811a 0x38e2128ca70622 0x9f443d8bb30021) (w 0x6d40d880e30206 0xf44064802904e6 0x1152071c4c3011a 0xf4407c8933059e))))) (q (q (q (q (w 0x35ac08c81a1000a 0x38c26180c9011a 0x40e53684a881c7 0x24f4257411989ee) (w 0x41c2888429085e 0xf4408c81a101f2 0x53c14d818881f3 0xf4407c84ff027a)) (q (w 0x3e6071808d01be 0x12fa083c1b50f6d 0x21bc0ff8119964a 0x125a139c2030402) (w 0x7fc161866516a2 0x2f6213ec2030402 0x1d342dc827d032a 0x6d413983d707ba))) (q (q (w 0x103c1e8848110f6 0x2a3c63d81fb0052 0x38c263802d01f2 0x46406f80c9011a) (w 0x7fc43782010406 0x103c263802d01f2 0x32424080df01c6 0x8fc1d48798811b)) (q (w 0x46c0168a1681c7 0x2efa016c08d0192 0x1ac2046c40b094a 0x6bc37b40c982d2) (w 0x24b426f40f98e5e 0xb6261802c8233 0x674254419587be 0x1152016c02d0332)))) (q (q (q (w 0x76446c4199898a 0x4a40a7882100b6 0xf4400281170236 0x45e0a7817080b7) (w 0x313a08dc045036d 0x6762dc81298b6a 0x15720ecc3d70f0d 0x9ce3df823f81e2)) (q (w 0x9f620084031349 0x1efa161c3db0e65 0x186c31387cb068e 0xbd6505882085b7) (w 0x5d2186c3e10e65 0x9f21a3caf7029a 0xa9404c427d8c7e 0x26619d83f113ae))) (q (q (w 0x10ac1a5cacf055d 0xea65a889fc86c7 0xd9c1b180451295 0xb6e16d84010806) (w 0xb6c1dac3d90f35 0x1ca417a87be85b7 0x4fc1cd80c70df6 0x1c5c0d383d90f36)) (q (w 0x252a063c7ad05b6 0xb6e20084030c86 0xd9c0a183d3018d 0x31e14c82db0856) (w 0x229438b81a90f81 0x10543df8af7130a 0x129449689fd10fe 0x12a428084ff00d6)))))) (q (q (q (q (q (w 0xea620d83a885eb 0x3c420f8b7d031d 0xea40ac87bf0d4e 0x1e6c17a813d02b6) (w 0x255c2ea40c7818e 0x16842ce842b0b4e 0xd8c31082da85eb 0x10041ff84b6878f)) (q (w 0xf1c1ed879a8853 0x2bda063c0c70e66 0xf1e1cc84f91326 0x18941f0823f0e65) (w 0x8fe3df80c70f8a 0x31e2217c3991795 0x2244160815d018a 0xe641e3850109f2))) (q (q (w 0xf64217c42f0863 0xb6a11fc23f07c2 0x31c11f87c50c4a 0xb6c3cd423f876a) (w 0x2e62b880b885b7 0xffc11f83b70ee5 0x31c3e286250806 0x100c1ff83b6818f)) (q (w 0xed63e28625047f 0xb0a1dbc80d0f95 0x16cc14883270302 0xcec06387c70566) (w 0x1f0445f86fa8303 0x6c40da81ad0db6 0x1b6c33a87c08883 0x1ccc0f481b1036a)))) (q (q (q (w 0x126c3e341b18f5a 0xacc22083f083d3 0xcec16180c70f8e 0x1f2c13e87cd0f96) (w 0xe243e6427d8c42 0x6dc139863f1606 0x188406387c70b66 0x1f12161c7730e66)) (q (w 0xf6c1614441847e 0x9f63b987ad04fa 0xb0e25483910ba9 0x22945ed841b0f7d) (w 0x6c4161806b100e 0x9f421587330632 0x19ac3b9844107b6 0x100c1ff880c8363))) (q (q (w 0x112606387c70587 0x1a442b8830309ad 0x1f0c106820f0c7a 0x6043b943038ea6) (w 0x99c12986a30606 0x1f1419d83670002 0x18f2000c7730892 0x4146820d025e)) (q (w 0x31c3e382b30b66 0x1f2c22487c50676 0x1f1c15983eb0ee6 0x1dcc3e5833b018e) (w 0x6c43e5833b07e2 0x1f1c3d682b30cd6 0x613e8773018e 0x31c3e3849b0ee5))))) (q (q (q (q (w 0x10841108348825f 0x98412c81f70d5e 0x1efc2ba82f30b32 0x4bc30d86270f96) (w 0x9f400083b50856 0xb6c000c3cf0ee6 0x6062158142825f 0x1f120d8c4d30f7d)) (q (w 0x4bc3b9823f0302 0x42c45d40018002 0x4b431086270f7e 0x22ea000c3190002) (w 0x189c3df810b8856 0x88618c812d0c42 0x8fe1cc8b55129d 0x4bc139810b0881))) (q (q (w 0x1dcc00087330442 0x4be1ec80018632 0xc32110c055076d 0x9ac3e2425984e6) (w 0xffc11080c70f8e 0x31c3e387c50806 0x100c2ed40c7825e 0x4bc16d42218802)) (q (w 0x10ac0eb8258825f 0x4063812f07b2 0x31a428040c78632 0xf844f584db0eea) (w 0x18943e280010632 0x1efc1cc861b0f96 0x606386210c4e 0x31e00083dd0f0d)))) (q (q (q (w 0x1e1c21583d713fd 0x4be2158adb0002 0xf5c3cd83ef0a79 0x4bc281850f0f9a) (w 0x43c383d10f5a 0x9661cd8862825f 0x4ba0ecc00103b1 0x4be000878707ba)) (q (w 0x2382139c2c30f89 0xf443d683d700aa 0x31c13987cb0ee6 0x9f60008787025e) (w 0x1f2c13e86230361 0x6c609787c504e6 0x6c43e3812f1661 0x1f1c2358a2484e7))) (q (q (w 0x1f3213ec12f0362 0x12d413e8ae103ce 0x1e6c06387730b6a 0x1e1c0d887c707ae) (w 0x9cc3e586170002 0x1efa097c12f0f8a 0x9aa097c12f0bf2 0x6c600087870062)) (q (w 0x43c383dd0301 0x6c43e281d904d7 0x87c06d81f68363 0x43c3842b0baa) (w 0x1f2c0008787005e 0x6c431187c50c32 0x1bf206dc7bf0f8e 0xf7c39981b51322))))))) (q (q (q (w 0x1eb427c8501027a 0x1f04000878707a2 0x36c097c399025e 0x41ef878681b7) (w 0x290c1358b368363 0x1e1c1eb80db025e 0x4be11080db8002 0x14341ee83d70285)) (q (w 0x886000878701b6 0x114436d846f03d1 0x6c4399806b00de 0x10544fe87c683d3) (w 0x13fc5a486890a2a 0x62c38b813d06d6 0x6d409781e91a82 0xf443d681b10e66))) (w 0x8843e080010f0e 0x25f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,548919),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,869298643206906003),(8,657604719695413264),(9,14362787926),(10,14362820694),(11,5030513005692432985316499193856031),(12,9335047883686570516513),(13,18278913346430690420807794767205490702),(14,139104395567159),(15,70427603630808318149271692),(16,136904701288562),(17,10335559712),(18,12214255649),(20,963870935370252352),(22,1728663),(23,16711606407),(24,1499259),(26,55616823422429918951276679),(29,1013393482733314071),(31,455612715245090992391564951686),(32,92369178402950),(34,102265118482547),(36,9335137992515979124850),(37,544755279439118145865691332752),(38,136905372786913),(42,16711630971),(43,1035945574254198894),(45,7121154867514808877195),(46,545000433682014264),(49,62871706577759590912499848),(52,626472622171486023923079970931),(54,67128488540726146973396103713404551202),(58,9150449855604658192552),(59,3894655970672827581642032573849633),(60,14228267147),(61,123707273224246),(70,527426233476221922196874985610),(72,123709823656089),(73,123709488111773),(74,15503990999),(75,100059182383134),(76,9335137935332045414432),(77,126458938179703),(78,15100780697),(80,450653700241579507636939178015),(81,136901680873582),(82,614085966415834529482385817658),(83,9335169499568207233057),(85,544965794837422121),(89,127006882013353),(90,1974498),(91,139104395854000),(92,1103510009931546680),(93,544756487922148345432622899340),(94,698121168188039223),(95,136904634540246),(96,1085495068377850032),(99,1433667),(100,67705675727151245697269793),(101,1098993768202395762),(103,1843415),(109,933955),(110,8523413693779313803398),(112,16980254908),(113,1135012671697158205),(115,553990588425560089),(116,132507057791129),(118,4353823447002319732755),(122,12214755382),(124,6862900447730471485473),(127,1121528812595151024),(128,968361341193633816),(129,84664543076374),(131,8855301908088200896543),(132,15168037003),(133,1040449723637809266),(134,1022435325195247754),(135,7896026148918587023374),(136,136347428249630),(137,11031603344631304355874),(138,118211594346631),(139,6936696433976766726283),(140,132505379463303),(141,837755850273480814),(144,105562713768000),(145,8486367043658990870592),(146,9150593972439249518625),(147,8265006138415385100321),(148,711631420736790558),(149,720663361889681553),(150,15436013623),(151,8264690849052101140527),(152,114905475375136),(154,7711639768576737665041),(160,117570471193471488694116358),(161,15168127150),(164,716158662482206859),(176,103908211294240),(177,139104395690160),(178,9335137991967364071457),(180,67705232996282978609143839),(182,121508719665298),(183,72542412077306790464053278),(185,549502384041549871),(187,626470203692589922369025613855),(188,139103053217825),(192,127006076682354),(193,16175046832),(194,8301741982983459602577),(195,58034195383254618657792033),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,6862891440529069260833),(201,1139522869333803122),(202,14161469591),(203,67078128984111),(204,14429642894),(205,139104395853993),(206,783713204232380446),(209,106110456291358),(216,1302595),(219,8188248174),(220,10670751777),(221,4612231017210728374301),(222,8486511185786510819361),(223,1008911880117420065),(225,8264852999535111446558),(226,1008911879848984609),(232,9150598470542459920441),(233,8301899611169642192929),(234,517976083514449967),(235,1017931725769457778),(236,1531971),(237,118209714733110),(238,66498041368780108440174737),(240,55011880442358691805782038),(241,1013415479879106593),(242,1116998272919207993),(243,68727396483131),(245,15839395979),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,23757373539),(264,14026547232),(267,1085494517279621265),(268,66800678634040638034854036),(269,1139547609687883890),(270,1237139),(271,124257096065138),(272,1884227),(273,9150287690829002579996),(274,127008761045127),(275,9297807599668830658575),(276,819750800968704134),(277,1035928528602734689),(278,1035927981531652230),(279,1139547609016713330),(280,4353927053985890902057),(281,20273059660432042119401636870020800558),(282,136905372647629),(283,16980517073),(286,1008889883777048600),(287,16980303986),(289,66528037625912),(291,139103321661555),(296,9335169526510873321587),(297,1342104577746755594),(299,1810574),(300,292766414593589277),(301,1080950779638833182),(303,1139528917520367730),(305,837765199746654346),(311,15168077992),(312,508960090381361169),(314,1008924524231794712),(315,67706930159792552986853409),(317,132506722246832),(320,302092128416821739677337133103),(321,132506721984657),(322,122406174417886809864421391),(324,4243021385370123362333),(325,34760712756848120325087279),(331,129756332171439),(332,132499137585207),(333,105563720744993),(334,11879440430),(337,1080987070703468686),(339,770182610449481754),(340,1121528813937164464),(341,1008911879848075288),(343,15503818866),(344,36876406899299996869713952),(346,508932599234945041),(347,1139543212379472041),(348,1135030265091162266),(349,1450157),(351,8855148803290908991518),(352,132504909987978),(356,131952066560054),(359,67706930159792553322397729),(362,67078129041473),(364,1139547061341569176),(369,1139547610426032242),(371,304564381902401096526481186848),(372,4538444013425616412704),(373,8486367044206531452959),(374,563009333223759931),(375,99517816004722),(376,100617327632498),(378,5030634340441927864129850441056370),(379,837769598330101875),(380,1139543212379463849),(381,837769598262722675),(384,127008022642835),(389,136904030478493),(392,711652313672458273),(394,4612203968122623287322),(397,9298276032864889249906),(399,9150666051479267647654),(400,117570471175457090184601610),(401,1085491220019675281),(405,102266997989522),(406,16174424203),(414,14430052505),(416,14765703283),(417,67077927714871),(419,7379544394185233825939),(420,127006881923186),(421,132506655146098),(422,129757875617906),(423,132506655056017),(424,64878904459323),(425,1139547608681250930),(428,1135009370343432208),(432,9335137963375833579550),(433,16175128690),(434,1116994424628682904),(436,132505379938449),(438,16980386007),(440,67078330409070),(443,9150404801458388541468),(445,211686226661654545),(449,15100797085),(452,16980222139),(453,1139527816330846322),(455,67078330368055),(457,8855148785696508166158),(459,136353804116083),(460,14430134386),(464,247607957310063223079140941863),(466,9150449853955188408377),(467,4464621008333423632416),(468,16175128791),(471,9334903784441547784225),(472,15100747921),(473,7563885732483159957646),(476,1008902534402867233),(483,132505580839026),(500,136905640812658),(501,35738154893360),(502,35738154893344),(504,35737886392352),(507,139104664068210),(509,1080990366084055158),(514,2072730),(520,282270278373146871828672757766),(521,8486511167094544711713),(523,134155586650226),(524,134154512908402),(530,1008911880251703329),(531,8855301933380123099169),(532,7919558723),(533,15504007282),(535,1085485720179818610),(536,8892299031809581367410),(537,72543813867726804529717295),(538,1135043461982617715),(539,5682128652790724296726),(540,134705409843314),(541,72846082531392026856136735),(546,1121523863517569138),(547,78617161973782),(551,6510215200),(556,1134990677236408344),(558,124259243802738),(562,15101231313),(568,9335169526510873321641),(569,123709286916241),(570,72845344589573134576918664),(571,9335169526511208628397),(572,14765236363),(573,6510313504),(575,9150593953747551846433),(580,14295916658),(582,117112149532786),(583,139104933027954),(585,118211661160562),(586,14161174642),(588,80274080784430),(589,67078129066031),(590,963870386419859479),(591,132506654679185),(595,2007253),(596,1261710),(597,139104664330354),(598,66528373276728),(599,1008911880251637793),(601,117658080133235),(603,64877025181766),(605,64877025181718),(606,47833453879327),(607,531472590289027094),(619,545000433883349048),(622,563017030879117372),(629,563017031416119356),(630,1135009371148738588),(631,136905641074802),(632,14429667442),(633,123709823385745),(634,136354475909272),(645,1843421),(646,15436898419),(654,139104395993269),(656,1139547610761887858),(659,127558852591730),(662,4464621029226963279927),(663,436881601528569878),(664,13423304861),(666,563017031550353505),(667,80274080784414),(668,139104060350578),(669,1035927981531652239),(670,15839584370),(674,1139543211641249949),(677,23757471843),(678,562985691509096496),(679,120960642089075),(680,12550561906),(681,549504033443586098),(685,8855121781696299016225),(689,5903674260600472608903),(691,124807925784691),(692,63229301415995),(693,8301998715651956654103),(705,16174669969),(706,292766414593564689),(708,15101026461),(709,136355080093864),(711,13758734506),(713,14362001441),(715,563014832191553595),(722,9297807598024261525520),(723,9298276030114096889970),(724,1139547610761625714),(726,116006396289094),(727,9298280536463375671411),(731,118208976740466),(732,1425454),(733,76169041809058652980764698),(734,36876591438807673852067872),(735,1139547610761724018),(737,123709421101171),(743,139103322128538),(744,139104865886323),(746,15503540338),(748,9335174029561080242357),(750,1121523312553697394),(751,74960116142554318387806238),(752,4243142982560129671199),(753,67078330368103),(754,136354877857907),(755,134155922456690),(756,124258908258418),(759,644062579161038879),(761,72544035336753077768110198),(762,126458199982199),(763,138550948356211),(764,15101255794),(765,1139543209829310579),(766,1135024763170676851),(767,1008908579367706720),(768,130306490867827),(769,139104932765884),(770,9150670508343744839794),(771,1080987063321100335),(772,67078330392679),(773,837756400364838942),(774,837765197733093491),(775,563016481458937915),(788,563016481592983602),(789,16175079566),(791,136351656632435),(792,14765711474),(793,1121528811319795827),(795,1013431424676487283),(796,292766415130460189),(797,7859150731801909059698),(798,127558852329586),(803,711654509541597217),(804,37783470306985980824322080),(807,4612235521360111829052),(810,1135033562417815654),(812,76171181775474298347446304),(813,112712425103475),(816,13423075485),(819,1139531664957284466),(820,4612194960923368480800),(823,106115086336030),(825,1139531664151781490),(827,837769594504372278),(828,72845455270016133740003384),(829,9150593966940214902880),(831,136904365637746),(832,127003996086386),(833,1139540460714762354),(837,67077927714903),(838,14351864145614343323654),(839,126458199654534),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,594266230811238884687697133593),(845,644062577617526809),(847,211686776753045521),(848,14831853600),(851,80273610948675),(856,711649014735487006),(857,806238351946498182),(858,1085497268072095913),(860,58035154348193384763744282),(862,1067421839351775292),(863,16980222122),(865,463901001410535438),(866,1080944184179867760),(872,544971292731129894),(873,16174424206),(888,64986551913254707258335368),(902,1116972981198831736),(908,1121528813870227632),(916,391843406298734618),(917,16711950557),(932,819735405792378934),(934,837749804301860922),(936,127558852731046),(938,508942495175229478),(940,139104395993248),(945,14765621448),(947,9150422813657874776121),(948,8892285521011907362985),(949,1135006073687965820),(951,15503581319),(954,14429839495),(955,14429708435),(957,8375353294700285845542),(960,66497856887830221931356300),(964,869298093518168209),(1000,864778000343892001),(1001,132506722246871),(1024,8855446057364291846193),(1025,1080969473349263407),(1026,531485236149411907),(1027,127008760782983),(1028,1163345),(1029,1646734),(1030,544997684231815238),(1031,131956831797359),(1034,35667370426252419142180911),(1036,13758505102),(1037,13758750865),(1040,14430077081),(1041,869296444452053127),(1042,292764214429425678),(1045,62128917184544),(1046,463901001343385614),(1048,14228791441),(1050,74961887183172657987985472),(1051,123709487816849),(1053,810742502202146832),(1055,1302574),(1056,126458199482487),(1057,136354878636151),(1058,562985691509030944),(1060,136354878374007),(1061,463901001544753174),(1063,123708346867854),(1065,1135043461982691513),(1066,4612122903329330561056),(1067,1802267),(1068,16979845277),(1071,116006396289046),(1072,139104596893867),(1073,35738154827808),(1074,14228267150),(1075,139104396050640),(1078,12952387614),(1080,774713154689261711),(1081,132506990280849),(1082,86322065752122),(1083,1134987379708313724),(1084,864771402066083904),(1085,1008886590141939808),(1086,9799024774),(1087,15503909072),(1088,7084369466306188484638),(1090,16980222106),(1092,121510464561305),(1093,1116992773615968284),(1095,16175079622),(1097,1040432129505370247),(1098,85221747982367),(1099,76472675437228434505547921),(1101,563016481593065532),(1102,118211728253063),(1104,16980353224),(1105,9150593972441799458873),(1106,391843406298734606),(1107,1117010365936230430),(1108,2028404386284037923462673126735878),(1110,864778549428609088),(1112,1117015865843179616),(1116,9150301218122102784120),(1119,139103321661585),(1121,15906537614),(1126,1139543210634641553),(1131,864778000343506977),(1134,132505111175335),(1136,549504033309073455),(1137,8486340030308973068315),(1140,1135039063399211180),(1144,517946946456313882),(1145,1135039059975954544),(1146,1116998273120780461),(1147,7084382987553988771984),(1148,8486511180284925698087),(1150,14429569159),(1152,132506251927705),(1153,139102315061402),(1155,837748149664858128),(1156,9298275992726473170974),(1157,508942495779258400),(1160,833234654902837280),(1162,74054565611136138632970388),(1163,1008893738108371040),(1164,544983387358937113),(1165,1013424279126278301),(1166,770182610516664346),(1168,1135030263882932320),(1169,6862792346496007905338),(1172,76472675473257231524511897),(1174,16174973137),(1175,4501523500381562552346),(1176,114912388046987),(1178,15167873163),(1179,4612194960923368349713),(1181,1085494517749383337),(1183,139104396001450),(1185,15503794342),(1186,508942496047685664),(1187,8264852999535111446559),(1190,98416425255046),(1191,16980263112),(1192,14429667475),(1193,14429937811),(1196,14027391130),(1197,139104060407989),(1198,9150449851754554531870),(1199,204),(1201,9150666030035837517881),(1202,139104932995303),(1203,1121528813870358728),(1205,544992736026566711),(1207,1008911880251736097),(1209,123709823721632),(1213,810742502202245148),(1217,15503909006),(1218,15101305032),(1219,15101214925),(1221,1035930181091385402),(1224,1810641),(1225,16174997705),(1226,15101255884),(1227,9150670557827942711496),(1228,68725986828317),(1229,7084401006900703273116),(1230,118211594076295),(1237,8486186851289478258712),(1238,7121294485151041167390),(1240,62128916791313),(1241,13288857739),(1242,5030631850959625915620378968064030),(1244,553978492321464352),(1245,139104597319868),(1246,118211594494102),(1247,6715263390866586460175),(1249,8486367051903113371681),(1251,475416733448436576376001929249),(1252,644071375254183978),(1254,1013430876196315281),(1255,68727597850734),(1256,127007620407462),(1258,1117019162029252638),(1259,544971293066715168),(1260,1008911881929359393),(1263,1121528813870252208),(1264,15100780698),(1265,15101165721),(1266,16711950540),(1268,711654513233231905),(1269,127008023134358),(1272,16980394189),(1273,1080990367291924544),(1276,1135039062928752751),(1278,16174973126),(1279,124257297612938),(1283,55616491349509745386070151),(1286,1062953428391936138),(1288,58034269170230913495998497),(1289,1704071),(1290,5903674262249538740366),(1292,14430126215),(1293,134698295500903),(1294,4612235521359776063548),(1295,16175079559),(1297,15503310983),(1298,126458200195272),(1301,4612230989720387510304),(1302,126458200195277),(1309,864793391291850816),(1310,114907086069792),(1312,136354475983053),(1313,1974481),(1315,126456051982451),(1317,124254612963462),(1318,6862891410292029530143),(1323,15101239506),(1325,139104597319885),(1326,869296444452053111),(1328,78617229123610),(1329,711654512695975969),(1335,9298167906338033598497),(1336,123708816728209),(1337,1135009372893569078),(1339,16979828890),(1344,66526963695648),(1346,132506722214088),(1347,4612230989720387518496),(1353,138554573078749),(1355,138554573078732),(1356,13959225359),(1357,1163335),(1358,16980517068),(1361,508942495779250208),(1364,698105774689484831),(1365,139104395952309),(1367,544757697290793403921059741836),(1369,139103053611165),(1370,8375371313497579864114),(1375,132506990485703),(1377,1139547059998621724),(1379,1008893188419747873),(1382,16174538897),(1387,14765482123),(1388,5903674262249740050567),(1391,139104395854025),(1392,16980517065),(1393,63475173277808086433841299),(1397,1085491220020125856),(1400,16711778457),(1401,711654513232846881),(1402,14027432106),(1403,14832697501),(1406,139102986543292),(1407,132506722082961),(1408,1139543212379611305),(1409,16711868620),(1413,127558852468871),(1417,869293696008462448),(1418,120960373203091),(1419,1139540462862344349),(1422,139102986281117),(1423,7084346957107501006992),(1427,1008893188151312417),(1434,869295894763380881),(1435,15436792016),(1440,16980517090),(1441,1049465171377447046),(1444,13423059098),(1450,201),(1453,15168315597),(1457,698111270704111638),(1469,16175128777),(1482,9187559540726467059880),(1484,1117019163908300858),(1488,12214722614),(1493,8892393607401756278922),(1494,1802387),(1499,819735406262214710),(1504,1080990362393010288),(1507,76171477058550145395654687),(1511,118211459817607),(1512,7121285486749087408273),(1514,16174883014),(1518,5903674262249538699403),(1522,98967590600871),(1524,15503450247),(1525,292759816382890001),(1526,127008761372838),(1529,13423394970),(1531,4612194960922563051549),(1532,995364245246730300),(1533,8855274911783164182555),(1538,837768498281513018),(1539,810742502202261534),(1544,14765252747),(1548,435806883542358030672054009992),(1549,8855473063568490938479),(1551,8892141388778314014750),(1556,1135024762096869462),(1558,549504033108009025),(1560,139104597450940),(1563,16174940333),(1566,1080990368768385136),(1567,1085497817962438868),(1568,15100928145),(1569,1135009371282956318),(1570,626464157735231702525732356240),(1572,8892199937224012447774),(1573,9187347845151808798750),(1574,127004197142558),(1576,86869539741726),(1577,12281397278),(1578,968360241816281229),(1581,545000433883291704),(1582,1116991675178483832),(1584,562982392370028573),(1585,6936804533563976482933),(1586,126458199654539),(1590,123709890945181),(1591,124806650757288),(1593,9150404784419448447030),(1598,74959230550247482564509726),(1600,1040418383730794526),(1602,837753101829955608),(1605,15503991005),(1608,517946396499173398),(1610,74961702814824861019668632),(1615,1080990366889271354),(1616,1008905284121591904),(1617,517946396499173414),(1619,864778000343957537),(1620,8855148809893817745441),(1621,1035926881885814886),(1622,67706967192906584519057504),(1624,1226677109833320969141501487879933566155636742),(1634,128108608643280),(1637,1135039055748030576),(1641,8486213926217247629345),(1647,90069032106221259437998118),(1649,4243016880121228550169),(1651,1080990369439408224),(1653,1080966173405634672),(1655,1116994970424639603),(1657,127007552839815),(1659,126458938441933),(1661,797205857883873312),(1662,16174915754),(1664,14094147731),(1666,562985691509096480),(1668,1117024664419237999),(1669,562982942729977882),(1670,1581102),(1671,4464621008332886638617),(1672,864778000075071521),(1673,247715023881977881),(1675,8486322008206566809616),(1676,72846488431801645016768544),(1677,8855473083357954695207),(1679,105563787100214),(1680,1085494517279613073),(1682,1035951071812313184),(1688,85214298890254),(1689,8855446047466539458593),(1690,594278923167425398325121507360),(1692,139104395788476),(1698,136903627776145),(1699,1531950),(1701,139625333820366862),(1706,85214298890262),(1707,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc5aa89310d4d 0x1efc01789830602 0x4bc30a861f0f96 0x88406d80010f0e) (w 0x6546aa8500825f 0x1ccc0da812f01be 0x1e1c1e887ad0362 0x4be3cd87c10002)) (q (w 0x4ba0cac99110fd 0x31c3b9412f83b2 0x43c38031025e 0xffc30f84b6818f) (w 0x1f2a097c0db0802 0x4bc3df84d306e2 0x1e1c06380db0062 0x134c3e5412f8002))) (q (q (w 0x10a443f87be8363 0x19c42d987c708d6 0x4be3b980c7025e 0x6c20ecc7d3018d) (w 0x15c40ec87c7101a 0x31c20183ff100a 0x1f142da80db0c3a 0x10a2063c773025e)) (q (w 0x4bc3e280db0c3a 0x1e1c1ee80c70f7e 0xda42e540018002 0x36e1ed85f6818f) (w 0x4be54b8b5b1425 0x1c220d8c3d70bed 0x26543f341d99042 0x1c94689874283d3)))) (q (q (q (w 0x18fc09e815102ae 0x284c43b41578bee 0x18fc57a844315ae 0x257c2fb89530b2a) (w 0x9ae0d7847a8443 0x116427f850303d2 0x1404242840d067a 0x36e31f80db0e86)) (q (w 0x1e5c06d815703b1 0x1d0a06dc63f0362 0x2243758ccb056a 0x107422a889d13fa) (w 0x254c0fb80db0816 0x16e4130824b0c7e 0x36e2fb822104ba 0x2a8a0abc0550ba2))) (q (q (w 0xdb451d8643024e 0xe942dc815719d6 0x36c62983e107aa 0xf6c022805502fa) (w 0x2eb40ae41578c86 0x260c28641b189fe 0x7a6035814303b3 0x17fc19e826b1909)) (q (w 0x36c28186371142 0x190c39780450362 0x1ac47e415782ae 0x55e0ab895310fa) (w 0x1ac0f481d90211 0x56c254410982ae 0x42603581570212 0x1eda0abc4931379))))) (q (q (q (q (w 0x6ac398415b879e 0x6ae18886f90db2 0x103c20d84bd0025 0x18f405c841683b3) (w 0xc9c16f820d0856 0xaba05cc61b064a 0x13220f4c42b13e2 0x1172106c4210732)) (q (w 0x16642db84f10d66 0xfea110c42b041a 0x260c009425d84fe 0x9ae14383f084c3) (w 0x135422682110fc1 0x3c438180130836 0x9ac0c6879101ca 0x9741f2896305aa))) (q (q (w 0x72e0e58a148423 0x1c0c0d683db0e79 0x9ae2f684ea835b 0x9ce18d83f70bcd) (w 0x1f8213ec6230abd 0x131c2f442878046 0xa36110842b0a4e 0x83401584210691)) (q (w 0x11ec2818bac8057 0xad601881b6841b 0x1142153c2a70b31 0x3344af84f9087a) (w 0x55c4a740cd80d6 0x336066818a82af 0xb0e0a9873d027a 0x6943f083b10dc9)))) (q (q (q (w 0x1c7c39e8ca90352 0x54c0a682c3034b 0xb0e215821e82a7 0xb0c30f89510fa9) (w 0x1402161c1530f22 0x54c1618621092a 0x30f45e084f08587 0x1402161c2c302a6)) (q (w 0x56a16ac49502a6 0x27fa0adc73d036a 0x33ac161800b156a 0x54c280848105aa) (w 0xb6e16a87a505ca 0x20c37281b3050d 0x1cf428884a90fc2 0x2443f0428787c2))) (q (q (w 0x1f5445284270366 0x1b941f0873d0922 0x2446a587028123 0xf8439e80f10dca) (w 0x12a2048c4910faa 0x69445242f38106 0x12443ea8091050e 0x54c17983e10e7a)) (q (w 0xa1e03584a88123 0xf743c881530122 0x1c04784a88123 0xf6c04881530016) (w 0xc0e2f784a885e7 0x3c40c68a99097d 0x6143f0430d8902 0xc340ad81a5035a)))))) (q (q (q (q (q (w 0xf3c3db83db0e7a 0x122c16181531062 0x1e4424887d50186 0x1e42061c2f307ae) (w 0x30c04883df05b6 0x2c00384a9011e 0xe4a0adc09102a6 0x10545a481a517f6)) (q (w 0x113403580810a1a 0x56c41884a913fe 0x2c24580910186 0x54c28082d502a6) (w 0x30e19c8ce28123 0x442095c1cf0255 0x120455a415389b6 0xe000800282b7))) (q (q (w 0x1a520c2c0010d25 0x434641a58002 0x73e0008cb0835b 0xc82142c0010509) (w 0x445442c38002 0x506000814085ab 0x104216dc0010741 0x400d42f38002)) (q (w 0x6e1f083fa8003 0x251a043c0870d89 0x2c02d430d82fa 0x70e18681c280b7) (w 0x5a076c62701d9 0xdbc14740178c5e 0x1f42186c18b10c6 0x1cda18dc4af0876)))) (q (q (q (w 0x6da190c6df0d3e 0x31043e8436b8bca 0x6cc490436d92de 0x226a1b7c3591886) (w 0x110c4af437181c6 0x12a427f80510b2a 0x114457a895e80a3 0x13e0288053009e)) (q (w 0x7ec0278bad1495 0x13f2028cbad009e 0x24d40cf40538732 0x167c0f582c08727) (w 0x178c3ff41eb88c2 0x12b42e983248583 0x2f5451243258676 0xed642181b68743))) (q (q (w 0xede1be804706fd 0xee21f2ca1300a1 0xee608e853307c2 0x24243a0833f0cf1) (w 0xb5c01280b713be 0x1cf420983d108de 0x19c4212819d164e 0x16e42da85b3023a)) (q (w 0x6bc1dc83d507df 0x2b343db43ff8a66 0x16e42d981c707fe 0x14cc0d783b907de) (w 0xffc1ea81c487ff 0x4740d783b907de 0x6cc39e411d8a66 0x245421a41c58dca))))) (q (q (q (q (w 0x5a41398317018a 0xfc02d802d129a 0x6841dd80d706aa 0x15c426b402d964e) (w 0x168448485c902d3 0x301c3a081630773 0xcc41aa835f07f2 0xf4c0ce8b270ce2)) (q (w 0x5c21f7c3d5135a 0x1ac467e80c500ce 0x35c01f805b04c6 0xfbc1fe82cd1892) (w 0xf4c59383cf0342 0x862033c3d5135a 0x33f402584b10232 0x312413180d7062e))) (q (q (w 0x31600283fd059a 0xfe43a085fb0771 0x314198835f1046 0x26b4033800705f6) (w 0xf3c59386710342 0xf4c1ea819d07a2 0xff41ca84ea80cf 0x18cc3a189090b36)) (q (w 0xb4c15b86b506b6 0x6840ce873b00ce 0x16d41ea8b270cda 0x9aa033c3d30b72) (w 0xe5417a86eb0cda 0xaa42cd83fd08fe 0x15ec15b86b506b6 0xf440d0820705a6)))) (q (q (q (w 0x1b8c1ea8b27079e 0x3161e985b90b6a 0x4661df83bb1075 0x17142e08cc50b21) (w 0x119c542804a82e3 0xb2025c0d708c2 0x171c2cf8af11426 0x20ec0b8804b10ce)) (q (w 0x2c9c0d083fd059a 0x16942eb402d8232 0x19b42a4842b05ca 0x11fc0b181430ce2) (w 0x464016835f07f2 0x6cc37186d7018a 0x16cc2da81c500ce 0xf541e785b9164e))) (q (q (w 0xf44012853307a6 0xb41ea8a62805b 0x19e2d9883e805b 0x19c37240c58f6e) (w 0xb425780c50392 0xf8425740678a66 0x58e1ed89fe8233 0x159461b88f70b99)) (q (w 0x23dc0c141c58896 0x15dc03a88f502ea 0x8a401f81c50ada 0x103446e894280eb) (w 0x34467e808d125a 0x81c10282f704c6 0x67c1b1816300ea 0x4407b814701aa))))))) (q (q (q (q (q (q (w 0x13c5f483db07be 0x4642dc85b50dc6 0x12bc08e82ab0342 0x19c299802d037e) (w 0x60e044860c8233 0x24ec068808d1259 0x1d410380b305ee 0x7ec0a380d5033e)) (q (w 0x26cc1f0842b0306 0xf6c0df84af0342 0x24ea046c4af13b2 0x714225813b0482) (w 0x51c06a819f00ea 0x68425781bf07c2 0x22b45ee4075883e 0x23420f807510f2))) (q (q (w 0x6fc25781a113b2 0x58c042839280eb 0x12bc03a81a107c2 0xf842da85b880eb) (w 0x21e2068c7b5011b 0x1d407e80f7009e 0x19c08c81c901a2 0x14cc01682ab095e)) (q (w 0x288c3624067823a 0x16e42d98091009e 0x1d6033808107c2 0x1d2068c0f70395) (w 0x1d603380810da6 0xcb42378cf31421 0x3f6083873c81ef 0x1d420f804f1421)))) (q (q (q (w 0x3f42d9849908aa 0x3de03a806701ee 0x1cba03bc07d00ed 0x9ba03ec799036a) (w 0x11bc05640fd98de 0x344429984af006e 0xf2a083c2c50342 0x814103834707b2)) (q (w 0x36454e80770812 0xb1446b803708ea 0x14cc0d08d11095e 0xda43b44077820e) (w 0x235c01b847500ee 0x68416284af1a22 0x13d44af40778a66 0x61598000820f))) (q (q (w 0x6da08cca4d0e5d 0xf3c0224147823a 0x18c20a3caf3028e 0x4440a38af30a36) (w 0x51e1e88025035e 0x51c0db83cf1885 0x940d78111023a 0x310c0db414787a2)) (q (w 0x51e1ea814682c7 0x2ba0c1c4911a01 0xb2c6a28bcf0082 0x2c9c1ae8c4b00be) (w 0x118c22640418342 0x854209841b1606 0x47c19441c5964e 0x71417286211946))))) (q (q (q (q (w 0x71609681b6823f 0x72e17783e90831 0x7c11d87510389 0x72c60382d1015e) (w 0x1841d985370926 0x21b408f8b0308c6 0x15407c8041166a 0x6845938af3079e)) (q (w 0x47429983d1004a 0x7e1ea8147035e 0x1061b386210235 0x17c266830b155d) (w 0xf440ea8024823b 0xf441b28b34823f 0x16d40858700828f 0x47c68641af8b72))) (q (q (w 0x7c29982748433 0x8ee06786fe803f 0xb52120c111036d 0xdfc1c0824d049e) (w 0x9be47c832684d7 0x9d602084170856 0x16d43f0834f0fbd 0x9d4154c5b90b66)) (q (w 0xeec1fe830f060e 0x1f940a3833f1942 0x3942dc83d11162 0xf3c3cf823b0e6e) (w 0xfcc08e8ca0828f 0x2cd4656411d86ae 0x6840a3811d07fa 0x9400f83d507a6)))) (q (q (q (w 0xf4433d411d87a2 0x9d62bf828c828f 0xb7c17281b71a4a 0x23e4194428d87a2) (w 0x16c4a642b79a4a 0x16bc015822104ea 0x16e40a3828d056e 0xf5439b80e507a6)) (q (w 0xf44012801f0476 0xaa40d083fd0786 0xff43cf83c31242 0xf4c00f81a117a2) (w 0x1d443ef4275823a 0x18f4137428d8b6a 0xa3614683d10082 0x22c414683cf0f3d))) (q (q (w 0xcc4122823906ba 0x1cdc072811d04ea 0x7c11d83d1004a 0x20dc1e985b907aa) (w 0x16e41e8826e823b 0x10401582399162 0x16e43f085b30f3e 0x914266889c848b)) (q (w 0xac5ca424585ae 0xcfc3f2811f088a 0x1cdc07287e1048a 0x20dc1e7879f1942) (w 0x47416b82d10596 0x8ec1ea83d30b72 0xae1e88025003e 0x8622280211729)))))) (q (q (q (q (q (w 0x9419f87e5023e 0x16e43f0823b07a2 0x47e00f879f07a6 0x9cc11084c70691) (w 0x47c02080210472 0xf3c3cf802b0452 0x1f8465080e50b66 0xb4416588370e6e)) (q (w 0xf44012811d05ae 0x16e41ea801f0476 0x26144e6401f87a6 0x7c0e184d1132a) (w 0x24c593401f87aa 0x7e1ea801f13d2 0x8639282230e3d 0x7fa015c4d5003d))) (q (q (w 0x63a020c10500b6 0x13644ac40938586 0x59c0b6816b0176 0xd6c37880410276) (w 0x7c1688789006e 0xefc3b540418342 0x17c3c040bb8776 0xda418f85f280bf)) (q (w 0x5ec06c8133015e 0x2f940eb804518aa 0x17c637882314ba 0xff41aa835f07a2) (w 0x140c020814f029a 0x772057c01f0342 0x7c1fe80af026e 0x3172057c5030342)))) (q (q (q (w 0x120426d82e50c52 0x36405e84fc81b3 0x2ec6378c0503ae 0xe541e183bb077e) (w 0xf440128503015e 0x3172057c041003e 0x31bc0eb84db1136 0xf0c1dd83bf0176)) (q (w 0x1041e8801f072a 0x31bc0a140af815e 0xff41aa804107a6 0x2ee00f81a1015e) (w 0x2ec19e8af700bd 0x68405783fd003e 0x414503405f879e 0x1bc401c8346815f))) (q (q (w 0x16408b403981ae 0x35c05780390406 0x7540eb403986aa 0x31bc60283d1004a) (w 0xf3c01c80599626 0xb2c02081a1003e 0xe602f82c70b72 0xe41d683bb00b1)) (q (w 0x17c16382cb0b72 0x6a465040398082 0x1062020c97b180e 0x342c16f82e50926) (w 0x4fc32283a30c26 0x4e4070806280b3 0x1643f3805f9042 0xd7c1e88025099e))))) (q (q (q (q (w 0x7c0d082cb07fa 0x1660d483cf0f3e 0xb2c1fe805f003d 0x214c20c40638342) (w 0x342c172839909f2 0xcac0318a6f0746 0xf3c3cf813f00b2 0xd7c1e880250352)) (q (w 0x1e2402082cb07fa 0x7c0d0802b0072 0xf4444581e680b3 0x1c4c16583fd06be) (w 0x1e2402081a1079e 0x16401c802b003e 0x18c02f872480c7 0x1040d082cb07fa))) (q (q (w 0xe4015801f0f12 0x1684439406380b2 0x18c2d9871f015f 0xb2c02c83d30b72) (w 0xe400f87890082 0x2bc39e40598056 0xb2c1e985b90b66 0x2be06d853480c7)) (q (w 0x2bc626860f0e75 0x17c53740af8c8a 0xf440128111015e 0x18c1fe835f0e82) (w 0x6841e781190596 0xe400f87890082 0x17e01580590e6e 0x17c39e801d02c5)))) (q (q (q (w 0x1640888063079e 0x10416583fd06be 0xf4401281a10f12 0x16601c802b003e) (w 0x67202fc4db18f9 0x54c0db406387a6 0x310c284805f00c6 0x941e083ab14de)) (q (w 0x1641ca801f07a2 0xe4385802b0e6e 0x13641cc894e80bf 0x16401c83cf079a) (w 0xd42031c01f00be 0x46439e80af8b66 0xac1e7886d0e6e 0x9403186210072))) (q (q (w 0x2c0428640bb87a2 0x18c05d80d99682 0x17c60383cf079a 0xf3202fc0590072) (w 0x16402f83cf02ee 0xf32031c02b0072 0x10403183cf01b2 0x18e02c802b0072)) (q (w 0x2ee38d82890f3d 0x18c13c82cb10e5 0x86438f411780b2 0x17c01c81a90232) (w 0x45c02c80630756 0x9403183ab0176 0xe5401c802b07a2 0x3062031c05f00b2)))))))) (q (q (q (q (q (q (q (w 0x92429d822d000a 0x168c29e40058b0e 0x136c26c8821000a 0x1041e68037000b) (w 0xe403183d307a2 0xfd41f981a1003e 0x165a05dc0590056 0x9e4537834d1a4a)) (q (w 0x16cc05d83c104da 0x1f843cf83d30b72 0x164015803907a2 0x203c2cb40bb80c6) (w 0x941a683d3025a 0x29bc0d4871f07a2 0xac1e0826d04f2 0xf4c00241178232))) (q (q (w 0xf34168803706b6 0x68405d81170082 0xac01c801f07a2 0xf3c031805f00b2) (w 0x172c2678368800b 0x1416b805904f2 0x23344104037803e 0xb5c1e78037079a)) (q (w 0xe400f8059000a 0xde1cc8418800b 0x172c2e68c3f0b15 0xb5c10384db06d2) (w 0x7c2678005003e 0x6a4010803680b3 0x4fc47880368043 0x904010871b0f3e)))) (q (q (q (w 0xac1ca83d1004a 0x1cf40d4871e8043 0x842d982a9006f 0xc241e984db0b72) (w 0x6841fe83bd0626 0x141aa80390056 0x1f82010c059003e 0x222c0db4037806e)) (q (w 0x7c1e881a909b6 0xe402c80370b66 0x8416385b90056 0x7c26d814680bf) (w 0xdc02f85b90b66 0xb1c015803900b2 0x16cc120405f8042 0x7c1e8802509b6))) (q (q (w 0x8416385b900be 0xac01c8059006e 0x24840d48c428043 0x110c410403789da) (w 0x1640bb86670d06 0xdc00f8005077a 0x16601580390042 0x182c33384d91141)) (q (w 0xe4010803700b2 0xf3c00f80050056 0x1a440a08092800b 0x93c126820f0426) (w 0x1132010c28f0522 0x1f7c20d81710096 0x1cdc36f806f0d86 0x16e415283d1004a))))) (q (q (q (q (w 0xff4104820705ba 0x2b1c0d083550776 0xde00f802b000a 0x1b8436780210dad) (w 0xbec63140398366 0x6b410580b10bae 0xb6c34b86910d82 0x934626820f0426)) (q (w 0xa641478291049e 0x1ce4393872f0e76 0xbf401286c30072 0x66447e803e8073) (w 0xd5410380d700d6 0xd640d98c428097 0x1640b28c4480b3 0xdc016804b0072))) (q (q (w 0xf442dc82dd079e 0xa9406b8209040e 0x1456383bb07fa 0x68400f83550056) (w 0xd4004403787a6 0x32201ac1051046 0x2b1c00f80fb00b6 0x208201cc02b000a)) (q (w 0x534064404b80ca 0x2d2402ccac7029e 0xfcc01f813b007a 0x6841df80350072) (w 0xac0028ac7003e 0x12c01a4039806e 0xe40ba817b00b2 0x14563801f0342)))) (q (q (q (w 0x7a01ac0370056 0xac0028ac71112 0x6cc6504035806a 0xb4c1668c491076) (w 0x2400680c88073 0x3601681b68013 0xf44012803d8c36 0x12e1c78024807f)) (q (w 0x12c2da83a90fbd 0xac1e883d30b72 0x19141b78005007e 0xfe0158005079e) (w 0x741fe835b0011 0xf4401281a10786 0x1d0a004c039158e 0xe63f386eb0366))) (q (q (w 0xe401f84db08fd 0xd406a80370012 0xac0028ac7003e 0xde26d801e8013) (w 0xb842f8839f0609 0x1e7c2d98021066a 0x1d6c3ee87370fc2 0x3439b86df00de)) (q (w 0xdbc1e880250c36 0xdbc01e400d8c8a 0x11fc1e880250c8a 0xac00283cf006e) (w 0x16e423f800d1002 0x2401b83cf07a6 0xac002803501a6 0xf0c57e88208013)))))) (q (q (q (q (q (w 0x140048039158e 0x2aca006c01f0056 0x2401c800d067a 0x7c0158005158e) (w 0x124c065400587aa 0x7ec0fc85a68013 0x7e24d87e0801b 0x2652010c08911f9)) (q (w 0x1414d81a11236 0x1364212402b8042 0x1fc054403595ee 0x25bc0d0882100c2) (w 0xac21284af0066 0x1f7a015c0050042 0x1f43cf40379386 0xf641b81aa8073))) (q (q (w 0x13540108005194e 0x12bc2678830807f 0x84015803f084a 0x124458a402b800a) (w 0xfc23c8276807f 0xd4002896f0056 0x135401ac00512de 0xf601a8005007a)) (q (w 0xd401e800503c5 0xaac080812a806b 0x21e40e481c70022 0x1ddc015800510f6) (w 0xf60278035019e 0x5540a58187122d 0xd43bb80cf007a 0x1cba002c02b000a)))) (q (q (q (w 0x1b12015c713034e 0x13bc20c40358122 0xfe04185b8807b 0x28ea025c5830b71) (w 0xae02286430056 0x1482006c2030019 0x16cc00040598b46 0x16e09e84368003)) (q (w 0x1cc202fc5ed18b5 0x1c6a00bc7b1002e 0xc9425d40618a36 0x196324847a80c7) (w 0x301a03ec3e70465 0x3c403140939556 0x2a630581b680c7 0x1cc44ae85bd0e79))) (q (q (w 0x2ee64f81b68163 0x1e3a064c6090e79 0x6da065c7910b62 0xf1461840cf93e6) (w 0xe742ef40d387ee 0x3ee397873101af 0x13a457885a30b7d 0x35e06b87428203)) (q (w 0x4162a581a50d81 0x1ffa08bca2b0fcd 0x4763dd8795062a 0x2a7202fc05f0f55) (w 0x27c427411f84a2 0x219c05b80690aca 0x1a623583dd1682 0x62a04fc0990f05))))) (q (q (q (q (w 0xf742dc846f044e 0x15143398c6e816f 0x4ce0fa8bec8257 0x3462034c0690eb1) (w 0x4de2f6839d0d7a 0x135400a413988d6 0x21e04580868277 0x2eaa0a0c1850d55)) (q (w 0x13c2ce83dd046e 0x2bdc5e3832e828f 0x1c3420a8567043a 0x11bc449844d07ca) (w 0x13c1ee8143028e 0x12cc003808e829f 0x1ba434f813d0952 0x1e2dc804f02fa))) (q (q (w 0x53c228869b0e0d 0x541ee800708de 0x51c3ff89110752 0x28f41f240078f52) (w 0x140c57b8370829f 0x4f405b414f829e 0x51c57b8b4907ca 0x2dc35081b0816f)) (q (w 0x13c0be8147029e 0x2fe40d840b796f6 0x54e3cf839d02fa 0xf9409e846f0641) (w 0x16e40a98af71692 0x51c05b87e707ba 0x13c0be800716f6 0x2de44a8bf2800f)))) (q (q (q (w 0x54e20d898309b2 0x16cc6164107820e 0xe5c1ee81678b72 0xc43f287f7020e) (w 0x1ac404416b800e 0x1e94000844f02db 0x1832000c7a10e96 0xd42598171912a)) (q (w 0xc320bac04f0122 0x16cc159844f02da 0x16e4083800102ea 0x16e4219800707ba) (w 0x1c0b5861507ba 0x8dc08e40018062 0x2bdc5a483e5027a 0x54078852f0e46))) (q (q (w 0x1ea43ca87e50752 0x52003cb7b0002 0x18bc3c183a900c6 0x8dc45083e4823b) (w 0x1e5c5548b4882d7 0x1e5a0b6c39d01c6 0x5b444d817593ae 0x14428188a102db)) (q (w 0x2dec1d480150ede 0x1440b884fe82ef 0x5ac00a816d0a06 0x408e81770752) (w 0x52003c00716f6 0x534181411d8bc2 0x54078852f0e46 0x1dbc3868051032a))))))) (q (q (q (q (q (q (w 0x1e543f287f702ce 0x18bc0278cef0f52 0x16e4158821082cf 0x6c422b876f008a) (w 0x5f435083e500a2 0x4720b6c62f009e 0x16e43b78051032a 0x1f843c588a3074e)) (q (w 0x1c0b3816d0f3e 0x1a0428040018002 0x50c11281f7092a 0x13c000842b0baa) (w 0x41c10680288003 0x1e000804f0f62 0x540788b630045 0x1c3c2801702a6))) (q (q (w 0x1e00087b102fa 0x12a43b7868110f1 0x1c21581210286 0x275a000c001009e) (w 0x170c4af400781c6 0x1152011c095002f 0x13fc20f813d14c2 0x60008c8b00a2)) (q (w 0x11bc5bd8af707c9 0x1054234844c823b 0x54c57b834082a7 0x4257896f000a) (w 0x2bdc028416782fa 0x50c0a9876f02db 0x25bc25781670856 0xc6a0b3c00102fa)))) (q (q (q (w 0x5c60d0817d0646 0x11920bbc02302cd 0x5dc27c83e50912 0x5f40b381e30a22) (w 0x18c3cb40018002 0x13c400a4063950e 0x16e02d818882cf 0x5de0f687550ec1)) (q (w 0x6aa0bdc3750651 0x14440d0809d09e6 0x2d020ccc29b030f 0x696000819d8a1a) (w 0x4f409f8ac309fd 0x70e000836a835b 0x1b5a05dc5e50175 0x144c461808304e2))) (q (q (w 0x6dc02281b10a06 0x1e940a1804f0b22 0x6940be85e50a1a 0x16b400a41d58002) (w 0x115447e894f081e 0x24404386c51016 0xd440ea41d7809e 0x1e7a0eac0010bca)) (q (w 0x42f281d506a2 0xcec2de81d683ab 0x19b42f283dd0196 0x7546738d09101e) (w 0x520eac1a50002 0x17dc0e141d78e52 0x1f43ca41dd83aa 0x16e4682884507ba))))) (q (q (q (q (w 0x1fc43d487ff0b6a 0x1f62fb80010fd6 0x16d42dc83dd0149 0x17943d587a30bda) (w 0x7540ee807d0002 0x140407180bc814b 0x1dd40fb84910306 0x13c19d8063002a)) (q (w 0x31cc1ce84ea80c7 0x166c1ee80630f2e 0x2940a185910b32 0x42f2850d00fa) (w 0x18e0ee81d50bee 0x2963ff807d823e 0x29405ecd09036d 0x29600085e519de))) (q (q (w 0x1e5a08fc03b1921 0x24043d5811f07ba 0x47e4808709068a 0x4fc4788d570f2d) (w 0x16e408f80e30e4a 0x1eac3f981b70b6a 0x29400085e500fa 0xf74065407d80c6)) (q (w 0x14344f8895e814b 0x403e81c313f2 0x266c23b83c880fb 0x47e570851d1a72) (w 0x1f40c1c65b12bd 0x1f431f81c280fb 0x75628880508387 0x1c1c06183dd0f29)))) (q (q (q (w 0x1fc42da87a90b72 0x172a061c1c30002 0x1ba42c282a501d2 0x30c48083b10e46) (w 0x30e03187a908d6 0xfc4152816904f5 0xe92074c5ed0ece 0x240407183ed07ba)) (q (w 0x1e8c2da85b901d2 0x18c32280010bca 0x3a603e80c30386 0x1f4074863f0271) (w 0x165a031c0c300c6 0x17943d487f71a12 0x2ee31f80ba8187 0x203c061833b0149))) (q (q (w 0x30c05d81c3150e 0x18e000807d00c6 0x17940318a3b036d 0x6943de407d8002) (w 0x28ec2f280cf00c6 0x52052c00100c6 0x20d44c98785114a 0x1c5403581231692)) (q (w 0x1e6409e813f0952 0x18c000807d13e6 0xf7449787848177 0x143405d85990496) (w 0x16d42dc8a3b0f32 0x403187b500fa 0x287c0ea87148177 0x2472061c799027e)))))) (q (q (q (q (q (w 0x287c0ea859901c6 0x27cc05d87b10186 0x28ec052864500fa 0x428680630f32) (w 0x126238804880c7 0x1f60008b99036d 0x77c23989731929 0x29629288bf106e)) (q (w 0x1c8c28d80530769 0x14e09f813d0ffe 0xe643f9890311c5 0x2ee09e88410c2e) (w 0x6da030c50f00c1 0x5f403e80530176 0x13c2029c0630002 0xc402940bb827a))) (q (q (w 0x33e4428a9c8187 0x39c0c984e50ded 0x1e7c2e78481110a 0x33c3d2857312d6) (w 0x2ec00a80c30f06 0x43d487ab0f46 0x2ee029813d00c6 0x26e2067c0f102cd)) (q (w 0xba453940e786ee 0x30c0738a770ffe 0x14c05d813f06e6 0x7ac54e4053827a) (w 0x30e42481b68177 0x39e2ce8ae1132d 0xe6408a81f908b9 0x55a074c21f009e)))) (q (q (q (w 0x45407481fb021a 0x6dc4218399009e 0x3a416087f281d3 0x406180630002) (w 0x8fc0eb40e98062 0x115c1f2410d8f2a 0x48e23d8a810a06 0x1e2a09cccf712bd)) (q (w 0x3c409c813f8246 0x43411f80150312 0x18c07480530002 0x1f9c3508630821b) (w 0x39400a870909aa 0x4343cb818901e2 0x14e031805301d2 0x193a03ec03100f9))) (q (q (w 0x13e400485030bd6 0x13c08a870d09e2 0x3a61cc839d0c82 0x3a607485f90fc9) (w 0x4361cc81150455 0x185c08685f90fbd 0xed432081b701d2 0x18c000807d0c82)) (q (w 0x18c278407d80a6 0x16c3cf40e9827a 0x1a02dc01501e2 0x4f4074805b13c2) (w 0x1ea442480530c8a 0x16e03e87830002 0x146438940e98312 0x20843cf89990c62))))) (q (q (q (q (w 0x3a407286f709aa 0x1f43c1805300c6 0x1f43c1805b03ae 0x14c03e884903ce) (w 0xf7404f40538002 0x16d42dc8c9f0f52 0x16e02980010f46 0x12a424a808b0e99)) (q (w 0x16e409e804f0a02 0x2203ec7a30b6a 0x5744918a1d0bd6 0xf1c278877501c6) (w 0x5f40eb804f0f56 0x287c0ea8006813f 0x1e0c03e809f0f3e 0x16d42dc805b07ba))) (q (q (w 0x43d487a3193e 0x1e029866d00c6 0x16e3ff80bb1a11 0x5ac11b8abf0741) (w 0x403ec23f0b3a 0x48c673409f80c6 0x16c04f823f0272 0x27e031800100a6)) (q (w 0x5d205dc0cd02b9 0x287c0ea83dd01c6 0x1fe42dc81230fce 0x27c3f985b10b6a) (w 0x16e029800100b6 0x27e1ee8a2b0195 0x12a424a808b0e19 0x2ea045c04f0a02)))) (q (q (q (w 0x4f4027817d078e 0x4f41ee879503ae 0x1fc42da85b90116 0x2ee09188a28117) (w 0x2294066c13d050d 0x2ec68240e98e52 0x1c02d808b07ba 0x22e000806300a6)) (q (w 0x11bc23381350dc5 0x2ec35083e48177 0x22c2dc85b50fbe 0x9ea045c00100a6) (w 0x223c2188b4319f6 0x1c000846b143e 0x22c0be806300b6 0x16c04f80068117))) (q (q (w 0x40458d09101e 0x2443c400780a6 0x13c31d84a70d1e 0x1ae2029c1210952) (w 0x18c45d680150052 0x14c49688310546 0x13c2548451027a 0x18c014c12102fa)) (q (w 0x119202dc001000e 0x16c090845100a6 0x1c031800102fa 0x16e00283b4800f) (w 0x5f417583b119a5 0x402d800680c7 0x66c29c836880b7 0x1224418408b8b3a))))))))) (q (q (q (q (q (q (q (q (w 0x12bc03084f907ca 0xac0da81a71242 0x186003817d00b6 0x27e52d843913e1) (w 0x2ee3d486410ffd 0x5f414d818700c1 0x16d40254061800e 0xde01b84af19ce)) (q (w 0x16c44078c41084d 0x78c288806302e2 0x5f40da8061006e 0x219201bc0070002) (w 0x16c015812100a6 0x1c000817d095e 0x27c4c3402b806e 0x16e2cb87bc80a7))) (q (q (w 0x1c14d81870055 0x12c18d402b82fa 0x1ed401589f30b6a 0x5f40008007006e) (w 0xae3458014800f 0xde19b82bd07e1 0x6da025c0591605 0x27c458140619316)) (q (w 0x27e1c787a880c7 0x4ca086c3d101e9 0x814438411583f6 0x2fcc0ca81b115ea) (w 0xea4226895f0b1a 0x45401387511286 0x106c4c1804f0602 0x5f406f80f1002a)))) (q (q (q (w 0x6340668188822b 0x188405181150267 0xf4c0c0410d821a 0x2e82086c10d022b) (w 0x5408680e907a2 0x4d644a8958821b 0x106c5aa80b708a9 0x290415740b7821a)) (q (w 0x9c4e88134821b 0x2440fd860d1426 0x13c2dc85b30286 0xea411a895e804f) (w 0x55e3138350826b 0x11545f9807f10e9 0x6cc36b81d902a6 0x940be879f0232))) (q (q (w 0x5e002801682cf 0x142c9815702cd 0x1fc3064167804a 0x2443f086c5005a) (w 0x13c00b81670b66 0x59e2dc80b707a2 0x164c1e881570049 0x146c00c4169800a)) (q (w 0x5c65aa8af68033 0xa0a0b3c3d302cd 0xdea0bac46f198a 0x19c5a486df027a) (w 0x50c5bd8175158e 0x142c980f102fa 0x5a42dc83d1004a 0x5a61e98167016e))))) (q (q (q (q (w 0x1d3406a800f068d 0x13c237849f19e6 0x3e40d082d7042e 0x4640b381b30dae) (w 0x2dc0be81690f3e 0x3c00b80b6801f 0x189c1bc8328801f 0x5e002859301e2)) (q (w 0x2c5a007c00f0229 0x291c1a840b78a36 0x141e8805681ab 0x143417282a681f3) (w 0xf4c40781c4822b 0x33c0814119801e 0x7cc0824167827a 0x3c40780d4820b))) (q (q (w 0x76c02b416987a2 0x5a41e8800f00af 0x3c1e9880f0232 0x5a609e80ce8233) (w 0x15409181ad0175 0x61c42587de830f 0x5a6321837902d2 0x220c3caf70c61)) (q (w 0x195447980bb1436 0x61c027823f02ba 0x5f40678399137a 0x5406f8055001e) (w 0x62408c864301e2 0x3c1e985b902d2 0x48c3ca40098232 0x15400480cf8f16)))) (q (q (q (w 0x3e4004c3d10232 0x3c07c4119801e 0x8540bd882c81f3 0x142c980f102fe) (w 0x5a613481ce82bb 0x3c08c83d3101d 0x5ee3c48caa8233 0x146c1e188971252)) (q (w 0x345c20988e30caa 0xf4c2dc80171096 0x684007817d0366 0x94002859301e2) (w 0xde4004813d07a2 0x212c2dc417f8232 0xde40bf87df07a6 0x142c980f1001e))) (q (q (w 0x4641e88009004a 0x1ac405840c82ff 0x2dc0c7838b0b46 0x5f4563836f0786) (w 0x94002859301e2 0x464321817f07a2 0x2c740bd41878012 0x1c7428d83c30cce)) (q (w 0x3c0be84130caa 0x103431d842282f7 0x20640c9c80b08aa 0x5f40c3818f00d6) (w 0x142c980f1001e 0x190c0bf83d1004a 0x712004c0090232 0x14340a14119801e)))))) (q (q (q (q (q (w 0x61e00783d302ff 0x4640f58821035d 0xf4407880e5002a 0x46409e81028233) (w 0x40e00483d3030e 0x6220cdc17d085d 0x61c1e981190206 0x16d406a41038012)) (q (w 0x15a06ac5b90f1e 0x3542dc878f0b6a 0xf4400783d30206 0x289206ac0f900af) (w 0x11bc141844d085a 0x15c00280d5005a 0x108a016c00f0012 0x114c056842d0066))) (q (q (w 0x1b8c16b846f0506 0xce00281a10826 0x15540fe816904d5 0xb84118827d050a) (w 0xca4193810503e2 0x1c4019821501da 0x5f40c7806b00e6 0x142c980f10bea)) (q (w 0x16e2019c3d1004a 0x17d401283d302ba 0xb43ef83d1000a 0xca038c00f00ae) (w 0xadc0c782e500de 0x1c41e985b90b6a 0x94078802d0fbe 0xf4402b80050b26)))) (q (q (q (w 0x29ca016c009001e 0x1f405d403380fa 0x190c00780550246 0x248202bc009005a) (w 0xb4321800f00fa 0x5ec68b40718012 0x3c1bc80171096 0x6a40d9802d0c86)) (q (w 0x94002859301e2 0x16e41e8807100ae 0x111c0c9401787a6 0x5c0f5864302fa) (w 0x142c9802501e2 0x24016807100ae 0xbca004c00f07a2 0x1cc194832705fe))) (q (q (w 0x18200bc043042a 0xb600483d1001e 0x1e8c01685b51a19 0x13c2016c009001e) (w 0x1dec0a140439aaa 0x62400b818c80af 0x1e8c2dc817f002f 0x16e410a805680c3)) (q (w 0x19b44c5807187a6 0x3c3d187a50ae6 0xf443c180550f52 0x52039c02d0012) (w 0xf443c180f10336 0xf4c0bf80730012 0x262c1e98061001e 0x241e88783001e))))) (q (q (q (q (w 0xa0c2b8805680c3 0x1e0c2dc82150cda 0x6cc1e986d707a2 0x3c4c587a300c2) (w 0x24016879f07a2 0x4ec01d400980e6 0x1e0c016c00901e2 0xfea01dc13307a2)) (q (w 0x3c1e88a4707a6 0x76c67b856a80af 0x2400783d1005a 0x59c0c4402d82fa) (w 0x1ec0f0406180ae 0x241e8802d00c2 0x22016c0570076 0x190c00781390bf2))) (q (q (w 0xb6004802d0076 0xee235850b07c9 0x4e2016c009005a 0xb40028009001e) (w 0x125428689fe8013 0x140425485370106 0x48c3a0400f809e 0x1cdc02a8009005b)) (q (w 0x18c202bc00907aa 0x54581887f087a 0x4b408886270c42 0x68c39e40618012) (w 0x2b7c0b540738012 0x16d44364083846e 0x35600480ad8e76 0x1cc06a81350059)))) (q (q (q (w 0x15c03081b70012 0x19bc1ea80090e6e 0x12ca02bc00907a2 0x3132005c00b02aa) (w 0x1540e2406187aa 0x3b62fc813881ab 0x16c409681b70306 0xf54004873d0e76)) (q (w 0x203a081c05701f3 0x13c0d8410587c2 0x6e096801a8233 0x40e081803b00ad) (w 0x3132099cc6d15d5 0x46209dc0090046 0x9542dc41199916 0x23e13f808e82ab))) (q (q (w 0xf8a0aec27f04c5 0xa7c2dc416784fe 0x5ae15085b882d3 0x16e20bdc27f101d) (w 0x206c2dc417d852a 0x37613f80dc8307 0x16e20c3c5dd0b71 0x9fc0a14189852e)) (q (w 0x63e13f860c8287 0x2c7a0cdcd210b71 0x1dd42dc41a384fe 0x42e13f810a834b) (w 0x28320d3c36d0b71 0x1dc2dc41a984fe 0x6b617c85b880ef 0x5fa0c0c27f0301))))))) (q (q (q (q (q (q (w 0x21c2dc417f84fe 0x9e13f8026810f 0x164a0d7c76f0b71 0x189c03841b1800a) (w 0x1cf42b985b10362 0x15c004873b0e82 0x6ce313816280e3 0x22a0e1c5b10362)) (q (w 0x256c531804101b2 0x742ce8165016e 0x6cc004873700ae 0x15c0d8800900e2) (w 0x6da020c009015a 0x6c43138009015a 0xf54020805500ae 0x1c60428c648083))) (q (q (w 0x13e2045c1750285 0x64056c14302b6 0x1cbc1728d0d0c4e 0x240208c4d0c16) (w 0x1cf200cc0570362 0x273c2d980670116 0x15c3a080190e86 0x10462687371a1a)) (q (w 0x54c57b40198012 0x2a4626408b815a 0x6c431380090082 0x15dc14140a980ae) (w 0x2a42d980670e7a 0x343402080570032 0x661ea80090e6e 0x641e8802500ad)))) (q (q (q (w 0x2401180608033 0x3e2020c1030032 0x68400c87590276 0x189c00481630082) (w 0x1cc1ea80410362 0xec00c404187aa 0x15a43c140198082 0x19ba01dc0cb0f1e)) (q (w 0x261e880090032 0x1d04096805d0e79 0x24003895d0e76 0x1060ce80198632) (w 0x12bc0698c1f018d 0x167439887370c8e 0x167439885390132 0x1c3a080190082))) (q (q (w 0x70c1f640198012 0x1cc43978743073a 0x1c07d40418012 0x284c4e340578012) (w 0x191c257846f001e 0x1cc439b804f00ae 0x1cf43a18009000e 0x640208009000e)) (q (w 0x1c18c873b12ba 0x50c41f40198012 0x6c00c40418a1a 0x10602080188037) (w 0x1e6202bc83f0031 0x1e8c3d287a90a5a 0x219202ec0090f3e 0x202c0df894f0946))))) (q (q (q (q (w 0x1ec4091812110b2 0x6402080090f76 0x1ce096825c80c3 0x15c03081231a69) (w 0x216412181bc8153 0x34ca05bc33b0012 0x6405480b710b2 0xb9c24d40a980c2)) (q (w 0x1c3205bc7f70566 0x20411e80d115b2 0x49405381c700e2 0x15c05b81a1000a) (w 0x18405487e50fe2 0x64096800900ba 0x18631c872280bb 0x10602e804100f9))) (q (q (w 0x1e643db89f300b5 0x23ca02dc12d0012 0xcec02b80731546 0x3a02ec04100b6) (w 0x72427683590296 0x1c00d89210382 0x17402d80190012 0x2ec05e400f8082)) (q (w 0x3e020812d001e 0x1043de86410389 0x6404680090f32 0x1e7a00dc0090f6a) (w 0x10400d8123022e 0xdd44e4819e80b7 0x37c079826b027a 0xab410a86d1064e)))) (q (q (q (w 0x19a02ec33b07d6 0x16c09681b7159a 0x2b8a007c019001e 0x52443b8067892a) (w 0x1b4419382df01be 0x1d32038c14b0676 0x37c320814900ce 0x1b44193807105be)) (q (w 0xd6410a814b0ac6 0x3c2fb865509da 0x7240e3823d107e 0x4b400d833b0382) (w 0x16c0d080410032 0xe7402e883e801f 0x1f743ef89210fce 0x6c4007879f0f62))) (q (q (w 0x4b4004805b0342 0x15a007c0410032 0x3c05d87f1032e 0x322007c12d0082) (w 0x66398873b0132 0x242a00dca2b0e85 0x1c2c25580a5057e 0xfb41ca839b1376)) (q (w 0x1409c40418e7a 0xc6400c80d680af 0x4ac08f40198e62 0x143c0208b410092) (w 0x3c00c8c430c16 0xc644ae87310e5e 0x3c02b8009000e 0x4cc48082d88033)))))) (q (q (q (q (q (w 0x20fc00c4041839a 0x640bf80ec8033 0x10408f4019801e 0x1144f181908083) (w 0x1d8a022c65b0c86 0x126287897300a6 0x14e00c8d090389 0xe0c0d081d100c1)) (q (w 0x14c67780bb0092 0x1eec3d4800f0632 0x6400480070e82 0x6441f87408093) (w 0x4b40cb8009000e 0x2ea029c0190fe2 0x1d0402480530082 0x24003800f0032))) (q (q (w 0x662868062801f 0x215a020c0d5001d 0x3c02a81150a36 0x1c7a029c71d0093) (w 0x14bc02985b10092 0x640098c9f01e2 0x1cf2024c319001e 0x8fa029c73b0b62)) (q (w 0x16202bcce70092 0x3c4af8a2d087a 0x339c029804900ae 0x15412e883f0082) (w 0x972024c12d001e 0x12202bc12d00aa 0x6600780190272 0x27940d58a71194d)))) (q (q (q (w 0x296c4f2405989ce 0x1240078019091e 0x4bc54980508033 0x6628680190093) (w 0x1d0a02bc057001d 0x4a02dc73d0cd2 0x136c380405d81d2 0xc6407880e50026)) (q (w 0x4c6aa830280c3 0x16c4030804300c7 0x2aa400940438632 0x21c0d284a900c3) (w 0x13c02180911836 0x6412d8319001e 0x6641f80570082 0x1ed40908a9b1029))) (q (q (w 0x4b412e80188087 0x14a00cc00f00aa 0x339c4f981b5020a 0x14e00c80090082) (w 0x1040bd883f00b1 0x3c004801900a6 0x11840c485ca801f 0x102407f40198b3e)) (q (w 0x290c0c98a25053a 0x106581883f03d6 0x3c029c1eb12bd 0x441f872e801f) (w 0x20fc39840578012 0x20fc058873680cf 0x408880570c86 0x15e0048319001e))))) (q (q (q (q (w 0x464038c1af03a9 0x15e41f8057001e 0x3dc039c1711759 0x4444b78737036e) (w 0x3c000860b00ae 0x1c40d3407d8012 0x15c004800f00fa 0x2643a14057907e)) (q (w 0xc643a08881150e 0x4398872f00e3 0x1c2a03ec009001e 0x1c439840818c72) (w 0x740b2809280e3 0x21c48484ac810f 0x44439b807100ee 0x1c618c87411102))) (q (q (w 0x7429281ad0125 0x6e04087410036 0xc4423e819b1929 0x74a03bc0050342) (w 0x1c400d80771202 0x1d04440872f0e62 0x2400780010632 0x5ba00dc83f00ae)) (q (w 0xe9c3d240578222 0x2400d87a90f32 0x44405787b680e3 0x2400780010036) (w 0xa2c1a1407780e2 0x6c19d864307e2 0x1de03b80710103 0x44403b849b0fed)))) (q (q (q (w 0x6c004800f0002 0xd42038c0710c86 0x15c0888799018a 0x2400780010036) (w 0x49c2d9811a80ef 0x3c00081110f4a 0x21e038801b0012 0x21c1a880750c0d)) (q (w 0x400d80570222 0x15e0388009001e 0x6c3d285b3013d 0x156c0bc84f2810f) (w 0x1532046c1a1048e 0x1fe4049c39d0502 0x21c1a885b3011a 0x44419d8057008a))) (q (q (w 0x2400780010036 0x1fda022c07700e2 0x44402287a9015e 0x6c004800f0002) (w 0x15e0888350808b 0x1c540a58b7b1691 0x1ec404187bd0376 0x1cc43dd8799008a)) (q (w 0x8c004800f0002 0x20c02f4071801e 0x243d483a50f3e 0x1de041804480bf) (w 0x572043c089031d 0x159467e80c10576 0x14445c8bf30572 0x50c5bd8661010e)))))))) (q (q (q (q (q (q (w 0x1dc03e8081009e 0x4088831900be 0x1c40228009001e 0x8c007405f8036) (w 0x46a02fc05f00e3 0xe43cf812700ea 0x84c19440778012 0x2ac036407d81e6)) (q (w 0x1a740a2815f014e 0x93403e8003030a 0xdfc1be83b703de 0x120c2f58c31072a) (w 0x15642a985db0bae 0x190c17281b10222 0x1d43d840038a92 0xc5a0406d8e62))) (q (q (w 0x11402f80770036 0x3c00480010222 0x12bc08e896e8007 0x1d404987e680fb) (w 0x1b4321833b00fa 0x44403b800300ae 0x402f801b008a 0x1f92001c009001e)) (q (w 0x15c001874100ea 0x3c000811100ee 0x3c011805f0012 0x31340c0883e8007) (w 0x2400780010006 0xe03a81b68003 0x200dcaf10ddd 0x5ac2b640459606)))) (q (q (q (w 0x22842be84151016 0x3c0b381af00a2 0x15e00483190002 0x145c32f8c110351) (w 0x21c362405f8b46 0x1b60db85b30122 0x15402f80450016 0x402b883f0c42)) (q (w 0x15424d87a48017 0x44b2800a808b 0xe4074400b801e 0x165202bc0090e5e) (w 0x25ba03ac04f02ba 0x5a4151407780e6 0x16540c181af00a2 0x21fa040c00f12be))) (q (q (w 0x204044c60111d2 0x1d44af800b001e 0x257c005800f0112 0x153c26080b280eb) (w 0x259c0be81a309f2 0x15dc67e871915fe 0x257c203840b00ea 0x1d600780010012)) (q (w 0x11631080450001 0xc0c630814d0e29 0x1e643de806705ca 0x6bc100800b0012) (w 0x19e027800f00ea 0x3c40a6852f0e49 0x20617687430606 0x2043f3839d09b9))))) (q (q (q (q (w 0x4c281806700ae 0x2c0c41f820100a2 0x16542c781af0b36 0x1540078319009e) (w 0x1d40aa800b0002 0x19e0ca80ac80af 0x243db85b302ad 0x4c01381568103)) (q (w 0x15c02282e500ce 0x3c00080550c42 0x1b402d40278632 0x19c0098081004e) (w 0x15c027804505ca 0x3c00080550632 0x409a800b0c42 0x1cc13b400b801e))) (q (q (w 0x20441f81af12de 0x2c0d880090f32 0x3c0008135009e 0x5b4483880a804f) (w 0x7240da883f010e 0x243cf8039024e 0x20fc03b82008073 0x25ba022c04f035e)) (q (w 0xc00484af0116 0xe4172862100aa 0x2c0008045004e 0x7c004800f00ea) (w 0x3c0048135008a 0x1d4310800100aa 0x122001c0710016 0xb8c024400b8856)))) (q (q (q (w 0xc64000801f8856 0x10ac1a5800f0006 0x59a000c00f0006 0x355c39640038012) (w 0x20fc00480070002 0x9e000803a801f 0x32c05140399aae 0x12a01dc00f0002)) (q (w 0xe401d85f504ae 0x26c436a403b801e 0x1e2c3c8803b007e 0x60c0c9403b8002) (w 0xe449b81db0daa 0x1e443c180090f0a 0x401d87970e5a 0xe401f80a08073))) (q (q (w 0x1e44396803b0f2e 0x400487850f06 0x3d201cc83f1aae 0x7c6ab803b8002) (w 0x3e6ab800f0072 0x40078d570049 0xe604d81b6801f 0x32c004800700aa)) (q (w 0x404b8001001e 0x1ec08c403f9aae 0x20fc000800f007e 0xec020400f9aae) (w 0x2439680070032 0x3e41f8001001e 0x3d421581870cfd 0x25a007c00f0002)))))) (q (q (q (q (w 0x4004800f000e 0x66246803c801f 0x4fa007cd57001d 0xf60008795004a) (w 0x343c01e89e30de9 0x1cb4334879700be 0x1e0c01287910f2a 0x2400380010f0a)) (q (w 0x27544704025801e 0x24003873d0e62 0x94018800f07be 0x1cec2da82b4804b) (w 0x439689d5001e 0x30a01ec009000e 0x3c000878f0b6a 0x433b8032807f))) (q (q (w 0xf41ef8025007e 0xce0cb873a804b 0x314447081470e79 0x4007872d0062) (w 0x2400387410e62 0x226c2818050807b 0x313401e8743073a 0x943a0872f0e62)) (q (w 0x1cb201fc009000e 0x94626800100d2 0x1d0a020c009000e 0x1cf42358041026e) (w 0xc46268c5111c2 0x1d0439787310e5a 0x1c000800f004a 0x15e40a740418012)))) (q (q (q (w 0xf401f87431616 0x238439e80410e6e 0x940078c4d18a2 0x1cb401887310e82) (w 0xf600480070002 0x1cb4018849b001d 0xf400288a70002 0xf2002c009000e)) (q (w 0x1439e802500fa 0x31340118009000e 0x160048007004a 0x94007803b0301) (w 0x1c1ef8004800f 0xe001800e800b 0x3a003c17f001d 0x96002805511c2))) (q (q (w 0x3c0bd80a30009 0x1cc400380288063 0x21841e440298012 0x2c0c35f83530a52) (w 0x1424780090096 0x140c0b0821a807b 0x188c15987df08f6 0xc401e8015187a)) (w 0x1400185d90052 0xac007001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,12483739806),(2,2031802),(3,15436562547),(4,1581242),(5,138554573119602),(6,9298275986130812846194),(7,1523758),(8,657604719695413264),(9,14362787926),(10,76473413563731747966009376),(11,2393606614691834101841524385112086),(12,1121513417150193778),(13,1121508468004732952),(14,139104395567159),(15,1121528264114225266),(16,14429708423),(17,15503990899),(18,102262501154881),(19,1080990366889853043),(21,963872583026892910),(22,1116979575516299294),(23,16711606407),(25,8486213909725646807070),(26,131950657454192),(27,508942495712092192),(28,1035951621568151662),(29,12483739763),(30,1139528915708444786),(33,4665429613482487815263634867019823),(36,16913400034),(37,1139547609688105074),(38,136905372786913),(39,139),(40,1802374),(41,1974458),(42,16711630971),(44,1121520015159574561),(46,963870379506663455),(48,7896026203895711924255),(49,7896026148918587023382),(50,37783470306988179847577632),(57,1286291),(60,14228267147),(61,123707273224246),(65,2072817),(71,5829819724262903169071),(72,16107331696),(74,15503990999),(76,9335137935332045414432),(78,15100780697),(82,9335169517713907490961),(90,1974498),(92,8522940760284646006806),(95,136904634540246),(102,221199),(103,1117015865104449568),(109,138552894513267),(110,8523413693779313475631),(112,16980254908),(113,1135012671697158205),(115,1139547061341700304),(116,47832447057951),(122,12214755382),(126,12081004712),(128,139104932274290),(131,9150625515233591164959),(132,118205755318287),(133,1040449723637317679),(134,1117019716215029874),(135,7896026148918587023374),(137,11031603344631304355874),(144,105562713768000),(145,8120967200),(148,711631420736790558),(152,114905475375136),(154,16712081639),(160,1346594981489491974),(161,15168127023),(169,15503794321),(185,549502384041549871),(187,1080899647851282467),(189,131956831281199),(192,127006076190767),(197,17594266632206),(198,17594266599438),(202,15503958231),(203,67078128984111),(204,123707944321057),(213,864778000075456545),(219,8188248174),(220,10670751777),(229,1121511768084078706),(237,118209714733110),(241,1013415479879106593),(242,1116998272919207993),(244,16980435058),(245,16174915770),(253,124804368777350),(255,92918531571846),(257,99515601338502),(264,41210936098284319352232472753111040031),(279,1139547609016713330),(282,136905372647629),(287,16980303986),(297,1342104577746755594),(300,292766414593589277),(302,1080990362594361391),(303,1139528917520367730),(304,127005807984726),(333,105563720744993),(337,1080987070703468686),(356,131952066560054),(359,67706930159792553322397729),(364,1139547061341569176),(369,1139547610426032242),(376,100617327632498),(417,67077927714871),(432,9335137963375833579550),(433,16175128690),(452,16980222139),(453,1139527816330846322),(460,14430134386),(468,16175128791),(471,9334903784441547784225),(514,2072730),(530,1008911880251703329),(533,15504007282),(562,15101231313),(580,14295916658),(585,118211661160562),(586,14161174642),(590,963870386419859479),(596,1261710),(599,1008911880251637793),(646,15436898419),(664,13423304861),(680,12550561906),(708,15101026461),(724,1139547610761625714),(733,76169041809058652980764698),(762,126458199982199),(766,1135024763170676851),(769,139104932765884),(770,9150670508343744839794),(789,16175079566),(812,76171181775474298347446304),(844,594266230811238884687697133593),(856,711649014735487006),(873,16174424206),(916,391843406298734618),(917,16711950557),(932,819735405792378934),(938,508942495175229478),(1025,1080969473349263407),(1027,127008760782983),(1029,1646734),(1042,292764214429425678),(1045,62128917184544),(1048,14228791441),(1060,136354878374007),(1066,4612122903329330561056),(1071,116006396289046),(1083,1134987379708313724),(1086,9799024774),(1104,16980353224),(1106,391843406298734606),(1164,544983387358937113),(1174,16174973137),(1183,139104396001450),(1186,508942496047685664),(1193,14429937811),(1196,14027391130),(1198,9150449851754554531870),(1207,1008911880251736097),(1217,15503909006),(1230,118211594076295),(1237,8486186851289478258712),(1242,5030631850959625915620378968064030),(1247,6715263390866586460175),(1269,127008023134358),(1289,1704071),(1292,14430126215),(1297,15503310983),(1313,1974481),(1315,126456051982451),(1323,15101239506),(1358,16980517068),(1361,508942495779250208),(1400,16711778457),(1409,16711868620),(1435,15436792016),(1444,13423059098),(1499,819735406262214710),(1525,292759816382890001),(1531,4612194960922563051549),(1556,1135024762096869462),(1563,16174940333),(1574,127004197142558),(1600,1040418383730794526),(1647,90069032106221259437998118),(1662,16174915754),(1671,4464621008332886638617),(1677,8855473083357954695207),(1679,105563787100214),(1688,85214298890254),(1692,139104395788476),(1699,1531950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x10f422889450241 0x14040a680e30a56 0x21f417884950032 0x240278051006a) (w 0x54002802f001e 0x23a003c003000e 0x144450880b02a6 0x16cc0154015809e)) (q (w 0x13c0288035032a 0xc0178055001e 0x1c0c08007000a 0x1cac0284007801e) (w 0x1c0028003005e 0x13c03981fa800f 0x25bc017800f0286 0x1c00480050006))) (q (q (w 0x14004800700b2 0x1e11a8a9c8007 0x9a001c0530005 0x347a00cc00307be) (w 0x9e00180010012 0xc00080250591 0x1e41514025804e 0x124c0e54029810a)) (q (w 0x12c01e80290e92 0x140108001099a 0x21543cb40218006 0x1e442fa82b30042) (w 0x3c00087830f16 0xf7c00c8025004e 0xec00f40198006 0xc1ef8019000a)))) (q (q (q (w 0x1e3c2fa81968033 0x7c0f58b02803f 0x1402a800f026a 0xc1ef80190002) (w 0x1e3c2da80388033 0x1402a800f0002 0x7e00183df0032 0x1ec38882b304b1)) (q (w 0x243c287830f22 0xf7c00c800f0002 0x6400f804d0006 0x400181b9000a) (w 0x2001c3670003 0x4240c54005879e 0x3e0ac80008013 0x94a00cc1510001))) (q (q (w 0xf5c000401f8006 0x966a380008043 0x2013c3db0001 0xe1400040298722) (w 0xbe1c380008057 0x2018c38d0001 0x154400040358712 0xee0018cde8073)) (q (w 0x201ec5310001 0xebc000403f8b12 0x64a980008083 0x122001c003002d) (w 0xea00bc4050a1a 0x6a01dc2670226 0x2d200dcaa30672 0x30a200bc0170a1a))))) (q (q (q (q (w 0x7a022c0db114a 0x1b8a00fc0470282 0x34c4035806f0da6 0x940cb8017004a) (w 0x291c0128033148e 0xce523802504ba 0x36c61485bb0e85 0x5c09e80330c7e)) (q (w 0x12e014893e808f 0x4f40048061002d 0x2512004c0170066 0xacc01b87550076) (w 0x12c39e8aa30666 0x16d410a80050e62 0x2439387390e76 0x11c00b850d004a))) (q (q (w 0xc430180ce8013 0x11442cc883108da 0x1cb40c5806b137e 0x143401280470012) (w 0x1d3a004c017027a 0x982018c1ef02ee 0x201c06e40338e52 0xd8201bc0251306)) (q (w 0x14398801d0132 0x1439889b5003b 0xd400d403b804a 0x1cc400e873d0076) (w 0x5200dc025000a 0xd458140159446 0x560358014803b 0x24012801d021e)))) (q (q (q (w 0x254083401d8036 0x7600e801b0012 0x2401280151149 0x3d400d801d0026) (w 0xa4c132801e802b 0x107c43b401b8522 0x1ac2548455001e 0x18fc06d85fd008a)) (q (w 0x176c18e801a803b 0xdc4f585490902 0x3bc0c580310026 0x63406f80eb01e2) (w 0x1c0a00dc621004a 0x43c3db84db104a 0x6c2d987b70422 0x6e00e8621004a))) (q (q (w 0xd0a00fc1730049 0x760048015003a 0x24422a841f03f5 0x742d9804f0092) (w 0x5400d806b004a 0x4a00dc0050012 0x6c0c680f10752 0x334019401b8012)) (q (w 0x6e00d806b0012 0x107c237800f0021 0x13c22a84510952 0x1d0c640801e801f) (w 0x1cf400d8009002a 0xb439b40118036 0x6c0048023026a 0x2601080f50022)))))) (q (q (q (q (q (w 0x12bc00c81531691 0x6400b800912de 0x78c008c00912de 0x14008803f0012) (w 0x1c0c5fb86ec8013 0x4632c83390e12 0x7a4004c0270011 0x1041c580a4802b)) (q (w 0x5e004829b0356 0x1ed407286250005 0xe39886f90f0a 0x1e1200dc009047d) (w 0x84009873101d2 0x127442f8012803b 0x2cda00fc0210bea 0x7c117802b01c2))) (q (q (w 0x6c004802105c6 0x1fdc68d8918803f 0x4c55187910e06 0x9400e801f03ca) (w 0x6e00d80150042 0x2c0c2d4802f19f9 0x97a00ec0090b3a 0x119c4968d390056)) (q (w 0x54004801d01ce 0x5400382d8802b 0xc01240078036 0x5a001c0090042) (w 0x1e003842500b2 0x2a00ac6990ddd 0x241b18009000e 0x6e09481b6802f)))) (q (q (q (w 0x1e1200ec3991431 0x2401080250086 0x9401e8010803f 0xa4441289aa8023) (w 0x202c234806b1006 0x284c012817b0022 0x13c004803910fa 0x4c405f878a8023)) (q (w 0x7c0098a130022 0xe443e801d0bea 0x15240048021009e 0x940bd80070092) (w 0x17d400f8015002e 0xe42a4887d003a 0x2400380210092 0x5c012817b009e))) (q (q (w 0x80c0ff80fc8027 0x290c61b80391426 0x4c00ac009009e 0x8405c87848027) (w 0x4c3dd81e50012 0x1be4010878501ca 0x92001c0030e62 0x5e00480210216)) (q (w 0x3c01c88070019 0x13c004842b0016 0x9400b849d17d6 0xc0108013000e) (w 0x1812006c009189a 0x4008800f803a 0x24010804f03b6 0x4c0068003000e))))) (q (q (q (q (w 0x460108062800f 0x2edc3c5862b0f21 0x1e5436a81231a1e 0x2fac01c80110dea) (w 0x127401280090042 0xc0108013000e 0x44ce86b08007 0x92003c04f0732)) (q (w 0x1272008c0090036 0x85419380df000e 0x2124001872d0e76 0x9400981e5001a) (w 0x1092001c0090042 0x1401380030332 0x400e887c8007 0x2a000c009009e))) (q (q (w 0x2401082e306c6 0x1c00b810c800f 0x2408040078012 0xa42ca400b8006) (w 0x2bc4274843f12b2 0xe40fd8a130006 0x240058049009e 0x402e400b802a)) (q (w 0x364da87308003 0x1d2441584571425 0x34000878b0f22 0x24012804f0072) (w 0x13c00740018016 0x3602e80090072 0x1d043a180650021 0x34398895d0e6e)))) (q (q (w 0x404180071092 0x8400580cf0016 0x1e2448a568003 0x1c2328a1310f9) (w 0x4004804f0072 0xe403f82ce8003 0x2414d80190952 0xc04e8001095e)) (w 0x1401380010536 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h95 h97 h103 h108 h109 h114 h117 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),Z3001⟩,⟨(R u103 Z335 103),Z1130,Z2064,(R u63 Z3269 63)⟩,⟨Z545,(R u18 Z1299 18),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z3934⟩,⟨Z729,(R (R Z1471 u31 31) u157 157),Z2690,Z4033⟩⟩,⟨⟨(R u65 Z116 65),Z953,Z1792,(R u63 Z3031 63)⟩,⟨Z391,(R u95 Z1172 95),(R u34 Z2135 34),Z3491⟩,⟨(R (R Z588 u44 44) u140 140),(R (R Z1362 u31 31) u155 155),Z2369,Z3958⟩,⟨Z777,Z1509,(R u117 Z2783 117),Z4057⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1008 82),(R u98 Z1944 98),(R u63 Z3128 63)⟩,⟨(R u65 Z440 65),Z1212,(R u108 Z2198 108),Z3774⟩,⟨Z630,Z1407,(R u108 Z2472 108),Z3979⟩,⟨Z793,Z1541,Z2898,Z4085⟩⟩,⟨⟨Z288,(R u117 Z1069 117),(R u103 Z2040 103),(R Z3229 u128 128)⟩,⟨Z513,Z1236,(R u108 Z2265 108),Z3910⟩,⟨(R Z694 u142 142),Z1440,(R Z2619 u179 179),Z4009⟩,⟨Z819,(R u127 (R u95 Z1599 95) 127),Z2958,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z910 82),(R u98 Z1736 98),Z3010⟩,⟨(R u103 Z344 103),Z1142,(R u109 Z2096 109),(R u63 Z3273 63)⟩,⟨Z550,(R u82 Z1319 82),Z2345,Z3939⟩,⟨(R (R Z747 u31 31) u143 143),(R u95 Z1476 95),(R Z2696 u114 114),Z4039⟩⟩,⟨⟨(R u65 Z127 65),Z964,(R u98 Z1826 98),Z3071⟩,⟨Z401,Z1185,(R u98 Z2152 98),Z3521⟩,⟨(R u108 Z595 108),(R (R Z1367 u31 31) u155 155),Z2375,Z3962⟩,⟨Z781,Z1516,Z2793,Z4063⟩⟩,⟨⟨(R u65 Z221 65),Z1021,(R Z1955 u101 101),Z3187⟩,⟨(R u65 Z447 65),Z1218,(R (R Z2222 u111 111) u123 123),Z3895⟩,⟨Z646,Z1424,Z2488,Z3984⟩,⟨Z797,Z1547,(R (R Z2907 u119 119) u128 128),Z4097⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1087 18),(R u103 Z2044 103),(R u63 Z3235 63)⟩,⟨Z522,Z1265,(R u108 Z2269 108),Z3916⟩,⟨Z705,Z1452,(R (R Z2641 u119 119) u123 123),Z4014⟩,⟨Z823,(R (R Z1627 u31 31) u160 160),(R (R Z2964 u123 123) u125 125),Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z926,(R Z1768 u39 39),(R Z3016 u114 114)⟩,⟨Z353,(R (R Z1154 u31 31) u151 151),(R u109 Z2103 109),Z3321⟩,⟨Z556,(R u82 Z1331 82),(R u109 Z2359 109),Z3944⟩,⟨Z752,(R u95 Z1487 95),(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z4046⟩⟩,⟨⟨Z139,(R u18 Z972 18),(R u108 (R u98 Z1836 98) 108),(R (R Z3094 u44 44) u188 188)⟩,⟨Z406,Z1190,(R u98 Z2160 98),Z3613⟩,⟨(R u108 Z601 108),Z1394,(R u63 Z2401 63),Z3966⟩,⟨Z785,Z1532,(R u63 Z2811 63),Z4070⟩⟩,⟨⟨(R u65 Z232 65),(R Z1046 u53 53),(R (R (R u103 (R Z2008 u101 101) 103) u111 111) u119 119),(R Z3201 u190 190)⟩,⟨Z455,Z1225,(R u108 Z2254 108),Z3899⟩,⟨(R u109 Z654 109),Z1429,(R (R Z2538 u97 97) u114 114),Z3988⟩,⟨Z810,(R u127 (R u95 Z1586 95) 127),Z2912,Z4116⟩⟩,⟨⟨Z314,(R u82 Z1113 82),Z2051,(R u63 Z3241 63)⟩,⟨Z531,Z1277,(R u108 Z2273 108),Z3921⟩,⟨Z718,Z1456,Z2647,Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u160 160),Z2978,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z949,Z1780,(R u63 Z3024 63)⟩,⟨Z383,(R u95 Z1160 95),Z2117,Z3422⟩,⟨Z560,Z1341,(R u109 Z2364 109),Z3950⟩,⟨(R u95 Z762 95),Z1502,(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z4050⟩⟩,⟨⟨Z185,(R u82 Z998 82),(R u98 Z1841 98),(R u108 Z3113 108)⟩,⟨(R u1 Z423 1),Z1197,(R (R Z2192 u44 44) u171 171),Z3651⟩,⟨(R u108 Z611 108),Z1400,(R (R Z2458 u44 44) u176 176),Z3973⟩,⟨Z789,Z1536,Z2862,Z4076⟩⟩,⟨⟨Z275,(R u117 Z1058 117),Z2025,(R (R Z3224 u125 125) u128 128)⟩,⟨Z498,Z1229,(R u108 Z2258 108),Z3903⟩,⟨(R u109 Z663 109),Z1436,Z2594,Z3996⟩,⟨Z815,(R u127 (R u95 Z1594 95) 127),(R Z2935 u185 185),Z4122⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1120 82),Z2055,(R u63 Z3265 63)⟩,⟨Z541,Z1286,(R (R (R u109 (R Z2323 u101 101) 109) u111 111) u125 125),Z3925⟩,⟨Z722,Z1466,Z2679,Z4028⟩,⟨(R u82 (R u65 Z864 65) 82),(R u95 Z1637 95),Z2994,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),Z3003⟩,⟨(R u103 Z336 103),Z1133,Z2080,(R u63 Z3270 63)⟩,⟨Z546,(R u18 Z1306 18),Z2329,Z3936⟩,⟨Z735,(R (R Z1473 u31 31) u157 157),Z2691,Z4034⟩⟩,⟨⟨(R u65 Z118 65),Z961,(R Z1796 u97 97),(R u63 Z3035 63)⟩,⟨Z395,(R Z1178 u119 119),(R u108 (R u98 Z2145 98) 108),Z3495⟩,⟨(R (R Z590 u44 44) u140 140),(R (R Z1363 u31 31) u155 155),Z2370,Z3959⟩,⟨Z778,Z1510,(R u117 Z2787 117),Z4059⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1009 82),(R u98 Z1948 98),(R u63 Z3137 63)⟩,⟨(R u65 Z441 65),Z1214,(R u108 Z2200 108),Z3849⟩,⟨Z632,Z1412,(R u108 Z2474 108),Z3980⟩,⟨Z794,Z1542,Z2901,Z4087⟩⟩,⟨⟨Z289,Z1070,(R u103 Z2041 103),(R u63 Z3232 63)⟩,⟨Z517,Z1247,(R u108 Z2266 108),Z3912⟩,⟨Z700,Z1442,(R Z2620 u179 179),Z4010⟩,⟨Z820,(R u95 Z1600 95),(R (R Z2959 u123 123) u125 125),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1739 98),(R Z3012 u114 114)⟩,⟨(R u103 Z345 103),(R (R Z1150 u31 31) u151 151),(R u109 Z2097 109),(R u63 Z3274 63)⟩,⟨Z551,(R u82 Z1323 82),(R u109 Z2356 109),Z3940⟩,⟨(R (R Z748 u31 31) u143 143),Z1478,(R Z2697 u114 114),Z4041⟩⟩,⟨⟨(R u65 Z128 65),Z966,(R u108 (R u98 Z1827 98) 108),Z3075⟩,⟨Z403,Z1186,(R u108 (R u98 Z2154 98) 108),Z3524⟩,⟨(R u108 Z598 108),(R u95 Z1368 95),Z2381,Z3963⟩,⟨Z782,Z1528,Z2794,Z4064⟩⟩,⟨⟨(R u65 Z225 65),Z1023,(R u103 Z1991 103),(R Z3198 u190 190)⟩,⟨(R u65 Z449 65),Z1222,(R u108 Z2250 108),Z3896⟩,⟨(R u109 Z648 109),Z1426,(R Z2511 u53 53),Z3985⟩,⟨Z805,Z1548,(R (R Z2909 u119 119) u128 128),Z4099⟩⟩,⟨⟨Z300,(R u82 Z1103 82),(R u103 Z2045 103),(R u63 Z3237 63)⟩,⟨Z524,Z1267,(R u108 Z2270 108),Z3917⟩,⟨Z714,Z1453,(R (R Z2642 u119 119) u123 123),Z4016⟩,⟨Z828,(R (R Z1628 u31 31) u160 160),Z2965,Z4149⟩⟩⟩,⟨⟨⟨Z88,Z934,(R u103 Z1777 103),(R Z3017 u114 114)⟩,⟨(R Z377 u136 136),(R (R Z1155 u31 31) u151 151),Z2106,Z3325⟩,⟨Z557,(R u82 Z1332 82),(R u109 Z2361 109),Z3945⟩,⟨(R u95 Z753 95),(R Z1498 u125 125),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4047⟩⟩,⟨⟨Z172,(R u18 Z981 18),(R u98 Z1837 98),(R (R Z3096 u44 44) u188 188)⟩,⟨(R u1 Z411 1),Z1191,(R u98 Z2161 98),Z3632⟩,⟨Z605,Z1395,Z2435,Z3967⟩,⟨Z786,Z1533,(R u63 Z2815 63),Z4071⟩⟩,⟨⟨(R u65 Z237 65),(R Z1048 u53 53),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3220⟩,⟨Z459,Z1226,(R u108 Z2255 108),Z3900⟩,⟨(R u109 Z657 109),Z1430,(R u34 (R u18 Z2551 18) 34),Z3989⟩,⟨Z812,(R u127 (R u95 Z1588 95) 127),Z2922,Z4118⟩⟩,⟨⟨Z317,(R u82 Z1114 82),Z2052,(R u63 Z3242 63)⟩,⟨Z532,Z1280,(R u108 Z2274 108),Z3922⟩,⟨Z719,Z1457,Z2652,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1633 95),Z2990,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z950,(R u103 Z1789 103),(R u63 Z3025 63)⟩,⟨Z385,Z1161,(R u34 Z2122 34),Z3428⟩,⟨Z564,Z1349,(R u109 Z2365 109),Z3952⟩,⟨(R u95 Z764 95),Z1503,Z2753,Z4051⟩⟩,⟨⟨Z186,(R u82 Z999 82),(R u34 Z1916 34),(R u108 Z3117 108)⟩,⟨(R u1 Z424 1),Z1199,(R (R Z2193 u44 44) u171 171),Z3756⟩,⟨Z612,Z1401,(R Z2459 u176 176),Z3975⟩,⟨Z790,Z1538,Z2866,Z4077⟩⟩,⟨⟨Z282,(R u117 Z1059 117),Z2028,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1230,(R u108 Z2259 108),Z3904⟩,⟨(R u109 Z664 109),Z1437,Z2607,Z3999⟩,⟨Z816,(R u127 (R u95 Z1595 95) 127),(R Z2938 u185 185),Z4123⟩⟩,⟨⟨Z331,(R u82 Z1121 82),Z2056,(R u63 Z3266 63)⟩,⟨Z542,Z1287,(R (R u109 (R Z2324 u101 101) 109) u111 111),Z3926⟩,⟨Z723,Z1467,Z2680,Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),(R u95 Z1640 95),Z2995,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z3004⟩,⟨(R u103 Z341 103),Z1136,(R u109 Z2091 109),(R u63 Z3271 63)⟩,⟨Z547,(R Z1311 u154 154),Z2342,Z3937⟩,⟨Z737,(R u95 Z1474 95),Z2692,Z4035⟩⟩,⟨⟨(R u65 Z125 65),Z962,Z1799,(R u63 Z3036 63)⟩,⟨Z399,Z1182,(R u98 Z2148 98),Z3496⟩,⟨Z593,(R (R Z1364 u31 31) u155 155),Z2371,Z3960⟩,⟨Z779,Z1513,(R u117 Z2788 117),Z4061⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1011 82),(R u98 Z1949 98),Z3177⟩,⟨(R u65 Z443 65),Z1215,(R u108 Z2205 108),Z3854⟩,⟨(R Z640 u45 45),Z1413,(R u108 Z2479 108),Z3982⟩,⟨Z795,Z1545,Z2904,Z4091⟩⟩,⟨⟨Z293,(R u18 Z1077 18),(R u103 Z2042 103),(R u63 Z3233 63)⟩,⟨Z518,Z1248,(R u108 Z2267 108),Z3914⟩,⟨Z702,Z1444,Z2623,Z4011⟩,⟨Z821,Z1606,(R (R Z2960 u123 123) u125 125),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3013 u114 114)⟩,⟨(R u103 Z346 103),(R (R Z1151 u31 31) u151 151),Z2100,Z3317⟩,⟨Z554,(R u82 Z1325 82),(R u109 Z2357 109),Z3942⟩,⟨(R (R Z749 u31 31) u143 143),Z1481,(R Z2699 u114 114),Z4042⟩⟩,⟨⟨(R u65 Z129 65),Z969,(R u98 Z1828 98),(R (R Z3092 u44 44) u188 188)⟩,⟨Z404,Z1187,(R u108 (R u98 Z2157 98) 108),Z3553⟩,⟨Z599,(R u95 Z1379 95),(R u63 Z2388 63),Z3964⟩,⟨Z783,Z1529,Z2795,Z4065⟩⟩,⟨⟨(R u65 Z226 65),Z1025,(R (R (R u103 (R Z2005 u101 101) 103) u111 111) u119 119),(R Z3199 u190 190)⟩,⟨(R u65 Z450 65),Z1223,(R u108 Z2252 108),Z3897⟩,⟨(R u109 Z651 109),Z1427,(R Z2513 u53 53),Z3986⟩,⟨Z807,Z1551,(R (R Z2910 u119 119) u128 128),Z4101⟩⟩,⟨⟨Z305,(R u82 Z1107 82),(R u103 Z2046 103),(R u63 Z3238 63)⟩,⟨Z528,Z1268,(R u108 Z2271 108),Z3918⟩,⟨Z716,Z1454,(R (R Z2645 u119 119) u123 123),Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u160 160),Z2966,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z935,(R u103 Z1778 103),(R u63 Z3019 63)⟩,⟨Z380,(R u95 Z1157 95),(R u109 Z2109 109),Z3327⟩,⟨Z558,(R u82 Z1334 82),(R u109 Z2362 109),Z3946⟩,⟨(R u95 Z758 95),Z1500,(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z4048⟩⟩,⟨⟨Z175,(R u18 Z985 18),(R u108 (R u98 Z1839 98) 108),(R u108 Z3111 108)⟩,⟨(R u1 Z417 1),Z1192,Z2170,Z3639⟩,⟨(R u108 Z606 108),Z1398,(R (R Z2456 u44 44) u176 176),Z3970⟩,⟨Z787,Z1534,(R u63 Z2824 63),Z4073⟩⟩,⟨⟨(R Z244 u101 101),(R u117 Z1053 117),(R (R (R u103 (R Z2010 u101 101) 103) u111 111) u119 119),Z3221⟩,⟨Z486,Z1227,(R u108 Z2256 108),Z3901⟩,⟨(R u109 Z659 109),Z1432,(R u34 (R u18 Z2557 18) 34),Z3991⟩,⟨Z813,(R u127 (R u95 Z1589 95) 127),(R Z2933 u185 185),Z4120⟩⟩,⟨⟨Z328,(R u82 Z1115 82),Z2053,(R u63 Z3244 63)⟩,⟨Z534,Z1282,(R u108 Z2275 108),Z3923⟩,⟨Z720,Z1464,Z2656,Z4023⟩,⟨(R u82 (R u65 Z859 65) 82),(R u95 Z1634 95),Z2991,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z951,(R u103 Z1790 103),(R u63 Z3029 63)⟩,⟨Z386,(R u95 Z1163 95),(R u34 Z2125 34),Z3445⟩,⟨Z565,Z1355,Z2367,Z3955⟩,⟨(R u95 Z767 95),Z1504,(R u117 Z2781 117),Z4054⟩⟩,⟨⟨Z187,(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1200,(R (R Z2195 u44 44) u171 171),Z3765⟩,⟨Z618,Z1403,(R (R Z2460 u44 44) u176 176),Z3977⟩,⟨Z791,Z1539,Z2869,Z4078⟩⟩,⟨⟨Z283,(R u117 Z1064 117),Z2031,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1231,(R u108 Z2261 108),Z3907⟩,⟨Z665,Z1438,(R Z2615 u179 179),Z4000⟩,⟨Z817,(R u127 (R u95 Z1597 95) 127),Z2946,Z4133⟩⟩,⟨⟨Z332,Z1126,Z2057,(R u63 Z3267 63)⟩,⟨Z543,Z1288,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3929⟩,⟨Z724,(R (R Z1469 u31 31) u157 157),Z2681,Z4031⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1658 u128 128),Z2997,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),(R u98 Z1735 98),Z3007⟩,⟨(R u103 Z342 103),Z1139,Z2093,(R u63 Z3272 63)⟩,⟨Z548,(R u82 Z1316 82),Z2344,Z3938⟩,⟨(R (R Z745 u31 31) u143 143),(R u95 Z1475 95),(R Z2694 u114 114),Z4036⟩⟩,⟨⟨(R u65 Z126 65),Z963,(R u34 Z1812 34),(R u63 Z3037 63)⟩,⟨Z400,Z1184,(R u98 Z2151 98),Z3517⟩,⟨Z594,(R (R Z1366 u31 31) u155 155),Z2374,Z3961⟩,⟨Z780,Z1514,(R u117 Z2789 117),Z4062⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1012 82),(R u98 Z1950 98),Z3183⟩,⟨(R u65 Z446 65),Z1216,Z2211,Z3866⟩,⟨Z645,Z1423,(R (R Z2485 u111 111) u128 128),Z3983⟩,⟨Z796,Z1546,(R (R Z2906 u119 119) u128 128),Z4095⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1081 18),(R u103 Z2043 103),(R u63 Z3234 63)⟩,⟨Z519,Z1260,(R u108 Z2268 108),Z3915⟩,⟨Z703,Z1447,Z2636,Z4012⟩,⟨Z822,Z1617,(R (R Z2961 u123 123) u125 125),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z922,Z1746,(R Z3015 u114 114)⟩,⟨Z347,(R (R Z1153 u31 31) u151 151),(R u109 Z2102 109),Z3318⟩,⟨Z555,(R u82 Z1329 82),(R u109 Z2358 109),Z3943⟩,⟨(R (R Z750 u31 31) u143 143),(R u95 Z1484 95),(R u117 Z2733 117),Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z970,(R u98 Z1829 98),(R Z3093 u188 188)⟩,⟨Z405,Z1189,(R u108 (R u98 Z2158 98) 108),Z3560⟩,⟨(R u108 Z600 108),(R Z1391 u123 123),(R u63 Z2392 63),Z3965⟩,⟨Z784,Z1530,(R Z2805 u114 114),Z4068⟩⟩,⟨⟨(R u65 Z231 65),Z1037,(R (R u103 (R Z2006 u101 101) 103) u111 111),(R Z3200 u190 190)⟩,⟨(R u65 Z452 65),Z1224,(R u108 Z2253 108),Z3898⟩,⟨(R u109 Z653 109),Z1428,(R u117 Z2525 117),Z3987⟩,⟨Z808,(R u127 (R u95 Z1583 95) 127),(R Z2911 u128 128),Z4115⟩⟩,⟨⟨Z308,(R u82 Z1109 82),(R u103 Z2047 103),(R u63 Z3239 63)⟩,⟨Z529,Z1271,(R u108 Z2272 108),Z3919⟩,⟨Z717,Z1455,(R (R Z2646 u119 119) u123 123),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u160 160),Z2969,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z936,(R u103 Z1779 103),(R u63 Z3023 63)⟩,⟨Z382,Z1158,(R Z2114 u97 97),Z3328⟩,⟨Z559,Z1337,(R u109 Z2363 109),Z3947⟩,⟨Z761,Z1501,(R (R u117 (R Z2751 u101 101) 117) u125 125),Z4049⟩⟩,⟨⟨Z184,(R u82 Z997 82),(R u108 (R u98 Z1840 98) 108),Z3112⟩,⟨(R u1 Z421 1),Z1196,(R (R Z2191 u44 44) u171 171),Z3641⟩,⟨(R u108 Z607 108),Z1399,(R (R Z2457 u44 44) u176 176),Z3972⟩,⟨Z788,Z1535,Z2859,Z4075⟩⟩,⟨⟨Z247,Z1057,Z2011,Z3223⟩,⟨Z497,Z1228,(R u108 Z2257 108),Z3902⟩,⟨(R u109 Z660 109),Z1433,(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨Z814,(R u127 (R u95 Z1592 95) 127),(R Z2934 u185 185),Z4121⟩⟩,⟨⟨Z329,(R u82 Z1119 82),Z2054,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z539,Z1283,(R u109 Z2309 109),Z3924⟩,⟨Z721,Z1465,Z2678,Z4025⟩,⟨(R u82 (R u65 Z862 65) 82),(R u95 Z1635 95),Z2992,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z952,(R u103 Z1791 103),(R u63 Z3030 63)⟩,⟨Z387,(R u95 Z1169 95),(R u34 Z2134 34),Z3488⟩,⟨Z571,Z1356,Z2368,Z3957⟩,⟨(R Z772 u111 111),Z1507,(R u117 Z2782 117),Z4056⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1007 82),(R u98 Z1943 98),(R u63 Z3125 63)⟩,⟨(R u65 Z437 65),Z1202,(R Z2196 u171 171),Z3773⟩,⟨Z621,Z1404,(R (R Z2461 u44 44) u176 176),Z3978⟩,⟨Z792,Z1540,Z2897,Z4081⟩⟩,⟨⟨Z287,(R u117 Z1065 117),(R u103 Z2039 103),(R (R Z3227 u125 125) u128 128)⟩,⟨Z512,Z1235,(R u108 Z2262 108),Z3909⟩,⟨Z671,Z1439,(R Z2616 u179 179),Z4006⟩,⟨Z818,(R u127 (R u95 Z1598 95) 127),Z2947,Z4135⟩⟩,⟨⟨(R u103 Z333 103),Z1129,Z2063,(R u63 Z3268 63)⟩,⟨Z544,(R u18 Z1290 18),(R (R (R u109 (R Z2326 u101 101) 109) u111 111) u125 125),Z3931⟩,⟨Z726,(R (R Z1470 u31 31) u157 157),Z2682,Z4032⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z2998,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
