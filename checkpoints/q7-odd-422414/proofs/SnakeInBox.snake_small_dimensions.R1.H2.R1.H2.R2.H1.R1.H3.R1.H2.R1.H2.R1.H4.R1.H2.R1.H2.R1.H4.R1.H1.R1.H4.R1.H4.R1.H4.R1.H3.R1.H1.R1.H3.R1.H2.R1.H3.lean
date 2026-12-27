import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2394392 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4362575917) (lf 3522847) (lf 141838208024582)) (node (lf 5570224147) (lf 12322848423588720590862) (lf 3375485) (lf 5570224147)) (node (lf 1286297) (lf 16711885001) (lf 136353267253326) (lf 1286297)) (node (lf 62125695688721) (lf 131957301805228) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13356032135) (lf 11806492703664705568816) (lf 3506497) (lf 13356032135)) (node (lf 47832447049751) (lf 16174948557) (lf 105562780467216) (lf 47832447049751)) (node (lf 127005875314855) (lf 6376054815) (lf 127005875314855) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 203416228479026) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 918820095555379338) (lf 127008023060679) (lf 3473751) (lf 918820095555379338)) (node (lf 10330573028832560988168) (lf 16443449557) (lf 136349911810076) (lf 10330573028832560988168)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875)) (node (lf 11437260579666835849238) (lf 1711438234930348092) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 113811198697611) (lf 5302214667) (lf 3441009) (lf 113811198697611)) (node (lf 14832345243) (lf 1777753) (lf 117659958689846) (lf 14832345243)) (node (lf 1433647) (lf 1941731) (lf 1433647) (lf 1433647)) (node (lf 66524816023593) (lf 3326211) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 9799024774) (lf 105565801316524) (lf 3309861) (lf 9799024774)) (node (lf 14161207443) (lf 114363102478478) (lf 3473789) (lf 14161207443)) (node (lf 1581209) (lf 1558297154291318810) (lf 1581209) (lf 1581209)) (node (lf 106114751783085) (lf 13577380161132188794928) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 2885902347) (lf 106115490054320) (lf 3293509) (lf 2885902347)) (node (lf 100615985488019) (lf 1728595) (lf 136349106503696) (lf 100615985488019)) (node (lf 819750800968704134) (lf 1777873) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100617462112403) (lf 136905641074869) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 25840603766799) (lf 963883583378350214) (lf 3391835) (lf 25840603766799)) (node (lf 1269787) (lf 1761367) (lf 105563719991326) (lf 1269787)) (node (lf 4094009387) (lf 62129454243881) (lf 4094009387) (lf 4094009387)) (node (lf 828762948696850582) (lf 778303) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 113811198828687) (lf 6241755211) (lf 3539313) (lf 113811198828687)) (node (lf 10551960965571011592206) (lf 48934106505241) (lf 1572928) (lf 10551960965571011592206)) (node (lf 11142112670088899641358) (lf 1859787) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 136901614297269) (lf 3547567) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 2617368583) (lf 4362592287) (lf 3277107) (lf 2617368583)) (node (lf 15944596496403) (lf 62127843434513) (lf 3408255) (lf 15944596496403)) (node (lf 1417385) (lf 6241755165) (lf 1417385) (lf 1417385)) (node (lf 97318524493969) (lf 132506990739664) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13624270987) (lf 1745101) (lf 3408207) (lf 13624270987)) (node (lf 118208171532423) (lf 117661972979858) (lf 113259898847256) (lf 118208171532423)) (node (lf 3288670217) (lf 1892455) (lf 3288670217) (lf 3288670217)) (node (lf 4094074901) (lf 13872528070710125068344) (lf 4094074901) (lf 4094074901))) (node (node (lf 43432789794823) (lf 14564270279) (lf 3359079) (lf 43432789794823)) (node (lf 2080595987) (lf 12617996332616565440534) (lf 131951999451166) (lf 2080595987)) (node (lf 11879686315) (lf 136905372803303) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 1056833) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10035389090457605750796) (lf 15906480331) (lf 3473779) (lf 10035389090457605750796)) (node (lf 10671579287) (lf 14564384981) (lf 1966192) (lf 10671579287)) (node (lf 96218744414351) (lf 129757540335786) (lf 96218744414351) (lf 96218744414351)) (node (lf 136901614297257) (lf 3391773) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11208351879) (lf 1581121) (lf 3375425) (lf 11208351879)) (node (lf 30238650343447) (lf 132505178595529) (lf 3539327) (lf 30238650343447)) (node (lf 1368103) (lf 778327) (lf 1368103) (lf 1368103)) (node (lf 132504104607917) (lf 6644457523) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7453250302387237781643) (lf 56630151012359) (lf 3539279) (lf 7453250302387237781643)) (node (lf 7895918115861830975622) (lf 14564368595) (lf 1277980) (lf 7895918115861830975622)) (node (lf 15637749927) (lf 128108608413863) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 136905573990584) (lf 12685090997) (lf 12685090997))) (node (node (lf 113810124972175) (lf 15638143177) (lf 3244397) (lf 113810124972175)) (node (lf 86871821664394) (lf 118761685926086) (lf 131953073193006) (lf 86871821664394)) (node (lf 15906250925) (lf 136905372803241) (lf 15906250925) (lf 15906250925)) (node (lf 66524279136281) (lf 3162371) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14027202705) (lf 15906611405) (lf 3424633) (lf 14027202705)) (node (lf 1302685) (lf 14564384921) (lf 131954281152576) (lf 1302685)) (node (lf 96218677297294) (lf 1639371844329504812) (lf 96218677297294) (lf 96218677297294)) (node (lf 7084382990303170461848) (lf 3408159) (lf 7084382990303170461848) (lf 7084382990303170461848))))) (node (node (node (node (lf 1138823) (lf 4362575901) (lf 3178789) (lf 1138823)) (node (lf 10134659219) (lf 114912858300615) (lf 3391869) (lf 10134659219)) (node (lf 1286289) (lf 16711884953) (lf 136354877866086) (lf 1286289)) (node (lf 35737416572945) (lf 1974385) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 11806492703664571351088) (lf 3522881) (lf 22541666230281)) (node (lf 100615582834835) (lf 16174948553) (lf 113259361976336) (lf 100615582834835)) (node (lf 100617059360903) (lf 6375989279) (lf 100617059360903) (lf 100617059360903)) (node (lf 8855301943827363070096) (lf 2007157) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1171471) (lf 127008023109831) (lf 3490135) (lf 1171471)) (node (lf 12416393367) (lf 16443482325) (lf 95668115193886) (lf 12416393367)) (node (lf 11745468587) (lf 1908841) (lf 11745468587) (lf 11745468587)) (node (lf 11437260579116744491030) (lf 1711438234393477180) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 96217938911367) (lf 13893214411) (lf 3457393) (lf 96217938911367)) (node (lf 8117414155484147122316) (lf 66526426882133) (lf 126456051843126) (lf 8117414155484147122316)) (node (lf 26941189316623) (lf 1941707) (lf 26941189316623) (lf 26941189316623)) (node (lf 66524816023577) (lf 3449251) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1105927) (lf 103915929829532) (lf 3359023) (lf 1105927)) (node (lf 12013756563) (lf 114363102445710) (lf 3539325) (lf 12013756563)) (node (lf 1581201) (lf 1558297153620230170) (lf 1581201) (lf 1581201)) (node (lf 97318524526737) (lf 13577380161131920359472) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 9597722763) (lf 178126521466952) (lf 3342661) (lf 9597722763)) (node (lf 118208171532435) (lf 696403) (lf 86871619387416) (lf 118208171532435)) (node (lf 1035923583082487942) (lf 14765719760) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12081062034) (lf 16443408564) (lf 12081062034) (lf 12081062034))) (node (node (lf 43432789811215) (lf 1035941177416278150) (lf 3490139) (lf 43432789811215)) (node (lf 2080612379) (lf 12617996333166656897094) (lf 113260301500446) (lf 2080612379)) (node (lf 4094042157) (lf 66527500755017) (lf 4094042157) (lf 4094042157)) (node (lf 101167352135846) (lf 210015311609918) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 6420178585566483398790) (lf 7315497035) (lf 3359091) (lf 6420178585566483398790)) (node (lf 10551960982613777399830) (lf 66526426882073) (lf 1687630) (lf 10551960982613777399830)) (node (lf 97318524510375) (lf 1859755) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288719529) (lf 3383707) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 2617434119) (lf 4228309039) (lf 3359031) (lf 2617434119)) (node (lf 29139004497941) (lf 14027448525) (lf 3441023) (lf 29139004497941)) (node (lf 1482921) (lf 14832803997) (lf 1482921) (lf 1482921)) (node (lf 132503030849705) (lf 132506990739632) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11476885643) (lf 14228750536) (lf 3440975) (lf 11476885643)) (node (lf 118209782210711) (lf 14228807826) (lf 117657945423896) (lf 118209782210711)) (node (lf 7046832169) (lf 57731273252903) (lf 7046832169) (lf 7046832169)) (node (lf 12416622771) (lf 13872528070709319761976) (lf 12416622771) (lf 12416622771))) (node (node (lf 43433863667727) (lf 15638012103) (lf 3424615) (lf 43433863667727)) (node (lf 2080595979) (lf 119311441748119) (lf 136350046027806) (lf 2080595979)) (node (lf 12684992683) (lf 136904835915977) (lf 12684992683) (lf 12684992683)) (node (lf 1515577) (lf 8658034801) (lf 1515577) (lf 1515577))) (node (node (lf 10035389090457605750792) (lf 14832771277) (lf 3539315) (lf 10035389090457605750792)) (node (lf 10671579279) (lf 136903762043093) (lf 2031736) (lf 10671579279)) (node (lf 96768768688294) (lf 1941613) (lf 96768768688294) (lf 96768768688294)) (node (lf 136901614297241) (lf 3490077) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355835527) (lf 35738222010417) (lf 3408193) (lf 13355835527)) (node (lf 47830836387863) (lf 16174948559) (lf 86871082516496) (lf 47830836387863)) (node (lf 56628540203047) (lf 778319) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607913) (lf 203417436569682) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 15944059559947) (lf 12027736546106405347334) (lf 3359063) (lf 15944059559947)) (node (lf 48929945346057) (lf 14832804051) (lf 113260167282716) (lf 48929945346057)) (node (lf 12416589993) (lf 127558852821190) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 136904768684216) (lf 16443187381) (lf 16443187381))) (node (node (lf 113811198713999) (lf 8560262142083443769480) (lf 3309933) (lf 113811198713999)) (node (lf 1286173) (lf 118761685926038) (lf 136351119769646) (lf 1286173)) (node (lf 15906349229) (lf 1080992019110232232) (lf 15906349229) (lf 15906349229)) (node (lf 35737953542169) (lf 3195139) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1204243) (lf 15906480269) (lf 3449251) (lf 1204243)) (node (lf 1302681) (lf 136903762043081) (lf 117661569302606) (lf 1302681)) (node (lf 1450033) (lf 16175177933) (lf 1450033) (lf 1450033)) (node (lf 9150449853405299277976) (lf 3440927) (lf 9150449853405299277976) (lf 9150449853405299277976))))) (node (node (node (node (lf 1204359) (lf 4094074909) (lf 3195173) (lf 1204359)) (node (lf 10403094675) (lf 114912858300559) (lf 3416479) (lf 10403094675)) (node (lf 1581213) (lf 1558297154291384394) (lf 1581213) (lf 1581213)) (node (lf 62125695639569) (lf 13577380161132188991568) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 756688309946753158) (lf 12953559225) (lf 3547567) (lf 756688309946753158)) (node (lf 100615582834823) (lf 16174948497) (lf 117657408552976) (lf 100615582834823)) (node (lf 127005875364007) (lf 1810649) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466419) (lf 991349) (lf 1466419) (lf 1466419))) (node (node (lf 17043571204107) (lf 118211393151111) (lf 3539287) (lf 17043571204107)) (node (lf 14563877015) (lf 16443416725) (lf 100066161770526) (lf 14563877015)) (node (lf 11745452171) (lf 66528037642343) (lf 11745452171) (lf 11745452171)) (node (lf 101717107859607) (lf 1056863) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113810124955783) (lf 13893197963) (lf 3482023) (lf 113810124955783)) (node (lf 1302559) (lf 48934106603545) (lf 131953610063926) (lf 1302559)) (node (lf 11142112670088899674150) (lf 1941675) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 66524279021593) (lf 3482023) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 1006706695) (lf 4362592311) (lf 3457327) (lf 1006706695)) (node (lf 14161240211) (lf 113813011087502) (lf 3359103) (lf 14161240211)) (node (lf 864778000343957648) (lf 1810525) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 132503030849709) (lf 132507057660081) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403045515) (lf 1679561) (lf 3211591) (lf 10403045515)) (node (lf 118209782145171) (lf 712787) (lf 100065759117336) (lf 118209782145171)) (node (lf 1035927981128999046) (lf 1859683) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1482805) (lf 13872528070710125199448) (lf 1482805) (lf 1482805))) (node (node (lf 43433863553039) (lf 1035945575462789254) (lf 3318163) (lf 43433863553039)) (node (lf 1946378259) (lf 12617996333166656897046) (lf 117658348077086) (lf 1946378259)) (node (lf 7315267629) (lf 66527500754985) (lf 7315267629) (lf 7315267629)) (node (lf 101167352135830) (lf 1056889) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 7600770206283894702214) (lf 14027432139) (lf 3391859) (lf 7600770206283894702214)) (node (lf 10551960982613777399822) (lf 66526426865689) (lf 1753174) (lf 10551960982613777399822)) (node (lf 97318524510351) (lf 15235375275) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115288719513) (lf 3522833) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 9597689991) (lf 4228309023) (lf 3522871) (lf 9597689991)) (node (lf 1237015) (lf 132505178595533) (lf 3473791) (lf 1237015)) (node (lf 1482925) (lf 14832738461) (lf 1482925) (lf 1482925)) (node (lf 132504104607919) (lf 132506990543024) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 13624369291) (lf 1630279) (lf 3457359) (lf 13624369291)) (node (lf 118209782145159) (lf 14363025554) (lf 136349643374616) (lf 118209782145159)) (node (lf 11879653543) (lf 1612345848116068390) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 136905574121688) (lf 12685058227) (lf 12685058227))) (node (node (lf 113809185431691) (lf 14564335817) (lf 3457383) (lf 113809185431691)) (node (lf 87421711769747) (lf 119311441649815) (lf 1425454) (lf 87421711769747)) (node (lf 15906218155) (lf 136904835915945) (lf 15906218155) (lf 15906218155)) (node (lf 35737953558553) (lf 8658034753) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 9731956873) (lf 15906513101) (lf 3252619) (lf 9731956873)) (node (lf 10671546511) (lf 14564384969) (lf 113262583201856) (lf 10671546511)) (node (lf 96768768688270) (lf 7584194637) (lf 96768768688270) (lf 96768768688270)) (node (lf 136902151184565) (lf 3522845) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 11208417415) (lf 11806492703664705601592) (lf 3440961) (lf 11208417415)) (node (lf 47830433718279) (lf 14027448465) (lf 95667175669776) (lf 47830433718279)) (node (lf 100617059377319) (lf 778271) (lf 100617059377319) (lf 100617059377319)) (node (lf 132504104607889) (lf 203417436569650) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 24740957921293) (lf 118211393167559) (lf 3408215) (lf 24740957921293)) (node (lf 48932092846101) (lf 16443416787) (lf 126454307012636) (lf 48932092846101)) (node (lf 15637815465) (lf 127558852821158) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 1711438234930479196) (lf 16443220149) (lf 16443220149))) (node (node (lf 96217938911371) (lf 1663051) (lf 3285391) (lf 96217938911371)) (node (lf 10478164998020038606868) (lf 118761685827734) (lf 1490998) (lf 10478164998020038606868)) (node (lf 15906218125) (lf 1117020816129196200) (lf 15906218125) (lf 15906218125)) (node (lf 66524816023605) (lf 3260675) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1812111379) (lf 1695823) (lf 3187075) (lf 1812111379)) (node (lf 1302673) (lf 136903762043033) (lf 126457662455886) (lf 1302673)) (node (lf 35737416622097) (lf 16175177901) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 3473695) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204363) (lf 106115557138589) (lf 3227941) (lf 1204363)) (node (lf 12013723795) (lf 114363102478534) (lf 3441021) (lf 12013723795)) (node (lf 1253521) (lf 1558297154291384346) (lf 1253521) (lf 1253521)) (node (lf 62126769446929) (lf 13577380161132188991536) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 5033287691) (lf 12953526449) (lf 3178821) (lf 5033287691)) (node (lf 118209782161559) (lf 8855378520966094717072) (lf 131951059927056) (lf 118209782161559)) (node (lf 127005875298439) (lf 1810641) (lf 127005875298439) (lf 127005875298439)) (node (lf 1378131176279400466) (lf 7852433461) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 43431850270727) (lf 127008023044231) (lf 3359067) (lf 43431850270727)) (node (lf 12416393353) (lf 9003002018649834406036) (lf 1294366) (lf 12416393353)) (node (lf 95669055742090) (lf 62129454243913) (lf 95669055742090) (lf 95669055742090)) (node (lf 100617327796375) (lf 1056831) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 113811198697607) (lf 113263389532298) (lf 3506545) (lf 113811198697607)) (node (lf 17044242358287) (lf 66526426882121) (lf 136351656640566) (lf 17044242358287)) (node (lf 11142112670088899674126) (lf 15906463915) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 106115288719541) (lf 3514795) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 1543626759) (lf 4362592303) (lf 3522863) (lf 1543626759)) (node (lf 14161436819) (lf 1712209) (lf 3383707) (lf 14161436819)) (node (lf 160532187676712) (lf 761885) (lf 160532187676712) (lf 160532187676712)) (node (lf 106114751783081) (lf 132506789224625) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 11476787339) (lf 1745097) (lf 3359055) (lf 11476787339)) (node (lf 100615985488007) (lf 118211795902611) (lf 1245208) (lf 100615985488007)) (node (lf 3825541159) (lf 1884387) (lf 3825541159) (lf 3825541159)) (node (lf 4094107701) (lf 13872528070710125199416) (lf 4094107701) (lf 4094107701))) (node (node (lf 43432789794827) (lf 14027399367) (lf 3514795) (lf 43432789794827)) (node (lf 1946378251) (lf 12617996333166656798742) (lf 126454441230366) (lf 1946378251)) (node (lf 7315234829) (lf 13282160193960348811304) (lf 7315234829) (lf 7315234829)) (node (lf 101167352037526) (lf 1056881) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7600842263877932630150) (lf 14832738507) (lf 3424627) (lf 7600842263877932630150)) (node (lf 10551960982613777367054) (lf 66526426767385) (lf 1884262) (lf 10551960982613777367054)) (node (lf 97318524477583) (lf 1663147) (lf 97318524477583) (lf 97318524477583)) (node (lf 136902151184567) (lf 3522841) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 10134610055) (lf 4228243487) (lf 3350935) (lf 10134610055)) (node (lf 17044108140563) (lf 14027448521) (lf 3506559) (lf 17044108140563)) (node (lf 12081004712) (lf 121510263619740) (lf 12081004712) (lf 12081004712)) (node (lf 106114751766673) (lf 132506722107568) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13624500363) (lf 56630687948871) (lf 3490127) (lf 13624500363)) (node (lf 6715326495144419672198) (lf 5973385299) (lf 86871887822876) (lf 6715326495144419672198)) (node (lf 12416524455) (lf 1612345298024710182) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 136905574121656) (lf 16443154611) (lf 16443154611))) (node (node (lf 96217938927759) (lf 15638077641) (lf 3211625) (lf 96217938927759)) (node (lf 85772310036618) (lf 118211661586583) (lf 105564793733166) (lf 85772310036618)) (node (lf 12685025453) (lf 136905372803273) (lf 12685025453) (lf 12685025453)) (node (lf 66524816023607) (lf 8657969217) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 14026940559) (lf 14027432077) (lf 3375481) (lf 14026940559)) (node (lf 87421510402190) (lf 16711885015) (lf 126456722931776) (lf 87421510402190)) (node (lf 96768768655502) (lf 7584194605) (lf 96768768655502) (lf 96768768655502)) (node (lf 136902151184553) (lf 3359007) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 13355901063) (lf 11806492703664705601584) (lf 3473729) (lf 13355901063)) (node (lf 47832447000599) (lf 132505178595473) (lf 1179664) (lf 47832447000599)) (node (lf 127005338443943) (lf 6376054863) (lf 127005338443943) (lf 127005338443943)) (node (lf 7084346957107568115856) (lf 203417436438578) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 95118293049483) (lf 127007486189767) (lf 3424599) (lf 95118293049483)) (node (lf 10330573028832560988180) (lf 14832836821) (lf 131951865233436) (lf 10330573028832560988180)) (node (lf 15637881001) (lf 127558852591782) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 1711438234930479164) (lf 1499191) (lf 1499191))) (node (node (lf 113810124955787) (lf 5302231115) (lf 3375473) (lf 113810124955787)) (node (lf 10478164998020038606860) (lf 118211594469526) (lf 113261912113206) (lf 10478164998020038606860)) (node (lf 8707709976289488486540) (lf 1117024664621220008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35737953443865) (lf 3293443) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1812127763) (lf 12322848423588720623630) (lf 3219847) (lf 1812127763)) (node (lf 1581215) (lf 16711885013) (lf 131955220676686) (lf 1581215)) (node (lf 62126769446959) (lf 132507057627309) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362575925) (lf 3490079) (lf 4362575925) (lf 4362575925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135e0c0818709ad 0x135c24e817f0941 0x135e12a8232893b 0x1416146824f0511) (w 0xfda228c48f08a1 0x141e20c83f7891e 0x108a284c48f0831 0xf9c210442387d2)) (q (w 0x11e2285c3ff0442 0x143e20e850d88f6 0x102a288c1870441 0xd141d6440b891e) (w 0xfac24683ca875b 0x144e247848c87d7 0x43c214844d0811 0xf9422a45158456))) (q (q (w 0x144e289847688ab 0xd7a28bc3ad0796 0x5c14545198272 0x147613684d68a37) (w 0x123c22f451f8516 0xfa42004521891a 0x14960bf82208a47 0x1262293c4970795)) (q (w 0x100620083cb07d2 0x14a6206846507f9 0xa32295c20d09b9 0x83c26a451f8a3e) (w 0x14be05980f68a5b 0x14c6129833906b9 0x1472299c3510725 0x119421a451d8572)))) (q (q (q (w 0x10de2278436886b 0x14d624184850835 0x1204223c48f088d 0x14e612182868a6f) (w 0x5ca249c4930795 0xf94206453b824a 0x14fe20f81690a7b 0x104a2a0c2930465)) (q (w 0x143c1d84413891e 0x70420984188a87 0x10fe23d843e8827 0x123c21d454587f6) (w 0xe2c1f484688877 0x103423284948a8f 0xfa4207440d8796 0x119609281d087d3))) (q (q (w 0xffa2a4c4850905 0xbf41dc43e787ce 0x152e02f800887ff 0x8a22a6c06901ed) (w 0x123c217454f832a 0x15462428448885f 0xff22a9c2430515 0x155e1408555886a)) (q (w 0xb3c19a84550881 0xa1c018806a8883 0x6d40e545598516 0x157610b84c68ab7) (w 0xc64266455f89aa 0x49419f4561863a 0x159609281788ac7 0xf2c10f85090919))))) (q (q (q (q (w 0x134a284c203091b 0xd1419a4567863a 0x84428580ee8ad3 0x5a429480ee8a17) (w 0xabc16d4529842e 0xe4c12b835c8ad7 0x6dc0d5456d872a 0x4740c781768adf)) (q (w 0x125e22784968ae3 0xe5a2b9c40101dd 0x118a12ac25504b2 0x9d41c0457587ca) (w 0x15e60be82208aef 0xf140be853f0441 0x11ec237453f8792 0x11ae247846a88df))) (q (q (w 0x123e1e085350439 0x121a29ac11b0a7d 0xf8e23c83c107c6 0xf6223cc0ab0011) (w 0x420183d988fa 0x12142364403821e 0x7260d281c888db 0xa2a23ec24f0499)) (q (w 0xe941cf453f803e 0xa3423e82888af7 0x7540eb84b488fb 0x66c1058228896b) (w 0x15fe08881130afb 0xcda2c0c2990465 0xd141d943378236 0x118c1f2841e8b07)))) (q (q (q (w 0x118e0eb84c887cb 0x16160a9815702e9 0x8a22c3c13502e9 0xa6c195458983d6) (w 0xf241e285108b17 0x13640be84a68a23 0x13660b0817f094f 0x160a253c49d094d)) (q (w 0x98c1194583878a 0x8ca2c6c2f105ea 0xb7c16d823d05e2 0xbd411e82dc8b1f) (w 0xcac14182dc8b23 0x163c11982b90576 0x11ec22942838b22 0x4ac09b81cc88a7))) (q (q (w 0x4dc0d581cc88f7 0xa322c9c12b0226 0xb414445958486 0x166603482888b2f) (w 0x68a2cdc36f02e9 0x147416e459d822a 0xe5409e835c8a3b 0xbd4119413d8722)) (q (w 0x91416f459f85e2 0x168e18082328b43 0xb722d2c11103f5 0xaec11945a78b3e) (w 0xeec0dd83aa8b53 0xbac1d845ab876a 0xeea2d7c3a50b5b 0xd6a2d8c1d30686)))))) (q (q (q (q (q (w 0x16ce1da83b9027e 0x15022dac14502f1 0x1a41464541852e 0x16e614d82868b6f) (w 0x742207c547081d 0xf64213447b88f6 0x14021ecc22b0002 0xa8c11944278636)) (q (w 0x137e18d84de8a03 0x13ea258c31b0961 0xeda2a3c31b0632 0xc6427645bb8686) (w 0x16fe12882488b7b 0x17061da813f0771 0xfe22e1c1a90399 0x144c1d845c5890a))) (q (q (w 0xf62289c3a50796 0xb6a12fc25f04c2 0x150c10e43d985ee 0x40c153454387aa) (w 0x171e118822f0656 0x168a224c5c50891 0xa8428045a385fe 0x171612182de8a03)) (q (w 0x165a2c3c58702f1 0x15140774597806a 0x125c22145c9859a 0x12441e544978796) (w 0x120c24284908b97 0x12461de84838796 0x110a215c42b0455 0x109420a4443889e)))) (q (q (q (w 0xb6400f82da882b 0xa2400d82868b9b 0x174600f828c8b9f 0x174e2e6824b05b1) (w 0x173e14385cf0499 0xcaa2eac2f70b65 0x7409545d785ee 0x3aa2ecc1cb039a)) (q (w 0x9d419545db8142 0xaf42d945dd84f2 0x148629083ca8bbf 0x7322f0c13b039d) (w 0x4dc1dd45e38112 0xcf22f2c355067a 0x8412445e78242 0xd022f4c33b067a))) (q (q (w 0xed228cc33b0a32 0x7bc0e745eb86a2 0x173e13185ce8bdb 0x8aa2f7c13906b5) (w 0xbdc2e9422b8852 0x112e227844a8853 0xb622f8c2f10ba5 0xd441c845f38486)) (q (w 0x12c2ab80ec8beb 0x17de0f783b88aaf 0xeb2253c219094d 0x1742da43ad87a6) (w 0x176e10a85da8b6b 0x155a2e3c3130b8d 0xf4428445578646 0xf7e1ef80008a13))))) (q (q (q (q (w 0x21f0c3e10001 0xf7400043db87b6 0xf76202810e8003 0x43a202c407021d) (w 0x12641e5410f8812 0xf2e24a83ca880f 0xfca1f8c48507e1 0x10941f643f3889e)) (q (w 0xfbe21283ee87db 0xf6a1fac42507e9 0x11fc1ee43db88fe 0x101623a840487bb) (w 0xf7a000c45d0001 0x113411543df889a 0xf8620b83e08457 0x176a204c1390a61))) (q (q (w 0xb8c11543218642 0x86c1d7422b85ce 0x152423b8387077e 0xf2c2e583eb0aea) (w 0xb8e13c83948437 0xb9e1a5834d0a29 0xd2e002808908f5 0x221a6c3eb0831)) (q (w 0x88220bc0af0152 0x2241584425869a 0x88428783b28563 0xe440bd83430767) (w 0x46419f444d872a 0x117611a844f8686 0x35a23ac40101d5 0x4d40e5447f800a)))) (q (q (q (w 0x11c11c8280890b 0x7d40fb8116808f 0x12561b182888473 0xa2224cc37d0729) (w 0x25416e453184ca 0x17e600c80088bb7 0x80c1f1c3e30761 0xe6a2fdc3a5061e)) (q (w 0xd3a2fec32d0746 0x14521a7c3dd08ae 0xe2a1eec37706ea 0xeea1f2c22107ca) (w 0xc3c183445783de 0x23c1a543078196 0x145600d82de8697 0xb7416c80890565))) (q (q (w 0x116622c83788bff 0xb72300c32d0739 0x6943004603814e 0x181611a82dc8c03) (w 0x181e1a082530679 0x882123c24705b9 0x22c0e646098832 0x183611b82ca8c17)) (q (w 0x90611782410bfd 0xe7e0d282a9073d 0x8a2307c0b105b9 0x84094461183de) (w 0x6aa094c33d0676 0x184e0e881cf0366 0x8ca093c0af024e 0xbcc119461586ae))))))) (q (q (q (q (q (q (w 0x2d412342f385f6 0xcec12885e8848f 0x186616185aa8c2f 0x135a30dc3510bd6) (w 0x16aa26bc2bf04e6 0xe4230ec22f06ae 0x2ec077461f86f6 0x12c28540bb80e6)) (q (w 0x188e0de83aa8c43 0x67a312c1f10775 0x9bc2eb419f82a2 0x44c1d5462784da) (w 0xab4306462986b6 0x187e280861e8c1b 0x87224bc4970c19 0xdec11941ff83fe))) (q (q (w 0x18b6055856a8c57 0xb72317c3a90771 0x8ca28dc2450a36 0xd440954631857a) (w 0x8f42ff463386b2 0xe941e04635845e 0x18e615482de8c6f 0xd4429c82710721)) (q (w 0x98c1434271852a 0x160614a85808c77 0x16a22e7c22d0b9d 0x10440d345a984de) (w 0x104615c82b2834f 0x90c16e80890be5 0xcec12c85188c7b 0xb3615682cc8c7f)))) (q (q (q (w 0x150a165c2ad0595 0xab42e44641874a 0xb0c11945c98136 0x168c17f861e8c87) (w 0x8cc13c83908c8b 0x192614985a28c8f 0xeaa325c1f70775 0x193e1db864d8582)) (q (w 0x22102c2050781 0xb72328c01d0112 0x78c2734653848a 0x7760ee81fe8cab) (w 0x7fe06880d307bd 0xcac18a83130465 0xc561c681748627 0xa321c6c18d02e9))) (q (q (w 0x4b40bc465780c2 0x840bc46598b0e 0x19761b283948cb7 0xa2a32fc37b0729) (w 0xae4158466180d2 0x5fc1a283b28563 0x4e609c812c8767 0x32c331c31d01d9)) (q (w 0x199e03582888ccb 0xed2334c11902d1 0x18a42d946198c32 0xfa433446298b56) (w 0x4440c6856c8cd3 0x19b61c781748cd7 0x882207c40f02d1 0x104416e44138826))))) (q (q (q (q (w 0x19c612285a10cdf 0xa2a339c0870011 0x9142d085b70a3a 0x1686128824a8a3b) (w 0x100a2dbc2df05b6 0x4940e741498292 0x1a4058851c8ceb 0x19de0ea84128a3b)) (q (w 0x184a33cc2430681 0x60424f45938b26 0x19f619783708cf7 0xb7233fc11b09dd) (w 0x7e2340c25904a6 0xee42e081b9044a 0xb6c00d85a08b83 0x6430945a185be))) (q (q (w 0xb8430246838b26 0x6400d83408c0b 0x1a1e20b80f68d0b 0x73c0e580af0ce5) (w 0x18ae12a862a8d13 0x1a2e001826508f9 0x45a346c2530499 0x944126468f82be)) (q (w 0xec01e840284a3 0x33404880dc8077 0x3361ab8390807b 0x1a4602680530935) (w 0x1a4426580490945 0x1a4e11b82808d23 0x15ca34ac2910715 0x4540a3469780a6)))) (q (q (q (w 0xcac07083168d33 0x12bc08484e881c3 0x63c0c481168d37 0x5cc01685f88d3b) (w 0x85426e45f982ea 0xaca350c4c70d3f 0x84427446a38576 0x3ec08486a5898e)) (q (w 0x92630382488d4f 0x1aa609d813702e5 0x3da355c14302f1 0x48c0bc46ad80c6) (w 0x1ac61be856c8d5f 0x13a2359c06302ed 0xbdc0fd46b581fe 0x74409b80ff0d6f))) (q (q (w 0x13ca35cc1150166 0x1ae408b81e90bf6 0x74c1e386b50972 0x74409b80d50d4e) (w 0x23416d82e10116 0x1ad206ac0b30012 0x49403745fb8a5a 0x14b629684e880df)) (q (w 0xb74125822f0565 0x14b409285b7000e 0x16dc20880d50166 0x49405980d5000e) (w 0x177c2a046b98a5a 0xb6c0d1811503f6 0x17e403c83290536 0x49435c85970a0a)))))) (q (q (q (q (q (w 0xcc00386a70a5a 0x2cc06a802d006a 0x17ea03cc0ff026e 0xb4019807902f2) (w 0x1a042d5402d81aa 0x7ec35b82dd0496 0x4dc15786a701fe 0x1a42d0808f03a2)) (q (w 0x14bc059805d0012 0x1a041ae4079805a 0x1416280839681ab 0x1cc02380230075) (w 0x117c1f6842f00e2 0x61c1a2838b08d2 0x35428284f10522 0x79c0f484e909e6))) (q (q (w 0xf241e38079035a 0x1a9c257807b0086 0x12e402b849f09d6 0x5bc09b82af09de) (w 0x1a42d0808f03a2 0x14bc059805d0012 0xe941d84023805a 0xa0421980718a1a)) (q (w 0x13ac1e483c70522 0x1ce27982e1093e 0x7ec09d813f0a09 0x13c203cc0ff05e2) (w 0x8d417b807900e6 0x6cc04782db05be 0x1a9c0e9812503a2 0x15c03480b30086)))) (q (q (q (w 0x3e401140578a5e 0x14bc02e800900ae 0x742011c5fb005a 0x14b40fd81230366) (w 0x8c05980ff0d4e 0x4dc359852c805b 0xb402bc1eb0276 0x1aac08b402d8046)) (q (w 0x7a4296812300c6 0x8c02b802d03de 0xb629584e88047 0x1ab2011c02301fe) (w 0xabc11940578162 0x8b4117831680c7 0x5c00e817680e7 0xee412c85ee80f3))) (q (q (w 0x17bc1dd407b876e 0x1ec1d582c1045e 0x8b61a2838681ab 0x19ca12cc5010655) (w 0x72c0e7806100ce 0xaf42a0438782ee 0x17fc002824a8763 0xd5419e45a18566)) (q (w 0xa7402d82888bbf 0x1aae0f781ca8bdf 0x1ab627982eb095d 0x6aa359c0ff09a5) (w 0xd6a35bc1b7011e 0xa9a336c2570cda 0xcac35cc22f0462 0x72a35dc6190b56))))) (q (q (q (q (w 0x1adc0e646bd836e 0x7bc2fb82db0d7f 0xb6412985d28d83 0x174047800884a7) (w 0x14bc02b82db039a 0xbc0b940578166 0x1b0e04381aa80bb 0x5da362c1cf0396)) (q (w 0xa94348405d80ba 0xb0431546c78536 0xa2a315c3bb076e 0xac2364c68d0cda) (w 0x23435142b185a6 0x33614c80cc8d47 0xb3214cc3cd0c6d 0x50c1c642cd8632))) (q (q (w 0xc1e18e83068c6f 0x772306c31b0c19 0x1409341dd879a 0x125e18d8496824f) (w 0x1ac21f1c3c707c5 0xf4c28b46b18222 0x144e1e685128a2f 0x1722247c3d1091d)) (q (w 0x83433b45c9863a 0xece10783b28cef 0x113210dc3cd0435 0xc64165444d87aa) (w 0x1b2e17d86348597 0x1b221d9c3d70765 0x5c28a46c98b0e 0x1b3609186128a2b)))) (q (q (q (w 0x45a23fc00308fd 0x8a2367c39502b6 0x156c10546d183ce 0x79c08b455b8452) (w 0x168c2fb46d383d6 0x1b5e03982588dab 0xcd236cc0b90399 0x2a42e146db846e)) (q (w 0x8a40da81cc8b87 0x15b236ec6d3022e 0x5d40aa85850c22 0x1b7e0bb81250ae2) (w 0x1b140d580050255 0x5ca371c1b50dc3 0x1b9e09286e58286 0x19aa374c24b05b9))) (q (q (w 0x14ee0ad81530a76 0x1bae092811d0ad9 0x1ea376c017039d 0x1bc60e786ef824a) (w 0xd7a220c3c90881 0x45a19ec33d0c0e 0xa9c195435f8b86 0xa9e11782310576)) (q (w 0x222e1c351076d 0x14fa303c6890246 0x6a40e546f380ce 0xedc0db81cc8deb) (w 0x92612483408def 0x1534305c0a90c15 0x73237cc607082e 0x71437246fb8046)))))))) (q (q (q (q (q (q (q (w 0x50c2ad81950da6 0x16e22adc19502e6 0x110411b84eb06c6 0x46409284ef0d1a) (w 0xe5c1ca83430ab6 0x13b40ca8079012a 0x45c0de854e8883 0xb1c36f85710da6)) (q (w 0xc9c194850100da 0x15c608581950536 0x153c1dc81bd0d9d 0x4740e282e10d5a) (w 0x4142b8855b0882 0x1e405680a309da 0x20c0448007032a 0x17400440838d42))) (q (q (w 0x28e0ca8079038a 0x2e436a82bd04a5 0x42415083290a02 0x5cc1c98061024a) (w 0x54c0ad86cf0012 0x45408886df0a76 0x28c2a7819500f2 0x14dc1e044418106)) (q (w 0xe94187855b860e 0x1b5416c84f30552 0xa8414d83290496 0xb62151c3c70546) (w 0xd7411782550566 0xbdc2fb44098812 0x2e415183970812 0x6f409281fd0212)))) (q (q (q (w 0x47408b82070972 0x65403c800900ba 0x20c051854f0882 0x1b72041c6a1098e) (w 0x1a8408e8083032a 0xee4003856e8147 0x73414d832900da 0x1b7c29d86cf00ee)) (q (w 0x6542a780a3022a 0x1a84091811d0106 0x7bc1be866a8147 0x1a8409280a30da6) (w 0x1b9c0aa866a8147 0x5cc0e781950da6 0x28c3508083032a 0x20c35080a30bda))) (q (q (w 0x28e0cd85888107 0x157a0cdc0a70399 0x49419e40838106 0xa8e15e83aa840f) (w 0xeba19ec2c30c51 0x841454409868a 0x244049803a8883 0x2e201dc0df01ba)) (q (w 0x64376409185aa 0xbdc18180b88127 0x126e0c0849a8a77 0x72a2b8c0ad0399) (w 0xdc1444589824a 0x120c14c4037805e 0x193c22b4483879a 0x19ae11b84ca8bdb))))) (q (q (q (q (w 0x19361db864d0775 0x19d21aac1f706aa 0x7c408b46ad8166 0xf1420946cf83d2) (w 0x3d416e44138792 0x8f611e82f50516 0x4a233fc67f09b9 0x11bc1fd412986a2)) (q (w 0x28404c84b28da7 0xc6c18e84ca8967 0x1b7e06584b88dbb 0x12bc263809b09d9) (w 0x12b404d84e08dcf 0x46c28144b38966 0x78c1d944e189ce 0x1bb60bf821e8767))) (q (q (w 0x3ba13dc27b0701 0x1124183438180a6 0x5f4024850a8893 0xbc015868e8dfb) (w 0x136424e84f88057 0x10960eb8424805f 0x80c18783d10ab5 0x156e02e868889b3)) (q (w 0x13322d2c1150b49 0x116c1bc468f8092 0x116e0a186ce86f3 0x177a367c3030771) (w 0x101422c411f823e 0x11660c38694880b 0x177e0da81b30a9d 0x141209cc0190271)))) (q (q (q (w 0x12cc26646ff86ae 0x1c0e14d83968e03 0xe541cb837f0c29 0x17403c867286ff) (w 0x185609286750396 0x72a09fc13f0bcd 0x1b120dcc1b50372 0x18ac1c945e7823a)) (q (w 0x19ce0bb84d48c57 0x5ec021811902c6 0xcde11b833682c7 0x55e0ad81570a65) (w 0x5d2382c06702f1 0x1954256418b8316 0x27c25544b5896a 0x43a255c2c90966))) (q (q (w 0x26c1c0465583be 0x64408e81768703 0x1c1e290838a8323 0x128211dc42d0475) (w 0x12fa216c4f5009a 0x19a40e744bf8406 0x19a62b98407012a 0xeea090c1210d89)) (q (w 0xf9c332470986a2 0x14961a685248e17 0x366001800501b1 0xf561ea817f0849) (w 0x13ca0a8c151022d 0x102627784f10812 0x682212c49b09a1 0x131a0d0c113022a)))))) (q (q (q (q (q (w 0x13c224dc4eb00a6 0xfb405d467b8cf6 0x12424f40bb8a46 0x1c360dc86c487db) (w 0x73c16f80210b6d 0x71416b83408043 0x1c3e1f680ee85bf 0x1c3a071c0c901c5)) (q (w 0x90428c44018802 0x164a120c2430c7e 0x110630986830882 0x18e2090c1130241) (w 0xaf42ff4519846a 0xb722ffc2430be6 0x4d411446398486 0x147a31fc1cb0bb2))) (q (q (w 0xb542df46838486 0x1b7c07645bf803e 0x1c461a8845681db 0x6860d081bd0c21) (w 0x14860c085210d29 0x1c1a06ac0d50d89 0x1b842ec4707868a 0x19a602486688dc3)) (q (w 0x222bec1110af9 0x57413d471384ca 0x9ee05986fa82bb 0x12aa017c161005d) (w 0xc7c34944ab837e 0x11661eb84588d27 0xd5237bc1e90ded 0xf4c11643558226)))) (q (q (q (w 0x15e61078578845b 0x1bfa153c2b9054d 0xc7c1c046fb845e 0x84e10983d4863f) (w 0x17b2191c3230d2d 0x85c18f438183de 0xc8e10b8322863f 0x6e28a801b0cdd)) (q (w 0x133a0aac155022d 0x1b9c20043d58cd6 0x3fc08484c70aba 0xc3c24144018216) (w 0x8b62ba822c8a2b 0x19922aec30f0971 0xa4434945ed8092 0x10040c784d48ccb))) (q (q (w 0x19be082820a8cd7 0x19ac11481110226 0x40d3466b83d6 0x11dc21d82cc8003) (w 0x1b9c17583a5075a 0x12bc27684f109de 0x69e07f810909e6 0x72c04980870171)) (q (w 0x15940b982270cea 0x1354092820706d6 0x100408480ff034e 0x49438641a78cd6) (w 0x19ae17783dc85d7 0x1baa349c61509a9 0x1b4408b86e506fa 0x100426a81950146))))) (q (q (q (q (w 0x1a341cb40a3834e 0x24c03685b90536 0x5cc0bb805d06ce 0x8bc12a86d686cf) (w 0xa6c1cb825586ba 0x1b400386d886bb 0x48c1ae836502ea 0x56c10585df06ce)) (q (w 0x894175857f0ada 0x42c26a81950146 0x69c082810901fe 0x18434540a38802) (w 0x8b61168488834f 0x157a175c2350bb5 0x124359435d8046 0x157c33d866886cf))) (q (q (w 0x100624f84c709aa 0x5b633e816d0511 0xa0c28d80ad0e25 0x13ac0b682630b3e) (w 0x5ec1c58695051e 0xaac0f2866a8bb7 0x14341838409075a 0x176c22f8461088e)) (q (w 0x13bc1a283a506e6 0x8b41de41e589e2 0x63c08b81ad03ca 0x13bc278817b0312) (w 0x2f41d64189874a 0xfd428680dd0812 0x7f414c848b090e 0x157406581890452)))) (q (q (q (w 0x12bc263849f0802 0x28c08480ff0216 0x13bc27883a50972 0xcd428c8306817b) (w 0x50c0b98119038a 0x111c22883eb06ba 0x3fc20484c708ee 0x12e408b83a5068a)) (q (w 0x79c0e980a309de 0x13c405e822703d6 0x3762ae8298817b 0x2f20c4c1130bcd) (w 0x100205ec4f3020a 0x1020d6c0ff0216 0x1654143802b04ee 0xda41b0811702be))) (q (q (w 0xae121824106d6 0x127c33d82910175 0x13ac2578513098e 0x42c0158691080e) (w 0xd74113822501fe 0x74c0f381ed03d6 0x2f405184d5035a 0x1060f581208057)) (q (w 0x32c1ce86d301d1 0x69426384b9074a 0x1ab433a81cb012a 0x15940b98043044e) (w 0x494103832d06d6 0x2f402080a30056 0x145425b402b89e2 0xae082802a8083))))))) (q (q (q (q (q (q (w 0x2ee0f5818f0c29 0x82015c02b09e5 0x15cc04a81cd073e 0xe942e5846d0d22) (w 0xa6c0d48440817b 0x15fc2ec80bd0dc2 0x149c1f3870f012a 0x2f604184c709aa)) (q (w 0x7ac11386b1022d 0x42c08280bd03ce 0x2f6051802b01fe 0x12a429383670e15) (w 0x42c260808309a6 0x136c015810501fe 0x154c34840bd817a 0x131a065c0430d8e))) (q (q (w 0x20c29383e701da 0x28c07f810b0196 0x41426a802b017a 0x44c0f5857c817b) (w 0x12e42f6849e8197 0x15cc02084d281d3 0x10c0e681fd012a 0x5d42ef81e70da2)) (q (w 0x20c3588365022e 0x654065856d01fe 0x106082802b017a 0x19e434280ff00d9) (w 0x5541ca807706d6 0x17405d861503ce 0x104092817302ee 0x28c01580bd032a)))) (q (q (q (w 0x10607484c68057 0x15da02ec4850bb1 0x5d433e828902b2 0x1de0a2826500c2) (w 0x28e0e8808f0c25 0x92a05dc0550a61 0x2a42a640bd849e 0x83c1a6857881d3)) (q (w 0x8bc15c86e881db 0xdc20aac5b70566 0x9940308289062a 0x23c2f1415f828a) (w 0x6b61428266831f 0x35a05dc29f0175 0x3e406c41c581f2 0x366002800301ae))) (q (q (w 0x19020f2c3e509d1 0x36434341ed8406 0xc2b0854700ca 0x7f406c852e83fb) (w 0x89618d84fc81b3 0x6a116c0050ce1 0xc6c27f401b800a 0x6c06c86dc849f)) (q (w 0x6e0fe80b5045a 0x130a06cc31d09a1 0xc7426341fd863a 0xd140f183e4845b) (w 0x127a13bc3c9078a 0x18c2c742858a22 0xbd431a40638b22 0x5ec0ba84a6850f))))) (q (q (q (q (w 0xa7e18e84248533 0x177405181710cf9 0xa2411980ad0696 0x5c62d482bb0566) (w 0x12ba155c5230081 0x13bc27884d50766 0x3ec16d82e109e6 0x3fc27480e90696)) (q (w 0x3a611685bd0166 0xca40ba836f0511 0x3f408e85a50346 0x11ec0e882f900d2) (w 0x234045860b05b6 0x6c00480ff01d2 0x3a611685bd0166 0xb6c2d982bd0c51))) (q (q (w 0x8b405980e905ee 0x19f2074c5bd050e 0x161c2fc81a302b2 0xd4019859301fa) (w 0x1c02f852f01fe 0x6c2de80b301d2 0x18142c14035845a 0x10642288345066a)) (q (w 0x18a2074c41d0a1a 0x47617b86bb0d02 0x47421380e90509 0x74c07f811909d2) (w 0x23c0c781d101fa 0x2cc2db8155055e 0xd42a38225049e 0x4f201ac01b045a)))) (q (q (q (w 0xbd4074c59f06f6 0x158401a829b05ee 0xef4155848a823b 0xb0c36a8567074a) (w 0x7f41b9837b062e 0x9940af810d06e2 0x29c00480bb006e 0xc4c0b882db015a)) (q (w 0x162c186832f050e 0xf241e28561023a 0x47601a829b0036 0x164414d82f701d1) (w 0xd42de811d0166 0xa241a5854a81d3 0x162c16d85a90b32 0x16f4059859101d2))) (q (q (w 0xd400d829b023a 0x3a618d84ea806b 0x17c2984035806a 0x56631e8008823b) (w 0xc40ac863b0b3d 0x6c29c82430516 0x128a0afc5bd006a 0x1c420e41718636)) (q (w 0x78c0b88511078a 0x3f407f84b109d2 0x93c19582e105f2 0x16f42eb84270dba) (w 0x1bc0e8407182be 0x1ba0b8c52f00df 0xacc2978007011e 0xc9416d86a30576)))))) (q (q (q (q (q (w 0x2cc01a801b01fa 0x1c42de815f0dba 0x1c618d84ba80df 0x109c25881e303da) (w 0x3e42eb815f0792 0x13a419582e101f6 0x123a0c7c5bd01fe 0x80c21383a503c6)) (q (w 0x1c425784e90c36 0x3e407d80ff064a 0x63c0af830d0792 0x1b72037c03500de) (w 0x1b72037c06f02be 0xee20afc06f0536 0x63e2f9824105be 0x15d40b4844f0715))) (q (q (w 0xf14239847107d2 0x1bc14780350792 0xd0c0e981e48347 0x159c1da83b90daa) (w 0xa7c0d1839b074a 0x165432b804303fa 0xaa40c7832d06d2 0x17cc2ff815905ba)) (q (w 0xf1412180d90b3e 0x57c147801b0792 0x1b74149829d006a 0x123a06cc56100de) (w 0x109c1d281e3061e 0x13a415e82030bd6 0x3fc16d80710962 0x14042cf80f901f6)))) (q (q (q (w 0x2cc03783c90542 0x1ba0afc03501b2 0x23c0b8418f8652 0x1ae41598007011a) (w 0x1bc00d815f01fa 0x364059818f05b6 0x90c2d3401b806a 0xd4059801b0526)) (q (w 0x48200dc0d900de 0x6c2de4035827e 0x75c08d84128037 0x12b413b84e280df) (w 0x167a06cc01b09ca 0x12ac380412186f6 0x14e41328158827f 0x14e409e415f8a36))) (q (q (w 0x16ca09ec26f04f2 0xdc0a34171867a 0x454137827906e2 0xde16183ab0466) (w 0x12f208ac01b09b9 0x12fc2a1414783da 0x13a407c83c9074a 0xa120c7c22d01fe)) (q (w 0x3f40c785830a1e 0x63e11680ff09d2 0x11320d1c3c903d9 0x48617083c90242) (w 0x68a0a3c18f028d 0xbe425881d905c2 0x13a4213801b09be 0x8b407c80ff00e2))))) (q (q (q (q (w 0xf240908146831f 0x3fc27480f905c2 0x3fc1164121845a 0x68e0c7832a828f) (w 0x75c1e483a5091d 0xc34213801b09be 0xc4c03882030346 0x151c0c7814709d2)) (q (w 0x140c29a84da80e3 0x11e416d418f8952 0x68e116811d0a36 0x1c409e82330576) (w 0xdbc32c413d8656 0x8b400d80690b32 0x5040b384d483b3 0x177414483710086))) (q (q (w 0xcbc19583c904de 0xc5c0af851b03b2 0x106420581a30576 0x146c0ec84a70442) (w 0x13a419583c9078a 0x8b407e80f9028e 0x13a425a813d02be 0x8b407d801b028e)) (q (w 0x14e4090413d80e2 0xbe425a80710b1a 0x63c27341218036 0xbe400d84b50242) (w 0x16402185990a72 0x1c4116858d0512 0x1c609e822d0d6a 0x48611680ab00c5)))) (q (q (q (w 0x1ca038c0710b79 0xbd4116832b01f2 0x8b411e80710a8e 0x1c618c84ed00e2) (w 0x139c26d84e10825 0x914307413d8036 0x17020f2c22d031f 0xd4430b41ed8c46)) (q (w 0x7e434c837083fb 0xdc18b83b90bba 0x68c0ec85a90576 0x186c1ac832f023a) (w 0x1b2c30c81e501f2 0x8b407d80ff01d2 0x68e19280710036 0x1b2c0d1815f02e1))) (q (q (w 0x13b4038832501d2 0x754257415f8632 0x57c2eb85bc8347 0x7e41dd407180e2) (w 0x17ac2f283510752 0x15d41c484f082bf 0x129c1b98221083e 0x9942ca86590cfa)) (q (w 0xf1406b80f30066 0xa7414d828f0792 0x6c18c84ed00e2 0x8b407f84e901f2) (w 0xda402f859481e7 0xa6c116824102b2 0x13ba0acc1e500e2 0x25409e80d900de))))))))) (q (q (q (q (q (q (q (q (w 0x1dc07b84d5094e 0xa7414d828f00be 0x13a425a807101d2 0x2400d822d01fe) (w 0x13a425a80e901e6 0x48400d822d01fe 0xa4c19481e502b2 0xc64276807101d2)) (q (w 0x19603280f680df 0x102c00d867f02c9 0xf241e282210832 0xe40ae867c8037) (w 0x6c0d181148073 0x163c07880390282 0x175426a84a7057a 0x17c132859500ee))) (q (q (w 0x15040a384e90012 0x1bc17b81e50242 0xa4c116831909da 0x3a414b829d0536) (w 0x6e11680fb00e2 0x61c04c81d50c41 0x40c27484af093e 0xe600d81050202)) (q (w 0x189202fc27305c5 0x7cc0cd406f86b2 0x3661a2845880e3 0x17c2074c01b0919) (w 0x83c37640f18576 0x131c224804081e7 0xc1c26540418972 0x6c20640f78976)))) (q (q (q (w 0x48600d8524822b 0xe4209ec0990ced 0x3c42d0414186b2 0x6c07540f18ba6) (w 0x3be00d80ee81d7 0xc120a3c01b0611 0x6c16741598036 0x59600d82d082bb)) (q (w 0x9fa0cdc01b0615 0x6c14041d98036 0x89600d857283cb 0x142a116c01b0a51) (w 0x6c284423d8036 0x91600d85128483 0x86a127c01b07d5 0x6c203421b8036))) (q (q (w 0x9ce00d849284df 0x149a13bc01b0b95 0x6c1e542798036 0xa0600d847484ff) (w 0x145a023c01b008d 0x6c24842858036 0xa4e00d8482850f 0x84a14fc01b0df9)) (q (w 0x6c29042138036 0xae600d870e8557 0x3b2015c01b0055 0x6c38340ed8036) (w 0xb3e00b86ae8037 0x192a168c70b04f1 0x7d431742df86b2 0x7dc32782de83eb))))) (q (q (q (q (w 0x5720fbc11306b2 0x4fc26242df8886 0xf44274413f8966 0xbd62a2816485c7) (w 0xcda17cc6e30bb1 0x13341ea81650732 0x10fc22980ef0386 0x10e42198523082a)) (q (w 0x70e08d83c703b2 0x17dc2ec81b70dc1 0x45a182c1ef0e22 0x14142d181f506fa) (w 0xd54299839704ea 0xca41dc427586a2 0x41410581bd0cba 0x7dc09643098a9e))) (q (q (w 0xc240b981750032 0x5d200cc2750472 0x50c1c981730272 0x6613a801906fa) (w 0x133c26581c30989 0x10d40ec84ea825b 0x4fc09680ef07fa 0x3fc34880b702aa)) (q (w 0x99c00180070212 0xa9414d82a104ba 0xe54299867d051e 0xf1c00c84d506fa) (w 0x13ec15680f6825b 0xf1c156804081ef 0x6ac36c413989da 0x1614049806d000e)))) (q (q (q (w 0x65408b854f0032 0x41407f813909aa 0x4e60fb810b0212 0xbfc194865f0465) (w 0x1bec00c81bd0bee 0x4e20e1c1950a9e 0x70c1d582c30b16 0x32c0f783050772)) (q (w 0x8e61a88645020a 0xcea133c6df01d5 0xb8411a85eb0bfa 0x11b421f82cd02ca) (w 0x4fc13383f907f6 0xb241e383510472 0x3fc0828109098e 0xc1c25e413f855a))) (q (q (w 0xab416480f7046e 0xc3412e815881ef 0x8d407b858b0b72 0x10fc166816505c2) (w 0x99c1fc83fb0aa2 0x131c1e382ad027e 0xb2437380ff020a 0x13b407bc10901fe)) (q (w 0x7bc35f85f6827f 0x16a42a786668473 0x7b4002800701e2 0xaf4159850104b2) (w 0x3fc1dd83b906a2 0xbdc30e810b0212 0x96402f831683db 0x6402084d480bf)))))) (q (q (q (q (q (w 0x8e40f682270083 0x4fc17b82db0552 0x42c08280ff078e 0xed41c78040827f) (w 0xaec15e85d70bee 0xac404482b50566 0x41407f83c70552 0x4b2020c13f0216)) (q (w 0x6ec08b822706d6 0x1c442f581290776 0x7dc30e824b06a2 0x3dc27685cd05b2) (w 0x7b617b84ec8253 0x4a607b81610252 0x640f781c30271 0xbdc16c4139832a))) (q (q (w 0x1c34092824b0272 0x1bec00c81ef0c22 0x4a426a819500f2 0x17da03cc041027e) (w 0x65400c805f0586 0x197409640198b16 0x7d41dc8117044e 0xa243138233006e)) (q (w 0xc1405b800700d6 0x3fc2e681f70032 0x10409f810b0212 0x186c197810500e6) (w 0x13b403c829b0b16 0x6607b81ed01ee 0x3ba01bc68f0949 0xbac0f240418096)))) (q (q (q (w 0x1c240dd82a280bf 0x6ec0fc40798bd6 0x4ec1b0853281ef 0x5ec349412982be) (w 0x604349412d83a6 0x4b410e413982f6 0x102079c21f01e6 0x1af41dc412d812a)) (q (w 0x4b40e7413f83d2 0x103c23481190a46 0xa2a096c0530d2a 0x6a42b8405580aa) (w 0x606056856a82bf 0x18c20e1c0b50ca5 0x7b61dd83b906ae 0xd6a0fac05303c9))) (q (q (w 0x1af42e141f78d02 0x1c05c41f983d2 0x76c32a42278006 0x4c09781488473) (w 0x5a40b3807f0052 0x148c1f480ef0cc6 0xdf42994013835e 0x884009821e8053)) (q (w 0x1f407540138846 0xaa03ec097017e 0x33c0a3407f88ae 0x4be211826e812f) (w 0x220a4c26d0359 0x15440ac416780c2 0x19142f541ad887a 0x5a426a421f86a2))))) (q (q (q (q (w 0x9b631b81168497 0x160411985f50b9d 0x27412f4275819a 0x97e1a885e8813b) (w 0x592151c24f0c11 0x4bc10e42b1855a 0x140578612825f 0xb260c383888577)) (q (w 0x5920c5c1430315 0xf9c33142eb8886 0xeea182c05304f2 0xd3a07bc3b501ee) (w 0x77c01d41338266 0xc2618782030446 0x100a16fc2df04f1 0x4c4006814b0362))) (q (q (w 0x304110807d017e 0xe94143400d81de 0x175c17b80f080fb 0x540638024817f) (w 0xcfc145813700ea 0xd4c11f83bb04b6 0x3410e40158602 0xb8c3528276801b)) (q (w 0xb2c15681ac804b 0x13cc0eb84e880eb 0x46408a81688183 0x3c61e78278818f) (w 0x1a42cb80330cd9 0xcc29781a68067 0x44c03481e90df2 0x4561bd82748067)))) (q (q (q (w 0x4c60ea80990479 0x8b209bc0310291 0x1b3c05c41498092 0xac20a5c3b905ee) (w 0x83c27441ad846e 0x83e194828a8363 0x6c617181b104f1 0xee211fc2bd0565)) (q (w 0x8fc1dc425b85ee 0xb54126423f8822 0x9de04a822484eb 0xeea0f2c29103c9) (w 0x1ad2143c1f30606 0x131a106c4c7041a 0x83426e42b18bf6 0x93411780e0841b))) (q (q (w 0x9ec23280e184a2 0x153406b847f0116 0x36c08e8263082e 0xc22117c5990cc2) (w 0x159201dc03b0306 0x2cc20b81a7028a 0x49403b418380d2 0x22c00441a78b6a)) (q (w 0xb2e2a6812708ca 0x9741e085370335 0x13b423e83a3055a 0x234042827b058e) (w 0xb2c06b847f0116 0xca41938541034e 0xf1c0c1854d0192 0x834117829b00d2))))))) (q (q (q (q (q (q (w 0x80c06d82b1098e 0x131a042c30f09d2 0x3e425c408d81fe 0x21604684c7010a) (w 0xedc12882c10a3d 0xc034803300fe 0xce01581ef0df2 0x83a042c08509d5)) (q (w 0x1b22046c0c50122 0x23403f86290d96 0xac00e812502de 0xf1c355802a8123) (w 0x31604280e50d4a 0x4fc29d86490de5 0x3141c380870d3a 0xac0f7855f09d6))) (q (q (w 0x21407286a5078e 0x5ac1d48090818b 0x7bc37781bd0c22 0xf1c352802b0106) (w 0x94403f40c98abe 0xa2c06480ad0d92 0x5bc0b58125003a 0x7bc37781bd0c22)) (q (w 0xf1c352802b0106 0x1bbc1d485410abe 0x157c1e3802b03de 0x49406a86a50106) (w 0x20c01581ef018a 0xf1c352855f09d6 0x85426e808501ca 0x1a7c04240c5810a)))) (q (q (q (w 0x7340db80d48193 0xac0f786f10cea 0x314064855f01af 0x21407286a50106) (w 0x6f406a4085878e 0x1854114870d0dde 0xca062c02b03de 0x94428f40338166)) (q (w 0x242064c6c900fe 0xea401980c90ae2 0x1bbc0b5816f01aa 0x7bc00e81c7024a) (w 0x3fc04640338056 0x59a046c20f003e 0x21c09f808d002e 0x7bc01986ab0d8a))) (q (q (w 0x35c27580c50056 0xedc19c820e8067 0x23601581ef0bee 0xb7c01b822d0999) (w 0x83c341823501fe 0x25426a82e10582 0x117c1c584f0806f 0xce4145828f049e)) (q (w 0x23401b807f0686 0x17409a8117032e 0x46401581ef02f6 0x42c33d4037838e) (w 0x93c22f84f10716 0xce4145828f09aa 0x23203fc07f0686 0xac03f82ff0756))))) (q (q (q (q (w 0x1764088866e80ff 0xdc114807f0123 0xde0e3802b03de 0x42c01581a10119) (w 0x7401b81130256 0x7bc048863e806f 0xec42f9407f838e 0x14ec0a582270a72)) (q (w 0x1ac00380310212 0xc600e81ef01ea 0x18fc03d81bd00fd 0x42c0e381ef0062) (w 0x147a018c02b006e 0x52c17f8093003e 0x3fc00fc56f0bee 0xac355808703de))) (q (q (w 0x7bc00f40318062 0x1b0200fc0870056 0x52201bc02b05ee 0x19ec24f84c70dce) (w 0x46426a810b01fe 0xac08481ef039e 0xcc2758031006e 0x3fc29d4031810a)) (q (w 0xde1e784f08067 0x9d414540318062 0xc203dc2bb01ea 0xf34279407f8032) (w 0x7a03fc07f011b 0x6e4308838f00f6 0x17dc1db83570d86 0x73c043856f0b86)))) (q (q (q (w 0x1fc01581ef0d56 0xe3c220401f8062 0x6a40db86f70b86 0x125203dc1ef038e) (w 0xcc00380a900d6 0x170c1d485810bea 0x73402e801d0e22 0x1760f7819d00f6)) (q (w 0x6d40de85c30bb1 0x1760f7805d0c22 0x184408b815705f1 0x66408b406b83de) (w 0xaa02ec05d00d6 0x7c02e802b811a 0x414065401f8062 0x7e2758031003e))) (q (q (w 0x7ac08b829b0931 0x95202ec19503ce 0xe54381837b0daa 0x32c08b81bd0536) (w 0xa6c082839502b6 0x13ac02e854f0c2a 0x7e018801f032a 0x1a92018c0550ab1)) (q (w 0x8c430f40558106 0x6600c82e280bb 0x16ba00ac2970029 0x85c15c406b879a) (w 0x1fe04782da80f7 0x6a018c0030061 0xf5c079401b87a6 0x4e10880128107)))))) (q (q (q (q (q (w 0x1f203fc08700fd 0xd44315407d879a 0x2a623184c48123 0x9f435c82570c51) (w 0xac0f783bb003e 0x175c03980be818b 0x61410283dc8193 0xcac34a8385061a)) (q (w 0xeec06283a30686 0xb8417482b70bee 0x10fc22f816502ba 0x10c4219842f0a92) (w 0x7bc04d82370cca 0x1a6c08284b9006e 0xa44277802b0432 0x7c085849f0096))) (q (q (w 0x32204dc0ff098e 0x26c27682f7018a 0x9f4082810b0056 0x19d204dc4f1003e) (w 0x6841c040c584ee 0x13540968343076e 0x4e4148810b006e 0x26c01581ef09e2)) (q (w 0x31400f80ff098e 0xac0f784c70096 0x7c04d80ff006e 0xb3c1b58340818b) (w 0x15bc09f814b0b7e 0x19d430a80870d3a 0x9f42af81250b12 0x21e01581ef003e)))) (q (q (q (w 0x26c04380c5093d 0x6aa043c10b01fe 0x7b204dc0870bbe 0x2e405f84290542) (w 0x1c04d81cd0066 0x1bec30a80ff00da 0x7c13e81950216 0x7bc0498109010e)) (q (w 0xc8c26340078056 0xac00c801f012a 0x21c07f819509aa 0xcc06381ce8067) (w 0x5ec0ca84d50d22 0x7bc085801f04fa 0x3fc02a802b0032 0x1c1c6401f810e))) (q (q (w 0x7c3088153010e 0x15fc37040338056 0x414105803303de 0x7c0158611036a) (w 0x6d41058157010e 0x7c3088105010e 0xca41cb40558056 0xac00f808708ae)) (q (w 0x17dc194865c80db 0x45c00381bd02ea 0x21c03683590c66 0x72c00e801f0c22) (w 0xac0f78055039a 0x44401985d8800f 0x7c02a8091000e 0x1e01581ef010e))))) (q (q (q (q (w 0x1a8200ec1370cf9 0x13ca00fc6a5000e 0x1782015c4af03c6 0x2a42694033826a) (w 0x1b606084dc80ab 0xcaa043c2030971 0x87c32280150c86 0x561a8829b00ba)) (q (w 0xcbc1d081a508c9 0x135c323405d865a 0xdec0a04091857e 0xd44048861a8127) (w 0x26e0f986ce8123 0x1a92054c0fb098d 0xa4416440238046 0x30611881148173))) (q (q (w 0xee18782030075 0x13a2062c2650cad 0x2bc03240c7800e 0x5f402480128193) (w 0x432065c26f0093 0x73204dc2c30136 0x1b3c2b781f3014a 0x1b3206ac00503e6)) (q (w 0x40c03d40d7800a 0x6c414083e70dbe 0xdbc2e8407b85c6 0x19c091870501ae) (w 0x1b9c03d84c680cf 0x19c26a80d5000e 0x70a033c27d010a 0x714064407b85ee)))) (q (q (q (w 0x1ec002800300ce 0x19e00b853e800b 0xb8c13e808504dd 0x44c2ce407b800e) (w 0x49409382488193 0x36e01186ac81ab 0x352079c1b302a1 0x14b4042827d01b6)) (q (w 0x116c0b940d5803e 0x88c035817b09e6 0x11cc235842308ee 0x13b425782ad00ba) (w 0x1a9c0e983c7010e 0x1a2400f85b5082e 0x14b409280db0b6a 0xb4274801f01aa))) (q (q (w 0x17607c801e805b 0xcc079402d805a 0x127a019c60703a2 0x33c1ef406b81fa) (w 0xddc01d81db021e 0xf402382230692 0xa440c386950172 0x3f407d849f095e)) (q (w 0x108c1fa842f0aea 0xf1c24584810912 0x43a01dc01f010a 0xd1c1a4842b074e) (w 0x108c11c82228173 0xf8405c845908d2 0x61c04283c707be 0x2e413080968173)))))))) (q (q (q (q (q (q (q (w 0x10dc225803d008e 0x11e042829107e6 0x1a540e985bb0055 0x11c21084670446) (w 0x3ec24f84af030e 0xdd400f808501fa 0xf041d183c306ee 0xb427783c70076)) (q (w 0x174043855d0972 0x8c12d403b89d2 0x105c0b58032808f 0x6341b8835f028a) (w 0x1d41bd839504ba 0xee417085a30652 0x741ca40338312 0x9b40a1818d06fa))) (q (q (w 0xcc0f481f1022e 0x13cc02384ed046e 0x7c042832f074a 0x13a4295802d09de) (w 0xec278805d0aba 0x11fc05e401d8746 0x2cc02b82dd072e 0x13b417083430046)) (q (w 0x16b41f183af02f6 0xf1c279802b0446 0x14ac042827d003e 0x12bc27480870aba) (w 0x84047823e8067 0x9f401180b304f6 0x2740ac4021810a 0xab417282e902ca)))) (q (q (q (w 0x8427682370c1a 0x13a429584ef010a 0x3ec257803d0066 0xfd421d84470a1a) (w 0x122c24084870846 0xec278801d0782 0x12e4016801f078e 0x13a402e80870aba)) (q (w 0x3fc00f401d8a5a 0x6cc232401d803a 0x860ab8208803f 0x8e025805f0081) (w 0x12ba016c3ed0449 0x1adc16d40338132 0xf614d82888077 0x660468019006d))) (q (q (w 0x89201bc04b0cc9 0x6418240418032 0x15e0a68404808f 0xeba02ec0190441) (w 0x641e1405f8032 0x23600c83be80eb 0x8f2047c0190439 0x6412740978032)) (q (w 0x27600c826e8133 0x9e205cc01904e5 0x6413f40bd8032 0x35600c8280819f) (w 0x1a5206dc019092d 0x6407440f38032 0x42e00c832281d3 0xaaa088c019053d))))) (q (q (q (q (w 0x6407641138032 0xe600c803881db 0xa8a009c0190025 0x6409e41158032) (w 0x4b600c8130824f 0xb42006c0190019 0x6409741318032 0x32e00c80ca825f)) (q (w 0x122090c0190241 0x6401640498032 0xb624e824a8033 0x1c405382fd0075) (w 0x45201dc1f307fe 0xa9c1594071830e 0x4de0ea812e826b 0x10209cc1090065))) (q (q (w 0x5ec299413d8086 0x17ac0dd8116827f 0x5060c9818d0e12 0x18720a4c2eb0179) (w 0x35a0a5c25f03fa 0x4f414640b5816a 0x131c04a827d010a 0x22416981c30e26)) (q (w 0x53604482b4827b 0xd4103413d827a 0x2140a484ec806b 0x8d4154809504fa) (w 0x13a209ec13d05ae 0xda433c4087810e 0x109400d84d28293 0x22400b80088037)))) (q (q (q (w 0xa341b7817882a7 0x13c400d84ce82af 0x13540a485d50032 0x150414d82bd02ae) (w 0xa341478297053a 0x21432881530516 0x53416b809504fa 0x132402a81208033)) (q (w 0xa34021804109a2 0x21426a829b04ca 0xb5c04a803104fa 0x6400180b70212) (w 0x6e0a68089027a 0x2dc00d80c3047d 0x22409e80190006 0x53416b8019018a))) (q (q (w 0xb5c389828c8007 0x3d404482b50162 0xe2f986390006 0xa00cc27105e6) (w 0xbc428f401b85ee 0x198a001c2430006 0x23a018c04f01a6 0x4a027c0eb0a0e)) (q (w 0x622029c09d00a6 0x7405e405583e2 0x22600e809c810b 0xde204ec6f50d89) (w 0x9ac013814f07be 0x37c03a8081001e 0x15240758307028e 0x106c1fb844707e2)))))) (q (q (q (q (q (w 0x3e00e830f0832 0x262013c01d026d 0xfbc0064075803a 0x111402284230a46) (w 0x3600e82cd0b92 0x5a2040c01d01a9 0x7402e4099803a 0x2c600e80ea80bb)) (q (w 0x198a05bc01d01dd 0x740e040bd803a 0x23e00e808e8187 0x902020c01d0081) (w 0x7412240c5803a 0x35600e821a81a7 0x33a05cc01d0171 0x742ab40cf803a))) (q (q (w 0x36e00e80da81bf 0xa12075c01d03b9 0x7414940ef803a 0x3a600e80e881eb) (w 0x99a084c01d0225 0x740414113803a 0x45600e81148107 0x4c203ec01d00f9)) (q (w 0x740784131803a 0x4be00e812e81e3 0x482065c01d0195 0x740234121803a) (w 0xb600e802c808f 0xc2011c01d0045 0x740274031803a 0x1c600e8070809f)))) (q (q (q (w 0x2f200ec01d00a5 0x21c074405387ee 0x28417a8320826f 0x51e09281f8827b) (w 0x4ba009c0130111 0xc7c257414983a6 0x4520a6c4eb098e 0x1b9c0d6414f83a6)) (q (w 0x35a0a9c4eb09de 0x7fc0874017802e 0x12bc05881df0402 0x3a408a81af098e) (w 0x2c0448523018e 0x2bc04a817702f6 0x48c00b80d7014a 0x5e33a84d48017))) (q (q (w 0x200fc01f0ce9 0xf9c018804100a2 0x158c26a4001810a 0x5e409d81508063) (w 0x15540fa405182ee 0x2be02d84d4814b 0x4a061c1d50185 0x63426a401382fe)) (q (w 0x48e1ed823a81af 0x49400f80510ce9 0x2f404a804300a3 0x2f604283e70102) (w 0x4ca09dc107093d 0x34c02f820105de 0x12bc015812f022a 0x13cc1d2807508ee))))) (q (q (q (q (w 0x40404380dc8267 0x108c2a480eb0266 0x13a42798089004a 0xe0c06ec33101ca) (w 0x55e09d84ae8267 0x13e36f8087009d 0x11e02380bd09a9 0x13541ce832d0069)) (q (w 0x3440df810b0002 0x18042324001808e 0x39c00984d5006a 0xe940758001012a) (w 0x94211846d008e 0x13ac27984f10112 0x44a000c13301ca 0x41c01980258206))) (q (q (w 0x21403883e7093e 0x426e806d09e2 0x32436240018266 0x13540e981250c2a) (w 0x13c424f80cb00e2 0x16c1b68564808f 0xaa05ec5ef006a 0x2f426a8121020e)) (q (w 0x409984f1008e 0x4f408186de808f 0xc11a84ed055a 0x127c14e805b0516) (w 0x1b410984d500e2 0x11c06e84f309ba 0x1352000c4e90002 0xd426a400380a2)))) (q (q (q (w 0x11e09d86e6806b 0x146092809d0011 0x394278849b0025 0x16e04a80408027) (w 0x76204ec1870275 0xdcc025807d04d2 0xe4c24f828f09d6 0xb9c08183970e06)) (q (w 0x8040bd82ed0686 0x454069805f010e 0x11dc01584af025e 0x3ac1d28085086e) (w 0x427780750832 0x78418880568097 0x4bc07480f5011a 0x12c08080870972))) (q (q (w 0x3ac1d284810706 0x12e03a841909e6 0x15a42bd81190391 0x180c16d82350552) (w 0x43c11584ed014e 0xac0f0837506ee 0x35407581d300da 0x11dc229846f00be)) (q (w 0x2e41a282e10832 0x13bc27880ef00ea 0x402584f3074a 0x40c043400189d2) (w 0x15e08084b88097 0x23c20c800f00a5 0xeea007c0870972 0x7a40af4053829e))))))) (q (q (q (q (q (q (w 0x62c0c8811680bf 0x24417d861a80db 0x23617d861c80fb 0x264079845d03c9) (w 0xa3432d86588123 0x1c09c84dc814f 0x13bc0d684ea800f 0x1b7c00380808173)) (q (w 0x1e07f84c7020a 0x206257809f0171 0x135204fc14509a9 0x49426a40bd8286) (w 0x18603084d48193 0x4aa034c06909a9 0x16d426a40d382c2 0x3760b0859281ab))) (q (q (w 0x1352072c16108f5 0x1aa426a40e78a3a 0x3be2a684d481d7 0x135207ac66109a9) (w 0x1b2426a40ff8aca 0x42e2ad84d4820b 0x1b82087c1610bb1 0x5b426a412182c2)) (q (w 0x1de03b84d4824b 0x1352095c59b09a9 0x5840cf411f823e 0x4e613684d48267) (w 0xb209dc18309a9 0x50426a402d82c2 0x5060a384d4827b 0x135200fc01f09a9)))) (q (q (q (w 0x1b426a400b8016 0x15602a84d480db 0x1352028c05109a9 0x2d426a40a7814e) (w 0x1c00084c6816b 0x50e00384e88003 0x21a035c18700d5 0x75c097814581f2)) (q (w 0x13cc00080070286 0x53e07d84ae828f 0x4040d1415983aa 0x25424f811300e2) (w 0xaf42eb858f053a 0x175431481710462 0x3c41f382f70d96 0x754038415b89e2))) (q (q (w 0x40c080849f095e 0x56c27680a10226 0x13c407883e70286 0x27425740f1828e) (w 0xe4043802701d2 0x3c42758039800e 0x2760a184f1098e 0x18a4055823100c5)) (q (w 0xbdc0c786cb0012 0x21c01384ae80c7 0x50c00380f901f6 0x27c053409d813a) (w 0xe52053c26500c2 0xdec14a8263024a 0x2431682328157 0x39e073808d05e6))))) (q (q (q (q (w 0x1b7c003800f09d1 0x8cc16183b903a6 0xe0c30e84c70626 0xa6c05585a30b16) (w 0x192007c147013a 0x932032c06708fe 0x3d4039806501ce 0x6fc053800f01f2)) (q (w 0x2ac2d1858b0536 0x12ba007c09d028e 0x105408380330186 0x46c0658089093e) (w 0x1c27784e9098e 0x5f40ab4033801e 0x13a425c80c5004e 0xcc07c8007010e))) (q (q (w 0x514263400f801e 0x127c0e98023011e 0xa3c15082a503da 0xbdc04680bf0852) (w 0x2a2011c4eb000e 0x13b405c80810142 0x50c007809d0046 0x22429180750832)) (q (w 0x51c0428443086e 0xe8c26c84b8801f 0x75425786cf0202 0x1c274814703a6) (w 0x59406881228067 0x10641fb843b0162 0x4b402e8011008a 0x61c006812705d2)))) (q (q (q (w 0x40c080849f095e 0xcc40508033009e 0xab400384e904fa 0x3c0a3801b09da) (w 0x13a4013814e801b 0x5642744011800e 0x21c008401b800e 0x13c400684c701f2)) (q (w 0x51c0078015000e 0x13ac01c84c6801b 0x460a1800d09e2 0x4400d806b0229) (w 0x47a008c4f10286 0xa4299811706c2 0x5f400e401b827a 0x13ac263849f0036))) (q (q (w 0x186419582a5001a 0xd4432287090376 0x3c0088147043e 0x4a407b400d8286) (w 0x1c242d5800d01f6 0x1c00883510c8a 0x360a3800f037e 0x1372007c0d706fd)) (q (w 0x4ec001400d801a 0x2f414c81148007 0x1934036811703a6 0x1400480ad0dee) (w 0x4603b86cb06b6 0x27c0a881e900a1 0x32402a80ff0ce6 0x1b9c05185c48037)))))) (q (q (q (q (q (w 0x127c0c38097012a 0x74c0f984f1098e 0x10c057806100a2 0x414029401b8036) (w 0x4ac1b785a302f6 0x13a4008847d04c6 0x3402a800b000e 0x1b2c0c086288023)) (q (w 0x44000401d85ee 0x7402b86e68023 0x131c00480410262 0x403b80110086) (w 0x1c2008c00d0016 0x13a4278849f0056 0x4407d80fd000e 0x5ec0748142803b))) (q (q (w 0x21c031847d0256 0x2c003801d00ee 0x44006806901f2 0x31c00d80008023) (w 0x4400680c90016 0xe03480028037 0x4600680110036 0x234179862f0465)) (q (w 0xbcc0c082328037 0xb04119401d811a 0x41406683b70776 0x6c23e836f06c6) (w 0x2ac002813903d2 0xc4c04d82328037 0xa6c2d1861d0b16 0x2ac02a801b015e)))) (q (q (q (w 0x3400880070002 0x98c14180e08037 0xa6c005803d01ea 0x34008813b01de) (w 0x2005c01b00d2 0xe005800d0006 0x15408b80d70051 0x44001801b8282)) (q (w 0x372001c00d0016 0x2cc29780e50116 0x4607d802a8017 0x3f401580ed093d) (w 0xc00384e901f6 0x4409740278002 0x3a4025849e8023 0x131c0bf807b0092))) (q (q (w 0x3400384e909e2 0x1fc07240298006 0xae17b8005015a 0x2401586e70049) (w 0x148c24f81070176 0x14274807b0196 0xc013800d0052 0xa40138015000e)) (q (w 0x4cc33e4025898e 0xdec14a8093072a 0x37402c801d04c6 0x1c00c80b30016) (w 0x9c01280050006 0x3e40bf81368017 0x9400384f10033 0x1a2200ec0030286))))) (q (q (w 0x168c03780d30292 0x47400580870182 0x3e414d8003000e 0x340128143000a) (w 0x9c00a801d004e 0x3240aa4003803a 0xc05a80b30c26 0x13bc06c849e800b)) (q (w 0x3f400184f309d6 0x40a180cf0aea 0xabc2d5400b89e2 0x1541ec81f702aa) (w 0x2c00680b505ee 0x44c26340158006 0x3b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031774),(1,207),(2,968374535870103598),(3,193),(5,16644964582),(6,182),(7,9187564032779745599534),(8,136350112686140),(9,1080977164629041183),(10,1080990368835747886),(11,1040432681274490926),(12,864778547213377583),(13,1121528813870047278),(14,157240767250454),(15,1040432131384459310),(16,9187564043224032452788),(17,6775117175692184231462979180806209),(22,91280983579209279060885518),(23,1080969473349263407),(24,1044962120432017454),(26,9150666051479267631150),(27,100949475365900790123454481),(29,136903627563161),(35,117658347560976),(37,12886089789),(40,8523224524999825080366),(42,136901479964718),(45,10133692430),(47,1121514516997644435),(55,1121528812863414441),(58,413),(60,1121528813870317779),(62,1121528813870358743),(65,11806956639300933394492),(66,428),(67,12886179901),(68,432),(72,61151262878699353175269125449089949710),(76,1360113478899384334),(82,10588791429714879569951),(91,157232243326990),(92,1540357530223042582),(99,1499200),(100,127005875298350),(103,424),(106,91270136553518),(109,56630755123279),(111,2951834874649078087697),(113,8117414155483744403483),(116,4362567728),(117,101716235460654),(121,13577312602188029493265),(132,508963937799495697),(133,6789226074625088413742),(135,8486331036855090610223),(136,2398328957001978265617),(138,4362534960),(144,8486331036855224827951),(151,4362567736),(154,1080979922871271568),(159,1121528814205984817),(161,64),(165,9187564043226314358990),(166,10552465438556721700911),(169,103371644043208281390514263),(177,3288653839),(192,972895731307700371),(216,28724166703),(242,12322933991431280402446),(251,8855486620552029077654),(291,1040450275608289415),(297,8597218685024632193230),(300,132505916866772),(323,136904768413849),(349,100616455315591),(492,136903627784342),(499,3514655),(523,100615985488010),(534,7600923328665922953231),(538,3481935),(539,3514703),(545,3514711),(554,3481959),(556,13577312602188029632529),(640,16174973137),(657,3547423),(670,3481903),(698,3481969),(721,16711885004),(725,136904768684244),(728,136903694032953),(735,119310837670039),(739,1080982672120594589),(747,136903963369680),(757,1121530463808970968),(789,1121528813937164464),(815,132505111470256),(867,1085482419764977679),(877,13208337187767973437478),(900,1121528813870317752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394392,get4 s2394392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x171c09a82530b55 0xc17b801d0206 0x148c00a8095015a 0x56005800d0112) (w 0x13ac05c8037008d 0x33c21a84ed098e 0x5400180850886 0x3f400ac4f109de)) (q (w 0x6040fb85aa803b 0x15417b80050166 0xb842d88114804b 0x127c06d818708b2) (w 0xc00384e909d6 0x94276807508be 0x54005800d003a 0x131a005c4f109de))) (q (q (w 0x4e0a180030026 0xccc0f240158016 0x3f400a401d805a 0x10b400e8108802b) (w 0x13e427a84f70942 0x26200ec003000e 0x116402681e50666 0xc27584ef093e)) (q (w 0x74003802f0aea 0x54067853d086a 0x3aa005c4f10016 0x7c07d81fb06d6) (w 0xd406a8051082e 0x2c06480070576 0x12a00ac001001a 0x16fc00b401d800e)))) (q (q (q (w 0xd0c0e980310776 0x127c0c380f3022a 0x15d4063800309d6 0x1064041801d019e) (w 0x34063801500ea 0x24200ac4f10016 0x3f401784a1085a 0x4e0098014802f)) (q (w 0x6c421b80170015 0x54067853d0aea 0x1c00184f50026 0x5400380130032) (w 0x16c0e7400b89e2 0x13ba009c11902c6 0x5600184eb0db6 0x33c07484550026))) (q (q (w 0xec1a1808709da 0x1c00681f3050e 0x4e00081430202 0x50c00580030045) (w 0x148c03a84190002 0x5e06784350112 0x110c276800302a5 0x4e00b8013010a)) (q (w 0x1c0d883e70299 0x131a00bc4ed0006 0x6c00640138026 0x38c06f40198016) (w 0x240108235007e 0x45c16c84a1021a 0xa940c082c503d2 0x17ac0378079051e))))) (q (q (q (q (w 0x91c2eb82590e12 0xd44143807d05ee 0xc27a800b001a 0x5c0008013000e) (w 0xd4400682870032 0x26000800b0026 0x44405b80a50945 0xf6416c8095046a)) (q (w 0xa3c15286c703a6 0xbdc2eb870900f2 0x4c00c800300fa 0x5c004800b0002) (w 0xd4400c800d050e 0x131c00580130002 0x42004c0f90003 0x240a18007010e))) (q (q (w 0x46400a40118002 0x140400740138686 0xbdc02f8181022e 0x3402a800b000a) (w 0x18aa002c0110002 0x5ec0e9810b0026 0x21c0a180e9025e 0x4004800d000e)) (q (w 0x33c22a84ed0016 0x4400c80050022 0x43c0db8120800b 0x3e005806f0772) (w 0xbfc2d185010cbd 0x4bc0bd81d3001e 0x1c0a1808701d2 0x4400280090016)))) (q (w 0xd8409f4005801a 0x50c043814b01d2 0xe0058003000e 0x2cc1ec82f700f1) (w 0x14006800b0006 0x80110012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h29 h55 h59 h80 h112 h117 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u62 := (R (R (R Z4064 u29 29) u93 93) u126 126)
  have good : Claims4 f s2394392 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u62 Z1515 62),Z3467,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z421 1),(R Z1983 u55 55),Z3873,(R u1 Z421 1)⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2266 112),Z4112,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1192,(R (R Z2805 u114 114) u126 126),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z130 65),(R Z1631 u16 16),Z3618,(R u65 Z130 65)⟩,⟨Z531,(R u112 Z2051 112),Z3903,Z531⟩,⟨Z952,(R u63 Z2401 63),Z952,Z952⟩,⟨Z1231,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1231,Z1231⟩⟩,⟨⟨(R Z295 u66 66),Z1780,Z3721,(R Z295 u66 66)⟩,⟨(R Z590 u16 16),(R u98 Z2157 98),Z3959,(R Z590 u16 16)⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩,⟨(R Z1366 u59 59),(R u62 (R Z3200 u61 61) 62),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z342,(R u45 Z1867 45),Z3828,Z342⟩,⟨(R u80 Z701 80),Z2223,Z4039,(R u80 Z701 80)⟩,⟨Z1129,(R u125 (R u117 Z2731 117) 125),Z1129,Z1129⟩,⟨Z1412,Z3327,Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1548 u93 93) u126 126),Z3495,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z447 65),(R (R Z2008 u111 111) u119 119),Z3877,(R u65 Z447 65)⟩,⟨(R u112 (R u80 Z822 80) 112),(R (R u45 Z2300 45) u61 61),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨Z1210,(R Z2883 u55 55),Z1210,Z1210⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1654 u95 95) u128 128),Z3639,(R u1 Z211 1)⟩,⟨Z550,Z2064,Z3916,Z550⟩,⟨(R Z964 u81 81),(R u112 (R u80 Z2479 80) 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1264,Z3007,Z1264,Z1264⟩⟩,⟨⟨Z308,(R Z1794 u97 97),Z3735,Z308⟩,⟨Z618,Z2170,Z3966,Z618⟩,⟨(R u18 Z1081 18),Z2654,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1388 u95 95),(R u63 Z3246 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z346,(R u34 Z1910 34),Z3832,Z346⟩,⟨(R Z746 u16 16),Z2232,(R (R Z4050 u29 29) u93 93),(R Z746 u16 16)⟩,⟨(R Z1154 u55 55),(R u125 (R u117 Z2743 117) 125),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1424,Z3339,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z1563 63),Z3559,(R u1 Z100 1)⟩,⟨Z460,Z2021,Z3882,Z460⟩,⟨(R u82 Z906 82),(R u62 Z2349 62),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1214,(R (R Z2906 u119 119) u128 128),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),Z3682,(R u65 Z233 65)⟩,⟨Z556,(R (R Z2112 u97 97) u109 109),Z3928,Z556⟩,⟨(R u18 Z982 18),Z2594,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u18 Z1305 18),(R Z3094 u59 59),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z318,(R u98 Z1827 98),Z3784,Z318⟩,⟨(R u45 Z631 45),(R Z2196 u59 59),Z3977,(R u45 Z631 45)⟩,⟨(R u82 Z1103 82),Z2678,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u62 Z3268 62) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1937 98),Z3839,(R Z377 u16 16)⟩,⟨(R u80 Z751 80),(R u112 Z2250 112),(R (R Z4061 u29 29) u93 93),(R u80 Z751 80)⟩,⟨Z1167,(R (R u117 Z2749 117) u119 119),Z1167,Z1167⟩,⟨Z1429,Z3452,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1606,Z3614,(R u65 Z126 65)⟩,⟨Z518,Z2043,Z3886,Z518⟩,⟨Z917,(R u63 (R u45 Z2394 45) 63),Z917,Z917⟩,⟨Z1223,(R u57 Z2932 57),Z1223,Z1223⟩⟩,⟨⟨Z244,Z1765,Z3688,Z244⟩,⟨Z560,(R u98 Z2145 98),(R (R Z3945 u29 29) u93 93),Z560⟩,⟨(R u82 Z1000 82),Z2630,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z335,(R u98 Z1839 98),Z3813,Z335⟩,⟨(R (R Z670 u93 93) u109 109),(R (R Z2217 u111 111) u123 123),Z4030,(R (R Z670 u93 93) u109 109)⟩,⟨(R u82 Z1115 82),Z2691,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1404,Z3317,Z1404,Z1404⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1948 98),Z3860,(R u80 Z399 80)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2256 112),Z4075,(R u112 (R u80 Z807 80) 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2776 u50 50) u53 53),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1441,Z3462,Z1441,Z1441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z1516 62),Z3488,(R u65 Z24 65)⟩,⟨(R u65 Z434 65),Z1985,Z3874,(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z818 80) 112),(R u112 Z2268 112),Z4156,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1199,Z2859,Z1199,Z1199⟩⟩,⟨⟨Z158,(R Z1632 u16 16),Z3619,Z158⟩,⟨Z541,(R u112 Z2054 112),Z3906,Z541⟩,⟨Z960,(R u63 Z2402 63),Z960,Z960⟩,⟨Z1234,Z2965,Z1234,Z1234⟩⟩,⟨⟨Z300,Z1789,Z3722,Z300⟩,⟨(R u80 Z597 80),(R u98 Z2160 98),Z3963,(R u80 Z597 80)⟩,⟨(R u117 Z1053 117),Z2647,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1367 u59 59),(R u62 (R Z3201 u61 61) 62),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z343,(R u117 Z1881 117),Z3829,Z343⟩,⟨Z722,Z2226,Z4044,Z722⟩,⟨Z1135,(R u125 (R u117 Z2734 117) 125),Z1135,Z1135⟩,⟨Z1413,Z3333,Z1413,Z1413⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1551 u93 93) u126 126),Z3536,Z88⟩,⟨(R u65 Z449 65),(R (R Z2009 u111 111) u119 119),Z3879,(R u65 Z449 65)⟩,⟨(R u112 (R u80 Z823 80) 112),(R (R u45 Z2302 45) u61 61),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1211,(R Z2884 u55 55),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z221 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3641,(R u65 Z221 65)⟩,⟨Z551,(R u57 (R u45 Z2070 45) 57),Z3919,Z551⟩,⟨(R Z966 u81 81),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z3016 u114 114) u121 121) u126 126),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z309,(R Z1795 u97 97),Z3739,Z309⟩,⟨(R u45 Z622 45),(R Z2191 u59 59),Z3969,(R u45 Z622 45)⟩,⟨(R u18 Z1087 18),Z2655,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z347,(R u34 Z1911 34),Z3833,Z347⟩,⟨(R Z747 u16 16),Z2233,(R (R Z4053 u29 29) u93 93),(R Z747 u16 16)⟩,⟨Z1156,(R u125 (R u117 Z2744 117) 125),Z1156,Z1156⟩,⟨Z1425,Z3341,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z1571 63),Z3572,(R u1 Z102 1)⟩,⟨Z471,(R u112 Z2039 112),Z3883,Z471⟩,⟨(R u82 Z907 82),(R u112 Z2368 112),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1215,(R (R Z2907 u119 119) u128 128),Z1215,Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3683,(R u65 Z237 65)⟩,⟨Z557,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3929,Z557⟩,⟨(R u18 Z983 18),Z2604,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),(R Z3096 u59 59),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z320,(R u98 Z1828 98),Z3787,Z320⟩,⟨(R u45 Z633 45),Z2200,Z3979,(R u45 Z633 45)⟩,⟨(R u82 Z1107 82),Z2681,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1394,(R u63 Z3269 63),Z1394,Z1394⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1942 98),Z3841,(R Z378 u16 16)⟩,⟨(R u80 Z752 80),Z2252,(R (R Z4063 u29 29) u93 93),(R u80 Z752 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2753,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,Z3456,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1617,Z3615,(R u65 Z127 65)⟩,⟨Z519,(R u112 Z2045 112),Z3897,Z519⟩,⟨Z935,(R u63 (R u45 Z2396 45) 63),Z935,Z935⟩,⟨Z1226,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1226,Z1226⟩⟩,⟨⟨Z249,(R Z1769 u33 33),Z3716,Z249⟩,⟨Z574,(R u98 Z2148 98),Z3949,Z574⟩,⟨(R u82 Z1007 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z336,Z1850,Z3816,Z336⟩,⟨Z671,(R (R Z2219 u111 111) u123 123),Z4032,Z671⟩,⟨(R u82 Z1120 82),(R Z2696 u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1406,Z3319,Z1406,Z1406⟩⟩,⟨⟨Z406,(R u98 Z1950 98),Z3861,Z406⟩,⟨(R u112 (R u80 Z810 80) 112),Z2257,Z4103,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1182,(R u117 Z2782 117),Z1182,Z1182⟩,⟨Z1446,Z3463,Z1446,Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z1519 62),Z3489,(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1988,Z3875,(R u65 Z437 65)⟩,⟨(R u112 (R u80 Z819 80) 112),(R (R u45 Z2297 45) u61 61),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨Z1201,(R Z2880 u55 55),Z1201,Z1201⟩⟩,⟨⟨(R Z188 u66 66),(R u80 Z1644 80),Z3620,(R Z188 u66 66)⟩,⟨Z546,(R u112 Z2057 112),Z3907,Z546⟩,⟨Z961,(R u112 (R u80 Z2474 80) 112),Z961,Z961⟩,⟨Z1235,(R u62 (R u57 Z2966 57) 62),Z1235,Z1235⟩⟩,⟨⟨Z302,Z1790,Z3724,Z302⟩,⟨(R u80 Z598 80),(R u98 Z2163 98),Z3964,(R u80 Z598 80)⟩,⟨(R u117 Z1065 117),Z2652,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1375,(R u63 Z3235 63),Z1375,Z1375⟩⟩,⟨⟨Z344,(R u117 Z1894 117),Z3830,Z344⟩,⟨Z724,Z2227,Z4046,Z724⟩,⟨(R Z1151 u55 55),(R u125 (R u117 Z2735 117) 125),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1414,Z3335,Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z1560 63),Z3540,(R u1 Z89 1)⟩,⟨(R u65 Z450 65),(R (R Z2010 u111 111) u119 119),Z3880,(R u65 Z450 65)⟩,⟨(R u80 Z824 80),Z2329,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1212,Z2901,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),Z3644,(R u65 Z231 65)⟩,⟨Z554,(R u57 (R u45 Z2076 45) 57),Z3923,Z554⟩,⟨(R Z967 u81 81),Z2488,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1288,(R Z3092 u59 59),Z1288,Z1288⟩⟩,⟨⟨Z310,(R Z1796 u97 97),Z3756,Z310⟩,⟨(R u45 Z625 45),(R Z2193 u59 59),Z3970,(R u45 Z625 45)⟩,⟨(R u18 Z1089 18),Z2656,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u62 Z3265 62) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z348,(R u98 Z1932 98),Z3835,Z348⟩,⟨(R Z748 u16 16),Z2239,(R (R Z4054 u29 29) u93 93),(R Z748 u16 16)⟩,⟨Z1158,(R u117 Z2745 117),Z1158,Z1158⟩,⟨Z1426,Z3399,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1572 63),Z3579,(R u65 Z115 65)⟩,⟨Z512,Z2040,Z3884,Z512⟩,⟨(R u82 Z910 82),(R u112 Z2370 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1217,(R (R Z2909 u119 119) u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z238 65),Z1746,Z3684,(R u65 Z238 65)⟩,⟨Z558,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3938,Z558⟩,⟨(R u82 Z997 82),(R (R Z2619 u55 55) u59 59),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z330,(R u98 Z1836 98),Z3789,Z330⟩,⟨Z645,Z2205,(R (R Z4018 u29 29) u93 93),Z645⟩,⟨(R u82 Z1109 82),Z2682,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1400,(R u63 Z3271 63),Z1400,Z1400⟩⟩,⟨⟨(R u80 Z384 80),(R u98 Z1943 98),Z3854,(R u80 Z384 80)⟩,⟨(R u80 Z755 80),(R u112 Z2254 112),Z4067,(R u80 Z755 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2767 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1433,Z3458,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1629 u16 16),Z3616,(R u65 Z128 65)⟩,⟨Z521,(R u112 Z2046 112),Z3900,Z521⟩,⟨Z948,(R u63 (R u45 Z2398 45) 63),Z948,Z948⟩,⟨Z1228,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1228,Z1228⟩⟩,⟨⟨Z261,Z1777,Z3718,Z261⟩,⟨Z581,(R u98 Z2151 98),Z3955,Z581⟩,⟨(R u82 Z1009 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R u62 (R Z3198 u61 61) 62),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z340,Z1852,Z3823,Z340⟩,⟨(R Z694 u16 16),(R (R Z2221 u111 111) u123 123),(R (R Z4034 u29 29) u93 93),(R Z694 u16 16)⟩,⟨(R u82 Z1121 82),(R Z2697 u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1407,Z3323,Z1407,Z1407⟩⟩,⟨⟨(R u1 Z411 1),Z1958,Z3866,(R u1 Z411 1)⟩,⟨(R u112 (R u80 Z812 80) 112),Z2259,Z4108,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1190,(R u117 Z2783 117),Z1190,Z1190⟩,⟨Z1500,Z3464,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1538,Z3491,(R u65 Z28 65)⟩,⟨(R u65 Z446 65),(R (R Z2005 u111 111) u119 119),Z3876,(R u65 Z446 65)⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R u45 Z2299 45) u61 61),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨Z1202,(R Z2881 u55 55),Z1202,Z1202⟩⟩,⟨⟨(R u1 Z207 1),(R u80 Z1649 80),Z3632,(R u1 Z207 1)⟩,⟨Z548,Z2060,Z3914,Z548⟩,⟨Z963,(R u112 (R u80 Z2476 80) 112),Z963,Z963⟩,⟨(R (R Z1256 u17 17) u29 29),(R u62 Z2984 62),(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z307,Z1792,Z3733,Z307⟩,⟨(R u80 Z608 80),Z2166,(R (R Z3965 u29 29) u93 93),(R u80 Z608 80)⟩,⟨(R (R Z1070 u81 81) u93 93),Z2653,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z1381,(R u63 Z3236 63),Z1381,Z1381⟩⟩,⟨⟨Z345,(R (R Z1900 u97 97) u109 109),Z3831,Z345⟩,⟨Z735,Z2231,Z4048,Z735⟩,⟨(R Z1153 u55 55),(R u117 Z2736 117),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1421,Z3337,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z1562 63),Z3543,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z2011,Z3881,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 (R u45 Z2339 45) 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1213,Z2904,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),Z3680,(R u65 Z232 65)⟩,⟨Z555,Z2094,(R (R Z3924 u29 29) u93 93),Z555⟩,⟨(R u18 Z972 18),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),(R Z3093 u59 59),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z315,(R u98 Z1826 98),Z3763,Z315⟩,⟨(R u45 Z627 45),(R Z2195 u59 59),Z3975,(R u45 Z627 45)⟩,⟨(R u18 Z1095 18),(R Z2670 u50 50),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u62 Z3266 62) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z349,(R u98 Z1936 98),Z3837,Z349⟩,⟨(R Z749 u16 16),Z2243,(R (R Z4059 u29 29) u93 93),(R Z749 u16 16)⟩,⟨Z1161,(R u125 (R u117 Z2746 117) 125),Z1161,Z1161⟩,⟨Z1427,Z3439,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1573 63),Z3613,(R u65 Z125 65)⟩,⟨Z513,(R u112 Z2042 112),Z3885,Z513⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2380 u109 109) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1222,(R (R Z2910 u119 119) u128 128),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z239 65),Z1763,Z3686,(R u65 Z239 65)⟩,⟨Z559,(R u34 Z2119 34),Z3940,Z559⟩,⟨(R u82 Z998 82),(R (R Z2620 u55 55) u59 59),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z334,(R u98 Z1837 98),Z3794,Z334⟩,⟨(R (R Z669 u93 93) u109 109),Z2211,Z4019,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1113 82),Z2690,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1401,(R u63 Z3273 63),Z1401,Z1401⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1944 98),Z3858,(R u80 Z388 80)⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2255 112),Z4073,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u62 Z2768 62),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1438,Z3460,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1630 u16 16),Z3617,(R u65 Z129 65)⟩,⟨Z522,Z2047,(R (R Z3902 u29 29) u93 93),Z522⟩,⟨Z950,(R u63 Z2399 63),Z950,Z950⟩,⟨Z1229,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1229,Z1229⟩⟩,⟨⟨Z281,Z1778,Z3719,Z281⟩,⟨(R Z588 u16 16),(R u98 Z2154 98),Z3957,(R Z588 u16 16)⟩,⟨(R u82 Z1011 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,(R u62 (R Z3199 u61 61) 62),Z1341,Z1341⟩⟩,⟨⟨Z341,(R u45 Z1854 45),Z3826,Z341⟩,⟨(R Z695 u16 16),(R (R Z2222 u111 111) u123 123),Z4038,(R Z695 u16 16)⟩,⟨Z1126,(R Z2699 u114 114),Z1126,Z1126⟩,⟨Z1411,Z3325,Z1411,Z1411⟩⟩,⟨⟨(R u1 Z417 1),(R Z1982 u55 55),Z3868,(R u1 Z417 1)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2261 112),Z4110,(R u112 (R u80 Z813 80) 112)⟩,⟨Z1191,Z2795,Z1191,Z1191⟩,⟨(R u62 Z1513 62),Z3465,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
