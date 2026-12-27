import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2512264 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677958190) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 1663051) (lf 1711436585662906428)) (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 8633913990596238000266) (lf 14027399313) (lf 3375425)) (node (lf 30238247673863) (lf 3825639445) (lf 12765561280206010400794) (lf 3391859)) (node (lf 981871590655615114) (lf 68723839311925) (lf 66527500754985) (lf 113260167282716))) (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 1053962173263995018) (lf 3178765)) (node (node (lf 113809185431687) (lf 1876088) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 1744981) (lf 3457357)) (node (lf 118208171532423) (lf 100617327796375) (lf 68725718605909) (lf 3441021)) (node (lf 1302559) (lf 614467) (lf 129207851638955) (lf 113260301500446))) (node (node (node (lf 900812294115631238) (lf 1876032) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 15906513101) (lf 3440927)) (node (lf 1187857) (lf 96768768688294) (lf 1540279456911474710) (lf 3490139)) (node (lf 119307280490633) (lf 35737953443865) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 35736342749213) (lf 56630687948871) (lf 876591) (lf 524323))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 936862535504150670) (lf 3211569)) (node (lf 5570207763) (lf 11879702673) (lf 53332287348809) (lf 3211625)) (node (lf 32437673615371) (lf 103916399583387) (lf 57731273482279) (lf 113259898847256)) (node (lf 53330676293649) (lf 5436416071) (lf 203417436569650) (lf 1335416)))) (node (node (node (node (lf 10872766598) (lf 113261912113206) (lf 10872766598) (lf 10872766598)) (lf 1384611) (lf 99740291179273090748661770) (lf 3187075)) (node (node (lf 43432789811215) (lf 14630748250) (lf 43432789811215) (lf 43432789811215)) (lf 7315234859) (lf 5839167571) (lf 3506497)) (node (lf 47832446984211) (lf 12685058227) (lf 121510733439179) (lf 3252619)) (node (lf 1286173) (lf 68723570745373) (lf 1049465172316979368) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 12483076154) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 6241787981) (lf 3277077)) (node (node (lf 96217938911371) (lf 15436021862) (lf 96217938911371) (lf 96217938911371)) (lf 3288719403) (lf 7852466261) (lf 3162451)) (node (lf 963857191877664902) (lf 101167352037526) (lf 68725987057741) (lf 83572547584016)) (node (lf 1288047087694561294) (lf 696397) (lf 129758144315562) (lf 10604027934))) (node (node (node (lf 1006739467) (lf 1015872) (lf 1006739467) (lf 1006739467)) (lf 3825541129) (lf 5436465227) (lf 3195173)) (node (lf 114910844559501) (lf 96218677297294) (lf 119311441748119) (lf 3375457)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 53328528793625) (lf 113812943986823) (lf 1648375744579616814) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 13825409102) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 1712209) (lf 3408183)) (node (lf 10182981059645284720658) (lf 32439284441139) (lf 66526426882073) (lf 3359083)) (node (lf 85232590957988797898440714) (lf 103366643826842) (lf 6913024039) (lf 15369175064)) (node (lf 88521223381137) (lf 5436416009) (lf 8121131093) (lf 102266258800686)))) (node (node (node (node (lf 2617319431) (lf 12214640694) (lf 2617319431) (lf 2617319431)) (lf 1482921) (lf 129207314784459) (lf 3326211)) (node (node (lf 25840603750407) (lf 15704342624) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 5839151123) (lf 3195205)) (node (lf 47832446984199) (lf 12685058197) (lf 120960977617050) (lf 3449251)) (node (lf 121506840682637) (lf 103915929829532) (lf 7315742763) (lf 10469998620))) (node (node (node (lf 40133852274697) (lf 12483231802) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360903) (lf 6241755149) (lf 3522841)) (node (node (lf 113810124955783) (lf 1015928) (lf 113810124955783) (lf 113810124955783)) (lf 3154468903) (lf 14564368595) (lf 3359063)) (node (lf 1253401) (lf 66524279136309) (lf 121510733389981) (lf 10939924496)) (node (lf 87421577519247) (lf 1876169) (lf 68726792233005) (lf 10604183582))) (node (node (node (lf 5033287691) (lf 786499) (lf 5033287691) (lf 5033287691)) (lf 12416524455) (lf 5302214671) (lf 3326245)) (node (lf 7674566190327676371080) (lf 35737416622097) (lf 972895731106496662) (lf 3490145)) (node (lf 1269787) (lf 33539064422427) (lf 860261) (lf 85772107743256)) (node (lf 35736342732825) (lf 118211393151111) (lf 15906513073) (lf 14631067738))) (node (node (node (lf 42333143965709) (lf 14362124374) (lf 42333143965709) (lf 42333143965709)) (lf 129205167038635) (lf 53331750395921) (lf 3211577)) (node (lf 117110136348821) (lf 3691405331) (lf 66526963769369) (lf 3342701)) (node (lf 102814874558603) (lf 1548349) (lf 127008828350631) (lf 10201563160)) (node (lf 1335331) (lf 14564270279) (lf 66528305946681) (lf 117659421818926)))) (node (node (node (node (lf 4764917767) (lf 12214796342) (lf 4764917767) (lf 4764917767)) (lf 1876149) (lf 129206509461643) (lf 3514795)) (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 119861130461395) (lf 3342661)) (node (lf 100615582834823) (lf 1396146674501828646) (lf 53332555817045) (lf 3219847)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 13355929156955920744490) (lf 100066161770526))) (node (node (node (lf 92919001325703) (lf 14362001472) (lf 92919001325703) (lf 92919001325703)) (lf 6715398561535624495238) (lf 14832738507) (lf 3490077)) (node (lf 7600770206283894702214) (lf 97318524510375) (lf 1761367) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 66524279136297) (lf 53332555735073) (lf 9664200720)) (node (lf 87971601760398) (lf 1630279) (lf 15906480301) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 1015875) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 114912858300559) (lf 3309867)) (node (lf 7674638256168252833928) (lf 97318524526737) (lf 118211594469526) (lf 3228003)) (node (lf 50029859676187) (lf 1414163272302936090) (lf 1908965) (lf 100065759117336)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 1712305) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 14362280022) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 14027448521) (lf 3473723)) (node (lf 17044108140563) (lf 102266662445218) (lf 119311374647496) (lf 3285391)) (node (lf 120407194820747) (lf 68723839311931) (lf 127558852591782) (lf 100066027552796)) (node (lf 811043) (lf 15638143177) (lf 1693419987324829752) (lf 15369355310))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 368675) (lf 50033081294923) (lf 1711436585126035516)) (node (node (lf 17043571204107) (lf 126458467762266) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 941365585509941392) (lf 3408193)) (node (lf 47832447000599) (lf 7852204085) (lf 1558296054712647706) (lf 3424627)) (node (lf 981886983952629915) (lf 68723839311917) (lf 13282128667113555558440) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 117660227125306) (lf 10134610055) (lf 10134610055)) (lf 30239724199943) (lf 1679437) (lf 3457297)) (node (node (lf 96217938927759) (lf 1015909) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488486540) (lf 6241820755) (lf 3359055)) (node (lf 118209782210711) (lf 828762948696850582) (lf 68725718605901) (lf 3506557)) (node (lf 17044242358287) (lf 680003) (lf 129758144512202) (lf 117658348077086))) (node (node (node (lf 900812294652502150) (lf 15435874368) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670247) (lf 15906611405) (lf 3490079)) (node (lf 82209907429036952849072140) (lf 792729753094504590) (lf 1540279456911376406) (lf 3539291)) (node (lf 119307817394313) (lf 66524816023593) (lf 1585320401054597152) (lf 9664462864)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 843855) (lf 1335360))) (node (node (node (lf 11476787339) (lf 15369617486) (lf 11476787339) (lf 11476787339)) (lf 58827831894059) (lf 114363102478478) (lf 3195187)) (node (lf 1812127763) (lf 11879686289) (lf 66526963769431) (lf 3228009)) (node (lf 50029859659787) (lf 102816351084699) (lf 7047274567) (lf 117657945423896)) (node (lf 88521357631641) (lf 5973286983) (lf 203417436438578) (lf 1015843)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 120410416455883) (lf 3195139)) (node (node (lf 43433863553039) (lf 827488) (lf 43433863553039) (lf 43433863553039)) (lf 4094042157) (lf 6107603027) (lf 3522881)) (node (lf 30238650327047) (lf 12148170901) (lf 120410684874907) (lf 3375481)) (node (lf 51131384569877) (lf 103916399665309) (lf 1925227) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 15369453626) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 7315529805) (lf 3375385)) (node (node (lf 113810124955787) (lf 15436054630) (lf 113810124955787) (lf 113810124955787)) (lf 26941189316623) (lf 5973385237) (lf 3277139)) (node (lf 963870386419859607) (lf 100617260679318) (lf 68725987057693) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 129207784521898) (lf 15369224222))) (node (node (node (lf 2885787659) (lf 13825065027) (lf 2885787659) (lf 2885787659)) (lf 7046897705) (lf 5436465223) (lf 3227941)) (node (lf 97317584773257) (lf 1450033) (lf 119311441649815) (lf 3408225)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 126459139874978) (lf 128652524994576)) (node (lf 35736342749201) (lf 127008023060679) (lf 15906709681) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 13825441870) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 53331750412365) (lf 3424567)) (node (lf 10182981059645553156114) (lf 3691421747) (lf 66526963769429) (lf 3178861)) (node (lf 87421711769739) (lf 103366643761306) (lf 128108608643271) (lf 126454038577176)) (node (lf 88521290514576) (lf 7047159881) (lf 8121131061) (lf 11677466670)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 1876137) (lf 120410282221707) (lf 3350935)) (node (node (lf 43432789794823) (lf 983136) (lf 43432789794823) (lf 43432789794823)) (lf 7315234829) (lf 6107586579) (lf 3227973)) (node (lf 87421443301511) (lf 1499191) (lf 120960977551514) (lf 3506553)) (node (lf 121508719763613) (lf 35738222010417) (lf 59930565173323) (lf 10603487262))) (node (node (node (lf 9740205152083120300038) (lf 12483264570) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127005875364007) (lf 7315496973) (lf 3244315)) (node (lf 113811198697607) (lf 3154468879) (lf 14832804051) (lf 3408215)) (node (lf 48929945346057) (lf 35737953558569) (lf 121510666338508) (lf 95667175669776)) (node (lf 720663361889681550) (lf 1745101) (lf 13429720636300764741676) (lf 10604216350))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 11342766217) (lf 5302181903) (lf 3162407)) (node (lf 7674638247921714299016) (lf 35737416605713) (lf 118761685926038) (lf 3514795)) (node (lf 17044376608787) (lf 32439015923739) (lf 893029) (lf 86871619387416)) (node (lf 53328528777241) (lf 127007486173319) (lf 1908945) (lf 786467))) (node (node (node (lf 42334217707533) (lf 15369683030) (lf 42334217707533) (lf 42334217707533)) (lf 102816082649227) (lf 53331750363153) (lf 3359035)) (node (lf 116560313385109) (lf 92484965266054652776169490) (lf 66526426767385) (lf 3162479)) (node (lf 120407060603019) (lf 35738222026805) (lf 127558852821190) (lf 86871887822876)) (node (lf 319523) (lf 15638012103) (lf 1693419988130267224) (lf 119858445107246)))) (node (node (node (node (lf 9597689991) (lf 12214829110) (lf 9597689991) (lf 9597689991)) (lf 1026919682631073954) (lf 129207314768011) (lf 3547567)) (node (node (lf 113809185431691) (lf 15704342629) (lf 113809185431691) (lf 113809185431691)) (lf 12685025453) (lf 14363033811) (lf 3342663)) (node (lf 118207768879239) (lf 1396146674501828630) (lf 53332555817037) (lf 3375485)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 130307900334283) (lf 102265185058846))) (node (node (node (lf 92919001391241) (lf 14630469696) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 15906480331) (lf 3522845)) (node (lf 7600842271574581174410) (lf 97318524510351) (lf 48934106587159) (lf 3359067)) (node (lf 84628054252200188107210760) (lf 66524279136281) (lf 53332287299617) (lf 9664225296)) (node (lf 87421510402190) (lf 47834058006599) (lf 1067481769849749676) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 117661569302606) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 114912858267791) (lf 3326251)) (node (lf 1543675923) (lf 11879702701) (lf 1777753) (lf 3309923)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 1941733) (lf 102264782405656)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 129757943038128) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 14362312790) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 114912858284177) (lf 3506491)) (node (lf 17044108140551) (lf 1482805) (lf 119311240331416) (lf 3309935)) (node (lf 120409073901723) (lf 68723570860085) (lf 127008761233574) (lf 102265050841116)) (node (lf 1368227) (lf 14564270217) (lf 68727329235005) (lf 126455514972206))))) (node (node (node (node (node (lf 1335431) (lf 12214337590) (lf 1335431) (lf 1335431)) (lf 368681) (lf 58829979639883) (lf 14020088509751603462204)) (node (node (lf 17043571204103) (lf 128657491050586) (lf 17043571204103) (lf 17043571204103)) (lf 3288703019) (lf 1728595) (lf 3440961)) (node (lf 30238650327059) (lf 7852236853) (lf 1558296054712582170) (lf 3506547)) (node (lf 981886983818403978) (lf 68723839311901) (lf 15638257865) (lf 119857237147676))) (node (node (node (lf 11208351879) (lf 119859250413626) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 5436448843) (lf 3522833)) (node (node (lf 113810124972175) (lf 1876092) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 7852433491) (lf 3457359)) (node (lf 118209782145159) (lf 101167352135846) (lf 68725718605853) (lf 3539325)) (node (lf 1288047087694594070) (lf 811075) (lf 129758144512170) (lf 119857371365406))) (node (node (node (lf 900812294652559497) (lf 15704342592) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825606697) (lf 8707854109071898132620) (lf 3522847)) (node (lf 82209907429036952849072136) (lf 96768768688270) (lf 1540278906820018198) (lf 3244381)) (node (lf 119309428007049) (lf 66524816023577) (lf 1859683) (lf 9664503824)) (node (lf 18144022437905) (lf 118211393167559) (lf 843823) (lf 1335363))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 90068884478223274941366282) (lf 114363102445710) (lf 3277107)) (node (lf 5570256915) (lf 11879653521) (lf 53332287348761) (lf 3309929)) (node (lf 50031738740763) (lf 846779546229620890) (lf 7047274535) (lf 119856968712216)) (node (lf 88521357631633) (lf 5973352521) (lf 203416228479026) (lf 1335420)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 1482915) (lf 129206509478091) (lf 3227907)) (node (node (lf 25840603750411) (lf 1876064) (lf 25840603750411) (lf 25840603750411)) (lf 3288702989) (lf 6107619411) (lf 3547567)) (node (lf 47830836371463) (lf 12685090997) (lf 120960977617098) (lf 3408249)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 7315742819) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 126456320278586) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 5436448781) (lf 3424537)) (node (node (lf 113811198697611) (lf 15704457322) (lf 113811198697611) (lf 113811198697611)) (lf 3288719399) (lf 6241820693) (lf 3293523)) (node (lf 963870386017198214) (lf 1515577) (lf 105180088500219139439820828) (lf 86871082516496)) (node (lf 88521357615255) (lf 1679561) (lf 1941613) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 14362001475) (lf 1812062219) (lf 1812062219)) (lf 7046766601) (lf 5436465167) (lf 3260709)) (node (lf 114910844690577) (lf 35737416622125) (lf 118211661586583) (lf 3440993)) (node (lf 7969822186296669536392) (lf 101716906541208) (lf 128658163130530) (lf 9664659472)) (node (lf 53328528793617) (lf 118210990497927) (lf 1941713) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204361732267) (lf 53331750412361) (lf 3506487)) (node (lf 99516339658901) (lf 3959857203) (lf 66526426865689) (lf 3244397)) (node (lf 102815008792731) (lf 846779546229620890) (lf 128108608643239) (lf 128653061865496)) (node (lf 88521290481808) (lf 7047028745) (lf 8389566517) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 129207314800843) (lf 3416479)) (node (node (lf 43433863667727) (lf 1015904) (lf 43433863667727) (lf 43433863667727)) (lf 11879686315) (lf 102157552558725185994768402) (lf 3260741)) (node (lf 100615985504407) (lf 31339772796951) (lf 120410617757850) (lf 3539321)) (node (lf 6936696433977169445004) (lf 35738222010401) (lf 59930564976683) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 548928) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 100344827939109294114947084) (lf 3375389)) (node (lf 113811198828687) (lf 3154436111) (lf 14295916693) (lf 3424599)) (node (lf 48932092846101) (lf 35737953558553) (lf 121510263619740) (lf 100065222246416)) (node (lf 87971601793174) (lf 1876173) (lf 15906726093) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 15704342595) (lf 5033385995) (lf 5033385995)) (lf 15637749927) (lf 12322785372643846045710) (lf 3309863)) (node (lf 7674638256168252850316) (lf 35737416572945) (lf 972895731106496662) (lf 3539297)) (node (lf 17044376608779) (lf 1414163272303001642) (lf 958565) (lf 10939990040)) (node (lf 35736342732817) (lf 127008023044231) (lf 1908913) (lf 1335392))) (node (node (node (lf 9887797121271134789642) (lf 126458199326806) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129205167055019) (lf 14027448525) (lf 3391803)) (node (lf 116560313417877) (lf 102816619602099) (lf 119311441764505) (lf 3211631)) (node (lf 120409073885339) (lf 35738222026797) (lf 127558852821158) (lf 10940022812)) (node (lf 352291) (lf 13490512009) (lf 1693419988130267192) (lf 11677728814)))) (node (node (node (node (lf 10134560903) (lf 12482773050) (lf 10134560903) (lf 10134560903)) (lf 1368103) (lf 981897982156300426) (lf 3383707)) (node (node (lf 87420906365063) (lf 15705350250) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 14631469267) (lf 3162443)) (node (lf 118209782161559) (lf 1396146674501730326) (lf 68725987057755) (lf 3391869)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 130307900334251) (lf 10603724830))) (node (node (node (lf 110511187435657) (lf 786496) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 13758980237) (lf 3359007)) (node (lf 7600842271574581174406) (lf 97318524477583) (lf 1540279456911474758) (lf 3391835)) (node (lf 84122774184073) (lf 35737953542169) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 1318945) (lf 43435608825863) (lf 876647) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (lf 15637881001) (lf 113813078204559) (lf 3359023)) (node (lf 1812111379) (lf 97318524493969) (lf 53332287348821) (lf 3342691)) (node (lf 32437673615379) (lf 103916399648939) (lf 1892455) (lf 10201071640)) (node (lf 53328528744465) (lf 1035945575865442438) (lf 7852417075) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 14630518874) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695816810658) (lf 14027448465) (lf 3522875)) (node (lf 30238650343447) (lf 7852171315) (lf 1794139) (lf 3482023)) (node (lf 120409073868939) (lf 68723570860077) (lf 1908841) (lf 10469507100)) (node (lf 1400995) (lf 15638012041) (lf 1711436585663037532) (lf 128654538260526))))) (node (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 10773348927599370633250) (lf 50033081278475) (lf 3162371)) (node (node (lf 25840603766799) (lf 14630715482) (lf 25840603766799) (lf 25840603766799)) (lf 3020251149) (lf 50033618231379) (lf 3473729)) (node (lf 47830836371475) (lf 12416622771) (lf 1558295504352788506) (lf 3539315)) (node (lf 981886983952621706) (lf 68723570810909) (lf 15638257833) (lf 10469769244))) (node (node (node (lf 13355835527) (lf 12483035194) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 7315497035) (lf 3178773)) (node (node (lf 113811198713999) (lf 128658296356966) (lf 113811198713999) (lf 113811198713999)) (lf 26941189349415) (lf 6241853525) (lf 3539279)) (node (lf 819742003801809030) (lf 101167352135830) (lf 68725987057749) (lf 3383707)) (node (lf 1288047087694594062) (lf 630857) (lf 1062978719843958954) (lf 10603986974))) (node (node (node (lf 1138699) (lf 983104) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 1695823) (lf 3178789)) (node (lf 82209907429036952849055752) (lf 96768768655502) (lf 119311441748167) (lf 3318163)) (node (lf 6789122479188201341064) (lf 94298575369917379513745432) (lf 7181492323) (lf 15369109520)) (node (lf 35736342749209) (lf 127007486189767) (lf 647215) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 3359031)) (node (lf 5570453523) (lf 1466419) (lf 66526426882121) (lf 3342697)) (node (lf 85231410240267290920763402) (lf 103366643826858) (lf 6913024071) (lf 10201333784)) (node (lf 88521357598865) (lf 7047094345) (lf 8389599349) (lf 100067235512366)))) (node (node (node (node (lf 1543577607) (lf 12214599734) (lf 1543577607) (lf 1543577607)) (lf 1417385) (lf 113813212455051) (lf 3293443)) (node (node (lf 43432789794827) (lf 15435874400) (lf 43432789794827) (lf 43432789794827)) (lf 7315267629) (lf 50033618214931) (lf 3178821)) (node (lf 47832447049751) (lf 12416622741) (lf 990912328639266970) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 103916332548268) (lf 7315742795) (lf 10469965852))) (node (node (node (lf 7305658333200028598407) (lf 128655343566906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 7315628109) (lf 3490073)) (node (node (lf 96217938911367) (lf 15704490090) (lf 96217938911367) (lf 96217938911367)) (lf 3288719375) (lf 7852433429) (lf 3342675)) (node (lf 963870386419851398) (lf 35737953558581) (lf 121510733455517) (lf 9663963152)) (node (lf 88521357582479) (lf 1745097) (lf 68726792478765) (lf 128653464518686))) (node (node (node (lf 2885804043) (lf 14630469699) (lf 2885804043) (lf 2885804043)) (lf 11879653543) (lf 5302214727) (lf 3309861)) (node (lf 6493974569610265067656) (lf 35737416622121) (lf 118761685926086) (lf 3473761)) (node (lf 7969822190145161576584) (lf 1531963) (lf 827491) (lf 9664692240)) (node (lf 53330676293663) (lf 127008023109831) (lf 1941681) (lf 14630469667))) (node (node (node (lf 24740957921293) (lf 14362083414) (lf 24740957921293) (lf 24740957921293)) (lf 102815948431499) (lf 53331750412305) (lf 3522871)) (node (lf 117108525703317) (lf 3959873587) (lf 66526963769417) (lf 3309933)) (node (lf 120407194837147) (lf 102816283967642) (lf 128108608413863) (lf 10201530392)) (node (lf 88521156264080) (lf 14027399367) (lf 68727597867093) (lf 113261375242286)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 1876141) (lf 120410416439435) (lf 3449251)) (node (node (lf 87420906365067) (lf 15435874405) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 120410953392339) (lf 3293509)) (node (lf 118208171548823) (lf 30239992635415) (lf 1810525) (lf 3187075)) (node (lf 8117288054694580748428) (lf 1441187618913452080) (lf 7181459499) (lf 95668115193886))) (node (node (node (lf 92918464454791) (lf 13825065024) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 14027432139) (lf 3391773)) (node (lf 6420178585566483398790) (lf 11142049619144025096206) (lf 14832836821) (lf 3490135)) (node (lf 84628054144109948558278664) (lf 66524816023607) (lf 53332555800657) (lf 102264245534736)) (node (lf 87971601793166) (lf 125358554317000) (lf 15906726061) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 983107) (lf 5033517067) (lf 5033517067)) (lf 12416589993) (lf 114912858300615) (lf 3244331)) (node (lf 7674638256168252850312) (lf 11215841098488869093392) (lf 118761685827734) (lf 3162467)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 1876195) (lf 95667712540696)) (node (lf 53328528777233) (lf 963883583378350214) (lf 15638077617) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 128657222615126) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 114912858316945) (lf 3440955)) (node (lf 1237015) (lf 100067639189666) (lf 119311441666201) (lf 3244399)) (node (lf 102815008776331) (lf 35738222026781) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 417827) (lf 14564335817) (lf 1693419988130136120) (lf 11677769774)))) (node (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 1053955576194228362) (lf 3211529)) (node (node (lf 96216999387271) (lf 983141) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 14631485651) (lf 3342667)) (node (lf 100615985488007) (lf 1396146124410372118) (lf 53332555816989) (lf 3416479)) (node (lf 8117414157133615890572) (lf 581699) (lf 130307900137643) (lf 10603749406))) (node (node (node (lf 110512261243017) (lf 827456) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 14832771277) (lf 3408159)) (node (lf 7600842271574514024582) (lf 96218744414351) (lf 12617969311018801217558) (lf 3440987)) (node (lf 119307280507017) (lf 66524816023605) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 18144022470673) (lf 56630687899719) (lf 876623) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 13825212494) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 114363102478534) (lf 3522863)) (node (lf 3422724115) (lf 11879702697) (lf 66526426882133) (lf 3178857)) (node (lf 50029859659795) (lf 103916399648923) (lf 7047274595) (lf 10201096216)) (node (lf 53330676293657) (lf 1646665) (lf 203417436569682) (lf 983075))) (node (node (node (lf 918828892453732493) (lf 14630559834) (lf 918828892453732493) (lf 918828892453732493)) (lf 8633859947400709554314) (lf 14027432081) (lf 3350935)) (node (lf 47830836387863) (lf 4094107701) (lf 1558296054712647754) (lf 3359091)) (node (lf 837756402579759242) (lf 68723570860061) (lf 66527500755017) (lf 10469531676)) (node (lf 1466531) (lf 8560262142083443769480) (lf 1711436585663037500) (lf 11677925422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a459c3f7076d 0x18f245ac46707de 0x22de340863d8e4e 0x13c43b548b9834a) (w 0x22f639386809177 0x69245fc8b70735 0x18c05b48c182ca 0x1a2e30d868a9187)) (q (w 0x22ec44748c5873a 0x186434448bb9152 0x1c3a463c643073a 0x232e34288c98e22) (w 0xeda466c165104d 0x1c9c32e48cf89ee 0x234638886cc8cbb 0x23562a188d38e1e))) (q (q (w 0x73c2a148d78bee 0x236e31e86c891b3 0x1c9c38548dd8352 0x2386393867291bf) (w 0x232c1ce48e38d92 0x237c33348e58bee 0x239e20a850c91bf 0x1192474c32d064d)) (q (w 0x10dc45948eb8046 0xeda477c46511db 0xeda23bc47708f6 0x186c322440f881e) (w 0x594478c1a70c8b 0x23d613085a491e7 0x119a47bc2750591 0xee423248f98772)))) (q (q (q (w 0x23f607b832691f7 0x69a47fc11b09ad 0x240e0e7890182ca 0x144a477c8ef08cd) (w 0x241620b846700c2 0x241e0e781cb0e85 0x6ea484c2350af1 0xcdc18c490b8246)) (q (w 0xfcc2b78588921b 0x24461bc8396921f 0x135a489c01f0085 0xeda48ac3ef07ee) (w 0xfbc1ec891788ea 0xb1403285a89233 0x72407e81a89237 0x247e4708680923b))) (q (q (w 0x73c1bc839906aa 0x23b625888ec9243 0xeac36287090d25 0x8cc2ba452d8a5a) (w 0xe6c45b81a88d8b 0x1c7438f86ca9247 0x249e08b81b4924b 0x1fc2494c1170371)) (q (w 0x202a493c797124e 0x24ae0da8115022e 0x6dc08b80b510b5 0x2d40db492d836a) (w 0x24c63e68008925f 0x24ce3f380b51011 0x1eec49ac0a90011 0x24d440049378fce))))) (q (q (q (q (w 0x187438d49358fca 0x24ee1a581469273 0x1a24368c6d30da1 0x1a9249fc541127b) (w 0x185c33546a58dfa 0x15024a0c31d0cd7 0x1c7c341494391b6 0x251e1cd89458e3a)) (q (w 0x1aea4a4c1730011 0x2536364894b8e4e 0x19d24a7c6190cf5 0x254631f86758e3e) (w 0x20924a7c94f0d81 0x224a9c7bf1292 0x5d40b887d18fa2 0x252c38d495392a6))) (q (q (w 0x255e49f839a92ab 0x224acc7e50011 0x1f5400447c38f86 0x1efe3df80088fab) (w 0x1be4326495b82d6 0x3a607482070c52 0x19441d586130d31 0x257e1e7845e92bb)) (q (w 0x217a467c4f5119d 0x199a4b0c7d50156 0x237c18e49638e4e 0x259e08b893092cb) (w 0x1a024b4c8cb0bed 0x1864336496b92c6 0x25be38886b492db 0x25ce26189718c82)))) (q (q (q (w 0x1c2c4bac7270d61 0x25e6335864092ef 0x197a3ddc7bb0011 0xcdc43c465f8c36) (w 0xcaa4bdc8391016 0xbbc18f497d8466 0x202c271881892ff 0x25d43644981901e)) (q (w 0x261638f871c9307 0xd5a30cc6190c85 0x190e340861d0ce6 0x224a339c8bd0d61) (w 0x1ac6407883d066e 0x5dc4c3c0ab036d 0x262e05a82c49313 0x1f3643987cd0435))) (q (q (w 0x86a439c68f0755 0x19423f2c8a50fca 0x1a64309c2070c26 0x144a328c3ab0602) (w 0x2a40db498d882e 0xda40338366931f 0x264e49e839a9323 0xcaa4cac0ab0f85)) (q (w 0x6ea4cbc1fb03fe 0x266e0bb89998152 0x16a24cac995106d 0x2d40dd499d84ea) (w 0x268633a8668933f 0xd5a4d1c31f06ae 0x1c9c35149a585de 0x269e38f86bc8d47)))))) (q (q (q (q (q (w 0x26ae28189a98d66 0x15e24d6c48d0a05 0x2da4d7c22b0b0e 0x26c6232845f00ca) (w 0x15e24d9c4170a19 0x8cc16449b58466 0x118c1ed806b136f 0x1e824dcc0ad08ca)) (q (w 0x220a4ddc7ad0b86 0x16fc3d749bd891a 0xddc3c849bf8f42 0xddc3c549c186f2) (w 0xe1440049c3905a 0xe1445749c58eee 0x171c41b49c78f1a 0x6a24e5c7eb1393))) (q (q (w 0x1edc00449cd918e 0x265e4cb8008939f 0x274642d85c310e9 0x3d23e4c7c90011) (w 0x56443e40f58616 0x9cc16249d38f0e 0x176a4ebc0ad13ab 0x8ea2dcc4750b72)) (q (w 0x16a42a6423b83f6 0x138c3ff49d980d2 0x170444849db8fe2 0x21f24efc7f513bb) (w 0x27863c388950a4a 0xa8614b82a10b51 0x1c3c4f1c5e70bed 0x1c9c37449e58c2e)))) (q (q (q (w 0x279e1e984648dd3 0xe724f1c70b13c5 0x1c4438149e985a2 0x10824f5c6770e07) (w 0x18c06749ed886e 0x1c9c37f49ef80ba 0x6d24f8c6810e4f 0x27d608b89f383c6)) (q (w 0x144428a8439083d 0x27e62f3860093ef 0xe4230ac6150e3a 0x25141cc41938326) (w 0x27ee1c2871d8c02 0x1c044fec71f0cd1 0x1bfe49c86fe93ff 0x9741ff49398c02))) (q (q (w 0x280e38585f89403 0x1c3c30086170e41 0x1c3e09080088c2f 0xda22ddc55b0b75) (w 0x1c32502c307061a 0x190c1cc4a07930a 0x282e38b86069413 0x17da506c57d0be9)) (q (w 0x13c42fb4a0f8bd2 0x284e2f387b09423 0x102380c71f0e01 0xcdc42243fb87f6) (w 0x284c3d94a15915a 0x182430380009427 0x18261f783da8c0f 0x178a50bc02b08c9))))) (q (q (q (q (w 0x237c2fc4a198bce 0x18242314a1b863a 0xa54140460988ce 0x287e2598534943b) (w 0x199c510c2ef0635 0x1dba333c6810c3a 0xd62511c335066e 0x98c3ff4a25923e)) (q (w 0xcdc3f542639062 0x2cc13d4a278fce 0x252603181751292 0x19f2514c479076d) (w 0x16b4301461b8c36 0x28ae20a85a28cfb 0x152a508c33b1421 0x1c6a2a5c2010aae))) (q (q (w 0x28be1ab8a2d91c2 0x119a518c0b10371 0x1a42d54a338832 0x28bc3004a3580ce) (w 0x28de20a8466945f 0x28e603180650b55 0xb2251dc3370739 0xb1a51ec21d04c2)) (q (w 0x268418c4a3f805a 0x290619b879c9343 0xb12521c2ef0bc9 0xb12522c2970536) (w 0x11e42324a47849e 0x1aa638b86a89493 0x21aa34ec7170d39 0x2d44e74a4b8bce)))) (q (q (q (w 0x105428a4a4d8162 0x29462be8576949f 0x6ea529c33b108d 0xf6252ac0b10052) (w 0x13642698a5787e2 0x296e28581ba94b3 0x297611d8251064d 0x118a52fc3cf08cd)) (q (w 0xdfc3be4a6180c2 0x25964b285f494c7 0x29961628067036d 0x299e014802d09b1) (w 0x134c534c4b7076d 0x118a535c43f122a 0xf1422f4a6d816a 0x20dc058899494df))) (q (q (w 0x29c60168466932b 0x135a539c4390a21 0xca440248ed91da 0x136253ac32d0676) (w 0x27f435e4a7787a2 0x29e6177880493fb 0x29ee2f384e90bed 0xb2249cc9390bc5)) (q (w 0x2d42334a7d84ee 0x297652e832a94ff 0x180a3aac7550011 0x1a3a30ec61d0e36) (w 0x1a3e1d580011416 0x6da104c2090011 0x25741034a0b812e 0x21b40ad878292bb))))))) (q (q (q (q (q (q (w 0x2a0e1f883d69503 0x6e24c9c9930a7d 0x233c47f4a858156 0x2a2620a845e950f) (w 0x2a2e3f380870e69 0x12bc219829312b9 0x1804301833f0686 0x1c6c1cc818d031e)) (q (w 0x14fa149c6810c6a 0x18d60d2843391b6 0x692539ca730a29 0x15c42a54a8d81fe) (w 0x2a4638f863e951f 0x72c1ab8951034d 0x27f418d4a9386f2 0x27f624682ef0a06))) (q (q (w 0x100e20184070d1d 0x2a5618d89790351 0xe6254bc3850731 0x5ec1b4496992d2) (w 0x13fc30e86ba9533 0x14542d0836e8c3b 0xfd40214a9b82f6 0x260c2a140218042)) (q (w 0x1af254ec4c307eb 0x141446086bd9522 0xe542fb4a9182ca 0x236c2a143958a7e) (w 0x11bc550c1a7153f 0x55c0d24aa38112 0xedc24b841c954b 0x2aa61e784d8954f)))) (q (q (q (w 0xb22555c51d0a09 0x1a45304a47948e 0x140c4a6853e94c3 0x177c3698704955b) (w 0x19fc34f4aaf8d82 0x2ac600084090c22 0x6da559c1e70371 0x2ad605281e502da)) (q (w 0x1ada55bc16f036d 0x25e418d496d92da 0x1ad4468853e9573 0x13044b881a88d6b) (w 0x2aee54f81a491a3 0x43c4b9c9730349 0x1e5c0b58776957b 0x15d255fc1c903a6))) (q (q (w 0x150a560c22f0b0e 0x7243ab4ac388da 0x1a6634c83aa958b 0x180a563c11d0ead) (w 0x24942fe4ac9928a 0x1ade36986b69597 0x1b54566c68b152d 0x19be346866e959f)) (q (w 0x2b46267802b09a5 0xee4569c46908bd 0x118c013845e95ab 0x2b66011846695af) (w 0xd5a56dca7707a2 0x2943cb4add86fe 0x236c0d34adf8e66 0x73c3cb4ae18a82))))) (q (q (q (q (w 0x2b9608781a495c7 0x1302573c2570651 0xcaa574c6cd12de 0x8bc2ba4aeb8056) (w 0x1a4e34983aa95db 0x15cc2ba802d07ad 0x15ea578c57d15df 0x2b143cb4af387a6)) (q (w 0x1fac0f08732958b 0x2bde0b2850495eb 0x133c26c811d09f5 0x1a5e34b83aa95f3) (w 0x2b7a57dc8d30be5 0x2256fc1cf03c2 0x5ac38781b9013a 0x249c3cb87770e66))) (q (q (w 0x6f40e781d903c2 0x1b02387c4b90f6e 0x5f428a46c18da6 0x1aee45e86ba8f6f) (w 0x67245ec10f0635 0x2b3c29f4afd80fa 0x168c035841c959f 0xd145634aff8b4a)) (q (w 0xe62563c7eb144e 0x168423348cb9196 0x2c0e1e784ce9603 0x25a2582ca2d0c01) (w 0x94c4894b07868a 0xbe60ff82f89227 0x8fa11cc1fb0471 0x8042a6423f83f6)))) (q (q (q (w 0xbde0ff82f68a9b 0x9f213dc1fd04f5 0x7f4140427d83fa 0x9fe0fe827e8503) (w 0x243a11ec1fb0479 0x15642c4490f8ab2 0x29360558a4c8b13 0x99250ec1fd1439)) (q (w 0x15442c1426583ea 0x10261d084088b07 0xbca133c1f504cd 0x154c2d941f783ee) (w 0x12561d1849485e7 0xf0a112c1f30449 0x7e42a443c3873e 0x15260548a7c83f3))) (q (q (w 0x25222d9c7e10011 0xd1453a47e183fa 0x29d61d08ab09293 0x100a4ecc20113b1) (w 0x183c00044038742 0x184630880008c1f 0x2305c60b0001 0x191c10340018c1a)) (q (w 0x191e32482068c1b 0x81a324c64b040d 0x193c103464b8c9a 0x193634883aa840f) (w 0x10d21d5c6950755 0x1bdc2e444358d42 0x1a4637a85c88c9f 0x172234ac6fb0b91)))))) (q (q (q (q (q (w 0x1c7c31b45c98de6 0x18b6388862c8c6f 0x10d2311c6fd0c45 0x1b4c31744358dfa) (w 0x18e636986388c5f 0x18c2312c68d0c49 0x1a3431d46318d1a 0x1a3638b86d68c77)) (q (w 0x1722329c7170ca5 0x1c6433145c98e2e 0x182e38c860a8cc7 0x1932323c7190c8d) (w 0x1c2436c464d8e32 0x1b4e38486e28d43 0x1922000c7090001 0x1c2434946498e12))) (q (q (w 0x192e37c864a8d27 0x1ab21d5c6f90755 0x1b1c30746ad8d8e 0x1a5e36386968c1f) (w 0x184232dc67f0cb5 0x7ec00446118cfe 0x836106800883f7 0x22100c2010011)) (q (w 0x7f400441f183e2 0x7fe0ff800883fb 0x22105c20b0011 0x1e54004467f8f8a) (w 0x1b5e3ec80088d8f 0x2236cc7750011 0x1cc400446e38fba 0x16002821a8013)))) (q (q (q (w 0x7e2003c0070435 0x15320fcc54f074a 0x954487421b8aae 0x1bce00189b88a9b) (w 0x2a8a37ac06713b1 0x137c34b46f7839a 0xee422f44df89ce 0x1bee0b589ce8df3)) (q (w 0xcaa37ec15b15b9 0x140ff4709804a 0xddc1cc4711800e 0x15fc2c0895c8e2f) (w 0xda414b827e8e33 0x1654302429786de 0x269c4c283590a0a 0x1af40d345958cea))) (q (q (w 0x17dc4bb84c08c0b 0x1cc60d387968e3f 0x119422f80650841 0x43408386108eeb) (w 0xe0c30947958352 0x1f6608f82008f8b 0x2bc23eec4851551 0x184436e490f8a8a)) (q (w 0x10144af87ee92bb 0x144e744058802 0xb9c4744977800e 0x26e611b89ce91d3) (w 0x27661bc81750fd1 0x100a53ec3d509b1 0x2a8e28185050926 0x1c7a4aac9550a05))))) (q (q (q (q (w 0x2554300471f8206 0x17f24aac37f02b6 0x261427f85df0b26 0x1c344a587270b27) (w 0x1802558c5e70e16 0x14941c28947928e 0x40c2604add8bce 0x2c2601281fa95e3)) (q (w 0x1c7a47ec2e711f9 0x185c2fb471f8676 0x185e2f38525070a 0x243e2ef890f0be5) (w 0x2c2e17986970ddd 0x1b842c14b0d8522 0x25740fc4b0f8c8e 0x2c462b385de92bb))) (q (q (w 0x1944e74b13897a 0x2c5e20a8512962b 0x273a58cc09d0371 0x1a44e74b1b95a2) (w 0x125c568850d0a22 0x2c7e56b89ce963b 0x532590c50b14c2 0x7145464b238082)) (q (w 0x2c9e08f81b8964b 0x2552594c42714e9 0x5e44e749558a4a 0x2cb64c285fe9657) (w 0x2b92597c1510a25 0x1c0c35f4b3182a2 0x2abe55784fe9667 0x264a4bbc7f912ed)))) (q (q (q (w 0x112c29e4b3583b2 0x269c4b786cb097a 0x260c25e4b378d7e 0x13fc224844f0a7a) (w 0x92c2c14b37966e 0x2cde2468b369673 0x69a59dc11709a5 0x15142f24b3d88a2)) (q (w 0x2d0624284fe967f 0x17f25a1c1df0731 0x1c3c3ab4b45930a 0x2d2624e84ce968f) (w 0x17f4300829105e5 0x69c0098aa29697 0x2d3637682f29547 0x2d3e1e585850ae5))) (q (q (w 0x20042f383950c01 0x2a8c46043958fd6 0x2cf45554aa382ca 0xe341a58976967b) (w 0x7dc1b4832705f6 0x1ddc308810b0fce 0x58c07b87e905ce 0x2a8c2f0815102b2)) (q (w 0x252c39381a70352 0x2d2c392871b0c8a 0x12142498b3b0f2e 0x199436d81f9155e) (w 0xeac34b86990dda 0x1124226846b0d26 0x1ed43f687f70a76 0x14ee2e184db0b7e)))))))) (q (q (q (q (q (q (q (w 0x9e42f184851635 0x136c1b4836b05ce 0x5b459e87968ccb 0xde43f4866502a2) (w 0x26143008371138a 0x1b2c322894b0e4e 0x14ec2a086d50d92 0x1fac400870f0bce)) (q (w 0x13bc27584f10eae 0x16fc3fe87ff13b6 0x199608e82388a77 0x1bc42c183a71695) (w 0x92c17f86130dce 0x18042f985f70522 0x1b344c288c90bfa 0x2d1a387c53d0d96))) (q (q (w 0x7e42f0497783be 0xc9c36e82e71547 0xcb45138ac70c26 0x17dc14883810496) (w 0x23242fe86010be6 0x1b2c3668727130a 0x179c4bb853f0d92 0x2cdc3f887eb1002)) (q (w 0x1fdc2e185bf0a76 0x15ca29dc7ff0f6a 0x14744004b1b8436 0xf5447f453b8a76) (w 0x25de4bb87ea91ff 0x200259bc3cb0af1 0x5bc2884b3d8a4e 0x17cc59c85f6968f)))) (q (q (q (w 0x1c5447887969673 0x144459c815102de 0x12f432684850dc2 0x112c226846d0a72) (w 0x14e628b87ed0fee 0x1434194841b1371 0x12f4261848501ee 0x19343708b3891e3)) (q (w 0x289c47883bb0dc3 0x1fb43fb85f7065a 0x2744e743bb8ff6 0x5bc0db851300ca) (w 0x6f40f087970e66 0x1c4c368854311b2 0x145c3f585390776 0x179c29489db0fe2))) (q (q (w 0x200429587770ffe 0x170c2df87fd0fe6 0x2d1c3cb43bb8a76 0x11b448788d9090a) (w 0x1c2c3f586e107be 0x25bc4ba87010d9a 0x179c3bb83bb0d66 0x1fdc400852b0a52)) (q (w 0x145c3ff84470fda 0x1fcc2e187fb13b6 0x1f9a1ddcb3d0a76 0x178c1738315064e) (w 0x125218ac32d01ee 0x14e62f085df01ce 0x179c370870b0e4e 0x7e2478c8730d52))))) (q (q (q (q (w 0x23c634b88f10db6 0x243e2da84110b45 0x1c4c36889770a85 0xf5453385789373) (w 0x2cf6286841b139e 0xa54399847f0bb5 0x5d43cb827b0dee 0x144c033815102de)) (q (w 0xedc2da84110b52 0x17cc2be8b3d092e 0x23c41ef846d1372 0x14ac29485e70eee) (w 0x145c3f687f70ff2 0x1fec2df87fd0972 0x200429387f30b86 0x23c61dd853b0ffe))) (q (q (w 0x26e62898173139d 0x2b1221ec43d01a1 0x2b164e781210236 0xedc4e783cb150d) (w 0x2cf63fc84110836 0x2c7459e88ff1371 0x170c2df87fb0ffa 0x145c3f9852b0eee)) (q (w 0x2004278875709b6 0x1ffc478853b0776 0x1c344c28b4a8777 0x179c34986e10dda) (w 0x2ce436986ec8d27 0x261438586d39696 0x122425e86b312ea 0x112c236846b0d26)))) (q (q (q (w 0x12262f385bf0b86 0x2d2c349c3a71671 0x179c244870e91e3 0x1fdc40085bf0b86) (w 0x1fc43ff87b50fda 0xc5426044898776 0x261446486d28e1f 0x1b4e2f386cb0d9a)) (q (w 0x11ac36989770a7d 0xea429c46d388da 0x1a3437681f91696 0x81c30686490d5a) (w 0x17dc148824b05fe 0x232430085fd0be6 0x1b2c3668727130a 0x179c369853d0d92))) (q (q (w 0x16fc25c87b50fee 0xeec3ff88010b86 0x14fa1d4c53b0912 0x1ab63008489924a) (w 0x1b4e1cc893d0a7d 0x1fa41bf82ef145d 0x5440b9817d0eee 0x47420d87e70a2a)) (q (w 0x136c2698ad1139e 0x1fa62f384f10eae 0x7e45a586ff0a71 0x21cc36d86ef0d52) (w 0x73439946ef8d2e 0xffc2a087970902 0x1c1401f86d1022e 0x15e42ef811d0472)))))) (q (q (q (q (q (w 0x16142a28a8709ae 0x11ac1db8b4f0796 0x121424b86ef0846 0x1fdc3fc858b0fd2) (w 0x138c27784db0fda 0x13c43ab87f309d6 0x1ff201fc55d0bce 0x1fea01fc03f0b7e)) (q (w 0x276c1dd803f0b86 0x20043ff83a90a76 0xea620d8512807f 0x8921ddc03b04bd) (w 0xfcc2ba453b8caa 0x2ba429f46ef8af6 0x26e61bb8b348fd3 0xbda517c3d509ad))) (q (q (w 0xdbc574c36b0612 0x2cd64a181a4963b 0xdaa59ec06b06d5 0x2d2e13c8b4782e2) (w 0x1fd25a8c11b139d 0xee42b9403f807e 0xf061e084bc96a7 0x144a5aac5450bbd)) (q (w 0x14bc1db441f883e 0x195c1324b578a62 0x48451746578c92 0x25c0ee873296b3) (w 0x249c0db8ac50eae 0x6f43f88797036a 0x24964928602924f 0x2d6e295837f0a82)))) (q (q (q (w 0x15d42b9802d0471 0xca418382f896bb 0x2d8611b8b5f8656 0x27644e24b63823e) (w 0x41c26249d98736 0x16d42d14b658922 0x2da60928a2e96cf 0x22ce25b843f1165)) (q (w 0xe625b5c49b0a19 0xde41cd4b6d86f2 0x2dc617b836696df 0x53a59dc4851675) (w 0x152c2d14b738076 0x2dde1bc899296eb 0xeda1e0c48d0781 0x145c5974b79887e))) (q (q (w 0x2df603c80ce96f7 0x12f427f84010df1 0x15ca37cc9751296 0x2b140dc4b7f879e) (w 0x249c3998abf014a 0x6f40e481dd0f2e 0x2afe25888e6924f 0x1cc2493c4b9124d)) (q (w 0xf0a562c081149a 0x184453a869b074e 0x140c00c805501c6 0x6626084bd09fe) (w 0x14540a88b2b0e61 0xee404084bd090a 0xe9e22f846315ae 0x19821e1c29904f5))))) (q (q (q (q (w 0x135a16bc2d70c8e 0x119a330c3d111d6 0x26c4e7469b8136 0x293446147318142) (w 0x100423385a70046 0x133c26b848509fe 0x23ac22b85a291d7 0x1fbc2a086c91296)) (q (w 0x2d12475c469007e 0x150447586cb0b5a 0x1a7420448eb88d2 0x6dc3cb469d90e6) (w 0x2d1616a86129657 0x1192578c4e515e1 0xf3c4af8661162a 0x2e061e989ce962b))) (q (q (w 0x6da5c1cadf08ca 0x1ddc3cb83d30df6 0x2b7c0ec81cf08ce 0x276440046fb837a) (w 0x2e165ab851293b3 0x121426c8023139d 0x14fc364894b09fe 0x10644678757124e)) (q (w 0x257c2328401081a 0xfc3f787f9079e 0x123400c492789b6 0x23c62f388f08033) (w 0x2e1e1d783c51691 0x16ac5c4c06308c5 0x179c4754b8b8832 0x25d43938b1291d7)))) (q (q (q (w 0x2afe25b8abe9627 0xfc3f789271629 0x135c5a88756924f 0x23c25a8c4db09e2) (w 0x1b7c3758b0309b6 0x23242ef85c9090a 0x1b342a28727130a 0x15045bf86c90d96)) (q (w 0x157449384690ba6 0x25dc2c5803f0fde 0xc9a2e4c8010bce 0x2b1c51385e105ce) (w 0x17cc2fb855f065a 0x1b2436687271192 0x10345b346eb8a7e 0x2e2c33089ce91e3))) (q (q (w 0x249c23e88ea924f 0x1fec2a586eb09b6 0x25dc40085e70b92 0x1fd401f87ef0fe6) (w 0x2afc58145c98ffe 0x11d423c83b7092e 0x172420a87f912be 0x2c7a375c03f0fde)) (q (w 0x168c2e684151716 0x1054375854b11d7 0x172601f87ef0b92 0x1b24385871b0729) (w 0x1fbc24686f9072b 0x2c8428946eb807e 0x1ab2493c41511ce 0x179c3f58adf138a))))))) (q (q (q (q (q (q (w 0xf1c4938b571002 0x1fcc20a845f08c6 0xfc3f787f90dd6 0x2b1447c46eb8fe2) (w 0x144c2428151097a 0x7da47cc41511ce 0xde41c083370922 0x17dc2ef85e10cc6)) (q (w 0x179c2a286910c02 0x173440087eb0b46 0x232400c87f3082a 0x25d44a58727130a) (w 0x14f436486cb0d9a 0x1fb42ae86eb08d2 0xfc3f7858b0f6a 0x2c4c1ca41f78fe2))) (q (q (w 0x1fec24688010bce 0x1fcc20a88ea8923 0x276c0fb854b0922 0xfc3f785c90fe2) (w 0x19920fbc7ff0fea 0x2d4426b87570006 0x273a248c4db09e2 0x119420b85c9804a)) (q (w 0x27e2331c3cf12be 0x1fe45ab8801138a 0x2be44a58b408ccb 0x108411c83950766) (w 0x11941fc8065004a 0x1ff458a895f080a 0x15ec5bf82550922 0x1fcc3fa87ff079e)))) (q (q (q (w 0x2dfc2bd85d30cc6 0xc542fb4405879e 0x1c9c2f38ab10982 0x12341ca880112ea) (w 0x234c29f43158ffa 0x15f456f85f30dd7 0xe9a3dac57308ca 0x254c28846fb8df6)) (q (w 0x18043328379138a 0x2e0c29f86cb130a 0x12f424286fb082e 0x1ed41dc83d3078e) (w 0x1fac31e89750bce 0xfc3f783951002 0x27621cac3150fe6 0x144c30085f70726))) (q (q (w 0x19942f3845703c2 0x20043f585730e66 0x23242e9847d08f2 0x1b2c366868b130a) (w 0xe54234853d0daa 0x1fc44ed83150fe6 0x1fd401f87ef080a 0xc560fb821b0ffe)) (q (w 0xc541cac5bd0ff5 0x69a0fbc1f70ffa 0x177418d431582a2 0x199608781a8880b) (w 0x1faa37cc48d0df1 0x9411c46fb95c6 0x10e621c8a688e67 0x117a3dac41908c5))))) (q (q (q (q (w 0x11d451448eb881a 0x271623c8a6e92ef 0x13e2462c8c50da9 0x6da4ecc3ad0766) (w 0x2302513c46700d2 0x29845954a29821e 0x1fac5c18adf039e 0xf143ba4a6f837a)) (q (w 0x25d44a580189563 0x179200cc53f0d92 0x138c2a14ac585ce 0x17cc23488d4958f) (w 0x15ec2c3849095bf 0x119a248c3cf16fe 0x25d447c4ae387a6 0x150c36a86c90c8a))) (q (q (w 0x145c49384690fea 0x276c01f87ef03ee 0x11e41db84970fe2 0x1fe449388e708ea) (w 0x7dc28e87f30a2e 0x1fe601f87ef0fea 0x1ffc33185e715bd 0xf3c5bf857b0afa)) (q (w 0x7dc28e87f3072a 0x1fc43fe88010fea 0x1ffa331c03f0fde 0x1fc433183950922) (w 0x1ff401f87ef0fea 0x17cc1f386e08923 0x198e364870b0a86 0xf4c24289b3139d)))) (q (q (q (w 0x17dc2be85730e1e 0x17242bd470f8be6 0xe9c20b8b8108ca 0x1c4c368854308d2) (w 0x14743f985170e1e 0x25d431e803f0fde 0x15742f386630e4e 0x1fd40fb85270a52)) (q (w 0x12443ff87f70fda 0xe5440087f90436 0x276c40087f90ffa 0x1fe410d84910972) (w 0x6ea1cac8010fea 0x16f43fe43a7949a 0x1ddc0b78513082a 0x14743f985170a56))) (q (q (w 0xfc3f787f503ee 0x124611b8af283ef 0x172611b83d30af1 0x2aa4387c4b10939) (w 0x1fe657d85428fef 0xe523fec24f0471 0xfc3f787f514de 0x1fec0fb86fa91f3)) (q (w 0x7de3fa839511f2 0x1fbc0fb847d15e9 0x1fd44008395007e 0x7de24684c0807f) (w 0x25a21cac48d0979 0x26a426246fb8bce 0x23e6246880189fe 0xc92493c94f06b1)))))) (q (q (q (q (q (w 0x3f454a49cf85ce 0x185630a86ca94df 0x12242fe4adf8a7e 0x2be608a81b895eb) (w 0x1b3257dc0a50371 0x2c4e29f89e593ca 0x7ea58ac15b0a05 0x179c4a34b1f8052)) (q (w 0x2c86295881a928f 0x1b44404846f0a82 0x135a595c80f0d12 0x26044c94b4187a2) (w 0x1504234846507a2 0x1cd4595881b0a56 0x1a2436881e7101e 0x260429f4b2b8736))) (q (q (w 0x1504234846507a2 0x2d46407881b0a56 0x1eea5b3c6890da2 0x2e0e0db8b8182d6) (w 0x794590cb210ef1 0x200a5c6c46f0e6a 0x206a5c7c37106d6 0xdc44c98b918a3a)) (q (w 0x173c1624b9386d6 0x205c13b8b958b52 0x20242e385bf0fce 0x130440584cd08ce) (w 0x145c29f86c912ea 0x3dc28a8513090a 0x205c2df8808972f 0x2e6e20d84171733)))) (q (q (q (w 0x2e6c0bc8b970375 0x2e762e38808972f 0x24de3dd89370156 0x264c5c983791005) (w 0x206c2d4851d00d2 0x9dc16282cb0b9e 0x171c2df87e7102e 0x2dde28e8b76973f)) (q (w 0xb2c5c988031036 0x16a25d0c06b058a 0x16f440b85cd04ee 0x2a7440583cf102a) (w 0x118c23384690772 0x20240dd80f71742 0x2e8e5cb880d173e 0x147c1bb82cb1325))) (q (q (w 0x19c3bc8803058a 0x20345d1816b02ee 0x147400c4ba3972e 0x297c40d880b174b) (w 0x171440b88150832 0x20245d187e70b82 0x24dc5cb880d173e 0x2e5e3dd87b9100e)) (q (w 0xd14462c8c50a85 0xc0407080e8973f 0x91414681350956 0xe6c0c7818d0a06) (w 0x1a2c31d894b0732 0x3861bb86d50d92 0x252c3ac8b3b0a05 0x20644c0829309e2))))) (q (q (q (q (w 0x3842a083e51036 0xddc28f8b9709b6 0x5e43bc8803101a 0x201c0a8816b02ee) (w 0x3a63dd88110f72 0xa3421684ab0ca1 0x4d60c7818d048a 0x914103828506b1)) (q (w 0x2e0a146c8110f72 0x1eea180c1b90226 0x1d641808097013a 0x77c39a87790f32) (w 0x6f40f081d9039e 0xe6c5b78b8e8603 0x18ee16888048957 0x145c28e85131019))) (q (q (w 0x2cee2e387e68ca3 0x2e0e05880af1012 0x264a567c52b159d 0x24da5c7c3850a56) (w 0x123455649379706 0x2e8e1a288189707 0x14fc36a868b152e 0x1d643bc88050a56)) (q (w 0x1d6254bc1e703ca 0x9d41b74ba7822e 0x2eae03381fc9753 0x2eb628e893f16dd) (w 0x7f233ec67d0b51 0xb1416380670052 0x2ebe165863b0fce 0x2e9a5d8c9b91009)))) (q (q (q (w 0x2e9e40c898109e2 0x2ece402830101d1 0x1de428f8ba71761 0x200c0bc880d02d6) (w 0xca5d8c80f02ee 0x934214864d0c3e 0x150c29f83e7094a 0x13042fc85f70276)) (q (w 0x25d4464862d0da2 0xe7434086850d12 0x20444038819068a 0x203c40584e503be) (w 0x1d64090800b01ee 0x9365d887bb0226 0x2012316c2e1058d 0x1194404424d849a))) (q (q (w 0x7402d87ba9763 0x2e725dac0d701aa 0xb2c16387e708fa 0xb2c5da8029126e) (w 0x203c5d98937035a 0xb12126c735049a 0xe625d9c35904c2 0x1d640de868b1746)) (q (w 0x1de4401837703ce 0x9340dc880503ca 0x20625dac735126e 0x20225dbc54309e2) (w 0x14fc1cc8b8d16ce 0x2edc40c84f1068a 0x203c07481e70eb2 0x1de44018377037a))))))))) (q (q (q (q (q (q (q (q (w 0x9340dc880503ca 0x2ed436a8735126e 0x12c44774b6782f6 0x2e3653b83d109ae) (w 0x2a5a5dac47d08c9 0x6f440d881909e2 0x185a54bc1e70eb2 0x206c40c84f1068a)) (q (w 0x203c0f38759100a 0x6e40f28779101a 0x2d9c39a8937049a 0x11bc5a88808849b) (w 0x170c40a46178a82 0x28bc5b3c80916a3 0x260449b8813171a 0x2ede07481ad09b6))) (q (q (w 0x202c5db81511705 0x20542428a7c9707 0x2e3440485c3155a 0x24dc4098bb71706) (w 0x2e4407481ad02a2 0xd64471861694fb 0xb14130881b0a56 0x2cac165863b0fce)) (q (w 0x200c3bc81ef06ee 0x29f4406817b02de 0x3040a8893701d2 0x26e44014617849a) (w 0x2ebc55b817b0ef2 0x18ee49b824d0372 0xd04075806f040d 0x31c09d8137067a)))) (q (q (q (w 0x183c30380310c4e 0x202423784070806 0x123c243840108ce 0x18ec4068aad0a0a) (w 0x1b2431286311296 0x1ee4403853f0daa 0x2ebc07b81511022 0x1394015800b049a)) (q (w 0x44c3ac81211016 0x24dc30b81b901d2 0x2c82037cb910063 0xc4037880d156e) (w 0x203c40289370c2e 0x1be5648b6e8063 0x2012063c1db1009 0x44c5c0877903aa))) (q (q (w 0x6f40dc80c70eb2 0xc649b824d0062 0x31e27289e50a85 0x31c234846f1761) (w 0x6f440d8819068a 0x202c0158805036e 0x6ec08987590242 0x1cd2063c9370062)) (q (w 0xc40db80c7152e 0xdba063c80f126e 0x2e9c5cb40e984f2 0x9362f38818826f) (w 0x1054406433d8c02 0x6f409b81ba8807 0xc44078937036e 0x1f9a018c0c7100a))))) (q (q (q (q (w 0xdac40b82730b82 0x1de440181711696 0x31e1b8838506f2 0x4de04d847d08c5) (w 0xcf2203c2d10e6a 0xc042a086cb130a 0x2b4231433d818e 0xd644708292890f)) (q (w 0x16ec2ed429382ae 0x7a448983ad07fa 0x34c40182930ef2 0x9cc135827701aa) (w 0xb1c40c826100ba 0x1cd404c82e1058a 0x121c404846f08da 0x1e6440887b9100e))) (q (q (w 0x11a406383010062 0xd14369405d867a 0x17459d40d389e2 0x171440a42938ca2) (w 0x264c4c0895f07fb 0x1f9c1498809080e 0x194419e846900ba 0x205a149c0c70602)) (q (w 0x2e7420c84078b82 0xe341c58006891f 0x5943bc880306d6 0x2e6c4068aab02b2) (w 0x93c1cd86811296 0x1f9c16282c90596 0x1004032806b091e 0xc43cc88130526)))) (q (q (q (w 0x2032063c0c70602 0x14ac28e877902e6 0x1f9c2318b9c8527 0xa4c19e805d08d2) (w 0x176063806100d2 0x15042348ad71739 0x202423e8ad6818f 0x19140d380951516)) (q (w 0xc43cc83010daa 0xf445b342938fce 0x1d6408d84d7145e 0x136c40c898109e2) (w 0xa3219ec3010a86 0x20645b78399067e 0x18fc31e86750d02 0x25423681a70d2e))) (q (q (w 0xcf42348ad71012 0x20340ba880306f2 0x147429385290ef2 0x54414980c70a56) (w 0x1e641808811100e 0x31a146c7e70062 0x19443f383010526 0x58430840c7851a)) (q (w 0x2e143bc429382ba 0x58c0aa833d901a 0x55601887991026 0x18440af81530679) (w 0x46c26b83cd02aa 0x13c427587590d32 0x202423588191302 0x136c1f2846915ae)))))) (q (q (q (q (q (w 0x201c409853f0a82 0xc43cc88110f72 0x22d4404433d8016 0x144c040809516ae) (w 0x38c40687790352 0x1e64409815f02a6 0x11e456b41538062 0xcfc1c08398891f)) (q (w 0x1f9c2478b9c8c2f 0xe641818600891f 0xb3c30643038702 0xd0c40c463b859a) (w 0xe6c1ce83830c1a 0x55430383030c76 0x19144c28153091e 0xcf436a86cb0d16))) (q (q (w 0x1f9c1468651018e 0xc0440887b9100e 0x28945b740c78016 0x100c328415386f2) (w 0x5c15b41558a3a 0xa3630380910352 0x58c0af860d0fce 0xe0c1a1826104ea)) (q (w 0xe7425583030a0a 0x19144a589850736 0x1b2c401868b0cbe 0x15045d686d50d92) (w 0x1e6440887b9100e 0xcf640c83010062 0x58c0af828d0c19 0xc0c28283830686)))) (q (q (q (w 0x252c4c2839b073a 0x1b2c345865f0c8a 0x1eea146c6d50d92 0x100e26d89810cc2) (w 0x98414682750fcd 0x1e6440887b9100e 0xde44018b930062 0x11a420189930a7e)) (q (w 0x10040aa8819067a 0xc0420a880d0832 0xdac1b889f882ab 0x134a146c6cb130a) (w 0x3ec4058759119e 0x2440d480f7021a 0x9d43f3863b0c0e 0x204c0aa8303051a))) (q (q (w 0x103440887b9100e 0x261436a86450d16 0x57c0b181510d96 0x59440184ff090a) (w 0x1b244a584011556 0xc43cc8415101a 0x55640c881b100a 0x150429f84690805)) (q (w 0x15ec2d082c8867b 0x58c3074403846a 0x2534280448f82be 0x147c4dc45018a82) (w 0xb3416782068cbf 0xdac184836e8da7 0x204c00387ba9227 0x27962f385de926f))))) (q (q (q (q (w 0xe0c37383430c25 0x185c3008b390bee 0x1b3434589851192 0x73c29f86d50d96) (w 0x179c0188799100a 0xf7c26d88110f72 0x2064407881b0b86 0x11bc46a86e094fb)) (q (w 0x170c294852703c2 0xb844028735101e 0xf7c26d8811100e 0x179c53e85c70fce) (w 0x8321efc81b1032 0xb14328893700c2 0x203c2ce859b0456 0x24242db85730af2))) (q (q (w 0x206c53e83df0bb6 0x171c40b88150fce 0xfc41fc85bf0b86 0x2c6c40a43df87ee) (w 0x1054328c8170b7a 0xfe428e880d08be 0xf7c40483f707e2 0xaf43fe46e19036)) (q (w 0x166c22f47fd804a 0x15cc40487fd0bb6 0xfdc23288150af2 0xfc41fc83df1012) (w 0xfc41fc85730436 0x55429f48d5902a 0x29c3cc8735039a 0x204c477845f1266)))) (q (q (q (w 0xfdc1f883af09b6 0x205c37083df1012 0x23542e287e70b7a 0xb4c5a243df901e) (w 0x149c23984ab0d32 0x14fc46c81510a52 0x19143688617034e 0xafc38a87130d16)) (q (w 0x86c2f3857b0be6 0x206c402880f0602 0x136c40887b9100e 0x1cd449987990102) (w 0x17043f38465014e 0x20642be85bf1012 0x205c2de88150ca2 0x194600289368957))) (q (q (w 0x1444370c15106b1 0xc040aa833c91ab 0x206c402880f0a3a 0x2a2422f880d0832) (w 0x9d4146433d8956 0xa360d3880302a2 0x1f9c01887991202 0x1b5432288190b8e)) (q (w 0xc0440d851d0a7e 0x200a499c80f100a 0x11441628af704ea 0x1b244a589330102) (w 0xc43cc851d0a7e 0x201440783011036 0x24de2e387e705c2 0x100e5cd84030f75))))))) (q (q (q (q (q (q (w 0x1b2433185290a7d 0x100c04081a70c7a 0x143428881510bce 0x20444038937101a) (w 0xc43cc84ab09b6 0x205425884b70942 0x20642e387e70b86 0x201440783011036)) (q (w 0x2032201c33d1012 0x1bdc0a885111266 0x203c20187350112 0x12dc258833d1012) (w 0xc43cc84ab09b6 0x46c02e87ba867b 0x202404489328807 0x121427f840108be))) (q (q (w 0x13ec402840309b2 0xf7c19e84ab09f2 0x147429f86c91296 0x136c0188799039a) (w 0x29f62a289e48cc7 0x1c9c331880d121e 0x73423785430d92 0x2064018879909b6)) (q (w 0x201420184d9090a 0x202427c881b09f6 0x12ac40983b711d6 0xb1a201c33d07be) (w 0x1743dd84fb813e 0x176c406890f0ada 0x100c39a82e1126e 0x1f9c2e1881509b6)))) (q (q (q (w 0x201440d85b50b8e 0xcf41db88eb1012 0x203c255881307be 0x242413b87ba80bb) (w 0x170c40a85d30b52 0x10dc22085c70fce 0x59437b433d80ba 0x12ae40687990807)) (q (w 0x20322b6c37913f1 0x136c2868483126e 0x12c4223805d1166 0x204c1ef833d076e) (w 0x144404083148cc7 0x1b5440682c50c8a 0x73c46c89370b42 0x203c24188050ae6))) (q (q (w 0xc42ec85d30f32 0x174459846909b6 0x1f9c2e18815088e 0xcf41db84b10b8e) (w 0xc56331881307be 0x16aa19ec2e10589 0x174416246638a96 0x1b5447988029517)) (q (w 0x7342e68543133a 0x203c23480a70e6a 0x31c4614a978102 0x17342d4881b100a) (w 0x1e642338a9708fa 0x55446c40c7901e 0x206c40281cd0a3a 0x31c234847d0e6a))))) (q (q (q (q (w 0x202402e84db101e 0x31e0188799062a 0x1741ef8abf122d 0xc5618a88091026) (w 0x31e18a80c71019 0x15ca18ac2db0589 0x205410d89178ba6 0x17406388170b7a)) (q (w 0x31e056846680bb 0x11d41db84b11365 0x2b423188b307be 0x25d41ca49b39026) (w 0x7842a18a978d92 0x11a41dc8ac9900a 0x17426d83cf1016 0x11f439a880f101a))) (q (q (w 0x291c11e82c89637 0x205c595c2771643 0x118c58d88150b7a 0x26ce4d980ad0006) (w 0x1e6440789071741 0xb1417088050062 0x2034035806909b6 0x26ce05689b3082e)) (q (w 0x1acc380824d0bbd 0x2afc4068395091a 0x15142da83b71036 0xf7c4098b8b0b52) (w 0x202c40b84190772 0x171402e8815079e 0x136c4d987e70b82 0x170440b84191712)))) (q (q (q (w 0x1e6258dc9b30fce 0x136c5644b3b8062 0x2afc406805d0772 0x11d44078735076e) (w 0x202c58d846908fa 0x171440b8815079e 0x204c4d987e70b82 0x26aa4d9c05d07be)) (q (w 0xb224d5c395091a 0x2a3c1634ac9805a 0x118c2e685d90b46 0x2014180853f02aa) (w 0xa320aac81b0a3a 0x1e640aa80811206 0x1b5432288190062 0x147440283010a7e))) (q (q (w 0xe5440541559036 0x1f9c2e28815079e 0x14fc364897502aa 0x206c402851d0602) (w 0x55602e83b909b6 0x5544068abf09f1 0x152c487428d87be 0xedc02e828d079e)) (q (w 0xf7c0aa880d157e 0x17fa0aac80f1026 0x2874164428d8b22 0xf4c3dd4903858e) (w 0x55440b85bd102a 0x1e620aac9b300ba 0xdac0a8816d0dee 0xe14401877904ea)))))) (q (q (q (q (q (w 0x1a2c1cd8b6f06e2 0x11bc0f085430daa 0xb2c17088050e6a 0x203428e85fc9367) (w 0x5443658511130a 0x287623786f70a86 0x166c57783d50f75 0x24dc406850d1736)) (q (w 0x73c2f38a1d0e6a 0xc42d68799100a 0x136c40d89b30bb6 0x20542df881700ba) (w 0x20242e387e70b86 0x12c425b881902aa 0x166e40983df076e 0x233c1eb8027147d))) (q (q (w 0x179c2fb83450eb2 0xf7c40c805d09b6 0x171c3f382e11026 0x236446981551012) (w 0x120c234881b09b6 0x166c402815507be 0x166e115857487bf 0x1bea1efc3df1675)) (q (w 0x25240e4893786f2 0x1d640188799100a 0x2a0c40188cf0996 0xb1c160802704ea) (w 0x206c1ef89b30ade 0x205c02e84db1026 0x1f9c2e188150b7e 0x20640aa88090b8e)))) (q (q (q (w 0x2034040893287bf 0x15bc2b5890f058e 0x1f9c2e188150bb6 0x16fc40b85b50b8e) (w 0x15ac4d9881a8ad7 0x16fc40b85c70fce 0xc428684aa8ad7 0x11fc4ce87351006)) (q (w 0x131c2b588b3086e 0x204c1ef85b513b2 0x16fc40b805d09b6 0x55440485c70fce) (w 0x2d4232405d901e 0xf7e258849882ab 0x13fa255c9751405 0x15ae29f84c7929a))) (q (q (w 0x1f9e28389a90979 0x16ac2d2843b0839 0x194640986509267 0xb024a4c2550479) (w 0xa7c03e494d8456 0x7da14fc1970332 0x26ce364899d92ea 0x1dca4ecc159034d)) (q (w 0x2842304a0383ae 0x2842324a1d87a2 0x12dc2884a3f87a2 0x1842874a83876e) (w 0x105c22f84671166 0x2cee23c845e9637 0x286a5a2cb1f09ad 0x15cc2bd857d043a))))) (q (q (q (q (w 0x2d9e01181fe9437 0xe42512ca250735 0x2e0e14d8b818612 0x2e26164832106dd) (w 0x1f525c8c70f09ad 0x12cc5bc4b938242 0xfbc5bcc5150a26 0x27b64f68464972f)) (q (w 0x19c4814b9b94fe 0x23b42324ba18592 0xf4453b8a7f11db 0x2ebe1398b1c975b) (w 0xca2539ca731505 0x7ec1644a838466 0x4845d64bb183fa 0x1ac5904bad816a))) (q (q (w 0x2ede2328463079e 0x8e2513c0ab144d 0x8e62b9857b04aa 0x6e25dcc2ef0631) (w 0x7541cd4bbb8242 0x12c426b4bbd86ee 0x1d0a5dfc3d114ee 0x1f525e0c2d108fa)) (q (w 0x2c45934bc382f2 0x2f1605889e6964f 0x14d24d0c9a106ad 0xf0c2d144438886) (w 0xf3c2bd43c38b56 0x119c5cb84628a6b 0x2f1e0bc81b6972f 0x16aa5e4c3cf0471)))) (q (q (q (w 0xbe41934bcb882a 0x2d7c11d821104a2 0x2f365c884d88477 0x12725e7c5cd0b51) (w 0x178a53bca77177e 0xbbc2f14bd193d6 0x2f562a585a697a7 0x155c2ac8b7f1131)) (q (w 0x2f6620c821a97af 0xf3c52f88ed1551 0x2f6e1e7857891db 0x135a0c8c19100d9) (w 0xc621f9c3f907e6 0x295a5eec68112c6 0x295e26c84d3004e 0x2f7e11d802516bd))) (q (q (w 0x2f8601280270af5 0x12145f1c2e71431 0x134c1e58a7297cb 0x24545584a7389b2) (w 0xb445b74915875a 0x2f9e08f89309563 0x2fa628984b30935 0x105c5cb4beb8f6e)) (q (w 0x2fbe001812c97db 0x7fa5f4cbe90a29 0x2fc61948325023e 0x2922503ca070bfd) (w 0x179c4444a498792 0x2fd618482f897e7 0xcaa5fbc16b036d 0x2fee1648bf986c6)))))))) (q (q (q (q (q (q (q (w 0x22e04580950e59 0x22c3d080870e79 0x2ff608784c08117 0x20f43ce81cd0e71) (w 0x1e840ab878097ff 0x14ac29f4c019042 0x30162db85a49807 0xdba603c10f1529)) (q (w 0x2bc0dc4c0982f6 0x2ab2606c1131817 0x1845844c0f89c6 0xd92584c2c50582) (w 0x9cc0fe4c1185ee 0x30560bb836a9827 0x1b1a60bcb0906d5 0x30663d58005000e))) (q (q (w 0x1f0a503ca070be9 0x21041348273000a 0x1400387c29837 0x2bc3e14c1d9082) (w 0x308637f89f8983f 0x308e05480af0419 0x255624685e712a9 0x7f260fc0a9183d)) (q (w 0xb04163826b015e 0x1bac2fb4c2585b6 0x309e0bb87c28dd7 0xd9a614c6ef07ad) (w 0x9441604c2b861a 0x79c58c425184ae 0x303e2468c0e985b 0x6ea617c4b30931)))) (q (q (q (w 0x29141b54c31815e 0xc1c6154c3384d2 0x147428f87909857 0x209c0bb87d4986b) (w 0x30e61188b5e986f 0x135c1ec83af0939 0x13c43a84c3b8e1e 0x13c43b24c3d8f1e)) (q (w 0x147c3bd4c3f910e 0x179c5084c41904e 0x28c05480089887 0xb45c84c45815e) (w 0x4846184b9194ce 0x31260918996988f 0x2ab2625c2310655 0x2744cb4c4d8a3a))) (q (q (w 0x7ba627c123012e 0x5ec1b54c51833a 0x31560138bcc98a7 0x30d43c2852b1111) (w 0x315e237874c986b 0xdaa62cc5e70e9d 0x316e0bb81b700c6 0x2d9e0db8b6706d1)) (q (w 0x2d9a35ac6b503ed 0x7fc1b74b6798b6 0x24ce13a893298b7 0x16aa62ec0290371) (w 0x15645774c5f84ea 0x30d44f04c618762 0x278e4ba89e293c3 0x2f84631c235058d))))) (q (q (q (q (w 0x27c04c86c698cb 0x2f765ee839698cf 0x31a60118029058d 0x31ae16f82db1831) (w 0x16f401f82330f59 0x9b46024c6d8b82 0x31c60b9851298df 0x1ac2d14c738836)) (q (w 0x2041624c758b4a 0x120624083b698ef 0x1e9263cc1750a21 0x13a438f4c7b8a3a) (w 0x31f620a84628e3f 0x1d9a3fac9db0fe9 0x224a4edc4e309d2 0x31fe4ed876f09ca))) (q (q (w 0x320643784f10ec5 0x7ea641c4f10ea5 0x12342834c8582f2 0x31fc6408878990f) (w 0x1bfe37f85fe9913 0xc92645c0630581 0x2b45db4c8d85f2 0x246e13b891a976f)) (q (w 0xb1a645cc8b058d 0xb12647c25b04aa 0x324653080670bb2 0x324e1d684211169) (w 0x7fa4eac0a913a9 0x32561b4836b04e6 0x259a34fc65b0d3d 0x6dc0da8023012e)))) (q (q (q (w 0x1cb40f087a692cf 0x7644ab4907920e 0x44c3dd495786ee 0xf7e26483de992f) (w 0x2f9a398c0a70e61 0x241c5ff4be78246 0x276e4ed8c8097ff 0x30b2640c115192d)) (q (w 0x9b418a4c2d8226 0x312e0928c4a992f 0x1a7237ac5570de9 0xc5db469d8742) (w 0x2e3e0ec8b8e976f 0x2f238cc5510e31 0x34a05dc0bb0006 0x2d45cd40bd83be))) (q (q (w 0x3860ad80e081a7 0x14424f1c9e30729 0xc0c24b9b8a2e 0x326e20a8b969933) (w 0x15be016856f1291 0x2526435846f0e9d 0xc9a64ec26d0435 0x324c1ed4c9f8612)) (q (w 0x328603586089927 0x1f9a5facbf50649 0x1f9e23183b90802 0x2c22651c1d30ef9) (w 0x19c41a34ca580ce 0x2a45fb43478c8e 0x29960548a648ce3 0x6d2653c0a708c9)))))) (q (q (q (q (q (w 0x8bc6464ca9822a 0x168c035827a9957 0x1a34551427b8b4a 0x2c45244aa38c1a) (w 0x32be11881fa995b 0x47c5d84cb197e2 0x2cc05686c69967 0x32de01581fe996b)) (q (w 0x27e265cc0b3142d 0x1c2d94cbb86fe 0x15ea65ec8a1000a 0x10643044c299852) (w 0x84417c4cbf8006 0x330e2f3887a9983 0x305a662c5d10b45 0x8c05c4cc784ea))) (q (q (w 0xb02664c2c71916 0x10ec2dd4ccb84da 0xb1c2a684648877 0x16ee08e83268a9b) (w 0x2292666c48d0bbd 0x2562667c8a10bce 0x1400385b30bce 0x1c1004cd1999e)) (q (w 0x1c42669c557000a 0x1a40c04cd585ea 0x2cc5714cd786d6 0x33664db854a95c7) (w 0xdbc1b5838d19a9 0xe2c17a836499b7 0x337604f82c886cb 0xc9a66fc02b0651)))) (q (q (q (w 0x3386014822d19aa 0x29a2671c0610d8d 0x29a626984d907e2 0x3396173837106cd) (w 0x2942673cc2b16e1 0x8c1944a518772 0x1845224ce9804a 0x5c41b24ceb86de)) (q (w 0x33ae675836686cb 0x1d4a671c02319c5 0xa742d24ced823a 0x33be1198324853b) (w 0x118a5cdc4851735 0x3352678c06300d6 0x33ce1938329045e 0x178267ac1231505))) (q (q (w 0x94466946ff8dfe 0x32dc19242519856 0x33de4a289f8996f 0x1d5267cc1210ea9) (w 0x2f441ad4cfb823e 0x144c2868151090a 0x1c00286e297a3 0x140fe4cfd913a)) (q (w 0x1c00287c899ff 0x17044534d0190c6 0x55c3c24d038b8a 0x341e38186409a0b) (w 0x5946824d098bc2 0x87413082c09a0b 0x1c00287d49a17 0x56c0b287729a1b))))) (q (q (q (q (w 0x34460ac877a9a1f 0x344e0e281c90e85 0x1b5a686c88d1a19 0x345644c8007000a) (w 0x198a68bc10f0639 0x8c0da466384f2 0x176a68dc1b71a33 0x173c2d24d1d88fa)) (q (w 0x348667083289a3f 0xd541ab805304c9 0x349608d81fc9a47 0x349e16880871399) (w 0xbca5e9c48d17a5 0x196e132865b0de2 0xac40298289085e 0x1c6c1ab83550c02))) (q (q (w 0x1bfc38387270c36 0x219a37fc3790bc2 0xcf2694c5c70b82 0x249c2824d2b8146) (w 0x34b628b819a924f 0x69a114c229058d 0x34c60b28d2f810e 0x3034496844707b9)) (q (w 0x167c68e43dd83c6 0x29c16284630a9a 0x1cfc4e8854d88fa 0xb2c41c855d05aa) (w 0xde466388228b3f 0x24b641c887b06e2 0x1b4434b84710a81 0x180419f8723040e)))) (q (q (q (w 0x78427784eb0e3a 0x17fc4a286169a3b 0x14a434b8b0b040e 0x78416985e71a3a) (w 0x21344e8854d0e7e 0x20e443d87cb10e2 0x13ac43b82cb125a 0x167c43c886f09de)) (q (w 0x21dc2e287f10aba 0x34ce29386969a3b 0x11cc4c2820713f2 0x1fe4386833f08e2) (w 0xb4c2f385f312d2 0x157c2a6873f03c2 0x1f2c438884d13a2 0x21ec43788790aba))) (q (q (w 0x167c165892d1072 0x167e43b85c50fe2 0x167a69ac3451685 0x1054436459f9a3a) (w 0x18042d6851d0b46 0x261468ec5e70bfe 0x1cfc0f0839b0d06 0x21ec43788790a9a)) (q (w 0x151443b892d1072 0x34de2cf855d13a2 0x147457b83dd0f45 0x31f4232886d1502) (w 0x1a044e881511296 0x7842008b6f02a6 0x9d439f85a31046 0x173c2ec82610576))))))) (q (q (q (q (q (q (w 0x322469b8d1f05c2 0x21bc43b855d0a8a 0xf762cf883910f6 0x11a43f0c7e118f9) (w 0x10542a185ab0a26 0x1474344886d0da2 0x7844c9839b0a2e 0x1e0c637854d0e7e)) (q (w 0x21ec4378839171e 0x27422a6c9d1125a 0x7845bb886d082a 0x9d439f85a31046) (w 0x153468f82e10b9e 0x21dc2ae854507ba 0x167c41c887b10de 0x15361c087c487bb))) (q (q (w 0xf761ee85c50fe1 0x208c13a8d1f182d 0x24c22cfc37106f2 0x28c0db87c582d6) (w 0x1e8c39f8783181a 0x6f40e781e103b2 0x6d2540c1df0ec6 0x1e8c3c1816d16ce)) (q (w 0xdc40de81cf03b2 0x24444118397073a 0x1e0c0b6896696cf 0xf762a383dc92cf) (w 0x151e29485270d31 0x2b0a69bc41b0b55 0x14a46994ac389de 0x10ac2f786969a67)))) (q (q (q (w 0x34cc2a086030c02 0x1fc43278a811586 0xde44378871109a 0x171c68e885a8bdf) (w 0x261436888790bde 0x21dc2a286830d12 0xf740fc86a10db6 0x24c22f7c37910de)) (q (w 0x31d62ff85ad18ea 0xcdc3e2c7c51255 0x1cfc3c18c2d10f2 0x7840ec87630f46) (w 0x2dbc0de81df039e 0x208c43785ef16ce 0x34e666185fe9257 0x9d42d288790b5a))) (q (q (w 0x34ee49588770a8a 0x171c42d8d1d10f1 0x1fc443788770a8a 0x347634189851a76) (w 0x2d7469dc2371261 0x15142fa857d0aea 0x330c43c83dd10ea 0x1a1446488790686)) (q (w 0x1e0c5a585450b3e 0x21dc4958371070a 0x21c41c186130482 0x1f2c1ee81f90dba) (w 0x1cfa5aecd1d0702 0x7643b187a312ce 0x6f40ef81cf03c2 0x8dc08c832892cf))))) (q (q (q (q (w 0x202c3b189311a3b 0x184c5a583330682 0xe041c283830f06 0x2d9c196839b06e2) (w 0xd064b387cb10e2 0x21d4437892b16ba 0xf740fc86dd10ee 0x180c5618d329257)) (q (w 0x9d42d285ad0c9e 0x1514438884d0fe2 0x7e435086db10ee 0x160a327c87907ba) (w 0xcfc4b485f509de 0x193c167863b0bce 0x1a3436f87cb10e2 0x1a0c4c283dd03f2))) (q (q (w 0x1a2436886851192 0x24ac437896710f2 0x1fc22f7c5ef1046 0x17bc49683810c76) (w 0x1a3443b87cb10e2 0x24ac16583dd03f2 0x15ec6458cb68bdf 0xcb44bd82331506)) (q (w 0x1fc44378a810732 0xde416588750a8a 0x193e1ee892b0bde 0xba433782ad1219) (w 0x30b463a87c50e4a 0x7643b187a30f06 0x6f44378d35039e 0x18ec2f3873f0c2e)))) (q (q (q (w 0xde443c864f05a2 0x21dc2a287cb10e2 0x24ac1ee81f90d1a 0x8cc4bd42e98bde) (w 0x9d449682c10732 0x259c30b863b0fe2 0xba4411886f10f2 0x21d43e588710bde)) (q (w 0xf740fc868d10ee 0x1f12174c92b0596 0x17be3d18783185a 0xde4327c58d1a71) (w 0xba443c8683130a 0x1a0c4c2864e8dbf 0x2bca327c2e910f2 0x105c49887c5846a))) (q (q (w 0x147443681750a26 0x1fc466185fd0a2e 0x16fc2e0858d10b6 0xf7443a854510de) (w 0xba443c8683130a 0xe143c186df1046 0x17bc39f464f8c9e 0x1b7e66188788bdf)) (q (w 0xe641968cef12f5 0x16342ff47cb9502 0x208c1bc86df05d2 0xd5417387ca8dbf) (w 0x186c2e085970fe2 0xde443786df0e4a 0xba41ee88751046 0x322c49845978c9e)))))) (q (q (q (q (w 0x1b7e541823318d2 0x1b7c3e5c5c10fe1 0xe64165832d12f6 0x21d443789670736) (w 0x165c32782e907ba 0x2bce077849a9257 0x151436285d50dbd 0x25ec3e583dd10ea)) (q (w 0x193c4378b67065a 0x3194498464f85d2 0x21d42a28c1704e6 0x193c16587cb07ba) (w 0xba42cb892b06e2 0x89600b822485d3 0x21ea1eec5ef0ec5 0x77c1ee42e985d2))) (q (q (w 0x6f40f081cf03b2 0xce4198861287bb 0xba617488388b2f 0x2c5a2f7c27319d5) (w 0x12142ef464f82ea 0x21b432787829257 0x2c5e28b851d0a56 0x279a5aec26106b5)) (q (w 0x26c3da4c658142 0x32de05181b698eb 0x28e4675c2770589 0x34f605682c49a73) (w 0x2b0c1d54d3f84ee 0x125447386ab10b6 0x1474294852710da 0x180424280e70a2e)))) (q (q (q (w 0x213466185df0bc2 0x21ec43782e910e2 0x261436880e790f2 0x1a0434186890e4e) (w 0x350e1bc8b6f1a83 0x20e44378a8110f6 0x198e20d86629a8b 0x15e403280271261)) (q (w 0x33940734d4791ee 0x1c9c4c286d1121a 0x1a04341868912c6 0x8cc405897b16ce) (w 0x21bc5408879043a 0x351441182751072 0x351c2d440e790f6 0x39c16085d50b9e))) (q (w 0x351441182750a96 0x202e596868281cf 0x167c2d2839b0b5a 0x208c13a8cc301ce) (w 0x21ec4378a811a8a 0x73c8791072 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(2,1026919682631073927),(3,1026919682631073931),(4,79174099320848),(12,144296673199045706213600313230392679481376),(16,109412682498185),(24,12215115830),(31,1425454),(46,14564114486),(55,309517654212968340240143351840),(69,927828394320977935),(93,927837191354318991),(94,4464548965583463874585),(99,932356186829086859),(105,70730204160225930347012234),(112,58654213782778251633642296189116481565),(115,1058463571920994352),(116,1058448728715903115),(122,116560246309013),(154,212523165492200682788326650029407069528578917757329434),(155,113813010653323),(169,37781330205425513064038426),(170,936862535235526815),(200,547230554390646771201988477067),(201,995399433578709153),(248,9262120995),(251,1540281106246066198),(252,194620672491619),(253,11208310918),(254,11476746374),(255,12013617286),(256,15234842758),(259,14905419600110310195234),(260,11342528646),(261,11610964102),(262,12147835014),(269,1917155),(274,10847144907794660253719),(276,792729753027199111),(284,8523413684433464967302),(285,8486340044054076768390),(286,1035927981128999046),(287,1035927981531652230),(294,100063947694134),(296,8375664084311025746090),(305,837765196256469035),(306,10994736874783114616842),(307,10994736881380184383498),(317,8707921672960638042284),(318,1053944579064430763),(319,1053937981860438154),(320,1053944578930204810),(326,14020088509751536091179),(329,123615100291544634567647238),(331,8633918497494601515146),(334,1058470169125691562),(335,544755278406032920444406988938),(336,129206173802669),(363,247603725700719154157431570448),(372,14362107990),(377,1639370194860736556),(379,12215287987),(380,12483723443),(384,819708462857895969),(385,114859759342597481028821024),(394,96218878656654),(414,96218677125262),(416,556755126169424972701720400024905181569072),(419,2028399433919380983149711151349784),(434,6899906541816393212043),(458,1540281106246066246),(467,932332544376094766),(468,1058466873409224843),(469,14794739153262386675778),(477,70124486732194071539032209),(480,12618036867212637823055),(481,8670987639222433071242),(494,7895643359994905542689),(495,119861331779735),(505,128107534688406),(506,1544788004408262688),(509,977373487780929670),(510,126456051449903),(513,29319808829436374502596625),(514,11437508292489815449622),(515,128655074705455),(516,12175328513094859710474),(519,8412670174545636294795),(527,70730278001249820706291850),(537,1292586425544015904),(538,128452353245149422426865676),(540,1026942225639629000),(541,130307833028780),(542,62871706699349633019265160),(545,130306960687260),(571,1026937277300465809),(576,1026937277300441233),(579,936862535503962251),(580,1715924790516842528),(583,122407096840658888262115334),(584,1040455772629557383),(586,12470404365078758055954),(597,1544801199621603384),(611,1589821252104241226),(623,122408203798455938494070850),(637,792729752825897095),(640,240188176272891670371462545434),(662,2028478672963555933725056765018140),(666,1040455773166624934),(668,111838108835818465202454612),(669,14905428604010761609222),(675,123315045737123898500644930),(676,1058442130840871051),(677,1884387),(678,123617277192009961460531234),(693,29319845736440270149992480),(694,14020088512499308568635),(695,128106460790951),(705,1621353597059530792),(708,128108541313192),(713,8458680984928513353349666960007250),(714,8458074324795364698291946002014234),(715,123617129618052973334986786),(717,1044962122311000233),(729,9262121080),(732,1044948926762188973),(733,968375087236792473),(740,1044962121035997319),(759,842270998598623371),(770,1562766664964194318),(771,14351864145614343323654),(772,8486466158039661658246),(773,14499438098204019736582),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,1589839396059447356),(779,11806479223652350337056),(780,3514655),(781,3547451),(782,37782916774058281973399612),(785,3481873),(786,3547409),(790,96218408689806),(791,3514649),(792,3547417),(794,29319845722898681519357974),(795,3416349),(796,3514653),(797,117269494144196338226946082),(798,3383583),(801,1445688469694595098),(802,3547423),(803,14499591230488700059682),(804,14647165183078376472610),(805,14794739135668052885538),(806,14499591248083033849922),(807,8670960626971927077021),(808,819754099772031030),(809,3186983),(811,2150183021712667094620374800023562),(813,32947139636541134836424714),(814,3383599),(815,29319808829428677921341469),(816,972895730972352647),(817,1058472370967634059),(818,10551929453568162258958),(819,1445687919737495574),(821,3449143),(823,3547447),(824,788217906391654539),(825,2810177),(826,3416379),(830,114856623742925006692909116),(831,9262121027),(837,3547457),(838,3187043),(839,2028448957264014187361744988487686),(840,1765469334891249710),(841,113652309244507546731610189),(842,1819512530419695662),(843,14942313105852063088706),(844,15052993570294320398402),(845,932356186828841099),(846,262473514573395310948597170186),(847,2711851),(848,3252579),(849,3383631),(850,3481935),(852,3187027),(854,37783211944482009621430304),(856,12214599737),(858,29319845736440270485192726),(859,3514711),(861,2842945),(862,2842911),(864,3514715),(866,1044962122311065775),(867,86870680715294),(872,3514721),(873,122105197422654854925770786),(875,126453099315302),(876,85771169087516),(879,69823362117971331090079830),(880,1414215499172503594),(881,128652122570858),(884,3383659),(885,36574286124867380446691360),(887,127008761258150),(889,64685206127272410331078795),(890,129757607059595),(891,3579064710499651502097),(892,124829265653040831970082903),(893,37783396371375504784556064),(894,11585118278274758623261),(895,309520072581265025098842521639),(896,3416435),(897,3449203),(900,824256598411174023),(903,14631510227),(904,1026919683100868776),(907,11806208973589243494429),(908,2454431560583041301546289728946210),(910,37783211921949166198521888),(911,4464634531228745654297),(915,3383667),(920,113809185431598),(921,819750800968704143),(938,83572145831960),(954,8634058125577939419334),(970,8296213655892576140887563882840074),(986,1058460275534053515),(987,986403780672577675),(989,100064820248630),(991,102263843504186),(993,9262121024),(994,1040455772629491847),(996,113258959781966),(997,117659421990998),(998,963869287847886934),(1000,119856029548634),(1002,9262121056),(1004,1022417731398590602),(1006,1040449725315334227),(1008,581898014827530504505419604123),(1010,98967590600828),(1011,4219253764885110406635521900691482),(1012,29319845722928921511723030),(1018,117659421843502),(1019,8523377666084021330070),(1020,36574286156395326617550880),(1022,100067437764751),(1024,27808651550416138681237526),(1029,1445724207648178236),(1081,14315123807345938333762),(1113,125359158403281),(1114,113813011112078),(1115,2629919),(1116,1445673074652561430),(1117,126454038577241),(1118,11437373169657520209951),(1119,1292568831210160160),(1120,10551947470165694996502),(1121,6420237140058287759494),(1122,29319698112935438443741216),(1123,1292568830941724704),(1124,3449209),(1125,1697892797673570336),(1126,837722313356206107),(1127,1026940026482163865),(1128,26599578134303431016497166),(1129,3088737),(1130,94908794393544593559216170),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,2892063),(1134,1589788262728384526),(1135,3088695),(1136,3383611),(1137,2892091),(1138,36574286084320138245832736),(1139,1058466873409683663),(1140,100615380738099),(1141,1058460275534569670),(1142,8523422700980246069390),(1143,8412692695292820635790),(1144,129207784562893),(1145,15975290227836303171598),(1146,129758144512043),(1147,1058448728514674830),(1148,3394610784962370650134),(1149,114363101986887),(1150,101167351095319),(1151,1040450275608043655),(1152,10551947470165694996494),(1153,8633913992245169733770),(1154,990912328437907595),(1155,86871082803233),(1156,1044962120431952007),(1157,968374535870169230),(1158,11437526296992653131814),(1159,129207784661197),(1160,11806479192865622130736),(1161,102816485294234),(1162,8634058129426230091926),(1163,127008761323718),(1164,8486529211183694143622),(1165,1062978716488294539),(1166,10551974489564368805902),(1167,2629947),(1168,309514328670813196232205615135),(1169,19647258394216945615552526),(1170,1589839395187032124),(1171,27808651491857247890653210),(1172,968361891486441614),(1173,203423812059234),(1174,8670933581732514545725),(1175,932341340871843994),(1176,117657006293078),(1177,71032730812578761746538634),(1178,716150964826898478),(1179,37783396371375504717447200),(1180,4612208486567201177650),(1181,55314591967526261657600136),(1182,2892097),(1183,1445708812874547232),(1184,1896046233139855382),(1185,1292586425543950368),(1186,3121473),(1187,37783396389389903293972512),(1188,927820696397815889),(1189,3383643),(1190,1040428282691272873),(1191,2842939),(1192,2580767),(1193,707150362641645626),(1194,4612231004015917752349),(1195,29319845686888028321480733),(1196,9262121084),(1197,6862904954082770862138),(1198,262474119589653374185372729350),(1199,1040449725382910154),(1200,716150964826669134),(1201,3383607),(1202,36574286156372784414244886),(1203,7896048690010092216353),(1204,36574286084320138514333728),(1205,2629943),(1206,2810167),(1207,3449175),(1208,2810143),(1209,26599578080260235488083990),(1210,3383639),(1211,125358554357967),(1212,2547999),(1213,117659958689849),(1214,1040432131183337622),(1215,1396148323769171990),(1216,117659958714422),(1217,2892119),(1218,3416445),(1219,932333094467485835),(1220,932347937941610635),(1221,932341891634380959),(1222,990912328437547147),(1223,788217906391629963),(1224,103366643826827),(1225,29319845722916825407553568),(1226,87420771614784),(1227,100615381401734),(1228,788217356300238987),(1229,842269348257251467),(1230,1860036679789371414),(1231,932341340804694166),(1232,18136064262251954405949466),(1233,18136064257745605194104854),(1234,1414163272303042586),(1235,3416411),(1236,2842967),(1237,3394610785512998879258),(1238,1558296054712688666),(1239,127006881996969),(1240,62871780463815627174445190),(1241,1589820702147141654),(1242,1044962120432017583),(1243,1040432130981970062),(1244,29319845722916825340444701),(1245,126457662914590),(1246,1035947767908458579),(1247,128656686170142),(1248,85766269542459),(1249,8486340029205837258813),(1250,118211393175753),(1251,1053928081825734717),(1252,13824950319),(1253,13825851456),(1254,19647110820264355939139598),(1255,101167352037427),(1256,126458200178774),(1257,981870487116439579),(1258,842269899086880907),(1259,932347939015483531),(1260,10551947455322220896270),(1261,117657945710681),(1262,15704260655),(1263,15704899680),(1264,14631010397),(1265,37783396384898949862441016),(1266,1666400589724794962),(1267,1040445877024571527),(1268,11806208971939372072977),(1269,3039547),(1270,70730204160228680669446282),(1271,6494024117452704669832),(1272,3039553),(1273,716158662750707862),(1274,968361341596418201),(1275,8634062630277010899082),(1276,1711436585998450748),(1277,37783211921949165929889821),(1278,227808473500905415388657041430),(1279,3039543),(1280,65289669010057027776749704),(1281,5829873742162616893457),(1282,102816753819802),(1283,37783396497499936803749944),(1284,19647258443769736931311642),(1285,720663361889640587),(1286,1693481561117065272),(1287,1693419986251063352),(1288,13872496542762679066649),(1289,10604159006),(1290,128649974456375),(1291,936862532081139847),(1292,1666400589724663858),(1293,571996609764109550677930729494),(1294,7933036814230610911367),(1295,121510196510876),(1296,1396148323836420118),(1297,83567246254135),(1298,19647258443765338347929626),(1299,932353985255563403),(1300,86441553801713007995387935),(1301,1062978719844098255),(1302,3121467),(1303,1040450275608019079),(1304,932333094467453063),(1305,1058459725174259851),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,11806461178466844147744),(1310,96216797241383),(1311,968388282986668167),(1312,711635265403674654),(1313,1666385743700254775),(1314,103915594293390),(1315,96218677321870),(1316,113812943519879),(1317,113257818792014),(1318,113810124955694),(1319,1058466323049865370),(1320,1040455769877454919),(1321,35188197744665),(1322,932336942758183047),(1323,8486470663288824971407),(1324,8486470663288824971398),(1325,8080624275417260540046),(1326,8486326530506415587462),(1327,1040449725315760270),(1328,114363102093451),(1329,702630265642000443),(1330,792729752423358603),(1331,118211594215559),(1332,8412710711340798935190),(1333,8412710711340798976150),(1334,936862535503962271),(1335,16926990841650492131713038),(1336,932356184748441735),(1337,69823878784448976383066262),(1338,262466865186225991416331452422),(1339,981902930159517831),(1340,100059853578291),(1341,13872514559909296537625),(1342,1666456665086435410),(1343,932356186829086879),(1344,7895994646814563770401),(1345,1040432681274695830),(1346,932333094467453067),(1347,8412683683694915035271),(1348,1058466322915647686),(1349,1067468022397354126),(1350,10551929440923711389721),(1351,15235342503),(1352,27808651491856696322809878),(1353,309504657042854804172140847118),(1354,16926990841650492131688462),(1355,1589820702147141702),(1356,986391685037965471),(1357,71032767710572707816292511),(1358,29319698144468883111936022),(1359,1292586425275514912),(1360,29319698112917294823981070),(1361,61479147827040502342054075154961858594),(1362,10551803340134145040406),(1363,564565645462391544464620978314),(1364,1040449725517127830),(1365,12765709902292852490266),(1366,29319845736440270149648410),(1367,4280086028447740739658),(1368,96718677547955175890878481),(1369,716156463458951310),(1370,932347937874485393),(1371,986376289995956366),(1372,1292563883072307222),(1373,29319698112917294823981078),(1374,26599578080272879938953242),(1375,1058466323519676623),(1376,127008761110697),(1377,12987052816778052313120),(1378,203421664428114),(1379,12987052816778589241376),(1380,896312544523829383),(1381,1589839395724034140),(1382,15975443353523779272733),(1383,37782510927659966457446429),(1384,118761685926023),(1385,113813011087441),(1386,113813010128967),(1387,114363102478471),(1388,932356186828890247),(1389,968389382498762887),(1390,37783396384886302861164573),(1391,37783396411922746716946464),(1392,29319845686869884500393998),(1393,1040445326933483655),(1394,10551929453568162258970),(1395,824256049930616982),(1396,842273197890289818),(1397,896316943107408007),(1398,1044962122311065769),(1399,8560329705974331457736),(1400,12618009843415447429145),(1401,963886329271361685),(1402,37783211994024354570240032),(1403,12765561280205473407007),(1404,824246703410585742),(1405,932333094467453073),(1406,4462635249165255837419295248351370),(1407,8707921672962785788108),(1408,8670992145571644792974),(1409,1040450275608510671),(1410,1418702609883824188),(1411,36574286084320138514137113),(1412,96768768688283),(1413,269902968788159846498022473772),(1414,269902968788159846498022473789),(1415,259998239548003133278107533346),(1416,1666395640714379335),(1417,37783396411922746716913696),(1418,12765561280206010277917),(1419,581896503633272400235494875222),(1420,720663361621205127),(1421,68916852369334729495330955),(1422,102816552403098),(1423,11208417418),(1424,8486322025257252274310),(1425,4381495706021261461097490666356870),(1426,10551929440373620023313),(1427,932345738918355079),(1428,269902967976462551764787347462),(1429,71032878224384719387189382),(1431,120960977551387),(1432,10552235715936553009183),(1433,3039579),(1434,29319845686869884500394006),(1435,1044962121573015718),(1436,113652309244507546731610184),(1437,113813011112134),(1438,914334090999840907),(1439,203424885522482),(1440,972895730904776839),(1441,11806353092076122865689),(1442,972895730300936330),(1443,846779545692643467),(1444,981903480452710598),(1445,1058449279075721355),(1446,1783485382936592428),(1447,127008761372873),(1448,126456051654710),(1449,127558852821063),(1450,203424885801042),(1451,1026942225773822109),(1452,1040450275608092807),(1453,37782916796570231252451357),(1454,1414224295198343194),(1455,102266863665302),(1456,1040433780786118791),(1457,1040433780786192519),(1458,1540278906014392339),(1459,792346307286115673470891655216),(1460,1040450275608289415),(1461,990912328907784394),(1462,11806479192865622130720),(1463,11806479192865622065184),(1464,846779546498138282),(1465,65288783422205408773849233),(1466,129758144544970),(1467,309514329630174497402702397472),(1468,8412701700842472407194),(1469,120410079993883),(1470,53199119357155448965939336),(1471,1044962122311327951),(1472,103915862720668),(1473,103915862761628),(1474,8412701696994047139994),(1475,981903480452669641),(1476,56524034363538295227605134),(1477,1058470171206344843),(1478,8412683685340961161351),(1479,4612122915974116933661),(1480,981902927475163271),(1481,968361341193633888),(1482,1058456974851915918),(1483,8412701699742960402574),(1484,128656686366774),(1485,120406858768467),(1486,113261911916591),(1487,299610809205174961963494801433),(1488,8633913992245169840270),(1489,819690870134980633),(1490,170158797800459349313404441221222451396640),(1491,6715330998190666883126),(1492,1058448728716075162),(1493,11476885638),(1494,8412683685342639022215),(1495,842273197621723275),(1496,96216798019718),(1497,94907170881870340119027738),(1498,113812742217870),(1499,7933036814229268979851),(1500,1396148323836420134),(1501,968361891486351495),(1502,11806208973588706598929),(1503,968391031765778567),(1504,7711671320714378879023),(1505,986375739971518560),(1506,1040445877024710791),(1507,986376289995833483),(1508,69823804979453883109982342),(1509,1058470171944542378),(1510,119861197455510),(1511,129206643671210),(1512,66499000662499789755531306),(1513,13651113082135461191735),(1514,1062978720112394410),(1515,125908511481958),(1516,124808462950539),(1517,1044962121573064870),(1518,19647258430258388293517350),(1519,8486340044054076768399),(1520,127008760782983),(1521,1666430276807368786),(1522,1666447872617324665),(1523,824246153117778006),(1524,120410886193306),(1525,8080637785668265918603),(1526,8412701699739739078795),(1527,963870386017198219),(1528,828762947891486858),(1529,119854888558682),(1530,851282596503937190),(1531,720663362090942603),(1532,6899906536318566621334),(1533,56524034363536096271450254),(1534,12617969311018801094687),(1535,10604380193),(1536,7600896314770914394139),(1537,12987070831177165439005),(1538,129207784284330),(1539,26296202859679909463449614),(1540,986391134678106271),(1541,788217906391597191),(1542,788217906391621767),(1543,36573585126074031523758106),(1544,6936818044912748806298),(1545,102816082649222),(1546,846779545692659851),(1547,846779546095444138),(1548,810742502202261534),(1549,6899893027719043416128),(1550,98967590600768),(1551,96217938911296),(1552,1670904189352116284),(1553,99517547667599),(1554,96218878623903),(1555,842260551895662656),(1556,8523413693231168536710),(1557,102816753819818),(1558,87421443252359),(1559,121510666354899),(1560,788217356300238983),(1561,842269349196808334),(1562,119857237205085),(1563,716157561896435770),(1564,837770147750133895),(1565,69521278376647247097151622),(1566,702645111263797276),(1567,981868288160776281),(1568,837755298839748666),(1569,13872514559909967618073),(1570,96217938911248),(1571,968370137823658119),(1572,968374535870038150),(1573,968374537145409671),(1574,37782510941183411468107802),(1575,968374535870095503),(1576,544750442739634438176733528204),(1577,986391685037899935),(1578,981902926334255239),(1579,648584323549241423),(1580,79172958330896),(1581,842266599142539398),(1582,752189109372567687),(1583,1058470170803527855),(1584,1040457423172321486),(1585,1040428282691043463),(1586,1040445877024596103),(1587,788216805940387870),(1588,96768768532615),(1589,810745251451093022),(1590,824250551633797150),(1591,129207784300717),(1592,990912328102027403),(1593,1058466873409249419),(1594,1058460275534078091),(1595,96768768688143),(1596,990912328639144093),(1597,8043492053604476100638),(1598,1058466322915647630),(1599,10201276503),(1600,716156463526002742),(1601,5829855740962542395422),(1602,986380138286637190),(1603,1558295504688332826),(1604,14362542169),(1605,96768768655499),(1606,837770698043064486),(1607,128104850071694),(1608,932341340536160395),(1609,4746653365566915461945481910894726),(1610,846779546028163206),(1611,129204361732238),(1612,981886983818403975),(1613,8670996655768945770638),(1614,124806315221163),(1615,851281496925184150),(1616,69521130766643865874161798),(1617,702614872478982169),(1618,96768768565387),(1619,936862535235526801),(1620,824246703410593945),(1621,8523233532751855911081),(1622,113812943659143),(1623,100617059360906),(1624,828762948495466634),(1625,6752296548333794738314),(1626,932341340737495070),(1627,788217906391629969),(1628,936862533691826311),(1629,14020088512499308519453),(1630,98967590600824),(1631,8671005660219421343883),(1632,12483715241),(1633,117655865303126),(1634,1058470171273412785),(1635,1058449279075877039),(1636,62266173752288553118916752),(1637,1058442681200779430),(1638,1666395640378908759),(1639,1876085),(1640,98967590600821),(1641,124806650757288),(1642,8412557571359201657000),(1643,65893947393870761792094364),(1644,1022417732472488078),(1645,68915671624569631903293594),(1646,788223404419457159),(1647,896317493198766215),(1648,68915671629080378624761991),(1649,711653963410300958),(1651,846779546699481258),(1652,101167351849095),(1653,1058442681200525451),(1654,7932924197298468274200),(1655,1040432681274720431),(1656,114363102224523),(1657,69823878640316744065187990),(1658,8523364137141049614495),(1659,1445724207983591484),(1660,7932816107608877383704),(1661,6752224486891466080280),(1662,1053941280395296874),(1663,8412526040113959207050),(1664,927840490828922958),(1665,15705358383),(1666,981870484633411611),(1667,3039519),(1668,157787704016946),(1669,96768767647783),(1670,98967590600800),(1671,711654509138894875),(1672,6862891406993494630427),(1673,79167052046361),(1674,1035926881885814886),(1675,11437373169657520111647),(1676,720663361889624199),(1677,87971601793159),(1678,1040432681274515591),(1679,129207784317098),(1680,68915671629080378624622727),(1681,777516413555760094553181634604),(1682,968367938397724810),(1683,19647110815760756311769105),(1684,15705161775),(1685,96218677239953),(1686,6936696433977169379421),(1687,10551749296938616569873),(1688,86441553675605619815735313),(1689,122408351372412926619615298),(1690,11806461196059701379097),(1691,1058470171944239243),(1692,1058470169058599051),(1693,8523359632990592385110),(1694,932341891634380939),(1695,1058459723698135179),(1696,11843868158887480229920),(1697,581896500607551475596864651296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e22cfc5c510e9 0x2f72596c87b1a86 0xf7419b82ef0dfe 0x21bc1748379165a) (w 0x21e4661858b1072 0x167c3f843dd90f6 0x11a456b46ff81ce 0x1a2436889310a82)) (q (w 0x20e44b3887b16ce 0x34ec1924b2d90de 0x9e4596832d12f6 0x21ec4378b170b42) (w 0x1bc421582f2965b 0x1c6c1a085410bfa 0x1c14393868b0da2 0x259c2c5887b0e0e))) (q (q (w 0xd9a1a0c86f1072 0xd042f082e7165a 0x2c5c4a383710706 0x21ec43c8cc305d2) (w 0x20e41ee882312ce 0x279a1a0c6ff10de 0x24c45f083d3122e 0xdc41c287831696)) (q (w 0x216c58b8341128e 0x208c4b386ff0b8e 0x21bc07387f107ba 0x39e43c883910f6) (w 0x54a1a0c0b31205 0x12142c8851102a2 0x14742ef85ff10da 0x251c39389850a2e)))) (q (q (q (w 0x2dbc66186810d06 0xde42e087f11502 0x20e443782e91046 0x21ec073887710f2) (w 0x39c2de887687bb 0x2b4648836e8de3 0x1784173893104e6 0x21e466183dd05d2)) (q (w 0x86c37888750f8a 0x5c40ff46ff81ce 0x8cc3c18c95064a 0xcb44bd8371070a) (w 0x1c1c3458b670736 0x259c43d87c50dfe 0x86c437883907ba 0xf76378887501ce))) (q (q (w 0x1bc6119832d139d 0x21dc1ee85bf10b5 0x39c43b87cb01ce 0xf7611882c681cf) (w 0x33a41ee46ff8166 0x20e41bc8d4087bb 0x34fc49847cb90f6 0xf7616583dd10ee)) (q (w 0xf7448bc6df13a1 0x1f2c1cc832d12f6 0xde407382cb10ee 0x20e44378a8110f6) (w 0x164446a886c8f97 0x17fc24285170a3a 0x1c9c4c285df0c02 0xba4340868311c2))))) (q (q (q (q (w 0x21ec41c837910de 0x25ea174c8791986 0xba41cc832d0dbe 0xb2c3e585bd10ea) (w 0x2a0443d837901ce 0xba6411883910de 0x24c236fc16b1415 0x11f463287cb98ea)) (q (w 0x171c43b887510b6 0xb4439f85c10b8a 0x20e407382e90fe2 0x235620a8ad685d3) (w 0x1c7419683dd12f5 0xba44b380e7162e 0x21e4661886f1072 0xb2c48b887710f6))) (q (q (w 0xe64196897b01ce 0xba44b388771a82 0x1f2a1eec83910de 0x21d442d847d1a3a) (w 0xb442e285c70e7e 0x25ec07383dd0fe2 0x34d43b18399065a 0xba44b388771a82)) (q (w 0xf7643c883910de 0x216c23e8c651261 0x2d2c2e285c710ea 0xdc443d83850f06) (w 0x1fc4168873f05d2 0x21dc16583dd125a 0x24c21eec83901ce 0x216c3f887c513ae)))) (q (q (q (w 0x16f42df85c110ea 0xba41ee858b0436 0x118a073c0e70596 0xf7604d82e9882e) (w 0x2d3239fc1610c0d 0x10342d446498c92 0x12542f247638b6a 0x16d420885a8892b)) (q (w 0x21be53886088f97 0x243248bc081058d 0x42c303492d843a 0x259e13082c2928f) (w 0x36c00983e50d1d 0x18042168049095e 0x69c0d2853f0a82 0x1b4438d818f031a))) (q (q (w 0x19ec47086390c32 0xdfc0ab852b06ae 0x12604089668027 0x183206dc51f1629) (w 0x16f443a418d8ca6 0x194e63b8900885b 0x26924b3c1511349 0x26924bdc68111c2)) (q (w 0x87c18c49cf8cea 0x57439f421f8672 0x251e08289468e7f 0x81c0fc85eb0bc1) (w 0x2343074a718db6 0x19c5cb4a818122 0x120258ac5ab1472 0x1e406a448188fe)))))) (q (q (q (q (q (w 0x322c63481fe962f 0x2cb61198a83064a 0x238446088fd06ad 0x5941cd86810c7a) (w 0x2bb612e8aec91fb 0x32325a6c0ed0331 0xc341924b67844e 0x3dc1944bdd8612)) (q (w 0x14742198d3098ef 0x33962f387909987 0x221a698c3370ef1 0x17da69dc8b10a3a) (w 0x17ee38583990bf6 0x1b8a51dc2d11475 0x2d1a69fc6d70b7a 0x5c466d4b4784e6))) (q (q (w 0x431981689a83 0x1a5c215860282d3 0xb1a6a1c32f0da6 0x179c38e4d458166) (w 0x3526163803e9a8f 0xb2c040821d0556 0x318e0598c628557 0x2b926a5c2d50739)) (q (w 0x291a55cc10f1572 0x14743004d4d815a 0x354604389229a9f 0x33726a9c3850f01) (w 0x87447b4cdd84ea 0x355e17a83909aab 0x35426acc0b30591 0x171c42f4d5185a2)))) (q (q (q (w 0x2f565ea8d029ab7 0x35762e385c510c9 0x218c57785c31131 0x357e2ab83b10ab2) (w 0x217231ac1590c69 0x14fc2a1851d08de 0x358e28e86b49ac3 0x1d626b2c2d90589)) (q (w 0x1d725d1ca231746 0xb1a529ca2314a6 0x35a616e8d67844e 0x6267fc00719fd) (w 0x1e3442a87db0a3e 0x18d628f86349ad7 0x16a26b6c9710cc9 0x7ec1924d6f8836))) (q (q (w 0x1fbc1e087fa9ae3 0x14743a043c18fe6 0x147441d47ef8e9e 0x31ee63d87b28ff7) (w 0xe6a6b9c0610301 0x19d434083590552 0x1e026bac63f0c7a 0x54a6bbc85d02b6)) (q (w 0x35d448082af0566 0x17ca6bcc37902ca 0x16ea6bdc5550aa2 0x43c4064d7d85ce) (w 0x924306486d90da 0x10ac58642498c0e 0x345a586c5fd0c02 0xb8c58b4d7f92d6))))) (q (q (q (q (w 0x35fe6bf839c962f 0xab44a04d81839e 0xc0c049418c82 0x22142718d6a9b07) (w 0x11a406c4d6b915a 0x361e0be87c89b0b 0x61a6c4c54d0a8d 0x11f458b4d8b8006)) (q (w 0x14bc07781969b1b 0x364607681469b1f 0x22b26b8c1ff1ae1 0xd2c5b9426384c6) (w 0x364e1ea857896e7 0x1e413885b70545 0x431981668547 0x7640f0872a8003))) (q (q (w 0xcdc27185f882cf 0x34c6698878e8c67 0x3656404833710d1 0x365e32883371979) (w 0x17926ccc1d90f01 0x15146cdc2ef091a 0x238438d89f89b3b 0x22bc28e88849b3f)) (q (w 0x268617789a09b43 0x1a7453a83bf16c9 0x140c28385190a36 0x70c3be4a75891a) (w 0x2d4e5a9839496cb 0x33fa6d1c1710f85 0x250c4ec4295852a 0x73439549d98a3e)))) (q (q (q (w 0x280c3964da58386 0x70c5524a039b4a 0x369e2bc854a9b4b 0x21da0dfc1bf0f0d) (w 0x7346614d6b9ad6 0x73c0e4875c9987 0x73c0ef87529b53 0x1c00287d09b57)) (q (w 0x1d8427888689b5b 0x36b64408dac9b5f 0x1ca26d8c4f11061 0x36bc237874d09e2) (w 0x22c26d9c53f0a82 0x1d6a6dac77109e2 0x14ac3c74db19b62 0x1e04295886a9b6f))) (q (q (w 0x14fc28e89489b73 0x14746da4dbb8a86 0x139443d4dbd9b66 0x36dc4584dbf8ee2) (w 0x36f66de8dba9b6f 0x1d4a6b5c5c11ad5 0x1ca26e0c1cd03ba 0x37066e0872d0392)) (q (w 0x217428e84331181 0x25c446044339042 0x28e465f4dc383ee 0x1f5c4298ba49b8b) (w 0x35825d2c8831156 0x36f43f78889187e 0x36bc2194d619b66 0x594444443390d6))))))) (q (q (q (q (q (q (w 0x20446e4db39066 0x1d040b2873691bb 0x36f60d481a5010e 0x143a6e3c1250401) (w 0x17044564dc982e6 0x1a6e20c869a9b97 0x135a655c2111955 0x9e42d54dcd879e)) (q (w 0x1c00281fa9b9f 0x310662088249ba3 0xd1a6e9c1591049 0xdfc56f4dd58496) (w 0x12d407a4dd78a56 0x4742dd84d30296 0x37662e2876a81eb 0x1e126edc4150785))) (q (q (w 0x15d26eecaa51182 0x16aa6efc22f04b6 0x10646b84de183fa 0x261e0b589869bc7) (w 0x2fc26f2c097178d 0x2c625f8cd71046e 0x48c0dc4de7823e 0x1b246b04de9989e)) (q (w 0x37b60b581b49bd7 0x6ea6b5c5c71ad5 0x2d465a4def8156 0x338e0d88ce2996b) (w 0x33ea67cc11719f1 0x79436f4cfb822a 0xa8e17182a28dbf 0x2c2a171c30d193d)))) (q (q (q (w 0x154c324430d8aa6 0x2c2e0e58d508c93 0x3242009c1c30025 0xe341514c91815a) (w 0x18d60e186348547 0x2762567c1d9159d 0xecc20f49d98386 0x107e4fb849b0966)) (q (w 0x327e3a0851f0e55 0x35aa14cc29919fd 0x186c1ab4d518b8a 0x1c042c94d6b8d86) (w 0x1b7c3ea4593934e 0x208c27188269be3 0x25564aa87869047 0x37ce45785bd1155))) (q (q (w 0x21da636cc6d0f5d 0x170c42f442d885a 0x170c4354df5911e 0x2242e187489bef) (w 0x1d0c0df87a69bf3 0x2b465f41bf9406 0x2254271887a9407 0x37ee28e853e90f7)) (q (w 0x37f641785bd1059 0x37fe3c585bd0f19 0x380644185bd1109 0x220a701c0870e95) (w 0x30f43c34e058a3a 0x8461088b669c0f 0xdfc5b3c15706ad 0x32ee2928cba9c13))))) (q (q (q (q (w 0x22aa705c5bf10c9 0x138c6864df79bee 0x28da686c7cd197a 0x145c4734e0d8102) (w 0x208c4184e0f890a 0x384628f88869047 0x33fa709c21d1205 0x1ac1624e1584d2)) (q (w 0x38661138c8a9c2f 0x1e72675c09919d5 0x1ce270dcda91b56 0x7846224e1d83ba) (w 0x77c3aa4c45983e 0x20740ef875a9c3f 0x45462281b89c43 0x4744cb4e23837a))) (q (q (w 0x2ace0518ab29c4b 0x353a713c4c301cd 0x2e12244c51d0912 0x2a45c44e2982e6) (w 0x38ae04b81ba9713 0x1e740e18da30ef9 0x7f41b54da3984e 0x38be08e80e69c5b)) (q (w 0x1dca718c11d1261 0x1b1a719c17702e2 0x5b436c4e35822a 0x121428b87e89c6f) (w 0x1d723f4c5150a26 0x32a45058e1d9c3a 0x38d40da4e39837a 0x39a71dc7550d8e)))) (q (q (q (w 0x38f626d84e309a6 0x1df408a81d30eb9 0x1840de816b0372 0x2d965b2879c9c7f) (w 0x1d524cbcbe7132d 0x4543a84be79c62 0x38d43aa4e4182d6 0x140c252869c9c87)) (q (w 0x230461f44a58a0a 0x3dc08e87531b62 0x391e13b8d369c8b 0xd32712ce250ea9) (w 0x35c4104820d0262 0x73c3b94e499c4a 0x1e825b2cb6503b2 0x1eb2725c837039e))) (q (q (w 0x38ea726c843039e 0xfec0a34e3b83be 0x73c36343fb8296 0x1f0a728cda31c9f) (w 0x388c70f4e4f9c9e 0x186c5d94e1f8f86 0x150c2008ad49767 0x25bc3648507097a)) (q (w 0x18fc320863d134e 0x2a44854e239202 0x39560bb85b29ca7 0x389a72bc5bd1089) (w 0x1b2423289750772 0x32240f7853f08fa 0x6dc0dd80f7022a 0x260c1e04e278156)))))) (q (q (q (q (q (w 0x35443fa87f10a7e 0x4540f743c19c4e 0x9cc4cd898f1a56 0x1fc461a83c08fe3) (w 0xdac6028b808783 0x152c1e0827906de 0x1fc60f18ca88783 0x266a3facd03007d)) (q (w 0x2e263fa82731712 0x3dc364899d01cd 0x28e46e281bb1ac2 0x322436f854b1712) (w 0x36b24cec3c10fe2 0x2754523836505b6 0x1fca5c4c2730152 0x26744418b890b8a))) (q (q (w 0x32d465f43c18782 0x17142de87970f5e 0x1eb42e187a10f5a 0x30ec52b43c18782) (w 0x267648581230156 0x1e5e3d685c50f2d 0x34e252bc5bd0f5d 0x295c5c4c5a50b9e)) (q (w 0x152c3d6879704e6 0x355a1e0c3c1133a 0x9e41b7836b180a 0x34e672b8842933b) (w 0x147c0ac8c0f0859 0x303e2a5899d1bfe 0x31c43385bd10c9 0x13fc1dc8401089e)))) (q (q (q (w 0x1b244ba894b072a 0x37ca6a8c48d0a7e 0x138c6a8cd510a3a 0x389e3fa8d57885a) (w 0x291c72bcd5d007d 0x30141b2855b000e 0x9e42d28a391b8a 0x152c1e08c0f1c4e)) (q (w 0x37142e1885c981f 0x152c60788831c02 0xb6c23a807e981f 0x1004231806d067a) (w 0x296428280ad13ae 0x1b2407b84851296 0x9cc29f8635155a 0x22ba036c1590a3e))) (q (q (w 0x219c4eb82cb15ba 0x52203fc5bd0b86 0xcf402084b503d6 0x2b46a68b87093a) (w 0x16fc08e886509a6 0x34e403f88a71176 0x9cc6ff806d09b6 0xf040d0899d0fea)) (q (w 0xcf2036c54b181e 0xb6c003407f8132 0x227443389d71a9a 0xf0613985bd0b86) (w 0x275c6a682db1a29 0xf0445385bf10ca 0x1b43fa827306ca 0x347c1628e5680db))))) (q (q (q (q (w 0x9e451c85ab0832 0x220a036c54b00da 0xf0603683658b8a 0x170c2d5841910b9) (w 0xf043f982731c02 0x1b603688830a96 0x170443a84e31749 0xfc72485c50b8e)) (q (w 0x9d462d43c180da 0x177c2b388a68fe7 0x25d43938593072a 0x123429f86c90d96) (w 0x10b46f9851d0bce 0x164e271842c8acf 0x1b43f985678ace 0x1474589499d8782))) (q (q (w 0x2672589cdf313af 0x38024cec06d1c92 0x267403683c10fe6 0xf060918e4480db) (w 0x17142e38dc510c9 0x29624cec03f0a96 0x35e43d64a599876 0xfc11d88ab0246)) (q (w 0x26742e28843105a 0x8ee036803f0fea 0x2c4a4cec3431a95 0x2e1e3b68b13868a) (w 0x2e1c2de8b130ed5 0x37ca589cd39023a 0x33c416282cb16ee 0x36842b64b87815a)))) (q (q (q (w 0x150c3658985115e 0x15b62de8b8708d2 0xde428e85e70b29 0x11a42a186cb1be6) (w 0x5942b688a7170e 0x2c4c52c8b5f18da 0x37f411d8d571ca6 0x1a2b6cd3900da)) (q (w 0x10416d814d0692 0x2c8a020c07f058a 0x33c467f847d0692 0x12d4113804104d6) (w 0x245471e8b5f093a 0x219c08e8041815a 0x16f42e1889d0eda 0x21922cac4f109b6))) (q (q (w 0x22ec2df811d0082 0x136c2ca8899114e 0x8ec0368d570ada 0x1f1c0b28a748083) (w 0x1d222b6c5c31042 0x15b44168ba50806 0x3dc4cc89bb021a 0x252c4648d7b03ee)) (q (w 0x36ec36486cd12ea 0x11c07384e31406 0x2a2c2d3456d8b16 0x9dc20c80ad08c6) (w 0x19146fc81a88b2b 0x36ec4dd86d50866 0x22ec2e18dae8867 0x296407b811d0866)))))))) (q (q (q (q (q (q (q (w 0x1fc2b68e530b2a 0x152c11d804104ee 0x16f43b6404180da 0xb7c70c423b9176) (w 0x245613b8b888adb 0x29d62f383790911 0x2562545c5c50dad 0x29d63e187bf14ea)) (q (w 0x29d2569c40115a5 0x1b4073804109c6 0x2172020c0411c92 0x1f4470085c30b2a) (w 0xd9401f854b1106 0xb7c11382c080db 0x106020806c844f 0x2faa53ac5c5007d))) (q (q (w 0x2c4e6298e2d00d6 0x1fcc591c41b17d5 0x2e263318e48970f 0x33520d7c1af1965) (w 0x15b4619836f1abe 0x2fac20b806500d6 0x2e9602087f51a7e 0x22aa607ca8b007d)) (q (w 0x2c8c6074c3b8b8a 0x2c8e0208ba5170e 0x30cc67e85bd1a29 0x2e9656f8df2970f) (w 0x1941b782f5170d 0x144c724856d04e6 0x32541b88ba50a2e 0x2e2459180410fea)))) (q (q (q (w 0x24e2591c0411646 0x144c24285170bce 0xbd45c380650a2a 0x15b4139836f05ce) (w 0xdc42168e491be6 0x138c02087f5192a 0x138c2cf49399646 0x2c8c49c803f1712)) (q (w 0x9d469b459f8082 0x152c49c859f0fe6 0x1714421459f8082 0x2b7a49cc03f0fe7) (w 0x2e5c4324b2386f2 0x168c2ad85c50b8e 0x340c545841b1472 0x2e1e020803f0a96))) (q (q (w 0x144c2d6851715e9 0x245469c4af58b46 0x1b8a48ac54b0f86 0x16f42e18867082e) (w 0x219420b8d3e9713 0x144c5c488a70b7e 0x37f41bc8ba50a2e 0x11bc39b4b899be6)) (q (w 0x20b42e1882098b7 0x1b5c2e187c899e3 0x179c57a841b082a 0x2bd648a8b890a96) (w 0x170c435859512b1 0x152c5c48af51156 0x125c4bb4af5922a 0x219c056860908c6))))) (q (q (q (q (w 0x2e262de85c3113a 0x1042cf8af5170d 0x16fc243886495eb 0x2e2444c88a71232) (w 0x1c9c5f185ba9233 0x2dbc00386810692 0xf6416582db0762 0x1940358417058a)) (q (w 0x121424b89190ada 0x8ec08e8e3d09ae 0x39247238dfd1be6 0x136c27184f101ce) (w 0x1045c3891515ea 0x1d22020c59f0a96 0xb2c5b7456d85a2 0x245670588a68b3f))) (q (q (w 0x37fa48cc97708bd 0x37cc69c8af5870a 0x37ca5c3cc35174a 0x5c45c34af595ea) (w 0x159c7004b878082 0x2e1c5c4ce490acf 0x381c56e875c970f 0x134c08e87651b6a)) (q (w 0x5c458482cb0b26 0x136c3fa804100ce 0x134a2c9cb8709e2 0x136c2c9856717ce) (w 0x159e5c384f109c6 0x38046f98add1bfd 0x5c416282cb1a72 0x127c712806100ce)))) (q (q (q (w 0x1045c384f10ace 0x354403645678fea 0x1e92036c7f501ce 0x1b5432281a50866) (w 0x3dc091811d1ac2 0x5440368c9114b2 0x19c3fa807f0ace 0x18f46f5406d8082)) (q (w 0x324452c83c1023a 0x1b427184f101ce 0x1fd4020806700fe 0x34fa036cb890ace) (w 0x14ac3be43c182fa 0x2e3c6ff44339092 0x2c241658df31a72 0x19c0b98d03007e))) (q (q (w 0xcb407a45679a7e 0x14ac03f871d03d6 0x8ec01f85e706f2 0x37cc6fe8d391bfe) (w 0x19c0bc81731a06 0x136c27180e709e2 0x1b41e085671a7e 0x28d4724406d8082)) (q (w 0x24c42468c4c81eb 0x28d40a887d112b2 0x138c49841eb8a96 0x1b451a80f503d6) (w 0x2b7a07ac0410a96 0x10546f041eb89c6 0x152c36b85c30f92 0xf0647183588477)))))) (q (q (q (q (q (w 0x3d42a58a350475 0x219a020c04100da 0x1b648a85bd0b86 0x3d642185c3106d) (w 0x182211dca570f59 0x265a2b3c06900c2 0x2e522c9c4b902f2 0x1826034806100ce)) (q (w 0x24560f081df0e51 0x6f471c81151416 0x265c71d87c2932f 0x265e0de81a1036a) (w 0x265c52bc5c51c99 0x38da5c3c041007e 0x2e266d1817703b2 0x6e40ec81df1c81))) (q (q (w 0x2e560de80611c7e 0x247218afb0f91 0x1b5c0f081df0b86 0x2e540d081bd0f86) (w 0x39425c3cb870082 0xfa5d2cb6502e2 0x295e0208b8714ae 0x1b625c3c47d18e9)) (q (w 0x11f40364be383b2 0x1dc04c8ceb01aa 0x2ffc1708b65037a 0x1044cb8a571c9e) (w 0x1df40eb8738932f 0x2e5470f416782ce 0x2f9e6528e4e972b 0xcf21edc03d07b5)))) (q (q (q (w 0xb845f3433d814e 0x1044cb8b9517fe 0x73c420404194ae 0x17143ff49978f56) (w 0x22a23ffc0411152 0x18c4854a578b86 0x22b2589cb1318a6 0x295c4344b958b7a)) (q (w 0x2f9e2e288a894af 0x2e521eec47d07b9 0x170c4344d378b2a 0x16cc69b88a89a97) (w 0x1ffc4548d4b0a96 0x23a41ab47ff8082 0x23a6344867b0732 0x34de20a8b791511))) (q (q (w 0x28dc1e183d30a95 0x2d7a1e1c003082a 0xd026a5c0250046 0x95c70a43418462) (w 0x37ba6a8c2c70592 0x2d45d84d5782f2 0x35ee139836e9abf 0x2faa6d1c06508c9)) (q (w 0x5e44c64beb82fa 0xcac08a834c931b 0x8240fd81ff1ae2 0x5f4289434d841a) (w 0x2ac3da4dbb8826 0x2d1410085349b8b 0x27c42ef4deb879e 0x27ae4f589a493e3))))) (q (q (q (q (w 0x2efa5f5c41717d5 0x48458c4df998d2 0x14e60fc85389633 0x381e0e881db0e55) (w 0x351a705c1131461 0x5e41d44d47870a 0x38561398b208753 0x48470cc0b10375)) (q (w 0x25761d2895c9c3f 0x190e4e08643072d 0x38963ad81d10ef5 0x135a529ca531009) (w 0x1caa713c0270046 0x140a71bc1cb0382 0x2243a74e3982ca 0x230435e8e389c77))) (q (q (w 0x1d9c68987a69c7f 0x392c42f4d139b82 0x22440e788449b83 0x390e0e7883a9c83) (w 0x1e92722c1e10e95 0x39043d74e439c86 0x21140ef876c9c83 0xeb41d785329c93)) (q (w 0x391672288909c97 0x24543b381db0e85 0x39460ef87d4922b 0x395e41b85bf1089) (w 0x396644285bf10b9 0xc72721ce4310f9 0x1b8a72dc3390442 0x1c6c6a74e5d8dbe)))) (q (q (q (w 0x39861e68a869cbf 0x1e9a724ce491121 0x2d9441e87870382 0x217c2df88909cc7) (w 0x399e19f860c9ccb 0x20f2734c0991c9d 0x20da70ec9151c3a 0x2e8c1ce4d999b32)) (q (w 0x354e6a9886a9cd7 0x2c2227dc23509f5 0x27d2736c17103fa 0xf544844e6f82da) (w 0xf5411a857a9ce3 0x39d60b882009ce7 0x305a73bc1710f91 0x305e1cc82cb06e2))) (q (q (w 0x39e63b981d50e59 0x217a60bcc170739 0x1a843764d999b32 0x224c0e787b08d43) (w 0x20dc4e687a08ddb 0x38de71b8e789cf7 0x22b273cca4b10d1 0x22ba73ec8690b7e)) (q (w 0x1bf273fc86b0b7e 0xd5a65dccbb145a 0x11245704d9f9b3e 0x11342a0444988a2) (w 0x252c32286c9034e 0x112622485050d86 0x2822570cc4b03f9 0x2a0c195832d05ce))))))) (q (q (q (q (q (q (w 0xdfc4d14a098466 0x337e0168cde9347 0x1312740c15b124d 0x9411e497192e2) (w 0x18fc4d385029d07 0x6944608d109d0b 0x3a1e04481a89a23 0x3a2613a8cd70b55)) (q (w 0x257a745c0870351 0x8c62a4e8d8816 0x3a3e7138dea98ab 0x150a748c077032d) (w 0x32746144e93927a 0x327616c84fb0582 0x55c5de88b7034d 0x3a5e04d84649d2b))) (q (q (w 0x15025a0c1251681 0x69a74cc46b0a36 0x5d466d4e9b82ae 0x84612b821099b7) (w 0x1a3a74ec0030251 0x1a3a251c4a301ca 0x922256c4ad01ba 0xd2c1dd400f801e)) (q (w 0x27a2124c22f0b0e 0x3740d243bb9d26 0x34206ec0f90272 0x3e609e80ef0902) (w 0xc52064c0c9033d 0x5dc07443158152 0x1dc0b5819681d3 0x19043358d168d1f)))) (q (q (q (w 0xfdc1f88a889d27 0xfde121854c87e3 0x2972544c51d09fd 0x8c447b47098e12) (w 0x3a7e0fb883a94bb 0x3a866ac80ad03fd 0x28d24f6c9ed08cd 0x4943e14cd999b2)) (q (w 0x3a9602088469d47 0x2122657ccaf0651 0x147441e4ea78bce 0x1acc4d384fe9d53) (w 0x3ab6119857a9d57 0x1f0a757c5d50ae9 0x25c40d54eb18242 0x3ad624684fe9d67))) (q (q (w 0x141a4f5c9eb17a5 0x145d846bd8d7a 0x325e64b8eb7800e 0xa0400180ad1941) (w 0x2544572427d84fa 0x3ae6164803e9943 0x3aee3ae81031009 0x3af6148828906b1)) (q (w 0x1312529cba314a5 0x1b1401f4ba3891a 0x3b06177835a9d7f 0x184a761c8f7007d) (w 0x1af44804ec585a6 0x25bc5d14ec782ca 0xba605582e89d93 0x20f441387170f0d))))) (q (q (q (q (w 0x377468888249d97 0x168c21b8afe9a23 0x377613a8c1695ff 0x2bbe57783ef0ae5) (w 0x20da766c26d19fd 0x3fc2604ecf9b2a 0x1a7c1324ed189d2 0x9b46b244098812)) (q (w 0x35960e38a8c8d3f 0x27a4769cddd007d 0x27c01a80d69dab 0xe408c893a9daf) (w 0x1ec23f80d88073 0xf5e01383d688ff 0xb0249dc095034d 0x3562741c2c51d06))) (q (q (w 0x91c5874ed9846a 0xf5e1f783d6961f 0x1192327cb570c9d 0x29423247fd8ffa) (w 0x28842f88bd29db7 0x1b0c337810f17fa 0x123435f870312de 0x137427086988be3)) (q (w 0x13944d985429dbb 0x2eee0578bba9367 0xe6416982d51ccd 0x11cc4394e678736) (w 0x2f844db4edf88e2 0x22e645c83989dc3 0x1234320896f1da1 0x249e1bc89269da3)))) (q (q (q (w 0x3aae1ca848d1d55 0x3b8e45785250f19 0x3b9641883371039 0x1e3a773c5c10dc5) (w 0x20f2774c8470382 0x2ea401f4da99b52 0x3bb621786489dd7 0x2dfc52f85d71c2d)) (q (w 0x385e0548123176e 0x2ba6074827915d1 0x19d44c2828d06a9 0x3bbe4a88e08851b) (w 0x2882778c2df1299 0x40c4b6c4c312da 0x55c4a881aa9de7 0x25ac5b64ef59c12))) (q (q (w 0x114c2614ef79442 0x2a445698b349df3 0xdcc1034a9182ca 0x2c5620a8b1495a7) (w 0x22d221ec4370879 0xcdc64048b5882a 0xb1412788f69903 0x4647184efb84ea)) (q (w 0xcd40e38a6e9c63 0x12044bb80ba9dfb 0x305613c8c148177 0x36b61a583491b59) (w 0x32277fc1bd0371 0x72c74540c9819a 0x11a41dc8a9c819b 0xd2417a83269d17)))))) (q (q (q (q (q (w 0x43c4b886649e03 0x144c50f85149e07 0xb0416d8710943f 0x36a2782c2f5044e) (w 0x1d9c3d38da9838e 0x25146a74f079c36 0x139439449458736 0x3a7e74f88389e13)) (q (w 0x1e9a785c2731e09 0x265c4464f0d98f6 0x5f40b889e0932f 0x14d45ec8a5e9e1f) (w 0x3c4613a85a497b3 0x26da789c1030985 0x48c6598a0304ee 0x358c4194cb3816a))) (q (q (w 0x3c5600185669ac7 0x159e03389b70acd 0x10de233843708c9 0x2da552ceef1549) (w 0x17746a74eef97c2 0x26141ab8f179c72 0x59431f8675134e 0x28c278cc51d1202)) (q (w 0x1ce45ff81dd19f6 0x14fa78dc1bd0006 0x47c0dd4f1d89c6 0xc8a78fc17b015e) (w 0x3c8608c822d0696 0x26c214cc55b0531 0x46471a4f239d2e 0x36a60988da89c6b)))) (q (q (q (w 0x922602c2711809 0x9ac18a424985ca 0x1a3e0f2868e862b 0x195a730c3ad1cc1) (w 0x70474a465783ea 0x2c3e2a88b0e8383 0x3c8a2b3c0610acd 0x5dc5894e958006)) (q (w 0x128e1d184a29627 0x129207cc1e901f1 0xe4c6a144a58aaa 0x39861d88e609a87) (w 0x69a2b3c0030acd 0x21c16888bf917e 0x3c9657280e69e47 0x30c2114c0b30451))) (q (q (w 0x5bc4f94c318226 0x3c9e4c5803e93e7 0x138c3754f298596 0x35ee0be8d7a9e57) (w 0x3c72520ca410f31 0xaac68b493d927a 0x245e16589169e5b 0x34b2797c33b0dd5)) (q (w 0x34b628384ff02a2 0x1eca6e9cd051ba5 0x254c3bd4e3b9c76 0x13f428b852b0a26) (w 0x36fc28e876492a7 0x12e42a1854109ca 0x388671088269b7f 0x2032302c6050a05))))) (q (q (q (q (w 0x206a798c76501fa 0x225445887711422 0x60c02d819e9e67 0xd14418405b830e) (w 0x96c4a641838eb6 0x594410419f8b36 0x2b9a2cdc7a110ba 0x1840c3494d849e)) (q (w 0x1bb6376884695cf 0x200a79aca410f61 0xcdc5b64ee59dca 0x3ce628e886a9e6f) (w 0x20ca79dc23d058d 0x3cf64e0877b070a 0x67279fc2351205 0x6627a0c05915ce))) (q (q (w 0x3ce442e405b80b6 0x3a8675082c88333 0x379a79cc2d10e81 0xde40374f4383ca) (w 0x3d16212869c80df 0x8cc0ff82771d41 0xa642d54f4799de 0x2fdc3e142998b46)) (q (w 0x3d262238bf7932a 0x1f0a714c4171c51 0xf4c5cb8f4b82f2 0x385a7a6c84108ce) (w 0x267c09087c30436 0x100475a4f4f807e 0xee45d14eb59072 0x25d44a58eb508ce)))) (q (q (q (w 0x2d428e85410d92 0x20e407b81bd007e 0x3ad627188469747 0x14bc63c8e130639) (w 0x1f0a709c1ef14a6 0x6bc4028e131862 0x29fc2608417090a 0x1b241dc866f12ea)) (q (w 0x3ad42a18a9d0daa 0x3d3c41c8ba31076 0x3dc69c897708fa 0x2d42348841133e) (w 0x6be0de858b007e 0x21240d78cb90f85 0x8d469c4ba3933e 0x5ec7a58c319206))) (q (q (w 0x21141528ba3016a 0x32e452d4ba3907a 0x212252dc0b508c6 0x32e4422883d035e) (w 0xa944cf892f149e 0x5ec05a8c309c27 0xf042a04c319c26 0xb2441e837f04c2)) (q (w 0x11a401685171092 0x30c463e8a3711ce 0x20740a880b5037a 0x384c0b7877d02f6) (w 0xac51b890286ff 0xdfc51883c18052 0x1f0c05a8e1302f6 0xac51b8ba286ff))))))))) (q (q (q (q (q (q (q (q (w 0x2e8e05a87c3133e 0xb1c48185d116e9 0x296c23383d3005a 0x3d2c0bc837f0a16) (w 0x2e8a1bfc0b502f6 0x2d4420837f17da 0x3d2c0bc83c086ff 0xdfc0db81b902f6)) (q (w 0x253c1ad437f816a 0x207424682ef0a0e 0xb2447b883904c2 0x10043e180290242) (w 0xdfc41d8a7f144e 0x32cc40281b702a2 0x16aa1e0c0b50372 0x19c2a48b210ae2))) (q (q (w 0xf0401587c300d2 0x2d40dc81b71966 0x253e08b8a528783 0x2f2410089951465) (w 0x170442285c70242 0x171442189cb079e 0x28644244a33807e 0x20741778847091a)) (q (w 0x2dd628e884894b7 0x2ffc0de8f1b1e91 0x20f439c81d70efa 0x296c1a780009747) (w 0x2014084811100aa 0x2e8c74f84ff0a06 0x1b244ba894b0e4e 0x1ce429e81d7039a)))) (q (q (q (w 0x123425c846908fa 0x211c27180191396 0x170441d87c1107a 0x20d401f85c50b8e) (w 0x156173897c8003 0x1d0a0ebc4571989 0x59c3c3883d03aa 0x150c236854682cf)) (q (w 0xa1432b41d58a7e 0x14f61ab835500a6 0x296e3a983450f61 0x4d25d1c12319d9) (w 0x368c4e2413587ca 0x14b21e2c3c512ee 0xbbc65d452d885e 0x30c62e1876097db))) (q (q (w 0xc3e0a7830f0291 0xdaa65dc5bf0f19 0x343c3bd4cc59ae6 0x33b6682882502b2) (w 0x20da682ce850349 0x20ea687c78106ee 0x33f26b9c765066a 0x13a43a94da38b7e)) (q (w 0xd143be4e138f62 0x130c22588d89d0b 0x18f4364864112de 0x150409a853e91b3) (w 0x1a04364839b0732 0xddc31f863d0c6e 0x224c0f0874c9d6b 0x3a1674287509e37))))) (q (q (q (q (w 0x1d443b381d90eb9 0x3d2e0e887869e93 0x3d3e4078ab90f4d 0xfc655f83f1076d) (w 0x35560408d551039 0x19bc48e88c1063a 0x37ec4244f518c8a 0x13c47a886d51ea7)) (q (w 0x3f46d48a53108e 0x5a27a8c75d100a 0xc745108015009a 0x19bc48e81a501ba) (w 0x17dc38a86450c62 0x20d442485e71806 0x3f46d484f10f82 0xc745108d5481bb))) (q (q (w 0x3f4322866f123a 0x355436a80dc9aab 0x294c40288471ea2 0x3a9c50840dd8eba) (w 0xfa42564d558e2a 0xc7400a808d1ea3 0x24740d2813b0272 0x355432286310cde)) (q (w 0x20fc2a1853f0852 0x36a427887c1106a 0xad418e408d81fa 0x1b54322866f123a) (w 0x3f406e803f011a 0x294c40288470eba 0x37623a88ea811b 0x2122582cb0506b1)))) (q (q (q (w 0x30345d54a6394c6 0x26525d5ccb71a56 0x242c60f803f0b8e 0x3d562e3803e9aab) (w 0x3d47abc0b3007d 0x31a7acc8430b8a 0x37ac1e78f5b8832 0x3d7e64d883a9ebb)) (q (w 0x694460808102a2 0x3d8608788410cca 0xd525e9c5e717a5 0x230a7b1c6d50c36) (w 0x119c56d84d91d62 0x12c471387c289b3 0x152a26cc46709b2 0xafc6d348c3879e))) (q (q (w 0x174c461846709b2 0x16a423e884112ee 0x1fca15fc5cd0b46 0x9dc031803f14be) (w 0xafe2e685a9057e 0x20f427e851d0001 0x2ffc0438aa08003 0x136639c883d0f3a)) (q (w 0x11a426c89951e99 0x1f0a26cc151088e 0x138c26c803f18c6 0xafc37a854b1072) (w 0x176420a8b790b46 0x11e423e8847107a 0x3a9223cc5cd1082 0x201416382310466)))))) (q (q (q (q (q (w 0x19145508ae50102 0x211c27185430daa 0x3bec7b0881c89b3 0x204163823d1a72) (w 0x191475288050cca 0x211c27185430daa 0x16c403984349187 0x1844306854710e6)) (q (w 0x20c19883bf0c0e 0x345c54e8e5b01ca 0x10040878bfd0cca 0xb41188467100a) (w 0x2c05982c7043a 0x20d441f88431186 0x191436788490f82 0x1b244ba86d50cde))) (q (q (w 0x136442384e30a86 0x1a442d7859880e7 0x15cc23385450802 0x20dc303860b0c1a) (w 0x21419883390772 0x2a7474380e50106 0x43c5fe86651a2e 0x8741198261100a)) (q (w 0x20d441f82c7058a 0x191415288490f82 0x1ba44ba86d50cde 0x157427185430d92) (w 0x26d422d83d681cb 0x3940408665100a 0x150c36a86450972 0x230a072c46909c6)))) (q (q (q (w 0x210c2e188370166 0x201411888c28663 0x19142e18665106e 0x211c27185430daa) (w 0xcc619882c71086 0x20dc4bb84a100e5 0x136407283310112 0x11a4420879d17fe)) (q (w 0x211c41e85d30bb2 0x3dc74f40738e72 0x20f427184b90376 0x100443740e586fe) (w 0x20ec07281511556 0x25d425c884906fe 0x138c2a186c91296 0xb1c41e8469108e))) (q (q (w 0x39607a80b50bb2 0x1d74198cc0d0f85 0x20f40de81dd14ca 0x6bc72b43bf8e72) (w 0x246c6528a65108a 0x20721ebc2a51092 0x20ec54d8b2d14f2 0x121424682e7065a)) (q (w 0x179c2ef85e111ae 0x150c36487271cae 0x12e4577854509c6 0x16844f6443588d2) (w 0x2d4c05a857114fe 0x2d44c5883b058e 0x1b244ba843506fe 0xf5c23484e30a86))))) (q (q (q (q (w 0x176403983bf01ca 0x211c41e85d30b9a 0x13ec07a40739092 0xefe48d8e5681cb) (w 0x17342ec80e50f86 0x1e72039c07308fa 0x17641df408d811a 0x39c43e140e58b9a)) (q (w 0x20e42e980e501ea 0x37e43e140e580e6 0x20e4072884112ee 0x34e21dfc5d900e6) (w 0x246c69e806b14be 0x176407283bf015a 0x1ce03988390b9a 0x1cc072c47d1395))) (q (q (w 0x111c7058bf6877f 0x59c0ee875d1396 0x6f41df873917fe 0x20ea0eec073107a) (w 0x170442284790002 0x6039803f1092 0x210c15f845911d9 0x21042e085c5108a)) (q (w 0x28ca1dfc073007e 0x272a1ebc3bf0246 0x10543fd443580e6 0x211436482bf0a82) (w 0x3dc0d485c10c7a 0x10d40008839077e 0x212441e8469010e 0x1ce40ee8073007e)))) (q (q (q (w 0x1e7403983d683bb 0x272c000883903ba 0x603980e500e6 0x1dc07983110335) (w 0x5bc68c8ab680e7 0x1f0c0508bb481cb 0x1714316803e81e7 0x3cc1e9802d1086)) (q (w 0x3c1a079c7c30142 0x141a0eec1bd164e 0xd0401f42bf82ca 0xefe2e088448623) (w 0x3862188c7c30622 0x5943ce83d7823e 0x1b247a9443582a2 0x20f42728c871296))) (q (q (w 0x6f40c281e30eba 0x100408f8b27133e 0x207420a883b086a 0xd2414a445b8f86) (w 0xb9c08c8f210646 0x186c592835b0eba 0x11e613088410c8a 0x1e7423c86c3190d)) (q (w 0x105441d843508b6 0xb1c40e87390802 0x1f0c1188d590166 0xd24194445b8622) (w 0x1d7408c8cc1052a 0xd6c33d8619164a 0x207439c884105ce 0x356413080b3058e))))))) (q (q (q (q (q (q (w 0x38e226cc7c30462 0x207441e8b75091a 0x13945ba89aa8b33 0x6140f1875d107a) (w 0x2c9c53f899f0772 0x61641d87c3023e 0x1e7423c86c30b31 0x207439c883b030a)) (q (w 0x2cc11882c71ab2 0xcaa0c2c45b0f86 0x28dc3ce802b09b2 0x2cc118818506fe) (w 0x3d7a0c2c3110f86 0x6144208151086a 0xc4440e87c30166 0xc4600089e6830b))) (q (q (w 0x1f0c0c28d4b1272 0x1c2c75385f4830b 0xb9c42385e50e4e 0xcac2be8545065a) (w 0x3d642e48eef19d2 0x1f0c4ca8023004a 0x1fca012c447091a 0x1f0c01f80250622)) (q (w 0x9641d883901e6 0x2b5a188c0b314b9 0xc4401284150002 0x20e407981850f86) (w 0x3ce2e0803e804b 0x9410d84911a71 0x16f43b541858f86 0x1a0431e8d650eda)))) (q (q (q (w 0x5d471b839d0476 0x3544502834902a2 0x10d616382cb065a 0x1dac4548b9f111d) (w 0x1db45cf889088b7 0x31fc22d85bd115a 0x46465c8469120e 0xb1c16582f50646)) (q (w 0xc4410d84910166 0xb7c75b445b8462 0xb1c6ac826908b6 0x3c7c21a82310166) (w 0x86c24880b30462 0x16f444e44358622 0xc4410d84911132 0x116c21a80e688b7))) (q (q (w 0xf5e0bd83d6886b 0xfc10d84911a05 0x172222dc185086a 0x11e620a8ad70ba6) (w 0x1e2c79183851155 0x54401f85c50e92 0x10545f481751c6e 0x16662e287ac89b3)) (q (w 0xfc22d847909b2 0x10d61eb8185086a 0xb40158bf90b55 0x11e451b8be90a96) (w 0x52222dc0a1082a 0x16f444744798962 0x1fd2305c89109b3 0x284232802d0c5a))))) (q (q (q (q (w 0x11f422d821b0922 0xe143c54435886a 0xc21a445b9156 0x3b5462c85f4886b) (w 0x1c1c393868b0e16 0x17842468bf28d9f 0x1b3e36786e98bca 0x12344f486bb09fd)) (q (w 0x221c3a688931a76 0xcb417389070d9e 0x8c67484010656 0x174c4f38bc515ae) (w 0x86c188803f01ce 0x1724248857d0a8a 0x10d40018185046e 0x1dd46028cd48d77))) (q (q (w 0xf2405980230e12 0x16242e983ad1492 0x10d412e85590a96 0x333443846cf8d76) (w 0x1c262aa854f10fe 0x11923bac4e30979 0x1b3c6748cdf0ba6 0xc9412f8cd48ba7)) (q (w 0x766908ce1003a 0x301400e85c51131 0x1084188803f0bb2 0x337c21b846508ce) (w 0x152c21a800319d2 0x3caa00ec5d30d76 0x228466781e10a3a 0x1d1c440888d114a)))) (q (q (q (w 0x174e2f38f2a84bf 0x35444f682f515d5 0xc05982310622 0x17142e988a88623) (w 0x2c9c5ff45d38a3a 0x171444746cf837a 0x30ec2e983648fe7 0xc4401f86cf0fe6)) (q (w 0x39c00e832d04be 0x1aec21a8003030a 0x22a4563888e803b 0x97466a425f90ea) (w 0xc462ac83290656 0x1ec22e9c47d0039 0xe5235dc76f038e 0x29ec61d47f391f6))) (q (q (w 0xd143f989750e16 0x284644836501ce 0x6146ec8435003a 0xfc2e98be70006) (w 0x15ac28e88aa8fe7 0x223c4de84e31c9a 0x2b5c2008be70b8a 0x10d400e8c2d08fa)) (q (w 0xfc073843506ca 0x174c4f343658fe6 0xd9600e80a106ca 0x2841b282310c59) (w 0x22dc460401d803a 0x21c3a7436596da 0x174e0118a16886b 0x28723f9c68b1561)))))) (q (q (q (q (q (w 0xf445438477087a 0x379c4cb80350142 0x10f608c8bbf037a 0x3223fdc3491b21) (w 0x11dc0778149096e 0x2df403c829b01a2 0x3bc1e484f88193 0x8b401c8b73005e)) (q (w 0x265c3fd80c9000a 0xd421e8b271cc6 0x4640de86cf0142 0x32625a84788073) (w 0x772116c0030681 0x276c58340398072 0xd0610085aa83bb 0xf2600180ad1c29))) (q (q (w 0x398c0ef8c2d1e91 0x11e60bd849e887b 0x30d221ec43d02cd 0x24a225bc5170a26) (w 0x77c0b38f49012e 0x2be227cc1bd1cc6 0x77c0b38751012e 0x1b3e3c381bd1cc6)) (q (w 0x322a437c5bf0f01 0x1e0411984870bb2 0x1042e085bf0eee 0x121e001878f0f0e) (w 0x26442f78bdd0721 0x1caa2f7c2331e16 0x171c5858781026e 0x7743a841378efa)))) (q (q (q (w 0x4dc3b98123022a 0xdc41c882e301ee 0xfc3c78ce50efa 0x1c6c78785fc85c7) (w 0x16a4393836b0b5a 0x151410d85e104f2 0x26441738cd51582 0x17bc672879105c6)) (q (w 0xc3c787870082 0x16dc2d442e38f12 0x16dc243878c8b6f 0x24ea171c2e304de) (w 0xf7447487810c32 0x3c8c09b872b01ee 0x1843b989b7007e 0x30d425b817902a2))) (q (q (w 0xc3c787870082 0x1df41718f3d0ef6 0x135c5478b5e826f 0x1e3407385ab023a) (w 0x121c26d84e3187a 0x1e1c3c7813715be 0x1df41718f3d0f22 0x39c6be8354826f)) (q (w 0x138c61e832d0c36 0x180456f871d0e4a 0x4dc1308067096e 0x3394171877b1e7a) (w 0x1df43c887870f1e 0x1e346f18780826f 0x1c742e085c7065a 0xfc3be87910bce))))) (q (q (q (q (w 0x4dc0358065136e 0xc3c787870082 0xdc41b58f3c85c7 0x105c20d8d28890f) (w 0xfc24382e3186a 0x1a40358065136e 0xc3c78041026e 0x1e0209bc77d0f0e)) (q (w 0xb8e20b841b1976 0x5440be89a50ef5 0x1a0447082e3096e 0x4dc69887790732) (w 0xb8e3c38c350efa 0x36ec7878b3d143d 0x30d417183711e7a 0xb8e3be87870a2e))) (q (q (w 0x9e401f85c10f19 0x12de3be8f3d04e6 0x297c01f85cd17a9 0x11243c08c9114c2) (w 0x38cc3c28ab901ce 0x544034806102fa 0x264417384b706d6 0x1de43c383711e7a)) (q (w 0xb8c3be81371a62 0xe6467b8790896f 0x1df409b8d31096e 0x1dea09bc2e30f1e) (w 0x54471980f713fa 0x6dc0dc878513c2 0x37943c187791a62 0x59c27c86cf012e)))) (q (q (q (w 0x4dc0de8e63039e 0xb1a09bc7870efa 0xb8e11a8be11d5e 0x7c12980410479) (w 0xe747968664847b 0x1c5434586450cde 0x12de08c86d884a7 0x1ae44ba868b0bf5)) (q (w 0x17be08d86d889f3 0x1e022fdc1370db1 0xf44367c78b0b86 0x17bc26b85fb145e) (w 0x4dc2718c3d01ce 0x28622f7c4db0f1e 0x1a0425d87518e4e 0x17bc3c347839dee))) (q (q (w 0x10f621e86d88bdf 0x6ea438c11f0db1 0x2296057823117f6 0x171c3c048c38db2) (w 0x741eb8a7691f7 0x4dc43885c70f02 0x1dda1ebc1370db2 0x4dc43883d71186)) (q (w 0x21c461c86d887af 0x1bea461c13707ae 0x17bc3c787911e7a 0x246e67486d8920f) (w 0x2fc4494c5c50f15 0x230c3bb8137065a 0x59c05288fa9273 0x24e448381bd0372)))))))) (q (q (q (q (q (q (q (w 0x1df41eb88c30eee 0x10f21ebc13710e2 0x10f63c3877d026e 0x5ec3938be50a21) (w 0x1c2c28b89e11532 0x17dc37583711e7a 0x10f43c88ce50df6 0x34c42f7878f0f0e)) (q (w 0x1e021ebc77d07ae 0xb8c36c443d98fa 0x1a2c6ee821b1bfe 0x1bec2fb8f3d0e2a) (w 0x1e3c09b879119ca 0x23ee3be88c38bde 0x12de09b84b7195d 0x34c2483c1191871))) (q (q (w 0x23ec1968e85096e 0x24a225bc77d0f1e 0xcb43bb85fb1a3a 0x1df4698878f1d0a) (w 0x10f43c645fb896e 0x17042e389e108d2 0x1e1c67286eb11ae 0x1e3c25b87770bf6)) (q (w 0x235436c443d8bde 0x2784234878d0f02 0x1bac46b85c10b8e 0x1e3c09b878719ca) (w 0x230c3bb44b78bde 0x34c225bc77d096e 0x10f425b832d1236 0xf5c731877d026e)))) (q (q (q (w 0xf5e09085b2826f 0x10f60b580970365 0x16ca25bc0a511d9 0x175c3fe45ef82d6) (w 0x17ee1e78b7f0a6a 0x1ccc3bbc0291719 0xeda399c5351792 0x79421e47fd886e)) (q (w 0x28c36f8bb0887b 0xf3c5eb87fc9187 0xac4528b628ffb 0x22961198ead1852) (w 0xcac4a683070529 0x39f215cc2b91962 0x25ac18f48fb9316 0x8740de80f70736))) (q (q (w 0x39f4164892f133e 0x24a605a8e7c9237 0x16f440c89b71151 0xb2c45689291236) (w 0x1ec442388fb0f62 0xd4c0a8826304c2 0x1cfa131c83106a2 0x2160d481a5010a)) (q (w 0x376a1a8c4e31805 0x5bc4fa48fb962a 0xd1427883ba9237 0x58c00743bb83be) (w 0x314181838301c6 0x27a41cd81a9034e 0x1a2c3228625130a 0x14742a086d50d96))))) (q (q (q (q (w 0x7ba007c08705a2 0x8c47b43038c5a 0x254474d46258052 0x1c420449299c12) (w 0xd6428282870096 0x18dc33a89a7031e 0x1c62748f128097 0x25f20c7c3371b01)) (q (w 0x1ac4f64409860e 0x8cc020463788ce 0x15bc23249398462 0x2cc233456f858e) (w 0x16aa49dc41507a2 0x2af24a6ca7f151e 0xf1c59d49918896 0x149c76f8542932b))) (q (q (w 0xde434489930da2 0x93c2bc49ab96de 0x8d466e424f84b6 0x15c213865a84b7) (w 0x252c03785050512 0x355232dcb6f0d02 0x30ac60e49db984e 0x3c1477882db19de)) (q (w 0x9d411982c11082 0x285e03087c293fb 0x8cc16085cf0b51 0x28763e189b700ca) (w 0x287650e82770f85 0x114c39c81c50351 0x19144ba84c305c2 0x13a42fc87150e16)))) (q (q (q (w 0x942be8837108e 0x15e43ce875d1072 0xac08f81191896 0xcb450e800318d2) (w 0x8cc4be8cef01ee 0xac2ea8578804b 0x8cc5af87c318d2 0x6845af8e9d13fa)) (q (w 0x13a609889fd0466 0x1e745b185490699 0x13a64fe823309d2 0x65432281bd1d0d) (w 0x3bd42f0877d0e0e 0x211c42485450bce 0x20450b80590e72 0x26dc17088371852))) (q (q (w 0x45413b8f470f3a 0xd24184830b01ee 0x8cc17c8b5f03fe 0x241c01282e7103a) (w 0x1fac4fe84e90eba 0xc1c1a58ecc85f3 0x1d7417c8b2d0582 0x94119884109d2)) (q (w 0x172c2d342f98fd6 0xa74388820d00ca 0x9442086c51ce6 0xa764db89fd0422) (w 0x21240d485e71a11 0x1d7439c81c5108e 0x3dc0ff811d0132 0x308c5af8ce90f3a)))))) (q (q (q (q (q (w 0x8cc4208711060e 0x2044fe802505ce 0x26dc14e854505b6 0x2d7a0e2c9fd0422) (w 0x8cc0e282771d46 0x42ed41c593fa 0x1c44576825d0b3a 0x2cb4160830704da)) (q (w 0x210401282f9038a 0xa02000c7eb0466 0x18c5f080258416 0x395a0e2c0010436) (w 0x1ac2eb821188c6 0x8cc0e282c71206 0x1fac000821b0d8a 0x32546ef8c68838b))) (q (q (w 0xd741b18cd50622 0x8cc42081c504d2 0x1fac000821b0d8a 0x9cc1068c1a838b) (w 0x175c031821084bb 0x1b140128c8b00d6 0x33bc0158aed04ba 0x86c75681c512fa)) (q (w 0x963f582330002 0x211405685bf106d 0x1fac0128001136e 0xb0416d8c1d041a) (w 0x86c770819f0466 0x63f580250002 0x2cb2012c3af0789 0x342c1aa419f865a)))) (q (q (q (w 0x19bc30d81c59772 0x31943aa421185de 0x1d843b6847d170e 0x17142e385c10ed6) (w 0xb84634425d8eae 0x19c405181b90eaa 0x5ac0fe425d84ba 0xa0628e892684db)) (q (w 0xa7628c851b10e5 0x3d22039c0730d1d 0x24543b38dab04ba 0xa9c1aa425d837a) (w 0x1daa153c2ef1772 0x22440442f99862 0x224434435d8e6a 0x3f43ad43c58e9a))) (q (q (w 0x167608780e689d3 0x31a2d3c179131d 0x172e1e785b300d2 0x1a3e45482751729) (w 0x228434787771ab1 0x2eb40c3468f8166 0x2cc00188a1146e 0x2e54454475787a2)) (q (w 0x1a3e34787570eef 0x43c5728ec90c81 0x221c23388190772 0x1a42b388791dd2) (w 0x1ec40be8171015a 0x3b6472a85b30b96 0x34ec44945cb82a2 0x10044d385050eaf))))) (q (q (q (q (w 0xb457284670c7e 0x740598d591032 0x54425c8f150b66 0x22b23f5c8870b96) (w 0x1a42a585bd18be 0x28dc3f548399152 0x22a43478879172a 0x16cc6ac802d0166)) (q (w 0x16ca2e5c5cb1072 0x353452387eb8166 0x34f4059820a9073 0xdac65e829b148a) (w 0x172a493c8391226 0xa6c65e838b1dd2 0x211a4fecb091072 0xa400f81470d76))) (q (q (w 0x6f47748b470b66 0x32f4183830b0b96 0xd9c75081a11072 0x172a00fc92713fa) (w 0xb64423874d0396 0x7e4938b09003e 0x224c28f848d0a01 0x28c42008469037a)) (q (w 0x119c232888710f2 0x1a3c014802d0f1e 0x5b40bd82c91db2 0x7c3d88cb51caa) (w 0x295c00fc92702a2 0xc1e13a8ef1028f 0xa6c160823305ed 0x244c1b7836b197a)))) (q (q (q (w 0x51e1838275028e 0x224a183c8a11e09 0x1dbc0a684db0dee 0x339c18588471dfa) (w 0x21a4183881916e2 0x18941738275003e 0x27c00d874d0f62 0x331c2d982bd015e)) (q (w 0x1840a8808106be 0x72c45f401b828e 0x2bc72a414d908e 0x9d41708b08857b) (w 0xb2c0a64307828e 0x204183874d1612 0x6c1b3837102a2 0x51c15e87b104ea))) (q (q (w 0x16f4454401b9cfa 0x6c05687ea828f 0x25d477c86648037 0x43c36a86c90c8a) (w 0x21746bc8820829b 0x1d7215ec5c710d6 0xa3c324430784ba 0x1cb40e387288617)) (q (w 0x76c0e58752838f 0x9c45b841c7838e 0x5941bc835686bf 0x72c5b78df68a03) (w 0xfc16582e10e92 0x111c67885c30b8e 0x1a3e1bc8df68b97 0x914177832f0a79))))))) (q (q (q (q (q (w 0x114c2268a9c8a7b 0x3fc27288d90352 0x8c40208a5688a7 0x1aee2e3803f088e) (w 0x172a394c2db1995 0xc8c36a82f50d16 0x3454237834904be 0x1ca417082df0e92)) (q (w 0x229c45480410232 0x1dac2e3803f0b7e 0x111c4e88df508a6 0x1a2c73344538b86) (w 0x1bdc12f873f0daa 0x33c43a4868f08de 0xb041638275013e 0x104271800b08a6))) (q (q (w 0x225c42987d71152 0x37d42e3803f13a2 0x16fc2e188a7088e 0x114e2238df50d76) (w 0x172e23789431d0d 0x1a3e20b8b571b91 0x1aee73c81990dd5 0x23b23f5cc830f61)) (q (w 0x1c3c5334839816a 0x5ec001802d168a 0x3844449470f988e 0xc1e880d290f3) (w 0x1b42ea8e70914f 0x1c3c16388f7114e 0x1c3e0578c4702f6 0xe42453cdb51129)))) (q (q (q (w 0x1c3c105820d02da 0x304c0ff836702ee 0x2c7245fc1770e1e 0x1c3c18988bf03fa) (w 0x250e19b8d46924f 0x20dc6ca8e790be9 0x27f662487ba93a3 0x2eba387c70f124e)) (q (w 0x1c3e45f870f1ca6 0x289c03481af1079 0x395c5db83cf14be 0x2a44228849054a) (w 0xb7416c8006835f 0x1f0c60f8f3e85b3 0x3ac441c8e5685bb 0x211a0d7c841035e))) (q (q (w 0x112420c77d17da 0xfe412781430196 0x6e4163802f0af2 0x307c11a83d516b2) (w 0x20ea022ceb10f86 0x26640bc816b1082 0x110a065c70f103a 0x144c28a85a90966)) (q (w 0x1df437e883b0836 0x9dc387881d1092 0x106c0c885128287 0x11bc7ae88368323) (w 0x3aa46fd854109b6 0x1ce441e81911076 0x21240d681430dbe 0x50e13b80a90006))))) (q (q (q (q (w 0x19c40a889a30ef9 0x1b4433a8143131e 0x3dc18f866d0cd2 0x207442482ef0196) (w 0x1142a4821d0e1e 0x2a45954045835e 0x5ac4cc40cb8006 0xb2c17786428287)) (q (w 0x1b6465b8ca502a2 0x3d240e88e07066a 0x45c0de870f1c4a 0x230c00441af8242) (w 0x6bc3388cf903b6 0x1f520d7c1bd0242 0x74605780a9188a 0x6be0de81af0372))) (q (q (w 0x14fc1658bb30da9 0x26640fd41db9326 0x3abc645424f988e 0x20c4621875a87f3) (w 0x9dc7328e7f16da 0x1c2c1ce82cb058a 0x87418e89630d02 0x45c70b80a907f2)) (q (w 0x6bc387899901ee 0x1dec56e883087f3 0x258c5dc8833104a 0xb2c1cc821d0d02) (w 0x19c6528f3d0592 0x6bc1fc817902d6 0x20ba1fcc0a90e1e 0x253a221c8210b7e)))) (q (q (q (w 0x6bc77b46438246 0x190c1fc87bf12b2 0xfe638780f71ce6 0x190e43e84e3110d) (w 0x1b661aa8a2d0bfd 0x67237ec8e30a81 0x2a5c78e40f181e2 0x1e3a420c51f09c6)) (q (w 0x97206dc89301b6 0x2c646f848bf83be 0x249e7688a8c9187 0x179c4fc852d0bfd) (w 0xa6e14d838e8a5b 0xc0640783011009 0x118c2b7843b0bb5 0x3caa1c7c0a708fa))) (q (w 0x10ee41888271dca 0x209a2b7cf1b108d 0x253e40e877b03b2 0x3a0a135c26b1a79) (w 0x221a4ccc20f04d2 0x232c2fa415b82b6 0x3b3c43488371197 0x1347))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127005874454574),(2,1026919682631073927),(3,1026919682631073931),(4,79174099320848),(7,1393932703973667667987760962823637930990624785),(9,2535548817783202240660741470543901),(12,144296673199045706213600313230392679481376),(13,102816082419832),(14,963884132261617799),(15,932347938948333688),(16,109412682498185),(18,1026938926433640587),(24,12215115830),(28,113811735502881),(31,1425454),(32,1035928528602734689),(34,571993284628053033502072299552),(36,792729752825061391),(37,4649849668905177246855952763819621033412083729),(42,1040432130981806131),(45,544759510679549847462653173908),(46,14564114486),(54,15705358542),(55,37782916774043986778521632),(56,12618117929805699014681),(57,4462655047742924050855373231497355),(63,96218677125259),(66,7890565457472423925014783756255249),(69,927828394320977935),(70,8670789456647290626112),(93,8412670175643201421455),(94,4464548965583463874585),(99,932356186829086859),(100,7859263322892843270280),(101,8671005642625087955083),(102,10551830369978246414353),(105,70730204160225930347012234),(109,12765849526525684760635),(110,129206509478086),(112,58654213782778251633642296189116481565),(114,986376289995956359),(115,1753174),(116,1058448728715944075),(120,66498779238556251163148428),(121,1425515),(122,15436726336),(124,564548113897937091571311820940),(154,25942769225122153660669548427196984680334556897306),(155,1277980),(161,788217356501565579),(163,15436021867),(166,106690950599804599530684447),(169,37781330205425513064038426),(170,936862535235526815),(173,981850693424095259),(179,10470162465),(180,1825580289944514897476308764278790),(193,837753097937174585),(194,963884131992813632),(198,10884029392041627942946),(199,299610809168213914324107051039),(200,581898013425370781073156456587),(201,995399433578709153),(204,981897974974750798),(207,1040432131049119801),(215,7932888169045433966625),(223,86871888756769),(224,19647221500728248306376718),(226,6369444191570174142607773384761394),(227,711652313672458273),(232,96217938911265),(234,8276094665860160089353458796740640),(235,8670987643072133259441),(237,29079742750146929419105613692732178458),(238,529884280459922632698105167897),(245,37783396411922746649837600),(248,9262120995),(251,1540281106246066198),(252,194620672491619),(253,11208310918),(254,11476746374),(255,12013617286),(256,15234842758),(259,14905419600110310195234),(260,11342528646),(261,11610964102),(262,12147835014),(264,130872714015360478022664247),(269,1917155),(271,11437526291494759424041),(274,10847144907794660253719),(275,100617059385513),(276,932341891634372743),(278,8634008573885799587975),(284,8523413684433464967302),(285,128658296782878),(286,1035919732711039073),(287,1035927981531652230),(292,1040432130579177617),(294,100063947694134),(295,7932888173449789522070),(296,8375664084311025746090),(297,113944468524912390973947935),(301,8671010148973494280327),(302,83567246057496),(303,12987543773460409483296),(305,8633913962000344662043),(306,10994736874783114616842),(307,10994736881380184383498),(309,932341891634405515),(310,770202957992124550),(317,8707921672960638042284),(318,70730646913613845308473515),(319,1053937981860438154),(320,309514329630111447007919161370),(326,126035128903319903525101618),(329,123615100291544634567647238),(330,1026919682966642856),(331,8633918497494601515146),(332,1058470170803470504),(333,103916332548273),(334,117269494288334069109948482),(335,544755278406032920444406988938),(336,129206173802669),(337,1058448728380383377),(339,777520038636113978410867761199),(341,3288653839),(348,564555972801316400685630275722),(350,65894058065260926329946143),(351,12765556771658043711519),(363,247603725700719154157431570448),(364,8412526042863006523531),(366,70730683680983609162940480),(369,127008761045127),(372,986402681496264843),(377,1639370194860736556),(379,12215287987),(380,126457662865432),(384,12214255649),(385,6457108111857642832014),(387,10200817688),(389,32947139636544433706827810),(390,32947139672586426409041964),(391,7969808679346279465096),(392,8597025012095827361942),(394,96218878566539),(408,6457081089160165539904),(414,113811198918801),(416,1058456974516109446),(419,2028399433919380983149711151349784),(422,100615985381510),(424,106390084357094681826557981),(430,7600878292668978028559),(431,8670816494189987397805),(434,309512515282083774287235506198),(447,986402129592967232),(455,70729798219254223424815249),(458,1540281106246066246),(467,932332544376094766),(468,1058466873409265803),(469,14794739153262386675778),(477,36573585072016539659739153),(479,15703998511),(480,8670902055984361103424),(481,71032472508611137922777223),(482,927820696128839695),(484,8486434621845811880075),(491,968361341193633912),(493,69521130730605173451858054),(494,120410415964299),(495,119861331779735),(504,8670996655769617293516),(505,128107534688406),(506,1544788004408262688),(507,1012672734756945604285275889698),(508,571996610391542082602971701303),(509,455612715245090992391564951686),(510,126456051449903),(513,29319808829436374502596625),(514,11437508292489815449622),(515,128655074705455),(516,8523229028602338467990),(519,8412670174545636294795),(527,8634062632476034154634),(534,128658297241686),(537,85768417288256),(538,648586519216644111),(539,113813212414094),(540,1026942225639629000),(541,56221765749391227049426976),(542,716158662482206859),(545,128656686399546),(548,29319845736435318991872026),(553,69521130658506892114133023),(557,1035913683047817277),(571,1026937277300465809),(572,963886331284676763),(575,7563957791726800871560),(576,125358554357905),(579,765697708895248445),(580,37783211944481459865616416),(583,122407096840658888262115334),(584,1040455772629557383),(586,916177786918906049288787607570),(593,2028471242300489109506482273075206),(594,57491484122092335728539755907505143818),(597,1544801199621603384),(598,16617236399593237087901235419493253126),(603,69823878766430176404488337),(611,1589821252104241226),(620,15435915360),(623,122408203798455938494070850),(628,6862873374452841963543),(636,849264650346164774728439889952),(637,1040428282691068039),(640,94905288935630121780789279),(662,517249969361679782842093185660525251887132),(666,1040455773166624934),(668,7505368117057443985594019069214804),(669,14905428604010761609222),(670,52174349017583590204059190791487496238),(675,123315045737123898500644930),(676,1058442130840871051),(677,1884387),(678,123617277192009961460531234),(691,7896138809287613046923),(693,29319845736440270149992480),(694,8486150848332190588975),(695,9664659489),(705,1621353597059530792),(708,128108541313192),(713,8080642278820653785222),(714,1058470171138973835),(715,123617129618052973334986786),(716,126454440779806),(717,8043708259925788049435),(718,117651435413527),(719,11806713413031996907552),(723,986384536400289931),(729,9262121080),(731,129206173671594),(732,1044948926762188973),(733,968375087236792473),(740,1044962121035997319),(741,29319845682366284872990737),(745,114363102060679),(759,716158662817661048),(760,104878779373510317423648799),(765,8523413693780991590577),(770,27808651527870649867649038),(771,14351864145614343323654),(772,129204361584779),(773,15705358432),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,1589839396059447356),(779,11806479223652350337056),(780,3514655),(781,3547451),(782,37782916774058281973399612),(785,3481873),(786,1058448728514551943),(790,96218408689806),(791,3514649),(792,3547417),(793,113643491624268673533354039),(794,3579078226246335963158),(795,8634058125027579355278),(796,3514653),(797,117269494144196338226946082),(798,3383583),(801,119852807954519),(802,3547423),(803,14499591230488700059682),(804,32947139636544433371283490),(805,14794739135668052885538),(806,14499591248083033849922),(807,71032804604059206840443037),(808,819754099772031030),(809,708154901664426648692720926751),(811,262473513392659557448776220682),(813,170158797597620390137328398109107162447898),(814,3383599),(815,29319808829428677921341469),(816,972895730972352647),(817,1058472370967634059),(818,10551929453568162258958),(819,1445687919737495574),(821,3449143),(823,3547447),(824,788217906391654539),(825,2810177),(826,3416379),(830,114856623742925006692909116),(831,9262121027),(837,3547457),(838,3187043),(839,68916852337807882366197899),(840,1765469334891249710),(841,113652309244507546731610189),(842,1819512530419695662),(843,14942313105852063088706),(844,15052993570294320398402),(845,1058459725174284427),(846,262473514573395310948597170186),(847,1058442131310518414),(848,2990435),(849,3383631),(850,3481935),(852,3187027),(854,37783211944482009621430304),(856,12214599737),(858,29319845736440270485192726),(859,3514711),(861,539804121272684916643828531232),(862,1292583126337929242),(864,3514715),(866,1044962122311065775),(867,86870680715294),(871,126457662898204),(872,3514721),(873,122105197422654854925770786),(875,126453099315302),(876,37783211994004011390222378),(879,87421711687819),(880,1414215499172503594),(881,128652122570858),(884,13651572465790865825842),(885,36574286124867380446691360),(886,10604183585),(887,127008761258150),(888,1040432130981044275),(889,64685206127272410331078795),(890,129757607059595),(891,3579064710499651502097),(892,124829265653040831970082903),(893,37783396371375504784556064),(894,1418687215110324256),(895,932345739992227975),(896,3416435),(897,3449203),(900,203424282624101),(903,118210050777247),(904,1026919683100868776),(907,11806208973589243494429),(908,2454431560583041301546289728946210),(910,37783211921949166198521888),(911,4464634531228745654297),(915,3383667),(916,129204361732262),(920,113809185431598),(921,571997215260460429914624344232),(927,117570471193471488694116358),(936,1860055373701595186),(938,83572145831960),(939,14630715485),(945,129206509478058),(954,12618117935304398225478),(955,15705358456),(961,436943330768311068062866956005191537016864),(970,8296213655892576140887563882840074),(971,126455515430942),(986,1058460275534053515),(987,986403780672577675),(989,100064820248630),(991,102263843504186),(993,9262121024),(994,1040455772629491847),(996,113258959781966),(997,129207314784426),(998,963869287847886934),(1000,119856029548634),(1002,9262121056),(1004,1022417731398590602),(1006,1040449725315334227),(1008,581898014827530504505419604123),(1010,98967590600828),(1011,4219253764885110406635521900691482),(1012,542278793642921171429886263318),(1013,711652310518538270),(1015,981863890114289680),(1016,824246153520562329),(1017,130870831952068450076327953),(1018,15705358510),(1019,8523377666084021330070),(1020,36574286156395326617550880),(1021,55315034689386229911437448),(1022,69823399137573463825432678),(1023,126456119214177),(1024,27808651550416138681237526),(1029,1445724207648178236),(1041,117660227149882),(1052,69823878766430177478303894),(1056,36573585121568231732281373),(1078,8043744286519219970071),(1079,113260167520284),(1080,6752224489090489335836),(1081,14315123807345938333762),(1084,119854821253149),(1085,117656066662489),(1106,69823804974949733793915039),(1107,10201563225),(1113,125359158403281),(1114,1058466322848489614),(1115,2629919),(1116,19647258430245742634549270),(1117,126454038577241),(1118,11437373169657520209951),(1119,83569393803297),(1120,10551947470165694996502),(1121,7932820615057198162016),(1122,29319698112935438443741216),(1123,1292568830941724704),(1124,3449209),(1125,36574286156377732552261664),(1126,837722313356206107),(1127,1026940026482163865),(1128,26599578134303431016497166),(1129,3088737),(1130,1058466322915647623),(1131,36574286124865180886564896),(1132,710606902247952746125117874198),(1133,2892063),(1134,1589849285690908694),(1135,3088695),(1136,3383611),(1137,2892091),(1138,36574286084320138245832736),(1139,1058466873409683663),(1140,1059731987518848873676346228762),(1141,1058460275534569670),(1142,8523422700980246069390),(1143,8412692695292820635790),(1144,129207784562893),(1145,15975290227836303171598),(1146,129758144512043),(1147,1058448728514674830),(1148,3394610784962370650134),(1149,71032804635591001771557038),(1150,3732416480631746550397719739105311),(1151,1040450275608043655),(1152,10551947470165694996494),(1153,8633913992245169733770),(1154,990912328437907595),(1155,837770147750158471),(1156,1044962120431952007),(1157,968374535870169230),(1158,11437526296992653131814),(1159,129207784661197),(1160,11806479192865622130736),(1161,102816485294234),(1162,83572547919905),(1163,96218407903247),(1164,1026937277166207174),(1165,986406526565720217),(1166,10551974489564368805902),(1167,2629947),(1168,309514328670813196232205615135),(1169,19647258394216945615552526),(1170,1589839395187032124),(1171,36573363742594709521121305),(1172,37781108803955435071840270),(1173,203423812059234),(1174,11437733493362508881970),(1175,932341340871843994),(1176,117657006293078),(1177,71032730812578761746538634),(1178,716150964826898478),(1179,37783396371375504717447200),(1180,824254950284402785),(1181,8670956121173276352647),(1182,11843354684208932642848),(1183,1445708812874547232),(1184,10588683330128273858582),(1185,37783396389389902958297117),(1186,309520072249192106574746091552),(1187,117570471175457090184601610),(1188,927820696397815889),(1189,3383643),(1190,71032029764229323174502559),(1191,102265050841121),(1192,2580767),(1193,542278794823679445675146977338),(1194,47152719195977302779027515),(1195,29319845686888028321480733),(1196,9262121084),(1197,6862904954082770862138),(1198,32040297801453765893636102),(1199,1040449725382910154),(1200,716150964826669134),(1201,3383607),(1202,36574286156372784414244886),(1203,1414215499172503607),(1204,36574286084320138514333728),(1205,2629943),(1206,26599578080275080573018134),(1207,3449175),(1208,1292580927314640918),(1209,26599578080260235488083990),(1210,3383639),(1211,125358554357967),(1212,2547999),(1213,1445688469694636058),(1214,1040432131183337622),(1215,1396148323769171990),(1216,117659958714422),(1217,2892119),(1218,3416445),(1219,932333094467510411),(1220,932347937941610635),(1221,932341891634380959),(1222,990912328437588107),(1223,788217906391629963),(1224,217903744039531901117022855194),(1225,29319845722916825407553568),(1226,127007486197961),(1227,15369224225),(1228,8486344547104082747565),(1229,842269348257251467),(1230,11806461178465904492561),(1231,932341340804694166),(1232,2213875032013177929754),(1233,62266394847470969388761120),(1234,1414163272303042586),(1235,3416411),(1236,2842967),(1237,528139004677211781937263213393462801203217),(1238,1558296054712688666),(1239,127006881996969),(1240,62871780463815627174445190),(1241,29319808824933322819051542),(1242,1044962120432017583),(1243,1040432130981970062),(1244,29319845722916825340444701),(1245,126457662914590),(1246,1035947767908458579),(1247,128656686170142),(1248,85766269542459),(1249,8486340029205837258813),(1250,118211393175753),(1251,1053928081825734717),(1252,13824950319),(1253,13825851456),(1254,19647110820264355939139598),(1255,1878034033922203674),(1256,13872879385016500289614),(1257,981870487116439579),(1258,842269899086880907),(1259,37783396411922196961099808),(1260,3579078221848289452046),(1261,7932942225441410826304),(1262,15704260655),(1263,15704899680),(1264,14631010397),(1265,37783396384898949862441016),(1266,1666400589724794962),(1267,1040445877024571527),(1268,11806208971939372072977),(1269,35062206468091818094813210),(1270,8634058125027579117706),(1271,6494024117452704669832),(1272,176479401689170),(1273,986375740105891990),(1274,968361341596418201),(1275,8634062630277010899082),(1276,1711436585998450748),(1277,37783211921949165929889821),(1278,968361340321185846),(1279,3039543),(1280,65289669010057027776749704),(1281,8671005660219421614219),(1282,102816753819802),(1283,37783396497499936803749944),(1284,4685689757393953241241532473016346),(1285,720663361889640587),(1286,1693481561117065272),(1287,1693419986251063352),(1288,13872496542762679066649),(1289,10604159006),(1290,128649974456375),(1292,1666400589724663858),(1293,571996609764109550677930729494),(1295,986400482137440410),(1296,1396148323836420118),(1297,83567246254135),(1298,19647258443765338347929626),(1299,932353985255563403),(1300,86441553801713007995387935),(1301,1062978719844098255),(1303,1040450275608019079),(1304,932333094467453063),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,96718529974000387191210001),(1310,96216797241383),(1311,968388282986668167),(1312,819742001720664094),(1313,1666385743700254775),(1315,96218677321870),(1316,113812943519879),(1317,113257818792014),(1318,113810124955694),(1319,1058466323049865370),(1320,1040455769877454919),(1321,12215058489),(1322,932336942758183047),(1323,15436726392),(1324,8486484176836486152326),(1325,711652308370792478),(1327,1040449725315760270),(1328,114363102093451),(1329,85766202433595),(1332,8412710711340798935190),(1333,8412710711340798976150),(1334,936862535503962271),(1335,16926990841650492131713038),(1336,67133518578305132504567109716080394274),(1337,69823878784448976383066262),(1338,1425511),(1339,981902930159517831),(1342,1666456665086435410),(1343,932356186829086879),(1344,122406174417886809864421391),(1345,1040432681274695830),(1346,932333094467453067),(1348,12765709902292852555850),(1349,126453099315247),(1351,15235342503),(1352,4198949041531298524770264944992278),(1353,309504657042854804172140847118),(1354,16926990841650492131688462),(1356,986391685037965471),(1359,1292586425275514912),(1360,29319698112917294823981070),(1361,61479147827040502342054075154961858594),(1362,37781108803955435071840278),(1363,564565645462391544464620978314),(1364,1040449725517127830),(1365,12765709902292852490266),(1366,29319845736440270149648410),(1367,4280086028447740739658),(1368,96718677547955175890878481),(1369,788217356233130129),(1370,932347937874485393),(1372,26296202859679909463449626),(1373,29319698112917294823981078),(1374,26599578080272879938953242),(1375,1058466323519676623),(1376,127008761110697),(1377,12987052816778052313120),(1378,203421664428114),(1379,12987052816778589241376),(1380,896312544523829383),(1381,1589839395724034140),(1382,15975443353523779272733),(1383,4612122915974116999197),(1384,118761685926023),(1385,1000285777286429109445917474850),(1386,113813010128967),(1388,932356186828890247),(1390,37783396384886302861164573),(1391,37783396411922746716946464),(1392,7932924208295196319882),(1393,1040445326933483655),(1394,10551929453568162258970),(1395,981886983952621711),(1396,8670811987840037240971),(1400,12618009843415447429145),(1401,963886329271361685),(1402,1053968767111405629),(1403,12765561280205473407007),(1404,824246703410585742),(1405,932333094467453073),(1406,4462635249165255837419295248351370),(1407,8707921672962785812686),(1408,8670992145571644792974),(1409,1040450275608510671),(1410,37783211921946417352228890),(1412,96768768688283),(1413,2398346971400487747601),(1414,63140865388218089759925032312006836290),(1415,31738066224962816346259490),(1416,1666395640714379335),(1417,66195625441946408410243206),(1418,8670996659618042208395),(1419,7674624745370176069774),(1420,968361891486376071),(1421,68916852369334729495330955),(1422,102816552403098),(1423,11208417418),(1424,8486322025257252274310),(1425,309521583406471141105561198624),(1427,932345738918355079),(1428,269902967976462551764787347462),(1430,1040432681274704047),(1431,120960977551387),(1432,10552235715936553009183),(1433,3039579),(1434,29319845686869884500394006),(1435,1044962121573015718),(1436,113652309244507546731610184),(1437,113813011112134),(1439,203424885522482),(1440,972895730905047175),(1441,11806353092076122865689),(1442,972895730300936330),(1444,981903480452710598),(1445,1058449279075721355),(1446,66497856869815823421882521),(1447,127008761372873),(1448,126456051654710),(1450,203424885801042),(1451,1026942225773822109),(1452,1040450275608092807),(1453,37782916796570231252451357),(1454,1414224295198343194),(1455,102266863665302),(1456,1040433780786118791),(1457,1040433780786192519),(1458,86871888371745),(1459,11584825526706189361181),(1460,1040450275608289415),(1461,990912328907784394),(1462,11806479192865622130720),(1463,11806479192865622065184),(1465,65288746528717261354746001),(1466,53332555817024),(1467,309514329630174497402702397472),(1468,8412701700842472407194),(1469,120410079993883),(1471,1044962122311327951),(1472,103915862720668),(1473,103915862761628),(1474,8412701696994047139994),(1475,129206508986507),(1476,6899798441129268748321),(1477,1058470171206344843),(1478,8412683685340961161351),(1479,4612122915974116933661),(1480,981902927475163271),(1481,968361341193633888),(1483,8412701699742960402574),(1484,128656686366774),(1485,120406858768467),(1486,113261911916591),(1488,8633913992245169840270),(1489,968374535332282392),(1490,6899793937529641377825),(1491,6715330998190666883126),(1492,1058448728716075162),(1493,788217906391621777),(1495,842273197621723275),(1496,96216798019718),(1498,113812742217870),(1500,1396148323836420134),(1501,968370137890807943),(1502,11806208973588706598929),(1504,7711671320714378879023),(1505,986375739971518560),(1506,1040445877024710791),(1507,986376289995833483),(1508,69823804979453883109982342),(1509,1058470171944542378),(1510,119861197455510),(1511,129206643671210),(1512,66499000662499789755531306),(1513,111830250545357214578073655),(1515,125908511481958),(1516,8523364149784292212875),(1517,1044962121573064870),(1518,103916131229862),(1519,8486340044054076768399),(1521,5756005721419746385953),(1524,120410886193306),(1525,986405980031377547),(1526,4612231004014038671389),(1527,963870386017198219),(1528,1040432681274564746),(1530,851282596503937190),(1535,10604380193),(1536,7600896314770914394139),(1538,129207784399021),(1539,26296202859679909463449614),(1540,986391134678106271),(1541,788217906391597191),(1542,788217906391621767),(1543,126455515267206),(1544,6936818044912748806298),(1545,102816082649222),(1546,1058449279075737739),(1547,96720965439677298989531168),(1548,810742502202261534),(1550,98967590600768),(1552,1670904189352116284),(1554,96218878623903),(1556,8523413693231168536710),(1557,102816753819818),(1558,87421443252359),(1559,121510666354899),(1561,842269349196808334),(1563,716157561896435770),(1564,837770147750133895),(1565,15436054575),(1566,702645111263797276),(1567,981868288160776281),(1568,981886983817895994),(1571,968370137823658119),(1572,968374535870038150),(1573,968374537145409671),(1574,37782510941183411468107802),(1575,968374535870095503),(1576,544750442739634438176733528204),(1577,986391685037899935),(1578,119861197004935),(1579,648584323549241423),(1581,6862837367098044964922),(1582,752189109372567687),(1583,1058470170803527855),(1584,1040457423172321486),(1585,1040445325188653191),(1586,1040445877024596103),(1587,788216805940387870),(1589,810745251451093022),(1590,1053942929327112222),(1591,129207784300717),(1592,990912328102027403),(1593,1058466873409249419),(1594,1058460275534078091),(1595,101167352037399),(1596,990912328639144093),(1597,981871586695684126),(1598,1058466322915647630),(1599,10201276503),(1600,48060446713487482973331513),(1602,986380138286637190),(1603,1558295504688332826),(1604,14362542169),(1605,96768768655499),(1606,837770698043064486),(1607,128104850071694),(1608,113811198795915),(1609,4746653365566915461945481910894726),(1611,8670996634326321660046),(1612,981886983818403975),(1613,8670996655768945770638),(1614,69823362217046124644319377),(1615,8043483056850581823504),(1616,11621840609843316252698),(1617,702614872478982169),(1618,96768768565387),(1619,936862535235526801),(1620,824246703410593945),(1621,1040433780853498025),(1622,113812943659143),(1625,8670902060383414247575),(1626,113811198697502),(1627,788217906391629969),(1630,98967590600824),(1631,8671005660219421343883),(1633,309514329630174494103362068497),(1634,65893393987035604224016527),(1636,62266173752288553118916752),(1640,98967590600821),(1641,124806650757288),(1642,8412557571359201657000),(1643,65893947393870761792094364),(1644,71031144198913845391114379),(1645,68916852234211894783967389),(1649,85222285762590),(1653,1058442681200550027),(1654,8043618172539943247899),(1655,1040432681274720431),(1656,126457663143994),(1657,69823878640316744065187990),(1658,8523364137141049614495),(1660,968361341193633816),(1661,824246153117777944),(1662,1053941280395296874),(1663,1026919682631098536),(1664,927840490828922958),(1665,15705358383),(1666,27808651527870649867649046),(1667,3039519),(1669,96768767647783),(1670,963869287847886937),(1671,927827290380279867),(1672,86446239720617418101612566),(1673,86871620321313),(1674,1035926881885814886),(1675,11437373169657520111647),(1677,87971601793159),(1678,1040432681274515591),(1679,129207784317098),(1681,777516413555760094553181634604),(1682,968367938397724810),(1683,19647110815760756311769105),(1684,15705161775),(1685,96218677239953),(1686,856711332602670283501880361034),(1687,10551749296938616569873),(1688,819740898450939932),(1689,122408351372412926619615298),(1690,11806461196059701379097),(1691,71032804604059206840533146),(1692,15705358400),(1693,119854821285981),(1694,932341891634380939),(1695,128658296619142),(1696,68915671624569631903293579),(1697,284361177655804617240852458975203837999482091549876258),(1698,932341891634348167),(1700,96768164479022),(1703,14020088509750865256508),(1705,927827290380312637),(1707,986402128519151755),(1708,932341341542989959),(1709,13825212463),(1710,15436726319),(1711,932341340804563078),(1712,106393515834328600525152288),(1713,460543014422990903034956218390),(1715,824255500577480846),(1716,824254950418817166),(1717,1562782060006227994),(1718,12654858277971051143182),(1719,1062978719373934731),(1720,101167351808134),(1721,981868287690743863),(1722,86742825904327641916506138),(1723,8043708243427744768027),(1724,37782289463144991374442527),(1725,986391134678147211),(1727,215421213946507966182341214239),(1728,240186664156269352916145717279),(1729,981871590655615111),(1730,6493974569610130817105),(1731,8080601748622762098766),(1732,20771215915288153484462613428554760226),(1733,981886983952621703),(1734,7637731257222756966542),(1735,66196547657538609962229900),(1737,1044962121572728967),(1738,927841584031473721),(1739,6715425585332478287929),(1740,113260167282721),(1741,13651032017342168522807),(1742,13651612981694099316791),(1743,37783396389387154447810586),(1744,1053962166686457949),(1745,1053941280395296847),(1746,10551974491763392094230),(1748,2214846489),(1750,8043613682685285965914),(1751,927825092632322126),(1752,837753100084912186),(1753,981886981669904411),(1754,83571206004825),(1755,85769960824925),(1756,927827291655610446),(1758,708167595791243854139286085654),(1759,106393515591103980252037152),(1760,113260301500449),(1761,27506309415035391927640086),(1762,1058460275534192779),(1763,1022435325195247754),(1765,15704457263),(1766,1040450275608486038),(1767,1058470170803527819),(1768,1026919682631073959),(1769,8043618171432042995739),(1770,2129900615736198756450881027457048),(1771,37783396411920545747304477),(1774,96722736381154319414001696),(1776,1058470170803126406),(1778,986376289995858059),(1779,824246703410520199),(1780,968374535937319057),(1781,8523368657784717525126),(1782,720663362091008139),(1783,932332544376094859),(1785,15705358460),(1786,15436726368),(1787,15436726396),(1789,12987070831177367224352),(1790,128658297012282),(1791,128658296766492),(1792,128658297274458),(1793,8633724803119682150415),(1794,8486484127351483146333),(1797,932333094467477639),(1798,1058466322848464911),(1799,1058466322847604819),(1801,711652309981650974),(1804,932332544376094855),(1805,86871619936289),(1806,10201727009),(1807,968387730009702535),(1808,102264782405665),(1809,281769918545903117529011477497937288970254),(1811,118761685377159),(1812,8412701699742826209419),(1813,716157013214765195),(1814,846779544618745990),(1815,100615582834774),(1816,824242854582894678),(1818,824242854582894622),(1821,711647914283884559),(1822,945838393240854617),(1823,27808651527885493341773846),(1824,128653464518689),(1825,119857371365409),(1826,1053921484755968033),(1827,1058470171944280203),(1828,128653061865505),(1829,14832845001),(1830,1035914782559707169),(1831,711644616420237345),(1832,621570420218535961),(1835,15705161792),(1836,128657491869786),(1838,8633792385158216728682),(1839,15200680130468276559932),(1840,118210990121095),(1841,10604478497),(1842,15705161824),(1843,7870367244415686452791706793541649),(1844,52896334432367888655196193),(1845,11806735945873540644896),(1846,6899875013319594303622),(1847,968376734893449369),(1849,1040455773166362759),(1850,1022419930287661190),(1851,7600900817820719300686),(1852,13825384526),(1853,510079051633395754579089604622),(1854,15705161848),(1855,15705161852),(1856,27808651491857247890653213),(1857,8486322025807343861928),(1859,10551893412126692392977),(1860,581900130816564151434351984796),(1861,63173716315903258985234454),(1862,8523382168583667310797),(1863,8523368657784717566090),(1864,66496823744058005491163275),(1865,10588822942266880737311),(1866,7674777888649368551563),(1867,936862535235281035),(1868,12986944727088460570656),(1869,10551803340134145040398),(1870,963857191877664907),(1871,12618554848789750349846),(1872,932343540901822630),(1873,968374535333167168),(1874,1035928528602538048),(1877,3394610785512998912070),(1878,1040455772025577647),(1879,127008761061542),(1880,968361341193633856),(1881,26297162157915291007500302),(1882,390660774542806199975480254115423709274138),(1883,8412526041763293757582),(1884,93469629595694),(1885,819738700904136727),(1886,1414190210337841178),(1887,1044962122311065646),(1888,1414162722278686746),(1889,1058448727910498350),(1890,1012665177679242374300435759121),(1891,27506087995559712257204238),(1893,11806753962473153822752),(1895,113261912113209),(1897,96722736381093845670412320),(1899,62870636662092568835793031),(1900,1040445325121503367),(1901,936862535235395729),(1902,123314123386405015691821122),(1903,117269494288329120636485649),(1905,1053928081825964123),(1906,102266795671609),(1907,128652122570799),(1909,1058448728715903022),(1910,32947139713105627036581922),(1912,127005338452137),(1913,26599578080275080573018137),(1915,37781330205429911982964758),(1917,1058448728514699406),(1919,87421241901089),(1920,842273747780182166),(1921,26297162157928485549760526),(1922,68915671624574580175487142),(1923,10604445729),(1924,5608458770086332391440),(1926,119857371389982),(1928,1062978719843836079),(1930,1035945575932190859),(1931,63145347823020697107979014712485896223),(1932,309514329630048393312789061646),(1934,12987052816778924843040),(1935,8080516178032161185927),(1937,19647258389713345988214801),(1938,10552501410720838311962),(1939,932341891298746414),(1940,932338592024764462),(1941,36574286124867380379582496),(1943,299616551934913580619228512281),(1944,8043600154838469697559),(1945,1693453525650997364),(1946,100066161795102),(1947,96718677800160054364004384),(1948,8043428983966091583535),(1949,69519950035413760782483590),(1950,102265050898493),(1952,4462669911486872341406305186078859),(1953,824246153520488583),(1954,262473514573408822846990909450),(1955,71032915230467808044638342),(1957,702614322790277145),(1959,450657930411919904025178538010),(1960,136128400686889749762659555718424179056646),(1962,1425487),(1963,113809051148334),(1964,126453434867776),(1965,1058459725174530187),(1966,71032915271017248731816070),(1969,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a50bc3371195 0x89418c415b82b6 0x2c643e142258636 0x77c7a54a1d8dbe) (w 0x28b4651883c945b 0x1b9459c4a2d860e 0x201c4088d33049a 0xbbc7724a339032)) (q (w 0x366a522c31f063a 0x2f4a52ecbb913fe 0xbbc0e24a659842 0x299e13a821a838b) (w 0x309253cc177175d 0x86a53dc005046a 0x2f8c3e14a8791ee 0x1f540f087c2951b))) (q (q (w 0x25ec5de4a978012 0x39942718e7c9537 0x2bc11a82c8953b 0x2b5e7848742956f) (w 0x2bc2339c67313d1 0x368c6804adb891a 0xcdc1cc4aeb85be 0x2bbe53c8d5e95db)) (q (w 0x2d400e8c13136d 0x3b6453387c4960f 0x30a2533cb0715de 0x2a40578a670402) (w 0x28362f38a0c95df 0x2c1e05480af03f5 0x39fc771852510dd 0x2bbe5838aee90df)))) (q (q (q (w 0xb1c4ea82350419 0x2c1e55b81fa93ab 0x395c13a88f701d2 0xd8455b8bb081d3) (w 0x35ec20f436182ee 0x26144fc886f1cb2 0x39f473f839b0d06 0x275416580e91752)) (q (w 0x6f41b8838b0612 0x3a65338361036e 0x32f475b81dd0ed1 0xb1a184cc1d19a2) (w 0xc2477d822b15d6 0x6f4074839103c6 0x299c1b88361036e 0x323c10d857481d3))) (q (q (w 0x3ada115cefb0456 0x299c1158cd318c2 0x123454c8e588457 0xc262f085df05ce) (w 0x27442fb83eb161d 0x1c9c345870b072e 0x16bc2c683090e0e 0x39f473f85e71cae)) (q (w 0xd862df8ecf0f8e 0x23242c6ca9d0bed 0xd84437c5ff0e42 0x39fc2f385bf1d9e) (w 0x21bc73e43619cfa 0x179c2c6486f9cfe 0x1a84179458d9cfa 0xe5c184828f03f2))))) (q (q (q (q (w 0x1c54385868b0e4e 0x39f42f3842f0b1a 0xa3c2738b0e85e7 0x23241cb85f70bea) (w 0x27e439287210d16 0x1f6c50a886f05e6 0x395c2f38361102e 0xbec2ae8e7d1cfe)) (q (w 0x23dc60a8b0685e7 0xbcc11542fb84ea 0x3a417d80e714ce 0xbce11a81fa8457) (w 0x39647328a9d0d69 0x3dc0de81e313c2 0x5dc4c78bef18a6 0x39c17982731336))) (q (q (w 0x29442fa42f385f6 0x1a144ba88c9098a 0x294a184c39d0d02 0x27dc72c43619902) (w 0x6b41848485091a 0x354a0d6c21b037a 0x6b2184c9c70b7e 0x6ec0db836101ee)) (q (w 0x395c2f3830902da 0x9cc1658e7d1cfe 0x39c17982c9058e 0x299c074822b05f6) (w 0x2a1c45240e995de 0x299c57780e90466 0x11bc2a140e9807e 0x8ae0bc87be835b)))) (q (q (q (w 0x2bb2179cf3d14c5 0x3c4401f42fb927a 0x16f42e2889d0613 0x2ee21b0c55b0aae) (w 0x155c515458d92c6 0x3cc44e46a18ab6 0x2274350886290df 0x1a8601f80f30b8e)) (q (w 0x23de36283611a29 0x84c2ac85570d42 0x17da49ec219042e 0x265c60c825384a6) (w 0x2dfc53387cd1a1a 0xd842df889910c6 0x15642ab8f11113a 0x334445088130ab6))) (q (q (w 0x84c10c8c1d1b2e 0x1a863508217127a 0x1f3460c821d1a2d 0x2dfc53389630aea) (w 0xd8457586811132 0xb843a381e1073a 0x84c60e85590596 0x3c4444682170432)) (q (w 0x343249ec55b0aae 0x78446b836117ae 0xed41d887470906 0x85c10c8213183a) (w 0xd864508469111a 0xd8423e85bf10c5 0x156449e85db19a2 0x227410c82170426)))))) (q (q (q (q (q (w 0x365c2ad85571e22 0x8641098c1d0626 0x23dc4094361842e 0x84c2ac855706c2) (w 0x3aaa1b0c219042e 0x2f5c20087cd1a1a 0x171c44e88630532 0x22642b983b901e6)) (q (w 0x85c10985570432 0xfc446851d0ab2 0x1f9435088810b8a 0xfc10c82170426) (w 0x78c497436186c2 0x5943c487690f56 0xa0474080bd02a2 0x100420a88810a3a))) (q (q (w 0x218c2d2829904c2 0x155c2de85c3113a 0x30741bc888d0ab6 0x2f610b82190426) (w 0x20aa140c22d0081 0x84c3f28361017a 0x29d44508219042e 0x156c13d886e817b)) (q (w 0x9ee2ab821706c2 0x19d444e88f506a9 0xbbc5dc8669051a 0x1b144098d9719a2) (w 0x22642ba821d04f6 0x156c2ac8557017a 0x30741b0882b06f2 0x86410b82130fca)))) (q (q (q (w 0x84e0928c38817b 0x293210bc12514ed 0x14d45f442198b8a 0x82410082191a2a) (w 0x2ac58f820b041a 0x1f5210cc5090046 0x2ffc04d827b9c9e 0xd8665a87968533)) (q (w 0x1946718be9093d 0x1ec21d8c0230d8e 0x11a43968ba30776 0x1e74363806512be) (w 0xd8401183b1007e 0x38d470943b1996a 0x120e20b849e876b 0x8ea2abcbeb093d))) (q (q (w 0xd861b08e35197e 0x10043d28f0d1001 0x8ec2338563146e 0x296c4ba870b0bf2) (w 0xac01184c10f62 0xd8474e8129076a 0x1eb43ce848501ee 0x1ac5cb43618f46)) (q (w 0x26dc71a849f0ace 0x156605e8361196a 0xac3e28b010459 0x26dc2ac8129003a) (w 0x13022acc361196a 0x296c2be84ab8956 0x4a41da85c90f62 0x1e7424280f71d3a))))) (q (q (q (q (w 0x3a2a1b0c3610f46 0x1ec4233846309c6 0x1ebc5c383b117fe 0x1e9c3d180f701e6) (w 0x38d424f84170ab2 0x131c2a0436186c2 0x65c3b9851f076b 0x100402f806908d2)) (q (w 0xec40f6846708ca 0x2d0436384cd090a 0x47478387a70992 0x125c3d284b3096a) (w 0x11f474b44c786c2 0x1b1c26684c70ab3 0x131e1b084c91682 0x2f4012840f1231))) (q (q (w 0x131c20b849c804b 0xd842648b410d8e 0x1e9c1d88466881f 0xec61b084cd081e) (w 0xec404d847708c1 0x133436384c7081e 0x2f41b084c91682 0x1cc46f58a8a86c3)) (q (w 0x13245a084670136 0xec605e89188137 0x22143c689d913bd 0x121c491440f81e6) (w 0x65c4f08541107a 0x6a431e86c903da 0x47407b845f08d2 0x20f44ec877c88c3)))) (q (q (q (w 0x26c23044c79076 0x12d424b808106c2 0x18c03083b10966 0x65c0df446180b2) (w 0x327c2a0455b837a 0x65c2638bc105a2 0x1b2422f81ed08d2 0x156c0d484610c7a)) (q (w 0x31c0308059007e 0xd8404d811d01ee 0x12cc25a84970102 0xb2c4e640c78762) (w 0x11866b882c1065a 0x7f43e180b7038e 0x3dc04080c7163e 0x26c08e84c91682))) (q (q (w 0x1af204dc46706c2 0x1cdc6de80c782ca 0x106436b41c78e82 0xefa263c5c51a06) (w 0x2d042638deb0832 0x103a2adc09b0992 0x3cc44281ed1a5a 0x2c2c31f8371134e)) (q (w 0xa9423480cd010e 0x3341b781c6819b 0x1a42ad8bd90642 0x105c20c806b00be) (w 0x100424284c71bd6 0x47404d846517fe 0x3dc1b084c91682 0x31e06388c0819b))))))) (q (q (q (q (q (q (w 0x26dc0e3c7ff0c15 0xfc5d8841900d6 0x13245a0809b019a 0x1f0c23080b6819b) (w 0x2040328b1f03fa 0xd8407b8bff019a 0x2de04d84c91682 0x37ac5da84c70e61)) (q (w 0x2dc04d84c91682 0x26c2ac80b68137 0x28dc11687f48137 0x26c094801d0046) (w 0x7f45e58d3e816f 0x127c05b81190402 0x28dc10d40b78136 0x127c066c0230af6))) (q (q (w 0x26c05b857b0402 0x1a40cb40b7963e 0x31c413432180be 0x26c24f440f90fa) (w 0x126c259890488c3 0x26e04d80b708c2 0x2de01f80f31c05 0x105c07b8b2f0349)) (q (w 0x11847148e6288c3 0x131435c8645017a 0x39c24d83af0966 0xee41b0848501ee) (w 0x3a42230c09b099a 0x118424f455983d2 0x127a230c09b099a 0x158e04d855b899a)))) (q (q (q (w 0x326c2b9c0f30dc5 0x25cc0408151136e 0x16cc686804111a2 0x82c498820903fa) (w 0x6143ea81cf041a 0x158c1dc8485017a 0x26c266802b08c2 0x22c204dc0f706c2)) (q (w 0x3cf440e436190f6 0xfd426042f385e6 0x22b444884e308c3 0x174c23484d90ac7) (w 0x4bc011802b146e 0x3dc242809b01ce 0x1364271814689b3 0x158c36489750982))) (q (q (w 0xac51b85d308d2 0x26c073812f0046 0x97a0a3c0f7090a 0x3dc2b181470b7a) (w 0x11a451b80e7090a 0x4bc011802b0ba6 0x2bcc14f41478136 0x4ac0a381bd037e)) (q (w 0x142428584370006 0x4bc011802b08ce 0x4bc2e9847d0136 0xac01480cd0136) (w 0x1502066c09b025e 0xed2095c7430fde 0x174c23384690802 0x127a097c0230056))))) (q (q (q (q (w 0x147409740cd819a 0x103c6768b34828f 0x1e6c19a8ef6876b 0x1e743cc87b30ea6) (w 0x7b414f89e1076a 0x121407b8625030e 0x100409380031a26 0x1e9463d812e830f)) (q (w 0x35cc693412f8f4e 0x7b640687411076 0x21c16883351399 0x206c3a78849053f) (w 0xa7c41e43b58ee2 0x51c40787430ece 0xfc09781ed076a 0x19842338469030e))) (q (q (w 0x3dc0938d130046 0x12d41d9809b090a 0x13242668b490966 0x28ec69d412f819a) (w 0x51e358854116ea 0x61e41e8b750a81 0x201c407800f1035 0x27340a388110f72)) (q (w 0x1a04364818705a2 0x26c40d484690c7a 0x3a0a0a3c2a5010e 0x304c2a58d1f0412) (w 0x119a0c3cf5d0792 0x1fbc20c854111ba 0x51c23480090e86 0x61e0c3803f1362)))) (q (q (q (w 0x11a436481470255 0xa946de89b10c7a 0x1efc28e8a90828f 0xfc7ad87d512b2) (w 0x221a0a3c187028e 0x1c04441823914fa 0x2040d4863f0b8a 0x10647ad8467007e)) (q (w 0x12140a387d11112 0x8e45098b54828f 0x171436487ad0e4e 0x117c01f84690a82) (w 0x31ec36384191eb6 0x2ffc24281470f4e 0x26c07b812f0236 0x4be06684c9099a))) (q (q (w 0x16b420083710c39 0x1efc2d285ab06da 0x14746828e3f02a2 0x7fc3ea87d112b2) (w 0x46c69286c70402 0x51e066848501ee 0x49c0c3c47d147d 0x33404d8147024f)) (q (w 0x46c13d4147825e 0x26c09380cd028e 0x4bc34d812f019a 0xd02093c0cd099a) (w 0x105448c412f83fa 0x3342668127092e 0x133448c4127817a 0x51e05e80cd092e)))))) (q (q (q (q (q (w 0x125c4bb85d31a7d 0x51c20b8b1f0a6a 0x2f406681270436 0x2b431b8d3c828f) (w 0x7b610d8bc90bf6 0x8fc05686371641 0x26c0148b4503da 0x33426484cd024e)) (q (w 0xc847314029828e 0x18dc164409b837a 0x51c26687f5015a 0x86c06680290a6a) (w 0x2b6469f41ed824e 0x2d241d981ed0842 0x14d40a384c9099a 0x49c10d80cd0052))) (q (q (w 0x2f44bb85d28053 0x49e2108466819b 0x51e68d812108f1 0x289a0f6c98d093d) (w 0x48c073423f899a 0x8cc13e429f8052 0x2d44c582c704d6 0x150c4c184be84d7)) (q (w 0xc86174849e84fb 0x21c21a0c32d0649 0x240c580d703ca 0x2d0c4f481390596) (w 0x18c4364853f073a 0x12fc35c89750d16 0x3dc1dc802108ba 0xfc1048115090a)))) (q (q (q (w 0x77c14f84e51abe 0x48c0c281ff0682 0xa408f8b1f19f6 0x842bd84c68043) (w 0x2c7c6af803f0fb2 0x12fa010c029023e 0x2941dc80090ce6 0x3dc010846308be)) (q (w 0x13946af803f090a 0x7fc1a081df053e 0x2c7c67d8123030a 0x27a2010c029023e) (w 0x150c00486d50d16 0xd04010846908fa 0x7fc01f84e503be 0x357c58f8cfb030a))) (q (q (w 0xa7c0148123023e 0x11a464485428043 0x1a24368832103c2 0x17c25a8c508317) (w 0x118c24c8c2f036e 0xba605582e914c2 0xba44bb84b303d9 0xb440c5839b06e2)) (q (w 0x62e05e80c103c2 0x11f470e8ad708c1 0x3dc190848508d2 0x8414f8123022a) (w 0x120c23341ed8052 0xee4644827c85d3 0xebc379846905d2 0x7840c5803f0936))))) (q (q (q (q (w 0xa7c08a848501ee 0xa409180210156 0xee413e418b83da 0x120c231846708d2) (w 0x62c70e875d09ca 0x8405581ed0182 0x48c08a848501ee 0x9aa010c29f0052)) (q (w 0xe7401f82cb1966 0xd1435c868b13d2 0x1d0c63f8893097e 0x121407b846308fa) (w 0x20f42238961053e 0x1f542ab81150ece 0xa4091811f0042 0xebc37989de8317))) (q (q (w 0x115c20b84190932 0x47c01087d50246 0x11f470e41ed8052 0xee40f684630316) (w 0x47c0108961022a 0x2db20c5c4470052 0x62c17441ed8d16 0x48c01089610faa)) (q (w 0x860148447023e 0x30476581ef028d 0x187c07580330312 0x37c32586470c52) (w 0xa2c18283ed095e 0x4ec09c831b048e 0x18c43378e6b15da 0x1c7c25586b90d16)))) (q (q (q (w 0x3dc63f88930982 0xcd444587d3090a 0x2c4078767107a 0x8401484b9025a) (w 0x182c1fc82388067 0x13345c984190436 0x20f401980e70242 0xce0108029101e)) (q (w 0xa409083f91791 0x11a41fa41478042 0x8e62e984c10317 0x3dc073812d1912) (w 0x30f2135c021090a 0xdc461f851f033a 0x1b241cc85430a82 0x87475c419d8d02))) (q (q (w 0x6744b1831d098e 0x1084034805f00d6 0x116425a84b3092e 0x2f4234897708ea) (w 0x554263803e80bf 0x3dc10d814700be 0xa413584cd0242 0x2e9c2a1405f8066)) (q (w 0x27a479441478da2 0x1cd40a38689073a 0x1ac232846908fa 0x48426687bb0156) (w 0x8e2035c0210052 0x1ac073812d09ca 0x121407b805f0eb2 0x8452980330042)))))))) (q (q (q (q (q (q (q (w 0x13c450d8d3880bf 0x133410d8a53108e 0x20143ae803301ee 0x174a035c02100be) (w 0x4b42728af10316 0x1d74402806b01ce 0xcc010848500be 0x17e20a849e8067)) (q (w 0x357c607406b8066 0x1ac0908deb025b 0xcc20a841907be 0x45c02f40338052) (w 0x127a02fc0290066 0xa4019806b822e 0x105c6af8572828f 0xcc089805f028e))) (q (q (w 0x2f45cb80338052 0xcc01485130432 0x6c4019846680bf 0x33f20a3c05f0052) (w 0x82410688fb01e6 0x357c100818b8416 0x5ec0bc81470056 0x17e05e802900be)) (q (w 0x156a0a3c1e30ce1 0x3a3c545419d80be 0x127c09084670156 0xf7c0ce8a7f007e) (w 0xce014803300be 0x17e0148d5f14e9 0x127a0cecc09093d 0x7f40ff819d0316)))) (q (q (q (w 0x357c02f86d71792 0x2f401082010052 0x6dc285849e80bf 0x119c0908033037a) (w 0xa402f80b10056 0x8411f8bee80bf 0xa402f8033037a 0x2f1a035c02900d6)) (q (w 0xa40558033037a 0x23ba014c05f00d6 0xce05e84cb09ea 0xd8202fcc8b007d) (w 0x1ae2fa85f90bce 0x233a0c5c0bd076d 0x2f4535419d817a 0x86605e8aa68363))) (q (q (w 0x12003c0bd000d 0x2f44594005817a 0x8fe05e8b568473 0x2c6a135c0bd1719) (w 0x2f4476427d817a 0xa7e05e8b788517 0x1c42174c0bd172d 0x2f45394305817a)) (q (w 0xd0605e89768643 0x33521b6c0bd0871 0x2f453443af817a 0xede05e8cf2876b) (w 0x2e121efc0bd19fd 0x2f469b43f5817a 0x108605e8c96881f 0x3ada21bc0bd0901))))) (q (q (q (q (w 0x2f407c4439817a 0x115e05e8cda81f3 0xa5222cc0bd0c9d 0x2f423b4295817a) (w 0x11de05e8b1488c3 0x374223cc0bd1a81 0x2f47824481817a 0x2ee05e80ba8907)) (q (w 0x1cca24cc0bd1935 0x2f425b449b817a 0xae605e82b8893f 0xfc225ac0bd11f5) (w 0x2f434743f1817a 0x12fe05e8838896f 0x29ea16cc0bd05b1 0x3b40ca40bd817a))) (q (q (w 0x4e47a8813a898f 0xe944f244298852 0xa46e644c98746 0x16fc42544cb9606) (w 0x1366265884c899b 0x2cc63185d913cd 0x136c27184d88a17 0x1324393870b0bee)) (q (w 0x214442c83370bce 0x1336266883510ae 0x43c400851d10a1 0x155e1d183a1073e) (w 0x156e6ee8b6d103d 0x156c34087270991 0x20d442b8859066e 0x20d22b1c4cd10aa)))) (q (q (q (w 0x158e4288563039e 0x290a2bdcabf0761 0xafa2ecc3a3074a 0x136215fc3a30742) (w 0x1d8c0d583f1021e 0xbbc1ad82610566 0x212c383861b0c8a 0x213c2b187ed0b8e)) (q (w 0x176438286c1057e 0xec20d5c4cd10aa 0x1dfc259823f078e 0x5440ab8a4f0a26) (w 0xafc42784150356 0x1c1436085c71096 0x1fb426688550bb2 0x70c42841ab8ac6))) (q (q (w 0x213411f8f030efe 0xd041d8895f078e 0x293c28980810966 0xe8c1cf84150932) (w 0x15ea0e1c4cd10aa 0xec620a84cb079e 0x43c1e98e0d1d65 0x5f41d8884d0cfe)) (q (w 0x171c42581c302a2 0x133442a83a3073e 0x6ac40f85630fda 0x213c2ab88588357) (w 0x14742b541c38356 0x21644288f0709b3 0x136c1d183a1033a 0x21341e784cb01ba)))))) (q (q (q (q (q (w 0x68426688550386 0x212a0d5c1ab109e 0x1fb40d581c38b8e 0x6bc2ad41ab8ac6) (w 0x132c42585c70fda 0x17dc26d84e3109a 0x1c1c393868b0e16 0x216419b84c90bce)) (q (w 0x1e7c41a885710a2 0x6ae26688550356 0x207c3cf8e6f0efd 0x21345dc81cf03b2) (w 0x138c2b2875f0ab6 0x17d450888550fda 0x1c2c2de85c50bee 0x1c1c393868b0cde))) (q (q (w 0x6be19b84c90bce 0x13361d183a11511 0x215c42881af10b1 0x6ae0d58853106a) (w 0x6be0d880f71669 0xa7c2d5815116b9 0xe7c3ba41b1882a 0x11a40d7429f8746)) (q (w 0x260c78e41af8a2e 0x13e442c4557853e 0xa7c2ab84e3106a 0x2d7c5c8867e8ac7) (w 0x48c0b7816d02d6 0x13622bdc1ab100e 0x213c26cc85909b6 0x215442983b10996)))) (q (q (q (w 0x2d43f680f30b8a 0x207a2ecc3a30742 0x1a9c42c832d03da 0x1fb422a8cf50e1e) (w 0x170c2e3846f10a6 0x79439d85d91096 0x242c0da8081037a 0xe841cf81230af6)) (q (w 0x7b60d58807106a 0x152407487d916bd 0x1fb411988a50e52 0x16fc2e3885310aa) (w 0x6ac40384470b86 0x261c593867e8af7 0x21622fdc1ab100e 0x1acc38088570992))) (q (q (w 0x78c3af84e5097a 0xe7c2bd884b0bf6 0x21440f6884d0746 0xe7e0f28cb683db) (w 0x212c264c5d90515 0x48c4be87ed0b8e 0x215a2bdc1ab100e 0x76442c852b0aae)) (q (w 0x7642bd884d106a 0x214441a81ed0efe 0xc8c1a483028aaf 0xc0c49c88568607) (w 0x2d40dc81ed10a2 0x1fb42de88551966 0x212c0d588070b8a 0xb7c6b343038b86))))) (q (q (q (q (w 0x1fb405a83030842 0x170c2e288551096 0xc0e0d588070b7a 0xc0e181855710a5) (w 0xa7e426829f10ad 0x6ac40381230991 0x2164196855a8843 0x21543f68a830993)) (q (w 0x108442585bf0b8e 0x201c41a829f0246 0x6c440f44218356 0x213c0bd88b518fa) (w 0x2d44cf81510a0e 0x215442587ed1966 0x152c2de85c30b8a 0x1adc360842110a6))) (q (q (w 0x1c1c382868b0c36 0x76418182e70bca 0xe941d081ed0efe 0x6ac40388350746) (w 0xddc5b341b190a2 0x2abc2f3885683db 0xe941d088590a3a 0x102181c8510746)) (q (w 0x105462f88571872 0x152c4288303109e 0x170c42585bd10aa 0x201c42985c50fda) (w 0x1f840bf44218356 0x168c2d58c6f0b9a 0x10547238a4f18be 0x152c0d88303109e)))) (q (q (q (w 0x17143f685bd10aa 0x6ac40384210042 0xc0e42985c31096 0x2044b7828b053d) (w 0xafc76380f70d7e 0x73c1d183a1018e 0x214441a81b10f3e 0x11f439d40c78606)) (q (w 0x1e7c040808718fa 0x54452742bf8362 0x8607b8021034a 0x544210c99507e9) (w 0xafc74d81a70efe 0xec414f86b90c8a 0x73c063884f082a 0x214441a81b10f3e))) (q (q (w 0x1442063c81f0606 0x70a15fc4110432 0x8e44af40c7818e 0x144c5f481c38996) (w 0xec400e4239882a 0x212c11c817d0cfe 0xc0c0d588070b8e 0x136426540c7818e)) (q (w 0x1e7c0e783a30742 0xc0c42888350362 0x2d2c7164239909e 0x13344d4829e8743) (w 0x171c425823910b2 0x31e42880c7109e 0xa9406380f310a9 0x1c045628cee818f))))))) (q (q (q (q (q (q (w 0xa7c2b186b3065a 0x212c29a8857109a 0xe942c5821b0b7e 0x6c43cf81cf0746) (w 0x1fb41198851106a 0x6ac4038303018e 0x17e41968a828473 0x136c7ad857d1b8e)) (q (w 0x14d41e784cb17b6 0x3a1c39d44cd8466 0x2a0c59680f705c2 0x20d40d8879f039e) (w 0xc0c42881ab100e 0x6c43cf81cf0992 0x31c3f68851106a 0x215a264c23910aa))) (q (q (w 0xa7c264884b099a 0x1a2c32286b70e16 0x179438387050e4e 0x21441d183a505ce) (w 0x201c18180c70fda 0xe8e11c88550356 0x19141ce89170351 0x2044e643a58d16)) (q (w 0x9dc64589b70596 0x1ae414f8c4b0cfe 0x33bc07b832d074a 0x1e7c0e783a312fa) (w 0x8cc42888350362 0x31c3f681ab100e 0x31e11c88550606 0x7ea02ac0f700a9)))) (q (q (q (w 0x62a0d5c2311c8e 0x69a0d8c3c7081a 0xf7a11cc08f02c6 0x231c0d3429f8692) (w 0x17dc2f58b0e8607 0x16142bc43a38bf2 0xf545178b1f0432 0x125c0c5421995a2)) (q (w 0x103604e81ba874b 0x4844ac44c98242 0x5fe0bf8512899b 0x3bec61989130871) (w 0x39840c544d984ea 0x156e058826a8aaf 0xed22b1c1e51bd1 0xed22bdc5330966))) (q (q (w 0x2b2c6fd43a5874a 0x313441d43b58a3a 0x3dc14545d9907a 0x273230ec0e70bf7) (w 0x150a30fc1a91282 0x54426c463789ca 0x191e3328ae50102 0x192e18d89790349)) (q (w 0xd7a1f9c3f3166d 0x1b9c2c1435f871a 0x36944a881ec8c9f 0x11346b684c28cc3) (w 0x199c38b46738896 0x147449f8b6c8ccf 0x137e06384de8cff 0x1842307c0c70c1d))))) (q (q (q (q (w 0x31c3ca4611818e 0xeae06383aa8d1f 0x21ca34bc0c70d2d 0x31c34c469b818e) (w 0x1936063864c8d33 0x123a303c0c70c0d 0x31c00c448f818e 0xa4e06382928033)) (q (w 0xc32350c0c70e31 0x31c699430d818e 0x151e06385468d4f 0x2a02009c0c70025) (w 0x31c4a346b3818e 0x1af6063873e8d6f 0x5a235fc0c71a85 0x31c5864169818e))) (q (q (w 0x12b606384ac8e23 0x3b7a38cc0c71db9 0x31c09a471f818e 0x75606381d4826b) (w 0x3a399c0c71d69 0x31c042400f818e 0x1cee06389aa810b 0xa7239fc0c71b11)) (q (w 0x31c296429d818e 0x31e06384288a5b 0x33b2214c1891ba5 0x2e245d247478342) (w 0x7360e685ca8ea7 0x1121afc21506bd 0x1fdc26540458626 0x1d6661c803e8b97)))) (q (q (q (w 0x5e46ab80290a29 0x175c2314515882e 0x8cc05686c51916 0x1d7c079882e8ebf) (w 0x3ca3b1c4170436 0x22b23b4c4170ebe 0x1a24368854309c6 0x224423480e71562)) (q (w 0x21142318a5f1c8a 0xd4c25d85e48eeb 0x87444882b70e76 0x1af436e8b5f03f2) (w 0x1f6c073810d0d1e 0x3dc1688f231136 0x197431e83791616 0x72c55886810e4e))) (q (q (w 0x125c01241cb908a 0x3dc0e583cf1552 0x20405587af1616 0x22bc42283790eea) (w 0x15741ee80470ed2 0x105c10d875f007e 0x3cc3a541cb8ec6 0x86c3af83dd0396)) (q (w 0x12c413e41cb882e 0x961e784cb004a 0x72e0128beb0395 0x105c25c8f1517d1) (w 0x72c05687f484fb 0x31b40ab81ae8963 0x3294645890b0a1e 0x182c29589570596)))))) (q (q (q (q (q (w 0x340c6f98dff007e 0x12dc0b38dfd1a72 0x118c2348341092e 0x9f407389c507ba) (w 0x6be25884170396 0x2e0c10785890b71 0xe941b5836f1702 0xba4014823f00c6)) (q (w 0x5f43db8513138a 0x105c0e581af17d6 0x1d0c79187a6835f 0x3c8c3d941cb907a) (w 0x1caa13ec8490e9e 0x1df21d2c73716b6 0x1dca258c81d16b6 0x12c4791879b16b6))) (q (q (w 0x16b40e5827d074a 0xbcc0df8469007e 0x5cc53085670dea 0x945f58be902a2) (w 0x6bc23b85150a96 0x2b92012c41707ba 0x1c720d7c10f12e2 0x3244174427d8a56)) (q (w 0x22b2056c417015a 0x205c422882f1e6e 0x2dc49443a5915e 0x20bc3d7878d05de) (w 0x2de07988af102e 0x340a258c4b51a05 0x70c23bc54b08ee 0x2b401f84170a26)))) (q (q (q (w 0x2b423b803e896f 0x105c25b8be888ef 0x143e178831e896f 0x5e40b983dd037d) (w 0x2d6c3d341bf896e 0x1ebc2d485ad0f66 0x19c056803f0b82 0x105c0df846308d2)) (q (w 0x1e6c0b9877300c2 0x145625b817d02f2 0x5cc05683dd016d 0x12dc0df817902fa) (w 0xbbc55240ad804a 0x2cd43c38827112a 0x6bc24288e70a2e 0x5f40b98151021e))) (q (q (w 0x118c23484670772 0x297c0738515037e 0x12dc0308417015a 0x2d6c40d40b788ee) (w 0x2dc3bc8803101e 0x6fc05685a90b5a 0x1840be846308d2 0x9425b806702e6)) (q (w 0x12c401f4025882e 0x8040128de080c3 0x181c34d40ad804a 0x2de18d8a0f05e2) (w 0x1ecc44a81cf1091 0xcdc20285f6837f 0x5dc0b582f285e3 0x19c0548cd887bb))))) (q (q (q (q (w 0x19c05489b71be6 0xf7454d874e8153 0x329416582e11092 0x1e440bb883302a2) (w 0x2a6054881b02d6 0x3044a481e11189 0x8cc053862c87bb 0x105e04f862c880b)) (q (w 0xd5a135c12504d5 0xb221abc35500a6 0x25ec1cd44778102 0x12de02786568963) (w 0x14561be8ebd0c05 0x1b442608b9b0a7d 0x159e340868912ea 0xfa4006851b0959))) (q (q (w 0x4ec09c853f0a86 0x134336862f0da2 0x724537831b0c96 0x58c063404d81fa) (w 0x247429f8543001a 0x1864368813b034a 0x3607e81c90c5e 0x58c28d85dd1559)) (q (w 0x189c31486070756 0x4406f84af01d6 0x72409d813907da 0xf9c05b401185fa) (w 0x150c0b180150a36 0x1b540d2891d0a7e 0x4431586310c7a 0x19b450885f9063a)))) (q (q (q (w 0x3f4026800d0e26 0x2b2006c4f10392 0x13646a8011882a 0x387205bcc5d1abd) (w 0x9b40db40c78262 0xb1422380f509f6 0x31c0ef81bd0146 0x77c0e982e10efa)) (q (w 0x77c65140df818e 0x2ad416e8d3881d7 0x3ac41b83c1130e 0x77c0de80c701be) (w 0x3c1a063c1311e0e 0x2f143e140df8262 0x3924421847d170e 0x3cc0ef81311396))) (q (q (w 0x31c06f803f0b8a 0x357a063c1311c3a 0x2206fc9871c16 0x2ffc0de8147181a) (w 0x382c00440eb82ce 0x59c5ff81bd130e 0x3ac01f85c70e7a 0xcc2004c0c7060e)) (q (w 0x2ffc0de89cb028e 0x382c3e140eb82ce 0x2ffc0de80eb150a 0x261c0a389ca81d7) (w 0x78407581130f86 0xc1c5ff81670012 0x272a004c0c7037a 0x28c5d840eb9756))))))))) (q (q (q (q (q (q (q (q (w 0x4c63e485c7007e 0xfc2e386df0f01 0xc1c09881bd1756 0xc1c07581d9185a) (w 0x3ae0de8009018e 0x11f45e28b871519 0x256209cc0eb0012 0x32f46868d9713c6)) (q (w 0x1f0c10687d10412 0xf3c07381391b1a 0x2f1476d8c7d0772 0x29457c8b8708fa) (w 0xc1c00481bd01d6 0x319472740eb818e 0x3ac0048b8708fa 0x4ee04f8e688273))) (q (q (w 0x241708ceb1c9d 0x4e46e085c7007e 0xfc17084fb01d6 0x2409c8dc10b8e) (w 0x73c3cd413981d6 0x1dc72741c9903a 0x386c0de80d51dae 0x10dc5ff813b16ca)) (q (w 0x138c54f413b97fe 0xb1613b8d6e83a7 0x15f42f38b7f1cfd 0x258c38585f90bee) (w 0x2a0c01f42dd8436 0xf9e2b085e085fb 0x38121f4c0fd0c95 0xfb60cc8df70b86)))) (q (q (q (w 0x2a0a1f4c33b07d1 0x28f41ad44098812 0xbbc1f444ad921a 0x269448f8aec87d3) (w 0x2b0c35b829c895f 0x228c30c86d10472 0xd6a11cc51d0fc6 0x19b433d890d1a16)) (q (w 0x36c4797875a853b 0x1adc0d445619062 0x3a642a0869b089a 0x17d22c4c6190da2) (w 0x1a24389839d161e 0x18d400645898b12 0x59440e400d81fa 0xd418745b99076))) (q (q (w 0xb8409d430f8236 0x30dc50587d48277 0x2a8a2eecb19069e 0xcc265421f843e) (w 0xf2c0c540338516 0x140c5998a188517 0x59c4f98c548a07 0x6f40dc809d0242)) (q (w 0x27470e46278242 0x27609086271dfe 0x3702313c903007d 0x284314c03f0b8e) (w 0x67403d80d1013e 0x2ffc01a8e63037a 0x280204fc09d1e0e 0x1e40c58005079a))))) (q (q (q (q (w 0x389c068407b80f6 0x5240a780ef00f6 0x46c01a809f061e 0x6f47838e6317fe) (w 0x3934447407b813a 0x2860e48826813f 0x3c1a0e4c09d17fd 0x72604e81c9006a)) (q (w 0xb1c16482570529 0x135c0168f5504af 0x3bc2308dc11c4e 0x6f4187814f0292) (w 0x2ffc73181c900f6 0x46e04e8f070236 0x46c0a4c4f5086d 0x1ec04e8bff1e0e))) (q (q (w 0x1ec638827a80f7 0x10dc1ff409d9cc6 0xf46fa85850796 0xfa08dcbff1e0e) (w 0x2ffc08d85c70276 0x14c40ce852f1b82 0x2740128f07047e 0x276731807b04f6)) (q (w 0x15640cd80ed0535 0x1424267411b80ee 0x34406783ef0236 0x363c0ce818b007a) (w 0x6f403b80650826 0x9ec5ff8e631e0e 0x5cc13d40cf80f6 0x1ec731809d019e)))) (q (q (q (w 0xc1c67c89f2813b 0x1ec3ea87c303be 0x379470e40cf813a 0x274067891b037a) (w 0x25c54687d4819f 0x28b40b381170366 0x2740de807b019e 0x5bc5468bc2819f)) (q (w 0x1ec04e80cf02f2 0x45c5598f54813b 0x28b40b380a51b32 0x28b408b81bd0372) (w 0x4ee2e38d98819f 0x230a0a7c4db0995 0x15ca0b9c0cf037a 0x1ec0de81b903a2))) (q (q (w 0x45c45f8eb08337 0x107403d812e8367 0x22fc50e412f8766 0x6cc097819a8393) (w 0x33c36f8173013a 0x45c0638306825f 0x127c096417382e6 0x1ec0978173087a)) (q (w 0x29477f412d819e 0x4bc36f81b2825f 0x35412c8042825f 0x5ac039404381a2) (w 0x392c21f804280e7 0x25c03b80730a66 0x1ec0de81170366 0x33c0de81c88087)))))) (q (q (q (q (q (w 0x10f42e387c880e7 0x2acc01f812f00f6 0x274096804300e6 0x33c0de88c3019e) (w 0x37b403d8a968087 0x10c70e8117037a 0x34ac01f4043819e 0x33e1d9849c80e7)) (q (w 0x15ec077855904f5 0x398c03d80cf0316 0x33e783811d17fe 0x2b9c03389b71ea9) (w 0x370404e80cf04f6 0x10c1f7807b07b2 0x4b62df8dc0819f 0x15c45af412f8086))) (q (q (w 0x11040978e4115fe 0x47406784d3033a 0xf64021809d1e0e 0x3c1a067c3ef00f6) (w 0x27e2097cbff0292 0x186c38d85011e1a 0x179c2f187070e4e 0xde4269848505de)) (q (w 0x1e9c33a85008293 0xbbc51081390cd2 0x2840a480f7066e 0x6fc180809d1c86) (w 0x1ec1ec86ed0086 0x10c067812f07de 0x33c2df8e40819f 0x4ba067c0431b82)))) (q (q (q (w 0xdc44d0412f8086 0xb0c02d821d0d62 0x10dc17083010966 0x1e9c4db80f902ca) (w 0x9dc04c84d7099e 0x27c720803f0272 0x6f42e185bf0b8e 0x27472180a11e0e)) (q (w 0x1dc09780cf1b82 0x2ffc731807b04f6 0x4e472b405b8086 0x16c41e80f5019f) (w 0x10c23e8bfe80b7 0xcf401f405b80b6 0xcb42dd86b081f3 0x390463a827a825f))) (q (q (w 0x16c5ff807b0b7a 0x27a0a4c043013e 0x5240218dc10b86 0x344573811a8293) (w 0x390206cc07701b2 0x17842df85450b46 0x15f42f9870b0e4e 0xbbc17084db0bb6)) (q (w 0x70c6e08a830602 0x3d5437681bf0bce 0x16fc2da8e408237 0x98403f803e82e7) (w 0x1bb42f38b050b8e 0x9ec05081bf17fe 0x132c28b8dc100f6 0x390c0b280430292))))) (q (q (q (q (w 0x2740df80a106f2 0x4e44df407f8086 0x524265807f0f4e 0x33c41e407f8086) (w 0x524265807f019f 0x36409e84d280ff 0xb847aa40d9893a 0x3560cb8ae701aa)) (q (w 0x6f406a80ef01b1 0x132c6e0805b013a 0x1ec13d80770292 0x1fc0218bff1cc6) (w 0x276170803e80ff 0x9ec14c80990c51 0x2660218bff00f6 0x398c03b809b0889))) (q (q (w 0xdb408d409b97fe 0x5040a281730136 0x1ff40688dc1027e 0x9ec0c580770132) (w 0x13dc7318bff0142 0x1ec0de807f09ea 0x5242ae805b0086 0x652021c0431e0e)) (q (w 0x304202dc0ed0716 0x9ec0b8826f08f2 0x1ec10a820f071a 0x11fa03fce630086) (w 0xec0de819d05ca 0x2ffc783807f000e 0x5c458e40999cc6 0x2dca04dc0431cc6)))) (q (q (q (w 0x1fc003809b023a 0x2640de8f0717fe 0x3c1c731817100b6 0x27ba04cc1bd0086) (w 0x1c01d809905ca 0x10c0de817100b6 0x1fc5ff8e631e0e 0x9ea003c07b04f6)) (q (w 0x398c5ff800700ee 0x1d4c0da400780f6 0x28b40b381170bba 0x10c003807b037a) (w 0x230c0ef8a1c8077 0xec73783071c3a 0x1e0de8043000e 0x8046af8bc9181d))) (q (q (w 0x2c6436f81311632 0x2f3201dc56303ca 0x30b472e404387aa 0x392472281d90f1a) (w 0x25b202dc8451c82 0x11a429b84650772 0x130c1f0854280f7 0x1fe29485470e32)) (q (w 0x258c3328015063d 0x18da00ac10f0c7a 0x19bc18d40998da2 0x3462f388ae8137) (w 0x35634288c90bee 0x121438582e70ea1 0x5d463c85f706d2 0x36844e383a50bce))))))) (q (q (q (q (q (q (w 0x3545768371115e 0x211402d85170626 0x22245c7887c81ab 0xfa06cc7851076) (w 0x9a401f411785b6 0x28a46838bd28237 0x4e60fb88868263 0x1baa046c08d1079)) (q (w 0x264336413d8a3a 0x2667798a210896 0xfa09fcc17007d 0x37743cd414189b2) (w 0x645888394828b 0x25d428e848d0bce 0x5266fd86c90e4e 0x5340d4844d0a85))) (q (q (w 0xbc4260417391b2 0x656464866b12de 0x272a0cbcd631049 0xc720cdc03f057a) (w 0x65c41341b3843a 0x70e62f803e832f 0x14f20e4c8cd10f9 0x54455041d98726)) (q (w 0x81c1ba8e6683ef 0x6a4086860f0c0e 0x1b543458645133a 0x1bdc2a1815d02c2) (w 0x20441ae873508de 0x207212cc8090f72 0x43c411882102e6 0x5343398ac682e7)))) (q (q (q (w 0x9a645b8ddc829b 0x4e20cbc823032d 0x3a7c09cc96f032a 0x9a4323426f92de) (w 0x17e446f8bb884d3 0x43c4bf42958afa 0x12241bc87c08533 0xa6e27185e70292)) (q (w 0x205a15ec10f1b85 0xb6c4cc42c38b7a 0xb6e2f389ea8593 0x2a0a0a2cf370289) (w 0xed4419425784ae 0xb9641388251046 0x200c4c082591031 0x1d3212cc0e7100a))) (q (q (w 0xbc641887b11526 0x8fc2a0803d1b09 0x3c72187c1e90a2e 0x74c743431b924a) (w 0x63411241d388de 0xc7e7498664831b 0x95e119840904ad 0x206445883791349)) (q (w 0x3dc504433d908e 0xe563a38d1106db 0x7341d2c0f716bd 0x1efa0e6c2330e6e) (w 0x73417084fb19d6 0x209c41788330a3a 0x224c3ab8448879b 0xf8608e8b5e87b3))))) (q (q (q (q (w 0x1d3c6b0840310f6 0x5941ec8447112a 0xd94378850087df 0xd96460863f0cea) (w 0xb9c1d18ae110f5 0xe641ce835b06ea 0x2cb4160832d04c2 0xfbc56182e119d6)) (q (w 0x1b241b288950fc6 0x18f433a88c90d02 0x1574460863f0c82 0x5941ec82330002) (w 0x16fc2e3803f079a 0x171c01f8233074a 0x39946d08448874b 0x111c1e68165074a))) (q (q (w 0xe962e3803f0b7e 0x58c27784eb0b11 0x112437583810706 0x20cc2f3851d0e3a) (w 0x207441888031dca 0x157441388290f7a 0x2ee4121818c879b 0x8e4344866d073a)) (q (w 0x12bc325837506e6 0x228c40d82ef066e 0x171c224851d0fc6 0xde4257423982ca) (w 0x8e444a880f07df 0x1474224423982ca 0xf6411c883d1092 0x15741d283cd02ca)))) (q (q (q (w 0xb0464e829e8473 0xb841198249165a 0x11442278eb2853f 0xc0408785f10a0e) (w 0x1bb42468165053e 0x39c5ff8f070142 0x111c0d08239000e 0xd9211cc5c7007e)) (q (w 0xd960b2837906da 0x5ce413817301cd 0x1d9461f83450df5 0x11dc491436d910e) (w 0x7fc16580f704ee 0x241c6778b2d1506 0xe521d2c2331b5a 0x18f44c2852d0312))) (q (q (w 0x1a0434184f309da 0xdb41a28b6d12d2 0x179c1bc83a50eca 0x21fc11987291112) (w 0x14b20c4c887104a 0x261421482930a8e 0x42c25783eb094e 0x285c4b4871d0d06)) (q (w 0x179c79b8ef706f2 0x62440683371112 0x221c412887f0f9e 0xe960d08e42872b) (w 0x8e441d8e59072a 0x8e622385c7007e 0x21a44048f3710d5 0x36ba1cac8371042)))))) (q (q (q (q (q (w 0x59471143cd87c2 0xcdc7a743d9891a 0xf864c084e305de 0x2b4a1ffc7e708c9) (w 0x183c733899d06ea 0x1b54041868b0c0e 0x11a423e8ac70e6a 0x4341ec808107fe)) (q (w 0x203c40887b9020e 0x6841f082bd1b86 0x2022041c48d02ca 0x66c1bc8365095e) (w 0x20842cd886910d6 0x1922083c1a1106e 0x60c1a1819d0846 0x122414886eb0702))) (q (q (w 0x136c41383b50a3a 0x162c41887bd0996 0x208c28e80188307 0x60c07387bd104e) (w 0x20c42f3855d0b16 0x14742c78eaa8307 0x208c17283b901ce 0x8cc7568535104e)) (q (w 0x60c10d882f01e6 0x207441888330bce 0xfa0c1c239020e 0x22c40cdcd7906ca) (w 0x10d45504291908e 0x1f9215ec46908fa 0xd943948dc70812 0x8cc75689af1eb6)))) (q (q (q (w 0x31544ac42e5879e 0x35e415e84651d2a 0x5940d082e5007e 0xb9626584db079e) (w 0xb941f0c19b1129 0x2e1c7518aa885cb 0x330c2ec8739090a 0xb94000883d1092)) (q (w 0xb9626584db02ca 0x95c15ec2bd007d 0x370c04080f707fe 0x59427183d90536) (w 0xf8441e4403891a 0x162c17280e70806 0x21140cd88ae85cb 0xb1c04083d88337))) (q (q (w 0x175444a836101ce 0x8cc1b286c50a6a 0x66c2e080f30002 0x60c14882e50436) (w 0x209a0c1c239020e 0x20c426584db027a 0x39c0878196827b 0x3b9441985e7027a)) (q (w 0x8e408388311006 0x20430e413d8306 0x186448088c11452 0x59440c833d0cf6) (w 0x6741a088ea832f 0xa463b8819b89ea 0xa441f7819b0eb9 0x132c1e7805d07d2))))) (q (q (q (q (w 0x201409888488337 0x2432041c0e70106 0x1c52098c33705ba 0xcc2f9808111e6) (w 0x4c4424875d0bce 0x14d45bf821d0afa 0x17410d82ef07d2 0x20c265819b09b6)) (q (w 0x60c09e8165032e 0x14d2083c239020e 0xcb437d413183f6 0x39c2ea8643165a) (w 0x62410d85350d8a 0x209444483790466 0x2ec475413d910e 0xdb4019819d09ea))) (q (q (w 0x2ee26583cf10fa 0xcb474a8d1d1ae1 0x1ed20c1c3790df6 0x32340ff80ed1e82) (w 0x1f420c4c32517ea 0xf4c0c48a8f1716 0x375c3c2836d0306 0xcb443e8adf0a2e)) (q (w 0x2ec07386430df6 0x60e4128379110e 0x2b1c3a087f30da9 0x21f40c1846908fa) (w 0x2ec073803f110e 0x2ee0d0882506f2 0x4f405d80f31109 0x20ec11c885d1112)))) (q (q (q (w 0x87414a40bb820e 0x132c29a8b7f09b6 0x1bec0a7886c827b 0x217444483791dee) (w 0x203419b88250472 0x41c41d88870176 0x41e0d08dc08177 0x31940a7cb8704f5)) (q (w 0x73c20289df08fa 0x8e408381a117fe 0x14546ea41838176 0xbb430d85f70be6) (w 0x140c361870b0e36 0x147427189ad0df2 0x39c2468da9107a 0x179c41f87c1000e))) (q (q (w 0x16e440e88471092 0x2ffc23e83a50306 0x8e408383130342 0xde416d41838176) (w 0x28437681bf0392 0x73c00380e70342 0x2ec0c18301074a 0x2041dc8eb28313)) (q (w 0x321c200846308be 0x16e440e88470be2 0x11f41d2848d0312 0x6845ff8239020e) (w 0x39c0c18301021e 0xe3a05dc0bb000e 0x11f405382e1162e 0x136c26588228307)))))))) (q (q (q (q (q (q (w 0x65e0408aa08313 0x136c27184cb01cd 0x6c625081b08337 0x132c01984db032d) (w 0x8e63098718832f 0x1dc74e8bdd098d 0x26dc12b82d900ce 0x29c11982c71206)) (q (w 0x1de1198b5e80cf 0x31cc20d85170cf9 0x150213dc0bf00c6 0x10da14ac46b0a52) (w 0x7a403c8b171b1e 0x1c8c368830e80f3 0x2fc02c827b18e6 0xfd4208819c80b3))) (q (q (w 0xf6076803d0296 0x105c67581fd0581 0x52e1708233017f 0x38c43648db10a85) (w 0x6a40e98c730c7a 0x145c29580f70ef6 0x73403b808908de 0x73641888210e6e)) (q (w 0x20cc0e682e1017d 0x209c2e3803f0466 0xe6205fc0bb1042 0x248c34082cb033e) (w 0x22c474383790c7a 0x67e434874d078a 0x1b2408e88a70a85 0x3a1c0e9863d01ce)))) (q (q (q (w 0x21ac44a874f1292 0xa4c2a341cd81ee 0x1cbc3a281a51586 0x22431e86d10a82) (w 0x1a04344844d0126 0x74e1bc8b6f1246 0xb14040802b1761 0x17542e78923136a)) (q (w 0x7341bc8cc90596 0x8cc03b80f7033e 0x5c307419f8342 0xd4c0fc82b70db6) (w 0x144424285e30bbe 0x26144fc8517039b 0x5840ae865d0e4e 0x2c2c340868302a2))) (q (q (w 0x21ac1bc8ab11e46 0x21a439e82d11cf2 0xfc2e3808b0f8e 0x162c2ae81a1033e) (w 0xd520cfc0bf0176 0x18f447081a900aa 0x67a02ac3990d02 0x5740e6414b8296)) (q (w 0x69c491815102c2 0x1c9c32e863d0b16 0x14e20e6c39b0d02 0xa4c36e86af00fe) (w 0x24415983590346 0x180428b8527039a 0x25d439389850da2 0x1a04341868911c2))))) (q (q (q (q (w 0xde42c584fd0736 0x180430b8eec8123 0x18f44c286810bfe 0xf43fd41cd8c7e) (w 0x16407380791a02 0x9240f4800b021a 0x1b4c19687610c1e 0x68430b8b6d1a6a)) (q (w 0xde43e38861007e 0x3bb2005c0f70596 0xd542ff860105da 0x1a0434188e1130a) (w 0x5840ae8c010016 0x7340d381a902a2 0xb3c16682af0552 0x39e443583790122))) (q (q (w 0x21843e3886910be 0x67c0a5803f0b8e 0x162c2ae81a1017e 0x10044a9400b8176) (w 0x1b441dc854108aa 0x1a2451784d70d46 0x27341ce80f70d02 0x150446985f4807b)) (q (w 0x13bc1c0873f161e 0x1a9c372405991ae 0x285c38e80bf8b06 0xf416982d500b2) (w 0x235c0b984db09de 0x2ec2ae88330bce 0x200c41887bd1052 0x208423780891dca)))) (q (q (q (w 0xf60058737104e 0x1d20a5c10b0c1d 0x30c14a8621050e 0x188c36886b706aa) (w 0x1a1c344816111c2 0x2dbc17889230d02 0xbbc23781c106f2 0x20643a683c51162)) (q (w 0x150203ac1a10fbe 0x1b4434c80c30862 0x13bc27582930c46 0xf7408586870d12) (w 0xcdc18189cd073a 0x1f8c451874f1292 0x1b6c29c40c39036 0x1a5c10186ab0d1e))) (q (q (w 0x154c18683ab0d32 0xa5456181610a4e 0x1b440d389f90bfe 0x1a2431e8727130a) (w 0x179c5b786810d06 0x74a061c0c306f2 0xd7471d83ef0346 0x1d60d080750186)) (q (w 0xd5c061c15d0295 0x3bdc1bc869511c2 0x21ac34082ef07de 0x21a41ca88091d9e) (w 0x13f42ae80750f8e 0x1adc04240758176 0xcbc33d860d0c32 0x52e16a82d303b2)))))) (q (q (q (w 0x9940cfc60f0cb1 0x24840e9c10b0383 0x5840ae814b1dee 0x22c417782d305e2) (w 0x1f7c40c874d078a 0x8920a5c1a1113e 0x80e32a8a7113fe 0x1bdc26d8a2f12b1)) (q (w 0x80c307804702c2 0x39c07b81050216 0xb4c16a8c07152a 0x228c3a782ef066e) (w 0x9962ae881b0fc6 0xf2c11f8c730f75 0x1bea13dc4d7145e 0x9ec12c8981067e))) (q (w 0x3a1c74d80f70ef2 0x1cd416982d5039a 0x162c05d87b900ba 0x179c01e83790016) (w 0x4b3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(2,98967590600839),(3,1761313),(4,9664471073),(5,581901641531107802546130124831),(6,20106601917395091675351671446889029657),(7,170157800778035604002375252347094693044241),(8,129207314800774),(9,309515236545769524621889232925),(10,124824800856404757194203143),(12,17614339990117884059277381986131656736),(13,102816082419832),(14,963884132261617799),(15,932347938948333688),(16,708172734943746126729409986591),(18,14698537099),(20,14161666199),(24,12215115830),(25,1040449725315358862),(28,113811735502881),(29,118208171581585),(30,4766938247422834942817514260004895),(31,1425454),(32,1035928528602734689),(33,1040451375119646855),(34,69823398970913880206139424),(36,792729752825061391),(37,4649849668905177246855952763819621033412083729),(38,129207314809039),(42,314451316674933351170964497724769973821454),(44,766338323979404698059998567592840815534500389121257914400),(45,128649974784033),(46,14564114486),(47,96768164454446),(48,8486520207832595775662),(51,318542681237324909827073256772661297782929),(53,1693471115756503096),(54,15705358542),(55,37782916774043986778521632),(56,12618117929805699014681),(57,93469159858222),(58,21102727118920683382761057137201198207166478286879),(59,1040433780786323606),(60,66195071904500264981373070),(61,34396654733286895105354314487809105942),(63,67797768039999964398932169738355474454),(65,529900905440467643133543579679),(66,963203790936997240536834424849),(69,927828394320977935),(70,1058445978594639936),(72,175867882701269688728060961199657764337649397589606431),(76,16118674516362671603517557238237700118),(77,1950089428668399638),(78,11879456814),(79,126454441230369),(80,102265185058849),(84,788217356367257724),(86,1058466322848497798),(91,62568368277671967506677898),(93,127008224264223),(94,8523206506205282558087),(95,309516747887696157072658333736),(97,1002749265506292325988241170442),(99,6509830169),(100,7859263322892843270280),(101,8671005642625087955083),(102,116562125316231),(103,127007417958433),(104,128650981580906),(105,70730204160225930347012234),(106,579392512302747955108801609783),(108,981870486714253360),(109,12765849526525684760635),(110,129206509478086),(111,7637740264422146023577),(112,58654213782778251633642296189116481565),(114,986376289995956359),(115,1753174),(116,8523359635189951356974),(117,1058472916696178721),(120,66498779238556251163148428),(121,1425515),(122,15436726336),(124,113810863169582),(131,113254932422687),(139,11879686190),(141,102815948431406),(147,70730204160229230425260170),(149,12987489691780497276944),(150,113260301738017),(151,968371786687971385),(152,8523413693780991230086),(154,3166841946426044148029137236295895989476368410),(155,1277980),(156,127247485691220458329268246),(157,113260167028769),(158,571996610391686176894152540215),(159,96720965417101575888158752),(160,1058448727105191982),(161,788217356501565579),(162,435600479280990322611738818990461361061918),(163,788217356501590155),(164,20771641868173960503573341986724528160),(165,18818907797688330076343559975448902528710125813791),(166,2454411749009051605876224420995094),(167,8670902046637505429537),(169,37781330205425513064038426),(170,936862535235526815),(173,981870488727281691),(179,10470162465),(180,222846737750257574251306500102),(185,64685132245642449401413663),(191,66499000662538279307149450),(193,70729798219253672662245521),(194,963884131992813632),(195,118211392708743),(196,1040445325859037242),(197,14228750536),(198,421967084667289578646179748031015021772834),(199,299610809168213914324107051039),(200,581898013425370781073156456587),(201,995399433578709153),(202,127243907022870158676254742),(203,4685768995227984887086783052111898),(204,981897974974750798),(205,1040445321497026649),(206,119311441690777),(207,1346594981489491974),(213,8670987648568080588967),(214,12986944725439192760337),(215,26297162157928485549760538),(216,8671010159970490048597),(217,1396207697464320022),(223,10604216353),(224,262457192598933338477446643718),(225,1058470170803527726),(226,777520042916281023267550462007),(227,128658296987782),(228,981886979790856219),(229,47757882969449633482539034),(230,390664928867130291536367067595805743661088),(232,96217938911265),(233,17613386590582119542692636629502410762),(234,1010265462141132823407404638240),(235,8670987643072133259441),(236,6368939089060496846576744915148846),(237,29079742750146929419105613692732178458),(238,529884280459922632698105167897),(245,37783396411922746649837600),(246,11584848044704326213661),(248,9262120995),(251,46849454574777929994330126),(252,194620672491619),(253,11208310918),(254,11476746374),(255,12013617286),(256,15234842758),(257,4504915244383115606341173998661365337778618402),(259,14905419600110310195234),(260,11342528646),(261,11610964102),(262,12147835014),(264,130872714015360478022664247),(265,968376186748395655),(267,981902930159788167),(268,571993588077132682360985305223),(269,1917155),(271,33800682143498843775908235369592869467923790790690),(274,767611684168065468537604784168),(275,100617059385513),(276,932341891634372743),(277,8080511661237051899962),(278,8634008573885799587975),(284,2028481147634597968364542093492258),(285,128658296782878),(286,1035919732711039073),(287,121510733349021),(292,1040432130579177617),(294,100063947694134),(295,7932888173449789522070),(296,8375664084311025746090),(297,2454458790730544387276827103854623),(299,1040432130981806222),(300,1440718681954493673369041399864871249423053973788205244430),(301,8671010148973494280327),(302,83567246057496),(303,12987543773460409483296),(305,8633913962000344662043),(306,1416162081483551894875357535989988407989981829568934436878),(307,10994736881380184383498),(308,4766829299326549916224033975959583),(309,968387731620216967),(310,770202957992124550),(311,127247486258674562610159638),(317,4766938251352950981029383269171254),(318,309520072249075010235386822685),(319,1053937981860438154),(320,579425459257975626493840007265),(325,1040449725651321031),(326,126035128903319903525101618),(328,71032398757675186586091544),(329,15089702383366206349318),(330,12987070831176561827872),(331,8633918497494601515146),(332,11437373171306787553311),(333,2535600813986079163033304863039520),(334,8681307118151712408278467210526746),(335,69823362217050522824941713),(336,129206173802669),(337,1058448728380383377),(339,777520038636113978410867761199),(341,3288653839),(348,55314887182995331629629578),(350,4239536166932311648702977339023386),(351,4766911016672049768654339180806282),(353,128655075106870),(356,1035930730847658157),(363,247603725700719154157431570448),(369,127008761045127),(372,986402131404865678),(377,12483526717),(379,12215287987),(380,126457662865432),(381,299610809352780439751368302624),(382,1040432681274490926),(384,12214255649),(385,19647110820264355939172366),(386,98968060395688),(387,10200817688),(388,1062978719843835950),(389,32947139636544433706827810),(390,4021867635813772754988),(392,8597025012095827361942),(394,96218878566539),(397,309521583812322030925807845408),(399,26296202859673312393682958),(400,8523382168583801094294),(408,6457081089160165539904),(414,1414230346606010394),(416,14228791503),(419,2028399433919380983149711151349784),(422,100615985381510),(424,106390084357094681826557981),(427,1414163272303001611),(430,7600878292668978028559),(431,1058448728984494237),(432,14362312793),(438,539787800921694072838285656096),(447,986402129592967232),(455,70729798219254223424815249),(458,11806844050964147191840),(463,788217356501598353),(464,8670816494188309463174),(465,7626485623293390492850671692644386),(467,932332544376094766),(468,1058466873409265803),(469,1805998431794724936),(471,842273747646120104),(472,1058472920723677391),(474,37783211994024354503131168),(475,8523238036351483216022),(477,36573585072016539659739153),(479,15703998511),(480,8670902055984361103424),(481,71032472508611137922777223),(484,8486434621845811880075),(486,532376483435436717026858180686),(491,968361341193633912),(493,69521130730605173451858054),(494,510068776465049429567603081233),(495,98967590625448),(499,13651113089833116254247),(502,1035947774887862365),(503,37783396267789414484410394),(504,1058466323519627468),(505,1040449724912812182),(506,986399382491603098),(507,1012672734756945604285275889698),(508,571996610391542082602971701303),(509,455612715245090992391564951686),(510,126456051449903),(511,515045623493168444301780860954),(515,128655074705455),(518,716157013214765191),(519,8670956116774760267930),(523,96218408689799),(527,8634062632476034154634),(528,8523382164185217736858),(534,128658297241686),(537,85768417288256),(539,14228791441),(540,810744151738220686),(541,56221765749391227049426976),(545,128656686399546),(553,69521130658506892114133023),(555,8080516178031825715357),(556,8670956116774760177821),(557,1035913683047817277),(576,98967590600871),(577,6899906540717217235110),(579,765697708895248445),(580,37783211944481459865616416),(583,14942272545964605792262),(584,1040455772629557383),(586,916177786918906049288787607570),(588,1058466322848104590),(589,69823804979453883109982376),(593,2028471242300489109506482273075206),(594,57491484122092335728539755907505143818),(597,36573843362474465589395478),(598,52178486814857015110190098567072727066),(599,36572404390320531703070746),(600,19647258443769187041280026),(602,8670987648569691291822),(603,262473513392659557448776220687),(607,8523364149784896331926),(612,968361341395017863),(613,127008090284239),(614,968361341193633916),(623,14942407690241203429452),(628,6862873374452841963543),(636,849264650346164774728439889952),(637,1040428282691068039),(640,94905288935630121780789279),(641,37783396389404198421544986),(645,127007485976711),(647,1396146123604934675),(650,114859537981668596111482906),(662,63140865400595676616466453327700787228),(666,1040455773166624934),(668,7505368117057443985594019069214804),(669,14905428604010761609222),(675,15053106169082507141192),(676,1058442130840871051),(677,1884387),(678,123617277192009961460531234),(683,968390481808662663),(685,968387730009669767),(688,460559638075388343017011601440),(691,794823699591872109683300106262),(693,29319845736440270149992480),(694,8486150848332190588975),(695,9664659489),(710,1860019085455581222),(713,8080642278820653785222),(714,1058470171138973835),(715,123617129618052973334986786),(716,126454440779806),(718,117651435413527),(719,11806713413031996907552),(723,986384536400289931),(729,9262121080),(731,129206173671594),(732,981886977643372571),(740,1044962121035997319),(741,1040451375120113814),(745,114363102060679),(759,716158662817661048),(765,1040449725315268631),(770,27808651527870649867649038),(771,1751918947952836614),(772,129204361584779),(773,15705358432),(774,14315123789751604543522),(775,1823976541990764550),(776,1841990940500246534),(777,15089887040847405711394),(778,1589839396059447356),(779,11806479223652350337056),(780,3514655),(781,3547451),(783,160949132097927575430135726094),(785,3481873),(786,1058448728514551943),(787,8633913987295756763182),(790,96218408689806),(793,113643491624268673533354039),(795,12986944724889504055321),(796,3514653),(797,117269494144196338226946082),(798,3383583),(801,119852807954519),(802,3547423),(804,32947139636544433371283490),(805,16926990841650492131721238),(806,1769969634775760968),(807,1837526379173314600),(808,819754099772031030),(809,708154901664426648692720926751),(811,262473513392659557448776220682),(813,170158797597620390137328398109107162447898),(814,3383599),(815,29319808829428677921341469),(816,29318849468124207614500886),(817,1058472370967634059),(818,10551929453568162258958),(819,19647221536770239666298902),(821,3449143),(823,3547447),(824,788217906391654539),(826,3416379),(831,309514329630138468605683499040),(837,3547457),(838,3187043),(840,1765469334891249710),(841,113652309244507546731610189),(842,1819512530419695662),(843,1824012830304206920),(845,1747451636638908488),(846,262473514573395310948597170186),(847,1058442131310518414),(848,299613227610234533879222730786),(849,3383631),(850,3481935),(851,14942425704640249831496),(852,3187027),(854,37783211944482009621430304),(856,12214599737),(857,14942074387581001416719),(858,29319845736440270485192726),(859,14351814606019314769930),(861,539804121272684916643828531232),(863,34712057819312087065533747433459632737751801389090),(864,3514715),(866,1044962122311065775),(867,86870680715294),(871,126457662898204),(872,3514721),(873,122105197422654854925770786),(875,126453099315302),(876,37783211994004011390222378),(879,87421711687819),(880,1414215499172503594),(881,128652122570858),(884,13651572465790865825842),(885,36574286124867380446691360),(886,10604183585),(887,127008761258150),(889,64685206127272410331078795),(892,124829265653040831970082903),(893,37783396371375504784556064),(894,1418687215110324256),(895,932345739992227975),(896,3416435),(897,3449203),(900,203424282624101),(903,118210050777247),(904,7707625169460216035147098670899272),(907,11806208973589243494429),(908,15052993577442018517068),(910,37783211921949166198521888),(911,14315123814493300858897),(915,3383667),(916,129204361732262),(920,113809185431598),(921,47688082829932397421023843468236267546),(937,842258351462817825),(938,83572145831960),(939,14630715485),(940,837770146072289326),(955,15705358456),(961,436943330768311068062866956005191537016864),(986,1058460275534053515),(989,100064820248630),(991,102263843504186),(993,9262121024),(994,1040455772629491847),(996,113258959781966),(997,129207314784426),(1000,119856029548634),(1002,9262121056),(1006,1040449725315334227),(1010,98967590600828),(1012,542278793642921171429886263318),(1013,711652310518538270),(1015,981863890114289680),(1016,824246153520562329),(1020,36574286156395326617550880),(1023,126456119214177),(1024,27808651550416138681237526),(1029,1445724207648178236),(1041,117660227149882),(1056,36573585121568231732281373),(1084,119854821253149),(1106,69823804974949733793915039),(1116,19647258430245742634549270),(1117,126454038577241),(1118,11437373169657520209951),(1124,3449209),(1125,36574286156377732552261664),(1128,26599578134303431016497166),(1130,1058466322915647623),(1131,36574286124865180886564896),(1133,2892063),(1136,3383611),(1137,2892091),(1138,36574286084320138245832736),(1139,1058466873409683663),(1140,1059731987518848873676346228762),(1144,129207784562893),(1148,3394610784962370650134),(1150,3732416480631746550397719739105311),(1151,1040450275608043655),(1152,10551947470165694996494),(1153,8633913992245169733770),(1155,837770147750158471),(1156,1044962120431952007),(1157,968374535870169230),(1158,11437526296992653131814),(1159,129207784661197),(1160,11806479192865622130736),(1162,83572547919905),(1167,2629947),(1168,309514328670813196232205615135),(1169,19647258394216945615552526),(1171,36573363742594709521121305),(1172,37781108803955435071840270),(1173,203423812059234),(1174,11437733493362508881970),(1175,932341340871843994),(1176,117657006293078),(1177,71032730812578761746538634),(1178,716150964826898478),(1179,37783396371375504717447200),(1180,824254950284402785),(1181,8670956121173276352647),(1185,37783396389389902958297117),(1186,309520072249192106574746091552),(1188,927820696397815889),(1189,3383643),(1190,71032029764229323174502559),(1191,102265050841121),(1194,47152719195977302779027515),(1195,29319845686888028321480733),(1196,9262121084),(1197,6862904954082770862138),(1198,32040297801453765893636102),(1199,1040449725382910154),(1200,716150964826669134),(1201,3383607),(1202,36574286156372784414244886),(1203,1414215499172503607),(1205,2629943),(1207,3449175),(1210,3383639),(1216,117659958714422),(1218,3416445),(1219,932333094467510411),(1220,932347937941610635),(1223,788217906391629963),(1224,217903744039531901117022855194),(1225,29319845722916825407553568),(1226,127007486197961),(1233,62266394847470969388761120),(1234,1414163272303042586),(1235,3416411),(1238,1558296054712688666),(1241,29319808824933322819051542),(1244,29319845722916825340444701),(1245,126457662914590),(1246,1035947767908458579),(1247,128656686170142),(1248,85766269542459),(1249,8486340029205837258813),(1250,118211393175753),(1252,13824950319),(1254,19647110820264355939139598),(1255,1878034033922203674),(1257,981870487116439579),(1259,37783396411922196961099808),(1261,7932942225441410826304),(1262,15704260655),(1263,15704899680),(1264,14631010397),(1267,1040445877024571527),(1270,8634058125027579117706),(1272,176479401689170),(1273,986375740105891990),(1274,968361341596418201),(1276,1711436585998450748),(1277,37783211921949165929889821),(1278,968361340321185846),(1281,8671005660219421614219),(1282,102816753819802),(1283,37783396497499936803749944),(1286,1693481561385541688),(1289,10604159006),(1290,128649974456375),(1291,36574286156377732552253472),(1292,1666400589724663858),(1293,571996609764109550677930729494),(1295,986400482137440410),(1296,1396148323836420118),(1297,83567246254135),(1298,19647258443765338347929626),(1302,10470228001),(1304,932333094467453063),(1305,7626636658930023393472725274656822),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,96718529974000387191210001),(1311,968388282986668167),(1312,819742001720664094),(1314,11437819095289862340630),(1315,96218677321870),(1316,113812943519879),(1317,113257818792014),(1318,113810124955694),(1319,1058466323049865370),(1320,1040455769877454919),(1321,12215058489),(1322,932336942758183047),(1323,15436726392),(1324,8486484176836486152326),(1325,711652308370792478),(1326,29622040279825436851494950),(1328,114363102093451),(1330,309521583221999196218746953783),(1334,936862535503962271),(1339,981902930159517831),(1340,842273197621764235),(1345,1040432681274695830),(1351,15235342503),(1354,16926990841650492131688462),(1355,79174099320865),(1365,12765709902292852490266),(1366,29319845736440270149648410),(1368,96718677547955175890878481),(1372,26296202859679909463449626),(1373,29319698112917294823981078),(1374,26599578080272879938953242),(1376,127008761110697),(1377,12987052816778052313120),(1379,12987052816778589241376),(1380,896312544523829383),(1382,15975443353523779272733),(1383,4612122915974116999197),(1386,113813010128967),(1389,12618009845614806229017),(1390,37783396384886302861164573),(1391,37783396411922746716946464),(1393,1040445326933483655),(1394,10551929453568162258970),(1396,8670811987840037240971),(1398,11806461178467179749408),(1402,1053968767111405629),(1403,12765561280205473407007),(1404,824246703410585742),(1405,932333094467453073),(1406,4462635249165255837419295248351370),(1410,37783211921946417352228890),(1412,96768768688283),(1417,66195625441946408410243206),(1422,102816552403098),(1424,8486322025257252274310),(1425,309521583406471141105561198624),(1427,932345738918355079),(1428,269902967976462551764787347462),(1432,10552235715936553009183),(1437,113813011112134),(1439,203424885522482),(1440,972895730905047175),(1445,1058449279075721355),(1446,66497856869815823421882521),(1447,127008761372873),(1448,126456051654710),(1452,1040450275608092807),(1455,102266863665302),(1456,1040433780786118791),(1457,1040433780786192519),(1460,1040450275608289415),(1461,990912328907784394),(1462,11806479192865622130720),(1463,11806479192865622065184),(1467,309514329630174497402702397472),(1469,120410079993883),(1471,1044962122311327951),(1475,129206508986507),(1479,4612122915974116933661),(1484,128656686366774),(1486,113261911916591),(1488,8633913992245169840270),(1493,788217906391621777),(1495,842273197621723275),(1496,96216798019718),(1500,1396148323836420134),(1501,968370137890807943),(1508,69823804979453883109982342),(1509,1058470171944542378),(1510,119861197455510),(1511,129206643671210),(1512,66499000662499789755531306),(1513,111830250545357214578073655),(1519,8486340044054076768399),(1524,120410886193306),(1526,4612231004014038671389),(1528,1040432681274564746),(1535,10604380193),(1538,129207784399021),(1539,26296202859679909463449614),(1541,788217906391597191),(1542,788217906391621767),(1545,102816082649222),(1546,1058449279075737739),(1550,98967590600768),(1557,102816753819818),(1558,87421443252359),(1563,716157561896435770),(1564,837770147750133895),(1565,15436054575),(1568,981886983817895994),(1571,968370137823658119),(1572,968374535870038150),(1575,968374535870095503),(1578,119861197004935),(1579,648584323549241423),(1581,6862837367098044964922),(1586,1040445877024596103),(1587,788216805940387870),(1589,810745251451093022),(1593,1058466873409249419),(1595,101167352037399),(1597,981871586695684126),(1598,1058466322915647630),(1599,10201276503),(1602,986380138286637190),(1603,1558295504688332826),(1604,14362542169),(1608,113811198795915),(1609,4746653365566915461945481910894726),(1612,981886983818403975),(1616,11621840609843316252698),(1619,936862535235526801),(1620,824246703410593945),(1621,1040433780853498025),(1622,113812943659143),(1625,8670902060383414247575),(1627,788217906391629969),(1634,65893393987035604224016527),(1636,62266173752288553118916752),(1641,124806650757288),(1643,65893947393870761792094364),(1655,1040432681274720431),(1656,126457663143994),(1664,927840490828922958),(1665,15705358383),(1666,27808651527870649867649046),(1671,927827290380279867),(1675,11437373169657520111647),(1678,1040432681274515591),(1679,129207784317098),(1681,777516413555760094553181634604),(1684,15705161775),(1687,10551749296938616569873),(1688,819740898450939932),(1692,15705358400),(1693,119854821285981),(1695,128658296619142),(1698,932341891634348167),(1700,96768164479022),(1703,14020088509750865256508),(1705,927827290380312637),(1708,932341341542989959),(1709,13825212463),(1710,15436726319),(1711,932341340804563078),(1712,106393515834328600525152288),(1716,824254950418817166),(1717,1562782060006227994),(1720,101167351808134),(1722,86742825904327641916506138),(1723,8043708243427744768027),(1724,37782289463144991374442527),(1727,215421213946507966182341214239),(1728,240186664156269352916145717279),(1729,981871590655615111),(1731,8080601748622762098766),(1733,981886983952621703),(1737,1044962121572728967),(1738,927841584031473721),(1741,13651032017342168522807),(1742,13651612981694099316791),(1743,37783396389387154447810586),(1744,1053962166686457949),(1751,927825092632322126),(1752,837753100084912186),(1753,981886981669904411),(1754,83571206004825),(1755,85769960824925),(1756,927827291655610446),(1759,106393515591103980252037152),(1760,113260301500449),(1762,1058460275534192779),(1765,15704457263),(1767,1058470170803527819),(1771,37783396411920545747304477),(1779,824246703410520199),(1783,932332544376094859),(1785,15705358460),(1786,15436726368),(1787,15436726396),(1789,12987070831177367224352),(1790,128658297012282),(1791,128658296766492),(1792,128658297274458),(1799,1058466322847604819),(1804,932332544376094855),(1806,10201727009),(1807,968387730009702535),(1808,102264782405665),(1811,118761685377159),(1813,716157013214765195),(1814,846779544618745990),(1815,100615582834774),(1818,824242854582894622),(1821,711647914283884559),(1822,945838393240854617),(1824,128653464518689),(1827,1058470171944280203),(1830,1035914782559707169),(1832,621570420218535961),(1835,15705161792),(1839,15200680130468276559932),(1841,10604478497),(1842,15705161824),(1845,11806735945873540644896),(1846,6899875013319594303622),(1849,1040455773166362759),(1850,1022419930287661190),(1851,7600900817820719300686),(1852,13825384526),(1853,510079051633395754579089604622),(1854,15705161848),(1855,15705161852),(1860,581900130816564151434351984796),(1862,8523382168583667310797),(1866,7674777888649368551563),(1869,10551803340134145040398),(1872,932343540901822630),(1874,1035928528602538048),(1878,1040455772025577647),(1879,127008761061542),(1884,93469629595694),(1885,819738700904136727),(1886,1414190210337841178),(1887,1044962122311065646),(1888,1414162722278686746),(1889,1058448727910498350),(1890,1012665177679242374300435759121),(1895,113261912113209),(1897,96722736381093845670412320),(1899,62870636662092568835793031),(1900,1040445325121503367),(1901,936862535235395729),(1906,102266795671609),(1907,128652122570799),(1909,1058448728715903022),(1912,127005338452137),(1915,37781330205429911982964758),(1920,842273747780182166),(1921,26297162157928485549760526),(1923,10604445729),(1926,119857371389982),(1930,1035945575932190859),(1931,63145347823020697107979014712485896223),(1932,309514329630048393312789061646),(1934,12987052816778924843040),(1935,8080516178032161185927),(1937,19647258389713345988214801),(1938,10552501410720838311962),(1939,932341891298746414),(1941,36574286124867380379582496),(1944,8043600154838469697559),(1945,1693453525650997364),(1946,100066161795102),(1947,96718677800160054364004384),(1948,8043428983966091583535),(1949,69519950035413760782483590),(1953,824246153520488583),(1954,262473514573408822846990909450),(1955,71032915230467808044638342),(1962,1425487),(1963,113809051148334),(1964,126453434867776),(1965,1058459725174530187),(1969,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512264 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d414286a70405 0x1c742a8824707d6 0xcdc50b89210df6 0xde42f3825905de) (w 0x1d40a5855d04ca 0x9662c5800b007a 0xcdc1f781a31ded 0x68412c835d1c76)) (q (w 0x2c01e80750296 0x58406141a38b16 0x21ac1f78ef70d2a 0x68c3e388091d9e) (w 0x162c2ae80750296 0x14b203ac03d0016 0x1a0c25383eb130a 0x1bec38e8a170187))) (q (q (w 0x179c1778f371252 0x203c358808906f2 0x224c42f8743112a 0x171c43440899116) (w 0x21ac16880908297 0x21843e3873d1cf2 0xf404480750b8e 0x2c05d84fd0aba)) (q (w 0x1b6c3548538807b 0x2b0c27586970d36 0x232436885f7052a 0x1a1434484b90e4e) (w 0x15741ce81730d02 0x208441480bb09fa 0x1d641885e7104e 0x125c3df84371dad)))) (q (q (q (w 0x7a40b480470642 0x1ef427e82f3070a 0x2fa044c1511066 0x1c7450b84ef048e) (w 0x1502048c5e70df6 0x113430880bf8a8e 0x1d6c04481a7011e 0x41408580fd1586)) (q (w 0x259432086cd01ee 0x91c12185f51192 0x20a4060803f05ae 0xe0c1c082cb0f7a) (w 0x5cc04885c71066 0x209c41985e700ea 0x208441888031dca 0x2ec2c5855d1052))) (q (q (w 0x115203ac03d0016 0x1a9c049846d077a 0x17940fc86db0c1e 0x144428984850802) (w 0xc32044c58b0a2e 0x1504254828908da 0x2244c9860100de 0x26143688355052a)) (q (w 0x57447086a30e4e 0x1a0c344815102c2 0x162c5b784b10d02 0x180a0b9c37905de) (w 0x1c0c38d828f0112 0x19dc47082d70d4a 0x9140ec832f0cf2 0x5441bc82ef0b16))))) (q (q (q (q (w 0x74a044c15d02c2 0x2244908ef7050a 0xbbc2c5816102ba 0x7e424a408982e6) (w 0x150436e86af0a4e 0x24c22681050c22 0x69c0d28ae5011e 0x19dc30c86d10e06)) (q (w 0x13f4044833d0cf6 0x22c43ef889f0b16 0x21a42e3881905de 0x1b6c35585388113) (w 0x28cc35383ab09c6 0x27e414a8ac30a4e 0x1c9c4c288c90da2 0x1a0434186850d12))) (q (q (w 0x2fa0d1c5e71022 0x24e049844d0526 0x39c4c08a331e39 0x24c0d480f704f6) (w 0xd6456181570ef2 0x191430d86d11192 0x17fc39287230e42 0x91416b828f050a)) (q (w 0x68c30b8b6f16da 0x17440d83790bce 0x13f42ae88110f72 0xafc1fa40938b16) (w 0x12476040bf98e6 0x8fc05f81510606 0x3dc073879107e6 0x288445e81ed043a)))) (q (q (q (w 0x1a044b188e1121a 0x12619b82ef073a 0x15043f285171699 0x7a4040844d00f2) (w 0xf2c11f80be80f3 0x1e454a80f709ae 0xe8c03584db1b6a 0x258c368870b1586)) (q (w 0x91c1218bb90cda 0xdd41b982d70482 0xbbc060855d06e2 0x54445187e3066e) (w 0x80a03cc1570f22 0x5c12182850c1e 0x23844868a2106aa 0x1e4576868112c6))) (q (q (w 0x162c2ae816102ba 0x228c3f1833705de 0x3b0404781c080f3 0x19a430c8675034e) (w 0xb5c1218bb90cda 0xdd41b981050216 0x12403c84af0c96 0x3042c587e31146)) (q (w 0xcdc177803f05c2 0x1e630885468093 0x7d408584ef0aa2 0x285c38e816102ba) (w 0xfbc4908ef70df6 0x124047c3790bce 0x171c04982ef066e 0xf406080750112)))))) (q (q (q (q (q (w 0x1262ae80bb0016 0x286427785290945 0x1bec38e81610216 0xde41f78ef70e4e) (w 0x39e4435868105de 0x1f1c1ca88091d9e 0x1574044804910c2 0x2c01e80750182)) (q (w 0x55c061403d8176 0x3cdc37d8a170e3a 0x1ac41bc85e707de 0x222c4498895101e) (w 0x13f40058075007a 0x241c3b0400b8176 0xf619683451ae2 0x21a427183cd01cd))) (q (q (w 0x33bc28581fe8093 0x22623e804c80eb 0x1d34791815117d1 0x24e044803f082a) (w 0xde41d8802500ea 0x24a03ac8311162 0x1a0431e802100ee 0xde403a832d16da)) (q (w 0x1d641883b11162 0x11a42e4857d0ff1 0x179c20a804d015a 0xa461c82bc8127) (w 0x239c02680ad02a2 0x2fe20a823f07ea 0x69c03b82af007d 0x145c4dc87330042)))) (q (q (q (w 0x2fc3c8817f02ae 0x24c41987e31146 0x6841d880e709c6 0x8620a8995004a) (w 0x2fe012850b0fa9 0x2c141598d751d35 0x1e1c0bf81570a2e 0x179c41383790342)) (q (w 0x54423e81ca8183 0xfc06083f5009a 0x22544138379017e 0x68403a89950042) (w 0x2c05d8025082a 0x20423481f68043 0x328419e40758786 0x19843c783f502a2))) (q (q (w 0xec417780e7021e 0x8441888191126 0x2c05d8415132a 0x1fa43208b30817f) (w 0xec4073810f032a 0x30620a81891006 0xbbc19b81511571 0xde4179881b07ea)) (q (w 0x2b7c17d881a8187 0x30e061817f89c6 0x68e20a8ae30159 0x13405680750a25) (w 0x39c06184e30a2e 0x8406081a30762 0x2c05d8415132a 0x43c77b4075817e))))) (q (q (q (q (w 0xec407380bf912a 0x1d4413880f0d62 0x2e01080bb0016 0x2912010c10f0329) (w 0x3dc10e87070cde 0x151426b85790bc2 0x161427b8b4f0796 0x179c009877d047e)) (q (w 0xbbc41f87c11092 0x1f0a03ac81d100a 0x98463987cb0aae 0x179c0098bd10efa) (w 0x1d428684971092 0x211c41f87c10176 0x4e40e880505de 0x1fa40a889911575))) (q (q (w 0x4c07384e3021e 0x27240008805011a 0x20f442380bb0342 0x1f0a009c00b106e) (w 0x53203ac19d0432 0x1d407384e3021e 0x27240008805011a 0x68400984110836)) (q (w 0x20dc41e88470176 0x138c04940138016 0x1d61d880e71092 0x2ec009883d108e) (w 0x5440cb40c18016 0x257c27b840f08d2 0x30e20a84cb079e 0x54455d8ad51579)))) (q (q (q (w 0x39c271810f0fd2 0x304402808d0186 0x2c41e88470342 0x2e05d8013082a) (w 0x2ffc783829f1ea9 0x2c0d08dc1000e 0x80c21784de8027 0xd542ff85f7050a)) (q (w 0x179c488824713f2 0x1c2c0df806b06f2 0x258c33a89850d02 0xbbc45e85c70cd2) (w 0x370400983010d62 0x284073858b0aba 0x222c3e980070dda 0x4e00581a1039e))) (q (q (w 0x1ae1e3847b08bd 0x2dac01480350191 0x1ac11f88e7015a 0x2ec0098035882a) (w 0x398c7838007037a 0x33c0d0800b17fe 0x6f405d80350016 0x2ffc7838e63000e)) (q (w 0xfa005c1a10016 0xa3c18640139d5a 0x17fc14a8ac30a4e 0x26143688b6f13f2) (w 0x1c5438687130d16 0x1db201ac5e706f2 0xd142718a831c5e 0xd42fa85f3065a))))))) (q (q (q (q (q (q (w 0x86c362857d0b7e 0xb9c14640358bce 0x17cc196870d19de 0xd44338049126e) (w 0x15f473f83790bce 0x39f410d86c50466 0xd6694803f0886 0x1ae44d87db00f1)) (q (w 0xbbc19b808f1cfd 0x399422180351732 0x390201ac00b1cfa 0x2c0d08035025a) (w 0x4c201ac00b1cae 0x4f203cc491004a 0x23e265805d066e 0x86c24880250f7d))) (q (q (w 0x124401285b28183 0xcb46b840c38436 0x32610d8491004a 0x86c248802512b1) (w 0x138c06080c9126e 0x30c10d807901ce 0x281c2c880548193 0xcb41bc85e70102)) (q (w 0x35c42be88951206 0x22444ef86c50466 0x9406080c30192 0x7ea02ac21b0922) (w 0x30601285351ce6 0x54307853b0531 0x12c4340816112c6 0x8e200ac2ef0736)))) (q (q (q (w 0x1504301842b0b5e 0x1d32061c7250daa 0xb2c14182d3071e 0x1fc061853e8193) (w 0x18f4322896f0d92 0x183416b80850c82 0x1f7c44f80c90c26 0x22c41bc810f115a)) (q (w 0x21640c832f0666 0x214258815d0029 0xde440c87df0666 0x43c4588ef71162) (w 0x170407980c101ce 0x20c444988ad1032 0xd402a821b0aba 0x286a00ac0bb0016))) (q (q (w 0x132c1e7819d09d2 0xfdc03f40859d1a 0x214073810f1a2e 0x1a2c33786d1073a) (w 0x1c54389846909f2 0x1bec2fb88d70dd6 0x200c77288330bce 0x20a43de88270312)) (q (w 0x2c01a80550436 0x2b1a03fc0150176 0x1b340408f1d00f6 0xbbc0878021180e) (w 0x1f1401287ba8043 0x15419b881701e6 0x86c01a80150176 0x8440d40858016))))) (q (q (q (q (w 0x203a010c4e3126e 0x39c0428021017e 0x86c00a807f011e 0x2ec005803500aa) (w 0x6f403380f2802b 0x398c5ff8e41000e 0x1540c180f280ab 0x2ffc73181bd006a)) (q (w 0x5400581a11c82 0x3cc3e287c2802b 0x2ec01a80250436 0x5600a800b108a) (w 0xa7201ac15107dd 0x240418186190596 0xd6c11084b680ab 0x1fe4b188e1121a))) (q (q (w 0x2052042c26b0081 0x84c02040bb8586 0x59419b8054817f 0x258c47084ac80ab) (w 0x30e0a884988183 0xe52064c30b0bfd 0x1a2c07380bf16a2 0x2b7c392833709c6)) (q (w 0x357401f89f90e3a 0x37dc1bc8a570bce 0xf437d40cf99e2 0x2fc073845309c6) (w 0xde46ae803f1bea 0x24201eccf11bee 0x1f5c40a8173066e 0x2461bc85c3112e)))) (q (q (q (w 0xbbc2b289631219 0x219440489a30d02 0x391c01e8091072a 0x179c1bc80cf07da) (w 0x37dc52b8df5007e 0x542a58cf11aba 0xb2c37f87fe807b 0x3c5c280409196de)) (q (w 0x1a0c470894b130a 0x1292096c3790d02 0x353c02883e5084a 0x1c6c57b8dfb0a82) (w 0x19ec47086c10da2 0x3c640968091067a 0x544438d3b02ca 0x20c44588379088e))) (q (q (w 0xb2c37f81fc80a3 0x180a048c02516de 0x23844c2835916f6 0x3c9209ec6810d06) (w 0x2b4289893b02a2 0x186438d86030a2e 0x20640ec867b11c2 0x4f45b68b6f0122)) (q (w 0x168c2d585ad04c2 0xde401f8051082a 0x22a441888b10b8a 0x162c00a854b113e) (w 0x39c411814880a3 0x3dc71e414d8f7a 0x17d42428565063a 0x19bc4a588c909fe)))))) (q (q (q (q (q (w 0x109c36a86c90d9a 0x17f4388830d0a82 0x147437584ef09d6 0x1a8423882d682e7) (w 0x23242a085f50b02 0x5cc39187210da2 0x147437584eb0b8a 0x1b44388854082e7)) (q (w 0xe743418689130a 0xe0c27584ef02e6 0x3b9438e86eb0702 0x14740a680bf1006) (w 0xfc2f387bd1052 0x1bfa0b9c82d0b8a 0x65e02088d50ba2 0x68e012893b0f7d))) (q (q (w 0x10ec27c8e0f0981 0x200c0738823021e 0x168c0cb81a31dca 0xfc0b98825082a) (w 0x20cc41685e70b8a 0x111c2c580150a96 0x2bf20d1c03d00a2 0x3b428b847506e2)) (q (w 0xffc3b88791144a 0x197c1308439155a 0xb2c16f848d124e 0xd846ac84170e52) (w 0x362c37f80b301ce 0x10405f89390006 0x3b66d988890342 0x19ac02a82ab1219)))) (q (q (q (w 0x16ac1308ec10cee 0x90c25b405585de 0x186c480890d1d82 0xdcc17786450cde) (w 0x1520e0c4af06ea 0x7043618af70802 0x1a0202ac03f0b16 0xcdc181839d00fe)) (q (w 0x29c0c38f3a80ff 0x81c12082d50e9e 0x1a842fc84ef0d2e 0x15438a851b0a32) (w 0xdd403f82cb0382 0xbbc19b84af06e6 0xfc07680831036 0x36cc45187e30b8a))) (q (q (w 0x542a588891156 0x68c01e80510b16 0x171408c875880ab 0x39c14d888306da) (w 0x111c2c58041042e 0xd0c32b407f86f2 0x204402782850c2e 0xfbc582812d0e3a)) (q (w 0x59428e8f19128a 0x1632041c3790bce 0x3cdc50b86810aca 0x179c441880d066e) (w 0x35e404140ed86f2 0x5402a807f01da 0x68c01e80510b16 0x39c49d81fc80ab))))) (q (q (q (q (w 0x8601283370042 0xfd418d89c501cd 0x5442898a1f0a2e 0x17fc392861b06b2) (w 0x8440d824d06f2 0x16ac2d6819704c2 0x243c03084150b46 0x152c02881a300aa)) (q (w 0x194a010c03d002a 0x98432d86450596 0x179c4fc8b050e4a 0x322028c03f06f2) (w 0x23f428088e10e36 0xde43e9812f05ce 0x1d9c1a1833f065a 0x23f202ac893068a))) (q (q (w 0x1bfc3ea406186f2 0x15450180610596 0x148c2f3803d065a 0xfc1f7880f00a2) (w 0x223c2e2887d0392 0x209c4498895002a 0xc3202ac58b0042 0x17fc2fa8ebd0afe)) (q (w 0x1a1447089851192 0x1545b686810d06 0x72402885230a42 0x224c2f3858b10fa) (w 0x1714413889506f2 0x14600a8021111e 0x4f45b680910d61 0x168c2d585ad04c2)))) (q (q (q (w 0xde401f8051082a 0x209c44788950b8a 0x542a5803d0042 0xf600a8df30043) (w 0x14600a80210eed 0x340c02ac281007d 0xa34035406180da 0x5840ae83eb0216)) (q (w 0x24dc77b871d0d06 0xcdc79b83ef142e 0x179c03080bb05de 0x37f401e837900a2) (w 0x8430580150042 0x202c1cc4021802a 0x1460108848807b 0x1a82030c40108cd))) (q (q (w 0x3c0c073406b8a4e 0x2cec4e288050772 0x2047ac83f51d4a 0x126420a877d090a) (w 0x5442dc8157149e 0x5469c80f5103a 0x13c594407f8042 0xd6c55585fd0216)) (q (w 0x1b0438d81a5034e 0x1c1439386450c36 0x195a027c51d0e0e 0x17d402bc0570672) (w 0x269c464835b1556 0x20e31f86410cea 0xf441ad82611641 0x136c39284d10c36)))))))) (q (q (q (q (q (q (q (w 0x24628e83b50bfa 0x150429f83e50e21 0xd6c02b8aaa8193 0x19bc30d894b1772) (w 0xdf41bd86d50d92 0x15e28e82ef1b3e 0x14fc21583e50619 0x20404880570a82)) (q (w 0x20c0d281a701ee 0x13c2f085690abe 0xdf424284930916 0xbbc6cf850306f6) (w 0xa6c07380bf100a 0x207441f87c10a3a 0x170c2de80f50bce 0x13e42185c5007e))) (q (q (w 0x145c470871b0bf9 0x20141778bd106b6 0x168c13085ad032e 0x13c41d84150b56) (w 0x179c40e854b00fe 0x34e407a884700a2 0x8442185c5007e 0x86010883d002a)) (q (w 0x132027c22d007d 0xfa028cac708d2 0x154c2ff40578dfe 0x2cc042407f8aaa) (w 0x5443f440838082 0xf6c6534085834a 0x11f405380d71dae 0x17146fa803f05c2)))) (q (q (q (w 0x68404f8f0717fe 0x73c00381bd002a 0x8f441e40918042 0x29c170862d01ae) (w 0x17145ff847d007e 0x244423884301ea 0x68400a8021037a 0x1a7c6b48438802b)) (q (w 0x24611b8d928043 0xa2a053c5370e21 0x2ce26984d7092e 0x21205fc2010261) (w 0x383c29f408591b6 0x138c04240d791a2 0x2ca042c41500a2 0x179c44340b3833a))) (q (q (w 0x277a076c5e11112 0x2242079c0f300b6 0x2b24590405b80b6 0x25746cd412d88ce) (w 0x2dc5d0412f8222 0x52205ac92f016a 0x1f440f880b789c6 0x30342d941318b66)) (q (w 0x5e420d8be8827b 0x5762718dd682af 0x3b2064c4eb0191 0x28d2076c2ef1b36) (w 0x14342898485167e 0x4f20b0c6c70836 0x132c45d413d8196 0x29b401f416589b6))))) (q (q (q (q (w 0x58647f8160832f 0x1bf204cc33b0131 0x15945dc41a188d2 0x22ac458833b0bf2) (w 0x232436a866f0ee2 0x2b6c44441a38d9a 0x40c04c41c18ee2 0x2663b888b110d6)) (q (w 0x17d20b2c1651911 0xbbc2f38bb907ce 0x72e01581b88393 0xfa0e7c277007d) (w 0x8c401f41d384ea 0x7b611a803e83d3 0xfa0f8c909007d 0xb0401f40af815e))) (q (q (w 0x7de16f803e83eb 0xfa101c2a504fd 0x8cc01f420784e6 0x28e051803e8433) (w 0xfa110c2bb007d 0x152401f422d8de6 0x8ce523803e8463 0xfa069c0d3007d)) (q (w 0x2ebc01f42359762 0x8f61528bde8473 0xfa120c2a51791 0x31ac01f4243981a) (w 0x966584803e848b 0xfa132c933007d 0x55401f42739922 0x946128803e82ab)))) (q (q (q (w 0x12d213acd59007d 0x89c01f4277854a 0x9ee4c7803e844f 0xfa13fc2a50785) (w 0x39b401f42818c12 0xa1615282968507 0xfa143c4fb007d 0x10e401f4289996e)) (q (w 0xa36744803e8517 0xfa147c315007d 0x165401f4293925e 0xa5e778803e852b) (w 0xfa14cced9007d 0x33bc01f429d9e3e 0xace241803e8557 0xfa15dc2a51d29))) (q (q (w 0x8a401f42bd9966 0xafe1bf803e8453 0xfa160cf47007d 0xf0401f42c39d42) (w 0xb1e633803e858b 0xfa16bc2a50935 0x229401f42b98572 0xb6e5d5803e85b3)) (q (w 0xfa16ec3c9007d 0xb8c01f42df8ce2 0xb8e6a2803e85c3 0xfa172c625007d) (w 0x96c01f42ed988e 0xbc64a6803e84b7 0xfa00dc01b007d 0x84401f401f803e)))))) (q (q (q (q (q (w 0xc2e394803e8423 0xfa187c939007d 0x51c01f43159826 0x93e127803e828f) (w 0xfa0e2c1c5007d 0x12fc01f41db83b6 0xc963e2803e8637 0xfa19cc3f9007d)) (q (w 0xe3c01f42c98592 0xcfe7ad803e8677 0xfa022c045007d 0x2f401f40cb8196) (w 0xd0e6af803e817b 0xfa1a9c70f007d 0x50c01f435994f2 0x7460e8803e8287))) (q (q (w 0xfa1adcba1007d 0xe7c01f41ab8356 0x2a6054803e86cb 0xfa0a2c145007d) (w 0x105c01f43318662 0xe3e605803e86ff 0xfa06fc0df007d 0x2eec01f426984d2)) (q (w 0x3ce15280f2873f 0xfa03bc077007d 0x4f401f40218042 0xa96664803e827b) (w 0xfa12bc257007d 0x2b8c01f40b5816a 0x4b6096803e8747 0xfa14fc29f007d)))) (q (q (q (w 0x84c01f40838106 0x60e0c1803e8427 0xfa1d2c5a7007d 0x30401f406780ce) (w 0x30600380e6807f 0x84610887150bed 0x2a614980a90169 0x168c13085ad0db1)) (q (w 0x3021d5c4150b56 0x1e94786871d14ca 0x26ea1dec7b306f2 0x152c50983bd0756) (w 0x1e6c3d9837905de 0x1ec41898f350f3a 0xb417143c1802a 0x37e0f180de8787))) (q (q (w 0xf1607b8151074d 0x8d21e3ca21007e 0x97412183c983a2 0x14212ec1bd03be) (w 0x13c437543cb8da2 0x1df40f1875d14a6 0x147418985e717da 0x171416282bf1076)) (q (w 0x212441e88430782 0x1a821e6c0f5103a 0x17a42a185f908e2 0xec7998db50e9e) (w 0xdcc364870b01be 0x12bc01f82f306ea 0xc4c26683a702a2 0xbbc3f18a4d066e))))) (q (q (q (q (w 0xf14257403f9066 0xcdc3c889c10cce 0x18dc03d8f1c86eb 0x37c3b881a30206) (w 0xfc073836106ea 0x22ac4198a4d066e 0x1a241e589e0807f 0x1e444e0871705f6)) (q (w 0x5bc24c41a3866e 0xfc1e642fb949a 0xfe18983c10196 0x28dc11581d70785) (w 0x5cc412849918fa 0x2934223858b0a96 0x5ce01f83c1079a 0x7241d58d4f1105))) (q (q (w 0x23242a582ef0bce 0x1a144b18727130a 0x3cdc1bc86810d06 0xcdc01f817303af) (w 0x1714416403f879a 0xfc61d81d702e7 0x37dc01fc3cd066e 0x1f5c00b84a283af)) (q (w 0xd5c50c852909de 0x24dc77b81c91772 0xcdc17780cf07de 0x1a0439388e112c6) (w 0x261403f86851192 0x75c1bc8f370d06 0xfe1e6803f19e2 0x126409682610dc1)))) (q (q (q (w 0x23240e4407f882a 0x1a0434289630e4e 0x209c44788951e6e 0xfe1e68337007e) (w 0x17140de82c501e9 0x4b601f83c11086 0x29920e4c0cb04b9 0x29463e88830a3a)) (q (w 0x242e28d5d08fa 0x30461d817306f2 0xf0401f812d0392 0x90c3ea412d8626) (w 0xb476d41d7837a 0x217c6a4826d08fa 0x1cc04e80a30512 0x75c48a8a2d0b86))) (q (q (w 0x20f40de83130196 0x4b444785c5111e 0xcf201fc3c1007e 0x295c47083a702a2) (w 0x22c41bc83990d02 0x28e06583d7108e 0x18e436881350a81 0x36dc19e84b10cf6)) (q (w 0xe9c06f81510f1e 0xde444f87df14ae 0x288c06583d71162 0x224c0e480e70146) (w 0x211c18983c11062 0x36dc0ed412d807e 0x29341d380df02a2 0x28c511812d14ae))))))) (q (q (q (q (q (q (w 0x20c41bc80e707ae 0x224c0e480cb1162 0xc4c1e0803f108e 0xc340ad85148147) (w 0x137463f842b01be 0x19fc6fd860307ca 0x293403f88870eae 0x295c47089850da2)) (q (w 0xe6434086830d12 0x22c41bc88930b16 0x31f40d0807e8197 0x2dbc762871880ff) (w 0x12c2a0868308e2 0x1fc443815b01c2 0x36dc09e81e70e9a 0x170c52680df0f1e))) (q (q (w 0x224c2c5831314ae 0xde4454889f0fbe 0x1fc0ad404b9162 0x293406f8db703b6) (w 0xccc197804b14ae 0x72405180cb1446 0xde444983c10626 0xfc42388b11062)) (q (w 0xfe01f88a90b8a 0x12e2aa854f0bc1 0x3dc4708967074d 0xde45b68ef70d02) (w 0x1cdc4ad836480ff 0x38844a781e10486 0x28e0de8827103a 0x182065c1631e89)))) (q (q (q (w 0x13fc04080618772 0x25d44a581a9098a 0x38636a86c90c8a 0x1ae419a81030135) (w 0x1ad204dc1c10ee2 0x37c3ae8ebb09ca 0x326470c412d8efa 0x79c16d41358ba6)) (q (w 0x68615f879c827b 0x51c0e0c1e30661 0xd5448f83968393 0x3ae46a482610596) (w 0x1ec450983bc83b7 0x73c178823083c3 0x24dc3d9406980d2 0x1ec4520819b0457))) (q (q (w 0x2c3ce879b0626 0x145c0b042c5807e 0x1c7426d87eb0e4e 0x3cdc1bc89370d02) (w 0x29043d98a1303c2 0xbbc3ce83130f62 0x138c11541618f4e 0x8ac0b080e68457)) (q (w 0x1e7418987b11482 0xde410841618f4e 0x138c04e87b31426 0x1e9c0b080c117fe) (w 0x1e7418987b11482 0x8941028d2282c3 0x84630786550cb2 0xfc00581610f35))))) (q (q (q (q (w 0x27d4121895a82c3 0x134410422583c6 0x1474234846f104a 0x8946d8856111ae) (w 0x20c4413803b0e6e 0x316a112c3131dca 0x1340b7882106ca 0x235c28e8469104a)) (q (w 0x89407388231e56 0xc4c7728831104e 0xbcc13e877a844b 0x3b9441985e7044a) (w 0xc4c4138831103a 0x28840e08eba844b 0x1c5441d866f02ae 0x138c79585f70a3a))) (q (q (w 0x11442480e70bce 0x72452941c18626 0x70642383130382 0x114424815d01cd) (w 0x211c41e81c10efa 0x7060b08225007e 0x27d41cf803512b1 0x64201ac1e3028e)) (q (w 0x256449a83a5039e 0x50c3aa419182de 0x24dc77b84f101ee 0xcdc0b782ed0322) (w 0x19bc0c64191806a 0xf7436a82d305aa 0x1d3c45187e31ac2 0xcfc266418d9b6a)))) (q (q (q (w 0x235a0e4c31b079e 0x7244a4818d0bd6 0x63619b855d1b6a 0x72634486d11ac1) (w 0x6440c68f3700fe 0x63601a833705de 0x10bc1ab84a31431 0x13cc08088e10e4e)) (q (w 0x3bdc340803d0e3a 0x179c1bc83ef126e 0x1f4c44588951e6e 0xec01a818d0ece) (w 0x256201ac33705de 0xee0f181470486 0xec04c82fb0135 0xcdc17784e3126e))) (q (q (w 0x3cdc3c189368077 0xd4073803b112a 0x84201ac33705de 0xd5c0f9801701c6) (w 0x258c4708bb91442 0xbcc57684af0d02 0x15742c58337006a 0x58411282ef007e)) (q (w 0x4cc3b740358382 0x11bc0f181d5018a 0x1d340da86110102 0x2740a880e303b6) (w 0xcf410e80170596 0x1b445dc81c506ae 0x3dc4b188e10c46 0x21a434086870d12)))))) (q (q (q (q (q (w 0xc4c03f8b6d1dee 0xde444f87df05de 0x90c2d940179162 0x5c51181e3028e) (w 0x150404e8c56802f 0x258c47086d1038a 0x2db443486810d12 0x238c0ec403b80fe)) (q (w 0x193204cc9570a82 0x1a440cb81550362 0x11c4237847310d2 0x4f43a6809908d2) (w 0x22c46db803b1446 0x224c00b878f06ee 0x8940e08035113e 0x58401f855d0b16))) (q (q (w 0xd6075883c802f 0x1cc144828704d9 0x9740eb8e1d013a 0xee0de82df006a) (w 0x1ce0b3813d1459 0x58401f80170076 0x18cc10e8a50802f 0x232448684bd1b3a)) (q (w 0x1a144b189750e4e 0xab452e403b8d02 0xdcc31d868d03f2 0x123401d8aed073a) (w 0xcdc177855d0b16 0x5bc20a8be88077 0x186c15389108133 0x26e1bc868b0cde)))) (q (q (q (w 0x87a062c54504ed 0x1b54364866f0e4e 0x12246fd837b06fa 0xec4424883b0bce) (w 0x20fc3e0855d0b16 0x5bc210410185de 0x20ec3be8133882a 0x39c424829b1bae)) (q (w 0x171c4e4819b0202 0x207400b858b107a 0xfc005879d108e 0x11a402688248203) (w 0x179c37588d70a3a 0x209c41081891066 0x1e82026c8311dca 0xfc00587a7058a))) (q (q (w 0xd54158890c828f 0x1a041bc896311c2 0x171c189839510d6 0x179426687dc82c3) (w 0x1a0423487271b8a 0x3b6a0b7ca3b0776 0x5bc3a7818d88fa 0x151449b88950522)) (q (w 0x132c1e7808f09b6 0x23e19b82ef0626 0x68c01d81331111 0x22543f188a306c2) (w 0x1c1c50c403b81ce 0x24dc77b809b0976 0x58404780e70076 0x51c177803f066e))))) (q (q (q (q (w 0x3d8a01dc0170b8e 0x221c5bb8dfb0552 0x21a426583b109b6 0x9fa047c3790b8e) (w 0x4ce20a80ad0162 0x1c1c4708357025d 0x3bdc04d86810212 0x4261bc82ef16da)) (q (w 0x184c31d85b100dd 0x1b6c36e868d0d2e 0x4be35f854080df 0x1a2c368871b16de) (w 0x3b438387050e4e 0xccc197806f03f2 0x6426e84e10212 0x39c09988870eae))) (q (q (w 0x224c43488b1011e 0x51c01d87df113e 0x162c189804d05de 0x171c080803f0aba) (w 0x145c38e403b802e 0x2840758826809b 0xd601a879c80df 0x2ffc0f080891b81)) (q (w 0x1784062887c811f 0x179c04d870717a6 0x23c075885f112a 0x171c17780c1066e) (w 0xec00b806f006a 0x224a00bc03f0016 0x2c00b87b101d6 0xe6a005c03b007e)))) (q (q (q (w 0x1a04364871b025e 0xd605180a0802f 0xd6a01dc0151425 0x6e40db80f70366) (w 0xfe0de800b03a2 0x1be01283250685 0x123442080610ad5 0x39c03788251882)) (q (w 0x86c06f80330ef6 0x293401a88270016 0x23e19c831a80c3 0xcdc1778963078d) (w 0x35ac4d6409b949a 0x21e4443815b06ee 0x86c06f806f0f1e 0x8ec19b807e80df))) (q (q (w 0x34e46f980150eee 0x2c0368dfd1a06 0x393409e876a80ff 0x34e42de81df0012) (w 0x1fc02d80f30c16 0x4f42b7407f8016 0xfe01f83371446 0x193a050c3b902a9)) (q (w 0x147409640a38a9a 0x1146eb883b01ce 0x20f42e0819b0342 0x395c42488470f3a) (w 0x2c189881d108a 0x1c2022c01500fe 0x1d6c27c84690142 0x179c37588d701ce))))))))) (q (q (q (q (q (q (q (q (w 0x17040c4808f00c2 0x20c477288270f36 0xc4c41784431066 0x2c10d801500fe) (w 0x40c03d4061808a 0x1b245638f1d0ee2 0xcdc04d80e701be 0x1ecc0478375149a)) (q (w 0x86c44a8e7f1162 0x98c506857480e3 0x2ee44d28355043a 0x1a144b188e11192) (w 0x5403f8b6d0d02 0xde4177800b0436 0xcdc0478e7c80f7 0x1fc189807b1e6a))) (q (q (w 0x1ee005821b002a 0xf421784e70945 0x179c4fc89371432 0xd5c02581f304c6) (w 0x26145dc89a506aa 0x4444b188e10e4e 0x2db477b86810d06 0xde417780150016)) (q (w 0x288c0378e7c8097 0x39c0258f35066e 0x2c189807100f6 0xbbc022801500fe) (w 0x66c49b404b80c2 0x277445788ad142a 0x18402585c11a52 0x11603f800b008a)))) (q (q (q (w 0x31c004813d0eb9 0x6fa004c79d107a 0x3cc0de8e7f0152 0x60c4df404b8016) (w 0x3cc0de8bff1cc6 0x19a40a889ce80c3 0x18401f81d1036e 0xd4004804b06f2)) (q (w 0xc4c02281bd01e6 0x1e9a004c0150016 0x243cc87b100aa 0xae413a400b802a) (w 0xd600181e900ae 0x296c17e81190581 0x24018403f865a 0x12e15e8256808b))) (q (q (w 0x15652680250469 0x744030c2bd0371 0x2d478a827a80df 0xb02038c007037a) (w 0x3c1c39880210692 0x6f4037803917fe 0x2ffc0338e628043 0xc040108007037a)) (q (w 0x293403040678012 0x1be64989ec80c3 0x1e62025ca4d0095 0x240188009002a) (w 0x54c06187a480f7 0xb2c13087b30292 0x15c7ab8eb909c6 0x20c020830f01ce))))) (q (q (q (q (w 0x1ec42c5807b088e 0x543c9879b0f3a 0x15e00580150f4e 0x20ca03fc04f038d) (w 0x20c44138825029a 0x22544aa887c8107 0x1a41a1408f9126 0x1ec02b82bd074e)) (q (w 0x1ec02b82bd006a 0x4a201ac07b00fe 0x105403b83a31c6a 0x1ec01a83b1004a) (w 0xde4786871c80af 0x15c01f80698f66 0x54000879b0076 0x1ec025807b006a))) (q (q (w 0xcb4465403f806a 0x1ecc01d8d7106f2 0x15f40278001004a 0x1ec01f821b1d7e) (w 0x543cd87b1006a 0xcb401d80688097 0xfc02780011ae2 0x543cd803500f6)) (q (w 0x175c11640018096 0x2934000404b80be 0x14d4377804b0c4e 0x86401f821b1d7e) (w 0x1e9a000c07b006a 0x1843d880390082 0x1c40054035837a 0x240008301006a)))) (q (q (q (w 0x2d4033400b802a 0x86c75f86ef0096 0x6f400582190042 0x240008301000e) (w 0x2e00a85990003 0x1044474021808a 0x42e280359152 0x47c2ad40398042)) (q (w 0x12e0b98000807f 0xe6c3b581e31385 0x1b5416883bb0d16 0x11a423e825f0e92) (w 0xc01f81851462 0x42e2888f1152 0x2c01c8021023e 0x3d0c2b68b76809f))) (q (q (w 0x235409a88831156 0x22a444784e3009e 0x39c000804b0b8a 0x84001803f030a) (w 0x4681800b0072 0xe602085b28043 0xe40de8b270fa9 0x2ac78a81b68073)) (q (w 0xc040058b270072 0x2401081bd000e 0x8600887a48017 0xde456f809318f5) (w 0x2c3d3819b0f66 0x1e643ce879b0f62 0x1eba01cc0150012 0x401c803f8b82)))))) (q (q (q (q (q (w 0x1be472f4039802a 0x1ecc63d803b06f2 0x11f4044819b0f4a 0x1e6c3d88bff0f4e) (w 0x2c01c80c10f3a 0x54000803f002a 0xee00480310073 0x39c025c1230b95)) (q (w 0x212403a883b0292 0xe42c584470f82 0xd32027c00b0336 0xe40058b63004a) (w 0xe4025800a80af 0x32ac1fd404b80ae 0xcb408a81e301de 0xeec345839d0ee2))) (q (q (w 0x2b1c3f786d505a2 0x4234847d0682 0x17e01c800b16c6 0x278402f8dc50699) (w 0x111c3f188890032 0xe45b1858b0aba 0x66c02580e700ae 0x17e01d804f0016)) (q (w 0x1e140f1898717e1 0x24dc14d836d065a 0x39c02f83791bae 0x162c01c804b0106) (w 0x2c0cd844700ae 0x2be2027c03b009e 0x1d9a02fc1e312c2 0xde42f3805f03ba)))) (q (q (q (w 0x13c41e808f112a 0x12c04180e716c6 0x15c2c5800b0072 0x1fc2027c4470076) (w 0x1b04474405f8bde 0x45402f80db02b6 0x12341bc801902ca 0x1f7c44988b11a76)) (q (w 0x20c0278887108e 0x2d8c02b804b01ce 0xe42c5855d088e 0x2025c00b0076) (w 0x3b9c000404f877e 0xe40058b630096 0x22ba01dc0250076 0x66c4178da11646))) (q (q (w 0x2c025803b009e 0x46e580010b82 0x12c00089dd0096 0x28b408a8afa8003) (w 0xd32005c1bd02ce 0x6f4593800b130e 0xe400080090602 0x48c2c9824e8003)) (q (w 0x48c5af821914b2 0x38aa005c0010426 0x47c1c7403982f2 0x12e36f834c8077) (w 0x3522027c30f06fd 0x1ec4187809d058e 0x171c00480150f32 0x543d380010f42))))) (q (q (q (q (w 0x5400089ba80af 0x1e6408e807680bf 0x167c3d940618012 0x1b5403b868b054a) (w 0x11bc03080e7158e 0x1e743cd87b10f4e 0x15c39680010f42 0x2400a87990432)) (q (w 0xa9403b406180be 0x1e74000839d0596 0x19e00487990432 0x1b443d387eb0359) (w 0x18452d80670d12 0x1cb400087a10f3a 0x15e00a805f00ae 0x402fc5c70f41))) (q (q (w 0x15e00a805700c3 0x2ffc3d3804f0081 0x2400a87990f62 0x414f404f80ae) (w 0x1e64783804f17fe 0x15c0038009002a 0x37d2003c01500c2 0x564f080f5019e)) (q (w 0x37d46fb815d0d9d 0x27cc0738cf114ae 0x11408a80010016 0x15e02087d4809f) (w 0x78c3f882430bde 0x13c00a81150286 0x77200ac0450002 0x1d9c027c3790bce)))) (q (q (q (w 0x209c41e8893112a 0x37dc02782f880c3 0x407a8cf114ae 0x1c00a80450016) (w 0x540008d5c802b 0x13e11e8af8802b 0x1c5b182310699 0x2c16c40678432)) (q (w 0x402280670436 0x2722005c015000e 0x171c41040458002 0x32140da40678002) (w 0x36bc024811503ce 0x42e3886b1bae 0x1ec0038b6300ce 0xd32024c00b002a))) (q (q (w 0x3122033c1150072 0x52a01cc1230072 0x4dc01c80610092 0x19c025800b0002) (w 0x1c03d801516c6 0x40048b9c8073 0x145c1d4834c8093 0x2ac4341898513f2)) (q (w 0x21a4435873d06f2 0x11469485c71042 0x1240038b630002 0xe600a800b0072) (w 0x343c58282a91289 0x21ac42e8d770332 0x1142e388211cf2 0x12c01c800b0002))))))) (q (q (q (q (q (q (w 0x1c00a807b16c6 0x5600580011ab6 0x1cf41bc82d11289 0x208473c886b10ba) (w 0x2c00089c90b8e 0x2c6ad80150072 0xb7c1e4400b8002 0x1c00483010076)) (q (w 0x1cc0034015837a 0x11400ac00b002a 0x6f408a804e8073 0x394201dc0090602) (w 0x38741838de70dbe 0x2d841a64045837a 0x1c004800b0602 0x4543f8816b0076))) (q (q (w 0xc0400a8007008a 0x1e01c80090016 0x2c00a80010275 0xd444244001800e) (w 0x2003c847107a 0x2c740004009869e 0x5617a80008017 0x201cc38b0001)) (q (w 0x9e4000403b84e2 0x1260e98000808b 0x2025c17d0001 0x5ec000404f82ea) (w 0x19e0bb800080c3 0x2034c3630001 0x5b4000407182e2 0x1d61b3800080e7)))) (q (q (q (w 0x203bc36b0001 0xdbc000407b86d2 0x20e004826680ff 0x2044c11b0001) (w 0xe34000408f840e 0x26e5a580008127 0x30da050c2390001 0x99400040a98012)) (q (w 0x2d676180008157 0x2060ca050001 0xebc00040c39856 0x31e66b8000818b) (w 0x2067c6630001 0x94400040db876e 0x26004816881bf 0x2075cd870001))) (q (q (w 0x38b400040ed8546 0x3d673b800081df 0x2080ce750001 0x4fc00041038506) (w 0x44614280008213 0x208acdcf0001 0x3bac0004119851a 0x4a622b80008237)) (q (w 0x2096c4590001 0x3b4c000412f8612 0x4d657480008267 0x209ecc150001) (w 0xacc000413f853a 0x51e0e180008287 0x20a4cc050001 0x3314000414b9e02))))) (q (q (q (q (w 0x54e1888000829b 0x20aac2dd0001 0xb94000401d803a 0x5764ed800082b7) (w 0x20b0c25b0001 0x7c000401b8036 0x5a65898000803f 0x20b5c7530001)) (q (w 0xb24000416d862a 0x5c61a9800082df 0x20b9c3590001 0x3a400041759312) (w 0x5060a0800081d3 0x20bbc3a10001 0x9a4000417986be 0x5ee119828a8003))) (q (q (w 0x206440d83510ef1 0x747ab826a82fb 0x1ddc30a8df28307 0x144423485170a82) (w 0x6161e8849708ca 0x5fa0c4c1f70451 0x1ddc6f98d390a56 0x6240028039026e)) (q (w 0x102c0c5818501ce 0x5b47ab8a4905d2 0x1ec1b8804902de 0x626024860b00da) (w 0x179c295833713f5 0x1ddc6f98dff1a72 0x646027860b0176 0x2bd20c4c0490312)))) (q (q (q (w 0x125c0c28511047e 0x616174840b0316 0xcdc27185e704a5 0x8ec05d87771be6) (w 0x292469c818501ce 0x1a40b68f570092 0x124305806d0312 0x2c2e7825880d3)) (q (w 0x4be034854b025e 0x2040c2c3370605 0x5ec1228c1d0ca2 0x2a0bdc1f70596) (w 0x1a609780690322 0x124731804f0015 0x16c2de809e825f 0x62604e833a80b7))) (q (q (w 0x16e034812f00b5 0x46c0a1854b0355 0x7a419140698092 0xe44061820d02b6) (w 0x96408b80c500ea 0x89c09480690096 0x60c0e340698092 0x46e02d80690187)) (q (w 0x1b2094c06900d9 0x16e02d80690236 0x27b2034c0570b65 0xb67ab82e3005a) (w 0x2aa08dca350155 0x502050c11b0142 0x6940d481510102 0x17d4294806a825f)))))) (q (q (q (q (q (w 0xe044c288c90bfa 0xf434186850706 0x20ec2f383370266 0x20343e788831112) (w 0x135422e814080d7 0x13fc282848502a2 0x124005415b8802 0xf442e884648323)) (q (w 0x69c4ac82590102 0x39c31e819102a2 0xcdc09980010d02 0x56a000c0491092) (w 0x19144a5812f01ee 0x138c392871b01ce 0x14741da85fd09b6 0x440d412f8bce))) (q (q (w 0x16ac2d6806b025e 0x7c0aa854b0b4a 0x512000c05b0092 0x1c9479a879d0d16) (w 0x169450985ad0bfa 0x1e64024801f0a96 0x16c0008c7b0f66 0x148c29086a08003)) (q (w 0x261446485fd0bea 0x1a0c34283830702 0x1ac441e8133007a 0x152c2d285e70b5a) (w 0x21f444a87d3111e 0x16c0008049003e 0x407c8bfe8003 0x152c05040018092)))) (q (q (q (w 0x602d8001007b 0x8844f683d11a7d 0x1ac016816c80d7 0xb0c4b1892c805b) (w 0x42403a868105ce 0x10b41b8802d066e 0x34e419b8f2b0e3a 0x38046f985e70a3a)) (q (w 0x4016c1550eee 0x182c00080bb00b6 0x5bc0c48bff0002 0x6000806d0002) (w 0x1ae0c18041003d 0x1ac05580030ffd 0xa5402b406b8092 0x15e2a580010306))) (q (q (w 0x2ac08d8a390281 0x152c035889300ae 0x1dda02bc00100b6 0x30a020c1830082) (w 0x832000c00100ae 0x4036405b80e2 0x1840c8400180ae 0x3c740ca86cc80af)) (q (w 0x145c15f877709c6 0x3dc01480310a22 0x15c03080e7074e 0x15c036800102e2) (w 0x402b860b0002 0x6f4149841e8053 0x1840b980570052 0x3c9a014c00102e2))))) (q (q (q (q (w 0x152c024803d1a3e 0xf40168030807b 0xf430580010052 0xf403680010052) (w 0x1ba016c0010052 0x29340aa80d30396 0xb40de806d02e2 0xa60008029007a)) (q (w 0x2a2016c3370265 0x154094403182d6 0xf60148001027e 0x1062a5806b0081) (w 0x10405481410c15 0x6ea020ca4d0306 0x1563ff811f015e 0x2bc0f480b500d9))) (q (q (w 0x10402a806700d2 0x401e80411bea 0x2b941ae40018052 0x5f44074029834e) (w 0x20f421981ea807b 0x14ac56f40419092 0x206c3bc8981101e 0x274c45c40559032)) (q (w 0x2784020817f066e 0x190c06c4041821e 0x395c4a18e7e80af 0x4dc4f08e7d1732) (w 0x86c170816c80d7 0x2c036c0490002 0x39c020805480df 0x1dcc292871c8083)))) (q (q (q (w 0x3cd43d287b31426 0xcdc18f40a18f3a 0x12c10081468157 0x2a3c23340af882a) (w 0x1d40a680c70586 0xa0405f40b58232 0x8340bd40bb8002 0x5440bc80710206)) (q (w 0x282061c0010532 0x30c05a83710082 0xa6400f80af0176 0x106000806d00de) (w 0x7c2050c0b90469 0x7b475c80270baa 0x12c12c809d0142 0x9e000806d00de))) (q (q (w 0xa040c040af8082 0x104057811b0202 0x27844d640b580de 0xb43ce405780ae) (w 0x1a2c32280290f32 0x1d417386e90e0e 0x315466980e70072 0x360c75c830b0036)) (q (w 0x151405a816103da 0x54402080af0236 0x4036829700de 0x834105817a8053) (w 0xa640a8804b04b2 0x1b412c402d8002 0x9cc0c0404180de 0x10408b817b00b6)))))))) (q (q (q (q (q (w 0x54414c801f005a 0x7e000806d00de 0x6145cc4027804e 0x3ae472b80810036) (w 0x1ac03880a103da 0x104165809d137e 0x4014801f004e 0x6e036806f02a2)) (q (w 0x6c5ff809d04b1 0x83200dc06d00de 0x4c1ef81530056 0x23c10d8ac10aea) (w 0x6c10c80490112 0x37c75740138002 0x7d40a181170556 0x400d82190026))) (q (q (w 0xa3c05e820a8027 0x40748215041e 0xc62000c01302e2 0x28a009c2eb065e) (w 0x123c441401b87d6 0x12140fc8a4f0db6 0xc5c3938a190bc2 0xe744e683030d02)) (q (w 0x35742c58223055a 0xcdc2f385c50fae 0xfc471381fc803f 0x9e5e58499004a) (w 0x2bb42fa801b0bed 0x6e19b86810e16 0x147430683830e39 0x4c0b1888f0d6e)))) (q (q (q (w 0x9c44181a70352 0x23c400f80ab01ce 0x18f419b854b1aba 0x22ac2f3801b12c6) (w 0x42e287d7112e 0x11a423e812a8027 0x27c2e28000804f 0x197400f82b68053)) (q (w 0x7e19b839d0d02 0x39c5c38a3f0dad 0x126468b8749004e 0x1eb404082b5010e) (w 0x1a044b180011aba 0xcdc1ce86890da2 0x14c0cf8082805b 0x7c10281050216))) (q (q (w 0xb400981a90606 0x41ce86810c7a 0xcdc3d687d70b16 0x7e45588431152) (w 0x7c16782af0025 0x22a442187ad0002 0x7e082850e8027 0xff400085c50025)) (q (w 0x4e0008d030002 0x4a016c5c5013d 0x3246fd40138052 0x1b2431f89850a3a) (w 0x91c1ce40298c7a 0xcdc020c5f50036 0x232434088a90bce 0x1f5c0d386410c7a))))) (q (q (q (q (w 0x54442188ab112e 0x26f40d740498026 0x39c0c386d68097 0x31f423283b90096) (w 0x204043874908fa 0x21942a58a350092 0x4c0a880010b8e 0x6e2f3801a8027)) (q (w 0x166400085c50025 0x340c00083fd0002 0x1142d440138002 0x25ac73540498836) (w 0x288c15a82af063a 0x14e4e480008097 0x39ec31e82cf0035 0x6e3e388610352))) (q (q (w 0x18f446486810081 0x354c02640418c82 0xeb420883f50a26 0xe72026c86b0166) (w 0x134c369848513e2 0x1aec38e84db0702 0x1b6c0fc885f0a3a 0x4026885d091e)) (q (w 0x1f1c430858b0aba 0x5444348e7910d6 0x1d84020859d034e 0x6c07b80fd0216) (w 0x21ac6ca8e7910d2 0x14c2e388610f8e 0x17c009855d0002 0x7e4495401b8002)))) (q (q (q (w 0x3dc26d86db09a6 0x7c18e85f70d66 0x1a144b187271192 0x20dc767839d0d02) (w 0x21a43e3858b0aba 0x3b3c6bf401f812a 0xabc00f80e7106e 0x4c04a8e79056a)) (q (w 0x402f80010036 0x150200dc0011a52 0x137468284ff0196 0x12c046401f8a3a) (w 0x4c00d80010066 0xcd400640338102 0x212444488951162 0x136c3f188a30522))) (q (q (w 0x1d9c4eb876e801b 0x288c30f80fd1e62 0x3406e819d011a 0xec41e784cb09b6) (w 0x36009801b0002 0x21241b081951161 0x28dc1e980ac8083 0x1c3be404b882a)) (q (w 0x138426e8016800f 0x227c06b8db7070a 0xcdc3588d310fbe 0x4b402080070c3e) (w 0x43c0008415132a 0x199431e86c90c82 0x781ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(2,98967590600839),(3,39050758155082769678534939164098682894),(4,27202085446041802861789190),(5,12215206042),(6,581896804942259457330847670286),(7,170157800778035604002375252347094693044241),(8,129207314800774),(9,126456052301856),(10,12282405043),(11,308306420481840937629328893057121098478408033208909856),(12,17614339990117884059277381986131656736),(13,927841589400100896),(14,117661637206151),(15,2158012640896391573954584908639840880934896094091667562518),(16,8670902046636766871582),(18,14698537099),(19,12987489727523148005392),(20,5821361077832136922145761643946016),(22,126454440779809),(24,87421577379873),(25,581896804942259457330847596559),(26,126456119214182),(28,12685058205),(29,15772000427),(30,12987327568791451648032),(31,128653464035358),(32,15533122348559259590678),(33,1040451375119646855),(34,15771984011),(36,129758144454795),(37,1058472920723611790),(38,21468381332491147501775992095272494061848021631008),(39,14698127515),(40,871580820129416288927610495008),(42,7896026204445803462688),(43,12766128769493522317338),(44,766338323979404698059998567592840815534500389121257914400),(46,14564114486),(47,113260301246494),(48,14698143899),(51,10671579275),(52,126456119246982),(57,10671595675),(59,12617859226),(60,8523413695980551921847),(61,12617924762),(63,11946770586),(66,4766908537161725260207902129643542),(69,927828394320977935),(72,1044962121572868231),(73,12684992669),(76,8670956120623520407709),(77,129205234016395),(83,63140865388218089759947553059124158536),(84,87421577379936),(89,8523382168583398432918),(91,2535600813986079163033304862834720),(95,1040449725315235974),(96,12416622746),(98,100617327837352),(102,116562125316231),(103,129208053096587),(104,128650981580906),(106,579392512302747955108801609783),(109,1040432681274671254),(110,129206509478086),(112,7160203125073955357503323803738134),(114,986376289995956359),(115,1753174),(117,986401578494771278),(118,129204227383441),(119,103364428906630),(120,66498779238556251163148428),(121,15703859233),(122,927827845304074318),(131,113254932422687),(136,1053940179675463727),(138,129207784521867),(147,70730204160229230425260170),(149,12987489691780497276944),(150,1058466322848481437),(152,4421907005550534037919770333528096),(154,1058445978661765259),(155,1277980),(156,127247485691220458329268246),(157,113260167028769),(158,129205234032779),(164,15772434605),(165,100617461899414),(167,8670902046637505429537),(169,1049439330035351702),(171,1058466323317907595),(174,968374535870005312),(178,113809654857817),(179,10470162465),(180,8080520681630714650758),(186,113810192195723),(187,1058449277062430854),(188,129204831494301),(197,14228750536),(198,113812742332561),(199,299610809168213914324107051039),(201,995399433578709153),(204,981897974974750798),(206,119311441690777),(228,97024340732315224421179424),(230,390664928867130291536367067595805743661088),(253,11208310918),(254,11476746374),(255,12013617286),(256,15234842758),(257,1053936882281431087),(260,11342528646),(261,11610964102),(262,12147835014),(267,981902930159788167),(269,1917155),(288,69823804979453883109654575),(292,1040432130579177617),(294,100063947694134),(311,127247486258674562610159638),(336,129206173802669),(349,7674777888648294653999),(363,69823804979453883109933103),(379,12215287987),(386,98968060395688),(400,8523382168583801094294),(419,2028399433919380983149711151349784),(422,100615985381510),(468,1058466873409265803),(472,1058472920723677391),(504,1058466323519627468),(515,128655074705455),(518,716157013214765191),(557,1035913683047817277),(576,98967590600871),(579,765697708895248445),(583,14942272545964605792262),(597,36573843362474465589395478),(612,968361341395017863),(613,127008090284239),(666,1040455773166624934),(677,1884387),(691,794823699591872109683300106262),(715,123617129618052973334986786),(716,126454440779806),(729,9262121080),(731,129206173671594),(745,114363102060679),(765,1040449725315268631),(770,27808651527870649867649038),(771,1751918947952836614),(783,160949132097927575430135726094),(798,3383583),(801,119852807954519),(802,3547423),(804,32947139636544433371283490),(818,10551929453568162258958),(837,3547457),(841,113652309244507546731610189),(846,262473514573395310948597170186),(854,37783211944482009621430304),(856,12214599737),(858,29319845736440270485192726),(861,539804121272684916643828531232),(872,3514721),(873,122105197422654854925770786),(875,126453099315302),(881,128652122570858),(884,13651572465790865825842),(885,36574286124867380446691360),(893,37783396371375504784556064),(896,3416435),(900,203424282624101),(910,37783211921949166198521888),(911,14315123814493300858897),(915,3383667),(939,14630715485),(986,1058460275534053515),(996,113258959781966),(1002,9262121056),(1010,98967590600828),(1023,126456119214177),(1024,27808651550416138681237526),(1124,3449209),(1138,36574286084320138245832736),(1144,129207784562893),(1148,3394610784962370650134),(1157,968374535870169230),(1169,19647258394216945615552526),(1176,117657006293078),(1186,309520072249192106574746091552),(1189,3383643),(1196,9262121084),(1216,117659958714422),(1218,3416445),(1226,127007486197961),(1235,3416411),(1238,1558296054712688666),(1241,29319808824933322819051542),(1252,13824950319),(1262,15704260655),(1264,14631010397),(1267,1040445877024571527),(1276,1711436585998450748),(1278,968361340321185846),(1289,10604159006),(1290,128649974456375),(1292,1666400589724663858),(1302,10470228001),(1308,129207784038539),(1309,96718529974000387191210001),(1317,113257818792014),(1321,12215058489),(1322,932336942758183047),(1325,711652308370792478),(1328,114363102093451),(1339,981902930159517831),(1355,79174099320865),(1382,15975443353523779272733),(1383,4612122915974116999197),(1390,37783396384886302861164573),(1391,37783396411922746716946464),(1440,972895730905047175),(1452,1040450275608092807),(1460,1040450275608289415),(1471,1044962122311327951),(1475,129206508986507),(1479,4612122915974116933661),(1486,113261911916591),(1510,119861197455510),(1511,129206643671210),(1535,10604380193),(1558,87421443252359),(1575,968374535870095503),(1578,119861197004935),(1586,1040445877024596103),(1595,101167352037399),(1603,1558295504688332826),(1604,14362542169),(1620,824246703410593945),(1622,113812943659143),(1664,927840490828922958),(1665,15705358383),(1678,1040432681274515591),(1684,15705161775),(1687,10551749296938616569873),(1705,927827290380312637),(1710,15436726319),(1727,215421213946507966182341214239),(1728,240186664156269352916145717279),(1738,927841584031473721),(1751,927825092632322126),(1756,927827291655610446),(1759,106393515591103980252037152),(1762,1058460275534192779),(1783,932332544376094859),(1789,12987070831177367224352),(1804,932332544376094855),(1806,10201727009),(1807,968387730009702535),(1852,13825384526),(1853,510079051633395754579089604622),(1921,26297162157928485549760526),(1926,119857371389982),(1941,36574286124867380379582496),(1946,100066161795102),(1948,8043428983966091583535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2512264 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7c41e86b10c3d 0x190c2468f0307c6 0x18f436489a70082 0x9bc31f87010e12) (w 0x39c3328641021e 0x111c000800d000e 0x1e009801b0b16 0x6c00985fb0065)) (q (w 0x12c009400d8102 0x22c200fc0810036 0xce4248895031e 0x20ec41e80b7108d) (w 0x63c44340418f82 0xee4400404b90fa 0x9c23184650802 0x9e043808101c2))) (q (q (w 0x9c3ab83371afd 0xcc020804b091a 0x39c00f810f088e 0x1c15a82af001a) (w 0x1e00d858b0002 0xb5a006c24b0be5 0x7e29a8b7f04aa 0x17044228a150c3d)) (q (w 0x211450a8d80804f 0x170415a82af13ba 0x7c073810f004e 0x6c00380010436) (w 0x1b9c34940078026 0xe2412585970c92 0x1bac2fe85f305fe 0x14ac4c288c915be)))) (q (q (q (w 0x1443b986cb0d9a 0x284c3d8812d09c6 0xec44ca87a30f4e 0x1e4c00d855d082a) (w 0x1c00987b30f52 0x3cd4375401f8b16 0x3c3426d8a130f62 0x6c00984cb0f4e)) (q (w 0x1ec2013c01f000e 0x6c22387a7016e 0x1e8c2c587b30f26 0x1c00f87a5004e) (w 0x1e0008007007e 0x6e0038b9d0001 0x2324795800d068d 0x14ac1c28389070e))) (q (q (w 0x1de402a80ff0d9a 0x2604096808500a2 0x10544ca8819049a 0x39c40d88110f72) (w 0x36407805d0996 0x3440680b71031 0x111c40d87b9101e 0x162c02e84cb01ce)) (q (w 0x1c3cc801b080e 0x1d82003c0010026 0x20dc19683451a3a 0x4e07580ee801b) (w 0x354a00dc0f502ed 0x120200fc3710136 0x1fc060822f0076 0xc82013c3270656))))) (q (q (q (q (w 0x9c1738a19090a 0x12e2e380008067 0x36c19485710291 0x1c7426d832d09ae) (w 0x1462f683810d5a 0x16427784eb014d 0x261446483930bee 0x14e31f8641039a)) (q (w 0xb3c02982af0351 0x4c42e4055859a 0xa40068371003e 0x21840d48e7b1246) (w 0x4e2c5886b106e 0xcc2fb811d1b5d 0x1a0434287271192 0x7e4348837073a))) (q (q (w 0x47405985b50091 0xd1400687610f92 0x21a45258837003e 0xdc40bb401f90d6) (w 0xe741cd8137001a 0x216c2718567171e 0x21ac4348837003e 0x49401b802e8093)) (q (w 0x54182823707aa 0xdc4076807b02ee 0x5644a280e7026e 0x544024885d016e) (w 0x292c435858b00aa 0x21843e3883710d2 0x3aa017c0010aba 0x21741ce8049001a)))) (q (q (q (w 0x69431e80290d02 0x4c040808b005e 0x21842ae800100aa 0x21a452588370f8e) (w 0x1c2c5804b10d6 0x17dc0268dae8027 0x3b46dc402f90d2 0xcb41c980db13f2)) (q (w 0x1c9c385871b005e 0x21ac4348a4b0066 0x20dc00082d10e7a 0x121c6dc8ade805f) (w 0x52c680803b01da 0x3fc27187610492 0xce07b886b106e 0x36c182834b0ec1))) (q (q (w 0x4dc24780ed01f6 0x217402881590da6 0x9c01780150332 0x21840a8803301ce) (w 0x3dc43588690f8e 0x20dc00082d10e7a 0xbc15781a6805f 0x416682cf00a6)) (q (w 0x20dc3e388610aba 0x162c43588691496 0x239400687c8805f 0x138c5c78009008e) (w 0x13f400f885b021a 0x21a452588370f8e 0x38c0a8802f10d6 0x8dc0a980908013)))))) (q (q (q (q (q (w 0xdc403b81770076 0x5644a280e7026e 0x544004885d016e 0x21a452588370f8e) (w 0xbc07b858b10d6 0x354c26d86fa8013 0x3ac0278b69001a 0x21ac4348837003e)) (q (w 0x36c0498176803f 0x4dc196800d009e 0x216c2718b8f11ca 0x21a45258837003e) (w 0x2da400d403390d6 0x36c19686bb09b6 0x4dc1b8873d01da 0x2b744a280e71a5e))) (q (q (w 0xcc42e80b70052 0x4c07b802f0012 0x1f1c43080010b16 0x21ac4348a4b106e) (w 0x469480070096 0x46ae804b10be 0x2402f80008013 0x940ff81108013)) (q (w 0x106408a40138002 0x2d041f882168037 0xa62a5801b00d2 0x10640228bcf0575) (w 0xec410b80bf005f 0x240038001079e 0x152c47880288067 0xa600480070066)))) (q (q (q (w 0x1c4c3688dfb13b9 0x22142be84db0be6 0x1e45bf84cb0bce 0x86c68188ad115e) (w 0x170400480070052 0x43447c40298002 0x1c7c0af869d0c0e 0x21c007860508e2)) (q (w 0x2e1c017874d0772 0x137427085b3008e 0x1d5c4438019091a 0x227c42388b11126) (w 0x17042e284470fbe 0x7400880e70002 0x3e00380090052 0x1f52019c0411091))) (q (q (w 0xde07389590262 0xe640d4832d18ed 0x1ba4383868b0c8a 0x1dc04082e706e2) (w 0x173453087b500fe 0xbc2d485450ae2 0xdc20c80450036 0x39c008800f0066)) (q (w 0x7400085c1088e 0xd400480070052 0xa400e80010b8a 0x1b8a007c009000e) (w 0x2dc4ee4011804a 0x21dc4578011110a 0x7400788ad0fb6 0x111c00085c10052))))) (q (q (q (q (w 0x1baa007c0070012 0x136c786819d14b6 0xf3c26583b101ba 0x82008c7a70f62) (w 0x443d1801d016e 0x1ec43d98a130f4e 0x3c3ce8793088e 0x1664004858b000e)) (q (w 0x3c01f800f0002 0x171c08340078002 0x3ca004c0070002 0x3194000800f829e) (w 0x1c0048bff08fa 0x260038001005a 0x17c23e8c65001d 0x1c5ff80090002))) (q (q (w 0x1e00480010b32 0x80a004c1fd0015 0x44400582f7042a 0x460908a76801f) (w 0x6e00381350011 0x106c1d482a10325 0x9c1a6801502d2 0x1a200ac123036a)) (q (w 0xe6200ac015019e 0x314196834b0392 0x15c41b885b70652 0x28e4022813d00ca) (w 0x9c0ff8bcd189e 0x1ffc091890b02ba 0x540ab4021800e 0x2f3a00ac007069a)))) (q (q (q (w 0xd340228dc50832 0x1840214025800e 0x322409c40278242 0x49a014c0f70226) (w 0xb64f383d308ea 0xbe39e82d111c9 0x1f245ac84c909b6 0x39e44348d95026a)) (q (w 0x7c62a8020806b 0x242c627873d05a2 0x7e0038001006a 0x7c03380270f91) (w 0x6c694401f800e 0x2dc42e40218002 0x1704010801510d6 0x7c42d88690f8e))) (q (q (w 0x27246ae8d2910be 0x1cf200ac0010b8e 0x1e0416880e503ca 0x21ac73c8acf11ca) (w 0x864348d950d76 0x3473c840d005d 0x138c00a8021023e 0x21a44e4801f10b6)) (q (w 0x217c6ae8d29000e 0x62006c0010b8e 0x1cc42e87810a3e 0x216c271800d00c2) (w 0x1f1c42f8869003e 0x1c4e48d5d1a52 0x42e385c10b8a 0x86c1208d02801b))))))) (q (q (q (q (q (w 0x5600680010036 0x138c06a80d11e55 0x277440b8a15115a 0x170400a80e70036) (w 0x37bc4fe40158002 0x3200dc3130246 0x22b200fc015004a 0x21dc44288af016e)) (q (w 0x7c4ee80130fb6 0x170400380150036 0x4e00680010b8e 0x1ad436680291019) (w 0x39c08980f71b7e 0x224c24684aa802b 0x3c428b801510fa 0x15f42c380050072))) (q (q (w 0x15dc0b28a530066 0x7407380f714aa 0x7bc2e984691c3e 0x1f405881b70226) (w 0xac0c683b30006 0x26cc3b540059c32 0x16840028883111e 0x3c005809902f2)) (q (w 0x634233846903de 0x44c01585d301ce 0x740db80f7019a 0xc0588e191c3e) (w 0x17042e280070026 0xe00680010b8e 0x1f9429a81311261 0x83410581fb0dae)))) (q (q (q (w 0x19c05482010412 0x3ce2002c00700c2 0x224a007c057190e 0xf409585411476) (w 0x1b0c4a5868b0d92 0x39c4f08033001e 0x11f4233801d0802 0x279c1e9802708d2)) (q (w 0x2c4039806102a2 0x17042e38003000a 0x1c00680010b8a 0x1c0308010801f) (w 0x252c00b8acc8023 0x22ac22d84e10d86 0x21d440a8019135a 0x62c2508011003a))) (q (q (w 0x223c3c588f10a3e 0x220c44b87d71086 0x1840a8800f0a96 0xc0028cad00e6) (w 0x42e285c10b8e 0x340a007c007001a 0x14058800f005a 0x34001806700c2)) (q (w 0x42e285c10b8e 0x25c70e4003800e 0x2a002cca9069a 0x6d4011800900c6) (w 0x1c00181bd036e 0x6d40db8023000a 0x160038003037a 0x400280730275))))) (q (q (w 0x2a5a000c003000e 0x6d40db8023014a 0xc2002c1bd02ea 0x1cc0b38a2d185a) (w 0x1c0018001000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h73 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4033 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,Z1074,(R u120 Z2056 120),Z3614⟩,⟨Z520,(R u18 Z1302 18),(R Z2298 u47 47),Z3835⟩,⟨(R Z666 u73 73),Z1513,Z2656,Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R Z1903 u97 97),Z3372⟩,⟨⟨Z333,(R Z4150 u124 124),Z333,Z333⟩,(R u82 Z1120 82),Z2117,Z3675⟩,⟨Z556,Z1381,Z2335,Z3876⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2745,Z3969⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4072 u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,(R u98 Z1943 98),Z3463⟩,⟨Z353,(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3739⟩,⟨Z606,Z1411,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z780,Z1763,(R u63 (R u55 Z2821 55) 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R Z2006 u111 111),Z3546⟩,⟨(R u1 Z415 1),(R u120 Z1218 120),Z2228,Z3794⟩,⟨Z632,Z1481,Z2598,Z3928⟩,⟨Z797,(R u34 Z1800 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4038,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,(R u82 Z901 82),Z1875,Z3318⟩,⟨⟨Z309,(R Z4132 u126 126),Z309,Z309⟩,(R u18 Z1083 18),(R u57 Z2067 57),Z3618⟩,⟨Z528,(R u82 Z1319 82),Z2307,Z3854⟩,⟨Z671,Z1520,(R Z2697 u124 124),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,Z949,(R u34 Z1916 34),Z3417⟩,⟨⟨Z340,(R Z4156 u124 124),Z340,Z340⟩,(R u55 Z1133 55),(R u34 Z2131 34),Z3697⟩,⟨(R Z560 u73 73),(R (R Z1392 u95 95) u123 123),Z2343,Z3895⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1723 34),(R (R Z2750 u119 119) u125 125),Z3973⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4078 u96 96) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z984 18),(R u55 Z1961 55),Z3489⟩,⟨Z395,(R (R Z1181 u95 95) u119 119),Z2200,Z3758⟩,⟨Z613,Z1423,Z2511,Z3912⟩,⟨Z784,Z1779,(R (R u55 Z2829 55) u56 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,Z2011,Z3574⟩,⟨(R Z483 u2 2),Z1236,Z2233,Z3801⟩,⟨Z643,(R (R Z1496 u95 95) u125 125),(R u55 Z2607 55),Z3933⟩,⟨Z814,(R u34 Z1812 34),(R u57 Z2968 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z907 82),Z1886,Z3327⟩,⟨⟨Z317,(R Z4136 u112 112),Z317,Z317⟩,(R u18 Z1094 18),(R u57 Z2080 57),Z3633⟩,⟨Z532,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3861⟩,⟨Z712,(R (R Z1552 u96 96) u126 126),(R u55 Z2704 55),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4063 u124 124),Z159,Z159⟩,Z960,(R u34 Z1923 34),Z3439⟩,⟨⟨Z344,(R (R Z4167 u124 124) u126 126),Z344,Z344⟩,(R u55 Z1142 55),(R u98 Z2145 98),Z3716⟩,⟨Z565,Z1398,Z2364,Z3899⟩,⟨Z761,(R u98 Z1737 98),Z2773,(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4085 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z998 82),(R u55 Z1974 55),Z3496⟩,⟨Z401,Z1190,(R Z2218 u111 111),Z3762⟩,⟨Z618,Z1455,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z789,Z1790,(R u120 Z2901 120),Z3998⟩⟩,⟨⟨⟨Z262,Z4116,Z262,Z262⟩,Z1058,Z2026,Z3582⟩,⟨Z504,(R u57 Z1251 57),Z2242,Z3817⟩,⟨Z652,Z1500,Z2636,(R Z3939 u126 126)⟩,⟨Z830,(R u98 Z1827 98),Z3087,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4048 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z914 82),Z1894,Z3337⟩,⟨⟨Z329,Z4142,Z329,Z329⟩,(R u82 Z1109 82),(R (R Z2112 u73 73) u97 97),Z3641⟩,⟨Z546,(R (R Z1363 u31 31) u59 59),Z2330,Z3868⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),(R Z2725 u61 61),Z3964⟩⟩,⟨⟨⟨Z175,(R Z4068 u96 96),Z175,Z175⟩,Z964,(R u98 Z1936 98),Z3456⟩,⟨Z348,Z1156,Z2170,Z3724⟩,⟨Z588,Z1403,Z2450,(R Z3903 u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R u120 Z2795 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4101 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),Z1988,Z3524⟩,⟨Z405,Z1211,(R (R Z2222 u111 111) u123 123),Z3769⟩,⟨Z622,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨Z793,(R Z1795 u97 97),(R u128 (R u120 Z2905 120) 128),Z4006⟩⟩,⟨⟨⟨Z287,(R Z4122 u124 124),Z287,Z287⟩,Z1069,(R u120 Z2043 120),Z3594⟩,⟨Z513,(R (R Z1286 u73 73) u121 121),(R (R Z2270 u112 112) u124 124),Z3823⟩,⟨Z659,Z1504,(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z886 18),Z1854,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z302,Z4127,Z302,Z302⟩,Z1076,(R Z2059 u112 112),Z3615⟩,⟨Z522,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3837⟩,⟨(R Z667 u73 73),Z1515,(R Z2670 u56 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,Z1905,Z3395⟩,⟨⟨Z334,(R Z4151 u126 126),Z334,Z334⟩,Z1126,(R u34 Z2122 34),Z3680⟩,⟨Z557,(R Z1388 u95 95),Z2337,Z3878⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3970⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4073 u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z971 18),(R u98 Z1948 98),Z3465⟩,⟨Z377,(R Z1178 u119 119),(R (R Z2195 u47 47) u59 59),Z3741⟩,⟨Z609,Z1412,(R (R Z2460 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z781,Z1769,(R u63 (R u55 Z2823 55) 63),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4107,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1038,(R (R Z2008 u111 111) u119 119),Z3555⟩,⟨(R u1 Z417 1),(R u120 Z1224 120),Z2229,Z3795⟩,⟨Z633,Z1490,(R u55 Z2600 55),Z3929⟩,⟨Z804,(R u34 Z1801 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u82 Z902 82),Z1880,Z3319⟩,⟨⟨Z310,(R Z4133 u112 112),Z310,Z310⟩,(R u18 Z1087 18),(R u57 Z2070 57),Z3619⟩,⟨Z529,(R u82 Z1322 82),Z2320,Z3858⟩,⟨Z690,Z1532,Z2700,Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,(R u34 Z1917 34),Z3432⟩,⟨⟨Z341,(R Z4157 u126 126),Z341,Z341⟩,Z1135,(R u34 Z2132 34),Z3703⟩,⟨(R Z561 u73 73),(R (R Z1393 u95 95) u123 123),Z2345,Z3896⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3974⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4079,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z985 18),(R u55 Z1964 55),Z3491⟩,⟨Z396,Z1182,Z2205,Z3759⟩,⟨Z614,Z1428,(R (R Z2538 u97 97) u121 121),Z3913⟩,⟨Z785,Z1780,(R u120 Z2898 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4113 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,Z2013,Z3575⟩,⟨(R Z484 u2 2),(R u57 Z1239 57),Z2235,Z3810⟩,⟨Z646,(R (R Z1497 u95 95) u125 125),Z2623,Z3934⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1813 34),(R u57 Z2969 57),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z909 82),Z1887,Z3328⟩,⟨⟨Z318,(R (R Z4139 u112 112) u124 124),Z318,Z318⟩,(R u18 Z1095 18),(R u57 Z2083 57),Z3635⟩,⟨Z543,Z1341,(R (R Z2326 u111 111) u125 125),Z3863⟩,⟨Z713,Z1617,Z2706,Z3961⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4064 u126 126),(R Z164 u2 2),(R Z164 u2 2)⟩,Z961,(R u34 Z1924 34),Z3445⟩,⟨Z345,(R u55 Z1145 55),(R u98 Z2148 98),Z3718⟩,⟨Z574,Z1399,(R (R Z2376 u112 112) u126 126),Z3900⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),(R Z2776 u56 56),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z999 82),(R u55 Z1977 55),Z3498⟩,⟨Z402,Z1196,(R (R Z2219 u111 111) u123 123),Z3763⟩,⟨Z619,Z1464,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨Z790,Z1791,(R u128 (R u120 Z2902 120) 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z263,Z4117,Z263,Z263⟩,Z1063,Z2029,Z3589⟩,⟨(R (R Z509 u66 66) u73 73),Z1256,Z2243,Z3818⟩,⟨Z653,Z1501,(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R (R Z3092 u59 59) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4049 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R Z916 u66 66) 82),Z1898,Z3339⟩,⟨⟨Z330,Z4143,Z330,Z330⟩,(R u82 Z1113 82),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3651⟩,⟨Z547,(R (R Z1364 u31 31) u59 59),Z2331,Z3873⟩,⟨Z721,(R (R Z1630 u31 31) u64 64),Z2732,Z3965⟩⟩,⟨⟨⟨Z184,(R Z4069 u96 96),Z184,Z184⟩,Z966,(R u98 Z1937 98),Z3458⟩,⟨Z350,Z1158,Z2174,Z3733⟩,⟨Z590,Z1404,Z2453,Z3904⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,(R Z2804 u126 126),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4103,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),Z1991,Z3525⟩,⟨(R u1 Z408 1),(R u120 Z1212 120),Z2223,Z3773⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨Z794,(R Z1796 u97 97),(R u120 (R Z2908 u119 119) 120),Z4007⟩⟩,⟨⟨⟨Z288,(R Z4123 u126 126),Z288,Z288⟩,Z1070,Z2044,Z3595⟩,⟨Z517,Z1288,(R (R Z2275 u112 112) u124 124),Z3824⟩,⟨Z660,Z1507,(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z3196,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z890 18),Z1866,(R Z3202 u61 61)⟩,⟨⟨Z305,Z4128,Z305,Z305⟩,(R u18 Z1077 18),Z2064,Z3616⟩,⟨Z524,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3840⟩,⟨(R Z669 u73 73),Z1516,(R u120 Z2679 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,Z940,(R u34 Z1906 34),Z3399⟩,⟨⟨Z335,(R Z4152 u126 126),Z335,Z335⟩,Z1129,(R u34 Z2125 34),Z3684⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),Z2339,Z3879⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3971⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4074 u96 96),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z981 18),Z1955,Z3467⟩,⟨Z378,(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3745⟩,⟨Z611,Z1413,Z2488,Z3910⟩,⟨Z782,Z1777,(R u63 (R u55 Z2824 55) 63),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1046,(R (R Z2009 u111 111) u119 119),Z3559⟩,⟨(R u1 Z424 1),(R u120 Z1227 120),Z2230,Z3799⟩,⟨Z634,(R Z1494 u95 95),(R u55 Z2601 55),Z3930⟩,⟨Z805,(R u34 Z1810 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z903 82),Z1881,Z3321⟩,⟨⟨Z314,(R Z4134 u112 112),Z314,Z314⟩,(R u18 Z1088 18),(R u57 Z2076 57),Z3620⟩,⟨Z530,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3859⟩,⟨Z694,Z1534,(R u55 Z2701 55),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,Z951,(R u34 Z1918 34),Z3434⟩,⟨⟨Z342,(R Z4160 u124 124),Z342,Z342⟩,(R u55 Z1136 55),(R u34 Z2135 34),Z3704⟩,⟨(R Z562 u73 73),Z1394,Z2351,Z3897⟩,⟨Z751,(R u98 Z1735 98),Z2753,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4081,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z986 18),(R u55 Z1968 55),Z3493⟩,⟨Z399,Z1184,Z2211,Z3760⟩,⟨Z615,(R (R Z1446 u96 96) u124 124),(R (R Z2539 u97 97) u121 121),(R Z3916 u124 124)⟩,⟨Z786,Z1781,(R u128 (R u120 Z2899 120) 128),Z3996⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,Z1053,Z2016,Z3578⟩,⟨Z497,(R u57 Z1242 57),Z2239,Z3813⟩,⟨Z647,(R Z1498 u125 125),Z2624,Z3935⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1815 34),(R u57 Z2972 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),Z1892,Z3331⟩,⟨⟨Z320,(R (R Z4140 u112 112) u126 126),Z320,Z320⟩,(R u82 Z1103 82),Z2086,Z3637⟩,⟨Z544,Z1344,(R (R Z2328 u111 111) u125 125),Z3864⟩,⟨Z718,Z1618,Z2710,Z3962⟩⟩,⟨⟨⟨Z172,(R Z4065 u96 96),Z172,Z172⟩,Z962,Z1929,Z3451⟩,⟨Z346,(R u55 Z1148 55),(R u98 Z2152 98),Z3719⟩,⟨Z581,Z1400,(R (R Z2381 u112 112) u126 126),Z3901⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R u120 Z2782 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4093,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1000 82),(R Z1980 u47 47),Z3505⟩,⟨Z403,Z1199,(R Z2220 u123 123),Z3764⟩,⟨Z620,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨Z791,Z1792,(R u128 (R u120 Z2903 120) 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4118,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1064,(R u120 Z2040 120),Z3591⟩,⟨(R (R Z510 u66 66) u73 73),Z1262,Z2253,Z3820⟩,⟨Z654,Z1502,(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R Z3093 u59 59) u64 64),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4050 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z917,(R Z1900 u97 97),Z3341⟩,⟨⟨Z331,Z4144,Z331,Z331⟩,(R u82 Z1115 82),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3661⟩,⟨Z548,(R (R Z1366 u31 31) u59 59),Z2332,Z3874⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),Z2733,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z4070 u96 96) u112 112),Z185,Z185⟩,Z967,(R u98 Z1938 98),Z3460⟩,⟨Z351,Z1161,(R (R Z2191 u47 47) u59 59),Z3735⟩,⟨Z593,Z1406,(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨Z777,Z1753,(R u63 (R u55 Z2817 55) 63),Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1011 82),Z1997,Z3536⟩,⟨(R u1 Z411 1),Z1214,Z2224,Z3774⟩,⟨Z630,Z1478,Z2594,(R Z3925 u96 96)⟩,⟨Z795,(R Z1798 u97 97),(R u57 Z2922 57),Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4124 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1071,(R u120 Z2047 120),Z3596⟩,⟨Z518,(R u18 Z1297 18),Z2276,Z3830⟩,⟨Z664,Z1509,Z2647,(R Z3946 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R (R Z3198 u61 61) u64 64),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R Z900 u2 2) 18),Z1867,Z3317⟩,⟨⟨Z308,(R Z4131 u124 124),Z308,Z308⟩,(R u18 Z1082 18),Z2065,Z3617⟩,⟨Z525,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3841⟩,⟨(R Z670 u73 73),Z1519,(R u120 Z2680 120),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z948,(R u34 Z1911 34),Z3412⟩,⟨⟨Z336,Z4153,Z336,Z336⟩,Z1130,(R u34 Z2128 34),Z3688⟩,⟨(R Z559 u73 73),(R (R Z1390 u95 95) u123 123),Z2341,Z3881⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1719 34),(R Z2749 u119 119),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4077 u96 96) u124 124),Z194,Z194⟩,(R u18 Z983 18),Z1958,Z3488⟩,⟨Z379,(R (R Z1180 u95 95) u119 119),Z2198,Z3756⟩,⟨Z612,Z1415,(R u57 Z2499 57),Z3911⟩,⟨Z783,Z1778,(R u63 (R u55 Z2826 55) 63),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1048,(R (R Z2010 u111 111) u119 119),Z3572⟩,⟨(R u1 Z426 1),Z1235,Z2231,Z3800⟩,⟨Z639,(R (R Z1495 u95 95) u125 125),(R u55 Z2606 55),(R Z3931 u112 112)⟩,⟨Z808,(R u34 Z1811 34),(R u57 Z2966 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4041 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z906 82),Z1882,Z3325⟩,⟨⟨Z315,(R Z4135 u112 112),Z315,Z315⟩,(R u18 Z1089 18),Z2077,Z3632⟩,⟨Z531,(R u82 Z1328 82),(R Z2324 u111 111),Z3860⟩,⟨Z695,(R (R Z1548 u96 96) u126 126),(R u55 Z2703 55),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,Z952,(R u34 Z1922 34),Z3437⟩,⟨⟨Z343,(R Z4161 u126 126),Z343,Z343⟩,(R u55 Z1139 55),(R u34 Z2137 34),Z3706⟩,⟨(R Z564 u73 73),Z1395,Z2362,Z3898⟩,⟨Z755,(R u98 Z1736 98),Z2762,Z3976⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4083,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z997 82),(R u55 Z1970 55),Z3495⟩,⟨Z400,Z1187,(R (R Z2217 u111 111) u123 123),Z3761⟩,⟨Z616,Z1447,(R u34 (R u18 Z2551 18) 34),(R Z3917 u126 126)⟩,⟨Z787,Z1789,(R u128 (R u120 Z2900 120) 128),Z3997⟩⟩,⟨⟨⟨Z261,(R Z4115 u112 112),Z261,Z261⟩,Z1057,Z2020,Z3579⟩,⟨Z498,(R u57 Z1248 57),Z2240,Z3816⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),Z2630,(R Z3938 u124 124)⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),Z2977,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z912 82),Z1893,Z3333⟩,⟨⟨Z328,Z4141,Z328,Z328⟩,(R u82 Z1107 82),Z2091,Z3639⟩,⟨Z545,Z1355,Z2329,Z3866⟩,⟨Z719,(R (R Z1628 u31 31) u64 64),(R u55 Z2713 55),Z3963⟩⟩,⟨⟨⟨Z173,(R Z4067 u96 96),Z173,Z173⟩,Z963,(R u98 Z1932 98),Z3452⟩,⟨Z347,(R Z1150 u31 31),(R u98 Z2154 98),Z3722⟩,⟨Z587,Z1401,Z2446,Z3902⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2783 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4099 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1007 82),Z1985,Z3521⟩,⟨Z404,(R Z1205 u56 56),(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨Z792,(R Z1794 u97 97),(R u120 Z2904 120),Z4005⟩⟩,⟨⟨⟨Z275,Z4119,Z275,Z275⟩,Z1065,Z2041,Z3593⟩,⟨Z512,(R (R Z1285 u73 73) u121 121),Z2258,Z3821⟩,⟨Z658,Z1503,(R Z2643 u119 119),Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z3094 u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,(R Z1901 u97 97),Z3352⟩,⟨⟨Z332,(R Z4149 u124 124),Z332,Z332⟩,(R u82 Z1119 82),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3670⟩,⟨Z555,(R (R Z1367 u31 31) u59 59),Z2333,Z3875⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2736,Z3967⟩⟩,⟨⟨⟨Z187,(R Z4071 u96 96),Z187,Z187⟩,Z969,(R u98 Z1942 98),Z3462⟩,⟨Z352,Z1167,(R Z2192 u47 47),Z3737⟩,⟨Z600,Z1407,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z779,Z1754,(R u63 (R u55 Z2820 55) 63),Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4105 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R (R Z2005 u111 111) u119 119),Z3543⟩,⟨(R u1 Z414 1),(R u120 Z1215 120),Z2226,Z3793⟩,⟨Z631,Z1479,(R u55 Z2595 55),Z3926⟩,⟨Z796,Z1799,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4125,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1072,(R u120 Z2053 120),Z3613⟩,⟨Z519,(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3833⟩,⟨(R Z665 u73 73),Z1510,Z2655,Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R (R Z3199 u61 61) u64 64),(R Z4032 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
