import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2569662 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659958689846) (lf 90119) (lf 90119)) (lf 3288670247) (lf 15638012041) (lf 1702428836518248506)) (node (node (lf 25840603750407) (lf 15435874400) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622121) (lf 16443482325) (lf 3522863)) (node (lf 118209782145171) (lf 101717107957911) (lf 1585320401054597152) (lf 3309941)) (node (lf 53328528793629) (lf 106115557187741) (lf 9298240007368016167116) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 13758980237) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 16912449637) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 1777753) (lf 3522881)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 1892455) (lf 9663922192)) (node (lf 106113677893777) (lf 1441187618913452064) (lf 64329148424243) (lf 1966110))) (node (node (node (lf 900812294115631238) (lf 133053792796736) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 132505178546321) (lf 3482023)) (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 119311441666201) (lf 3277139)) (node (lf 10537361547) (lf 106115288604825) (lf 66527500754985) (lf 10939990040)) (node (lf 1482915) (lf 1745097) (lf 66528305913909) (lf 1335392))) (node (node (node (lf 13624369291) (lf 15435874382) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 1744981) (lf 3522847)) (node (lf 30238650343447) (lf 12685058227) (lf 53332555767837) (lf 3309923)) (node (lf 121508719730829) (lf 103366643826842) (lf 130307900334283) (lf 10469269532)) (node (lf 100617059377319) (lf 1646665) (lf 66527500640313) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 15772262603) (lf 8389369917)) (node (node (lf 96216999387275) (lf 16643981408) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 48934106587159) (lf 3359031)) (node (lf 963870385950048390) (lf 101167352135846) (lf 133606435250403) (lf 3449251)) (node (lf 35736342749201) (lf 103916399599773) (lf 9298240007367613317292) (lf 11677319198))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 15906611405) (lf 2040049)) (node (node (lf 7674638256168252850312) (lf 133056342933606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 66526963769431) (lf 3227973)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 319523) (lf 12953559217) (lf 134706483585203) (lf 11678277678))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 63227757764691) (lf 3424537)) (node (lf 12013756563) (lf 8929061901273685835922) (lf 1117012018828214424) (lf 3424599)) (node (lf 837755303000948874) (lf 1531963) (lf 132506789404873) (lf 105563317338136)) (node (lf 1482925) (lf 1876181) (lf 136905641320629) (lf 15704809578))) (node (node (node (lf 112710479093899) (lf 16643981390) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417102) (lf 5704933397) (lf 3309861)) (node (lf 30238650327059) (lf 12416622741) (lf 12839492372788570325020) (lf 3457383)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 129758144512202) (lf 102265050841116)) (node (lf 127005875314855) (lf 5973352521) (lf 1693419987324829752) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 136351656640566) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 1679437) (lf 16980549853)) (node (node (lf 97316511015053) (lf 15704342629) (lf 97316511015053) (lf 97316511015053)) (lf 106114751783057) (lf 1540278906820018198) (lf 3522871)) (node (lf 84122774184073) (lf 100617260679318) (lf 827491) (lf 3187075)) (node (lf 53328528777233) (lf 106115557073053) (lf 16175177905) (lf 548894))) (node (node (node (lf 7305658333200028598407) (lf 12885540928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 1504246261309063182) (lf 3162371)) (node (node (lf 1812111379) (lf 133056611369066) (lf 1812111379) (lf 1812111379)) (lf 100617462112403) (lf 66526963769429) (lf 3244363)) (node (lf 17044376608779) (lf 136901614297269) (lf 128108608643239) (lf 9664462864)) (node (lf 1368227) (lf 12953460897) (lf 134156727763122) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 1966147) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 118211795902611) (lf 3326235)) (node (lf 86321931657363) (lf 7852171315) (lf 14161633435) (lf 3244381)) (node (lf 85837127663781805736280084) (lf 3959840795) (lf 132506789159081) (lf 10201333784)) (node (lf 1368103) (lf 56630687948871) (lf 9298276040563618513108) (lf 16241680498))) (node (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218744414351) (lf 6241820693) (lf 3309863)) (node (lf 47830836371463) (lf 16443154581) (lf 14832738461) (lf 3211625)) (node (lf 1288047087694594070) (lf 35738221977629) (lf 1941613) (lf 117658213859356)) (node (lf 127005338427527) (lf 14027399367) (lf 136904835801273) (lf 16107552814)))) (node (node (node (node (lf 4764852231) (lf 12482887738) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 5436448781) (lf 16980353213)) (node (node (lf 114910844559503) (lf 16241279077) (lf 114910844559503) (lf 114910844559503)) (lf 132503030833297) (lf 118761685926038) (lf 3408193)) (node (lf 119309428007063) (lf 35737953558569) (lf 1876195) (lf 3506557)) (node (lf 53330676293657) (lf 1581121) (lf 1085497268139327664) (lf 827422))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 53331750412365) (lf 3293443)) (node (node (lf 5570256915) (lf 16644964472) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 66526963769369) (lf 3457359)) (node (lf 10404224881745549475850) (lf 101717107875993) (lf 127558852591782) (lf 136349106503696)) (node (lf 434217) (lf 680003) (lf 68727597867123) (lf 639011))) (node (node (node (lf 10403045515) (lf 14362001486) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 14430134419) (lf 3408159)) (node (lf 954862087519248530) (lf 4094074901) (lf 120960373571738) (lf 3490145)) (node (lf 103914386186381) (lf 103916399583387) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 56628540203047) (lf 127008023044231) (lf 2039929) (lf 16912769148))) (node (node (node (lf 43433863553039) (lf 133055269191766) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 14295916693) (lf 3359023)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 53332555800657) (lf 3285391)) (node (lf 1318945) (lf 68723839311901) (lf 132507057873069) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 1024059) (lf 102266795671606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214599734) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 8560262142083443769480) (lf 2072701)) (node (node (lf 43432789794823) (lf 15704342624) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 14832803989) (lf 3277107)) (node (lf 118209782145159) (lf 101717107859607) (lf 1859683) (lf 3252619)) (node (lf 18144022437905) (lf 139101174472891) (lf 9298240007368016167084) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 14832771277) (lf 2072825)) (node (node (lf 7674566190327676371080) (lf 16913309820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 53332287348821) (lf 3547567)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 57731273482311) (lf 95667175669776)) (node (lf 106113677861009) (lf 1441187618913386528) (lf 7718199347) (lf 16241279006))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 131955422757064) (lf 3514795)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 136903762043033) (lf 3293523)) (node (lf 12550643867) (lf 136901614182553) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 1417385) (lf 1876169) (lf 112434676543674628493180980) (lf 1876131))) (node (node (node (lf 13624500363) (lf 15704342606) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 5973385299) (lf 3178789)) (node (lf 47830836387863) (lf 12148170901) (lf 68725987057741) (lf 3342691)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 130307900334251) (lf 10940022812)) (node (lf 96218610196615) (lf 5436416071) (lf 1693419988130267224) (lf 11677581358)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 13758980235) (lf 68727329235005)) (node (node (lf 96216999387271) (lf 16912449632) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 1540279456911474758) (lf 3424567)) (node (lf 1253401) (lf 101167352135830) (lf 1053968771944571042) (lf 3506553)) (node (lf 53328528793617) (lf 139100906021037) (lf 16175177961) (lf 12214255646))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 14832738445) (lf 2040001)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 53332287348761) (lf 3260741)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 1612345848116068390) (lf 9664225296)) (node (lf 352291) (lf 12953559201) (lf 133605898215603) (lf 12214255651))) (node (node (node (lf 5033287691) (lf 786499) (lf 5033287691) (lf 5033287691)) (lf 3288702989) (lf 12470512450370236071954) (lf 3490073)) (node (lf 14161240211) (lf 1482805) (lf 14832787659) (lf 3473751)) (node (lf 1286173) (lf 4094124083) (lf 132506789404841) (lf 10201096216)) (node (lf 1876141) (lf 125358554317000) (lf 139104664576213) (lf 1966115))) (node (node (node (lf 95118293082253) (lf 16912449614) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899384334) (lf 7852466261) (lf 3326245)) (node (lf 47830836371475) (lf 16443187381) (lf 16980353237) (lf 3506535)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 129758144512170) (lf 105563585773596)) (node (lf 127004935774343) (lf 7047094345) (lf 16712114361) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 5436448843) (lf 16980549821)) (node (node (lf 114908697059469) (lf 15705350250) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607919) (lf 119311441748119) (lf 3277117)) (node (lf 101715094462613) (lf 1515577) (lf 860261) (lf 3219847)) (node (lf 53330676293661) (lf 139101174472861) (lf 16175145169) (lf 639006))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 1504246261309030414) (lf 3187075)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 53332287332377) (lf 3342667)) (node (lf 32437673631771) (lf 106115288719529) (lf 127008828350631) (lf 128652524994576)) (node (lf 1400995) (lf 869298094524989600) (lf 1099011914909499570) (lf 12885426211))) (node (node (node (lf 10403029131) (lf 16241279043) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 16309199059) (lf 3391773)) (node (lf 117108257235091) (lf 4094107701) (lf 14765670602) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 3959775259) (lf 9150666052579048063176) (lf 126454038577176)) (node (lf 30239724216359) (lf 127008023060679) (lf 9150688575524852891828) (lf 16643981347))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 14564368595) (lf 3162411)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 16980353181) (lf 3309929)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 13429720636300764741676) (lf 10469769244)) (node (lf 127005875298439) (lf 14564270279) (lf 1121530463204868280) (lf 133052584837166)))) (node (node (node (node (lf 2617434119) (lf 117660227125306) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 14027432139) (lf 139104664527069)) (node (node (lf 97316510998665) (lf 16242221170) (lf 97316510998665) (lf 97316510998665)) (lf 106114751733905) (lf 972895731106496662) (lf 3440961)) (node (lf 101715094446217) (lf 35737953558553) (lf 1908965) (lf 3383707)) (node (lf 53330676293649) (lf 35738222010417) (lf 1990771) (lf 1875998))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 53331750412361) (lf 3326211)) (node (node (lf 5570453523) (lf 16913399932) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 136903762043093) (lf 3490127)) (node (lf 102814874558611) (lf 136901614297257) (lf 127008761233574) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 811075) (lf 66528306159701) (lf 1335374))) (node (node (node (lf 11476787339) (lf 786510) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 133605092909203) (lf 3440927)) (node (lf 1237015) (lf 7852236853) (lf 14094516378) (lf 3514795)) (node (lf 121508719763613) (lf 102816351084699) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 88858040197222780681601030) (lf 126458200129735) (lf 66528306077785) (lf 100067235512366))) (node (node (node (lf 25840603750411) (lf 136353804124246) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 14832836821) (lf 3440943)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 1585320401323098192) (lf 3482023)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 139104127639757) (lf 128653330300956)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 942187) (lf 105565330604086))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 1663051) (lf 8389566557)) (node (node (lf 43433863536647) (lf 1966176) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783085) (lf 16443416725) (lf 3309875)) (node (lf 819738705199775878) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 35736342749209) (lf 103916399665309) (lf 8855504637150434525356) (lf 286750))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 25841543503883) (lf 15906513101) (lf 2072817)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 66526426882133) (lf 3178821)) (node (lf 7969822190145161576596) (lf 66524816023605) (lf 57731273252903) (lf 100065222246416)) (node (lf 105563922071704) (lf 1441187618644951072) (lf 63228563054643) (lf 16643981342))) (node (node (node (lf 1138699) (lf 138551351017536) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 114912656949392) (lf 3547567)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 136903761928345) (lf 3342675)) (node (lf 12550627475) (lf 9150449853405433594024) (lf 13282196222757233557544) (lf 100065759117336)) (node (lf 1482921) (lf 1745101) (lf 139104933028083) (lf 15436374118))) (node (node (node (lf 86321394720907) (lf 1966158) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 6241820755) (lf 3195173)) (node (lf 30238247673863) (lf 16443154611) (lf 53332555702301) (lf 3359079)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 130307900137643) (lf 95667980976156)) (node (lf 127005338443943) (lf 5973286983) (lf 1693419988130267192) (lf 117659421818926)))) (node (node (node (node (lf 1335435) (lf 16107618358) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 15772246155) (lf 14020088509751603462204)) (node (node (lf 79174434898054) (lf 15435874405) (lf 79174434898054) (lf 79174434898054)) (lf 97318524493969) (lf 1540279456911474710) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 1089997568963535010) (lf 3539321)) (node (lf 53330676293663) (lf 139100906021021) (lf 132507057856689) (lf 12482723870))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 44535523106831) (lf 1974465)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3293509)) (node (lf 1269787) (lf 106115288719541) (lf 1612345298024710182) (lf 9664315408)) (node (lf 417827) (lf 12953526449) (lf 134156727894226) (lf 12215148598))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 14430150867) (lf 3522841)) (node (lf 14161436819) (lf 3825639475) (lf 14832787611) (lf 3490135)) (node (lf 33537051025429) (lf 4094124075) (lf 136904835915977) (lf 10201186328)) (node (lf 1876149) (lf 1630279) (lf 139104664576181) (lf 1966243))) (node (node (node (lf 112710479126669) (lf 14362083414) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 5973385237) (lf 3162407)) (node (lf 47832446984211) (lf 12685058197) (lf 14832803997) (lf 3539303)) (node (lf 17044242358287) (lf 68723839311931) (lf 129758144315562) (lf 10469531676)) (node (lf 100617059360903) (lf 5436416009) (lf 16712016089) (lf 126455514972206)))) (node (node (node (node (lf 1006706695) (lf 105565599039546) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 6241755211) (lf 16980484317)) (node (node (lf 114908697059465) (lf 1966181) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849681) (lf 118761685926086) (lf 3350935)) (node (lf 119307280507029) (lf 35737953558581) (lf 893029) (lf 3391869)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 16175145137) (lf 14362001438))) (node (node (node (lf 110510650499207) (lf 12885688384) (lf 110510650499207) (lf 110510650499207)) (lf 102816082649227) (lf 1504245711217672206) (lf 3227907)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 66526963769417) (lf 3359055)) (node (lf 32437673615379) (lf 106115288719513) (lf 127558852821190) (lf 16107307024)) (node (lf 1466531) (lf 581699) (lf 133605831098546) (lf 12886237248))) (node (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 14295916691) (lf 3522845)) (node (lf 99516339658901) (lf 3825639445) (lf 14765670554) (lf 3375457)) (node (lf 103914386186389) (lf 103916399648939) (lf 9150666052579048063144) (lf 128653061865496)) (node (lf 56628003282983) (lf 118210990497927) (lf 9298262528114529304756) (lf 16644333688))) (node (node (node (lf 25840603766799) (lf 128657222615126) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 14832804051) (lf 3309867)) (node (lf 47832446984199) (lf 1499191) (lf 139103053717661) (lf 3342697)) (node (lf 1288047087694561294) (lf 35738221912093) (lf 139104396091627) (lf 10469810204)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 1024115) (lf 136351119769646)))) (node (node (node (node (lf 9597689991) (lf 12483035194) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 14832738507) (lf 139104664395965)) (node (node (lf 114910844559501) (lf 16643981413) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 118761685827734) (lf 3473729)) (node (lf 119307280490633) (lf 66524816023607) (lf 1941733) (lf 83572547584016)) (node (lf 88521223381137) (lf 35737953509409) (lf 7852679251) (lf 15435874334))) (node (node (node (lf 110512261177481) (lf 128655746220096) (lf 110512261177481) (lf 110512261177481)) (lf 6862972516324592599178) (lf 53331750412305) (lf 3350935)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 133603213631667) (lf 119311441764505) (lf 3539279)) (node (lf 10537361555) (lf 136901614297241) (lf 1908841) (lf 85772107743256)) (node (lf 1384611) (lf 11953940565911115726914) (lf 66528306159669) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 827470) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 16309182611) (lf 3473695)) (node (lf 17044108140563) (lf 7852171285) (lf 1810525) (lf 3539297)) (node (lf 103914386137229) (lf 846779546229620890) (lf 1925227) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 117661167575174) (lf 66528306077753) (lf 102266258800686))) (node (node (node (lf 43432789794827) (lf 138552827412566) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 16443449557) (lf 3457327)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 1585320401323098144) (lf 3178869)) (node (lf 18144022470673) (lf 106115557187765) (lf 139104127639725) (lf 16107405340)) (node (lf 8486322024707295297670) (lf 15638143177) (lf 942139) (lf 12214362166))))) (node (node (node (node (node (lf 1204359) (lf 15369420854) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 12175328511995280900106) (lf 8389566525)) (node (node (lf 43433863667727) (lf 16241279072) (lf 43433863667727) (lf 43433863667727)) (lf 97318524526737) (lf 1761367) (lf 3326259)) (node (lf 963853893275631750) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 53328528793625) (lf 139100906021045) (lf 9298226494919463764140) (lf 1335326))) (node (node (node (lf 11208351879) (lf 16107651130) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 14027432077) (lf 2072769)) (node (node (lf 7674638256168252850316) (lf 16108011622) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 53332287348809) (lf 3195205)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 105563922071696) (lf 12953559225) (lf 134706483716275) (lf 16912449566))) (node (node (node (lf 1812062219) (lf 639043) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 1728595) (lf 3383707)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 1117012018962530504) (lf 3359063)) (node (lf 12550627467) (lf 9150449853405299277976) (lf 136905372803303) (lf 102264782405656)) (node (lf 1876137) (lf 1876173) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 95118293049483) (lf 16241279054) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899417126) (lf 7852433491) (lf 3260709)) (node (lf 47832447000599) (lf 12685090997) (lf 68725987057693) (lf 3424615)) (node (lf 8117414157133615939732) (lf 1548349) (lf 129207851638955) (lf 100066027552796)) (node (lf 100616656707719) (lf 7047028807) (lf 1693419988130136120) (lf 11677728814)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 128656552321162) (lf 16980549869)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 1540279456911376406) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 1089999767986790562) (lf 3162491)) (node (lf 35736342732825) (lf 106115557138589) (lf 16175177937) (lf 12885426206))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 1504246261309063238) (lf 138555110064320)) (node (node (lf 1543675923) (lf 16108044394) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 66526426882073) (lf 3342661)) (node (lf 17044376608787) (lf 101717107974297) (lf 128108608643271) (lf 117657408552976)) (node (lf 811043) (lf 12953526433) (lf 134156727894194) (lf 12482723875))) (node (node (node (lf 5033385995) (lf 15704342595) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 133605092925651) (lf 3244315)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 14832722075) (lf 3539287)) (node (lf 51131384569877) (lf 4094124059) (lf 136904835915945) (lf 117657945423896)) (node (lf 1026919682631073954) (lf 47834058006599) (lf 134706483601589) (lf 16241279011))) (node (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 7852499029) (lf 3211559)) (node (lf 30238650327047) (lf 16443220149) (lf 16980353229) (lf 3178857)) (node (lf 10551681742394114621454) (lf 68723570860061) (lf 129207784521898) (lf 10469621788)) (node (lf 127005875364007) (lf 7047159881) (lf 16712016057) (lf 128654538260526)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 6241787981) (lf 16980484285)) (node (node (lf 114909770817679) (lf 1966309) (lf 114909770817679) (lf 114909770817679)) (lf 106114751766673) (lf 972895731106496662) (lf 3375425)) (node (lf 101715094462601) (lf 31339772813337) (lf 958565) (lf 3416479)) (node (lf 53328528744465) (lf 9298023808193998979228) (lf 16174948529) (lf 786462))) (node (node (node (lf 110511187370119) (lf 12885729344) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 1712209) (lf 3285391)) (node (node (lf 3422773267) (lf 16242311282) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 53332287234073) (lf 3440975)) (node (lf 32437673615371) (lf 136902151184567) (lf 127558852821158) (lf 133050571571216)) (node (lf 1859747) (lf 614467) (lf 2007157) (lf 1335363))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 16309215443) (lf 3359007)) (node (lf 117108525703317) (lf 7852204085) (lf 14765605018) (lf 3440993)) (node (lf 121506572230805) (lf 103916399648923) (lf 8855486620552901755048) (lf 16107372568)) (node (lf 56628540153895) (lf 127007083520135) (lf 9298276040562678857908) (lf 16912449571))) (node (node (node (lf 43432789811215) (lf 16107880534) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 16443416787) (lf 3326251)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3309933)) (node (lf 1288046537603203086) (lf 68723839311917) (lf 132507057873101) (lf 15369207836)) (node (lf 8486322024707362447522) (lf 13490512009) (lf 1024107) (lf 138550143057966)))) (node (node (node (node (lf 10134560903) (lf 12483076154) (lf 10134560903) (lf 10134560903)) (lf 15637749897) (lf 15906480331) (lf 139104127525053)) (node (node (lf 114910844690577) (lf 16644874360) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607889) (lf 118211594469526) (lf 3506497)) (node (lf 119309428007061) (lf 31339772715033) (lf 2007269) (lf 85771570872336)) (node (lf 106113677893785) (lf 1441187618913452080) (lf 7852679219) (lf 15704342558))) (node (node (node (lf 110512261243017) (lf 16107700288) (lf 110512261243017) (lf 110512261243017)) (lf 8633859947400709554314) (lf 132505178579089) (lf 3449251)) (node (node (lf 12013707411) (lf 138554706460786) (lf 12013707411) (lf 12013707411)) (lf 133602945163411) (lf 136903762043081) (lf 3162451)) (node (lf 102814874558603) (lf 106115288703129) (lf 66527500755017) (lf 10200793112)) (node (lf 1417379) (lf 1679561) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 1876046) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 1089988771796639890) (lf 3490079)) (node (lf 30238247673875) (lf 12416622771) (lf 68725987057749) (lf 3162467)) (node (lf 121508719730837) (lf 103366643826858) (lf 59930565173323) (lf 10469228572)) (node (lf 88859811120682653817520134) (lf 126457260597382) (lf 66528305946681) (lf 105564793733166))) (node (node (node (lf 43433863536651) (lf 1876064) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622125) (lf 14564368533) (lf 3506479)) (node (lf 118209782161559) (lf 101717107957927) (lf 1585320401323032608) (lf 3277173)) (node (lf 35736342749213) (lf 106115557187757) (lf 130307900154029) (lf 133051376877596)) (node (lf 1384489) (lf 14564270217) (lf 876603) (lf 12214452278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b92461c3f90795 0x14b434b86e58e36 0x195e38d8656918b 0x23260b888c78d2e) (w 0x1a5a465c7090cf5 0x12e43ab48cd8e36 0x1a82467c8b9110a 0x1c2432d46a18c8a)) (q (w 0x190c34f48d18dce 0xd82469c65f074a 0x1c2438348d5825a 0x132246cc69b11af) (w 0x142429a48db87f2 0x237e26083ca91bb 0x1c12470c71b0cf1 0x1c2436b48e38cae))) (q (q (w 0x1404473c70711cb 0x63428048e98bce 0x23b632b86d491d7 0x1c6c38248ef82ea) (w 0x18fc38385e691e3 0x23ce38d86d48e0f 0x1ba247ac7090d35 0x233433c46e98c82)) (q (w 0x23c64788688919b 0x156a47bc3130615 0x106c46148f98426 0x3dc15f830a91f7) (w 0x16d4299831091fb 0x191433048ff857e 0x240611b827a8cc3 0xc2a481c1d904cd)))) (q (q (q (w 0x4b41b14905857a 0x242615e835e920f 0x242e33e86fb0cb9 0x1e32486c36b0ef9) (w 0xc2a487c789046e 0x3f424e491181b6 0x14e410e83089227 0x624398491583d2)) (q (w 0x7c429c4917831a 0x6d416080109233 0x247618e82f69237 0x113c24c847d0b59) (w 0x248617585d6923f 0x248e1f883f90939 0x249613b805d0ad9 0x2352493c90b02e5))) (q (q (w 0x19741d0817306ce 0x19f432386410d2e 0x3840ba46478cf2 0xb7c1614679830e) (w 0x24a60f7853691ab 0x5d22e2c5c50b61 0x20b2495c3a3118e 0x2052496c8450702)) (q (w 0x24b64968393071a 0x42497c38d06c1 0x1b6c36c49318f7e 0x1ae249ac69f1267) (w 0x131409546b98df6 0x1aee36d86ba8df7 0x18fc34549378cfe 0x24e647684fe8c7f))))) (q (q (q (q (w 0x24ee38a87170d31 0x1ec409e81410021 0x1f64008493d8286 0x1ed63da8010927f) (w 0x423e0c7c10021 0x18f435747b18f62 0x237a4a0c66b077a 0x115c24a48df897a)) (q (w 0x1906320867c9287 0x4233ec69d04d6 0x1a2234ec3cb0f86 0x23642f347c38e36) (w 0x25163e1869691b3 0x190c347494785f6 0x252e32f82fb1293 0x196c4a6c7090d91))) (q (q (w 0x1b1a4a8c48f129f 0x18fc32d49538e36 0x197c4a482fc92ab 0x1eb63d6801092af) (w 0x1ada322c6450d01 0xc7443d4681929a 0xc424acc8331002 0x13bc1e5495b83de)) (q (w 0x2004254881092bb 0x254c36a495f9006 0x1c5638b871492c3 0x2222321c6430cbd) (w 0x197e4018835063a 0x1f643fb8285039d 0x18dc34149639146 0x1fda31bc667055a)))) (q (q (q (w 0x73a4b1c9630516 0xef23dfc8710f7e 0x1f640e749658d4a 0x18f433547d99146) (w 0xb54357863d8376 0x147c2d742d5877a 0xd82451c5190cd7 0x17c1af49678706)) (q (w 0x24d41d1496986c2 0x25b622c849892d7 0x25be0d881b50621 0x15b24b8c23704e9) (w 0x3240084973846e 0x25de284856a92eb 0x1ad24bcc67d0745 0x25ee36a86b58e36))) (q (q (w 0x14242da497d8866 0x5be4aa816e92ff 0x260645685471175 0x10cc4c1c6b90cb9) (w 0x7942a58538930b 0x262637486ca930f 0x362465c8cb0d15 0xbb6176848302be)) (q (w 0x1ada4c5c95102e9 0x7bc29c498d8e12 0x26460f7827a931f 0x17e43d182bd0f19) (w 0x1e0a4c9c7a70bea 0x1fda4cac36d06d6 0x5d24cbc76506f2 0x1ea4008499991a6)))))) (q (q (q (q (q (w 0x25be4b780109337 0x2f4241815701b1 0x55e3dd8010817b 0x5923ddc2e301b1) (w 0x147c2d6499d89e2 0x8d413b499f8a32 0x9ac48581749343 0x7e60d881f89347)) (q (w 0x26961be82af06bd 0x269e07b82bb0615 0x26a63f284a90fe9 0x15b24d5c5490805) (w 0x16224d6c24f04ba 0xe924d7c51d084a 0x111c26d49b18506 0x16c05049b3880a))) (q (q (w 0x7241a249b580aa 0x237c24b49b78386 0x26ee22683ca9373 0x17a24dec21d0805) (w 0x14742c349bf8e0a 0xb7c17383609383 0x2716465826c9387 0x198c4e3c7110c61)) (q (w 0x179a4e4c1bb0006 0x12e42f349cb8b76 0x273e23f80d8939b 0x20f24e8c3ff0081) (w 0xe8a4e9c8b3063a 0xa4eac269119a 0x17a2318c6330c62 0x902319c2fb11e2)))) (q (q (q (w 0x11d427b4241849a 0x27661b383a093af 0x276e18d831d0eb5 0x1f7a0fbc1b103ed) (w 0x125a4eec7db063a 0xc842f349df879a 0x273619089cc93c3 0x14324f1c1d90a59)) (q (w 0x15ba286c1b70a32 0x15ba4f2c05f00c2 0x15aa4f3c05b00ba 0xc743c749e98aea) (w 0x2576275895c93d7 0x116426d49ed89a6 0x11f42e949ef828a 0xe844a282f893e3))) (q (q (w 0x3840b782f893e7 0xa4c3d0416f8642 0x27de0a284d493eb 0x27e6127825504ed) (w 0x1a2e34588f50741 0x1afe35287110d7d 0xd8247ac5b70bcd 0xfd411049fb93b2)) (q (w 0xa0c39a49fd87ee 0x210a500c7f113ff 0x115c26d4a038642 0x281e38486e6940b) (w 0x127a1b7c36f0ed5 0xf2a504c02b005e 0x7241524a0b88f6 0x11f41ff83ca941b))))) (q (q (q (q (w 0x284620f840e941f 0x1262509c061081d 0x70c1a34a1589a2 0x286625785e6942f) (w 0x179250dc2a706c9 0x83c0fc4a1d8b6e 0xc44510c30b143f 0x1d063a080109447)) (q (w 0xef400189c70d49 0x187417785d68d4b 0x19c1c88162938f 0x6f60de8010944b) (w 0xd92513c2bd0621 0xdfc1b14a29857a 0x25064a081ba9457 0x28b630e82ef072d))) (q (q (w 0xf2a285c5190a15 0xf7201ec1c7007a 0x25ac27e4a2f87e6 0x28c622b849892d7) (w 0x28ce277840909ad 0x16b251ac8df1225 0x114c26a8a378902 0x28ee25584fc9473)) (q (w 0x28f624f83f30931 0xbe451fc9450749 0x1f6c3ef87f513ba 0x18de31b81ba9483) (w 0x290e2fe8457116d 0x5c4522c94f0919 0x126423e85d6948f 0x107426a4a498b62)))) (q (q (q (w 0x38c0b84a4b89b6 0x293e15e85b4949b 0x134a158c2b10615 0x5d2509c4d51426) (w 0xe82528c2f912aa 0x16a42e94a5386f2 0x23641d045a985ca 0x161e214858691b3)) (q (w 0x123c52ac9610a01 0x2966031840e94af 0x296e17282ef06bd 0x29760b988ed0a01) (w 0x5c252fc077087a 0x12ac4a84a618266 0x15a2531ca4d01c6 0xaf42d74a658af6))) (q (q (w 0x73c2bc855a94cf 0x15ba534c5cf0b8e 0x25ec2174a6b881a 0x1b32537c50114db) (w 0xd9c1b149499292 0x29ce4aa82f894e3 0x239636488e509f9 0x3cc4a8c95102e1)) (q (w 0x29de11d8a2894eb 0x7a453cc54b0a6d 0x29f621d850094f7 0x1d0a53fc1810ec9) (w 0xce41874a81830e 0x1abc1de4a8383ce 0x172c2fc87f68d5f 0x2a1e0198120950b))))))) (q (q (q (q (q (q (w 0x4b40a18a7f02e1 0x13b453f84fc9513 0x7ac53c4a7f89ba 0x14da545c1cf0b12) (w 0x70c5348535005e 0x16b42e785cb1516 0x15ba534c3c50a12 0x23cc3444a8d8a06)) (q (w 0x63417c84fd0d13 0x23ce3ed87df13ba 0x246a366c6db0d99 0xf7c24a4a8f8476) (w 0x2a4e2fc87dc9523 0x1ea40648011028e 0x13ac24087f70b62 0x135254ac4db09a6))) (q (q (w 0x16d4240840d12ea 0x2a542b087a90b5a 0x1b743508a52952b 0x1a463518690952f) (w 0x2a6624a802d0931 0xc4c54bca9709f9 0x155c3ef85f30326 0x1fac2c481c30c56)) (q (w 0x155e31487f70eca 0x149c30685dd0741 0x1b6c34f86eb0e32 0x1f8c27e83d10db2) (w 0x18b43ef89970326 0x1fdc3b285710fe2 0x1fb42ab87f50fce 0x18a43f845578fce)))) (q (q (q (w 0x140c2ab89a90bbb 0x1f9c54c85ad0fca 0x13b4275847b0902 0x2a541e284d309ba) (w 0x265c0c688d889d7 0x277416181430f12 0x1f722abc7df0f52 0x18b42ab82bd150a)) (q (w 0x172c3fa89a90fe2 0x1c2db85cf0b8e 0x28e423e8a990fce 0x13ac2b085ad0b6a) (w 0x2a2426a44eb952a 0x1c2436a865b14fe 0x123c36386c90e36 0x1b263ed878901e6))) (q (q (w 0x28e4269806112e9 0x29a42d685b50902 0x1fac3d484eb0a12 0x1c6654c8a9089d7) (w 0xc2c4bac02b03f1 0x7144ba49978612 0x134a4bac3090616 0xf2c534c429083e)) (q (w 0x5c2275c7eb09d6 0x15dc3f84a7f81e6 0x13ac3f584530796 0x2a1610a830e89d7) (w 0x2a2636b894d0919 0xc2a548c3330611 0x7a429b4a95818e 0x1aa635483bc9537))))) (q (q (q (q (w 0x2a7629b802f07b9 0x23e429d4a9f8a6a 0xcdc18748f98a6a 0x2a0654087889543) (w 0x2a8e3d4801101f2 0x134a356c6ad0779 0xb942eb4aa58812 0x27b2553c5ad0b6a)) (q (w 0x27741d04aa98812 0x13f2555c69f144e 0x6343c44aad8302 0x25ee4bd84fe955f) (w 0x2ace03b8ab18862 0x1b643ee86db1555 0x132427e80fd0bf2 0x1fd454c8a090942))) (q (q (w 0x1fdc1bc84dd0c52 0x13c43b281931552 0x18b43ef84d30fce 0x1fc43f583cb0812) (w 0x8f40e48a489557 0x17c0a280c90186 0x292455580109493 0x17c3d48aa90c52)) (q (w 0x1fc4275856d1496 0x1ea63f583cb0812 0x112c35fc6bf0779 0x123c29f80af08d2) (w 0x1b1c29381510916 0x1a8c38d86eb0caa 0x1b6436e86d50db6 0x26a43f184fd07a2)))) (q (q (q (w 0xde40c987a90fca 0x18b43b287e70fbe 0x4b426e84f10fee 0x1f8452584d31552) (w 0x140c208859b0fd2 0x18a43fa84090ad2 0x13ac3f583cb0fe2 0x25f428040af8fda)) (q (w 0x11a623d84d28823 0x2a4a32ac14709b5 0x3cc17c46c786b6 0x1f7415e86c88db3) (w 0x1f8c364c3d10bf2 0x26a43f886250fee 0x177405785b10fce 0x29ba38dc7e50fda))) (q (q (w 0x6342ac8599086e 0xe5c3c481c304aa 0x159c3ee835f0286 0x1fac36485b50bf2) (w 0x1fdc2ee80af09d6 0x1f7c3f683d1080a 0x1f9c4d487f10c5a 0x120426984d50fc6)) (q (w 0x2bc38d85cf0b96 0x1b9a364c7e50bba 0x181447946e7931a 0x1f6c2ab878901c2) (w 0x17e43ee82b7057a 0x237c26a87430192 0x1fac38c84a108f6 0x18b43fb82a7078a)))))) (q (q (q (q (q (w 0x1fd42d887f10c4a 0x2bc36487e70bba 0x1c6e23e87188aaf 0x2be05786c90aae) (w 0x134a2abc38106c1 0x1b1c51c46c98846 0x16b42e587f70b6a 0x2bc275850912ee)) (q (w 0x1d0e20483ca8d8f 0x14242b487eb0d8e 0x5ca057c4eb015e 0x26140b946c780ee) (w 0x2fc3dd47a980ee 0x142e0db850a8f77 0x7d2163c1b5058d 0x6c40fe41f58362))) (q (q (w 0x174628f85d083fb 0x17522e9c51f0ba5 0x6dc28745d58a3e 0xb160da82c48a1f) (w 0x8fa11ec1b30479 0x6c40fd423f8366 0xb260da82c883f7 0x2482161c1b50585)) (q (w 0x147c2eb47e98a3e 0x161628e85848baf 0x154a2aac51b0aa9 0x146c2ad45538a36) (w 0x162628e85888ab7 0x160a2c0c51d0b01 0x146c2ac45838a3a 0x23560da88d48ab3)))) (q (q (q (w 0x27c2490c51f141d 0x6cc120497d8a3e 0x16a628f85a88483 0x150a4c2c481138d) (w 0x145c2e145438a26 0x101e1db84068b87 0x1512113c1ab044d 0x6b415645458a26)) (q (w 0x76e0d481da855b 0x112a28ac5150ae5 0x6a40ef444b8772 0x7760d481dc83bf) (w 0x141a282c1af0a09 0x3ec5414507835e 0x26360048a8a8ae7 0xa31cc6390005))) (q (q (w 0x18d4001463b8c76 0x18d633181ba8007 0x6ea331c6650375 0x19a40dd46658cce) (w 0x199e35383bc8377 0x18021dec6ab0779 0x1c5c32946018e1e 0x192638486488ca7)) (q (w 0x1932325c6db0c95 0x1c4436f464d8d46 0x19b6388866c8cd3 0x1802339c7110ce5) (w 0x1c4c33146018e22 0x199e38986668cc7 0x1aa2001c7030005 0x1be433246a38e06))))) (q (q (q (q (w 0xef637c83bc8ccb 0x18e2353c6d30d85 0x1b4c35646398da6 0x194634a86508d53) (w 0x1a1a33bc6950ced 0x1a5431d46878d2a 0x6c60d880108c77 0x420e0c1c10021)) (q (w 0x6cc00841b7836e 0x6d60da80108367 0x420dfc1bf0021 0x1e1c00846958f6e) (w 0x1ab63e280108d57 0x42361c7d10021 0x1d8c00846d38f9a 0x1b7e3ea80108db7))) (q (q (w 0x73a008c7c90021 0x340e740098012 0x3e00781ce801b 0x141a0e7c3bb0a09) (w 0x14440e745058776 0x14162888504839f 0x16a2283c5190a1d 0x147c4c2450f88ee)) (q (w 0x16a60c58a5e8a23 0x263237cc18714c5 0x262429347038a3a 0x1c3e0f982c28e13) (w 0x7e2388c30111a9 0x240da47138042 0xdac1d04717801a 0x14fc2a089408ec7)))) (q (q (q (w 0x1ede02f823e8f0f 0x1f1600380c71445 0xd941b0824f047d 0x1f3631c86848f93) (w 0x16d23e8c475146d 0x5ca3eac5af08ee 0x262621a89859306 0x5d407880eb0c75)) (q (w 0x271e1bb863c931b 0x291a4f8c1f30361 0xf6424f4a0f81c6 0x29261e6842e946f) (w 0x162252fc8c70741 0x2a0e2b78a6384a6 0x6c249dc93b0c19 0x1aa43794a8b804e))) (q (q (w 0x145435486f69527 0x198c37885428a2b 0x30c030899a8def 0x126454c84d309aa) (w 0x111c20284d29553 0x2ad60968a7e9557 0x127a3e2c0cd0f89 0x82c2a14ab78052)) (q (w 0x2aee0cc83a09573 0x14241e985490a69 0x1a9e35386e0957b 0x1f7a370c3d91225) (w 0x2a9a489c62d155e 0x14242b44aaf8a12 0x17a416b85c2957f 0x172c22785ac85af)))))))) (q (q (q (q (q (q (q (w 0xb5e16b85e29583 0x16ba561c3d30a71 0x76c2964ac58b9a 0x13ac2a488dc958f) (w 0x2b2e31287f69593 0x1fac1e58453015d 0x2b3e1eb899a959b 0x2ae62f18ab90bcd)) (q (w 0x2b4635186d109d1 0x2b4e2bb84090ad1 0x101a56ac38f0019 0x12e219842f0096) (w 0x2a0256bc4210145 0x28da540caa301fa 0x18943f84a378206 0x2aa256cc7f71547))) (q (q (w 0x10245664aa988ae 0x23745648549157e 0x28140a084f69593 0xe8449a84fc95b7) (w 0x2abc1e080ae95bb 0xf0456d4adf8fd6 0x115c057840d077e 0x2b860a08a0495b7)) (q (w 0x135a565c5f51595 0x15b2571c147081a 0x2b9e5718ae58c2a 0x1fc2574c23b081a) (w 0x882565c7f31596 0x103426c4aeb8072 0x1eec0934aed828e 0x13ac11d8ace95df)))) (q (q (q (w 0x13ae2848abf0ade 0x10242068acf1599 0x17e422e87dd09d6 0x2b2431287f715be) (w 0x14da275cacb0fe2 0x2b62564c53b07ea 0x13ac567c7ef0bee 0x2b7e1c1836289d7)) (q (w 0x2bc62d8861d06c1 0x13f2579c61906c1 0x17e456c4a899512 0x175a57ac7dd15b3) (w 0x296c0578aa30782 0x293c2d8850b0ace 0x29d43ed4af7857a 0x1d943c4818115ee))) (q (q (w 0x1354269812d0286 0x13ac57a87ed07a2 0x29d63f289a91596 0x2bd62eb87e912e9) (w 0x144457bc14306c1 0xefc1e085b109ee 0x1fbc3ee80af057a 0x2be63fb85f70bf2)) (q (w 0xa9c4794afb8c4a 0x159c3c4836501e6 0x50c26d862d154e 0x2bc1df83c109ee) (w 0x17dc2fc87ef0fba 0x2bec3ed87eb0fee 0x1fd43f284dd0fe2 0x18944d48acb14ea))))) (q (q (q (q (w 0xbbc2eb48f38fe2 0xd942b385af14eb 0x2bee15e84d706c2 0x1d943c484e71559) (w 0x9f40544aad8286 0x181c1d0839f02f2 0x1a843ef89dd0bce 0x18b44a987050d9e)) (q (w 0x10dc21e8723006a 0x10bc56687f100e6 0x2bec2028409086a 0x1fd4571899b09ae) (w 0x1ae4565845d08a6 0x2ab42fb87ef0d96 0x1b5c3fb85f90fba 0x23cc223848b129a))) (q (q (w 0x1f9427587ed07a2 0x13f2391caa31352 0x253436b84dd1226 0x111c24587230fe2) (w 0x13ac3f683d111e6 0x127a275c9a90fca 0x1272391c3cd01b6 0xb8416247ed87b2)) (q (w 0x23ce1b283630feb 0x2ab2489c3d50939 0x5c43fb86570daa 0x127c3f880db0c4a) (w 0x2aa425080af07e6 0x50c3b28181025a 0x2b3c22b84d50f12 0x13ac5658ad90fba)))) (q (q (q (w 0x26a62cf82f89337 0x27761ea891b06c9 0x9f43168a1b1481 0xff406d8a810b32) (w 0x277424a849f07f2 0x50c50285670ac2 0xefc1e08aa709ee 0x17dc3f780af15b6)) (q (w 0x115c3f587f715f2 0x18442d840af8c4a 0x2b2c05787f08fd7 0x13ac4cd8ad90fba) (w 0x13ae15b85ae815f 0x8ec3eec13f06c5 0x266e06880ce8fdf 0x15bc2b482310b11))) (q (q (w 0xdfc118836293bb 0x290620784d69437 0x1f9a540c2bd0611 0x13b41e540af815e) (w 0x10a45314aa389e2 0x7d2531c5690ade 0x2aa629b8535005e 0x12ee25f84bb0795)) (q (w 0x2a7a556c1030fd9 0x230a565c53507e6 0x4aa461c47b0846 0x15ec1e54acd82be) (w 0x2b661b683a0959f 0x299256dc13d09a9 0x3241624a658812 0xc4257cc35f06c6)))))) (q (q (q (q (q (w 0xbbc2ea4afb8576 0x2bf601c81288bab 0x2bfe15e823106bd 0x5c2580c45d0b69) (w 0x6940554b0381c2 0xc3a583ca01160b 0x1362584c0fb03e6 0x108c1e54b0b881e)) (q (w 0x2c3e15e8360961b 0x282588c9ad06c5 0x17740574b1380d6 0x177615e8996815f) (w 0x141458ac6690c69 0x2c660028104962f 0x263258dc2530479 0xd824c6c1730262))) (q (q (w 0x2a8c26b4b1d85de 0x143e2878620963f 0x13f2069c0d3019d 0x3cc0ba48e791ce) (w 0x2c8e20e8a0a9643 0x1262592c14714ed 0x136a593c45b0202 0x1262594c45d028a)) (q (w 0x114c2d64b2b88b6 0xefc1e284c6965b 0x131e1fe84c6965f 0xd92598c2e10585) (w 0x12a42804b338582 0x2cde22e8ada966b 0x23e629a83fd11f1 0x2942057c0af0fc5)))) (q (q (q (w 0x8642ad47e381c2 0x10840374b3987fa 0xac06381b080df 0x9e40f8850a9677) (w 0x164413b4b3d846e 0x8d41b14b3f8ada 0x106423682d49683 0x54c0a882050496)) (q (w 0x54e0c6878a82a3 0x25aa125c4e7152d 0x204216ac37909ce 0xf3420844198656) (w 0x104624c849f0942 0x15ba236c23706c9 0x17e43fc4a978a12 0x2d1604387fe9687))) (q (q (w 0x2d1e25c832b15b9 0x2d2609a81370c75 0x2d2e19283730741 0x2d3613f82810c69) (w 0x6ea5a7c56704f5 0xd925a8c27f0502 0x1eb25a9c36305c2 0x2d56403800f001a)) (q (w 0x2d525abc14306c5 0x11cc2d64b558012 0x22c13c4b5988fa 0x2d760b68a5696b7) (w 0x2d625afc23706c5 0x90413d4b618a12 0x38c4c5424184f2 0x2d8e0f285369317))))) (q (q (q (q (w 0xd7a4dfc953137d 0x201c5aa4b65856e 0x1e2c0c3880296ab 0x2da6160836096cf) (w 0x2dae1c6813b02cd 0x2db61c8838f16a9 0x2a0a5b7c21303f5 0xf2a541cabf0a12)) (q (w 0x14245b08acb07fa 0x1eb448d8b009597 0xadc2e485ae96e3 0x2dd60f2827496e7) (w 0x2dde1b180c906bd 0x2de619f834116a9 0x1c0415685f90b85 0x221a5bdc2d10d0a))) (q (q (w 0x17e42fa881d057a 0x197c261875096fb 0x6443af4b7f8636 0x2e064ae84d48323) (w 0x14ec29e81d10c65 0x106c22246338a6a 0xf2c23d84d49707 0x2e1e1708396970b)) (q (w 0xc141b24b8984aa 0x251e4a383a49717 0x2c325c6c0c50369 0x2c3626d84d708ea) (w 0x16d42d682e50585 0x12641f983de971f 0x2e4e22c8b91893e 0x16d25cac4570b69)))) (q (q (q (w 0x2e5e22b85ad05ca 0x16d25ccc2471391 0x2e6e22b8b970586 0x2e125cec23511e5) (w 0x7bc1874b9f9496 0xdb41b0881a9743 0x6c413d4ba386ce 0xc6c4a34ba58366)) (q (w 0x14ec10981f4928f 0x2dfc4014ba78a6a 0xd941be82c496ff 0x10a42c44ba986c6) (w 0x15bc58d85689757 0x2eb61fe85389637 0x99a5d7c3d30795 0xfd424e48cd919a))) (q (q (w 0x1f0c17b4bb187fa 0x134424f4bb38d2e 0x175630e85d4976b 0x14ea5dbc25d0b11) (w 0x2e7a5dcc0270052 0x2e7e24f849907a6 0x12725ddc3d30939 0x13cc26b4bbd8942)) (q (w 0x2f06016853a977f 0x195422f847509ad 0x2f1623a845e9787 0x16c25e3c1d91101) (w 0x114c5c04bc9818e 0x151c29b4bcb8796 0x15ac20f856e979b 0x1e40438720883f))))))) (q (q (q (q (q (q (w 0x1e4c03a872c979f 0xf44219472d979e 0x2f1e5e3880297a3 0x12325e9c0f31255) (w 0x62c3944bd581e6 0x1e525ebc8350f1e 0x4cc3b74bd9810e 0x1df25edc8190f26)) (q (w 0x2f7641387a10266 0x15aa5efc4e709f9 0x3cc5284be18af2 0x2f9622b85ac97c7) (w 0x219445383d10869 0xd6c268856e97cf 0x15ac5db836297d3 0x21c3c74bb7883e))) (q (q (w 0x2fa45db4beb9062 0x2fa631185af0b5a 0x2fb639b82911081 0x226c00680090d85) (w 0xa2c142800897df 0xa2c142871697e3 0x3400487b097e7 0x6c413a4bf59042)) (q (w 0x2fde00680090366 0x225fcc79b0019 0x2fe43554bfb8f36 0x1640464bf997f6) (w 0x9d402c8a8a97f7 0x3c5fa4a8b84ee 0x2ff65bb8a8a97eb 0xd8a5fbc00f17ed)))) (q (q (q (w 0x2ffe1148bfd97fa 0x2fe2600c1451515 0x1ed25fcc79b001e 0x8d40048c03801e) (w 0x300a602c8390452 0x300e41c8009001a 0x301e0f680fb0621 0x30262d787d50fd1)) (q (w 0xd12473c8e70bcd 0x302e10782df05fe 0x14ea606cac907b9 0xf444194c0f8a12) (w 0x142429b4c119076 0x3056173835e9827 0x305e10a820f04e9 0x90260cc38b15f1))) (q (q (w 0x15aa60dc27b045a 0x27e41b14c1d8afa 0xb7c60a4c1f8452 0x854107827285bf) (w 0x308621e8864982b 0x308e3c084b90e79 0x103a612c45b1721 0xc42613c4db1496)) (q (w 0xf443ff4c2983da 0x2a421380709857 0x1745024c2d8142 0x30c631687a0985f) (w 0x2102619c2370add 0x3341b04c358b62 0x41261bc14509b6 0x9e261cc4991532))))) (q (q (q (q (w 0x2d6a61dcbb903e2 0x6cc5fc8c3d83c6 0x6c261fc229046a 0x9dc13a808b0112) (w 0x22c1394c3f987e 0xe7a620c28d03c6 0xac13c4bb39766 0x94c5fc4c43804a)) (q (w 0x311e1168be0988b 0x3126206814109ad 0x312e2b580630ad1 0x48a626c05f06c1) (w 0x31460d18c4f8076 0x522629c38d16ad 0x11041e54c5580c2 0x31660a184d498af))) (q (q (w 0x17c410e83fd0ab5 0xff41f988dc8be3 0xb0c0058b1a98b7 0x2fe462ec1e903ca) (w 0x16b42da85c9151e 0x153c29b4c5f8a12 0x152c62e853698c3 0x2a0c1298a8f17f2)) (q (w 0x31762848abf0ade 0x2b24631cb9f07b9 0x1e6c5fc823d03ca 0x318a632c0630a12) (w 0x70c1168aa907ea 0xafc06480c518ca 0x1e6c00380cd0572 0x264c16142b98a12)))) (q (q (q (w 0x114c2d685cf0b96 0x1aac1eb84090796 0x18c284879b0572 0x102451c83ca8573) (w 0xd6c1eb85090f36 0xae603182b91236 0x264e1ec845b0d55 0x1d0c1eb845d0d55)) (q (w 0x18c15c85b50faa 0x1aaa15cc5090f36 0x2a9a632c45d081a 0xf5c63285ad0c1e) (w 0xae42b5879b0782 0x314631460f8a12 0x156a631c0070192 0x1c0c54f81c317c2))) (q (q (w 0x172c63186ab07b2 0x103422985ad0b9e 0x183c1e587d50ad6 0x14243cd82b9083e) (w 0x16b42e78c5c8573 0xf143ea844f1582 0x2b3c553460f8a12 0x1e6c1ec89930c1e)) (q (w 0x183e15c8abf0a12 0x16b42e785cb0e05 0x1e82381c3c508a6 0xf7438183cb15a6) (w 0x15bc55f82530f36 0x183a381c5090572 0x15bc3818a0500be 0x292307c5090572)))))) (q (q (q (q (q (w 0x9b4133872d04fa 0x10cc21e87968e07 0x2b3e0528721179e 0x17345e7c5f90f4d) (w 0x2fe455482b30b5e 0x19fc35d8acf041a 0x1543c4878d0e06 0xf344f382390476)) (q (w 0x88c55f82530f26 0xfd41f882b90ade 0x183c56481d107ee 0x186c26c46bb8a12) (w 0x16b42da8aa70192 0xf5c35d86ab08ba 0xae455f860f0782 0x2a0a15cc5090f36))) (q (q (w 0xefc1eb8c650c52 0x153c622460f8572 0x1d0c54f841f157e 0x1e6c4c9860f0796) (w 0xae42e485c70a12 0x14dc0178c5e8c1f 0x2afc1298bf90a9e 0x107c20482b90a12)) (q (w 0x17242e3879b0796 0x1e322e3c5090572 0xf5c48d861b8bf2 0x142430785b50b8e) (w 0x2dcc30d45c78f4e 0x17bc187460f8a12 0x16b42d780cd0586 0x2fa235dc509153e)))) (q (q (q (w 0x183c5fc86bb0462 0xb454f854f0a8e 0x33435583d7005e 0x171c2d685af1326) (w 0x151e15c85090f4e 0x188c2a3823314d5 0x186a2e3c5090572 0x312c2c4841f151e)) (q (w 0x1e9c28485c70c52 0xae43118547000a 0x2b3c49b87028b8f 0x26bc3c4820d0422) (w 0x94c11c805517f2 0x183e0e887930446 0x151c0028c650add 0x171c2da82b90c46))) (q (q (w 0xf34307461b8a12 0x14dc0318abf13ce 0x186c1198bf90a9e 0x16bc2e486230a8e) (w 0x18a428482b90b8e 0x15241e542b98572 0xefc54145478aee 0x171e2e685470ab6)) (q (w 0xacc2d787d50b92 0x8cc55f8ba717f2 0x1e6c00280630472 0x2374284853b0426) (w 0x7c435542338572 0x16b42d7823d019a 0x8f22e4c5c916e6 0x33415b86ab03e2))))) (q (q (q (q (w 0x156a307c5ad0b5e 0x173c2e3461b877e 0x15945fc85c90c1e 0x14ec109879b04a6) (w 0x8cc15c88dd0a12 0x8f426883608b8f 0x2a9c17785c7157e 0xb942e6879b0b9e)) (q (w 0x8cc0e485c90c1e 0x1aee28482b90a76 0x2a9c35d81f118c9 0x172430785cf0b9a) (w 0x142429d879b0392 0x171c55f82330572 0x183e38786aa8b93 0x15343a146bb819a))) (q (q (w 0x1aec2d787d50bae 0x171c55f82330f36 0x17245fc86030462 0x2374284853b0426) (w 0xafc5d3454d8572 0x171e29d860f000e 0x1e9c307c6250f41 0x171c2da854d0d77)) (q (w 0x17245fc822d0462 0x142429d82130466 0x2cb2119c2b911ba 0x2f842a38bf90b9e) (w 0x14ec109879b0f42 0x8cc2b582b911ba 0x2f3c3c642338a12 0x151e1fd855a8573)))) (q (q (q (w 0x153625484af0ea1 0x15343ad84ab1111 0x21b425c874e8a9b 0x21622a6c54d10f6) (w 0x1c622e3c74d0956 0x9d22e4c49507ea 0x8e4492405b80b6 0x16e02d82788e07)) (q (w 0x9e2387c2330f45 0x2c0a109c2190426 0x8d45c6474382f6 0x13523c4c36106c6) (w 0x66c3cb492589ba 0x296a48bc9170e42 0x10242b64937846e 0x2d524d7c5771327))) (q (q (w 0x200a541c2970536 0x3540954a8f8316 0x2a3e547878a957f 0x1ba2eac4810ba9) (w 0x14742c3406f80ae 0x2b3e19a8b788b0f 0x1c5a581c91717ad 0x167c5bd4717801e)) (q (w 0x2de60818c28965b 0x2a9a5bdc39916fd 0x64c16a4aa7933e 0x1e1e289878685ab) (w 0x2d1a5bfc00b1739 0x1e42194b478332 0x175a219c3d1087a 0x1e0a5cec38306fa))))))))) (q (q (q (q (q (q (q (q (w 0x2fd25e7c88b0302 0x175c2d748219042 0x9455b4bd78faa 0x140038148956f) (w 0x23742848a9c97d3 0x21ac21e873a953b 0x1c7c21e876e97eb 0xccc1968bf69853)) (q (w 0x14ae1e8852a988b 0x312e43583d11159 0x1e5a62ec2e10615 0xf443c94c5f8a02) (w 0x319615f831098c7 0xafc601822b037d 0x2b242ad422b8566 0x16ac2864c678a6e))) (q (q (w 0x15a4031823c98d3 0xb45c6423d8ad6 0x15ac20f858898d7 0x31be0078ba498db) (w 0x24006800f0dbd 0x303429d4c71913e 0x141c2d584da981b 0x21e42dc887c98e7)) (q (w 0x31de11b8bfc98eb 0x9d223bc4770931 0xdf45fb4c79845a 0xf4440c4c7b86fe) (w 0x31fe061836098fb 0x26943dbc7b706c1 0xc2a640c37d0392 0xaf46044c8381fe)))) (q (q (q (w 0x2f5c0f4850a990b 0x322615e8a81190f 0x2a02645c8c309a9 0x3112646c5dd041a) (w 0x3c0db4c458a32 0x323e28c8009001a 0x6c2648c2af0e2d 0x1dc3ff4c93801e)) (q (w 0x1a4e3328692992b 0x2ff264bc1f10a19 0xe045ab4c998762 0x326e22b8a9896af) (w 0x3276098812f0c75 0x124264fc14309ad 0xd92650c3d10d9a 0x103432a4ca3828e))) (q (q (w 0x32441c48362994b 0x32a614a8276994f 0x9ea653cca706c9 0x30c1b24cab8116) (w 0x32be016830e995b 0xaf4540802b0615 0x79c648830a9963 0x18a43d04cb38056)) (q (w 0x32de04586aa996b 0x9406180590d55 0x32ee62186aa9973 0x126424f83f31415) (w 0x32fe1f984c8997b 0x3306153836706bd 0xc3a661c3d10921 0x135a662c027004a))))) (q (q (q (q (w 0x279c4804cc780ba 0x31b412c856a93cf 0x32d665a87a49993 0xc22665c1010615) (w 0x7a46484ccd83de 0x2dd2667c30b061e 0x8cc3cf4cd18516 0x8ce2fa85f70f46)) (q (w 0x323a155c2ab05f1 0x323a669c2df182e 0xc2266ac3310676 0xe1c1b04c6b98d6) (w 0x2c7658e8a6699af 0x336602f80631409 0x3c00680090021 0x8a45bb4cdb9126))) (q (q (w 0x3c00481b299bb 0x33866478bd699bf 0x55a671c3370666 0x217c007800d0012) (w 0x339e0f1827499cb 0x33a643081d90ffd 0xf2a549ca930a89 0x3843a74ceb887e)) (q (w 0x243e04ced81e6 0x2002677c00d001e 0x33b6676874501c6 0x60e0c181870e61) (w 0x1ab2677c87f19dd 0x223c006800f0012 0x2fbe0078bee911f 0x22aa678c1d91345)))) (q (q (q (w 0x1352679c81103b2 0x33d622b8a4b197a 0xfd61fa83fd1285 0x33de1f883f91285) (w 0x1f444a1852f0b91 0x28141fa83cb1646 0xfd622b84d51496 0xf442e4c0870869)) (q (w 0x33ee07982fa99f3 0x134a67ec0f312ad 0x3364206856d0c2a 0x5fc3cb4cff88ae) (w 0x340e31288849a03 0x341e2fc8d059116 0x8ec2b78c6906c9 0x3412634c655028e))) (q (q (w 0x148463488830bee 0x33ba684cd07103a 0x9dc13d8c1f041a 0x342e1b2836305c2) (w 0x34142fb840d1105 0xa9c48e4d059a12 0x343615b8ac49a13 0x293a60ec2311839)) (q (w 0x2ca422e83650ace 0x17ac5334d0f828a 0x18a44424d11990a 0x221431688349a27) (w 0x344c2a6898b030a 0x1f9c42d808707a2 0x21b43cb87511202 0x40c07d80250056)))))) (q (q (q (q (q (w 0x220c5be8d0f0f82 0x17d44438d050bee 0x341c40e8d031116 0xcb457f8ce29a2b) (w 0x15345074d17874e 0x111c22b817f10da 0x1d442d887730f2e 0xcbc175812d0286)) (q (w 0xf444c44d199386 0x1e5c436817f010e 0xe240968a350ee6 0xd7c1b284050812) (w 0x33bc2bc82310ada 0x21fc3178d19068e 0x216c0f687e703ce 0x20d468a8311005e))) (q (q (w 0x343c3e08cb11a2e 0x17dc4418b7d1a0a 0x340c44585f5110e 0x26b268acd07103a) (w 0x8c41af836509a2 0x34542f58cd50b62 0x343c3e08cb11a22 0x3414683881d16fa)) (q (w 0x17dc44185f5110e 0x29fa2f5cd031116 0x5fc5298b7d918e 0x4b40a187730f2e) (w 0x345e043885a9a2b 0x10145464d198f2e 0x245c13e8bd2951b 0x22c1b382750f2e)))) (q (q (q (w 0x342c1b18073004e 0x5fc5be83a2922f 0x1dcc3cb827d06f2 0x245c09681431516) (w 0x28244804917800e 0x21b45e9c457156e 0x5ca48bc237122e 0xe8434b86571a2e)) (q (w 0x1dcc3cb837902fe 0x1662685c12d0286 0x6144cc856104fa 0x1e5c553862f010e) (w 0x11ec25d885b0ea2 0x292c06d80fd1186 0x281467a83f509aa 0x115c64d8b7b1a16))) (q (q (w 0x20d448b87e710fe 0xbea43fc88b1006 0x1a441358b21073a 0x33e435e86450cc2) (w 0x1e5c0ec80f3010e 0x1f9c26d840510b6 0x21b44018835122e 0x17dc44185eb10fe)) (q (w 0x340c44585f5110e 0x197a5bdcd07103a 0x20d44018d151a26 0x2534661885a9a17) (w 0x111c0ba865b1a27 0x342c68b80f316f6 0x245c3f3887f10da 0x221c2f58803106a))))) (q (q (q (q (w 0x220c683881d0bea 0x3456681888b0bee 0x33ec42d8ca10d1d 0x2dec22381d9073a) (w 0x20d448b87e71a16 0x21fc436880301e6 0x221c2fb88830bd6 0x2074681888b0bea)) (q (w 0x19ea1cecd151a0e 0x345c1ce826b1a26 0x111c0ec879701e6 0x21fc4368d0b16f6) (w 0x200c41a89170fce 0x17d444385f71106 0x2074681888b0bd6 0x18b4442439d9a0e))) (q (q (w 0x16d21cec39d0bd7 0x2ca422e8b330ace 0x1f0448d87e7828a 0x17dc4438883073a) (w 0x3414681888b0bea 0xe821cecd07103a 0x332243fc31b030a 0xc3a48bc56b0b22)) (q (w 0x2f241854b7b9966 0x2e345e44ca1857e 0x3e407e81b29793 0x268e04389a29a07) (w 0x341614180751331 0xa824ffc9ff107d 0xbfc13a42a1842a 0x8bc4844d0786be)))) (q (q (q (w 0xaf42d84d0b86fe 0x33406284989a27 0x285e0e48a169a2b 0x97e12f8259014d) (w 0x2f5a68bc1e304f1 0x21d24bacc0912ea 0x140c2b8855f0ad2 0x1a4448e455f880a)) (q (w 0x179468dc2a70e1a 0x18f416585bf17ae 0x140c2cd85050dc6 0x347e2fa88789a3b) (w 0x21ec3de886f1a3a 0x18b4419862510fa 0xdcc49d8b4a9a3b 0x17d428286e30c7a))) (q (q (w 0x25ee4bd842e9277 0x157c2cc8859086e 0x1e540c6893b0ae2 0x21f443687bd10de) (w 0x157e31688330c4a 0x259433485f50a09 0x157c258853f09c6 0x21ec43788490bb6)) (q (w 0x14f4312887d10da 0x346c2f345238a46 0x18f416585bf17ae 0x17d443c85050dc6) (w 0x25640ec8d1d0a46 0x140c3de886f1002 0x20cc312887d10f6 0xaf44ba45238c5a))))))) (q (q (q (q (q (q (w 0x17d42fc88791036 0x6343ca453f90fa 0x148a2edc86d0abf 0x98c140827f0a7e) (w 0x20cc31285210a06 0x13aa291c27d0c5a 0x17e443c881b126e 0x16fc58b44eb8bea)) (q (w 0x31dc40d493b8b72 0x189443e836706da 0x24c24bac62d1066 0x9d413b840d004e) (w 0x2f5c11b82c10ade 0x17e427588791036 0x1f94275c87d0bea 0x189413e8523162f))) (q (q (w 0x148e43b850310ea 0x2aea68dc4df0d51 0x17e440d4abb8656 0x348648b82371a3b) (w 0x140c690862509d5 0x21dc312887d10ea 0x1f0c05a82fa9a43 0xe7c5d98697055a)) (q (w 0x1a446848ba29a47 0x17943b8870d0286 0x1a1c691860706f2 0x141440d88010dc6) (w 0xca42fa85f90a7e 0x140c0dc81d50a82 0x189443e887b0a42 0x148c43b862d1066)))) (q (q (q (w 0x2f5a0dccd210fca 0x2ecc69182a70596 0x271e1b989c683ab 0x1b8c0ec868703aa) (w 0x21e4282880112b2 0x21bc2fa85f90a7e 0x21f429085030f7a 0x21dc31688330c4a)) (q (w 0x6e469087e50a46 0x8dc48b8bfc8373 0x180c1b3836d1036 0x206c11b89168a47) (w 0x314a275c5f909d6 0x157c1d2453f846e 0x13ae275887c9767 0x31b448b825d17f9))) (q (q (w 0x31d2684c2370ad6 0x2c0263ac5b714ce 0x17dc43e4d218582 0x6e60dc88770c4a) (w 0x3496419862d10ed 0x1aba693c049044d 0x21da26fc4e309be 0x6e60dc8d298c52)) (q (w 0x349e1338d2704d5 0x2f5c59d823b14b5 0xaf452789051502 0x29f2695cc8514ce) (w 0x138c68d4a7d896a 0x342431484ea9a37 0x347443a86030a06 0xf2c0e88ac89a5b))))) (q (q (q (q (w 0x20044ac84531a46 0x16dc2df8c750b5a 0x6e4439850310e2 0x21e41a486030732) (w 0x74c2a14c7590f6 0x179c2f281d5096a 0x31d4695880112b2 0x34a443d862f15a6)) (q (w 0x34b43f285f510f2 0x21d430183990a06 0x19a437786e30d0e 0xd2443681b9039e) (w 0x75634d88d71a3a 0x74c0a18b0f1001 0x18f42fa8d2710f2 0xde41bb87e50ee2))) (q (q (w 0x7541b3852306e6 0x1ef4437869711c2 0x1b8c33b88750a06 0x34741a481b9039e) (w 0x269c584893083ab 0xc6419388010e9e 0xddc3b8863d0fde 0xe8c1b3837306f2)) (q (w 0x1ef44378bb30626 0x21b468e81d50abe 0x73c371887510e6 0x140c58b41d58372) (w 0x150a193c8750c06 0xc9446c85e5096a 0xa0413f8b4d1276 0x1bbc3de886f064e)))) (q (q (q (w 0x9f40dc81cf0cd2 0x18a443d869b11ae 0x75443b886d0abe 0xdcc5a687e4864f) (w 0x21bc43b832712ea 0x73c33488750f7a 0xc9e0ea827d0372 0x2e8429d805b18d5)) (q (w 0xe84189895903de 0x140c3f2886d0abe 0xdb413e839910e6 0x6e40ea83271a52) (w 0x2d342ed8b4a86db 0x21bc694887b06da 0x6e40e786690f7a 0x25621b6c32703aa))) (q (q (w 0x25d413a83a103de 0x2d2c5a687e5046e 0x18a4436887b0abe 0xc9c1b6881b10ee) (w 0xe6443987bd10de 0x6e40e7866910ea 0x2d8a0dcc1d504fa 0x17dc0dc41cf8a96)) (q (w 0x21f431288768373 0x84c63341b98372 0x6e469241d58a6e 0xc240148b8c8373) (w 0x874109805b1742 0x7bc29d8c670432 0x50c3b842139252 0xdb606d8170864f)))))) (q (q (q (q (q (w 0xc9e1bc83271745 0x12a25acb25036d 0x138c26f885907ca 0x21bc424850109fe) (w 0x31fc0db404b8d66 0xc4c4b489051962 0xaf41d183a506ce 0x176e22e89f68a47)) (q (w 0x20cc1d2852312b1 0x19de04489a08a47 0x21f2343cbd904d1 0x1ace43b86250bf2) (w 0x24dc2d884d108d9 0xa243df856d056e 0x1d3e11b828f0b22 0x24c449bc40d18d1))) (q (q (w 0x9dc60080271666 0x21dc284874f04ea 0x13ac359881b046e 0x13ae43b86250c52) (w 0x21dc312887d1a3e 0x1a1e11186868e9f 0x214216863b0095 0x9ac29680b50092)) (q (w 0x76448e82fb04ce 0x1ef4424880112b2 0x21ec312887d0372 0x1d3c3f2855d0c52) (w 0x21b431688330abe 0x21c0b9404990ee 0xaf41b2812d0f2a 0x24cc42c86870092)))) (q (q (q (w 0x23843e186b50dca 0x148c34b869f0cae 0x21cc359881b0abe 0x20cc43686290a12) (w 0x1d3c3f288770c5a 0x21cc02488588097 0x1b9435a87c311c2 0x2ecc34f89330d2e)) (q (w 0x1acc40d8d2b12b2 0x18b441986290096 0x12643b862510da 0x24c429b802f11b9) (w 0x15bc2b5840d0b16 0x12442c8d210d0e 0x25645d9869711c2 0x12c359881b1a56))) (q (q (w 0x20cc312886d0c52 0x1d3c3f288770c5a 0x21dc312887d1a3e 0x12e359881a8093) (w 0x1240dcc5f710e9 0x12643b862510fa 0x99e66281ed04f1 0x189443e84eb0371)) (q (w 0x1f9c49841b990ee 0x16fc306442d9236 0x12c435785150c7a 0x1c5427f84fd0872) (w 0x1a7c4998a7d0d32 0xdc524840289d7 0x153427c853d0882 0x101420483cb0942))))) (q (q (q (q (w 0x135c22988d90bca 0x18f40a18c59064a 0x181427384df0ee2 0x24cc53e84eb09ba) (w 0x1a6c34f86b511ae 0xa0c39788710d2e 0xa0413f8859085a 0x157c02481b90fca)) (q (w 0x18b4419862910f6 0x212443787bd10da 0x21d443b862510fa 0x32c44ac40378096) (w 0x10b401b83a10626 0x21b4025855f0c52 0x21d443b862d1066 0xd942d5856e806f))) (q (q (w 0x8ec0a38ca5081a 0x17dc0258875006e 0xde43b862510fa 0x764439850914f1) (w 0x1e1c2a141b983a2 0x29f42f284390962 0x24cc38284ff09fa 0x6e448e868f0f86)) (q (w 0x200411887bf10b2 0xa9c15e82b706c6 0x181c30483270286 0x1f94140863d0dea) (w 0x21bc424887512ea 0x9f4314887b0f7a 0xd9c436804b0abe 0x1241cd837706e6)))) (q (q (q (w 0x20cc01b83790ee2 0x21dc312887d0c5a 0x21dc312887d0bee 0x21dc312887d1a3e) (w 0x1261d58c98806f 0x3182025c1370c61 0x137426941b983ca 0xe6e0e882fc864f)) (q (w 0x2dba216c0ef0c61 0x17fc43a44eb804e 0x14b41f3854489f3 0x4d402545158a52) (w 0x10b6074842c8097 0x18e228ac5050a29 0x1e52291c08100f6 0x242c134452999da))) (q (q (w 0x157e604830a8a8b 0x15b22c5c5091819 0x9642b64687845a 0x10fc62b4699849a) (w 0x16c6218b8c8d67 0x1cbe0f78ba10612 0x170a3a7c21d1535 0x11ae2f285e908d6)) (q (w 0xb8617082e70611 0x2afa2e1c2bf1601 0x17434c47bd865e 0x1f9e18e87668fcb) (w 0x179a3e6c7cd0559 0x200638283a10c16 0xe245aa486d8d2e 0x10f4434486f870a)))))))) (q (q (q (q (q (q (q (w 0x24c6477850090e3 0x1f7249dc07710d1 0x50c65347dd846a 0x13fc254887092b3) (w 0x93c1cb487189fa 0x4e24bac36106ca 0x9b2327c0030c9e 0x344a485c1751216)) (q (w 0x21c43549a1888e 0x4e432886c49493 0x124209cc0b90896 0x2ba328c3b50772) (w 0x1cc0e8826504f2 0x2dc3e64a7984fa 0x1dc43140b7835a 0x3cc5398a7e8f9b))) (q (q (w 0xdee349837a9537 0x2d422bfc57f0ad9 0x17d44584693862a 0xf444f148b18bee) (w 0xd8c5c383649603 0x14ec3bc4b17846e 0x2dbe11b8caa96ab 0x295a5d1c1d11201)) (q (w 0xf3e1e784a70876 0x15fa52bc147127d 0x2ece204857f8462 0xe6e32d863f0735) (w 0x21c427e84a90e71 0x1e046148b3490e3 0x23045fa8b3497b3 0x21c64388bd909ce)))) (q (q (q (w 0x220a5eccc210e69 0x153c29c4c218bee 0x1a2634482f898af 0x204a630c25d170d) (w 0xa1c13b4c698bee 0x1e2a63ac22918d7 0x10643a24b45968a 0x280c3a4441993b6)) (q (w 0x39c39f4a0393b6 0x2f8264cc48719da 0x21c0ba4cab8462 0x337a68ec0e3198b) (w 0x3140934cdf801a 0x34960f58ac89a47 0x349e14c829d0e2d 0x226a168c2d1016d))) (q (q (w 0x1edc1af4d29933e 0x2fbe44d8bee8f6f 0x1e6141807913a9 0x284603185651421) (w 0xc22696c5fb116d 0x12143dd4d2f8362 0x1df41bc88ba9a63 0x34d63548b509a67)) (q (w 0x34de27284e10d5d 0x232e13688cb1239 0x10ca69cc8c714a5 0x144c2f14d3b8d6a) (w 0xc4c18745178a2e 0x9ac1d281d11a7b 0x35060f48a809a7f 0xe944a2c94519f5))))) (q (q (q (q (w 0x181446c4d43831a 0x8bc1b14d458c12 0x352669983a09a8f 0x352e0068c9119ad) (w 0x35360a3814502ad 0x1c5a6a7c4e70efd 0xd9c13042e585ca 0x354e2fc88269aa3)) (q (w 0x35c0b24d559176 0x3540904d5789da 0x34be0da8d2e9ab3 0xe8257ec33915f9) (w 0xacc64146938d26 0x271417e4d5b865e 0x357603280a2938b 0x1ac118857904c1))) (q (q (w 0x358601c81209abf 0x6da6b1c42b0145 0x179a6b2c50b03e6 0x7642954d678c0a) (w 0x22ec2fb88ae8a57 0xc7425485e89ad3 0x35b615b83609ad7 0x35be1c4838517f1)) (q (w 0x21a23f3c7e70f01 0x1aca6b8c7ff063a 0x3c3694d739aae 0x1dba6bac00d0012) (w 0x21444a04d778326 0x1c4a4a0c7cb112a 0xd1409447138422 0xd7c15382fc9af3)))) (q (q (q (w 0x35f611d8a6a9af7 0x20526bfc1810ed5 0x4fc3da4d818bfa 0x36161268cde9b07) (w 0x22d26c3c08710c5 0x17fc4594d898bf6 0x17fc3c64d8b9056 0x62c38f4d8d8f3e)) (q (w 0x17e4412471f8302 0x17fc2fb882c904b 0x36465e787a69b1f 0x364e3fc85ff1015) (w 0x36563cf85f70f4d 0x2bbe07f8aef1905 0x64638f81910e41 0x365e40c80870f19))) (q (q (w 0x1e8a6ccc0870f4d 0x17e43ec4d9b8bfa 0x17e445f48219042 0x17d44144d9d8bfa) (w 0x1dca414cd9d105a 0x10340de4d9f82fa 0x1d5c0cc883e9b43 0x6340c387489b47)) (q (w 0x6340cc873e9b4b 0x35d644b8d749b4f 0x262c6d4c3d1114d 0x12e44154dab810e) (w 0x1d7425c88c09b5b 0x36b66d687469b5f 0x36c63ae8d1d0f4d 0x36ce45d84e70ef9)))))) (q (q (q (q (q (w 0x36d63ae84ab10f9 0x36de14b829f1ae9 0x36c643e8db110d5 0x1cfa6dcc8cf09f9) (w 0x1c726ddc18b032e 0x1c866dd8721030e 0x354a6ddc5f517dd 0xa5c1d94d538c5a)) (q (w 0x20966c788249b7b 0x22ea6dfc1871861 0x354e6a98dc18c5a 0x24c63968bd91261) (w 0x370e45785ff104d 0x36aa6e2c3d11315 0x354a6d5c4ab030e 0x14246954d538c4e))) (q (q (w 0x37261bf8afe9b8f 0x17746d5832d19ca 0x35a4131862d1b8e 0x945134dab8c5a) (w 0x354c3158daa9b97 0x37362fa88b69b57 0x37326e2c0871b89 0x22fa6e7cdc10c5a)) (q (w 0x373a458c8b11b12 0x298a6c4c6271b56 0x36ae26b84db0b56 0x363e6c788251169) (w 0x18ac0838d0f1911 0x42c15e89051962 0x362419981c5090e 0x36263138dcf1aa6)))) (q (q (q (w 0x2abc48f83051729 0x115c4cf850918ce 0x127c0178b90923f 0x23b46dc4dd1861e) (w 0x134c09684dd02e2 0x2e326eacdab1ba7 0x36c0818dd5081a 0x375648f89971ba2)) (q (w 0x13da6e9cdd309b5 0x128449881a108f6 0x248449888db0146 0x15c250847d1426) (w 0x374c4a1840b00ba 0x16c406d85330362 0xc2c66583090b6a 0x2f6a490c457146e))) (q (q (w 0x19840ba8171010e 0x36e41e986dd1546 0xfd426e83050a72 0x102c0308a1319ea) (w 0x28dc0da899f1ba6 0x2a9a498c2bf08ae 0x127c2998bdb96b2 0x24c406d830f1462)) (q (w 0x248631584571242 0x1c6e3f483c10e35 0x1cb45ec841110c9 0x2a8c23f816b00d6) (w 0x2e445f483d50992 0xc045188cf5093e 0x1c6c2d685b1191e 0x284a23fc457133e))))) (q (q (q (q (w 0x1c6e3f483c50902 0x374a498c4571ba9 0x40c5c68a3900c2 0x37446eacaa701b6) (w 0x24c4490850b132e 0x18b401b862b08ae 0x36240c3810b04c6 0xe9c48f847e9263)) (q (w 0x11fe19b832d075e 0xf4c03084690991 0x33d424f849912de 0x142c15f8301146e) (w 0x11fc38d85ad0b62 0x18b443b8457133e 0x61c0858931066e 0x362401b44699b12))) (q (q (w 0x2e3466c8c6c88ff 0x28dc2848a91061e 0x115c19981c303d2 0x4046d08dd28e37) (w 0x1c6c6e880db0206 0x1c6e22b83330c56 0x142c6e88dd50b69 0x115c38d862b1242)) (q (w 0x11a4199862d08fe 0x127a234c1870216 0xffc264447f8a66 0x7146438a908e37) (w 0x24861968ce2923f 0x18ac6958ccb0969 0x37244908cb1006e 0x40c0db44b5857a)))) (q (q (q (w 0x116c4b749318202 0x289c29981f3093e 0x142c6478d0b1262 0x320401b862b17ae) (w 0x32224cfc2bd096a 0x32044cf83330c56 0x98c23482bd096a 0x36ec3ec44699b12)) (q (w 0x267e1c88ad4896b 0x2a46433843d0e6d 0x22ea56ac5f91181 0x18b445c4c879b9a) (w 0x17d445e4ce38c56 0x31340e04d2b9182 0x269615789a506fa 0x14d2626c5f50fb1))) (q (q (w 0x11a46e74d898a36 0x286c26889dc88d3 0x36861578d7493bb 0x6861c081a10765) (w 0x206a6ddc23b0add 0x2451144f989f2 0x246494dc98e2e 0x189c2344c93801a)) (q (w 0x290e521882688d3 0x32fe24c8cbf093d 0x11de4be84770ba5 0x3212234c4691861) (w 0x1d5a4becaff0a16 0x11a62348dcd8c5a 0x373e032814102c5 0x3756316818b0e69))))))) (q (q (q (q (q (q (w 0x3742158c0f70561 0x2c9448f4dd181fe 0x2a0465885dd0362 0x342c6474dd7857a) (w 0x247c64081b117ae 0x247e15e8dc71502 0x3206117813f1455 0xe0445887ef1a5d)) (q (w 0x3292685c335134e 0x371e4588ae3178a 0x18b4584891f190d 0x17646a98263134e) (w 0x3766234833519c6 0x219a493c92704d1 0x13f436a86b50866 0x1dfc454873709ce))) (q (q (w 0x34ec36a44338bea 0x22b439d887110d6 0x10ce2ec84a90866 0x375a69dc5f510f9) (w 0x375e19a89a70bb2 0xa8e48b82310545 0x245e1c0819f0765 0x15cc636823b1a5d)) (q (w 0xa5c6d04ddb8386 0xdfc1d942978c5a 0x265c1578d75052e 0x10cc6e88036852f) (w 0x12d4118841f13ba 0x265c15182af122e 0x22c4286862d066a 0x338c2348dd91bae)))) (q (q (q (w 0x376a151c2631aa6 0xdfc6de4433934e 0xabc0d184b513bb 0x22c421989970546) (w 0x37643168dd70a1a 0xcd46718d5304c6 0x16405042a388d2 0x245c53b871f00a6)) (q (w 0x1774646850b0422 0x6c44d2891f17ae 0xaf45408cb1134e 0x342a029c179066a) (w 0xa8a219c3351612 0x17d43bf44b59baa 0x14c0c084331b22 0xa8c1318ce30bb2))) (q (q (w 0xa5a029cd5308d2 0x98c3168d5302f2 0xa6c48b877c852f 0x12d4029862d052e) (w 0x11a419a82a30302 0x2cc32740539aa6 0x189c0294297809a 0x109412f40539862)) (q (w 0x209212fc5830b02 0x146c1fa42a38c06 0xfd617a8c98866b 0x31fa219c29b1b6d) (w 0xabc58e4469818a 0x16061608d0e896b 0x357a2c1c0071791 0x2c6e3471f8532))))) (q (q (q (q (w 0x247e1738c5c904b 0x32224cbc1891a09 0x14242d649a5838a 0x1c7e1c4871e9613) (w 0x92a412c8251051 0x17d449f424b8326 0x10f42184b1d8d86 0x11d41e28a409793)) (q (w 0x337a520cc2708be 0x93411f425384a6 0x31fe02985ea98bb 0x2202644c1430aad) (w 0x318c3ce439d873a 0x31f663e882298c7 0x1d64646c5fd0e8d 0x1d542ff87469933))) (q (q (w 0x341635c8bd099c7 0x342e3d3817b0f05 0x343e1bf837d18e1 0x24826afc6511091) (w 0x9746364db786fe 0x21d425787549b7b 0x37460638c269b8f 0x6d26eac1e112e1)) (q (w 0x12a440e4dd78576 0x8dc636481b9036 0x367c3cb4dd986fe 0x21f26cfc1910e62) (w 0x317a6edc88b0952 0x1c2c330893302ea 0x17d445d4c5f8e1a 0x377e2fa88c09bbb)))) (q (q (q (w 0x222a6f0cc230ee5 0x115c2694daf9b5e 0x379649184449bc7 0x1efc63884a919dd) (w 0x366e6cd878c9bcf 0x37a640e85fd110d 0x22126f5c5fd104d 0x22e443b8ded8952)) (q (w 0x37c62fe882a9bdf 0x220a40dc81b1055 0x17fc4414df38952 0x1fc26fbc81d1beb) (w 0x332a3f8c62d18fe 0x8d46974c7f8576 0xec41d782670092 0x41c06187888093))) (q (q (w 0xaec4d3830b0f13 0xebc1d882670092 0x33241d943ab8756 0xeac4588dd9046e) (w 0x189c31687f10a1a 0xc24137835e8757 0x9be142828b1b42 0x35d21d8c22919bd)) (q (w 0xccc1d38d070452 0xeac6d0c32d075a 0x34ba1d5c7f10c5a 0x37661b089690186) (w 0x37641be837f19c1 0x24145408cb103c2 0x2482670c627057a 0xaf467083a712fa)))))) (q (q (q (q (q (w 0x18b413749218c4e 0x7846ba426f8766 0xdfc1338d2f00b6 0x12413783a906fa) (w 0x24841d5862d18fe 0x18b46d040498fe2 0x2fca024c7f10092 0xc2439782bb055e)) (q (w 0x8a4683426783de 0x99c1d683a7188a 0x18b402482130a32 0x18b43138d550fe2) (w 0x115c2068dd28093 0x9be0f0805a84cf 0x30ba1d3c2bf1995 0xeae66c82771516))) (q (q (w 0x25b23f8c1b318d9 0x4045c949218202 0x36946d3878e9727 0x7e610881f8985f) (w 0x2f5a622c1970e51 0x29dc2858c6d896a 0x28845134ccb857a 0x1243174a21857a)) (q (w 0xaec0808a2299c3 0x304660888309a0f 0x3dc4d38a1f15f5 0x287e0c687a0934f) (w 0x1daa6d0c0ff12dd 0x1ed40c08ccb027e 0x4fc6654dd38f1e 0x64c0c686ab0ebe)))) (q (q (q (w 0x32146974dd39ba6 0x187426b4dd9836e 0x142c0318a671bf3 0x29de53b836106ca) (w 0x37ee1b1838b1a95 0x30161b28cd71809 0x29da6fec2351945 0x8bc6a54a77857a)) (q (w 0x4ec6c14d4b9bf6 0x360e3c781810ed6 0xd84111836713a9 0xaec0d94dfb86ca) (w 0xdea6ffc36306c2 0x2aec27e82dd029e 0x1a5c36a85e7021a 0x195c13f88d70c92))) (q (q (w 0x21c0ba89990cb6 0x180c06d87a110ca 0x22543e58349015e 0xcac44b8d4b03fe) (w 0x38062fd88ae85bb 0x2b8c4574e038476 0xd9c5a385fb09ba 0x288445b8e0306c6)) (q (w 0x3384467875705ba 0x380216ec049107e 0x22dc702cbc3081a 0x29de00580ff14ee) (w 0x381645b800b1c09 0x2bbc46f8a331c01 0x380c6298b91089a 0x381418781f9116e))))) (q (q (q (q (w 0x225c6a583391442 0x7e667082dd14ee 0x2d1c26e87c509a9 0x233646683a285bb) (w 0xd9c16e89a70ead 0x20fc0fc86d31bfe 0x51436941f98092 0x7e4510c14705bb)) (q (w 0x7e6024883f143e 0x135c22384dd1511 0x31143a44a7789b6 0x3440ce81209513) (w 0x12a424c803695df 0x35fc3c74c458942 0x32641338ce29aff 0x99e06d80ff0e7e))) (q (q (w 0x254c24583d110c9 0x111c26e84fd0daa 0x136c26b80371bde 0x22bc45b840d140a) (w 0x7e441385ff0bfa 0x21c4324c99914e 0x1a5c32b81731c07 0x138469a4e058746)) (q (w 0x381447584fd0872 0xdac44a88510f96 0x21c0b986570daa 0x99c5218b909a6b) (w 0x29f41928d351bde 0x1a5c36a83a11576 0x219404381730cae 0x5043d0877d06d6)))) (q (q (q (w 0x20fc0578c99025a 0x99e0fc88270092 0x3dc1e88cf5006d 0x2d1c04387571312) (w 0x1df41b587a117ba 0x101426e84f310ca 0x22dc22e84db09aa 0x225c024883f0bfa)) (q (w 0x236264cc6d3104e 0x1df42db836b11ee 0x17f445b813d0b62 0x32406180cb188a) (w 0x338413386d31932 0x209c024883f015e 0x20fc50f88a703f2 0x14746a541f98092))) (q (q (w 0x8d44f3856b03c2 0x135c11c8ae484cf 0x8e453548f7881a 0x2b9622785b093cf) (w 0x1d0264cc10115f5 0x6740b14d359b42 0x8dc15d83649b43 0x6d40d983649c0b)) (q (w 0x70408583469c0f 0x34d669a8d2f037a 0x147c57d81e119bd 0x38265278a67018e) (w 0xafc22e87eb09a9 0x64c0c6875e8fd7 0x6343554d7f9afe 0x20c40c687929c17)))))))))) (q (q (q (q (w 0x383e27984d49c1b 0x384641d818d0f39 0x37fa709ce0b0f69 0x27440904e15871a) (w 0x4ec70549d1824a 0x384a6c1cd7f1b06 0x3802705c141027a 0xaf428688b704ce)) (q (w 0x22ba133c23506ca 0x99c41385ff11ee 0x22bc7048d2c84cf 0xe1c1c583650a16) (w 0x1b4c6ff82bb1c0a 0x17f43f588b691ef 0x99c36988f7104e 0x37ba133c1f919c2))) (q (q (w 0x23123f5c4a10932 0x140c1b583a307a2 0x21dc13e886503a2 0x2a2c13d856f0efa) (w 0x16402f814119fe 0x22dc453800b00c2 0x209c2ff88af0bfa 0xc4c1b588d8918b)) (q (w 0xc2c3f5877d0b6e 0x30c065813d0b62 0x22dc46286d30192 0x99c51088270bfa) (w 0x12441f81f919c2 0x7e6024883f143e 0x784174811f068d 0xe9c5938311019e)))) (q (q (w 0x99e08082bf08b6 0x1b7a0fcc1f91171 0x6343d243a7828a 0x23161e888668fd7) (w 0x21e247bc0891951 0x341c69a4a1f8952 0x8dc0da8364964f 0x18946364ce19c0a)) (q (w 0xaf41b282370a16 0x231646288a898db 0x2f5a137c28f04dd 0x6cc0e081b513d2) (w 0x99c69a4cff836e 0xa3c0f0827484cf 0x18c0058bc29a0f 0x2d065a08dfe9787)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(27,1753174),(30,954875282531164297),(36,16644579511),(37,117570471193471488694116358),(41,106115153797167),(45,96768768655499),(55,111611974123661),(60,23878683284360327426474001),(87,1425454),(91,282270278373146871828672757766),(94,121508115734677),(105,64383048328715367900954771),(156,34457485285851971472023562),(168,212523165492200682788326650029407069528578917757329434),(169,819708462857895969),(171,80273610948686),(183,299598114081900267279946555406),(193,79167052046361),(200,85771571437601),(208,7121285486749087408273),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,1121523315976298665),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,1085494518957334697),(234,74962256293718159898493070),(237,10846928735012546469894),(238,10847144907794660253702),(239,10847144912192706764806),(250,819750800968704134),(251,1035927981531660455),(252,9150666050926625734753),(253,1035927981128999046),(254,1035927981531652230),(265,9150666051479267631279),(275,10994736881380184383498),(277,4929100957977402469016370397888576),(281,15503171614),(286,8707921672960638042284),(287,1053937981860438154),(288,8633913992245169733770),(293,4612122915974116999197),(297,1067478468093370536),(303,76171182140358783877128334),(307,5030639285551554138218091313709190),(311,1085468127255666827),(331,163425616196627736531044589574),(336,8855301948225745174700),(337,15704998013),(341,11437499272096421175318),(342,11289920815357093109778),(344,828762948898070675),(348,16912957470),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(356,1089973376620322962),(360,289712426013869455805281026054),(362,4612122915974116933661),(363,931043344219167655751412547668),(366,1080966725309120646),(367,102816753819818),(368,103916131229862),(370,1103507265045233832),(374,121508719665298),(403,14094516317),(410,133606300901530),(438,1288112508703596570),(439,7084252354570109820987),(445,2515266397298923014271456770277404),(461,1292624905967648790),(462,1884256),(467,9150427318911669158008),(469,8966085990511495233675),(472,8412557569709665771688),(478,14794739153262386675778),(487,3579060206902842753046),(506,83568722632727),(515,1486246156249423882),(520,532377691032703401500782886926),(524,1116992773347090489),(527,129207784546474),(534,117570471175457090184601610),(537,106114953126033),(549,1522279351851835410),(564,103366643605651),(565,931043344219167655751412285492),(566,1058448728716075162),(571,9150688575523980214422),(575,8523418197380820164758),(602,8966135536155247419546),(605,1121521666105204940),(611,1117020815256895700),(623,123315045737123898500644930),(629,1049465169229701263),(636,128657223270486),(642,194621209395299),(643,16242262243),(645,15705358563),(646,16242229475),(647,76473708738656327737770163),(648,136355885326525),(650,7302553929377092452838849038843942),(651,206716307021912),(657,122406174417886809864421391),(660,963870386016665623),(661,108202698242195238399959087),(671,1139539910891790493),(673,1621353597059530792),(674,1292559484488859662),(675,1117024664621293736),(678,136353804386393),(681,1117024664621465800),(682,1117024664621465768),(683,869297544366366874),(684,1117020816129196200),(685,1117024664621220008),(687,76171477315281164491440278),(697,100616656593031),(703,1058458625931436205),(704,1094503914618151059),(705,1099011909875818634),(706,1080994218401956012),(707,1135037413930541228),(708,1135039063399170220),(709,8966176092743229816966),(724,3579064710499651502097),(737,133605830877331),(738,1139547611231568050),(739,963853889651286094),(740,12322780866295170981919),(744,1135043461982863572),(745,1117027414004367540),(746,134706416558269),(747,1135043461982617780),(749,133605428256915),(750,73450729886136926427529384),(757,1581152),(760,131957033476281),(768,1751968432419323962),(775,2072606),(781,1117024664621260968),(792,14351864145614343323654),(793,571996609764109550677930729494),(794,14315123789751604543522),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3449143),(800,3481903),(801,3514655),(802,3547439),(803,750248187656341085507639566350),(804,3449113),(805,3514649),(806,3547417),(807,163425615864559321056148537350),(808,188022327369750),(809,3416349),(810,115462278439051),(811,3383583),(815,1116998272918749241),(816,3547423),(817,14499591230488700059682),(818,14794739135668052885538),(819,14499591248083033849922),(820,3187043),(821,133606032556210),(822,3186983),(825,3186987),(827,842269899086766219),(828,10551974489564368805902),(830,1445681871819423758),(832,2810191),(835,1062978718233125037),(836,1589801458478759958),(837,1400655222267117600),(840,3547447),(841,67132504405819075231679726134323593248),(842,80273610948675),(844,129206173704365),(846,7822338331537795268742),(848,3547457),(849,14647165200672710262850),(850,2028448957264014187361744988487686),(851,2908499),(852,14942313105852063088706),(853,80273610948638),(854,1035908187906162790),(855,15052993570294320398402),(857,1085492868750647441),(858,3383631),(860,3481935),(861,1015838),(863,12507342888122402275394),(865,1089951383434608754),(867,10551893412126692425745),(868,115462748348618),(870,3514711),(873,131951194357894),(876,11437373169657520209951),(877,702641815480746012),(879,1116972981198831736),(880,1040450275608043655),(882,3383655),(883,2941263),(884,3481959),(891,259998239548003133278107533346),(892,3579060201952221806617),(893,75263048690878600000471176),(897,1062978716488294539),(899,1896081971361808440),(900,1544791853705740358),(903,129208119345182),(904,837771247530205330),(905,126455515504777),(906,3416445),(907,1026919683100868776),(908,1035946675981140168),(909,1117012018827821193),(911,8892389092256384262289),(912,83572548182049),(913,118211593429015),(918,9664061455),(919,1040432681274704047),(928,684627416971264024),(929,10551785325185745502233),(935,1040455771153162409),(945,11806208973589243494429),(963,2454431560583041301546289728946210),(964,64684468167423723425685638),(980,24181431293125797785845777),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(987,8633923006042299809964),(989,116560246309013),(990,65288746582760457151651976),(991,963869287847886934),(992,80273610948704),(993,3383607),(994,1035943925054292115),(996,8633918497494601515146),(998,1053900589001482255),(1000,133605831188693),(1002,133605831123122),(1004,1135006073687965820),(1006,846779546028187787),(1009,16926990841650492131713038),(1010,1058443230822129803),(1011,9150404801458388541468),(1012,1135043461982617785),(1013,1116958684795641889),(1014,1040450275608019079),(1015,1058449279075721355),(1016,623994324019996159026714984582),(1018,1089975025887764626),(1024,8357145076113027251948350610014240),(1037,1117010367815032890),(1040,1135009372759752872),(1042,138554707198091),(1044,16913416378),(1078,1020100375767547252664519032864),(1079,6973711533059362496566),(1080,871585959133831136440144814112),(1087,11806208974138932191257),(1095,1035926881885814886),(1105,16309330098),(1112,16913416426),(1121,125359158403281),(1122,1089997561311977543),(1123,2629919),(1124,1445673074652561430),(1125,299601136580997818180438376462),(1126,19647258394225192691089440),(1127,136355549216857),(1128,2941215),(1129,1292568830941724704),(1130,837771247731761298),(1131,3449209),(1132,36574286084320138514333728),(1133,1117012018828288152),(1134,1094503917638443206),(1135,1026940026482163865),(1136,3383599),(1137,3088671),(1138,1544788004676763680),(1139,36574286124867380446691360),(1140,36574286124865180886564896),(1141,12986944725439260139551),(1142,2892063),(1143,1589788262728384526),(1144,3088695),(1145,8929066404872709161106),(1146,1693488158186602552),(1147,1085463728873414795),(1148,74962256293719262833090758),(1149,1026940026280878283),(1150,1094475876802961555),(1151,73450766883216111613165715),(1152,1058448728514674830),(1153,11142297321521979711530),(1154,1094477526137757846),(1155,103366643761179),(1156,1094478076094898346),(1157,14206428078128464511811598),(1158,1080949676838461499),(1159,1058439924568932382),(1160,101167352135703),(1161,972895730502123655),(1162,1040440377856114857),(1163,7121285486749087408281),(1164,1044962120431952007),(1165,1094477525801844870),(1166,11437526296992653131814),(1167,103916131229846),(1168,118761685704851),(1169,118211527385238),(1170,14094123101),(1171,14508844018487257410519054),(1172,1044962122311065775),(1173,19647258394216945615552526),(1174,851266649557827642),(1175,1139513522008596634),(1176,1022435325195247754),(1177,3514721),(1178,2892097),(1179,129208052834443),(1180,1292586425543950368),(1181,1116958680366063631),(1182,86322065752122),(1183,1134987379708313724),(1184,72538648572195291275821096),(1185,133605160050886),(1186,11843201539279130247199),(1187,19647073926779507122053142),(1188,2810167),(1189,1292563883072208918),(1190,3449175),(1191,2810143),(1192,26599578080260235488083990),(1193,3383639),(1194,2547999),(1195,1292563332980850710),(1196,8412557571358597644445),(1197,1040432131183337622),(1198,139103523545288),(1199,1117010367546597430),(1200,2892119),(1201,9298028306845622304814),(1202,14315123807345938333762),(1203,1139516821147631770),(1204,103366643826827),(1205,29319845722916825407553568),(1206,118761685434515),(1207,824241204979908742),(1208,1058448728581857446),(1209,1062978718233223343),(1210,76169411027718040785748122),(1211,1094504467595583658),(1212,19647258394225192422604814),(1213,29319845686895725909688352),(1214,5111781311830436386093232746324141),(1215,1094503917571162290),(1216,1135044010932404326),(1217,2744607),(1218,1508723469435748366),(1219,1085494517078286505),(1220,23879015370781403396653070),(1221,26599578080260235488075790),(1222,8296213655892576140887563882962958),(1223,1044962120432017583),(1224,1040432130981970062),(1225,129758144340138),(1226,1134992872366907451),(1227,2398328957001978265617),(1228,19647110820264355939139598),(1229,63475173277808086433841299),(1230,7563885732483294199948),(1231,8412584596254762442891),(1232,1099011912292032595),(1233,23878056036510077672480790),(1234,623996742166819330510323900585),(1235,69520134534379144507187334),(1236,11437508310082001494038),(1237,72846304000435343800713352),(1238,129206173802669),(1239,132506923409578),(1240,11806208971939372072977),(1241,10335445067),(1242,6494024117452704669832),(1243,1116998273120780461),(1244,68916704763853643288092822),(1245,1026938926702100680),(1246,65289669010057027776749704),(1247,1544801199621603384),(1248,1135037413930401964),(1249,102816753819802),(1250,16624574905800796888285198),(1251,123617277192009961460531234),(1252,2028404384168011861222355525255174),(1253,13872496542212319518776),(1254,13872496542762679066649),(1255,977380085656101010),(1256,455612715245090992391564951686),(1257,9150639008432972570679),(1258,19647258394225192691040270),(1259,1135028616293875868),(1260,1441255788969918496),(1261,1116976274834137143),(1262,7121285486748886106257),(1263,972895731106103367),(1264,13872496542762075086873),(1265,13208332681418425950255),(1266,129207784136843),(1267,129207784300683),(1268,1139543212648317098),(1269,864757652734271518),(1270,1139536064144818376),(1271,118211057508499),(1272,1040432130444902538),(1273,19647258430258388293386262),(1274,106114751782942),(1275,120960373448851),(1276,103915594293390),(1277,96720965453179301778620448),(1278,7416487435123968778406),(1279,1080969473349263407),(1280,1080959577744744497),(1281,1116998270905163831),(1282,133605092835482),(1283,3449191),(1284,118211594215559),(1285,1026942225639637192),(1286,8855301946026721869968),(1287,26599578134303431016529945),(1288,15906463915),(1289,128657626120396),(1290,972895730636382358),(1291,1116998273120706712),(1292,13872496542762007986201),(1293,1058452027854921882),(1294,1693488158186733624),(1295,8929187968523784953945),(1296,131953945960582),(1297,8486326530506415587462),(1298,58337054090517623562469515),(1299,1094477526070509718),(1300,1094477526070542490),(1301,869297544030929050),(1302,9039899997201130422428),(1303,119311374540934),(1304,133605160050838),(1305,139103993176218),(1306,8412683683694915035271),(1307,1040449725516931207),(1308,133605831123098),(1309,12986944727638752886809),(1310,118211594494102),(1311,1400655221998616608),(1312,8929278091646307811466),(1313,131955825467578),(1314,1292581477406097430),(1315,26599578134303431016529942),(1316,1134975278972657679),(1317,14094540954),(1318,10551929440923711389721),(1319,1094498968359362743),(1320,16926990841650492131688462),(1321,11806479192865420607517),(1322,1544788004408262688),(1323,9298001271501882441852),(1324,128656552321195),(1325,134702725243050),(1326,29319698112917294823981070),(1327,1292568831210225696),(1328,10551803340134145040406),(1329,9298240006267967611082),(1330,139103993348301),(1331,1099011914909311159),(1332,15906521293),(1333,129207784259723),(1334,1589814654229102662),(1335,29319698112943136233275424),(1336,102815746965565),(1337,1292563883072307222),(1338,1135043461982617789),(1339,61056435924611024069853206),(1340,3288653839),(1341,1085494518957400233),(1342,12987052816778052313120),(1343,10551929453568162258970),(1344,1094477526137757862),(1345,7121262966551994310710),(1346,824256049930616982),(1347,55616491349509745386070151),(1348,7084234350619175419937),(1349,792729753094414482),(1350,129204025581643),(1351,100059182276625),(1352,1089950282312065105),(1353,297137347420983308888509530152),(1354,950360688727310483),(1355,1094503917571096746),(1356,118761685926023),(1357,26296202859679909463449626),(1358,8966176093294126874824),(1359,1044962122311319752),(1360,1121502422369616022),(1361,125359158263965),(1362,129207381934285),(1363,9298276039463033012434),(1364,8560329705972183711912),(1365,14764630091),(1366,1040450275608289415),(1367,623996742166823858302160109778),(1368,29319845686895725909377038),(1369,240188175867049786649616834577),(1370,10552235715936553009183),(1371,118211594018951),(1372,113652309244507546731610184),(1373,11806461196059701379097),(1374,8966203116541158547657),(1375,65288783476248604570755208),(1376,1139544311555875029),(1377,1044962121573015718),(1378,1139544311555596466),(1379,7261830577983853547571568783458310),(1380,127008761258150),(1381,73450914551760238665187532),(1382,547234786332095281645961289864),(1383,869296444452053046),(1384,307039356319737415769300418588),(1385,132506923581645),(1386,138555109081147),(1387,62871706699349633019265160),(1388,11806479192865622130720),(1389,120960373203091),(1390,29319845722916825407619104),(1391,1139516821147566234),(1392,1094492920508293259),(1393,129207381745803),(1394,1099011914171326642),(1395,9335110958272690339979),(1396,139103993028747),(1397,70124486732194071539032209),(1398,1058466872805515403),(1399,55616380669045303061651592),(1400,76473524203656097062863002),(1401,1139532214310420634),(1402,623996742240588306150480822446),(1403,103366643826845),(1404,8929070911221921120426),(1405,842273746773524627),(1406,65288746528717261354746001),(1407,8966176069101918019757),(1408,108202661326189092844003375),(1409,12886081569),(1410,515041091276016255618669183112),(1411,326705636066649784126513519384186292019249),(1412,1099011915513651410),(1413,8634067133876504051850),(1414,1026935627563204762),(1415,1094478076094898330),(1416,8670879544584166523034),(1417,53199119357155448965939336),(1418,13097638680886774136866),(1419,623992811276126011666770133146),(1420,819738705199775883),(1421,8670987639222433071242),(1422,1135040156803350662),(1423,1026931779137937562),(1424,10551929453568162258958),(1425,1026942225639629000),(1426,1094503914618151051),(1427,5030607099110532736349741834649734),(1428,133604220297363),(1429,1094493471136465043),(1430,1819518576525467666),(1431,136354006221005),(1432,851282596369686674),(1433,1094477525197996179),(1434,12987052816778589241376),(1435,133605428011155),(1436,1117024664621359281),(1437,116009685147786),(1438,68613440138143526198296711),(1439,8892389100502855794830),(1440,6936818045462168944774),(1441,102266796220470),(1442,100059182391311),(1443,4464548965583463874585),(1444,123615100291544634567647238),(1445,11806479223652350337056),(1446,117269494144196338226946082),(1447,8670992143371077992590),(1448,122105197422654854925770786),(1449,102816485294234),(1450,8338820125312871612444),(1451,106115422830749),(1452,133605831155925),(1453,792729752825897095),(1454,1967611635298214628990811881299983),(1455,1058449279075868826),(1456,1094503917571219669),(1457,1044962122311000233),(1458,1094478076094881962),(1459,100059182276633),(1460,1094478076094660755),(1461,76472675500278829288685715),(1462,7121294492848293650486),(1463,8670811983992216232071),(1464,73450582312183234219262006),(1465,1121529913046163637),(1466,1040428282691272873),(1467,103366643761299),(1468,968374537145409671),(1469,68915671629080378624622727),(1470,11843201538727830872090),(1471,8929066404873044705419),(1472,1139536064144801946),(1473,114912589840528),(1474,8412692694193107697818),(1475,9298023808193931870364),(1476,9298023808193931911324),(1477,6899906535768877908119),(1478,98416425255046),(1479,8966135548799832473746),(1480,1035946125889290374),(1481,1035946124077326470),(1482,133605831139506),(1483,133605831139509),(1484,16616688737389691836617105506075492358),(1485,8966135551548611543186),(1486,9150688559029829476539),(1487,8523422700980447428758),(1488,1040432681274695830),(1489,1058448728514478119),(1490,788210208669253766),(1491,8523413684433464967302),(1492,73147133372170714242826386),(1493,1135039063399309484),(1494,1040450824424702118),(1495,8523422700980582056135),(1496,128107534688406),(1497,129206375112877),(1498,968385533603700886),(1499,76171182131347188388020378),(1500,127008760782983),(1501,1040450275608436886),(1502,118210788769881),(1503,139101778190490),(1504,1040455769877831815),(1505,8929188004811494342795),(1506,1089992620221554834),(1507,1035927976296177703),(1508,12322861933837510909966),(1509,9335147001364501561498),(1510,1121528813870399654),(1511,1134992876326101023),(1512,12322888959833724805134),(1513,8966176083945324929159),(1514,12617969311018801094687),(1515,9298276039463032750258),(1516,131951059804241),(1517,9298276039463033053394),(1518,131953878859803),(1519,12987070831177165439005),(1520,1085496717980573866),(1521,26296202859679909463449614),(1522,134156727894231),(1523,12323506031598225670158),(1524,102265051635847),(1525,105557411618831),(1526,8929021365024385925136),(1527,1089970077414260850),(1528,8412584591307564245127),(1529,68915892971992665942253714),(1530,1134986279256858705),(1531,8412526042313250930856),(1532,98967590600734),(1533,85221816000646),(1534,846779546095444138),(1535,846779546095444141),(1536,842269899086971035),(1537,864790096045736000),(1538,626455695217627941818929987648),(1539,824256600088977543),(1540,9298276039463032791218),(1541,1116998273120755879),(1542,1040455773099180166),(1543,1094503917571063974),(1544,1035945574924869696),(1545,1094503917638443174),(1546,833262149740863630),(1547,101716571013289),(1548,76473487157030168680571050),(1549,6862977020473640075402),(1550,1139539913509134509),(1551,842269349196808334),(1552,15704498272),(1553,9150287705671201398812),(1554,8966153565944704819334),(1555,128656954572938),(1556,702640713217220636),(1557,819711762869313590),(1558,435806883542358030672054009992),(1559,105563317608481),(1560,1581086),(1561,1058470170803527855),(1562,9002956969457071571008),(1563,111063292403859),(1564,7969961829223346929810),(1565,1040455770549117063),(1566,792729753027223687),(1567,56523923687580200839815198),(1568,788223404620783751),(1569,96768768532615),(1570,945838393240854617),(1571,1085496717980590253),(1572,129207381500043),(1573,1135033558256771143),(1574,1135006073687965811),(1575,65289410570967669760229521),(1576,65289410719586457463455889),(1577,139100771664029),(1578,914332989407846546),(1579,1121523314097201318),(1580,120960373448861),(1581,1094503917571219657),(1582,1053939631262097546),(1583,13909241392326823297038),(1584,9298226471827102130332),(1585,126449676247070),(1586,1094475325906272403),(1587,9150666051479267508390),(1588,138550679789622),(1589,788225053955334286),(1590,614091710621456779331247661210),(1591,564555066033151200969620537478),(1592,1116991675178483832),(1593,1053967120931905690),(1594,842269349196734606),(1595,1058449279075877039),(1596,1058442681200779430),(1597,68915893012529460567990440),(1598,1035930174715650106),(1599,968376736571383955),(1600,869297544030822539),(1601,968375087236792473),(1602,76171477315281164759933111),(1603,16913416432),(1604,106115422896285),(1605,1026940026146660506),(1606,102264782872600),(1607,124806650757288),(1608,8412557571359201657000),(1609,1026919682631073959),(1610,819684821075894287),(1611,1089995916138832007),(1612,968376736504135827),(1613,133605160050823),(1614,123615100178952994481725446),(1615,120959836577949),(1616,1099011912090706067),(1617,102816283967627),(1618,129206710657163),(1619,68915671624569631903293594),(1620,1085463728873414798),(1621,1085496717980688557),(1622,842270998262898835),(1623,896317493198766215),(1624,1094477526137757831),(1625,68915671629080378624761991),(1626,983070),(1627,6457018031068129869854),(1628,85222285762590),(1629,6494042126903478927390),(1630,8412710711340798935190),(1631,9150553451042148909206),(1632,102815746203699),(1633,12618036865013211848726),(1634,10551893420373096783894),(1635,120956614992011),(1636,9298240006267967250602),(1637,623996742166801316111747072139),(1638,1040432681274720431),(1639,69823878640316744065187990),(1640,1040437628540108969),(1641,8375664084311025746090),(1642,1121521114201645228),(1643,1139513522210095258),(1644,133605092581515),(1645,1053941280395296874),(1646,846779546028318867),(1647,1026919682631098536),(1648,71031291808897980798419078),(1649,128655343943704),(1650,98967590600782),(1651,792729753094529159),(1652,1035927975088218151),(1653,8892357580805304287377),(1654,963870386016215063),(1655,98967590600800),(1656,255032272593907155633241767950),(1657,9150620988537844391975),(1658,1094500068206264470),(1659,133605092892873),(1660,100949106358957323512569887),(1661,11437373169657520111647),(1662,10588822941716789379103),(1663,74962367019223544285446278),(1664,52780920479773),(1665,968367938397724810),(1666,15680196381248863199246),(1667,1085468127255675049),(1668,9298240006267967332527),(1669,1134992876326101017),(1670,1139544311555645621),(1671,9150454359204419666040),(1672,9298253512116429856951),(1673,1099011913835569335),(1674,118761685672083),(1675,792729753027199111),(1676,6442835983),(1677,122408351372412926619615298),(1678,86441406191725022686732313),(1679,133055269281878),(1680,133605830910099),(1681,65288783467237556421288072),(1682,1040455772226789511),(1683,8892357563211104788625),(1684,15369650290),(1685,138555110080632),(1686,16242311275),(1687,828762946549137542),(1688,134702188167317),(1689,1135039057962213437),(1691,123314123386407213708361757),(1692,10588994084000590200861),(1693,138552827338838),(1694,100616455241785),(1695,6491118844266153468700924303376398),(1696,8966158054153451397289),(1697,240186664156269352916145717279),(1698,37783396393906147640672288),(1699,846779545893945483),(1700,96723363809133160428929056),(1701,76472970648196653763477643),(1702,102814740168782),(1703,8928926761944420720733),(1704,8707655931444491026493),(1705,1581242),(1706,16913399994),(1707,7859033637662647066764),(1708,55617266144289887205113992),(1709,1094492919233421465),(1710,62870046285209169762017416),(1711,188030850195478),(1712,55616823422429918951276689),(1713,66800826302568819349110920),(1714,8634098644228005576842),(1715,13872514559909699452984),(1716,16913400042),(1717,113643491624268673533354039),(1718,1094478076094881946),(1719,851283145185796126),(1720,1116992768381034553),(1721,4888625278310244445694417156841612),(1722,131953476337832),(1723,702614873418768417),(1724,41210449345230768672792641907717226632),(1725,93698687838172068329078806),(1726,129207784398987),(1727,105563586043937),(1728,105565599457344),(1729,58035339121919585296326689),(1730,1026919682966642856),(1731,1053900590075338767),(1732,127008962789574),(1733,136355146842232),(1734,15704997918),(1735,16913350842),(1736,138548935098401),(1737,128655344189494),(1738,16913350686),(1739,102258474082319),(1740,1134975281120272399),(1741,16241868830),(1742,16913416251),(1743,10470162465),(1744,56825306493165181198278796),(1745,1080969473886527521),(1746,864774697848676383),(1747,83569393803297),(1748,1080990360245231687),(1749,76171292834334577591214234),(1750,9150422813660022513722),(1751,1135043455740772441),(1752,86447494225313027068387360),(1753,1135039057962475613),(1754,9298122867041077305433),(1755,623995229164667742869735792818),(1756,106394622792095407274688544),(1757,1058470170803527819),(1758,76171182140359338062487722),(1759,106109381910553),(1760,16913014908),(1761,16108044474),(1762,255042247670909137507758366745),(1763,8634040080387332194393),(1764,569521333595312034896233693334),(1765,8965959893569615552647),(1766,12953255960),(1767,6936696433976766767243),(1768,1053926985334677642),(1769,343045836853370347703908058280499616686113),(1770,8670811988390934077609),(1771,842273747645841542),(1772,623996742166607659126263726214),(1773,1135024762164027481),(1774,16913399923),(1775,138555109081203),(1776,1116978479696125980),(1777,133605428486346),(1778,968388832541196432),(1779,9150548929847785488473),(1780,16241868896),(1781,16107651187),(1782,131949516234839),(1783,136355549724761),(1784,136351925076083),(1785,1053908840372445271),(1786,15704260667),(1787,15704997984),(1788,1139545409456677018),(1789,463043377573595008880301309966),(1790,102816284008587),(1791,6936818045460759527558),(1792,16108044403),(1793,131944549703695),(1794,8670811988390866796691),(1795,842257802512646278),(1796,4929185139109147290962479818301587),(1797,7084256874667109523489),(1798,105559626465313),(1799,139102315061402),(1800,1035933474257379361),(1801,7084207325725359611937),(1802,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569662,get4 s2569662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0e6ff8bc306c5 0x29ae670823714d5 0x1d0269ac3f707bd 0x311426d80ff081a) (w 0x12a401b89210972 0x33454a47418942 0xe560a58394952b 0x344a665cccb1bb1)) (q (w 0x332c1b0845d0a22 0x1f147034e17857a 0x22c441484d515c6 0x17d45a387589c33) (w 0x3dc2478db11822 0x57c1cb4e1b81b6 0xd9412780cf123e 0x347c6d8491f8576))) (q (q (w 0x1b5433089531c36 0x153407b84fd0dba 0x381c1b3891f01ee 0x22c46528dff164e) (w 0x386426e80af1052 0x17d4462491f8092 0x21f2462c48b1896 0x23944624d1f9a3e)) (q (w 0x8ec5938d1f0952 0x247c22384cb0ade 0x20a40248e1909ba 0x22c4535850d1162) (w 0x7e4312850d1052 0x2a9c22e8cca918b 0x100a472c50b1b1e 0x7e201ec551007a)))) (q (q (q (w 0x231451c88e50c4a 0x385c2ed45518a16 0x120457a48e59996 0x103467f82bf0b62) (w 0x7e42a884d509b6 0x17e463e491f918a 0x254c2458a6b9896 0x135c26e84fd0daa)) (q (w 0x33fc01b840d0952 0x2c9e223845d08ae 0x123c24087e91221 0xafc53589530b62) (w 0x99c67f80370daa 0x247c26e840d09fa 0x2c9c26a84db0e82 0x23140fc804911ca))) (q (q (w 0x99e0fc86250aa2 0x99c4f281451639 0x189441488b10a1a 0x111c193455183f2) (w 0x1b5424584fd064f 0x5cc32d8657129a 0x32406585b48e83 0x363c0a38dd8918b)) (q (w 0x1894133850b118a 0x1772472c1f90aa2 0x26b41cb81c505be 0x18402f813f12d2) (w 0x244615e86251bb2 0x18402c805f167d 0x25a62fc886a923f 0x2c7615c8d97010e))))) (q (q (q (q (w 0x12a453582b90e82 0x11ec38c4741806e 0x134c27b83c1164f 0x15d42bb874108ae) (w 0x18402f81410ada 0x12448880af19fe 0x23940fc8267025a 0x105c35f45778aa2)) (q (w 0xfac1dc84650896 0x178c24584fd0a02 0x235c4a686d50a2e 0x2c740b9865b0cae) (w 0x16dc0578a6b0572 0x31143128b91006e 0x30c06581450b62 0x7e42bb80ad0192))) (q (q (w 0x15442cd8267025a 0x23a421b85988aef 0x323c2ac82890af2 0xbac3f481e10782) (w 0xc4462285b70626 0x32c46285b10616 0x247c67f80c90186 0x154447285770c4a)) (q (w 0x1c72133c1f904ce 0x360a0cdc19b0332 0x374a2a8cd7f027e 0x30bc15e89a7125e) (w 0x17d449645779afe 0x2c7a35fc3491786 0x1d0626088df0816 0x2bf46e4822f194d)))) (q (q (q (w 0x3fc51182af0e82 0x20e442086bf0e83 0x1fa62fa87a68d7f 0x1d043d18bc3071a) (w 0x384c35f818d0f36 0x35fc0bc8c2f1606 0x20542fe88408d7f 0x12413386bf0e83)) (q (w 0x24460c68d9a91cb 0x12413386bf11ca 0x23964d38c2e8d7f 0x12413386bf0e82) (w 0x99c35f88e51222 0x189442246bf8092 0x247e40a85f911cb 0x363415c840d177d))) (q (q (w 0x24b66bf891f031a 0x117415f80f71335 0x1afc2bb892d1c26 0x99c6bf8c2f03f2) (w 0x1246bf8e0b0092 0x3854458457784ce 0x20e235fcd7f19c2 0x33aa496c79b031a)) (q (w 0x26d46ab80a70076 0xa5447b80650112 0x24bc63686be925f 0x30bc5818d7f125a) (w 0x99c0bc85770092 0x1246c046bf83f2 0x1afc48880491082 0xafc06746bf84ce)))))) (q (q (q (q (q (w 0x3dc06886bf08ba 0x5e40fc892f1c26 0x35fc5818c2f0aee 0x382c0248267125a) (w 0x33e02482671afe 0x32c2133c2e7060d 0x8541d84577990a 0xb1a1d8c27904f6)) (q (w 0x7140e1830d199e 0xb1e28d855b0be2 0x134a186c5cb15c9 0x51c26b45cb8816) (w 0x362447c45f18816 0x23e622c89f68d7f 0x134a2e5c5cb1425 0x14a2488ca13081a))) (q (q (w 0x6fc3f843f587ea 0x6c40de8c668a53 0x14a60db85288fe3 0x28c054825700e1) (w 0x24b65d7894284af 0x1fea4cdca030ff5 0x1e3c5f5883b19e2 0xa4012849c934f)) (q (w 0x2cfe03b873a95cb 0x1c843a881830f2d 0x1c86706885a8307 0x2efe441818d1079) (w 0x5ec3c74bc38f3e 0x1cf2636c76b0e92 0xc843194c7d830a 0x21fc07088c89997)))) (q (q (q (w 0x1d440ca8730999f 0x24e436341958336 0x314388419b887a 0x31f60bf8c7c8e23) (w 0x1dca675c3d51469 0x33c66bf88351a02 0x5c2680c29504f1 0x3e40914d1f9296)) (q (w 0x40c4894d5781a2 0x65454488349227 0xb0c46a8abe832b 0x23566bb88308587) (w 0x1d7a486c90d107d 0x31b463e873f031e 0x1d5c18d880c831f 0xadc11487169513))) (q (q (w 0x2ace21e8ab2957f 0x2afe1b18abf06c1 0x8fa5adc1f116b5 0x289a636c06500d6) (w 0x6ca63ec1f30206 0x2424587805f0276 0x35fe09d81b69aef 0x315a6c1c3d91231)) (q (w 0x7c429d4c5783ca 0x4fc6bf4d8987b2 0x2ace0c58ab29aff 0x2ff26cdc2350365) (w 0x36c61d0827d06ce 0x1b1a593c475164d 0x7644064dc98312 0x252c6624dd3914e))))) (q (q (q (q (w 0x36c66d883a49297 0x37663be81931109 0x200a3f5c7eb1111 0x17c484415382a6) (w 0xe2c57f405f961e 0x2de408081b29bff 0x9413d4e078622 0x382e15d8305036a)) (q (w 0x1e2a706c21517dd 0x122a1facced07ea 0xbc65747098e12 0x33b6043898a995f) (w 0x1242595c0f91655 0x2f8c3c94e15929e 0x202270bc8590ffe 0x21ce439879d17c6))) (q (q (w 0x9da70cc02703f5 0x5d2275c27509d6 0x12dc3574e1b80ee 0x8b428344b38966) (w 0xa1c5ad8275181a 0x38764638172896f 0x110a70fc1a50141 0x4cc0b94e218836)) (q (w 0x38361268e0c9c47 0x5d2712c18d0f45 0x2c08345458a8a 0x1b542804e27800a) (w 0x11c405886a49c53 0x6c1018b9888e3 0x9ac13480b3009a 0x1984322817502e6)))) (q (q (q (w 0xce457542d385a6 0x2e42352c1e90a96 0xe8a3e2c0070f8a 0xb4e35083a505a6) (w 0x37408680b102e1 0x1a843228d3e8163 0x2bae461812a81bb 0x230c0554b9982ca)) (q (w 0x18b445b4d3f8246 0x389671288411c57 0x221a716c09d02d5 0x4740554e259c4a) (w 0x189445b411d82ca 0x38c61ff80429c5f 0x38ce35783eb05ad 0x33ea71ac60112c9))) (q (q (w 0x271a71bc65b0c7e 0x38e61d283a10402 0x38ee68982eb0761 0xa5441f4e3d9962) (w 0x32b615d8cac9c7f 0x9ea6e8c1451ba1 0xc1464882750fca 0xaf465147e5846a)) (q (w 0x390606788429947 0xc2c0f682bb0361 0x189441f4e43861e 0x391e2dc88451c8b) (w 0x12344d0c5b71341 0x392e0f7853a9c93 0x31ba726c32f0615 0x2be2637c00d0012))))))) (q (q (q (q (q (q (w 0x10644cd4e4f85be 0x394606187b49337 0x26224c2c9850861 0x134c5c08405025a) (w 0x30bc0c288349ca7 0x2ffe1448bfe9cab 0x251a72bc4dd09fd 0x333a72cc0e1030a)) (q (w 0x8dc6d84ccf830a 0x35c66b888309b63 0x396e25780e30919 0x2932635c22d18d5) (w 0x21c0bb4e5d830a 0x2dbc15b8c969cbf 0x1b421f80aa992f 0x398e0a189c29cc3))) (q (q (w 0x195c34b86931255 0xe041b1469382ea 0xdfc1428bfc9ccb 0xa41ee42858452) (w 0x39a668b8ba49ccf 0x386613b8e1904e9 0xb120fec02703f9 0x8dc4f44e6b819a)) (q (w 0x82610486f69cdb 0x16c21f8c3f11ccd 0x71415b8abf099a 0x1bde2048c9e899b) (w 0x2fda733c4050861 0x1aba737c389070a 0x309a253c4a3094e 0xb644e44e7188ba)))) (q (q (q (w 0x43410380150492 0x5d408783a50162 0x134c62a84d4802b 0xb660bf8762840f) (w 0x2ddc62ac1470da5 0xb72739c1ed1682 0x7b45a08e73046a 0xe1c1c58d7485bb)) (q (w 0xc2a16ec1e105ba 0x225c6488d7505ce 0x1cc4fc4e7383c2 0x294c34b865702e6) (w 0x1e840bf830b0626 0xb7445d812d06ae 0xe243be837f107e 0x28a464349f99ce6))) (q (q (w 0xb74739824f13f2 0xb740f68b4085bb 0xc3c16ec1ed1442 0x305c12a8d7493f3) (w 0x122739c2e704ea 0xb747394337866e 0x2d0273ac9f9046a 0x2d0673a8005028e)) (q (w 0x12273ac62b0091 0x1b1a024c2dd1542 0xe9434b8657120e 0xc4c13a8e7304fa) (w 0x1cd43d0818910ca 0xabc16e83b10116 0xaec369889713f2 0x126024883f1682))))) (q (q (q (q (w 0x22dc02482371c01 0x35d2024c2dd144e 0xc42363c32f0672 0xe82024c2dd0092) (w 0x1641b24015802a 0x297a16ec235182a 0x381c3c4817506ce 0xec460b8c4300e6)) (q (w 0x61418980db112e 0x20fc3ab82150f42 0xc0c18082dd0666 0xb763638d750092) (w 0x1240128c990f11 0x8d402c835c920f 0xc0c01289070382 0xd7617380490602))) (q (q (w 0x283a483c23505bd 0x4b471e89f9888e 0x17ec4e18789116e 0x21dc3d084af030a) (w 0x22bc48382df1c0e 0xcb441f835d1202 0x225c45c82dd05ce 0x1d5c02483010606)) (q (w 0xcec6ba42dd8d8e 0xe8216ec2dd0662 0x39cc1af435d9192 0xc0c18082dd0452) (w 0xc0618482dd8092 0xd9418081ed18a9 0x24aa180c049195a 0x1cd441f87a10312)))) (q (q (q (w 0x1cc044827d17e6 0xc1413d82751c16 0x225c1b38301055e 0xc060248cad01b6) (w 0xc1413d80591c15 0xc041af83630f13 0x63444243018092 0x2cec2858a4e9193)) (q (w 0x8d411b8a8103de 0x12416e8d2d120f 0x1261808237115e 0xb7608081030da5) (w 0xc06415831d1029 0x297e421817f0f01 0x161a550cda51069 0x2dd25a0c25d0c3e))) (q (q (w 0x118c2254bf3851e 0x2752231c48f0922 0xe8a62ac927069e 0xd341a98c999c3a) (w 0x2b5a1a6c08718aa 0x295424643538836 0x2b5e2798c9e94ab 0x209a627c19d189d)) (q (w 0x38bc2fe8c558c4a 0x9dc1068900993f 0x28fc48e4d2d846e 0x6143f14a3f863a) (w 0xffc50547e38636 0x58a092c121024a 0x23b40b84a0b8276 0x27e04f8e2c9b4b)))))) (q (q (q (q (q (w 0xa0c03a867d1361 0x26c61aa86208cfb 0x380619782af0615 0x382e0798e151641) (w 0x275e26b89d709b5 0x9f414180ab0e75 0x1c0e3818d8e9c2b 0x9d470ec2890e2d)) (q (w 0x1e5a716c2af1a0e 0x30be61787511caa 0x21f43ae8c4b19d9 0x33b644587a71b6a) (w 0x1c726dac5f51115 0x17d43ac471d8956 0x188c6434e3d8eba 0x38b2643c2bd0c52))) (q (q (w 0x34cc1d14e73846a 0x260c2e44e77907e 0x2f644424983998a 0xfee1fd8e209cf3) (w 0x38860bc80a11605 0x22b273dc2370ad5 0x350273ec8230bf2 0x5c43d04d418676)) (q (w 0x270c66f4e7f8cc2 0x39c2474e81841e 0x3240d94e838956 0x15dc6a684b49d0b) (w 0x29da743c2bd17ae 0x36c69788d500c6 0x380417382b1070a 0x216c42c84a91cea)))) (q (q (q (w 0x2c3c514862910d2 0xce44d242b19a9a 0x2c3c12782b1191e 0x33c6a685091452) (w 0x18a4743886910b6 0xe244be42b18c4a 0x92c64781f30ede 0x3ec189832f0622)) (q (w 0x3a1c15885731962 0x21ac73a8831057a 0x216c42c84a90c4a 0x35da158c62910d2) (w 0x92c647876f0712 0x39d441883130672 0xf34223848a91ab 0x16dc48a89531a26))) (q (q (w 0x2aec46c8ce50d2e 0x35dc1b38389070a 0x1dbc0cc82bd019e 0xac43a6832b0496) (w 0x21a442d88590952 0x20c4312886b0c52 0x159c53b49159cea 0x14e428581431452)) (q (w 0x87451380db005a 0x39d4418819903ce 0x398c1a3497d9962 0x2454658857712fa) (w 0x1d34195824b0ede 0x216c42c84a90562 0x18944358e751062 0x2822158c62910d2))))) (q (q (q (q (w 0xaf4081831108ae 0x115c62c48598562 0x35dc1b38b4709ba 0x12e4195824b0ede) (w 0x2ef248ace751062 0x2f5c18888d50a66 0x1d346ad8c8301fe 0xac442c80cf122a)) (q (w 0xaf442d886b10d2 0xc42158c6290c4a 0xaf42c18ca11d02 0x32c5878a29049e) (w 0xb451348599a26 0x9c6e548d5805e 0xac61588864922b 0x25f6656824f08d1))) (q (q (w 0x19aa4d2ccd91c4d 0x93c740866b991e 0xb9c10782bd1452 0x242423481b29577) (w 0x210c50c87489907 0x195c46b86970742 0x2aec5874a198cb6 0x2aee15e830b0622)) (q (w 0x1e7a4d0c9a11cb5 0xd646004ca182fe 0x34be31288b099cb 0x1b0a60cc1c91831) (w 0x34bc45b4d5b828e 0x356e0a28d5a9a5f 0x13f26bbc38b17dd 0x21c1694dcb8952)))) (q (q (q (w 0x3a1e64383089cc7 0x34bc2fd8625115d 0x11345c048b19162 0x361c0b94d2f8782) (w 0x79c19c83069d13 0x12ec4894e8b81f6 0xcec7434e8d8796 0x273c0944e8f83ce)) (q (w 0x29401981a4939f 0x241c18540a7814e 0x1e7c0c28a0e9d23 0x111c63e80371b8e) (w 0x344c42c850b036e 0x20f4459875514ce 0xcb4198832f05d6 0x24243db812d1d22))) (q (q (w 0x224c4588b0f00be 0x1acc2cc432d8392 0x2334399827d115e 0x135c650858700f2) (w 0x88c03188631126 0x14c40a380af1452 0x142c22e81b703de 0x32c40e8877b08a6)) (q (w 0xe1441e8a671a26 0xe1c17782e705c2 0x724196836706fa 0x115c08340799162) (w 0x1232170c8b1020f 0xb82196c8751b8e 0x336c0f48a810672 0x22c41ac8abb049e)))))))) (q (q (q (q (q (q (q (w 0x1bea2c3c00b000a 0x56c170833b007e 0x28b4288815f1546 0x161c28585af09ae) (w 0x336c4588abb1126 0x2c002824f00f2 0x161e1ac87c900c6 0x142c6a0851109b1)) (q (w 0x22c42c38d13149e 0x336c1ac87c900c6 0x220a2c3c079049e 0x2bc2c386fb80a6) (w 0x1a5c32b8e888b0f 0x36da42cc17f0742 0xc4c42c883d0706 0x1dec008879f1962))) (q (q (w 0xd9c0a18147028a 0x161c514812d015e 0x51c00845879162 0x22c4658830b195a) (w 0x95466d485986b2 0x24540f68c1504e6 0x21640a381450022 0x161c03c88b106b2)) (q (w 0x344c223832c90b3 0x236434b85b712a6 0x1d540c28dc70742 0x1e7c703883d1166) (w 0x3a04199833b0672 0x8d44838cdb0626 0x2aec51480db0452 0x22c41b3858710b2)))) (q (q (q (w 0x38ea196c0791126 0x1e7c48a818513f2 0x1d5464188751b8e 0x20f45138e071166) (w 0xccc0f0833b0672 0x224c1148e9119b6 0x4b4484805f00f2 0x161e458832d161e)) (q (w 0x1a5c0a18a530ef5 0x6143118657116a 0x4b441e83471cba 0x21d437d87550626) (w 0x320c3cf810301f6 0x1bee458805f161e 0x191a42ccd8704d9 0xc4c5df88591b0e))) (q (q (w 0x7441118e75107a 0x70c48486fb144e 0xcb42c380af0f6e 0x1e63cf88b100f2) (w 0x1e46588c830615 0x1e6458832d00be 0x8fa02fc05f1905 0x6dc0f78cad12fa)) (q (w 0x22c459d8a4f0a16 0x5fc043890a865b 0x21143c1886b0f4e 0x323c6a5837d070a) (w 0x88c06d81d10a32 0x22c402f824f06b2 0x7a41968235015e 0x12d428f8cde8b0f))))) (q (q (q (q (w 0x17dc0f485870b5e 0x93c1ac8a8100f2 0x22c4658830b00be 0xe0c029888a8b0f) (w 0x2bc4588cb100be 0x2a8c2628acc80a7 0x2bd417084d702b6 0x1c4c127800b072e)) (q (w 0x14c0e384b5149e 0x142c2d787d50bba 0xcb411a80630b0e 0x32c402f83591502) (w 0x1e42fb88b10616 0x161c28585af1bf2 0xcb402f835900c6 0x22c46588a810616))) (q (q (w 0x2a04185832d1946 0xd72029c8b11962 0x1b6c1c187b502fe 0x24f40a3893f0d56) (w 0xb8609683670692 0xcec50c89a11085 0xe8460187491066 0x196c32b894d0d2e)) (q (w 0x179a196c31302e2 0x12bc4a988d71c92 0xe843d286970d36 0x2fe43ca878f0676) (w 0xe2c0c7832d0e7e 0xcb61b383130706 0x1a5c1d08db71089 0x1d740bd8a4d0cae)))) (q (q (q (w 0xcb46ca878310fa 0xc4c03c85f71162 0x3ec0a1836700a6 0x32b409682e10206) (w 0x22c44848a2905be 0x14c18980790bee 0x345c3ec417b81b6 0xb8648a8005047e)) (q (w 0x2bc4cb8e1f0e75 0x9f417082510452 0x24541898845074a 0x1d746858d951162) (w 0x9f413c823e85c3 0x211417083a50392 0x293432b8697066e 0x21f43ae81431a16))) (q (q (w 0xc4c03c85f71b2a 0x5ec029830301b6 0x40c4588915000a 0xb86096801f01f6) (w 0x18842c6861b0b09 0x142c2668b3d131e 0x17345628331047e 0x14c0e281c9039a)) (q (w 0x22c448a88d5000a 0x85433583b0865b 0xc0c11f838384f2 0x22c448a800500a6) (w 0x5ec1ac82e1065a 0x8fc19b8a16847f 0x94a11fc0fb00a6 0x188c11f42538a3a)))))) (q (q (q (q (q (w 0x93c1c1423f85c2 0x8fc58789c30f92 0xc0c4588005122a 0x2c2a11fc17b00a6) (w 0x8744c783dd077e 0x4042858c8f15e2 0x8d40d98e09018e 0x93c1ac805305ce)) (q (w 0x5ec458823f00be 0xb844d287c885c3 0x8fc02f817b06b2 0x19ac66f42e19162) (w 0xcb419c82e0865b 0x8fc02f82e7049e 0xb8602988b102f6 0x1362083c45d020d))) (q (q (w 0x38ec28887c900c6 0x5d403981071a26 0x6141d086970cae 0xccc3ae88451b2a) (w 0x71c19d833905c2 0xb9c1ac824f065a 0x5ec11f805f06ce 0x17dc45880db0606)) (q (w 0x41e029831300f2 0x2e5419e8ced0561 0x5fc057850b0abe 0x365442281ed03e6) (w 0x51419b87830362 0x1e42fb8143028e 0x41c55d8a2700a6 0x191c13640799162)))) (q (q (q (w 0x20fc3d0817b810e 0x317412886251c42 0x2bc1c589090446 0x24540f680210012) (w 0x343428f81b10562 0x51419b8d650b5e 0x74455d8313028e 0x22c40838a27041e)) (q (w 0x20f2029c07900a6 0x206a03cc8150bfe 0x176401b84a91bea 0x115c23f850a820f) (w 0x14c6e1423f972a 0x14e0298d8f0c4a 0x2072170ce0f19e1 0x1e45df818d0bfe))) (q (q (w 0x37dc0838a548607 0xc0c6c6432d89f2 0xcce6c786270607 0xcde3b485ff0ef5) (w 0xe0e14d83410765 0x33c423fc38d15ed 0x336a25ac3330c4e 0x98c4b1828b0bee)) (q (w 0x1dec0c08882898b 0x13366ca8d910bee 0x12d419983610286 0x13e41c084cc89f3) (w 0x222a199c4b50666 0x21146ca84cd831a 0x365227cc333096a 0x13e42fb84b5177e))))) (q (q (q (q (w 0x17dc49f43338666 0x133442240118022 0x13e65df85f7096b 0x39522afc00b0b05) (w 0x68c1c1410b8216 0x160e0038b928707 0x33aa2c2c29d0d49 0x2c6e84587877e)) (q (w 0x186e0c4867c8b1b 0x66a335c3c91a5d 0xf04593419b8316 0x82628982088cfb) (w 0xf2352c35b0f11 0x674497403d8782 0x1c4e0d48e388df7 0x33a3c4c23704ed))) (q (q (w 0xf0c2c340cf8bb2 0xeae00583aa8b0f 0x1f1201ec4410079 0x50437d479f8202) (w 0xb1e1fe82c68df7 0x1ede03a82831931 0x2e5424f83d90a15 0x5c401b80db08ae)) (q (w 0x1f1619988b114fe 0x220a42cc4c31935 0x18a46b4487597be 0x1a5c1d0831d1166) (w 0xde43e288cd8cae 0x20f445a877b1016 0x50c096833300a6 0x363c0a381450022)))) (q (q (q (w 0x258e31488ba925f 0x23d24bec92f0bee 0x115c64d85b10942 0x12b4292820891eb) (w 0x11ac05d8bd50922 0x199434186ff055a 0x3cc67d8a9b0402 0x9241b888f5006e)) (q (w 0x230418e83a50742 0x18fc4a6869712fa 0x1f1432d865711ae 0x1e0c40987d71142) (w 0x14c49785f7108a 0xd2419988b10b36 0x5140088143025a 0x376a235cd8f028e))) (q (q (w 0x1a0e4608665890e 0x2ec17e85250a85 0xef437986c10896 0x13f427284650d52) (w 0x179c105888b07ce 0x111c2d885b70bc6 0x2304341848d12a2 0x235c19988b10b36)) (q (w 0x357c32b86d50c7e 0x443e2865b129a 0x3cc0968147028a 0x363c0a18783090e) (w 0x2ee235862b1142 0x221dec62b08d5 0x22ca232c341067e 0xef443a86839be6))))))) (q (q (q (q (q (q (w 0x1b5405d85f70ef6 0x4b419987c50cae 0x51c0a280110286 0x31a440540bb9b1e) (w 0x13641e28a58877b 0xd841b28511173a 0xd9c6ed88d88d83 0xc741b085b71182)) (q (w 0x22c42d886c1108a 0x14c1de8d8f0666 0x376c5ea46ff9182 0x5c168480b890e) (w 0x11c67d86d90bce 0x4411a87f685a3 0x1fde6c780130102 0x18e431d87011c65))) (q (q (w 0x1e0c09784e10fee 0xc74422855706ca 0x13f4280841705a2 0x2c8402386651116) (w 0x1a4436a870514fe 0x202c36789530cc2 0x230437f844708ba 0xd2419988b10b36)) (q (w 0xef405d84871b1e 0x22843eb885700a6 0x2d6c008466592c6 0x2ba37fcd8f0f92) (w 0x37044224701810e 0xc7431488b28fef 0x331432b86970742 0xccc1b0836710c6)))) (q (q (q (w 0xef407980bb1b1e 0x35a433285f700a6 0x202e33285f7107a 0x21d632b86d510e9) (w 0x5d443a862b0d05 0x1dec6c380f30d07 0x363c199880b0aae 0x17dc02983bd0176)) (q (w 0x23340ba480b8cca 0x2dc32b8a7e919b 0xc7452989f30d2e 0x2dcc1c288b30ef6) (w 0xd24458859b0596 0xd9c2fb884f01e6 0xccc3e688cc925f 0x2ec1b0836701e6))) (q (q (w 0x20f46c78053077a 0x7723e6c6650bee 0x27cc17e86710632 0x11c09780b70c72) (w 0x1a5c32b87c314fe 0x4c13e892b0746 0x1dec22e80110dfe 0xb2c17783850b62)) (q (w 0x3cc1a483330b36 0xd841b3884f0f8e 0xef405d8365046a 0x202c0578d8f00a6) (w 0x17dc3e68733107a 0x4be45885210cca 0x337c1468e710dfd 0x93c44988b1025e))))) (q (q (q (q (w 0x2ec1b2823506c2 0x2bc6c78053077a 0x17dc3e687331016 0xa3468b412f8cca) (w 0x16d422e80110116 0x363c1b282351162 0x29fc18e8d388633 0x2dcc3bd81311166)) (q (w 0xc6466d8385125e 0x16d422e80110026 0x1f34399812f0a16 0x17dc19988b1107a) (w 0x8d41b0824f0cca 0x14c1de80bb06ca 0x4be40580af1b1e 0x382a18cc4c51879))) (q (q (w 0x1cca37fc3d100ee 0x4443186ff0632 0x22942da844708ba 0x8d419988b10a16) (w 0x19942fb889319be 0xd941b0824f06fa 0x363c02983bd0176 0xc66097880b015e)) (q (w 0x79413c80730d05 0x1dec66f84c50632 0x93c097855706fa 0x202c057836106ca) (w 0x3cc33285f71126 0xef46c783330176 0x2ce413c40bb80a6 0x7c455b8c9b1b06)))) (q (q (q (w 0x1b040a381450022 0x115c2d8862d0c56 0x363c4588b950a16 0xd9403187c8825f) (w 0x4bc6c788b1140a 0x1f14250887480c7 0x5143bd80111936 0x18c09681470286)) (q (w 0xdc1de8d8f0666 0x22d445880530176 0x280c4738882825f 0x128446f84bb1166) (w 0x135426e8481125a 0xccc097846b1496 0x2e5428588a3077a 0xdc22b85b10b6e))) (q (q (w 0x4be45880530176 0x230450188e71115 0x24b425088df0976 0x292c26a84dd0902) (w 0x228c1de833308d6 0x16c42db8b950a16 0x14c05d803708ae 0x93e09785f71162)) (q (w 0x1d744f0862b1181 0x127c32d80fd11ae 0x326c1ec87c50942 0x4b40a381450022) (w 0x4bc2fb824f00c6 0x2e542d8850b0b6e 0x22c405d803708ae 0x18e02983bd1b1e)))))) (q (q (q (q (q (w 0x230205dcc211115 0x3652097c8b30bee 0x205c354406380c6 0x105c23783eb0376) (w 0x6a4100834b059e 0x13f428b85e70bd2 0x1b5438282fb05f2 0x123436789530d22)) (q (w 0x9242548487065a 0x22442ff881e8377 0xe840dd83a4849f 0xc7424686cf0d42) (w 0x17fc40b41bb8952 0x189c0314319909e 0xfae25488e6865b 0xccc22381bb1bed))) (q (q (w 0x14c6c98d8d01e6 0x41a0ddc32d00f2 0xb3c4e44107890e 0x2e402380190352) (w 0x2f5424782490402 0x29fc59082fb05f2 0x19843488953074a 0x179c38687050d42)) (q (w 0x16c42db810711b2 0xccc458831d0376 0xcb403c8319049e 0x14c6c98d8d01e6) (w 0x643118d8a8033 0xe1c647401980c6 0x188c03140b98716 0x6ee31288b8820f)))) (q (q (q (w 0x27ea083c10700c6 0x1b3c52386a1025a 0x2032100cbd501e6 0x18c18e82498c4a) (w 0x41c235c053049f 0x1996031832d1c8a 0x2ad2341c9eb0f15 0xd9c38683610cc2)) (q (w 0x18946f688d90bce 0x19943078e450492 0x16dc196833300a6 0x18c00c81070b62) (w 0x9fc10446659162 0x372a3e4c3250e67 0x1e5c1d087cd926a 0x3cc661480b8f1e))) (q (q (w 0x220e1e88e0a90eb 0x224603180530491 0x121c03186251bdd 0x20ba459c1070bb2) (w 0x1c1459082d10402 0x1b3c4a986610d22 0x3cc4598bd5148e 0xccc458859b1122)) (q (w 0x41c00c8349065a 0x18c3078665088e 0x14c083824f0403 0x301414a8e68849f) (w 0x1cc057883f1bfa 0x4b43308b21198a 0x12a45ea8a470d9e 0x197a168c0f3106a))))) (q (q (q (q (w 0x196c4a68bd50952 0x3cc16887291c36 0x804341824f0ff6 0x22c4332844708ba) (w 0xcb4031833300a6 0x6608385d90032 0x18c100c62510c9 0x29e467d40198032)) (q (w 0x16dc22b85b0849f 0x1c14332c5e705a3 0x22464588019006e 0x774290850b1729) (w 0x18dc33782f704ca 0x6401b859b0cc6 0x8fc13c41dd9162 0x1cc0ee8281015e))) (q (q (w 0x5cc06d80e901de 0x224432b87c302e2 0xe941b8837504fa 0x6401b83330742) (w 0x235c33240e99162 0x6401b80e90d36 0x5140db40e99162 0x5c406d8cf5028e)) (q (w 0x19845ca81dd8f8a 0x3a440f85170e1a 0x6401b88a30666 0xb4446c40e99162) (w 0x6401b833306d6 0xf640db42659162 0x33d424f8147028a 0x1c34330817101b6)))) (q (q (q (w 0x16c428585b70bce 0x3a43fc8457172a 0xdc451833304ca 0x3a645880530032) (w 0x27b420580c3036d 0x142c1e9892d1702 0x2e5464d89430932 0x228c031830d08ae)) (q (w 0x9964588019006e 0x6da074c0e90942 0x2e540a381450f8a 0x1a3c3d78cf50c86) (w 0x347c48e85ff01b6 0x6b40d487ab0f8e 0xdc451833301d2 0x3a645880530032))) (q (q (w 0x127c0a383d90d55 0x39fa168c45719ea 0x514168436b8c4a 0x36341b580db19ea) (w 0x12842db85e70e1a 0x2e5413285b10a16 0x228c031833308ae 0x3a44588019006e)) (q (w 0x172c0db40e988d6 0xcdc3e284f3166e 0x115c0318d931b1a 0x14c00c8037172a) (w 0x7743b342d19162 0x1984168847f0ebe 0x12842db85e70e1a 0x115c5ca82650b62))))))))) (q (q (q (q (q (q (q (q (w 0xdc45180630666 0x11ac45880530032 0x266c47a40e981d2 0x196c24f88d71a06) (w 0x5143da87c507b2 0xd841af878f028e 0xdc5ca850b08ae 0xcb43fd88b10032)) (q (w 0x184c07480530bb2 0xdc22b85b100c6 0x239a0eec8b10032 0x189c03c42d18642) (w 0x41c03180e903ba 0x20d40a683a081d3 0x1a84326832d021a 0x239c38687730ea2))) (q (q (w 0x383c08383330bce 0x137467a80db0942 0x228c46f806309aa 0x994074812d1496) (w 0xdc22b85b10b6e 0x338a0a6c8b10032 0x266c3608d930642 0x17142d888df029a)) (q (w 0x115c13281071496 0xdc45180e9025a 0x22c402980630032 0x18e59f87a680a7) (w 0x3a644585f91039 0x41e0818101037d 0x5365b1821916e9 0x77622d82c10b69)))) (q (q (q (w 0x232132c20d1509 0x2da196c0070016 0x5a46784333859a 0x1fac421436b82f2) (w 0x11ae34187a486eb 0x22e2180c3010ff1 0x145e406883f063a 0xf7a2ecc31d15b1)) (q (w 0x3e4577466593fa 0x1a0e46f8d568cdf 0xd7a360c0e11295 0x1e823e2c69713b2) (w 0xde441647c79c06 0x38723f5c9950ed2 0xf442454891851e 0x22d618e89f29167))) (q (q (w 0x233626b8bc509b5 0x94e2b482530add 0x219247ac6d509fd 0x3cc3ce492f9b52) (w 0x17f440749359012 0x327c41449638ff2 0x265673a8cf092fb 0x21124cbcb431025)) (q (w 0x29ac38449a18bf2 0x17e43a347099cfa 0x17e440f49a58eba 0x103457049c99142) (w 0x25a64b4881893b3 0x27ae31186291aa9 0x7340e381cb1041 0x27ee0c38dc493f3))))) (q (q (q (q (w 0x1c9e39385f90e75 0x2e3406181b70b69 0x2a64206849909aa 0x1e0a4fecde308ae) (w 0x24d2501c7690bf2 0x12342458bd51856 0x137a49ac48b18c6 0x283e27e85010876)) (q (w 0xda0a8c3e902a1 0xfa625084a91936 0x2866143828d17f1 0x482516c627185d) (w 0x31405f8355182e 0x3442798b6a948f 0x28b450c8cf1187e 0x2bba516c62702f2))) (q (q (w 0x4ec23680390b1a 0x35ca526ca19187e 0x39844e085990126 0x83c10e83b10c5e) (w 0x291c2368a4d0686 0x70c3cd8c3f0276 0x30c46788039145a 0x30da049c1791432)) (q (w 0x3440b1806d081e 0x22c04485510d56 0x5e46188cf10f2e 0x2bac0b3434398ee) (w 0x9e409d80d1041e 0xe4054879b187e 0x33c404983431432 0x24e0bc8a191862)))) (q (q (q (w 0x24a1a1cc31185d 0x33c2049c343038a 0x325c66443b19862 0xa5450c835f0d56) (w 0x243c63b87ef16ee 0x4922a8c34904c6 0x59c03682b51976 0x50c0b183611386)) (q (w 0x5e406a87a1052a 0x35bc3ee83430f36 0x97a092c0930762 0x98466e8bff196e) (w 0x28645fc822900d6 0x15440bc87dd024a 0x24e1d880931ade 0x2c4a092c0d11415))) (q (q (w 0x24a12fc08b0066 0x88c2b740938c1e 0x4a4174812284c3 0xd0e46a83dc85d3) (w 0x7a4540821d0a71 0x1d9c73a876a8763 0x24222a8c3210656 0x3092128c25b04a2)) (q (w 0x154439e479b800e 0x22c415b80528aa3 0xafc061895a8fbb 0x270628488c4921f) (w 0x1262505c74f18cd 0x197250cc44f097a 0x386c21e80771a0a 0x1cc5d18814945b)))))) (q (q (q (q (q (w 0x5c023864e948f 0x5c405882fb0556 0x198432686910cf2 0x16e45ef85e70e1a) (w 0x1ecc4178625108a 0x193e070810b0972 0x19e417d82ab148d 0xaae07086610d22)) (q (w 0xaac36e864f107d 0x1d244cd87fb1086 0x1c3472389cc8557 0x1ec1f684708c9f) (w 0x43c08682fb002e 0x1934348867902e2 0x13f420b864f0cc2 0x1ecc41788370a02))) (q (q (w 0x5e070810b0972 0x27344e585231659 0x235c33c80b105f2 0x1b5c330864d0d22) (w 0xaac05780170dba 0x1ecc417810b01c2 0x1fec42187490972 0x3f43da40179336)) (q (w 0x115c55b40b181f2 0x5d424484fc8217 0x1af435a86610daa 0x135420284dd086a) (w 0x11b2087c44709b6 0x36c55d42ab9236 0xfb659081750ff6 0x10a42c485631621)))) (q (q (q (w 0xdf46b6441794c6 0x12261be8b6488e3 0x148e29a85ed0d7d 0x158e5b08c5b0795) (w 0x193e26a814319e1 0x115c2228b830d91 0x7bc720444599ee 0x1cc3fd827903da)) (q (w 0x1b743308a5d14fe 0x1afe42184a90a02 0x1fec0798e1b1061 0x1b74330827903de) (w 0x263a364c4a90a02 0x1cc59087fb07e2 0x1b7433084870d92 0xfc621b84a90a02))) (q (q (w 0x1b5435a8bd11061 0x20ec42184a90a02 0x272e03b88308d93 0x1e3c58183f10d92) (w 0x20d42c98597086e 0xfc639486291086 0xbac23985f51869 0xc40918bf71816)) (q (w 0x22c12f83db0242 0x2d6c0198c3d1886 0x2b6a12fc0d71072 0x33c41edc4551546) (w 0xfc422088390d66 0x164c37d87b48b27 0x5e46788c2f04be 0x121c31288450b2e))))) (q (q (q (q (w 0xfc435984410c52 0x19dc381425f9072 0xf6e41c83da8b27 0x210400b8c0b1a45) (w 0x11b4241809504ea 0x1e2411b82ab1c0a 0x11542078b8509aa 0x1dac099881513ae)) (q (w 0x1acc22087b507b6 0x1afc096843f1072 0xfc412f85930f1e 0x165c2c788350c52) (w 0x1b2200bc4370c4a 0x5c5ad8c1116ba 0xfc43c7825f0d7e 0x165c21b84870952))) (q (q (w 0x5e3148843106a 0x22c13c844d1411 0x21040a282aa812b 0x17dc2fa8815107a) (w 0x189442287b50bf2 0x163c2cb8593012a 0x1acc00b88330c4a 0x111442040959072)) (q (w 0x211404a825f8bea 0x5e00b88330c4a 0x205442084530c9d 0x33c427685f90bea) (w 0x189442288390d66 0xfb442040959606 0x17e42fa8661102a 0x16a41edc6dd025a)))) (q (q (q (w 0x20ca1f6c4a90a02 0x10dc41883ed04be 0x21143148843106a 0x1ca403a80950c4a) (w 0x97e3c78017015e 0x1d2432b84b91c51 0x104405880db198a 0x205441e844d194a)) (q (w 0x2c642185f90bee 0x12a428083db14b9 0x1e3c5f580b11066 0x25412f86b31062) (w 0x210c4228017015e 0x20e43148625106a 0x30f448d4017886e 0x14c45887dd1926))) (q (q (w 0x19dc3c48c7504f2 0xa0c03a82d2812b 0x97e2f78e868163 0x3242169c4a90915) (w 0x146c1878311043a 0xfb646487a087b7 0x35421f8c32f060d 0x10461d283a104fa)) (q (w 0x166221fc32f1ab1 0x25b2222c4230852 0x29fc3af458f8986 0x2a5c49b4593825a) (w 0x17d4501877f0476 0x1e0c2fb877b0f06 0x193e314877c8b2f 0xd8a35fc1c51419))))))) (q (q (q (q (q (q (w 0x25dc54b861700c2 0x1b262bc856c8c2f 0x1df431285f50f05 0xd9c1b187ea8e07) (w 0x25b62fb877a9193 0x18943c18597081a 0x2a6401b45978efa 0x291e2ca8536941b)) (q (w 0x29360f88bb904f2 0x16b426a8611154d 0x1846462845d1472 0x1c4c26f4a4f8c9e) (w 0xa9c245891d07c6 0x1dd44928361088e 0x1dcc25487830eda 0x254c2c9864f0f02))) (q (q (w 0xd9c35086610d22 0x2364474870d0e0a 0x1d9c3f383eb0bce 0x1dac67886250aee) (w 0x18b42cb8a4f0db6 0x193c3c087730952 0xf8c2fc876887c7 0x280a1f1c6250f06)) (q (w 0xf345aa44df8c4a 0x122c6b581d10a4a 0x1f0c4a988d7123a 0x18b43b586970d36) (w 0x193c3c087730952 0x14941f382088b27 0x235c48e848b1ad6 0x1b5436b869112a6)))) (q (q (q (w 0xddc30584fd0dba 0x1f9c2c983a1074a 0x111c26f85770ece 0x16fc2d785ad054e) (w 0x1d8425483e30b6e 0x18943c1864f0f02 0x1b6c3b5877319e2 0xf8e3168597149e)) (q (w 0x115c1f3cbdb1531 0x193c31283e3006e 0xf8e2cb8a4f0db6 0x25c2292c02b1781) (w 0x7c40ea459384fa 0x282c18741d59772 0x874633460b83e6 0xf8c3be47138a6e))) (q (q (w 0x7c22b849e87c7 0x157c23e871a8ec3 0x1c6e24a849f01f2 0x87e200821f0ab5) (w 0xcde19b82c100a5 0x100624f80f91c61 0x8410880cf03f5 0x34d4200849491d3)) (q (w 0x199422d871a8803 0x116c200821b042e 0x1e0447485970db6 0x8c3b042178c9e) (w 0x14244b64217842e 0x18943c182170803 0x85e3b983e30efa 0x193c189830f0fcd))))) (q (q (q (q (w 0x18945138a028ccb 0x8400f871b8efa 0x18944808a028ec3 0x1c146b38dca92db) (w 0x2c0437586e51266 0x1d9c4b687650ede 0x74290850b0ec2 0x193c3c087710952)) (q (w 0x199467886250f06 0x1dcc3be862d0ed6 0x7c1f18503042e 0x10043bc401f8042) (w 0x1df43128783003e 0x93c590401f87c6 0x1a843308691074a 0x10062548772849f))) (q (q (w 0x193c3b887810bce 0x3dc10d80428ccb 0x1c3412787670612 0x157c2db8cf10cca) (w 0x1b6c10b8771018a 0x1dac3af8597003e 0x1994127870c8087 0x1d7c3b5877119e2)) (q (w 0x1dac678824e8437 0x10045ea46658ebe 0x16c422386650d9e 0x1dc43af864f0f02) (w 0x86e10b821b0b6e 0x1dcc67889251b95 0x33436c868f1266 0x1d9c10d82a70192)))) (q (q (q (w 0x1e043af804318ca 0x1b6c10b87710c9e 0x1df2021c597003e 0x10e02182178c5a) (w 0xf041df84f70bb5 0x7c02185970db6 0x10c312877c8087 0x10c26f877c8087)) (q (w 0xf8c28483368087 0x193c3c0877311d2 0x165c00f86db0086 0x1f9c10b876a8087) (w 0x10c189855111fa 0x193c3c0801f0db6 0x2cac01b401f8b2e 0x1e0425084a91846))) (q (q (w 0x23fc24f40438c9e 0xaf4501421788b6 0x1f1210dc77d0c4a 0x5ec0b982230cae) (w 0x2aec096875f010e 0xc2c1898a030562 0x7440f687650436 0x1dac67886250e36)) (q (w 0x1d920bdc77d0c5a 0x1424480877913f6 0x280c2fb82b10ef6 0x1cf46f0875f0f06) (w 0xac01280fb0ee2 0xf8c327817b1262 0x165c3be87730c4a 0xafc284805282f7)))))) (q (q (q (q (q (w 0x1e040bd86db019e 0x165c3b983e30c9e 0x1df43168cf082f7 0x13742ed87ea8437) (w 0x16c42db88e711b2 0x18943c080430196 0x193c0bd87e70ee6 0xcde3be862d0ed6)) (q (w 0x1e04473860911b1 0x1f9c31287830ee6 0x18b43b5864f02f6 0x10062d885b70efa) (w 0x116e25084a91419 0x193c3b987810802 0x93c3678bd489bf 0x115c3af87710aa3))) (q (q (w 0x193c0bd87e70ece 0x111c3be862d0ed6 0x12a422b80368ccb 0x1b6c26f86650db3) (w 0x165c3b98781066e 0x1e0219bc21b0c9e 0x1b6632787730db2 0x1a7c499860509f9)) (q (w 0xd841b383a111b2 0x18943c187730f02 0x1dac327817b0fce 0x1b64501877d0c5a) (w 0xcdc10d877d0c4a 0x1b6c02188e68db3 0x16c426f89250b6e 0x165c3c083370db2)))) (q (q (q (w 0x193c0bd87e70ee6 0x86c3be862d0ed6 0x1b74127875e866f 0x1f9c3b3892509fa) (w 0x86c316876b02f6 0xf8c19b85ab188a 0x193c3c0877d0ee6 0x1a8430383a089bf)) (q (w 0x13f447386d98dba 0x4b454d875e8dd7 0x5ec3f3876709be 0xa9c10d862d0ed6) (w 0x137e327877d066e 0x30a40d28d270151 0x29bc46f82b7086e 0x1dbc28584091406))) (q (q (w 0x101436d8ab707b2 0x137449284d30192 0x165c00f86250eee 0x1dcc622821b0c5a) (w 0x126432787810efa 0x137c01b849f079a 0x1bac1f183370b56 0x86c19b85ab188a)) (q (w 0x1e0c3b983e30f02 0x193c0bd87e70c4a 0x7e3be862d0ed6 0x33c43e1886d0dd5) (w 0x1dcc3c082a705f2 0x1f9c3b386250f06 0x18b43b5864f02f6 0x5ee00f80db0efa))))) (q (q (q (q (w 0x1b3c4a986a11001 0x5ec3328400866f 0xdc07e86da82f7 0x5ec2548c230086) (w 0x1e043b9801f0436 0x1dfa00fc5970c9e 0x15aa00fc01f0e06 0x323c5e640439b7a)) (q (w 0xc84360417b9926 0x1d0c1908a728437 0x189445f43e381c2 0x100226fcd450803) (w 0x239c5a384018c0e 0xcac25c88b709be 0x38ac42087590332 0x165e0708cc489bf))) (q (q (w 0x137c45e8629116d 0x193e31488bc89bf 0x47226fc4df110d 0xf45f7411d833a) (w 0x2ac1e5802900d6 0x226c0198e610152 0x3cc4854665833a 0x203c22c81d910f2)) (q (w 0x1c0a280cf09b6 0x22a471288870fe6 0x22c4286856f0446 0xba470686648d83) (w 0x11d40ce88df0252 0x136c4eb84d7119a 0x11d626f80331136 0x18341d085df09f9)))) (q (q (q (w 0xde438a86970daa 0x1dfc32c865709ce 0x11d4096814302e6 0x15a42b886c10d86) (w 0x38944438dbb0ade 0x219c0438e2b1082 0x22c42868ad30fe6 0xde641488bf116e)) (q (w 0xf341e889b910f1 0x226c09684d11312 0x1fcc04384df1c4a 0x22c42868ad31152) (w 0x1b0a23ac405116e 0x15a626f889b146a 0x15a41ea89bb0e31 0x1b0c26f889b11be))) (q (q (w 0x33e434088b28ad3 0x21c1e884a9021e 0x10e43c38526821f 0x283c27f85050962) (w 0x29f431e8d1b0cd2 0x9fc1408b51169a 0x1a8473186d51696 0x1f3c21a86bd0d6a)) (q (w 0x3894443889910a6 0x22c42ae8e2b1082 0x15a22b8c7f3010e 0x1b9c2b8456988b2) (w 0x15a424b83cd086a 0x11d4087887911be 0x22fc1bc8405081a 0x137c71288871136)))))))) (q (q (q (q (q (q (w 0x22a43f98867010e 0x22dc458850d15a6 0x123a087c8b70c4a 0x1b0a1bcc3d10952) (w 0x21e407e80f91afa 0x2534312882906f2 0x43c06d8cc50cb6 0x221c26f88a90a1a)) (q (w 0x219c45b88b11c4a 0x8242f2410f8fe6 0xe9420082cf04fe 0x1f3c18e8a510742) (w 0x43c2908087116e 0x29f434b865b11ae 0x1fcc66286570daa 0x21047128867110e))) (q (q (w 0x209436142cf9c56 0x3ec07b80ff0c4a 0x137c06d82cf101e 0x34f45294401916e) (w 0x32ac2cc877f0a62 0x2fbc2bc82990e3e 0x189445f88291c02 0x195c40786970b0a)) (q (w 0x38943f98cc5059e 0x22c426f8e2b1082 0x10040878867116e 0x92c51a8a1e859f) (w 0x2bec20683130d86 0x26bc2b6852f061e 0x8c42cc877f0a62 0x15e414c871f1956)))) (q (q (q (w 0x22fc4148e0117de 0x210444d85850c4a 0x22c426f88871c56 0xc746a286ea88eb) (w 0xf2c11d89ae892f 0x116422683d30d86 0x128424c849d0fda 0x226c45f8829092e)) (q (w 0x21044588e25110e 0x203c07988791c56 0xb3c45b840108ea 0x43e45b8625021e) (w 0x4b435a8e671199 0x12a42808a5d0daa 0x221c226845510f2 0x226c35984371c4a))) (q (q (w 0x22dc0878867010e 0x137455842cf8fe6 0x100626d84d5080a 0x1dfc32b84e711e9) (w 0x1004096814302e6 0x189445f8829059e 0x43c21b8867010e 0x22dc71288870fe6)) (q (w 0x1b5472b84d2821f 0x5cc4c28657080a 0x38d2167c401025a 0x226442984e709c2) (w 0x193a23ac8b10aba 0xa5a087c8b7021e 0x24ac3db89d50036 0x13fc273860912f2))))) (q (q (q (q (w 0x1d414180b10dba 0x22dc31288bf1b3a 0x389408787370f9e 0x1fcc7158841110e) (w 0x221c54888531132 0x1784549401b821e 0x1e8a03ac20b07de 0x9f4495401b8036)) (q (w 0x34b46ea884100e6 0x23cc1b387e51cea 0x36c44d8b5f08da 0x356c00d82350016) (w 0x22c400287a31c4a 0x82e1d18840821f 0xa5e5488295116d 0x125e01580251201))) (q (q (w 0x1b0c5c680c308d9 0x6c08788b1092e 0x137e19082fa821f 0x82e13e82930415) (w 0x6a1c3c3871aed 0xcf4185420b8416 0xa9c1cd81748a5f 0x8dc236807304ea)) (q (w 0x2fba1cdc8b1012a 0x15a600d8287051a 0x33a2b8c1ef15f5 0x1a2a2efc1ed03de) (w 0xa9c407891d063a 0x9d423681d10bbe 0x31dc11b8c0106ce 0x178600d88b11c4a)))) (q (q (q (w 0x22f42f086251051 0x38ac42088b70c52 0x183671788288bc3 0xa9214bc2970035) (w 0x193e12a81c506fa 0xe1445f8d4f09fd 0x1a7c5f783871266 0xa5c45b820b051e)) (q (w 0x9541b38e250036 0x224445b420b8bc2 0x82c1af85e11136 0xe1e00d88b1046e) (w 0x66c1e7841508e9 0x1cdc4338a910862 0x7444808b6f00e6 0x197431f86b905fa))) (q (q (w 0x203c0798a7f0cb6 0xd247128387055e 0xd7c1538d5b025a 0x50c3bf82370f46) (w 0x6c458820b16be 0x13941f28474870f 0x38940cd87a90b52 0x1dfc3d1812d0692)) (q (w 0x22c41058b5f0286 0xa5e2f082970036 0x1d6445e84c3024d 0x7440108e59147e) (w 0x6c39b8bed16de 0x43c13e88b11c4a 0xabc16f82e3101e 0x219c14b87370ad2)))))) (q (q (q (w 0xa9c3d1838710f2 0x82c5af835f1ab6 0x1784458801b046e 0x1cc495401b8c1a) (w 0x8641068538821f 0xa5e0f88b6e8417 0x118a1c3c25519a5 0x6c44343e58d8a)) (q (w 0x333416f8c028037 0x20e47168bf30512 0x10560f782751cea 0x9d4666838706bd) (w 0x105441f438783de 0x394220ace75046e 0x1644152446380b2 0x9d473a856d0d32))) (q (q (w 0x2246668c1703de 0x39d43da899100ba 0x2c143808c88eb 0xbac2d887408ad3) (w 0x11d406385691806 0x7bc4c88275182e 0x256c6668e75082a 0x30bc4778dca88eb)) (q (w 0x210c26c84dd106a 0x33346068cd50ace 0x381c419822d01b6 0x3dc06180c703de) (w 0x11d411c878f0f6a 0x1cc116ce7512b6 0x8eb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1135035758756839558),(10,239478555724302879372056982676053456799775627191435274),(11,132505178472512),(12,15704932439),(13,1982578),(15,1277980),(27,1753174),(30,72845750544066088493457553),(33,9298240006267967348906),(36,131953946189999),(37,117570471193471488694116358),(41,1917106),(45,96768768655499),(47,8965964399369407094918),(49,1134986279256711183),(55,111611974123661),(58,31737992514565309171515449),(60,128655746875456),(73,842269347316768798),(74,8412557567510642303118),(79,66498631664601462463430801),(83,515041091276016251770177159303),(87,1425454),(88,8782530966338704681682979587874833),(91,282270278373146871828672757766),(92,1139535512979595432),(93,16913350752),(94,121508115734677),(103,1035928528602734689),(105,64383048328715367900954771),(110,1072111387911702669827462397966),(116,16912957536),(131,968374536809668746),(133,133605092352135),(135,43221496398194943306489878),(142,4462667441651053929332178511077516),(146,56826413324833400894414988),(151,138555110015096),(156,34457485285851971472023562),(166,1040455770481967273),(168,25942769225122153660669548427196984680334556897306),(169,100059920646177),(171,80273610948686),(183,299598114081900267279946555406),(189,75264524642111064458494120),(193,10201727009),(199,105563586494497),(200,85771571437601),(202,105563317993505),(205,3579082724898160984081),(208,7121285486749087408273),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,1121523315976298665),(221,16980574328),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,1085494518957334697),(234,9150666051479267565703),(237,10846928735012546469894),(238,1094498968694907027),(239,10847144912192706764806),(250,819750800968704134),(251,1035927981531660455),(252,9150666050926625734753),(253,1035927981128999046),(254,1035927981531652239),(256,2072654),(259,990907379225952402),(260,31738066224962816346259490),(261,127006882013353),(265,9150666051479267631279),(267,8966158069546546806931),(269,299605367821352953635194265625),(271,136355549880457),(275,10994736881380184383498),(277,4929100957977402469016370397888576),(278,581901640682521541965056049166),(281,15503171614),(286,8707921672960638042284),(287,8966171580345093513366),(288,8633913992245169733770),(292,16980033590),(293,4612122915974116999197),(295,130869429999517199419834399),(296,1094477526070567053),(297,1058470170803470504),(299,515044717463179285298995609736),(303,1121524412870746278),(304,129207784521771),(306,100617193595030),(307,6973693518111768363158),(311,1085468127255666827),(322,106115422871725),(331,8671010148973494280327),(336,8855301948225745174700),(337,15704998013),(341,73450914353572713774268550),(342,11289920815357093109778),(344,133603213631566),(348,16912957470),(353,4381461043096104420541146531512456),(354,1089971177462849682),(355,41210976806738123073608841993915646098),(356,1089973376620322962),(359,63472184558449734371762190),(360,299616551934913580619228512281),(361,12618117935304398225478),(362,4612122915974116933661),(363,931043344219167655751412547668),(364,11806208973589243486237),(366,1080982120351064202),(367,102816753819818),(368,1139526167331815457),(370,1103507265045233832),(372,7969808679346279465096),(374,121508719665298),(384,9150449853955188408377),(385,128655746875425),(390,1139544310817661106),(396,15704997955),(403,13556752467),(406,9866182799),(409,282270278373169389826809610246),(410,133606300901530),(411,849264650346164774728439889952),(417,8966081500107618345143),(422,23878683279857277890461727),(425,7564079388915934544008),(430,19647258430245742634549270),(437,8117432186925086769185),(438,1288112508703596570),(439,7084252354570109820987),(442,136352327729185),(444,103367622153040725921095702),(445,2515266397298923014271456770277404),(449,869298093518168209),(451,69823841746828046554751146),(458,7084401006900703232029),(461,329431217970594706407802059996983722237974),(462,1884256),(467,9150427318911669158008),(469,1094492918763610251),(472,8966158060200966676649),(478,138554170064950),(487,3579060206902842753046),(493,8597025012095827361942),(497,36572035410387666330664985),(498,123323051687096784127180818),(499,76171477315281166639186055),(500,1094448934606872665),(501,36574286124867380379582496),(502,16106659873),(504,6752323580377926148246),(506,117659959230487),(509,131957033410763),(512,63474287563835883835883534),(515,1486246156249423882),(520,792352958149339777467081490464),(522,8671010148974031396928),(523,623994324093823694659992903834),(524,1116992773347090489),(527,129207784546474),(534,117570471175457090184601610),(537,106114953126033),(543,55315034689386229911437448),(546,1085495068377850032),(549,1522279351851835410),(557,945830146903646297),(561,7084247865269435809856),(562,8412584594056007590023),(564,103366643605651),(565,1116998272918429726),(566,1058448728716075162),(568,1094480824873951386),(570,581901640682521541965660602432),(571,9150688575523980214422),(575,139100771729565),(580,1094480824873951402),(587,1058448728514551943),(595,123314123386405015691821122),(601,123314123386405014953541657),(602,1135012667535400991),(603,73148535446313658018480273),(605,1121521666105204940),(610,76170960581241830085353644),(611,1117020815256895700),(614,1134975280180633631),(623,11437526291493953937430),(629,8597218666330316988586),(636,1135035761842987039),(642,194621209395299),(643,16242262243),(645,15705358563),(646,16242229475),(647,76473708738656327737770163),(648,136355885326525),(650,7302553929377092452838849038843942),(651,1117024661869609017),(657,1080990919330308294),(658,127008760848519),(660,9298240006262598221958),(661,108202698242195238399959087),(663,1121496924475826326),(671,1139539910891790493),(673,1621353597059530792),(674,14508844018487257410486286),(675,1117024664621293736),(678,136353804386393),(680,217903744076362339420958097439),(681,1117024664621465800),(682,1117024664621465768),(683,869297544366366874),(684,1117020816129196200),(685,1117024664621220008),(687,134156727279763),(689,8966176092744169758924),(696,8523238035801190350995),(697,100616656593031),(699,76171477315281164759916679),(703,1058458625931436205),(704,1094503914618151059),(705,126458267099283),(706,8892371075658583056529),(707,118210990121095),(708,1135039063399170220),(709,8966176092743229816966),(710,128655411044499),(711,1121514514984124563),(713,1058448728514674737),(715,86441110935733452277014553),(724,3579064710499651502097),(737,133605830877331),(738,1139547611231568050),(739,963853889651286094),(740,12322780866295170981919),(741,128657626120331),(744,1135043461982863572),(745,1117027414004367540),(746,134706416558269),(747,1135043461982617780),(748,96718677800160054364004384),(749,133605428256915),(750,73450729886136926427529384),(751,824254950284402785),(757,1581152),(760,120960037904523),(768,1751968432419323962),(773,74962256293718160435232903),(775,2072606),(776,136355751149715),(779,76473524266718036718076043),(781,2398328957002448101393),(792,14351864145614343323654),(793,571996609764109550677930729494),(794,14315123789751604543522),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3449143),(800,3481903),(801,3514655),(802,3547439),(803,750248187656341085507639566350),(804,3449113),(805,3514649),(806,3547417),(807,8855288438526643150992),(808,188022327369750),(809,3416349),(810,115462278439051),(811,3383583),(815,1116998272918749241),(816,3547423),(817,14499591230488700059682),(819,14499591248083033849922),(821,139102651064474),(822,3186983),(823,64986551913254707258335368),(825,3186987),(827,842269899086766219),(828,10551974489564368805902),(830,126458670014677),(833,564565645203929936007949082760),(835,1062978718233125037),(836,1589801458478759958),(840,3547447),(841,549912921612689062071761653171611609776142),(842,80273610948675),(846,7822338331537795268742),(848,3547457),(849,14647165200672710262850),(850,6899906540717217112215),(851,2908499),(852,14942313105852063088706),(853,80273610948638),(854,1035908187906162790),(855,15052993570294320398402),(857,1085492868750647441),(858,3383631),(860,3481935),(861,1015838),(863,1080969475833340048),(867,1080965627676819609),(868,1085496716369961130),(870,3514711),(873,131951194357894),(876,13023964330318157512736),(879,1116972981198831736),(880,1040450275608043655),(882,3383655),(884,3481959),(891,1058466872469971101),(892,3579060201952221806617),(893,72846193135295276053045387),(895,255041945254986797511415685137),(896,95662813470735),(899,1896081971361808440),(900,623991299897116723389880000594),(903,129208119345182),(904,102266997989527),(905,9150666051479267647654),(907,1026919683100868776),(910,5608458770086332391440),(911,8892389092256384262289),(912,12885540897),(913,118211593429015),(915,138550948528144),(918,9664061455),(919,1040432681274704047),(921,259998238514953939953316651042),(928,133053793386560),(929,10551785325185745502233),(935,1040455771153162409),(945,11806208973589243494429),(963,2454431560583041301546289728946210),(964,1058448728581857422),(973,1094501167717859475),(975,1035946124077547667),(980,24181431293125797785845777),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(989,116560246309013),(990,65288746582760457151651976),(991,963869287847886934),(992,80273610948704),(993,3383607),(995,16106512399),(996,2454431560280367075240319501328418),(998,11843354684208932642848),(1000,133605831188693),(1002,133605831123122),(1004,1135006073687965820),(1006,15705006261),(1009,2398324455051618361358),(1011,9150404801458388541468),(1012,16912375838),(1013,1135009371148263485),(1014,1040450275608019079),(1015,1058449279075721355),(1016,74962256293718157952106630),(1018,1089975025887764626),(1019,16912449600),(1029,475405548486222123813044486174),(1037,1117010367815032890),(1040,1135009372759752872),(1042,138554707198091),(1044,16913416378),(1068,1121529912307687559),(1079,6973711533059362496566),(1080,871585959133831136440144814112),(1081,569517102317698549896393785358),(1082,103366957998188231465033759),(1087,11806208974138932191257),(1089,255041945254986797511415685134),(1095,1035926881885814886),(1096,8892357563211104788655),(1105,16309330098),(1112,1982698),(1113,12618036865563303231567),(1114,36572404390318332344270870),(1121,125359158403281),(1122,133605830647955),(1123,2629919),(1124,9297924710858509262909),(1125,299601136580997818180438376462),(1126,1089988771125084306),(1127,136355549216857),(1128,2941215),(1129,1292568830941724704),(1130,1094484123408851079),(1131,3449209),(1132,36574286084320138514333728),(1133,1117012018828288152),(1134,1094503917638443206),(1135,1026940026482163865),(1136,3383599),(1137,3088671),(1138,132504037064768),(1139,36574286124867380446691360),(1141,12986944725439260139551),(1142,2892063),(1144,3088695),(1145,8929066404872709161106),(1147,1085463728873414795),(1148,120960708993171),(1149,1026940026280878283),(1152,1058448728514674830),(1153,11142297321521979711530),(1154,1094477526137757846),(1155,73449143452635238231269527),(1156,1094478076094898346),(1157,14206428078128464511811598),(1158,1080969474154668091),(1159,8966158051953823932563),(1160,120960373588107),(1161,972895730502393991),(1162,1094477526070321287),(1163,7121285486749087408281),(1164,1044962120431952007),(1165,1094477525801844870),(1166,11437526296992653131814),(1167,132504037572672),(1168,118761685704851),(1169,118211527385238),(1170,14094123101),(1171,14508844018487257410519054),(1172,1044962122311065775),(1173,19647258394216945615552526),(1174,73450766964290252902662348),(1175,131956831084615),(1177,3514721),(1178,12618608874393092939858),(1179,129208052834443),(1180,1292586425543950368),(1181,1116958680366063631),(1182,86322065752122),(1183,1134987379708313724),(1184,72538648572195291275821096),(1185,133605160050886),(1186,11843201539279130247199),(1187,19647073926779507122053142),(1188,2810167),(1189,195611453197918226425913270294),(1190,3449175),(1191,2810143),(1192,26599578080260235488083990),(1193,3383639),(1194,2547999),(1195,1292563332980850710),(1196,8412557571358597644445),(1197,1040432131183337622),(1198,139103523545288),(1199,1117010367546597430),(1200,2892119),(1201,133053390700598),(1202,14315123807345938333762),(1203,1139516821147631770),(1204,16912957518),(1205,29319845722916825407553568),(1207,824241204979908742),(1209,1062978718233223343),(1210,76169411027718040785748122),(1211,1094504467595583658),(1213,29319845686895725909688352),(1214,1982650),(1215,1094503917571162290),(1216,1135044010932404326),(1217,23879015370789649801011222),(1218,24181431311140196295327758),(1219,1085494517078286505),(1220,23879015370781403396653070),(1221,26599578080260235488075790),(1222,8296213655892576140887563882962958),(1223,1044962120432017583),(1224,1040432130981970062),(1225,129758144340138),(1226,12282200097),(1227,138550948839478),(1228,19647110820264355939139598),(1229,1116998272919207993),(1230,7563885732483294199948),(1231,8412584596254762442891),(1232,138551350526011),(1233,23878056036510077672480790),(1234,138550948593688),(1235,569510453225519528251844984854),(1236,11437508310082001494038),(1237,72846304000435343800713352),(1238,129206173802669),(1239,132506923409578),(1240,76473561164703736450670763),(1241,10335445067),(1242,6494024117452704669832),(1243,1116998273120780461),(1245,1026938926702100680),(1246,65289669010057027776749704),(1247,1544801199621603384),(1248,1094503917570711699),(1249,102816753819802),(1250,16624574905800796888285198),(1251,123617277192009961460531234),(1252,16912957541),(1253,864726314907738127),(1254,13872496542762679066649),(1255,3732409073848838952774638649884808),(1256,455612715245090992391564951686),(1257,9150639008432972570679),(1258,19647258394225192691040270),(1259,1135019269840666778),(1260,1094503916496986251),(1261,1116976274834137143),(1262,7121285486748886106257),(1263,972895731106103367),(1264,13872496542762075086873),(1265,13208332681418425950255),(1266,129207784136843),(1267,129207784300683),(1268,1139543212648317098),(1269,2039994),(1270,1139536064144818376),(1271,118211057508499),(1272,1040432130444902538),(1273,19647258430258388293386262),(1274,106114751782942),(1275,120960373448851),(1276,16913309882),(1277,255044967790932804961032200217),(1278,1094503916833013975),(1279,1080969473349263407),(1280,1080959577744744497),(1281,138550948626460),(1282,133605092835482),(1283,3449191),(1284,118211594215559),(1287,8276094665860160089353458796740640),(1288,15906463915),(1289,128657626120396),(1290,972895730636382358),(1291,1116998273120706712),(1292,1094492921246458006),(1293,1058452027854921882),(1294,1693488158186733624),(1296,131953945960582),(1297,8486326530506415587462),(1298,58337054090517623562469515),(1299,1094477526070509718),(1300,1094477526070542490),(1301,869297544030929050),(1302,255044967754003262176997064721),(1303,119311374540934),(1304,133605160050838),(1305,139103993176218),(1306,8412683683694915035271),(1307,1040449725516931207),(1308,133605831123098),(1309,12986944727638752886809),(1310,118211594494102),(1312,8929278091646307811466),(1313,131955825467578),(1314,1292581477406097430),(1315,1085494518957351078),(1316,1134975278972657679),(1317,14094540954),(1318,1085494518957334663),(1320,16926990841650492131688462),(1321,11806479192865420607517),(1323,9298001271501882441852),(1325,134702725243050),(1326,29319698112917294823981070),(1327,9150449837458353037343),(1328,10551803340134145040406),(1329,9298240006267967611082),(1330,139103993348301),(1331,1099011914909311159),(1332,15906521293),(1333,1135033562417520711),(1334,1589814654229102662),(1335,29319698112943136233275424),(1336,102815746965565),(1338,1135043461982617789),(1339,61056435924611024069853206),(1341,1085494518957400233),(1342,12987052816778052313120),(1343,10551929453568162258970),(1344,1094477526137757862),(1345,7121262966551994310710),(1347,55616491349509745386070151),(1348,1080963976328126521),(1349,792729753094414482),(1350,129204025581643),(1351,100059182276625),(1354,116010826260627),(1355,1094503917571096746),(1356,118761685926023),(1357,26296202859679909463449626),(1358,8966176093294126874824),(1359,1044962122311319752),(1360,864774695634083871),(1361,125359158263965),(1362,129207381934285),(1363,9298276039463033012434),(1364,8560329705972183711912),(1365,14764630091),(1366,1040450275608289415),(1367,623996742166823858302160109778),(1369,3579082724901046706193),(1371,118211594018951),(1372,113652309244507546731610184),(1373,1094477526070411414),(1374,8966203116541158547657),(1375,73450656103665879947215002),(1376,1139544311555875029),(1377,1044962121573015718),(1378,1139544311555596466),(1379,7261830577983853547571568783458310),(1380,127008761258150),(1381,73450914551760238665187532),(1383,869296444452053046),(1384,307039356319737415769300418588),(1385,132506923581645),(1386,138555109081147),(1387,139101778436253),(1388,11806479192865622130720),(1390,29319845722916825407619104),(1391,1139516821147566234),(1393,129207381745803),(1394,118761685377159),(1395,9335110958272690339979),(1396,139103993028747),(1398,1058466872805515403),(1401,1139532214310420634),(1404,8929070911221921120426),(1406,65288746528717261354746001),(1407,8966176069101918019757),(1408,108202661326189092844003375),(1409,12886081569),(1410,515041091276016255618669183112),(1411,326705636066649784126513519384186292019249),(1412,1099011915513651410),(1414,1026935627563204762),(1415,1094478076094898330),(1417,53199119357155448965939336),(1418,13097638680886774136866),(1419,623992811276126011666770133146),(1420,819738705199775883),(1421,8670987639222433071242),(1422,138550947733519),(1423,1026931779137937562),(1424,10551929453568162258958),(1425,1026942225639629000),(1426,1094503914618151051),(1428,133604220297363),(1431,136354006221005),(1432,851282596369686674),(1433,1094477525197996179),(1434,12987052816778589241376),(1435,133605428011155),(1436,1117024664621359281),(1437,116009685147786),(1440,130307833176253),(1442,100059182391311),(1443,4464548965583463874585),(1444,123615100291544634567647238),(1445,11806479223652350337056),(1446,117269494144196338226946082),(1447,8670992143371077992590),(1448,122105197422654854925770786),(1449,102816485294234),(1451,106115422830749),(1452,133605831155925),(1453,1040428282691068039),(1455,1058449279075868826),(1459,100059182276633),(1460,1094478076094660755),(1462,7121294492848293650486),(1463,8670811983992216232071),(1464,73450582312183234219262006),(1465,1121529913046163637),(1466,1040428282691272873),(1467,103366643761299),(1468,968374537145409671),(1469,68915671629080378624622727),(1470,11843201538727830872090),(1471,8929066404873044705419),(1472,1139536064144801946),(1475,9298023808193931870364),(1476,9298023808193931911324),(1477,6899906535768877908119),(1478,98416425255046),(1479,8966135548799832473746),(1480,1035946125889290374),(1482,133605831139506),(1483,133605831139509),(1484,37887237359087562859652910133361606792),(1485,8966135551548611543186),(1487,8523422700980447428758),(1488,1040432681274695830),(1490,788210208669253766),(1491,8523413684433464967302),(1492,73147133372170714242826386),(1493,1135039063399309484),(1494,1040450824424702118),(1495,8523422700980582056135),(1496,128107534688406),(1497,129206375112877),(1498,968385533603700886),(1499,76171182131347188388020378),(1500,127008760782983),(1501,1040450275608436886),(1502,118210788769881),(1505,128655746220065),(1507,1035927976296177703),(1508,12322861933837510909966),(1509,9335147001364501561498),(1511,1134992876326101023),(1512,12322888959833724805134),(1513,8966176083945324929159),(1514,12617969311018801094687),(1515,9298276039463032750258),(1516,131951059804241),(1518,131953878859803),(1519,12987070831177165439005),(1520,1085496717980573866),(1521,26296202859679909463449614),(1522,134156727894231),(1523,12323506031598225670158),(1524,102265051635847),(1525,105557411618831),(1528,8412584591307564245127),(1529,1085494515534741673),(1530,1134986279256858705),(1533,85221816000646),(1534,846779546095444138),(1536,842269899086971035),(1537,864790096045736000),(1539,824256600088977543),(1540,9298276039463032791218),(1542,1040455773099180166),(1543,1094503917571063974),(1545,1094503917638443174),(1547,101716571013289),(1548,9335142475223409205418),(1549,6862977020473640075402),(1550,1139539913509134509),(1551,842269349196808334),(1555,128656954572938),(1558,435806883542358030672054009992),(1559,12886147105),(1560,1581086),(1561,1058470170803527855),(1564,7969961829223346929810),(1565,1040455770549117063),(1566,792729753027223687),(1568,788223404620783751),(1569,96768768532615),(1571,1085496717980590253),(1572,129207381500043),(1573,1135033558256771143),(1574,1135006073687965811),(1575,65289410557456870878118033),(1576,65289410719586457463455889),(1577,139100771664029),(1578,16980066362),(1579,1121523314097250473),(1580,120960373448861),(1583,13909241392326823297038),(1584,9298226471827102130332),(1585,126449676247070),(1587,9150666051479267508390),(1589,1058442131310518414),(1590,8633859946850014077069),(1591,8412526041763293757582),(1592,1116991675178483832),(1593,1053967120931905690),(1595,1058449279075877039),(1596,1058442681200779430),(1597,68915893012529460567990440),(1599,968376736571383955),(1600,869297544030822539),(1602,76171477315281164759933111),(1603,136901748514995),(1604,106115422896285),(1605,1026940026146660506),(1606,102264782872600),(1607,124806650757288),(1608,8412557571359201657000),(1609,1026919682631073959),(1610,819684821075894287),(1612,19647258394216945615585294),(1613,133605160050823),(1614,123615100178952994481725446),(1618,129206710657163),(1619,68915671624569631903293594),(1620,1085463728873414798),(1621,1085496717980688557),(1622,842273747041968275),(1623,109413756493959),(1624,1094477526137757831),(1625,68915671629080378624761991),(1626,983070),(1628,85222285762590),(1630,8412710711340798935190),(1631,9150553451042148909206),(1632,102815746203699),(1634,10551893420373096783894),(1635,120956614992011),(1637,571996609764109550677863374870),(1638,1040432681274720431),(1639,2398346975798534291481),(1640,1040437628540108969),(1641,8375664084311025746090),(1643,1139513522210095258),(1644,133605092581515),(1646,846779546028318867),(1647,1026919682631098536),(1648,71031291808897980798419078),(1650,851283145722814619),(1651,792729753094529159),(1652,1035927975088218151),(1654,623991300930350578592775528480),(1655,98967590600800),(1656,12886179873),(1657,9150620988537844391975),(1658,1094500068206264470),(1659,133605092892873),(1660,100949106358957323512569887),(1661,11437373169657520111647),(1662,10588822941716789379103),(1663,74962367019223544285446278),(1664,1085463728604979342),(1665,968367938397724810),(1667,1085468127255675049),(1668,9298240006267967332527),(1669,1134992876326101017),(1670,1139544311555645621),(1671,9150454359204419666040),(1672,9298253512116429856951),(1673,1099011913835569335),(1674,118761685672083),(1675,792729753027199111),(1676,6442835983),(1677,122408351372412926619615298),(1678,86441406191725022686732313),(1679,16926990787607296603275286),(1680,133605830910099),(1682,1040455772226789511),(1683,8892357563211104788625),(1684,15369650290),(1685,138555110080632),(1686,1058448728514699406),(1688,134702188167317),(1689,1135039057962213437),(1691,123314123386407213708361757),(1693,138552827338838),(1694,100616455241785),(1695,37887480728195765903539943364824760456),(1697,240186664156269352916145717279),(1698,37783396393906147640672288),(1699,846779545893945483),(1700,96723363809133160428929056),(1702,102814740168782),(1705,1581242),(1706,16913399994),(1710,62870046285209169762017416),(1711,188030850195478),(1712,55616823422429918951276689),(1713,66800826302568819349110920),(1716,16913400042),(1717,113643491624268673533354039),(1719,851283145185796126),(1720,1116998272918601785),(1722,131953476337832),(1724,41210449345230768672792641907717226632),(1725,93698687838172068329078806),(1727,1022419930287661190),(1728,105565599457344),(1730,1026919682966642856),(1732,1040455773166362759),(1733,136355146842232),(1735,16913350842),(1736,138548935098401),(1737,128655344189494),(1738,16913350686),(1739,102258474082319),(1740,1134975281120272399),(1741,842269349062525062),(1743,10470162465),(1744,56825306493165181198278796),(1745,1080969473886527521),(1746,1589788262728417302),(1747,83569393803297),(1749,76171292834334577591214234),(1750,9150422813660022513722),(1751,1135043455740772441),(1752,96722736381154319414001696),(1753,1135039057962475613),(1754,16912375904),(1756,106394622792095407274688544),(1757,1058470170803527819),(1759,106109381910553),(1761,16108044474),(1762,255042247670909137507758366745),(1764,10551893430268634284049),(1765,12987052816778924843040),(1766,12953255960),(1767,6936696433976766767243),(1769,1080990366620311591),(1771,842273747645841542),(1772,131951864848417),(1773,1135024762164027481),(1774,16913399923),(1775,138555109081203),(1777,133605428486346),(1778,968388832541196432),(1779,9150548929847785488473),(1780,16241868896),(1781,16107651187),(1783,136355549724761),(1784,136351925076083),(1789,463043377573595008880301309966),(1790,102816284008587),(1791,9335147005211651268781),(1792,842273747780182166),(1793,131944549703695),(1794,8670811988390866796691),(1795,64986515114354248252702858),(1797,26297162157928485549760526),(1799,139102315061402),(1800,1035933474257379361),(1801,7084207325725359611937),(1802,5111682251538762150512594428239919),(1803,64684246315537051739750414),(1804,8486322025807343861928),(1805,10551893412126692392977),(1809,10551803340134145040398),(1811,117657945956491),(1812,1855536378696826912),(1814,596756014607177867081553363110),(1819,10588822942266880737311),(1822,138554706690072),(1823,864788446979432512),(1825,6899911046515867697290),(1826,16980115520),(1829,1040455772025577647),(1830,824258249557745814),(1831,8929070911222122463402),(1833,42041460300844690331590099581383467022),(1836,2398324453952576544793),(1837,12618117929806504124441),(1839,10551893420373029634070),(1841,71946493708433412669367604883407241247),(1842,869297543829495962),(1845,1089987120515678387),(1846,9335137998015013806255),(1847,68915745429563624255717533),(1849,596756014607177867081553330315),(1850,1581239),(1851,96723363809152957745070112),(1852,16107307089),(1853,1062978719843836079),(1856,68915671633577930871070874),(1857,12618009843414642122777),(1858,806238351946498182),(1859,1121499123901980838),(1861,824256599686324359),(1862,75264044954698759489904775),(1863,1121499123834757255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c403b8e3f0e51 0x1e3c23a8279045a 0x1d02116ce7503de 0x256c116802d181e) (w 0x8b620a81ef1cea 0x39d43ef84150e81 0x30ec10e822a882b 0x7bc73a872f04ea)) (q (w 0x300c12c89768457 0xacc11582191b0a 0x39d441c8c130a12 0x1f7c20a822d03de) (w 0x8b6458822b9cea 0x3419783351c4d 0x20e4046805b0512 0x105673a802508c6))) (q (q (w 0x87420a8a2700f1 0x1f7c0f7822d0456 0x281471344159cea 0x34159832f12b6) (w 0x16c02e80590512 0x263c014808d04de 0x7bc1168839082a 0x2242137ce750fbe)) (q (w 0x1056666872f0566 0x8b43ef883904de 0x9be73a883f1cea 0x1e3a231ce75107d) (w 0x140436e866102ea 0x39d421e84b9032e 0x210c3948831106a 0x105419787490c52)))) (q (q (q (w 0xacc4ad80db1072 0x934231828f1806 0x7bc13782791322 0x65e73a87df045a) (w 0x1ca473a89cb0f1d 0x14a0cbce75032e 0xa1c1468c030566 0x8b473a822b0fbe)) (q (w 0xafc029424d832e 0x93402d8b5b0f6a 0x7bc115822d032e 0x1ed202dce750fbe) (w 0x65e73a81030202 0x8ae2848ad31595 0x13ea116cc0f0035 0x369c3a8424d94da))) (q (q (w 0x118e5ca801a84df 0x1d2223ac56313f9 0x1c92137c26f1b9a 0x24ec39c44d9992a) (w 0x88c31f8d7a89f7 0x7640ba890b0cb6 0x33ec102826a8ad3 0x190432d863f03a6)) (q (w 0x172442342058cba 0xb9628f82e48bc3 0x16942dac5b50035 0x6a2d2c4470a06) (w 0x39cc45c45c58b8a 0x21ea306c1ef113e 0x22e2332c0f3140a 0x2d4c1b282751122))))) (q (q (q (q (w 0x255c70d4669913e 0x624332c6650d03 0x1e941b282a710d2 0x9dc02e81d11022) (w 0x7ec10686770e72 0x1a2e3348a29000a 0xe043c0817d0cc9 0x17439c868b1086)) (q (w 0x7ec10682770cee 0x21a43d2866903a2 0xa9c514881106c6 0x9d20bec00506ca) (w 0xe2c09741fb84fa 0x78c0138c710f12 0x19a667a887a8ccb 0x1cc012892b01e6))) (q (q (w 0x227c332827303f6 0xd9c514881116a6 0x36c33441fb86c6 0x195c27d81751642) (w 0xe8c63886971882 0x227c0fd827d04aa 0xd8c40887a506ce 0x31c20fdca2916a6)) (q (w 0x6241c487391882 0x2d4c42181fb14be 0x343a0fdc7a506c6 0x227c0fd8bf119ce) (w 0x5f448d836316a6 0x38b445c417d86ca 0x5f444f87f503da 0x1b7a0fdc363000e)))) (q (q (q (w 0x309a139c1fb16ee 0xa341cd4665819a 0x1e94046887b01e6 0x222447c81931a5a) (w 0x187c3c08c711086 0x15ac6298c1915be 0x143444f88b11a56 0xaec40882b502fa)) (q (w 0x64e13981fb0dbe 0x14340c989e71161 0x31c20bec36502fa 0x8dc5a98d2d183e) (w 0x21ec67e8b208327 0x39ac3d28b9f14be 0x9c0f78b8d1022 0x17413a897703a2))) (q (q (w 0x26b412a825d0712 0x5f444f8c711a1e 0xd941538b5306c6 0x7ee0c98073046e) (w 0xcb424b8ba10fe9 0x64c1b18365011a 0x79410c8c13182e 0x7ec0be8b75051a)) (q (w 0x18345bf4193846e 0x79410c8c130326 0x5f41b281fb16ea 0x18946954193846e) (w 0x31dc44f8891056e 0x7ee45c819306ae 0x62642181891931 0x2a2c13e864f17e2)))))) (q (q (q (q (q (w 0x1cc3d2808d065a 0x64c02c812d113e 0x8dc0fd835f06ce 0x22c1d342738e72) (w 0x9ce0c9805904e6 0x64c11b82951801 0xa4c0c4435784e6 0x1ce41968a8b04fa)) (q (w 0x4b4039827306ae 0x8dc0fd835f06ce 0x22c20c4c1930f4a 0x5140058c2708ba) (w 0x6240dd812e83f7 0x9ce599801a8313 0x29d21abc79b0035 0x874095439b8c26))) (q (q (w 0x1d7210ec21f0ab6 0x218a1d3c7550bee 0x22922b5c86b0bee 0xf44625860d8bee) (w 0x6a44e246138ad6 0x2c220d6c1ab035a 0x31e22e7caaf0b9e 0x24e470d461f8512)) (q (w 0x25dc00d464f887a 0x115e22b801a8cd3 0x6a159c2b30035 0x173400d42b7856e) (w 0x16be2d7801a8b9b 0x6a2d6c5ad0035 0x16cc00d45b18b62 0x1426284801a8b67)))) (q (q (q (w 0x174a2e8c59b0ba1 0x246c00d45d38b36 0x141e2cd85068cef 0x6a2d3c5a70035) (w 0x166c16245ab8b56 0x113e227801a858b 0x117a229c4530035 0x117400d445f8b36)) (q (w 0xb262cd82c888bb 0x6a15ec2bd0035 0xafc00d42c18582 0x1a2e502801a857f) (w 0x6a286c59b0a19 0x2a9c00d46999472 0x1b0e513801a8d83 0x6a362caaf0035))) (q (q (w 0x2af400d46db9582 0x1bae46e801a8dcf 0x6a381c7d10035 0x250c00d47158faa) (w 0x17762ee801a8e33 0x6a38dcb290035 0x2cdc00d472996b2 0x1ce65cd801a8e6f)) (q (w 0x6a3a0cb970035 0x2f2c00d475596e6 0x1d862cd8ba88eb3 0x6a3b2c59b16fd) (w 0x166c2ea476b96e2 0x1dbe5b4801a8bab 0x6a3b8cc090035 0x2f5c00d4777990a))))) (q (q (q (q (w 0x1dee54e801a8ef3 0x6a3bfcc9b0035 0x32c400d478197ca 0x1e8e533801a8f37) (w 0x6a3dbc9090035 0x2b1400d47c59502 0x1f46689801a8f9f 0x6a3eacb8f0035)) (q (w 0x241400d47df99b2 0x1fce5e9801a8fcb 0x6a3facaff0035 0xcd400d48019462) (w 0x203e67b801a866b 0x6a41cccf50035 0x344400d48419a1a 0x16062c0801a90a7))) (q (q (w 0x6a431cd210035 0x2a5c00d455f8abe 0x176e2ed801a90cf 0x11da436c59b15f1) (w 0x2c2400d44778b36 0x20a62cd882890f3 0x209243dcdab0035 0x166c6f448258b36)) (q (w 0x170e2e1801a910f 0x6a186c30d0035 0x166c163489999fe 0x15de2bb801a858f) (w 0x6a1d5c3ab0035 0x378c00d489b918a 0x22a655f801a914b 0x6a45bcdff0035)))) (q (q (q (w 0x28a400d48bd925a 0x23162cd8a40917f 0x12da46ec59b1c9d 0x241c00d44b78b36) (w 0x23be609801a91d3 0x6a47acb0f0035 0x2aec00d42b18562 0x17e02f801a91fb)) (q (w 0x6a479c59b11e5 0x166c458423f847e 0x216642c801a9163 0x6a47fc59b1c79) (w 0x228c00d4905922a 0x235646a801a9147 0x2332483c59b1831 0xec400d48cd8b36))) (q (q (w 0x24264fe801a8763 0x25f248ac59b12c5 0xfa400d491b8b36 0x24b64ec801a87d3) (w 0x6a0eec1dd0035 0xd0c00d425184a2 0x185e30b801a8687 0x6a238c4710035)) (q (w 0x270400d44898912 0x85e10b801a9263 0x6a2b1c5630035 0x2c9400d42ab8556) (w 0x24ee50c801a9273 0x39aa487c90f0035 0xf9c00d459b8b36 0x1846308801a87cf))))))) (q (q (q (q (q (q (w 0x6a085c10b0035 0x162c00d4415882a 0x250e4bf801a8b17 0x6a115c22b0035) (w 0x173c00d447588ea 0x173e48688268037 0xd8a486c19d1339 0x309a4adc76f1b36)) (q (w 0xa1c006496388ae 0x255c0bb496d851a 0x25c6124881282ef 0x189440949778bea) (w 0x25f62bd899292f3 0x110a4bfc6291019 0x2294407841b0c4a 0x264e5b387449323))) (q (q (w 0x1d9c3c581811005 0x270654787249373 0x54c3fd829f1019 0x272e0a987fa853f) (w 0x27f606a89d99506 0xa7e0bc829f0151 0x5e40ae83b31395 0x5646454a059372)) (q (w 0x54c23987fb0766 0x281409583f90796 0x26e42138179100e 0xe3c541409d813a) (w 0x230c04f89cb02b3 0x26e40bc88070256 0xa7c04e80a113fa 0x229204fc9b902f2)))) (q (q (q (w 0x4a41fd84c712ee 0x2db401380250442 0x54c3fd83b31372 0x331c3d6429f82f2) (w 0x18ac0af8155053e 0x1acc0a987fb0766 0x27c04c80d701a2 0x26640381791372)) (q (w 0x16406180250f59 0x2645cc8121053f 0x26e40bc8807013a 0x5646d04099813e) (w 0x2764dc81790156 0x2441d9816109a9 0x30c0a987fb013a 0x2644dc87ad018e))) (q (q (w 0x27c0bc8121004a 0x4244bb868a8123 0x244005805d00b2 0x27c0bc8121004a) (w 0x5e450280aa8123 0x3544ec80910132 0x5aa048c9b90122 0xd045418b6d1a7e)) (q (w 0x26e40bc8807067e 0x2b3c035811f0232 0x26604889b91396 0x26e40358acf1395) (w 0xa7c0b1409d8122 0xd045418b6d0142 0x44c4dc8179067e 0x246048809d1396))))) (q (q (q (q (w 0x2a0c05586b31019 0x27417481530ff6 0x24409180d7100e 0x2464dc809902f2) (w 0xd1204ccb6d1395 0x2644dc409d85ce 0x26e204cc0910072 0x24401d88071546)) (q (w 0x46c54183b2813f 0x2864dc817901aa 0x1ac04d8acf0765 0x1fec050809f02d6) (w 0x5e4048809902a6 0x2464c989c11372 0x2663fd899b0029 0x2443fd899b15b1))) (q (q (w 0x27e2848d088137 0x2860e182291c31 0x44e14c806b0155 0x46623280330255) (w 0x54e19f83410019 0x5660028baf174d 0x5d214fc3f31759 0x3042da42e7948a)) (q (w 0x12141788d3101b2 0x366313899a8183 0x118c44d80c51071 0x36447342f18e72) (w 0x12ec40886c11006 0x16dc04884a111be 0x142c34c88070f02 0x115c26a84dd1496)))) (q (q (q (w 0x1c9469380a481b3 0xfee403843d101a 0x15c401809112f6 0xf341fb87ff00ba) (w 0x3643bf87190f5a 0xf2c26e8405101e 0x1a6426a868b1496 0x118c160874108ae)) (q (w 0x366403850b05e2 0x9244098da517bd 0x13543b3812d0f16 0x127c06d809118b2) (w 0x1c6440184a108ae 0x362239c80705e2 0x1dfc45e87ad194a 0xb0422b8a4b0976))) (q (q (w 0x36640382f108c6 0x28c0528a830349 0x1cc24f802309b2 0x2440b8817301b6) (w 0x13f436a86570f16 0x10ac3bf88590942 0x51c27b876b0846 0x1b0406c812d0286)) (q (w 0xbc43a084570122 0x10ae38184dd100e 0x1b7465e866106d9 0x200c21584fd09de) (w 0x1dac3c5877f0942 0xbc422b8091028e 0x1b02215c4dd100e 0x115c38180d90492)))))) (q (q (q (q (q (w 0x364096842a81b3 0x10841fd8a6e81b3 0x23ec1e587ff1006 0xf5401184a10e52) (w 0xf343b5810b0efe 0x13542398405028e 0x1d0417880d9114a 0x115c403809108c6)) (q (w 0x3f44bf84c881b3 0x102428583d9093e 0x229406c83bf078a 0x284a1fdc4570efe) (w 0x2f7c409442b8a12 0x195c40686d50c4a 0x125c3ff87db198a 0x24406d842b0a16))) (q (q (w 0x31643b384a101b2 0xfec40184570f16 0x2d144c4442b8efe 0x1ffc50989010fb6) (w 0xfec215849f079a 0x229420280910f16 0x282408584d5025a 0x18944cb43fb88ae)) (q (w 0xfee1fd842b901a 0x1cc5a282410fb5 0x10243ff823f1312 0xf341f9847d0796) (w 0x1e2c24f88010b62 0x1eb42ed80c30192 0x1014096806107f6 0x201c04888a509aa)))) (q (q (q (w 0x13bc4cb424188ae 0x1e2c0b880db197a 0x1b743308457025a 0x244403880309fa) (w 0xfce12084dd0942 0x13cc316809b1025 0x1e2c0488a610ece 0x292c06d84bb11be)) (q (w 0x115c3fc83f31072 0x13f436e86610d42 0x128404888071006 0x26e406824109ba) (w 0x5d4023862d0131 0x237c06d874502e2 0x133c20e88390976 0x1a843fe87ab100a))) (q (q (w 0x13f436e864d0cc2 0x128404888071006 0x20343c5824109ba 0x2d1468087da8133) (w 0x5cc0858a090e4a 0x195409681b70336 0x1e2c04c868b0e36 0x115c3ff880d0136)) (q (w 0x13f436e866101b2 0x137425080911006 0x329421540998482 0x20043bf80c30f5a) (w 0x12ca04dc4570132 0x10e4041807d0c76 0x1b54217843509fa 0xfce32e86570d72))))) (q (q (q (q (w 0x29843b384f3132d 0x33143ed82ab0ff2 0x1ff43d5880507e6 0xf3412084dd0122) (w 0x101438c87ff01b6 0x1e2c07c8745015a 0x1a2c20680d9036e 0x2643bf88010136)) (q (w 0x25741de409b9006 0x1c6406c850b07a6 0x26c12088070132 0x26e3798ab88133) (w 0x59c17180bf0589 0x171c42d40bf86c2 0x90638e873081b3 0xeca1f9c31d0741))) (q (q (w 0x21121fdce7511ba 0xfca1b7c7eb06de 0x279c554441d8f9a 0x27e42fb87a31126) (w 0x33434e86250fb2 0xf0c0e688a31a52 0xf1c0e5851f038e 0x14dc29a802f0792)) (q (w 0x31321e1c5190a36 0x7341e183c78c4a 0xf1a1e1c1cb038e 0xf1e0e581c7039a) (w 0x122a1e4c625112d 0x227c6f3891d1292 0x217c31481d907a2 0x1e0473d87bf015e)))) (q (q (q (w 0x17dc3d18893100e 0x111c1e487d913f2 0xf1c4518d29054e 0x146444b83c3111e) (w 0x71c601851d0a3e 0x225a0e3c1cb039a 0x1f020e3c1c70c5a 0x26fc24641cb9c26)) (q (w 0xf0e6ed88c0839b 0xdbe1b787eb1029 0x3542eb82c30b61 0x5a40b184830222) (w 0x1a40cf899c8223 0x5040e388df00d3 0x140828109022a 0x2a8c48841159cea))) (q (q (w 0x1a401f83cb089a 0x39d400281050212 0x71c4cf403f838e 0x13cc2e882f280d3) (w 0x39d43b087190592 0xfdc037862b0d16 0x59c0b180410782 0x1540068065033e)) (q (w 0xfc034816300ce 0x4140cf8109022e 0x71c08a8e75000a 0x4ac5128152807f) (w 0x14082819f007e 0xfe0e381151cea 0x383c02b862b0221 0x115c34587df1cca)))))))) (q (q (q (q (q (q (q (w 0x246a02ac19f1cea 0x35402a82c51912 0xfc08a81091cea 0x15673a8005020a) (w 0xe045988c4900a5 0xfc02a815f1cea 0x16e41e1403f8282 0x30e202ac5e50bd2)) (q (w 0x22c202bc1c70976 0x71c1e5406795a6 0x1be0e388fa80d3 0x2572088c1c711bd) (w 0x71c51a4115838e 0x57e0e389ba822f 0x3a164c1c70d89 0x71c006400f838e))) (q (q (w 0x260e38008801b 0x230a179c1c70975 0x71c55143c7838e 0xf2e0e38b0c8793) (w 0x1d621fbc1c70e2d 0x71c4f6442f838e 0x120e0e38b8088e7 0x2fc2242c1c7173d)) (q (w 0x71c59144bb838e 0x13260e38c90898f 0x32ca267c1c7194d 0x71c63d4519838e) (w 0x14760e38cbc8a37 0x20e228fc1c716f5 0x71c66f4535838e 0x171e0e38b1e8b73)))) (q (q (q (w 0x22a22e8c1c70df5 0x71c693469d838e 0x1bce0e388bc8d8b 0x34fa359c1c70d65) (w 0x71c72946fb838e 0x1c660e38c6e8e2f 0x39ba38dc1c712b1 0x71c6c2471d838e)) (q (w 0x1d660e38c928e73 0x3a023b0c1c71c59 0x71c232476b838e 0x1efe0e38e8c88cb) (w 0x158a3e6c1c71121 0x71c0bd4563838e 0x2560e3809482f7 0x6a23ac1c708e9))) (q (q (w 0x71c20a401b838e 0x8ae0e3822a882b 0x1a0a3edc1c712d9 0x71c08c4683838e) (w 0x54e0e381528233 0xbc20acc1c702b1 0x39c26f41c7838e 0xcc428c8e8685e3)) (q (w 0x189442b44df8392 0x2152403c5f70fd7 0x14442d848398c52 0xf2409e81668a23) (w 0x311c0e782e490bf 0x115c28488791286 0x213c31288570bea 0x18b441741cf900e))))) (q (q (q (q (w 0x176441c42e5831a 0x18943168857105e 0x1cac14a8789102e 0x1b3c03980770d42) (w 0x212407986511c16 0xed442582e5039e 0x211c403884f0772 0x73e35c85e080ef)) (q (w 0x1e04034848108e9 0xb9628486e715a6 0x213c17285f50fd5 0x73c3654475900e) (w 0x11d442480f31abe 0xedc1da80770fc2 0x17e440b40778f22 0x3e434a8ca5039f))) (q (q (w 0x1d2c22b88010efe 0x18a442a84a10972 0x11d631288571096 0x934362843d0e55) (w 0x211c1b28b530b32 0x203c36085670ac2 0xf2427683350d16 0xed462c814309ba)) (q (w 0x1db40e78457076e 0x18a423a88570496 0x1894425862d105e 0xf143818910839f) (w 0x71c36083e70cee 0x73c285845708c6 0x1f82126c6250c52 0x76440b839f0b26)))) (q (q (q (w 0x14b42fc860703a2 0x17dc42783bb076a 0x1a8437487050bce 0x122c36786cb12a6) (w 0x17d412688490952 0x21544258857063a 0x18b43148625105e 0x213417a83b9076a)) (q (w 0x17e442b407780ee 0x1cc4808625102e 0x1ba421a852d03a2 0xedc1da86cb0d72) (w 0x14f450e424d8776 0x1de03b8850873f 0xb4e1dc83b505a5 0x30740a6875918cd))) (q (q (w 0x27c11b86231082 0xaf4029409f8a12 0xeee65487e08773 0x66c3958989010e) (w 0xedc1da812d00b2 0x20bc3c8818d10a2 0x212c03b87fd1cea 0x1cac4c183ba8337)) (q (w 0x1a2c06d805d0c9e 0x1e440c6819b0a6a 0x39d441783b7076a 0x214442580770ffa) (w 0x81a0cdc8470fbe 0x13742e58c4915da 0x66e22b800b0336 0x21543a5832b039d)))))) (q (q (q (q (q (w 0x242420482f30222 0x1ff473a882f10a2 0x2920e7c8a500ee 0x106c210872b0d8a) (w 0x118c3a085a90046 0x128424f8847081e 0x28dc3bf81030a16 0x212c03b87fd0216)) (q (w 0x229442887910336 0x73c22b84d5025a 0x40410b8582839f 0x1ff40e78695042f) (w 0x1ff20e7c19b00ee 0x52210bc077042e 0x14d4361851d09e2 0x1ff434a8a090206))) (q (q (w 0x73c0cd845700ee 0x25846e54149842e 0x18a4428419b85a6 0x85e2bc8686839f) (w 0x85c2b78d07191d 0x20bc19b87ea842f 0x12a403b87fd1cea 0x211a0cdc2d30336)) (q (w 0xc62126c84d049a 0xc4c20a824d0772 0xb4c0c688510336 0x212c3c881491092) (w 0x1dc3fe8e75105e 0x1dc2f087e080ef 0xed416986cb0d72 0x1e440a48849076e)))) (q (q (q (w 0x73c42a40779096 0xa3c13c407780ee 0x66e66987768293 0x17d442b862510a1) (w 0x5140d8407780ee 0x73e0f689e719c2 0x93644586271069 0x16240e1855b0ef5)) (q (w 0xc6631d83e485a7 0x18820a4c1e50291 0x2219bc47d09ea 0x234c0b943b59d1e) (w 0xeee0248826876f 0xc3c1d186a514e1 0x195c18986970612 0x1cc13e8173076e))) (q (q (w 0x16c11b890104ea 0xeea184c1ef04c6 0x99c1af43c58bfa 0x1d8468384970fb2) (w 0x17d41e2808d1cda 0x39ec12c890113ce 0x22c40e7823704ea 0x99c14a83ba84cf)) (q (w 0x17f40e7823704ea 0x18941e242679162 0x99e28682671052 0xc2441486250775) (w 0x99e2fe88b104ce 0x32bc08b8bb30a3d 0xcac409875d0206 0x14e2184c313063a))))) (q (q (q (q (w 0x1fb459d815f0a92 0x36ba1ddca9907b2 0x51422c848501f2 0x26042fa8dae878b) (w 0x17921f2c5f50a42 0x103e46b863f1352 0x2cec07e83e50a71 0x24fc54c83d90fda)) (q (w 0x20a21f2c5f50942 0x105e458856d082e 0xf43d38b031295 0x1d9418e80af03ea) (w 0x20a40a380051026 0x14e40e885f5108a 0x2e2c3148ddf0a92 0x105c31685490a72))) (q (q (w 0x1a41e9849d01b6 0x2b8c2b6844d0852 0x8ec0a3840d194a 0x21ac458882907ca) (w 0x377201ec5f50942 0xf41e281f58c52 0x222a01ec5f51052 0x18a46ef43c5830e)) (q (w 0x7644358d0b0436 0x125c07e80af11fe 0x50c01e88ad1162 0xf962fa88290f4e) (w 0x101426889df1311 0x190413682230ade 0x76404381730cba 0x28546194417825a)))) (q (q (q (w 0x2f3c20b886a8853 0x1e9c1f28429015e 0x22b425088290286 0x143445885f51026) (w 0x113424c43e5807a 0x2b4c5de83d500d2 0x22c4250803d0a1a 0x22c411b88f2882f)) (q (w 0x61418d894a8853 0x21143158dae88eb 0x23fc3d3886b08ea 0x76420b80db01fa) (w 0x24fc1f28429015e 0x17d440988ad1052 0x86a1f2c03d1bba 0x18ac2ab8ddf179e))) (q (q (w 0x23fc3d38475108a 0x21ac06d80f9018a 0x14742fa8829028a 0x2b4c2fa88ad03b2) (w 0x23e401e850d1162 0x11b210dc82908b2 0x51410d80af1a2a 0x20a44588ddd07ca)) (q (w 0x86e2fa88130942 0x8ec1f2c14711e5 0x20a4458821b0016 0xed419c8dae8437) (w 0x270c204857f0012 0x12742268caf00d2 0x24fc08189131532 0xf42fa88b1126e))))))) (q (q (q (q (q (q (w 0x128410d89211052 0x1a403388ba8673 0x24fc4898a99089a 0x86c4908339028e) (w 0x20a4250803d0a1a 0xa0431e403d8bea 0x179c1db85bd04fe 0xc240b9865b11ae)) (q (w 0x377c53e84fd1a6e 0x1b5445d86291116 0x2bc04381730cae 0x24fc3d3817f04ce) (w 0x50c0a281470f06 0x22843eb88b1025a 0x39d44228829007a 0x5fe03b85f510d6))) (q (q (w 0xcac1b28c871bbd 0x3fc49f88ff0476 0x39d442288b10206 0xc4c63f817f0bea) (w 0x14640d9421b9052 0x24fa133c23b0462 0x18a42068ddf0612 0x2e1c12e88bb0ada)) (q (w 0xd8c1858e75108a 0x31fc10d830f04ce 0x5fc45885f50626 0x24dc49f425d9052) (w 0x97438d81e703d2 0x31fc10d830f04ce 0x20a42fa88b10626 0xd9c56e888a8437)))) (q (q (q (w 0x211457187ef09ba 0x404242425d9cea 0x1a2184c79f08b2 0xa7c22685c70812) (w 0xce65568a3703e6 0x1ad456884390861 0x23645a386970b76 0x28441b183670742)) (q (w 0x377444582650b32 0x248c5d888ff068e 0x1a46ef83e10b0e 0x228420284090f7e) (w 0x52c4358e75108a 0x98c184893f0206 0x22c401e821b04ba 0x5fc41489c30bea))) (q (q (w 0xb6c473434780ee 0xe84140837b1bbe 0x1a8406e827f0f7e 0x13c444584fd0dba) (w 0x22843eb85fd09ba 0x40c0a58e75108a 0x5fc1318309127e 0x20a401e821b04ba)) (q (w 0x105e22685f51162 0xc3c13381e70e35 0x113433e84d48853 0x136c20b84d68903) (w 0xce42148481068e 0x974184893f0206 0x20a401e85f51162 0x97610d826302fe))))) (q (q (q (q (w 0x22c41b18c610ad9 0x11144eb43399052 0x16e41ed82651bba 0x25d417f83390462) (w 0x39d441488b11386 0x99c19c434789ae 0x22c41a3830b061e 0x37921a3c8291cea)) (q (w 0x1d3c2cc84810d66 0x1dac2dc83db04ca 0x28446ee851f1386 0x102441482310ace) (w 0x9740038103068e 0x5fc2fa886b010e 0x38544ea42659162 0x57c0d2822707fe))) (q (q (w 0x127424f81170cea 0x4c41e684370c72 0x33142e484310166 0x1a5c32b86b502e6) (w 0x2e1c1d0824304b6 0x9941b283631192 0x40c1a384050812 0x17ec45880070026)) (q (w 0x211441487d70bfa 0x1e0c10d817f1cea 0x17d4435808704ba 0xc2449f415f80ee) (w 0x103419c83648437 0x9740af821b0476 0x5fc4148e751162 0x17d4435808704c6)))) (q (q (q (w 0x17d473a8845099a 0x2eaa0afc5f50f4e 0x25cc26b8217135a 0x85e11b8b5316be) (w 0x9d460b82550549 0x7b45b78e430ec2 0x85c206893f0206 0x8dc702846d16be)) (q (w 0x39d40bf815f015e 0x57e2fa88291162 0x3142cd851d11f1 0x20a41b28b5311e6) (w 0x5fe458840902be 0x6142cb88c710fd 0x86e2fa84cc842f 0x333c6ee862d1089))) (q (q (w 0x204c54c811111fe 0x1e9c458840902be 0x514268893f0bea 0x20a41b3817f025a) (w 0x5fe2fa88b1081a 0x196c2cf88d713c1 0x21c2cb816f0487 0x2bc6c888ff1bbe)) (q (w 0x2a64480811105e6 0x134449f8a09156e 0xf40968143028a 0x1034204815f1026) (w 0x20a43d388b110d6 0x20a40bf83630bea 0x27bc0af83e482df 0x1f8a0bfc82902de)))))) (q (q (q (q (q (w 0x85e04382171982 0x16240e4837f10d9 0x1e9c10b88450c5a 0x23fc4358497015e) (w 0x1a41ea8587093a 0x5fc49f8a99089a 0x15b42fa815f1026 0x20a40b789ef1162)) (q (w 0x1d0c12183e282ff 0x4b40a187830f4e 0x377c47988290bea 0x5fc08882f311fe) (w 0x17d40af8813007a 0x5be414816f13de 0x5bc45889af1bb9 0x13f42cf868882df))) (q (q (w 0xc84070818711ce 0x85e3168ddc82ff 0x232c33d859f0e0d 0xf46cc831d04da) (w 0x2bc111815f1026 0x22c4414816f046e 0x85c42281f51bbe 0x34dc1bd42438bea)) (q (w 0x86c27e8a7d07e6 0xb2c31e888b0f4e 0x22ec13f854b191e 0x19144998d9904d2) (w 0x17a4386870b0d42 0xf6429c853b0a7a 0x7440e981d9115a 0x22843eb85fd0486)))) (q (q (q (w 0x2bc1188223007a 0x8ec4f781b3046e 0xc740b788b11052 0x57c4098217108a) (w 0x1dc0fa8ddf0bea 0x38a20e9c5f510d6 0x2fd40c581f58d6a 0xf439d888b1792)) (q (w 0x8dc0578087080a 0x74c435882902de 0x10c201ec5f51162 0x4441dd41f583ea) (w 0x165c0ec875d115a 0x21c322866104da 0x14ec456421790d6 0x1d7210dc1d103b2))) (q (q (w 0x86c48580e1022e 0x85c35e8435079a 0x88c0af88131bba 0x159c20484050476) (w 0x5bc11b80af010e 0x22c40e9886b1052 0xba416242178bea 0x155c08880fd0066)) (q (w 0x2f3c3ae88450286 0x85c0bc8187031a 0x10240af85f51052 0xf400388b103a6) (w 0x260c1e6821a807b 0xf444542179216 0x21c10b403d8bea 0x147210bc0e1078a))))) (q (q (q (q (w 0x116410b875d1a06 0x204c01e893f11f2 0x2bc11d822302be 0x10242028829046e) (w 0x74c435816f0ace 0x17d43d385f51162 0x57e265851c807b 0x5be2fe8d97015d)) (q (w 0x55c3558ba50e01 0x134447941d380e6 0x86e31287c6842f 0x85c5044243807a) (w 0x2bc11b890103da 0x57c47c81d30486 0x246c03988b10812 0x30cc0f8850c82bf))) (q (q (w 0x95a0e9c901174a 0x45e08b88db034a 0x27bc0e98243015d 0x22c4039891b02be) (w 0x55c480870082bf 0x55e03986ab0362 0x55c47c861908d1 0x55e0af803d1162)) (q (w 0x137444384b902fd 0x135448a878d191a 0x1164061810101f2 0x17f44f58df10f62) (w 0x2ba080c15f02ae 0x4040af84970436 0x22c2080c8b1007a 0x40448d415792fa)))) (q (q (q (w 0x15b42ba8dea8203 0x103401e816f0472 0x2b9a0afc8b10202 0x404206815f0476) (w 0x1c62080c03d1162 0x8dc6968c1f16a6 0x32bc5da856c82bf 0x22c4483857d020e)) (q (w 0x22c41188147007a 0x34e22880d2820f 0xbf467d80470665 0x19843488a7f1642) (w 0x14243bc416f80ee 0x6961e287a682ff 0x1424477839f0b5d 0xbec15381d100a6))) (q (q (w 0x74e31f88d705f2 0x51c03084731b1d 0x127c06483d9036a 0x14c22b8535147a) (w 0x1a42b18bba842f 0xf6422b849e8437 0x86c22784988473 0x3a14231421b8ac6)) (q (w 0x86c20f87df0a6a 0x18c210dc5090472 0x21603b808500fe 0x2502121c6231175) (w 0xed212bc5bb0b7a 0xe2c1b1425b89be 0x6c2e6887884bb 0x99607c858e8037))))))))) (q (q (q (q (q (q (q (q (w 0x29fc039812d02bd 0x25540b842699642 0x6342a842f385f2 0x13746e588848667) (w 0xd1e2b289b08673 0x14e21bdcbb11585 0xf640f987ed058e 0x45447c8ae312de)) (q (w 0xb1e10d8ddd1bd6 0xcac2e78bdd06b9 0x6144f588b9125a 0x37aa0c2c83f0f42) (w 0x6121cfcddd15d2 0x36c73a839f1272 0x61607f875705ba 0x22c402982bd1b85))) (q (q (w 0x288c22b8a0885bb 0x86c15e80490d86 0x13a21dac2dd030a 0x2d1c3688a17072a) (w 0x10e41b386a3061e 0xacc53786210876 0xc343ab8da30ac2 0x444230872908fa)) (q (w 0x2214202840900d2 0x45423983cd005e 0x28f424f8b910942 0x290c45c85f91002) (w 0xed44f588271aaa 0x39d441f88950436 0x1dc16e818510ca 0x10144ca8988861b)))) (q (q (q (w 0xf343d08c59025a 0x127c08a848308e6 0x2c121cac865147a 0x7d46298bd900e2) (w 0x22141a382a10332 0x285c25083ff0eae 0x248c489858708ee 0x101420480690f7e)) (q (w 0x6144328e75107e 0x375c02481011bba 0x37ac15782dd073e 0xd6c2b74199861a) (w 0x1134286819909ae 0x37746f58101072a 0x66618682dd030a 0xa840388b0701b9))) (q (q (w 0x36e41ff8a170dba 0x248c4898587097e 0x45427788851bb2 0x39d441f84dd09e6) (w 0x1fb2150c049015e 0x66431182c7053e 0x37740c2830f0542 0xb741cf8dd70202)) (q (w 0x9720ccc30d1bd6 0xbfc1fb8267020e 0x375c157819903ce 0xb741cf8ddd0576) (w 0x45a083c30d1bd6 0x1cd411181570f7e 0x3764323861b04da 0x9c226849d0f42))))) (q (q (q (q (w 0x20fc0108a09005e 0x2bc1cf81011cea 0x7446ee847f0092 0x41c18583130622) (w 0xb740c2830d1bd6 0x6c40a28308822f 0x1240838311022e 0x6141868deb073e)) (q (w 0xf64116410785ba 0x6160708474822f 0x14242bd86db02b1 0x45a0acc09f0cd2) (w 0x82208bc2390056 0x79e13f819985b6 0x21b211cc18b0f41 0x2eda150c3890462))) (q (q (w 0x8ec433850900c2 0x1e840c0888480c3 0x189c45d42af8efa 0xb6e0a28dea858f) (w 0x30c00382631445 0x372443242ff8192 0x388c0398c6b0e6a 0x1d6416c86970cae)) (q (w 0xc4418982eb041e 0xb6673a883f0616 0x16c416c82ff015d 0x30c09685c30a16) (w 0x209c3d080cb0192 0x20fc6ec877d028a 0x5146f5813d1cea 0xbae061835685b3)))) (q (q (q (w 0x24bc03e80830631 0x29fc32d894d10ca 0x2b4175887701e6 0x20343d0812d0f96) (w 0x1f603b82db05b2 0x3cc43283791109 0xbfc1ab887685ff 0x196c4a689eb1172)) (q (w 0x30c096807d02e6 0x203445387a1028a 0x4f415782db05b2 0x1f4498805280fb) (w 0x1f60a28deb0192 0x239a061c3ed107d 0x22e44428321030e 0x32626e84a1097e))) (q (q (w 0x22e444288cf11cd 0x1d5c45c832109ba 0x1e840c3888485b3 0xb6c4f582d885b7) (w 0x3143ab85b10b6e 0x1f426a853501f2 0x383c6aa42d988ba 0x372a17fc45d00fa)) (q (w 0x1df41578a6111da 0x135426e888505fe 0x22e4413845d00fa 0xb6443b87a101e6) (w 0x14a16cc80d13d6 0x22140fc82ff8a12 0x170c0038d550b8a 0xafe22e82d9057e)))))) (q (q (q (q (q (w 0x19dc2da856706c9 0x117426d82bf000e 0x2c613800b00fa 0x179a15fc45d00fa) (w 0x37ac15f42d991e2 0xce412786dc8613 0x28f445c851710ee 0x203424182e10c46)) (q (w 0x189c6ee87a1107e 0xc244fb82bb1bba 0x2c0038b8d019a 0x377215dc2bf00fa) (w 0xafc03e89f715e6 0x7a4188430d8576 0x22e420e880d019e 0x31c15d80070c46))) (q (q (w 0x31e1b3845910ee 0x37bc12b832511b1 0x188c13f8b511172 0x259443280851bf6) (w 0x31c27084e50d52 0x1df46ba81ff110a 0x11fc66b823106ce 0x1f2c056836506c2)) (q (w 0xaec23680af112a 0xf8422c8627107e 0x28cc186845500d2 0xafc6ee81fb00fa) (w 0x376441f408580ee 0x1f4042896708fe 0x1f615f8ddd0576 0xc22042c0f90a39)))) (q (q (q (w 0x76417840c780fa 0xfcc4638b2083ff 0xe03b800284af 0x18ea15dc0770c71) (w 0x1dc35442bf80ee 0xc3603b86ae8613 0x18c218cc0770ccd 0x1dc5a4434780ee)) (q (w 0xe7e03b8786872b 0x346a1dac0771939 0x1dc21643bb80ee 0x12e03b804a878b) (w 0x2da1f1c0771a6d 0x1dc4c640b780ee 0xffe03b84b287cb 0x129a00ac0770029))) (q (q (w 0x1dc731441780ee 0x54603b8150883f 0x1d2214c077141d 0x1dc058407580ee) (w 0x2c60a188be80ef 0x1952216c6271ad1 0x8ec0ac44318816 0x6d42168e7500c2)) (q (w 0x10c20acc2c107b2 0xd92216c1110926 0x125451087df02b2 0x2c082842d08ae) (w 0x31c36941599cea 0xd920acc159085b 0x10c62168a210fbe 0x292c56f867d09ed))))) (q (q (q (q (w 0x115c51087df09aa 0x10c421682c1007e 0x288429a415982b2 0x358a0acc1590863) (w 0x68c1a988a50846 0x44444285a90e6a 0x21943bf84a10216 0x8e22b849f0046)) (q (w 0x1284163cbdf058d 0x1b5444281590efe 0x8c3ab87430cae 0x8e0ac8e75101a) (w 0x195c36a82c71109 0x128401180db02e2 0x5643be877f055e 0x8e3d08143025a))) (q (q (w 0x16c434882a705f1 0x32427e85b70dba 0x221445c82db0642 0x131c02b87570f42) (w 0x128406d80fd09ba 0x136c29a84d51496 0x1c01184570efe 0x8e73a880d02b2)) (q (w 0x5433c804702e1 0x1b7435086610c9a 0x20343ab84fd13b6 0x40c07e84dd00ae) (w 0x14d426a8a4b01b6 0x31c22b87cb112a 0x15e0c6877f0942 0x1b54086814f09f9)))) (q (q (q (w 0x1d0c32d86570c92 0x63418d80e1199e 0xaf408183108193 0xa343a08d74821b) (w 0x29c28580af050e 0x1c5c21084090f8e 0x13bc4c884730e6a 0xf341ec88bb0b52)) (q (w 0x145c24f824b10ca 0x161c42c80fd0222 0x50c3be80c90eae 0x20fc0c68057025a) (w 0x128408588850046 0x2824086880d0efe 0xeaa02bc7a108ae 0x260c0578b530fb6))) (q (q (w 0x44439a8495079a 0x1e841f681051566 0x101426e88bf10ca 0x135452580db0fbe) (w 0x288421886d309b6 0x8c41f888500ae 0x5a011c0c708ae 0x2c01f40178c5a)) (q (w 0x15e2898074807f 0xa8203ac23b0c2d 0x12ac4fd40c98392 0x11ac40587a4821b) (w 0x56606d8174829f 0x71a0e4c45709a9 0xcc1a941dd83ba 0x222c0c687f68543))))))) (q (q (q (q (q (q (w 0x4b41db42c78f4e 0x18045a642db9bf6 0x1a5c3c183a106e2 0x4b40b986570286) (w 0x211441687d71142 0x33b21a9c0871cea 0xd4c47e810301f6 0x148428580cf0aba)) (q (w 0x22b21a9c82d0562 0x18a4460835305fe 0xc4c42982db1176 0x21c73a8845057a) (w 0x295a16dc82d0562 0x242c11188bf195a 0x1f143cd80db03a2 0xac404382db0fca))) (q (q (w 0x12d216dc88b105a 0xb6c05742ff9cea 0xee61dc882c86a7 0x11b40cd825519c9) (w 0xb6c057823706be 0x1e9c1dc882d057a 0x1e2438082b08337 0x195c3d3817300e6)) (q (w 0x95409683a10d2e 0x8c43fa88bf06ce 0xd4a16dce75108a 0x17c18543538692) (w 0x24fa02fc2bd0f36 0xc2c4748cad1bfa 0xee61a982bd0f36 0x38c361823f10f9)))) (q (q (q (w 0xd9c096835d01b6 0x8a416d835f117e 0xcf419d87d90eba 0xee4189819b0662) (w 0x39d442282bd0692 0x1e9a0cdc7a706a6 0xf0a0cdc19b05fe 0x1ad436a850113d6)) (q (w 0x1e9c0798a2c847f 0x18a41e142db90fa 0x22c405788eb1a12 0x23f403b86d50a1a) (w 0x4b435e86b5047e 0x28b43d48bd101b6 0x1f5c45087a700c6 0xf44290843d011e))) (q (q (w 0x204c73a884510fa 0x168417c407785b6 0x1cd2047c31d0bce 0x14243ea42398472) (w 0x20540c6878c847f 0x1e9c0c6884485b7 0xf44255898a85ff 0xee62f68b3886a7)) (q (w 0x20ac6d682d10e8d 0x2d4439780ae85a3 0x263c05743c384fa 0x3f401982e887b3) (w 0x108e06b80688843 0x9be2f58dbf04dd 0x6f2218c5091551 0xf2a227c0fd007e))))) (q (q (q (q (w 0x47426081110836 0x55409482ed02ba 0xd04337844f0242 0x9bc14d83830072) (w 0xe443ec411d82f2 0x47c572415d871e 0x106e03581bf02d6 0x57464785f5038d)) (q (w 0x39d41c9838f0722 0x246c0e3415d823a 0x47473a8c8f0723 0x5e40ae83b3067e) (w 0xf2420d439384de 0x6fc01985871626 0x46c49180aa8837 0x5040b481630792))) (q (q (w 0xe4c035841b007e 0x5e40ae83b304de 0x217c2608c50807f 0x57401f80f901a2) (w 0x1dc201fc17904de 0x323c2dc83f707f6 0x3204092841a8237 0xe0419f811b00d6)) (q (w 0xfc48b862b0c4e 0xfe08e817904de 0x217a08dc0fd150d 0x47606a866f0076) (w 0x46c08e8dcf0381 0x9bc219833f01aa 0x10ca08dc03f02f2 0xfe01f811b071e)))) (q (q (q (w 0x7a08dc1810bd5 0xfe618811b007e 0x1a208dc5870791 0x102c2e3411d87a6) (w 0x18b411c88848283 0x444400403f807e 0x115c534811082bb 0x6d43bc433f9002)) (q (w 0x86c10b438f836e 0x2c0c1508110842f 0xfc0bc88a5185e 0x30ba150c10b0efe) (w 0x1dfc15083c90982 0x33c2150c03f19e2 0x46e01f8c2f0236 0x33c40a1891b0541))) (q (q (w 0xfc06142a1807e 0x35412a8009053a 0x2ac150890d02d2 0x46c0bc811100da) (w 0x30bc581803319e2 0xf544de411b807e 0x1b403580690012 0x5a457280a282d3)) (q (w 0x1084091812901ae 0x2c0c07e80330236 0xfc0bc8c2f19e2 0x46e70888808147) (w 0x2c0a0b4c2db1039 0xcc61742a1807e 0x1ce2150c03f0542 0x9e613c827b042a)))))) (q (q (q (q (q (w 0x48c06b86b30185 0x33c415080a302f2 0xfc61780fd1606 0x26441f68d8081af) (w 0x5e408f816b071a 0x44421383c719e2 0x2c0c25e86b30c5e 0x30bc06b84c30146)) (q (w 0x5541e5411f807e 0x30bc67881790242 0x18842e984568247 0x47c09080d50246) (w 0x3f467882a102f2 0x109403783f9078e 0x12f4359862f0222 0x35c26180a31606))) (q (q (w 0x134a08fc03f185e 0x12f408f806f078e 0x28c01f8c2f01ae 0x4f417082c680df) (w 0x28e01f8cf108b2 0x1a206bc2ff1115 0x3e41ab411f947a 0x4f647b80ae8247)) (q (w 0x72a0aac295015d 0x17fc0518bc3125a 0x246c67881690bf2 0x3572051c06f007e) (w 0x72c01d880f00ba 0x1a2c52580850792 0x5e40a184570392 0x2c0c6788c2f00de)))) (q (q (q (w 0x58a042c0a3007e 0x351a0b1c0d5070a 0xe2409281cb027e 0x28c037817900d6) (w 0xfc5818cf1185e 0x13040a0811080d7 0x33c40518c2f027e 0x23cc0424125807e)) (q (w 0xfc678813f0016 0x3fc57e400b8146 0x2c0c035800d0016 0x4940bc803f185e) (w 0x30bc678813f02c6 0x2e01f81790146 0x2c4da829d0185 0x4fc0b1800d0072))) (q (q (w 0x33c461780a302f2 0x2e035803f1606 0xe433782150df5 0x3440b18165001e) (w 0x2c0e5813b01f2 0x30bc051806f02f2 0x1ac01f8b0319e2 0x3c15a80d28017)) (q (w 0x344627803900d2 0x444341813b01f2 0x2c032806d0396 0x30bc6788b0300d6) (w 0x28c037803f02f2 0xfe0e0838e8017 0xbea032c1b70721 0x18b4457406b8636))))) (q (q (q (q (w 0x101a037cbc300db 0x412001c0030d62 0x1a4417c408583ba 0x34e14480ae8147) (w 0x2ba07cc285015d 0x307c05740ff8452 0x49662b80ae820b 0x2c0417e82a70b49)) (q (w 0x3314057414183b2 0x5960ea80ae82c7 0x35145a3860707d5 0x28c367416b8656) (w 0x9a2051c2a71d06 0x2ba0eacdb1118e 0x9a40b1415f82be 0x2534047848c82c7))) (q (q (w 0x2ba047c8d70c7e 0x1a5c00a409f813e 0xb9a10ac64b0c86 0xa240504229888e) (w 0x6ac0d4826c8143 0x6ae36b8dca8353 0x10aa134c1a713a1 0x254c49a428581e6)) (q (w 0xa5671b8b208513 0xa7628282bf0dc5 0x1dc213bc277015d 0xa86284821b0e22) (w 0x2b241508a4d07b9 0x14240f784151c96 0xb1e2a486ea8543 0x872109c5090425)))) (q (q (q (w 0x14244778ac90846 0x138c27f421d8ac6 0xffc21442db8872 0xb6c191863d05c3) (w 0x18141dd809a85ff 0x1b743868a7d1b96 0x77c026826c8137 0x3ac3368347009b)) (q (w 0x5cc1408b4d01e2 0x198420f8b4b198a 0x365c04d86a10c8a 0x148417a82a1015e) (w 0x20b441587af103e 0x35140e981aa8137 0x26c3fc8301050a 0x189401b881b105a))) (q (q (w 0x2074415891b05ca 0x189456a409b904e 0x3c411482c88357 0x1424096804b0d32) (w 0x2ae42378dca8453 0x235c36a83090593 0x196c32b843b0872 0x1bc4114817314ba)) (q (w 0xc941e18b4d0cc6 0x12a404385210626 0xb5a191c27f0502 0x17041f088d70a86) (w 0x1bf431a80690d36 0x1a641d088d90dde 0x1484096834f0452 0x8a62fc87d70a12)))))))) (q (q (q (q (q (q (w 0x179c2f481990741 0x195c21d88d70d2e 0x8a40b98a5d0cb6 0x1f5c140827f0646) (w 0x12a44e485f9069a 0x6ac15080af010e 0x1424569809b0a42 0x246c31282e5006e)) (q (w 0xfcc1a78a7e8333 0xc740e9869b0cb6 0xa1456a89970357 0x189417280370332) (w 0x1bca0ccc09b1236 0x31240d842298db6 0x13cc0ce821d0026 0x14245328bdd0096))) (q (q (w 0xb244a0404b8f96 0x10ec21c88d70daa 0x5cc52e865b0cae 0x2d3433186f10096) (w 0x148419583250eae 0x8a401b84a9010e 0x1f2c2848a650ac6 0x12e13f8281112a)) (q (w 0x13cc5648c4913e1 0x170c0968bdd085e 0x8220d8c50914ca 0x1a5c2f483a106d2) (w 0x196c32b843b11ae 0x12c0d8817314ba 0xd343e58a0104fe 0x158c11480370952)))) (q (q (q (w 0x14242e1852114ca 0x18bc10980af010e 0x66404d891b1172 0x8fc22383328097) (w 0x12a4063880d0a2e 0x22e428481c7006e 0x12e48d81990096 0x2214025862501d1)) (q (w 0x18944b4404b8096 0x23bc4f283348137 0x45c2318305171a 0x21920ccc5090436) (w 0x23a025c04b0136 0x12c48f408f81e6 0x8f2025c04b107e 0x2b2463382d30386))) (q (q (w 0x2c6c294840903e6 0x84c28485c30332 0x114c498823e8137 0x1a6a0ccc5090d32) (w 0x35a0d8c3f303a6 0x82667884f30bf2 0x5fc67786c51625 0x2ee401985850f7a)) (q (w 0xf5c4d5417f8a12 0x66403486b30427 0x18941158ad302fe 0x8720bfc0330a12) (w 0x142404d81f314ca 0x7ac3e78d788137 0x158c10e82c31676 0x26c11f850914ca))))) (q (q (q (q (w 0xcc0bf862f0137 0x82462487370f82 0x33c40b48c2f02f2 0x12c005818d1606) (w 0x13cc4d041699236 0x6660b4891e82ff 0xcc0cc809b1341 0x5fc62487371c26)) (q (w 0x30bc678881502f2 0x5a402588351606 0x372c40e404b9236 0x392c057409b9056) (w 0x5fe6e588b882d3 0x29f418684b10851 0x12c458419985b6 0x8760258d8a8413))) (q (q (w 0x8a602586251b1d 0x6dc231422b904e 0x12c16e423d836a 0x3bc0ba423f8452) (w 0x6ae07981aa81df 0x6c2150c535006d 0xa9c06d82f3069e 0x26418e8053042e)) (q (w 0xdc0d5880c8363 0x874104822b0362 0xc0c0258229047e 0x12e02580790096) (w 0x20b203cc0770e75 0x177c18741ab98aa 0x82608180ce8363 0x8843ec421d8a6a)))) (q (q (q (w 0x10fc189853d03a2 0xe84293852d0226 0x1a8437280fb033a 0x1b7436a827d0eba) (w 0x25ac5a38441006a 0xd626e83c91b96 0x1ae43748cf9158d 0x22cc38486cb0a82)) (q (w 0x135426b8447080a 0x1b8c3388505006a 0xe5415d8a6b0e4e 0x4c1f4803700ee) (w 0x17fc09680cf043a 0xbd41a78135026e 0x4cc3c187d7115a 0x1894460888b12d2))) (q (q (w 0x14b419481da806b 0x1ae437483a119f2 0x1b3c36585050d42 0xaec45986e30ce2) (w 0x1f2c453892f072a 0x10144328135026e 0x13cc70784d7088e 0xfa400980370efa)) (q (w 0x4cc09680cf043a 0x17fc45c839d05ea 0x12c01a862f069e 0xa8201ac1ab1236) (w 0x1de4f980db01e6 0x1da089c7e70ece 0x1de4608997063a 0x1b3c35083f31019)))))) (q (q (q (q (w 0x22e41ce84a9126a 0x18940e48447006e 0x44c03b84f31c1e 0x4cc1a8834f006a) (w 0x246c025812d0356 0xc3c1598278806b 0x2bc08181ed16f2 0x306c1598c7080ef)) (q (w 0x140f68c070ae6 0x6c42ef82788227 0x4cc15983108267 0xacc72641338bbe) (w 0xd741a582f2826b 0x158419b811e826f 0x11cc1b382070812 0xbac1f9850b022a))) (q (q (w 0x71c29a8801147a 0x11ca08ac4570132 0x36c099411f8812 0x2f64453808b06f2) (w 0x25341ce81f9166a 0x67632b86d50cb6 0x134c2238def0915 0xce44978be7080a)) (q (w 0x253408380371172 0x1b5432e86b90cb6 0x1d6a0d5c1730cae 0x22ac08983d10df2) (w 0x6741b681328227 0x2bc1ce81f90226 0x6ac4328073010e 0x12c3128107006e)))) (q (q (q (w 0x2622089c91b006a 0xf241e688a5080a 0x8245f48a3d093e 0x67622b80cf043a) (w 0x22ca0d5c9691116 0x33c1f48dcb064e 0x2624202888b0363 0x1b540d5803707a2)) (q (w 0x5cc32d8657129a 0xe720d5c969115a 0x2c740578d010bbe 0x25a40d5807300c6) (w 0x12c08988c10c5e 0xde2031c0351236 0x4dc413411381e6 0xc7408ac11501b6))) (q (w 0x5cc32b86971172 0x47c08841ab8132 0xc7434b8114823f 0xbc5a741158132) (w 0x28f424f8b9108e6 0x45432b817101b6 0x1cc04380af1172 0xbe22b81c70356)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32039338462675541940060166),(4,98967590600839),(5,1761313),(6,98967590600843),(7,98967590600851),(8,1135035758756839558),(10,29233222134314316329594321042099601097795785900042),(11,16174948416),(12,15704932439),(13,9150643533480057020530),(15,1277980),(17,131955825270898),(23,189339732045083796875911192195406704762743232303194138),(26,614076294787637396060374294555),(27,1753174),(30,16913195123),(31,9298275986130812846194),(33,9298240006267967348906),(36,131953946189999),(37,1117019714067316767),(38,50184320121860138040179832348880232454),(41,1917106),(42,931007081019790585770514645048),(43,472926894779105337),(45,127005874454574),(47,846779546632380530),(48,76171182131349937166835826),(49,614076294787903140876196773919),(50,7932937721291155259526),(51,132506319429747),(52,14228750536),(53,11437274089914821189654),(54,15705055338),(55,15704342561),(58,9335110974215608688754),(59,7932924188501302198318),(60,623986462644401837423509233696),(62,16107659411),(66,68312241727916948677771378),(71,1042382087327481035551121268767),(72,12214255649),(73,842269347316768798),(74,842269899086766222),(76,118209714733110),(77,106394622548868041376481312),(78,9150449855604658192552),(79,8855495628299160141870),(80,8892366574258851537069),(81,443211853725340544760767782934),(83,515041091276016251770177159303),(87,1425454),(88,842273747042017394),(91,34456525915544701768908806),(92,1139535512979595432),(93,16913350752),(94,121508115734677),(95,544750443698991235197847158899),(96,1103506163989913714),(97,16107700257),(99,1966227),(100,8670811987840976789619),(103,1035928528602734689),(105,132503030833198),(107,138551351017505),(108,117657945448526),(110,1072111387911702669827462397966),(116,16912957536),(119,10551785325735635435527),(124,106115422855214),(127,102815948431406),(128,14429347855),(130,842268248410013742),(131,16107888823),(133,118207097659506),(134,31133418915283602346598425),(135,43221496398194943306489878),(136,119311441690777),(137,846787560677709626745616261151),(139,1058472920454586482),(140,534848433988481306033139097735),(141,126456722931745),(142,1040449725651321031),(143,76473229037739269523308697),(145,1035946122064060530),(146,1121523314097201198),(151,138555110015096),(153,55314813283413100638126177),(154,824258247879999602),(155,160950038829221803346454855702),(156,34457485285851971472023562),(158,1085460978416574510),(160,7261870192064704909931283600498710),(164,1085494515534733454),(166,1040455770481967273),(167,614076294639919340379128987678),(168,3166841946426044148029137236295895989476368410),(169,869296444452053131),(170,132503030603822),(171,139101979623539),(172,1288112508703596558),(174,968386080339574898),(175,1058448727105191982),(177,5801351034983334026245465115451414),(178,9150666051479267237934),(180,1040455772025577518),(181,309521583406453126157295681561),(183,71946777681972486200700469567958466566),(187,16624574865262352122691598),(189,9187564043223227007144),(190,74961887160650264221007992),(191,106394622792065170369339424),(193,10201727009),(194,23878683261842329021177881),(196,1116995523670302840),(199,105563586494497),(200,85771571437601),(201,9150643509288452178040),(202,105563317993505),(203,968374535333167168),(204,1010265462141227400649450840096),(205,1135009922716500082),(206,2564878371574836550927895876163245113902055438),(208,7121285486749087408273),(210,138546786869273),(212,166029410197518),(214,247723820377620494),(216,3925396699438739895407201886673264656949829664),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,1121523315976298665),(221,16980574328),(222,92918531571846),(223,95117554827398),(224,99515601338502),(227,1017931725769457778),(228,120960708722802),(229,864771402066083873),(230,36573843362474465589395478),(231,8670987630975894544551),(233,127247965455200005283831830),(234,4766829299326549916224033975959583),(238,1017931725500735602),(239,10847144912192706764806),(243,2373301921865760393546729519439906),(250,29319698112943136232964110),(251,1035927981531660455),(253,15705006227),(254,1035927981531652239),(255,93696215596118192817561625),(256,2072654),(258,86743637538542289527496718),(260,8486470648441726771297),(261,127006882013353),(265,72846304000435343800205447),(266,4784070647042639330752900292227786498428289034),(267,127008022642802),(269,1058472920454709362),(271,136355549880457),(275,10994736881380184383498),(278,1058472919313989746),(281,15503171614),(284,131951059804193),(286,968354193495605362),(288,684626314170916880),(289,16712073340),(292,16980033590),(293,4612122915974116999197),(294,8322285632),(295,130869429999517199419834399),(296,842273747243212914),(297,1058470170803470504),(299,299607786041985620508739362830),(301,1121499123834781831),(302,1139513521673158810),(303,1121524412870746278),(304,129207784521771),(306,136903627317395),(307,71031291813405979613388946),(308,3894678256616218238437674135453830),(311,12953255969),(313,842266599142613106),(315,96768432914478),(316,833264898855452814),(322,837769592087765015),(324,15238046532859849269330),(330,26296202859673312393682958),(331,8671010148973494280327),(334,34458297014635613919461382),(335,127008157278374),(337,15704998013),(341,71031291772857637833588850),(342,11289920815357093109778),(343,16107405345),(344,102816619053134),(347,102816485367922),(348,16912957470),(349,1823976541990764550),(350,102816619585650),(351,1841990940500246534),(352,102816350888050),(354,819754100241612915),(355,8892389116447519457394),(359,63472184558449734371762190),(360,5030498141343689653481935330533408),(362,4612122915974116933661),(364,1400686012351053880),(365,12987070831176561827872),(367,102816753819818),(368,8276094665860160089348510792810521),(371,26599578134303431016497166),(372,7969808679346279465096),(374,121508719665298),(376,11437526309087280939033),(377,16926990841650492131721238),(383,3925101312742167678799194081404364583195639833),(384,9150449853955188408377),(388,1824012830304206920),(390,1837523629186318408),(396,1769969634775760968),(406,9866182799),(410,128107534303346),(412,12987588813306249011232),(415,1067471319455678578),(417,7896107292887120011378),(425,255044967754003262176997089294),(430,19647258430245742634549270),(437,8117432186925086769185),(439,1135012671697158205),(442,136352327729185),(444,103367622153040725921095702),(445,1040449724912812182),(449,869298093518168209),(451,69823841746828046554751146),(455,76171477031510404481728626),(461,136355885252797),(462,1884256),(463,299613227610234533879222730786),(467,138554169819160),(469,968370688653090930),(472,8523287577596651708530),(474,15089589791726120427526),(475,19647110820264355939172366),(476,131957033476273),(477,14942425704640249831496),(478,138554170064950),(482,14351814606019314769930),(483,14832836817),(484,14832697501),(487,3579060206902842753046),(492,1044962120432017454),(493,8597025012095827361942),(497,15052993577442286829597),(498,1012721393541430119660534341646),(499,76171477238713925323776114),(501,36574286124867380379582496),(502,16106659873),(504,6752323580377926148246),(505,11806461178467179749408),(506,117659959230487),(507,98968060395688),(512,63474287563835883835883534),(519,127243907144476693860114454),(520,792352958149339777467081490464),(522,8892371076209278574706),(523,15052993577442018517068),(524,1116992773347090489),(526,299610809352780439751368302624),(527,8782530970267713599941270992846879),(534,16107257990),(536,71032952232041246404968562),(546,1085495068377850032),(549,1522279351851835410),(553,14295916658),(555,14430134386),(557,945830146903646297),(558,14161174642),(559,963886882650996851),(561,124259243802738),(562,869296444452053127),(565,1116998272918429726),(566,1058448728716075162),(568,869297544567668850),(575,139100771729565),(578,1040449725516693654),(580,869297544567799922),(587,1058448728514551943),(603,69823362077433436214272115),(605,869293696008708231),(610,76170960581241830085353644),(612,842273747646120104),(615,6899906535768945041562),(620,819734300642762767),(629,8597218666330316988586),(636,1135035761842987039),(637,1116971880478400527),(642,194621209395299),(643,15705333875),(644,129208120270962),(645,15705358563),(646,15436898419),(647,76473708738656327737770163),(648,9150580471538992431218),(650,7302553929377092452838849038843942),(651,1117024661869609017),(653,7121294495597609738408),(657,1080990919330308294),(658,127008760848519),(660,9298240006262598221958),(661,108202698242195238399959087),(663,1121496924475826326),(666,118207835979890),(671,1139539910891790493),(674,14508844018487257410486286),(675,1117024664621293736),(678,136353804386393),(681,1117024664621465800),(682,1117024664621465768),(684,1117020816129196200),(685,1117024664621220008),(687,134150553231474),(689,1058472920589369458),(692,3813556026193075980536481566605326),(693,16913350734),(696,8523238035801190350995),(697,100616656593031),(699,76171477238698530349047922),(704,1058448729051390066),(705,126458267099283),(706,8892371075658583056529),(707,118210990121095),(709,8671010163816297185394),(710,128655411044499),(715,86441110935733452277014553),(717,950359589014364275),(723,134705409581170),(725,124808731189362),(726,134155586912370),(727,134155586650226),(728,134154512908402),(729,1099002567986659442),(732,98967590625448),(740,12322780866295170981919),(741,128657626120331),(744,8892118859784725340299),(746,134705007009907),(747,1135043461982617780),(749,120958829617266),(750,69520134538887693346340978),(751,824254950284402785),(757,1581152),(760,120960037904523),(773,74962256293718160435232903),(774,128658296512614),(775,2072606),(776,136354609651826),(777,1135035764393566279),(783,1085496714558021798),(793,571996609764109550677930729494),(794,14315123789751604543522),(795,2312442300355490579888528234397714),(798,15089887040847405711394),(799,3449143),(800,3481903),(801,3514655),(802,3547439),(806,3547417),(809,3416349),(810,115462278439051),(811,3383583),(815,1116998272918749241),(816,3547423),(818,1053940729431351434),(821,139102651064474),(822,3186983),(825,3186987),(827,842271545871089778),(828,10551974489564368805902),(832,195611150781955346336275677201),(837,118211057238130),(840,3547447),(841,549912921612689062071761653171611609776142),(844,124259109388402),(846,6936818041063652671602),(848,3547457),(851,2908499),(853,80273610948638),(854,1035908187906162790),(857,132505379938449),(858,3383631),(860,3481935),(861,1015838),(863,1080969475833340048),(864,9298276030116244635762),(865,842273746773524594),(867,1080965627676819609),(868,1085496716369961130),(870,3514711),(873,131951194357894),(876,13023964330318157512736),(877,1139534964968824946),(879,1116972981198831736),(880,1040450275608043655),(882,3383655),(884,3481959),(891,1058466872469971101),(895,255041945254986797511415685137),(897,124259646742642),(899,1896081971361808440),(903,129208119345182),(905,9150666051479267647654),(906,124259109585010),(908,810744151738220686),(909,842273747042107549),(910,6973711529761297465501),(911,8892389092256384262289),(912,12885540897),(913,118211593429015),(918,9664061455),(921,259998238514953939953316651042),(928,124259243827314),(938,1121520564580032626),(940,98967590600871),(944,72844680538322124993282214),(945,11806208973589243494429),(946,6899902034917157068915),(951,846779544618819698),(952,9298276030114432434290),(955,76171477238698530483658866),(957,8671014676764995158130),(959,118761685311602),(960,134155586953330),(973,842274297670066290),(975,1035946124077547667),(977,1099002566443196530),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(987,846779546565165170),(989,116560246309013),(992,80273610948704),(993,3383607),(994,842274297670320242),(995,16106512399),(996,2454431560280367075240319501328418),(998,1085466478256726191),(1000,1098993770350174322),(1004,1135006073687965820),(1006,15705006261),(1009,2398324455051618361358),(1012,16912375838),(1016,74962256293718157952106630),(1017,8670938091379456270450),(1018,8670816494190054449266),(1024,118761685434482),(1037,1117010367815032890),(1040,1135009372759752872),(1042,138552827535475),(1056,1139534963089514610),(1065,9298176929482153582706),(1068,1121514514984001650),(1073,124257364500594),(1078,6936818044912748806259),(1079,6973711533059362496566),(1080,871585959133831136440144814112),(1081,569517102317698549896393785358),(1082,103366957998188231465033759),(1085,76171182131333993711485042),(1089,255041945254986797511415685134),(1100,74962293205176722878677106),(1106,120960709116018),(1112,1917043),(1113,12618036865563303231567),(1114,36572404390318332344270870),(1115,9335110950026084720754),(1119,842273747041992818),(1122,8634040081488521805939),(1126,963881381267652723),(1128,2941215),(1130,896319142465953906),(1131,3449209),(1136,3383599),(1137,3088671),(1138,132504037064768),(1139,36574286124867380446691360),(1143,1058473471284396146),(1145,6899902032168378056819),(1146,846779546565034098),(1150,842273745968218226),(1151,138548666589208),(1152,1058448728514674830),(1153,11142297321521979711530),(1154,842273745229897842),(1155,9334894774494520754291),(1157,14206428078128464511811598),(1159,8523220017003292156018),(1164,1044962120431952007),(1165,1523827),(1166,11437526296992653131814),(1167,132504037572672),(1170,14094123101),(1171,14508844018487257410519054),(1172,1044962122311065775),(1173,19647258394216945615552526),(1174,1058464120469282930),(1175,131956831084615),(1177,3514721),(1178,12618608874393092939858),(1179,129208052834443),(1180,1058448729051324530),(1181,968391028141899890),(1182,86322065752122),(1185,1058472920119394418),(1186,11843201539279130247199),(1187,19647073926779507122053142),(1189,195611453197918226425913270294),(1190,3449175),(1191,2810143),(1192,26599578080260235488083990),(1193,3383639),(1194,2547999),(1195,1292563332980850710),(1197,6936818041062712983666),(1199,1117010367546597430),(1201,1053960520640577650),(1208,12214829110),(1212,132503365976118),(1218,24181431311140196295327758),(1219,1085494517078286505),(1221,26599578080260235488075790),(1228,19647110820264355939139598),(1229,1116998272919207993),(1233,23878056036510077672480790),(1234,138550948593688),(1235,569510453225519528251844984854),(1239,132506923409578),(1241,10335445067),(1243,1116998273120780461),(1249,102816753819802),(1250,16624574905800796888285198),(1251,123617277192009961460531234),(1254,13872496542762679066649),(1255,3732409073848838952774638649884808),(1257,9150639008432972570679),(1258,19647258394225192691040270),(1259,1135019269840666778),(1262,7121285486748886106257),(1265,13208332681418425950255),(1268,1139543212648317098),(1269,2039994),(1274,106114751782942),(1275,120960373448851),(1279,1080969473349263407),(1281,138550948626460),(1283,3449191),(1284,118211594215559),(1288,15906463915),(1293,1058452027854921882),(1301,869297544030929050),(1303,119311374540934),(1305,139103993176218),(1309,12986944727638752886809),(1310,118211594494102),(1315,1085494518957351078),(1316,1134975278972657679),(1317,14094540954),(1320,16926990841650492131688462),(1321,11806479192865420607517),(1325,134702725243050),(1326,29319698112917294823981070),(1329,9298240006267967611082),(1330,139103993348301),(1333,1135033562417520711),(1335,29319698112943136233275424),(1338,1135043461982617789),(1339,61056435924611024069853206),(1341,1085494518957400233),(1342,12987052816778052313120),(1343,10551929453568162258970),(1348,1080963976328126521),(1349,792729753094414482),(1350,129204025581643),(1354,116010826260627),(1356,118761685926023),(1357,26296202859679909463449626),(1359,1044962122311319752),(1360,864774695634083871),(1362,129207381934285),(1364,8560329705972183711912),(1365,14764630091),(1372,113652309244507546731610184),(1380,127008761258150),(1385,132506923581645),(1387,139101778436253),(1393,129207381745803),(1394,118761685377159),(1408,108202661326189092844003375),(1409,12886081569),(1418,13097638680886774136866),(1419,623992811276126011666770133146),(1420,819738705199775883),(1422,138550947733519),(1424,10551929453568162258958),(1431,136354006221005),(1434,12987052816778589241376),(1440,130307833176253),(1442,100059182391311),(1443,4464548965583463874585),(1445,11806479223652350337056),(1446,117269494144196338226946082),(1448,122105197422654854925770786),(1449,102816485294234),(1451,106115422830749),(1455,1058449279075868826),(1466,1040428282691272873),(1470,11843201538727830872090),(1476,9298023808193931911324),(1490,788210208669253766),(1491,8523413684433464967302),(1499,76171182131347188388020378),(1500,127008760782983),(1507,1035927976296177703),(1511,1134992876326101023),(1512,12322888959833724805134),(1514,12617969311018801094687),(1519,12987070831177165439005),(1520,1085496717980573866),(1521,26296202859679909463449614),(1525,105557411618831),(1529,1085494515534741673),(1530,1134986279256858705),(1533,85221816000646),(1534,846779546095444138),(1536,842269899086971035),(1537,864790096045736000),(1542,1040455773099180166),(1547,101716571013289),(1550,1139539913509134509),(1555,128656954572938),(1558,435806883542358030672054009992),(1559,12886147105),(1560,1581086),(1566,792729753027223687),(1569,96768768532615),(1571,1085496717980590253),(1573,1135033558256771143),(1574,1135006073687965811),(1577,139100771664029),(1583,13909241392326823297038),(1585,126449676247070),(1590,8633859946850014077069),(1593,1053967120931905690),(1604,106115422896285),(1607,124806650757288),(1618,129206710657163),(1620,1085463728873414798),(1621,1085496717980688557),(1626,983070),(1628,85222285762590),(1631,9150553451042148909206),(1634,10551893420373096783894),(1637,571996609764109550677863374870),(1638,1040432681274720431),(1640,1040437628540108969),(1641,8375664084311025746090),(1646,846779546028318867),(1650,851283145722814619),(1652,1035927975088218151),(1656,12886179873),(1657,9150620988537844391975),(1660,100949106358957323512569887),(1661,11437373169657520111647),(1667,1085468127255675049),(1668,9298240006267967332527),(1675,792729753027199111),(1676,6442835983),(1678,86441406191725022686732313),(1679,16926990787607296603275286),(1682,1040455772226789511),(1689,1135039057962213437),(1693,138552827338838),(1694,100616455241785),(1697,240186664156269352916145717279),(1698,37783396393906147640672288),(1700,96723363809133160428929056),(1702,102814740168782),(1705,1581242),(1712,55616823422429918951276689),(1716,16913400042),(1717,113643491624268673533354039),(1719,851283145185796126),(1720,1116998272918601785),(1727,1022419930287661190),(1732,1040455773166362759),(1733,136355146842232),(1737,128655344189494),(1738,16913350686),(1739,102258474082319),(1741,842269349062525062),(1743,10470162465),(1753,1135039057962475613),(1754,16912375904),(1757,1058470170803527819),(1762,255042247670909137507758366745),(1765,12987052816778924843040),(1769,1080990366620311591),(1773,1135024762164027481),(1774,16913399923),(1775,138555109081203),(1783,136355549724761),(1790,102816284008587),(1792,842273747780182166),(1793,131944549703695),(1795,64986515114354248252702858),(1797,26297162157928485549760526),(1799,139102315061402),(1803,64684246315537051739750414),(1826,16980115520),(1836,2398324453952576544793),(1837,12618117929806504124441),(1839,10551893420373029634070),(1846,9335137998015013806255),(1850,1581239),(1851,96723363809152957745070112),(1852,16107307089),(1853,1062978719843836079),(1857,12618009843414642122777),(1859,1121499123901980838),(1861,824256599686324359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569662 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4da08ac379114d 0x45440e88030cbe 0x5c432d894d0376 0x12c0178037050a) (w 0x189448d8063006a 0x28f408f874c805f 0x4dc06d80e11002 0x115c04c831d1032)) (q (w 0x35c41428136822b 0x45401b87ff1032 0x18c01a802f10d2 0x2a6c01b402f9236) (w 0x364c0e382a7063a 0x4562858d8b00a6 0x280c36e86a10ec5 0x229426e84f109fa))) (q (q (w 0x1284088888b0812 0x38401b875d1002 0xc7409b80db01e6 0xbc41688c11026) (w 0x12c01a8063022a 0x22c057402f9236 0xf7c6cb8076806b 0x1cc22b8a3d093e)) (q (w 0x40c20687b080c7 0x1de29a868b0b06 0x10d405780730265 0x1b2c20286b919f2) (w 0x2082045c37914ee 0x177c09a85730c3e 0x10140d8410381f6 0x253435c86d5086a)))) (q (q (q (w 0x45632d865d0cae 0x18241dd8b510745 0x1b545a5809b14fa 0x20ac3d7881f0d2e) (w 0x22ca04dc60301d2 0x1ad44a984351366 0x5b408180af0136 0x209c4d280fb0116)) (q (w 0x3a440d80cf02d6 0x29ac40c88231056 0xa8c0968077006e 0x13c00140778c06) (w 0xe5e884350826 0x20ac10480630339 0x1dc40c860301d2 0x13e025891b005e))) (q (q (w 0x2ba031c11502e5 0x18c0398b1d0266 0x3a440d895101b6 0x29ac40c88231056) (w 0x12c03b804f006e 0x13e48d802f0c06 0x13a031c0f10005 0x192027c02f0bf2)) (q (w 0x2d1a032c0fd0246 0x1944d282d10c0e 0x1fe44158603103a 0x724285840d09ba) (w 0x12c0e385350d16 0x4b4027891b005e 0x239c303841c80cb 0x20ac40e881b1a8a))))) (q (q (q (q (w 0xbc0328077806e 0x19602783010ff2 0x2b4250877f1131 0x24b431b85e7104e) (w 0xddc30381d711ae 0xbcc32d836f06e6 0x180c0b8835d1a3e 0x20ac3d7881f005e)) (q (w 0x19418087f91046 0x13c48d81c70a16 0x13c43b440658096 0x2074204824b114a) (w 0x20043a384a10222 0x142c03280db01c2 0xbc48d804b038e 0x1dc02783010ff2))) (q (q (w 0x13c01787f90602 0x247c017c02f0bf2 0xe72017c02f107e 0x12e025802f031a) (w 0x20542fc8e4501ad 0x3ba017c02f0096 0x298c26b404b8106 0x19620285c8809f)) (q (w 0x47203bc3ab015d 0x44424c849d089a 0x22e59785628107 0xa7204dc4650765) (w 0x33143ff40ad835e 0xbec16680b681d3 0x11c0ec808105fa 0x1a440b88175008f)))) (q (q (q (w 0x26bc0ae40818cc2 0x1b3c34881fe816f 0x40e14880ae81df 0x2ba08ac1b70fe1) (w 0x98c0fb411d83c2 0x4ce11b80ae823f 0x2ba09bc1ed015d 0x78c057415d83e2)) (q (w 0x5c648c80ae82db 0x2ba0cec275015d 0xa4c05741ab851e 0x6c613d80ae835f) (w 0x2ba0ddc235015d 0xa2c05741c783de 0x75e13880ae8393 0x2ba044c089015d))) (q (q (w 0xa3405741db83ca 0x78e14380ae83c3 0x17720f2c2631551 0x261c05741ed84c6) (w 0x7c65d280ae83df 0x2e9a0fbc765015d 0x12ec05741f984c6 0x81e5ba80ae83ff)) (q (w 0x2ba10ecbfd015d 0x305c05742299516 0x8d662380ae8457 0x2ba11bc901015d) (w 0x310c057423f9952 0x9d628d80ae84e3 0x2ba13dc929015d 0x1fcc05742859a2e)))))) (q (q (q (q (q (w 0xa2e29f80ae850f 0x2ba146ccdd015d 0x3004057428f99a6 0xa4e68380ae8523) (w 0x2ba14ec5d1015d 0x6e405742a18d3a 0xa8e6c480ae8373 0x2ba159c26318d9)) (q (w 0x13ac05742c39c0e 0xb36131879e8593 0x2ba168c719015d 0x11b405742d396be) (w 0xb7625b80ae85af 0x2ba172c71d015d 0x39ec05740498092 0xbce73680ae85d7))) (q (q (w 0x2ba0fec26303f9 0x37f4057430197e6 0xc1667280ae8607 0x2ba188cccd015d) (w 0x131405743238ec2 0x24e04980ae864f 0x2ba195c7cd015d 0x5340574333987a)) (q (w 0xaae15580ae829b 0x2ba19bc90f015d 0x2c5c05743479a12 0x25604a80ae8697) (w 0x2ba1a6c497015d 0x15c40574297852e 0x64e0c980ae869f 0x2ba1a8c387015d)))) (q (q (q (w 0x624057417d82fa 0xd5e20a80ae8313 0x2ba1aec61f015d 0x28405743699b36) (w 0xdb64ad80ae8143 0x2ba1b7c9f5015d 0x52405741cf839e 0x9e613c80ae8293)) (q (w 0x10c21b9ccd1015d 0x754057426384c6 0x7560058036815f 0x18946a9802f0f41) (w 0xbe6a9802f0572 0x1b9417d872313c5 0x112a15cc1d90f86 0x141407684670d4e))) (q (q (w 0x2c04247848b0bce 0x1f0c37486cd0e0a 0x13fa076c68d0d1e 0x27ac017415182a2) (w 0x15e2518056805f 0x1fa21bbc6250f4d 0x14f447743878c4a 0x8440f2439183a2)) (q (w 0x796284821f11de 0x26dc107c20f0eb1 0x117a10fc12905d2 0x383c0b3847901a2) (w 0x6d42d740d189e6 0xb6c1704167836e 0x6de06787c0836b 0xba03cc0791159))))) (q (q (q (q (w 0x189c41f42db8692 0xbc286834705c3 0xb5c206887a8693 0x674148816d0556) (w 0x3e42448c8f0392 0x20fc01783470266 0xeda0e4c34905c2 0xa4401b827d0202)) (q (w 0x145c47980af025a 0x4cc406807d0f42 0x314c678802f0732 0xe64099850d068e) (w 0x21da03ec02f0392 0x8c3d08517015e 0x33c40178399101a 0x7241cc813318a6))) (q (q (w 0xe64317802f00fa 0x1f601780490392 0x1f42868623068d 0x10041ce41c9805e) (w 0x1cc01a85ab1cf2 0x24dc0af82ab05ae 0x2df473b4349805e 0xa1c01b880d0f42)) (q (w 0x50c0a2827d0a52 0x21941a4812d0522 0x188c1a389370266 0xbc0e4807d0c56) (w 0x57c01a82aa8693 0xd246788b030286 0x1f40e4862b126e 0x96c29441c9805e)))) (q (q (q (w 0x22fc2c0830504aa 0x24dc1a3850d0f6e 0x4cc03e81c90c46 0x2844287407d805e) (w 0x2b5c23f84f31c1e 0x7260178143071a 0x604049425b99e2 0x2d5c01740938322)) (q (w 0x24e049802e8323 0x309a1a4c07d1161 0x2d4c1b281f70b36 0xad40174393805e) (w 0xade15b802e856b 0xba1bec37d005d 0x8c40174385870a 0x8ee11d802e8463))) (q (q (w 0xba099c133005d 0x51c01743958cee 0x5160a2802e828f 0xba0a1c143005d) (w 0x4fc017435b86b6 0xe061c0802e827f 0xba09dc13b005d 0xd8c017435f86be)) (q (w 0xd861b0802e86c7 0xba1c6c38d005d 0xb6c113436586ca 0xab616d82ac844f) (w 0xba15ec2bd005d 0x6ec01740ff81fe 0xdfe1bf802e8377 0xba160c2c1005d))))))) (q (q (q (q (q (q (w 0x8bc017435586aa 0xe2e1c5802e845f 0xba1c4c389005d 0xb6c49e435986b2) (w 0xeae361802e8733 0xba1e1ca5b005d 0x7b401743cb95c6 0xf4e50d802e83db)) (q (w 0xba1ebc9f7005d 0x2edc017427384e6 0xf8632a802e87bf 0xba1f4c755005d) (w 0x87401741f783ee 0xfee3b7802e843b 0xba1ffca2b005d 0x4140174237846e))) (q (q (w 0x101e629802e820b 0xba205c9c3005d 0x1ddc01742df85be 0x1056264802e8827) (w 0xba20dc4cf005d 0x1e8c017441d994a 0x108e3e2802e8843 0xba13ac275005d)) (q (w 0x24dc01744258fa2 0xa1e143802e884f 0xba145c28b005d 0xa3401744298fea) (w 0x10ae420802e851b 0xba217c853005d 0x1604017428f851e 0x10ce431802e8863)))) (q (q (q (w 0xba148c291005d 0x353401744358bb6 0x4e616d8138887f 0xba220c71f005d) (w 0x684017444b9ade 0x11364ee802e8343 0xba227c577005d 0x35fc01744518be2)) (q (w 0xa86150802e88ab 0xba22ccdbb005d 0x21b4017445f917e 0xb4e169802e88cf) (w 0xba16bc2d7005d 0x1c6c01744698b1a 0xb96172802e88db 0xba237c86f005d))) (q (q (w 0xbac01740498092 0xbce179802e85d7 0xba239c8f5005d 0xac401740f981f2) (w 0xc0e181802e8563 0xba05cc0b9005d 0xc140174475983a 0x11de743802e860b)) (q (w 0xba191c323005d 0x23cc017447991fa 0x11fe655802e88fb 0xba240ce01005d) (w 0x23540174483920a 0x124e483802e8917 0xba1d8c3b1005d 0x94401744958fba))))) (q (q (q (q (w 0xd0e1a1802e84a3 0xba03ac075005d 0x1224017447188e2 0xf6e1ed802e8913) (w 0xba155c2ab005d 0xd1c01744979272 0x1266644802e868f 0xba1a5c34b005d)) (q (w 0x254017425f84be 0xd361a6802e812b 0xba0fdc1fb005d 0xd3c0174297852e) (w 0x64e0c9802e869f 0xba1a8c351005d 0x2d4c017417d82fa 0x6260c4802e893b))) (q (q (w 0xba253c8b7005d 0x15a401744b18f36 0xda61b4802e8967 0xba05fc0bf005d) (w 0xdb401740a18142 0x12d637b802e86db 0xba04fc09f005d 0x2c401741cf839e)) (q (w 0x99e133802e8163 0x5ba0afc15f005d 0x974017416f85b6 0x326064802e84bb) (w 0xba030c061005d 0x8c017419b8336 0x17e02f802e8047 0xba0b1c163005d)))) (q (q (q (w 0xb6c023402f815e 0x20616d8080808f 0x2be2fb831d1089 0xb6e231835b12c5) (w 0x2cd425482890da9 0x13ec44188688513 0x12de73c82891156 0x1e92199c1e10665)) (q (w 0x39e41448811096e 0x309c223839d0666 0x14c0d985b906b6 0xdc07f81fb092a) (w 0x142c1a481bb05b6 0x188c6b4428980fa 0xa2603e82890973 0x7743a083e7071d))) (q (q (w 0x28240d841dd88ae 0x42e22b83950216 0x51c2e5861d06d9 0x115c3c0810b000a) (w 0x14c14483490a16 0x145c54d410b80fa 0xd9c45a883e8693 0x3cc096817d06c6)) (q (w 0xa9c40687a10692 0x189c311803700a6 0x42e144807d0216 0x7742eb87030b95) (w 0x7763a0878108ae 0x42e03e810b1ad1 0x1d7212dc62704b5 0x69419383550136)))))) (q (q (q (q (q (w 0x125402985f70022 0x1f4037817903f6 0x42c12d81bb01fe 0x6962fb80d68137) (w 0x1f4037825b0136 0x644157409b8216 0x33c420381a484b7 0x1f4037809b04b6)) (q (w 0x18ac061406f8216 0x1be024810b00de 0x1f645882bd00a5 0x26e19d811d08ed) (w 0x1e94455887510d1 0xdc49a895f0952 0x47609980528217 0x36520d2c1331161))) (q (q (w 0x1b3c33083bd1642 0x216c37f873084b7 0x42c40187971102 0x111c01b862504b6) (w 0xa1461382db00e6 0xadc150832b0666 0xd6c1aa81a5072a 0x4cc0dd850b023a)) (q (w 0x1644182428580de 0x1434175835f06ca 0x5840ad80aa8513 0xd2a055c62d072e) (w 0x2ac35984ed0c5a 0x3c1eb819d0422 0x127419680cd0656 0x2ae0af82d308fa)))) (q (q (q (w 0xa2405585910521 0x28428682eb05e6 0x27a20b0c28500de 0x29fc3c740b98172) (w 0x1a8433083a30ff6 0x197c01788348513 0x1b7443888030f2e 0x70414380370512)) (q (w 0x5540d580b9072e 0x514182827d035e 0xc0c1b3812d0286 0xaaa017c35f06ca) (w 0x674114816d084e 0xadc160832b07ee 0x1bc0508161005e 0x586458802f850a))) (q (q (w 0x42c1fc821f0ea1 0x96c2cc815b1cb6 0x1a427b862d029e 0x137431284451682) (w 0xf8426b844708a6 0x1dc02e80370212 0x5f41b38073037a 0x9dc164816d0422)) (q (w 0xfdc0ce8229043a 0x14c15b82c10656 0x284142802f02c2 0x2ac155402f80de) (w 0xa7411f803505ae 0x33c458181430516 0x284099862d185e 0xd404a40a180de))))) (q (q (q (q (w 0x22c4613845d0396 0x2c0c0a1829d02aa 0x2843168c2f19e2 0x21aa017c06f005e) (w 0x1ba03cc88b00f2 0x73a017c02f0c52 0xb5c22f83230a1a 0x4dc18340958266)) (q (w 0xe5c16f81c1069a 0x34c20a835f0172 0x2540a381450522 0x39d4099829308da) (w 0xbe017806f00fa 0x482037c1b70dbd 0x256099834d05be 0x1fec41881131075))) (q (q (w 0xcc423b40a19086 0x26c07f81d70b72 0x3c1c5828c8157 0x6c410682d08173) (w 0x41624e810504ee 0x33ec0b7804b1ae1 0xe5a025c0f30d22 0x29fc26c41138d7e)) (q (w 0x8411b412182e6 0x2bc4e94021803a 0xb941c482a4815f 0x5140a386ac826f) (w 0xda415188c482b7 0x58628381bb005e 0x22e20b6c2d700a5 0x5be406883f07e6)))) (q (q (q (w 0x5f61c483850eb1 0x4cc332813302c1 0x309a0b0c16d0376 0x5841ca81650b56) (w 0x5b40dd8133005e 0x11f407c800e82c3 0x3e0178373093a 0x78419641ab82c2)) (q (w 0x57c01780b9040e 0x18bc0b0847d093a 0x78410340b98356 0x124c24e83f68357) (w 0x2e40b08392835f 0xffc1c5862e8173 0x31ca0dbc16106c6 0x169c014816700ba))) (q (q (w 0xfdc103814d0416 0xadc139809f036e 0x58405c810502da 0xea413a40b9805e) (w 0x17d4422414d86e6 0x59e4a283a082c3 0xd920b6c5f51025 0x95c0a741af835e)) (q (w 0x24940b6803702c2 0x8d4299849f19e2 0xd9c1fb80c906ba 0x3c03980cd018a) (w 0xb5c169849d08fa 0xc040d7819302be 0x3360d2802f0172 0x9f40d8810f1805)))))))) (q (q (q (q (q (q (q (w 0x5f4225838501e6 0xd9c237838905ca 0x53e06d8a50821f 0xe4a0afc31d0529) (w 0x336066817d834a 0x64e22e85110869 0xa840a4802903dd 0x6ec0178355072a)) (q (w 0x47605c80cd023a 0x266c1fa854d0399 0xbb422282690a7a 0x275c01b8109088e) (w 0x27403b84db09ae 0x5741ca813d00ba 0xcac0c48389033a 0x12741b2810507ee))) (q (q (w 0x474180827306c6 0x2e4066862d0c4a 0xd6c0294077805e 0x2e60998077013b) (w 0x17aa066c14319e1 0x24e678801f0126 0x704294838d08cd 0xba08ec13b027e)) (q (w 0x1dc0a38145022a 0x124c10582a4827b 0xa5c03b82910c4e 0x2e40ae81b10052) (w 0x156a0a4c13d005e 0x5741bd81710416 0xdf40ff41af869a 0x36d2089c2550226)))) (q (q (q (w 0x48432b86d510e2 0x44c23386bf06de 0xa40a481af006e 0x4f414b815d0362) (w 0x4b401781430522 0x323a089c0b900ee 0x22c20a4c0f906fa 0x4fc08a41138226)) (q (w 0x7c209fc02f0276 0x16540b841af811a 0x6f60d88029036f 0xa440aa81af02ba) (w 0x44c03b8145028e 0x252089c02f0172 0x60c6cf84550042 0xecc1af810305c6))) (q (q (w 0xd1c647828f0292 0xbc313837301f2 0x2e403b80cd02f2 0x8a2010c8b10226) (w 0x2c0c67881550276 0x1dc08980210c5a 0xfdc1af40218172 0xdcc24480f9029a)) (q (w 0x317c2f44095805e 0x4ac4cd83f50a9a 0x39e427980bd034e 0xd7c2d3862f0c42) (w 0xee412a825915ca 0x14e464783450a7a 0xa400e86bf0416 0x6c40398189006a))))) (q (q (q (q (w 0x1c0ae81650452 0x2e404a8077027a 0x4a205ec02f0042 0x82c29c83450772) (w 0xa400e81950d7e 0x5740d88035004a 0x24c09d813f0452 0xbc03b80bd02f2)) (q (w 0x7605c8021012a 0x24e03b80b90521 0x16c40658303035d 0x2fec16882b70786) (w 0xc04049815501a6 0x2e4010802f003a 0x6f4114402180ee 0x84017800702ba))) (q (q (w 0x7603b80b9003a 0x6cc1e0839b0abd 0x9e41d884830686 0xeac239840b0b72) (w 0xaf416180ff0846 0x72010c1bb038e 0xb0c60640498092 0x5a420a83db005a)) (q (w 0x6ec2838a7b0a6e 0x1240e3813301fe 0x291a016c02f003a 0xc8c0698311051e) (w 0x1240e3802d033a 0x9c2016c02f003a 0xcdc0d9848b036e 0x104c1a881bb0042)))) (q (q (q (w 0xb415e83570756 0x740e380490c4a 0x2f8c3d3401d805e 0x17cc18985f51026) (w 0xb7427b853108f6 0xd1c0d583f7021e 0x175401b8c27011a 0x1cc26a8a4b090a)) (q (w 0x41406282a70b36 0x11f41b281f706c6 0x74311800f093a 0xe5a007c1a5005e) (w 0x51c23381bf0c56 0x863118143028a 0x840a281470381 0x69400e800f0043))) (q (q (w 0x1afc12a8466801f 0xa4092862b054a 0x5740d8819d006a 0x3240d583f6805b) (w 0x18ac16b8cf11606 0x694016800f0726 0x33c2024c02f003a 0xb4007862b023a)) (q (w 0x3e017801d034a 0x69401680210091 0x1272024c02f003a 0x5f402481a5001e) (w 0x740d2802d0042 0x16ac029400f805e 0x6ec2dc81b9184e 0x3c04f801d01fe)))))) (q (q (q (q (q (w 0x1a2c5174021805e 0x153c11585a70be6 0x18ac09b81b9024a 0xe54044805d06c6) (w 0xb6017810506ca 0xfd406c86810481 0x96c09487a117aa 0x2a7c02085230bde)) (q (w 0x111c1df880d07ba 0xa9c63983e113ae 0x7443458109006e 0xe5c5c481c3033a) (w 0x22402e802d034e 0x743158623072a 0xd8c1b28273013e 0xbc010810500e6))) (q (q (w 0x954647402d801e 0xa45dc819d024a 0xd8c082802d02ba 0x86017801d0042) (w 0xbc007809f0139 0x76c0d8402d8042 0xd7c1ca83f700b2 0x7c2020c02f072e)) (q (w 0x9545fd828d028e 0xe64020829103c6 0x8400e862b0c46 0x39da020c00f005a) (w 0x1e82024c6570d2e 0xdc0a180490242 0xd40b885ed15ca 0x8a40d8827d0052)))) (q (q (q (w 0xb4020800702ba 0x18ac3118021025a 0x18ac061802f003a 0x3c04f8495003a) (w 0x3e00e8629005e 0xb5c169841b1711 0x97c13d40219cea 0x26c0ce80210a0e)) (q (w 0x9e4055845f0c46 0x740e384770662 0x11b2010c00f005e 0xcc413c80ab0136) (w 0x3c0e3801d08ee 0x97c1ec402d805e 0x32e41a786ab0052 0x164016818f076e))) (q (q (w 0x16c73a8021025a 0x9f4039833d0626 0xcc413c80ab033a 0x3c0e3801d08ee) (w 0x189c6ee400f805e 0xd040d18d60803b 0xdc080826c8043 0x145c34b816711c2)) (q (w 0x20346e9816f107e 0xd9c1c68cf10f42 0xd82014c223001e 0x7401480c7058a) (w 0x31c23e401d9bba 0x766ee8623003a 0x33c4014c38d01a1 0xb60bc8c2f0016))))) (q (q (q (q (w 0x35a017c22306c9 0x377a01ac5f5005a 0xf469d884502be 0x21aa020c5f50c4a) (w 0x10404380498c4a 0x18b431485f5001e 0x25e2020c00f03b2 0x22b202cc01d0bea)) (q (w 0xddc2fa80410c4a 0x10600e85f500b2 0xd202cc5f501ad 0x7600e80410c5a) (w 0x229a01ac2230939 0x21aa020c8ad0c4a 0xf469d80f31346 0x189402dc5f5001e))) (q (q (w 0x17d41bb800f03b2 0xc7431188b880bb 0x238434b883f074a 0x76402d826b0c4e) (w 0x188c6b84073801e 0x189c418885b1a86 0x1cc0808087006e 0x1e8400781d900b6)) (q (w 0x16e2fa804100ba 0x3cc00780351215 0xd6524803d1a76 0x17631285f5001e) (w 0x100a01ac5f50069 0x1b4c1ea8031012e 0x130401d82e9008a 0x252c3ab80db078a)))) (q (q (q (w 0x19ac0348865030a 0x22e428b815f006e 0x31c31a86230aaa 0xa0413f87cb112a) (w 0x71408f82cb05c2 0x27fc519804103b2 0xd4701800f0c4e 0x17d402081d900ba)) (q (w 0x16c007801d1162 0x17d44b885f50d76 0x743168058803b 0xb2018cddd0c4a) (w 0x7600e80310c4e 0x21c70585a302ed 0x21ac62581d901e6 0x50424840319026))) (q (q (w 0x22b401887a6806b 0x3c2fa803d1a76 0x1242018c01d025a 0x7640bb85a3125e) (w 0xc4312800f114e 0x29fc32d894d01e6 0x1f1c00e812d006e 0x1060188625001e)) (q (w 0x1d5c06d81110935 0x20fc28b81851a3e 0x21942e483cd001e 0x15bc20284d10c46) (w 0x229c0ec826d0446 0x5cc32e86410d72 0x3c53280410202 0xc43128627025a))))))) (q (q (q (q (q (q (w 0xc4307850d003a 0xc645880310492 0x106206823b0ad9 0x128432d85b70e0d) (w 0xd6437081730c42 0x28cc0ab86d3025a 0x20c2bd84ef08a2 0x36c0708757018e)) (q (w 0x179c1f78732808b 0x167c15488d7081e 0x6b44cc8a510cb6 0x3c290804502ea) (w 0x189431385171172 0x11601888b10c1e 0x179c2f284ad0e65 0x26642cf82a91172))) (q (q (w 0x196c46b80f317c6 0x3cc0d685171642 0x189c2908045006e 0x3c312860f0062) (w 0x183c70186271c8a 0x116311800f0c4a 0x19cc0ef8001044d 0xc9412386350cda)) (q (w 0x266449585450406 0x11412440019346 0x58202dcddd008b 0x176022805b0c5a) (w 0x103c25682a90e65 0xc740478be31332 0x2c840d6865b1bbe 0x3c01e803701e6)))) (q (q (q (w 0xc402e86290a42 0x1e9a02dc05b008a 0xc402d805d8466 0x17d4435405b808a) (w 0x3c043804500e7 0xc8416c405b80b6 0x17203bc2f1095e 0x5b4022803100b6)) (q (w 0x18540204031808a 0x41c01b40418796 0x16e0e48406808b 0x2d4406d8d3d076d) (w 0x2ae42ce85bd05ce 0xed4378865b11ae 0xf8c18c830907ca 0x5fc53e84e509c2))) (q (q (w 0x21943e588950a42 0x17645c8e75107e 0x2334363856704b9 0x4b43ab860b061e) (w 0x33140b98d1d01b6 0x7cc02e86dd0cc2 0x21944428def0026 0x121c063842d0f8e)) (q (w 0x7c020800f008a 0x3774018862300b6 0x41c01840458f42 0x20e2fa824280bb) (w 0x33e445983391555 0x22635e86cf0dba 0x23619283710741 0xaec0468b51083d))))) (q (q (q (q (w 0x33140b980eb0262 0x4c04486a10cc2 0x37bc453877d085a 0x1f1c43288b910ee) (w 0x10441f88950f96 0xc473a800f00b6 0x3774041805d008a 0x372020c8b10f42)) (q (w 0x102022c66102b2 0xf44031405d8c52 0xbfc4e383a080c7 0x20e0da827f0502) (w 0x582044c6970daa 0x189401e408d9cea 0x178c3e485e6811f 0xb9c32d859d11ae))) (q (q (w 0x24e04383cf02ea 0xc3402a88e307c9 0x1a418784610626 0x166429e85490a62) (w 0x7d421b843b0872 0x1b244d78783080a 0x8c423f85790882 0x23fc2c284810fb2)) (q (w 0x1cec04980db01c6 0x21c290827d0506 0x22843eb8037011a 0x23c2fa8ddb1116) (w 0x24e3128ddf001e 0x14f42988d3d00a9 0x11fc2bc82990b32 0x2fd42c284810fb2)))) (q (q (q (w 0x38c59a88ff086e 0x436e870d01b6 0x22844458093008a 0xbd42fa8ddf0fae) (w 0x2342ae80870a42 0x3c04780370c4a 0xaec336804c8003 0x6a41408b51169a)) (q (w 0x17400088b0808b 0x189403980310082 0x39d447240018082 0x13602080310bea) (w 0xde202ac6251181 0xe7a039ccc5129e 0x178c45983250892 0x10e446b894d0bce))) (q (q (w 0xf4467c8a6f0d6e 0x16e401383f0811b 0x1c47458437014a 0x4b40a1835b14ba) (w 0x1c00288cd0ade 0x22ca003c03301f6 0x23435b859d129a 0x9fc003840519f2)) (q (w 0x249a003c08704fa 0x1724001840504c2 0x3ac003841f0d7a 0xf441a988ff00e6) (w 0xf469d8ddb00f2 0x189445687d71142 0x143423f855d00ce 0x33c009800f010e)))))) (q (q (q (q (q (w 0x124312888b00aa 0x402e80410062 0x18a000c8b1009a 0x17d400040038166) (w 0xb2000c041070e 0x50c0144007819a 0x5e43138cf11542 0xa7c08c40138016)) (q (w 0x35415a81c103a2 0x2fc62689c50792 0xe0c06482a70446 0x6441c08143010e) (w 0x21ac39d875d0932 0x4c422801f104a 0x9340c381810316 0x244079800b02f2))) (q (q (w 0x17d4007800103aa 0x1e00380008027 0x22c400083ed0025 0x400380588027) (w 0x4e009862d000f 0x50c31385f5179d 0x9e0008013003a 0x4c00e80cd0001)) (q (w 0x39d40034001804e 0x30c400340018002 0x1ac3a640018002 0xf4401a400799d2) (w 0x200c08687448027 0x86a00eca5110e6 0x8a013c509010a 0x12c07440298002)))) (q (q (q (w 0xf3424786cf0cc2 0x1c3c2c581f903a2 0xdc000800f0a12 0x20346e98294805b) (w 0x30bc4cd87a10f8e 0x33142f488688063 0x1b3c4a986610e0a 0x8b429e83cd091e)) (q (w 0x11d400481eb11de 0x1424387802d0856 0xdc1fa854d0062 0x266c000800f0052) (w 0x9a018cc2f0c46 0x18940184027822e 0x3840ec894a8063 0x1e3c3fd88311076))) (q (q (w 0x149430540358e92 0x142403a8611022a 0x229a01ec0010c4a 0x22143ab887706a6) (w 0x30bc01187a10f8e 0x10600082b1001e 0x5cc06d812d08f1 0x4158800f198a)) (q (w 0x4158800f010e 0x189401e80408093 0x222018c6230062 0x203459089990cae) (w 0x1d5c44a87cb1176 0xdc3e3888510ca 0xc6c3ff404187ea 0x2a24020404b8e9a))))) (q (q (q (q (w 0x1c3c018800f107e 0x18a46178001004e 0x30bc020883e809b 0x1560e9865a8083) (w 0x1fec418884302c6 0x1dea02cc0010e1e 0x6c1e080090a96 0x6e284847f0d82)) (q (w 0x21743dc80150e99 0x21c35086610c9a 0x123417386cf00f6 0x10402c801b088e) (w 0x1344cd854d005a 0x1c3c018800f185e 0x401383f5006e 0x22e40e9880c802b))) (q (q (w 0x40078cc50cb6 0x1cfc18d878a8083 0x91431e81b4809b 0x195c4d3890b0daa) (w 0xc7c18b80e103b2 0x2fac41d80350cf2 0x1fec4188749108a 0x1e3c3d98837106a)) (q (w 0x20c4564035985e 0x2f1c0ec8753111a 0x1a5c04389991296 0x16666286570daa) (w 0x200c3a280831025 0x1b540d48059100a 0x197432b86410d2e 0x1660438999198a)))) (q (q (q (w 0x12840a1824b0e79 0x1d443ae88010a6a 0x26406d800101c2 0x17600780590002) (w 0x1b8c37a89cd0a29 0x1a5c1d089c70c0e 0x1f0c14086ed0e1a 0x38417d8e590102)) (q (w 0x1ffc674886110d6 0x21743dc885b0e9a 0x3c2ae800100ba 0xbec3e1808880bb) (w 0x140c2314063928e 0xbdc22b82a70572 0x1e1400080890f86 0x3c0ec87a70f32))) (q (q (w 0x6d403f82be80cf 0x1a7c470893304d6 0x39403383a50d2e 0x1e9c0ec806301be) (w 0x1e4c3cb878b0f3a 0x1743c287990e7e 0x18a420c405d801e 0xd4617802900ba)) (q (w 0x1760078031002a 0x59c36e86091475 0x33a4430886b0102 0x16442d874d0ffe) (w 0x18a033c00f0002 0x1e2c3ce87a703b2 0x1e6439f87930f2e 0x18e00780670f0a))))))))) (q (q (q (q (q (q (q (w 0x3c18d80130ea5 0x4e503894d0c7e 0x200c3a2810d1011 0x3c662865b0026) (w 0x18c025804d0027 0xd402e803707ea 0x54018800f185e 0x10c5f0817a802b)) (q (w 0x99c0f482ef14ea 0x1c5454a842300be 0x14244a18421085e 0x127a01ac001057a) (w 0x65c3da80438916 0x20cc166849708ae 0x3c00082b106a6 0x20d43a48beb1076))) (q (q (w 0x5401a800f0f1e 0x222026cc2f0062 0x50c3b9873d0eea 0xe841d2836708e6) (w 0x6a432b869714a6 0x21c024865d0c82 0x17600780010562 0xe5c13682230161)) (q (w 0x17c0e281c303a2 0x3c00081ed0846 0x17c189805c80bf 0x21c024865d0c82) (w 0x3c00082b10336 0x824021405d806a 0x18a43d28457019e 0x1e5c01a80010f42)))) (q (q (q (w 0x12ac0b58cb48087 0x17c021879480bf 0x1e5c39f80010336 0x54617804d00ba) (w 0x188c4cd40158062 0xc602982a705f2 0x196c31f80e1002a 0x20c43fd878f0b2e)) (q (w 0x10e617800f0e92 0x10c026c5f71089 0x262021c015107a 0x14c10b82a7029e) (w 0x21c311899b00bb 0x17e1008001001e 0x188c4cd86250081 0x5402f83f50402))) (q (q (w 0xc6c02e405f985e 0x3c04383bd074e 0x2c6202ec56b0002 0x4b429a896308d2) (w 0x30bc00a805c80c7 0x1f8a02ec05f0086 0xef400c83a7054e 0xdc007856b010e)) (q (w 0x10c00a805f00ba 0x33144aa803080bb 0x115c65f4031801e 0x142c36d803101b6) (w 0x188c000801500ba 0xc60008099185e 0x12c07080631a3d 0xc43a687ff19d2))))) (q (q (q (q (w 0x30bc00780150002 0xe9a018c05d0086 0xe9a02cc0590636 0x264007805901c2) (w 0x54018856b0002 0xc602e8043185e 0x4c00c82a70039 0xfd401b800f010e)) (q (w 0x1f0c03d82148027 0x36400382950d1e 0x1d343ff8ce90096 0xfd4009885d0f72) (w 0x3c02e8031006e 0x1e0218c2f002a 0x4e00086250045 0x54003860f1b29))) (q (q (w 0x17a2003c01500fa 0x1a4438282fb0722 0xf3474186cf12a6 0x5625585091996) (w 0x6cc0348d250b71 0x10cc34c84090462 0x18402783df07d2 0x28a00ec0010a12)) (q (w 0x6607380190c26 0x262a018c627000d 0xc841e680151a32 0x1424387800f1996) (w 0x22e43ab880d0002 0x9c01b83f50a9a 0x39d4000862b0c5a 0x18ac0034015800e)))) (q (q (q (w 0x8e3168022804f 0x200a021c001000e 0x1ffc3a2880906a6 0x18144e6404b968a) (w 0x22ac46b86d51b96 0x196c32b88ad1102 0x372a027cd1d1b8a 0x1dc04086050dba)) (q (w 0x2184434885b10d6 0x3c000804f19d2 0x1d4c0398750809f 0x3c027874d0eb6) (w 0x3a0a027c0071cea 0x1e743d2879701de 0x3c027873f18c6 0x12c3c5404f8062))) (q (q (w 0xfd4013854d009e 0x39d40078043006e 0x22b200ac015000e 0x4011404b8c1a) (w 0x196c19081d28047 0xfd459087571172 0x3c0438043006e 0x1c31680271cea)) (q (w 0x54018856b0002 0x1c3168e75101a 0x10e003862d0f42 0x774190801910f9) (w 0x4bc1d380bb0bee 0x1b473a850b0002 0x5401883bd000e 0x1c73a80270086)))))) (q (q (q (q (q (w 0x6611783fe802b 0x1e003826f0029 0x118c08b841d0729 0x56000850908ae) (w 0x350c4cc808719d1 0x2c8446889e2804f 0x1e843e3892f114e 0x10e16a886a8063)) (q (w 0x141412283151629 0x81448589a31296 0x225401880f31642 0x1f1c3e588651ba6) (w 0x3c00087a1107e 0x13e27884b48063 0x115c132841d0479 0x166000800710b2))) (q (q (w 0x20c442180731075 0x9c0f385e680bb 0xc7425482571ad6 0x21c0d683cf1156) (w 0x3cc662865b11ae 0x252c02b848e804f 0x9c0ec83d10a56 0x42c22382cf0872)) (q (w 0x331432d894d140e 0xdc079800f010e 0x13f436c83ea804f 0xc0b940579a8a) (w 0x1b7436a86610d6a 0x17e11289d48007 0x36cc699815117bd 0x352444a88bb1cee)))) (q (q (q (w 0x1b543e58885107e 0x196432b86530d2e 0x50c406801f14fe 0x4387801d025a) (w 0x18e02c80370c46 0x13f2023c04714fd 0x19e30489c7082e 0x203401b855d0061)) (q (w 0x69a02cc06300b2 0x8642218129014e 0x7ac4778ac90e26 0x1c400485251772) (w 0x11d4532842b022a 0x79404580750866 0x40078509002a 0x16e317805b000e))) (q (q (w 0xa44068031006d 0xc62ae805900b6 0xb417384470035 0x2fac42184a9005b) (w 0x4387800f106a 0xf341634059806e 0x114c4a6849100d2 0x3314167865b088e)) (q (w 0x1424569800f010e 0x12a402b405b8002 0xc2425184fc80af 0x1b5403386930776) (w 0xf3c21c82050cae 0x21a44608087198a 0x18e079889d0fa6 0x93c1e686cf091d))))) (q (q (q (q (w 0x3cc18e84a90c66 0x21a4031805a80cf 0x18a4312800f00ce 0x16e07980010a12) (w 0x222468c80551641 0x3cc02c805b0cbe 0x43878625001e 0xc43148015006e)) (q (w 0x4016870e80ab 0xc94022402d806e 0x1b7402b8645083e 0x1162022cb3514ba) (w 0x84c0344059881a 0x226400d803308a6 0x10dc21e872500b2 0xb407580f1008a))) (q (q (w 0x1ffc5a2895f1026 0x20143fd88031022 0x2b4c01b80550f56 0x142400a808b0866) (w 0x400785210e1e 0xc43148625000e 0x346404380428037 0x166413e892717d6)) (q (w 0xf1c2eb81c50ab2 0xd6c552801f0b62 0x44409681430446 0x24ec19f80b70942) (w 0x3f454c85870a6a 0x422b81231132 0x109c3148625000e 0x15c434401f801e)))) (q (q (q (w 0x174013886b1ae2 0xdc00780f3073a 0x18f413f805e804f 0xca419289c7057e) (w 0x3c400180570332 0x2d14409807301d6 0x200c40887ff1012 0x9c3d588050ff6)) (q (w 0x18942ae801f006e 0xc4314801b001e 0x92c0a1875e8007 0x226407e845b0a6a) (w 0x15c01b84570246 0x11ac3cb87a50f4e 0x6c21380030f1e 0x18a431280070002))) (q (q (w 0x3ec29440038062 0xaf400386230a5e 0xcbc004401b8002 0xf403784b10ae6) (w 0x400d862f094e 0x1243d2401b800e 0x1a5c1ce80570cae 0x15642cc80170822)) (q (w 0x13442128a750782 0x2dc2b68255006e 0x94411885790852 0xc4c1978479191e) (w 0x12c407d8573089e 0x18a444c819b006a 0x10c424b801b0c4a 0xe00380010006))))))) (q (q (q (q (q (q (w 0x19fc31f8643008d 0x3cc000800f0cf6 0x6e18e8cf2802f 0xc00fc6250185) (w 0x33c40a1801c804f 0x763148003004e 0x2b2401d802b043d 0x1a6430880690396)) (q (w 0x1c0a1804f00b2 0x14245818cf102f2 0x4001800b0116 0x18a4061400b803a) (w 0x88c546401d8006 0x1ba41368cf91602 0x1b3c36586450d72 0x75439080a117d6))) (q (q (w 0x3c001809103b2 0x20d4005811b003a 0x129409c402b8006 0x9b4247849100a2) (w 0x34641e88cf91cbe 0x1ae432186cd0e42 0x33ec346868f0c82 0x2f1c00e83750cbe)) (q (w 0xac0c6800b0236 0x33c40a5800f01e6 0xc0ea80910002 0x764017826c8017) (w 0x16ca015c2a7001e 0x2c042db84470a06 0x253450385e7126a 0xb6000800f11ae)))) (q (q (q (w 0xab438285bf0bcd 0xaec58086850dca 0xbe000800f015a 0x19ec017807f0055) (w 0xa9c05a80f5005a 0x318c076891d05f6 0x33c42ae81430e42 0x1e3c3c2802701ae)) (q (w 0x4387879d03b2 0x12a4235800f0122 0xc0ea801d06ea 0x6ca005c00b0f2e) (w 0x7600380f701f6 0xeac1858135041d 0x2c411d8231003a 0x2c0038001057a))) (q (q (w 0x12e2001c00319e2 0x102005c0030c52 0xdc07988650a2e 0x76406800b0052) (w 0x14dc1e6806518e5 0x1ae417e81d10a72 0x331432d865d0c7e 0x189400e4027854e)) (q (w 0x51c19a8026803b 0x36c07e80110ad6 0x4003800f042e 0x4ba008c1fb00a6) (w 0x21c2b54027815e 0x4401b802717c6 0xc0078053054e 0xc1de801d0016))))) (q (q (q (q (w 0x255c6624011803a 0x7400d8a50803b 0x17441a401b810e 0x80200ec0f3001e) (w 0x3c02982a70036 0x4c01b801d01e6 0x92400580110006 0x6e026883c8027)) (q (w 0x9c039805710d5 0x3cc09780bb0096 0xdc1de800f0036 0x142c000801303ba) (w 0x2e00580110006 0x2c30780031b29 0x101a005c00300fa 0x50c279836b0566))) (q (q (w 0x33c400784f9071a 0x460058b030006 0x446ca801f0015 0x2e31380038006) (w 0xeb413185470151 0x1c0d181290682 0x3c000862d03ca 0x385a008c0031cea)) (q (w 0xa9c202812d130a 0x11943b8825307a6 0x4a417483130682 0x18b40f2870f000e) (w 0x2ee4008872d1cea 0xc00085090a4a 0x114c3dd4013801e 0x49c06085af0b5a)))) (q (q (q (w 0x1c000819f075e 0x8c40c8401b8006 0x4a400984651b3e 0x2ee40088e790036) (w 0xfc04581e50a4a 0x18400a862b0866 0x39d4003800f0a12 0x4001862d0016)) (q (w 0x4e31580028023 0x40a384710019 0x2c6b4400d8006 0x4600880030c5a) (w 0xe40108381139d 0x6400681530706 0x42401f814708e2 0xc0d18e750002))) (q (q (w 0x8c001400d800e 0xb040c983fa802b 0xff42a940198002 0x7f401282210252) (w 0xc73a8007001e 0x6c0d08c2c8037 0xcc23280090536 0x1c00181a3000a)) (q (w 0x1400c800c800b 0xc00083d308e2 0xa9c54d880c8013 0x1134118835f0626) (w 0xdc00381a306fe 0x240a006c0031cea 0x21c5a28861002e 0xecc111827d124e)))))) (q (q (q (w 0x1194002837d0912 0x1c0d1800f0002 0x1ca000c0031cea 0x10fc3e086df01e6) (w 0x34000815b0f5a 0xc73a8037001e 0x240a38145025a 0x2c0088013002a)) (q (w 0x6001862d0f42 0x2c0048143055d 0x400a80110026 0x2c6b480030c5a) (w 0x13fa000c0030c5a 0x195c36a877d09ce 0x1459087a0800b 0x100443040058e5a))) (q (q (w 0xe040a184470966 0x1cb400280f3096e 0x3c00088851cf2 0x203400880031cea) (w 0x4c00580790f42 0x39d40008029006e 0x221411c80110006 0x1862d0002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h56 h59 h61 h79 h95 h97 h103 h109 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569662 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4039,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z317,(R Z4135 u112 112),Z317,Z317⟩,Z1187,(R u98 Z2160 98),Z3543⟩,⟨Z554,Z1370,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨Z781,Z1529,Z2800,Z3959⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,(R u98 Z1938 98),(R Z3228 u125 125)⟩,⟨⟨Z400,Z4151,Z400,Z400⟩,Z1230,Z2223,Z3619⟩,⟨Z612,Z1404,Z2594,(R Z3897 u79 79)⟩,⟨Z817,(R (R Z1629 u31 31) u64 64),Z2922,(R (R Z3977 u56 56) u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4076,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,Z2056,Z3335⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,Z2258,Z3703⟩,⟨(R u109 Z653 109),Z1437,Z2656,Z3921⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2981,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4108 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2117,Z3467⟩,⟨Z518,(R u82 Z1319 82),Z2342,Z3773⟩,⟨Z717,(R (R Z1496 u95 95) u125 125),Z2732,Z3941⟩,⟨Z948,Z1799,Z3091,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u109 Z1886 109),(R u61 Z3187 61)⟩,⟨⟨Z329,(R Z4139 u112 112),Z329,Z329⟩,Z1212,Z2174,Z3572⟩,⟨(R Z564 u79 79),(R (R Z1389 u95 95) u123 123),Z2525,Z3861⟩,⟨Z785,Z1534,Z2805,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u98 Z1948 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,Z1239,Z2229,Z3635⟩,⟨Z616,Z1412,(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨(R u18 (R u1 Z833 1) 18),(R u128 Z1647 128),Z2948,Z3982⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2067,Z3434⟩,⟨(R u65 Z449 65),Z1287,(R Z2275 u112 112),Z3719⟩,⟨(R Z665 u79 79),Z1447,Z2679,Z3925⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2995,Z4008⟩⟩,⟨⟨⟨Z282,(R Z4112 u103 103),Z282,Z282⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3495⟩,⟨Z524,(R u82 Z1328 82),(R Z2354 u45 45),Z3789⟩,⟨Z721,Z1501,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨Z952,(R u34 Z1810 34),(R (R Z3096 u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4048,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),Z1905,(R u128 Z3215 128)⟩,⟨⟨Z382,Z4143,Z382,Z382⟩,Z1216,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z792,Z1540,(R u128 Z2900 128),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4067 u103 103),Z139,Z139⟩,Z1058,(R (R Z1982 u47 47) u55 55),Z3317⟩,⟨⟨(R u1 Z411 1),Z4159,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1264,Z2235,Z3665⟩,⟨Z620,Z1424,Z2624,(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u128 Z1652 128),(R (R Z2961 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4095 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),Z2094,Z3449⟩,⟨Z486,(R u18 Z1297 18),(R u109 Z2320 109),Z3745⟩,⟨Z694,(R u61 Z1466 61),Z2692,(R Z3931 u112 112)⟩,⟨Z917,Z1763,Z3012,Z4012⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1167,(R u34 Z2135 34),Z3505⟩,⟨Z530,(R u82 Z1334 82),(R u109 Z2364 109),Z3794⟩,⟨(R (R Z747 u31 31) u47 47),Z1512,Z2753,Z3950⟩,⟨Z962,(R u98 Z1826 98),Z3117,(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4053 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R u34 Z1918 34),(R u128 Z3219 128)⟩,⟨⟨Z389,Z4147,Z389,Z389⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z601,Z1399,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨Z796,Z1606,(R Z2908 u119 119),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,Z1065,Z2013,Z3325⟩,⟨⟨(R u1 Z424 1),(R Z4163 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,Z2242,Z3684⟩,⟨(R Z643 u45 45),Z1428,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1668 1) 34),Z2966,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4103 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),(R u109 Z2103 109),Z3462⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),(R (R u109 Z2327 109) u125 125),Z3762⟩,⟨Z705,Z1481,Z2697,Z3937⟩,⟨Z935,Z1792,Z3071,Z4016⟩⟩,⟨⟨⟨Z310,Z4121,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3536⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2446,Z3823⟩,⟨Z777,Z1516,Z2783,Z3955⟩,⟨Z966,(R u98 Z1836 98),(R u63 (R u61 Z3128 61) 63),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4041 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),Z1850,Z3177⟩,⟨⟨Z318,(R Z4136 u112 112),Z318,Z318⟩,Z1190,(R u98 Z2161 98),Z3559⟩,⟨Z558,Z1375,Z2488,Z3854⟩,⟨Z782,Z1530,Z2801,Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u98 Z1942 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,Z1231,Z2224,Z3620⟩,⟨Z613,Z1406,Z2597,Z3900⟩,⟨Z820,(R (R Z1630 u31 31) u64 64),(R u61 Z2931 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R (R Z2058 u103 103) u112 112),Z3337⟩,⟨(R u65 Z443 65),Z1282,Z2259,Z3704⟩,⟨(R u109 Z654 109),Z1440,(R Z2670 u56 56),Z3922⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2990,Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4109 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u34 Z2119 34),Z3488⟩,⟨Z519,(R u82 Z1322 82),Z2343,Z3774⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),Z2733,Z3942⟩,⟨Z949,(R u34 Z1800 34),(R (R Z3092 u59 59) u64 64),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u109 Z1887 109),Z3196⟩,⟨⟨Z332,(R Z4140 u112 112),Z332,Z332⟩,Z1213,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),(R Z2537 u97 97),Z3863⟩,⟨Z786,Z1535,(R u128 Z2896 128),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u98 Z1949 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,Z1248,Z2230,Z3637⟩,⟨Z617,Z1413,(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u128 Z1648 128),Z2958,Z3983⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4085 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1088 18),(R Z2089 u45 45),Z3437⟩,⟨(R u65 Z450 65),Z1288,(R u109 Z2307 109),Z3721⟩,⟨Z671,(R u61 Z1454 61),Z2680,Z3926⟩,⟨(R u82 Z912 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2997,(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z287,(R Z4113 u103 103),Z287,Z287⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3496⟩,⟨Z525,(R u82 Z1329 82),(R u109 Z2361 109),Z3791⟩,⟨Z723,Z1503,(R (R Z2748 u119 119) u125 125),Z3946⟩,⟨Z953,(R u34 Z1811 34),(R u128 Z3110 128),Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R u82 Z1000 82),(R u34 Z1906 34),(R u128 Z3216 128)⟩,⟨⟨Z383,Z4144,Z383,Z383⟩,Z1217,Z2200,Z3602⟩,⟨Z594,Z1394,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z793,Z1542,(R u128 Z2902 128),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z172,Z4068,Z172,Z172⟩,Z1059,(R (R Z1983 u47 47) u55 55),Z3318⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,Z2236,Z3670⟩,⟨Z621,Z1425,Z2636,Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1653 u95 95),(R Z2963 u125 125),Z3987⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4097,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),(R u109 Z2096 109),Z3452⟩,⟨Z489,(R u18 Z1299 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3756⟩,⟨Z695,(R u61 Z1467 61),Z2694,Z3934⟩,⟨Z922,Z1780,Z3015,Z4013⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R Z1176 u95 95),(R u98 Z2145 98),Z3517⟩,⟨Z531,Z1337,(R u109 Z2365 109),Z3799⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,(R Z2776 u56 56),(R Z3952 u112 112)⟩,⟨Z963,(R u98 Z1827 98),(R Z3121 u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),(R u98 Z1932 98),Z3220⟩,⟨⟨Z391,Z4148,Z391,Z391⟩,Z1225,(R Z2220 u123 123),Z3616⟩,⟨Z605,Z1400,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z797,Z1617,Z2912,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,Z1069,Z2016,Z3327⟩,⟨⟨(R u1 Z426 1),(R Z4164 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2252,Z3686⟩,⟨Z650,Z1429,(R (R Z2646 u119 119) u123 123),Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),Z2968,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4105 u103 103) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2106,Z3463⟩,⟨Z512,(R u18 Z1306 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3763⟩,⟨Z713,Z1490,Z2699,Z3938⟩,⟨Z938,(R (R Z1793 u97 97) u103 103),Z3085,Z4017⟩⟩,⟨⟨⟨Z314,Z4122,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3539⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨Z778,Z1525,Z2787,Z3956⟩,⟨Z967,(R u98 Z1837 98),(R u63 (R u61 Z3135 61) 63),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1852,(R u61 Z3183 61)⟩,⟨⟨Z319,(R (R Z4137 u56 56) u112 112),Z319,Z319⟩,Z1210,(R u98 Z2163 98),Z3560⟩,⟨(R Z559 u79 79),Z1381,Z2511,Z3858⟩,⟨Z783,Z1532,Z2802,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1026,(R u98 Z1943 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,Z1234,Z2226,Z3632⟩,⟨Z614,Z1407,Z2604,Z3901⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1631 u31 31) u64 64),Z2932,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z194,Z4078,Z194,Z194⟩,(R u18 Z1077 18),(R (R Z2059 u103 103) u112 112),Z3339⟩,⟨(R u65 Z446 65),Z1285,Z2269,Z3706⟩,⟨(R u109 Z663 109),Z1442,(R Z2673 u56 56),Z3923⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2992,Z4006⟩⟩,⟨⟨⟨Z275,(R (R Z4110 u56 56) u103 103),Z275,Z275⟩,Z1135,(R u34 Z2122 34),Z3489⟩,⟨Z520,(R u82 Z1323 82),Z2344,Z3784⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2736,Z3943⟩,⟨Z950,(R u34 Z1801 34),(R (R Z3093 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4046 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u109 Z1898 109),(R Z3203 u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4141,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3577⟩,⟨Z588,(R Z1391 u123 123),(R Z2538 u97 97),Z3864⟩,⟨Z787,Z1536,Z2898,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z1965,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,Z1260,Z2231,Z3639⟩,⟨Z618,Z1421,(R (R Z2620 u55 55) u59 59),(R Z3906 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u128 Z1650 128),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u109 Z2091 109),Z3439⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u109 Z2309 109),Z3722⟩,⟨Z677,(R u61 Z1456 61),Z2681,(R Z3928 u103 103)⟩,⟨(R u82 Z914 82),Z1746,Z2998,(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z288,(R Z4115 u112 112),Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3498⟩,⟨Z528,(R u82 Z1331 82),(R u109 Z2362 109),Z3792⟩,⟨Z735,Z1504,(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨Z960,(R u34 Z1812 34),(R u128 Z3114 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),(R u34 Z1910 34),(R u128 Z3217 128)⟩,⟨⟨Z386,(R Z4145 u56 56),Z386,Z386⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨Z595,Z1395,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z794,Z1547,(R u128 Z2903 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z174,(R Z4070 u112 112),Z174,Z174⟩,Z1063,(R (R Z1984 u47 47) u55 55),Z3321⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,Z2240,Z3680⟩,⟨Z630,Z1426,(R (R Z2641 u119 119) u123 123),(R Z3914 u56 56)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2964 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4099,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),(R u109 Z2097 109),Z3458⟩,⟨Z497,(R u18 Z1302 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3758⟩,⟨Z703,Z1478,Z2695,Z3935⟩,⟨Z924,Z1781,Z3016,Z4014⟩⟩,⟨⟨⟨Z308,Z4119,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3524⟩,⟨Z532,Z1341,Z2374,Z3800⟩,⟨(R (R Z749 u31 31) u47 47),Z1514,Z2781,Z3953⟩,⟨Z964,(R u98 Z1828 98),(R u63 (R u61 Z3125 61) 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4056 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),(R u98 Z1936 98),Z3222⟩,⟨⟨Z395,Z4149,Z395,Z395⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z606,Z1401,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨Z814,Z1623,(R u61 Z2918 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z186,Z4074,Z186,Z186⟩,Z1070,Z2020,Z3328⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1274,Z2253,Z3688⟩,⟨(R u109 Z651 109),Z1430,Z2647,Z3918⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z2969,Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4106 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),(R u109 Z2109 109),Z3464⟩,⟨Z513,(R u18 Z1308 18),Z2329,Z3764⟩,⟨Z714,(R Z1494 u95 95),Z2700,Z3939⟩,⟨Z940,(R (R Z1794 u97 97) u103 103),Z3086,Z4018⟩⟩,⟨⟨⟨Z315,Z4123,Z315,Z315⟩,Z1182,(R u98 Z2157 98),Z3540⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3842⟩,⟨Z779,Z1527,Z2788,(R Z3957 u56 56)⟩,⟨Z969,(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R Z1877 u45 45),(R u61 Z3184 61)⟩,⟨⟨Z320,(R Z4138 u112 112),Z320,Z320⟩,Z1211,Z2170,Z3561⟩,⟨(R Z560 u79 79),(R Z1388 u95 95),Z2513,Z3860⟩,⟨Z784,Z1533,Z2804,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4061 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,(R u98 Z1944 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z403,(R Z4154 u56 56),Z403,Z403⟩,Z1235,Z2228,Z3633⟩,⟨Z615,Z1411,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R (R Z827 u79 79) u112 112),(R u128 Z1645 128),Z2947,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4079 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2064,Z3341⟩,⟨(R u65 Z447 65),Z1286,(R Z2270 u112 112),Z3716⟩,⟨(R u109 Z664 109),Z1446,Z2678,Z3924⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2994,Z4007⟩⟩,⟨⟨⟨Z281,(R Z4111 u103 103),Z281,Z281⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3493⟩,⟨Z522,(R u82 Z1325 82),Z2345,Z3787⟩,⟨Z720,Z1500,Z2745,Z3944⟩,⟨Z951,(R u34 Z1802 34),(R (R Z3094 u59 59) u64 64),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R (R Z1901 u97 97) u103 103),(R u128 Z3214 128)⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,Z1215,(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),(R Z2539 u97 97),Z3865⟩,⟨Z789,Z1538,(R u128 Z2899 128),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R (R Z1979 u47 47) u55 55),(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u1 Z408 1),(R Z4158 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,Z2233,Z3641⟩,⟨Z619,Z1423,Z2623,Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),(R u128 Z1651 128),(R (R Z2960 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4093,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),Z2093,Z3445⟩,⟨Z455,(R u18 Z1293 18),(R u109 Z2311 109),Z3724⟩,⟨Z690,(R u61 Z1457 61),Z2682,Z3929⟩,⟨(R u82 (R Z916 u66 66) 82),Z1751,Z3001,Z4011⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,(R u34 Z2134 34),Z3500⟩,⟨Z529,(R u82 Z1332 82),(R u109 Z2363 109),Z3793⟩,⟨(R Z745 u31 31),Z1510,(R (R Z2752 u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z961,(R u34 Z1813 34),(R u128 Z3115 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R u34 Z1916 34),(R u128 Z3218 128)⟩,⟨⟨Z388,(R Z4146 u56 56),Z388,Z388⟩,Z1222,(R Z2218 u111 111),Z3614⟩,⟨Z599,Z1397,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z795,Z1552,(R u128 Z2905 128),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z176,Z4071,Z176,Z176⟩,Z1064,Z2011,Z3324⟩,⟨⟨(R u1 Z423 1),(R Z4162 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,Z2241,Z3683⟩,⟨Z632,Z1427,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2965,Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),(R u109 Z2102 109),Z3460⟩,⟨Z498,(R u18 Z1303 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3760⟩,⟨Z704,Z1479,Z2696,(R Z3936 u56 56)⟩,⟨Z926,Z1782,Z3017,Z4015⟩⟩,⟨⟨⟨Z309,(R Z4120 u56 56),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3525⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3816⟩,⟨(R (R Z750 u31 31) u47 47),Z1515,Z2782,Z3954⟩,⟨Z965,(R u98 Z1829 98),(R u63 (R u61 Z3126 61) 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1012 82),(R u98 Z1937 98),Z3223⟩,⟨⟨Z399,Z4150,Z399,Z399⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z607,Z1402,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z815,(R (R Z1628 u31 31) u64 64),(R u61 Z2919 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z4075 u56 56),Z187,Z187⟩,Z1072,Z2053,Z3333⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1277,Z2257,Z3697⟩,⟨Z652,Z1432,Z2655,(R Z3919 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),Z2978,Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4107 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3465⟩,⟨Z515,(R u82 Z1316 82),Z2341,Z3765⟩,⟨Z716,(R (R Z1495 u95 95) u125 125),Z2706,(R Z3940 u79 79)⟩,⟨Z941,(R (R Z1795 u97 97) u103 103),Z3087,Z4019⟩⟩,⟨⟨⟨Z316,(R Z4134 u112 112),Z316,Z316⟩,Z1184,(R u98 Z2158 98),Z3542⟩,⟨Z548,Z1369,(R (R Z2459 u47 47) u64 64),Z3847⟩,⟨Z780,Z1528,Z2789,Z3958⟩,⟨Z970,(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63),(R Z4038 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
