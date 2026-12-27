import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2554531 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 3547567) (lf 141838208024582)) (node (lf 6107144219) (lf 925777) (lf 126454307012636) (lf 6107144219)) (node (lf 58827831877675) (lf 15504007335) (lf 58827831877675) (lf 58827831877675)) (node (lf 32439284441139) (lf 13872528070710125068344) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 2885902347) (lf 35738221944865) (lf 3490139) (lf 2885902347)) (node (lf 2214813711) (lf 6241820755) (lf 131953878499386) (lf 2214813711)) (node (lf 4094009387) (lf 1630362445917274154) (lf 4094009387) (lf 4094009387)) (node (lf 7852171315) (lf 3285391) (lf 7852171315) (lf 7852171315))) (node (node (lf 14027071631) (lf 5839069255) (lf 3342701) (lf 14027071631)) (node (lf 1482921) (lf 8120901657) (lf 1785946) (lf 1482921)) (node (lf 1360113478899384334) (lf 13577380161132188794928) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 66524279136309) (lf 3178789) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 1237015) (lf 7315628109) (lf 3383707) (lf 1237015)) (node (lf 1384489) (lf 6241869853) (lf 1384489) (lf 1384489)) (node (lf 11216124826914795126824) (lf 66528306159701) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136902151184553) (lf 3277107) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1105927) (lf 35738222026781) (lf 3293515) (lf 1105927)) (node (lf 6107127819) (lf 16174948553) (lf 102266795671606) (lf 6107127819)) (node (lf 10994520702001000833034) (lf 66527500755017) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 63225610002451) (lf 1121530463204868280) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 13624270987) (lf 106115557171361) (lf 3490145) (lf 13624270987)) (node (lf 157232310435854) (lf 1540279456911474758) (lf 126456722931776) (lf 157232310435854)) (node (lf 7315365933) (lf 129207784521898) (lf 7315365933) (lf 7315365933)) (node (lf 12416622771) (lf 3449251) (lf 12416622771) (lf 12416622771))) (node (node (lf 3422740499) (lf 1663051) (lf 3482023) (lf 3422740499)) (node (lf 56628540153895) (lf 1794139) (lf 136355146301546) (lf 56628540153895)) (node (lf 792729753094504590) (lf 132506990739632) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 66524279136281) (lf 3309861) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 3691175955) (lf 15906513101) (lf 3506559) (lf 3691175955)) (node (lf 3825606697) (lf 121510733455517) (lf 3825606697) (lf 3825606697)) (node (lf 106114751783081) (lf 2040039) (lf 106114751783081) (lf 106114751783081)) (node (lf 33539064422427) (lf 3506487) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 4764917767) (lf 106115557187757) (lf 3293523) (lf 4764917767)) (node (lf 120407060603027) (lf 63227757748243) (lf 126456051843126) (lf 120407060603027)) (node (lf 129204361732267) (lf 136905372803303) (lf 129204361732267) (lf 129204361732267)) (node (lf 133603213615283) (lf 8658034753) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1171471) (lf 106115490054304) (lf 3342691) (lf 1171471)) (node (lf 270361) (lf 972895731106496662) (lf 1572928) (lf 270361)) (node (lf 12685025453) (lf 1639371844329504812) (lf 12685025453) (lf 12685025453)) (node (lf 1499191) (lf 3383707) (lf 1499191) (lf 1499191))) (node (node (lf 12013707411) (lf 129207314784459) (lf 3252619) (lf 12013707411)) (node (lf 10847144912192706764806) (lf 1558295504352788506) (lf 1982578) (lf 10847144912192706764806)) (node (lf 1450033) (lf 1666395641519816786) (lf 1450033) (lf 1450033)) (node (lf 66524816023577) (lf 3309863) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 5838921751) (lf 5033746447) (lf 105563317338136) (lf 5838921751)) (node (lf 11342766217) (lf 63229100089443) (lf 11342766217) (lf 11342766217)) (node (lf 132504104607919) (lf 1990871) (lf 132504104607919) (lf 132504104607919)) (node (lf 1414163272302936090) (lf 3506491) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 11208417415) (lf 106115557073053) (lf 3473751) (lf 11208417415)) (node (lf 120409073868947) (lf 120410819158163) (lf 1490998) (lf 120409073868947)) (node (lf 129205167022219) (lf 1117020816129196200) (lf 129205167022219) (lf 129205167022219)) (node (lf 1089971177462849682) (lf 3162371) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 122887) (lf 1679561) (lf 3391851) (lf 122887)) (node (lf 12953329821) (lf 8120901719) (lf 126458467762266) (lf 12953329821)) (node (lf 26941189316623) (lf 131957301805228) (lf 26941189316623) (lf 26941189316623)) (node (lf 1396146674501730326) (lf 3440927) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 12013756563) (lf 5436448843) (lf 3187075) (lf 12013756563)) (node (lf 100617059360903) (lf 120410617757850) (lf 100617059360903) (lf 100617059360903)) (node (lf 62125695688745) (lf 16309313747) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115288703129) (lf 3457327) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1269787) (lf 183623408467982) (lf 136349643374616) (lf 1269787)) (node (lf 15637881001) (lf 1612345848116297798) (lf 15637881001) (lf 15637881001)) (node (lf 12953460905) (lf 1761463) (lf 12953460905) (lf 12953460905)) (node (lf 102816351084699) (lf 3375425) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 3178821) (lf 1138823)) (node (lf 3959644179) (lf 7583965261) (lf 136349911810076) (lf 3959644179)) (node (lf 58827831894059) (lf 1908841) (lf 58827831894059) (lf 58827831894059)) (node (lf 63225610018867) (lf 13872528070709319761976) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 5033385995) (lf 11806492703664571351072) (lf 3244381) (lf 5033385995)) (node (lf 1812127759) (lf 7852433491) (lf 136351925076026) (lf 1812127759)) (node (lf 7315234859) (lf 1630361895557480490) (lf 7315234859) (lf 7315234859)) (node (lf 4094107701) (lf 3293443) (lf 4094107701) (lf 4094107701))) (node (node (lf 936845490254872712) (lf 6912925767) (lf 3285391) (lf 936845490254872712)) (node (lf 12081004712) (lf 136903762043033) (lf 128658296356966) (lf 12081004712)) (node (lf 1360112928808026126) (lf 13577380161131920359472) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 35737953558569) (lf 3195173) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 3691192343) (lf 14027432139) (lf 3408255) (lf 3691192343)) (node (lf 3288670247) (lf 6241820701) (lf 3288670247) (lf 3288670247)) (node (lf 11216124835161333661736) (lf 66528306159669) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 136902151184537) (lf 3359031) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1543626759) (lf 35738221912093) (lf 3359055) (lf 1543626759)) (node (lf 6107389979) (lf 1728595) (lf 105565330604086) (lf 6107389979)) (node (lf 10994736874783114616842) (lf 66527500754985) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11289920815357093109778) (lf 3129472) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 11476885643) (lf 106115557105825) (lf 3514795) (lf 11476885643)) (node (lf 1318945) (lf 1540279456911474710) (lf 128655746220096) (lf 1318945)) (node (lf 11879686315) (lf 1941613) (lf 11879686315) (lf 11879686315)) (node (lf 12685058227) (lf 3482023) (lf 12685058227) (lf 12685058227))) (node (node (lf 5570224147) (lf 7181393995) (lf 3391859) (lf 5570224147)) (node (lf 30239724199943) (lf 51133398212635) (lf 1917034) (lf 30239724199943)) (node (lf 96768768688270) (lf 132506990543024) (lf 96768768688270) (lf 96768768688270)) (node (lf 35737953542169) (lf 3326245) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 5838659603) (lf 15906611405) (lf 3539327) (lf 5838659603)) (node (lf 7046832169) (lf 1585337443753328672) (lf 7046832169) (lf 7046832169)) (node (lf 11879702697) (lf 2040023) (lf 11879702697) (lf 11879702697)) (node (lf 32439015923739) (lf 3522871) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 4765048839) (lf 106115557187741) (lf 3342675) (lf 4765048839)) (node (lf 102814874558603) (lf 63228026183699) (lf 128655075131446) (lf 102814874558603)) (node (lf 102816082649227) (lf 132506789404841) (lf 102816082649227) (lf 102816082649227)) (node (lf 102816619585683) (lf 1056881) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 3154239499) (lf 106115489988768) (lf 3424615) (lf 3154239499)) (node (lf 532513) (lf 1777753) (lf 119861129461846) (lf 532513)) (node (lf 15906250925) (lf 132507057873101) (lf 15906250925) (lf 15906250925)) (node (lf 30239992635415) (lf 3211543) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 10403111059) (lf 129207314768011) (lf 3375481) (lf 10403111059)) (node (lf 100617059377319) (lf 120960977617098) (lf 2031736) (lf 100617059377319)) (node (lf 35737416622125) (lf 1666395641519816754) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115288719541) (lf 3162411) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 84023517546404981246148614) (lf 183623811153990) (lf 117657945423896) (lf 84023517546404981246148614)) (node (lf 15637749927) (lf 194620672491619) (lf 15637749927) (lf 15637749927)) (node (lf 16174686383) (lf 1990839) (lf 16174686383) (lf 16174686383)) (node (lf 1414162721943142426) (lf 3522875) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 11342651529) (lf 851282596235411612) (lf 3490135) (lf 11342651529)) (node (lf 120409073868939) (lf 120410953375891) (lf 105565599039546) (lf 120409073868939)) (node (lf 837765199746654346) (lf 1925227) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805))) (node (node (lf 385039) (lf 1745101) (lf 3457387) (lf 385039)) (node (lf 12953329817) (lf 5973401625) (lf 128657491050586) (lf 12953329817)) (node (lf 25841409253391) (lf 1974385) (lf 25841409253391) (lf 25841409253391)) (node (lf 1396146124410372118) (lf 3473695) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 14161240211) (lf 6241755211) (lf 3219847) (lf 14161240211)) (node (lf 127005875364007) (lf 1810525) (lf 127005875364007) (lf 127005875364007)) (node (lf 62126769446959) (lf 16309313715) (lf 62126769446959) (lf 62126769446959)) (node (lf 136902151184565) (lf 3522863) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1946378259) (lf 1712209) (lf 1245208) (lf 1946378259)) (node (lf 1400875) (lf 1612345848116297766) (lf 1400875) (lf 1400875)) (node (lf 132504104607913) (lf 2039929) (lf 132504104607913) (lf 132504104607913)) (node (lf 103366643826858) (lf 3440961) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1204363) (lf 35738222026805) (lf 3227973) (lf 1204363)) (node (lf 6107127827) (lf 7583965257) (lf 1277980) (lf 6107127827)) (node (lf 58827026554891) (lf 66528037642343) (lf 58827026554891) (lf 58827026554891)) (node (lf 32439284424723) (lf 16712114409) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 10403045515) (lf 11806492703664571285536) (lf 3318163) (lf 10403045515)) (node (lf 157232310468630) (lf 6241853525) (lf 1523770) (lf 157232310468630)) (node (lf 4094042157) (lf 129758144512202) (lf 4094042157) (lf 4094042157)) (node (lf 7852204085) (lf 3326211) (lf 7852204085) (lf 7852204085))) (node (node (lf 1204243) (lf 7047028807) (lf 3375473) (lf 1204243)) (node (lf 1368103) (lf 136903762026649) (lf 136354877866086) (lf 1368103)) (node (lf 792729753094504590) (lf 132507057856689) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 66524816023607) (lf 3227941) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 5838675991) (lf 14832738507) (lf 3441023) (lf 5838675991)) (node (lf 3825541159) (lf 6241755165) (lf 3825541159) (lf 3825541159)) (node (lf 106114751783085) (lf 1675405039931916340) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531963) (lf 3408183) (lf 1531963) (lf 1531963)))) (node (node (node (lf 2617368583) (lf 11658617006051033448476) (lf 3457359) (lf 2617368583)) (node (lf 85232590957988797898440714) (lf 63227757764691) (lf 117659958689846) (lf 85232590957988797898440714)) (node (lf 10994736881380184383498) (lf 13282160193960348811304) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102816619602099) (lf 8658034801) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13624369291) (lf 869298094524989600) (lf 3162467) (lf 13624369291)) (node (lf 2214830105) (lf 1540279456911376406) (lf 131954281152576) (lf 2214830105)) (node (lf 12684992683) (lf 62129722712109) (lf 12684992683) (lf 12684992683)) (node (lf 12685090997) (lf 3514795) (lf 12685090997) (lf 12685090997))) (node (node (lf 3422773267) (lf 58829979607051) (lf 3424627) (lf 3422773267)) (node (lf 56628540203047) (lf 1558296054712647706) (lf 136355548954736) (lf 56628540203047)) (node (lf 96768768655502) (lf 132506722107568) (lf 96768768655502) (lf 96768768655502)) (node (lf 66524816023605) (lf 3162407) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 3691175943) (lf 5436432399) (lf 85772107743256) (lf 3691175943)) (node (lf 11879653543) (lf 1585337443753263136) (lf 11879653543) (lf 11879653543)) (node (lf 132503030849705) (lf 2039991) (lf 132503030849705) (lf 132503030849705)) (node (lf 1414163272303001642) (lf 3359035) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 103916399599773) (lf 3359063) (lf 10134610055)) (node (lf 120407060603019) (lf 12470404365078758055954) (lf 131953610063926) (lf 120407060603019)) (node (lf 129205167055019) (lf 136905372803273) (lf 129205167055019) (lf 129205167055019)) (node (lf 133603213631667) (lf 8657969217) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 122891) (lf 106115221553312) (lf 3457383) (lf 122891)) (node (lf 10805813401) (lf 5973401685) (lf 136353804124246) (lf 10805813401)) (node (lf 15906349229) (lf 132507057873069) (lf 15906349229) (lf 15906349229)) (node (lf 1396146674501828646) (lf 3244315) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 12013723795) (lf 119860459298954) (lf 3424633) (lf 12013723795)) (node (lf 96218610196615) (lf 120960977617050) (lf 96218610196615) (lf 96218610196615)) (node (lf 62125695688749) (lf 1666395641519685682) (lf 62125695688749) (lf 62125695688749)) (node (lf 106115288719529) (lf 3309867) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 6789122479188201341064) (lf 183623811153934) (lf 119856968712216) (lf 6789122479188201341064)) (node (lf 12416589993) (lf 16242229475) (lf 12416589993) (lf 12416589993)) (node (lf 12953460909) (lf 1892567) (lf 12953460909) (lf 12953460909)) (node (lf 103916399648939) (lf 3277117) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1812062219) (lf 864795044384964764) (lf 3539287) (lf 1812062219)) (node (lf 121508719763613) (lf 1089988771796639890) (lf 119859250413626) (lf 121508719763613)) (node (lf 1053944578930204810) (lf 1630362445917470794) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 3825639475) (lf 3195139) (lf 3825639475) (lf 3825639475))) (node (node (lf 11745222795) (lf 14228750536) (lf 3178861) (lf 11745222795)) (node (lf 160532187676712) (lf 8120901717) (lf 131956025983066) (lf 160532187676712)) (node (lf 1360113478899417126) (lf 62129454063665) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 828762948696850582) (lf 3490079) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161436819) (lf 7315497035) (lf 3416479) (lf 14161436819)) (node (lf 127005338427527) (lf 6241869909) (lf 127005338427527) (lf 127005338427527)) (node (lf 62126769446957) (lf 16309182643) (lf 62126769446957) (lf 62126769446957)) (node (lf 136901614280857) (lf 3211569) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1946378251) (lf 663629) (lf 100066027552796) (lf 1946378251)) (node (lf 32438747504683) (lf 1612345848116068390) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174817457) (lf 66527500640313) (lf 16174817457) (lf 16174817457)) (node (lf 103366643826842) (lf 3506497) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 9799024774) (lf 35738222026797) (lf 3342661) (lf 9799024774)) (node (lf 3959644171) (lf 16174948557) (lf 1425454) (lf 3959644171)) (node (lf 58827831861259) (lf 62129454243881) (lf 58827831861259) (lf 58827831861259)) (node (lf 63225878470707) (lf 16712016057) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476787339) (lf 11806492703664302850080) (lf 3375457) (lf 11476787339)) (node (lf 157232310468622) (lf 14832804051) (lf 119859653066816) (lf 157232310468622)) (node (lf 7315267629) (lf 129758144512170) (lf 7315267629) (lf 7315267629)) (node (lf 7852236853) (lf 3350935) (lf 7852236853) (lf 7852236853))) (node (node (lf 1812127763) (lf 15638077641) (lf 3457393) (lf 1812127763)) (node (lf 30239724216359) (lf 136903761928345) (lf 1884262) (lf 30239724216359)) (node (lf 96768768688294) (lf 132506990739664) (lf 96768768688294) (lf 96768768688294)) (node (lf 66524279136297) (lf 3260709) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 47832447000599) (lf 15906480331) (lf 3473791) (lf 47832447000599)) (node (lf 7046766631) (lf 12839352759550854397980) (lf 7046766631) (lf 7046766631)) (node (lf 132503030849709) (lf 2040051) (lf 132503030849709) (lf 132503030849709)) (node (lf 33539064487963) (lf 3424567) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 2617434119) (lf 106115557187765) (lf 3490127) (lf 2617434119)) (node (lf 102814874558611) (lf 63228026216531) (lf 119858981978166) (lf 102814874558611)) (node (lf 102816082665643) (lf 13282196226605859799080) (lf 102816082665643) (lf 102816082665643)) (node (lf 102816485367955) (lf 1056889) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 13624500363) (lf 106115490054320) (lf 3309923) (lf 13624500363)) (node (lf 270365) (lf 1540278906820018198) (lf 136352327729216) (lf 270365)) (node (lf 15906218155) (lf 1639370194860736556) (lf 15906218155) (lf 15906218155)) (node (lf 16443220149) (lf 3547567) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570256915) (lf 12175328519691929477130) (lf 3178869) (lf 5570256915)) (node (lf 10847144907794660253702) (lf 1558296054712582170) (lf 1966192) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 1990771) (lf 96218677297294) (lf 96218677297294)) (node (lf 66524816023593) (lf 3211559) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 5838659591) (lf 5436399631) (lf 100065759117336) (lf 5838659591)) (node (lf 12416524455) (lf 1585337443484827680) (lf 12416524455) (lf 12416524455)) (node (lf 12953460911) (lf 1990887) (lf 12953460911) (lf 12953460911)) (node (lf 1414163272303001626) (lf 3391803) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 11208351879) (lf 106115557138589) (lf 3424599) (lf 11208351879)) (node (lf 120409073885339) (lf 12470512453668838203410) (lf 136351656640566) (lf 120409073885339)) (node (lf 129204361715851) (lf 136905372803241) (lf 129204361715851) (lf 129204361715851)) (node (lf 133603213598867) (lf 1056833) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 3154239495) (lf 178126521466952) (lf 3342697) (lf 3154239495)) (node (lf 106113677893785) (lf 5973401673) (lf 1753174) (lf 106113677893785)) (node (lf 1433647) (lf 130307833036972) (lf 1433647) (lf 1433647)) (node (lf 1396146674501828630) (lf 3359007) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 14161207443) (lf 128656552321162) (lf 3449251) (lf 14161207443)) (node (lf 127005338443943) (lf 120960977551514) (lf 127005338443943) (lf 127005338443943)) (node (lf 35737416622121) (lf 1666395090623021106) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115288719513) (lf 3326251) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 7969822190145161576596) (lf 183623811121166) (lf 126454038577176) (lf 7969822190145161576596)) (node (lf 15637815465) (lf 1892455) (lf 15637815465) (lf 15637815465)) (node (lf 132504104607917) (lf 1892535) (lf 132504104607917) (lf 132504104607917)) (node (lf 103916399583387) (lf 3350935) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 2885804043) (lf 1581121) (lf 3391835) (lf 2885804043)) (node (lf 121508719730829) (lf 5973385299) (lf 126456320278586) (lf 121508719730829)) (node (lf 3288703019) (lf 1630362445917470762) (lf 3288703019) (lf 3288703019)) (node (lf 4094074931) (lf 3227907) (lf 4094074931) (lf 4094074931))) (node (node (lf 11745222791) (lf 1630279) (lf 3244397) (lf 11745222791)) (node (lf 1417385) (lf 8120901705) (lf 136354072559706) (lf 1417385)) (node (lf 1360113478899417102) (lf 13577380161132188991568) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1515577) (lf 3522847) (lf 1515577) (lf 1515577))) (node (node (lf 99516339658901) (lf 6241787981) (lf 3359103) (lf 99516339658901)) (node (lf 1035927981128999046) (lf 6241869901) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62126769446953) (lf 133605898215603) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115288604825) (lf 3244337) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 3959660571) (lf 663625) (lf 105563585773596) (lf 3959660571)) (node (lf 58827026571307) (lf 1612345298024710182) (lf 58827026571307) (lf 58827026571307)) (node (lf 1466419) (lf 13872528070710125199416) (lf 1466419) (lf 1466419)) (node (lf 103366643761306) (lf 3522881) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def p2554531 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe21dbc461076d 0xebc1ff44d588c2 0x115622b845487ff 0x2cc17743fb87f6) (w 0x12e4045849e89af 0xec422f838a89b3 0x136e230845e8763 0xbbc26ec38b084e)) (q (w 0xfb623083ec89bf 0xbfc21ac3ab0869 0x136e26d845289c3 0x10fa271c3af077d) (w 0x8dc197840508a2 0x10fe08a814e865f 0xe2a09ec0cd0279 0xebc23544e588d2))) (q (q (w 0xeea1dfc3bf0716 0x29a273c3d90892 0xdf41a144e98116 0x13ae0cb800686fb) (w 0xfe2276c1c50369 0x10ac21444ef87da 0x10321fec3fd09e3 0x5ec11a440d8892)) (q (w 0x103e215840e89e7 0xfba1d4c3a907cd 0x24c00343ef88ba 0xe9c2034093811e) (w 0xe2a27ac3cb046e 0x36c0a3446588ca 0x13e61d583d889ef 0x105a1f1c46107c5)))) (q (q (q (w 0xab41dc841788ae 0x1056230841489f7 0x119a27ec3a90771 0xf661c583d90892) (w 0xebc1ed44ff8282 0x14060b2823287b7 0x140e24682b9092d 0xef220ac415084d)) (q (w 0x10a417643bd875a 0x59406143ad875a 0x62c1d083e08853 0x5a4243418b878e) (w 0xf8620182368743 0xe9e05e83a70795 0xf921e5c171045d 0x1184205450587de))) (q (q (w 0x117420f440b884e 0x118620683ba883f 0x117a104c2090909 0x117e1c5822509aa) (w 0x13560a084e70151 0xd2c1a482470631 0x34c0b4814c848f 0x127c03f84808a0f)) (q (w 0x11a621584688a13 0x111a285c3bf0151 0x115c22643ab8756 0xcae1958348888f) (w 0xd341a48269066d 0x12e2226c0f904d3 0xf92286c48f019a 0xe0a287c44b08ba))))) (q (q (q (q (w 0x11641cc451188a6 0x2f400083c10a27 0x112e22e844a8a2b 0x228bc1030285) (w 0x6ea1ccc39b0732 0xe6e0c381ed0a0a 0xfca282c12b0239 0xb419443af875e)) (q (w 0x4540a5402d8056 0xda41b382f487e7 0xdcc1bb82f48a33 0x147604c82d48a37) (w 0x52a21dc4490875 0x7ba224c12d0262 0x117421c451f830e 0x10ce22b84328873))) (q (q (w 0x117625482f10955 0x8ca190c43b0641 0x100a255c235035a 0x100e11b80010a26) (w 0x6060c081850a29 0x7fa0c2c1950401 0x13d405e41958422 0x144e1cb84b089eb)) (q (w 0xb520c5c18b0179 0x292132c2d904ca 0x136c1c0452180ca 0x137417543818716) (w 0x137620f846289b7 0x1056156841505dd 0x13ea291c07f0149 0x13ee29080650576)))) (q (q (q (w 0x6dc1f3845708c9 0x115e1df80a487cf 0x106a290c27f05dd 0x11a6156838b08d2) (w 0x8da231c4630715 0x10ac20d4407880e 0x14961d7846a8837 0xfaa293c38b03e6)) (q (w 0x1c405243eb8802 0x14a618282f88803 0x7ca11bc405046d 0x49c19744058116) (w 0xbfc073830e865f 0x10ac21040e785f2 0x10ae04d82d88843 0xe2a292c5250715))) (q (q (w 0x1c40db446788ce 0xc9401782548a57 0x14940f7402f864e 0xe2c26e82cc8a4b) (w 0x137610981fc859b 0x226bc39709ad 0xe9400043a38746 0xe761ce8000874b)) (q (w 0x2f2000c39f0001 0xf0c05e439f8782 0xf0e1e280bc8783 0x2f21e2c3c70179) (w 0x11ac1c540bd8792 0xf1e22c842c8717 0xf4a1e4c4590799 0x116c1ce43cd88b2)))))) (q (q (q (q (q (w 0xf0622d83c0873b 0xf0a000c4510001 0x114411b43c388a2 0xf1622183c4846f) (w 0x10421e9c4250811 0x10941d14409884a 0xf5e1fb83d68747 0x13ea1d2c3f70749)) (q (w 0xc2c27a43f78162 0xec41fc43098612 0x109623080a68823 0x104a216c411044d) (w 0x10441114443874a 0x114609783388823 0x8ca22cc017000d 0xd2222dc1770422))) (q (q (w 0xe9c2204461866a 0x11ae0be834c8883 0x97e12f825b04e5 0x8de11b842305cd) (w 0x9ce19982510649 0x8d2173c2170185 0x13d605c842382fa 0xcfc1a18261065d)) (q (w 0x6ac0cc432f860a 0x14b610081ff09f7 0x16e16b805b0539 0xb5a297c2430551) (w 0x95c16b45318492 0xca413584508a67 0xeb42724451864a 0xa4403582ae875b)))) (q (q (q (w 0xb1c162823c80d7 0xb1e0f18234858b 0x66202dc05b05a5 0x14d60fd81ff00b2) (w 0xf361cf83cd0211 0x8ba29bc0630149 0x4bc08d45398422 0x5841e083dc8237)) (q (w 0xd5c0d083648a77 0x57c1d341a186a2 0x32417d435182ba 0x1c4054430b8616) (w 0xe0c19e822686cb 0x13c422a83f905de 0xbbe27284650762 0xd0a19ec28f0551))) (q (q (w 0xebc0f8453d860a 0x14fe08a820083e3 0xe922a0c16f0299 0xe7a2a1c083010e) (w 0xe8a2a2c15302ae 0x88a2a3c0850112 0x2f20e5c2050396 0x8022a4c15302ae)) (q (w 0x5322a5c1ff0356 0x5cc0a5454d807e 0x154608a81fe8a9f 0x53e0a68505029d) (w 0x952282c19103f5 0x956194832704ce 0x154e0bc81df0469 0x76610b81d90461))))) (q (q (q (q (w 0xb9a10bc2170461 0x3cc06f45558432 0x35e06b81468aaf 0x15660ff805903f5) (w 0x29a2adc1df0185 0x6ac10e455d8102 0x158609085148abf 0xc922b1c1130a59)) (q (w 0xd5208dc3290236 0x61c0da43558896 0x14e60bb85388acb 0xd322b3c1350671) (w 0x15ae13d85698606 0x15b619382670651 0x50a13bc24304ed 0xec28543d987b2))) (q (q (w 0xcd619a83268adf 0x7fa2b8c28104e9 0x159e2b683270ace 0x4242b9c3a307a9) (w 0x10a60b484288aeb 0x52c0a3802508b1 0x11660ff8559004b 0x51a0d6c1ad03f5)) (q (w 0x7fa2acc0f501de 0x6b22bbc10f0892 0xb8424241ad8352 0xb6413282568af3) (w 0x9962bc84c084af 0xc261b18309098d 0x8c22bcc2f10921 0x5bc11a457b841e)))) (q (q (q (w 0x6e00d80748afb 0x95201ec03d0295 0x15640614075822a 0x8d212ac211041e) (w 0x3542a6457f83c2 0x5400c814c8a9b 0x160e08883348b03 0x4722c2c28105d9)) (q (w 0x15642c3c14d004e 0x3be07a80ef017e 0x8f22acc3110691 0x40c18f42898512) (w 0x162e1c784d28b13 0x138617884e108cd 0xaee15c82bb08f1 0xaec25a82c108e5))) (q (q (w 0xb0612584ca8577 0x51a23cc16f045d 0x532013c14d004e 0x9a2079c0f701e6) (w 0x2b429b40f7862e 0x76605b81d8815b 0x161225ac0bb0aa5 0x2fc07b45378726)) (q (w 0xc261b0830881ef 0xcba2a9c0050ac5 0x2bc242432f871a 0x158e16d82d4871b) (w 0xcda2c2c2f105f5 0x90c17e42398472 0xc4062814c85fb 0x163612184c6866f))))))) (q (q (q (q (q (q (w 0x163e06d80d3048d 0x134a11cc2390631 0xce218cc4c7060a 0x10a219cc3270ada) (w 0x74c061456d83a6 0x164612582d083a7 0xd322c9c24b0645 0x45422c45958082)) (q (w 0x166608881468b2f 0x166e108820f0185 0x30a2cec17d045d 0xf141fa459f831a) (w 0x1f403d83a4878b 0xfd6129842a80f7 0x8040ff82150b3d 0x168e05c82328b43))) (q (q (w 0xf21a8c351080d 0x4cc193403d82e6 0x5cc0a641338672 0x8e611c8268829b) (w 0x158a2d2c24905b1 0x5a406b45638516 0x16a604c80248b4f 0x9e22d5c187036d)) (q (w 0x12e22d6c4e5081e 0x18c23945af85e2 0xe3c26f447380e2 0x5c08e814a8b63) (w 0x19424645b38006 0x8b2237c47308de 0x69405e4473837e 0x144c272448d81ca)))) (q (q (q (w 0x135601d84d48b6b 0x8ca2dbc1c50859 0x4d422c45b982de 0x16f612983288b77) (w 0x33a290c2bf0a41 0x10ec18f45bf801e 0x170e04383988b83 0x17162ac812f04d1)) (q (w 0x30a0f8c1f10715 0x17260b685c782ce 0x156a195c3030655 0x76411982350432) (w 0x3140a3455b816e 0x17360b785a28b97 0x156e2ad81d90851 0x5222e7c06d0731))) (q (q (w 0x6a41e5414981f6 0xa0c1a841ab8356 0xd4600b85568507 0xe7a2abc0fb0b95) (w 0x91418745cb8792 0x6ea122c2fb05fe 0x170a17fc1430146 0x1a42e7430f8106)) (q (w 0x173e0ed82308b87 0x2f4179836306a5 0xcc1d14363885e 0xa1c144442f806e) (w 0xa262c78146850f 0xc8a220c4410661 0x9122c7c4630872 0x43c1344245886e))))) (q (q (q (q (w 0x41da808c8ba3 0x2a427381428003 0xed608a80f6811b 0x2106c3c50419) (w 0x1562000c0350072 0x1052098c1350262 0x90612082b704fe 0x2a21e2c03106c9)) (q (w 0x56c22f44158076 0x13fe06684fe89cf 0xb8e17282e3080d 0x123a172c08b08ad) (w 0x1572259c4b300e2 0x9641674559877a 0xb7c23183ad083e 0x1576045848884b3))) (q (q (w 0x1da039c3b300e5 0xe54273405f80be 0xe560c3852480ef 0x9a217ec0cd05f9) (w 0x100a1d9c349026a 0x2bc23f428d851a 0x101608184048807 0x1612095c12b0185)) (q (w 0x1fc05344e7819a 0x17561c984ce8ba7 0x1a211c0bb0845 0x1fc0f845d784a6) (w 0x2cc05884708bb3 0x176e0ba80c288e3 0x177605880af08d9 0x13ca2efc26509b5)))) (q (q (q (w 0x8642d144f383aa 0x2c42b7417582ea 0x13d410d45a380ca 0xd7c22845e1845e) (w 0x137a1afc2d705b2 0x5ec2f045e38502 0x13022f0c0bf0182 0xe0a2f2c4a50116)) (q (w 0x115623284550632 0x179e25281030995 0x11562698455099d 0x168e2d18379096d) (w 0x144208cc1190651 0xc4c13443298762 0x144605f817b0627 0x3ec1ed803b027d))) (q (q (w 0x8d40a881330716 0x146c23d80bb0846 0x12d42ed451b8b46 0x2de05b81d9046a) (w 0x121425285e70bb1 0xae425b45d98406 0x2ec2ec82308bb7 0x168c28d847b016e)) (q (w 0x2dc0eb847a816f 0x168c23d40b78b46 0x2ec2cd82308a37 0x2de05b851b03ae) (w 0x8ec128845100b5 0x146c25a80b684a3 0x9ec2b48382816f 0xec426f845309a6)))))) (q (q (q (q (q (w 0x146e1c7852088a3 0x9421c8c3910b6d 0x8ec299425184e6 0x9ce12b829d054e) (w 0x30a032c0650a45 0x25c0ff429d83aa 0x4d419c42a78426 0x6f4030850a8a43)) (q (w 0xc408e81f583ea 0x34c2838027028e 0x8bc05f80ab090e 0x4760ea80b70742) (w 0x51c08a80b90435 0x2fc060848701a6 0x47405b81d5045e 0x11e424340c182f2))) (q (q (w 0x6fc22a411d816e 0xddc08e81d70576 0x11ec03284a4823b 0x13941de84b7090a) (w 0x166c2aa80ab0176 0x121a032c11d0182 0x4760eb80c18796 0x132c263858d09c1)) (q (w 0x2ac15d845082f3 0x121c1e581bf02e2 0x19605b8065023a 0x141c0a3803103e9) (w 0x2dc243859b01a6 0x19411582290156 0x47611c824680cb 0x129403f858d07ed)))) (q (q (q (w 0x19425b848508f6 0x19605d83770172 0x5e62688179096d 0x5940b481d30461) (w 0xa720e9c1690b36 0x12ac11982350422 0x2dc032848703a6 0x13dc15d845483a7)) (q (w 0x86c0df81d7025a 0x5bc2558233046a 0x15b4173823083ab 0x5a60b2816903aa) (w 0x8cc11a82190539 0x74c0ea81690956 0x5a603280b7090e 0x121c0b884ab0185))) (q (q (w 0x4b414441d389e6 0x5dc1198487026a 0x2dc032816903a6 0x2de10c850080cb) (w 0x1212032c37900c9 0x51a09ac4a50ba6 0x3140a741698b0e 0x12c405985e2829f)) (q (w 0x176a0e9c4cf00ca 0x74e0e981d586f2 0x80208bc1170b79 0x100a0ebc1150326) (w 0x74c26941f58166 0x9942ed84da83a7 0x75e0eb80068433 0xc2411381250445))))) (q (q (q (q (w 0xe041fc82df09a2 0x12c41d884db0652 0x13442c6833c8437 0x4a416581f08457) (w 0xbc42c483230882 0x12c426381cd039e 0x179c268821b0996 0xb7c2318439094a)) (q (w 0xae4115412989b6 0x12dc0e6c4e50836 0x51a115c37306f2 0x130211cc16d01a6) (w 0x194258422b8456 0x12dc2c682a8848f 0xb5414584e50836 0xde411584db05b6))) (q (q (w 0x23c2ef422b83aa 0x24c10c408f800e 0x130210cc22b06f2 0x86424381d50252) (w 0x4a60e9833b00ca 0x4a4115802b0079 0x3140bc412983a6 0x16410d81bf037a)) (q (w 0x194094800700a6 0x75426083790456 0x26404d800680a7 0x8242f381f080b3) (w 0x121a094c4a50962 0x254094803d807a 0x4d2015c0790056 0x54407d814b0062)))) (q (q (q (w 0x12c4104845f03e2 0x121c27284a5077a 0xac00380910252 0x194029805900f2) (w 0x23a015c22b03a6 0xde42ed82f5005a 0x1a029c22b0056 0xb402980598132)) (q (w 0x14e01582f50456 0xde425b81cd0981 0x5842178134811f 0x73c1e080bd07ba) (w 0x1494111811f033a 0x12c410481f108be 0x139425283f9077a 0x1c02280910762))) (q (q (w 0x23c17a802d00f2 0xcec032802b00a6 0xae1b9822b03a6 0xae01580b3048d) (w 0x12c2022c2f10b25 0xa4414640538166 0x9e0628026811f 0x16e11d826700b5)) (q (w 0x15fa048c0b3094d 0x3341ec409582f6 0x71c06481b88253 0x4d605f83128193) (w 0x1a0b0c2030b99 0x27402141798226 0x54410184588087 0x139204ec2270446)))))))) (q (q (q (q (q (q (q (w 0x90c15741c78ab2 0x5e00b80de839b 0x73e0f081db0185 0x7560a383510295) (w 0x82613e82df05d9 0x158210cc0970b41 0x11c010800f01ca 0x2a40538141027e)) (q (w 0x68e0d184e307b6 0x89210dc40b05d9 0x68e1ff82270346 0x95a115c1030a4d) (w 0x132202bc09900ae 0x61c250423b85e2 0x99e2128274848f 0xba144c28f055d))) (q (q (w 0xbb2017c32504c6 0xeac1be426385b6 0xaba146c467085a 0xd5423142918836) (w 0xabe10985cc853b 0x5c422c82550469 0xc842334255822a 0xb2e10981fe8577)) (q (w 0x43c108816508b1 0x52c00b81468423 0xb9e02e8198802f 0x2720c5c19f0315) (w 0x16ec134409d822a 0x92c15d419f8692 0x2a4036807a8577 0x17440cf4309814e)))) (q (q (q (w 0x124c1478590833f 0x14a4254428f891e 0xad415b84068627 0x8c407a812a856b) (w 0x90c23440f58466 0x8c628984628257 0xc8625181c50935 0x121a191c3670b15)) (q (w 0x61c293432582ce 0x35e0b680d68653 0x4540a580ed087d 0xcf628c832681db) (w 0x51a13cc03b04f1 0x6360c682390b8e 0x105c26d85630555 0x90c144435188ca))) (q (q (w 0xd5608a83268513 0x1921bec3bf09d1 0x7dc2d440658b16 0xbae15c82ea8703) (w 0x16a015c38f0055 0x1402b405b84d6 0x15e1cb82ee800b 0x89610f85130449)) (q (w 0x178a015c37b0055 0x1c40e6426b8726 0x5942248232839b 0x1961b6806485df) (w 0x123a1c7c1330295 0x5a1c9c47500c6 0xb0426041118222 0xc8619084888583))))) (q (q (q (q (w 0x125425681c50999 0xef401d80a6872f 0xa041a143ab89ca 0x7cc0c384d08687) (w 0xf060388490877f 0xf021ecc2810959 0xaa615582a90486 0x12b4254853d095d)) (q (w 0x40c0f842ab8a26 0xf762ae848e83e3 0x74423e806508fd 0xadc17141c98392) (w 0x11b20e8c2ed09ae 0x76c2bd41c98392 0xfde2bc849285db 0x432201c1030279))) (q (q (w 0x13ac29f410d87aa 0x102e107850487ab 0x109629f855f0aa1 0xa360ad828d0b61) (w 0xbd2193c521064d 0x5c4214838f0816 0x30a1c7c11507e6 0x8d4255845b01f2)) (q (w 0xfce0ea859481f3 0x45419381330b2d 0x3d62e780f48267 0x15c2214c09709b9) (w 0xb42216c2db0a62 0x108404284570096 0x86c13a408589ca 0xb6416a824905b6)))) (q (q (q (w 0x109c13182d28437 0x29c13383b70492 0x10fa10dc21b00f2 0x171200ac019002a) (w 0x36c01540198622 0x79c1f340db81b2 0x87c28984570822 0x98e1a281d483cf)) (q (w 0xebc2b2855703d9 0x1342133c18707d6 0xb7c1f042d186de 0xdc426842d985ba) (w 0x25417680c285bb 0x17542c5851308b6 0x5fc0fd42df8bce 0x3341b484c685db))) (q (q (w 0x83c2ce43118b16 0xdbe2ea8513068b 0xf0c1ef816309a9 0x6741b780c301c2) (w 0x14e418881b90376 0x132c07f8513043e 0x17542f3833b0156 0x6da0b1c3a905be)) (q (w 0x58c0df822905da 0x3ec2f385130752 0xee420a416385be 0x58e16f80ab02c6) (w 0x144c0cec0650931 0x12dc1b5858a8453 0x58e114816300e2 0x8a216fc59b0a25)))))) (q (q (q (q (q (w 0x2c404642ed80e2 0xda426380cd0076 0x11ec03181630b16 0x78c211408d8452) (w 0x236289858b011a 0x17520b1c36709a1 0x5442b5408d811a 0x10d40a0827705fa)) (q (w 0x107420c83db081a 0xab612182ad019a 0xbf6289817708c1 0xd941dd840d04ed) (w 0x8a4055827b0076 0x2541b484c7096e 0x9de28981af0186 0x167413dc1cf0a25))) (q (q (w 0x144c046838505fa 0x5ec13b834c8623 0xbf418881af0186 0xdac289808d070a) (w 0x944017834682f7 0xec156402f8666 0x19c1598369098e 0x146401782c508f6)) (q (w 0x12dc1c4808d06ce 0x8a40bd827b06d6 0x144c13d8422805f 0xfa41de841480cf) (w 0x33425281870376 0x144c1a28229098e 0x85c2ee417b8186 0x30c289817b0156)))) (q (q (q (w 0x134425b82ed00ce 0xbc18b836706d6 0xcd2017c27b06d2 0x5dc046822f025a) (w 0xe1c28c8513005e 0x1754046802f05fa 0x3e41d9402f8b16 0x4c400b40678466)) (q (w 0x52c03283f2811b 0x144c017848702e2 0x9ea07cc58b06d2 0x8d41198095011a) (w 0x5c42c5806501f2 0x175401784870a26 0x8cc09681ce811b 0x5c4046858b046a))) (q (q (w 0x25601784870a26 0x5c409783870691 0x121c046812d0796 0x162c2ea8513005e) (w 0xd9419b839a81f3 0x61c0f683f1077a 0x144c0b8808d01f6 0x1c4055802f090e)) (q (w 0xb7a04ac0950452 0x12dc04a84a5076a 0x80c19184d106d6 0x23407c827b045e) (w 0xbc243851302e2 0x30a017c58b0baa 0x4542a580ed0aee 0x25601783aa811b))))) (q (q (q (q (w 0x2ac23880b70bb9 0x3b60b782c6816f 0x166207cc3130959 0xdcc268412d82ce) (w 0x4c60c884d0825f 0x13420b7c35909a1 0xbc113417786b6 0x6461a7819882f7)) (q (w 0xdfa0ccc02f0705 0xd7426841af805e 0x85e0178340839f 0x1342113c02f067d) (w 0xbc1114197832e 0x8a6017850a8447 0x136a119c34f05e9 0xbc1f34235805e))) (q (q (w 0x9de01783b084a3 0x119213dc02f0715 0xbc27242ad805e 0xb1e0178466858b) (w 0x115a16fc02f0a4d 0xbc0e542ed805e 0xbd601784de8397 0x138217ec34f0aa5)) (q (w 0xbc1d64311805e 0xc5e01785ac8627 0x13fa191c02f08bd 0xbc2b74333805e) (w 0x9660178258866b 0xe52120c02f0481 0xd7c268433f805e 0x74e01781d28683)))) (q (q (q (w 0x16a172c02f05c9 0xbc094405b869e 0xd161a784fa8253 0x822166c02f0599) (w 0xbc0d14209805e 0x6160c284d08347 0x14d2139c34f04e5 0xbc1944347869e)) (q (w 0x4ae017812a8653 0x163a0e3c02f038d 0xbc15d4349805e 0x276017809c8577) (w 0xd42175c02f05d5 0xbc234434d805e 0xd661a7852c86a3 0x104214ec02f0539))) (q (q (w 0xbc115435b805e 0xd761a783be8457 0x7421afc02f06f9 0xbc1a141d1805e) (w 0xd9e20584d08687 0xa320f8c02f03e1 0xf54268428d805e 0xb9e1a782e686df)) (q (w 0x21210dc02f0435 0x5c4033402f805e 0x21605f844c80cf 0xd3e16382f10b81) (w 0x10ec15d85af063d 0xc142c242bb858e 0xa0e1428282863f 0x8aa1b8c26b0941))))))) (q (q (q (q (q (q (w 0x43c00b422b830e 0xfec1114373817e 0x6d21bec1c5035e 0x88a1bfc1b70b7e) (w 0xff41754223838a 0xfac13d43838446 0x71415c8056870b 0xa0e1418312870f)) (q (w 0xb121c4c1510665 0x176c26942918522 0x37a0ccc1990717 0x6603280f70032) (w 0xa5a042c0850239 0xa4414f804f0886 0x7401c82430256 0xb1a00ec22905da))) (q (q (w 0x1640eb404f886a 0x29a02cc0d9022e 0xd22044c0350112 0xd2a06fc31b08ba) (w 0xa2c15840f7850e 0x45e17c8357047e 0xa0a05fc0bf0221 0x57c10682e10442)) (q (w 0x12d4061411182ba 0x68a0bac17503b2 0x56c0d1c27b0076 0x3b605d80ec83af) (w 0x2240ecc5c305b1 0xbd411a83bd04fe 0x13f40524221858a 0x9bc17a40a5836e)))) (q (q (q (w 0xec1c4426f86a2 0x27604e84868507 0xec14bc0710451 0x90c12f831285b3) (w 0xf4415a80cf04fa 0xe413783a3074a 0xcd41768229010e 0x5a215ac2c5081e)) (q (w 0x7a409f41698b66 0xf6c05381e9844a 0x16d413d83bd07fe 0x6260c481ba85f3) (w 0x11ea1a5c26b099d 0x2cc05884b102ea 0x48c2ba40b1871a 0x48e1258593063a))) (q (q (w 0x532027c04f0b09 0x1ac0004175807e 0x86a144c2890486 0x314188421b8502) (w 0xc5e12183168623 0x121a123c2470929 0x13bc111431d82e6 0x146c0ec43518a3e)) (q (w 0x7661de84f10112 0x51c0df80c50369 0x7cc10180fb045e 0x61c1f483f10a3e) (w 0x101c12683a483e7 0x964167800b0526 0x2040e382ed059a 0xc4a040c2c50842))))) (q (q (q (q (w 0x103c13e827504b6 0xe74039424d858a 0x88415e83e080e7 0xb141de80890b86) (w 0x81c071853a84b3 0x88c1c884ed040a 0x9d61c2856484b7 0xa720a2c145090d)) (q (w 0x82412c42938516 0xb3613b842705ca 0xd32076c0ed090d 0x53c0dd434d80f2) (w 0x9ec11483eb0062 0x840118348829f 0xe260c381ba870b 0x121a108c211090d))) (q (q (w 0x9bc114410f821e 0x236046848684df 0x2fe0328165017d 0xd40538023062d) (w 0x97c13f852f011e 0x1bc2718417081a 0xab4163823505ea 0x1be121812b04f6)) (q (w 0x33e06783a307a1 0xe2202fc1dd00bd 0x59c1b9412b80e2 0x59e14282f482cb) (w 0x3141a7832b009d 0x1004147404f81f6 0x3de0b980f683bb 0xae40b9c01d0989)))) (q (q (q (w 0x172c1bf425f84de 0x97e038825e84ff 0xb3a0a5c14b090d 0x962136c31304da) (w 0x82425184890a36 0x96a142c2c509e2 0x76424c425b830e 0x29c176826d09a6)) (q (w 0x17940ecc2c5077a 0x9b61bb8231083e 0x129c25f825b091d 0xcec1bb826d093a) (w 0x4dc13d83eb07fe 0x14c136428f80a6 0x8141be80d080a7 0x15141e7830d06c2))) (q (q (w 0xe641ce8437080e 0x3460ab800f074a 0xe8c127801104f1 0x50c0f5836307a6) (w 0x54c06885170023 0x7a4043808302ae 0x146c1268095082a 0x24424e84a7097e)) (q (w 0xa3c243803b00a6 0x103c27883ff07b6 0xb1413d844b077a 0xb4419d82f70462) (w 0x24616e84b680a7 0x60c08841eb80e2 0xe44142835b04a2 0x122419084a1057a)))))) (q (q (q (q (q (w 0xe7a088c3710946 0xafc110424f8b86 0x10840ec4221859a 0xddc088808b058a) (w 0xdd425b411180a6 0x12f4247838703b3 0x14c1bb8111097e 0x88424540538166)) (q (w 0x126c25382e506ee 0xb4402984af0162 0x20c068801080a7 0x8a4162840f010e) (w 0x54c0ab827b07b6 0x109c28d824d012a 0xf6c1ff81e904ee 0x1262008c03b04f6))) (q (q (w 0x15cc08541118722 0xd8c287837e8217 0x112c008415787a2 0x762008c0950462) (w 0x5ec1fc83e30a56 0x9d2110c1c5030e 0x81c102853b01c6 0x55a136c1c50676)) (q (w 0x3c071811f0746 0xfb427685ab03da 0x9b411183f907c6 0xc6c17b80870106) (w 0x42a007c1c5030e 0xfbc053835d006a 0x15941f483e5077a 0x1a4036853b01c6)))) (q (q (q (w 0xd440528207040a 0xcec18d8221001e 0x4424c81c5030e 0x1294269831b0592) (w 0xbdc029833b06ee 0x460e28498801f 0xd6c0c3820504fd 0x5740af80110932)) (q (w 0xa3413d811107d6 0xddc26984cf0502 0xb44252800f05ee 0x461c18498801f) (w 0x12dc15c807104dd 0x12bc1bb848b06ea 0x3e25880b3001e 0x342029c25b0931))) (q (q (w 0x25412680870106 0x14c01d83350a2e 0x9dc21383f90a36 0x9ec1ed82ad0752) (w 0x132c26984a50222 0x3c1bb833b05ee 0xc3c04a837e801f 0x1b4071839f0792)) (q (w 0x79c2b28207040a 0xe5c12383910446 0xea413b83f9092a 0xae40ec4053855a) (w 0x129417b805304d6 0x2cc007837709a6 0x2a2007c2d10962 0xd34176405380da))))) (q (q (q (q (w 0x7a41878544814b 0x52424340a9814e 0xd7c20283290062 0x9ec1d781870116) (w 0x1ce0e5807281a3 0x14dc28d82bd065d 0x5d20a4c28104d6 0x1ca0abc02b01b6)) (q (w 0x21c04180a9062e 0xcd404a803b0492 0x8cc0ab84870236 0x6c41ed82c5077a) (w 0xac00484c70006 0x134c13b83f904f6 0x38c066853a8007 0x88c2768205040e))) (q (q (w 0x4442638499030e 0xcec252800309a6 0xab41d4827707f2 0x11140a44003801e) (w 0x134c2678277084e 0xc007831b098e 0x10f40a983308007 0x25401d830f05f2)) (q (w 0x179c2c4834904ba 0xac0048157090e 0x131c26582f10676 0xa52004c2310872) (w 0xa8c1d380d10826 0x81410380c500d2 0x944295835706a6 0x88c2b2830b02a2)))) (q (q (q (w 0x12640888187038a 0xfac21984470012 0x9ec17882ad07fe 0x129426384d30996) (w 0xe2a004c00f0006 0xac2039c26b06f2 0x664030828b0566 0x714128835700ae)) (q (w 0x8fc0398499030e 0x133c17883190a52 0x114c26384d30996 0xab4223843304ee) (w 0xc00784a50012 0xa2c29740038962 0xe2c17582db05aa 0x109c03c82dd096e))) (q (q (w 0x131c162841b04ee 0x3c00185e509a6 0x3e20084988013 0x126202bc003025d) (w 0x15c039c2ed03d6 0x121a001c0090006 0x86c266400981ee 0xfe01f848680af)) (q (w 0x2a6064818b036d 0x944114804d0001 0xe05880028003 0x57c0bd404d86d2) (w 0xe402940c98386 0x14e1b680028073 0x742000c00105d9 0xa241d2808f04fa))))))))) (q (q (q (q (q (q (q (q (w 0xadc0358291006a 0x1c41b284010072 0x127c244806f0486 0x106c1de8277084e) (w 0x39415a406b858a 0x1004095852b0106 0xb141de818700e2 0x1ac24c82ad0752)) (q (w 0xc026836b096e 0xe001816300a6 0x11ea026c0e5019d 0x1c40ec40538586) (w 0x6ec062854080d7 0xcd41d48031090e 0x12940c382ad0452 0x292035c2d100d6))) (q (q (w 0x1340dd408f8572 0x1360c385ab0106 0x1732035c06b0339 0x23c1ee40a58aaa) (w 0x33e24b84b705da 0x1aa068c0ab0af9 0x2dc061406b8162 0x3440f181e103b6)) (q (w 0xbfc06684c6816f 0x1264068c1870456 0xf6c15683a90206 0x132c035806504f6) (w 0x5540c081ba81c7 0x131c20180cd02b2 0xea426584cf010e 0x1c413d83db055a)))) (q (q (q (w 0xef41b280370802 0x12dc0ce8487058a 0x1ac24380e305ba 0x39609484c6806f) (w 0x11cc0dc40f78206 0x131c20180cd02a2 0x3dc05081f10406 0x9ec1ed82ad0752)) (q (w 0x1c403284990156 0xb7425b80370932 0x38c265806b00ca 0xc1c28a4037890e) (w 0xd4c08b804b034e 0x111c21981ef06ae 0x18413d83af055a 0x2ae03584c68143))) (q (q (w 0xd5c1a982a30529 0x104c05582f101c7 0x111c038806d0a86 0x61c041808b055a) (w 0xcb4080834e8157 0x1341788353091a 0x16ac0dd800d0746 0xea409b80ab0452)) (q (w 0x20c04382ad088e 0x1312006c4cf030e 0x72026c06b02c6 0x23c02680710116) (w 0x3416e84b700e2 0x17940ce80370996 0x7617884c6801b 0xe7c029830b09a5))))) (q (q (q (q (w 0xd4c2e181a70142 0xca41788121020e 0x111c219833f030e 0xbb4031806d055a) (w 0x131c26784cb05ba 0xef40068401096e 0x2c4035819d058a 0x3ec0b081ec801b)) (q (w 0x121413d83af030e 0x8cc05f833900fe 0x19424c800d00d6 0xb7412f84b6806f) (w 0x22c035804d82c6 0x19424c803700a7 0x7c090810a806f 0x2c19f832900d2))) (q (q (w 0xb141de80a70932 0xc6c09b803705da 0x1940398065001a 0x7ac1764037806e) (w 0x694149805680e7 0x3f407485150382 0x33409483330aca 0x10c420980e305e6)) (q (w 0x20c051854306d6 0xb24223831b010e 0xcd403884b700da 0xab41d48187001a) (w 0x121c04a8037090e 0xc9c1164057806e 0x6fc05d833302a2 0x1594051839301f6)))) (q (q (q (w 0x136428681bb05fe 0xea424380650116 0x8cc13d83db055a 0x15c04a818700d6) (w 0x3601b8487001a 0x3402bc1eb0669 0x14da006c037090e 0x1e41ee803b085a)) (q (w 0xafc0b340a1890e 0x103c05080948157 0x121c13b82c5084e 0x3401b8065092a) (w 0x156c23b400d8162 0x104c07182f10a12 0x1c403680630a86 0x20c045818700d6))) (q (q (w 0x53c01381ba806f 0xab41d48447006e 0x33a013c18702e2 0xb742ad816308de) (w 0xde032807f08fa 0xc42a780fb05bd 0x9c0f983bd014e 0x292013c171030e)) (q (w 0x153a050c4f501de 0x174c018814d009e 0xb141de80a108fa 0x1ac03280270922) (w 0x64241402782e2 0x108c22481c902d2 0x6e40df83cb09ea 0xc40a6854f018a)))))) (q (q (q (q (q (w 0x5c415682290752 0x66039807f03d6 0x12d425582ef0185 0x29c23780310176) (w 0x19416283bd05ba 0x6401b82ed02e2 0x66265800d004e 0xab41d4810301a1)) (q (w 0x15c035827b07b6 0x132c00c819d090e 0x8a419b81ba8033 0x11ea013c2ad0752) (w 0x13e2dc80378176 0x3ec0df85e1002d 0x13c10181ed04ce 0xebc0b8806b00ca))) (q (q (w 0x61c0138063030e 0x5e13d800d02e2 0x9e045806b009a 0x674013801700e5) (w 0xa7c1508234802f 0x2f40d2829d052a 0xccc2b280fd01d2 0x38c17980cd0252)) (q (w 0x150c1d184310826 0x22c0c3806d0146 0x111c1d48083010e 0xcd42434027855a) (w 0x1340388026809b 0x1672013c4870636 0x29c09d8565037e 0xcfc1de83a90406)))) (q (q (q (w 0x9c16282ad0652 0x3400c8017090e 0x7ac1768053001b 0x2c40328499001a) (w 0xe8c086400d894a 0x4a41998021023e 0x5e034806d0146 0xd405380230ae1)) (q (w 0x134c15c834a8033 0xa2c2d283488043 0x8e156844706ae 0x121a013c0d3090d) (w 0x3642434035822a 0x13e06e8486809b 0x121a029c0d5090d 0x5b42434057828e))) (q (q (w 0x1ce0b8848680d7 0x121a03fc113090d 0xbf4243408382d6 0x960128486810f) (w 0x121a03ac075090d 0x153c243408b8b06 0x28e2c084868143 0x121a052c0f3090d)) (q (w 0x6ac24340bf8b52 0x34611c8486819f 0x121a069c1d5090d 0x14fc24340d58aa2) (w 0x376157848681b3 0x121a074c255090d 0x67c24340ef86aa 0x35e06b848681e7))))) (q (q (q (q (w 0x121a07bc381090d 0x172424340fd831a 0x40e2a684868203 0x121a083c36f090d) (w 0xe3c243410b8266 0x4462128486821b 0x121a00ac015090d 0x4b4243411384c6)) (q (w 0x36e06d8486822b 0x121a08bc179090d 0x19c243411b82ca 0x16602c848680cf) (w 0x121a095c5a7090d 0x2dc243412d82ea 0x4ce00684b0816f 0x4de1b582d9096d))) (q (q (w 0xa09dc0cd0375 0xe0588133001a 0x3601580db0259 0x42a015c1e50005) (w 0xd02099c0030466 0x14c08380d904a6 0x30c1d08057017e 0xc01a821106ce)) (q (w 0xc8a0a3c1330962 0x3dc04b815103ea 0xd40fd82010406 0x42a0a4c003043e) (w 0x4cc0a3814902ee 0xc2417141338006 0x146c0a3c53704e2 0x117406f847f01f2)))) (q (q (q (w 0x109c257848b095a 0x10d413d84e304ee 0xf5c08440df858e 0xaac11382e3024e) (w 0x6405583050a6e 0x12a41ec80df08fe 0x111421384af095a 0x103413d84e304ee)) (q (w 0x37e01581f5058e 0x10a40bf801d0045 0x126200ec003012e 0xbc41a48529028e) (w 0x9ec2718277084e 0x3e605582c7086a 0x2bc084c4cf098e 0x132c00e848509a6))) (q (q (w 0x6cc011401d81f6 0x714178831f0002 0xb2424c84b1098e 0x133c01582c7086a) (w 0x134c0848485012e 0x7405880030996 0xa9c001400181f6 0x11c1c28574803b)) (q (w 0x51401880a70452 0x3140098151023e 0xc1418f85290686 0x138c13b844505e2) (w 0xac163843504f6 0x4e2678109098e 0x7424280af09a6 0x7609980010996))))))) (q (q (q (q (q (q (w 0x8e25882230931 0x3e406480190799 0x37c10584c70932 0xd1c04b819b090a) (w 0xfe4011820303fe 0x103413d84e304ee 0xac2658001058e 0x133c26980b10006)) (q (w 0xa000c133003a 0xdc07a401d81ba 0xb5c03c81f7015a 0xbc416d83490492) (w 0x126426384850a6e 0x9ec2718277084e 0x74267800301f6 0x409980b70996))) (q (q (w 0x6842e1844e806f 0xb4c03c828b05da 0xa941a4824905ae 0x14dc00c82f105b6) (w 0x109c24c84c704d6 0x103413d84e304ee 0x11e1568447058e 0x80404382e704ad)) (q (w 0x11ea056c0030a96 0xbb424c806301da 0x2dc01b80ad00f2 0xa01bc0010266) (w 0x4c400140af831e 0x3261078002818b 0xa01ac0350005 0x264001409b8136)))) (q (q (q (w 0x25e04b80028133 0xa06ec1f90005 0x7ec00140df8426 0x3d60ff800281db) (w 0xa07cc1fd0005 0x43c00141278402 0x1fe03f8002821f 0xa098c1970005)) (q (w 0x85400141458326 0x52628e8002828f 0xa0a6c5670005 0x21c001414f8856) (w 0x54e0158574810f 0xa0aac1950005 0x6b4001407580ea 0x5662cf800282af))) (q (q (w 0xa0aec3f50005 0x2fc001415f8b36 0x586015820c817f 0xa049c0930005) (w 0x61400141198232 0x35606a800282cb 0xa06cc0d90005 0x8640014005800a)) (q (w 0x5a6165800282cf 0xa074c0e90005 0x3cc00140ef81de 0x27604e800281e7) (w 0xa0b5c2110005 0x3f400140f781ee 0x5b61ac800281fb 0xa083c1070005))))) (q (q (q (q (w 0x434001410b8216 0x4460888002821b 0xa00ac0150005 0x45c00141718a96) (w 0x46e08d8002822f 0xa033c0670005 0x234001405980b2 0x23601581228007)) (q (w 0x2a2091c02b0511 0xac00b40a98056 0xae09984ca802f 0xdec0158047099d) (w 0xae05880fb0002 0x48410b832307b1 0x9dc222832d023e 0x12c1fb835682eb))) (q (q (w 0x54a024c0690092 0x132c023801f02ea 0x138c053800b06f6 0x1e4176804904f6) (w 0x133c1568447015a 0x4cc00080370056 0x20c08140018162 0x1c404781728017)) (q (w 0xb7425b84990592 0x2c400081630002 0x41b681d30003 0xae40e684c48003) (w 0xae25b82a90a06 0xd401bc31d0239 0xac14d80070016 0x95c14582c50836)))) (q (q (q (w 0xd403f80010236 0x11e039811c8057 0x408d800b006d 0xd403f8099000e) (w 0x8ec262400b8056 0x49c18e80f68057 0x27c021403781da 0x442021c46b043a)) (q (w 0xa1c02082e901d2 0x52402b80f10086 0x5c402e81010186 0xe00180d502da) (w 0xc020c31d017d 0x3bc001c113006e 0x2c000811b0466 0x894200848a8087))) (q (q (w 0x462025c3ff09c6 0x41c2eb815d02de 0x30c02b802500a6 0xdc06281310202) (w 0x2c000811b0086 0x402080ac806f 0x9ea01bc0370016 0x12dc0a880730096)) (q (w 0xb7410180f700f2 0x53a020c0ed024e 0x14c0038029039e 0x40406180570296) (w 0xdc02080c50262 0x2c4000811b0016 0xd4001833c8017 0x2c00081630236)))))) (q (q (q (q (q (w 0x2402d823c8007 0x95c14c80f3062a 0x58c1b5808704e6 0x2c0008009863a) (w 0xc4409640298006 0xf0424980070486 0x9ec27182ed0802 0xa403c809b0132)) (q (w 0x40b1836b096e 0x22014c0030016 0xa405b81f5012e 0xe000800b0006) (w 0x59407e823300b1 0x6f2004c03501b2 0x55c0038015009a 0xc940ac80ed043a))) (q (q (w 0x2404d8099017e 0x19401a80d102ce 0x21401381bc800f 0x9cc0a28005023a) (w 0x1c087807f06f2 0x36c02b400586da 0xc741b6800509a6 0x160018001025e)) (q (w 0x13405180850379 0x9408780dd022e 0x1c1b680050132 0x418e80010006) (w 0x8dc02284c68003 0x2ac15d82bd04c2 0x109c267826b0a6e 0x134c163843b04ee)))) (q (q (q (w 0x2c4001c4d30212 0x16119810b0996 0x12001c0030995 0x1212002c00101f6) (w 0x2c4269801302d2 0x1e119810b0996 0xffc011820301e9 0x12c405984d304f6)) (q (w 0x242002c005000e 0x2c400280078042 0x260e2835a800b 0xd407d80010005) (w 0x5601680748017 0x134c009801d0909 0x8cc00a800b0996 0x892005c001000a))) (q (q (w 0x1240a9811f0242 0xbb4053806d003e 0x2c24c80030962 0xffc2718447002a) (w 0x4119827b055a 0x2c4003800500f2 0x5404380748007 0x1e017808c800b)) (q (w 0xb0417880190072 0x133c26084c70996 0x9ec27182330216 0xb1c21d82c5081e) (w 0xc00081630932 0x8cc00240038162 0x3a40698594800b 0x2e01a8073021a))))) (q (q (q (q (w 0x9ec0e283ff0139 0x2c24c84d30962 0x400281630006 0xfc04981068027) (w 0x4c0fa803d0142 0x401a80050016 0xb8411a40058006 0x2e23e848f0a06)) (q (w 0xaf426080810909 0x134c1328235057e 0x132c04280c101be 0x71c0b0401380e6) (w 0x3840d78031034e 0x9a408e8303014a 0xe441118151024a 0x9ec1ff811b038a))) (q (q (w 0x1304269827708a6 0x46c00984b10932 0x4e00280010006 0x29425b83c50015) (w 0x11c05c826905ba 0x138c08d807300ce 0x964054400b84f6 0x92c104851b005e)) (q (w 0x9ec1f584c70996 0x88c0928277084e 0x9ec1ff81c50722 0x12c424c84c109a6) (w 0xc00080130016 0x1ec21b400b800a 0xbc4120812301ce 0x12cc1b280390486)))) (q (q (q (w 0x106c24784b90976 0x12dc0ee82c7086a 0xb14210827b09c6 0x58c1bd833b06d6) (w 0xb0417880068027 0xb1c21d84c70996 0xe413d84e30112 0x4c0b1827b09c6)) (q (w 0xc000800b0932 0x134a000c0b1000a 0xdb400081d3001a 0x6a411740018002) (w 0x12da001c3450322 0x2c400083750042 0x5c40b580c2800b 0x3e2003c0010256))) (q (q (w 0x1444061815f019e 0xd408780050002 0x99400884b08017 0x460358134801b) (w 0x126426980090961 0x2600580f90406 0x2bc08b804f0259 0x400280110186)) (q (w 0x2c401a8009021e 0x454180808a8013 0x1406b81710186 0x12da005c0090002) (w 0x24003400d801a 0x51c1ba800c800f 0x5c410180c309a6 0x1c05680d701ea)))))))) (q (q (q (q (q (w 0x1400580010012 0x1600082d10162 0x12dc16283bd001d 0x1403c800106ea) (w 0x1600083770162 0x12003c1db045d 0x392000c00106d2 0x3ec00084990076)) (q (w 0x14119814c800b 0x77c05d801a8013 0x132c18c84e68017 0x10d424c84cf098e) (w 0x4004800d858e 0x131c237813a8013 0xea4005836b0932 0x5fc0288055055a))) (q (q (w 0x5540b681270186 0x1600080050012 0x261148017014d 0x3ec07a400b8076) (w 0x460eb848a801f 0x80c263800f0279 0x13e4258815b00ee 0x42678011058e)) (q (w 0x2002c0b1000a 0xb141de831b0016 0x22005c499098e 0xec004c2c5077a) (w 0x60c0e081b4801f 0xe8c18580bc8023 0x1b408280ff05e2 0x8a409480090092)))) (q (q (q (w 0x4422382c7086a 0xec15683a9019a 0xe9412240118002 0x12403680eb020a) (w 0x111c11483330252 0x10d406682fb055a 0x132401d8013858e 0x419d80110056)) (q (w 0x2c24c8011898e 0xc6c0074005800a 0x1409b8000801f 0x241788012800b) (w 0x261bd833b0076 0x1605880050931 0x1a009c0fb02e1 0x3426380c90506))) (q (q (w 0x133c0eb84b0801b 0x40058499001a 0x13e409f400b800a 0x5f4001400d858e) (w 0x1406480f9015e 0x68c00040038016 0x38a00ac0030952 0x29c03481b30a8e)) (q (w 0x32c09c822906ca 0x111c16283bd0812 0x170c0c44017855a 0x5c0a18033085e) (w 0xb1c15684f90752 0x15242a283c705e6 0x140cd8001002a 0x4c00184a90636))))) (q (q (q (w 0x1a40c44003800a 0x400780028027 0x1e06480068007 0x93a001c0030931) (w 0x8a407f8105018e 0xb1c27c800d0282 0x360cd80010076 0xb0c24080b500bd)) (q (w 0x170c25b847700fa 0xd94053806100c6 0x3e16283bd0452 0x3c09c8013085d) (w 0x1c25485490a8a 0x66c008800d02a2 0xab41d4800b000a 0x1600184c30002))) (q (q (w 0xc00580090021 0x2c424c8001000a 0x1e404a80008007 0xa5c0ec40038006) (w 0xec00040038006 0xddc001c4990006 0x1e1b68002800b 0xde425b85db00dd)) (q (w 0x1c00184c709a6 0x4bc001c0b1000a 0x619a8000800b 0x2001c00305b9) (w 0xc24c84b700e2 0xb1000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2554531 : (runProg 5 (evenMask 217) (s2554531,get4 s2554531 0) p2554531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h123 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2554531 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),Z3620,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z622 15),(R u48 (R u39 Z2019 39) 48),Z3955,(R u15 Z622 15)⟩,⟨Z1032,(R u123 Z2635 123),Z1032,Z1032⟩,⟨Z1236,(R Z3094 u59 59),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z211 1),Z1620,Z3739,(R u1 Z211 1)⟩,⟨(R u15 Z726 15),(R u34 Z2122 34),Z4061,(R u15 Z726 15)⟩,⟨(R u18 Z1081 18),(R (R Z2724 u55 55) u61 61),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u18 Z1297 18),Z3324,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u72 Z388 72),(R u39 Z1751 39),Z3817,(R u72 Z388 72)⟩,⟨(R u82 Z907 82),(R u48 Z2242 48),(R (R Z4132 u62 62) u126 126),(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2883 u55 55),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1398,Z3488,Z1398,Z1398⟩⟩,⟨⟨Z512,(R u34 Z1922 34),Z3881,Z512⟩,⟨Z970,(R u48 Z2333 48),Z970,Z970⟩,⟨(R Z1205 u8 8),Z2968,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z1438,Z3559,Z1438,Z1438⟩⟩⟩,⟨⟨⟨Z88,Z1503,Z3668,Z88⟩,⟨(R u15 Z633 15),(R u72 Z2056 72),Z4034,(R u15 Z633 15)⟩,⟨(R Z1044 u17 17),Z2655,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1251,(R Z3123 u128 128),Z1251,Z1251⟩⟩,⟨⟨(R u65 Z233 65),Z1644,Z3762,(R u65 Z233 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2191 u47 47) u59 59),Z4073,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u82 Z1316 82),Z3333,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1852,Z3830,(R u1 Z420 1)⟩,⟨Z926,Z2276,Z4160,Z926⟩,⟨(R Z1178 u119 119),(R (R Z2907 u119 119) u128 128),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1404,Z3495,Z1404,Z1404⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z1943 98),Z3885,(R u15 Z524 15)⟩,⟨(R u18 Z981 18),Z2362,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1213,(R u127 (R u123 Z3049 123) 127),Z1213,Z1213⟩,⟨Z1455,Z3578,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1528,Z3704,(R u1 Z103 1)⟩,⟨Z651,Z2080,Z4044,Z651⟩,⟨Z1053,Z2678,Z1053,Z1053⟩,⟨Z1268,(R u63 Z3271 63),Z1268,Z1268⟩⟩,⟨⟨Z300,(R (R Z1655 u95 95) u128 128),Z3774,Z300⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z2218 u111 111),(R (R Z4078 u62 62) u126 126),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1113 82),(R (R Z2779 u50 50) u62 62),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1341,Z3341,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z440 65),Z1886,Z3854,(R u65 Z440 65)⟩,⟨(R Z941 u17 17),(R (R Z2302 u47 47) u61 61),(R (R Z4166 u62 62) u126 126),(R Z941 u17 17)⟩,⟨Z1182,(R (R Z2933 u59 59) u61 61),Z1182,Z1182⟩,⟨Z1413,Z3505,Z1413,Z1413⟩⟩,⟨⟨(R u15 Z531 15),(R u39 Z1971 39),Z3925,(R u15 Z531 15)⟩,⟨(R u82 Z999 82),Z2499,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1217,(R u127 (R u123 Z3056 123) 127),Z1217,Z1217⟩,⟨(R (R Z1471 u31 31) u61 61),Z3595,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1540,Z3721,(R u65 Z128 65)⟩,⟨Z663,Z2097,(R (R Z4049 u62 62) u126 126),Z663⟩,⟨Z1069,(R Z2697 u114 114),Z1069,Z1069⟩,⟨(R Z1285 u81 81),Z3317,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u98 Z1735 98),Z3803,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u72 Z817 72),(R u48 Z2229 48),Z4127,(R u72 Z817 72)⟩,⟨Z1135,(R (R Z2805 u114 114) u126 126),Z1135,Z1135⟩,⟨(R (R Z1366 u31 31) u59 59),Z3463,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1906 34),Z3866,(R u65 Z449 65)⟩,⟨Z960,(R (R Z2328 u111 111) u125 125),Z960,Z960⟩,⟨Z1189,(R u123 Z2952 123),Z1189,Z1189⟩,⟨Z1432,Z3540,Z1432,Z1432⟩⟩,⟨⟨Z618,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3938,Z618⟩,⟨(R u82 Z1011 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u72 Z1225 72),(R u127 (R u123 Z3063 123) 127),(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨Z1490,Z3614,Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,Z3632,(R u65 Z24 65)⟩,⟨(R u15 Z630 15),(R u48 Z2025 48),Z3959,(R u15 Z630 15)⟩,⟨Z1038,Z2647,Z1038,Z1038⟩,⟨Z1239,(R Z3096 u59 59),Z1239,Z1239⟩⟩,⟨⟨(R u1 Z212 1),(R Z1629 u31 31),Z3745,(R u1 Z212 1)⟩,⟨(R u15 Z735 15),(R u34 Z2125 34),Z4063,(R u15 Z735 15)⟩,⟨(R u18 Z1083 18),(R (R Z2726 u55 55) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u18 Z1299 18),Z3325,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u72 Z405 72),(R u39 Z1763 39),Z3823,(R u72 Z405 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2259,Z4153,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2884 u55 55),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1399,Z3489,Z1399,Z1399⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1932 98),Z3882,(R u15 Z518 15)⟩,⟨(R u18 Z971 18),(R u48 Z2342 48),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1208 u8 8),Z2969,(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z1439,Z3572,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1514,Z3680,(R u1 Z99 1)⟩,⟨(R u15 Z634 15),Z2064,Z4035,(R u15 Z634 15)⟩,⟨(R Z1046 u17 17),Z2656,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1260 u17 17),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),Z1646,Z3763,(R u65 Z237 65)⟩,⟨Z777,(R (R Z2193 u47 47) u59 59),Z4074,Z777⟩,⟨(R u82 Z1103 82),Z2753,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1319 82),Z3335,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u39 Z1866 39),Z3835,(R u1 Z421 1)⟩,⟨Z934,Z2285,(R (R Z4161 u62 62) u126 126),Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1406,Z3496,Z1406,Z1406⟩⟩,⟨⟨(R u15 Z525 15),(R u98 Z1948 98),Z3886,(R u15 Z525 15)⟩,⟨(R u18 Z983 18),(R u48 (R Z2458 u47 47) 48),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u72 Z1214 72),(R u127 (R u123 Z3050 123) 127),(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨Z1464,Z3579,Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1529,Z3706,(R u1 Z104 1)⟩,⟨Z652,Z2083,Z4045,Z652⟩,⟨Z1063,Z2680,Z1063,Z1063⟩,⟨Z1273,(R u63 (R u48 Z3272 48) 63),Z1273,Z1273⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1656 u95 95) u128 128),Z3787,(R u15 Z314 15)⟩,⟨(R u48 (R u15 Z787 15) 48),Z2223,Z4114,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u82 Z1115 82),Z2782,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1355,Z3424,Z1355,Z1355⟩⟩,⟨⟨(R u65 Z443 65),Z1898,Z3858,(R u65 Z443 65)⟩,⟨Z948,(R (R Z2323 u111 111) u125 125),(R (R Z4167 u62 62) u126 126),Z948⟩,⟨Z1184,(R (R Z2934 u59 59) u61 61),Z1184,Z1184⟩,⟨Z1421,Z3517,Z1421,Z1421⟩⟩,⟨⟨Z536,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3929,Z536⟩,⟨(R u82 Z1000 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u72 Z1218 72),(R u127 (R u123 Z3057 123) 127),(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3596,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z1551 u126 126),Z3722,(R u72 Z184 72)⟩,⟨Z664,Z2103,Z4050,Z664⟩,⟨(R Z1070 u81 81),Z2700,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1288,Z3318,Z1288,Z1288⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1739 98),Z3806,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u72 Z820 72),(R u48 Z2230 48),Z4128,(R u72 Z820 72)⟩,⟨Z1141,Z2859,Z1141,Z1141⟩,⟨(R (R Z1367 u31 31) u59 59),Z3464,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1910 34),Z3868,(R u65 Z450 65)⟩,⟨Z961,Z2329,Z961,Z961⟩,⟨Z1191,(R u123 Z2953 123),Z1191,Z1191⟩,⟨Z1433,Z3543,Z1433,Z1433⟩⟩,⟨⟨(R u15 Z619 15),Z2011,(R (R Z3939 u62 62) u126 126),(R u15 Z619 15)⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),Z1023,Z1023⟩,⟨Z1226,Z3071,Z1226,Z1226⟩,⟨(R (R Z1495 u95 95) u125 125),Z3616,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1501,Z3635,(R u65 Z28 65)⟩,⟨(R u15 Z631 15),(R u48 Z2028 48),(R (R Z3960 u62 62) u126 126),(R u15 Z631 15)⟩,⟨Z1039,Z2652,Z1039,Z1039⟩,⟨Z1247,(R u123 Z3099 123),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z231 65),(R Z1630 u31 31),Z3756,(R u65 Z231 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z2128 34),(R (R Z4064 u62 62) u126 126),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u18 Z1303 18),Z3327,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z406,(R u34 Z1802 34),Z3826,Z406⟩,⟨Z917,Z2265,Z4156,Z917⟩,⟨(R Z1176 u95 95),Z2898,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1401,Z3491,Z1401,Z1401⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1936 98),Z3883,(R u15 Z519 15)⟩,⟨(R u18 Z972 18),(R u48 Z2344 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1210,(R (R Z2991 u50 50) u62 62),Z1210,Z1210⟩,⟨Z1447,Z3574,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1525 u62 62),Z3684,(R u1 Z100 1)⟩,⟨Z643,Z2067,Z4039,Z643⟩,⟨(R Z1048 u17 17),(R Z2670 u50 50),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1262,(R u63 Z3269 63),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z238 65),(R Z1653 u95 95),Z3765,(R u65 Z238 65)⟩,⟨(R u15 Z778 15),(R (R Z2195 u47 47) u59 59),Z4075,(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),Z2757,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),Z3337,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1872,Z3837,(R u1 Z423 1)⟩,⟨Z935,(R (R Z2299 u47 47) u61 61),Z4163,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1407,Z3498,Z1407,Z1407⟩⟩,⟨⟨(R u15 Z529 15),(R u39 Z1962 39),Z3918,(R u15 Z529 15)⟩,⟨(R u82 Z997 82),(R u48 (R Z2459 u47 47) 48),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1215,(R u127 (R u123 Z3051 123) 127),Z1215,Z1215⟩,⟨(R (R Z1469 u31 31) u61 61),Z3589,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1534,Z3716,(R u65 Z125 65)⟩,⟨Z653,(R Z2086 u33 33),Z4046,Z653⟩,⟨Z1064,Z2690,Z1064,Z1064⟩,⟨Z1274,(R u63 Z3273 63),Z1274,Z1274⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1657 u95 95) u128 128),Z3789,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u72 Z814 72),(R u48 Z2224 48),Z4122,(R u72 Z814 72)⟩,⟨(R u82 Z1120 82),Z2783,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3445,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1900 u97 97) u103 103),Z3860,(R u65 Z446 65)⟩,⟨Z949,(R (R Z2325 u111 111) u125 125),Z949,Z949⟩,⟨Z1186,(R (R Z2935 u59 59) u61 61),Z1186,Z1186⟩,⟨Z1425,Z3524,Z1425,Z1425⟩⟩,⟨⟨Z612,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3930,Z612⟩,⟨(R u82 Z1007 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u72 Z1222 72),(R u127 (R u123 Z3061 123) 127),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1478,Z3602,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1552 u126 126),Z3724,(R u1 Z205 1)⟩,⟨Z713,(R Z2114 u97 97),Z4055,Z713⟩,⟨(R Z1074 u81 81),(R (R Z2721 u55 55) u61 61),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u18 Z1290 18),Z3319,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u72 Z329 72),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3810,(R u72 Z329 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2235 48),Z4129,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2878,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1388 u95 95),Z3465,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1911 34),Z3875,(R u65 Z452 65)⟩,⟨Z962,(R u48 Z2330 48),Z962,Z962⟩,⟨Z1197,(R u123 Z2954 123),Z1197,Z1197⟩,⟨Z1436,Z3546,Z1436,Z1436⟩⟩,⟨⟨(R u15 Z620 15),(R u48 (R u39 Z2013 39) 48),Z3944,(R u15 Z620 15)⟩,⟨Z1025,(R (R Z2619 u55 55) u59 59),Z1025,Z1025⟩,⟨(R u72 Z1228 72),Z3091,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3618,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1502,Z3641,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z632 15),(R u72 Z2053 72),(R (R Z4033 u62 62) u126 126),(R u15 Z632 15)⟩,⟨Z1043,Z2654,Z1043,Z1043⟩,⟨Z1248,(R u123 Z3106 123),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z232 65),(R Z1631 u31 31),Z3758,(R u65 Z232 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z2148 98),Z4069,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R Z2748 u119 119) u125 125),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u18 Z1306 18),Z3328,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1837 98),Z3829,(R u1 Z417 1)⟩,⟨Z922,Z2269,(R (R Z4157 u62 62) u126 126),Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2906 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1403,Z3493,Z1403,Z1403⟩⟩,⟨⟨Z522,(R u98 Z1937 98),Z3884,Z522⟩,⟨(R u18 Z974 18),(R Z2354 u62 62),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1212,(R u127 (R u123 Z3045 123) 127),Z1212,Z1212⟩,⟨Z1453,Z3575,Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1527,Z3686,(R u1 Z102 1)⟩,⟨Z650,Z2076,Z4040,Z650⟩,⟨Z1051,(R Z2673 u50 50),Z1051,Z1051⟩,⟨Z1267,(R u63 (R u48 Z3270 48) 63),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1654 u95 95) u128 128),Z3773,(R u65 Z239 65)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z2196 u47 47) u59 59),Z4077,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1109 82),(R (R Z2778 u50 50) u62 62),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u82 Z1332 82),Z3339,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1877 u33 33),Z3842,(R u1 Z424 1)⟩,⟨(R Z940 u17 17),(R (R Z2300 u47 47) u61 61),(R (R Z4164 u62 62) u126 126),(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2912,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1412,Z3500,Z1412,Z1412⟩⟩,⟨⟨(R u15 Z530 15),(R u39 Z1965 39),Z3923,(R u15 Z530 15)⟩,⟨(R u82 Z998 82),(R u48 (R Z2460 u47 47) 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u72 Z1216 72),(R u127 (R u123 Z3055 123) 127),(R u72 Z1216 72),(R u72 Z1216 72)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3591,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1538,Z3719,(R u65 Z126 65)⟩,⟨Z654,(R Z2089 u33 33),Z4048,Z654⟩,⟨Z1065,Z2691,Z1065,Z1065⟩,⟨Z1280,(R u63 (R u48 Z3274 48) 63),Z1280,Z1280⟩⟩,⟨⟨(R u15 Z317 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3800,(R u15 Z317 15)⟩,⟨Z815,(R u48 Z2228 48),(R (R Z4123 u62 62) u126 126),Z815⟩,⟨Z1129,(R (R Z2804 u114 114) u126 126),Z1129,Z1129⟩,⟨(R (R Z1364 u31 31) u59 59),Z3460,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1901 u97 97) u103 103),Z3861,(R u65 Z447 65)⟩,⟨Z950,(R (R Z2326 u111 111) u125 125),Z950,Z950⟩,⟨Z1187,(R (R Z2938 u59 59) u61 61),Z1187,Z1187⟩,⟨Z1426,Z3525,Z1426,Z1426⟩⟩,⟨⟨Z614,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3934,Z614⟩,⟨(R u82 Z1009 82),Z2594,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1223,(R u127 (R u123 Z3062 123) 127),Z1223,Z1223⟩,⟨Z1481,Z3613,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1606,Z3735,(R u1 Z206 1)⟩,⟨Z717,(R u34 Z2119 34),Z4059,Z717⟩,⟨(R u18 Z1077 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u18 Z1293 18),Z3321,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u72 Z332 72),Z1746,Z3813,(R u72 Z332 72)⟩,⟨(R u82 Z906 82),(R u48 Z2240 48),Z4131,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2880 u55 55),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1394,Z3467,Z1394,Z1394⟩⟩,⟨⟨Z497,(R u34 Z1916 34),Z3880,Z497⟩,⟨(R Z967 u81 81),(R u48 Z2331 48),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1200,Z2958,Z1200,Z1200⟩,⟨Z1437,Z3547,Z1437,Z1437⟩⟩,⟨⟨(R u15 Z621 15),(R u48 (R u39 Z2016 39) 48),Z3946,(R u15 Z621 15)⟩,⟨Z1027,(R (R Z2620 u55 55) u59 59),Z1027,Z1027⟩,⟨Z1235,(R Z3093 u59 59),Z1235,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z3619,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2554531 ok2554531)
