import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 2040001) (lf 1126029664986939562) (lf 126454441230366)) (node (lf 87421443301511) (lf 12027736542807803314182) (lf 16980599027) (lf 15436636262)) (node (lf 123705863938201) (lf 16443449557) (lf 3506479) (lf 123705863938201)) (node (lf 11879686285) (lf 1843423) (lf 3506559) (lf 11879686285))) (node (node (lf 900812294652502150) (lf 33539064504349) (lf 7584210991) (lf 15436374118)) (node (lf 85231410240267290920763402) (lf 15772262603) (lf 139105067245789) (lf 2031702)) (node (lf 1466531) (lf 123709622395033) (lf 3424599) (lf 1466531)) (node (lf 1450033) (lf 1013431976714764448) (lf 131951059927056) (lf 1450033))) (node (node (lf 9731956871) (lf 106115557073053) (lf 132506990543024) (lf 128654538260526)) (node (lf 86441664369572064459407374) (lf 114362766901390) (lf 2056415) (lf 138553498501216)) (node (lf 15503532199) (lf 9224371956933029675210) (lf 3309923) (lf 15503532199)) (node (lf 132503030833297) (lf 57731273482279) (lf 126454038577176) (lf 132503030833297))) (node (node (lf 1812127763) (lf 1630403) (lf 13724904574675183108148) (lf 1572950)) (node (lf 53328528793625) (lf 132506252353737) (lf 3244301) (lf 16644964464)) (node (lf 58827831894059) (lf 123709890928797) (lf 3506547) (lf 58827831894059)) (node (lf 1089973376486105250) (lf 136905372803241) (lf 128653330300956) (lf 1089973376486105250)))) (node (node (node (lf 1105927) (lf 11584834534455804051498) (lf 139104396091627) (lf 16644292638)) (node (lf 86871620378758) (lf 1035937878814244998) (lf 16846315755) (lf 16241279043)) (node (lf 106113677861009) (lf 9003002018649834406036) (lf 3326259) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 1826975) (lf 86871082516496) (lf 8707709976289488486540))) (node (node (lf 15944059559947) (lf 68723570745373) (lf 70926084186217) (lf 16241680498)) (node (lf 120409073901723) (lf 14027432139) (lf 139104664395965) (lf 126458467762266)) (node (lf 1417379) (lf 1794139) (lf 3359067) (lf 1417379)) (node (lf 62125695639569) (lf 63229100089443) (lf 85772107743256) (lf 62125695639569))) (node (node (lf 96217938911367) (lf 9298010295745849426076) (lf 64329148555315) (lf 13087752250)) (node (lf 122606352326799) (lf 1712209) (lf 8657969249) (lf 2031717)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3391851) (lf 8486285992611741450374)) (node (lf 132504104607889) (lf 13208364209366475784230) (lf 16644243480) (lf 132504104607889))) (node (node (lf 15944596496403) (lf 630857) (lf 139104664576213) (lf 1876160)) (node (lf 53328528744465) (lf 63227757748243) (lf 3244315) (lf 16913465468)) (node (lf 129205167038635) (lf 139103053717661) (lf 3252619) (lf 129205167038635)) (node (lf 16443154611) (lf 1925227) (lf 138548935098396) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 102816351084699) (lf 139104396091597) (lf 1572899)) (node (lf 32437673631771) (lf 14564335817) (lf 16846250171) (lf 16913031292)) (node (lf 7084274890716363292816) (lf 12617996333166656897046) (lf 3522875) (lf 7084274890716363292816)) (node (lf 91277957943850287122169894) (lf 106390194929471084095537184) (lf 12886081552) (lf 91277957943850287122169894))) (node (node (lf 112160656195725) (lf 139101174472891) (lf 111225344864161882050265136) (lf 102266258800686)) (node (lf 85837127663781805736280076) (lf 15906513101) (lf 1139548160517701820) (lf 16644784218)) (node (lf 1876141) (lf 12765570287955624935450) (lf 3539291) (lf 1876141)) (node (lf 106114751783081) (lf 8929260084949279064226) (lf 102264782405656) (lf 106114751783081))) (node (node (lf 783713206245908614) (lf 1432179320012783646) (lf 1666395090623021106) (lf 15369453626)) (node (lf 999887088878043278) (lf 14027432081) (lf 3260675) (lf 131956831289446)) (node (lf 15637749927) (lf 68725987057693) (lf 3375473) (lf 15637749927)) (node (lf 1466419) (lf 127008761233574) (lf 102265050841116) (lf 1466419))) (node (node (lf 1237015) (lf 1679561) (lf 9150688575524852891828) (lf 16241918066)) (node (lf 88521357598865) (lf 133055135768770) (lf 3440927) (lf 88521357598865)) (node (lf 1053944578930204834) (lf 1826911) (lf 3391869) (lf 1053944578930204834)) (node (lf 1466535) (lf 13355938164155175485482) (lf 102265185058846) (lf 1466535)))) (node (node (node (lf 13356032135) (lf 1126003273486450842) (lf 9298226494919463764140) (lf 1335382)) (node (lf 50029859659795) (lf 1663051) (lf 14020102025498824900668) (lf 15435874390)) (node (lf 417827) (lf 53332287348761) (lf 3342663) (lf 417827)) (node (lf 96768768688294) (lf 123709890961617) (lf 119856431841296) (lf 96768768688294))) (node (node (lf 17043571204103) (lf 139100906021037) (lf 132507057660081) (lf 119858445107246)) (node (lf 1302559) (lf 14027382927) (lf 1056831) (lf 128657893703776)) (node (lf 56628003282983) (lf 138003542139035) (lf 3440993) (lf 56628003282983)) (node (lf 132504104607919) (lf 1876195) (lf 10201251864) (lf 132504104607919))) (node (node (lf 114909770817673) (lf 106115489988768) (lf 1126034063570387122) (lf 16644522042)) (node (lf 18144022470681) (lf 16175079633) (lf 3482023) (lf 133056611369066)) (node (lf 1908905) (lf 123709890977949) (lf 3359091) (lf 1908905)) (node (lf 11289920812058490978322) (lf 132506789404873) (lf 119857237147676) (lf 11289920812058490978322))) (node (node (lf 47830836387863) (lf 1876173) (lf 16712114409) (lf 1597526)) (node (lf 123705863954577) (lf 14832804051) (lf 3178789) (lf 123705863954577)) (node (lf 12684992683) (lf 6376087639) (lf 3383707) (lf 12684992683)) (node (lf 1482905) (lf 129207851638955) (lf 10603905054) (lf 1482905))))) (node (node (node (node (lf 1335431) (lf 2039977) (lf 1126029114627145898) (lf 128653464518686)) (node (lf 10671562903) (lf 15503794375) (lf 16980599019) (lf 15705071722)) (node (lf 106113677893777) (lf 16443482325) (lf 3522863) (lf 106113677893777)) (node (lf 15906250925) (lf 15101321375) (lf 3539327) (lf 15906250925))) (node (node (lf 900812294652559497) (lf 68723570860085) (lf 7449960551) (lf 15704809578)) (node (lf 102815008792731) (lf 15772377291) (lf 139105067180253) (lf 16912449622)) (node (lf 1859747) (lf 136904298930329) (lf 3473751) (lf 1859747)) (node (lf 26941189365777) (lf 1013431976714698912) (lf 133050571571216) (lf 26941189365777))) (node (node (lf 96217938927759) (lf 139101174472877) (lf 132506722107568) (lf 131953073193006)) (node (lf 88521357615247) (lf 122059750981774) (lf 2048222) (lf 15705350250)) (node (lf 11745419399) (lf 9224371956933029675162) (lf 3424615) (lf 11745419399)) (node (lf 106114751733905) (lf 61029808365639) (lf 128653061865496) (lf 106114751733905))) (node (node (lf 3422773267) (lf 1663171) (lf 13724936101521842143284) (lf 14631305306)) (node (lf 53328528793617) (lf 132506252353681) (lf 3457297) (lf 138554572243056)) (node (lf 58827026554891) (lf 139103322218701) (lf 3539315) (lf 58827026554891)) (node (lf 4094074931) (lf 8855486620552901755048) (lf 131951865233436) (lf 4094074931)))) (node (node (node (lf 4764917767) (lf 11584834534455804051482) (lf 132507057873101) (lf 138549069316126)) (node (lf 1253401) (lf 14027399367) (lf 16846315739) (lf 16241942642)) (node (lf 123705863905425) (lf 48934106587159) (lf 3359035) (lf 123705863905425)) (node (lf 1433647) (lf 1843297) (lf 9663963152) (lf 1433647))) (node (node (lf 24740957921293) (lf 106115557187765) (lf 70926084186193) (lf 2031651)) (node (lf 119857371906203) (lf 14832738507) (lf 1139548161054703836) (lf 128657491050586)) (node (lf 1417385) (lf 51133398278171) (lf 3391835) (lf 1417385)) (node (lf 106114751783085) (lf 106993846205060452603936802) (lf 86871619387416) (lf 106114751783085))) (node (node (lf 10671480967) (lf 4228341807) (lf 64329148424243) (lf 12482953274)) (node (lf 87421577519247) (lf 62128917192721) (lf 3162371) (lf 2031845)) (node (lf 2751782921) (lf 68725987057755) (lf 3457387) (lf 2751782921)) (node (lf 7084346957107568115856) (lf 128108608413863) (lf 138548666662936) (lf 7084346957107568115856))) (node (node (lf 117108525703317) (lf 1646787) (lf 139104933028053) (lf 15436611686)) (node (lf 88521357631633) (lf 63228026183699) (lf 3522845) (lf 88521357631633)) (node (lf 129205167055019) (lf 139103053652125) (lf 3449251) (lf 129205167055019)) (node (lf 1548469) (lf 61030076801099) (lf 10603487262) (lf 1548469)))) (node (node (node (lf 13355835527) (lf 138001260109979) (lf 139104396091565) (lf 1573027)) (node (lf 50029859676187) (lf 15638077641) (lf 16846119099) (lf 14630469718)) (node (lf 8264866511433774596240) (lf 12617996333166656798742) (lf 3162431) (lf 8264866511433774596240)) (node (lf 91277957943850287122169870) (lf 106390194929471084095471648) (lf 9664225296) (lf 91277957943850287122169870))) (node (node (lf 112161729937549) (lf 103916399665309) (lf 111225898279995991998988336) (lf 12886327342)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 1139544861982818492) (lf 138553095848026)) (node (lf 1876149) (lf 12765570287405265141786) (lf 3318163) (lf 1876149)) (node (lf 97318524493969) (lf 8929278099347788546210) (lf 12886147096) (lf 97318524493969))) (node (node (lf 82209907429036952849072140) (lf 12953559217) (lf 138005018599603) (lf 126456320278586)) (node (lf 999887088878010510) (lf 15101206729) (lf 3293443) (lf 16644882534)) (node (lf 1450153) (lf 123709890978005) (lf 3457393) (lf 1450153)) (node (lf 63225878454323) (lf 1908841) (lf 12886179868) (lf 63225878454323))) (node (node (lf 17044108140563) (lf 1745097) (lf 9298262528114529304756) (lf 2031808)) (node (lf 106113677910169) (lf 133055538421954) (lf 3473695) (lf 106113677910169)) (node (lf 1053944579064422562) (lf 6510338139) (lf 3416479) (lf 1053944579064422562)) (node (lf 1368215) (lf 138004616011979) (lf 12886196254) (lf 1368215)))) (node (node (node (lf 7305658333200028598407) (lf 1126003273486385306) (lf 9298240007367613317292) (lf 14631067738)) (node (lf 32437673615371) (lf 58829979607051) (lf 14020102025498824769596) (lf 15704342614)) (node (lf 811043) (lf 136904298930389) (lf 3342667) (lf 811043)) (node (lf 96768768688270) (lf 123709890896033) (lf 123154966773776) (lf 96768768688270))) (node (node (lf 25840603766799) (lf 139100906021021) (lf 132506789224625) (lf 123156980039726)) (node (lf 86441664369572614550798358) (lf 13624729743) (lf 909407) (lf 131956428636256)) (node (lf 56628003266567) (lf 120410684874907) (lf 3490145) (lf 56628003266567)) (node (lf 132503030849681) (lf 1908965) (lf 119856968712216) (lf 132503030849681))) (node (node (lf 114910844690577) (lf 581699) (lf 1126033512673722546) (lf 138550948364346)) (node (lf 18144022470673) (lf 15101206673) (lf 3514795) (lf 16644915306)) (node (lf 1400875) (lf 139103053766869) (lf 3391859) (lf 1400875)) (node (lf 12550840499) (lf 132506789404841) (lf 123155772080156) (lf 12550840499))) (node (node (lf 47830433718279) (lf 1876181) (lf 16712114393) (lf 14631329882)) (node (lf 123708011454623) (lf 16443416787) (lf 3359023) (lf 123708011454623)) (node (lf 11611234445) (lf 6376087583) (lf 3408255) (lf 11611234445)) (node (lf 2039989) (lf 1126029664987136202) (lf 119857371365406) (lf 2039989))))) (node (node (node (node (lf 1597575) (lf 2039961) (lf 1941613) (lf 131951999451166)) (node (lf 10268893319) (lf 13490512007) (lf 16980599003) (lf 16107044931)) (node (lf 123705863938193) (lf 14832803989) (lf 3277107) (lf 123705863938193)) (node (lf 12684992653) (lf 1827035) (lf 83572547584016) (lf 12684992653))) (node (node (lf 2885787659) (lf 68723570860061) (lf 7449960495) (lf 16107044899)) (node (lf 120407194837147) (lf 1053962173263995074) (lf 139105067180221) (lf 123159932829786)) (node (lf 10773348927599370633250) (lf 1008925627771322520) (lf 3490135) (lf 10773348927599370633250)) (node (lf 26941189333009) (lf 1013431976446263456) (lf 16644177936) (lf 26941189333009))) (node (node (lf 10671497359) (lf 139101174472861) (lf 1085497268139327664) (lf 16644423726)) (node (lf 122606352326811) (lf 122059750949006) (lf 8658067569) (lf 16108003440)) (node (lf 15503581351) (lf 9224371956933029609626) (lf 3457383) (lf 15503581351)) (node (lf 132504104607913) (lf 13208364209916567371846) (lf 131951596797976) (lf 132504104607913))) (node (node (lf 5570453523) (lf 1728707) (lf 139104933028083) (lf 15033958496)) (node (lf 53328528777241) (lf 1728595) (lf 3522833) (lf 16644980850)) (node (lf 102816082665643) (lf 123709890863261) (lf 3178869) (lf 102816082665643)) (node (lf 7852171315) (lf 9150634525732254580904) (lf 133051376877596) (lf 7852171315)))) (node (node (node (lf 13355786375) (lf 11584834534455803985946) (lf 132507057873069) (lf 11678277678)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 16846315707) (lf 2031683)) (node (lf 123708011454617) (lf 47834326425623) (lf 3391803) (lf 123708011454617)) (node (lf 25841409253391) (lf 106390194929471084095537232) (lf 10939924496) (lf 25841409253391))) (node (node (lf 9887797121270329483274) (lf 106115557187757) (lf 70926084186161) (lf 2031779)) (node (lf 119859250954395) (lf 15906480331) (lf 1139548161054703804) (lf 131956025983066)) (node (lf 1876137) (lf 12765570287955625001034) (lf 3473755) (lf 1876137)) (node (lf 97318524526737) (lf 133606435250403) (lf 10200834072) (lf 97318524526737))) (node (node (lf 11745222791) (lf 4228341791) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 122606218076303) (lf 15101206733) (lf 3187075) (lf 16913309820)) (node (lf 11879653543) (lf 53332555816989) (lf 3539307) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 127558852821190) (lf 86871887822876) (lf 8855234388183685070992))) (node (node (lf 98966516727957) (lf 1679555) (lf 139104933028021) (lf 15705047146)) (node (lf 106113677910173) (lf 133605361361107) (lf 3359007) (lf 106113677910173)) (node (lf 837765199746654370) (lf 8265136760400524181660) (lf 3187075) (lf 837765199746654370)) (node (lf 2007221) (lf 13355938164705535475786) (lf 10940039198) (lf 2007221)))) (node (node (node (lf 11208417415) (lf 846779546229620890) (lf 132507057627309) (lf 1597603)) (node (lf 50031738724379) (lf 14027399305) (lf 2072701) (lf 15033172054)) (node (lf 8265006124671624741008) (lf 12617996332616565440534) (lf 3350935) (lf 8265006124671624741008)) (node (lf 91277957943850287122137102) (lf 106390194929471083827036192) (lf 13087408144) (lf 91277957943850287122137102))) (node (node (lf 1171471) (lf 139100906021045) (lf 132507057856721) (lf 13087653934)) (node (lf 8117414157133615939724) (lf 14966989003) (lf 1056879) (lf 15369764960)) (node (lf 1026919682631073954) (lf 138003542139083) (lf 3375457) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 827491) (lf 10201096216) (lf 132503030849705))) (node (node (lf 82209907429036952849072136) (lf 12953559201) (lf 1126034063570518226) (lf 128655343566906)) (node (lf 999886538786652302) (lf 16174948553) (lf 3326211) (lf 138553901154406)) (node (lf 15637815465) (lf 123709890977997) (lf 3482023) (lf 15637815465)) (node (lf 63225878437907) (lf 62129454243881) (lf 13087506460) (lf 63225878437907))) (node (node (lf 47830433718291) (lf 1876169) (lf 9298276040562678857908) (lf 16913006716)) (node (lf 123705863954585) (lf 7852433491) (lf 3490079) (lf 123705863954585)) (node (lf 7315234829) (lf 6510338135) (lf 3539325) (lf 7315234829)) (node (lf 11946737814) (lf 138004481728715) (lf 10603749406) (lf 11946737814)))) (node (node (node (lf 13745036271623) (lf 1126002723126591642) (lf 7584211051) (lf 15033720928)) (node (lf 50029859659787) (lf 12175328511995280900106) (lf 14020102025498287898684) (lf 16107044950)) (node (lf 1368227) (lf 123709622493337) (lf 3359063) (lf 1368227)) (node (lf 96768768655502) (lf 123709622460577) (lf 126453501706256) (lf 96768768655502))) (node (node (lf 87420906365063) (lf 106115557138589) (lf 132506990739664) (lf 15369355310)) (node (lf 86441664369572614550798350) (lf 122059750981830) (lf 778303) (lf 133055940280416)) (node (lf 11745435815) (lf 138003407855771) (lf 3514795) (lf 11745435815)) (node (lf 106114751766673) (lf 1941733) (lf 123155503644696) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 614467) (lf 2007157) (lf 1572931)) (node (lf 53328528793629) (lf 16174948497) (lf 3547567) (lf 138554169589866)) (node (lf 58827026571307) (lf 139103053766861) (lf 3424627) (lf 58827026571307)) (node (lf 133603213615283) (lf 136904835915945) (lf 15369207836) (lf 133603213615283))) (node (node (lf 47830836371475) (lf 1026937276964864194) (lf 16712016089) (lf 15033983072)) (node (lf 88521223381137) (lf 14295916693) (lf 3408175) (lf 88521223381137)) (node (lf 15906218155) (lf 6376054815) (lf 3441023) (lf 15906218155)) (node (lf 1581225) (lf 1126029664987136170) (lf 123155906297886) (lf 1581225))))) (node (node (node (node (lf 13020446854) (lf 1531963) (lf 68727060930667) (lf 133051511095326)) (node (lf 10671546503) (lf 15503777927) (lf 16980598971) (lf 16107724912)) (node (lf 123708011454621) (lf 16443416725) (lf 3309875) (lf 123708011454621)) (node (lf 15906349229) (lf 14967070879) (lf 85771570872336) (lf 15906349229))) (node (node (lf 5033385995) (lf 68723570810909) (lf 7449927727) (lf 16107462768)) (node (lf 120409073885339) (lf 7315496973) (lf 139104664527069) (lf 15369715802)) (node (lf 1384611) (lf 1117012018828214424) (lf 3539287) (lf 1384611)) (node (lf 62125695688721) (lf 1859683) (lf 138548129792016) (lf 62125695688721))) (node (node (lf 11745239183) (lf 139100905906333) (lf 1990771) (lf 12886425658)) (node (lf 88521357582479) (lf 122059348295822) (lf 8658067553) (lf 16242221170)) (node (lf 15503515783) (lf 9224371956382669815962) (lf 3359083) (lf 15503515783)) (node (lf 132503030800529) (lf 13208364209916567371814) (lf 133051108442136) (lf 132503030800529))) (node (node (lf 82814444134824463330082835) (lf 1859779) (lf 136905641320629) (lf 1572965)) (node (lf 53328528777233) (lf 63228026216531) (lf 3490067) (lf 138554706460786)) (node (lf 129204361732267) (lf 139103322218653) (lf 3342709) (lf 129204361732267)) (node (lf 1482931) (lf 9150666052578913616040) (lf 16644276252) (lf 1482931)))) (node (node (node (lf 10134610055) (lf 11584834533905444192282) (lf 139104127639725) (lf 12483584058)) (node (lf 1269787) (lf 15638012103) (lf 16846250203) (lf 2031811)) (node (lf 123708011454609) (lf 12617996333166656897094) (lf 3473723) (lf 123708011454609)) (node (lf 61026049810447) (lf 106389051217826615441096736) (lf 102264245534736) (lf 61026049810447))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 111225898279995991999184944) (lf 16912769148)) (node (lf 51129237069837) (lf 14832771277) (lf 1139548161054572732) (lf 133055537627226)) (node (lf 1482925) (lf 12765570287955625000986) (lf 3490139) (lf 1482925)) (node (lf 132503030849709) (lf 8634112179769926238370) (lf 10939990040) (lf 132503030849709))) (node (node (lf 11745353871) (lf 4228243487) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 999887088878043286) (lf 16174948557) (lf 3227907) (lf 128658296356966)) (node (lf 1384615) (lf 68725718605853) (lf 3285391) (lf 1384615)) (node (lf 8855301943827363070096) (lf 127558852821158) (lf 10940022812) (lf 8855301943827363070096))) (node (node (lf 116560313385109) (lf 1745091) (lf 9298276040563618513076) (lf 16107700336)) (node (lf 123705863954589) (lf 119860996235458) (lf 3408159) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 9298154428528259072156) (lf 3375485) (lf 1053937981860438178)) (node (lf 16443220149) (lf 13355938164705535475754) (lf 95668115193886) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 1126003273486450858) (lf 8855504637150434525356) (lf 704547)) (node (lf 32437673615379) (lf 15638143177) (lf 68727329366109) (lf 1876054)) (node (lf 319523) (lf 1777753) (lf 3547567) (lf 319523)) (node (lf 97318524477583) (lf 106390194929469984315408416) (lf 9664380944) (lf 97318524477583))) (node (node (lf 17043571204107) (lf 103916399599773) (lf 132507057856689) (lf 11677646894)) (node (lf 8117414157133615890572) (lf 14027415695) (lf 1056863) (lf 126458870415456)) (node (lf 1368103) (lf 121510733373595) (lf 3408225) (lf 1368103)) (node (lf 106114751783057) (lf 958565) (lf 13087473688) (lf 106114751783057))) (node (node (lf 97317584773263) (lf 12953460897) (lf 1126034063570518194) (lf 131953878499386)) (node (lf 1318945) (lf 14027399313) (lf 3416479) (lf 131957099724906)) (node (lf 1384585) (lf 139103322218715) (lf 3506545) (lf 1384585)) (node (lf 11289668610479358230546) (lf 136905372803303) (lf 10469687324) (lf 11289668610479358230546))) (node (node (lf 17044108140551) (lf 1745101) (lf 136905641238745) (lf 704579)) (node (lf 106113677910161) (lf 14564368595) (lf 3522847) (lf 106113677910161)) (node (lf 11879686315) (lf 6510338079) (lf 3359103) (lf 11879686315)) (node (lf 1581237) (lf 138004481728683) (lf 13087522846) (lf 1581237)))) (node (node (node (lf 84122371432583) (lf 1548349) (lf 7584211047) (lf 1876131)) (node (lf 50031738740763) (lf 14698520779) (lf 139105067245805) (lf 16241279062)) (node (lf 1400995) (lf 136904298930377) (lf 3408215) (lf 1400995)) (node (lf 96218677297294) (lf 1013431976714764496) (lf 128652524994576) (lf 96218677297294))) (node (node (lf 96216999387271) (lf 139101174472885) (lf 132506990739632) (lf 126455514972206)) (node (lf 86441664369572614550765582) (lf 999913480043151502) (lf 1720445433782452286) (lf 16644833376)) (node (lf 11342766215) (lf 138003407790235) (lf 3539297) (lf 11342766215)) (node (lf 132504104607917) (lf 2007269) (lf 15369175064) (lf 132504104607917))) (node (node (lf 7674638256168252850316) (lf 811075) (lf 68727329415221) (lf 1597632)) (node (lf 18144022437905) (lf 132506252353741) (lf 3383707) (lf 133057014022256)) (node (lf 58827831877675) (lf 139103322218709) (lf 3473779) (lf 58827831877675)) (node (lf 16308986035) (lf 136905372803273) (lf 126454307012636) (lf 16308986035))) (node (node (lf 47830836371463) (lf 1630279) (lf 136905574121688) (lf 1876163)) (node (lf 106113677893785) (lf 14832836821) (lf 3457327) (lf 106113677893785)) (node (lf 12685025453) (lf 15101321435) (lf 3473791) (lf 12685025453)) (node (lf 1581209) (lf 1062978719843958954) (lf 15369224222) (lf 1581209))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bae2c881a70c65 0xb0a376c29104f9 0x18fa377c2c70516 0x190a31fc6d10842) (w 0x18fe31f841f084e 0x13b2378c03b0325 0xb4416144ed8af2 0x13ee2bc84fa85a3)) (q (w 0x14d2379c56b0a71 0x15dc25f46f589da 0x15e42bb46f789be 0xe542bbc4bf0a6a) (w 0x1bee2bc850a8df3 0x13642a246fd8a6a 0xd021e4c3c90a8b 0xaa437646ff8546))) (q (q (w 0x137427b4701858a 0x1c160b5819e8e07 0x64427dc4fb0aa1 0x1ab41a685e28e0f) (w 0x16062c084be8e13 0x13dc25f84dd0b05 0x13fc2aa84f289ef 0x1c3613f82c48e17)) (q (w 0x1c3e16580e90729 0x1b42388c24b0c65 0x2f2389c41d0846 0x1c041634715813e) (w 0x1c5e0b081928e03 0xf9238cc121000d 0x11d21e5c28f0796 0x5f4256471b83da)))) (q (q (q (w 0x3ec069471d82f2 0xd5c33a471f8706 0x10f2390c6630cca 0x8bc32d47238812) (w 0x8ec32347258cea 0x14da11dc725048a 0xe92392c5710ae6 0xf7c23f472785b2)) (q (w 0x1cae02780d08e53 0x1cb633c8619000d 0x1cbe3178691000d 0x17ea398c53d0a75) (w 0x15e4294473386f2 0x143239ac5350a53 0x183c00347378ae6 0x186c003460f8c92))) (q (q (w 0xde4351461b8cf6 0x184c00347398d66 0x19f4003473b8cbe 0xb4c13e461d8c3a) (w 0xe941b1835f0e7b 0xd5439e473f8742 0x15f62be84be8e7b 0x9f41b182cd0745)) (q (w 0xe0439f8321063a 0xd8c1af827c8e83 0x1d160c182588e87 0xd123a3c2430962) (w 0x1d26242835d053e 0x198227fc4d909fd 0x9f23a5c66506ea 0x1d3e334874d859a))))) (q (q (q (q (w 0x1d462f9837d0cc1 0x1d4e34b83790d4d 0x9f430fc61f000d 0x98c13283408eab) (w 0x1d660e8820a8eaf 0x1d6e1de83bf0955 0x13c43aec56b0a41 0x14723b0c3130ebf)) (q (w 0x9342f9451d8af2 0x140e26e85028ec7 0x1d9612181ab04b1 0x14d21aec35d04f9) (w 0x15cc2b847678a3a 0x13d626d84f48ae3 0x136e26d853b0725 0x186634b86190269))) (q (q (w 0x18be366862f0269 0x1a5e027838901a9 0xff2366c725072d 0x12142614769875a) (w 0x1db61c084c28ed7 0x147c295c5730a55 0x1afa3b8c32f0edf 0x132435f4773898e)) (q (w 0x1dde0df82588eeb 0x14416247798486 0x1df613082888ef7 0x18c23bfc761017d) (w 0x17c22f7c5ef049a 0x17be2f7824f0496 0x1a4a318c7330bf1 0x18c6318837d06f6)))) (q (q (q (w 0x1a399c145033d 0x93c31947818bee 0x99c1e847838be6 0x5f40cc478584c2) (w 0x1e1e16c81af0882 0x1e26304837d0d41 0x18363068635000d 0x1e2e2ed80930d49)) (q (w 0x1e361dc83bf08a9 0xf920a4c11d0291 0x1e3e220843f0526 0x1e46211841f0dad) (w 0x1b8227bc4f7017d 0x76c10b47758eea 0xa5c22147938456 0x13642a947958522))) (q (q (w 0x1b5c21286428aa7 0x108420e86408c87 0x109435c46418c86 0xd3c352463b8c76) (w 0x1002321c5db0d82 0x106a200c179030e 0x151a3cbc3bd0562 0xa1c16245478af2)) (q (w 0x8940b0820c8f33 0x15762b5855c8f37 0x1cb22acc5790ab1 0x54c0e545798096) (w 0x9260f582488f3b 0xb3c3cfc3bd0831 0x132a3d0c443087e 0x49400084f90ada)))))) (q (q (q (q (q (w 0x156e2b9855a8f47 0x132e26684cb0001 0x1a266c28b0ef9 0x5c16247a5810e) (w 0xb1c26682c28f4f 0x1ea60bb8170899b 0x19123d5c19f033a 0x9f23d6c65902c2)) (q (w 0x137428847af85aa 0x48c1dc83b089bb 0x144637d856e8763 0xb1a37dc04b01a5) (w 0x10241fe47b18546 0x1ed620484aa8f67 0xd041aec35b06b9 0x1ee618084708f6f))) (q (q (w 0x66a3ddc5550a95 0x15223dec17902fe 0xbb41a045498ae6 0x1efe21c84168ae7) (w 0x10f2104c4dd0411 0x13ec0c947c187b2 0x1f0e18184b089f7 0x1f161318265068d)) (q (w 0xe7a39ec3530e79 0x13c30647c785b2 0x101c24e47c98096 0x1f36025873a8f97) (w 0x1f3e3a88371058e 0x184c3e78019000d 0xdc426147cf8cbe 0x12c00a80d48fa3)))) (q (q (q (w 0x1f3c3e8833f000e 0x19843a883790cc6 0x1f3e309865f06e2 0x10ca3e9c33b01a9) (w 0x15ac2a147d5880e 0x197c169874e8a87 0x1d3e1aa827c8ad7 0xb0a3ebc2ff04f9)) (q (w 0x5541f247d9809e 0x1f423edc43d0882 0xcfe32f82a5067e 0xcfe19f829f0159) (w 0x1f7633183790cc1 0xcfe19f87df8546 0xe8a3f0c0a50ea1 0x19943f1c5f301de))) (q (q (w 0xdcc1bd82ab0552 0x197c1b88663054a 0x1d423efc7df0fc2 0x1f7c19f87dd0152) (w 0x1f7e18f827c867f 0xcfc1b880d50ea1 0xcfc3e68750867f 0xb4c0ab8022867f)) (q (w 0x34c15f805901ea 0x1d4439d804b0036 0x1d2c19f87cf06e2 0x11fc0f684728047) (w 0x55e3e680d481eb 0x10bc0c883c107dd 0x13642a884fd0a96 0x143428784df09ae))))) (q (q (q (q (w 0x894203820d0a16 0x58425e84bb096e 0xb0c009873a857f 0x11ce011833f06e2) (w 0xafa26bc3530e9d 0x130a15fc6330dd6 0x1eac15f44d9867a 0x191c3e786130cd6)) (q (w 0xa1c00342bf8cda 0x12142478675057e 0x2942e984d90682 0x198c06a808f0152) (w 0xb64337866106f2 0x197c1b882b905b6 0x8c239833f0c26 0xd4c3ee42bf8ea2))) (q (q (w 0xa2c15f82af04fa 0x8c334865f08e6 0x5641f140238e96 0x197c3d242bf88fe) (w 0x1d44011833f8c26 0xf061e0842e8047 0xb1a1f1c2d30e99 0xdc413083470196)) (q (w 0x58427d84328197 0xd43e48407034e 0xb1c34886830c92 0x32c242848f0926) (w 0xb6c16c85950d0e 0xdc413082bd0592 0x32e25e84bb096e 0x10be3cb81870e89)))) (q (q (q (w 0xaf2239c04f058d 0x12441fd44d985b2 0x19ec1bc867889bf 0x186c1bc872c89f7) (w 0x142e0a7814889fb 0x16bc003450d83ea 0x7ac12c450f8b6e 0x12a40f784748a97)) (q (w 0x49e09380068953 0x7d22d7c2e104f9 0xabc1d045b783be 0x9c413b8327074a) (w 0xf561ea83c68c27 0x19e61d182910741 0x193233dc3010955 0x13ea3a2c64b06f2))) (q (q (w 0x32e13182650196 0x13ee31b83790c71 0x19d21d7c3b9075d 0xb2c1ca4637898e) (w 0x155e29e85568c73 0xbb41a1830308a9 0x1d3615182bc8e97 0xe423a7c15908fd)) (q (w 0x1e5e05d87518dea 0x1e961be80790175 0xe423d5c2250419 0x14ac2bd45778aee) (w 0xd2c25f832d0f9f 0x12aa3eec373098e 0xacc20c47e1830e 0x1f960e2843e8833))))))) (q (q (q (q (q (q (w 0x1f9e20e840707d9 0x110a26cc38109b1 0x1d9c1ca47e987ae 0x93405d47eb8626) (w 0xc7413e47ed813e 0xc6c3ef431d8642 0x16be16f85ae8643 0x110c21e81830831)) (q (w 0x1f7e37a83948833 0x1fbe12680910175 0x12aa3f8c48d0985 0xd2c19847f38902) (w 0xb14008877a8feb 0xcbc39a83908fef 0x135428a851a8e6b 0x14ea14ec001053a))) (q (q (w 0x1bcc1c8451b8aae 0x1d7c05f45218a42 0x1f7c05d453b8622 0x1bce1a685768aaf) (w 0xf3a3b0c7610175 0x12fa3efc14107b6 0xd442bb457b8af6 0x1fee1a585768ff3)) (q (w 0x11fa3fec10d0e81 0x14f42924435886a 0x1ffe24484c28a4b 0x83c400c4dd0b05) (w 0x144424e4803897e 0xb0c00982bc8a23 0x201e112820a900b 0xf3a404c2d91009)))) (q (q (q (w 0x201414441418282 0x27c4014289857a 0x5061ee81409017 0xf7629c875d0621) (w 0xf4229cc2010c65 0xf5c23f480d850e 0x204600882c4901f 0xa22409c4650fe5)) (q (w 0x9f41f188158542 0x116c0f48474902f 0x14f429741e988aa 0x200640084be8a5f) (w 0xcba3f9c35f0fe5 0xe923e7c4bf0f9e 0x1f1a40cc3a305fe 0xf5c21e47c78702))) (q (q (w 0x2076244876c9037 0xeba1d8c2670761 0x4840f043af8246 0x78613282ee8243) (w 0xeca177c3bf08e1 0x47c0b643b38246 0x5c608f817082db 0xbc20b7c11f02dd)) (q (w 0x99417942f184ca 0xf2e1dd83ca85e7 0x1c6a237c3bf08dd 0xefc23a4471877e) (w 0x5ce08f817288eb 0x105a152c2630549 0xeec1f34417877a 0x106e1de841a87cf))))) (q (q (q (q (w 0x1d221f2c3bb07c9 0xe243ec471b870a 0x1ee61df87b88e93 0x11ca3d4c11f0f51) (w 0x12243b444738712 0x12a618184a88ed3 0x1182231c3b708c5 0x4640ec43b7876e)) (q (w 0x46608c81d683b3 0xeaa0ebc25b0501 0xef43df411b8236 0xeae1bd87ec8503) (w 0x1fd2230c3811011 0xe1437f47bf86e6 0x1c3e264870e8dff 0x18e239fc3810e7d))) (q (q (w 0x122c3a546398992 0x97612e829c8e97 0x1faa14ec5ed0f01 0xdcc3fd45ed86ea) (w 0xdde1bb85568f03 0x1a2abc3730e69 0x37c1d541298252 0x134e26980008e6b)) (q (w 0x226ac4d50001 0x134400044cf899e 0x19e27380668003 0x942092c4f90249) (w 0x160c25f42518a26 0x12fe2bf84be89a3 0x19a271c55509c5 0x145c27240678a7a)))) (q (q (q (w 0x139e28b84ea89cb 0x133a128c56d04a1 0x153c00044cf8ad2 0x134e29984d28003) (w 0x1352275c5150a11 0x47400344d58a2a 0x48e0918006823b 0x1a08fc11f000d)) (q (w 0x18a400344f98c42 0x144e31380068a13 0x1a28ac5cf000d 0x188c00345178c5a) (w 0x1e2c680068a67 0x4d2001c0030269 0x97c08d41358c2a 0x19fc30f411b876a))) (q (q (w 0xebe13383ae84bf 0xf2a1d9c3b90765 0xefc25443b582a2 0x48e13381228797) (w 0xa0209ac67f0269 0x123c37f42818562 0x13e634084f88953 0x144a284c68b0a11)) (q (w 0x175428a45138d0e 0x145e34785168a2b 0x1a299c6830a65 0x92c3cd40078b2a) (w 0x131e26387808a7b 0x60c09583e50885 0x254403454f8f3e 0x14e629c86448aab)))))) (q (q (q (q (q (w 0x130a2b4c4810985 0x440fa456d8916 0x160e00187188aff 0x8622c6c2b30881) (w 0x5e40b745958156 0x141a2e7c21d0432 0xa7c144450789a6 0x115c17d845a8bab)) (q (w 0x185615282bc85f7 0x10f422181830f3d 0x12bc0c384168c3f 0x962311c7f30c43) (w 0x14ac2bd46278482 0x18b60f084548c53 0x1162306c0030c19 0x24c3d2467f85ca))) (q (q (w 0x1a1e1eb84188d03 0xc4404782e50685 0x160427a80ba8d17 0x1e0615282888dff) (w 0x126c2aa844b065d 0x1e6e20684408aab 0x106a3ecc0790dfd 0xfec20187eb82fa)) (q (w 0x1fce008811c8fdb 0x1c3201ec03d01a5 0x1e92386c313006a 0x8b412c47f581be) (w 0x23c05d47fb837e 0x188631084aa8177 0x11ac255480788d6 0x1fb615187ec9013)))) (q (q (q (w 0x15561a780950aa9 0x18320f7c1ef0961 0xdac13e460d8c7a 0xbfc33d436986d2) (w 0x18f60e4825886d7 0xa4e2208293087d 0xe4233dc3ad07f5 0xf3a392c49b0e4a)) (q (w 0x86a40fc3d1051e 0xf741c848218462 0xa4414b872287bb 0x208e2d783a28e47) (w 0xd0c22c808f0eb1 0x1e427b47598916 0x137c0b4841a904b 0x5a410d441b8806))) (q (q (w 0xf6430f44df845a 0xacc3f543d984e2 0x16023f5c3fb0806 0x79c09044db89b6) (w 0x21c0a3812183ea 0x3d618180f4904f 0x1bb2414c3d7101e 0x10f2376c2ff055e)) (q (w 0xbc41a0440b8816 0x103c11c84b08683 0x38403c85ec9057 0x15f42ae844c8bdb) (w 0x8cc0ed8218905b 0x103c12384b08467 0x1244261482f8906 0x102e2d7840a9063))))) (q (q (q (q (w 0x12b2419c2af04f9 0x8942aa48358826 0x1fac13b83408aab 0x123c26147eb8fda) (w 0xaf414682888fdb 0x20e624184c2906f 0x97428c826903ad 0x2c013806109aa)) (q (w 0xc44187832d065e 0x9760be816c83af 0xafa134c3a90789 0x12b215fc27308d6) (w 0x201c13e44d5881e 0xd74404827c8a33 0xa8c3f54807890a 0x202628d84328fd7))) (q (q (w 0xf120ebc2e703ad 0xaac3eb483b84fe 0x20f638183aa8faf 0x10f2168c2a105a1) (w 0xb3c3d7483f855a 0x205613888148f5f 0x1024391836b04f9 0x153e156854e86d7)) (q (w 0x187a420c18704b1 0x153c3ed483f907e 0x147429481d68a9f 0x4620ebc3910a6a) (w 0x77c22c45058a0a 0xac6158827c88b3 0xc42421c277082d 0xb9c187484585ce)))) (q (q (q (w 0x1e4173853a908f 0xcb43b783148a77 0x1fae24787ea9093 0x1852425c3811071) (w 0x1c8c30a484d851a 0x10f2391c271051a 0xc7c3a1484f88fa 0x1912428c3a50746)) (q (w 0x1fdc1e848538402 0x215616683208fef 0x18e242bc3570f8d 0xcba404c2cb1012) (w 0x7dc3064859812a 0x216e1d684028c1b 0x1f5242ec2250939 0x27426947d5883a))) (q (q (w 0xd8413e40998132 0x155a269c39f06ca 0xb9c3b8485f869a 0x1ea40cf4771908e) (w 0x1e43bf47a9833a 0xc6c20583208eff 0x218602782c48817 0xc3a431c2a90549)) (q (w 0xe8a3b7c3330ede 0x6f4313486585b6 0x21a60bf844090cf 0x2f2435c0950a79) (w 0x1eda436c09306f6 0x1b343e547b7890a 0x3d423f46cd8596 0x4ac0d7878e81eb)))))))) (q (q (q (q (q (q (q (w 0x21be24984c28f97 0xd1c1a282f91065 0x218e43182c49067 0x1cb2438c1430f51) (w 0x4740cf4873810e 0x98c2394875823e 0x9741fd447384c2 0xa2c419425d8806)) (q (w 0x482145c2c70586 0x89428844038a16 0x142e25b886b069e 0x4e609d81390f45) (w 0x4ee3ea851b072d 0xb20c8c5030321 0xf42016c4cf09c2 0x86a1cbc0110026))) (q (q (w 0xdc43b544e18926 0x146e09b81f48a23 0x1afa419c2010d41 0x21e601188778402) (w 0x8a178c2f905e1 0xdd643c83751066 0x8a43cc71f0045 0x21c27e487b81f6)) (q (w 0x12c30d44fd8c62 0x18c41b884fd01a6 0x21541d1487d86f2 0x21fe1ba83710742) (w 0x21f2440c2ab0549 0x21f6318837510f6 0x1df2441c28f0ef9 0xac3d1477d851a)))) (q (q (q (w 0xf7c21e40298052 0x17cc07185908057 0xd441c847a38cca 0x82610484d0910b) (w 0x1b1e36380030a11 0x221e0cc817902e1 0x194632880030c1d 0xc08f811d0331)) (q (w 0x1fcc0cc4889826a 0xe2437d47f38336 0x17fc001829c8df7 0x12b418182ee9117) (w 0x19a4001873a911b 0x50c04281f4911f 0x6640f882149123 0x115c17d84709127))) (q (q (w 0x2256024873a88e3 0x225e008804f0291 0x22660ff82050ce5 0x191a44dc1470e75) (w 0xa1c00d47118e22 0x227e1d683d0913b 0x85a450c1430e75 0x223441548a383d6)) (q (w 0x20ae11c840f0906 0xbba078c0f10079 0xbec0f047c38f86 0x67c0b387a8911b) (w 0x229620987ca82cf 0x11ba0f3c1e71145 0xd342f4446f8f86 0x12e442f45e98696))))) (q (q (q (q (w 0x228e2d784428f87 0x10fa00ec01d0051 0x2a427040298812 0x17641a886b289c3) (w 0x119425648a78bd2 0x148629088449153 0xf7625e84b907b9 0x19fa455c2b3082d)) (q (w 0x9cc1b7467f88ba 0x229c321436f84e2 0xdbe1b786788c87 0x672453c8ab095d) (w 0xdb2455c00f002a 0xda4157874306ba 0x51430048ad8606 0x22be21284230a72))) (q (q (w 0x22c60be81830331 0x9cc13585af07b1 0x10240f787b487b3 0x1ed6157836c83df) (w 0x22b625688ad0961 0x17ca459c3d7087d 0x17dc16a88ad0486 0x12b22fbc4130bfe)) (q (w 0x8d6243846d046a 0x17fe10181fb1115 0x22d623681eb0965 0xf9a45bc5030a4d) (w 0x56623e8159052e 0xa7245cc16107dd 0x51c14e48bb850e 0xa7645d83ad07a2)))) (q (q (q (w 0x185245dc2a30585 0x1dcc37448bd851e 0x18de31b86648ee7 0xd3434086f5071d) (w 0x1bd618c84b9096e 0x22fe1b482470965 0xf261d483c9097d 0x143a424c2e71091)) (q (w 0x11cc43a48c1810e 0x231610086089187 0x231e0d581f71115 0x12404381430035) (w 0x172418c86be8093 0xb6422148c98d42 0x233618c86609197 0x233e120823d1115))) (q (q (w 0x7160e281bf1115 0x1804468c29d0c0d 0x22a624088a891a7 0x7dc44481651125) (w 0x11cc08e489383fa 0xeec192847e91ab 0xc9613a83bf04f6 0xeca38bc4250e2d)) (q (w 0x60c14043b384ce 0x32e06583748503 0x137a33dc4890cf5 0x98c3eb44df8922) (w 0x235e24384c28faf 0x1fb23eac4c50fa9 0xb5401548d9870a 0x21161bc884491b7)))))) (q (q (q (q (q (w 0x2292040c08101e1 0x120c0f740f18262 0x1c561bd871483df 0x1c8a340c0d90d01) (w 0x4bc41542918522 0x7a63c681e88e47 0xdaa15fc27b057d 0xc642f6436b8906)) (q (w 0x106e248841a8bdb 0x22fa37ac0d90de9 0xe0440b478d8262 0x175613885d4902f) (w 0x20223b7c3790edd 0xdec29d48098992 0xa2e1c2828a8a77 0x1b3208bc1170271))) (q (q (w 0xdf43bf41398992 0x4ee262813a86fb 0x188a1e4c4230791 0xdcc0eb46238902) (w 0x1b361c2874c83af 0x20822c1c1350b05 0x93438a474d890e 0x1dfe1bc88468e2b)) (q (w 0x1f2a410c4251171 0xe142ea47cb8262 0x1dc61bc87708bab 0x21223f5c3850fd5) (w 0x5f420b437986f2 0x4640138506882f 0xcb4030807b03ca 0x2114228844d065e)))) (q (q (q (w 0x9e25e83a905ce 0x115a030c3370549 0x1f0a03dc2fb08ea 0xa8c145411985ce) (w 0x6640be81708517 0xcde0fb888885f7 0x9c43cf445783fa 0x2254450819c88eb)) (q (w 0x141e10387630e22 0x141a306c1fd0c19 0x230a3e1c24b10a6 0x10fa415c19d0286) (w 0x1f0a423c3bb077a 0x1f0e3e1804f1056 0x1f0e3e1824d0c11 0x20ae0a2813d0f1d))) (q (q (w 0x1f0a23ac47507c9 0x472283c5070402 0xfdc1d947c3826a 0xf3c40f83e69093) (w 0x22961a68598903f 0x5b63b4817702d9 0x21d2125c24b0a71 0x1343d34769810e)) (q (w 0x92c0d888c68f4f 0x9363b1824d0a0e 0x145a3b1c7eb0d61 0x22e636588758006) (w 0x6ac45fc1f70402 0x50c0b348c382a6 0x92c44a82070e76 0x54c0fd888f049a))))) (q (q (q (q (w 0x141c46186730a0e 0x101c404424b8496 0x141e002872c849b 0x1af435288450d29) (w 0x1cb6091881e8d7b 0x202616e82d90225 0x66410081430a2d 0x59422b48958372)) (q (w 0x22560dc8847112a 0x225412581430c1d 0x92c026860e918f 0x231c44a81b9033a) (w 0x4bc0b78792912b 0x110423487b482df 0x231e24682168f6b 0x80444a824f0c89))) (q (q (w 0x11c60ef8470912b 0x20d244ac8951189 0x62246ec41308de 0x6ac44940318062) (w 0x124c0554189845a 0x96408383810986 0x4c40d5822d0312 0x230c22b418990a6)) (q (w 0x214c0c482010d96 0xee400181228313 0x214e0a2881e8247 0x1ac2449c1db0b05) (w 0xaf246fc5e7069e 0xe7441bc83704c2 0x9b420d439d8702 0x67a20dc26704c6)))) (q (q (q (w 0x77c46348e1807e 0x238e24384ac918f 0x231c39148e588de 0x17ca473c22d02d2) (w 0x229c47148e9918a 0x210c17748a7890e 0x210e453848711ca 0x210e421818311c9)) (q (w 0x126a23ac4750f41 0xa2224dc32f0cfe 0xe1415186cd04c2 0x7ec10181228cff) (w 0x16fc001850e914f 0x1f8424284ae8a1f 0xc29945bf890a 0xc08f46c38d86))) (q (q (w 0x7f4091807a8fc3 0x1094367407b8402 0x2442ec48eb884e 0x1eca476c0bd0e2a) (w 0x121c10b47b38906 0x2222478c23111df 0x5cc01848f3908e 0xefc0f688748063)) (q (w 0x1f9421f84b3037e 0x7dc43a41738402 0x1876001861c91eb 0x23de07380e50b09) (w 0x23d2019c033016d 0x173247ac3bd03fa 0x174247cc095013e 0x1e432548fb8126))))))) (q (q (q (q (q (q (w 0x23d247ec5b10be2 0x5ce10081730826 0x23d612984a5087d 0x23fe06f80e10b35) (w 0x92c0c9870b0e29 0x1c2e01d85a48327 0x1ad430e49018326 0x1ad60fb88b88c3b)) (q (w 0x10fc0df87e5117d 0x5ce47a81730946 0x13420c9c03b0325 0x131425f41918322) (w 0x3dc12c47e58496 0x18dc2368672917f 0x23a612788e888db 0x7641db84eb0acd))) (q (q (w 0xeec23f41d983ca 0x1bac33743b7877e 0x159e203882089d7 0x7c610b81f10331) (w 0x99c132826f03d1 0x20860de825883d3 0x22c245dc3851175 0x4dc40f48b1828a)) (q (w 0x240e01d80bc91eb 0x5840c94905813e 0x1d2c13e4193884a 0x24263dd83ee920f) (w 0x175a04dc09b0995 0x24243f2490b8122 0xb1a3f2c41d080e 0x223422d49098032)))) (q (q (q (w 0x15c4295849a88b7 0x223612086188937 0x22322eac2cd0ba9 0xf6c014488d847a) (w 0x12c414983688053 0xa4c1ae43db8826 0x243e1a68858921b 0x228a231c2f508c5)) (q (w 0x1194257491187be 0x129c23f49138902 0x12cc2418280894f 0x9f248ac3a3095e) (w 0x245e22087950566 0x26a42dc48910b5 0x1e6a04bc125012e 0xe04393409b837e))) (q (q (w 0x10940b082088e4f 0xd9419042098496 0x1c7a1b2c3a3074a 0x11ac3d745798af2) (w 0x113c23184509233 0x246e204844088c7 0x245a432c10f10c9 0xea43f2491785fe)) (q (w 0x20ae4158198923b 0x66248fc3a908a1 0xa4c456492182e2 0xc1c17748ad8882) (w 0x15241f840b7816e 0x159a177c3a90af6 0x5d401643078a8e 0x1cc03b82a7004a))))) (q (q (q (q (w 0x1fbc058820d093a 0x1c0c27384dd0ae2 0x894125853f0a6e 0x1e4436740258122) (w 0x75c469402d8e26 0x1de21284270c06 0x131a058c1d711a1 0x17ac2fd834b00ee)) (q (w 0xeb422d40778bea 0x16740eb85a303be 0x131c21284270b3e 0x164c26085990696) (w 0x236435641758b16 0x1340cf42a78c82 0x139e2128576893b 0x1b722a3c17d0435))) (q (q (w 0x5940b48539084a 0x164e16586e28b17 0x22ca2cec16b11c1 0x181a2d1c18702fe) (w 0x24c3cb46cf83ae 0x1e461c286b08e27 0x14823cbc3190b65 0x16ec2e388b38696)) (q (w 0xf840e3844291a3 0x6b40cd41c785ba 0x108415341ad82ca 0x234e44c8796854f) (w 0x11441f583c30235 0x15642a0830f065a 0x14d404c851d0a52 0x131c03f83910aae)))) (q (q (q (w 0x16ac468834b05ce 0x16d42e585c70b76 0x1e4459407f8b5a 0x14e403b86630ce2) (w 0xe241c281df0c6e 0x6b4101858280ef 0x11e19281db008e 0x1fc02380770ce9)) (q (w 0x35c1c28389022a 0x77c0e886371132 0x11c3c1407791a6 0x226403b8389022a) (w 0x6cc09e819c808f 0x11e023867280ef 0x1fe33188b30ce1 0x238a04cc1350fc1))) (q (q (w 0xcba08dc3bf077a 0x20ba09ec52f0616 0x13441c886410692 0x102433641ad8a7e) (w 0x6ce21084250cde 0x109430284090c05 0x4f437f43258842 0x1c4a09ec5770b02)) (q (w 0xcac18843bf869a 0x16042bb86ff0a4a 0x130411c85468657 0x8642c181df11ca) (w 0x1d6a1e1c4c10236 0x130413c827b06da 0x4ac11c83c287d7 0x169c1a585988a83)))))) (q (q (q (q (q (w 0x130448684b08a8f 0x16d604f813c8b5b 0x17fa389c09f0dfd 0x1814300881b0bee) (w 0x17de2108427064a 0x11022ffc3890c11 0x19ec0b687e1856a 0xecc1e7416d8812)) (q (w 0x1040a3889c9167 0x8ca44ec01f010a 0xbc05a42338982 0x1eb436d402f848e) (w 0xe141c485fa8f5b 0x133c27480a091a3 0x133e00185148143 0x1aaa274c0030a25))) (q (q (w 0xdb2470c6dd0696 0x12c4149830306d2 0x174a486c4c1095a 0x8e4447423b8476) (w 0x191c0b0880a9247 0x174a405c1d103be 0x104440d4925869a 0x27414d8332924f)) (q (w 0x10063f08400813b 0x23723f0c1770131 0x160c22d49298486 0x90c11f81229257) (w 0x90c11f88b8925b 0x179c43586b0925f 0x24c632c86db0dd2 0x179c30480910a79)))) (q (q (q (w 0x182a29ec6590dd2 0x1fba499c65b0e2a 0x242c325493581ba 0x243416784409217) (w 0xe1443a868f0826 0x10342004875908e 0x1732200c4c1037e 0x24361c488d1069a)) (q (w 0x4f62da88fb0279 0x16c22dac0e10b65 0x2c247dc5bb0e26 0x180430185f91192) (w 0x17d448685f711a2 0x109421384c10bd6 0xc6403c832a8163 0xa22fbc6610657))) (q (q (w 0x20bc0f7888f02a6 0xda416a87c08053 0x19ac336866f0052 0x109c21284210366) (w 0xc641df85d30bee 0x19a432f85b500f2 0x198c2f985b30cc2 0xa61c288e91132)) (q (w 0x9640de81c30d69 0x70e091892a8367 0x1ac20f7c0030c35 0x172435088e90656) (w 0x17de1c288990402 0x23123e0c2cb0df1 0x6f428745f78bee 0x24ae07180e10b0a))))) (q (q (q (q (w 0x54c0fb82010c12 0x17dc49bc0d704b2 0x179a2fbc899048a 0x1bfa49cc6b1077e) (w 0x1764326893b8122 0x4f247dc8fb0656 0x1e42d485bb069a 0x1bcc34948fb91f6)) (q (w 0xe2c46488fb0bae 0xf0c04786fe8de7 0x172403c86a08787 0x8c40fb81fd0786) (w 0x23a444c82010de6 0x15da1e1c3850bee 0x17e42d5890d0632 0x17dc47488990786))) (q (q (w 0x38406e85a88787 0x16ac07285cc81bb 0x17dc1e180dd81ba 0x1ecc28943c39132) (w 0x24b404c86c30006 0x1094121823f03fa 0x8fe1c583eb0842 0x1a742f18079077d)) (q (w 0x62c44c82a70b8a 0x5b446e43eb8842 0xe1449c416d91ce 0x17de1c588991192) (w 0x143c2e0816d0b85 0x5b434d45c18982 0x170403c86190d32 0xfac0fb81fd0bee)))) (q (q (q (w 0x23a426088c9047e 0x2c41c28425084e 0xe2c0c588990786 0x2c644c80dd0402) (w 0x195a0b6c6c509d1 0x5b447381ad107a 0x190415385c500f2 0x6b6210818b1132)) (q (w 0x91445c81bf10e9 0x6b434e423f8716 0x23240fb81fd047e 0x1084474838b1132) (w 0x1b3a0d6c0b10786 0x180c258829d0692 0x17d419285eb0c02 0x23240d685fb0bf2))) (q (q (w 0xe2c44c84c10402 0xf0c2128427070a 0x18120d6c0b1048a 0x7dc0fe892b038a) (w 0x9140d680d704b2 0xa41e184210162 0x40c41040299132 0x6b635381ee8163)) (q (w 0x22fa0e2c7b50961 0x26447841ef837a 0x161a11fc11b1126 0xa7647b85a901d2) (w 0xa9e28780e5099d 0xa2192c24303dd 0x5f433d40298712 0x2c42c443c390b6))))))))) (q (q (q (q (q (q (q (q (w 0x24142cb44e99116 0xd2c35145c18bfe 0x170427685350722 0x170630c80b10c96) (w 0x1e9428780b10b09 0x18ba2f5c09f120a 0xd2c47086e30136 0xe4421284210592)) (q (w 0x13d429a8581072a 0x163a04dc32909da 0x2c42fac0bf0076 0x26c2f5865111fa) (w 0x232444c85c10bfe 0x8040fb838b1132 0x175c48280248b83 0x16e435186170cee))) (q (q (w 0x190c44c85ff0c96 0x14fc38183290716 0xca41c586430722 0xe2c44c88c8804b) (w 0x16a43d585ca8b73 0x23e438a87a5031e 0x16c434085d08bd7 0x13742ff813d0bd6)) (q (w 0xe44012853f0e06 0xca42e086430b72 0x16e6100838b1132 0x16e62dc82010f21) (w 0x24d22e0c3850d25 0x16ec32685d900f2 0x14fc38188d1070a 0x179a2ddc8990b82)))) (q (q (q (w 0x13a42e645c186a2 0x24ac2d580e501d2 0x7dc2dc80d704b2 0x1e942c244e99132) (w 0x17d22dcc09f120a 0x13a22dcc5b911fa 0x170437444e983fa 0x86c04d80ba8b83)) (q (w 0x18bc03c832b0b16 0x1ac41a585cb0d46 0xe142ff88c90722 0x226426081f70402) (w 0x16122c5c4e90716 0x172e05e87a50076 0x17662cb89030bf1 0x109434d80790b85))) (q (q (w 0x2fc04784df0b02 0x5d42cb45c3817a 0x5d61c588c90b4e 0x16042cbc4250db5) (w 0x5d405880ab09be 0x17fc45c85c30076 0x1c0c0fb8201070a 0x22642c5853f0e62)) (q (w 0x226449b81fd09d2 0x2c640484408157 0x90432185bb0721 0xeaa0bac38b035a) (w 0x194403c84df8136 0x2324120888d0a1e 0x100432a44e98716 0x10941f584dd0bd6))))) (q (q (q (q (w 0xe4409e853f0136 0x13a42f480250492 0xe142ff88c902ea 0x22e2012c38b1132) (w 0x804012809b845a 0x143a012c0ab03ee 0x8f4467824101c2 0x2ac44c802501ba)) (q (w 0x38c07485aa804b 0x162407085848157 0x7f401240e38156 0x1b8409c86da804b) (w 0x4ec36d41398b4a 0x3942f1413b8dc2 0x3942ee413d8b8a 0x920bac2a70a1e))) (q (q (w 0xe2447440258712 0x1d443d24025804a 0x198c330809f0696 0x1c442d98675070a) (w 0x942f985b50c8e 0x23340c588990052 0x226401480250b66 0x29c11942a78712)) (q (w 0xd2c1a886630ba6 0x1c0c05d823287d7 0xe441df853f0ba6 0x198c330831900f2) (w 0x16cc33a83eb070a 0x942f985b511d2 0x2d205dc8990052 0x86410d804702f6)))) (q (q (q (w 0x174c11b80a70cc2 0xd241a583510cc6 0x11e33a84c10716 0x8dc10c808f0f49) (w 0x14fc2e981df0e06 0x1e41c883bf00fe 0xe1433086630632 0x16d405d888f008e)) (q (w 0x19d426088e90be6 0xa401288990b66 0xc140374047854e 0x11a037c0b3016a) (w 0xeb43ef40478712 0x1084336866b0cde 0xd2c19584e7084e 0x1e41c2866300fe))) (q (q (w 0x11c2d986750632 0x942f985b511d2 0x9433088990052 0x1b1a012c3890052) (w 0x1a2a014c241047a 0x11e2be86ff0eba 0x15f427b875d0e19 0xdf413f87f680ff)) (q (w 0x23a40c5859f0076 0x109446c83b311d6 0x2d6151825c8167 0x1fa05dc7ed0c05) (w 0x2364320417b80f2 0x8de16e859e8467 0x160416284250c82 0xd401d82e50952)))))) (q (q (q (q (q (w 0x17b405f831104fe 0x1c0c398818b00f2 0xe5429a851d0a7e 0x1b0c081862684bb) (w 0x2cc0e488d90bc2 0x23a42b6817b084a 0x62c119817a8167 0xd2412e82c90166)) (q (w 0x182447481f706a2 0x219c44540b38402 0x2ac070858903ee 0x22c05980d701ba) (w 0x1ec411b82c48157 0x1ec432085768167 0x139c189827f0166 0xe4429a851d0316))) (q (q (w 0x1e405f80350076 0xe4429f870311d2 0x139c05d40b38156 0x2ae05588e90166) (w 0x2ae05580e11189 0x2ce21287ed0db9 0x1fe37c82c900fd 0x182c07080790166)) (q (w 0x1ac2055c8e90156 0x2ce055834b0402 0x238435681a70499 0x2ee24a834b0a8e) (w 0xcac2bb80b30d65 0x189405981d682f7 0x1b8c36f86ad0d0a 0x384474817a83af)))) (q (q (q (w 0x5ee01283190156 0x5ec11bc7ff0b2d 0x15a4126c201004a 0x16e42cc425d804a) (w 0xec13f82c505ba 0x147405f8313006a 0x23a429f85350e06 0x97407081d6854f)) (q (w 0x109c01283190156 0x5ee0bd8421084a 0x2cc32d84df0d65 0x5ec153839103ee) (w 0x22c47480250156 0x2ae03c831901c2 0x130a059c12f1251 0x20e436d417b804a))) (q (q (w 0x9403f81d7884a 0x23a403c831901c2 0x5ea055c2010156 0x148212ec0ab0926) (w 0x20c435586d911c2 0x974012807f084a 0xc6407088e9049a 0x26203fc0ab00f2)) (q (w 0x2cc44988ef03ee 0x8c408d84870402 0x2ac46b807e849b 0x1aca03fc1fd004a) (w 0x160c03d40ab9266 0x2ec2c9425d83ee 0x2ee1ca83910a8e 0x1ea153c10310cd))))) (q (q (q (q (w 0x14f436d407b83ee 0xc4e01d84f6860b 0x1b8203fc07f1065 0x1b4c36d87ad123a) (w 0xefe32c86e90dca 0x15a21f5c4c70d61 0x7f41264401804a 0x11bc12184d4849b)) (q (w 0x11be2418243081e 0x231224ac02511ad 0x60c0e6407f80fe 0x6441d388f489ab) (w 0x17621d3c1610fca 0x200226fc8e91216 0x23a436d8305084a 0x13a600c814889cf))) (q (q (w 0x1fc0ff82010b91 0x14f624280b480ff 0x123423887ff075d 0x133e2ee84ce88e3) (w 0xb241658805000d 0x161c16585e28a8f 0x169c3e086e28b0b 0x1be41a885848b13)) (q (w 0x3421a8c5890aee 0x21c01e40ad815a 0x16261008516807b 0x162e2618453072d) (w 0x16242c9c0870df5 0x166603f80ed0b13 0xe4429f84dd1261 0xe2c321829d1192)))) (q (q (q (w 0x8040ff84c30916 0x166601287ff0b32 0x8040f4812904b9 0xf4245825f03fa) (w 0xa5401041e981ee 0x1cb2010c05d00be 0xf428b405d83e6 0x942cc80f700bf)) (q (w 0x15da12ec20100fe 0x92c32c42958b82 0x167e24785968b33 0x179c37285550d61) (w 0x15c42aac6590dd2 0x14d429b84dd0a52 0x167c32183910a7e 0x16641c588c9052a))) (q (q (w 0x97406b807f01da 0x9426181ff0402 0x167e120877684bb 0x145a2d3c11d07a1) (w 0x164c28b45ab904e 0x976100807f04ba 0x16e60f987850251 0x1160c280450041)) (q (w 0x142443985210c35 0x148435845bb80e2 0x352290c6e50d42 0x51c1cb81f50426) (w 0x232429080710a2e 0xecc079820101ae 0x124c32187f11062 0xe2c12e80250986))))))) (q (q (q (q (q (q (w 0x182290c07f01da 0x123422c40618556 0x13ae0c584ea88b3 0x82a041c0831181) (w 0x92c106420b8496 0x83e125820e841b 0xf62128c24b04a1 0x92c38b43d984ea)) (q (w 0x17761c287b08b87 0x21922f1c38910c1 0xdcc48745e98702 0x2761bd809c86e7) (w 0x11ba059c2010165 0x9b440a446f825e 0x175613685d48bd7 0x15022bcc57906e9))) (q (q (w 0x211c3c74541825e 0x17de1af86228beb 0x23720c4c8e90311 0x121c472412f825e) (w 0x17fe12588ec8bf3 0x2442127c24f1209 0x21c2dc427384e6 0x180612588028b73)) (q (w 0xf6a302c4871085 0x92c3ac43db8262 0xbbe21182ee8c2f 0x9a30dc4251015) (w 0x122422a40278496 0x11a42fb43ad875a 0x93e1bd824e88d3 0x245a135c26b04e5)))) (q (q (q (w 0x91c1ed4273908e 0xdee1bd861a87b7 0x1fec2fbc1fd0d69 0x1484311c2010c37) (w 0x190c2dd452184ba 0x3b406b817b0926 0x9743f882011192 0x21c079838b004a)) (q (w 0xef42c145bb80fe 0xff63c983fd042e 0x189e06a804b0a2d 0x145c152890903e9) (w 0x105431380c30426 0x7dc12b85f51172 0x5ec248849303fa 0x97410085210b76))) (q (q (w 0x2212061c07f004a 0x17da0bac4cf02ea 0x30c31145218402 0x21c08f40c384ba) (w 0x188e02580d48b77 0x4ee2d282cb0275 0x1b5a313c2cb0b49 0x189434e86d1004e)) (q (w 0x4ec0d385a4804f 0x9c2e246258dd2 0x19041a886250dbe 0x14741c588c90316) (w 0x9e29a85590a52 0x96c344877f0ced 0x207c0a3851684b7 0x1ac428e825b004e))))) (q (q (q (q (w 0x190432180bb0a6a 0x5ec24884930766 0x1fc40fe82011192 0x35c07680f701e6) (w 0x1fc012838b0316 0x872013c0c304ba 0x33c00785bb0e32 0x2ee05487c501a2)) (q (w 0x1bc12c81810399 0x7dc0fe80a3045e 0x124c05d40c383fe 0x1fc01385888177) (w 0x5ee0be8098804f 0x1c242c282cb1149 0x9a10ec5770df2 0x25442f425b892a))) (q (q (w 0x1256209844084bb 0x166428ec76b0439 0x9c012818b0c82 0x3dc07680d704b6) (w 0xe2c03f80f31192 0x108429e821c8b0b 0x1944091816d0496 0x7f40fb858508de)) (q (w 0x35c12d80270316 0x3cc46480f701da 0x22e229ec07f0716 0x92c37c82c9092a) (w 0x7f40fb82570cb2 0x232429e88390b2e 0x941c580d701e6 0x14f612d802700fe)))) (q (q (q (w 0x5b400182cb000d 0x12ca165c7470eb6 0x13540c080b7816e 0x8741228259039a) (w 0x1be41a482cb090a 0x62c32085990aee 0x87419288b8843b 0x16c210ec38b1192)) (q (w 0x144a165c58f01d2 0xe341648547100a 0x14d405b834900c2 0x1bc165824b0dee) (w 0x9640e684d50302 0x17c320829d048a 0x7dc0ff88c9043a 0x941c5818b03fa))) (q (q (w 0x14f412d802700fe 0x17e01380251072 0x17da030c1fd1171 0x14f402f806f8ef2) (w 0x9c2008201004e 0x2de0ff88c880bf 0x1afa0c0c4dd0415 0x187210ec05f01f6)) (q (w 0x4bc0b7825b83fa 0x1afa097c231090e 0xec41242cb80be 0x2092192c5870b52) (w 0x1724350803b0842 0x23a430485a50dc2 0xfd61fa83d0871b 0x15c4418848f0aa9)))))) (q (q (q (q (q (w 0x1b6c26187370a56 0x13dc05f842509de 0x1724350803b00f2 0x43c08686090b4a) (w 0x23a406b82cb020e 0x1ffc31d4401843a 0xf2c10c453d8316 0x193c17281df08b2)) (q (w 0x244188848b008e 0x1bfc292808f0f16 0x166a023c5db0b02 0x13dc023803b0206) (w 0x35c46485bd00f2 0x8742fe869511d2 0x7fc02f84010a7a 0x17c443585fa808f))) (q (q (w 0xf2e3b6848d0916 0x13741e5881d0c05 0x173430588e909a2 0x123412a82188797) (w 0x2fa2a3c8fd03be 0x23c04885470e16 0x160419284f50b96 0x43c08683cb11d2)) (q (w 0x8742008047020e 0x1fc426f40bf81ae 0x2fc474858109ea 0x100410e80d70796) (w 0x8dc023810f020e 0x87430440478802 0x1e40ff85bc817f 0x17e211bc0d709ee)))) (q (q (q (w 0x4bc0b7874d082e 0x193c242871b0462 0x1e9404886bd011e 0x23242de85db00f2) (w 0xec2cd81090206 0x160427a8525046e 0x35c02f818b0d2a 0x1d340fe817a8213)) (q (w 0x46e11885f90236 0x160427a85cb0bb1 0x121c0b7811b011e 0x43408780d70316) (w 0x23a402380bf0212 0xc4c2c7411b843a 0xc94097c09111fa 0x160427a84df0b96))) (q (q (w 0x41c087810d0236 0x87447480d70212 0x172a05fc0bf008e 0x160419284f5025e) (w 0x20e405f410991d2 0x15a402381d7008e 0x1e43f74047808e 0x46e243876c817f)) (q (w 0x11a097c26508a9 0x7dc30e40478402 0x8520b7c1fd0ff6 0xcbc228808f03a2) (w 0x10cc2a885290ab2 0x101c1d488190592 0x1b4c36d827d05ce 0x1a3c37086b111be))))) (q (q (q (q (w 0x6840e681770262 0xdbc309863f04b2 0x11c16580bb0186 0x26c418818b03fa) (w 0x1ba437281f703fa 0x2064193409b8d42 0x1c7a0ebc3a502f7 0xf3c1e681f30572)) (q (w 0x30c1b783e703ae 0x26c41883b303fa 0xb2c0c581ff0176 0x9bc093409b808e) (w 0x2ee1d08679064e 0x30e0c5809b077d 0x2b61ff82b70159 0x2b2093c1cd02ee))) (q (q (w 0x49c12c824902f2 0x7fc1b781d7085e 0x164c09440ad83fa 0x13540bb83ff04c6) (w 0x22e2093c259039a 0x2b409381cd8482 0x26c02382cb0186 0x7dc0fe818b0762)) (q (w 0x1fac0c583be815b 0x16ac1d8809b015a 0x92c314409b8136 0x237c32c82e710b2) (w 0x7bc45c40ad8d62 0xf402288b88187 0x7f40fb80c304a6 0x116023809b03fe)))) (q (q (q (w 0x22e2010c1850041 0x96404dc1f7037e 0x114093c1fd0187 0x2b43744185808e) (w 0xb640eb40ad8bce 0x5ea0f9c36f03df 0x1c9c16c817b8f2a 0xb2c02281ff04a6)) (q (w 0x75a022c185008e 0x6161d28445052e 0x172430480df0719 0x22e210ac0450b4a) (w 0x7f412c8215037a 0x19020dec04703ee 0x1a042f2421d9062 0x8de2e3869f0c0e))) (q (q (w 0x143c30c8681099d 0x8ac0fe888b035a 0x6f427a822d045e 0x23a40c5821d0b02) (w 0x1820d6c1ff008a 0x8f40e6421d8482 0x8da056c6a1015a 0x7f405686af0052)) (q (w 0x23a42c084f5037a 0x1b82014c045035a 0xa60ff80290842 0x3643f740ad90de) (w 0xa9c11e88b8835b 0x1e40d685e7037b 0x172432c86090366 0x11c10a81fd0d42)))))))) (q (q (q (q (q (q (q (w 0x23a4056858109ea 0xa411981ff008a 0x11c30d80298316 0x1e406f8312815b) (w 0x1a842e486090b4a 0x11447480290392 0x169406f8108835b 0xb8c35085c90c12)) (q (w 0x1842cf8187030a 0x2b409381ad0a96 0x114023805f0d7e 0x49a056c1ff0052) (w 0x832084c029008e 0x1c0c26e80c1031e 0x1a9435e809f0a4e 0x16f4327807911b2))) (q (q (w 0x17f431d816f1192 0x49e474818b0d2a 0xb8c0e4817b0749 0xa34001877a82df) (w 0x1c9c16c81d704ea 0x5be0b7859f047a 0x5bc36d88d903e5 0x62c084821f024e)) (q (w 0x11c0fe804500be 0x7fc05684250052 0x1428b40298402 0xe843dc8914800b) (w 0x1cfc1f1884c808b 0x141af83570e86 0x22e4098846f0c26 0x17c0ff86bf008a)))) (q (q (q (w 0x11c0fb81fd04b2 0xa40fe892f0052 0x5dc03d40058402 0xa60ef848d118e) (w 0x2b61d2884d03ad 0x1b4c20383c10acd 0x15440b081910dd2 0x1b6c2bd85490dee)) (q (w 0x1b6c1d386e88213 0x42632c86e10212 0xa40d085990ffe 0x140fe804704b2) (w 0x2b630980ac8053 0xa4093c7ff0c81 0x7f406180050316 0x30e1298029808e))) (q (q (w 0x77c246822d00f5 0x14014865900f7 0x426125810882df 0x5ee27381e91261) (w 0x1ec0b781fd0211 0x5ea084c029000a 0x7f445c85a50482 0x1cdc2a581a700f6)) (q (w 0xa4023824b0af6 0x5bc08486e1000a 0x49c00287ff0186 0x17d203dc0050316) (w 0x61c2fa40c38f3e 0x143ff86130186 0x7fc03d804703fa 0x17c35f802904a6))))) (q (q (q (q (w 0x167c43585da8187 0x1b0435c861d0d4a 0x4241ec81ee8213 0x1cdc06184c30916) (w 0x11c0fe805f0af6 0x92c002807b0ffe 0x30e0ff81f702de 0x9cc0bf81eb0d85)) (q (w 0x1a0c39382d90746 0x7f406184250a7a 0x17c014807b0ffe 0x8fa014c005008e) (w 0x8c4463825902ee 0xd5c1d1404783ee 0x142b4802880f7 0x6a41288124800b))) (q (q (w 0xd4409c8229044e 0x1b842f385a50276 0x1afc31586c90dd2 0x3cc07b86431192) (w 0x35c00280b901da 0xd2c1ee4029805a 0x1ac41738079098e 0x1a8437486090b92)) (q (w 0x7fc46486e50d7e 0xa601680d70052 0x29c094803f0225 0x594270819b0436) (w 0x40c313403f8926 0x92c2bb86f90b82 0x1b8445c803f0cb2 0x7fc46486bf0d1e)))) (q (q (q (w 0xb401481f704ae 0x1429c81fd01ae 0x14e40fe83b310a6 0x5ac1fe4029800a) (w 0x106c3f9403f8922 0x131c3b140c382d6 0x1b84369824b083e 0x30c32c86bf0dd2)) (q (w 0xec412b81ff1192 0xa4002853901ae 0x42638185fe81e7 0x207c1fb82570331) (w 0x3cc089c1450986 0x7f400285390052 0x600085048053 0x13dc0b280350335))) (q (q (w 0x1e412b81890d6a 0x14e435085c90c12 0x4340fe80d7000a 0x3ce016802901f6) (w 0x179c03c824b1275 0x1a842e486590c12 0x35c01680f3024f 0xa407d810d020e)) (q (w 0xfc0d580c281e7 0x2443ec403f8a72 0x172430485e7083e 0x92c35086e10da6) (w 0xec4079803f0cb2 0x41c0fe80d7000a 0xa601480fb021a 0xfe1d988530c89)))))) (q (q (q (q (q (w 0xa401f81130a71 0xa612a81fd000a 0x1b5201fc8af0c05 0x2092061c6dd0846) (w 0x1b4c2e486090846 0x225c44a86a10db6 0x10340cc819b006a 0x17d4423888902fa)) (q (w 0x35c29c81b903ee 0x1401481ff03fa 0x44e15c83d081e7 0x22240be88490882) (w 0x7dc0cc819d108e 0x130c29c81450372 0xa400281fd01e6 0x3ce23a85f48053))) (q (q (w 0x152c12c822d00c1 0x1401485391186 0x6ac0d886b48273 0x214c0fb81228277) (w 0x962091c1ab0362 0x4ee09d854b043a 0x230c0b5c0050a71 0x5ee02787bc82df)) (q (w 0x5ec30480d9017d 0x107c125858109ea 0x1b4c2e486590bce 0x18412086a10dc2) (w 0x152c00281390a72 0xa40b781ff04b2 0x130c42481988273 0x7f409c8853028a)))) (q (q (q (w 0x4e6002853902de 0x18340dc854b11e5 0x5e4415416f83fa 0x6fc12c8539030e) (w 0xa409c816f0262 0x1ffc0164029800a 0x170408185a48273 0x1afc37085770c72)) (q (w 0x196412586f70a6a 0x18220b7c0d71192 0x172432c85e7017e 0x3ec09340bf8d42) (w 0x1fc40ff816f020e 0x49e014813901ae 0x196c32787f90ba1 0x5ee1a5839082df))) (q (q (w 0x7d445585b90111 0x7fc0fe885308a6 0x130c0a2819902e2 0x14e43ff8257024e) (w 0x22601480050fe2 0x49e01487f10b31 0x1afc263856d0d61 0x1ba446481270052)) (q (w 0x152c0108174830b 0x7f445f8043007a 0x8614e80dd036e 0x16940d981fd0379) (w 0x1afc01085c90e1e 0x1bdc29a80050a72 0x49c04486e91192 0x152c0b64021830a))))) (q (q (q (q (w 0x16840db81fd054e 0x171435d80e9027a 0x1429c81850042 0xbdc19340218112) (w 0x11741d086790c2e 0x217424c834911be 0x1b6c2f38407044a 0x15bc04487ff0cb2)) (q (w 0x49c2bd87370dee 0x1ba401080290fe2 0x22400285390276 0x221c12c40218dc2) (w 0x82021c123028a 0x224021813903fe 0x143f885390ffe 0x13c44a40218052))) (q (q (w 0x1b0442e85da8113 0x2324321816f052a 0x2fa06ec6f70ade 0x160427a80dd01f6) (w 0x66c42080d70112 0x22242fa840502fa 0x6e442381f703fa 0x3cc0a889208113)) (q (w 0xfac35f40dd8f42 0x23242c084f50156 0x35c0768107112a 0x66c01a80890b3e) (w 0x6e406e87cb02fa 0x195421186528113 0x177c21185e08157 0x17fc027803e81e7)))) (q (q (q (w 0x190c42e85750e06 0x48e07980c3006a 0x49e35484230d55 0x217401f81090ae9) (w 0x3cc091834f01f6 0x49c06b80c3006a 0x14d40bd86be81e7 0xfc464871509da)) (q (w 0x49c07980ed020e 0x30c12c80d70156 0x66c01a8089030e 0x1f2c202817d05f6) (w 0x14e40dc856d01ba 0x843ff800508e2 0x162c0fa403f8052 0x6e40a2819d1156))) (q (q (w 0x5140cc8785023e 0x1401f85390372 0x160ff80290042 0x12010c2410c39) (w 0x147435f402991ae 0x166446480ed000a 0x35c07d81ff01ee 0x11bc45c403f8052)) (q (w 0x224016803e8113 0x15a40fe81f7000a 0x1d9445c403f800a 0x140fb81fd007e) (w 0xa42cc403f82d6 0x1afc31c85a48113 0x232405f81030dc2 0x160439884f501ae))))))) (q (q (q (q (q (q (w 0x2ac08380be8157 0x2242c084f503fe 0x35c01f8029005a 0x182014c0051072) (w 0x1401481f70eca 0x211c22b402982d6 0xa40b581b901e2 0x7f40234029800a)) (q (w 0x7dc11882590c0a 0x9140228258807f 0x90c410404586ce 0x96414084b0808f) (w 0x2261b382450746 0x15a41d981fd10a5 0x14014883902d6 0x67400981288157))) (q (q (w 0x7dc444878507a2 0xeec0b581b9028a 0x15a40b981fd0766 0xa441c80ab0986) (w 0x59404c4005800a 0x2ae2da85f28053 0x19b205fc9250cc5 0x247a061c66b0846)) (q (w 0xab43ed40dd85ce 0x185415e827104f2 0x19d441c866c81e3 0x3de063876881e7) (w 0xca084c6fd0419 0x12c43c4033822a 0x8a08ac375010e 0xb3415240238402)))) (q (q (q (w 0x7d400c82c7058a 0xa7c19041238426 0x4e60a3880c824f 0x1e2209ec48b0fa1) (w 0x45608a80238046 0xa2044c1070111 0xa60ce819f02a6 0x18c427e85790cc1)) (q (w 0x5ae09e815190fa 0x5b613082630579 0x21fa0b7c1150a2d 0x97c1ba80cb10f6) (w 0x23540904173822a 0x1f4424981730806 0x5bc011816b022a 0x1f24183856e82df))) (q (q (w 0xcd430784cd10ba 0x101c1d487d10926 0x14cc27c85090a2a 0x12dc1b8872f0a26) (w 0xdd41ac834911b2 0x8c0b5811502de 0x20fa0b5c1510a22 0x20fa0b7c54f0776)) (q (w 0x20dc151816f052e 0x98c19a87c70642 0x187c1dd8883057a 0x175428887d1091e) (w 0xdd416c811506e2 0x21ec1d1416b82d6 0x5ac0a8416f86e2 0xeec1de843c82d7))))) (q (q (q (q (w 0x49e131812682e7 0x5be011816f06e9 0xaf413082830ea9 0x4541b8876d066a) (w 0xdd41a9835502d6 0x1f520b7c15102de 0x5d625d84bd0e0e 0x45408e8159079d)) (q (w 0x123c1d9816b05b2 0x5d20acc37502de 0x1c09b81a702c2 0x144c31a86830c92) (w 0x5643c284730d22 0xb6c16c82c9022a 0x8c288816f06ea 0x1e247849302d6))) (q (q (w 0xdc4003887b0741 0xdd43b683750046 0x33c0658754800f 0xe6c1a984c30672) (w 0x8c08a8371000e 0xdd40b782cd05a6 0x32e09e800782a2 0xc742bc80bb00b9)) (q (w 0x1d4c07d83a110fe 0xdc416c82cd0cc2 0x141c0b7811506ea 0x5ac01180cb10fa) (w 0x142c02184fa8047 0x101c1b085d70402 0x1a6c3a2873907c6 0x19843a986930d3a)))) (q (q (q (w 0x1204011839b05b2 0x141c3e88489091a 0x5bc00380cb10fa 0x1b82003c37502d6) (w 0x23fc2fe4023898a 0x1632021c0e30b7a 0x1314337405d855e 0x32e0dd819c8177)) (q (w 0x19ba067c1810a7d 0x23e410540e38992 0x4f601186e8822b 0x1f3a05dc0bb0ce9) (w 0x1c1874151800e 0x5ae003839482b3 0x2f20b7c0070721 0x1c06040bd800e))) (q (q (w 0x5d600383308183 0xe4a0bdc0070659 0x1c1c74181800e 0x61e0038314830b) (w 0xcca0c4c0070621 0x1c27b418f800e 0x6b600386f68353 0x15f20d8c00709a1)) (q (w 0x1c2bd41b3800e 0x6f60038580836f 0x18020e4c007097d 0x1c37c41cd800e) (w 0x7a6003885883af 0x20b20f7c0070791 0x1c26d41f3800e 0x84e00385fe8417)))))) (q (q (q (q (q (w 0x126a104c0070411 0x1c1774215800e 0x64600381908437 0x9210ec0070655) (w 0x1c02f4025800e 0x9e003802680bf 0x221203fc00700fd 0x1c0024227800e)) (q (w 0x8a60038724800b 0x1c4a115c0070ec1 0x8043384007800e 0x12e403c822a845f) (w 0x4be133812e8457 0x204c232841104fa 0x130a118c4810eb6 0x205c1d742338706))) (q (q (w 0x229a11bc3b9063e 0xc8411b881b082a 0x8de09783b90b5e 0xf3c1e682870239) (w 0x5cc093411d87ae 0x49e1bf82d9106e 0x49a11ec0ef0ba5 0x4bc11b862d023a)) (q (w 0x99c1dc85ae823b 0x8fe23e883e846f 0x19a432f85af106e 0x72c3a485f28483) (w 0x9fc01a805706fa 0x35c25c82bd0586 0x9260fd888e848b 0x206c4518153082a)))) (q (q (q (w 0x1224260824107ae 0x19a432f83210b5e 0xc7c118811d0402 0x8c208ec7c708f6) (w 0x70a118c4650e52 0x60c23f846702a6 0xedc135802b07be 0x47418d87c68387)) (q (w 0x2204144411d845e 0x1db424486870483 0x19a432f811d045e 0x122420c42518702) (w 0x8bc12883df0386 0x20da128c669023a 0x1f5c19082b31036 0x197c08e8251063e))) (q (q (w 0x94616c83810cd2 0x223a12fc75f030d 0x9ac01581530306 0x11fc23382e10cd2) (w 0x94426b831f07be 0x474117865f0cd2 0x1d0c19081c28057 0xd5c31683b9046e)) (q (w 0x1194097835f06c6 0x804015412f8902 0x47608e822f025e 0x2f2097c2df124d) (w 0x104c43440918122 0x8be235880e8387 0x60e40d81830fd1 0xdaa0e6c1610399))))) (q (q (q (q (w 0x8de204881b059e 0x23a421081a70de1 0x3f404641a78172 0x9462bf850c811b) (w 0x46417284590ce1 0xc6407281ed0aae 0x22640a785b3111e 0x5a4108866103ea)) (q (w 0xd34047833f0972 0x2a433180a30ba6 0x19c410a853682d3 0x8e408c816f0cea) (w 0x53c2d9888f0632 0x7d410f889903ce 0x53e1a684b9042e 0x4620f3c8990b65))) (q (q (w 0x77c338811991a6 0x23c19f8491029e 0x2a433180a30ba6 0xf42c8414f82d2) (w 0x19820b4c0d701ce 0x28c2e98169029e 0x50c382414f8e76 0x9406686330423)) (q (w 0x33639d84b9029e 0x19ca0a7c1ed0051 0x19a401481ed83f6 0x8563c1824b0c8e) (w 0x47c0ed804d0051 0x22843c1423983ea 0x8e424e871884c3 0x3c10a423983ea)))) (q (q (q (w 0x92c32387830472 0x98439d86690cbe 0x8e606f85b2842b 0x8f2130c863058d) (w 0x8f61a58665069e 0x55a132c33f0429 0x99410a80a9070e 0x99e331824b0c8e)) (q (w 0x9413281570429 0x55e25c86650c66 0x28c2e981690231 0x940ab808f0e76) (w 0x92c32384b90c66 0x55e3328267042a 0x174c37d80d70231 0x191c047873b0146))) (q (q (w 0x99c13282150496 0x8540ab86970cca 0x20c4091411984ca 0x1cec13383290986) (w 0x191c132838301aa 0x1f3408c82150496 0xb640c14119842a 0x77c44d82508247)) (q (w 0x55e12586470b6e 0xebc3b680cd0cc9 0x77c2db845b1136 0x191c24682670652) (w 0x46433882150496 0x55c06a40cd84ca 0x19c41c480cd0d2e 0x33613282150232)))))))))) (q (q (q (w 0x1982012c0250cc9 0xb9c0a840cd819a 0x46612f80c081ab 0x12b448c84790879) (w 0x197c33486370ce6 0x54633280e30982 0xe242f986f50cc1 0xd7433182050b66)) (q (w 0x197c33484c10956 0x38c0bf82930592 0x91c2e986730cca 0x38c48c863702a2) (w 0x18dc334865f0cca 0x80c44741578ce6 0x19cc0f5815702d3 0x7ac447415782a2))) (w 0x10f40e183e10407 0x1994071815102ae 0xa8c6370ce6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616528745694349412614150),(1,1026919682631073927),(2,136354341593216),(3,316945898874683429706256343062),(14,136123913954124955811270482328714163101705),(16,67706967192910982565568608),(17,136355549028477),(18,1008928924963438639),(19,1135013217560174639),(20,8412557569709665730702),(21,9298280541963081482354),(22,131957100691567),(23,76472675437228434505547921),(24,39216972464638635146480076288618102928),(25,304929558669131933395574768967812839014544),(30,999887088877969543),(31,76473708756678421620678816),(33,1008893188151312417),(34,5132063721131672287298471138164893),(35,1139516820207960209),(36,891808944158212231),(46,132505983885488),(47,106111462809647),(48,136352395329708),(51,129660319644891343849947155),(55,1139547061341397152),(59,96218610016398),(61,9335065933273680707744),(63,869281598091829295),(64,999886538719502471),(65,10671546392),(68,76473782516628172838543517),(70,65287787225962336526409864),(72,86440483764441098257408014),(75,16616688732437931716369072554770653190),(76,1026919682631098536),(77,1117025211692490920),(78,12765628834200420605963),(80,1338782645162543749576811622776838),(85,864778000075071521),(86,614088989948030824303987785880),(88,72846488287706254392131736),(89,9335178534260957520045),(90,9224430507026720178350),(91,136354475810905),(93,138554572800129),(94,10551816850933027127310),(95,981890282352812125),(96,10551816850382935736334),(97,128658297061487),(101,1085463728604979342),(102,1572927),(103,1589803657770450970),(106,316947410733069348378386087962),(110,111829881547431942942285874),(113,131954281291873),(120,614091105900292574228529152198),(121,122058676600938),(122,76171514204269013838307544),(123,873794545783136407),(132,1589803657770385434),(137,1040455772763635855),(138,94906506713487256108621874),(139,2089335797133173826439968242941962),(140,215426352397781678270938529806),(141,16980385979),(142,136905372737650),(143,13020520582),(144,133053390569622),(145,1121528813870391469),(146,14315123789751604543522),(147,9187564042676491477209),(148,13020536966),(151,9335174030110903509197),(154,107214464712872),(156,15503999111),(157,1116998822205325469),(158,138555110064257),(160,136904701657257),(164,1035923583082487942),(167,9039931519648803373198),(168,1062972672328597633),(172,1540279456911474758),(179,837765749569536142),(180,136902084034732),(181,12987084341976047943712),(182,14899871939),(183,12987084341976316444704),(184,128655344107691),(185,16175112400),(186,1558296054712582170),(189,1558296054712647754),(192,12987084341976316379168),(193,1121528813870252205),(194,12986944727638820388896),(195,1540278906820018198),(196,1540279456911474710),(199,1558295504352788506),(200,38689684790613918022451238),(201,264946673646399610962649014289),(211,11142342353119804121105),(212,38689684790605120855523342),(214,227057741971518),(216,237503102435390),(217,230906032668734),(219,228707009413182),(222,235304079179838),(225,1139543210836074669),(226,344407298668650068246203799282635330945180),(227,136905372278929),(228,233105055924286),(230,38689684993281948769443866),(235,38689684948261897427730464),(236,526983834202693650),(240,14631469267),(243,1572888),(244,12765561280206010277917),(246,1573045),(247,38689869460746876463071270),(248,9224218816400871252138),(249,38689906390267671071047742),(257,105565801250984),(260,4722848401019082522671),(261,38689684948264096450986016),(262,1414163272302936090),(263,1414162721943142426),(264,1058448728514478215),(265,86446239585456102966550542),(269,38689869460746876731506730),(270,2596420805395865422849153186390041),(275,106390195055573522660458525),(276,316950433269001832383797231648),(277,319415129713708371159462133785),(279,9335174030110903435477),(280,76473745663681218024767700),(281,16779059359),(282,1139547610761617589),(283,626472924403062546214413869250),(284,864774693553692689),(285,864795040625934364),(286,7084274891264038248539),(287,76171514199766512984260811),(288,579425459811535593935753248962),(290,2475665865533078944007857083579083102265991193),(292,136902083969192),(293,516155),(294,1139543762806513851),(295,86441553675605619815735313),(301,1008912431484076128),(302,316941969865886788397945847837),(304,1053964373226733710),(308,108203104102101054196080710),(313,8892326058356624605360),(324,8486502187386436911298),(325,75566534722570091492491406),(328,9335137990867651600585),(338,128657491853515),(339,106114483200145),(344,8744783628215627874498),(351,9335174029561080512725),(360,1058467971981254798),(376,16242155731),(377,16242131155),(386,777502516148493539412584661039),(400,9187505493132019597506),(411,8412584589108406747304),(416,75566792949966077096001738),(430,9335079443522806939842),(434,616563056637872157411526312093),(436,9335079443521531822237),(437,76473450479740094625972418),(441,12765583798204147130397),(443,2596388616234354967852985130106902),(444,34760011924705551143452694),(445,4929100956766594775217460608360479),(446,217903743633626957657296543758),(459,127008760782983),(462,1035951623917617313),(469,10551947470165694996502),(470,1099011915513651410),(471,15705358563),(472,16242229475),(473,16242262243),(474,136355079839911),(475,16711983320),(481,1094503917571096749),(490,108203030315122559931457574),(493,76473782548136324712734877),(497,1026944424327389378),(498,1117020816129196200),(506,9261323997921844707494),(517,616566986015765833424005963970),(523,1080994218401956011),(538,9187577559523492823249),(556,134156727763131),(560,132506252296327),(561,112443752373284640605503538),(564,76473524289237686672859340),(566,1103505066894467201),(567,9335169527061300125869),(586,1139543210835968173),(590,96218677297287),(595,9335174027911947329752),(596,129207382008018),(613,14351864145614343323654),(617,564568668182813988854263464093),(619,8412728729038447247554),(620,132506252296390),(622,3547451),(625,3481873),(626,3547409),(628,1035937327380496551),(629,1080969473349263407),(634,3514655),(639,3481903),(641,3547439),(652,42041906585665561145588307915515166914),(653,11946606631),(656,1581228),(658,3514711),(660,3383643),(661,3416411),(663,3514715),(668,1425454),(669,2332702436106670082195404007612430),(672,9335169516612718272666),(673,3449191),(674,3481959),(676,3416427),(681,3481969),(685,3416435),(686,3449203),(692,16980533470),(693,123709286916288),(697,75566829843454224515113162),(705,1026919683100868776),(713,10738720903),(714,75565907353110007013163164),(718,8670811983992216232071),(721,1121528813870096557),(723,1040455772025667718),(726,5132046388157844247535015263961264),(730,864774697848676383),(731,133603213492374),(735,1139544860909068461),(737,11142315338119512449038),(743,9224425981983864504474),(746,126458938482893),(750,129207314727054),(753,114362498277535),(756,123709823656081),(757,1058472371169132749),(758,38689205287875585987829785),(759,102266259619903),(762,9150670557827942449320),(763,16644579500),(764,76473708765686720051503284),(778,8634076145474074149062),(781,1117025211692572832),(782,1008905284121591904),(784,76473782561672416254984396),(785,999886538786652295),(795,138553499058305),(797,1053965469784858720),(798,1085473625686147217),(831,1058472370967806152),(832,86441553801714655652192281),(835,623997044324487282064988283088),(843,96217939001494),(858,136352395264168),(862,103372086810108639601950742),(870,129207314809030),(885,864786795631353905),(886,1026942225639678146),(887,122059348320398),(893,87971601760391),(896,68916963049800270660255886),(897,3547423),(906,10551947470165694996494),(909,139102919434394),(910,1139548161054187691),(912,995401079087431770),(913,9335169527061300076717),(915,132506252411040),(917,999895335282401434),(921,127005338452110),(922,86441553675596823252877329),(923,3416379),(925,1572998),(926,8412728729038447321282),(927,9335079445721628819616),(928,9335079445720152146073),(929,9335079445721964413122),(932,114362766712991),(933,8966135555399117086874),(935,136905573990569),(939,1126021967399051459),(942,3449175),(946,1139516820342284448),(947,2892119),(949,16980361435),(950,2048225),(951,27506309415048039130251290),(952,34760011924706101771681818),(953,138555109933185),(954,136355549806721),(957,67103057725954976705020038),(958,126458401448070),(959,12618090910408166268998),(960,579425459811522077639044563138),(963,1085491216999882918),(966,76473561164692741804105885),(968,16644825178),(970,132505715417264),(971,864774697849135191),(972,1040453573673074823),(973,1085496716772638893),(974,864788446912544912),(977,1008911880251637793),(979,999913478230827143),(980,1053944579131490446),(982,1117021362932006955),(983,1085492868750647490),(987,626466576841461225469628711106),(988,1117027414004408500),(989,3481963),(991,12765709902292852490266),(993,810742502202335366),(995,132506252443864),(998,12886204559),(1001,67103463612887336456732814),(1003,1026942225639629000),(1006,37782990583552574948458558),(1008,1026919682966642856),(1009,68010268698597898235125790),(1011,13356005721448725102666),(1012,1121528813870252208),(1016,16309272763),(1017,106664440488106),(1018,86441406115155032525709329),(1022,9335079445720152416409),(1023,16309379294),(1026,122059750981767),(1027,626472924218563573681246240962),(1032,999913479774462087),(1033,1139547611231781084),(1035,71032878431577794735046850),(1036,1013431976244936864),(1037,1121528814205984976),(1041,596756016009306079611418329248),(1044,623997044361412295409798979800),(1047,1139539913106366621),(1048,15772401851),(1049,1581142),(1050,9335178535360469106861),(1052,16980467934),(1053,13208765033582005379170),(1055,9298244509318241714379),(1058,12618090910408166268950),(1059,16175112368),(1061,16980467937),(1063,1121528814205870288),(1064,626472923923402159352547131552),(1065,9150666051479267565736),(1066,9187505493132019638466),(1067,1139543211977171160),(1069,1094503917571096746),(1078,86441553689108172293513230),(1079,14899962043),(1080,1053944579131293831),(1083,15033966688),(1089,128108541304966),(1092,8412526042313250930856),(1095,105565197271208),(1096,97868280176775),(1097,1026923531391565992),(1100,153),(1102,127003861852295),(1103,1094503917571063974),(1108,1139547611231781052),(1110,626473226634521951819785535664),(1112,130307631472813),(1113,1089999768255258790),(1114,1139547610761887925),(1115,2810159),(1116,136351522848936),(1117,129207314808974),(1118,70730757630113133375357129),(1124,136354475475033),(1125,132506722246832),(1129,105559626555479),(1131,16980361403),(1132,1925339),(1133,136905372827849),(1137,1139544861982556347),(1152,41208988808689631782670959885590724639),(1155,4929190102657770195420293478498458),(1161,1139547611231649980),(1162,626471412655433664724085383328),(1165,1139543212648169648),(1169,9334917296341887910056),(1175,1139547058120138920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x104c0abc1ed02d1 0x19cc07181510c6e 0x24c11d41518cca 0xe040a84169813e) (w 0xd2411e83a282a3 0xf5c40b421582a2 0x197c18d831f0816 0x18dc05d86690ce6)) (q (w 0xf3c0a681ca8477 0x1d241eb81230fd2 0x8f607c8299073a 0x9fc16f823f09b1) (w 0x197c190831702b2 0x1984173823b0cd2 0x18dc33980bb0056 0x208c343828882b3))) (q (q (w 0x14ac0bd8299047a 0x54410a81590a3e 0xc8416f831b063e 0xecc33a86690cbe) (w 0x198417384470476 0x18dc33980bb0056 0xf5c134866a82b3 0xb1441f827f07a6)) (q (w 0x35c29d80350586 0x151434085d306ca 0x211429385230e06 0x12d40ac85f300f2) (w 0xc5c01581510972 0xb7c19185b30cc2 0x19a4339865f0642 0x8ec33686370176)))) (q (q (q (w 0xf3c0a6824482b3 0x49c1eb81230fd2 0x198c26b83a3053e 0xb7c11d83b302b2) (w 0xc8418f86610b66 0x197c0a883170646 0x2ec01584470cd2 0x1f1a091c6370ce6)) (q (w 0x111c091866901ea 0x18dc33980bb0056 0x9fc03c837881eb 0x42c2f982c50b66) (w 0xac0a880f900ae 0x198c1a482d90e4e 0x19cc07a83df09ae 0x18dc3e386690cbe))) (q (q (w 0x48202bc1230176 0x220c00c80171062 0xa2426b82ab054a 0x19a43e388290cbe) (w 0xb64091802b088e 0x3d41ef81510c6e 0x72a093c0bb0ce6 0x197c027804b0252)) (q (w 0x21b441885d08097 0x12c2f981298426 0x15c09382c5006a 0xf8439380d70972) (w 0x1c0c15582a509a6 0xa2414c817b0a62 0x111c414815105b2 0x198c01582e70692))))) (q (q (q (q (w 0x198407a83df09ae 0x1f1c334865f0ce6 0x12e09180bb0c6e 0x198c0a884b90251) (w 0x15c11985f280af 0x134c39380d7006a 0xf7c26b815105b2 0x19a432f867301ea)) (q (w 0x48c05d86370f8e 0x15c09382c480af 0x1c0c025844107e6 0xb9c0bd82a50a62) (w 0xa2433182990556 0x20a407a83df09ae 0x54416c87c70692 0xac22386690cbe))) (q (q (w 0x48c31b86730176 0x11b4447402b8cc2 0x236c1ef841308fe 0x38c332404b8056) (w 0x2ee0e181ca80af 0x4cc0968131111d 0x8d449188e281c7 0x235c0b840f58056)) (q (w 0x5dc01581510247 0x4a60a981ce824f 0x262096c56b00ad 0x12cc0f5874f02f2) (w 0x9ec235835f082e 0xac02b82cd025a 0x61410287968267 0xb9c0f485290a6a)))) (q (q (q (w 0x16442e9867101ce 0x22a432380e78cca 0x4ac209817901ea 0x5361a4802b08d6) (w 0x56621f83e101e9 0xda40a68171086a 0x198c33082d50592 0xb6432f87af08d6)) (q (w 0x4cc0158127108e 0x5e4259414d8ce6 0x53409181718826 0x211c32f87af08d6) (w 0x19cc01581510266 0xf7c3c04123824e 0x110c0b681338822 0x47a0a6c7e90882))) (q (q (w 0xd8c0b682a5100a 0x48c0a68057073e 0xac0a88673024e 0x48e0f58098823f) (w 0x15c08f884b0055 0x12b43a78122824f 0xac20484830e3a 0x206c2f541238cd2)) (q (w 0x48c23587af04fa 0x236c0a886690cbe 0x49c339802b0812 0x10ec23f411f823e) (w 0x49e0a884c28247 0x58409b81990a71 0x13742a2820d078e 0x2541b985310a5a)))))) (q (q (q (q (q (w 0x19c42e982e70752 0x1e340a6c4b50cca 0x49c24081eb111e 0x5641e983e10c8e) (w 0x198c330811f087e 0x11ac091822f0cd6 0xac32f82cf04fa 0x19b433980e305aa)) (q (w 0x11ac21a821f05b2 0x38c16a82cf04fa 0x5e601586730cbe 0x191c1a4836901cd) (w 0x10d40ac88a90966 0x1984164812302f2 0xb3c13e846b0cc6 0xb6432f80e305aa))) (q (q (w 0x54441c802b0ce6 0x54c22140e78056 0x4cc221412387c2 0x5b448d84410fd2) (w 0xac0e182028267 0x12cc241824082b3 0xf5c21b8479095a 0x5e6099816d07be)) (q (w 0x10f40c2c4130491 0x544015815902f2 0x39e33980e70246 0x11fa0ccc1570ce5) (w 0xe7c1b181c3917a 0x544015883900ae 0x72c25084c28397 0x664098865f0e86)))) (q (q (q (w 0xac0738057073e 0xf42098c1510ce6 0x10c413f86eb028a 0x13cc3ae8553030e) (w 0x191c173873509e2 0xecc20284870ce2 0x20bc3c6851908d2 0x11fc1e981fb111e)) (q (w 0xb2425a82bf0e9e 0x16441af867308d6 0x17cc03c86630cde 0x4042d9866101de) (w 0x9ec015826f0e7e 0x4c416982cd025a 0x832080c0e700ae 0x191c2598161043e))) (q (q (w 0x20e424384050cda 0x14e437582330862 0x154c10287330222 0x63c298852d09ba) (w 0xb2408f8151096a 0x9ec137873f06be 0xafc08086630cde 0x4b4235847f07a6)) (q (w 0x19cc01580e700ae 0x44609882b70532 0xb9c33883ad08d1 0x66602b802b05ca) (w 0xc220e5c85b08d1 0x7ec10282f300da 0xd7c08f81110396 0x198c15f81990202))))) (q (q (q (q (w 0x19cc015846b0cc2 0x15c09882cd025a 0x46c323406d81ce 0x4042e9806d012a) (w 0xac07380570cc6 0x1d3c2df820280db 0x1214235835b095e 0xf7c25340e78056)) (q (w 0x4061db835d11b6 0xa7c13e81230095 0x1ebc08082310682 0x12140a888570cbe) (w 0x12e07383b70056 0xd5c1cf875707c5 0xedc073804b00ae 0x1b4015848502a2))) (q (q (w 0xc7c02b404b8ce6 0x1dac015406d8ce6 0x48c0ac40e782a2 0x39c14841018ce6) (w 0x12c015815100da 0xa24097827c8223 0x46e16c831b02da 0x1e7448981971165)) (q (w 0x104413e82ff0202 0xf5c11b881b0306 0x39c14482c30266 0x44407186730cbe) (w 0x47e0a8802b0096 0x48e01581510ad1 0x223c20985a30965 0x48c1d9814103f6)))) (q (q (q (w 0xac167836b0dda 0x197c07187af0602 0xf4c0a641238096 0x87c0bf8647087e) (w 0x5c4259878d01ea 0x444015812b0826 0x39c33186610cbe 0x19ac336804b0602)) (q (w 0xb3c1b586ed02ae 0x47c091865f0f5e 0x12c08880e30236 0x3d633981510056) (w 0xebc07a848108a9 0xdac18082f70246 0x197c08f82cf0f5e 0x12c01580e30ce6))) (q (q (w 0x19a432f827c81eb 0x170c45b877e8237 0x121c24086470ce2 0x1bac41c876d0cda) (w 0xdf42f987490a72 0xaf4161827f006a 0x12e433086630b66 0x35c19180e7062e)) (q (w 0xac096827910a2 0xc6c08d826d02a2 0x15c08886730096 0x3d607a866f01ea) (w 0x2bc1e3818d00a5 0x1e403a800b0142 0x10ac214816102c6 0x21143bf818f02f6))))))) (q (q (q (q (q (q (w 0x149429783ed07e2 0x158427285450f76 0xb9c25a85630abe 0x254106400b8752) (w 0x153407784dd0ba6 0x5840c983f10be6 0x12cc243821f0c8e 0x2c226845d0956)) (q (w 0x204c33882e70752 0xe8c2d982ad01ae 0x13ac19188550642 0x54425a80570cde) (w 0x98c14c83170056 0x1644330865d0c22 0x19a43eb80e70cc6 0x2e088804b01ea))) (q (q (w 0x11dc1f080bb0965 0xb3c2088133087a 0x39c025802b02a2 0x19ac073800b054a) (w 0x12c07a86690fae 0x19cc1f4818b0222 0x19cc18d80568017 0xac150836b0236)) (q (w 0x3d413181110096 0x5c047869680eb 0x178c13f877d0ede 0x10a41f640a1862e) (w 0x15143dd827f078a 0x62401a852304c2 0x2842f980790a76 0x204c33882e70752)))) (q (q (q (w 0xe8c2d982ad01ae 0x19bc19188550642 0xac0a884b500ae 0x19841318299062e) (w 0x1f5c33580e70cc6 0x14e4088804b01ea 0x19a403a866d0016 0x104445a40a18972)) (q (w 0x6bc0da82a5111e 0x39c01581510266 0x44402580f50fae 0x1d4336800b0a72) (w 0xa92005c0a10cd2 0x39c050800b059e 0x19cc334807501ea 0x28616c812c8017))) (q (q (w 0x8dc40d84110549 0x19cc02b80e30246 0x98c073804b0056 0xa92057c00b01ea) (w 0x39c13d827700ea 0xe5c2d3407581ea 0x120424183b30576 0xac00580f504c6)) (q (w 0xb9c04a876e8017 0x174c04f87e28177 0x198c17380bb0ede 0x191c005870104fe) (w 0x39c02583170ce2 0x1d407a82630532 0xac24386610902 0x2e07180af02a2))))) (q (q (q (q (w 0x12e03a80a1015d 0x28601583630235 0x12c050800b0ed9 0x2e08880af00ea) (w 0x23c049871b0cc5 0x14ec338404b8056 0xab401a86631026 0x9fc15e8701053e)) (q (w 0x16cc02586610456 0xc6c19085d30be6 0xe7c18b802b0972 0x42c08280f901ae) (w 0x5440b6800b0746 0xb7416d80568097 0xd8c02540758016 0x1b418d811b04f2))) (q (q (w 0x15c33980750056 0xd8c0e187428097 0x12c1cf83b70942 0x1214241867300ae) (w 0x1d4093816d0056 0x924339404b82a2 0x110421e81550382 0x49c015800b0946)) (q (w 0x12ca02bc04b00ea 0x704447846d0202 0x19cc0e3802b0882 0x54403a8057073e) (w 0x11fa02bc04b0016 0x15c252849f02f2 0x49c01584850ce6 0x15e025815100ea)))) (q (q (q (w 0x19cc0e381850055 0x19cc427804b0016 0x2e02b804b00ea 0x2f2015c0170241) (w 0xc640eb404b8076 0x113c2ae81b280af 0x1d616e844080db 0x5d2050c1ab0fe5)) (q (w 0x20cc00540af869a 0x4f404487748177 0xe243ff40898016 0x39e18c816a81c7) (w 0xc640b587671089 0x2be04a80ae81df 0x199207ac3a903e5 0x2cc3ba41018b6a))) (q (q (w 0x17d2082c00b0ee6 0x7c2085c12b0826 0x13040d58165045a 0x121424182a48223) (w 0x1b7c08e86e48237 0xea4036411d898a 0x2ac08085fc80db 0x47e16480ee8157)) (q (w 0x48e1ab83630549 0x49e00580cd0379 0x14e43b980270d7d 0x1afa013c1110402) (w 0x804082864500fe 0x1fe26081df0222 0x1c8c2a080c5007d 0x1fc10084c10166)))))) (q (q (q (q (q (w 0x182013c1df004e 0x9e100802703b6 0x85a01fc2010d95 0x44419b809904a6) (w 0x1860fe81f70982 0x17c3ba88ad0ee5 0x5dc0be868f0d7e 0x17dc260822d042e)) (q (w 0x14e41008027007e 0x9e013803f00c2 0xe14358821d0d41 0xb40cd80c90c12) (w 0x22c4207817d0eea 0x9c32c824b0826 0x17243b280d70356 0x1e41d5402d83fe))) (q (q (w 0xe241c286090d62 0xfe0b7853f0e06 0x35c01386590eea 0x1a841a485c90eca) (w 0x130401684b11192 0xdb2030c1ff0486 0x1841ed805d0b5a 0xb425684b10606)) (q (w 0x1a3c26081ab0486 0xfa016c5f70d96 0x3fc2e486a11192 0x1e441a5813b01ae) (w 0x1ba43b980270cb2 0x112c0ec403f805a 0x974114806505ea 0x89c06782250696)))) (q (q (q (w 0x1ba41128773016e 0x9c32c85e7012a 0x3940ff85c880bb 0x1e4401f85e700ba) (w 0xb643b8201005a 0xfe12184130b59 0xf6c20981c51069 0x13043b981050486)) (q (w 0xeac03c869480bb 0x36415385da80c3 0x1a5403c80070086 0x193c2f783850d4a) (w 0x14e421088990b7a 0x17c30486bb04b6 0x9c29c82010eea 0x176a003c02d0712))) (q (q (w 0x3640fe863d0042 0xe2430480d70086 0x22642de80070402 0x1e41e186bc8043) (w 0x11044648695056a 0x109c31d86b7081a 0x14840df805d037a 0x18427884f50eba)) (q (w 0x18242f783850d4a 0x1c29c82010712 0x16f4013864f0cfa 0x86010802d1132) (w 0x1dcc0df803f00b9 0x17c34786cb0bee 0x14e410080070042 0x1eb44804007805a))))) (q (q (q (q (w 0x17c25a86590d62 0x7dc00340218a72 0xfe1008004805b 0x7dc0028381000d) (w 0x1e06684b90402 0xb12021c381004d 0x22e202ec2c70552 0x43c0fe81f7008e)) (q (w 0xfc1008775027a 0x14e43d681a6808f 0x179c242808880bf 0x37c12780910d62) (w 0x1ff428085c909ea 0x1694347805f0076 0x14e437086590d96 0x17e09e88390eea))) (q (q (w 0x11608381f70089 0x14c1e3814b0039 0x10b4215842900aa 0x83c1f781e303aa) (w 0x761d484b5041a 0x56c35a868f0141 0x15242a184e3003a 0x13bc27884f30e6e)) (q (w 0x1a3431586c90e2a 0x37c2b486e5013e 0x11440338560803b 0x754175807300d2) (w 0x88408a4053813e 0x1562ad873708c6 0xa64214883b058d 0x152425a83f107de)))) (q (q (q (w 0x186278854309de 0x67c092813707a9 0x74c030815b02be 0x13bc278854300aa) (w 0x1562b283a9096a 0x132c02a86810d41 0xd401b803900a6 0xea42e485e7003a)) (q (w 0x169434786e50ffa 0x1b2c364862b0d1a 0x1ac436d80230cb2 0x20e41d988530da6) (w 0x1dac3ba8569008a 0x1b8405c813d00be 0x24541cc80ac803b 0x20e43b585690f72))) (q (q (w 0x96439f874103ee 0x3ec365892f0d1e 0x4f43ba801d0c12 0x7f4023803f000e) (w 0x1e6c45c401d8402 0x1cdc18281f704ae 0x179c01d809109de 0x43c06b86590b4a)) (q (w 0x1dcc07d8609020e 0x9ca011c77305b2 0x8c39383a30136 0x8043b982d902da) (w 0x14e401f801d000e 0x52427488108047 0xe608e86e6806f 0x8a022c7730009)))))))) (q (q (q (q (q (q (q (w 0xe5c028402383fa 0x1a8401d837c808f 0xb1c13f85a50b92 0x14e446482a5008e) (w 0x42c24a82cf0766 0x35c0ff85690bee 0x80407686090206 0x1872028c76b1072)) (q (w 0x1440d081bf0042 0x7f441c876b03ee 0x3b4304810301ae 0x86100806f0402) (w 0x125403a82cf0061 0x14840df84130486 0x8c41c80070042 0x46c2614021803a))) (q (q (w 0x3ec3bd40318586 0x48c15d83a30bd2 0x17a4063804680a3 0x1d0c1f281f50746) (w 0xc402884d9051e 0x10442c180030f86 0x80446584410826 0xb640b985690766)) (q (w 0xc9a001c1fd03ee 0x1cfc03d88190522 0x1ff4100800304ae 0x5b4001c2d902e6) (w 0x8c41c802105b2 0x1e543e34021803a 0x130c1f280f1066a 0xed40a2840d09b2)))) (q (q (q (w 0xb6446587870882 0x7dc0fe88890402 0x672011c1b9108e 0x12540a283b30226) (w 0x1dcc2b4810b08de 0x7f400288890046 0x6e442381f70402 0x7600e80210047)) (q (w 0x74010c3810059 0x74013803e803b 0x9c1008774804f 0x1446b813c804f) (w 0x8040138381003a 0x741268044804f 0x9a018c201004e 0x102400140238046))) (q (q (w 0x121c05985f9026a 0xc41008027003a 0x8c12a81fd03ee 0xb9c04981188007) (w 0x179c35880790076 0x9fc05d85a50b92 0x105420684930c2a 0x43c16c80b10eda)) (q (w 0x182412b8107021a 0x7f40fb88b901f6 0x14e40018039000a 0x7400380310046) (w 0x186c1008005004e 0x10c1008027003a 0x842614003803a 0xe00e8003091a))))) (q (q (q (q (w 0x1e8c07480830df5 0x198a002c0d70b22 0x19ac330867101ba 0x6cc2ae801d8cda) (w 0x19ac03686708043 0x1642011c00b0cda 0x9e2e985f301b6 0x1caa016c02d0015)) (q (w 0x22c08040318712 0x9601680248073 0x872016c3890c45 0x334011403f81c2) (w 0x10e066837a8047 0x8a022c48f0169 0x2c02140238186 0x1bbc15882c28087))) (q (q (w 0x14607385b2808f 0x7740f584c10b29 0xf6075803c80a7 0x1561a282f1068d) (w 0xa8c1f1873d0ae5 0x1f4a02fc4890d9a 0x13c1c482c30f4e 0x1a5c07b803080c3)) (q (w 0x13c43840318cbe 0x602032c0310152 0x1994112815b0212 0xd2439e8675033e) (w 0x1bbc3db82c90032 0xa8c45d85dd0952 0x197c00580d700ca 0x23c02783890cd2)))) (q (q (q (w 0x2942e980a90c8e 0x17743d440658062 0x1bec00ac015002e 0x13c01880a900ca) (w 0x3dc34b40318e76 0xbb41d840658cbe 0x4a421c87af07f6 0x6743d4816700b6)) (q (w 0x18416382870032 0x1cec018833b067a 0xe24334865f0152 0x1cea018c065009e) (w 0x34406980a9002a 0x5602783890062 0x1cea018c4250399 0x19aa002c665000a))) (q (q (w 0x17a027c66f083e 0x123c145405b86fe 0x1961c0802480c3 0x191a033c04d0a71) (w 0x1c0c060809f0b6e 0x109c066800b0362 0x1a403c81e680d3 0x1f342f98035001e)) (q (w 0x227c33585390cc2 0x1e8a034c0110026 0x1a4331406d8082 0x109c0334069809a) (w 0xd2410540678cd6 0xb241518489068a 0xe1402f86650d9a 0x2c06686690cbe)))))) (q (q (q (q (q (w 0x2f427a812680bf 0x33401a805f011e 0x227c03387cd0be6 0x17e03480110026) (w 0x1b432f866900b5 0x4c3e6806900be 0x19c408f82c08027 0xa1c1e8889f07f2)) (q (w 0xfc20e804f0cda 0x7e42d980ab00f2 0x1dc0dd87e10cde 0x14e40a1849d033a) (w 0x942f986650cc6 0x1c1c48381070a 0x10400186690016 0x19b420e81ac804b))) (q (q (w 0x198c047853500c2 0xc64077837702d6 0x1c404285b30156 0x197c334800b000e) (w 0x16e00186650172 0xe6005803900ad 0x19d420288070ce5 0x19ac1d487e707da)) (q (w 0x1eec01c85b3113a 0x1c1f482a50392 0xa6432f86690016 0x15e001866f0cca) (w 0x3f401788930431 0xd2405f813f0c8e 0x6c047809f02d2 0x46c00f818f02f6)))) (q (q (q (w 0x6f433a85b30a5e 0x198c17387dd007e 0x1c02b866d0546 0x199414c86690016) (w 0xc338866f00b6 0x1674090401b8082 0x13c29c866d028e 0x16c00d8421083a)) (q (w 0xb7416b82db0cde 0x17416382c50592 0x19c439d80250082 0x32c29c401b8006) (w 0x7e335804f084e 0x16cc2e9806b0119 0x63c18b80790126 0x1494297877f030e))) (q (q (w 0xa6433182e7037a 0x2c00388051176 0x79a017c6710082 0xb2416d86650bda) (w 0x2c168827d005e 0x7c330865f0cd2 0x3400b80030082 0x9fc14382850032)) (q (w 0x744437801c801b 0x6dc2ad812103ea 0x6400b801f001a 0x2c003801b050e) (w 0x198439d80250082 0xa6410d400d8006 0x19b41648161100a 0x14e4323804503ae))))) (q (q (q (q (w 0x2c00380150152 0x2fc3b8401b8ce2 0xec400f801b0cc6 0x9fc14380190cd6) (w 0xc6404786710082 0x6e33080810b66 0x12429c842103ad 0xb2416e80590cde)) (q (w 0x199418c801b058a 0xb406b80f90b66 0x21c2c9803d0102 0x2c003800d0be6) (w 0x198439d80250082 0x1754483400d8006 0xb42f980430cc6 0xebc29c8031011e))) (q (q (w 0x19a400583e90f52 0xc3f886470cbe 0x19b200dc1f503a2 0x5c00d802f8ffe) (w 0xb6c3cc82c5050a 0x198401280410cca 0x4fc01b401b8006 0xb6c3cc801b0286)) (q (w 0x198401280410cca 0x744018401b8006 0x21c01681f5011e 0x17cc01e85d2807f) (w 0x20406b8050807b 0x116001800b0b26 0x1142f9803903cd 0x1c20e81ad0a6a)))) (q (q (q (w 0xb241c580250016 0xbc00182dd0cde 0xbe001873b004a 0x6f429787bf01e5) (w 0x38c33185f3013e 0x191c00583e90cfe 0xa1440282990fe2 0x640038799003e)) (q (w 0x6c012802f058a 0xc39d80410cc2 0x23c0184039801a 0xa943d4874b0a72) (w 0x9dc01c866d075e 0x1e643f886470016 0x640fa81d1100a 0x9401782c5002e))) (q (q (w 0x104330800d0036 0xf201cc0030e76 0x14e42978043015e 0x19b43d48663037a) (w 0xe413e82a1053e 0x6400b801f03ea 0x20141628299050a 0x191c00d802f0f32)) (q (w 0x1c012800d0fe2 0x198432f86690016 0x36001873b0082 0x75a00bc00300c9) (w 0xb64332800511a6 0xb24001800b000e 0x7e02688708037 0x96001800b007d))))))) (q (q (q (q (q (w 0x1c404282390351 0x25a017c0030016 0x19d410480310446 0x4840fa856903a2) (w 0x170c0d2802f0346 0x199c01285f30076 0x5c00486110cba 0x2c32381c909fe)) (q (w 0xc3368007084a 0xdc00d84ea804b 0x4dc0a3813f0322 0x10940b08017004a) (w 0x164400580070316 0x96001866d0c8e 0x1cec012801f0a71 0x21c016401f8006))) (q (q (w 0x23c04f85f3004b 0x7b43f0402d8006 0x6740a980030cd2 0x1cec0a1849d009a) (w 0x5c3ff402f8006 0xb1c00c802a8063 0x19c4173818f0532 0x10840de852f0062)) (q (w 0x5c00580070cde 0xc3238663005a 0xa6400d88048033 0x109c0de852f031e) (w 0x14e400b800b0cd6 0xb9c323802d000e 0xb1a00dc0030ce2 0x51c14384c307ea)))) (q (q (q (w 0xac3ff801a8057 0x198c29c80170032 0x4c09040198006 0x236400c800f0022) (w 0xc39d801f005e 0x14e400b8830801f 0xc330800d001e 0x4402682108023)) (q (w 0x1984006800f0e76 0x12c2f940118006 0x23c05380a9004e 0x117c39040138b22) (w 0xc2c0f7816f022e 0x197433381a9061a 0x109400581ad0a6a 0x9a00cc34905d2))) (q (q (w 0x17cc00c800506b2 0xec1948003000e 0x58c1a180250be6 0x8c10d82e502ba) (w 0x1540e8829908a2 0x164424980130b9e 0x6dc2ad812709ea 0x19ac1d484250016)) (q (w 0x19c439d83b30272 0x1c29c80170fe2 0x19b4330800d001e 0x11a002c0030022) (w 0x121c31084ab04ee 0xa64332867508c2 0x174c1a480bf069e 0x23c05180d5031e))))) (q (q (q (q (w 0xd401d85f3004a 0x197c334800b000e 0x198c173866d084a 0x5c3f886710cc2) (w 0x146c0ca40138006 0xa64332846109d6 0x28c06a818f017e 0x1c0438025011e)) (q (w 0xb9c33684250016 0x5c3f886710cc6 0x1f406040198006 0x17cc04e800100c6) (w 0x11740f280130032 0x198c0e882e703e6 0x19ac1d48005003a 0x14bc281855b0272))) (q (q (w 0x49c0d881b709ea 0x5c3f886710766 0x2c0038539084a 0x1cec00486110cba) (w 0x3400782070b22 0xc008866d0cc2 0x19d424384aa800b 0x101406a8349092e)) (q (w 0x1eec00083ef00c6 0x30c10d81c90536 0xecc22481390cd6 0x197400580070ce2) (w 0x81c00486610c22 0x117400186630cda 0x9dc019400183ca 0xbe417e805303d6)))) (q (q (q (w 0x1db41c4802903c2 0x2624684591122 0x19a40e880010fe2 0x5940ad804d0006) (w 0x622e8143093a 0xc3f881df0011 0x50c24e8165009a 0x4e406180208013)) (q (w 0x117400080090766 0xc334800b000e 0x19ac06180f48003 0x1c33883b30272) (w 0x4e001866d0016 0x50c026814f0011 0xb9c00080128013 0x19a433180090ce2))) (q (q (w 0xa2000c0030cc2 0x23c3fa85b303f2 0x6f414c84f500aa 0x4e433580c30436) (w 0x1fc42f986710766 0x41c280150926 0x1340a1849d02b6 0x3c008866d000a)) (q (w 0x198439d800d0b22 0xc00580070cd2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h32 h59 h60 h61 h69 h73 h91 h92 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u91 Z1427 91) 92),(R Z2750 u119 119),Z3975⟩,⟨Z543,(R Z1769 u39 39),(R u127 Z3151 127),Z4092⟩,⟨Z816,(R u98 Z2157 98),Z3542,Z816⟩,⟨(R u82 Z1114 82),(R u127 (R u103 Z2416 103) 127),Z3885,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1506,(R u63 Z2815 63),Z4006⟩,⟨Z639,(R u103 Z1881 103),Z3209,(R (R Z4122 u60 60) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z3719,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R Z2484 u128 128),Z3914,Z1182⟩⟩,⟨⟨(R u103 Z333 103),Z1540,(R (R Z2909 u119 119) u128 128),Z4029⟩,⟨Z750,(R (R u103 Z2007 103) u119 119),(R u127 Z3255 127),Z4140⟩,⟨(R u91 Z952 91),Z2323,Z3773,(R u91 Z952 91)⟩,⟨Z1224,Z2598,Z3934,Z1224⟩⟩,⟨⟨(R u1 Z417 1),(R u98 (R u65 Z1689 65) 98),(R Z2989 u60 60),(R (R Z4068 u32 32) u107 107)⟩,⟨Z784,Z2054,Z3375,(R Z4163 u60 60)⟩,⟨Z1038,Z2368,Z3840,Z1038⟩,⟨(R Z1286 u73 73),Z2691,Z3956,(R Z1286 u73 73)⟩⟩⟩,⟨⟨⟨Z88,(R Z1469 u61 61),Z2781,(R Z3979 u60 60)⟩,⟨(R (R Z560 u73 73) u107 107),(R Z1796 u107 107),(R u127 Z3161 127),Z4097⟩,⟨Z820,Z2166,Z3561,Z820⟩,⟨Z1126,(R u127 (R u103 Z2428 103) 127),Z3897,Z1126⟩⟩,⟨⟨Z249,Z1520,Z2870,Z4012⟩,⟨Z660,(R u98 Z1932 98),Z3222,Z4127⟩,⟨(R u82 Z902 82),Z2276,Z3733,(R u82 Z902 82)⟩,⟨Z1201,Z2499,Z3918,Z1201⟩⟩,⟨⟨Z343,Z1551,Z2921,Z4052⟩,⟨Z759,Z2011,(R u63 Z3272 63),(R Z4149 u60 60)⟩,⟨Z966,Z2329,Z3803,Z966⟩,⟨Z1228,(R Z2620 u59 59),(R Z3938 u60 60),Z1228⟩⟩,⟨⟨Z460,(R u34 Z1719 34),Z2997,(R Z4072 u32 32)⟩,⟨Z795,Z2080,Z3445,(R Z4167 u60 60)⟩,⟨Z1058,Z2374,Z3854,Z1058⟩,⟨(R u82 Z1323 82),Z2700,Z3960,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1490,Z2793,(R Z3987 u32 32)⟩,⟨Z621,(R u98 Z1836 98),(R u127 Z3165 127),Z4102⟩,⟨Z824,(R Z2193 u59 59),Z3596,Z824⟩,⟨Z1151,Z2458,(R Z3903 u32 32),Z1151⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1530,Z2882,Z4018⟩,⟨Z695,(R u98 Z1943 98),(R Z3227 u128 128),(R Z4131 u60 60)⟩,⟨(R u82 Z912 82),(R Z2300 u61 61),Z3741,(R u82 Z912 82)⟩,⟨Z1213,Z2538,Z3924,Z1213⟩⟩,⟨⟨(R Z347 u69 69),(R (R Z1574 u27 27) u32 32),(R (R Z2938 u59 59) u61 61),Z4058⟩,⟨(R Z774 u95 95),(R u103 Z2041 103),Z3323,Z4154⟩,⟨(R u82 Z1000 82),Z2345,Z3826,(R u82 Z1000 82)⟩,⟨Z1235,(R (R Z2646 u119 119) u123 123),Z3945,Z1235⟩⟩,⟨⟨Z512,(R u98 Z1735 98),Z3015,(R Z4076 u32 32)⟩,⟨Z808,(R (R Z2114 u73 73) u107 107),Z3463,Z808⟩,⟨(R Z1074 u69 69),Z2382,Z3874,(R Z1074 u69 69)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R Z2726 u61 61),Z3965,(R u92 (R u91 Z1369 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1496 u95 95),Z2804,(R Z3996 u107 107)⟩,⟨Z631,Z1852,(R Z3199 u61 61),(R Z4118 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2230,Z3651,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2472,Z3908,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z305,Z1535,Z2901,Z4024⟩,⟨Z724,(R u103 Z1991 103),(R u63 Z3236 63),Z4136⟩,⟨Z924,Z2312,Z3760,Z924⟩,⟨Z1217,(R u98 (R u82 Z2577 82) 98),(R Z3929 u107 107),Z1217⟩⟩,⟨⟨Z397,(R (R Z1656 u95 95) u128 128),(R Z2961 u123 123),(R Z4063 u60 60)⟩,⟨Z778,(R u103 Z2045 103),Z3335,Z4159⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2359,Z3833,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R Z1259 u27 27),Z2679,Z3951,(R Z1259 u27 27)⟩⟩,⟨⟨Z519,(R u98 Z1740 98),(R u92 Z3112 92),(R Z4082 u107 107)⟩,⟨Z812,(R u98 Z2148 98),Z3488,Z812⟩,⟨(R u82 Z1107 82),(R u63 Z2394 63),Z3881,(R u82 Z1107 82)⟩,⟨(R u92 (R u91 Z1423 91) 92),Z2745,(R Z3970 u107 107),(R u92 (R u91 Z1423 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u92 (R u91 Z1429 91) 92),(R Z2752 u119 119),Z3976⟩,⟨(R u91 Z544 91),(R u103 Z1778 103),(R u127 Z3152 127),Z4094⟩,⟨Z817,(R u98 Z2160 98),Z3543,Z817⟩,⟨(R u82 Z1115 82),(R u127 Z2418 127),Z3886,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1507,(R u63 Z2817 63),Z4008⟩,⟨Z647,(R u103 Z1892 103),Z3211,(R Z4123 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2268,Z3721,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1185,(R Z2485 u128 128),Z3915,Z1185⟩⟩,⟨⟨Z334,Z1541,(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨Z752,(R (R u103 Z2008 103) u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4144⟩,⟨(R u91 Z960 91),Z2325,Z3787,(R u91 Z960 91)⟩,⟨Z1225,Z2606,Z3935,Z1225⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u65 Z1692 65) 98),(R Z2991 u60 60),(R Z4069 u32 32)⟩,⟨Z786,Z2057,Z3395,Z4164⟩,⟨Z1039,Z2369,Z3841,Z1039⟩,⟨(R u18 Z1293 18),Z2696,Z3957,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1470 u61 61),Z2782,Z3980⟩,⟨Z565,(R u98 Z1826 98),(R u127 Z3162 127),Z4098⟩,⟨Z821,Z2174,Z3589,Z821⟩,⟨Z1129,Z2435,Z3898,Z1129⟩⟩,⟨⟨Z261,Z1527,Z2873,(R Z4013 u60 60)⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1936 98),(R Z3224 u128 128),Z4128⟩,⟨(R u82 Z906 82),Z2283,Z3735,(R u82 Z906 82)⟩,⟨Z1210,Z2511,Z3919,Z1210⟩⟩,⟨⟨(R u103 Z344 103),(R u63 Z1568 63),Z2922,(R Z4054 u107 107)⟩,⟨Z761,Z2031,Z3317,(R Z4150 u60 60)⟩,⟨(R u18 Z973 18),Z2332,Z3806,(R u18 Z973 18)⟩,⟨Z1229,Z2630,Z3939,Z1229⟩⟩,⟨⟨Z498,(R u98 Z1730 98),Z3003,(R Z4073 u32 32)⟩,⟨Z805,Z2083,Z3458,Z805⟩,⟨Z1064,Z2375,Z3861,Z1064⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2712,Z3961,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1492,Z2794,(R Z3988 u32 32)⟩,⟨Z622,(R u98 Z1837 98),(R u127 Z3166 127),(R Z4114 u107 107)⟩,⟨Z825,(R Z2195 u59 59),Z3606,Z825⟩,⟨Z1153,Z2459,Z3904,Z1153⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1532,Z2883,(R Z4019 u32 32)⟩,⟨Z718,(R u98 Z1948 98),(R Z3229 u128 128),Z4132⟩,⟨(R u82 Z914 82),(R Z2302 u61 61),Z3756,(R u82 Z914 82)⟩,⟨Z1214,Z2539,(R Z3925 u32 32),Z1214⟩⟩,⟨⟨Z377,(R u92 Z1643 92),Z2956,Z4059⟩,⟨(R Z775 u95 95),(R u103 Z2042 103),Z3325,(R Z4156 u60 60)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2356,Z3829,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1242,Z2647,(R Z3946 u32 32),Z1242⟩⟩,⟨⟨Z513,(R u98 Z1736 98),Z3016,(R (R Z4077 u32 32) u60 60)⟩,⟨Z809,(R (R Z2116 u73 73) u107 107),Z3464,Z809⟩,⟨(R Z1075 u69 69),(R u63 Z2385 63),Z3875,(R Z1075 u69 69)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2734,(R Z3966 u32 32),(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨Z139,(R Z1497 u95 95),Z2805,Z3998⟩,⟨Z632,Z1872,(R Z3200 u61 61),(R Z4119 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2261,Z3670,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2476,Z3909,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1536,Z2904,Z4025⟩,⟨Z747,(R u103 Z1997 103),(R u63 Z3244 63),Z4137⟩,⟨Z936,Z2320,Z3762,Z936⟩,⟨Z1218,(R u98 (R u82 Z2583 82) 98),Z3930,Z1218⟩⟩,⟨⟨Z399,(R u34 (R u1 Z1663 1) 34),(R Z2964 u123 123),Z4064⟩,⟨Z779,(R u103 Z2046 103),Z3337,(R Z4160 u60 60)⟩,⟨Z1023,Z2361,Z3835,Z1023⟩,⟨(R u91 Z1262 91),Z2680,Z3952,(R u91 Z1262 91)⟩⟩,⟨⟨Z521,(R u98 Z1742 98),(R u92 Z3113 92),Z4084⟩,⟨Z813,(R u98 Z2151 98),Z3536,Z813⟩,⟨(R u82 Z1108 82),(R u63 Z2398 63),Z3882,(R u82 Z1108 82)⟩,⟨(R u92 (R u91 Z1424 91) 92),(R Z2747 u119 119),Z3971,(R u92 (R u91 Z1424 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u92 (R u91 Z1430 91) 92),Z2753,Z3977⟩,⟨(R u91 Z546 91),(R u103 Z1779 103),(R u127 Z3153 127),Z4095⟩,⟨Z818,(R u98 Z2161 98),Z3559,Z818⟩,⟨(R u82 Z1119 82),(R u127 (R u103 Z2422 103) 127),Z3895,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1510,(R u63 Z2821 63),Z4009⟩,⟨Z648,(R Z1903 u69 69),Z3212,Z4124⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2271 u107 107),Z3722,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1188,(R Z2486 u128 128),(R Z3916 u60 60),Z1188⟩⟩,⟨⟨(R u103 Z335 103),Z1542,(R Z2911 u128 128),(R Z4032 u60 60)⟩,⟨Z754,(R (R u103 Z2009 103) u119 119),(R u63 Z3266 63),Z4146⟩,⟨(R u91 Z961 91),Z2326,Z3789,(R u91 Z961 91)⟩,⟨Z1226,(R Z2615 u59 59),Z3936,Z1226⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),Z2992,(R Z4070 u32 32)⟩,⟨Z790,Z2064,Z3399,(R Z4165 u60 60)⟩,⟨Z1051,Z2370,Z3842,Z1051⟩,⟨(R u18 Z1297 18),Z2697,Z3958,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1471 u61 61),Z2783,Z3982⟩,⟨Z613,(R u98 Z1827 98),(R u127 Z3163 127),(R Z4099 u60 60)⟩,⟨Z822,Z2185,Z3591,Z822⟩,⟨Z1141,Z2456,Z3899,Z1141⟩⟩,⟨⟨(R Z270 u2 2),Z1528,Z2874,(R Z4014 u60 60)⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1937 98),(R Z3225 u128 128),Z4129⟩,⟨(R u82 Z909 82),(R Z2297 u61 61),Z3738,(R u82 Z909 82)⟩,⟨Z1211,Z2525,Z3920,Z1211⟩⟩,⟨⟨(R u103 Z345 103),(R u63 Z1569 63),(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨Z765,(R u103 Z2039 103),Z3318,Z4152⟩,⟨(R u82 Z997 82),Z2333,Z3809,(R u82 Z997 82)⟩,⟨Z1231,(R (R Z2641 u119 119) u123 123),Z3940,Z1231⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u98 Z1731 98),Z3004,(R Z4074 u32 32)⟩,⟨Z806,Z2096,Z3460,Z806⟩,⟨(R Z1070 u69 69),Z2377,Z3866,(R Z1070 u69 69)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R Z2721 u61 61),Z3962,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1494 u95 95),Z2795,Z3992⟩,⟨Z628,(R u98 Z1838 98),Z3177,(R Z4115 u107 107)⟩,⟨Z828,(R Z2196 u59 59),Z3613,Z828⟩,⟨Z1154,Z2460,Z3905,Z1154⟩⟩,⟨⟨Z300,Z1533,Z2897,Z4021⟩,⟨Z721,(R u103 Z1986 103),(R u63 Z3234 63),Z4134⟩,⟨(R u82 (R Z916 u66 66) 82),Z2310,Z3758,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R u34 (R u18 Z2551 18) 34),Z3926,Z1215⟩⟩,⟨⟨Z378,(R u92 Z1644 92),(R Z2959 u123 123),Z4060⟩,⟨(R Z776 u95 95),(R u103 Z2043 103),Z3327,Z4157⟩,⟨(R u82 Z1009 82),Z2357,Z3830,(R u82 Z1009 82)⟩,⟨Z1254,Z2654,Z3948,Z1254⟩⟩,⟨⟨Z516,(R u98 Z1737 98),Z3017,(R Z4078 u32 32)⟩,⟨Z810,(R u34 Z2125 34),Z3465,Z810⟩,⟨(R u18 Z1095 18),(R u63 Z2388 63),Z3879,(R u18 Z1095 18)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2743,Z3967,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z146,(R Z1499 u95 95),(R u63 Z2808 63),Z4000⟩,⟨Z633,(R Z1875 u39 39),(R Z3201 u61 61),(R Z4120 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2262,Z3716,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2479,Z3912,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z331,Z1538,(R (R Z2906 u119 119) u128 128),Z4027⟩,⟨Z748,(R (R u103 Z2005 103) u119 119),(R u63 Z3246 63),Z4138⟩,⟨(R u91 Z948 91),Z2321,Z3763,(R u91 Z948 91)⟩,⟨Z1222,(R u98 (R u82 Z2586 82) 98),Z3931,Z1222⟩⟩,⟨⟨Z400,(R u34 (R u1 Z1666 1) 34),Z2965,(R Z4065 u32 32)⟩,⟨Z781,(R u103 Z2047 103),Z3339,Z4161⟩,⟨Z1027,Z2363,Z3837,Z1027⟩,⟨Z1268,Z2682,Z3954,Z1268⟩⟩,⟨⟨Z525,(R u98 (R Z1745 u66 66) 98),(R u92 Z3117 92),Z4086⟩,⟨Z814,(R u98 Z2152 98),Z3538,Z814⟩,⟨(R u82 Z1109 82),(R u63 Z2401 63),Z3883,(R u82 Z1109 82)⟩,⟨(R u92 (R u91 Z1425 91) 92),(R Z2748 u119 119),Z3972,(R u92 (R u91 Z1425 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1447,Z2755,Z3978⟩,⟨(R u91 Z555 91),(R u103 Z1791 103),(R u127 Z3154 127),Z4096⟩,⟨Z819,(R u98 Z2163 98),Z3560,Z819⟩,⟨(R u82 Z1120 82),(R u127 Z2424 127),Z3896,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1519,(R u63 Z2824 63),Z4010⟩,⟨Z654,(R u34 Z1924 34),Z3220,Z4126⟩,⟨(R u82 Z901 82),(R Z2273 u107 107),Z3724,(R u82 Z901 82)⟩,⟨Z1192,Z2488,Z3917,Z1192⟩⟩,⟨⟨(R u103 Z336 103),Z1546,Z2912,(R Z4050 u32 32)⟩,⟨Z755,(R (R u103 Z2010 103) u119 119),(R u63 Z3267 63),Z4148⟩,⟨(R u91 Z963 91),Z2328,Z3801,(R u91 Z963 91)⟩,⟨Z1227,(R Z2616 u59 59),Z3937,Z1227⟩⟩,⟨⟨Z429,(R u98 (R u65 Z1695 65) 98),Z2995,(R Z4071 u32 32)⟩,⟨Z792,Z2076,Z3408,Z4166⟩,⟨Z1053,Z2371,Z3849,Z1053⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2699,(R Z3959 u60 60),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1473 u61 61),Z2788,Z3986⟩,⟨Z618,(R u98 Z1828 98),(R u127 Z3164 127),(R Z4100 u60 60)⟩,⟨Z823,(R Z2191 u59 59),Z3594,Z823⟩,⟨Z1145,Z2457,Z3902,Z1145⟩⟩,⟨⟨Z287,Z1529,Z2881,Z4016⟩,⟨Z680,(R u98 Z1942 98),(R Z3226 u128 128),Z4130⟩,⟨(R u82 Z910 82),(R Z2299 u61 61),Z3739,(R u82 Z910 82)⟩,⟨Z1212,Z2537,Z3921,Z1212⟩⟩,⟨⟨(R u103 Z346 103),(R u63 Z1573 63),(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨(R Z773 u95 95),(R u103 Z2040 103),Z3321,Z4153⟩,⟨(R u92 (R u82 Z998 82) 92),Z2339,Z3823,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1234,(R (R Z2642 u119 119) u123 123),Z3942,Z1234⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1732 98),Z3013,(R Z4075 u32 32)⟩,⟨Z807,(R (R Z2112 u73 73) u107 107),Z3462,Z807⟩,⟨(R Z1072 u69 69),Z2380,Z3873,(R Z1072 u69 69)⟩,⟨(R u82 Z1332 82),(R Z2722 u61 61),Z3963,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1495 u95 95),Z2802,(R Z3995 u107 107)⟩,⟨Z630,(R u98 Z1839 98),Z3194,(R Z4117 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3620,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1161,Z2461,(R Z3907 u107 107),Z1161⟩⟩,⟨⟨Z302,Z1534,Z2898,(R Z4023 u107 107)⟩,⟨Z723,(R u103 Z1988 103),(R u63 Z3235 63),Z4135⟩,⟨Z917,Z2311,Z3759,Z917⟩,⟨Z1216,(R u34 (R u18 Z2561 18) 34),Z3927,Z1216⟩⟩,⟨⟨Z387,(R u92 Z1649 92),(R Z2960 u123 123),Z4061⟩,⟨Z777,(R u103 Z2044 103),Z3331,Z4158⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2358,Z3831,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R Z1256 u27 27),Z2678,(R Z3950 u107 107),(R Z1256 u27 27)⟩⟩,⟨⟨Z517,(R u98 Z1739 98),Z3111,(R Z4081 u107 107)⟩,⟨Z811,(R u98 Z2145 98),Z3467,Z811⟩,⟨(R u82 Z1103 82),(R u63 Z2392 63),Z3880,(R u82 Z1103 82)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2744,Z3968,(R u92 (R u91 Z1421 91) 92)⟩⟩⟩,⟨⟨⟨Z172,Z1500,(R u63 Z2811 63),Z4004⟩,⟨Z634,(R u103 Z1880 103),Z3208,(R Z4121 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2266,Z3718,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2482 u128 128),Z3913,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1539,(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z749,(R u103 Z2006 103),(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4139 u60 60)⟩,⟨(R u91 Z951 91),Z2322,Z3764,(R u91 Z951 91)⟩,⟨Z1223,(R u98 (R u82 Z2587 82) 98),Z3933,Z1223⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1669 1) 34),Z2972,(R Z4066 u32 32)⟩,⟨Z782,Z2051,Z3341,Z4162⟩,⟨Z1032,Z2367,Z3839,Z1032⟩,⟨(R u91 Z1274 91),Z2690,Z3955,(R u91 Z1274 91)⟩⟩,⟨⟨Z530,Z1746,(R (R Z3118 u123 123) u128 128),Z4090⟩,⟨Z815,(R u98 Z2154 98),Z3540,Z815⟩,⟨(R u82 Z1113 82),(R u127 Z2411 127),Z3884,(R u82 Z1113 82)⟩,⟨(R u92 (R u91 Z1426 91) 92),(R Z2749 u119 119),Z3974,(R u92 (R u91 Z1426 91) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
