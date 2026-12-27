import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 3288719401) (lf 14832836821) (lf 3359055)) (node (lf 5570224147) (lf 3825655861) (lf 6375989279) (lf 3416479)) (node (lf 8117414157133615939724) (lf 11806195463340117327904) (lf 13651140117479000129586) (lf 119860592590926)) (node (lf 3825541129) (lf 7315529805) (lf 3522841) (lf 3825541129))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 12617996333166656897046) (lf 3539291)) (node (lf 10256777044238889312274) (lf 101716906541208) (lf 127558852821190) (lf 128652524994576)) (node (lf 87971601793174) (lf 1468220762757857351) (lf 16443662517) (lf 87971601793174)) (node (lf 58827831894059) (lf 52232104501263) (lf 3326245) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 3825639475) (lf 119311441666201) (lf 3506535)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 59930564976683) (lf 1277980)) (node (lf 88521223381137) (lf 7047028745) (lf 2007277) (lf 88521223381137)) (node (lf 7315234859) (lf 5436448785) (lf 3359031) (lf 7315234859))) (node (node (lf 44532435656719) (lf 31339772698647) (lf 120410617757850) (lf 3391859)) (node (lf 120407194837147) (lf 12685107373) (lf 7315742765) (lf 119858445107246)) (node (lf 1324114368627277863) (lf 58829979607051) (lf 3285391) (lf 1324114368627277863)) (node (lf 25841409253391) (lf 133605361361107) (lf 3506497) (lf 25841409253391)))) (node (node (node (lf 1630345) (lf 3288702993) (lf 14832803989) (lf 3539279)) (node (lf 10182981059645553156114) (lf 466999) (lf 194621209362531) (lf 3441023)) (node (lf 18144022454295) (lf 1441185969377509408) (lf 134706483716275) (lf 119861129461846)) (node (lf 15637749927) (lf 15906480331) (lf 3408159) (lf 15637749927))) (node (node (lf 2885902347) (lf 63225610002451) (lf 119311441748119) (lf 3342685)) (node (lf 12282175639) (lf 67624059232307) (lf 1908841) (lf 95667712540696)) (node (lf 1318945) (lf 127007486189767) (lf 7047159865) (lf 1318945)) (node (lf 10994736874783114616842) (lf 12322848423038629232654) (lf 3244331) (lf 10994736874783114616842))) (node (node (lf 9961593105863934074890) (lf 3825639445) (lf 51133398278219) (lf 3457387)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 13355992207901063725098) (lf 100066161770526)) (node (lf 368681) (lf 14564335817) (lf 1941693) (lf 368681)) (node (lf 11879686315) (lf 114912858284177) (lf 3506487) (lf 11879686315))) (node (node (lf 114910844559501) (lf 11437260579666835849238) (lf 121510733455517) (lf 3228021)) (node (lf 119857371906203) (lf 516155) (lf 130307833036972) (lf 102266795671606)) (node (lf 127005338443943) (lf 120410416455883) (lf 3416479) (lf 127005338443943)) (node (lf 11142112669538808283150) (lf 133055538430163) (lf 3195205) (lf 11142112669538808283150)))) (node (node (node (lf 1368215) (lf 401425) (lf 48934106587159) (lf 3424599)) (node (lf 1237015) (lf 466985) (lf 16242229475) (lf 85771570872336)) (node (lf 86441664369572614550798358) (lf 1745097) (lf 134156727894194) (lf 128657491050586)) (node (lf 12416524425) (lf 14027432077) (lf 3522847) (lf 12416524425))) (node (node (lf 112710479126669) (lf 11289920815357093109778) (lf 118761685926038) (lf 3228003)) (node (lf 14429708439) (lf 32439015923739) (lf 128108608430249) (lf 117657945423896)) (node (lf 2214846481) (lf 15503794375) (lf 206715166064696) (lf 2214846481)) (node (lf 129205167038635) (lf 936862535504150670) (lf 3440943) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 12685058227) (lf 104576584825607806998102042) (lf 3342701)) (node (lf 50031738724379) (lf 1548349) (lf 130307900137643) (lf 119857371365406)) (node (lf 1482921) (lf 15638012041) (lf 1007679) (lf 1482921)) (node (lf 12685025453) (lf 50033618231379) (lf 3440955) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 14832803997) (lf 3252619)) (node (lf 33537051025429) (lf 4228341791) (lf 202317119488048) (lf 1490998)) (node (lf 12282355879) (lf 119860593524939) (lf 3547567) (lf 12282355879)) (node (lf 96768768688294) (lf 7852433491) (lf 3342661) (lf 96768768688294)))) (node (node (node (lf 1188989886728896521) (lf 97318457409680) (lf 52232641470487) (lf 3391835)) (node (lf 30238650327059) (lf 101717107875993) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 88521357615247) (lf 47834058006599) (lf 7852679253) (lf 128658296356966)) (node (lf 1400875) (lf 44535523106831) (lf 3195173) (lf 1400875))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 5973401685) (lf 3359079)) (node (lf 84628054252200188107210772) (lf 94905178124558541550665770) (lf 1925227) (lf 128653061865496)) (node (lf 10625473221738958618640) (lf 15503909063) (lf 8255332411) (lf 10625473221738958618640)) (node (lf 128655344107691) (lf 1712209) (lf 3162419) (lf 128655344107691))) (node (node (lf 13892837519) (lf 12416622741) (lf 120410684874907) (lf 3457393)) (node (lf 50029859659787) (lf 4094074909) (lf 129758144315562) (lf 133051511095326)) (node (lf 30239724216359) (lf 58829979623499) (lf 3187075) (lf 30239724216359)) (node (lf 15906218125) (lf 50033618214931) (lf 3350935) (lf 15906218125))) (node (node (lf 3422724115) (lf 828762948696850582) (lf 6376087631) (lf 3473785)) (node (lf 121506572230805) (lf 4094107697) (lf 64329148555347) (lf 119859250413626)) (node (lf 3288670247) (lf 6241755211) (lf 3244303) (lf 3288670247)) (node (lf 1450033) (lf 14564368595) (lf 3342663) (lf 1450033))))) (node (node (node (node (lf 1171593) (lf 3288719377) (lf 16443449557) (lf 3440975)) (node (lf 3422773267) (lf 3825655861) (lf 1859683) (lf 3359103)) (node (lf 8117414155484147122316) (lf 1441185969646010416) (lf 13651140117478999998514) (lf 1687630)) (node (lf 7046897705) (lf 7315628109) (lf 3277083) (lf 7046897705))) (node (node (lf 1812062219) (lf 63225610018867) (lf 12617996333166656798742) (lf 3178845)) (node (lf 10671562903) (lf 1531963) (lf 127558852821158) (lf 133050571571216)) (node (lf 87971601793166) (lf 1468229558850879559) (lf 134706416484532) (lf 87971601793166)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 3162407) (lf 58827026554891))) (node (node (lf 43433863536651) (lf 4094074931) (lf 119311374647496) (lf 3539303)) (node (lf 7969714099905612644488) (lf 103916399648923) (lf 58830516477995) (lf 126454307012636)) (node (lf 88521290514584) (lf 14027399367) (lf 2007261) (lf 88521290514584)) (node (lf 4094042157) (lf 5436416017) (lf 3408183) (lf 4094042157))) (node (node (lf 44533509398543) (lf 30239992635415) (lf 1810525) (lf 3424627)) (node (lf 120409073885339) (lf 12685107357) (lf 1639370194860736556) (lf 1425454)) (node (lf 1324114369164148775) (lf 12175256455500821782538) (lf 3293443) (lf 1324114369164148775)) (node (lf 11142112670088899674150) (lf 133605361377491) (lf 3522881) (lf 11142112670088899674150)))) (node (node (node (lf 1237135) (lf 401453) (lf 16443416725) (lf 3244369)) (node (lf 99516339658901) (lf 3825655849) (lf 194621209395299) (lf 3473791)) (node (lf 18144022454287) (lf 630857) (lf 134706483585203) (lf 1753174)) (node (lf 12416589993) (lf 13758980237) (lf 3440927) (lf 12416589993))) (node (node (lf 5033385995) (lf 63225878437907) (lf 119311441649815) (lf 3318163)) (node (lf 14429659287) (lf 33539064422427) (lf 860263) (lf 100065759117336)) (node (lf 2214846493) (lf 13893181639) (lf 206715971502168) (lf 2214846493)) (node (lf 10994736881380184383498) (lf 114912858300615) (lf 3309867) (lf 10994736881380184383498))) (node (node (lf 10671497359) (lf 7852204085) (lf 104576584825608357357961290) (lf 3539307)) (node (lf 1269787) (lf 103366643826842) (lf 13355992207350703931434) (lf 102265185058846)) (node (lf 434217) (lf 15638077641) (lf 16443482301) (lf 434217)) (node (lf 12684992683) (lf 114912791199944) (lf 3522871) (lf 12684992683))) (node (node (lf 114910844690577) (lf 11437260579116744491030) (lf 14832853197) (lf 3277173)) (node (lf 119859250954395) (lf 516151) (lf 202317388120144) (lf 113261912113206)) (node (lf 12282306727) (lf 129206509478091) (lf 3449251) (lf 12282306727)) (node (lf 97318524510375) (lf 133055538446547) (lf 3227973) (lf 97318524510375)))) (node (node (node (lf 1630359) (lf 97318524526737) (lf 52232775721031) (lf 3473751)) (node (lf 30238650343447) (lf 466969) (lf 16242262243) (lf 86871082516496)) (node (lf 86441664369572614550798350) (lf 1745101) (lf 134156727763122) (lf 1884262)) (node (lf 15637881001) (lf 15906611405) (lf 3178785) (lf 15637881001))) (node (node (lf 112161730035853) (lf 102816619602099) (lf 118761685827734) (lf 3260771)) (node (lf 118209782210711) (lf 67623924949035) (lf 15638249672) (lf 119856968712216)) (node (lf 2214830105) (lf 127008023109831) (lf 1693417238545760312) (lf 2214830105)) (node (lf 129205167055019) (lf 114363102478478) (lf 3457327) (lf 129205167055019))) (node (node (lf 113810124972175) (lf 12148170901) (lf 121510733439179) (lf 3285391)) (node (lf 32437673615379) (lf 4094124085) (lf 129207851638955) (lf 1294366)) (node (lf 1482925) (lf 8560262142083443769480) (lf 778303) (lf 1482925)) (node (lf 11879686285) (lf 63227757764691) (lf 3473723) (lf 11879686285))) (node (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 14832738461) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 1990771) (lf 126456051843126)) (node (lf 127005875364007) (lf 128656686547147) (lf 3383707) (lf 127005875364007)) (node (lf 96768768688270) (lf 7852466261) (lf 3162439) (lf 96768768688270)))) (node (node (node (lf 10268844169) (lf 97318457376912) (lf 47834326425623) (lf 3440987)) (node (lf 47830836371475) (lf 101717040857256) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 88521357582479) (lf 56630151028807) (lf 7852679221) (lf 88521357582479)) (node (lf 32438747504683) (lf 52232104534087) (lf 3227941) (lf 32438747504683))) (node (node (lf 43432789811215) (lf 102266796671155) (lf 5973401673) (lf 3408231)) (node (lf 84628054252200188107210760) (lf 94905178124558541550665754) (lf 67627280851043) (lf 86871887822876)) (node (lf 88521357631641) (lf 1646665) (lf 8255266907) (lf 88521357631641)) (node (lf 1417261) (lf 5436465229) (lf 3277107) (lf 1417261))) (node (node (lf 13892968591) (lf 16443187381) (lf 120960977617098) (lf 3482023)) (node (lf 50031738740763) (lf 4094009373) (lf 129207784521898) (lf 100067235512366)) (node (lf 56628003282983) (lf 58829979639883) (lf 3195139) (lf 56628003282983)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 3375425) (lf 8707709976289488486540))) (node (node (lf 5570207763) (lf 101167352037526) (lf 6376087583) (lf 3539321)) (node (lf 121506572230797) (lf 4094107681) (lf 64329148424243) (lf 1523770)) (node (lf 3825541159) (lf 7315497035) (lf 3490065) (lf 3825541159)) (node (lf 3288719405) (lf 14832804051) (lf 3162443) (lf 3288719405))))) (node (node (node (node (lf 1237129) (lf 401455) (lf 14564368533) (lf 3457359)) (node (lf 5570256915) (lf 3825655849) (lf 63229100089443) (lf 3383707)) (node (lf 8117414157133615890572) (lf 1441185969646010400) (lf 13651140116928103333938) (lf 126457662455886)) (node (lf 11879653543) (lf 14027432139) (lf 3391773) (lf 11879653543))) (node (node (lf 2885804043) (lf 32439284424723) (lf 12617996332616565440534) (lf 3244381)) (node (lf 100615985504407) (lf 33539064487979) (lf 127558852591782) (lf 85772107743256)) (node (lf 87971601760398) (lf 1468229559387750471) (lf 7852597305) (lf 87971601760398)) (node (lf 58827831861259) (lf 12322848423588720623630) (lf 3211559) (lf 58827831861259))) (node (node (lf 43433863667727) (lf 7852171315) (lf 119311240331416) (lf 3359083)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 13355992207901063921738) (lf 128653330300956)) (node (lf 88521290514576) (lf 14564270279) (lf 2007229) (lf 88521290514576)) (node (lf 7315267629) (lf 12396576851988690042896) (lf 3424567) (lf 7315267629))) (node (node (lf 82209907429036952849055752) (lf 11437260579666835947558) (lf 1567303803253391388) (lf 3539315)) (node (lf 120409073901723) (lf 12685058205) (lf 15906726093) (lf 126455514972206)) (node (lf 100617059377319) (lf 12175328513094859710474) (lf 3326211) (lf 100617059377319)) (node (lf 11142112670088899674126) (lf 119861130461395) (lf 3547567) (lf 11142112670088899674126)))) (node (node (node (lf 1368207) (lf 3288670225) (lf 9003002018649834406036) (lf 3359063)) (node (lf 117108525703317) (lf 3825655833) (lf 133606435250403) (lf 3506559)) (node (lf 18144022421519) (lf 178126521466952) (lf 133605898215603) (lf 1785946)) (node (lf 11879653513) (lf 14832771277) (lf 3473695) (lf 11879653513))) (node (node (lf 5033517067) (lf 11289668611578937106450) (lf 118211661586583) (lf 3514795)) (node (lf 118209782161559) (lf 67624059232299) (lf 860233) (lf 102264782405656)) (node (lf 18144022437905) (lf 127008023060679) (lf 206715971502136) (lf 18144022437905)) (node (lf 102816082665643) (lf 114912858300559) (lf 3359023) (lf 102816082665643))) (node (node (lf 11745239183) (lf 7852236853) (lf 104576584825608357357961242) (lf 3178861)) (node (lf 32437673631771) (lf 103366643761306) (lf 130307900334283) (lf 113260301500446)) (node (lf 160532187676712) (lf 15638143177) (lf 134156258083004) (lf 160532187676712)) (node (lf 11611234445) (lf 114912656949392) (lf 3359035) (lf 11611234445))) (node (node (lf 6493974569610265067656) (lf 101717107957911) (lf 121510733389981) (lf 3309941)) (node (lf 119859250970779) (lf 516143) (lf 202317388120112) (lf 117659958689846)) (node (lf 127005875314855) (lf 129207314784459) (lf 3482023) (lf 127005875314855)) (node (lf 97318524510351) (lf 1744981) (lf 3260741) (lf 97318524510351)))) (node (node (node (lf 1630375) (lf 97318524493969) (lf 52232775720983) (lf 3490135)) (node (lf 47830836387863) (lf 3825541145) (lf 1892455) (lf 100065222246416)) (node (lf 86441664369572614550765582) (lf 14228750536) (lf 133605831098546) (lf 1917034)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 3244321) (lf 15637749897))) (node (node (lf 1171471) (lf 133602945179827) (lf 118211594469526) (lf 3309923)) (node (lf 14429905047) (lf 67623924883483) (lf 15638249640) (lf 1245208)) (node (lf 2214830097) (lf 14430101703) (lf 8255332459) (lf 2214830097)) (node (lf 102266259734699) (lf 114363102445710) (lf 3506479) (lf 102266259734699))) (node (node (lf 113811198713999) (lf 16443154611) (lf 121510733439131) (lf 3375473)) (node (lf 50029859659795) (lf 4094124077) (lf 129758144512202) (lf 126454441230366)) (node (lf 12081004712) (lf 1663051) (lf 210014908956734) (lf 12081004712)) (node (lf 15906250925) (lf 63228026200147) (lf 3522875) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 101167352135846) (lf 995415378645057692) (lf 3424633)) (node (lf 121506840682651) (lf 4228309023) (lf 67627817787491) (lf 128655075131446)) (node (lf 15503581351) (lf 128657491853515) (lf 3211529) (lf 15503581351)) (node (lf 96768768655502) (lf 7852499029) (lf 3211591) (lf 96768768655502)))) (node (node (node (lf 11342651529) (lf 97318323159184) (lf 52232641372183) (lf 3473755)) (node (lf 47832446984211) (lf 101717040857240) (lf 1612345848116068390) (lf 1179664)) (node (lf 87421577519247) (lf 56630687899719) (lf 1675403390463148084) (lf 87421577519247)) (node (lf 58827026571307) (lf 43435743043599) (lf 3260709) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 133053122248883) (lf 5973401625) (lf 3424615)) (node (lf 119309428007061) (lf 94905178124558541550600218) (lf 67627280851019) (lf 100066027552796)) (node (lf 88521357631633) (lf 5973286983) (lf 8255266875) (lf 88521357631633)) (node (lf 3288703019) (lf 5436465225) (lf 3309875) (lf 3288703019))) (node (node (lf 113811198828687) (lf 1499191) (lf 120960977617050) (lf 3539313)) (node (lf 85232590831888008332066826) (lf 11658617006051033448476) (lf 1941613) (lf 102266258800686)) (node (lf 56628540153895) (lf 50033081278475) (lf 3227907) (lf 56628540153895)) (node (lf 1433647) (lf 120410953392339) (lf 3440961) (lf 1433647))) (node (node (lf 1812127763) (lf 100617260679318) (lf 6376054863) (lf 3187075)) (node (lf 8117288054694580748428) (lf 4094042145) (lf 67627683438643) (lf 128655343566906)) (node (lf 3825606697) (lf 5167996941) (lf 3277077) (lf 3825606697)) (node (lf 3288719405) (lf 16443416787) (lf 3244363) (lf 3288719405))))) (node (node (node (node (lf 1368201) (lf 3288719377) (lf 16443482325) (lf 3490127)) (node (lf 5570453523) (lf 3825655833) (lf 194620672491619) (lf 3408255)) (node (lf 1302559) (lf 1441185969645944864) (lf 134706483716307) (lf 128656685744206)) (node (lf 12416524455) (lf 14832738507) (lf 3359007) (lf 12416524455))) (node (node (lf 5033287691) (lf 63225878470707) (lf 119311441748167) (lf 3277149)) (node (lf 118208171548823) (lf 33539064487963) (lf 127008761233574) (lf 86871619387416)) (node (lf 87421510402190) (lf 118211393167559) (lf 7852466233) (lf 87421510402190)) (node (lf 10994520702001000833034) (lf 12322848423588720590862) (lf 3309863) (lf 10994520702001000833034))) (node (node (lf 9961593097067841052682) (lf 4094107701) (lf 1794139) (lf 3391851)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 13355992207901063921706) (lf 95668115193886)) (node (lf 88521156264080) (lf 15638012103) (lf 1941725) (lf 88521156264080)) (node (lf 7315365933) (lf 114912858316945) (lf 3473719) (lf 7315365933))) (node (node (lf 114910844559503) (lf 11437260579666835947542) (lf 14832853205) (lf 3178869)) (node (lf 102265185861787) (lf 12684992669) (lf 15906726061) (lf 128654538260526)) (node (lf 11745435815) (lf 12175328519691929477130) (lf 3350935) (lf 11745435815)) (node (lf 11142112670088899641358) (lf 133055269994707) (lf 3178821) (lf 11142112670088899641358)))) (node (node (node (lf 1630351) (lf 401449) (lf 1761367) (lf 3408215)) (node (lf 116560313417877) (lf 466997) (lf 15705358563) (lf 3539327)) (node (lf 17044242358287) (lf 1679561) (lf 134156727894226) (lf 126458467762266)) (node (lf 15637815465) (lf 15906513101) (lf 3490079) (lf 15637815465))) (node (node (lf 95118293082253) (lf 11289920813158069854226) (lf 118761685926086) (lf 3162467)) (node (lf 12282224791) (lf 67624059232283) (lf 860201) (lf 113259898847256)) (node (lf 2214846489) (lf 14430052551) (lf 206715971371064) (lf 2214846489)) (node (lf 129204361732267) (lf 114363102478534) (lf 3408175) (lf 129204361732267))) (node (node (lf 13892722831) (lf 12416622771) (lf 104576584825608357357895706) (lf 3244397)) (node (lf 50029859676187) (lf 102816283967642) (lf 130307900334251) (lf 117658348077086)) (node (lf 1417385) (lf 14564270217) (lf 1007711) (lf 1417385)) (node (lf 15906218155) (lf 1728595) (lf 3391803) (lf 15906218155))) (node (node (lf 7674566190327676371080) (lf 101717107859607) (lf 14832853149) (lf 3342709)) (node (lf 1286173) (lf 516127) (lf 202317387923504) (lf 119858981978166)) (node (lf 15503532199) (lf 129207314800843) (lf 3514795) (lf 15503532199)) (node (lf 792729753094504590) (lf 6241820755) (lf 3293509) (lf 792729753094504590)))) (node (node (node (lf 891803995751956616) (lf 97318457409704) (lf 48934106488855) (lf 3539287)) (node (lf 47832447000599) (lf 101717107974297) (lf 57731273252903) (lf 102264245534736)) (node (lf 86441664369572064459407374) (lf 1630279) (lf 2007157) (lf 1982578)) (node (lf 8560118009301034123400) (lf 1695823) (lf 3178789) (lf 8560118009301034123400))) (node (node (lf 17043571204107) (lf 133603213615283) (lf 1777753) (lf 3342691)) (node (lf 963870386419859607) (lf 94902964506261946789871642) (lf 15638003880) (lf 126454038577176)) (node (lf 2214797329) (lf 15503843527) (lf 8255332443) (lf 2214797329)) (node (lf 128654538801323) (lf 113813011087502) (lf 3522863) (lf 128654538801323))) (node (node (lf 11745353871) (lf 12685090997) (lf 121510733373595) (lf 3441009)) (node (lf 32437673615371) (lf 4094124061) (lf 129758144512170) (lf 128653464518686)) (node (lf 1368103) (lf 50033081294923) (lf 3162371) (lf 1368103)) (node (lf 12684992653) (lf 63228026216531) (lf 3277117) (lf 12684992653))) (node (node (lf 7674638256168252833928) (lf 101167352135830) (lf 6376087639) (lf 3449251)) (node (lf 103914386186389) (lf 4228243487) (lf 67627817787443) (lf 113262180548666)) (node (lf 15503646887) (lf 5436448843) (lf 3211535) (lf 15503646887)) (node (lf 96218677297294) (lf 7852433429) (lf 3293511) (lf 96218677297294)))) (node (node (node (lf 13490135177) (lf 1466419) (lf 12617996333166656897094) (lf 3490139)) (node (lf 47832447049751) (lf 101717040758936) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 720663361889681550) (lf 56630687948871) (lf 16443662549) (lf 720663361889681550)) (node (lf 32438747488267) (lf 52232104534031) (lf 3309861) (lf 32438747488267))) (node (node (lf 25840603750411) (lf 133053390684339) (lf 119311441764505) (lf 3457383)) (node (lf 119309428072601) (lf 94905178124557991190806554) (lf 67627280850987) (lf 119857237147676)) (node (lf 88521357598865) (lf 7047028807) (lf 8255135803) (lf 88521357598865)) (node (lf 4094009387) (lf 5436465169) (lf 3326259) (lf 4094009387))) (node (node (lf 1187857) (lf 31339772796951) (lf 120960977551514) (lf 3359091)) (node (lf 102815008792731) (lf 12685107381) (lf 7315742797) (lf 117659421818926)) (node (lf 56628540203047) (lf 58829174300683) (lf 3260675) (lf 56628540203047)) (node (lf 26941189316623) (lf 133605092925651) (lf 3473729) (lf 26941189316623))) (node (node (lf 3422740499) (lf 1515577) (lf 6376054815) (lf 3219847)) (node (lf 8117414157133615939732) (lf 3825606689) (lf 13651140117479000129618) (lf 117661569302606)) (node (lf 7046832169) (lf 6241787981) (lf 3211543) (lf 7046832169)) (node (lf 3288719401) (lf 14295916693) (lf 3342667) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b8a38dc3e3085d 0xc5238ec69d040e 0xed41b5871f8692 0xd0c1d94721876e) (w 0x2ac2194723876e 0xdac18a83270e4b 0x1ca638e84f08e4f 0x176c31cc6850c71)) (q (w 0x1cb634285868e57 0x19dc2d8472f8bb6 0x1cce0f187318c7a 0x176a39ac4ab0e25) (w 0x1cbc18347378d0a 0x1cee1e383b28e73 0x18fc296856d0cf1 0x1c4c37884990512))) (q (q (w 0x178e2b885e28cf3 0x163c184856f0bc1 0x1cf606582ca8bc3 0x177439fc6770ce9) (w 0x195a3a1c52d0e83 0x1d1627886750cee 0x1cd414482110a5a 0xee41e486f10d3a)) (q (w 0x2d400584a7076a 0x13541b583150022 0xcd421784330a0e 0x147c2a08517086e) (w 0x1a7410883088e8f 0xed436983c9025e 0x1bea3a4c00b0162 0x1d2418a474b81b6)))) (q (q (q (w 0xd24222474d86d6 0x13541d78507085e 0x1d223a7c51f0a82 0x1d261b583150526) (w 0x1cd43a8c48d0941 0x2c21947538952 0x1bea3abc3b50eab 0xbb417486e30366)) (q (w 0x1b8c38e81e48eb3 0x1c8401a805b009e 0x6643ac87490866 0x15cc2d6854109ae) (w 0x19d42b585dd0ce6 0xa4c28b87530a66 0x1d3c28f87470d6a 0x1d2617486fa8e43))) (q (q (w 0x134c21a874d0592 0x177439085070a12 0x1d3c29986750ad6 0x151428b86b50526) (w 0x14ce3a987470a3e 0xc52390c0ab0869 0xdac39387478882 0x1504390850709aa)) (q (w 0x1a142d647218a3e 0xbb417586da8e4f 0x1d3e39686728e9b 0x14ca3acc4ab0a55) (w 0x1a0c2aa45338e42 0x1a1433947218ae6 0x1d7631c86728eb7 0x1d7e25587590932))))) (q (q (q (q (w 0x19ca2e6c6850b99 0x1d8e29787618e42 0x127c3b2c56d0c7d 0x14ce19a85328ecf) (w 0xd2c3b4c00d0769 0x1dae19484a70942 0x16b23b0c7610eb1 0x147c1f2476d8e6e)) (q (w 0x1d6e3ad85c08edf 0x116a3b8c00b076d 0x14cc385477386de 0x1dd60c484b68a67) (w 0xed23bbc3e308b5 0xe1438f47798016 0x19523bec3b50ef7 0x13c4341877f8d0a))) (q (q (w 0x1c523c0c4ab0aaa 0xf2418a45338a66 0xc523c2c3c70f07 0x4c09247878656) (w 0x9f439a86788f13 0xdac26a84830a12 0xcac00a8013062a 0x147c28b8317066e)) (q (w 0x15c42c846798a82 0xed41b587828f17 0x193a3c1c04f076e 0x138c2cd878d8ce2) (w 0x1e342f5478f829a 0x15ea3c6c30d09c6 0x6cc0fb457b8c5a 0x78a3c9c1710f23)))) (q (q (q (w 0x1d143ac479582be 0x1e5e0b8827a8e8b 0x1e6622d850709a9 0x1e6e2a1854106de) (w 0x1bea3c9c05b0f25 0x32c06d8199059a 0xbbc098811303ca 0x16402d86d30dc6)) (q (w 0x13c41dc83b5006a 0x15ac2c385ad0cae 0x84433986750ae6 0x19d639386548b0f) (w 0xee40cc84f103c6 0x1b8c1da84d705da 0x55c0b8800d0a12 0x1bc4054827b04ee))) (q (q (w 0x10f413f82890d6a 0x11dc2c387590a5a 0x1d4c389870d0422 0x15043cd85450a2e) (w 0x8e416445878cf2 0x1e0c2c3869c8ea7 0x147c38a85330cf2 0x6243b584b68a67)) (q (w 0x14cc24684a1094e 0xc22299c7150cf2 0x1a342aa4587840a 0x15542b8868e8cf3) (w 0x196c2c645918b22 0xc5c1db476b8b66 0x14ec29e86f88f07 0xba417586e88df3)))))) (q (q (q (q (q (w 0x1c2c23b870c8f37 0x1e7e06d81128f3b 0x9d23bec77d076d 0x1e860b684a50326) (w 0x1b4a394c4ab0e51 0x7923d1c70d08f6 0x4c434e47a58342 0xbb417486dc8f4f)) (q (w 0x14a629484f08dbb 0x16e23d4c1750949 0x8bc2cb85b98cfa 0x2cc093422f829a) (w 0x1eb614482648f57 0x80610084af09d9 0x1ebe1a183490865 0x1cf23d8c76b0225))) (q (q (w 0x1634182811305a2 0x16cc2b9856d0bb6 0x93c11d45738b5a 0x1ece2e685da8b5b) (w 0x17aa3dac3f90ef5 0x5cc25147b78ce2 0xc1c39781148f73 0xb8c16547bb85de)) (q (w 0x1efe02e81228f7b 0xc1a3e0c2990181 0x196c30247c385d2 0x181e31686068c0b) (w 0x15ac2e245b58b6a 0x173e34085ce8b8b 0x15523e2c2e30df5 0xda422f46898d12)))) (q (q (q (w 0x10fc3a347c788d6 0x1f262b685b28e8f 0x1c2a3e5c5df03ce 0x1a142e047cd88fa) (w 0x1f3e3a0852e8b83 0x9a43e8c5c10bb5 0x1f562b785c88fa7 0x18423ebc58f04d2)) (q (w 0x1f662c586118cee 0x19cc306c6850c19 0x1f762e2858a8fb7 0x1f562c787d504d5) (w 0x1a2a3efc5b103cd 0x79c2aa85b30cb6 0x16de2b885b68b67 0xc523f0c17304f9))) (q (q (w 0x15bc2c747e388d6 0x163e14486f08adf 0x16ea3f2c05d03e5 0x15862ce82310ac2) (w 0x16823f3c5e70619 0x1b222b3c14d0ace 0x11fc36945a185d6 0x1fae07281268fd3)) (q (w 0x13623f6c1b303e1 0xbac37847ef8366 0x1fce02e81268fe3 0x135a2e1c5cf0b85) (w 0x1a1430045cf891a 0x1fde34086188feb 0x1fe62b5863d0939 0xc0637887d30601))))) (q (q (q (q (w 0x1be437e853f0e21 0x1c460b984a48df3 0x1a0a3fdc17303ed 0x1a0e2aa83070e6e) (w 0x1b1e17782ed0d8d 0x45239bc4ab0939 0x23a3fec2ef0bc2 0x1c2a07cc40901f2)) (q (w 0x121436b44098fd2 0x1ffe24287148fd3 0x94c04748018e2e 0x79c3b581149007) (w 0x18b4346480585ee 0x201e2c881148d1b 0xf32404c56d0cb1 0x1912405c3110626))) (q (q (w 0xcdc1da480d8d0a 0xa7c0a8829c901f 0xa7e33b8662853b 0x197a322c77f0c89) (w 0xcd41da465f8d0a 0x1a1609d81208cc7 0xe1c1b94811814e 0xeda409c45d08c2)) (q (w 0x64c1a94815866a 0x20663398530902f 0x206e12782570595 0xaea40ec0e50245) (w 0x2086182881f8f66 0x208e38184790e19 0x165c412c67d0aad 0x68c413c14d0002)))) (q (q (q (w 0x1a043304829833a 0x20b632f86729057 0x18ea417c1a103d1 0x141424f86610d02) (w 0x153c20c841d0cc3 0x7943b683068833 0x20c610f8272883b 0x155e2ac85570001)) (q (w 0x9aa2acc0130769 0x1d6c29848338b86 0x7240dc483584d2 0x20e634085ae906f) (w 0x176c41dc2d10609 0x1ecc182483d8596 0x21063d982bc907f 0x154c2a78227057d))) (q (q (w 0x15c62b885d49087 0x127a2eac28d0a5d 0x164092484582be 0x21262b685c6908f) (w 0x212e0cc84dd09ad 0x1c0a426c36f076d 0x213e3e6879d06de 0x14c2428c2890611)) (q (w 0x1dfc30048538956 0x177a3bfc4f10c03 0x1204369456d8ada 0x1e8c1b788558e06) (w 0x21660cc81f690af 0x154c2a782d71041 0x216e0d981f29043 0xc242b6c56d0cb1))))))) (q (q (q (q (q (q (w 0x170e2e182648cb3 0x116c3f1c4670fc5 0x217e3e6870290bb 0xc14430c7d104cd) (w 0x192632d864890c7 0x196e0e581d103e5 0x18fa432c18503e5 0x127c132863f9092)) (q (w 0x89c15d48498aa6 0x21a6340864690cf 0xae2435c3fd07cd 0x19d40f2486d8ae2) (w 0x79441c86468ceb 0x20e62a9854f0996 0x208a437c0e5059d 0x19f42fd487180b2))) (q (q (w 0x21ce1b784608bf7 0xb2a43ac4a90a61 0x44093483b9076 0xe6c24f487780b2) (w 0x15ac323863d0996 0x7a42d785b10ad2 0x154c2a784850342 0x15a633b863c8737)) (q (w 0x10d22b5c333076d 0x18f600885af802a 0xeca323c4010629 0x54c10e467780ba) (w 0x1ed63da843290f3 0x9f243dc3350869 0x53c150487d843e 0x86c0a7821890ff)))) (q (q (q (w 0x127431f82688433 0x18fe32484c88437 0xeda33ac67509dd 0x20942f3488180ba) (w 0x209a2f3c30d0002 0x1442412c221044a 0x8e413e48838906 0x221e11c82ce910b)) (q (w 0x117a444c3e30861 0x1c92445c46b06da 0x207c3e147258e8e 0x1544431481f85ae) (w 0x223e1b783ae911b 0x224613387d10611 0x1b6e36d80390d29 0x10822b0c5610299))) (q (q (w 0x224e2a781110fb2 0x2256230838708b9 0x225e23f80950221 0x162244cc2390a29) (w 0x1fdc34345898d02 0x22762aa844b1137 0x227e1ab835d0bcd 0x22861a583430949)) (q (w 0x452451c37308b5 0x148a452c2670fba 0xc12453c2550a16 0x39416547cf8f9e) (w 0x132c15885049153 0x36c17881108563 0x16262c486189157 0xf1418687b70c15))))) (q (q (q (q (w 0xf641e885e6878b 0xd6c067844e8c17 0xf741b840cf8a76 0xccc21a4619862a) (w 0x219643281f68f6f 0xd942b285d90bfd 0xa4c29843658002 0x22be27284d4915b)) (q (w 0x1442458c13f0249 0x87c28948b38472 0x1f7413348b58a2e 0x155434686148fbb) (w 0x14fc2c888aa8d1b 0x1a1e34385548b23 0x22de0b5829904f5 0x14c22f8c5f10619))) (q (q (w 0x22e625584990eba 0x185245dc1290241 0x15c434746158c5a 0xafe2aa82bf117b) (w 0x1a3c2e5c5e50b95 0xa3445fc55504ce 0x4c21848c1812e 0x3c1d748c3885e)) (q (w 0xcd43b848c58766 0x172c13548c790f6 0x232e21b88c29193 0x233613a801104ed) (w 0x1262467c09f0221 0x62c13d48d18956 0x2356009827c91a7 0xc3246bc16d0945)))) (q (q (q (w 0x5425145eb8bd6 0xcdc25348d98942 0x12843ba84a691b7 0x237624184988eeb) (w 0xc3246fc0db089d 0x7143c645ef8bde 0x1e360258124838b 0x18b430f48e18162)) (q (w 0x18b645e85548c3f 0x103245ec09f04cd 0xdc426a440d811a 0x18b631682ba91c7) (w 0x226e2aa889b0899 0x107a472c333085d 0xec08948e78fb6 0x23ae143830891d3))) (q (q (w 0x22aa438c8710f45 0x2a445b48ab88f6 0x23b617587ac916f 0x2292467c2f5119d) (w 0x1fc418048a585ea 0x15ce17785728603 0x22b1c5630001 0x156c00045658aca)) (q (w 0x15762ae80008ab7 0x532000c55f0001 0x16640a6455f8b2e 0x16662cd814c8b2f) (w 0x5322cdc59d0299 0x17a4186414d8b3e 0xc362f6830c8b3b 0x15522cfc68f0aa9)))))) (q (q (q (q (q (w 0x1a042c245558d16 0x16062f285808b0b 0x17ca2f2c67d0c5d 0x19f42d145e98cfa) (w 0x156e33f855a8b47 0x16722cbc67f0b2d 0x19c4318459d8cfe 0x17ce33886688bdb)) (q (w 0x16622aec6710ab9 0x19c42f545998ce2 0x18be32986328bd7 0x166a000c6530001) (w 0x194c186459b8ca6 0x17de31585f6861b 0x17ba2b1c62b0ac5 0x17642df45ef8c56))) (q (q (w 0x15962ec85648b7f 0x13a22ecc3fd114d 0x11fc467462b871e 0x10ec21c85ee8c63) (w 0x194e47387588c67 0x6da334c2d70609 0xb3c16586718396 0x19fe39085da8cfb)) (q (w 0x16f2340c56d09dd 0x1f6c21045bd8ac6 0xff428a468b8a5e 0x37c165468f8a22) (w 0x229e04d85648fb7 0x1a1a18cc3190bcd 0x64c25b48cf8fee 0x23be2b2863691cf)))) (q (q (q (w 0xc22340c681060d 0x1d04298467f8cfe 0xa4411747418612 0x220e10f8882845f) (w 0xe9425ec4bd09dd 0x176c3fa803b077e 0x10d23fac5df1012 0x15bc08848f18672)) (q (w 0x25c34548f38cf2 0x13ac30083a28d17 0x1a2e146868a8c03 0x49247ac6330c69) (w 0xf3c21848f7815e 0xc242b684f091f3 0x23f618b843491f7 0x227247fc00f0869))) (q (q (w 0x11cc18a489d86b6 0x14dc33c490188e2 0x241605384329207 0x1352483c1f90611) (w 0x92c28e4909891a 0xf7c287490b8a62 0x242c295490d8a3e 0x243e05684329217)) (q (w 0x8d4488c5210a21 0xdfc1bc83a29227 0x245e1c48372922b 0xe9c1d1802706cd) (w 0x24661c5806e86cf 0x71248dc3390865 0x12ac27584f10706 0xe0c1bc84c4838b))))) (q (q (q (q (w 0x24761f188c28707 0x48248fc32d085d 0x954291492181ca 0x249619884a69247) (w 0x128c13d833111cd 0x152c1654927894e 0x38c165454b8a26 0x24241c388e29253)) (q (w 0x94411e48e3891a 0x24ae16782cd1213 0x1442496c21f04cd 0xc22497c521046e) (w 0xc7c20f49318bb6 0x24d61aa845e9267 0x1c821b9c37308bd 0x8e413a49378a72))) (q (q (w 0x23e04780c89273 0x19ba49dc2e102a9 0x11a418a493d8ace 0x16a40d4446988da) (w 0x2c421941a98b32 0xd9c2fd87e68b53 0x9ec127823e86cf 0x2bc0bb85fb84fa)) (q (w 0xf6c04d8424927f 0x250e05a891a9283 0x1c7e200838d0e3d 0x22ba4a2c3e708b5) (w 0x16940b048af86da 0x252611e82c8928f 0x252e344829f09fd 0x24ca4a6c021018d)))) (q (q (q (w 0x1a3629b868d07ae 0xb2a499c38d0629 0x394166494f8472 0x254e017806c92a3) (w 0x48a4aac2391199 0x12824abc053027a 0xda44a249598666 0x25760e781b492b7)) (q (w 0x256a3abc3350ead 0xcdc1db495b8626 0x4c00480c492bf 0x25862ec854c8013) (w 0x1dd24b1c36f1189 0x17d41904965869a 0xc4423a43218b3a 0x82c10785668b3b))) (q (q (w 0x259e04f81148beb 0x49a4b4c3550765 0x13c407496b80b2 0x25be19583b492db) (w 0x110a39dc36b0e75 0x22aa4b8c30f0626 0x94411d4973813e 0x25de1aa83b692eb)) (q (w 0x8b24bcc5170a25 0x87c282422d8b76 0x25f62f7866c92f7 0x236a0d2c1a50995) (w 0xcdc252497f82ee 0xfa24c1c1771303 0x13c331498587f2 0x25964b284a08cc7)))))))) (q (q (q (q (q (q (q (w 0xc524c3c0110865 0xf5c2104989871e 0x24163a389049317 0xaf24c6c3d7083d) (w 0x294092498f8ae2 0x1d1625587449323 0x264e1a6818f096d 0x1dd24cac0d10899)) (q (w 0x163c2964775891a 0x7d40ba848e932f 0x2c409349998366 0x26761b7895e9337) (w 0x51a4cfc3350865 0x28c072812300d6 0x268e29d86f49343 0x7d24d2c1b3059d))) (q (q (w 0x123426d49a78022 0xedc1e383749353 0x26ae0cc81f2878f 0xcd421983f90ef9) (w 0x1db40f249ad90f6 0x34c06b8564935f 0x237e29f88de9363 0x7ee0fd81ff0299)) (q (w 0x7fe1668251059d 0x143a4d9c0e30599 0x7d24dac40307f2 0x6cc16649b7809a) (w 0x26ee24689b49373 0xd924bbc03512ed 0xa4c29749bd804e 0x7d441b81f6937f)))) (q (q (q (w 0x270602e83b4906f 0xdd24e1c60d1031 0xe241b849c5870a 0x271e26d838989ae) (w 0x242a395c72b0935 0x12ac3a049c992fa 0x1d7424e4741840a 0x5a40f8475d8a62)) (q (w 0x914336851c82d3 0xe8c1bd84ea9397 0x195432086070776 0xcd442a49cd8c72) (w 0x1ebc4c449cf8812 0x1bc24c4c88f09aa 0xb44183487d90fa 0x14140af887c93a3))) (q (q (w 0x19542db865f03ce 0x197e2a785530cba 0x21f619a804f0761 0x10224e9c7e308b9) (w 0x231c20449d5816a 0x1c7c21748c790aa 0x17f24ebc773111e 0x191427845fd8b32)) (q (w 0x2c3be46458996 0x12a40ab883493b3 0x21d2250c4a1094e 0x18f42e084a50ce6) (w 0x124c289821f04ce 0x100c35a828d0942 0x2444eb8553087e 0x23944ea86f1086e))))) (q (q (q (q (w 0x10243db87a30666 0xccc47289d910aa 0x21d642a84090f6e 0x6b416284e90a99) (w 0x1bec22e800b03ee 0x99c0af82270dc6 0x21d4389855304d2 0x1bc4146809113ae)) (q (w 0x1d1c35a843513aa 0x1e8c42a88c706d2 0x102421784030802 0x1704339885293b7) (w 0x55c4ed4853886e 0x2442a9885304d2 0x10d44ea86f1051a 0x231c1b487470d6a))) (q (q (w 0x21543d18717085e 0x276443a87130812 0x10242178855086a 0x214c4da89d890a7) (w 0x275c2178435091e 0x21d43d188550812 0x214e2048855066a 0x274243ac40108b9)) (q (w 0x154c0fa82cb03f2 0x1d6441684fe918f 0x197c394482d8a9e 0x10241f18717079e) (w 0x1c7437188530f46 0x125424889891002 0xee401a842907c6 0x13c22c83af001a)))) (q (q (q (w 0x1e8c1ee877d00b6 0x21544298409084e 0x6642db81e48e53 0x124c27884d90cba) (w 0x1c4c25284a70952 0xe3c371871d0e52 0xc5402d800d009e 0xebc01a83b90692)) (q (w 0x21542a984590efa 0x109c3d183dd07c6 0x117a394c8530812 0x25924c4c7a310ae) (w 0x27464298409084e 0xf7442a805b0ef9 0x214c20484270f46 0x1cd432f84f093af))) (q (q (w 0x1b8c2148717079e 0x124c4e887131002 0x10243d1885307c6 0x275c38e87291312) (w 0x159c14a87408cbf 0x20b428c851b0be2 0x1d1c0ce86b5025a 0xebc1aa83691072)) (q (w 0x197c1dc83c10786 0x34027869d0e3a 0x1c5c1e788550aa6 0x275c3718427086e) (w 0x274438988010e2a 0x214c1f186d30926 0x1ca44c484090f46 0xf7442a877d006a)))))) (q (q (q (q (q (w 0x214c20484270f46 0x10243b88432833b 0x215419a8855033a 0xa3413342958812) (w 0x154c28286650b96 0x1ad438b83cf0a9e 0x275437880910e4a 0x228438988010866)) (q (w 0xda418a8327130e 0xf8c0ce885507ba 0x215c20487a310a6 0x178c46343c1852a) (w 0x72c26581b70c96 0x1bec16782cb0332 0x20041e0821f044e 0x228434e8713025a))) (q (q (w 0xf8c38b854f0792 0x215c38a845906aa 0x2c39286b5130e 0xc9c21989d50de2) (w 0x214c1ee8369062a 0xa540ce84090da6 0x6743ab88550f46 0xeba0cec40910aa)) (q (w 0x6742298855139e 0x1c8a14ac7a310a6 0xc543d784530016 0x214c1ee819d071a) (w 0x215414a87a30812 0xa5643a8314833b 0x10d4218834513a5 0xe3602b819c864f)))) (q (q (q (w 0x39441b84590c79 0x217c1b680b1024e 0x208a1e0c19d1046 0x21043e143c390ba) (w 0x7dc0fc819905ae 0x4a42a7855303ea 0x154c0fc881e8813 0x1eb2325c1290a9e)) (q (w 0x66442185d10b8a 0x1bc4113864b03e6 0x102432fc15702e2 0x4941e183e30e2e) (w 0x38437d86c10162 0x217c2a980cb01ca 0xf0e0ce838d1046 0x199622f87e31045))) (q (q (w 0x1ca62a9828710c5 0xf041e186651045 0xf744e943c1871a 0x217c1e083150787) (w 0x102409246659046 0x1bec36080b10c7a 0x199406580e501c2 0x217c1e0831507ba)) (q (w 0xf060ce838d1046 0xd3c38b865f002d 0x49421a843307c6 0x1bec36080b1065e) (w 0x154c06580e501c2 0x6741c6882310be 0x26ac421434f8782 0x266a1e0c2270c96))))) (q (q (q (q (w 0xe340ce885f069e 0xed43e289a0869f 0x9a40ab81f50026 0x87c2ed82cb0b82) (w 0x154c1438729060a 0x28c35a80910252 0xd3c37d80e5024e 0x1bc2325c19d071a)) (q (w 0x394093864b015e 0x192e0ce86fb071a 0x197e4d680b10339 0xd3c1c6864b0f3a) (w 0x199605889ac8c97 0x1e8e0ce834f071a 0x7e43d6c2871121 0x21dc05781f50de2))) (q (q (w 0x244051821f0d6a 0x1e7407281270596 0x154c32582d10f46 0x1bec1a7838d033a) (w 0x2614219464b8252 0x394058879c8f47 0x1bec0ce81250246 0x192e1c6864b0f5f)) (q (w 0x118422f83fb1265 0x20da400c3430f8b 0x4c0088881109e 0xe3440fc19d0162) (w 0x20b632582a3069e 0x12141e084191065 0x8ea1e0c553044e 0x106628a850f04aa)))) (q (q (q (w 0x1c2c1e088338e2e 0x116438a848f0c7a 0x1c4c378888106de 0x55c0ba8171002a) (w 0x32c07086c10812 0x6744168127024a 0x192c151834f071a 0x10264e283b48783)) (q (w 0x1ed41da482d9102 0xcd443d88810f6b 0x1e741a7838d033a 0x1f4c18243c18782) (w 0x1f4e2a982d7050e 0x192c151881f0781 0x4921a7c38d069e 0x217c0ce838d8162))) (q (q (w 0x192e39f852c8783 0x1c5c40fc3e30a29 0x210e10f82271073 0xf8c28782550a29) (w 0x214e0df882684ab 0xf8c12a823b0a29 0x1eb62a987ac84ab 0x9ea14ac8950529)) (q (w 0x2bc093485582e6 0x218e05f814690af 0x67405888710249 0x23bc24548718f3a) (w 0x6840cf807f044e 0x78c1348265093e 0x176c39385c10c72 0x21d60af85530612))))))) (q (q (q (q (q (q (w 0x1bc23e9c1330fa5 0x22460af888184fa 0x231e16b81350f85 0xcd443d83f90865) (w 0xedc1aa864491df 0xee40ce854f00a6 0x7944bb84ca80a7 0xc242ed8727101a)) (q (w 0x12a4029869d026e 0x154c25384a50906 0xd3c37182050a9e 0xdbc02c895e8c8b) (w 0xcdc3224933833a 0x191643889330e2a 0x1f141d680a3023d 0x231a08fc871033a))) (q (q (w 0x1bec36082d71082 0x154c06580e501c2 0x1912420c19d0a9e 0x210408f86b5050e) (w 0x120c25480530d3a 0x1c5419b84a7094a 0x57c38988a11266 0x1b8c102815710e2)) (q (w 0x1640914053869e 0x16447b411f833a 0x1eba420c19d0c8b 0x1bec07287c5075a) (w 0x228449987150342 0x55c438819d00a6 0x2104378815f0e26 0x672029c34f0dc6)))) (q (q (q (w 0x57c389880f00b2 0xd3c37188410de2 0x164407405380a6 0x28c3e986b4875b) (w 0x164092819d0122 0x39407086fb0d82 0x21043788871033a 0x1b02029c11f00a6)) (q (w 0x67c2b1411f88de 0x15c418182bd03f6 0x190c11282210bc6 0x153c2a9849f1092) (w 0x170c15d47af82be 0x57c3d784831086 0xc5c19c858f0e26 0x1b8c2a78553086a))) (q (q (w 0x170e378885f069e 0xaec10f82271101 0x231c38b85db0b9a 0x1a7421a820307c6) (w 0x12c006800f05ae 0x38408e86fb0d82 0x153c2a980cb01ca 0x217c1a786e3033a)) (q (w 0x4740588120823b 0x674029885f0782 0x257426a405390e2 0x1d6c133411d89b6) (w 0x1ebe19984a68783 0x1f4e1db88010765 0x2082400c36f09b5 0x9f413d821f04fe))))) (q (q (q (q (w 0xd3c10286e29043 0x210e0ad88269083 0x140a424c2930e81 0x137426c4871844e) (w 0x140e41585029103 0x992463c5b703c5 0x81447548f7844e 0x15ac3da87b691d7)) (q (w 0x109c3be456b8666 0x1db40f147b587f2 0xd341a384328edb 0x176c2e08264868f) (w 0x1c5c1f185c29267 0x176c2e682bb044e 0x153c2a982d7060e 0x1bec06580530252))) (q (q (w 0x208c07086c101ca 0x209a2e1c25d033a 0x21042e1495d8442 0x170e0ce865f024e) (w 0x127c26588690c75 0xe6c24283a1073e 0x55c31e83e30e2e 0xd3c37188230a9e)) (q (w 0x14c09488208737 0x12441a7811c873f 0xe7c0bb863d07c6 0xe6a1d0c8230df6) (w 0x11641d087150342 0xe7c0bb863d0e26 0x1c0c36085c30de2 0x32c1a786e30df6)))) (q (q (q (w 0x67409380e101ca 0x674058865f1046 0xa2413d86f08737 0x10dc2228741017e) (w 0xc3c006800f0866 0xd3c37181290aa6 0x46c47f83dd0e26 0x208c1cd8053033a)) (q (w 0x10dc42486b4873f 0x154c0078433120a 0x1c4c1a786e30252 0xe6c029819d0236) (w 0x3c253439f873e 0xf8c24943a1801a 0x127e00783a1086a 0x10d4218832d0529))) (q (q (w 0x170e1968432852b 0x222c25283470629 0xf74006800f093e 0x464411839f052a) (w 0x14c0ce839b0236 0x4660ce839b00b2 0x117a08dc34f0dc5 0x129a14ac0e108de)) (q (w 0x66444043478026 0xe7e1dc84ee8737 0x213c3e9449f89ba 0x127c462463b90be) (w 0x1e7224fc84f09b2 0x51a31dc1190c76 0x11c06e805f01de 0x405285770b06)))))) (q (q (q (q (q (w 0xa4c18440478ab6 0x210402981290aa6 0x145c21e89be81bb 0x1cfc26484dd0a9a) (w 0x3742ed85dd101a 0xd541b787150342 0x4ec23782950d6a 0x6742a782d70d82)) (q (w 0x46c3ce885f00a6 0x37616881190e16 0x15de08c898110bd 0x66c0cf809d12b9) (w 0x154c0f1826904ca 0x160c0ab89808b07 0x14c438984a9095e 0x46c42f85530e82))) (q (q (w 0x170439381190e16 0x1f0c2ee873f0bb6 0xa2406e81291082 0xe044be458380a6) (w 0x265c27684f10a3a 0x89c11085770952 0xc04133871302ae 0x10ec209841510ea)) (q (w 0x154c14485830872 0x170408c870b0236 0x20242ee873f0bb6 0x210437887c30bbe) (w 0xc0606e80530252 0x32c0418047024d 0xae415e80350046 0x41c2a7855303ca)))) (q (q (q (w 0x4643ce84470f9a 0x1c9c0ce83010236 0x21043e185db0b9a 0x11e06e80530252) (w 0x6640d0849f0e29 0x1f0c2ef8809008e 0x46442f80530252 0x11e06e88410236)) (q (w 0x21dc06ec0af04f5 0x1bec0ce80e510be 0xaf608c879d008e 0x25aa180c3fb07cd) (w 0x674072885f04da 0x6da136c1190f3a 0x72c20e80350c76 0xb2c16782d10332))) (q (q (w 0xd3c2a982bd04da 0x210408d80530252 0x11c37d819d01ca 0x217a08dc1190f3a) (w 0x9b608c819d00b2 0x39415ec671059d 0x28c39486b48827 0xd3c1688413043e)) (q (w 0x46c37880530252 0x9b409380910c76 0x67402386fb01ca 0x1ad21a7c1190f3a) (w 0xb2c10f80a30f5a 0x9b40938091069e 0x1bec072811b0de2 0x4a40ce8841008e))))) (q (q (q (q (w 0x11e08c879d00a6 0x274a029c15f0e25 0x1a4a08cc31507c2 0x1a6208dc03d008a) (w 0x46e08d86cd0072 0x201a0cec3bf09e1 0x14c378426d808a 0x104e04f8420869f)) (q (w 0x229220ac0930ff9 0x21b42cf449f813e 0x15de2b185aa8a9f 0x15c09241a7834e) (w 0x7c22e6c0a30b07 0x168231dc1f3001a 0x6b40aa45a185de 0x19c617786d28cbf))) (q (q (w 0x1a660b880a904f9 0x492394c057024d 0xcdc00b479d817e 0x1f3624684a68f5b) (w 0xb22406c48d0945 0x61c0f8482184ae 0x4fc3c648238316 0x212602b81f69083)) (q (w 0xa6a427c2e11291 0xfec1f2485f830e 0xb2c127823c90db 0x7dc0d7883690eb) (w 0x220627384d690ef 0x196c1664905835e 0xbb4371465b835a 0x208612788209293)))) (q (q (q (w 0x15c3f8817103ed 0x25224aec9490ce2 0xa644ae8155035a 0x7d24bec7f1052e) (w 0x1b740b8898180ae 0xa640aa81c912fa 0x257433887f1052e 0x343ce898692bb)) (q (w 0x294163827d002a 0x5c4127827c8f3b 0x25f64ae86dd0542 0x62c0c389810db9) (w 0x260619784448dbb 0x1b7636e80b312f9 0x1e6a4bec35b0745 0x543d146dd8dba))) (q (q (w 0x257414e479b8c7a 0x9f416381f69313 0x26244d0c1711337 0x1b7402b80b1024e) (w 0x1ca605887288dbb 0x1ca24c4c17104f9 0x1b744a449ab81be 0x26fe24286f28dbb)) (q (w 0x271a4e2c2df0591 0x6cc26d49c78366 0x115622a886c939f 0x26da4e8c17503e9) (w 0x1340f749d382ce 0xc0a4eac21502ce 0x2c4d349d79266 0x276625584ec934f))))))))) (q (q (q (q (q (q (q (q (w 0xb8c4d949db840a 0x27762f4855e9367 0x113a4cac53f1329 0x38c22e49df86b6) (w 0x64c1a684b693c3 0x27960d084c693c7 0x1d461a683450ea1 0x1a2a2dac5b503cd)) (q (w 0xc3c25b468b887a 0x27a61b783b293cf 0x14d424287670aa9 0x27ae1a584b68ecf) (w 0x1c2c4f6c43d0d69 0x27c611f827493df 0x27ce0c7818903e9 0x27d618783750e45))) (q (q (w 0x27de091800b0241 0x3223d3c7a70da5 0x11437549f98116 0x18ae0ea862a93f7) (w 0x272a46fc47b11bd 0x11fc20944f789ee 0x262e23b898a8827 0x2622420c0a31081)) (q (w 0x11e406749cb816a 0x23a624088e8819f 0x250223dc47b0f3d 0x11fc4b3479f88fe) (w 0x250629e89e488ff 0x1a32449c5511125 0xbac475468d88f2 0x227629d889c91d7)))) (q (q (q (w 0x1d0220ec2ed0839 0x14e4158474185da 0xbc6178847a8563 0x11fa23bc4771319) (w 0x11e444e447b85ea 0x20b602e882c88ff 0x13a23fac4810fe9 0x15e402441cf839e)) (q (w 0x2c47f40498aba 0x15e60b885fa8abb 0x1f4a2fdc4850935 0xc7c24e47d386de) (w 0x23fe0b881f4913b 0x259e2518925096d 0xc7c25589c30845 0x29409045538aa6))) (q (q (w 0x27960da84d6931b 0x1c0a4fec17101b9 0x15624ffc69d077e 0x12ac38c4a0180b6) (w 0x5c405782729407 0x1c344c5870a940b 0xd6c2654a078e2e 0x282e05682769413)) (q (w 0x552325c5170c95 0x166c2eb4a0d8466 0x283e07482cc8baf 0x257a508c4ab0a59) (w 0xf8c287495f80b6 0x2856071845e9427 0x233250bc04d03ed 0x4c13d4a19941a))))) (q (q (q (q (w 0x5ac50682769437 0xd143234a1d8022 0xa82323c431086a 0xce42524a1f8466) (w 0x9ea511c48f1443 0x24ea512c00d0016 0x13742764a2785be 0x28ae0b982749453)) (q (w 0x9dc13d816d1419 0x28be05a827a945b 0x20d2518c31f0d99 0x20d6146843d012e) (w 0x552519c22704cd 0xb2a411c8211046 0x181c1d44a3585be 0x57c3754a379206))) (q (q (w 0x1cc40f34a398e0a 0x1cc6398849a9477 0x1c32399c7330935 0x1bf251ec70306b6) (w 0x1ac251fc5390a6a 0x86a358c09f0126 0xba447b421b82be 0x1aac04a86ec91ef)) (q (w 0x24c35b46b18d62 0x4b434e46ed82be 0x2906463859e825b 0x1c6a193c3e3064d) (w 0xea21a1c3430692 0x9a2521c31f008a 0x944294a45813e 0x10d2523c1e703c6)))) (q (q (q (w 0x1d1c4da89819302 0xb1c12a891d016a 0x17844744a49903e 0x1c0c34e87a704fe) (w 0x7dc02d804d144a 0x23a636982ef02e2 0x15743858289093d 0x292e0958047006a)) (q (w 0x1c2c318809f0fa9 0x292c0fb81570c7a 0x106407186c10256 0xbbc06588e90de2) (w 0x18ec0fc821f0da6 0x150c22d47d58a2a 0xba431648e98a1e 0xeec47a848a8c5b))) (q (q (w 0x1cfc1d188d10eb2 0x174418f86050eca 0x292415b870b0ba6 0x135c38183550332) (w 0x1c5429988e9115e 0x18b429f853d0e1a 0x145410f84f3008e 0x150406582e90a2e)) (q (w 0x2a413d48e98a1e 0x27bc13f858f02ae 0x15a43ac852d093a 0x23d624a87350e7e) (w 0x6ec525c8b702a9 0x163c1478291029a 0x234431c86730a5a 0x27bc31986350916)))))) (q (q (q (q (q (w 0xeec29084950e6a 0x145c47a86030746 0xd54381870b063e 0x1c5c29e8533008e) (w 0x138c2764a4d8a72 0x193c16982d50bea 0x117431b85ed11d2 0x1d7c1e784830916)) (q (w 0xe8c1dd8a4d0ca6 0xd5447a86030cae 0x1cd429f870d008e 0xc7c2a18517092a) (w 0x14f429987030e16 0x1b8a2f6c5390e2e 0x2d40fb86f102be 0x10d424d81570aba))) (q (q (w 0x1d7c33983170c72 0x145c24a87350a56 0x134c24185ed07c6 0x1c542a085430f32) (w 0x1c5c29f870d0a7a 0x292426b452b8a72 0x117446184370a56 0x1e641b685ed07c6)) (q (w 0x14e438b85410a86 0x14f438a853f0e1a 0x2d447e88b88a57 0x94435a823b0526) (w 0x13341b6854d0e8e 0x39a22bc48308ae 0x11ac23786470162 0x115e461845708b6)))) (q (q (q (w 0x1bc42c783c10a61 0x115c1938091016a 0x14f438a82a30aa2 0x87c50984950e6a) (w 0x14fc38683e30a26 0x232c29585390e2e 0x1c3429c871707c6 0x9ac37843c18a7e)) (q (w 0x7dc04d815702e2 0x290c02086e30aca 0x27fc01a88410da6 0x181c2f883a30752) (w 0x190c32089cd0b96 0x134c381831f11a2 0x1544023835506de 0x14f438a853f0e1a))) (q (q (w 0x143c24184950e6a 0x14e438b8513043e 0x10ec21c89ef0a56 0x20fa22bc3c10e16) (w 0x31415b812904fe 0x66416b80a30186 0x136436080e71006 0x119c23780cb003e)) (q (w 0x116c230885d0a8e 0x1c34151855108ae 0x87c29e87150a7e 0x14ac29c87170a26) (w 0x115e1e089ef086e 0x55c13f80dd0b1d 0x1d9439f849b0a62 0xb5c15b85d30ba2))))) (q (q (q (q (w 0x136436080e70332 0x11842a3846f0196 0x1cd4151855108b6 0x144c10f850f0906) (w 0x115c29585390e2e 0x14fc386853d0e2a 0xfc44e440e7892a 0x19cc1d1841f077a)) (q (w 0x18e44e686070c2a 0xc7c468875f0c82 0x39c1aa836f0e06 0x11c287848308ae) (w 0x14fc38685390e2e 0x125439a853d0e2a 0x39e1e0870b0a56 0xa4c13d80a90d69))) (q (q (w 0x55c13f858f07e3 0x1d94339849d0a62 0x11c20f86130c1a 0xf0438584950e6a) (w 0x8ea22bc0e7079e 0x135c12881cb1496 0xeec30084dd0a9a 0x122c28886350c66)) (q (w 0x1c5438b80470906 0x1b4c02088a688cf 0xea421289ff1082 0x181c30a85f10746) (w 0x119c4688641139a 0xc7c22b89ef0872 0xdbc18a87030676 0x11c1aa836d08a6)))) (q (q (q (w 0x1cd429e87150546 0xf04385852b092a 0x1c5c07383e1079e 0xcee29f870d0a72) (w 0x119e28e82d3056d 0x31c13f852d09ee 0x44c1d48129005a 0x26c404d85650082)) (q (w 0x27fc420801b0da6 0x18cc2f883670cda 0x15440238397139a 0x10dc29e853f0a72) (w 0x15c43c5843b0872 0x19cc32086070c86 0x1a721b3c0910c72 0xee427882110f0a))) (q (q (w 0xd9c21244f7918a 0x195427b8703063e 0x11c32086390c2a 0xf3c38584950e6a) (w 0x14fc38680e707c2 0x27bc19d85390e2e 0x119c47a43678782 0x13ac32e86570ae2)) (q (w 0x19ac22f83bb0196 0x13742a381990c66 0x136c31a862f043e 0x120c245851109aa) (w 0x1c542a8831f0932 0x14ac24a87350a7a 0xf0438584390676 0x1c3429c871706ce))))))) (q (q (q (q (q (q (w 0x16c39144678a7e 0x14ae457811d062a 0x2c2a0c8910dc5 0xc5c0ab83b700b6) (w 0x120c28688d10936 0xd9c23387030a56 0x1cd429e87150546 0x39c19d83e1092a)) (q (w 0x14fc38685390e2e 0x18e42a0849a86cf 0x143402d800d0016 0x14ac1db86550906) (w 0xc5c18f870309ee 0xa8c19d836708ae 0x125439a853d0e2a 0x39c1f083c10e16))) (q (q (w 0x14fc38685390e2e 0x81432c89da81cf 0x196c0c281548677 0xb3412881f303ee) (w 0x57c4eb4251859e 0x8142a886f10b1e 0xc142b6819c86cf 0x16c09a82110e06)) (q (w 0x1b8c4ea82510d3a 0x87c16182c106ce 0xb442c784ab0aa2 0x1b0416f82e102aa) (w 0x94607386fb05c6 0x11640c2884901d1 0x6cc4d287ef0c76 0x57c395830286cf)))) (q (q (q (w 0x123c1b386e3040a 0x94428885130906 0x1bc42558551092a 0xb8c2a282d10b1e) (w 0xb7c17081550a92 0xc0a128c0e70df6 0x1b8c102815f0eda 0x1c5426b81990366)) (q (w 0x94438b84910a6a 0x154424a82d10a92 0x163c37880e70df6 0x14b427a849a84a3) (w 0x13b21b3c73f0ad2 0x16c432b81e31096 0x124429a871506ce 0x12ac2a884950e2e))) (q (q (w 0x135c38a43c1840a 0x126c26e84bf0906 0x171c404876509da 0x664164821f04ca) (w 0x12ac07386fb0aa2 0x57c10282510b1e 0x145c44144578de2 0x14b4476849b08cf)) (q (w 0x12fe39f85c50ad2 0xf0422b81e30b62 0x12ac2a8820502be 0x1c5a22bc58f0de2) (w 0x14b4476849b08ce 0x1cfc2e2856906ce 0xd9e2c786f10956 0x1b4c385812b0c61))))) (q (q (q (q (w 0x38c072881f0d82 0x14ec29a870d0e2e 0xb2406581b30e2a 0xed438144678596) (w 0x1c2c34e831f009a 0x13ac38d82110772 0x14ec25d870d09da 0x28a227bc3170956)) (q (w 0x6cc31d84d703f2 0x13d427b87168a57 0x1d9438a849d0936 0x14c429684370a56) (w 0x9942e385c10ce6 0x1bec2a88467043e 0x163c37884ab01ce 0x162c22b86e304a2))) (q (q (w 0x23b21b3c3670cae 0x190c16485cb043e 0x120c247849b0366 0x39c37d849506ce) (w 0x1b8c12886f10956 0x19640ce436788ae 0x15c381869d0f4e 0x18ec0fc805b009a)) (q (w 0x1c2a27ac1b30f22 0x1f54095849f07c6 0x87c01a86c10da6 0xb340fb89b312a2) (w 0x123c37880470592 0x1c5c29d870d092a 0x55c27a87150a6a 0x94422b86e306ce)))) (q (q (q (w 0x39c37d84ab0b1e 0x1fd4184449f8aa2 0x1a743d386d30422 0x16c02680570e06) (w 0x105c38544f78aa2 0x12ec133891d11a2 0x14c4276821f086e 0x18e439f880908ce)) (q (w 0x17742ef872d0b82 0x125424786f10bb6 0x14d438b853b0e1a 0x1c5427b81f503f2) (w 0x1bec255825109ea 0x1b8c2c7855101ce 0x9461b3815708ae 0x4a410a881d0f4d))) (q (q (w 0x7d40fc82510612 0x55429d870d09ee 0x1c5429a8717125e 0xd9c0ab84f5091e) (w 0x12542a884ab0b1e 0x115c371849f035a 0x13d2128c0e70df6 0x62c0aa436782e2)) (q (w 0x2554233c1ad08af 0x1c5c0fb81f5125e 0x1c54247853509ee 0xd9e0b8855106ce) (w 0x5c41b3827f07e1 0xfc6097874086cf 0x1b4c35a89ef0526 0x9ec06e80b50152)))))) (q (q (q (q (q (w 0x12ac12883670dc6 0x127e24a80e70df6 0x1b4c35a89ef07e1 0xfc605a80af0152) (w 0x10cc1b7832f0c31 0x10dc4f784d51186 0xcee19d874109ba 0x4a409789210da5)) (q (w 0x22bc2a886b50676 0x1c5424885370e1a 0xfc444287170a6a 0xd9c371849f04fe) (w 0x1bec12884950956 0x6c4440433b81ce 0x22dc27ac1550977 0x124429a87150676))) (q (q (w 0x9f444282330e2e 0x1b8c24f827f07e2 0x1bec255825106ce 0x22ca19dc49501ce) (w 0x78c24785b10c96 0xb843a981990362 0x664241873287e3 0xfc40aa88211222)) (q (w 0x15441e0823912aa 0x12ac1b386e3040a 0x55c24a80e70df6 0xd9e128833b02d6) (w 0x124429a84bb0e29 0x9fc4aa8a1d0e2e 0x1bec24a833b06ce 0x1d4a073c25101ce)))) (q (q (q (w 0x81418342518362 0xd9e50e827a8677 0x92e0bd824b0299 0x20121e0c0450e05) (w 0x185450343f1808a 0x13de1eb8870893f 0x85a295c5bf0cdd 0x4bc36a45418316)) (q (w 0xa2433f456d8d6e 0x174611c85128b7f 0x174e143886111d5 0x21fa2f6c31f074d) (w 0x59c0fa460182a6 0x184e01c86ce8c07 0x176c30cc0470e41 0x192e06f89f68c83))) (q (q (w 0x19ba327c8b71431 0x5d446d46538bea 0x19664d388548caf 0x1962336c16303c5) (w 0x5cc4b3818f0326 0x27cc4b3467f8f72 0xa0c2b344a38946 0x37c4ab471b8516)) (q (w 0x22cc3b788988e57 0x1d7e01a89e88e67 0x19b23b7c9250629 0x20da336c55f0b46) (w 0x25a23ccc17300aa 0x5d44db47b9806a 0x1fd602d88368fab 0x215a402c05b11fd))))) (q (q (q (q (w 0x35c2ab481d80ae 0x212e4c7859e907f 0x672430c36d09b1 0x1a3c1f2419d8422) (w 0x55c476468f8a2a 0x20fe069883e90e3 0x121a43fc5a30abd 0x11c34348818c6e)) (q (w 0x2246023859e9107 0x219e174853910cd 0xc12453c0470c59 0x56413246418c82) (w 0x20fc2af48b98516 0x236e04c85569197 0x153e17481a10a9d 0x158a474c4e11281))) (q (q (w 0x147c3b748eb807e 0x1ac4367476f891a 0x1dae3b581e491eb 0x23f60e481d509b1) (w 0x235a490c4850a09 0x55c13c48d78326 0x244e246891292af 0x14723b7c4e50edd)) (q (w 0x25a6296853107e6 0x4921d8c3550761 0x16dc17487a5006a 0x1a1c43484ca931f) (w 0x11417849b1890a 0x24de1748936936f 0x13220fdc8eb03f5 0xa2435e44c98f72)))) (q (q (q (w 0x16f62de82308f73 0x1b8a475c05b03e9 0x55c0ef89c983ea 0x16f24ebc1f9006a) (w 0x16c4e845bd8106 0x27a6106830893a3 0x1f7604f87dd0c61 0x157a16ec5d705b9)) (q (w 0x6cc50b45d78502 0x281e02d81f693e7 0x6b450bc21303e5 0x27ee4fd86c89433) (w 0x1aae14482930d55 0x103c35880970d4d 0x1aa617686a89453 0x7d2521c0450229))) (q (q (w 0x1a0a524c21502ca 0xde41b24a4b840a 0x16ce0af85b2949b 0x1c52527c2450b79) (w 0x6dc1644a518a76 0x1c0429d870694a7 0x295614486948e03 0x1272268c4d1122d)) (q (w 0x16d42f6449d9476 0x5b44f845b582be 0x55c13f827a922f 0x1bba4f8c1e70612) (w 0x1eb2384c709013e 0x6c054804f02ee 0x28ee01781008f5b 0x28ea463c205118d)))))))) (q (q (q (q (q (q (q (w 0x22c0604a3b85ce 0x22c17280fe94af 0x946170825085cb 0x2824a6c2991299) (w 0x8d450540a18afe 0x8142df457f852e 0x296e12185bc94b3 0x22fa52ec2270c59)) (q (w 0x123a52fc21f0122 0x57c44e4a6182ee 0x298e14486ea913b 0x1982532c29b018d) (w 0x179a330c31f090a 0x7240aa4a6787a6 0x1b5c29e86ca94d3 0x29b629d870e94d7))) (q (q (w 0x29be374853d0de9 0x1b6252ec53914b9 0x137433a4a718a72 0x3a416546758332) (w 0x277e29d89de94e7 0x9ea53ac00b1109 0x259421945af8b5e 0x27ac1da4a778666)) (q (w 0x29ee008896694f3 0x10ca48bc151122d 0x1c8440c4a7d8666 0x26064c084309033) (w 0x1df253fc4ab1031 0x1ec40f24a818666 0x2a0e51281248f63 0x1e32542c17701b9)))) (q (q (q (w 0x2cc092478d815e 0x9745144a878096 0xaee17482ba9453 0xae215bc2e9056d) (w 0xba43d242b985d2 0x11f623e85ec8f4b 0xfc22f6c47912f9 0x14dc27b43f18902)) (q (w 0x153e29e854e89ef 0x16ca3eec2f50fb9 0xbcc52c45b385e6 0xafe17482be92fb) (w 0x174a10dc2f30435 0xbac2df45d385e6 0x9b6240826c8b7f 0x1982240c2e91095))) (q (q (w 0x11e451b46618a6a 0x28de17a8a449097 0x161a519c2e91465 0xbcc45c458785da) (w 0x22f617a88bc9173 0x9b223cc47913bd 0xbcc2da426d85ee 0x26c629a89b08b6b)) (q (w 0xf9c1fd831306e5 0x3943cd43739026 0x3c3d1479b8166 0x7240db47a38aba) (w 0x29160598a8293bf 0x1ab2518ca310da9 0x1fb2356c6b90a7a 0x5cc4b347ed82ca))))) (q (q (q (q (w 0x6000822c94b3 0x19ec3c581150da5 0x29dc0c48a7a845b 0x1e920c4c9590f5e) (w 0x247c18a49598b6e 0x165c2d28162923f 0x29c653886ca94ef 0x29ee37d85390e2d)) (q (w 0x2a2637d853d0e29 0x1d02545c0d108f1 0x8140f14a8d8526 0x22c602888b0951f) (w 0xb34548c1cf0a99 0x664168841c9527 0x2a5e16782cb152b 0x161a3b6c76d060d))) (q (q (w 0xdbc08e4a998bc6 0x194e32989689537 0x40a54ec46f08b9 0x4ec4c6410384a6) (w 0x24861eb8920931b 0x255a4f4c29113d1 0xf6c5334a9f84fe 0x47419b849094cf)) (q (w 0x1fd2550c36f109a 0x119c0fb4aa382e2 0x54219446783ea 0x9e4516823e954b) (w 0x12dc4f18151029e 0x23bc1f4887a847f 0x161c10287ca84f3 0x235e46b89168f97)))) (q (q (q (w 0x27da47aca2911e9 0x29c458491781ca 0x211e05188469453 0x1a423aac00f0ea9) (w 0x1132516c1310256 0x1b4a226c04701b6 0x1a72096c6b5025a 0x4bc3524aa7827a)) (q (w 0x128614684a08d4b 0x4de35a81370d39 0x576145815d04d1 0xe32145c12b0d49) (w 0x26dc369438d80a2 0x2cc20c46a58e1a 0xcbc39249b78862 0x118c23f87149553))) (q (q (w 0x1b02556c70d1557 0x1fdc38a8a8b9516 0x1be402382e90d0e 0x118c38687030546) (w 0x247c1e78aaa955f 0xba4381847308e2 0x1c0a555caaf0e1a 0x26dc1e782e9155a)) (q (w 0x26de1518aab091e 0x2aae360812b0da5 0x1c5451e88df0da5 0x1be417486870fee) (w 0x118c46fc0470546 0x4424dbc70d136e 0x238a3ebc0470fae 0xa241174aad8a8e)))))) (q (q (q (q (q (w 0x2654182824900f6 0x1fdc2f181bd01e6 0x18b424086830b0a 0x34416b86870b3e) (w 0xba427984630d82 0x194a03dc0470a7e 0xc1418482d30e6a 0x4ec54140f385d2)) (q (w 0x163c14980b30d6a 0x178c33980f304fe 0x13cc556859f0e42 0x3ce02389b705d2) (w 0x1fdc04888f90899 0x1b4c06d868711e6 0xba4231807b01e6 0x11d203dc0470a7e))) (q (q (w 0x238c2468393121a 0x1ee03d870c81e7 0x157a124c30f0b39 0x14fc2264585851e) (w 0x1b044678994889b 0x1676023853f05d2 0x57c3c083990e6d 0x1b8c37882050b66)) (q (w 0x1a242b4838d150e 0x10621c6c04705d2 0x10bc056831711ba 0x4bc1e786b50862) (w 0x1a741c686d3089a 0x187c2b48735033a 0x1c8433c86890caa 0x118c3818aad0e26)))) (q (q (q (w 0x4a44db82a305d2 0x1c34023853f00f6 0x2b6102830280f7 0x123419689871249) (w 0x8ec2d689f8871b 0x1c5454587028833 0xba423186870fee 0x18b2217c0470a7e)) (q (w 0xb5c1e78761116a 0x1b042ce871301a2 0x3cc023853f05d2 0x1ec21b8463085e) (w 0x22fc37840d18e1a 0x144c04880b3043e 0x1d8c1e785170c8e 0xba423188df08fe))) (q (q (w 0x11c38a87030a7e 0x1c4a217c6b50526 0xa4c217875114fe 0xba448087470d6a) (w 0x344239807b086e 0x1ee38680470a7e 0x1aea068c6ab0611 0xa2e14586a70266)) (q (w 0xcea217caa51109 0x8dc32f433b85da 0x16764d3891a889b 0x1136166844d0595) (w 0x22122d6c02f036d 0x2042316c177016a 0xce43d4465381be 0xce40ba84a68cbf))))) (q (q (q (q (w 0x81402284148e43 0x1bc42c786d30d6a 0x1b4c35a812f008e 0x2046241811c882b) (w 0x16fc45ac1f90c75 0xe1c3f748dd808e 0xa2425f43938726 0xfec20088c2897f)) (q (w 0x1cc6241873091bf 0xfee1fd84070ba1 0xe3203dc07b0df5 0x244496438d8ea2) (w 0x167c32385150b96 0x118c23f853b079e 0x8443fe4407808e 0x25f201dc0470076))) (q (q (w 0x1c54023859f8a76 0x23740cc8a088c8f 0x155428786490906 0x11c23f853b079e) (w 0x191c37185430e2a 0x297c090464788c6 0x1fdc23c80cb0a96 0x11fc29d83cf0d0e)) (q (w 0x1c54343c04708c6 0x1c3414486470252 0x233a323c07b0e06 0x1c5436980cf0a76) (w 0x1c0c38680470d82 0x1fc437884630c8e 0x191e25584be819f 0x233e35d81350d25)))) (q (q (q (w 0x1cd42ee815f097d 0x1bc414485870e26 0x22d645a830891bb 0x4d435a88410d39) (w 0x2aac47cc6c10266 0x11d41c986e311ba 0x1ec06780f311be 0x1c342cf8714819f)) (q (w 0x101c38a40f3808e 0xe4e24782890e1a 0xf3c48f84410829 0x1c3438a847f0d0e) (w 0x4a403d828908c6 0x1f7a203c6e30e06 0x57c10280450c8e 0x87220ac7130da6))) (q (q (w 0x72407a80fb00de 0x1d542ce844d03ee 0x22841a684b106a2 0x1b8a23ac1750cbe) (w 0xb8c480847501e6 0x1ec378854711c6 0xe4c38140f3819e 0x33c23980f30727)) (q (w 0x1bbc23f86f48963 0x143c1e787030962 0x3cc2a18463091e 0x1fbc46e86e288ff) (w 0x11cc079847f06e2 0x3ce2a380cf00f6 0x238c4808475080d 0x1bc42a3847108e6))))))) (q (q (q (q (q (q (w 0x33c079807b05c6 0x1fbc20a86e2880f 0x1bc4203839306e2 0x3cc094864b0e06) (w 0x33c03d84730a8e 0x151c1b887ee81e7 0x26ac2d0439388e6 0x1ec06780f30e9a)) (q (w 0x1ae429d86b2819f 0x101e4d186ee81e7 0x1b3220ac0471135 0x123a238c0470ffa) (w 0x1ec2a188b30c5a 0x1cbc19d4473819e 0x111405a842e88eb 0x282c14c8154885f))) (q (q (w 0x8e4124842f0afe 0x1ec239825107f6 0x1ec43694249819e 0x1b43d3811b040a) (w 0x22142a08007001a 0x25540cc86c70dc6 0x37c07a80fb016a 0xe4c4a787530196)) (q (w 0x1ec128824905c6 0x1ee02380cf08e6 0x442067ca2d119d 0x11c08a40f5808e) (w 0x456023841e8223 0x45a089c0470225 0x11c2274117808e 0x926023844a8237)))) (q (q (q (w 0x10921c9c0470845 0x11c21043fb808e 0x10860238450883f 0xe9a1d2c0470749) (w 0x11c1d143a7808e 0xea602383a88747 0x15ca211c0470f75 0x11c4034425808e)) (q (w 0x111602387fc885f 0x22fa225c0471149 0x11c460444f808e 0x11ce023876288a3) (w 0x19e223fc0470d11 0x11c2aa44b1808e 0x1556023868a8a8f 0x23ca15fc047057d))) (q (q (w 0x11c4814573808e 0x167602389148aff 0x27322cfc047126d 0x11c3b345a1808e) (w 0x191e023894a8c5b 0x16fa33cc0470ec1 0x11c2a745bf808e 0x1a0e02386828a9f)) (q (w 0x2902343c0471361 0x11c2d94689808e 0x16d602385b48b67 0x25f2240c0470901) (w 0x11c525468b808e 0x1ae60238a5c8d67 0x29fa363c0470f61 0x11c40c46ef808e))))) (q (q (q (q (w 0x8b6023822c8e9b 0x16423b0c0470f01 0x11c5214591808e 0x9c400581f6808f) (w 0x1d8e30f84b084e3 0x1b223b3c6150725 0x286a358c6b111ea 0x1f641fd4781802a)) (q (w 0x184e309869a8f63 0x1e8a3ddc0390221 0x196437147a38016 0xcec182827f03f2) (w 0x1cbc0894659860e 0x1f7e05a899e8fb3 0x4421e5c3850795 0x5ec0f1476b8ed6))) (q (q (w 0xa40bd88528fdf 0x44c0f381e500fa 0x91c3c585b70222 0x201e0d084e28ffb) (w 0xc1a3f7c7ef0cd9 0x1ff62f183090ffa 0x20662f185b713e1 0x53414082d30605)) (q (w 0x5640cd819f0ac6 0x178c2db81e703ca 0x1a4082485385d6 0x226e3c5889080d3) (w 0x248c2a648a5822e 0x1ace17686b2917f 0xc52460c1a1057d 0x14ac11848cf915e)))) (q (q (q (w 0xd14447452b8a3a 0x25543cd43458692 0xf3c2e840dd81ba 0x237e3fb842091bb) (w 0x2372204c409076d 0x105246ec41f0a2e 0x9da471c53707ae 0xf5c21048f3852e)) (q (w 0x16262c4842091eb 0x24c21b8c38706e1 0xf5c1fd43878c32 0x1bec33486c09207) (w 0x247e4048546922b 0x14a2491c21109dd 0x14a62a383871012 0x225a496c1af142d))) (q (q (w 0x18541fd4897825e 0x45c20d83a89263 0x140c44149378c0e 0x252e02281168a07) (w 0x108408b839d07f5 0x18fe31f854692fb 0x7600e80a90f81 0x44a3e0c72f01e9)) (q (w 0x1cbc08845e18bc2 0x5440a982168e5f 0x22d401a872e932b 0x151a397c1ad1432) (w 0x1144d7499f8c92 0x15824d1c2050b0e 0x994134824300fe 0x82c2f185cb060a)))))) (q (q (q (q (q (w 0x26ae1c38891041e 0x12c24d7c1b31169 0x6c00b49b18c0e 0x113422a8512936f) (w 0x18fa4e6c151046e 0x108231fc53b06b6 0x149c27b49f186b6 0x172c04f84131466)) (q (w 0x186c14f86110c42 0xddc1b144f787ae 0xef41dd85f08a4f 0xc7c3b384b08c43) (w 0x82410685848ecf 0x452104c307060a 0x1f04182420d8c16 0x1f0633888828b0b))) (q (q (w 0x1b424cfc99f0995 0x11de23b83930e12 0x2242368c671070d 0x89c15f47099192) (w 0x27e6169814c9193 0xa1416a88cb0225 0xe1c341878b0502 0xb4c2af48cb9122)) (q (w 0x285e08788db0576 0x15cc227883f0bad 0x22442b88825142e 0xb5414280410baf) (w 0x176c18383091196 0xa94182483f8c32 0x5f60bc817d04ca 0x107636382af0839)))) (q (q (q (w 0xab415a87d90f85 0x1b4a3e1c045083a 0x8143e147d985ea 0xe1448c47c385d2) (w 0xba404985909197 0x285e2378a149233 0x153250dc36f0e45 0x11bc4f088bf07fa)) (q (w 0x24c22243fd85c6 0x10f45464a2d850e 0x7cc0c287909483 0x6c0a141f38366) (w 0x14dc386414380e2 0x1b1a525c7171487 0x2a5c16480cb0332 0x11d40894a5d8aa2))) (q (q (w 0x2a5c52e80cb05a2 0x1f6a23ac2050aa2 0x28c09347db85c6 0x1a6035806894bb) (w 0x1b8a3ddc1310f75 0xb042a64a5f8b0e 0xa5c119827694ff 0x1ad409786d29507)) (q (w 0x1ffe3ff87129517 0xca481c31f1205 0xbb4258438b8716 0x4a403687a6952f) (w 0x2ab61718aaa954b 0xbc226bc1b309ad 0xba42c842f19136 0x226e29f870c8b23))))) (q (q (q (q (w 0x2abe0c3881b02a9 0x1f6608387d91149 0x215a452c0970725 0x2bc3f8485780b2) (w 0x93c0aa4ab18da6 0x7d443b827d0316 0x21de02e89fd02e2 0x281c4ae82c71409)) (q (w 0x21dc06f814702e2 0x1fc455887f3024a 0x21de4a486d300ba 0x3ae0dc836f01d5) (w 0x7dc07582c71311 0x19dc02e87f302e2 0x49409e821300d6 0x21dc47f80af00ba))) (q (q (w 0x1fc44a486d300ba 0x6e6163827c81d7 0x1fc417489a10ded 0x1b4c09380eb1292) (w 0x2bc4a486d300ae 0x19c2075c6d30fe2 0xed2075c0eb020e 0x11fa1c2c3b7070a)) (q (w 0x543b446778c22 0x4a432287a68ed3 0x5400988848fe3 0x129445084b690ef) (w 0x15144a748ff8f42 0x123c44c851108b2 0x3a24aec23906ea 0x134c3a982cf05c6)))) (q (q (q (w 0x23fc4ae884d0d1e 0x2c1da8385076e 0x8e400880b5015e 0x9440aa48ff90ee) (w 0x255426988211343 0x281611c827d02d6 0x12e450285330a21 0x5dc1c283b712ba)) (q (w 0x8e447f827d001a 0x3453a48ff90ee 0x18042338a5292bb 0x8e428885210a8a) (w 0x32c1e78892940b 0x96c40d874d0ba2 0x129425482a1087a 0x3ac502848f0f42))) (q (q (w 0x2214048827f0472 0x1746357812f0dfe 0x5543d08a410e09 0x221c4a7881b0396) (w 0x176c39688970196 0x17443c886e30b0e 0x1abc37f86cd025e 0x221405480b5015e)) (q (w 0x9fc43b823901d6 0x2a3a2e8c95d12aa 0x96c0cc88b30e62 0x3ac25589a11042) (w 0x5ac0ab89550e0a 0x17440bb81710dc6 0x231c33d46cd91fe 0x1d4c255852d0332)))))))))) (q (w 0x123c28885170a8a 0x5dc37187050d9a 0x23fc2e8815702e2 0x8e4075895504fe) (w 0xba3 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(4,972886933268275348),(14,824251651280019604),(29,2914837782819508502545),(35,86441110967258649668608022),(36,2877899250978227609610),(41,126447528566823),(52,66498631664601462463430801),(61,1094496220117393614),(71,534854176828936409132123234440),(80,14462634693044667080722),(86,1441185969646010415),(103,86871888756769),(104,11806735945873339318304),(110,7932942225992777457819),(115,1007719),(117,639039),(121,1053962169773678616),(122,10551816850933027127318),(124,121508115734677),(129,66497856869826268782346380),(136,10551816850933027094542),(137,10551816850933027127310),(138,1540279456911474758),(139,10551816850382935736334),(140,1094495119666118810),(141,12765696388745191309338),(142,1058470170803519662),(143,14832853020),(150,86871620321313),(155,10201727009),(161,515036255019344484288961822860),(166,222104838832168),(174,11437445230550092947478),(180,1040428282691272873),(190,6491138614733418638985928229855264),(196,127008761372879),(206,202317119479825),(210,109412288162616966606446603),(211,2140029502325308669962),(212,32038452888361113923944458),(220,6899906536318566621334),(226,111225086578211405045563464),(231,130307833036971),(249,1058448728514699406),(253,1918682085888138297359),(255,102816485294234),(256,202317387653161),(260,14316114587168257867793),(262,846778493180615152771462119434),(268,11879694480),(269,31435871654542306642878486),(278,13909556634405134581774),(279,34456489031064304971251730),(287,599233407466489758337000063126),(292,12765696388745191374922),(293,1819518574713471015),(296,1094503914618151085),(298,8966135553749580988598),(310,4501361364196363853846),(312,824257149844930711),(316,1089990971021189270),(325,86871888822305),(330,120410080534685),(334,12416630936),(335,3449203),(344,7505387856700126030729720984199195),(347,11584825526706189451290),(348,11585104750433446281258),(349,11585104750433446281242),(350,8633927509641927180442),(351,549471593488007194),(366,2250764014361208225820),(370,8117382631936224346265),(376,36875595084923219604660238),(384,133055739773139),(390,220457719136328),(396,26297235985448724523532298),(400,3173218325932796346439),(403,1094495120403939478),(413,175925887361056),(417,1094495120404390089),(418,1058466323519627465),(419,127008760971415),(423,126456051392551),(434,3911061066183835009034),(435,842274297670369430),(440,121510666289355),(441,8929278094399113904282),(449,13355992207350704087117),(450,113813212414094),(451,549473243158151200),(452,8670987648019868508330),(453,111611974221965),(454,1094503917571203273),(457,1540279456911376406),(461,129206173147179),(463,202324166148144),(464,15503999119),(465,1504246261309063238),(466,1504246261309063182),(467,1504246261309030414),(468,1504245711217672206),(470,127007553347743),(472,936862535235256395),(480,113252852031503),(481,986406530189951130),(482,3099417838839076028432),(483,70730204169238078947467406),(485,114912791191752),(504,23878056036510077672480790),(509,1540278906820018198),(510,8929287101596556484765),(515,1053962171786944566),(516,1053962173465280654),(518,73752592536779443454320793),(521,12617969311018801094687),(522,4501419935184131178522),(524,534846318737317434148089176200),(526,2494889903647453787738730221789198),(527,1540279456911474710),(528,12765696388194831515674),(529,2213825479221526577166),(530,91583030719763249501560846),(535,4501284794756294164494),(546,2066251526631850164238),(549,16926990841650492131688462),(550,8965964399368870363290),(551,4501284807952044539926),(552,4501397401241263685657),(554,121510397894811),(555,101716906614956),(563,6899915548466227757198),(564,121510733349021),(568,510079051633395754579089604622),(569,549502932119699512),(570,56523849661842749355450382),(571,6937123890990246386647276030976070),(572,12765628834750780792858),(573,10551929453568162258958),(574,12322888959833724805134),(575,28186722366),(576,549472143847800858),(590,257522660594037593767934214158),(591,15828396406213748391958),(592,571996609763960917596508987414),(593,1040455770481934478),(600,28723593278),(605,129207784399021),(606,13577357639833637969968),(607,15533252941954410799142),(612,896331460222736824795153121295),(616,130305953980587),(619,1062978719843836079),(634,1058470169796837544),(635,104878558012581432909029407),(641,4501528034769327603762),(659,12175256457150223441930),(660,4501406418336592822304),(661,35365286459710967164330002),(665,134706483552362),(672,101716705263788),(675,28455157822),(677,8966113030801762697370),(679,481918149437308975),(681,31133086873890276648615958),(682,522465391034163225),(683,26105495562),(684,114363102060686),(685,26373931018),(686,14430126223),(687,213308745809960),(688,34456525915544702910005266),(689,27179237386),(690,27447672842),(691,224853617901608),(692,3449191),(693,1040449725315334286),(694,1035914785915191329),(695,3514655),(696,3547451),(697,4501284794756294197270),(699,20065697802),(700,1089973376687399062),(701,3514641),(703,235303206608958),(704,3547417),(705,96218006151318),(706,18740564065534770753519638),(707,175925618925600),(708,10588980587497104424986),(711,1491001),(712,409860003831472150),(715,216057524879400),(716,218256548134952),(717,220455571390504),(718,1504253408134668358),(719,27716902971),(720,1616849446132883526),(721,3186983),(724,118761685827743),(726,8633859946850014077069),(727,968389380955103382),(729,4501469454986541129742),(730,255041945181199821217651351566),(731,3547439),(732,3186995),(734,4206118886174890352650),(735,67073900675104),(736,3383607),(737,1040450275608436886),(738,3449143),(741,3547447),(742,96218006151321),(743,1094504467595583658),(744,133603213631566),(745,2029367053930090143766),(746,1693417237471748121),(747,20271984591208942454537556053905760266),(748,16443400371),(752,18740416455553384058142734),(753,3547457),(754,3187043),(755,378344154972962826),(756,3187015),(757,218258695880776),(758,12322906976431257542726),(759,222656742391880),(760,224306009833544),(761,3252597),(762,27447951409),(763,3318087),(765,13208386729564038815782),(766,181972664418344),(768,12416557208),(769,96768768680078),(770,3481935),(771,3514703),(773,3357699280217553043466),(774,3383639),(776,3449175),(777,7895918111459421577231),(778,3514711),(780,27716960318),(783,3514715),(784,224306009874511),(789,130307833077937),(790,4243233078742872473638),(791,3285347),(792,10551929453568162258970),(793,222657078026316),(796,3383655),(797,11812593834),(798,14430126247),(799,3984978655114472964138),(800,549473243426652192),(802,113811735707807),(803,4501528034770401509438),(804,3481963),(805,102815075917981),(807,842274297670369433),(809,968376734893449369),(811,127008761307311),(812,11806956639297510801440),(813,842269349196808334),(815,127558852731055),(816,284758551601733291994249576486),(817,118211460325521),(818,118211392823438),(820,11806195462790361382941),(822,50180425800181033961131493015947657256),(824,1294399),(826,71635163958962045539704846),(827,23019339838),(828,549502933126545470),(830,1053945129088696474),(831,127008761110703),(832,3984857041980340174880),(833,549473243426586656),(834,716158662750707862),(835,4243233078743140909098),(836,4501284803553461092390),(837,67073900666912),(838,34760417753075723381891134),(839,1094498968896454834),(844,100617260753049),(850,86446239594474299149639712),(852,95667712679960),(853,12215058489),(854,1053944577587634200),(856,963870386419859479),(857,67074236211232),(860,517946946456313882),(867,153519073715405641344901922830),(872,711635815092322336),(877,6715398548333900587023),(878,118209916428351),(886,69518842685763405895426071),(887,549495785294118968),(892,128657491705979),(896,1053962173397557326),(900,4501284807401953083414),(904,1044962120432017583),(909,224853953536044),(910,11678122033),(911,14832836817),(912,127008761372847),(913,113813011112078),(914,118211191816345),(915,3383599),(916,118209245339802),(917,932347937874485393),(918,3383583),(919,3793243927188003785742403630260246),(921,8966135553199758074039),(922,1884265),(923,196819494158374),(924,1292567181942718496),(925,1058459725644046478),(926,103366643826715),(927,3449209),(928,463919143889264672),(929,176479401738296),(930,522474187530043440),(931,119311441690777),(932,1523775),(933,102260688543771),(934,549496335049932856),(935,3088671),(936,1094503917571219657),(937,1094478076094898346),(938,14497276047),(939,118761685909711),(940,206715971493976),(941,3088695),(942,3837386686476415598630),(943,1058466322915647503),(944,549495784757248048),(945,23287775294),(946,3481959),(947,36876037923889975262691350),(948,13960339623),(949,153519073715405641344901890062),(950,18740564029514220810059808),(951,9039999101135031689382),(952,113813011087511),(953,1058466873409683663),(954,1094503917571080390),(955,1094495670428688586),(956,114363102445719),(957,119311240405195),(958,977397681265098894),(959,184175177629744),(960,13356171447),(961,113813010628679),(962,116562259992721),(963,116562125750471),(964,109412145684622),(965,3547423),(966,100616052662417),(967,4021867631414115401768),(968,1058448728514674830),(969,1058459724436398255),(970,91277699689437103546294314),(971,101167352111254),(972,70730683775565250262589585),(973,73147945028910507017625755),(974,532370741000900062143799582873),(975,12618090908207934595091),(977,133055538454671),(978,11142315338119512449038),(979,10604380193),(980,127558852591791),(981,968374535870169230),(982,1040445325658235025),(983,1040455773166624934),(984,1292580927314640918),(985,2629947),(986,977399330801049742),(987,1040449725517127830),(988,100066027577372),(989,10551816859179364302865),(990,102816283861146),(991,932341340871843994),(992,27918581882),(993,4538254858941859364895),(994,986403230916870298),(995,120410416455834),(996,3481903),(997,2287648492560190799886),(998,1094503917571063974),(999,4280040975956712030240),(1000,2629943),(1001,1058466322848104590),(1002,127005405601937),(1003,153521491862174761384094679062),(1004,4501253269008811212814),(1005,102816283877533),(1006,26296202859679909463449626),(1007,118761685901495),(1008,1040432131183337622),(1009,14832853192),(1010,932341891634380959),(1011,213310893555784),(1012,8633787858466026315806),(1013,986391133402873998),(1014,8670811988390934077609),(1015,50180425800181940729301195231133532202),(1016,113811735576609),(1017,932341340804694166),(1018,1053956124741853350),(1019,3416411),(1020,1896072624640409638),(1021,1040432130981970062),(1022,130868507585747370931118094),(1023,128658296430691),(1024,1058470171944542378),(1025,116560246309013),(1026,113811735838895),(1027,110016271317445334008168491),(1028,3481969),(1029,14295900304),(1030,1094503917638443174),(1031,127007553347726),(1032,1058456975590146147),(1033,1053962723422486682),(1034,118211393175694),(1035,65289669010057027776749704),(1036,1072111387911689159028580286478),(1037,102816753819802),(1038,100617059295386),(1039,1094498968963571890),(1040,102816753819818),(1041,842274846889312426),(1042,2176963526717732093962),(1043,234211372563578890),(1044,3947837444795876573202),(1045,3416435),(1046,8634058125027579388063),(1047,91277847263391892178780174),(1048,828762947891413043),(1049,1017928976990388338),(1050,3837314614587719729177),(1051,1053944579131490446),(1052,1017933926738837618),(1053,96720965453179301577293856),(1054,124526259304315772595535904),(1055,302081248158232183759377268767),(1056,10671562897),(1057,31131758528153741401669642),(1058,13208332681418425950255),(1059,113810192195737),(1060,96218677297311),(1061,34759974977167061101821966),(1062,1058466322848465038),(1063,8929066404873380405418),(1064,1441185969310400544),(1065,130868396936808676827742222),(1066,1040432681274695830),(1067,113811735699610),(1068,96218408665131),(1069,1058448728581857422),(1070,120410617757896),(1071,101717040857255),(1072,1062978719374221482),(1073,977382834770772112),(1074,96218677321870),(1075,11585073225236054728730),(1076,3416427),(1077,134706416500947),(1078,121510666354899),(1079,986391134678106271),(1080,170435509936178),(1081,1058466323049865370),(1082,8929070911222122463386),(1083,133604018970807),(1084,99517681959056),(1085,118211594543254),(1086,968388282987135121),(1087,162181455118376),(1088,224307486441571),(1089,27918286910),(1090,1094477526070509718),(1091,1094477526070542490),(1092,1094495120471548054),(1093,129207314784410),(1094,37176682814670511326625814),(1095,1058466322915647686),(1096,28992028734),(1097,304559849242337851056201089046),(1098,120410617782426),(1100,1094498968359362743),(1101,14630740027),(1102,108202698242195238399959087),(1103,3357685767219580567570),(1104,127007620407462),(1105,8634067138824709456076),(1106,12617969311017995788313),(1107,549472143847866394),(1108,986391685037965471),(1109,10551947470165694996502),(1110,206715166064665),(1111,129207784661197),(1112,788217356233130129),(1114,11806704430571552440352),(1115,12282306713),(1116,1396146124410445865),(1117,87421510402081),(1118,11437373169657520209951),(1119,8929287102147990094003),(1120,4501487471584208085018),(1121,14497276114),(1122,13960339658),(1124,4501523500381562552346),(1125,7564079388915934544008),(1126,12349530290),(1127,1058470171944583368),(1128,196819494387782),(1129,824256049930616982),(1130,109413689344166),(1131,8929264587446643253417),(1132,15571149026),(1133,1751930493697449994),(1134,846824436014648203379881992214),(1135,15385134046661587845146),(1136,118208238706833),(1137,4243165518152533000218),(1138,1040450275608510671),(1139,15638003897),(1140,13355924648405873582125),(1141,113811266068646),(1142,170427993702438),(1143,118211795869846),(1144,127008023134358),(1145,824258249557745814),(1146,104576584920183399508426778),(1147,11437499272096421175334),(1148,10671587361),(1149,3837283089390395326496),(1150,129206173704365),(1151,133604555841719),(1152,14832697501),(1153,103367400792108542871592982),(1154,129207784300717),(1155,1441249191698825248),(1156,133053592027315),(1157,13873626945170107465812),(1158,133605831139541),(1159,972895730301067417),(1160,133605830860978),(1161,1094503917570941109),(1162,11806753962470872121376),(1163,120409073909919),(1164,3357573164031870754841),(1165,127008090284182),(1166,133605361385687),(1167,24764170302),(1168,916112505551912728359462428722),(1169,202317387923473),(1170,127008761258150),(1171,1040455771018805398),(1172,986391685037965469),(1173,1089973926376063130),(1174,1058442131310518414),(1175,133605830910133),(1176,1932092074401251350),(1177,11843088949288446083110),(1178,120960977158219),(1179,71285652258539413023539938014699667470),(1180,1094477526137757862),(1181,103916399657128),(1182,205062408601640),(1183,1089998115900416159),(1184,13355929156955920621615),(1185,127008090284215),(1186,8929215044004330766538),(1187,1765467132109586471),(1188,1425471),(1189,86441110967258649601458198),(1190,65288746528717261354746001),(1191,1094478076094898330),(1192,986391685037899935),(1193,53199119357155448965939336),(1194,133603213639863),(1195,828762948696719399),(1196,15975362285431414972430),(1197,8929215044004330725581),(1198,133603213631631),(1199,127007486197935),(1200,1062970472500002995),(1201,129207314809039),(1202,127008761389254),(1203,127008760987814),(1204,13873626945170107203636),(1205,113810125045910),(1206,127007553347729),(1207,114363102470286),(1208,14564376781),(1209,86441553801713007995387935),(1210,103916332564659),(1211,113812741644303),(1212,133604757094517),(1213,13651396825956295131218),(1214,3858494473146121175917469429871631931187347478),(1215,127008761307319),(1216,968390482211307670),(1217,127558852665527),(1218,133055538471123),(1219,118761685827751),(1220,100617260753046),(1221,12618090910408166268950),(1222,824246153520562329),(1223,1072104436920664117441204715567),(1224,824246703410585742),(1225,15638143153),(1226,12148154542),(1227,206720400785512),(1228,8375664079363223412878),(1229,56524034363536096271450254),(1230,1058472920723611790),(1231,4501487493026295562282),(1233,23878572585881486659682335),(1234,1058448728716075162),(1235,11812593815),(1236,1094503917571096746),(1237,302091826259149308715254202400),(1238,118211392749710),(1239,96722736381154319212675104),(1240,22482468926),(1241,120409073991837),(1242,133605831155925),(1243,7305658334849832984718),(1244,1058449279075868826),(1245,1094503917571219669),(1246,3911061066183835009039),(1247,8486321992267675230262),(1248,936862535235526815),(1249,188573224206392),(1250,102816485359786),(1251,8670987648019868377263),(1252,96768164479022),(1253,118209782366383),(1254,604188189569231917139658973359),(1255,1058470170803527855),(1256,127007485984943),(1257,96768768680081),(1258,96218677321873),(1259,3288653839),(1260,202317388111920),(1261,202317388111919),(1262,179773641162792),(1263,128654740144299),(1264,990912328639144093),(1265,15638143161),(1266,8707921672960638042284),(1267,15638044840),(1268,1441185968370745361),(1269,15638077608),(1270,10201276503),(1271,14362542169),(1272,104576584884154602153959450),(1273,1058448728514674833),(1274,1053962173465305230),(1275,10738720922),(1276,1819487788522111016),(1277,7600878300365559554063),(1278,101167352111263),(1279,13825605713),(1280,114363102257303),(1281,128658296356969),(1283,113811198918822),(1284,109412288162616967747461162),(1285,968375087236792473),(1286,842273747646120104),(1287,8043627195683057156252),(1288,206715971493944),(1289,1099011914909573335),(1290,990912328102273181),(1291,120410080764061),(1292,842269349196734606),(1293,1058466322848489614),(1294,842274297670369447),(1295,6899915550115763650712),(1296,127558852731046),(1297,1053969871388991654),(1298,12349530255),(1299,12685107368),(1300,968370137823649937),(1301,1040432681274720431),(1302,2029358038484431085582),(1303,118209849516198),(1304,8486430102296889712670),(1305,11437499272096421175318),(1306,102816485359770),(1307,11437373169657520111647),(1308,8486430115490425069607),(1309,8117346603139205382289),(1310,119860592730187),(1311,128655343706227),(1313,14630740083),(1314,968375087236645023),(1315,6125441223305713281891541409120274),(1316,824254950418817166),(1317,16242131067),(1318,3911128621277757194250),(1319,4317051555494815293450),(1320,15704481883),(1321,8633923006042299809964),(1322,100065222270992),(1323,55617266144289887205113992),(1324,1040455771018879144),(1325,4206132400272307347466),(1326,87421510426766),(1327,175933537845280),(1328,128658095661223),(1329,113261912113209),(1330,534845109737661303627906728072),(1331,4243142995755611521034),(1332,98967926169768),(1333,1053944577990287390),(1334,1035947769317908582),(1335,1053944579600900150),(1336,1089973375009251358),(1337,8043627195683594027164),(1339,3763379014006881976359),(1340,1049452525919731854),(1341,16241868923),(1342,1040450275608486038),(1343,9003074078441150505131),(1344,8523373161384681005198),(1345,842273747780182166),(1346,127005942538399),(1347,968374535937319057),(1348,15704998011),(1349,10604445729),(1350,463919143285162009),(1351,1360121175480811558),(1352,9003065071243036688555),(1353,73753109063622956552773786),(1354,6973639401789924311054),(1355,28723593263),(1356,238048025894944),(1357,8670987648569691291822),(1358,120410617389210),(1359,824256598410469415),(1360,73148683042801838890270862),(1361,1053956124741918895),(1362,6493965560761608634401),(1363,88521357631504),(1364,118211191840921),(1365,10604478497),(1366,103916399476769),(1367,842274846687944858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72e44381cb155d 0x253a366c5450a21 0x8e413b827d0396 0x11ae235895a8397) (w 0x213a37fc7430b0d 0x73c274873182a6 0x1e8602284748e87 0x213e2a889330b0d)) (q (w 0x1c521e1c3110785 0x225e38b85358a6a 0x2072459c05714b9 0x50c03948c781ca) (w 0x50e0e8815480e7 0x1612499c955112d 0x2374297458584fe 0x177421e860d0e7e))) (q (q (w 0x1a9c36783050bb6 0xb4413f828b0b0a 0xb8c49988970aa2 0x32c05a80a9015e) (w 0x24444b8753110e 0x15344f384e88517 0x6dc24789cd0e22 0x5440a985211222)) (q (w 0x6da0a9c89710ee 0x2574499826f08ce 0x2d41628153112e 0x2a449986010516) (w 0x206c233867c82a7 0x9bc44b895d02a6 0x24bc15041539266 0x11421281e884df)))) (q (q (q (w 0x12ac37f41e98aa2 0x73455281e90daa 0xb843a9819913be 0x5dc00381550dc6) (w 0x145c2e8895d02e2 0x9fc5308511125e 0x54c442818702ae 0x24ea003c933112e)) (q (w 0x9ba0f4c7531042 0x7a4530868f0f3a 0x72c0c3800701ca 0x225c4998153110a) (w 0xf8428940079512 0x11bc55541538a3e 0x9be54e8aaa83d3 0x2aaa145c2e31251))) (q (q (w 0x2a24094828b122e 0x13a6528870c884b 0xbdc0234425884a 0x16161798794808f) (w 0x2822300c2ef0f75 0xc3c55446cf8a76 0x4be0978a2c8e23 0x2a3a334c2e90cd1)) (q (w 0x154c075479585da 0x1b1e17b86c68aa7 0x1daa17ac2f50fad 0xb1c13842f785ee) (w 0x1dae17687ca84e3 0x1db23cec53b1241 0xba420e476d85da 0x11de2078476883b))))) (q (q (q (q (w 0x1ff23ddc1c1100d 0xbb440c47cb85de 0xee098803a8faf 0x8fa177c2ef1345) (w 0x1ce4089423f869a 0x123a1a6c0390406 0xf8c40f84350672 0x18c407a870b0122)) (q (w 0x1ce621288970aa2 0x8c45e8a4f0a5d 0x180e02d86028ffb 0xc12403c005032d) (w 0x27bc20f86170bc6 0xb4420784250aa2 0xf3c16580070d56 0xb2c44b85450a26))) (q (q (w 0x206602b81270122 0x9141fb80790a55 0xa342ea80b904ce 0x160421e8551012e) (w 0x183433986170b96 0x7d40c781548a57 0x15c0ba84a50a42 0x175644b87190a26)) (q (w 0x26640c7852102a9 0x129c25280570a26 0x175429d870f02ea 0xf3c4168701063e) (w 0x14ac1c9841f062e 0x109427981ad087a 0x101c04b88970546 0x2122295c00701ca)))) (q (q (q (w 0x176c2e0826902ae 0xb241688287060a 0x3cc20380970a56 0x1c2a8881901ca) (w 0xaf445440f3884a 0x3cc27482bd81ca 0x39445982bc81e7 0x1292079c4e901e6)) (q (w 0x38434242bd8326 0x3ce0798a888a57 0x27440c7805b14f1 0x20ea2eac3370f52) (w 0x185c44985e30196 0x1a162a88413013e 0x1b4a380c2150fa9 0xa24364470f8f42))) (q (q (w 0x2066003858e8f43 0x11441dc2050889 0x55246ec09f1093 0xec34e872f0e02) (w 0x2374371809f0aa2 0x1c40c86d30de2 0x148428a848f084a 0x225c0798a890a26)) (q (w 0x1c063fe847a8a43 0xfec2d3831f02c1 0x18342b1814b146e 0x176c04185bd0b82) (w 0xb2c1688305111a 0x11ec31880230196 0x27c1518551008e 0x183600386f08297)))))) (q (q (q (q (q (w 0x1a742ed89070fa9 0x1b8c0a5803b0e5a 0x1544073870f0e26 0x2a24079842509e6) (w 0x27c44b8521079e 0xee07986d30c1a 0xea0a5c9350749 0x1cd201dc0070b1e)) (q (w 0x84437188fb0f52 0x1e141a5869d0c02 0x11ec01a896f0772 0x27c2c784250aa2) (w 0x148619580070de2 0xf84290872d1079 0x15443e3845d0232 0x225c2c78a89084a))) (q (q (w 0x125c1914521800e 0x125c04383fa892f 0x19bc2dc89690462 0x5342b3855f0bee) (w 0xc2412182db02f2 0x18442ed8087860a 0x1b042c5872d0e7e 0x38c31887dd05ea)) (q (w 0x163c04f85210196 0x13cc00385510de2 0x10ec01d82a3084a 0xec38188971512) (w 0x14bc3a786308a43 0x144c22e85170196 0x109444b8685079e 0x1bc414485211512)))) (q (q (q (w 0x172c3804521800e 0x104c44986170f16 0x14bc28b8513079e 0xa8c212889709e6) (w 0x1834144809f1512 0x22f40118a5a8827 0x172c182847b0c62 0x104c33d85e30f16)) (q (w 0x109444b84f30aa2 0x18341448a890546 0xb6401185bc8827 0xc1423d8631117a) (w 0x17de2f1878b0b96 0x32c39184530a95 0x225c23d8631006a 0x1f8c3068a89084a))) (q (q (w 0x21c45e454b8a42 0x1cb42e285db146e 0x152c144809f0b16 0x1b042fb86170cf6) (w 0x13cc2a884130876 0x2a241518425112e 0xa24290846f0076 0x1b4c01d87030c1a)) (q (w 0x275c51b403b81e6 0xee01d84e8810f 0x145c28983e309d1 0x1c2c33980f38a5e) (w 0x1be2209c8970076 0x1254247881f14e6 0x169413281df02c2 0x13cc2a885970ac2))))) (q (q (q (q (w 0x148644b803b0e16 0x123c38c881f14d9 0x152e01d870b112e 0x44c04c820f0a41) (w 0x104c39685c101ea 0xc2416882d905b6 0x3bc2128551060a 0x1cfc0794413820e)) (q (w 0xec38584130bba 0xf8c4bc40f3912e 0xa8c16b86f90f9e 0xec38584250aa2) (w 0x2444784413912e 0x14bc33d878b01ea 0x207c289848f0a2e 0x104c079840707c6))) (q (q (w 0xec38584250aa2 0x1c2a079c897000e 0x148644b803b123a 0x165c2d2858702c1) (w 0xc240bf82d905b6 0x1cfc2ed852d060a 0x3d417a858b0e5a 0x3d4048891a8c03)) (q (w 0xec38584250aa2 0x161c4a382648c1b 0x2640bf85610b2e 0xb6418486010a5a) (w 0x8c2300c30505b6 0x5e417a88ed0132 0x199c33585b90b36 0xb6c30083f30a3a)))) (q (q (q (w 0x176c182830905b2 0x162c396873f0b8a 0x13cc2a884950c1a 0x1c2038425112e) (w 0x10dc29086f90546 0xb44539440781e6 0x147637c810701de 0xc142ee873f1421)) (q (w 0x152c21285510a3a 0x225c24785110a2e 0x101c07984370a42 0x101e1f188f081e7) (w 0x165c2d28a9902c1 0x14762e5826902f2 0x1b2428e8091080d 0x158228ec4951152))) (q (q (w 0x1ab40bc80b900f2 0x244053826904ce 0x14745378a6b080e 0x178c2c085cb0612) (w 0x19ec16882d905b6 0x145c209852f0f9e 0x1484289848f086e 0x13cc2a883e3103e)) (q (w 0x1c01d870b084a 0x13a440c80f3112e 0x1b1429d86be814f 0x101a079c6f90fb6) (w 0x3cc40f848f0162 0x3ce44b803b0e16 0x1c537873914d5 0x1aec39c86bc8827))))))) (q (q (q (q (q (q (w 0x19ec3c584130516 0x144c21b85170a5e 0xec38583e30a42 0x3cc40c8897000e) (w 0xe436340a7814e 0x29c27440f38406 0x104e3c28662814f 0x1c8428b8a110a95)) (q (w 0xec38589990a22 0x261a28ec6f9112e 0x1ebc1d083331502 0x1be439e80a68a97) (w 0x29c065867c8ac3 0x1ea424745a58df2 0x12a42898511084e 0x10dc3e785310a2e))) (q (q (w 0x177439f803b0e16 0x225c2d28819060a 0x10942b0855105a2 0x63c51186cc8b73) (w 0x5543aa81670a3a 0xc142ee873f05be 0x29c06582cf1032 0x154416882e10b4a)) (q (w 0x16e421286f90ac2 0x147601d870b112e 0x160405c80f10609 0x19ec36086b50bc6) (w 0x2a7421285510a5e 0x1d1c1938091086e 0x148405380cb112a 0x14741f185130a2e)))) (q (q (q (w 0x1aac44b803b0e16 0xf8c29088950e8e 0x1c2c05380cb0a3a 0x29e44b80070076) (w 0x1e00382390df1 0x1bea078c0db13e1 0x1c3437886b51232 0x6bc31d43278da6)) (q (w 0x10960c288d2835f 0x2aaa28ec2410b79 0x14a2290c1290202 0x1cd44cb45298422) (w 0x169614486e88ac3 0x44a178c53f05e1 0x27fc1d245b98ade 0x180610886928b7b))) (q (q (w 0x5943f6818b1271 0x18361e086d282cb 0x1182331c31f0229 0x51a180c45f0602) (w 0x87c3f04461953a 0x13cc24184910a0a 0x19ee00a87908ccf 0x1a7233ec9ef083d)) (q (w 0x127209ac6c1026a 0x226c37d449d8aa2 0x1ab607387128d0b 0x1a0a35dc05b1435) (w 0xa4c35346bd8e3a 0x9fc13b8a0b0166 0x12ac3bf847c8d7f 0xc7c04f821a8d8b))))) (q (q (q (q (w 0x1ba642886f48d9b 0x2342380c76308f1 0x30a387c31f090a 0x29a12cc0c704b2) (w 0x15bc49b4723843e 0x1ce60d084808e5f 0xaf60b682bd1271 0x1f0454b872f11bd)) (q (w 0x114338853b06b6 0x1d3e1df89228e7b 0x8623b1c20509dd 0x29a0e9c1d300de) (w 0x13123bfc897046e 0x126a1bbc3770702 0x1b020c1c18302f6 0x26fc37a47a98266))) (q (q (w 0x1f6e00a84088f9f 0x233a3f6c05d03ee 0x181c1d44345868a 0x1e8e27987a28ffb) (w 0x15723d5c00d0f55 0x105c134481987c6 0x122c31b871b0e9a 0x172c2a387650936)) (q (w 0x19d426d44179122 0x1d4418a467589aa 0x1914545471b9376 0x36c21047518252) (w 0x239c512481f87ae 0x214648f84f0907b 0xe1a3c1c78307f5 0x119c40d80e3019e)))) (q (q (q (w 0x224e0fa81f904fe 0xedc163801304e5 0x16c1cb85d10602 0xe1a44ac171140e) (w 0x1a1c35b856d0526 0x28041dc84f11406 0x186432a83670152 0x281c0d6819901d6)) (q (w 0x225c02d81f503f2 0x17443c9849312fe 0xd5438b8171072e 0x231c0758893112a) (w 0x1e4c44b805b02e2 0xd8a2b6c3970ba2 0xdee1bd81c70bfa 0x12143f782db0d85))) (q (q (w 0x9c0bd837b098e 0x22442db81e50d12 0x91c07585470c92 0x1a7c1be8064898f) (w 0x60c0c0852706c6 0xf6c2b288290bfe 0x68c164821f0a0a 0x1d9426381990986)) (q (w 0x91c441882b0a8e 0x3ac34182d1070e 0x60601c87ca80cb 0x1940d1c6d90d46) (w 0x19606780eb1122 0x20a416483db12f5 0x121434381830332 0x220c41585470eca)))))) (q (q (q (q (q (w 0x60c0c086d48307 0xb441c382471122 0x60c34f43638d06 0x1c2c44881a306c6) (w 0x1a0c1688387048e 0x39438580cf00ca 0x196075844701c6 0x184c3f781830345)) (q (w 0x6640db81e50376 0x1a0c12382d1059a 0x16dc371825d070e 0xd543d388971122) (w 0x974032830110ae 0x124c4bf8a970af6 0x225c075856d0dc6 0x1b8c10283970ba2))) (q (q (w 0x80c0c040658ada 0x60e07288568303 0x1a8436b81310301 0x174444b889100ca) (w 0x3ac2b686e30306 0xe434e4065872e 0x1b8c54b856f0226 0x33c065839701d6)) (q (w 0x6061b7830101c6 0x1e5407a809b1085 0xb6416d85b70f16 0x11d4340865d007e) (w 0x1a4434f871d09de 0x3cc26e86e30d36 0x135426d8199058e 0x3ce06586e30922)))) (q (q (q (w 0x260c450883d1099 0xdbc4628177066e 0x3ac07981808347 0x33c46283b9072e) (w 0x33e1b7830101c6 0x19d401a8a1b0799 0x22bc06786930406 0x23141dc81a30922)) (q (w 0x15b4371806506de 0x60c1cb85d101d6 0x4c0dc84da80cb 0x21341808491002a) (w 0xe5c2e8836f0346 0x119c52f40cf809e 0x9f413d823304fe 0x285400a80131556))) (q (q (w 0x22442f18183076e 0xe5c07585d1112e 0x64450f40f38fc6 0x5c13e827b0036) (w 0x1ad414986ee8303 0xe5c07589ed0e26 0x153426e87628323 0x5540b882e10dc6)) (q (w 0x2a445b8a830302 0xee4027870b0322 0xe5c07586190caa 0x19cc3ac87128323) (w 0x5c452f41b78c32 0x6c062801704fe 0x2aac0db89ef0152 0x21ac201840b13c2))))) (q (q (q (q (w 0x13c0c181910a2e 0x124c4bf88910bc6 0xe5c07585d1112e 0xf2406787e30f0a) (w 0x6441d580f28323 0x3ce1e480cf009e 0x1e020c8c3f90185 0x13c07983b504fe)) (q (w 0x281c52f41b780ca 0x7e40398033039a 0x13c0c18aab070e 0x178c23580f3036e) (w 0x33c07588971122 0xff2019c3970ba2 0xcc14589b3039e 0xe5c2e8846b019e))) (q (q (w 0xce03280f30ed2 0xb340ed80fb117d 0x12dc5138311141e 0x134c13e8193141a) (w 0xeb4462800b144a 0x124c4c18177101e 0x1961cb85d112fe 0xf340c98a250709)) (q (w 0xcdc0bb88a113d6 0x133403240739306 0x1e4c10c8073118a 0xe5c2e8897f0926) (w 0x64c25a40658066 0x1fc000407380ca 0xd2c2594001848a 0x1cc5128781076a)))) (q (q (q (w 0x12ec506407380ca 0x17440328491119a 0xcc1c28375072e 0x1965128781076e) (w 0x53c0b5880706cd 0x1e4c039821900ca 0xedc019838506ea 0x2352032ca250f02)) (q (w 0x1e4c23384090466 0xe1a039c05b02e2 0xe5c07582050fe2 0x19413f80730dc6) (w 0xcc1cb85d11496 0x292c24f84b080cb 0x1e0038a4a80e7 0x1d44067ca8d0d69))) (q (q (w 0x3ce371871313de 0x5c4b884050f0d 0x85c0c2801d129a 0x6c054807503a6) (w 0x9fc32740fb809e 0x22442f181f90612 0x3ac01988ff1496 0x19407d8129072e)) (q (w 0x724507418381e6 0x7e434182d10306 0x3ac01988ff1496 0x5040948841072e) (w 0x60e079806501f6 0xb320dbc38b1189 0x1c40db81d7039a 0x3ec0a080e90306)))))))) (q (q (q (q (q (q (q (w 0x13c00d88410066 0x1d82038c0f300ca 0xee4074c713040a 0xcc47f8a4b00e2) (w 0x1c61cb80eb0dc6 0x27ac4f782bd00e5 0x260c1cb80eb0066 0x5dc0c080910f5a)) (q (w 0x1940388337009e 0x1940278071101e 0x9fc506827480e3 0x7e450c8751070e) (w 0x27cc524800703ea 0x194027807102e2 0xce1cb80eb0066 0x29a4506829704e5))) (q (q (w 0x7d450c80330152 0x1c40b88a071492 0x472019c065009e 0x2c2ac406586d6) (w 0x1e14465887c80e3 0x6c02783350e4a 0x1ce05488ef0252 0x1a2079c29714ad)) (q (w 0x1e1404680c30802 0x254c01781d100de 0x234195844280d3 0x5ac00e894d002e) (w 0x2aac079806902aa 0x13c00d80730c8a 0x7605481290fe2 0x107415a82ad0699)))) (q (q (q (w 0x1ce1ff819080d3 0xb9c08281d90a99 0x1a7403486fa81f7 0x219437140698da6) (w 0x29c11c8a888283 0x7c1a94181912e 0x743a8401f8656 0x22bc24686ac803b)) (q (w 0x60e42e83e1062a 0x164371871d00d1 0x286c35d83c9006a 0xdbc1cb80eb0306) (w 0x29ec0c0801d0d0a 0x1a44b1868480d3 0x12441a240698302 0x23bc2e883e90346))) (q (q (w 0xcc3ef80b510f6 0x1a60c0839700d2 0x21e20c1c205070d 0x441a3419182a2) (w 0xe840ba84a28347 0x6e60bb8926836f 0x6561a88195096d 0x172c184808708f5)) (q (w 0x49a043c5e30f16 0x72602b81711336 0x2a42bc41cd815e 0x8ec4ba810283a7) (w 0x10941278a688207 0x75e0f589fd04fa 0x76637888350d69 0x76e38a87010e05))))) (q (q (q (q (w 0x71210bc2e30ea5 0x10f42a942338caa 0x21cc52542458526 0x19242644247912e) (w 0x1082139c547085e 0x187c06a85730102 0xe043c740818962 0x44005879084eb)) (q (w 0xab621e88a4852f 0xad61ec809b12f9 0x7ba16cc24f0fc1 0x61425241ef8332) (w 0x5d44f94345831e 0xd360e88822868f 0x15cc32082a7089d 0x28ac1a682c886a3))) (q (q (w 0x2a5a1a6c17303e2 0xd5415843538ade 0x2a7423783cf08be 0xd8e4d885ec8563) (w 0xdae29682ff09e1 0x1a221bec7cd0e2d 0xe9a1c5c48105fa 0x12ac0ec43ab8c12)) (q (w 0xc020ecc34f0e26 0x145438b43ad81ca 0xf662dc84b0879b 0xf6e3d086010da1) (w 0x65425b81930191 0x13c417f874c87f3 0x186432a84ad077a 0xf6602283d8877b)))) (q (q (q (w 0x10821fec0970d69 0xad21aec0d906ba 0x78438440d581aa 0xad617988c9044e) (w 0x1c5a179c5cf0e2d 0x8d438b43e387c6 0x8de11b8716846b 0x1c5a200c5110e2d)) (q (w 0x144c38b44038a1e 0x102e2468716880b 0x124a20ec4f30a45 0x142438b442589e6) (w 0x110e2868716887b 0x8f2233c5070e2d 0x13cc1f4423d89e6 0x11ae28f871687d3))) (q (q (w 0x1c5a23ac5330e2d 0xf8438b43df87be 0xf9e27983e687c3 0x1c5a1f5c4f307d5) (w 0x8e438b448d8a16 0x124627984908473 0x1c5a249c8990e2d 0x243438b449f910a)) (q (w 0x12ce279893e8947 0x1c5a25ac4f31289 0x26d438b44c38eea 0x95612a8716898f) (w 0x21d208cc1190e2d 0x247438b44c989e6 0x136e5098716899b 0x1c5a277c9550e2d)))))) (q (q (q (q (q (w 0x24e438b45078ea6 0x142e48887168a13 0x1c5a1a1c3430e2d 0x244c38b450d925e) (w 0x144634787168a1f 0x1c5a289c9a90e2d 0x13cc3cd45158ede 0x148e2798a7a8a3f)) (q (w 0x8fa13cc4f304f1 0x13cc538423f89e6 0x14ce2798aa08a4f 0x1c5a2a9c4f311ad) (w 0x1ddc38b407b80f6 0x113622687168ab3 0x2422128c2510e2d 0x12fc38b456d89e6))) (q (q (w 0x15ee4438716897f 0x1c5a1b9c4f306e5 0x13cc3a145b9901a 0x17462e887168b9f) (w 0x24aa0e5c1cb0e2d 0x13cc4c245ed89e6 0x101e20387168bfb 0x1c5a0a9c1530e2d)) (q (w 0x21dc38b45ff92ba 0x184e27987308c03 0x1c5a180c4f30601 0x59438b42bd857a) (w 0x85e10b871682cb 0x1c5a1c6c38d0e2d 0x13cc2bc464f8e36 0x74e27981d28af3)))) (q (q (q (w 0x91a33ac8890e2d 0x1ccc38b424789e6 0x1a3e40c87168d03 0xc1a1d6c4f30759) (w 0x157c16a82b7037a 0x178c142828104be 0x1cd40ce425f8ae2 0x72605881c8833b)) (q (w 0x55215bc4150e19 0x18ec24781ad0a1a 0x289c16444f390b6 0xbac35682b68d23) (w 0x72437880cb079e 0x1ca4072863d02ea 0x5540ea854c856f 0x1a4416182370bb2))) (q (q (w 0xadc23184f303d6 0x59c4c3863d0bfa 0x1ca40728175002a 0x13a42df41eb80ae) (w 0x7ac0fa879103f2 0x4a439480e50de2 0x72402b80b1024a 0x7ae24286ce8393)) (q (w 0xe1a15bc3e31025 0x12ac2fd42c38d56 0x13ce113844e88c7 0x21822fdc2271181) (w 0x19dc4c544e589ca 0x15641a183ca8bfb 0xf2e10f84048687 0x14b2349c3cf0805))))) (q (q (q (q (w 0xe42d9452d8a2e 0x1a6e2c789148073 0x1f6234fc16104c9 0x1ea435a42b5856a) (w 0x774420871c8d47 0xf2e28b83ca8d6f 0xf4e1e983f50c8d 0xb2c07f82530479)) (q (w 0x1f8416387fa8c8f 0x15c0ba81f68d77 0x1b4604887d68d87 0x6da36cc1b30d85) (w 0x1b6637186d9084a 0x140a380c2890609 0x178c181470987ae 0x290c2fe47179122))) (q (q (w 0x1c6e05a85788bfb 0xe213cc0b504f1 0x19dc20f4039840e 0x19de4e1841e840f) (w 0x162645580db0b11 0x19f238ec4290fbd 0x3ac385847f0c22 0x1a41e78091072e)) (q (w 0xc5233ec0a90e3a 0xe1421288a107c2 0x2c253884d00e2 0x1c342c486fa894f) (w 0x1c7649884b08b13 0x185420f85290d39 0x14a63d3870b0962 0x269c503862b14fd)))) (q (q (q (w 0x108a315c0110fea 0x9fc44686c90db6 0xb441718145011e 0x1e9c048850d1526) (w 0x2a2410280a7043e 0x29c246862b0dc6 0x3ac1f0877d0a52 0x2dc1e78091072e)) (q (w 0x1c41dc8385000a 0x123c1db845308b2 0x19f40058013109a 0x114c40583e688a7) (w 0x17b437d445380e2 0x12140cc8505044e 0x1bc438a87130d0e 0xf8429a847f053e))) (q (q (w 0xe5c07584530f0a 0xd54038884d079e 0x2c00983b708b2 0x4c00884a70cfa) (w 0x129e35684b088a7 0x4c008837d0d59 0x186411982488a53 0x10ec253861f0a52)) (q (w 0x163c38987350cee 0x12e41f680910e1a 0xc4c1ba801106fa 0x4c1db835507ca) (w 0xfac03883b90016 0xf3c33e870b08a6 0x104a038c39701d6 0x1002119c07107be))))))) (q (q (q (q (q (q (w 0x2ac038437588ea 0xc9e096832687cb 0x86414e819709e9 0x1a42209c3270a1a) (w 0x110c10c829d032e 0x8cc209832709a6 0xd2c1db8011000a 0x10b40058385062a)) (q (w 0x19f41f2875707be 0x281a002c0710852 0x8ec1ba421989a6 0x86447584b90322) (w 0x2c1db80110466 0x1414b8071085a 0x60c37140058cfa 0x162435a8297051a))) (q (q (w 0xedc1aa86f10da6 0xe5c07583e50016 0x290c33e83cf0122 0x16038842d000a) (w 0x1c400280ab1515 0x14005884c800b 0x1dc2002c071085a 0x1a8210cc071085a)) (q (w 0x11fc2b4803908c6 0x10ba01cc15f0a6a 0x2ac01c812d0db6 0x14d404886e30e26) (w 0x1c5442c84ca8073 0x1ffc29a888310d2 0xe5c07584250f5e 0xe5c075800b0072)))) (q (q (q (w 0x86400887af06aa 0xf8c33e8005084a 0x1e143bc403980e2 0x1c41ee842d0072) (w 0x6642f686ca8073 0x21a428284cb044e 0x11fc44187e9053e 0xe436486d70daa)) (q (w 0xd5422c80110f5e 0xf8c29a84250432 0x19f41e7839701d6 0x102201cc00500e2) (w 0x1c401c842d0016 0x1e840c14005800a 0x2c407283ea8073 0x2454118814713ee))) (q (q (w 0x6407782d700be 0x15f42dd85750112 0xfdc03c859b0b2e 0x5fc0e1824d0682) (w 0x1c0405d80b904ce 0x178c2c085cb01a2 0x107c2aa86770c2e 0xa1c1e7809113da)) (q (w 0xe5c07586f10d6a 0x1c2a00cc67d000a 0x6600280190162 0x62038c21f0801) (w 0x27ba00cc0050146 0x81c00280a30162 0xf3c048839701d6 0x1e600280b10e16))))) (q (q (q (q (w 0x4dc351872b0d09 0x14051801900f2 0x1e422c812280f3 0x1402c8013076e) (w 0x1df2002c0190252 0x1ea00cc42b087e 0x148c279407987d2 0xc4c236807880f7)) (q (w 0x2262c788bc80f3 0x2e6472800514f9 0xdf205dc4a90a59 0x286c42e417f82de) (w 0x2e4263854a8387 0x36408942078816 0x4c41c340d98082 0x12c09342198422))) (q (q (w 0x148a119c0b10463 0xa3601a8a430fd6 0x183214ec4590bd9 0xa3429a8a4306de) (w 0x5c414e863c8627 0xc4c37181b30f22 0x148c01a85351486 0x273c0ba8490853b)) (q (w 0x205430643138f22 0xa7418986e3051a 0xa3629a80350a46 0x213414b860d0dc5) (w 0xa3405880350026 0x290a146ca430a6a 0x1bea14ec53509ca 0x552146c539051a)))) (q (q (q (w 0x6cc0f9865b03fe 0x4f609e8a868627 0x9ac51b80230a39 0x1e2c2e5863108f6) (w 0x4ce0998668864f 0x16e405dc0bb0801 0x87c0ab80a70816 0x171439f826704d2)) (q (w 0xd2e20384e88683 0xdd618a864f0b85 0xdd418783390985 0xd2e1a5840b0946) (w 0x130a1bac58f0e99 0x10d21c2c339071a 0x246c19c89650886 0xede5318182871b))) (q (q (w 0x15aa1efc68b0de1 0x14dc38443e58122 0xe1c0ef832687d3 0x27c176842f1122) (w 0xfae5428670864f 0x9ec277851f0f55 0xfde3a486710166 0x101e3a487eb0ce1)) (q (w 0xf5c33084bb0dcd 0x287410f84070dc2 0x55c0578277144a 0x1b7c3a4867101d6) (w 0x124417686e507ee 0x914354440787d6 0x101c13d8091014a 0x1b941fb86df0ce2)))))) (q (q (q (q (q (w 0x1d22122c3eb05da 0x2bc3cb824509de 0x2bc33842458ce2 0x13fc012800085db) (w 0x1214367879d0752 0xbac2a882e906b6 0xa7c1eb80eb063e 0x187430d86050c92)) (q (w 0x3ac2a8835b11ea 0x12444e380cb0e2a 0x1d2433880e5092a 0x1c52000c0eb072e) (w 0x183c3fb842106b6 0x15441eb80011206 0x125424889c70196 0xe5c3a4867101ca))) (q (q (w 0x1d24072870d01d6 0x8e44c440018ce2 0x25243a482ed0002 0x15c35d87128003) (w 0x25243388749015e 0x19c436e870b0002 0x20743384001848a 0xb32000c9490002)) (q (w 0x437840eb85c2 0x18c184400185d6 0xd6c1b183a900c2 0x22442f185470c0a) (w 0x16742f340618002 0x212c12484210046 0xf5c21d8439113e 0x425840638002)))) (q (q (q (w 0x9260008890848b 0x18c401a80cb0625 0x28344e242e988f6 0x98c1fd42eb82aa) (w 0x1a22176c0010c5a 0x151c3e4882f03f6 0x447141fb8002 0x79e00081e686c7)) (q (w 0x78a0f2c00103c9 0x418441e38002 0xc1e00083068613 0x3d2181c0010605) (w 0x408840f58002 0x44e00081128223 0x99a08bc001022d 0x413442678002))) (q (q (w 0xc16000830484d3 0x9aa132c00104c9 0x4217426b8002 0xfae000844e8753) (w 0x18621fbc00108a1 0x423944078002 0x10a6000847e8827 0x151a215c0011105)) (q (w 0x42b9442d8002 0x113e000857e885f 0x19e2228c0010d19 0x452344538002) (w 0x11ce000868288db 0x1a2223ac0010d0d 0x4377447f8002 0x129e000866c890b))))) (q (q (q (q (w 0x8b2258c0010e99 0x447d422d8002 0x131e00087608987 0x22d2068c00101a1) (w 0x425044e58002 0x105600084148943 0x1fba0aec00102b9 0x432c44f38002)) (q (w 0xe1e000838689eb 0x175a27fc0011355 0x44f4451f8002 0x82600082088a53) (w 0x20fa296c0010ecd 0x40be45378002 0x151e000899e82fb 0x26ba2a5c0010c7d))) (q (q (w 0x42fb45518002 0x140e00085028aab 0x19022b9c0010d79 0x417845758002) (w 0x15f6000872e85e3 0x3a22bfc0010dd1 0x40ed40e98002 0x60e000818283b7)) (q (w 0x21a2c0c00110a1 0x413940878002 0x206000808084e7 0xe2a20bc001082d) (w 0x41ec438b8002 0x97e000825e87b3 0xd420ecc00103b1 0x406a43518002)))) (q (q (q (w 0x2b600080ac81ab 0xe21dec0010779 0x416140398002 0x162600087008587) (w 0x1ea2cbc0010e39 0x44a5407b8002 0x16ee00087168b37 0xf4a2e1c0010d3d)) (q (w 0x406c43d38002 0x866000821881b3 0x1a6a2ebc0010bc1 0x42fe45e18002) (w 0xd0600083408bef 0xeda1bac00106e9 0x41f443b78002 0x1b8c0fc81f48003))) (q (q (w 0x104c1e583ea87d3 0x17de22385f68797 0x7922dec3970b79 0x44c183c3070556) (w 0x9242b785e30b6e 0x84452a45fd952e 0x9242f18473060a 0x27c3d886308c1f)) (q (w 0x8a6114826a8c2f 0x185e30b83cf10b9 0x232a30cc3e308b9 0x7040d3461b8036) (w 0xd6c29d86cf098a 0x80c01e81e4834f 0x14bc27d82668383 0x9fc41842038512))))))))) (q (q (q (q (q (q (q (q (w 0x26b215dc3050576 0x145c3494305816a 0x692262c7590cc6 0x940d441a586be) (w 0x14be205883289f7 0x187601782e70209 0x15c451982fb0571 0x89c21482490b8a)) (q (w 0xc7c3fe82448573 0x18b613f83868c57 0x162216cc2d910a9 0x28231fc8670f66) (w 0xf6437140a18ab6 0x19063e582488ab7 0x1966055801b04b1 0x1ea330c08d0629))) (q (q (w 0x93c20246698546 0x1754371424f84b6 0x19c61a7847e8cdb 0x662b580190171) (w 0x922196c32d0629 0x1c5454486fb12b2 0x55424680fa8cef 0x277419240fb817a)) (q (w 0x16ec19f824d037e 0xa240ac84b10826 0x16dc1d381e703ca 0x16cc54b82490c0e) (w 0x3ec13d4325806a 0x1bc445b80f304fa 0x4a410289ff064a 0x4d4381800d0006)))) (q (q (q (w 0x194c34287a3086e 0x157409a80790a56 0x2c420785a90e4a 0x12c09485cd0dc6) (w 0x1b2025c059001e 0x492036c0750722 0x12e05881290096 0x12c09488e1026d)) (q (w 0x1d641b86e28097 0x2a2c3d3861b0e8d 0x133402581290ab2 0x110454540f38d1e) (w 0x2aac26680f308d2 0x1c4423440f38096 0x3ee0258a8b1556 0xe5426e89d90e25))) (q (q (w 0x342ae84a508b2 0x148c2038655001e 0x1bc0fc80e301e6 0x1d1c018807701f6) (w 0x2a2c00d81291556 0x1dc4c9804b0f4e 0x4a455587470062 0x12c3d38a8b0036)) (q (w 0xc960258aac81e7 0x404192888b0ced 0x1340fc86e301e6 0xc40378077006a) (w 0x2aac07d81290e8e 0x12c54587a70036 0x4040c5814281e7 0xcbc40b40fb80ee))))) (q (q (q (q (w 0xc4017831502aa 0x4063aa806e805f 0x30c063808d005e 0x2ac00d80f30cb2) (w 0x4a45458aab0f4e 0x6c08040f38096 0x2a2c02587a70252 0x12c54541018096)) (q (w 0x30c046802e8287 0x1e9c00d8659018e 0x4a408081430156 0xbe0258aab0096) (w 0x79c2d884ab097d 0x7e401a871302be 0x12c3d3804d0dc6 0x3b407d41018f46))) (q (q (w 0x40437885ff04f6 0x340558993094a 0x265407987a3001e 0x1dc027855d00f2) (w 0x4a400d806f009a 0x1e9c55587470062 0x12c545804b005e 0xc602587a6805f)) (q (w 0x12c018801b1515 0x7dc0c58a688063 0x9f414d404f83ea 0x7442a6841d091a) (w 0x1b4027818b0a82 0xc5403c8015071e 0x1c4446187550866 0x31c061808d0f0a)))) (q (q (q (w 0xc401781290cb2 0x2a2c05587a71556 0x3a437140158096 0x274c252806f8a46) (w 0x3b40c581870686 0x41412b82e302aa 0x2f44f1861d01fa 0x1c7c55583b90252)) (q (w 0x10fc3a383910f0a 0x2a2c00a802f0f4e 0x12a41ba40778096 0x3426c81970df2) (w 0x4a44e9806d036a 0x1e654588b70f4e 0x1e40338185002d 0xb8c17387c502aa))) (q (q (w 0x22c3d3838f01ee 0x2a2c55581290182 0x1c4c274845280cf 0x119c1f1896509aa) (w 0x19c2a68517083a 0x109c03b80c10116 0x2ac55580310252 0x1dec1a4871f086e)) (q (w 0xbc21f8747071e 0x19e0258a8b002a 0xee42a685170e89 0x7e438f838f086e) (w 0x1d1c018855d00da 0x10d419c87130252 0x2a2c00a80ab00ce 0x1de017804b0f4e)))))) (q (q (q (q (q (w 0x554202821500dd 0x30404580f70206 0x2aac54581290f02 0x95c22b406f8f4e) (w 0x151417182e700de 0x10d4036833900ee 0xee409480670aba 0x1c7c0558aab0062)) (q (w 0x543a383910f4e 0x56017804b1516 0xbe35c82fb0cd1 0x1b8a018c20f0abd) (w 0x159c2f8404b80aa 0x1be143826880cf 0x210a036c18f00d9 0x176c23f83070046))) (q (q (w 0x1de12485b7080e 0x10d203cc2050c81 0x2a8a046c4330f6a 0x1fe421440ab8066) (w 0xcdc1e340bd882e 0x1409240c392da 0x17a419140e980ba 0x2441a540ed8fce)) (q (w 0xa4015854681e7 0x3de0d686e28057 0x1b8a07dc65b0dc5 0xb5427940fd83e6) (w 0x40e0db86e28203 0x1b8a082c2e90dc5 0xc4c371414389ca 0x1844101841e830b)))) (q (q (q (w 0x1b8a0c7c73f0b8a 0x1d2c38641978aa2 0x6d62a98a58835b 0x18c20dbc5ef0495) (w 0x9142b786f1035a 0x21520f9c70b1486 0x84c0d741f5809e 0x80e04f842e835f)) (q (w 0x7d2125c87f0b85 0x4ca0fac17305b2 0xd40fa41338526 0x15bc21781130122) (w 0xe143854257848a 0xd41f242d9813e 0x26c52688f485cf 0xfc2b5870b06c6))) (q (q (w 0xbc430f8091006a 0xba606d844f0b22 0xb9e2c882e705e1 0x82429482d513f1) (w 0x95a104c5570ac6 0xc1e06d855b01b6 0xc4e1ec82570dc5 0x1bec38680db0e06)) (q (w 0x83c28f43239486 0xbc42df83258082 0x1c0c378863f05aa 0xc8c52186fb01b6) (w 0x134c3fd43238e1a 0xcfe0d084f2865f 0x814174828f05aa 0x16dc37185870676))))) (q (q (q (q (w 0x125412482570bc6 0x36c12e83971486 0xba638686fb0646 0xc8c0f982e70df5) (w 0x255a0f9c70d05d2 0x18342cd81e70122 0x229c10f8a2b0dc6 0x41c13f82fb05fe)) (q (w 0xb9e124878b0b6e 0xf4c04883190b2d 0x1c2c0da84830cce 0x220428242e9802a) (w 0x2b40f282a50aca 0xba4371860d040a 0x178c24a810705ce 0xba174c2490b6e))) (q (q (w 0xd5c17486f1013e 0x35421080f106ba 0x1e2c30a861f1056 0x92412287c106c6) (w 0x1bec38681ad07ae 0x1c2c52181070e06 0x155a017c1f3002a 0x8ac08b8623004e)) (q (w 0xf4c282809108ca 0x1e2c0da84830cce 0x187c21083790492 0x36c1b183d7048a) (w 0xcf421c80ec8457 0x1e2c2cd85970bee 0x187c21083790492 0x3b61b183d7048a)))) (q (q (q (w 0x1e940f2802d06c9 0x814076810d0136 0x108411583790dc6 0xd8c2db861f1056) (w 0x41c12482450f82 0x1c2c1eb812b092a 0xb637d8397002a 0xd5430a80550f05)) (q (w 0xad421085c90dc6 0x163c04f84f71466 0x6b41eb802d0de2 0x41c37d870d0f4e) (w 0x7cc00a870b1486 0xd400c402d805e 0x7d4371401985e2 0x3b6205867e805f))) (q (q (w 0x1c0c37d853f060d 0xb4c01841f38e1a 0x15d41c388db05aa 0x1644020858f0de2) (w 0x7cc37d853f05e2 0x25fa018c70d0e06 0x1a412b41f38816 0x1c2c04d882683eb)) (q (w 0xb5401a80910ad6 0xfc2c8828f0522 0x60c35982050bfa 0x1bec06d81f50dc6) (w 0xcfa0fac03100d2 0x8ae3718183040a 0x30a0fac1f50e19 0x1cfc05d40c380aa))))))) (q (q (q (q (q (q (w 0x55c2c5821f0b72 0xb6417a89730fba 0x1c2c06d840b0de2 0x102c37d81890b1e) (w 0x2ee0fa8031005a 0x1a7200cc0190d55 0x60c37180c30432 0x27c2c840198032)) (q (w 0xc400c870b0de2 0x1bec05d86f903ea 0xe2428940198e1a 0x16dc0f281990063) (w 0x1b8c10280450492 0x2ee20580ed0e06 0x5cc061c035106d 0x1cf407886e30afa))) (q (q (w 0x41c381871506b6 0x187c06d80150e16 0x20da06dc53f048a 0x2ec06d41f582e6) (w 0x6401686fb0a7e 0x87c28840bb8e1a 0x102c342858f07d6 0x1c2c378809f005a)) (q (w 0xe0a06dc019002a 0x18d431484650912 0x1042b1856507de 0x76c06a87d901e2) (w 0x1c0c37d81ad0e2a 0x1bc404f8aab01de 0x1854124878b0e16 0x1f0443482450c3e)))) (q (q (q (w 0x125400a81070df2 0x6405d80db005a 0x19841fc40bb8e1a 0x193c20585b9124a) (w 0x66427382f281b7 0x55c0b6879502aa 0x16dc03280db0a1e 0x3b454586e30492)) (q (w 0x41c55581290816 0x2ec0348019005a 0x10ec21c83c480cb 0x804258858109be) (w 0xb541698a77095e 0x68439c838b05f6 0x19543cc86e3040a 0x1e9c0d68715080e))) (q (q (w 0x5438584950df6 0xe5c00c8131020e 0x19405d806904ba 0x28dc0ab80da80cb) (w 0x92401a85cb0e76 0x6b42c7809f0fb2 0x4a454586850f4e 0x2ec01681071556)) (q (w 0x5438580650de2 0xb54412402d8032 0x1b8c056803f02b2 0x172c51b81570186) (w 0x1f6412483eb0bc6 0x27c37d81ad0b1e 0x1be400a870b0de2 0x6600c8065005a))))) (q (q (q (q (w 0x114371832f0369 0x6d4371402d806a 0x1414016848300f2 0x2a7423783cf08be) (w 0xb5c06582a70d82 0x176c29c84f50626 0x83c125402d8b3e 0x14dc032c2d505a6)) (q (w 0x163c113868b0b12 0x172c415802d0de2 0x167c12487c10bb6 0x41c37d85390e06) (w 0x18c2016c019092a 0x17742c58589055e 0x30e10583248177 0x1e20b6c5370752))) (q (q (w 0x3b437180450f86 0xd0405d870a81db 0x163c12a82d902da 0x6437d80ed0de2) (w 0xb6381802d0816 0x2ee03c80350a65 0x1b8a076c3b90ebd 0xb403485d50176)) (q (w 0x257c37140bb8032 0x2ec29186f10d16 0x2ee00c802d06de 0x2ec20586571535) (w 0x14ba016c019005a 0xd042ee40bb87c2 0xad62c485750403 0xd04157858b0c61)))) (q (q (q (w 0xabe1448351056a 0x165c20f84390631 0x35c069845d079e 0x18542b7859b0196) (w 0xeec0a540d7848a 0x15bc2cd80d70196 0x12c206bc2450c0e 0x58c28284af0822)) (q (w 0x18d42d382a5090e 0x26c17385630606 0x79c0cf80d70212 0x1b8c306820503ca) (w 0xa7c2db81e903a6 0x167c21482490bb6 0x6425c849504ba 0x5437d8a8b0e16))) (q (q (w 0xb408387030a46 0x163c04f807a81af 0x1c2c06b807b8de2 0x35e01680150df6) (w 0x52e19483c9075d 0x140cfc01b00e5 0x52c2348773096a 0x4a400c80d706de)) (q (w 0x1e9c5558a8b002a 0x36a06bc107005a 0x52e2058177115e 0x440b7850b14c9) (w 0x22bc32780db0832 0x6400d814b0816 0x1e9c5558a8b0252 0x4606b802d020e)))))) (q (q (q (q (q (w 0xd5425a819f08b5 0x35e3068078805b 0x109408381b50dc6 0x1b8a0a5c0110a6a) (w 0x1942c4419f8e42 0x163c34585bf044e 0x176c2e286fb0de2 0x12540a584070852)) (q (w 0x1c2a032c0110a6a 0x1ee00a86fb00f6 0x1140a5c2050ced 0x1c0c03d81b50dc6) (w 0x196008842500ca 0x6d6008842512fe 0x1bc42c782271179 0x10a42e281b50df6))) (q (q (w 0x14d421281890e16 0x151a032c0650022 0x1b04155846f126a 0x176c06580cd09ea) (w 0x19fc241840704ae 0x41c06b41b58e2a 0x35c0da86e281af 0x4400c86fb1512)) (q (w 0x7d602681f483a7 0x7d4371860d0295 0x4408381d30f4e 0x74e04f82ae8297) (w 0x9542b184830349 0x1c2c43482d3029a 0x15d4105820f0132 0x14dc0b681d30f82)))) (q (q (q (w 0x1bec38186f10b1e 0x640838a890e2a 0x5b60a580650022 0x209433784af12d1) (w 0xa9c3ec80410aca 0x894203867305aa 0x5820fac3eb0442 0x83c2af85a3015a)) (q (w 0x101c2ed85bb0416 0x17141108a3703ea 0x14f42c7842907d6 0x1c5438186f1013e) (w 0x5b400a870b0df6 0x19400884950296 0xb4c0da822a8297 0x176c2db84f505aa))) (q (q (w 0x1c5437d84070492 0x1a412e8011092a 0x52c00e80190296 0x1edc04883ca82c3) (w 0x1bc41f184370512 0x74c38540b98172 0x2a2437d86f10172 0x1940b0814b0022)) (q (w 0x54c3c240b98032 0x163c1f5821f12da 0x1c54378809f0a7a 0x5438586fb0f4e) (w 0x440a581610172 0x66083801900ca 0x23d2032c1db0e19 0x2e6521870d147a))))) (q (q (q (q (w 0x1c520a5c5790dc5 0xac436041538172 0x18a0b0c0cb019a 0x26c1eb8663063e) (w 0x6f40be81a882db 0x158446485bf0a36 0x5b4385871b0de2 0x1a942c880d90dc6)) (q (w 0x1c340d687130e06 0x101c33985db020e 0x187c30a86070ade 0x290c21485c5048a) (w 0x18b413d416d8032 0xc5c39b815713ae 0xd42148569011a 0x26c1bc89bc82fb))) (q (q (w 0x13ea0d4c363103e 0x1a2c28d820b041e 0x1bc42b085bf1192 0x2440d4870b02fa) (w 0x6b438982f10b22 0x187c0b683970e1a 0x6420382450ce6 0x5b637d8a430972)) (q (w 0x6a627583b912c5 0xd542cb810f0c55 0x11bc54e845f079e 0xc7c06580cd0d82) (w 0x19341dd84e2836b 0x155c2c089d905aa 0x24402089d70576 0x55c0da842f0226)))) (q (q (q (w 0x1c2c18f879f0e6e 0x1c4c25584b90e36 0x1bec2cf86550bb6 0x15a412286150ade) (w 0x148c12485710852 0x188427541bd8e06 0xb442a685f509ba 0x11bc28b851b0a32)) (q (w 0x17842b085bf0b12 0x35c37181bd0de2 0x1c4c25585230e06 0x19cc32a85db02da) (w 0x6f600c86fb0b3e 0xdbc26a84dd0351 0x167c2558655037a 0x6424886fb0e26))) (q (q (w 0xf543f3416d82da 0xc6c1c180810aae 0x19451e81a501e2 0x14d4122861f0e06) (w 0xd420487150e1a 0x1c4c46882f1062e 0x1ffc38681ad0df6 0x1f0443484290ad2)) (q (w 0x640b681070a6a 0xd44d6870a80cb 0x3c608986310122 0x151c169803f06f5) (w 0x7e40f7415b82b6 0xe7437184f10996 0x195438180d70732 0x1aca0d2c035080e)))))))) (q (q (q (q (q (q (w 0x19544ed81a102b6 0x6941cb8075080e 0x1cd40898157006a 0x1c4c0b088d108c6) (w 0x111c3ff87150df6 0x15a414f886900ca 0x91421487c10ade 0x64083816d0a6a)) (q (w 0x56e42181fa80cb 0x276427881c704e9 0x12ac147829105f2 0xddc26f84ea82c3) (w 0x1acc0b0818282db 0x1da0dec6e30353 0x1b0203bc2d305aa 0x27c1a841c7953a))) (q (q (w 0x1da0e9c58f0de2 0x1b8c35982050342 0x1c0c1b787150156 0x117c0698713036a) (w 0x6406580cd023e 0x71c03283e30e16 0x1c2c0e980cb019a 0x1bec06681c707c6)) (q (w 0x1de03281ad0196 0x1dc055c0190d59 0x33610884c280ef 0x34e2c384bf0bb9) (w 0x71e2b3866f12d1 0x97a061c0c30a6d 0x92410c803711b6 0x1fc0ad41db885e)))) (q (q (q (w 0x230401f82d305aa 0x1c1c08981a10e72 0x10bc1ec856f0e0a 0xdc104415b848a) (w 0x7be0b08704806f 0x176c1ec833b0b0e 0x13a0fac4070caa 0x9f20fdc79702e2)) (q (w 0x1b8c0b881fb046a 0x24425c81f503f7 0x15bc0898035085e 0x56c0fd41f5848a) (w 0x244089803503ea 0x64122842f0ade 0x56e03b86fb00ca 0x9142b780c30225))) (q (q (w 0x1bc2061c6f10e06 0x56c06141f58c62 0x1c4a061c0770df6 0x23ca0adc09102fa) (w 0x29240aa417d846a 0x1a740be81bd125a 0x176c38986b5006e 0x12e401a84070caa)) (q (w 0x1c2c04d80950122 0x9142b7811302b6 0xb541174037885e 0x1acc0c188c105a6) (w 0x97438a8aa30dc6 0xdc217870b0136 0x10bc2b7811302b6 0x1bec0328019048a))))) (q (q (q (q (w 0xafa01bc0c300ee 0x76c1318049004a 0xc5c39b86f10132 0x2441cb81dd011a) (w 0x9142b78113006a 0x1962148569085e 0x1c4c03283df0dc5 0x1940e9870a80cb)) (q (w 0x1dc00c80c3006e 0x10dc24240378df6 0xde055803680cb 0x1b8a026c04d0dc5) (w 0x16c1824077900a 0xc7c06a8062811b 0x1854303856f08a2 0x1c0a031c2450c3e))) (q (q (w 0x148c03d8063003a 0x5438580190e26 0x182a04ac70d006e 0x10429680ab8876) (w 0x1c2c210862b021a 0x18cc48540c3802a 0x105408d83d106ae 0x91430f84070ce6)) (q (w 0x356317866b0c6a 0x30c31984490cc5 0x181c31a80d50b3a 0xc7c122861f0c2a) (w 0x30a06ac0150e16 0xc7c23c835b0b3a 0x122a061c0150e16 0x12ac46880c301aa)))) (q (q (q (w 0x543858703063e 0x91430f86070e1a 0x45a061c4290ad2 0xc5c20d83b5006a) (w 0xc2c1bf81c481ab 0x17ac21d890a82b7 0x6f623286250be6 0x108408d83ef02b6)) (q (w 0x154408415b8956 0x3541d9805591a2 0xbfc032840c81ab 0x1e14278890108d6) (w 0xf3c06a83b90792 0x35625580150e16 0xebc1d9831700a9 0x71421d848480ab))) (q (q (w 0x1e1427883ed05fe 0x35420a80550772 0x1c2c25c815b06aa 0x19cc32a812b002a) (w 0x91430f856f080e 0x15625584290ad2 0x356232830d0c4d 0x6f426f837f09d5)) (q (w 0x1954210811b07de 0x91430f84070ce6 0x1d6428b84028237 0x352055c3cf0156) (w 0x3520adc43b0872 0x1d6408a83f5063a 0xd84055841502b6 0x123c38a811b06b2)))))) (q (q (q (q (q (w 0x2aac095870b00aa 0x101c33987a71516 0x12ac00a82450c2a 0x41c01b80190e26) (w 0x1c4c38680950186 0xdc0d686850032 0x1c2c21d83bc80ab 0x7c18a4095802a)) (q (w 0x31c03981930f0a 0x107c0108005086e 0xf3c0aa870306d2 0xb9451d81b508be) (w 0x1c2c094811f04de 0x2a2c1228615002a 0x32c08387a71556 0x7e389812b0212))) (q (q (w 0x299c27c83bb06d5 0x1c2c08b83fb0082 0x101c3398655002a 0x25412286150ade) (w 0x434016862a8043 0x2a2c09480210122 0x12ac095811f0f4e 0xc7c214856911a2)) (q (w 0x5438581070e26 0x18d425c848a8043 0xeec46586331146 0x116c1aa83a30036) (w 0x14b41fd8035079e 0x181c2b78129022e 0x1e9c54582450c2a 0xc7c214856911a2)))) (q (q (q (w 0xb608380150e16 0x18d42b2835f0915 0x131421c86330c42 0x26c23e862b0776) (w 0x120c010802d021a 0x1c2c381831f11a2 0x185430384070ce6 0x542148569048a)) (q (w 0x6437d801f0e26 0x15401b812b023e 0x25a416a893c8043 0x12401284ab0902) (w 0x45c1a78221044a 0x27c0ae8a3704ce 0x7403d86f10b1e 0x4c43858021072e))) (q (q (w 0x9142b784070ce6 0x1c4c00a84290b8a 0xdc02a86fb003e 0x7e00c86ad0032) (w 0x86142820f0611 0xcb2016c1771441 0x1d1c218843307ba 0x1064b8864e806f)) (q (w 0x9a2024c7a50e29 0x8c0af826b0a3a 0x1e2c2e580f50222 0x1ce4e182ac80ab) (w 0xdbc074805d0385 0x19e19e806680f7 0x48a055c23b0801 0x6cc37140c3806a))))) (q (q (q (q (w 0x3d60b886e281d3 0x1b8a02dc05b0dc5 0x59c371410982ea 0x15e02b86e2821b) (w 0x1b8a088c1f10dc5 0x5cc371411583ee 0x14602886e2822f 0x1b8a02ec05d0dc5)) (q (w 0x854371411f83da 0x56e10986e28263 0x4720aec9990dc5 0x20b4371411d83ba) (w 0x5a60b486e282cf 0x1b8a0b8c5cd0dc5 0x275437141738c76 0x64e4e386e282eb))) (q (q (w 0x1b8a0d6c6990dc5 0x272c37141b38f22 0x6f63f986e2836b 0x1b8a0e1c9fd0dc5) (w 0x270437141c5934e 0x76e41186e283a7 0x27920f6c67f0dc5 0x281c37141f183ba)) (q (w 0x7ee50c86e283ef 0x1b8a104c1dd1535 0x1f543714213889a 0x8860ee85ac842b) (w 0x1b8a112c65f0dc5 0x2694371422b9372 0x8ee48286e2845f 0x1b8a12ac7e50dc5)))) (q (q (q (w 0x77452942578f7e 0x98e26b86e284bf 0x1b8a137ca290dc5 0x22c4371427184e2) (w 0xa1645986e284eb 0x15ca153c6030dc5 0x274c37141dd83ba 0xabe33d86e28557)) (q (w 0x1b8a0b2c1650dc5 0x75c37142b18fda 0x7360e686e283af 0x1b8a15ac8eb0dc5) (w 0xd1c3714297852e 0xafe1a686e28577 0x1b8a16cc6570dc5 0x72437142e58d86))) (q (q (w 0x13e02786e28393 0x1b8a173c5830dc5 0x6bc371407b80f6 0x23604686e2835f) (w 0x27da174c0150e15 0x7c36942f18252 0xe1c0ab83e885e7 0xbe612485cb11ee)) (w 0xa2412e83df00ae 0x2fb8a72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,522480784801194034),(2,14161666199),(3,128657491681403),(4,972886933268275348),(8,129208119935007),(10,1761313),(12,15503671327),(14,13893034017),(15,1523743),(16,175925551767584),(21,549497984988176395),(22,127558852731063),(23,1040432129304018990),(24,71032915316054894205812850),(25,117661637238967),(27,8523382168583398432918),(28,6715326478644764999710),(29,128654806835287),(32,1058472920589451378),(35,10551893420373096783894),(36,11142887295272188502030),(37,113809185431598),(38,9731956782),(39,833264898251276334),(40,87420906364974),(41,126447528566823),(42,8782565639842110285384908540207126),(43,10671480878),(45,13892706350),(46,113810124955694),(48,36876185511348965170675729),(49,36876480713303938262753311),(50,119305199738936),(51,26901698881742490174849064),(52,13893034107),(54,70427492918818678030581896),(55,1396146123604959254),(56,134155586125875),(57,31435318328788985670197273),(58,1053944578527313966),(59,113811735838766),(60,549464995210190862),(61,8670956116772075593774),(64,4501415422235299274771),(67,15975272211790069760031),(68,11437801028664550637599),(70,118211393019950),(71,534854176828936409132123234440),(74,67075511492641),(80,3173083188253604069386),(83,15704932475),(85,9003029023752843591794),(86,175925887434799),(92,104580127104886313314869274),(93,71032915284526946693070962),(94,2474736254014832464897840439984166),(97,87971601793039),(102,468418345470001169),(103,684603774115110944),(104,1441251946517626912),(105,282281764828658194038567256096),(106,418880949934686236),(107,927808596601995295),(108,10551947481160811274251),(109,581901641457230741620535795826),(110,7932942225992777457819),(115,1007719),(116,129205167022126),(117,102815948423322),(118,1058466322847506447),(120,86445833302208075517870103),(121,1040449719677894679),(122,12282290222),(123,102815948431406),(124,121508115734677),(125,842268248410013742),(126,1058448728111824942),(128,50180425797706665224329715836525076522),(129,15503999022),(130,708172733762614003680923615263),(132,15503515694),(134,11342766126),(136,96768433111086),(137,1288047087694594062),(138,93469629595694),(139,127005875298350),(140,986400482003206258),(141,2474736254317063865758303480152090),(142,1058470170803519535),(143,97318255845422),(150,86871620321313),(151,247724369865023502),(152,97318121644078),(153,175925820104729),(154,10470162465),(155,10201727009),(158,968374535870193809),(160,93469830922286),(161,1441245343005392928),(165,837770146072125486),(166,222104838832168),(169,104580717454789895864901658),(173,97318390079534),(174,8375664079362954739758),(176,1657382943901327417),(178,8670811988390463815726),(179,8634058125027579256878),(180,1040428282355720238),(182,111234531396753235179749453),(184,87971601784878),(185,11812552750),(186,93469830946862),(190,824258247879999602),(191,1058472919314014322),(192,15704973435),(193,67073967775776),(194,1058448727105191982),(196,127008761372879),(199,15532676472404940611606),(200,12148154512),(201,8670987648019868377134),(202,1908873),(203,11806974655894640771104),(206,202325575196689),(207,127008761372718),(209,15503999127),(210,492763098289592440597059666605781991809039),(211,7342497225312352008643822783447050),(212,13577353135685798060064),(214,100617260572718),(215,129204227285038),(217,1058448727910498350),(218,118209782366254),(219,35364179619045444489150503),(220,127008761110678),(222,932332544376094766),(224,1360130521329647633),(225,101167351980078),(226,11812397102),(227,113643233369829099262279720),(228,118210050646062),(229,842273745968218226),(230,102816619421742),(231,130307833036971),(233,936862535235395630),(235,6752305562130656182318),(236,1035927980054601775),(237,842274846687969326),(238,648585420577562656),(241,1360113478899417126),(242,1360113478899417102),(243,1360113478899384334),(244,121510733004833),(245,109412029908202684592807978),(246,127008761110574),(247,111229661834619593056297017),(248,8707921672960638025775),(249,1058472919918108786),(250,10552357313124948500506),(251,113810863341614),(253,842268247806033966),(255,102816485294234),(256,97024819973841475170918422),(257,4501397397391429328922),(259,1058472920455176306),(260,8670987648569691291695),(262,846778493180615152771462119434),(265,6936818037214422122542),(266,127005405356078),(267,842273747042017394),(268,67073967644689),(269,31435871654542306642878486),(272,8633846428353745231919),(274,127558852730926),(276,11437499269896189689875),(277,1058449279075696686),(278,1697943923084935182),(279,1058448728715903022),(280,87421510402193),(281,118208171557009),(282,100617462112370),(283,102816485367922),(284,102816619585650),(285,129207784284206),(286,100067639189619),(287,70428452365695938834120819),(290,3506298),(291,945869731537051763),(292,3539066),(293,6287799533827022899667315317899304),(295,115461137539186),(296,1058448729051603058),(298,932341891298746414),(299,932333094467485742),(300,7969808679346279465096),(303,8633923006042299793455),(305,1062978719843835950),(306,1396146674501828646),(307,1396146674501828630),(308,1396146674501730326),(309,1396146124410372118),(310,4501361364196363853846),(311,968361341327908910),(312,6899906540715874902062),(313,4219253741612034072489199617171478),(314,716156463458951214),(316,981902930159788147),(322,87421510426670),(325,120409074057373),(326,118205755318287),(330,120410080534685),(331,129205166858286),(334,112711351361651),(335,3449203),(339,113811266019374),(341,96768365830190),(342,1540278906014588953),(343,1058455326389551150),(344,8634058125025700208686),(346,113811265994798),(347,8634062633025789968498),(348,36876480515125760428875798),(349,1058472918575620142),(350,8523287577596651708530),(351,8523238035801391841326),(353,819738703252815904),(364,127008761307182),(366,2250764014361208225820),(370,127005002817582),(371,87971601760302),(372,704545),(373,842273747176341672),(374,6936868843000473018281953585455155),(375,2914837791066583990303),(376,10671570977),(377,1523870),(378,16926990787607296603275286),(379,14508844018487257410486286),(380,351611847637563124382408491040),(381,716135566630379552),(384,986405979695562867),(385,175925887434800),(386,118211393020046),(388,175925618933792),(400,3173218325932796346439),(403,2474736248270737509586795371954207),(413,175925887361056),(418,127006882013353),(421,1040449721489907826),(423,126456051392551),(425,19261243439),(435,842274297670369430),(440,121510666289355),(441,8634062632476034154611),(445,269898132273184108093777444874),(446,1058472919313989746),(450,129208120172658),(451,67073967783968),(454,1040449723436286066),(457,1540279456911376406),(461,129206173147179),(463,202324166148144),(464,15503999119),(466,1504246261309063182),(468,549456748805799950),(469,1945599024791339022),(470,8080637785668265959539),(472,936862535235256395),(475,7600878280575960866848),(480,113252852031503),(481,120410953392282),(482,3099417838839076028432),(486,124258908258418),(492,4501361364196363853850),(493,6715326490744426070046),(495,100063745794080),(497,120410953375858),(499,117661972979827),(501,549469944556175382),(504,23878056036510077672480790),(507,549486986986405913),(510,83568722632727),(512,134155586650226),(515,3383418),(516,1053962173465280654),(517,129208120270962),(521,67077994643512),(522,549489738181656602),(527,1540279456911474710),(528,12765696388194831515674),(529,2213825479221526577166),(530,15705333875),(532,3440762),(533,3407994),(534,3473530),(535,549456748805832726),(542,134705409581170),(545,124808731189362),(546,2066251526631850164238),(549,16926990841650492131688462),(554,121510397894811),(560,8080619748727553458320),(561,1612351895698726950),(566,747734221765796391423100370962),(568,510079051633395754579089604622),(569,67074236219424),(570,517972787932512298),(571,846816880043695580120248672326),(573,10551929453568162258958),(578,67077122228280),(582,134704335839346),(584,15436898419),(585,1017928977057505394),(587,12027750056905287458855),(590,304564685535858085533243981838),(591,842273746773524594),(592,69823804902827259978784790),(593,124259244089458),(595,6125540256393235927987932551790632),(600,67077189337144),(601,1040433780786192499),(605,129207784399021),(606,13577357639833637969968),(607,15532671977602480005158),(609,468418345470132256),(611,67077122162736),(612,6936818046562150334579),(616,130305953980587),(621,1099002568590942322),(628,15705260155),(631,102816686727282),(639,36876443617134564010672160),(641,549502933931802674),(643,846779546565165170),(644,842274297670320242),(646,124257364779122),(648,1017933376915914866),(650,9039972078437486870642),(656,8117414156033902870561),(657,12483256435),(659,837756400364838942),(666,15704481907),(675,549497984988561450),(677,486447589735653418),(679,481918149437308975),(682,8782565635006407011434389515264029),(688,206723622551668),(689,27179237386),(691,224853617901608),(694,103916064104563),(695,3514655),(698,67074236284960),(699,20065697802),(701,842273747041992818),(703,11806970149549589790752),(704,67077189271600),(706,11142297321521979711530),(707,175925618925600),(708,175925887426592),(711,1491001),(715,549486988798509078),(716,218256548134952),(719,27716902971),(720,1616849446132883526),(722,102266795671609),(727,968389380955103382),(729,4501469454986541129742),(730,255041945181199821217651351566),(731,3547439),(732,1058473471284396146),(733,67074236284976),(734,1504281445681152014),(735,67073900675104),(736,3383607),(738,3449143),(741,3547447),(743,8744810645413869043827),(744,102816619053134),(745,2029367053930090143766),(747,2066251526631850197006),(748,16443400371),(753,3547457),(754,3187043),(755,378344154972962826),(758,842273197286178931),(765,36876480731300742438445082),(767,102816619290738),(768,109413957820530),(770,3481935),(771,3514703),(774,113260301246479),(775,819734305206403104),(776,3449175),(777,842273197487636595),(778,3514711),(779,4442347891425088145958004108550170),(780,990912328974418034),(783,3514715),(790,101713013243936),(792,10551929453568162258970),(793,222657078026316),(796,3383655),(798,14430126247),(802,113811735707807),(803,544750443698991235197847158899),(804,3481963),(805,102815075917981),(817,12618036865563303231567),(818,118211392823438),(822,15503843374),(824,8486321996112006078506),(826,986407080079573106),(832,8338910223695779127410),(834,14631256187),(837,67073900666912),(849,10470228001),(853,12215058489),(854,1884283),(856,963870386419859479),(857,67074236211232),(859,87421442465839),(863,968374537144442910),(866,3800421136337515970574),(867,14508844018487257410519054),(870,257522661221303457866307723295),(871,13355924648408021327914),(872,130872971697813208642543630),(876,1040434328931033134),(886,69518842685763405895426071),(895,522474735138103328),(903,13208386729563971575887),(913,15704481843),(915,3383599),(918,3383583),(922,1884265),(928,463919143889264672),(931,119311441690777),(935,202317387915281),(938,14497276047),(941,3088695),(942,3837386686476415598630),(945,202317387923503),(946,3481959),(949,252227420206399502),(950,2213825487468602114080),(958,977397681265098894),(959,128655411290235),(964,109412145684622),(965,3547423),(966,100616052662417),(970,166029410254886),(974,111829881547431942942285874),(975,12618090908207934595091),(976,100066161795102),(978,11142315338119512449038),(979,10604380193),(988,100066027577372),(989,13429720619805338624043),(990,102816283861146),(995,120410416455834),(996,3481903),(999,8634112154473641828406),(1000,2629943),(1001,1058466322848104590),(1003,130872972157180921396854798),(1004,4501253269008811212814),(1005,1053962173465026702),(1013,986391133402873998),(1023,128658296430691),(1024,1058470171944542378),(1025,116560246309013),(1028,3481969),(1033,1053962723422486682),(1037,102816753819802),(1040,102816753819818),(1042,2176963526717732093962),(1043,234211372563578890),(1052,1017933926738837618),(1053,2066247023032222793742),(1056,10671562897),(1058,13208332681418425950255),(1059,113810192195737),(1060,2914837791065912893462),(1062,1058466322848465038),(1063,37176535236211573042495520),(1065,130868396936808676827742222),(1071,101717040857255),(1073,977382834770772112),(1076,3416427),(1078,121510666354899),(1079,986391134678106271),(1080,170435509936178),(1093,129207314784410),(1095,1058466322915647686),(1102,108202698242195238399959087),(1107,549472143847866394),(1110,206715166064665),(1111,129207784661197),(1116,1396146124410445865),(1117,87421510402081),(1120,4501487471584208085018),(1124,4501523500381562552346),(1128,196819494387782),(1132,15571149026),(1140,13355924648405873582125),(1142,170427993702438),(1147,11437499272096421175334),(1148,10671587361),(1150,129206173704365),(1152,14832697501),(1159,972895730301067417),(1163,120409073909919),(1170,127008761258150),(1184,13355929156955920621615),(1185,127008090284215),(1192,986391685037899935),(1200,1062970472500002995),(1203,127008760987814),(1204,13873626945170107203636),(1205,113810125045910),(1211,113812741644303),(1216,968390482211307670),(1222,824246153520562329),(1223,1072104436920664117441204715567),(1224,824246703410585742),(1225,15638143153),(1230,1058472920723611790),(1241,120409073991837),(1243,7305658334849832984718),(1249,188573224206392),(1252,96768164479022),(1260,202317388111920),(1261,202317388111919),(1270,10201276503),(1271,14362542169),(1274,1053962173465305230),(1277,7600878300365559554063),(1279,13825605713),(1286,842273747646120104),(1291,120410080764061),(1293,1058466322848489614),(1298,12349530255),(1299,12685107368),(1303,118209849516198),(1304,8486430102296889712670),(1306,102816485359770),(1307,11437373169657520111647),(1308,8486430115490425069607),(1310,119860592730187),(1311,128655343706227),(1313,14630740083),(1314,968375087236645023),(1322,100065222270992),(1328,128658095661223),(1329,113261912113209),(1339,3763379014006881976359),(1346,127005942538399),(1348,15704998011),(1349,10604445729),(1352,9003065071243036688555),(1354,6973639401789924311054),(1358,120410617389210),(1359,824256598410469415),(1363,88521357631504),(1365,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbec029812905cd 0x23b414483eb0122 0x89c29c82490b96 0x34a17dc2f30df6) (w 0x57c255825d0b4a 0x66c0fe81e281a7 0x12ac12480bd0b6e 0xb4c0e340bd82be)) (q (w 0x15d4339820f0416 0x66e14484070b7e 0xbec389873501ce 0x121438940e78df6) (w 0x5c403d89ef0d0a 0xbcc0738129002a 0x3b4342407b8512 0x1a2c102876b0986))) (q (q (w 0xa2412e834f0e6a 0x178c18140ed80f6 0x1b0424d82d70c86 0xdbc10482950906) (w 0x1cd410280bd0d0a 0x3b41748713069e 0x12e412e828900f6 0x1ee37d82fb05e6)) (q (w 0x3364ff80cd0d39 0x1c2c35a89ef00e5 0x3b60b886b480e7 0x1cd418f817100e5) (w 0xba414487130e06 0x1ec0738129002a 0xacc42740e785e6 0x8140af80d30b0a)))) (q (q (q (w 0x1c4c2c385db0e4e 0xbec12e828907be 0x10ec2f340d381ce 0x27402185a10872) (w 0x86c24e889d0eba 0x1cd405e8205063e 0x1bec389834f0e06 0x97406982e90512)) (q (w 0x39c03d82fb0972 0x99428b807080f7 0x6ac03f857680e3 0x9941348025037e) (w 0x57c2d9858511ee 0x1b4a012c205015a 0xe1a03fc07b0022 0x14e42c7869d0422))) (q (q (w 0xbe205ec25d0df6 0x1b4c05e80510512 0x1ec00886fb0a72 0xb4c0bc824a80a3) (w 0x15d41c388f705aa 0x14e411382490b96 0x4a41fb80ec817b 0x34e29c822705d2)) (q (w 0x146028807f0df6 0x7842b180231191 0x23dc45c8853029a 0x172c04e82d505a6) (w 0x9241f582e90b76 0x149c0c18205044e 0x1fe12e87a10d96 0x1bec29c868b00a1))))) (q (q (q (q (w 0xbf40f0885281cf 0x22ec06588a71192 0x172c048809d11ee 0x89c174824907d6) (w 0x14403f86fb0a72 0xa24073807b0022 0x1fe205810280a3 0x1db2073c05100f6)) (q (w 0x81442782a90566 0xc5449281570d16 0x39c20580bb115e 0x1bec12e807b00a2) (w 0x1a1434540ed8512 0x1c2076c0e701da 0x1c612484130b96 0x12c40ab84a90b71))) (q (q (w 0x2362038c40b00e2 0x5520bcc40b032a 0x96442f4187830e 0x4436980a3018e) (w 0x1440bc80ed0252 0x2aa008c25d00f6 0x5440a781f10a2a 0x39c205801112ce)) (q (w 0x4612e807b00a2 0xdb405d83310629 0x1284038811d0d0a 0x4435a83fd13de) (w 0x39c20582e90512 0x1ec07680150082 0x13b2008c05104ba 0xa2405e4041840a)))) (q (q (q (w 0x14617d86fb092a 0x34c17d80190da5 0xe2028c0510df6 0x28fc17d80510032) (w 0x161a00cc25d0022 0x97420385db0b4a 0x1c60088a3f00a2 0x48a03dc2050afd)) (q (w 0x3443dc80350276 0x176c10285870f4a 0xb5c12485b7080e 0x17ec065825d0d66) (w 0x101c2ed825d00f6 0x640088a3f00a2 0xffc1f3401980e2 0x1c62378a9d01fe))) (q (q (w 0xb5404e8159104d 0x8c15c879505a6 0x1240d085fb0a9e 0x92411385b70e2a) (w 0x8141748011147e 0x6600c80510df6 0xe92011c0b10695 0x1d3c01e83bf0982)) (q (w 0x1cd40cd40518382 0x158204ec0190df6 0xfac10f84010a2e 0x19cc24780190512) (w 0x4940488011080e 0x7c369812900ae 0x19c204ec09d04ba 0x2740d0825d040a)))))) (q (q (q (q (q (w 0x2a2400887150df6 0x85434e409d8022 0x2742df81f90422 0x42403a40ab8d16) (w 0x4404e86d300ae 0x12244744075803e 0x164c2ca85e50b32 0x18cc106837a8177)) (q (w 0x12b424b84df004e 0x12244b489410996 0x53431b85f90cde 0x91430a86730ace) (w 0x8143d2842b10d2 0x16dc0d0879502b2 0x2b416a82d30492 0x9e20385db0512))) (q (q (w 0x2ec41283f70271 0xb5401380510086 0x1e940ac82d705a6 0xa241028795015a) (w 0x19542ed82e9092a 0x181c12485b7080e 0x6842158869048a 0x7c37d80750e2a)) (q (w 0x440558019013a 0x52a008c0111512 0x4417986f1015e 0x7e00886f08033) (w 0x3d403b81d703ed 0x4417986f1015e 0x10e21282d8804f 0x1c4a03ac04b1391)))) (q (q (q (w 0x1de20386550352 0x7c03480270972 0x1c6204ec01f003a 0x2ae20386550352) (w 0x2ee0c18a9f0f29 0x2f638989ef019d 0x684460821f0175 0x2ac12485b70df6)) (q (w 0x2bc4b580cb015e 0x1a404e802705e6 0x27600f801d003e 0x1042c083810f75) (w 0x194424385010a4a 0x129c2b382a50c6e 0xa4432a85b7053e 0x92421482d305aa))) (q (q (w 0x8143598183080e 0x16dc16981008083 0x81412486b30306 0x12cc0f9809c8157) (w 0x2ee00f82f3013a 0x4438a81a10155 0x125401386fb0157 0x7c03480bb013a)) (q (w 0x1bc40948644804f 0x9e00882f3004e 0x9d202cc0590cc9 0x22b435a409d814a) (w 0x1cd434e809d13da 0x1f5c1d5409d833a 0x291455386c08177 0x1f5c13f82d7007a))))) (q (q (q (q (w 0x81412481830d66 0xf405d40cf8166 0x81438189ff0d3a 0x263c0b080408177) (w 0xa4c35a80a50276 0x60c12482050de2 0xb5c360859f0caa 0x6437d85230d66)) (q (w 0xba00cc2f30022 0x8d4027402f80ae 0x2bc02b81c304fa 0x6400f82f301ea) (w 0x10620581b8803f 0x9bc36081330d69 0x27434e870b027a 0x20242f18673033a))) (q (q (w 0x1bc42168249080e 0x9c38186fb0022 0x1d0204ec2f30d5a 0x19d42d7843704fe) (w 0x210405d40d387c6 0x34c38580bd063e 0x1bc417980270e06 0x27438980190022)) (q (w 0x27fc09f898e8177 0x1dc2638249017a 0xbcc05d8685019e 0x1c0c37d80110de2) (w 0x1c4c04e8205004e 0x2cc05280bc8177 0x4437882f30176 0x2a24055409d813a)))) (q (q (q (w 0x7c04e84950df6 0x4402086f0803f 0x1bc404e801f015e 0x6617980190022) (w 0x1bdc34b80510df9 0x4a43c6401f804e 0x4400c86f105e6 0x15c35b86c48083)) (q (w 0x1c4c4ff8991006a 0x4a40138703026e 0x4400c86f105d2 0x7a013c2f30082) (w 0x20243e486050092 0x3c102842d06fa 0xd434284b302ee 0x2944c880e1005e))) (q (q (w 0x4a409a8137131a 0xbcc00880190de2 0x4da008c041004e 0x4200cc1290f1a) (w 0x163c0cb401f8546 0x176c07489b31556 0x9e3568011080e 0x65c14b827f06cd)) (q (w 0x8ec4ec865d0bc6 0x44248826309ba 0x26cc0fc8aab0e26 0x9c07480f50222) (w 0x594513402f8022 0x3a4013802f0a0e 0x173c2a640278022 0x11bc54e87c70bb2))))))) (q (q (q (q (q (q (w 0x4407182e30516 0x146419e8320805f 0x1214043816d11a2 0x163c39a87ff0ac2) (w 0x1bc436987130e2a 0x101c3398655072e 0x92421686490eca 0x2582020c0270a6a)) (q (w 0xa2c2378a9d09a2 0x4407182e3142e 0x146416d80668093 0x12140b684990a36) (w 0x1ffc2b080210b12 0x1bc4389858f0e6a 0x10438a80490d82 0x101c33986550bb6))) (q (q (w 0x14d421686490eca 0xbc0244041804e 0xbe01380411556 0x176c020c58f0285) (w 0x14629a8aab080e 0xbc4d98aab0081 0x9c29a84070bb6 0x8dc008402f8022)) (q (w 0x19e16f80108083 0x4204ec1b10021 0x38c00840ab81d2 0x2f607280108177) (w 0x42067c2c70021 0xb2400840d381be 0x386166801081bf 0x42071c2cb0021)))) (q (q (q (w 0xb3c00840e585c6 0x3a600f81aa81cf 0x42076c2390021 0xb0400840f581ee) (w 0x3fe170801081ef 0x42080c2c50021 0x127c008411d8926 0x4de0ae80108267)) (q (w 0x4209cc9510021 0x64c008413b8992 0x52e0d98010827b 0x4207dc0fb0021) (w 0x206c008414d9366 0x5464108010829f 0x420aeca0d0021 0x1424008416d8a0e))) (q (q (w 0x66e51a80108327 0x420cec50d0021 0x7c16e41a183b6 0x6ae51380108353) (w 0x420d8c1fb0021 0x15ec00841b38426 0x70e11580108373 0x420e3c22f0021)) (q (w 0x245c00840dd81ba 0x76e12f801083af 0x420f1c01f09fd 0x3f400841f184c6) (w 0x65e0cb801081fb 0x420f9c2710021 0xa2c00841fb8ba2 0x82625d801083fb))))) (q (q (q (q (w 0x42106c01f0aa9 0x17b400841cb8396 0x8462ff8010841f 0x42109c6010021) (w 0xaf400842278c26 0x8be3bf80108457 0x4211ac4ef0021 0x5940084237855e)) (q (w 0x7360e6801082cb 0x4211cc6810021 0xa5c00840338066 0x92e15d80108477) (w 0x4212fc2bf0021 0xeb400841ff83fe 0x946128801084c7 0x42137c64b0021))) (q (q (w 0x191c008427190de 0x7260e4801084eb 0x4213ec6d90021 0x1fac0084217842e) (w 0x6160c280108517 0x42148c01f064d 0x41400840eb81d6 0xa561758010820b)) (q (w 0x420d3c01f034d 0x7c02a40118f7a 0x3ec0a08154803f 0x12342a6405583fe) (w 0x11bc3e38a9d039e 0x73e05d80e503fa 0xa5e26d85430c31 0x145c10684db0e15)))) (q (q (q (w 0x1bc42c785610d82 0x9240e7848f041b 0xbc36984070ce6 0x23c05b42a3804e) (w 0xc4419580170efa 0x62c0c68119028a 0x4343e382970262 0x554067805b054e)) (q (w 0x73c151822f014e 0x3d40178027091e 0x1b4c339820c811f 0xaaa05bc4070492) (w 0x1ab405b41198262 0xbc0478049016f 0x2da047c027091e 0xbc013848f029a))) (q (q (w 0x73c0a6408f811e 0x23c01780271556 0x23c0248aaa805f 0x534555402f805e) (w 0xca017c08f005e 0xa4c032408d811a 0xac04880a10866 0x69408983a900fa)) (q (w 0x23440ab870b062e 0x1cd43ff84630e1e 0x1b4c38987030e2a 0x10b43c587650c92) (w 0xae0c0825d0492 0x1c2c33181ad13d9 0xf3c12286150e26 0x7ec076811d1072)))))) (q (q (q (q (q (w 0x604247808d0056 0x2aaa015c027005e 0x234381406583fa 0x1c5403280ed0e1e) (w 0x1c4c174842d0eca 0x9c01781810056 0xae2c78574804f 0xbe0e1854903e1)) (q (w 0x1f6c15a40658922 0x9c032805b80b6 0x11dc21b800880fb 0xcd411e870b04a6) (w 0x11cc13f82d101c6 0x18542f182c30612 0x7e45218249048a 0x1f408f8409062e))) (q (q (w 0x9d2004c02700ca 0x4a455580e51202 0x1f408f89f50012 0x142004c02700ca) (w 0x19400480e101ca 0x1c4c0f5870c8013 0x19240cc87150e06 0x2409e8a43085a)) (q (w 0x2610780270922 0x1e9c07281190365 0x7e403a40519556 0x78c1c3869d02ae) (w 0x1b4c2c784e90432 0x14401380ab0de2 0x4340aa40658012 0x7fc07081f701fe)))) (q (q (q (w 0x934413406580ca 0xac06c80810042 0x9243c585e30de2 0x19cc2b0805100eb) (w 0x13a42a5840709c2 0x1c0c38a870d147a 0x9c0cc80ab0da6 0x332004c0650012)) (q (w 0x5542c7873502ea 0x38407280ff1556 0x26032800903fe 0x37a028c5bf0d91) (w 0x3f431e81ab0886 0x41401a870b0296 0x3c2032c0ab0226 0x32c124842f0f16))) (q (q (w 0x2435686d30de2 0x8ec0a880c080fb 0x10dc12c408f8156 0x13a420484850026) (w 0x4640aa808b011e 0x163c02581b10036 0x4a45458aab0f4e 0x6e013871300fa)) (q (w 0x163c39685db032d 0x32c09e849100ca 0x82c03a404b8de2 0x178c33983090ac2) (w 0x28f412484070b1e 0x1c0c386871509d2 0x1040aa404b8096 0x6bc07e80df0922))))) (q (q (q (q (w 0x46a032c0ab027a 0x1c542748a3d00c6 0x4ac072804d00ca 0x1b4c0658aab0f4e) (w 0xba4381870d0e26 0x1b4c39a801b0096 0x4f2004c0270012 0x1704438401b8922)) (q (w 0x37c2ed821f03ee 0x22025c2890286 0x124409e8065811a 0x6ac0b64075804e) (w 0x24055807502ca 0x20406c81a680eb 0x28f4381806305d2 0x1c4c38687150ffe))) (q (q (w 0x10b43c586490da6 0x1d400380650492 0x8e2003c009004e 0x123c00380ed036a) (w 0x1e004802700ea 0x11d2004c0bd005d 0x98c09c83550332 0x1c4c38a802b05a2)) (q (w 0x12440e480090a6a 0x95c1b94027800e 0x2f400480270252 0x2600381c90922) (w 0x8ec10e806b0249 0x75411b80fd03a6 0x7c400d825500ba 0x1bc200dc4910156)))) (q (q (q (w 0x290c02d81f90b7e 0x9e00380090036 0xc7c3ce83d705d9 0x1c3438a802b8e06) (w 0x184414f86f10e26 0x290c38580270852 0x1c0e480090036 0x1743c48166804f)) (q (w 0x1c4c015870c805f 0xbc2148611053e 0x9c38a81290de2 0x1c2c0048a430036) (w 0x612004c0070392 0x4c4230401b80ae 0x1040aa81c5050a 0x6f407d8005079a))) (q (q (w 0x6c247805d04ae 0x6e0038009017a 0x1cd4066884100e5 0x1c4c2c78703063e) (w 0x724385801b0de2 0x15c091401b800e 0x1c05e801b0252 0x5040d5804a8037)) (q (w 0x2ac00386f100ba 0x23f41b8854c804f 0x10421e815509ce 0x15c07e81ab01be) (w 0x2ac0b98027027a 0x9e00d8009000e 0x6f424780cf0a21 0xac40b381c90026)))))))) (q (q (q (q (q (q (q (w 0x1c004801b004e 0xab442086b48013 0x91403086150d3a 0x13a4381858f063e) (w 0x1bc4389870d0e2a 0x6c00381c90e16 0x1a8a004c0270012 0x6e094826f02e2)) (q (w 0x1a004c0070012 0x66a003c009039a 0x4640aa40098082 0x664070402781ea) (w 0x4c40ad815c8057 0xf5c04f8596805f 0x12e385870d0de2 0x1a021c043000d))) (q (q (w 0x44555405b8cda 0x29c013860e8023 0x66c07182d1038e 0x1860fc821480bb) (w 0x46073801100b9 0x1bc2021c0ab0085 0x40c003405d8112 0x1960558063884a)) (q (w 0xe3419c83450389 0x1bc42c7808680d7 0x13a438583db0492 0x204c03587a700e7) (w 0x19b408180270886 0x3dc03280410366 0x9e00880070156 0x9c0754065841e)))) (q (q (q (w 0x5a4007834480d7 0x104035815500aa 0x9c00380650022 0x9142b781f48023) (w 0x18402840278e16 0x67c013804187b6 0x29c21280cb000e 0x9e0558011019e)) (q (w 0x54c028c0bb1555 0x91430f82e90196 0x33c05380270086 0x5a013c0ab0022) (w 0x15bc0488113006a 0x6540208245085e 0x32c08482250672 0x2ac00880cf014e))) (q (q (w 0x80c3694017800e 0x32c00b870b0de2 0x2ac00880cf014e 0x1b3c2418510802f) (w 0x5438a870d0e06 0x66402d842d0c92 0x4402880cf014e 0x5e0558027002e)) (q (w 0x5cc11383450439 0x42408a800f0496 0x9e0318007002e 0x1ac44f7822d0a61) (w 0x3e40a280c90d56 0x1fc2a6807308de 0x7543aa80df087a 0xa6c254899303a2))))) (q (q (q (q (w 0x6441a284a502aa 0xd4026800f0006 0x4240818173022a 0x1c01380170022) (w 0xa6c4c980c68023 0x4b40c88345094a 0x134005800f0006 0x4a40b98109022a)) (q (w 0x2e00b80070022 0x3840e881a11449 0x10940a580ab0222 0x1c005811703da) (w 0x129425484c28023 0x3c13f87a713fe 0x7dc00881f304f6 0x44412f81f9005e))) (q (q (w 0x45c21280ab0296 0x3e003800b03da 0x64c0a78211009d 0xc3c5484011822e) (w 0x93c12d84b708aa 0x84c027822b094a 0x6d400881010422 0x102c076819304be)) (q (w 0x2c08b81ed001e 0x4c1a2400b800e 0x15c0818127026e 0x2c00380f502aa) (w 0x3e005800705ca 0x1c007827d0011 0x3d417240098016 0x151a007c00b000e)))) (q (q (q (w 0xb9c094857f147a 0x2f40aa83450026 0x4dc0fc84830332 0x101c2ed810300ae) (w 0xb9406780a70cda 0x24007827d00fe 0x342007c00b000e 0x101c2ed81f90036)) (q (w 0x33c05381911082 0x40c02b813700fe 0x1c13e800f05ca 0x1c0a003c00b0012) (w 0x7340034009874a 0x1ab435980078016 0x2e16880e51556 0x2e005823d01c5))) (q (q (w 0x1c14480530ed5 0x1c4c2c78024801f 0x1f242e286f1000e 0x101c21684290bb6) (w 0x13f431c88448023 0x57c2c3884f0bb6 0x88c14082648027 0x2aac0728070802f)) (q (w 0x1a00dc0150252 0x1a2c003402587be 0x1acc0b08586804f 0x176c25c80270de6) (w 0xbe00384070caa 0xc5c1dc83b10a8d 0x118c46884c703c2 0x10601a842d0eca)))))) (q (q (q (q (q (w 0x1bd403c820513f6 0x1a2c37986c90f9e 0x792017c007005e 0x8a2021c42d0f92) (w 0x1f4c382404d8132 0x3c0038035008a 0xa24184404f8daa 0x57c0f387270bb6)) (q (w 0x1f4c3814053800e 0x290c0298035008a 0x1daa029c0070a6a 0x156003815f0f42) (w 0x1c2c51887a10025 0x15401a828d0fa6 0x14d4027800700a6 0x1a009c02f1486))) (q (q (w 0x4e3788013040a 0x2aaa017c4b90021 0xbc52181e904ea 0x4c094800b00ce) (w 0x57c23180108017 0x14d421687650e26 0x2e00386f10016 0x84140826108d9)) (q (w 0x176c2c3833b040a 0x26421687c9080e 0x32c0038011885e 0x81436340138016) (w 0x1c40081990196 0x1c2c18b8616805f 0xd4146884d1436 0x32c248836f005e)))) (q (q (q (w 0x8140f3402f9486 0x5c026846c809f 0x28e419d82050042 0x1f242ed800f008a) (w 0x162c2c6872d0b8a 0x32c003870b0c62 0x5e0058013005e 0x4c00b828d001d)) (q (w 0x9a007c6f10da6 0x102009c00f0a6a 0x1bd437987cf040a 0x32c08983d90dd6) (w 0x1c124878b0016 0x4c364800f0a6a 0x84102846c8017 0x16dc20385db0d66))) (q (q (w 0x9ac13482410492 0x3e12485cb009a 0x101c32a839f04e5 0x88c14183ea8027) (w 0x564087803f104e 0xcf40db4017800e 0xfac20f850307e6 0x5c04180850f3e)) (q (w 0x78400984e109be 0x91430a800f03be 0x624385810f000e 0x2c29a8011084a) (w 0x1141db400f800e 0x3c03d40118a6a 0x101c2ed80070022 0x16dc027400f8a6a))))) (q (q (q (q (w 0x161a008c0070492 0x101c2ed801104c2 0x4e00380118752 0x3c003853500f1) (w 0x1bc429a80070072 0x7941cd8762801f 0x176c2ef87271012 0x222c01b4017840a)) (q (w 0x1ad414e80368043 0x24404982ef0332 0x1c41d8a43000e 0x82017c0130512) (w 0x11c435780cb0122 0x814531812f0bae 0x4c5218007005e 0x4e005800f0da6))) (q (q (w 0x1cb4010c5db0b0d 0x1c2c017c28908f6 0xf0400386d30026 0xc22009c0070da6) (w 0xee42c78205002e 0x5e199836f111e 0x4600b8a430021 0x1c008828d0d15)) (q (w 0x4c369800b001e 0x1c2c01786d28023 0x1a2a008c0070022 0x4401a899d1486) (w 0x4c005800f000e 0xa3c0df8a768017 0x111421182f702f6 0x524074400f87e2)))) (q (q (q (w 0x158c2d385ab02c6 0xbbc3b585d70052 0x2c3784011840a 0x250c11f802c8017) (w 0x4e3858177016a 0x4200bc0490299 0x24404d827b04fe 0x1834102800f02ee)) (q (w 0x12e412e80070e06 0x3e0058013092a 0x9b2008c0d7000d 0x4e02282490da2) (w 0x1ab4007c00f0da5 0x195400981ee8053 0x101c0c186b3040a 0x2c25c80070052))) (q (q (w 0x42007c6d3001e 0x3e369800f0a6a 0xcc182800d145d 0x1a4003818304fe) (w 0x6a005c00b001e 0x6a2007c00b00a2 0x88c0ac8043037e 0xd5c1fa80d48023)) (q (w 0x87c21084150002 0x39407080df0196 0x2541eb82450c3e 0x183410280430332) (w 0x290c55587030e1a 0x2c007812b05d2 0x25dc2104001800e 0x4e122861f0fb2))))))) (q (q (q (q (q (q (w 0x28dc056810b0021 0x814144801300ba 0x12c2f185cb062e 0x3bc52180150492) (w 0x27c38683d71556 0x1c00e82e90de2 0x1b4c000800f0016 0x9c454a80e28003)) (q (w 0x3e17880008017 0x312008c0d311f1 0x1d1c2b688030276 0xf0c0058003028e) (w 0x49c09080171116 0x1c0588233051a 0x63a001c5350002 0x49c420809113da))) (q (q (w 0x7940e080350d3a 0x161c2ed85dd0e4e 0x1c2c381858f0de2 0x1c1ef82050006) (w 0xe000820f0332 0xc005ca4307bd 0x1aac0c14003800e 0x25ac00280a3048e)) (q (w 0xe00080070006 0x1c00180bd0015 0x5c43140038002 0x290c0068755145e) (w 0xb440cc8138800b 0x178c2db833b03ca 0x2c30480088017 0x290c002830106aa)))) (q (q (q (w 0xd4118812112d6 0xaa002c0af024e 0x140ee804305a2 0x8c44ff8205006a) (w 0x1c057812712d6 0x372002c0030002 0x2605e8a430c5a 0x2a1438580b900ed)) (q (w 0x9141c3861f04fe 0x32c00382050012 0x1405e80031486 0x9e401940098002) (w 0xc00280bd0012 0x4400740038002 0x1aba000c0010006 0x1bc2001ca3900de))) (q (q (w 0x1ab41ef40058896 0x2a2c00383850013 0x270c1c9400d8002 0x16e41be84a9062e) (w 0x674104815502de 0x1ac44f781d90816 0x4003800d0e16 0x114001400d8d56)) (q (w 0x176c22285c113f6 0x8d2001c587040a 0x32c0dc400f84fe 0x11417785d70332) (w 0x81400081fb0da6 0x46000800f000e 0x32c0e540139516 0x1c02381130122))))) (q (q (q (q (w 0x1c022800103f6 0x3200bc00103f6 0xa1c375400d8026 0x2124003401b8d5e) (w 0xedc1008586803b 0x1b4c003801d0dd6 0x3cc1ef40298002 0x1aac0008007003a)) (q (w 0x60c39185d28057 0x1bac00d8093005b 0xae003802b0d5e 0xb200ec6ab0039) (w 0x7435786eb0036 0x1c006802b0d62 0x1bb43b5401d9516 0x1c022801d0006))) (q (q (w 0xe3788a8b0d56 0x32c12482b709d1 0x6c04982f5003e 0x1abc3758a390e0a) (w 0x1c00680010006 0x12001c01d1516 0x9b4355803b043e 0x1ac43858007008a)) (q (w 0x2a2c00680030e06 0x1a8a001c0130da6 0x34c178400584de 0x2bc0e5400d8d46) (w 0xe12009c001017a 0x1cd425f401b8002 0x1c378834f0e26 0x177400d801d8002)))) (q (q (q (w 0x1aac00380150b0e 0x144406780308057 0xe840d1828b024e 0x764017c0010816) (w 0xac3858003000e 0xc604b802c8057 0xb2019c6b50de2 0x1ad4378838701e6)) (q (w 0x1c10280150002 0x74355802b006f 0x1c00a85870bba 0x3401940398d56) (w 0xac35580390e16 0x8a006c003000e 0x4c00140238002 0x6643ca4013801a))) (q (q (w 0x5ac2ed82950e4e 0x1afc099858702ae 0x3b408380070166 0x1532015c00104a2) (w 0x96c12784cf10da 0x5ac15082950356 0x8e4057813304ee 0x3b400182510056)) (q (w 0x4e0098001001a 0x4c0c0800f0305 0x64000800d000e 0x1772001c00d0006) (w 0x814068800d803a 0xe5c0fd8007040e 0x1c2a007c0010006 0xcdc0bf401383b2)))))) (q (q (q (q (q (w 0x102c0ce820902aa 0x4c00340198002 0x64000839703f6 0xda007c00f0006) (w 0xc1cb81fb0d56 0x922009c00f0002 0x244133401d803e 0x1bc41f185c11302)) (q (w 0x29c27485db043e 0x1aac00381830b0e 0x4001839703f6 0x3c009848f0946) (w 0x170401040138002 0xa4401d821f04ce 0x1a9a00fc0070002 0x1c2c378801f005a))) (q (q (w 0x1aac00780070d62 0xc1cb81fb0026 0x164007ca8b0002 0x8c0c140138006) (w 0xc4003401f800e 0x1aac00c801f0e16 0xe5c0fd800f0de2 0x7e35a80010006)) (q (w 0x762010c0bd12d5 0x4c3858007003e 0x4001839703f6 0x4a4002800e8007) (w 0x7400340038006 0xa2401440058002 0x1c2c00c86d3013e 0x161a007c6f10036)))) (q (q (q (w 0x3c0038289001a 0x9a2006c0110de2 0x36a007c5310eb6 0xc2dc83a100da) (w 0x5540b780010816 0x102c0bc8209033a 0x3455587a70252 0xe041e240118002)) (q (w 0x10e440489db09e2 0x3c366831d0b8e 0xd3c39a821b04d2 0xa2410280110e26) (w 0x1bc43d3805f013e 0x1b4c003800d05d2 0x460548002801f 0x4cc13b817d030d))) (q (q (w 0x3b410b809d0022 0x2aac00780030002 0x1f44133400d801a 0xd2c385400f8612) (w 0x8140078091013e 0x1c053821f0b1e 0x4e003868b0002 0x4a00ec4e9004d)) (q (w 0x1bfa009c6f1001a 0x136c28b87350b1e 0x34003848f0002 0x87c427401f8026) (w 0xd3c2c78005014e 0x7c385809f0e26 0x1bc4009800d000e 0x14006801c800b))))) (q (q (q (q (w 0x5a002c6d30de2 0x140c0800706a6 0x532002c6d3001a 0x4e23785210442) (w 0x14ec072870d0176 0x3438a8aab000e 0x4a00bc0050f4e 0x1e9c006800701ca)) (q (w 0x4e0028aab0176 0x90c0d481bb03b5 0x101c2ed8007015a 0x17451b8159043e) (w 0x2aac07780e50512 0x1c00b84290b8a 0x1417486f1001a 0x84c4db40178da6))) (q (q (w 0x144453080110422 0x5400680030026 0x1400b80ed0f4e 0x6c01740058002) (w 0x16f2006c0050032 0x182432e8715097a 0x3a005c2050016 0xa2c34a8a550122)) (q (w 0x87c0058035007a 0x27fc3818205014e 0xc00381d7027e 0x82005c005001a) (w 0x14001800b0146 0x2e012800d09d2 0x3600288410005 0x4d2007c129108d)))) (q (q (w 0x2c094826f1082 0x1a005c0050006 0x30a004c00b0012 0x1c0c4ff85b501a6) (w 0x343898205026a 0x4a417486f1001e 0x1400180070012 0x94424740078016)) (q (w 0x264405f890f0472 0x554108821302ee 0x9dc0be80bd0532 0x3b405281330396) (w 0xc0008005000e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h48 h55 h59 h67 h95 h97 h112 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u56 Z1189 56),(R u98 Z2154 98),Z3680⟩,⟨(R u1 Z421 1),(R u32 Z1395 32),(R u63 Z2402 63),Z3875⟩,⟨Z721,(R u32 Z1627 32),(R Z2934 u59 59),Z4104⟩,⟨(R u18 Z984 18),(R u34 Z1917 34),Z3439,(R u18 Z984 18)⟩⟩,⟨⟨Z184,Z1236,(R Z2193 u59 59),Z3741⟩,⟨(R Z536 u3 3),(R (R Z1446 u96 96) u124 124),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1768 u3 3) u33 33),(R u126 Z2998 126),(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,Z1976,Z3496,Z1038⟩⟩,⟨⟨Z315,(R u18 Z1290 18),Z2258,Z3791⟩,⟨Z612,Z1478,Z2710,(R (R Z3952 u48 48) u112 112)⟩,⟨Z814,(R u34 Z1815 34),(R u128 (R u126 Z3214 126) 128),Z814⟩,⟨(R u18 Z1083 18),(R u56 Z2027 56),Z3572,(R u18 Z1083 18)⟩⟩,⟨⟨Z362,Z1349,(R (R Z2328 u111 111) u125 125),Z3835⟩,⟨Z648,(R u126 Z1535 126),(R u56 Z2757 56),Z4024⟩,⟨(R (R Z940 u3 3) u17 17),Z1872,Z3324,(R (R Z940 u3 3) u17 17)⟩,⟨Z1141,Z2096,Z3618,Z1141⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u32 Z1196 32),(R u98 Z2161 98),Z3688⟩,⟨(R Z484 u2 2),(R u60 (R u32 Z1401 32) 60),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3883⟩,⟨Z725,(R (R u32 Z1631 32) u64 64),Z2947,Z4114⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3462,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2200,Z3749⟩,⟨(R u67 Z546 67),Z1454,Z2647,Z3922⟩,⟨Z777,Z1778,(R u60 Z3091 60),Z777⟩,⟨(R Z1046 u17 17),(R Z1984 u55 55),Z3521,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z323 u3 3),(R u18 Z1302 18),Z2281,Z3806⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),(R Z2724 u55 55),Z3964⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),(R u128 (R u126 Z3218 126) 128),(R u18 Z890 18)⟩,⟨(R u82 Z1103 82),Z2044,Z3578,(R u82 Z1103 82)⟩⟩,⟨⟨Z395,(R Z1366 u59 59),Z2362,Z3845⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 (R u32 Z1557 32) 63),(R (R Z2802 u114 114) u120 120),Z4034⟩,⟨Z950,Z1880,Z3331,Z950⟩,⟨(R Z1155 u55 55),(R (R Z2115 u73 73) u97 97),Z3633,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u56 (R u32 Z1202 32) 56),Z2174,Z3719⟩,⟨Z512,(R u60 (R u32 Z1412 32) 60),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3896⟩,⟨Z747,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z4128⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3467,(R u82 Z1010 82)⟩⟩,⟨⟨Z288,(R Z1260 u17 17),(R (R Z2219 u111 111) u123 123),Z3769⟩,⟨(R u67 Z556 67),Z1464,Z2683,Z3929⟩,⟨(R u32 Z785 32),(R u67 Z1782 67),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u32 Z785 32)⟩,⟨Z1058,(R Z2006 u111 111),Z3539,Z1058⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2302,Z3817⟩,⟨Z628,Z1500,Z2736,Z3971⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u63 Z3240 63),(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),Z2065,Z3593,(R u82 Z1113 82)⟩⟩,⟨⟨Z402,Z1381,(R u126 Z2374 126),Z3854⟩,⟨Z677,(R u63 Z1569 63),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u67 Z960 67),(R (R Z1900 u69 69) u97 97),Z3339,(R u67 Z960 67)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3641,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z1232 u96 96) u120 120),Z2183,Z3735⟩,⟨Z524,Z1428,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z752,Z1751,(R u60 Z2968 60),Z4153⟩,⟨Z1023,Z1965,Z3489,Z1023⟩⟩,⟨⟨Z308,Z1274,(R u60 Z2226 60),Z3784⟩,⟨Z588,Z1469,Z2700,Z3935⟩,⟨(R Z799 u48 48),(R u67 Z1792 67),(R u63 Z3137 63),(R Z799 u48 48)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2011,Z3553,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1328 82),Z2320,Z3829⟩,⟨Z633,(R u32 Z1512 32),(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨Z922,Z1860,Z3318,Z922⟩,⟨(R u82 Z1121 82),Z2077,Z3613,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1391 u123 123),(R u63 Z2396 63),Z3862⟩,⟨Z704,(R u32 Z1617 32),Z2920,Z4055⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3385,(R u18 Z971 18)⟩,⟨Z1182,(R u98 Z2145 98),Z3651,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1190 32),(R u98 Z2157 98),Z3683⟩,⟨(R u1 Z423 1),(R u60 Z1398 60),Z2488,Z3880⟩,⟨Z722,(R (R u32 Z1628 32) u64 64),(R Z2935 u59 59),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3446,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1239,(R Z2195 u59 59),Z3742⟩,⟨(R u67 Z543 67),Z1447,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1769 u3 3) u33 33),(R (R Z3015 u114 114) u124 124),(R (R Z774 u95 95) u111 111)⟩,⟨Z1039,(R Z1979 u55 55),Z3498,Z1039⟩⟩,⟨⟨Z316,(R u18 Z1293 18),(R (R Z2270 u112 112) u124 124),Z3792⟩,⟨Z613,Z1479,Z2719,Z3955⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1826 98),(R u128 (R u126 Z3215 126) 128),(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1087 18),(R u56 Z2030 56),Z3574,(R u18 Z1087 18)⟩⟩,⟨⟨Z363,Z1355,Z2329,Z3837⟩,⟨Z654,(R u126 Z1536 126),(R (R Z2778 u50 50) u62 62),(R (R Z4025 u48 48) u112 112)⟩,⟨(R (R Z941 u3 3) u17 17),(R Z1874 u33 33),Z3325,(R (R Z941 u3 3) u17 17)⟩,⟨(R Z1151 u55 55),Z2102,Z3619,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u56 (R u32 Z1197 32) 56),(R u98 Z2163 98),Z3691⟩,⟨Z497,(R u60 Z1403 60),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3884⟩,⟨Z726,(R u34 Z1719 34),Z2948,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3463,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1254,Z2205,Z3756⟩,⟨(R u67 Z547 67),Z1455,(R u60 (R u56 Z2652 56) 60),Z3923⟩,⟨(R u32 Z780 32),(R u67 Z1779 67),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u32 Z780 32)⟩,⟨(R Z1048 u17 17),Z1985,Z3524,(R Z1048 u17 17)⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1303 18),Z2297,Z3809⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2726 u55 55),Z3965⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),(R u126 Z3222 126),(R u18 Z891 18)⟩,⟨(R u82 Z1107 82),(R (R Z2058 u112 112) u120 120),Z3579,(R u82 Z1107 82)⟩⟩,⟨⟨Z399,(R Z1367 u59 59),(R u126 Z2363 126),Z3847⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 (R u32 Z1560 32) 63),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4038⟩,⟨(R u67 Z951 67),Z1881,Z3333,(R u67 Z951 67)⟩,⟨Z1156,(R (R Z2116 u73 73) u97 97),Z3635,Z1156⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1211,Z2175,Z3721⟩,⟨Z518,(R u60 (R u32 Z1413 32) 60),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3897⟩,⟨Z748,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z3469,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1262,(R (R Z2221 u111 111) u123 123),Z3771⟩,⟨Z557,Z1465,(R (R (R Z2694 u114 114) u120 120) u124 124),Z3930⟩,⟨(R u32 Z789 32),Z1789,(R (R u60 Z3097 60) u64 64),(R u32 Z789 32)⟩,⟨Z1064,(R (R Z2008 u111 111) u119 119),Z3540,Z1064⟩⟩,⟨⟨Z335,(R u82 Z1322 82),Z2307,Z3823⟩,⟨Z630,(R u32 Z1501 32),Z2745,(R (R Z3972 u48 48) u112 112)⟩,⟨(R u82 Z910 82),Z1850,(R u63 Z3246 63),(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),Z2067,Z3594,(R u82 Z1114 82)⟩⟩,⟨⟨Z403,(R Z1388 u95 95),(R u126 Z2375 126),Z3858⟩,⟨Z694,(R u63 Z1571 63),Z2912,Z4044⟩,⟨Z961,(R (R Z1901 u69 69) u97 97),Z3341,Z961⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3642,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1233 u96 96) u120 120),Z2185,Z3737⟩,⟨Z525,(R (R Z1442 u96 96) u124 124),(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨Z755,Z1752,(R u60 Z2969 60),Z755⟩,⟨Z1025,Z1969,Z3491,Z1025⟩⟩,⟨⟨Z309,(R (R Z1282 u73 73) u81 81),(R u60 Z2231 60),Z3786⟩,⟨Z590,Z1470,Z2705,Z3940⟩,⟨Z804,Z1799,(R u63 Z3138 63),Z804⟩,⟨Z1076,(R u56 Z2014 56),Z3559,Z1076⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z634,(R u32 Z1514 32),(R (R Z2752 u119 119) u125 125),Z4017⟩,⟨Z924,Z1866,Z3319,Z924⟩,⟨Z1126,Z2080,Z3614,Z1126⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2398 63),Z3864⟩,⟨Z706,(R u32 Z1618 32),Z2922,(R (R Z4056 u48 48) u112 112)⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3397,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),Z3661,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u56 (R u32 Z1191 32) 56),(R u98 Z2158 98),Z3684⟩,⟨(R u1 Z424 1),(R u32 Z1399 32),Z2499,Z3881⟩,⟨Z723,(R (R u32 Z1629 32) u64 64),(R Z2938 u59 59),Z4108⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z3452,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1247,(R Z2196 u59 59),Z3745⟩,⟨Z544,Z1452,(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1770 u3 3) u33 33),(R u60 Z3086 60),(R (R Z775 u95 95) u111 111)⟩,⟨Z1043,(R Z1982 u55 55),Z3500,Z1043⟩⟩,⟨⟨Z320,(R u18 Z1297 18),(R (R Z2275 u112 112) u124 124),Z3801⟩,⟨Z615,Z1481,(R Z2721 u55 55),Z3956⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1827 98),(R u128 (R u126 Z3216 126) 128),(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1089 18),(R Z2033 u48 48),Z3575,(R u18 Z1089 18)⟩⟩,⟨⟨Z379,(R Z1363 u59 59),(R (R Z2355 u48 48) u62 62),Z3841⟩,⟨Z660,(R u126 Z1545 126),(R u126 Z2787 126),Z4028⟩,⟨Z948,(R Z1875 u33 33),Z3327,Z948⟩,⟨(R Z1153 u55 55),(R (R Z2112 u73 73) u97 97),Z3620,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u32 Z1199 32),Z2166,Z3716⟩,⟨Z498,(R u60 Z1404 60),Z2525,Z3885⟩,⟨Z729,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2958,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3464,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1256 u17 17),Z2211,Z3763⟩,⟨Z548,Z1456,(R u60 (R u56 Z2664 56) 60),Z3924⟩,⟨Z782,Z1780,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z782⟩,⟨Z1051,Z1988,Z3536,Z1051⟩⟩,⟨⟨(R u67 Z332 67),(R u18 Z1306 18),Z2299,Z3810⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2732,Z3969⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R u126 (R Z3228 u125 125) 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1108 82),(R (R Z2063 u112 112) u120 120),Z3589,(R u82 Z1108 82)⟩⟩,⟨⟨Z400,Z1370,Z2364,Z3848⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 (R u32 Z1562 32) 63),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4039⟩,⟨Z952,Z1886,Z3335,Z952⟩,⟨Z1158,Z2117,Z3637,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1214,Z2177,Z3722⟩,⟨Z519,(R u60 Z1414 60),Z2594,Z3901⟩,⟨Z749,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2964 u123 123) u125 125),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u82 Z1012 82),Z1955,Z3471,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,Z1265,(R (R Z2222 u111 111) u123 123),Z3773⟩,⟨(R u67 Z558 67),Z1467,(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u32 Z791 32),(R u67 Z1790 67),(R u63 Z3135 63),(R u32 Z791 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),Z3542,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2309,Z3826⟩,⟨Z631,(R u32 Z1502 32),(R (R Z2747 u119 119) u125 125),Z3975⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),Z2070,Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨Z404,(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3860⟩,⟨Z701,(R u63 Z1572 63),Z2917,Z4045⟩,⟨(R u67 Z962 67),(R (R Z1903 u69 69) u97 97),Z3352,(R u67 Z962 67)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3644,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1234 u96 96) u120 120),Z2188,Z3738⟩,⟨Z528,(R (R Z1443 u96 96) u124 124),(R (R Z2619 u55 55) u59 59),(R (R Z3909 u48 48) u112 112)⟩,⟨Z761,Z1754,(R (R Z2990 u50 50) u62 62),Z761⟩,⟨Z1027,Z1971,Z3493,Z1027⟩⟩,⟨⟨Z310,(R (R Z1285 u73 73) u81 81),(R u60 Z2233 60),Z3787⟩,⟨Z607,Z1471,Z2708,Z3944⟩,⟨Z805,(R u34 Z1801 34),(R u63 Z3139 63),Z805⟩,⟨(R u18 Z1077 18),(R u56 Z2017 56),Z3560,(R u18 Z1077 18)⟩⟩,⟨⟨Z346,Z1341,(R (R Z2325 u111 111) u125 125),Z3832⟩,⟨Z640,(R Z1525 u62 62),Z2753,Z4018⟩,⟨Z926,Z1867,Z3321,Z926⟩,⟨Z1129,Z2091,Z3616,Z1129⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3866⟩,⟨Z719,(R u32 Z1620 32),Z2930,Z4060⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),Z3417,(R u18 Z981 18)⟩,⟨(R u56 Z1186 56),(R u98 Z2151 98),Z3665,(R u56 Z1186 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u56 Z1192 56),(R u98 Z2160 98),Z3686⟩,⟨(R u1 Z426 1),(R u32 Z1400 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3882⟩,⟨Z724,(R (R u32 Z1630 32) u64 64),Z2946,Z4109⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3460,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2198,Z3746⟩,⟨Z545,Z1453,(R (R Z2646 u119 119) u123 123),Z3919⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R u60 Z3087 60),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1044 u17 17),(R Z1983 u55 55),Z3505,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z322 u3 3),(R u18 Z1299 18),Z2276,Z3803⟩,⟨Z616,Z1490,(R Z2722 u55 55),Z3963⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1828 98),(R u128 (R u126 Z3217 126) 128),(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1094 18),Z2041,Z3577,(R u18 Z1094 18)⟩⟩,⟨⟨Z389,(R Z1364 u59 59),(R u126 Z2361 126),Z3842⟩,⟨(R (R Z665 u69 69) u73 73),(R u126 Z1546 126),(R u126 Z2788 126),Z4029⟩,⟨(R u67 Z949 67),(R Z1877 u33 33),Z3328,(R u67 Z949 67)⟩,⟨(R Z1154 u55 55),(R (R Z2114 u73 73) u97 97),Z3632,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u56 (R u32 Z1200 32) 56),Z2170,Z3718⟩,⟨(R (R Z510 u66 66) u73 73),(R u60 (R u32 Z1407 32) 60),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886⟩,⟨Z735,(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z4127⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3465,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R Z1259 u17 17),(R (R Z2217 u111 111) u123 123),Z3765⟩,⟨(R u67 Z555 67),Z1457,(R u60 (R u56 Z2665 56) 60),Z3928⟩,⟨(R u32 Z783 32),(R u67 Z1781 67),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u32 Z783 32)⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),Z3538,Z1053⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1316 82),Z2300,Z3813⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2733,Z3970⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u63 Z3239 63),(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2064,Z3591,(R u82 Z1109 82)⟩⟩,⟨⟨Z401,Z1375,(R u126 Z2365 126),Z3849⟩,⟨Z671,(R u63 (R u32 Z1563 32) 63),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4040⟩,⟨(R u67 Z953 67),Z1892,Z3337,(R u67 Z953 67)⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),Z3639,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1230 u96 96) u120 120),Z2179,Z3724⟩,⟨Z522,Z1423,Z2604,Z3902⟩,⟨Z750,Z1746,Z2965,(R (R Z4138 u48 48) u112 112)⟩,⟨Z1021,Z1958,Z3488,Z1021⟩⟩,⟨⟨Z302,Z1268,Z2223,Z3774⟩,⟨(R Z561 u73 73),Z1468,(R (R (R Z2699 u114 114) u120 120) u124 124),Z3934⟩,⟨(R u32 Z794 32),(R u67 Z1791 67),(R u63 Z3136 63),(R u32 Z794 32)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3543,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1325 82),Z2311,Z3828⟩,⟨Z632,(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨Z917,Z1854,Z3317,Z917⟩,⟨(R u82 Z1119 82),Z2076,Z3602,(R u82 Z1119 82)⟩⟩,⟨⟨Z405,(R (R Z1390 u95 95) u123 123),(R u63 Z2394 63),Z3861⟩,⟨Z703,(R u63 Z1573 63),Z2919,Z4053⟩,⟨(R u67 Z963 67),(R u34 Z1906 34),Z3384,(R u67 Z963 67)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3649,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1235,(R Z2191 u59 59),Z3739⟩,⟨Z531,(R (R Z1445 u96 96) u124 124),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R Z772 u111 111),Z1763,(R u126 Z2997 126),(R Z772 u111 111)⟩,⟨Z1037,Z1973,Z3495,Z1037⟩⟩,⟨⟨Z314,(R (R Z1286 u73 73) u81 81),Z2253,Z3789⟩,⟨Z610,Z1473,Z2709,Z3951⟩,⟨Z808,(R u34 Z1802 34),(R u63 Z3140 63),Z808⟩,⟨(R u18 Z1081 18),(R u56 Z2021 56),Z3561,(R u18 Z1081 18)⟩⟩,⟨⟨Z353,Z1344,(R (R Z2326 u111 111) u125 125),Z3833⟩,⟨Z647,(R u126 Z1533 126),(R u56 Z2756 56),Z4023⟩,⟨Z935,Z1868,Z3323,Z935⟩,⟨Z1135,Z2093,Z3617,Z1135⟩⟩,⟨⟨(R u1 Z420 1),Z1394,(R u63 Z2401 63),Z3868⟩,⟨Z720,(R u32 Z1623 32),(R Z2933 u59 59),Z4103⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z3424,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),(R u98 Z2152 98),Z3670,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
