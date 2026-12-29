import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737953558553) (lf 15906726115) (lf 117659958689846)) (node (lf 12013723795) (lf 12953551032) (lf 1990891) (lf 133055269191766)) (node (lf 51129505521691) (lf 53331750412365) (lf 3244369) (lf 51129505521691)) (node (lf 1044936279962468488) (lf 53332555817045) (lf 133051108442136) (lf 1044936279962468488))) (node (node (lf 11208351879) (lf 136901614297241) (lf 925775) (lf 12483076154)) (node (lf 47832447000599) (lf 56630687948871) (lf 3449251) (lf 16241279072)) (node (lf 35736342749213) (lf 1089990970954113170) (lf 3408225) (lf 35736342749213)) (node (lf 12684992653) (lf 1585320401323098192) (lf 131951865233436) (lf 12684992653))) (node (node (lf 10403029131) (lf 1414162721943142426) (lf 1666395641519685682) (lf 131954281152576)) (node (lf 84628054252200188107210760) (lf 14564335817) (lf 3195173) (lf 131957099724906)) (node (lf 1368227) (lf 1540279456911376406) (lf 3342709) (lf 1368227)) (node (lf 102816485367955) (lf 2007269) (lf 16107044894) (lf 102816485367955))) (node (node (lf 87970460827784) (lf 68723839311901) (lf 112434676557187076642734132) (lf 786510)) (node (lf 32437673615379) (lf 7315628109) (lf 3506491) (lf 32437673615379)) (node (lf 12282306727) (lf 136903762043093) (lf 3383707) (lf 12282306727)) (node (lf 1499191) (lf 132506789404873) (lf 1335392) (lf 1499191)))) (node (node (node (lf 1204363) (lf 66524816023605) (lf 15772442795) (lf 126456051843126)) (node (lf 14161436819) (lf 581699) (lf 1925307) (lf 14630559834)) (node (lf 6936696433977169445004) (lf 16174948553) (lf 3408215) (lf 6936696433977169445004)) (node (lf 12550774955) (lf 68725718605901) (lf 10940022812) (lf 12550774955))) (node (node (lf 13356032135) (lf 106115288604825) (lf 1974385) (lf 131953878499386)) (node (lf 100615582834835) (lf 127008023044231) (lf 3178773) (lf 15704342629)) (node (lf 53330676293663) (lf 6241820693) (lf 3539297) (lf 53330676293663)) (node (lf 1392806) (lf 106993846205060452603936802) (lf 1335326) (lf 1392806))) (node (node (lf 13624270987) (lf 12550824107) (lf 134706483585203) (lf 639043)) (node (lf 119307817394327) (lf 15638012041) (lf 3244331) (lf 133057014022256)) (node (lf 10773348927599370633250) (lf 118761685926038) (lf 3424633) (lf 10773348927599370633250)) (node (lf 8929043885775664726162) (lf 128108608643271) (lf 12215148598) (lf 8929043885775664726162))) (node (node (lf 114359947870344) (lf 103916399665309) (lf 1103514964915290292) (lf 15704342606)) (node (lf 50031738707979) (lf 15906513101) (lf 3408193) (lf 50031738707979)) (node (lf 12282290311) (lf 136903762043033) (lf 100065759117336) (lf 12282290311)) (node (lf 1396146124410372118) (lf 136905372803273) (lf 15704342563) (lf 1396146124410372118)))) (node (node (node (lf 1006706695) (lf 106115288719541) (lf 110016382146554406048989228) (lf 136351656640566)) (node (lf 86321931657363) (lf 630857) (lf 1711436585663037500) (lf 131956025983066)) (node (lf 8117414155484147122316) (lf 102157552558725185994768402) (lf 3359067) (lf 8117414155484147122316)) (node (lf 15772115115) (lf 68725987057693) (lf 10469531676) (lf 15772115115))) (node (node (lf 13490266249) (lf 7084382990303170461848) (lf 16175169768) (lf 12885450816)) (node (lf 118209782161559) (lf 5973352521) (lf 3522841) (lf 16242221170)) (node (lf 10805813401) (lf 14832836821) (lf 3211625) (lf 10805813401)) (node (lf 11409866894) (lf 1089999767986790562) (lf 548894) (lf 11409866894))) (node (node (lf 11611119757) (lf 35738222026805) (lf 2007157) (lf 827459)) (node (lf 7969714099905612644488) (lf 120410282221707) (lf 3359031) (lf 16644014200)) (node (lf 1417385) (lf 66526963769431) (lf 3187075) (lf 1417385)) (node (lf 7852171315) (lf 127558852821158) (lf 1335363) (lf 7852171315))) (node (node (lf 1812111379) (lf 864795044787683500) (lf 1693419988130267224) (lf 1015886)) (node (lf 120407060603019) (lf 15906480269) (lf 3547567) (lf 120407060603019)) (node (lf 1384489) (lf 1794139) (lf 10201186328) (lf 1384489)) (node (lf 100617327796375) (lf 9150634525732254580904) (lf 16241680498) (lf 100617327796375)))) (node (node (node (lf 4764852231) (lf 106115288719513) (lf 1080994218402152620) (lf 12482887738)) (node (lf 117108525703317) (lf 1876169) (lf 3187075) (lf 1876064)) (node (lf 1288047087694561294) (lf 120410953375891) (lf 3539291) (lf 1288047087694561294)) (node (lf 3288703019) (lf 121510666338508) (lf 10469769244) (lf 3288703019))) (node (node (lf 1812062219) (lf 1531963) (lf 1990771) (lf 12885688384)) (node (lf 963853893275631750) (lf 7047028745) (lf 3440927) (lf 131956831289446)) (node (lf 319523) (lf 16443416725) (lf 3391859) (lf 319523)) (node (lf 63225610002451) (lf 958565) (lf 786462) (lf 63225610002451))) (node (node (lf 1171595) (lf 68723570860085) (lf 68727329415253) (lf 16643981379)) (node (lf 1269787) (lf 7315497035) (lf 3522871) (lf 1269787)) (node (lf 1876141) (lf 66526426865689) (lf 3416479) (lf 1876141)) (node (lf 12685090997) (lf 66527500755017) (lf 14362632278) (lf 12685090997))) (node (node (lf 5570256915) (lf 1441187618913386528) (lf 136905574121688) (lf 15369683030)) (node (lf 981886983818403978) (lf 5302214727) (lf 3293509) (lf 981886983818403978)) (node (lf 12416524455) (lf 1558296054712582170) (lf 15369175064) (lf 12416524455)) (node (lf 100617260679318) (lf 7315742795) (lf 102266795671606) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 66524816023607) (lf 130307900334251) (lf 119858981978166)) (node (lf 14161207443) (lf 106115490054304) (lf 1990875) (lf 136353804124246)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3162451) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 53332555817037) (lf 136349643374616) (lf 1400875))) (node (node (lf 13355835527) (lf 106115288703129) (lf 876647) (lf 15369453626)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 3514795) (lf 16643981408)) (node (lf 53328528793629) (lf 6241820755) (lf 3440993) (lf 53328528793629)) (node (lf 15906349229) (lf 1585320401323098144) (lf 133051376877596) (lf 15906349229))) (node (node (lf 11476770955) (lf 103916399648939) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 84122774184073) (lf 15638077641) (lf 3227941) (lf 133056611369066)) (node (lf 1400995) (lf 1540278906820018198) (lf 3252619) (lf 1400995)) (node (lf 102816619585683) (lf 1892455) (lf 16241279006) (lf 102816619585683))) (node (node (lf 936836692953890952) (lf 106115557187765) (lf 136905641320661) (lf 827470)) (node (lf 32437673615371) (lf 14832738507) (lf 3522875) (lf 32437673615371)) (node (lf 15503532199) (lf 119311441764505) (lf 85772107743256) (lf 15503532199)) (node (lf 1396146674501828646) (lf 132506789404841) (lf 1876131) (lf 1396146674501828646)))) (node (node (node (lf 1335435) (lf 35737953443865) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 7748434236364146507923) (lf 614467) (lf 1794235) (lf 15369715802)) (node (lf 8117288054694580748428) (lf 131955422757064) (lf 3424599) (lf 8117288054694580748428)) (node (lf 11611234443) (lf 68725718605853) (lf 100066027552796) (lf 11611234443))) (node (node (lf 10268778631) (lf 136902151184553) (lf 7584194609) (lf 133053390143546)) (node (lf 118207768879251) (lf 117661167575174) (lf 3277077) (lf 15705350250)) (node (lf 53328528777241) (lf 7852433429) (lf 3195235) (lf 53328528777241)) (node (lf 11409866894) (lf 133606435250403) (lf 12214255646) (lf 11409866894))) (node (node (lf 11476885643) (lf 12550758555) (lf 16309313715) (lf 14362001475)) (node (lf 119309428007063) (lf 8560262142083443769480) (lf 3211569) (lf 136355548954736)) (node (lf 1384611) (lf 118761685827734) (lf 3449251) (lf 1384611)) (node (lf 8929061900174174208146) (lf 128108608643239) (lf 12482723875) (lf 8929061900174174208146))) (node (node (lf 114359947853960) (lf 103916399599773) (lf 1117027413064843444) (lf 16107044942)) (node (lf 102814874558611) (lf 14027432077) (lf 3440961) (lf 102814874558611)) (node (lf 15503646887) (lf 136903762026649) (lf 102264782405656) (lf 15503646887)) (node (lf 101717107957927) (lf 136905372803241) (lf 15704809578) (lf 101717107957927)))) (node (node (node (lf 2617319431) (lf 101717107974297) (lf 132507057873101) (lf 12214829110)) (node (lf 117108257235091) (lf 11953940565911115726914) (lf 1711436585662906428) (lf 133055537627226)) (node (lf 8117414157133615890572) (lf 120410953392339) (lf 3391835) (lf 8117414157133615890572)) (node (lf 15771984011) (lf 105180088500219139439820828) (lf 10469621788) (lf 15771984011))) (node (node (lf 900812294652502150) (lf 9150449853405433594024) (lf 132506990739664) (lf 12885540928)) (node (lf 118209782145171) (lf 7047094345) (lf 3490077) (lf 16644874360)) (node (lf 106113677893785) (lf 16443449557) (lf 3309933) (lf 106113677893785)) (node (lf 1369155862660481064) (lf 827491) (lf 639006) (lf 1369155862660481064))) (node (node (lf 13758603405) (lf 35738222026797) (lf 68727597867123) (lf 15435874371)) (node (lf 7969822190145161576596) (lf 129207314768011) (lf 3408183) (lf 7969822190145161576596)) (node (lf 1482921) (lf 53332287348761) (lf 3219847) (lf 1482921)) (node (lf 12416622771) (lf 127558852591782) (lf 639011) (lf 12416622771))) (node (node (lf 3422724115) (lf 851282596235411612) (lf 1693419988130267192) (lf 119861129461846)) (node (lf 120409073868947) (lf 5436465227) (lf 3178821) (lf 120409073868947)) (node (lf 3288670247) (lf 51133398212635) (lf 117657945423896) (lf 3288670247)) (node (lf 101167352135846) (lf 9150666052578913616040) (lf 16644333688) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 136902151184567) (lf 1067481769849749676) (lf 117660227125306)) (node (lf 1237015) (lf 1745101) (lf 3293443) (lf 15435874400)) (node (lf 1288046537603203086) (lf 133605092909203) (lf 3244381) (lf 1288046537603203086)) (node (lf 7315267629) (lf 121510666338460) (lf 15369207836) (lf 7315267629))) (node (node (lf 2885804043) (lf 1414163272303001642) (lf 64329148424243) (lf 15369502784)) (node (lf 963870385950048390) (lf 14027399367) (lf 3490079) (lf 133056342933606)) (node (lf 352291) (lf 1761367) (lf 3424627) (lf 352291)) (node (lf 92487031301390908245950482) (lf 1876195) (lf 1875998) (lf 92487031301390908245950482))) (node (node (lf 1171591) (lf 68723570860061) (lf 68727329415221) (lf 1015875)) (node (lf 32437673631771) (lf 6241787981) (lf 3359035) (lf 32437673631771)) (node (lf 1026919682631073954) (lf 66526963769417) (lf 3441021) (lf 1026919682631073954)) (node (lf 12416622741) (lf 66527500754985) (lf 14630469667) (lf 12416622741))) (node (node (lf 5570453523) (lf 1441187618644951072) (lf 136905574121656) (lf 126458199326806)) (node (lf 981886983751221386) (lf 5302214671) (lf 3342661) (lf 981886983751221386)) (node (lf 15637749927) (lf 1558295504352788506) (lf 126454038577176) (lf 15637749927)) (node (lf 1515577) (lf 7315742763) (lf 105565330604086) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524279136281) (lf 15906726059) (lf 12214599734)) (node (lf 12013756563) (lf 12953551008) (lf 1990843) (lf 14362312790)) (node (lf 85837127663781805736280076) (lf 12396716465226540220488) (lf 3342675) (lf 85837127663781805736280076)) (node (lf 58827831861259) (lf 68725987057755) (lf 10201563160) (lf 58827831861259))) (node (node (lf 11208417415) (lf 136902151184565) (lf 876623) (lf 126456320278586)) (node (lf 30238650327047) (lf 127008023060679) (lf 3547567) (lf 1015904)) (node (lf 35736342749209) (lf 7852433491) (lf 3490145) (lf 35736342749209)) (node (lf 11476983951) (lf 1585320401323032608) (lf 136349911810076) (lf 11476983951))) (node (node (lf 10403045515) (lf 12685107379) (lf 16443662547) (lf 136352327729216)) (node (lf 101715094462613) (lf 15638143177) (lf 3326245) (lf 136355146301546)) (node (lf 1466531) (lf 119311441748167) (lf 3375481) (lf 1466531)) (node (lf 133602945163411) (lf 7047274595) (lf 16643981342) (lf 133602945163411))) (node (node (lf 114358739894408) (lf 106115557187757) (lf 136905641320629) (lf 1876046)) (node (lf 50029859659787) (lf 15906480331) (lf 3350935) (lf 50029859659787)) (node (lf 100616656707719) (lf 136903762043081) (lf 10200793112) (lf 100616656707719)) (node (lf 1396146674501828630) (lf 136904835915977) (lf 15435874339) (lf 1396146674501828630)))) (node (node (node (lf 1335443) (lf 66524816023593) (lf 1941613) (lf 131953610063926)) (node (lf 10182981059645284720658) (lf 680003) (lf 133056612221114) (lf 126458467762266)) (node (lf 8117414157133615939732) (lf 1728595) (lf 3490135) (lf 8117414157133615939732)) (node (lf 15772000427) (lf 68725987057749) (lf 102265050841116) (lf 15772000427))) (node (node (lf 11342651529) (lf 136902151184537) (lf 7583965233) (lf 136351925076026)) (node (lf 100615582834823) (lf 126457260597382) (lf 3375385) (lf 16107044965)) (node (lf 53330676293661) (lf 14832804051) (lf 3309923) (lf 53330676293661)) (node (lf 1392782) (lf 1053968771944571042) (lf 12482723870) (lf 1392782))) (node (node (lf 13624500363) (lf 846779546229620890) (lf 16309182643) (lf 14630469699)) (node (lf 119309428007061) (lf 58829979639883) (lf 3162419) (lf 16107143280)) (node (lf 1417379) (lf 118211594469526) (lf 3506553) (lf 1417379)) (node (lf 1482805) (lf 128108608413863) (lf 12483584058) (lf 1482805))) (node (node (lf 1204243) (lf 106115557138589) (lf 2039929) (lf 16241279054)) (node (lf 120407060603027) (lf 15906611405) (lf 3506497) (lf 120407060603027)) (node (lf 15503515783) (lf 136903761928345) (lf 105563317338136) (lf 15503515783)) (node (lf 101717107957911) (lf 132506789159081) (lf 16107044899) (lf 101717107957911)))) (node (node (node (lf 1543626759) (lf 136901614297269) (lf 132507057873069) (lf 105565599039546)) (node (lf 99516339626131) (lf 1679561) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 1288047087694594070) (lf 133605092925651) (lf 3440987) (lf 1288047087694594070)) (node (lf 8633913990596238000266) (lf 121510733455517) (lf 117658213859356) (lf 8633913990596238000266))) (node (node (lf 1138699) (lf 9150418326558640242840) (lf 16175169744) (lf 117660629778496)) (node (lf 118209782145159) (lf 5436416009) (lf 3359007) (lf 1015909)) (node (lf 12953329821) (lf 14564368533) (lf 3285391) (lf 12953329821)) (node (lf 1466419) (lf 860261) (lf 14362001438) (lf 1466419))) (node (node (lf 1171471) (lf 35738222026781) (lf 66528306159701) (lf 15704342595)) (node (lf 7969822190145161576584) (lf 128656552321162) (lf 3424567) (lf 7969822190145161576584)) (node (lf 1876137) (lf 66526426882073) (lf 3375485) (lf 1876137)) (node (lf 12685058227) (lf 127008761233574) (lf 1335374) (lf 12685058227))) (node (node (lf 1812127763) (lf 1581121) (lf 1693419988130136120) (lf 14362083414)) (node (lf 120409073868939) (lf 5436465223) (lf 3227973) (lf 120409073868939)) (node (lf 3825606697) (lf 1558296054712647754) (lf 119856968712216) (lf 3825606697)) (node (lf 101167352135830) (lf 1925227) (lf 1015843) (lf 101167352135830)))) (node (node (node (lf 4764917767) (lf 101717107875993) (lf 925803) (lf 119859250413626)) (node (lf 30238650343447) (lf 125358554317000) (lf 3326211) (lf 15704342624)) (node (lf 1318945) (lf 1089988771796639890) (lf 3318163) (lf 1318945)) (node (lf 12684992683) (lf 121510666272924) (lf 126454307012636) (lf 12684992683))) (node (node (lf 2885902347) (lf 1414163272303001626) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 1253401) (lf 14564270279) (lf 3522847) (lf 136354877866086)) (node (lf 417827) (lf 1540279456911474758) (lf 3506547) (lf 417827)) (node (lf 92487031319405306755432466) (lf 1908965) (lf 15435874334) (lf 92487031319405306755432466))) (node (node (lf 14027071631) (lf 68723839311925) (lf 68727597867093) (lf 14362001486)) (node (lf 50029859676187) (lf 7315529805) (lf 3391803) (lf 50029859676187)) (node (lf 1368103) (lf 66526963769369) (lf 3506557) (lf 1368103)) (node (lf 16443187381) (lf 108807456308923179341512744) (lf 14631067738) (lf 16443187381))) (node (node (lf 12013707411) (lf 106115557171361) (lf 136905573990584) (lf 128657222615126)) (node (lf 1286173) (lf 5302181903) (lf 3342663) (lf 1286173)) (node (lf 15637881001) (lf 990912328639266970) (lf 128653061865496) (lf 15637881001)) (node (lf 35737953558581) (lf 7181459499) (lf 12214362166) (lf 35737953558581))))) (node (node (node (node (lf 1335431) (lf 35737953542169) (lf 130307900137643) (lf 15369420854)) (node (lf 14161240211) (lf 12953518240) (lf 1925339) (lf 14630518874)) (node (lf 103914386137229) (lf 16174948557) (lf 3359063) (lf 103914386137229)) (node (lf 10994736873683535806474) (lf 53332555816989) (lf 10469228572) (lf 10994736873683535806474))) (node (node (lf 13355901063) (lf 136901614280857) (lf 843855) (lf 128655343566906)) (node (lf 47832447049751) (lf 118210990497927) (lf 3383707) (lf 15436914790)) (node (lf 53328528793625) (lf 6241853525) (lf 3514795) (lf 53328528793625)) (node (lf 11409866894) (lf 1585320401054597152) (lf 10469998620) (lf 11409866894))) (node (node (lf 11476787339) (lf 12685107371) (lf 134706483716307) (lf 12885917760)) (node (lf 101715631349911) (lf 14564270217) (lf 3162407) (lf 15704490090)) (node (lf 1859747) (lf 118761685926086) (lf 3408249) (lf 1859747)) (node (lf 6863008549520194945170) (lf 7047274567) (lf 1015838) (lf 6863008549520194945170))) (node (node (lf 114359947870348) (lf 106115557187741) (lf 136905641074869) (lf 15435874382)) (node (lf 50031738740763) (lf 14832771277) (lf 3375425) (lf 50031738740763)) (node (lf 127005875314855) (lf 119311441666201) (lf 10939990040) (lf 127005875314855)) (node (lf 1396146674501730326) (lf 136904835915945) (lf 15436374118) (lf 1396146674501730326)))) (node (node (node (lf 89070240874630) (lf 66524816023577) (lf 68726792478797) (lf 133053121708086)) (node (lf 10182981059645553156114) (lf 811075) (lf 1711436585663037532) (lf 128657491050586)) (node (lf 8117414157133615939724) (lf 63228026216531) (lf 3539287) (lf 8117414157133615939724)) (node (lf 12550758539) (lf 68725987057741) (lf 105563585773596) (lf 12550758539))) (node (node (lf 13490135177) (lf 136901614182553) (lf 132506990739664) (lf 12483264570)) (node (lf 118207768879239) (lf 5436416071) (lf 3490073) (lf 16108003440)) (node (lf 53330676293657) (lf 16443416787) (lf 3342691) (lf 53330676293657)) (node (lf 1360014) (lf 1089997568963535010) (lf 12885426206) (lf 1360014))) (node (node (lf 10537246859) (lf 1548349) (lf 1099011914909499570) (lf 786499)) (node (lf 6789122479188201341064) (lf 99740291179273090748661770) (lf 3309875) (lf 16241361010)) (node (lf 1482915) (lf 1777753) (lf 3539321) (lf 1482915)) (node (lf 3825639475) (lf 127558852821190) (lf 12886237248) (lf 3825639475))) (node (node (lf 1543675923) (lf 106115557073053) (lf 66528305946681) (lf 16643981390)) (node (lf 102814874558603) (lf 14832738445) (lf 3522881) (lf 102814874558603)) (node (lf 8486322021408760414342) (lf 977398781112287384) (lf 10201096216) (lf 8486322021408760414342)) (node (lf 101717107859607) (lf 8855486620552901755048) (lf 16107462768) (lf 101717107859607)))) (node (node (node (lf 2617368583) (lf 106115288719529) (lf 132507057627309) (lf 12482797626)) (node (lf 99516339658901) (lf 1745097) (lf 3162371) (lf 14630748250)) (node (lf 1288047087694594062) (lf 118211795902611) (lf 3490139) (lf 1288047087694594062)) (node (lf 1417261) (lf 121510733389981) (lf 119857237147676) (lf 1417261))) (node (node (lf 1006739467) (lf 9150449853405299277976) (lf 16175136976) (lf 119859653066816)) (node (lf 819738705199775878) (lf 7047159881) (lf 3408159) (lf 128658296356966)) (node (lf 12953329817) (lf 16443482325) (lf 3359091) (lf 12953329817)) (node (lf 63225878470707) (lf 893029) (lf 14630469662) (lf 63225878470707))) (node (node (lf 43432789794827) (lf 68723839311931) (lf 66528306159669) (lf 16107044931)) (node (lf 7969822190145161560200) (lf 1679437) (lf 3506487) (lf 7969822190145161560200)) (node (lf 1482925) (lf 66526963769429) (lf 3391869) (lf 1482925)) (node (lf 16443154611) (lf 1908841) (lf 14362001443) (lf 16443154611))) (node (node (lf 3422773267) (lf 1441187618913452064) (lf 1693419987324829752) (lf 14362124374)) (node (lf 981886983818403986) (lf 5436465167) (lf 3260741) (lf 981886983818403986)) (node (lf 7046832169) (lf 1558296054712647706) (lf 10201333784) (lf 7046832169)) (node (lf 101167352037526) (lf 7315742819) (lf 1335420) (lf 101167352037526)))) (node (node (node (lf 10134610055) (lf 136901614297257) (lf 925799) (lf 12483035194)) (node (lf 47830836387863) (lf 1630279) (lf 3350935) (lf 16107044960)) (node (lf 18144022470681) (lf 1089990970819895442) (lf 3375457) (lf 18144022470681)) (node (lf 15906218155) (lf 53332555800609) (lf 128653330300956) (lf 15906218155))) (node (node (lf 5033385995) (lf 1414163272302936090) (lf 1666395641519816754) (lf 128655746220096)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 3178789) (lf 15436054630)) (node (lf 811043) (lf 1540279456911474710) (lf 3539315) (lf 811043)) (node (lf 102816619602099) (lf 1941733) (lf 15704342558) (lf 102816619602099))) (node (node (lf 14027071629) (lf 68723839311917) (lf 68727597867061) (lf 14630469710)) (node (lf 50031738724379) (lf 5436448781) (lf 3440955) (lf 50031738724379)) (node (lf 10847144904496058220550) (lf 66526426767385) (lf 3539325) (lf 10847144904496058220550)) (node (lf 16443220149) (lf 136905372803303) (lf 786467) (lf 16443220149))) (node (node (lf 10403111059) (lf 106115490054304) (lf 136904768684216) (lf 131955757547606)) (node (lf 33537319477275) (lf 1712209) (lf 3342667) (lf 33537319477275)) (node (lf 15637749897) (lf 1810525) (lf 131951596797976) (lf 15637749897)) (node (lf 35737953558569) (lf 7181262891) (lf 12214452278) (lf 35737953558569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4e20f84210ccd 0x12d236ac2c10539 0x1b5e27384b58ac2 0x13b2277c4a509dd) (w 0x1b6625d827b0946 0x13ac36dc54b0a91 0x1b7e073861e8dbb 0x148a370c3670539)) (q (w 0x15262a486e38a96 0xe9a372c475074e 0x12d428f46e78252 0x1bae2b085448dd3) (w 0x134226dc56109b5 0x7ec0fa46eb8dd6 0x12f625284bc8ddb 0x1ae2377c0af0695))) (q (q (w 0x45a378c41d0846 0x154426646f381ce 0x5240dd84bf099b 0xafc1e683f08377) (w 0x1bde0ee846a8deb 0x96622f82590921 0x1be615d82c10695 0x46237dc2bb0559)) (q (w 0x139a37ec127013a 0x9dc11d86ff89b6 0x13d2380c12904ae 0xe4c149851b0a86) (w 0x146e0b583d08727 0x13da381c36908fd 0x1482382c4ab0a6a 0x3a383c5570ab2)))) (q (q (q (w 0x129c2aa47098bb2 0x149629385248e17 0x128426a470d89da 0x135637483a48943) (w 0x1c3e2ab855909d1 0x147c388c5610a21 0x1c5625184e08e27 0x12dc26ec55909b9)) (q (w 0x1c5638a85168e2f 0x15522eec5dd001d 0x17dc00747198e22 0x173e2e7800e8bef) (w 0x3a2f0c5e1001d 0x1c1404645cd8b9a 0x127c27d408d8526 0x1b8224fc4c50526))) (q (q (w 0x5ac0d444c586c6 0x3e400480f68dc3 0xa742f1800e81ef 0x13462b084d081f3) (w 0x139a2f1c6dd08e9 0x128c26b470589a2 0x1c762a5850a8e37 0x1c861a0871f8972)) (q (w 0x1514283c5610a0d 0x1c9625084b88e47 0x6b22e4c5c9001d 0x80c34147278316) (w 0x7e2394c6350c02 0x141c28f472b82d6 0x155e2ac85568e5b 0x11f2251c4a30975))))) (q (q (q (q (w 0x80c35144bb86d2 0x56a397c6050c72 0xa4a2ecc6790bb2 0x10842d9473189e6) (w 0x108431947338b82 0x99414047358c82 0x1ce638682788e6f 0x7e239dc3190691)) (q (w 0x134a39ec141028a 0x1564289473f89ba 0x19fc1ef867a8e83 0x58c1f183d28e87) (w 0x1d16390811887a7 0x1d1e2e0841d0b7d 0x16ca3a4c16b0361 0x1a323a5c5bd084e))) (q (q (w 0x16fa3a6c6bb061e 0x169a3a7c5b3084a 0x1b1a12ac25704aa 0x1cca3a8c59f04c2) (w 0x3a3a9c74b07be 0x109c33d473d8e7a 0x175400747558cba 0x166406e86868bab)) (q (w 0x1d6637d84368eaf 0xd8c3adc3170691 0x10c416183f08ebb 0x107c360475f886a) (w 0x5840d747618846 0x16f406d859c8ec7 0xf0423d47658c4a 0xb1421b4767877a)))) (q (q (q (w 0xe2c34347698582 0x8d23b5c5990d4a 0x14ea3b6c15102ae 0x158429b453b8a96) (w 0x158638782768a97 0x14da387c55909a5 0x5f416545378e16 0x1dbe1df841a8e17)) (q (w 0x123c3b8c5570a8d 0x139c13b477388e6 0x9dc37f823c8eeb 0x1de62a884968eef) (w 0x11d222ac45508e9 0x114c2e2477b86ba 0x14e62ac85388efb 0x23bec77d0b8d))) (q (q (w 0x110224bc499092e 0x1bac23b449988a6 0x9cc140477f83ce 0x1e0e0a881530f03) (w 0x1dea252c4a509c5 0xeec1d744e3840a 0x136c2aa43af828e 0x1e162a484768ef7)) (q (w 0x16ba39fc73f03c5 0x6740d647878406 0x1e2e0db823c8f13 0x10ba3c6c2170501) (w 0x1544281478f881a 0x114c338450389e6 0x1e4e12d858e8f23 0x144a3cac3310539)))))) (q (q (q (q (q (w 0x54411b470f8e1e 0x11fc0ee84688f2f 0xd5423a479988f2 0x159e2b3800e8f37) (w 0x1e7614381d90509 0x129e25385550929 0xa4c000877909e5 0x52e0a5800e89e7)) (q (w 0x1de623c83c10f31 0xeb224fc49f0291 0xc414e43ad8776 0xaf4155403182aa) (w 0x1ce639c83a282ab 0xe6e1cd829b0739 0x4521cec4c50ddd 0x156425b46ef813e))) (q (q (w 0xddc38781e48ab3 0x462387c30f036e 0x9da3cfc1e50e4a 0x178c13b47a184c2) (w 0x1e8e09786048bc7 0x144220dc2ed0835 0x10da253c375094e 0x1cb41d3451187be)) (q (w 0x39c08a47a58682 0x1ea609982828f4f 0x1e9c289c5590a25 0x56a2acc0e706f2) (w 0x5b40b1800f0316 0x10c420b829c8f57 0x36c08a47ad8ed2 0x27c1a987208f5f)))) (q (q (q (w 0xe141bc47218dde 0xddc38983a28f63 0x127427284fe8e27 0x1432167c001059e) (w 0x1c940f244ff8e36 0x142c37183a28e37 0xcfc38f81188a17 0x59c1f183d08dc7)) (q (w 0xc0e18183a68f67 0x143227dc4fb0525 0xab41a3450d8a4e 0x14a427787a08f6b) (w 0x136627884d88f43 0x1ede1a380270691 0x8f23d0c7a10745 0x5f414347b984b6))) (q (q (w 0x1ed63db87b48f77 0x1ede1d286e9022d 0xf423dec0a70229 0x13d414947bf82ce) (w 0xf4401482aa89eb 0xf7c23c47c1879e 0xfbe0bd83ee8f87 0xde23e2c4510925)) (q (w 0x13e414947c781ce 0x140e281829289f3 0x79228bc5270a2d 0x93c14047c9814e) (w 0x1f361eb84708f97 0x11f23e7c3df085d 0x51c1d647d18436 0x72e0a281ca875b))))) (q (q (q (q (w 0xec2234c3c108d1 0x5140e443b1828e 0x6560a181948393 0x1bd20b7c14102dd) (w 0x5140e346f5877a 0x1bde1e086f6838f 0xfca1e0c3c108d5 0xefc20c43f3877a)) (q (w 0xfc61de83f08833 0xf720c3c13b030d 0xee423043dd876a 0x6f609e81bc88c3) (w 0xc42208c3b70821 0x4e40af4311851a 0x57e14482a28273 0x1d72151c13f0751))) (q (q (w 0x4f40dd43a98156 0x11ae0a187aa8377 0x2145c28b059d 0x127400042cf8936) (w 0x126e25f81488003 0x52224ec4c10291 0x13dc14941498986 0x12be29384ae8527)) (q (w 0x12c2259c5270965 0x154426344b189e2 0x13062a9852a897f 0x52224ec5530939) (w 0x150c27a41498a86 0xa4e29a82928987 0x13e2167c51d059d 0x139400044c78a3a)))) (q (q (q (w 0x5060a0800e8003 0x3a0a7c14f001d 0x50c0074147828e 0x5160a2800e8287) (w 0x3a0a6c14d001d 0x16a400744e58ba2 0x13d62f3800e89e3 0x3a27bc5f1001d)) (q (w 0x162400744f98bde 0x149e2f9800e8a3b 0x56a007c5eb001d 0x2c0ad4007800e) (w 0x36006815a8017 0x56e1d9828f0545 0x1bd2151c3bb0761 0x49c39043b182f6))) (q (q (w 0x5441f884368767 0x1ee2295c4350ede 0x1c0a2453581be 0xbb421a45438016) (w 0xf641ed849e8aa3 0xb3e16784ce87b3 0xa121edc4630f85 0x6d4376446384de)) (q (w 0x133e0fd87ca893f 0x12542a9c40d0869 0x16a601081408b13 0x104620884c70a65) (w 0x14ce24e853107b9 0x124216cc2d90515 0x95c2f145d18aae 0x99414245e7841e))))))) (q (q (q (q (q (q (w 0x17be1ef87c08bd7 0xe822f8c30d0691 0x1c74290833d05ea 0xcf22f9c5150e82) (w 0xbcc17c83a10e5a 0x17ce18785f306ea 0xa94376c3e1079d 0xafc15d842e8deb)) (q (w 0x10d416184308e43 0xb5617282d48e5b 0xc42172c1350509 0x1ee21f843d00f6) (w 0x124c3aec7070745 0x9dc38683a28f57 0x1ee281807a8e1b 0xf42281c02d0301))) (q (q (w 0xf023dcc3d5057e 0xaa41a543c183be 0x135626a81148f97 0xa723e9c30d0881) (w 0x11ea3eac397072a 0x9dc24981fb08a2 0x14a429084ef0aae 0x1f5e28882ff074a)) (q (w 0x5260a484c9030d 0xa020c3c3df0fad 0x1c1c24a44c98436 0x72a3ecc3a50faf) (w 0x1f6e0fc81f703a6 0xa723eec3e90539 0x1f021b0c36506c2 0xa723efc3cf057a)))) (q (q (q (w 0x1e621b5c36d06d6 0x1f861ef87c3066e 0x1b5619882e70da9 0x1f8e14b83e90f31) (w 0x9da3f2c413085d 0x95c13c47e784ae 0x49c04f87a48fd3 0xa5c16187988fd7)) (q (w 0x1e660e181f88587 0x11fa3f6c21508f9 0x95c39c47ef843e 0x1fb623287ec8e73) (w 0x61a2b0c5610925 0x27408a47f184ae 0x1fd6209829c8fe7 0xa2c27e829102bd))) (q (q (w 0x7401f80750002 0xcfc19e837506ee 0x6cc24e84ca803b 0x76187801c807f) (w 0x1d621f81b503e9 0x22a0afc7070925 0x114c24940938126 0xa2e2a483a28367)) (q (w 0x462148c43b03c9 0x73c0dd449d814e 0xc6c0598348839f 0x13f605387a68997) (w 0x71a2a4c78f0929 0x68c14241c783aa 0x1fde1f184308f1f 0x147c28387110039))))) (q (q (q (q (w 0x8bc23f401d8746 0xc3c19f47f987ce 0x1ff6187833c8ff7 0x1b8a3ffc4530bc5) (w 0x8fa400c09f061e 0x2743cf47158e2a 0xa74176842e9007 0x1f5e3eb83a2900b)) (q (w 0x11ec403c33308d1 0x1eae1c887aa9013 0x502405c0df06ed 0x17fa041c0250106) (w 0x6b2406c60b084a 0xe1439c480f8326 0x204609485aa8e73 0x12523d0c3910f41))) (q (q (w 0x60c0d6481384b6 0xd74107870c902b 0x38407180008e1b 0x82412e8276902f) (w 0x94410382768413 0x3400585c8840f 0x114c21e48198c0e 0x20660038818887b)) (q (w 0x18041ef87e506c1 0x181c21385f30c12 0x18141c285ff069e 0x11c41eb84368fcb) (w 0xe14247855b0db6 0x184c3028453069e 0x206e21a860f081a 0x183c40d87e50c21)))) (q (q (q (w 0x17fa3f2c80d0c26 0x121c301481b884e 0x18223f2c80d0fca 0x12043f2481b9036) (w 0x10842ff47e5901a 0x1f963f2881d8c1a 0x1f9240fc05b035d 0x2086210860d060e)) (q (w 0x1812411c2570365 0xa14292811d074e 0x8d423a81d90a9a 0x184417f834f03f6) (w 0xe140af83a6904b 0xa0408e824f0c0a 0x18442298825050e 0x10c20afc2ff069e))) (q (q (w 0x17ca412c3cf0802 0x181430085f3870a 0x209e1a78607098a 0x57c2fd87a30bcd) (w 0x15a41a7861108a6 0x57c1ef882482bf 0x183c30183d3104e 0x120424386130bf2)) (q (w 0x109c30487e50912 0xf4e41084210c1a 0x17fa2f3c4530f99 0xe821e9c80d07a6) (w 0xfec24843a1870a 0x1d1604f87448c23 0x182420983070f9d 0x182c210860d084e)))))) (q (q (q (q (q (w 0x16aa3d1c5ff084a 0x10dc30282ff0fd6 0xdac1b085690c02 0xd3c30383df0f46) (w 0x109c30483d3053e 0xa7e2ff84210c1a 0x17fc21084370c19 0x1f3608e82848f47)) (q (w 0x57c3e7c16307a1 0x183c3018401104e 0x120424384310bf2 0xa7c21386090912) (w 0x182c210860d0c26 0x10063d185ff084a 0x121c307815f0c05 0x5542fc84c50902))) (q (q (w 0x6bc0d4805b0322 0x181c309829f07a6 0xf342ff84250c16 0x182420083e307a6) (w 0x17fc210860d084e 0x57e202843482ab 0x6a214fc2570ffd 0x10041e6815502be)) (q (w 0x1824212860b07a6 0x17fc210860d084e 0x1834209843482ab 0xc1c212860b0842) (w 0x17fc210860d02aa 0xf4e303881882ab 0x10062d581270c09 0xf4a306c229050d)))) (q (q (q (w 0x5ba307c26f04da 0x58c0d447a382f6 0x88c11483d28fcb 0xd1c041834a87a7) (w 0xf5c0ae877e8107 0x1d7a3bfc3cf07aa 0x2040a247eb82a2 0xd2415e82ac9033)) (q (w 0x5ac0fb4821869a 0x50c0a081b0904b 0x1cfe39f823c904f 0x1aca414c1b70881) (w 0x6dc0f146b38ece 0xb1415f834a9057 0x8401183d4905b 0x1b6c2298472905f))) (q (q (w 0x1dc63b884909063 0x1fd2419c3df07a1 0x29c19f47f58ed2 0x20de09385b4906b) (w 0x18642d980db0b25 0x20ee21086609073 0xe441d1483d8d3e 0x2106053879e907f)) (q (w 0x1ac4005800709ed 0x6a40ce81949087 0x2c00385cc908b 0x5040d448478c46) (w 0x212600580070286 0x1a425c5bb0015 0x212c278484d8b76 0x1142d4484b909a))))) (q (q (q (q (w 0xa122d4c1ad0352 0x34423484d826e 0x93424281c8908f 0x21260068848909f) (w 0x16ee2dd800d1095 0x173a3b8c77108e5 0x18ec003800b001a 0x10dc174876e9097)) (q (w 0xa2c23a48518862 0x21563dc82aa90a7 0x169a42bc1790351 0x15d242cc385070e) (w 0xfc242dc69506ba 0x114c429482d905a 0x217e0b481f890bb 0x1a5a430c3850e25))) (q (q (w 0x216642c85970722 0x213a3c8c7910cd9 0x1fea427c24d0102 0x1640d6450b8a16) (w 0x1daa432c18f10c7 0x8ac143476b90b2 0x20bc0b681ae90b3 0x16c02c84f090cf)) (q (w 0x121415183d090d3 0x940d7486b8912 0x7cc436c819003e 0x12041d7486f83ee) (w 0x5ac2de43af8816 0xb141f748718846 0x652162c47b08fa 0x54442b81af008e)))) (q (q (q (w 0xbc06843ef82f2 0x21ce1ef843090af 0x142243ac3090539 0xe142db45098aae) (w 0x1f3e1f187ce90ef 0x20a39bc21b0e6d 0x68c3af48798052 0x86c23f487b82b2)) (q (w 0xd441aa857690fb 0x160c1a986a290ff 0xd742b9458390fe 0xd742b2487f8cea) (w 0x220e10b82869103 0x75c22480890395 0x160c43f86828893 0x75e0eb81f28b07))) (q (q (w 0x1ed243fc0b309e1 0x6a215fc347057e 0x2040e54885808e 0x16ea040c1f703e6) (w 0x6ba0e5c26f04da 0x8942dd4885910a 0x12042e148878456 0x11ec19987f49113)) (q (w 0x7ca3fac47f10a2 0x6ba445c081048a 0xfac428488d82f6 0x1fce08f87f2911f) (w 0xf4a20dc3bf0835 0x342a143d38432 0x217e05a885e8a87 0xb123f1c2990fc5)))))))) (q (q (q (q (q (q (q (w 0x54444742c58ece 0x1eb60ac87ac911f 0x1faa1ecc3b507b1 0x4bc38647eb82b2) (w 0x1a9409185a68e1b 0x188e31188469123 0x1582423c1690fb5 0x1db4140489384c2)) (q (w 0xa41e687a2912b 0x22140cf81948053 0x84442448978352 0xa543b74899842e) (w 0xef41df84309137 0x19c415086be913b 0x1144186844e8543 0x228602e8434913f))) (q (q (w 0x228e0b581610ebd 0xa8a1f8c89b07e1 0x1ee41f9489b8812 0x77c23d43f387a2) (w 0x229e12d81b2914b 0xf52413c00d104d 0x1fec33a485590aa 0x1a12454c6a10d0e)) (q (w 0x14aa455c68108a6 0x17421b452b85fe 0x22be02e81ac915b 0x6a2145c28b08ed) (w 0xb2401948b1831a 0x99413188488593 0x22ce05881f484cb 0x51a44cc3bb1131)))) (q (q (q (w 0xeec003800b001a 0x6fe0df85428777 0x2c45ac00d0281 0xcbe1978468916f) (w 0x11a636684530d91 0x932364c7c508f9 0x7d23e2c26701d6 0x5960128165037e)) (q (w 0xd241a682bd0f29 0x1e5642f887e857b 0x21fe010801f03ed 0x21420d8c0590361) (w 0x2cc0fa43f187e2 0x22ee0b581f29173 0x6ca45ec1370171 0x1c1c0d945378a6e))) (q (q (w 0x202443e47078746 0x3cc2d4480987d6 0x11ec403847e90fb 0xf9e11583e7100f) (w 0xa1245fc1b703c9 0x342b348c180ba 0x15e400385790016 0x2c003800e8af3)) (q (w 0x50a355c6ab001a 0x165a461c00d000e 0x1562462c0e701b6 0x227442448c7859a) (w 0x5740c181a89193 0x29c04e85729197 0x3400385e0919b 0xc43c48cf8016))))) (q (q (q (q (w 0x23460ca81ac90f3 0x234e06f80e70b0d 0x180246ac0dd0b19 0x23364668569013e) (w 0x13d234cc699119d 0x1a9c005800d000e 0x210e00688428d4f 0x9da467c3330ded)) (q (w 0x7ca46bc201024a 0x14c1cc48d98436 0x20a246dc10d0212 0x55c3cb4829861e) (w 0x1c5638a83788f2f 0x19d446ec1290b69 0xf0c3aa48df8c6a 0x131e1c684c691c3))) (q (q (w 0x238e1c7838d09f5 0x239633f84210cb9 0x131a181c35b0605 0x109432e44c7871e) (w 0x6e00d813891cf 0x20940f980231031 0xfcc0be888d110a 0x4e628d816b07aa)) (q (w 0x1ee41ea882f0555 0x1ee620f867a8557 0x19f22e8c5d109d1 0x108c33d482f91ce) (w 0x5a40d7488d8cfa 0x140418248e790fe 0x1174207835b0986 0x158424a83a50746)))) (q (q (q (w 0x13b429284e90aae 0x152c03d430584ee 0xd5c1ad8385071e 0x9dc3ff856109ce) (w 0x103e1ef847a80f7 0x11ee439819f10a1 0x110c28284590621 0xff40738817087e)) (q (w 0x8ec11e80a3014a 0x134426d854b117e 0x6dc12b827709ce 0xff609486748623) (w 0x9da261c481105d 0x140626d84e707fa 0x19f407384870ce5 0x192c2808311047a))) (q (q (w 0x1a040db82570bae 0x18d42da83fd0c02 0x1d5443988e48623 0x1bcc02a81ad080a) (w 0x39c11e84e10946 0xff412b84870ce6 0x1a040db85b5105e 0x186c26183110e52)) (q (w 0x1762188c6010c6a 0x15440a43fd84de 0x1762280c117047e 0xa14143826f0452) (w 0x175e02a81ae8a0b 0x1ca613682230f51 0x1762282c1330a0a 0xa1c3ce826f02f2)))))) (q (q (q (q (q (w 0x1540d78135050a 0x12f425285008f53 0xb74037808c8a03 0x454158845908b6) (w 0xe8c24984950206 0x157c25984a3074a 0x8f428084e10a52 0x14142ca80db0722)) (q (w 0x23633b864b017a 0x1ebc37e87a90b29 0x8ec46581e885bb 0x12dc25c84dd0942) (w 0x2342b988cd05ba 0x186c33a8601036e 0xb942ca408d8d02 0x186c046824f04b6))) (q (q (w 0x9b41fe408d8b6a 0xc44261808c85bb 0x16542828572811b 0x23433a8123024e) (w 0x125a046c3110b6a 0xac42794311814a 0xdc195806f002a 0xe8c1d2849305be)) (q (w 0x4140818117022a 0x12cc25185250aaa 0xe4411e84e109b6 0xb9201bc25b01b6) (w 0xe1426a406f849e 0x74c140410381ce 0x24405d410583aa 0xac601087a28177)))) (q (q (q (w 0x126a16fc32508c1 0x11443e94325897e 0xcd619a811287fb 0x116627384db0f15) (w 0x1f0a046c08d0d09 0x12443738451069e 0x21cc21b840d05fe 0x116e33d867f0e86)) (q (w 0x1fd423f83330f59 0x19fc3a18873081e 0xa72230c67b0cf2 0x126e21a876905da) (w 0xa0a188c0a30621 0xe1424944b3844a 0x10fc16f84428927 0xb7e297854102b6))) (q (q (w 0x126a25fc8cd0b69 0xe14182449b8662 0x19f43398425083a 0x19dc32584810906) (w 0x19d430d82570252 0xc1634285b50d06 0x14b41fb83c502b5 0x1b6c263849108e6)) (q (w 0x13a4275835b0aae 0x9dc2b087ff00f6 0x1a0445585b50252 0x19d433b864b060a) (w 0x1a0c30d868504ae 0x2b41d5885480f7 0x10940b588250cfa 0x7ec046865d0eaa))))) (q (q (q (q (w 0x1ec341820f0ae6 0x6cc280855e860b 0x4a412b838501ce 0x121c151885487ef) (w 0x1d540b58825015a 0x1a0c30d83f70ce6 0x16d404686750d02 0x7ec1078573060a)) (q (w 0x1ee342868300f6 0x10d421b84170fb9 0xc161838874815b 0x1dc0e740ad815a) (w 0x116a0e7c23f0476 0x13b42ab852511c2 0x10a412b867509d2 0x7ec470846087ef))) (q (q (w 0x1a1412b83f704ee 0x16d4214807b0c36 0x2214436407b91ca 0xfde0b5882503e6) (w 0x18d446e807b0c69 0x228c0d4407b8cea 0x1186442886e88b7 0x130e44281950351)) (q (w 0x1efa263c0a90e11 0xdb423f44eb82fa 0x7ca1b6c22107ca 0x2021f2c1d503b2) (w 0x1fd4218450182c2 0x85c16e82848a0b 0x1ec143808d00f6 0x168c22985a685bb)))) (q (q (q (w 0x1b14212866e8a5b 0x1bc43b086b68a5f 0x180610182768a83 0x18d636184250cd9) (w 0x1a52167c2cf0379 0x3a32ec6d1070a 0x1b1227ac4f50846 0xa341a146778846)) (q (w 0x1dc16746798512 0x1c6c3de4077827a 0x10c08842cf814e 0x19f613085928cf7) (w 0xe9a340c4810e9d 0x68c439468385ee 0x1c26212863e8de3 0x1c6e212841d0cd5))) (q (q (w 0x15923a1c1890359 0x1d8619d88cd0142 0x15c43b4c4250af9 0x1eb600588c28f53) (w 0xb52358c6b11085 0x7ca026c04d080e 0x1c00582d58282 0x19de33b86bc880f)) (q (w 0x11c23dfc8770b8d 0x11fa3e9c3b9076a 0x29c30147dd87be 0x1407d46738ce6) (w 0x39c2fc47f58006 0x210e029810a902b 0x21b61ca80990215 0x101a437c17b0101))))))) (q (q (q (q (q (q (w 0x51416a44078a86 0x21d61c2867085ab 0xf4243bc4250d39 0x167a451c17d02f2) (w 0x19ba455c593059a 0x1472461c5ff0406 0x23760058007001a 0x2c003800d09f1)) (q (w 0x10c40d1885089f3 0x1b1c1c2868e91c3 0x9c40d0810a91cb 0x23a6091858e8343) (w 0x1902475c1a30861 0x48c2c648ed8842 0x224644885c691df 0xa1a203c00d080d))) (q (q (w 0x49c2b648f1826e 0x4bc2b2456d8252 0x1c2ee412f8252 0x158a479c00d0016) (w 0x161a47ac1270246 0x23d647a85650256 0x19ba27cc6af09f1 0x18b247bc57106ba)) (q (w 0x23ca47cc69501ce 0xd74316468b8d16 0x16141ae86d091e7 0x23ce479856a91f7) (w 0x23f62b888390ddd 0x23fe36883910b49 0x9fa480c13510b1 0x4d41434903826a)))) (q (q (q (w 0x9bc136868a920b 0x1aec1c2801c920f 0x1a3435f85e50ca6 0xcce1998348803b) (w 0x240a16ec13505b9 0x39c34b45e584de 0x4d423149038c5e 0x2cc05a81469213)) (q (w 0x1ee63dc867e828f 0x202610b81531011 0x22d600580071169 0x242e0a883e310a1) (w 0x1634486c0dd0c39 0xe4412d8706921f 0x22cc22683489223 0x1e9c2cb49138162))) (q (q (w 0x166c46e47af8f5e 0x1e060a887808b37 0xb2246ec8eb0509 0x7843b0417f82fe) (w 0xb7616e807a8593 0x1d7a1f3c15307cd 0xa64161475f913a 0xede1db84108587)) (q (w 0x2b201bc123006d 0x227428240ad82b2 0xb0616082c28823 0x1e82161c89d0935) (w 0x11a43cd449b825a 0x11a62bf86cb0cfe 0x21ba282c19f0f59 0x19fe4168153042e))))) (q (q (q (q (w 0x1a5a3b0c4270cc1 0x70c3e2479b9002 0x19e633c864a8f43 0x90c0d3887f1179) (w 0x2040f981f70386 0x85c140815302c2 0x90e3b0869a8103 0xfca0a2c1c30289)) (q (w 0xa8c2a0876182d6 0x107c00e47c58102 0x107c34d401d8842 0xd4430f48018d3e) (w 0x109c335461b8c36 0x11a235cc6d30d72 0xe8c291801d0db6 0x6a200ec5830ed6))) (q (q (w 0x5ac1f984698812 0x20604087c50d72 0x1f160b583e51115 0xf5c3b5828b0485) (w 0x1d0c02e84370916 0x7ec108889d1092 0x2043c6811d0502 0xa02145c6770b06)) (q (w 0x16a4126486f8432 0x6a414581eb0f42 0x2274424819f082a 0x1e3414082110ebe) (w 0x1d92145c08110de 0x12f408b88fd084e 0x11dc3a787550a9e 0x10dc1eb86770b06)))) (q (q (q (w 0x19de02a811d00ba 0x1aea3d0c8710b7d 0x1afa361c6c30846 0x19da438c6c70846) (w 0x67c20a81ad026a 0x8443af889d1092 0x1e34145828103f6 0xaaa145c08110de)) (q (w 0x5ac0d481af1136 0x584445428b8516 0x9f4040889d04ca 0x1d7a155c28b04c6) (w 0x109c33843f187e2 0x1b4447f87d68cef 0x4643a5478d8d46 0x14b23ebc55f097a))) (q (q (w 0x14b624a84910722 0xbd421387450af5 0x149447e83a705ee 0x14b42af855d097a) (w 0x474121874b0eaa 0xa841d9452d881a 0x171c2c2862f01b6 0x14b435286850b4e)) (q (w 0x4743af840d0f1a 0xaac3c18583049e 0x4d4040828b04fa 0x4dc145827d0f8a) (w 0x9f624485408103 0xa8c43587bb07e5 0x20413e848902d6 0x200447a801c84fb)))))) (q (q (q (q (q (w 0x150424383f50f72 0x7ec10c819d0dc2 0x1e74142828704e6 0x1d8420f86a6803b) (w 0x9bc10b889909f2 0x743ce8285050e 0x232200ec08104fa 0x116a13ec8830f3a)) (q (w 0x56414281a3033a 0x76040801d04fa 0x74040c4810a81 0x1a941a8868482b3) (w 0x108420e86688517 0xaae1c283a28543 0xa84366869f0d22 0x46425a851f0b06))) (q (q (w 0x26c02a811d0e8e 0x85c3b0844b03f2 0x120c0d783f70432 0x74240815902d6) (w 0xa14442884482b3 0x12040ac808102d6 0xfc2040c01d090a 0x566140878310f6)) (q (w 0x21441f8817b0985 0x189c211862482f7 0x1674211859e8543 0x1a34211868e8767) (w 0x1a6c1c483d887e7 0xe9c1bb864f0bbe 0x10dc22782ff061a 0x11d41eb845108ba)))) (q (q (q (w 0x1a8a12cc25908ee 0x1b6c28f82590556 0x12e425a87410aae 0x160c37980e7096e) (w 0x7ac15083f30f42 0xa14140811d03f6 0x6b402a81a310e2 0x1fac206819f112e)) (q (w 0x1214241817b032e 0x740408481075a 0x6540ce88c0832f 0x6a444281af086a) (w 0x65c242816b112e 0x65e00e80810902 0xa040ac826f02f5 0xfdc12cc481090a))) (q (q (w 0x7404081970432 0x20608f8598803b 0x1a9208fc3850d19 0x6340d6419791f6) (w 0xe260a985008433 0xa8a1ecc21707ed 0x5ac1ec876108d2 0x22140a3445b8d72)) (q (w 0x1d8422d844b03f2 0x1ae400e816b07b2 0x112e1c588a6828f 0x54e0a982170f01) (w 0x116e21184250ccd 0x116c33484270d6d 0x22b222ec48908b7 0x67c0f781ad0cfe))))) (q (q (q (q (w 0x1d7c0bd8159112e 0x112c2fb415982a6 0x17742e6852709ee 0x26c02c87d70a3a) (w 0x5a402a88b903ea 0x6a40d681050422 0x121c20a84051092 0x1d7c08e889d02b2)) (q (w 0x51c00e845d02a6 0x56633b86be82a7 0x54a234c2170711 0x1e3c13e4153826a) (w 0x1174234875f02a6 0xccc2274153828e 0x10dc37c829d062a 0x225c0f781eb105a))) (q (q (w 0x5ec10b87eb082e 0x12042428259075a 0x51c44e801d02a6 0x6744608434803b) (w 0xfdc10888490a0a 0x5ac0d481af07b2 0x760a3889d003a 0x16da0a3c61b0c59)) (q (w 0x22e20a9c8d3118a 0x584442417b8386 0x7ae0e288b88387 0x1cea0f7c059101d) (w 0x4bc2d742118166 0x4a42e0412f8ada 0x966058873c842f 0x9f61c2875d0925)))) (q (q (q (w 0xcce0fc80890fb5 0x131a1ecc3870a15 0x23a42d744178162 0xd441a4807a88bb) (w 0x105c2b34469869e 0x9642b3441780fe 0x53c05e823684b3 0x52e12c82d50296)) (q (w 0x117409681290b0d 0x18cc09485b2825b 0x18f409485bc85ab 0x173c09484f088bb) (w 0x76c06682368987 0x132c0fc808b02c2 0x2cc0e2831b03d6 0x8de467844e83d7))) (q (q (w 0x18fa263c1290b89 0x110a27cc63d0846 0x199a09ec13d027e 0xbe409fc6690846) (w 0x141c38887fd06ea 0x140618783a30a3e 0xd44280838510e1 0x197a280c6c3111a)) (q (w 0x1402293c68d084e 0xe1442e452d8912 0xd2a2a0c8710d86 0x2cc2a0834f0eb2) (w 0x584416817b03f6 0x14b40a580b30f32 0x219435c801d0912 0x12241f9452d890a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc22d452d8a5a 0x4ec1fd81488abb 0x1f4c106819b039e 0x1b6c13b84950412) (w 0x95c27784a50aae 0x14a429085230e72 0x21c41c283a309f2 0x9f20e7c1e106a2)) (q (w 0xfee229820984ae 0xfec2fb45678d7e 0xfee2e785cd09ee 0x1b6c3fe83c708e1) (w 0xe8c28f85230a0e 0x18ac3178453070a 0x18ca1e3c3510c4a 0x109c33887910412))) (q (q (w 0x1ec1e383510413 0x18f227bc52d003a 0xf1c1a884f70ace 0x13de296801d00f6) (w 0x159e35d84270cd9 0x7ec03a44f789ee 0x1b6c2388475078a 0xe8c28f85230a96)) (q (w 0x18ac317838508a6 0x208c35f40758c4a 0x14842ab82090c7a 0x167605980750746) (w 0xe14104c2090d7d 0x2cc00e80750b3a 0x15740a5852d0ace 0x10ca03ac4f7003a)))) (q (q (q (w 0x84c3138623082a 0x189447986fb0846 0x114c12b85608acf 0x18cc338859d870a) (w 0x167435f45a783f6 0x742d384270c7a 0x155c2a4459d83f6 0xe1412b827709d2)) (q (w 0x167432186cf0df6 0xd3c1a586b9003a 0xec42b381fb0166 0x22419988b902c2) (w 0x1d41a784690696 0x7427b814b0166 0x1d635c855d0a5a 0x13d227bc4810541))) (q (q (w 0x109c31945498902 0x1c4a2cec63d0acf 0x95c074827d113e 0xeb443881cf11ca) (w 0x108c24085a78872 0x15240e2859d00f6 0x1d4296855d09ee 0x61411f4423803a)) (q (w 0x73c2d384a501d2 0x95c1d184810a52 0x167421186bf070a 0x7403d8549038a) (w 0x157403a84f70872 0x7ac0a540e98a5a 0x1ec1a880e8830b 0x742ae8075030a))))) (q (q (q (q (w 0x186203ac5270a5a 0x116a074c625084e 0xb2a03ac075090e 0x218a018c3ed0062) (w 0x73e03a81858096 0xfca0f5c50107e5 0x52c0bd81fb0a82 0x5ee00e81cf03d6)) (q (w 0x73c0f584170691 0xd741a8834f00ea 0x61412c41eb82f6 0xd740f580870642) (w 0x17720bdc07502f6 0x7ec45c41eb87f6 0x2141f985410a02 0x5ec03a801d03d6))) (q (q (w 0x21c2344321839e 0xd7403d8259082e 0x5ec0e7832106a2 0x13d20bdc075003a) (w 0x1eaa079c0f301ea 0x13e41d9845304aa 0x3b436188710542 0x3d6079818509ea)) (q (w 0x1ec108818509e9 0x3cc07a834f06a2 0x3ce03a801d02f6 0x3ca07ac30f10c1) (w 0x3d4323417b8912 0x6640dd40f58c86 0x9dc11e823f041a 0x117c29484ef094a)))) (q (q (q (w 0x9f41d187070772 0x82439c8257070a 0x1b406c83c701ea 0x7ac0f0852700f6) (w 0x1d400e817b039e 0x7ac043807f1042 0x1d400e817b039e 0x11a404380fa80db)) (q (w 0x1b41a8835d082e 0x5ec03a801d039e 0x1214036c0f3090e 0x3d60c2854881e7) (w 0x1b9414b829b0a55 0x7d422881fb0dee 0x21403f8087089e 0x7403d835101ea))) (q (q (w 0xeb403680750d72 0x6140a540f381e6 0x3d600e80f300ea 0x21c26582371171) (w 0x1d407980f5010a 0x1b424083ad00da 0x1b42b3845c80db 0x4a43a54075803a)) (q (w 0x8f2036c06d00ea 0x13b42708277093e 0x3ce393800a80eb 0x3d61de83bf085d) (w 0x2da0a5c41b0869 0xb2425f40b7818e 0x5ee37588be818f 0x11e40fd84510ac1)))))) (q (q (q (q (q (w 0xf7c3ef418588fe 0xcb419b844e8377 0x7ae3ce8234839f 0x82638d84210d81) (w 0x83611f84db0ee9 0x10d2014c0290105 0x7c1a54083912e 0x2dc23e40238046)) (q (w 0x1ed415684450696 0xec40fc40b78a22 0x8461a4834b089a 0x3c2ea88c70bb9) (w 0x3e04d80b509e2 0x1cf4226887903f1 0x132c240800f0692 0x8de0738376801f))) (q (q (w 0x154212cc7a70a26 0xafc196839905ce 0x1c3433781850fe2 0x1984319857104ae) (w 0x95c386418586fe 0x18fc362857d04fb 0x154c25342a18d3a 0x15542c442c984ae)) (q (w 0x118c0a5432184ae 0xb2616682c88297 0x83438883ff0f8d 0x39c33488c30642) (w 0x116a190c2570cbe 0xc861bf83210a22 0x2c448982210421 0x16cc1908632875b)))) (q (q (q (w 0x171413e85648643 0xa821d8c5b90b5e 0x8c46843b3884a 0xcb405b80ad0006) (w 0x14441f482bf0636 0x12141bf81310766 0x120421b83210736 0x1140bf8062816f)) (q (w 0x76446d87f501f6 0x11f4177823103b6 0xc6c19684450732 0xecc28883eb057e) (w 0xc841cd848506fe 0x2de05b8481086e 0x218c014c0290351 0x95c101820d0306))) (q (q (w 0x1094305863f0d8a 0x1094347417f81ce 0x1204340817f041b 0x1aac164868a82ff) (w 0x2b423e82271096 0xafc186832d088a 0x2dc0bf851107d6 0x12041bf84370642)) (q (w 0x1984081865e816f 0x231c081869c82ff 0x26c340817f041a 0xb9c1cc832d0692) (w 0x12041bf80b705fe 0x5fe16a8660816f 0x83634e81290c7d 0x832118c1290c6d))))) (q (q (q (q (w 0x5fc2408681084a 0xcb405640b7816e 0x1fb415f85bb0593 0xdfc1d8851107d6) (w 0x15d216ac437075a 0x1a1c34a863704fa 0x844150809b118e 0x2a108c3ad0902)) (q (w 0xfac3f682bf0592 0x3c0c282110a22 0x3d421b83ad06fe 0x15da007c0b705aa) (w 0x3c0978639024a 0x2dc21b83ad05aa 0x10940bf8184801f 0x1ed405887c30542))) (q (q (w 0xe6419683370692 0x2dc00782e70612 0x3e2007c48106fe 0x1cb42a182e7039e) (w 0x3400383bb0016 0x106c428817d0296 0x241409a889d0f3a 0xe6205bc4811212)) (q (w 0xe9419682ff0aa2 0x1c4404d851f0692 0xb3409487c70ab2 0x1b1c33886970c8e) (w 0x2dc00786a50b8e 0x3e1cd848106fe 0x2de104871b0cd1 0x8c42db40f58902)))) (q (q (q (w 0x52e10685be81f3 0x19c2007c00f01e9 0x12ca07ac6c7084a 0x1094313418584da) (w 0x120400781cf8c32 0x96c38a400f890a 0xb0a06fc2cd01be 0x3c198839905ce)) (q (w 0x18ca007c481016e 0x109432f420d8e12 0x3e434342118d1e 0x8c60fd86c881f3) (w 0x216423181850d31 0x9f61f587ee830b 0x197a150c2090cd1 0x22ca15fc6910842))) (q (q (w 0x108436642c98442 0x2da16ac671059b 0x21dc33042ef8a22 0xc86153839c8637) (w 0x18e42cc81210b71 0x2ac0684121825a 0x16426143378122 0xe7633e86708737)) (q (w 0x207a1d6c1290b59 0xeb430f43b182da 0x5b41ea43ad8c2a 0x63c0a142a98552) (w 0xee626386a28767 0x19ba1e3c8110c09 0x1dec29a43ed8f22 0x1dec0d943f38896))))))) (q (q (q (q (q (q (w 0xbcc3db43fb847a 0xbdc1d243ff85f6 0x1c4425e851f022e 0xffe1ff83790a32) (w 0x7e442f80b30285 0x7ec0da8776882f 0x108e0b5882503f2 0x31e46680c70b55)) (q (w 0x5ba1a1c71f0685 0x89442440218042 0xac40d6416f8456 0x1e9c46a422b8352) (w 0x77419742b1822a 0x42a217c7c30fba 0x12244474445809e 0x21540c682a28897))) (q (q (w 0x1d6a226c3b10352 0xe0c1d2445f8166 0x68c45044798602 0x11fe09485c288fb) (w 0x75e10a81d7081d 0x2e600180090171 0x1e6191807909e5 0x1c6194807109e5)) (q (w 0x59c1f1821d0a05 0xc8e20a887282cf 0x30c04c830500c5 0x8a411186b08187) (w 0x42c36a80d68653 0xca61948904893f 0x129e06886d500d5 0x48c2d184630651)))) (q (q (q (w 0x170c23f8643023a 0x160409385c28653 0xca194c6a10652 0x1643a14033858e) (w 0x11fe0b583d4858f 0xdea08dc3430235 0x1c41343438a26 0x1cfa10cc2190016)) (q (w 0x9405d44b3836e 0x1c0c0c080d701aa 0xfac13e822f005a 0x1ebc158861c804b) (w 0x87c0b084608177 0x1f0415d83ce8303 0x9f64618632845f 0xac61aa809f067d))) (q (q (w 0x1a21aac26705c9 0x19d21e7c05b0056 0x165411485730256 0x165409186748257) (w 0x19d216ec2dd0b6a 0xa0c1118573106e 0x12fe16e811d04c6 0xa1414382670255)) (q (w 0xb742f584bf0bb2 0x10da095c8df023a 0xc1c035426787c6 0x24408542dd80a6) (w 0x131e0ec88a4897f 0x860d680210351 0x14ca265c0890391 0x1224046417782ee))))) (q (q (q (q (w 0xfe41bc408d905e 0x1e1441f4379892a 0x13c6111828087f3 0x20d445f846f1051) (w 0x1c7428c84d9014e 0x11be18785150a76 0x6c21bbc5f106ed 0x4a434f41b1831e)) (q (w 0x13d624480b689e7 0x167a27bc2570e29 0x185227cc6c70716 0x18a2280c62d0406) (w 0x18e2281c69101ce 0x184411d45138ada 0x22fa28ac4dd0aae 0x1f9a27fc34109fe))) (q (q (w 0xd0228cc8bf0e0a 0x4c442b452b85fa 0x14ce07581088a5b 0x87610e82130d15) (w 0x512161c6d50585 0x15ea0a2c1ed11ce 0x7b62de869b024e 0x15dc2dc81250a25)) (q (w 0xcfa29ac12f0a27 0x16e22a0c4270e9a 0x7c40d845498f7e 0xe1432f4145828a) (w 0x18620d8c6710cc2 0x90a0f8c6290842 0x1acc203455187ee 0x103a203c46d0436)))) (q (q (q (w 0x1b4a207c21508ca 0x19ac00e821b07ee 0x154e3ca85b488cb 0x124a2acc21b050d) (w 0x8f4249c2370876 0x12dc26e87410aae 0x15761c286f301ce 0xbfc0fa809b09a9)) (q (w 0x6b410c815f020a 0x16cc073855d00aa 0x121c336865f070a 0x86c330889d0902) (w 0x93c2ac811d0ce2 0x4fa0afc01d0992 0x57c00e821b07ee 0x104209fc4650c32))) (q (q (w 0x86c09f815107d6 0x7da09fc465003a 0x86c46c8145828a 0x866242813e82bf) (w 0x202445b82630501 0x57c39b81650432 0x119409f821b0ece 0xd441d1413f803a)) (q (w 0x5160a281f282bf 0x37a0b2c3bf0a09 0xa5419040df8716 0x5e60bc888483e7) (w 0x52210cc89d0585 0xed40bb41498276 0xc614b803082ef 0x1e2012c1310049)))))) (q (q (q (q (q (w 0xa5c1854079851a 0x30e09880c2852b 0xebc21883cb0815 0x6a420a81ad0092) (w 0x11b40364297831a 0x7ce14c81f280db 0xa52018c3090061 0xf7c20842958536)) (q (w 0xb0e1a888528533 0x214a184c7870b55 0x111c1a34321840a 0xfae462890c875f) (w 0x132413184070039 0x6ba131c01d0e6e 0x22ec412881910fe 0x1ae400e821b02d6))) (q (q (w 0x5140b08262880f 0x3ca0a2c01d0436 0x1acc162816103be 0x1324203805908da) (w 0x9ca079c01d0436 0x3cc1f281a70316 0x1642648287026a 0x514203801d0436)) (q (w 0x7410d83f681e7 0x1bc414c40f381e6 0x7410d855082c3 0xa0423e87888317) (w 0x3cc00e821b050e 0x17dc41f851c834f 0x1a1441f859484c7 0x12d428f82631172)))) (q (q (q (w 0xa1c08e85530232 0x26c43f80550316 0x98e00e821b03ea 0xa662a085090929) (w 0x171c2c2879b0d9d 0x1204243876b0532 0xcec1b7829b0ede 0x17421a840d04c6)) (q (w 0x26c1a780c900b2 0x77c0fa83e90fa2 0x4fc1398105098e 0x474140824f07ee) (w 0x7410d8145050e 0x241402a81a701e6 0x19202ec01d0436 0x2e40218361060e))) (q (q (w 0x12f405d87528087 0x121c3b583a30a52 0x3240198043032a 0x7d43e8809b069e) (w 0x41413684c703be 0x6b43b181690f5a 0x1acc0d3805d035e 0xa1c08e828108da)) (q (w 0x7410d80f3028a 0x2042bb401d8316 0x3741ff403391ea 0x117430681ec8087) (w 0xaaa02ec69b023a 0x27430140658f0a 0x14408840818aea 0x3dc02081128173))))) (q (q (q (q (w 0x684086404181f6 0x37609984628193 0x16cc32f80e70c31 0x47442c812e81e7) (w 0x3dc42c851281ef 0x63401040f7823a 0x3ee02280fa8043 0x171209fc3b90c89)) (q (w 0x14042fc41458612 0x68621086ca8317 0xcda0d3c2030fcd 0x2ac04541df898a) (w 0x1634130862e8117 0x10408641ed84aa 0x7d643a865e8083 0x86e33784270d79))) (q (q (w 0x201212ac4c10a61 0x232130c3310daa 0x52203dc07b003a 0x8ec01e81498332) (w 0x83c2e2403d847a 0xb841c942638aca 0xa6647a85b884e7 0x1f82162c0910a65)) (q (w 0xfca130c3df04c2 0x10343b942e1836e 0xc1e21b843507ae 0x3421b7c4270ae1) (w 0x167a1c9c0d503b6 0x231448743b9884a 0xac638f82b087cb 0x6b21dcc3b90b25)))) (q (q (q (w 0x133c3c543e980aa 0x128425b84dd117e 0x205430143f38972 0xaae1a782aa880f) (w 0x1b9a1eac89b07a9 0x12e438e834105ea 0x1f8a17ac4b50a3e 0xba428843418872)) (q (w 0x154401441190e6 0x119615a8070888f 0xcf223ec4531051 0x5f40df44c186a2) (w 0x7de1de81f703f2 0x1e9a1dec4f30b81 0x211a264c7e70dae 0x10842c944d5800a))) (q (q (w 0x10942c944f38b42 0x10ac21687d88a03 0xaec1d786f48857 0xf6c3e18437053a) (w 0xf7c44e841106c2 0x22d41dd8832875f 0x9b4137800c885b 0x1f6c12481f88a0b)) (q (w 0xf5442a8005004e 0x22bc2f540059136 0x7e621b88510312 0x2122032c35d00c9) (w 0xa1c3ce85eb02fa 0x20c4350417d913a 0x1d5c3f984850972 0x166430285770d46)))))))) (q (q (q (q (q (q (q (w 0x109447b43d58b72 0x1942be856307f2 0x740b783d50a5e 0xd5408e83d7113a) (w 0x7e40be81fb026e 0xf7c115435586e2 0x741aa81890eda 0x7e60fc817d026e)) (q (w 0xa04132890b08b5 0x116a0fcc89d03f2 0x74c395422b87be 0xdc61ef847a86ab) (w 0x1b21eac1330c19 0x18aa0b4c16902d6 0xe141ff80e70912 0x19b436784870d26))) (q (q (w 0x1a8431a85c30652 0x105c24080048653 0xfe6370819302d6 0x6342a1840909d5) (w 0xfe41fb81a903a6 0xfe600e816b0c76 0x1e5a204c01d041a 0x740ca814d0152)) (q (w 0x40407f81b28153 0x406210857e81ff 0x74470889510a1 0x11ee0da88ba829b) (w 0x8c612b82310fcd 0x129441588cb0475 0x13da275c1b709b2 0xe0c39844f7870a)))) (q (q (q (w 0xdbc2bd43818702 0x15dc05088a88a13 0x121624283288143 0x452224c4490691) (w 0x5f447043f387e6 0x1224297417d850a 0x141c295849c8a27 0x29c294851f097a)) (q (w 0xfe61fc859c8a0f 0xde63a0855706f1 0x8f607382570479 0x5d40db81fd0079) (w 0xbf417b87a4807b 0x27c1a982f50232 0xfb40fa8852813f 0xbf644085c482eb))) (q (q (w 0xca21f6c4830651 0x1204194444f889e 0xeae1d583288903 0x722151c4390545) (w 0x10e418f41c98872 0xc5618a8328863f 0x123218ec4390639 0x71419444838872)) (q (w 0x123621c8778838b 0x1f821edc3db0651 0x10e4160452b8872 0x14c621c889a8583) (w 0xca21f3c43907cd 0x10e41c445338d02 0xcce21c83328713 0x10ba007c00f0651))))) (q (q (q (q (w 0x10e4226442f8872 0xcbe21c832e889b 0x201a207c40f0651 0x10e413045418872) (w 0x135621c84d484c3 0xca2265c4390995 0x10e40024329875e 0x28621c80a0800b)) (q (w 0x11220bac43902e9 0x12ec16480b106d2 0x58414042c98442 0x8ae11580b682c3) (w 0xebe1a483170919 0x1221cc04b0cf5 0x1e8c428400582d6 0xe001801d110a))) (q (q (w 0xc72224c40508b5 0x106c3b7837d0536 0x12c004819f080a 0x15460b581ae863b) (w 0x63c2414047808e 0x105c0024553880a 0x254088400582d6 0x80c3b887510ab3)) (q (w 0x114c0a181f90c7e 0xf8c362816510ce 0x10341e8883307ae 0x91c125868f0546) (w 0xbc436384190836 0x924002860b0ede 0x11242a9819f032a 0xa0431f4563880a)))) (q (q (q (w 0x1b6c23981fb0406 0x156427c848f0ab6 0x59436283d708a6 0x5b40a0837110a2) (w 0x14305856302c6 0x1dbc20c86c705e2 0x92c12382490836 0x10343478553032a)) (q (w 0x5062028449033e 0x129441584cf0475 0x136624c853f09b2 0x22141b8815d0d8a) (w 0x154e0db86c70306 0x14bc2be8369085d 0x14ec273849911ae 0x8ec2df84df09b6))) (q (q (w 0x6dc2a9863f04ae 0xdf4023830d0c16 0x1064363804b063a 0x122c0ca86270836) (w 0x67c20281830282 0x73a0a0c449009a 0x9f218ec77104ae 0x114c18e8275084a)) (q (w 0x136213ac0f50a5e 0x14bc10685ff036e 0x9d407a81cf084a 0x21441eb888502ba) (w 0xdf4023830d06e2 0x1034241841b0832 0x504224804d0306 0x63c202819f0096)))))) (q (q (q (q (q (w 0x9f41ce8770808f 0x1094297820d08a6 0xdc40a0840d01ea 0x15641eb8249000a) (w 0xf8c0b288670286 0x106422482a310a2 0x91c20d876f05e2 0x101402381950496)) (q (w 0xe2c1834005833e 0x84429784530b26 0xa040fd80f5084a 0xba42458141000a) (w 0x219c0a1855906e2 0xa8c42883e302ca 0x1dbc17884190892 0x65412582470836))) (q (q (w 0x160cf8405008e 0x18fc31980df0b1d 0xe2c28084f8808f 0x13bc0908276809b) (w 0x7b402684950abe 0x76c21c81cf008e 0xfbc0b281d90836 0x14242819f032a)) (q (w 0x11e2068183080a 0x37e40588ab06e9 0x1c442aa88130771 0xf2c227830d01be) (w 0x13c40a6804d110a 0x10340e780470006 0x1dbc14d86f70832 0x106c0ed843903a6)))) (q (q (q (w 0xfbc0b281d9032a 0x142428405033e 0x1014108840501ea 0xfc2023c00507da) (w 0x12140ca81c307ee 0x5060cf84050832 0x141f684050421 0x95c140820c8387)) (q (w 0xc6c1c28495049e 0x121420681cf01ea 0x70c0028047080a 0x13c410641db8aaa) (w 0x8fc2b8824f04ae 0x79c3a780f3013a 0x240c1815d08d6 0xefc2128897039e))) (q (q (w 0x12141f6819f032a 0x91e202800501ea 0x93c12b84f10c7d 0x39c04e823f0afa) (w 0x57423581e70e9e 0x73c07a8247110a 0x76c26884db101a 0x6540048183077e)) (q (w 0x504242819f080a 0x116c0e18005008e 0x1c2413e4047880a 0x125438c80de8387) (w 0x9b4227804d061a 0x5941e581cf01ea 0x10dc0e383c1110a 0xa04127800304ce))))) (q (q (q (q (w 0x103440682030386 0xa6c0ca80090832 0x10140cf876f05d2 0x11c0fd8141090a) (w 0x141f68211000a 0xdc4202852f080a 0x116c202819f0832 0x48c2df4003880a)) (q (w 0xc3c15840058b3e 0x48c2d540098dde 0x6cc1398490808f 0x11c30240df88a6) (w 0xf1c2fd40478b16 0x474083827f0283 0x55406b4107808e 0x65608e810702cb))) (q (q (w 0x20720cfc11d00c2 0x11c04c81c3860a 0x7c2e441c78c0e 0x33c00fc04500fe) (w 0x181c0ca81c7093e 0x1160cf8047023a 0x1aa067c11d02c9 0x33c022811d020e)) (q (w 0x183c2538112808b 0x11c08e86070452 0xf4c02880cd0196 0x32e02280470282) (w 0x11c02883d30281 0x7c08440cd808a 0x474114860f00c2 0x3340a080c5008e)))) (q (q (q (w 0x70c035401f808a 0x33400f80d10132 0x11c08e86070196 0x17ec307884c803f) (w 0x7c0168047078e 0x7c2008568803f 0x8441c383b8803f 0x11e39086ec808b)) (q (w 0x80c23986dd04ed 0x79400d81e2818b 0x32e1e684368037 0x1822066c60d0b75) (w 0x7ec3f340cf884e 0x50629b847c820f 0x134c26e823b039d 0xd44297416583d2))) (q (q (w 0xe8c05041958636 0x1a8a050c50d0a4a 0x13407a419f8cba 0x1d44212839c809b) (w 0x17bc0dd83408387 0x7b43c986468377 0x76e177852e838f 0x91e35784210cc9)) (q (w 0x91a05ac0b509a9 0x130c2f04247913a 0xcfc39184768493 0x1e9c073834284cf) (w 0x9d6098844484e7 0x185213ec28b0da1 0x15aa0e3c1c703da 0x17e20f6c5ad024e))))))) (q (q (q (q (q (q (w 0x2122139c60304e6 0x88c13fc24701ba 0x11dc229827c8563 0x91c14e427d88e6) (w 0xbbe12384c4853b 0x32178c24708d5 0x91c005400d848e 0x1e12380068017)) (q (w 0xd82183c2470a55 0x91c3ea431d848e 0xd86123836a8687 0x21221b5c2470a85) (w 0x91c0df4375848e 0x9961238264837f 0x1eb215ec2470579 0x91c182438b848e))) (q (q (w 0xe7612384a6860b 0x5ba061c2470185 0x91c130416f848e 0xee6123842c84c3) (w 0x77a1dfc2470a09 0xfbc1ba41df848e 0x2fc23280c0848f 0x1ca406643c185b6)) (q (w 0x10f2066c13301ba 0x1922099c28d051e 0x1e7412343c7884a 0x9fa123c463050e) (w 0x9fa1e5c7290c1a 0x228a13fc3d50e52 0xf8c21887e50806 0x19341c3804287a7)))) (q (q (q (w 0xf1c24386548087 0x164432781230086 0x12243f386168087 0x69c13f8630870f) (w 0x13bc2a284e30ade 0x114c099853f0a96 0x584191816e8267 0x1f9c01e87e887ab)) (q (w 0x12941ea863104ae 0x110c32c853f09de 0xa3c24081b70266 0x185c021828d0ca2) (w 0xf1c32a864f0912 0xf2c2b7403d8cb6 0x47409481270c62 0x19243278043007a))) (q (q (w 0x109c324403d8b62 0xf601e80438ca6 0x4ce14682890981 0x192401e84210cad) (w 0x10942408654807b 0xaac11843e38c92 0x15bc11088248463 0x4cc04d83530cb2)) (q (w 0xa243258679067a 0x4ce01e85fd051a 0x10c01e83f70bf9 0x7ec1c3865a8513) (w 0x18c42d881290512 0x193c01e85fd003a 0x14fc27783c70caa 0xa3414781b50886))))) (q (q (q (q (w 0x175c08c428987c6 0x2214272428d897a 0x143c099885f0166 0xa24395809b051a) (w 0x7431885b10252 0xf42fe816b0c9e 0x39408b403d8086 0xc1421a404380ae)) (q (w 0x2ce109838a80af 0x5da099c6d9022d 0xa2623b847508ae 0xaf2049c3170125) (w 0x111a146c399065a 0x17940d6857503f6 0x241a06ec18d01ba 0x3740b7828107ce))) (q (q (w 0x39c0a9841f0d1a 0x8e40db83f30a06 0x860a8802081bb 0xe9a0a8c351074d) (w 0xbcc1d0415386a6 0x1c9408a418d8f62 0xef4320423983ca 0xaae24080b6851f)) (q (w 0x2da0afc6e902bd 0x122410442bd890e 0x27409285188413 0x2ac1a441258402) (w 0x601e800085e7 0x1cc2149c03d0525 0xf427d4317807a 0xd4e01e8496867b)))) (q (q (q (w 0xeda1c3c03d102d 0xf44714399807a 0xde01e80368743 0x1da188c03d0621) (w 0xf40384077807a 0xe0601e838080e3 0xf0206fc03d01bd 0x85c320403d807a)) (q (w 0xede07e83ea842f 0x27a019c0330531 0x74234409f824e 0x28619d80a08533) (w 0x11540dc8353062d 0x5ac0eb41b983ca 0x80c148847483af 0x1d9421388388523))) (q (q (w 0x9e622c82788677 0x416f84f71079 0x6dc213804305f6 0x4540518117002a) (w 0x1a442f681990cd6 0x7f430084df0a76 0x128c26d84e704ee 0x18a413c878b09c2)) (q (w 0x7fc0fe803f0a06 0x9e426d84e704ee 0x18a42f686ad0f16 0xe0c03840158a06) (w 0xe8c1d382b50022 0x12bc29280c1017e 0x79411c803909ae 0x1c604e81271006)))))) (q (q (q (q (q (w 0xe9c00880e50079 0x30408a86fd0746 0x49c25784a30a4a 0x10ec3894011813a) (w 0xa4c0de80e50706 0x12a425584cd06a6 0x4c039832b011e 0x49c06080bf0572)) (q (w 0x6e403b401383a2 0x39400b83830566 0x45437e83a3074e 0x12b425884b50a52) (w 0x11dc0f381d10026 0x442a684d709c6 0xd74093809d00e2 0x19bc10285708023))) (q (q (w 0x1e741e982348027 0x109c2be857b050e 0x10143fb4017884a 0x1d2c3a782e5077e) (w 0x6bc0d488690e66 0xb940b181ca807b 0x14d4019803d0e96 0x15e201ec127017a)) (q (w 0x16c1cd40718f3a 0xec40f784c280e7 0x171c094864680ef 0xf3c02784c2811f) (w 0x4b4097811d00ce 0x119c1dc407380e6 0x1ca012c7c3004a 0x122c0e74073860a)))) (q (q (q (w 0x114c07a40bd917e 0x2f4268854508ea 0x2743a740bd840a 0xc743e140bd817a) (w 0xffc31940bf8822 0x8e2060c25701ce 0x109c08f412d813a 0x7d208fc1f502b2)) (q (w 0x4be15f8385059a 0x20920b1c2050259 0x6dc0b1419986aa 0x1e2c37f860082c7) (w 0xc0c18883808373 0x1ad425185250086 0x78a021c3850bea 0xa040d481fb02ba))) (q (q (w 0x1e2c120824f0306 0x6f60db84d709c2 0x18b447983210ad5 0xbdc18881188397) (w 0x149423c83a5062e 0x5dc23941d18946 0x744276854d04f6 0x18dc073861483a3)) (q (w 0x2bc015839283c7 0x79e212814a83cb 0x6ca0fac8ef0b59 0x5c08041fd870a) (w 0x3dc03840178ae2 0x23d4484803d023a 0x47400e801680e3 0xf7200bc03d00e2))))) (q (q (q (q (w 0xf140ad82b704aa 0x10fc23984751076 0x134c26885390a8a 0x120422981b7117e) (w 0x240435182050d4a 0x187c1fa857702e2 0x2412038c31b0912 0x1c400e818503d6)) (q (w 0x47401985b9013a 0x5c2bb801d003e 0x1c608e860d002f 0xac414340f786ea) (w 0x1c60388017023a 0x166c2dd81230d31 0x6cc275855e8203 0x22440fa83910a66))) (q (q (w 0x8b408085c50bd6 0x7c08e81fb0452 0x1f341278017003a 0x40603885870b72) (w 0x4040adc11d050d 0x616002869c8203 0x61418d81230a01 0x7414b8028830b)) (q (w 0x10d4218830506c6 0x6740808017030a 0x1f3407b80710346 0x1c409184f28053) (w 0xa441e80290202 0xa411188f08053 0xa9414e4017802e 0x1a417580608053)))) (q (q (q (w 0x14c02d806280c3 0xac08e812105de 0x1c2a02dc0170a6a 0x14414e8007054e) (w 0x8c031400780a6 0x34406a8099000e 0x2bc015805b03ca 0x5c08e85350242)) (q (w 0x16e22e869a800f 0xae00b802b0a69 0x8c0f980610539 0xac05780d10132) (w 0x47400b81210a6a 0xae210828e8047 0xd8c182806182fe 0x5c00385350046))) (q (q (w 0xc64076837c800f 0x1a620e828e8047 0x25c13881a300ae 0x52c13a886d021e) (w 0x924027848701e2 0x14d4003811d0046 0xb2a011c0170242 0x1a7c1f082a5060a)) (q (w 0x14d401784210486 0x85a02bc01702fe 0x5fc02b842100e6 0xe5c1778395002e) (w 0x48401185350686 0xbbc2964057802e 0x15c05580910686 0x48429a8023072e)))))))))) (q (q (q (q (w 0x23c3524023802e 0x18c182806880af 0x21b40a5829d005e 0x13c169804905a2) (w 0x5c0908535023a 0xd0c01781de8093 0x754064402f872e 0xc64045802f021a)) (q (w 0x47402482490122 0x5c0908535000e 0x3c40768248805f 0x5c0908023005e) (w 0x12fc18f4023800e 0xbe14d82e705d6 0x117c04c82750491 0x474017829d051a))) (q (q (w 0x14d40588121000e 0x12c3a4402f802e 0xbc043824901f6 0x8c212814b0902) (w 0xaec00382ad02fe 0x5fa017c345002e 0xc140154049884a 0xbc1a4804b86c6)) (q (w 0x5c0bf85350162 0x5fc0258534805f 0x15240d9404b802e 0x152c2528555047a) (w 0x6dc22984410a7e 0x95c1a48481061a 0x16e426e823c80c7 0x6dc45f807709a6)))) (q (w 0x26c05584810406 0x3e41d6853500c6 0x5c02b801f0046 0xc2c20a802480c7) (w 0x34c2e9053a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1841990940500246534),(1,1941675),(2,1053928081825996833),(3,14429511713),(4,299616249482075199291347124249),(5,98967590600843),(6,98967590600851),(7,121510666362994),(8,164713282907300581937537245383196120678425),(9,1116976275706552375),(10,326707297479799010224456539914513796038687),(11,14429986849),(13,93702598165047054264844328),(14,1581239),(15,12214255649),(16,129208052793517),(17,120410953170977),(18,616566985868119814990397153433),(20,1040449725651321031),(21,131954280882209),(23,7933041313431118340129),(24,8892303533211192443049),(25,10470228001),(27,309515236545769524621889232925),(30,6509830169),(31,33853612532238480413360162),(32,544759510679549847462585991314),(33,71282305685716634040921000708099268631),(34,1053962170041901149),(35,1085497268072366281),(36,12885778465),(37,119311441731617),(38,128653330194523),(43,12885917729),(45,126456722931745),(46,126455179427873),(48,16107700257),(49,4766938250446219592225872358678561),(50,309521583664748077784295014425),(52,5050906845920802476827117482123417),(54,1035928528602734689),(55,12953296957),(58,1059731987518848873676346228762),(59,8671010151720326799393),(60,2028471242300489109506482273075206),(61,14362820694),(64,8043600154838469697559),(65,1085496167016906918),(69,64987511238522682488291475),(70,14362787926),(73,64987621918987124745617555),(79,3579060206902305873945),(80,8701693507767119348545638724198432),(84,5030616993865876554747850454548614),(86,136905372631213),(89,6826119560573819879577),(90,968376186748067955),(91,1966314),(92,8117414164280441520276),(93,86446239720617418101612566),(94,70730240666358874240376857),(95,1121530463808970967),(96,3894532158230787802892022227140639),(97,72843573598554318691221644),(98,36574286156377732552253472),(99,117659959230487),(101,1085494517749571751),(102,106113409425438),(103,126456051654710),(110,338961119060034314135893011926737228128278),(111,517249969361716922252418954640481151582236),(116,15436562490),(121,119859250315291),(122,1917052),(124,119859653066785),(127,114852565094406978030247963),(129,309514329630138465305336471574),(130,12953493683),(131,11806749441829015871520),(141,26297162157915291007500302),(143,126458467721309),(144,12886179873),(146,37783174906860529969782809),(149,14362001441),(150,16926990841650492131721241),(151,131956025860189),(153,19647110820264355939172366),(156,1117024664487215287),(158,203417369329699),(159,136352327729185),(160,2535600816705977789725482202652727),(161,94018043199622),(162,1116998272918429726),(163,1117010367815032890),(164,32040223802816536584192010),(165,128655746220065),(166,9150670556728565178520),(167,99515601338502),(168,12987052816778589241376),(169,12986944724889504055321),(170,14564114486),(172,1884284),(173,12953518113),(175,10588976087196683132960),(176,1121528813870129336),(177,299616248301339463385859964953),(178,579412155650027063224675123222),(179,1085494516071604377),(180,100616522113121),(183,136902151184556),(186,5030577360136991922315807670337568),(187,277330306866150144393750085666),(188,12416524427),(189,13909362977973501091862),(190,1085496166010282144),(191,12885540897),(192,16711606441),(194,128653329702943),(195,5050916748228279694518374927663136),(197,9150449853955188408377),(198,871614364352427296577523671066),(202,136355146047575),(203,136349643407449),(204,127005875413142),(207,136354072559709),(208,136355548954703),(211,96718677800160054364004384),(216,14630494286),(217,14020088512500852293692),(220,299616248522722925113529073690),(221,9187564043226314358899),(222,15791282185049337159706),(223,842273747646120104),(225,128653329965117),(226,100617327632498),(227,105565599793213),(228,819754100241612915),(229,5030498141343689653481935330533408),(231,15704997946),(232,27368130127073746046780194727726509527060727008136879105745528029219299516426),(235,1121528813870047413),(237,128658364301432),(239,64987289796530653948436616),(241,8043645209524696244251),(243,128655745998881),(246,837753100084658209),(247,1925259),(248,16107651130),(250,837755299107913761),(251,8597025012095827361942),(252,8892384591956231037019),(254,114852565094406982325723196),(259,11806208973589042167833),(260,16107659343),(262,15705047104),(264,15705260122),(268,16175046873),(269,16644882552),(270,8043613682685285965914),(277,16712024297),(279,1044962122311319761),(280,517287690242628605853346771535619414253600),(283,12765561280206010277919),(284,16926990841650492131721238),(286,94905288935630121780789279),(289,1884256),(291,1053948428160336029),(292,864771402066083873),(300,27808651527885493341773846),(304,9187564043225978699891),(305,1116976274834137118),(306,106115557187752),(307,36573843362474465589395478),(313,4422025862299828705672540457263126),(316,284745856294081232413839851546),(318,113648177592672550789120056),(319,12953297049),(324,511804786755282129721090455014657052999714),(325,117656066662489),(327,131954281152545),(328,7626953570371634206016490975977494),(330,16107872465),(332,63475468542804654927126617),(334,14228750536),(335,309521584070535900715809177632),(336,16108044394),(337,15705333875),(340,127008761372807),(341,1966194),(350,1966299),(351,16107913306),(352,136903225057395),(353,36574286124867380379582496),(354,56826413324833400894414988),(355,12550774923),(356,1121514517198987417),(358,16107143247),(359,26296202859679909463449626),(362,1966204),(364,269902967976462551764787347462),(366,1085480220876841096),(368,37783396492986988307603485),(375,119311441690777),(376,1040430481446068370),(377,972895731106128019),(378,710606902247952746125117874198),(382,1116976276981882910),(385,12987052816778052313120),(386,16174973137),(387,9187564043225978830963),(388,864791192133902366),(394,118211795902578),(397,1917024),(398,136903762043084),(401,1121528814138876077),(402,10884029392041627942946),(404,1121528813870309490),(407,134704335847539),(409,7785363769252576936051),(410,66498926925102680015872140),(411,65289927079803932852248712),(413,126456320720923),(414,1837523629186318408),(416,1121528812863561843),(432,136903761952921),(437,98968060395688),(438,1121523314298642585),(439,10201391128),(440,1121528814071767211),(442,12081004712),(443,104580053358461655569883162),(444,126035128862779262621941786),(451,15089702383366206349318),(452,837770698042974323),(453,98967590625448),(460,33853944816845430664527916),(462,66799055180945065252061320),(464,15053106169082507141192),(468,118211795427475),(469,129208120270962),(470,105565598990369),(471,75264192533156594436956275),(472,1892487),(473,102815814008966),(475,981886975428763675),(476,9187564043223227007144),(477,124806650757288),(485,106113610784921),(490,1121528814138876097),(492,284755528844466903997535723542),(493,9187564043225643262066),(498,981886983817388059),(500,1392655),(502,1794162),(505,477879613958434222971333853206),(507,15503655095),(508,129205502664768),(509,309521584070553912365539541018),(510,1666466566462398514),(511,29319845736435318991872026),(515,8043618185727237677083),(516,15503646784),(519,9187564043223428407410),(520,136905372786893),(523,7932924208294927843466),(529,571983612040409045366091284506),(533,37783101264017565484982304),(535,9187564043225643245683),(549,136905372426409),(550,1040449173277950067),(557,1917158),(560,12349530278),(567,859166961513258265664530341919),(573,127005942538291),(575,127008761233591),(576,1925234),(577,128657491705971),(578,1532018),(582,1121523865061326963),(585,517286689366230118061172669833153459150879),(589,4612122915974116999197),(590,10551929453568162258958),(592,3449143),(593,3514655),(594,3547451),(601,34758831188952601950732314),(602,3383583),(605,1121530462063755417),(606,3547423),(611,136904768463029),(612,309512515282083774287235506198),(613,950359589014364275),(615,12952510521),(621,3383611),(622,3416379),(625,13872496542762679066649),(629,15975398314778928021559),(631,3547457),(632,106115490029721),(634,1966267),(638,86441553801713007995387935),(639,284752808613717738307371589654),(643,106690950599804599530684447),(644,15436283928),(645,284755528881373903497283764246),(646,3514711),(648,136905372786896),(649,16644530296),(650,126035128903319903525101618),(651,3514715),(652,309519768837001462063827255318),(653,127558852821175),(654,702641815480746012),(658,3514721),(659,15436824666),(662,7969898749689559433364),(663,16644915320),(664,15235113075),(665,933918),(666,12886147105),(672,1121523862913581171),(676,14630494238),(677,3383667),(680,15503646862),(683,3416445),(686,2535585955985303143781221217329166),(688,37783211921949166198521888),(705,136353804386393),(718,15436611648),(724,11409776786),(744,1445724207648178236),(746,80273610948686),(753,36574286084320138514333728),(755,13873000950870357991512),(759,9187564043226314358984),(761,37783175050993312446734415),(768,11806461178467179749408),(774,106114214789273),(825,8043744286519219970071),(833,12986944725439192760335),(853,1053941280395296874),(860,1966310),(877,3449209),(879,837722313356206107),(880,15503646890),(881,26599578134303431016497166),(882,36574286124865180886564896),(888,1121528813870096557),(896,309514328670813196232205615135),(897,1121523864993988761),(899,309521584070576447957808676896),(903,2332704912893443004169322554933270),(904,3383643),(907,2580767),(909,1966187),(910,3449175),(917,127005875388566),(919,1116998272918749241),(921,1966110),(922,16107700288),(932,127005875323022),(933,1884190),(935,1916958),(948,128653061644312),(949,14631010397),(958,136347294523422),(959,571996609764109550677930729494),(965,11585073225236054728730),(974,12953493664),(975,16926990841650492131688462),(979,10551947470165694996502),(980,15704719384),(984,12765709902292852490266),(985,1085494518957400233),(990,10551929453568162258970),(992,1044962122311319752),(993,1121530463808970968),(996,11437373169657520209951),(997,1040450275608019079),(998,12953550881),(999,132506655146153),(1006,1121528813870317752),(1010,15503540393),(1011,11806479192865622130720),(1012,11806479192865622065184),(1016,5050916748228279694518374927654944),(1020,1121523315305160857),(1021,12618090910408166268950),(1023,309521584070535900715876286496),(1030,15704965174),(1037,15436529718),(1038,16107618358),(1042,127005942538390),(1045,11437499272096421175334),(1049,1121528813870399654),(1050,12617969311018801094687),(1052,102265051004955),(1054,1966176),(1056,26296202859679909463449614),(1057,8117490718327281238164),(1062,12953551001),(1063,56826413423925238221193367),(1064,132506856521900),(1065,36574286124867380446691360),(1066,1040455773099180166),(1068,136902151053472),(1069,9150566928848098377817),(1073,1392779),(1076,9799065630),(1081,136905372827879),(1086,120409073991835),(1090,1360011),(1091,1121502422503882782),(1092,15771516958),(1097,37783211921949165929889821),(1110,132506721722511),(1111,14027145377),(1112,15772000422),(1117,127005942538418),(1119,11437499272096421175318),(1134,1085495066498539680),(1138,1053962166686457949),(1142,131954280882240),(1144,12953518233),(1147,1116976276981882958),(1148,9150566947541339070491),(1153,981886981669904411),(1154,12953518237),(1156,12953428125),(1157,132506856513705),(1160,309521584070576445756839034909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c624688730529 0x120403883df0055 0x18c09f806902fe 0x1c156802f0096) (w 0x5c29a81210576 0xbe00b817f03ce 0x12ca015c0170055 0x1040ae872f049e)) (q (w 0xc5419681ab085e 0x30c0738305003e 0xd1c2dc869f0e92 0x1dc0c980590696) (w 0x109c212805b0296 0xeb429a811d0842 0xbc0bf802301f2 0x1c124804f0096))) (q (q (w 0xd2a020c0170242 0xbc02580410156 0x23b2017c0170a6a 0x5c017817f060a) (w 0x12e00b859c8083 0x12c1d480770419 0x10400b85350c72 0x109c02d402f805e)) (q (w 0x5c025c17f0083 0xa74043884280b7 0x2ac04883a90692 0x102c1e483ae80c7) (w 0x1cac11984250296 0x4240ec800d033a 0x34c01680870112 0x47419b83490696)))) (q (q (q (w 0x5fc04880ab00b6 0x8641474069802e 0x1a400b817f0842 0x14c17682e3001e) (w 0x3e1d48023053a 0x79a011c3670a59 0x52a034c17f0902 0x5c212802b0826)) (q (w 0x15a038c01702fe 0xac36d84330bce 0x1cac00f878b09be 0x4fc0bf806900e2) (w 0x364042824f075a 0x42c089834f06d2 0xa74007805300c6 0xbc00b811d0046))) (q (q (w 0x24402d83a90156 0x1aa007c0170242 0x1641244023805a 0x19c00b8007001e) (w 0x3c0908249009e 0xbc0038017023a 0x422007c0170a6a 0x922015c09704d2)) (q (w 0x14413582c5058e 0x14d40078007023a 0x5fa017c0170242 0xbbc02bc2dd0412) (w 0xbc005802d023a 0x5c090800f0a6a 0x14d4016805680b3 0x474090802f0016))))) (q (q (q (q (w 0x35a02bc00f002e 0x14d4016811d02f2 0xa7415d802280b7 0x16402b805b0132) (w 0x3bc015802f0016 0x47400785350242 0xc41044023802e 0x26414e817f0046)) (q (w 0x2c02c805700b6 0x14d409080ef0056 0xbc08e800f002e 0x34016839c8017) (w 0x2ac048802b0216 0x474005824901d6 0x48429a800f000e 0x24a005c02f002e))) (q (q (w 0xb414e800d0382 0x3ac05580910a5a 0x14c12482ef03be 0x484017800b009e) (w 0x1c00b811d0a6a 0x49c2df4007801e 0x1834355400b8afa 0x52c08e826d04de)) (q (w 0x14005814b109a 0x1b1c0fc868e800b 0xdc363400b8916 0x167c0058627036e) (w 0x1aa42f480b704fe 0x2e2df801d0c16 0x19a41ff827f0089 0x141f6868f01ce)))) (q (q (q (w 0x1214313800b0b7e 0x23941ff400b8016 0x19a434780e7001b 0x2da002c5bf000a) (w 0x1431386c703f2 0x6403c40058d1e 0x13fc41a83a7055e 0xb3c4208039014e)) (q (w 0x1f2426b85250a1a 0x2424428400f836e 0xdc2cf80b70456 0x1b1c35485e90b7e) (w 0x182c1f68627036e 0xd74362848b003a 0x237200bc00b0afa 0xdc44288019915e))) (q (q (w 0x11b422d822b03b6 0x2f41f640238542 0x15f400b80230d8a 0x2e00e860b0016) (w 0x1200bc3d700c9 0x1fec34a40058016 0x8e17f84348017 0x42015c29f0b8d)) (q (w 0x39c1da82730b96 0xf64004826706e6 0x3a004c30f0a16 0x1494050815305b6) (w 0x180c30e88bf09ae 0x2600485db0d12 0xbd428386830231 0x1c74148833e801f)))))) (q (q (q (q (q (w 0x962008c6db0942 0xe22016c30f070a 0xdc4370402f843e 0xf6c19883348063) (w 0xe602880ad0de2 0x1a1a010c01d0041 0x10441b040458dbe 0x1c74008800a809f)) (q (w 0x46024814a8017 0x18640a385f30c5d 0x13f2024c07b0c3a 0x714395405782be) (w 0xc9400d40598152 0x16e04d84228037 0xdaa031c3e50176 0x105c29881d30f66))) (q (q (w 0x22c40f783f70352 0x187c313804902d6 0x19619982988093 0x19e351819f07fd) (w 0x11ea032c0b100c9 0x1374264823d03f6 0xa2a034c7a7096e 0x94c0da8289082e)) (q (w 0x60c13b827b0482 0x7bc1fb81a903f6 0x1a435285f50606 0x137436d84e70a3e) (w 0x1e9c25b84b9096a 0x5ac20484290786 0x109402480e700ce 0x5c401f813280d7)))) (q (q (q (w 0x1540fd85f50d6a 0x95c129825106d6 0x1cac0cc8551104a 0x22c4035809b0846) (w 0x39c0b584090852 0xc6a01fc4250092 0x39c01f800d801a 0x74201fc4250092)) (q (w 0x97c072835b06ae 0x15841ff885304ba 0x62c3178453070a 0x172c30a862d0bf2) (w 0x10a41e1861f0c42 0x20ac0b9801a8093 0x10c27684d704f6 0x6e411c825304a2))) (q (q (w 0x1ad430981b70406 0x39c1ff83850bea 0x10e12b81b88037 0x39c00d86a50c0a) (w 0x1ae1c283fe8037 0x19c00d86390c8e 0xf0c01f804901ce 0x6a422680b2807f)) (q (w 0x1260b5816707ee 0xdec17d82f90235 0x12400f80a708de 0xeb409f830f01ce) (w 0xfc003812b0a6a 0x95c02d8068807f 0x1204313405b81ce 0x184a033c03f084a))))) (q (q (q (q (w 0x32034c60500d6 0x19c0738481084a 0x1640a1400d807e 0x22141d881a90902) (w 0x52a02cc16b07ee 0x109401f800d0902 0x216c10787fe801b 0xfda01fc6950aea)) (q (w 0x3f40314067843a 0xd6425a855701be 0x178c27384e906be 0x15d401f820f0fce) (w 0x1a5c229825700ce 0x1874344816b1162 0xe8406f403f8d2a 0xc9c2ab83b7070e))) (q (q (w 0x13a405281b9056e 0x95c06285e30ac2 0x1a5c22981a70a32 0x176c01f86030406) (w 0x120434a861d0d12 0x3431b821101f2 0x17fc0d38670801b 0xfe31986190cde)) (q (w 0x18e337806511ed 0x95c02d81b90bfd 0x1864079866f0ce2 0x19e00680658c66) (w 0x19c2038c5250745 0xde2039c63300b6 0x13a424086690362 0x19c412b8073007e)))) (q (q (q (w 0x34319861901e6 0x5fc006865f00ce 0x16c166400d801a 0x7c415f800d00ca) (w 0x6c0d04065801a 0x19c200dc00d0786 0x6c33785ff0086 0x3403281f101ce)) (q (w 0xa3a00dc00d057e 0x5fa032c01b001a 0x1cd4032801b0842 0x34155401b801a) (w 0xe3c1d2400d8036 0x121c006401b8602 0xed400083a080cb 0x38409d80a506b6))) (q (q (w 0x1ffc062856101c6 0x114c02187010a32 0x18c03d404384ae 0x32031c66f06a2) (w 0x66c1cc400d87da 0x124400d8303071a 0x155c29287e90366 0x153c2a3854d09de)) (q (w 0x1ea00dc45304ae 0xd44412857d0162 0x11cc23881fb041e 0x146c1eb84250036) (w 0x145200dc4530546 0x7ec2a388bb036a 0x19a4031829f08e2 0x3d412b84530036))))))) (q (q (q (q (q (q (w 0xa8c28d816b07ae 0x2dc21481cf0a5e 0x80c02180f48037 0x73c00d880d036e) (w 0x44032852f0636 0x34032820d00ca 0x6e05a806c801b 0x1ec00d80cf007d)) (q (w 0x157c101835109de 0x114c0d985610e0e 0x3a40ac82570436 0x6c243811e8037) (w 0x8f200dc00d0486 0x136c38885570926 0xfe12b84e709d2 0x6e006801b08b5))) (q (q (w 0x9da021c03b0291 0xb62031c40d0ba2 0x1ec424780a50076 0x155408a81170482) (w 0x152c25e84a50a2e 0xee1c2853f0a7a 0x6e006801b0b39 0x3400d848108b5)) (q (w 0x3409482428037 0x36006859d0036 0x6e1308365060d 0x2fc18e832f0691) (w 0xd941a040678822 0x1144031887280db 0x1f743e1825703f6 0x12ea031c1550c26)))) (q (q (q (w 0xc4c014407388a2 0xd22014c3490696 0x8b41b484bb07fa 0x29c04e807b0ae2) (w 0x1de30c81b70136 0xf5c0f4843b08e1 0xbfc041843702ba 0x1b6c250851f02a2)) (q (w 0x127437184b9096a 0x59203cc351014e 0x6bc0c1815d00de 0x109402a8839035a) (w 0x6dc297800500f2 0x7440680a707e6 0x121c18d81cf016e 0xbbc014406f80f6))) (q (q (w 0x244413f85928053 0x19bc04e85710ce2 0x20e203cc01d0bfe 0x2f41f9857104fe) (w 0x17fc1f68079090e 0x203cc66f003a 0xc6419e85d5006a 0xa43e5834905ae)) (q (w 0x198c04d80a3014a 0x20e41f940018ba6 0xd6c1ab800104fe 0x19bc03c834f11ee) (w 0xfb4037801d0bfe 0x109424380048003 0xa400086188053 0x4243831a8003))))) (q (q (q (q (w 0x15d410280088003 0xf94073835104fe 0x29c00e83f311f2 0x8140bd84e28013) (w 0x15d434b803588a6 0x101c034406f8d2a 0x1a600e85ff0c06 0x1612037c08100dd)) (q (w 0x145c2928571031a 0x39c1f981bd013a 0x6f2037c01d00de 0x9fc1f2876b00e2) (w 0x39c035406f80de 0x1c647b885b032e 0xddc1d282f70cbd 0x128c28b8525022e))) (q (q (w 0x1dac1f981bd0136 0xd3c038827f07ca 0x1a4004807b00de 0x9fc1f240098002) (w 0xe1422983ff0396 0x18b430e86190c5e 0x2600080690012 0x5342b88013002d)) (q (w 0x6bc065834a802f 0x15404d834f05fe 0x45c08a83a3074a 0x96c1bc84b70a42) (w 0x1ec00b827f0b26 0x39c212838500ae 0x14bc0e7800501ea 0x1a415584810422)))) (q (q (q (w 0x1662004c0010012 0x15dc13f86a505c2 0x1a1c02286a302c6 0x24000801d0c0a) (w 0xc6a000c0090c3e 0x2400080178902 0x1ec05380dc8003 0xec11680728013)) (q (w 0x28c04e80770ae2 0x3742e981b701ce 0x4bc1ff86710012 0x7440e871b107a) (w 0xaf415f80e7016e 0x62004c1f10002 0x121c288816f06e2 0x400483df02c2))) (q (q (w 0x641ea84828033 0xaac004c0010012 0x31c08180168033 0xbfc0e780f50422) (w 0xf541f6822d0652 0x2400c81610a22 0xf2a000c01d0002 0xe7c3fd4009823a)) (q (w 0x6f40fd850d0e1e 0x7c003812b02b6 0xafc0f880e7003a 0x7c05382bd107a) (w 0x4003812b003a 0xf5c13e85a4802f 0xdd446e86f104de 0x8ec06d81830fca)))))) (q (q (q (q (q (w 0x134c2a784dd0f16 0x7ec12788bf09d6 0x6dc0ad82850f3a 0x7400f80a7023a) (w 0x5c00080070256 0x7d400481ec802f 0x2600080170c3e 0x120400bc2470309)) (q (w 0x60048001023a 0x116a002c0050d39 0x9fc28440098002 0x27400cc0010676) (w 0x56401a821a8077 0xcec00c890502de 0x400480210076 0x142200cc0090902))) (q (q (w 0x20ac0fd800111e2 0x57412084df0942 0x1540d681af0306 0x6f404e84a3022e) (w 0x120400c81b707e6 0x440d40098012 0x214a004c009003a 0x90a00cc707099e)) (q (w 0x2600480358002 0x5e004811d002d 0xdd402e822906dd 0x4740ad80210f3a) (w 0x40048127002e 0x40744009806a 0x263a580018012 0xbf200bc0010e65)))) (q (q (q (w 0xb842c3801904fe 0x16dc2a485c50efa 0x6600085ad0b8e 0x19bc47b801302e9) (w 0x6624380188027 0xee411284c70505 0x8642c83df11ba 0x5c01080190b71)) (q (w 0xbca00cc0090002 0x43a740218632 0x14ca00cc019006b 0x742d580190002) (w 0x16ca00cc1350002 0x171417085b70052 0x16b400c85871112 0x241ea80010b8e))) (q (q (w 0x42dc8035002e 0x5e003812a8013 0x157c07f839107f5 0x33427585870b8e) (w 0xf41428565049e 0x1f3200cc1b7023a 0x8b4443803304de 0x56c0fd80190b8a)) (q (w 0x2400085ad0b72 0x742d580350902 0x50400b40018002 0x95c2db85490ac2) (w 0x343a540098b8e 0x8c0a840178002 0x7621582788033 0x8f2011c2010259))))) (q (q (q (q (w 0x8c2014c4fd0e2e 0x136c29284e70aaa 0x42ce403389c2 0x564019823c806b) (w 0x90c3a58527023e 0x5c07481b7006a 0x1204000804b090e 0x17143be80088077)) (q (w 0x7842e28309090e 0xec03285ad0b5e 0x403288890002 0x7741dd40098076) (w 0xd3c3fc87dd0f86 0x27c053800f0ad6 0x187c30c85ad075a 0x2401d80010c2a))) (q (q (w 0x54073801c807b 0x1cd4399812f0182 0x415f883d05aa 0x5624381f107ea) (w 0x5200ec1290e65 0x1cd200ac00100c2 0x7441e40458002 0x17c086401d808a)) (q (w 0x1f0c28883390222 0x1b400d831d053a 0x61c0e3824f0822 0x6ea00dc001070a) (w 0x36400d808d007a 0xec0f085ad07fe 0x430a80150012 0x18bc30f83850c32)))) (q (q (q (w 0x1aa00dc4870c3a 0x191c31b863303c6 0xf600085af0c72 0x961ef80250919) (w 0x1dac2c28045809e 0x1a5c48183ff0046 0x542e386a50ce2 0xf400d81b70076)) (q (w 0x3a011c009090e 0xd3c1b4808d0ce6 0x4942cb8575004a 0x1a1c2ed865f006e) (w 0x6dc0f086890b6e 0x961c287f0801f 0x23427381070e05 0x49401484db0aee))) (q (q (w 0x3c01285b9047a 0x121c0f0803d0046 0x2401d801507be 0x482007c01b036e) (w 0x40078535008a 0x3e004803b002a 0x1f743fc82270771 0xa6c246401b86c2)) (q (w 0x6e1ef801b06d2 0xec00483230029 0x82004c481001e 0x343be400f86d2) (w 0x2405b40158002 0x8e004845a8043 0x400680090e9d 0xd743b488f68053)))))))) (q (q (q (q (q (q (w 0x4c408940378a5e 0x123437880510672 0xf7c1b4801b0f86 0x147417888628037) (w 0x1c0c007801b044e 0x20cc0dd816d0f52 0xa41ef82a3024a 0x1d3c07a80210046)) (q (w 0x240e78001041a 0x8441bf839107da 0xc6c0e780250fe2 0x2400080f5041a) (w 0x4401480230042 0x1d2004c0090002 0x2440e400f8a2e 0x6c00083f88037))) (q (q (w 0x16c15e82be8043 0xb540f887330d72 0x7405b801b0042 0x21403e81088037) (w 0x67420b886900a2 0x6bc44282130716 0x5a41fb81a90092 0x342d581670b8a)) (q (w 0x16e400d80090002 0x76000800d002e 0x74000800d0a65 0x16e417e802a803b) (w 0x98c2d685c500b2 0x400685ab0b5e 0x7600e80170012 0x16ac2e2802b00b1)))) (q (q (q (w 0x16bc13185ad0012 0xbf400b8001001a 0x3400e81310b72 0x2c4412401d8002) (w 0xd44449807b03f6 0x171c00a89110722 0x16bc2d685c50a66 0x16ac00e8587002e)) (q (w 0x16e40048001001a 0x126a00ac001001a 0x98c2dc85c705fa 0x742c385af002a) (w 0x14d200ac001001a 0x12402c401d8002 0x16ac00e80170036 0x1c0048001001a))) (q (q (w 0x2440d4007802a 0x26c0078236801b 0xb412b830f01ce 0x564293811f00f6) (w 0x3424084870592 0xd422d80e90486 0x82c021400d800e 0x1f9c3f4823f0cc6)) (q (w 0xfc01983ff040e 0x149c08f855d01ce 0x12040ac848704ae 0x3a4284824307ea) (w 0x34003803508b6 0x22c41dd400d8e96 0x5ac01781cf001f 0x242fc851b03ae))))) (q (q (q (q (w 0x17ea00ac01b07be 0x5e00480010812 0x5ac017800f0545 0x5c031851b03ae) (w 0x6c1ef8009002a 0x2032007c00d000e 0xca411783ab0062 0x6c1ef80090a22)) (q (w 0x360068007001e 0x44a007c0010096 0xd84263809700a6 0xdb43ee854104c2) (w 0x429a81210442 0x24006801f023a 0x1c00d800f07be 0xe40b383b8801f))) (q (q (w 0x5fc29a8041081e 0x47400f800f0242 0x240008007001a 0x1e24580018036) (w 0x2004c1c10001 0x644000400d8912 0x561258000801f 0x200bc0eb0001)) (q (w 0x1214000401b849a 0x7e0c48000803b 0x2010c18f0001 0x213c0004023848a) (w 0xa60df8000804b 0x2015c2650001 0x112c000402d90fa 0xc627a8000805f)))) (q (q (q (w 0x2019c1f70001 0xecc00040358a26 0x60be80008073 0x118201dc00d08b5) (w 0x7c0d2838b042a 0x1094009403d8302 0x1c18d8005101a 0x242c1c5802b09e2)) (q (w 0x3c00f80310076 0x3d402681b2800b 0x180427485570422 0x7f407a4013841a) (w 0x13a42ab831b0422 0xfe406820d0c02 0x3c07a40418a5e 0x11cc09e81768087))) (q (q (w 0x152c36d830d04f6 0x147c291808b09de 0xd6c1d280370a52 0xc6c10883850dca) (w 0x114c12f843505fe 0xe2c0e684290786 0xaa401c801f0f9e 0x10c00782a30076)) (q (w 0xc10680410406 0x7c3e7838b012a 0xa8c00382a90072 0x3c002803b0062) (w 0x10e007880c806f 0x3c02180370a5d 0x8340e18040806f 0x1400380370083)))))) (q (q (q (q (q (w 0x6418d4037801e 0x80c13e854d0a4a 0x14bc046880d041a 0x11c01b87c107ae) (w 0xa8c018803b0006 0xe2001c005001e 0x1f3c1c580090762 0x7c01d80310546)) (q (w 0x42001c00f0006 0xc002c11d0002 0xfa001c031001e 0x1f94015852f049e) (w 0xc00d80070076 0x213411a4011801a 0x1f9401581050502 0x2e200cc0030076))) (q (q (w 0x9403e83490432 0x1f940e484cb06d6 0x218c0a7401b8076 0xaa4011801b0012) (w 0xa8c008803b0006 0x4a004c031001a 0x2402040138386 0x340088019000e)) (q (w 0x80c1f4879e800f 0x8343a7880d014e 0x64003808d0a5e 0x340018011036a) (w 0x74018800d000a 0x2a002c0150007 0x1ef405384b9032a 0xb0c2dc4007901a)))) (q (q (q (w 0x114c00381450a92 0x1e106852f01ea 0x2603f80870699 0x2e002802d0005) (w 0x832008c8ad0001 0x241e680110026 0x16a400b81ad0352 0x160c3bf40098076)) (q (w 0x4dc0fd83cd018e 0x401582810022 0x6b401a81a90fca 0x2034004808d000e) (w 0xc06c803b006a 0x341518031000a 0x3400040078016 0x48400b85a88003))) (q (q (w 0x1c08e80310002 0x600e80050006 0x5ac151800f0351 0x7401d80010272) (w 0x9c20b88548007 0xf4423f80290066 0x7c01082a30f66 0x4001816b001e)) (q (w 0x40b581a90076 0x16a2000c01d0076 0x17bc033802500fe 0xee428886f10582) (w 0x741518371005e 0x2142001c03b001a 0xf7c006800302ae 0xe01d80010062))))) (w 0x5ac0d7803d0351 0x1d80010006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h72 h79 h87 h88 h95 h97 h103 h112 h123 h125 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1400,(R u125 Z2731 125),Z4039⟩,⟨(R u65 Z446 65),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u127 (R u125 Z3161 125) 127),Z4121⟩,⟨Z675,Z2013,Z3691,Z675⟩,⟨(R Z1021 u88 88),Z2330,Z3937,(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),Z1430,(R u63 (R u55 Z2814 55) 63),Z4057⟩,⟨Z522,Z1763,Z3333,(R Z4138 u112 112)⟩,⟨Z780,(R Z2116 u97 97),Z3759,Z780⟩,⟨(R u82 Z1119 82),(R (R Z2456 u47 47) u64 64),Z3957,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1473 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4075⟩,⟨Z590,(R u98 Z1836 98),Z3489,Z4158⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2195 u47 47) u59 59),Z3849,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1267,(R u98 (R u82 Z2587 82) 98),(R Z3977 u79 79),Z1267⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z1516,Z2991,(R (R Z4105 u103 103) u112 112)⟩,⟨Z630,(R u34 Z1922 34),Z3595,Z630⟩,⟨(R u87 Z948 87),Z2252,Z3881,(R u87 Z948 87)⟩,⟨Z1341,Z2679,(R Z4000 u112 112),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1407,(R u125 Z2744 125),Z4044⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3165 125) 127),Z4125⟩,⟨Z718,(R u72 Z2056 72),Z3718,Z718⟩,⟨(R u87 Z1051 87),Z2337,Z3942,(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1437,Z2859,Z4061⟩,⟨Z541,Z1792,Z3412,Z4143⟩,⟨Z787,(R u34 Z2135 34),Z3764,Z787⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2511,(R Z3962 u79 79),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u125 Z1491 125),Z2948,(R Z4079 u103 103)⟩,⟨Z598,(R u98 Z1841 98),Z3521,Z4162⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2219 u111 111) u123 123),Z3860,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1285,Z2623,Z3984,Z1285⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z1532,(R Z3016 u126 126),(R Z4109 u103 103)⟩,⟨Z638,(R u98 Z1943 98),Z3615,Z638⟩,⟨(R u87 Z960 87),Z2259,Z3923,(R u87 Z960 87)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2690,Z4007,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1421,Z2776,Z4048⟩,⟨Z486,(R u34 Z1719 34),(R (R Z3199 u61 61) u64 64),Z4129⟩,⟨Z722,Z2086,Z3733,Z722⟩,⟨(R u87 Z1064 87),Z2345,Z3947,(R u87 Z1064 87)⟩⟩,⟨⟨(R u72 Z186 72),Z1441,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4065⟩,⟨Z548,(R u34 Z1810 34),Z3439,Z4148⟩,⟨(R u72 Z814 72),(R u98 Z2154 98),Z3794,(R u72 Z814 72)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2539 u97 97),(R Z3967 u79 79),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u72 Z287 72),Z1501,Z2965,Z4087⟩,⟨Z613,Z1887,Z3572,(R Z4167 u126 126)⟩,⟨(R u82 Z906 82),Z2229,Z3866,(R u82 Z906 82)⟩,⟨(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),Z3991,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1548 u126 126),(R (R Z3092 u59 59) u64 64),(R (R Z4113 u103 103) u126 126)⟩,⟨Z653,(R u98 Z1950 98),Z3620,Z653⟩,⟨Z970,Z2276,(R Z3928 u103 103),Z970⟩,⟨Z1381,Z2697,Z4012,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1426,(R Z2801 u126 126),(R Z4053 u103 103)⟩,⟨Z498,(R u98 Z1737 98),Z3318,(R Z4134 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),Z2103,Z3741,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R (R Z2376 u112 112) u126 126),(R Z3952 u112 112),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1447,Z2912,(R Z4070 u112 112)⟩,⟨(R Z560 u79 79),(R u34 Z1815 34),Z3463,Z4154⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3835,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1251,(R u34 (R u18 Z2561 18) 34),(R (R Z3972 u79 79) u112 112),Z1251⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z1507,Z2971,Z4099⟩,⟨Z618,(R u34 Z1911 34),Z3579,Z618⟩,⟨(R u82 Z912 82),Z2239,Z3875,(R u82 Z912 82)⟩,⟨(R u82 Z1325 82),Z2655,Z3996,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1630 u31 31) u64 64),(R (R Z3118 u123 123) u128 128),Z4117⟩,⟨(R Z668 u79 79),(R u55 Z1970 55),Z3639,(R Z668 u79 79)⟩,⟨(R u82 Z998 82),(R (R Z2300 u47 47) u61 61),Z3933,(R u82 Z998 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u55 Z2703 55),Z4034,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1401,Z2733,Z4040⟩,⟨(R u65 Z447 65),(R (R Z1655 u95 95) u128 128),(R u127 (R u125 Z3162 125) 127),Z4122⟩,⟨Z694,Z2016,Z3697,Z694⟩,⟨Z1023,Z2331,Z3938,Z1023⟩⟩,⟨⟨(R u65 Z127 65),Z1432,(R u63 (R u55 Z2817 55) 63),Z4058⟩,⟨Z524,Z1769,Z3337,(R Z4139 u112 112)⟩,⟨Z781,(R u34 Z2122 34),Z3760,Z781⟩,⟨(R u82 Z1120 82),(R (R Z2458 u47 47) u64 64),Z3958,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1478,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨Z593,(R u98 Z1837 98),Z3491,Z4159⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2196 u47 47) u59 59),Z3854,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,Z2594,(R Z3978 u79 79),Z1273⟩⟩,⟨⟨(R u72 Z401 72),Z1527,Z2994,(R Z4106 u103 103)⟩,⟨Z632,(R u98 Z1936 98),Z3596,Z632⟩,⟨(R u87 Z950 87),Z2253,Z3918,(R u87 Z950 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2680,Z4004,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1411,(R Z2749 u119 119),Z4045⟩,⟨Z455,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3166 125) 127),Z4126⟩,⟨Z719,(R (R Z2058 u103 103) u112 112),Z3719,Z719⟩,⟨(R u87 Z1052 87),Z2339,Z3944,(R u87 Z1052 87)⟩⟩,⟨⟨(R u72 Z172 72),Z1438,(R u55 Z2863 55),Z4062⟩,⟨Z542,(R (R Z1794 u97 97) u103 103),Z3417,Z4144⟩,⟨Z790,(R u34 Z2137 34),Z3767,Z790⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),Z2525,(R Z3964 u79 79),(R (R (R u87 Z1178 87) u88 88) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u125 Z1493 125),(R u125 Z2956 125),Z4081⟩,⟨Z601,Z1850,Z3546,Z4163⟩,⟨(R u82 Z901 82),(R (R Z2221 u111 111) u123 123),Z3861,(R u82 Z901 82)⟩,⟨Z1286,Z2624,Z3985,Z1286⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z1534,(R Z3017 u126 126),(R Z4110 u103 103)⟩,⟨Z650,(R u98 Z1944 98),Z3616,Z650⟩,⟨(R u87 Z961 87),Z2265,Z3924,(R u87 Z961 87)⟩,⟨Z1369,Z2691,Z4008,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1423,Z2782,(R Z4049 u126 126)⟩,⟨Z489,(R u34 (R Z1729 u2 2) 34),(R (R Z3200 u61 61) u64 64),Z4130⟩,⟨Z723,Z2091,Z3735,Z723⟩,⟨(R u87 Z1065 87),Z2351,(R Z3949 u103 103),(R u87 Z1065 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1442,(R (R Z2908 u88 88) u119 119),(R Z4067 u103 103)⟩,⟨Z554,(R u34 Z1811 34),Z3456,Z4150⟩,⟨Z815,(R u98 Z2157 98),Z3816,Z815⟩,⟨(R (R Z1205 u8 8) u23 23),(R u34 (R u18 Z2551 18) 34),(R (R Z3969 u79 79) u103 103),(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R u72 Z288 72),Z1502,Z2966,Z4091⟩,⟨Z614,Z1898,Z3574,Z614⟩,⟨(R u82 Z907 82),Z2230,Z3868,(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),(R Z3993 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1551 u126 126),(R (R Z3093 u59 59) u64 64),Z4114⟩,⟨Z663,(R u55 Z1961 55),Z3632,Z663⟩,⟨(R u18 Z971 18),Z2285,Z3929,(R u18 Z971 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2699,Z4014,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1427,(R Z2804 u126 126),Z4054⟩,⟨Z512,(R u98 Z1739 98),Z3325,(R Z4135 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),Z2106,Z3745,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R Z2378 u112 112) u126 126),Z3954,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1469 u31 31) u61 61),Z2922,Z4072⟩,⟨(R Z564 u79 79),(R u98 Z1826 98),Z3465,Z4155⟩,⟨(R u18 (R u1 Z836 1) 18),Z2170,Z3837,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1259,(R u98 (R u82 Z2577 82) 98),(R Z3974 u79 79),Z1259⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z1510,Z2972,(R Z4101 u126 126)⟩,⟨Z621,(R u34 Z1916 34),Z3589,Z621⟩,⟨(R u82 (R Z916 u66 66) 82),Z2240,Z3876,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1328 82),Z2656,Z3997,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1631 u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z4118⟩,⟨(R Z670 u79 79),(R u55 Z1974 55),Z3641,(R Z670 u79 79)⟩,⟨(R u82 Z1000 82),(R (R Z2302 u47 47) u61 61),Z3934,(R u82 Z1000 82)⟩,⟨Z1394,(R u55 Z2704 55),Z4035,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1404,(R u125 Z2735 125),(R Z4041 u112 112)⟩,⟨(R u65 Z449 65),(R (R (R Z1656 u88 88) u95 95) u128 128),(R u127 (R u125 Z3163 125) 127),(R Z4123 u126 126)⟩,⟨Z695,(R Z2034 u8 8),Z3706,Z695⟩,⟨Z1043,Z2332,(R Z3939 u126 126),Z1043⟩⟩,⟨⟨(R u65 Z128 65),Z1433,(R u63 (R u55 Z2820 55) 63),Z4059⟩,⟨Z529,Z1780,Z3339,(R (R Z4140 u112 112) u126 126)⟩,⟨Z783,(R u34 Z2125 34),Z3762,Z783⟩,⟨(R u87 Z1167 87),(R (R Z2459 u47 47) u64 64),Z3959,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z231 65),(R u125 Z1480 125),(R u125 Z2944 125),Z4077⟩,⟨Z594,(R u98 Z1839 98),Z3496,Z4160⟩,⟨(R u82 (R u65 Z864 65) 82),Z2198,Z3858,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1277,(R u55 Z2595 55),(R Z3979 u79 79),Z1277⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z1528,Z2995,(R Z4107 u103 103)⟩,⟨Z633,(R u98 Z1937 98),Z3613,Z633⟩,⟨Z951,Z2257,(R Z3919 u79 79),Z951⟩,⟨(R (R Z1364 u31 31) u59 59),Z2681,Z4005,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1412,Z2753,Z4046⟩,⟨(R Z483 u2 2),(R u34 (R u1 Z1668 1) 34),(R (R u125 Z3175 125) u126 126),Z4127⟩,⟨Z720,Z2064,Z3722,Z720⟩,⟨(R u87 Z1053 87),Z2341,Z3945,(R u87 Z1053 87)⟩⟩,⟨⟨(R u72 Z184 72),Z1439,(R u55 Z2869 55),Z4063⟩,⟨Z546,(R (R Z1795 u97 97) u103 103),Z3432,Z4145⟩,⟨Z793,(R u98 Z2148 98),Z3773,Z793⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R Z2537 u97 97),(R Z3965 u79 79),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1494 u95 95),(R u125 Z2957 125),Z4083⟩,⟨Z607,Z1866,Z3553,(R Z4164 u126 126)⟩,⟨(R u82 Z902 82),(R (R Z2222 u111 111) u123 123),Z3863,(R u82 Z902 82)⟩,⟨Z1288,Z2630,Z3986,Z1288⟩⟩,⟨⟨Z406,Z1538,Z3071,(R Z4111 u103 103)⟩,⟨Z651,(R u98 Z1948 98),Z3618,Z651⟩,⟨(R u87 Z962 87),Z2269,Z3925,(R u87 Z962 87)⟩,⟨Z1370,Z2692,Z4009,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1424,Z2783,Z4050⟩,⟨Z491,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z4131⟩,⟨(R (R Z747 u31 31) u47 47),Z2093,Z3737,(R (R Z747 u31 31) u47 47)⟩,⟨Z1074,Z2362,Z3950,Z1074⟩⟩,⟨⟨Z194,Z1444,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4068⟩,⟨Z558,(R u34 Z1812 34),Z3460,(R Z4151 u126 126)⟩,⟨(R u72 Z817 72),(R u98 Z2158 98),Z3823,(R u72 Z817 72)⟩,⟨Z1235,(R u34 (R u18 Z2557 18) 34),(R Z3970 u79 79),Z1235⟩⟩,⟨⟨Z300,Z1503,Z2968,Z4093⟩,⟨Z616,(R (R Z1901 u97 97) u103 103),Z3575,Z616⟩,⟨(R u82 Z909 82),Z2233,Z3873,(R u82 Z909 82)⟩,⟨(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),(R Z3994 u103 103),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1606,(R (R Z3094 u59 59) u64 64),(R Z4115 u112 112)⟩,⟨Z664,(R u55 Z1964 55),Z3635,Z664⟩,⟨(R u18 Z981 18),(R (R Z2297 u47 47) u61 61),Z3930,(R u18 Z981 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2700,(R Z4015 u126 126),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1428,(R u63 (R u55 Z2808 55) 63),Z4055⟩,⟨Z518,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3327,(R Z4136 u112 112)⟩,⟨Z777,(R Z2114 u97 97),Z3756,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2379 u112 112) u126 126),Z3955,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1470 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨Z565,(R u98 Z1827 98),Z3467,Z4156⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2191 u47 47) u59 59),Z3840,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1260,(R u98 (R u82 Z2583 82) 98),(R Z3975 u79 79),Z1260⟩⟩,⟨⟨(R u72 Z388 72),Z1513,Z2977,(R Z4103 u103 103)⟩,⟨Z622,(R u34 Z1917 34),Z3591,Z622⟩,⟨Z917,Z2242,Z3878,Z917⟩,⟨(R u82 Z1329 82),Z2670,Z3998,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1644,(R (R Z3120 u123 123) u128 128),Z4119⟩,⟨Z671,(R u55 Z1977 55),Z3651,Z671⟩,⟨(R u82 Z1011 82),(R Z2324 u111 111),Z3935,(R u82 Z1011 82)⟩,⟨Z1395,(R u55 Z2713 55),Z4036,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1406,Z2736,Z4043⟩,⟨(R u65 Z450 65),(R (R (R Z1657 u88 88) u95 95) u128 128),(R u127 (R u125 Z3164 125) 127),(R Z4124 u112 112)⟩,⟨Z714,(R u72 Z2053 72),Z3716,Z714⟩,⟨(R Z1046 u23 23),Z2333,(R Z3940 u79 79),(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1436,(R u63 (R u55 Z2823 55) 63),Z4060⟩,⟨Z531,Z1781,Z3341,Z4142⟩,⟨Z784,(R u34 Z2128 34),Z3763,Z784⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z2460 u47 47) u64 64),(R Z3960 u126 126),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u125 Z1482 125),Z2946,(R Z4078 u126 126)⟩,⟨Z597,(R u98 Z1840 98),Z3498,(R Z4161 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2217 u111 111) u123 123),Z3859,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1282,(R u55 Z2600 55),(R (R Z3980 u79 79) u126 126),Z1282⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z1529,Z3007,(R Z4108 u103 103)⟩,⟨Z634,(R u98 Z1942 98),Z3614,Z634⟩,⟨Z952,Z2258,Z3921,Z952⟩,⟨(R (R Z1366 u31 31) u59 59),Z2682,Z4006,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1413,Z2761,Z4047⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1669 1) 34),(R (R Z3198 u61 61) u64 64),Z4128⟩,⟨Z721,Z2076,Z3724,Z721⟩,⟨(R u87 Z1063 87),Z2343,Z3946,(R u87 Z1063 87)⟩⟩,⟨⟨(R u72 Z185 72),Z1440,(R (R Z2906 u119 119) u128 128),(R Z4064 u126 126)⟩,⟨Z547,(R u34 Z1800 34),Z3437,Z4146⟩,⟨Z796,(R u98 Z2151 98),Z3774,Z796⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R Z2538 u97 97),(R Z3966 u79 79),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u72 Z275 72),Z1500,(R Z2962 u123 123),(R Z4085 u112 112)⟩,⟨Z612,Z1875,Z3560,(R Z4166 u126 126)⟩,⟨(R u82 Z903 82),Z2223,Z3864,(R u82 Z903 82)⟩,⟨(R u18 Z1290 18),(R (R Z2641 u119 119) u123 123),Z3988,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1540,Z3087,(R Z4112 u103 103)⟩,⟨Z652,(R u98 Z1949 98),Z3619,Z652⟩,⟨Z967,(R Z2271 u112 112),Z3926,Z967⟩,⟨Z1375,Z2696,Z4010,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1425,Z2795,Z4051⟩,⟨Z497,(R u98 Z1736 98),Z3317,(R Z4132 u126 126)⟩,⟨(R (R Z748 u31 31) u47 47),Z2094,Z3739,(R (R Z748 u31 31) u47 47)⟩,⟨Z1076,Z2364,Z3951,Z1076⟩⟩,⟨⟨(R u1 Z195 1),Z1446,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4069⟩,⟨(R Z559 u79 79),(R u34 Z1813 34),Z3462,Z4153⟩,⟨(R u72 Z820 72),(R u98 Z2160 98),Z3833,(R u72 Z820 72)⟩,⟨Z1248,(R u34 (R u18 Z2560 18) 34),(R Z3971 u79 79),Z1248⟩⟩,⟨⟨Z315,Z1504,Z2969,Z4095⟩,⟨Z617,Z1905,Z3578,Z617⟩,⟨(R u82 Z910 82),Z2235,Z3874,(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),Z2647,Z3995,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1629 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z4116⟩,⟨(R Z667 u79 79),(R u55 Z1968 55),Z3637,(R Z667 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2299 u47 47) u61 61),(R Z3931 u112 112),(R u18 Z983 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u55 Z2701 55),(R Z4016 u126 126),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1429,(R u63 (R u55 Z2811 55) 63),(R Z4056 u112 112)⟩,⟨Z519,Z1746,Z3328,(R Z4137 u112 112)⟩,⟨Z778,(R Z2115 u97 97),Z3758,Z778⟩,⟨(R u82 Z1109 82),Z2448,Z3956,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1471 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4074⟩,⟨Z588,(R u98 Z1828 98),Z3488,(R Z4157 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2193 u47 47) u59 59),Z3841,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1262,(R u98 (R u82 Z2586 82) 98),(R Z3976 u79 79),Z1262⟩⟩,⟨⟨(R u72 Z394 72),Z1515,Z2978,(R Z4104 u103 103)⟩,⟨Z628,(R u34 Z1918 34),Z3593,Z628⟩,⟨(R Z940 u23 23),Z2243,Z3879,(R Z940 u23 23)⟩,⟨(R u82 Z1332 82),Z2678,(R Z3999 u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1653 u88 88) u95 95),(R (R Z3122 u123 123) u128 128),Z4120⟩,⟨Z674,Z2011,Z3670,Z674⟩,⟨(R u82 Z1012 82),Z2329,Z3936,(R u82 Z1012 82)⟩,⟨Z1399,(R u55 Z2716 55),(R Z4038 u103 103),Z1399⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
