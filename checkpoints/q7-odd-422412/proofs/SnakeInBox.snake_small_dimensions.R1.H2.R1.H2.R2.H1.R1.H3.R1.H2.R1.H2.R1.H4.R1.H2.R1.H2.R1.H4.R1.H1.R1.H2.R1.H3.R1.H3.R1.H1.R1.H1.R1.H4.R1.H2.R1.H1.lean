import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2396903 : Store4 := (node (node (node (node (node (lf 147462) (lf 8053997622) (lf 147462) (lf 147462)) (node (lf 1417385) (lf 1785946) (lf 1417385) (lf 1417385)) (lf 13893165191) (lf 137453719216330)) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (lf 129204361732267) (lf 22415007758) (lf 15638225095)) (node (node (lf 10671562903) (lf 3490127) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 16309248211) (lf 9224444023324234301610)) (node (node (lf 1288047087694561294) (lf 123155906297886) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 101167352135830) (lf 14497235094) (lf 1990771))) (node (node (node (lf 9799024774) (lf 136904835801273) (lf 9799024774) (lf 9799024774)) (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 14564270279) (lf 14832853205)) (node (node (lf 96217938911367) (lf 3490079) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 1071971074416623758) (lf 130857454813350)) (node (node (lf 10671546515) (lf 3490145) (lf 10671546515) (lf 10671546515)) (lf 133602945163411) (lf 14564368595) (lf 16175194319)) (node (node (lf 87971601760398) (lf 1425454) (lf 87971601760398) (lf 87971601760398)) (lf 1515577) (lf 15101272277) (lf 138005018599635))) (node (node (node (lf 13355835527) (lf 1121530463204868280) (lf 13355835527) (lf 13355835527)) (node (lf 12282355879) (lf 2031736) (lf 12282355879) (lf 12282355879)) (lf 15638143177) (lf 23623114784)) (node (node (lf 927828394254614662) (lf 3506479) (lf 927828394254614662) (lf 927828394254614662)) (lf 1360113478899384334) (lf 132506252353737) (lf 1908841)) (node (node (lf 12282224791) (lf 3457393) (lf 12282224791) (lf 12282224791)) (lf 16443154611) (lf 14832836821) (lf 16040943791)) (node (node (lf 270367) (lf 131953610063926) (lf 270367) (lf 270367)) (lf 1116994424494424216) (lf 16711885001) (lf 1099011914909499570))) (node (node (node (lf 13624500363) (lf 16846250203) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 129207314768011) (lf 123709823778976)) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 1728595) (lf 16712016073)) (node (node (lf 745503) (lf 3383707) (lf 745503) (lf 745503)) (lf 3825655847) (lf 14564352151) (lf 24696987696)) (node (node (lf 794657) (lf 123159127523406) (lf 794657) (lf 794657)) (lf 1630279) (lf 9150593986187708924056) (lf 134706416484532)))) (node (node (node (node (lf 1138823) (lf 8121032793) (lf 1138823) (lf 1138823)) (node (lf 1482921) (lf 131956428636256) (lf 1482921) (lf 1482921)) (lf 13893165191) (lf 137453652033738)) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (lf 129204361715851) (lf 183623744012302) (lf 15638225063)) (node (node (lf 10268893319) (lf 3539279) (lf 10268893319) (lf 10268893319)) (lf 132503030849705) (lf 14698569875) (lf 15906717868)) (node (node (lf 88521357582479) (lf 1294366) (lf 88521357582479) (lf 88521357582479)) (lf 828762948696850582) (lf 14497136790) (lf 138005152948451))) (node (node (node (lf 2617434119) (lf 136905574121688) (lf 2617434119) (lf 2617434119)) (node (lf 11745435815) (lf 1966192) (lf 11745435815) (lf 11745435815)) (lf 15638012103) (lf 15101305045)) (node (node (lf 113810124955783) (lf 3522847) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 1071970524325265550) (lf 127558517047462)) (node (node (lf 12282159251) (lf 3514795) (lf 12282159251) (lf 12282159251)) (lf 100067639189650) (lf 14832804051) (lf 16175194287)) (node (node (lf 10671538318) (lf 113261912113206) (lf 10671538318) (lf 10671538318)) (lf 136901614297269) (lf 16711885013) (lf 133605898215603))) (node (node (node (lf 11208417415) (lf 136904768684216) (lf 11208417415) (lf 11208417415)) (lf 12282290311) (lf 129207314800843) (lf 193520556769312)) (node (node (lf 927837190347636870) (lf 3522863) (lf 927837190347636870) (lf 927837190347636870)) (lf 1071953480082866342) (lf 123159329751240) (lf 983145)) (node (node (lf 12282159239) (lf 3482023) (lf 12282159239) (lf 12282159239)) (lf 12416622741) (lf 16443449557) (lf 1958095)) (node (node (lf 6509830175) (lf 133053121708086) (lf 6509830175) (lf 6509830175)) (lf 175925618933792) (lf 16711884953) (lf 1126033512673722546))) (node (node (node (lf 1171471) (lf 2056431) (lf 1171471) (lf 1171471)) (lf 12416589993) (lf 128656686538890) (lf 123709555343520)) (node (node (lf 14161436819) (lf 3522881) (lf 14161436819) (lf 14161436819)) (lf 401455) (lf 14698586323) (lf 16712016041)) (node (node (lf 1802400) (lf 86871619387416) (lf 1802400) (lf 1802400)) (lf 101717107957911) (lf 14564253847) (lf 202317723664432)) (node (node (lf 10805829785) (lf 133054732320846) (lf 10805829785) (lf 10805829785)) (lf 13893181639) (lf 23220412498) (lf 991347)))) (node (node (node (node (lf 1204359) (lf 8121032761) (lf 1204359) (lf 1204359)) (node (lf 12081004712) (lf 136354475212896) (lf 12081004712) (lf 12081004712)) (lf 1630343) (lf 123709890978005)) (node (node (lf 113810124955787) (lf 3359007) (lf 113810124955787) (lf 113810124955787)) (lf 128654404575370) (lf 183623744012302) (lf 15637995687)) (node (node (lf 12282175639) (lf 3359067) (lf 12282175639) (lf 12282175639)) (lf 100617462112403) (lf 16309182611) (lf 16108069036)) (node (node (lf 10738720918) (lf 123156980039726) (lf 10738720918) (lf 10738720918)) (lf 101167352037526) (lf 14094483606) (lf 138005152948435))) (node (node (node (lf 10134610055) (lf 136905574121656) (lf 10134610055) (lf 10134610055)) (node (lf 12282306727) (lf 136355683172466) (lf 12282306727) (lf 12282306727)) (lf 14564335817) (lf 123160135155924)) (node (node (lf 113811198697607) (lf 3359023) (lf 113811198697607) (lf 113811198697607)) (lf 166029477404710) (lf 123709085573321) (lf 130857454583974)) (node (node (lf 100615985488007) (lf 3539297) (lf 100615985488007) (lf 100615985488007)) (lf 133052988022930) (lf 16443416787) (lf 1958123)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 15101272265) (lf 1126034063570518226))) (node (node (node (lf 11476787339) (lf 16846315755) (lf 11476787339) (lf 11476787339)) (lf 819750800968704134) (lf 120410416439435) (lf 123709823844560)) (node (node (lf 188435) (lf 3375425) (lf 188435) (lf 188435)) (lf 1071953480082833550) (lf 131955422773448) (lf 16712081641)) (node (node (lf 6715326495144419672198) (lf 3506545) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16443187381) (lf 16443482325) (lf 1958063)) (node (node (lf 270361) (lf 136351656640566) (lf 270361) (lf 270361)) (lf 1745097) (lf 136904298930389) (lf 136905641320661))) (node (node (node (lf 3154370575) (lf 2048238) (lf 3154370575) (lf 3154370575)) (lf 15637881001) (lf 128657491845258) (lf 16309379299)) (node (node (lf 12147925139) (lf 3547567) (lf 12147925139) (lf 12147925139)) (lf 7583703087) (lf 16309199059) (lf 136905372803241)) (node (node (lf 1802388) (lf 123155503644696) (lf 1802388) (lf 1802388)) (lf 101717107859607) (lf 14161600663) (lf 1085498367919587536)) (node (node (lf 15100813471) (lf 136353267253326) (lf 15100813471) (lf 15100813471)) (lf 1646791) (lf 120960977617098) (lf 991287)))) (node (node (node (node (lf 1204363) (lf 8120901689) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (lf 14027399367) (lf 15101305051)) (node (node (lf 113811198697611) (lf 3473695) (lf 113811198697611) (lf 113811198697611)) (lf 11879686315) (lf 1071971074416656582) (lf 130857454813382)) (node (node (lf 100615985488019) (lf 3375457) (lf 100615985488019) (lf 100615985488019)) (lf 133602945179827) (lf 1089990970819895442) (lf 1974511)) (node (node (lf 10738720910) (lf 131953073193006) (lf 10738720910) (lf 10738720910)) (lf 100617260679318) (lf 1777753) (lf 134706483716307))) (node (node (node (lf 11208351879) (lf 136905573990584) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 1982578) (lf 100617059360903) (lf 100617059360903)) (lf 15638077641) (lf 193520556769312)) (node (node (lf 113811198828687) (lf 3457327) (lf 113811198828687) (lf 113811198828687)) (lf 166029477404686) (lf 132505178595529) (lf 130857051930790)) (node (node (lf 10671546503) (lf 3375473) (lf 10671546503) (lf 10671546503)) (lf 12416622771) (lf 14295916693) (lf 16040943823)) (node (node (lf 2214846489) (lf 123157516910646) (lf 2214846489) (lf 2214846489)) (lf 833265998702641304) (lf 16711950553) (lf 1126034063570387122))) (node (node (node (lf 13624270987) (lf 16846315739) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 129206509461643) (lf 123709823844512)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (lf 1071952929991475342) (lf 131956429430984) (lf 16175145161)) (node (node (lf 119309428072601) (lf 3539313) (lf 119309428072601) (lf 119309428072601)) (lf 1499191) (lf 16443416725) (lf 16040714415)) (node (node (lf 6509830169) (lf 1490998) (lf 6509830169) (lf 6509830169)) (lf 1736904) (lf 136904298930377) (lf 136905641320629))) (node (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (lf 96218878664843) (lf 22415007814) (lf 16242262243)) (node (node (lf 1237015) (lf 3359055) (lf 1237015) (lf 1237015)) (lf 7583703087) (lf 14295916691) (lf 1117024664621220008)) (node (node (lf 1302559) (lf 113260301500446) (lf 1302559) (lf 1302559)) (lf 101167352135846) (lf 14497235142) (lf 1085498367650955440)) (node (node (lf 123156108132504) (lf 1687630) (lf 123156108132504) (lf 123156108132504)) (lf 1695943) (lf 137453719216338) (lf 942135)))))
set_option maxRecDepth 65536 in
private def p2396903 : Prog := (q (q (q (q (q (q (q (q (w 0x992149c14102bd 0x43407b40bf817e 0x89612c822484cb 0x8e211dc2230475) (w 0x88611480f30442 0x8b2114c19d034d 0x894123422d84b2 0x8e604c81be844b)) (q (w 0x4a214ac00d0251 0x964127429784ca 0xa6e111822a8533 0x89a14ec0bd01e5) (w 0x1aa113c22f04a6 0x33c065422f80a2 0xa7e0a4826484a7 0x22150c0910351))) (q (q (w 0x902151c2690046 0x912118c2310496 0x3fc093424184b2 0x88e1118232848b) (w 0x19a119c09101cd 0x96411f4067804a 0x48c152c24704b3 0xaa60da828a854f)) (q (w 0x182155c091016d 0x89c03042218442 0x1ec03242ad8162 0x29c052407b8082) (w 0xac609780f6855f 0x4aa034c02b00d1 0xa6411f42b38226 0x94410f8236847f)))) (q (q (q (w 0x2f405d8266843f 0x5040c142378156 0x3fc0954251842e 0x74c122426783a6) (w 0xa660a880f6848b 0x3da15ac0fb024d 0x5920b4c16902da 0x5dc07b42b78202)) (q (w 0xaee0a580f68573 0x82c10980d503f1 0x4b609680f6857b 0x3da15fc04700c9) (w 0x92c12a41318262 0x9560a081608497 0xb060e78113024d 0xb0e0b2810902c1))) (q (q (w 0x6b20c7c225031d 0x582112c10f020e 0x4d40ca42c582de 0xb260da81de858f) (w 0x59215cc1750571 0x92c12442cb81fe 0x92e012806a8493 0x6ba166c03901c1)) (q (w 0x8e40d742cf8206 0x6d41054239834e 0xfc115806085a3 0xa940c8422b847a) (w 0xa9c0c9423d8242 0xa9e07f815e854b 0x94a169c1b503b9 0x2a40e140db81b6))))) (q (q (q (q (w 0xb420e1c1dd03be 0x94e0ba81dd83ea 0x58216ac1d30439 0x4e40af40418082) (w 0x47e08f817b01f2 0x58c0af8039028d 0x71c0db81a68273 0x3f40d3417b81fa)) (q (w 0x8a60e68228836f 0x60216bc0fd02bd 0x73410e41198232 0x6bc08581a885b3) (w 0x41608281628217 0x4e20ccc1310331 0x4e216dc0f5020e 0x3da16ec0f501fa))) (q (q (w 0x13c08242df8312 0x39406780cc85c3 0x5c40b142e381ce 0x5ac07b42e581fa) (w 0x6e40db416b82e2 0xb440aa82bc836f 0x5441324155836a 0x25c06e809484cb)) (q (w 0x6ae0b181ab0026 0x43c15e42e78426 0x90408f42bd81ea 0x68e0d180e4823f) (w 0x68a120c06d00b5 0x96408f41a38412 0x6740e681b6823f 0x74c07f81a685d3)))) (q (q (q (w 0x40414a816285d7 0xbb602582ca852b 0x582097c12f0569 0x85416c42b5828a) (w 0x77e04d81de85b3 0x6b2167c093059d 0x51a081c0930206 0xe415342ef8292)) (q (w 0x8e2178c0ff02c6 0x76a179c1a70222 0x7e2124c1930492 0xe400442f582a6) (w 0x4040b142f78026 0xbee03e806485f3 0x7b217ec18b01ed 0x6740a9c1530292))) (q (q (w 0xc06013812a85ff 0xabe05a82af016d 0x454093826502f9 0x57c17b81628607) (w 0x54410c817e860b 0x2208dc0f70236 0xaec0c04307806e 0xa7c0b141818306)) (q (w 0x5040f9429f8252 0x7b406881f28577 0x32c0f941ed8282 0x5e2065c14103da) (w 0x46c0c1417980ae 0x60e04880e48237 0x69c0d780990129 0xadc0a4816283db)))))) (q (q (q (q (q (w 0x3fc0d741018202 0xc2607e80f683e7 0x32a185c0ff03d9 0xa7c16540cb842e) (w 0x3fc0d6429f81fe 0x3c00881ae861b 0x58407e811a801f 0x6d40d4401182ca)) (q (w 0x66c0c5812c8237 0x4b40cd430f832e 0x7c00e825e8623 0x72e0e580b28627) (w 0x2ca18ac19d035d 0x1aa18bc09b012e 0x4c05a40338066 0x54052406b801a))) (q (q (w 0x25c0408317016a 0x4c40ca40978136 0x27408881be814b 0x424114409d8412) (w 0x6ec0d441118222 0x6ee0dc80f6832b 0x37a114c10f037d 0x754155431781a2)) (q (w 0x2ce00a80b28557 0x39406f80370199 0x2ce05980b4819b 0x98218cc1d50439) (w 0x66a18dc07100f2 0x5b414c431d82d2 0xbfe10a82fe82db 0xaea169c1c705a5)))) (q (q (q (w 0x74c0f942bb842e 0xb6e08682da83e7 0x42185c1d30615 0x72409740118596) (w 0xa7e0e9829e825f 0x39a18fc08f05c5 0x6fa064c0470192 0xb1a085c1a90216)) (q (w 0x3820d4c0f50296 0xc2068c20d01a2 0x38605a80b3001a 0x7e2050c0a10395) (w 0x42414c41bf829a 0x37a084c16102ca 0xbd410941cb8122 0x1440c141f9841a))) (q (q (w 0x31606280de858f 0xa12106c1b50419 0x8c409042f583f6 0x4240bf4121815e) (w 0x8413c42318282 0xc8e0f080cc8643 0x652192c11505ed 0x5d40cb408b8116)) (q (w 0xae40cd41758332 0x66611380ae832b 0x37c059806b060d 0x332035c0910306) (w 0x7c05740898112 0x8403040b38176 0x37e05e81d8819b 0x66e14881fd04ed))))) (q (q (q (q (w 0x392113c0590501 0x2c4079808701d2 0xae60da821281cb 0x21213dc1fb04f5) (w 0x16413140a7814e 0xc9e1138262860f 0x1ce039807704b5 0xb5203bc27b04f9)) (q (w 0xbcc0b1427b842e 0x12c029800884fb 0x9f607f827c8653 0xa9c16e83250489) (w 0xbac17982390452 0xa22085c10b01fe 0x3fc0b1422983f6 0x3fc0e982968473))) (q (q (w 0x8be00d822e8513 0xa82118c2170461 0x3ac068429783aa 0x1ae0ea806a81a3) (w 0xaca0d4c1490351 0x43415e42a1839e 0x13602680688567 0x222034c051060d)) (q (w 0x26408540838106 0x74c17581f304fa 0x26616b80f68113 0x482085c14505d9) (w 0xec171401f803e 0x8ec14e40e781ce 0x64c124824d040a 0x87c14e4121817a)))) (q (q (q (w 0x2f4101820703b6 0x80e0eb812a828b 0x49a102c03b0599 0x44c0c042078562) (w 0xb40eb82ae843f 0x51c15b402d811e 0x38a047c0050202 0x74c0f581ad013a)) (q (w 0x5c094409d83e6 0x406159813481c7 0xad209ac2f10011 0xc2414941ad8092) (w 0x92600f827e83d7 0x91c14380790321 0x1bc130411f823e 0xb42037c07304ba))) (q (q (w 0x1d412e407383ee 0x2ec124419180f2 0x62c0dd820a848f 0x36e01b80da8377) (w 0x84c0d581d5036d 0x66c0dd81b903ce 0x26407e816300d2 0x47c140818b05fa)) (q (w 0x5a4034c27f0502 0x1a60348151031a 0x22a04cc1450241 0x28c194408b83aa) (w 0x47e110825e81fb 0x4860fe81ff0519 0x48413981fb04e9 0x5160d981da8243))))))) (q (q (q (q (q (q (w 0xb4415c80d5037d 0x58e06a80ee82a3 0x6ae0758317041d 0xbea0d9c19f035d) (w 0x8b405741bb80a2 0x88602982f883fb 0x84a092c0210249 0x664030415b82b6)) (q (w 0x3ac18b820c8333 0xd40058000841b 0xa6c11180610162 0x2e0a182ca8003) (w 0xb4c05481c70591 0x1861278144806b 0x2a611d822301c9 0x6ba058c11d0405))) (q (q (w 0x68410540e58122 0x3cc06c80ac823b 0x84a056c23b0446 0x4da06cc20b02c6) (w 0x74156410d821a 0x50e0608084803b 0x67a08dc1c70235 0x5160f98267022e)) (q (w 0xc020b1c1c9040d 0x86408c420783ae 0x82e10c821e8233 0x27607f809d0595) (w 0x3fc00182890609 0x3e18581f3001e 0x6020f3c1e702bd 0x36c0f7421f802e)))) (q (q (q (w 0x1400380308447 0x8ee19082608063 0x4ba061c0c30285 0x72407d82b101c6) (w 0x50e14c815481c7 0x4d2124c1ff04d9 0xa541228129002e 0x97e0b582d084bb)) (q (w 0x81a130c1cd0629 0x4d407f826d822e 0xbfc08880f684e7 0x40e0e981028223) (w 0x40a13ac1d3059d 0x82c0cf427d836a 0x40c0dc827504f6 0x41404e808e8207))) (q (q (w 0x40c04980030652 0x1418f408f84fa 0xe001802c8127 0x66a016c2d9051d) (w 0x1f40cb409d81ae 0x4160b5809c8207 0x3dc08381e702f5 0x3dc17481c70386)) (q (w 0x6d40b581dd05a2 0x41e04e81ff051e 0x36e10780db03e1 0x6f60de81df0425) (w 0x32c00380490021 0x3a008c2170282 0x4f407b404983a6 0x69405b41c3854e))))) (q (q (q (q (w 0x7dc04280d9013e 0x5840af80db0082 0x8e011808b03aa 0x1ec07780d300b9) (w 0x70c0f28069041e 0x6b417080090046 0x6dc18c808b0022 0x35c082809d03aa)) (q (w 0x57a008c1ff051e 0xc640f481e3023a 0x10611182108047 0x41404e80230021) (w 0x392008c1ff051e 0x8fc0ed402383aa 0x27e06782328117 0x2c610180190161))) (q (q (w 0x48a069c20902c1 0x31c061408b8116 0xc32035c1cb00d6 0x3d407140c383a6) (w 0x74c07f825c818f 0x366130828e81af 0x6ca06dc2bb051d 0x7a071c21b0432)) (q (w 0x9a41418279017e 0x2fe1268192803f 0x3960c581310329 0x1ce01a80730109) (w 0x1c603a807104b5 0x5f203ac0c10141 0xa3a050c11505be 0x85c14740c18282)))) (q (q (q (w 0x4760f7828e81df 0xa3a0a0c215051d 0x7840cf418b833a 0x67e0f4828e833b) (w 0xa3a0a3c1e1028d 0x7d4147413d827a 0x6b6128828e834b 0xa3a09cc1e10271)) (q (w 0x7840aa41b384a6 0x6de149828e82ab 0xa3a0e5c1e105b5 0x32c147415382a6) (w 0x7760f082e28197 0x2220efc231051d 0x78403b408983c2 0x20e0f0808280ef))) (q (q (w 0x482073c1e101cd 0x1a4147412183c2 0x78e0f5828e80d3 0x6fa0a8c1e102a1) (w 0x7840fc41bf83c2 0x79e0f082ee83cb 0xa3a0a2c1e10289 0x7840a1410b8216)) (q (w 0x446088828e8287 0xa3a049c1e10125 0x70c14740418082 0x7a612a828e8387) (w 0xa3a064c0c9051d 0x9ec147406b80d6 0x4060f0810083d7 0xa3a071c1e101c5)))))) (q (q (q (q (q (w 0x5ac0b0407380e6 0xee02382330076 0x1720a3c1a9028d 0x7ec148403d807a) (w 0x97409e812c8353 0x5fa0f0c1d302be 0x61c03441ef81de 0x36c01b81de83e3)) (q (w 0x3040f740378196 0x36e0b581208197 0x24a0fac01b0479 0x5640f0405380a6) (w 0x31c07b409381fe 0x7860138328818f 0xfc049806f0331 0x9a411b801b008a))) (q (q (w 0x1be0b1826303c2 0x35c07182250301 0x24e156808703a6 0x24c03683110635) (w 0x9a411b806f0272 0x56401f816303c2 0x172037c01b04c6 0x1be037814f0296)) (q (w 0x99a049c19d03e5 0x8940e1406f80de 0x2ec00e40e3828a 0x1c409a80e3010e) (w 0x88402281d30252 0x7601f826302b2 0x88400480190555 0x74134803902b2)))) (q (q (q (w 0x5c004401d80de 0x5641108039003a 0x7b200bc15d00de 0x10c0e782730316) (w 0x7600b815902ba 0x1540ae801301b1 0x4e01c8017003a 0x5c13180590491)) (q (w 0x2040e240138026 0x87c0e08225012a 0x44c0e7826d002a 0x2416082a10432) (w 0xa84089800d02c6 0x5c01c80130276 0xbdc0f9401382ba 0x4c060819d002b))) (q (q (w 0x741038048803b 0x67409d815d002e 0x5200bc0130182 0x3040ce8017022a) (w 0x89407b40138026 0x5740ac825d05ee 0x4c140401583a6 0x35a009c26300b2)) (q (w 0x5240cb401782b2 0x4c03e812d0296 0x1440094017802e 0xbac0878136803b) (w 0x4ec08a80148087 0x4a41588042802b 0x67c10d801700c6 0x4c0ac815d0272))))) (q (q (q (q (w 0x12403381348093 0x540098159009e 0xb44021401585aa 0x4f40ce812101ae) (w 0x7400b8015029a 0x45c004401582b2 0x4c01c804f002a 0x340128008802b)) (q (w 0x57401c81d30256 0xa9c11c8013002a 0x32009c16b001b 0x54c007401582de) (w 0x5040e7818b001a 0x341328244801f 0x6340a58108802f 0x2e025800a803b))) (q (q (w 0x11c00380050065 0x1e0628322800b 0x49c0af81690219 0x340b980888067) (w 0x10e04880c88073 0x5d201ec03d01e1 0x79c165404781ca 0x4540d64049801a)) (q (w 0x31c0a48302809f 0x1560e480ff001a 0x16606880eb02b5 0x45405080fb0065) (w 0xe403f805a8067 0x52408c812d033a 0x5c1228033004a 0x4540e98267001a)))) (q (q (q (w 0x83200bc055009e 0x27c0c140258122 0x354067811c8067 0xbf40e581f08073) (w 0x15603c8286809f 0x2d405b809b014d 0x1be0c3824080c7 0x1ec0c840718636)) (q (w 0x65a037c07100de 0x1b40b4830f009e 0x13c036831c809f 0xc62027c05500de) (w 0x18c0c1405581de 0x772019c0910066 0x444006406f8062 0x9c05882aa80e3))) (q (q (w 0x3fc08580030012 0xcc07e82aa8007 0x99c08b832880f3 0x5a4006407b853e) (w 0xce0ea803280ff 0x872037c09100de 0x73411380818432 0x2560118268810f)) (q (w 0xaba04dc15d01cd 0x9a200cc2ab0032 0x2c004409f83aa 0x22005c275002e) (w 0x77a003c091000e 0x1140ef4017807e 0x1ac04b803901e2 0xe606081c701de)))))))) (q (q (q (q (q (q (w 0xfc0b3818f0199 0xb7c0c482c303c6 0x9a413f80c103de 0x89c0438039008b) (w 0x11201cc2870352 0x1160d4822700aa 0x8ec05e80170331 0x154134401780be)) (q (w 0x114141801700ab 0x13c0d482270072 0x7ac11340178336 0x76200bc1a9002e) (w 0x8405e800104ae 0x5b40f1403984d2 0x6a400b80cb030a 0x6f40394017844e))) (q (q (w 0x9640914045838e 0x50c0b8815480bf 0x5fc0b5815080d7 0x582039c06b0432) (w 0x37412f816b037e 0x69c08d805903ca 0x1cc0e381b5033a 0x95a02cc017044e)) (q (w 0x8405e81db0002 0x7340fa807880e7 0xe602c828b0072 0x59c121822b02c1) (w 0x5f203cc2a50246 0xb7c03c801b0032 0x24401180f90136 0x5c0dc819d03aa)))) (q (q (q (w 0x8e04d81ae8033 0x9a403982a9002d 0xe411381b10032 0x3e40b382e68033) (w 0x90c12681250326 0x8414580bd0002 0x640ce829704d2 0x9fc02c80170072)) (q (w 0x3d40b881e28003 0x3bc16f817e8033 0x5c00cc0190182 0x20a000c2270002) (w 0x4143402181da 0xe60ff82770003 0x68402081a503c5 0x30407781e9036e))) (q (q (w 0x4113816b006e 0x3201bc0170072 0x744134403981b6 0x16605182688083) (w 0x9a2014c02904d1 0x2441344073816a 0x9e013826880f3 0x9a2017c02f04d1)) (q (w 0xaac134408383ae 0x24614b8268810f 0x9a204bc2c704d1 0x9cc13440118022) (w 0x7e055801e8137 0x9a203ac07504d1 0x2ac007403b8076 0x160558004801f))))) (q (q (q (q (w 0x9a2021c04304d1 0x18c1344025804a 0x1be037826880c7 0x9a2010c02104d1) (w 0xcc13440a181c2 0x1e00382688067 0x9a2001c00304d1 0xbf402d405380a6)) (q (w 0x5e00b826280b7 0x2741318013006d 0x95c06f40118022 0xa2c00880bd015a) (w 0x641934011809e 0x40a01bc09d03fe 0x41400c801500d2 0x440ff8037013a))) (q (q (w 0x1f40234011820e 0x660088276802b 0xbc00c80510065 0x3ac003402f802e) (w 0x21c0398059014e 0x68a003c0790042 0x7cc00480c30096 0x9c03c808f0136)) (q (w 0x20c00c808f000e 0x6403c8093005e 0xb402a8002804f 0xc9a001c0270032) (w 0xe4007402780aa 0x2a405f400f8006 0x34028801b02ce 0x7ec05e828500f6)))) (q (q (q (w 0xc007802d0452 0x4bc1054003802e 0x7401e400f8226 0x814046806500ae) (w 0x144165804901ce 0x1c40078017001a 0xafa001c0030032 0x124102813f02f2)) (q (w 0x2240bd800b02ca 0x67407f800d00a2 0xe00b819b0006 0x92c14f802b0011) (w 0x66c00180510216 0x22001c07f002e 0x1b402682bf00ce 0x440018277002e))) (q (q (w 0x6400080038026 0x1da004c2630003 0x5940b380f9054a 0xcc073801b02c2) (w 0x484001805100f2 0xa9413f400b8012 0x5840b2816701f2 0x1e400380e70036)) (q (w 0x14c00580410006 0x1e00c800900a2 0x25c048802301a5 0x24028809f00f2) (w 0x1c0ce800b0032 0x14403c81dc800f 0x2c01d82f48017 0x1c004801104de)))))) (q (q (q (q (w 0x18411680b2800f 0x1c04c80bd04d6 0x2e00882710006 0x184116822f015d) (w 0x2400381fb017a 0x1e143828b0016 0x10c01980290545 0x3600c800b80a2)) (q (w 0x802004c009000e 0x2400380110132 0x7c00440078516 0x202003c003000e) (w 0x3a410940098082 0x6ec003400f8362 0x8d2009c0170032 0x3cc08f80f900be))) (q (q (w 0x2840a380b902be 0x240378031007e 0x18c00d80e90006 0x5bc0d5809f0646) (w 0x6403c80070026 0x2e4045811e8013 0x3e4162803f0142 0x24404a80230362)) (q (w 0x18c00d8009033a 0x5bc0d5832301d2 0x27c00380130006 0x26013801900f2) (w 0x76a00dc1010329 0x8d4127829d001e 0x8dc18981fd001f 0x24009800302de)))) (q (q (q (w 0x6a004c28b000e 0x4c004800300fa 0x2cc13f401b800e 0x8dc001800f045a) (w 0x4c004801b001a 0x5dc03e805a801b 0x240098007001a 0x212003c04f0516)) (q (w 0x1e4010819d00ea 0x4413b8091004a 0x172004c007036a 0x5bc05282d102ae) (w 0x5c003800100d6 0x4c40b78044801b 0x5c000800d0366 0x60278263000e))) (q (w 0xd2004c0090351 0x23406880850266 0x1440ee81b505ca 0x540018005000e) (w 0x400c81a9000e 0x64000800b0012 0x400182468003 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2396903 : (runProg 5 (evenMask 217) (s2396903,get4 s2396903 0) p2396903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h111 h115 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R (R (R Z3960 u14 14) u62 62) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u146 := (R (R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u26 26) u50 50)
  have u194 := (R u146 Z3488 146)
  have u197 := (R u146 Z3491 146)
  have u199 := (R u146 Z3493 146)
  have u203 := (R u146 Z3496 146)
  have u204 := (R u203 Z3613 203)
  have u180 := (R Z3800 u204 204)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u193 := (R u194 Z3866 194)
  have u129 := (R Z3317 u193 193)
  have u134 := (R Z3375 u198 198)
  have u158 := (R Z3601 u198 198)
  have u8 := (R (R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u38 := (R (R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u72 := (R u8 Z353 8)
  have u29 := (R (R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62) u158 158)
  have u32 := (R (R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62) u158 158)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u38 (R u34 Z1719 34) 38)
  have u102 := (R u38 Z1905 38)
  have u37 := (R u38 (R u34 (R u6 Z1912 6) 34) 38)
  have u40 := (R u38 (R u34 (R u6 Z1918 6) 34) 38)
  have u46 := (R u38 (R u34 (R u6 Z1923 6) 34) 38)
  have u54 := (R u38 (R u34 (R u6 Z1924 6) 34) 38)
  have u93 := (R u29 Z1447 29)
  have u21 := (R u30 (R u29 (R u13 Z1455 13) 29) 30)
  have good : Claims4 f s2396903 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33) u129 129),(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u187 187),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33) u129 129)⟩,⟨(R u82 Z906 82),(R (R Z4132 u62 62) u126 126),(R u82 Z906 82),(R u82 Z906 82)⟩,(R u107 Z1790 107),(R (R Z2326 u77 77) u111 111)⟩,⟨⟨Z320,Z3337,Z320,Z320⟩,Z1053,(R (R (R (R Z1982 u37 37) u40 40) u47 47) u55 55),(R u115 Z2623 115)⟩,⟨⟨(R u107 Z545 107),Z3686,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1212,(R u107 Z2102 107),Z2750⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z3972,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1390 u95 95) u123 123),(R (R (R u107 Z2219 107) u111 111) u123 123),Z2912⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3117,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z948,Z4163,Z948,Z948⟩,(R u98 Z1827 98),(R u78 Z2362 78)⟩,⟨⟨Z343,Z3465,Z343,Z343⟩,(R u82 Z1115 82),(R Z2009 u111 111),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨(R u107 Z551 107),Z3762,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1277,(R u98 Z2145 98),(R u127 Z2840 127)⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R (R Z4033 u62 62) u126 126),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1394,(R u107 Z2250 107),Z2955⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3121 u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u115 Z961 115),(R (R Z4167 u62 62) u126 126),(R u115 Z961 115),(R u115 Z961 115)⟩,(R u98 Z1839 98),(R (R (R (R Z2459 u40 40) u46 46) u47 47) u64 64)⟩,⟨⟨(R Z348 u72 72),Z3542,(R Z348 u72 72),(R Z348 u72 72)⟩,(R (R Z1154 u31 31) u55 55),Z2054,Z2647⟩,⟨⟨(R u107 Z557 107),Z3829,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u82 Z1323 82),(R u98 Z2154 98),(R u127 Z2847 127)⟩,⟨⟨(R u32 (R u8 Z785 8) 32),Z4046,(R u32 (R u8 Z785 8) 32),(R u32 (R u8 Z785 8) 32)⟩,(R Z1446 u96 96),(R u107 Z2257 107),(R Z2962 u123 123)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u127 Z3164 127),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),Z1898,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u65 Z447 65),Z3618,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,Z2064,(R u115 Z2681 115)⟩,⟨⟨(R u29 (R u13 Z634 13) 29),Z3881,(R u29 (R u13 Z634 13) 29),(R u29 (R u13 Z634 13) 29)⟩,(R u59 Z1350 59),(R u107 Z2200 107),(R (R (R (R Z2883 u40 40) u54 54) u55 55) u64 64)⟩,⟨⟨(R u32 (R u8 Z797 8) 32),Z4105,(R u32 (R u8 Z797 8) 32),(R u32 (R u8 Z797 8) 32)⟩,Z1746,Z2275,(R (R Z3016 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u59 Z3079 59),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z907 82),Z4137,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u115 Z1791 115),(R (R Z2328 u77 77) u111 111)⟩,⟨⟨Z340,Z3339,Z340,Z340⟩,Z1065,(R (R (R Z1983 u40 40) u47 47) u55 55),(R u115 Z2624 115)⟩,⟨⟨(R u107 Z547 107),Z3688,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1215,(R u107 Z2103 107),(R (R (R Z2804 u102 102) u114 114) u126 126)⟩,⟨⟨Z755,(R (R Z3980 u62 62) u126 126),Z755,Z755⟩,(R Z1391 u123 123),(R (R (R u107 Z2221 107) u111 111) u123 123),Z2943⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3118 u123 123) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u115 Z950 115),(R (R Z4164 u62 62) u126 126),(R u115 Z950 115),(R u115 Z950 115)⟩,(R u98 Z1828 98),(R u78 Z2368 78)⟩,⟨⟨Z344,Z3467,Z344,Z344⟩,Z1129,(R Z2010 u111 111),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨(R u107 Z554 107),Z3763,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1282 u81 81) u93 93),(R u98 Z2148 98),(R u127 Z2841 127)⟩,⟨⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z4038,(R (R (R Z776 u77 77) u95 95) u111 111),(R (R (R Z776 u77 77) u95 95) u111 111)⟩,Z1424,(R u107 Z2252 107),Z2958⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3122 u123 123) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z963 115),Z1892,(R (R (R Z2460 u40 40) u47 47) u64 64)⟩,⟨⟨(R Z349 u72 72),Z3543,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1177 u95 95),(R (R Z2059 u72 72) u102 102),(R (R (R (R (R Z2671 u20 20) u36 36) u50 50) u51 51) u180 180)⟩,⟨⟨(R u107 Z558 107),Z3830,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1328 82),(R u98 Z2157 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u32 Z787 32),Z4047,(R u32 Z787 32),(R u32 Z787 32)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u107 Z2259 107),(R Z2964 u123 123)⟩⟩,⟨⟨⟨Z300,(R u127 Z3254 127),Z300,Z300⟩,(R u82 Z1007 82),(R (R Z1901 u97 97) u102 102),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u65 Z452 65),Z3619,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 (R u8 Z1190 8) 32),(R u107 Z2091 107),(R u115 Z2682 115)⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94),Z3919,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94)⟩,Z1370,(R u107 Z2205 107),(R (R (R Z2884 u40 40) u55 55) u64 64)⟩,⟨⟨(R u78 Z804 78),Z4111,(R u78 Z804 78),(R u78 Z804 78)⟩,(R u107 Z1777 107),(R (R (R (R Z2297 u37 37) u46 46) u47 47) u61 61),(R u63 (R u59 Z3019 59) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 Z3080 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z4139,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R u115 (R u107 Z1792 107) 115),Z2356⟩,⟨⟨Z341,Z3460,Z341,Z341⟩,(R (R Z1074 u81 81) u93 93),(R (R (R Z1984 u37 37) u47 47) u55 55),(R u115 Z2630 115)⟩,⟨⟨(R u107 Z548 107),Z3733,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1264,(R u107 Z2106 107),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩,⟨⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z4025,(R (R (R Z773 u77 77) u95 95) u111 111),(R (R (R Z773 u77 77) u95 95) u111 111)⟩,(R (R Z1392 u95 95) u123 123),(R (R (R u107 Z2222 107) u111 111) u123 123),Z2944⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3119 u123 123) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u115 Z952 115),Z4165,(R u115 Z952 115),(R u115 Z952 115)⟩,(R u98 Z1836 98),(R (R Z2376 u102 102) u126 126)⟩,⟨⟨Z345,Z3536,Z345,Z345⟩,(R (R (R Z1151 u21 21) u31 31) u55 55),Z2042,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z555,Z3764,Z555,Z555⟩,(R (R Z1286 u81 81) u93 93),(R u98 Z2151 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z777,Z4040,Z777,Z777⟩,Z1429,(R u107 Z2254 107),(R Z2959 u123 123)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u127 Z3161 127),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z964 u81 81),Z1893,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3614,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,(R Z1180 u95 95),(R (R Z2060 u72 72) u102 102),(R u115 Z2678 115)⟩,⟨⟨Z559,Z3831,Z559,Z559⟩,(R u82 Z1329 82),(R u98 Z2160 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u32 (R u8 Z794 8) 32),Z4048,(R u32 (R u8 Z794 8) 32),(R u32 (R u8 Z794 8) 32)⟩,(R u98 Z1736 98),Z2261,Z2994⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u82 Z1011 82),(R (R Z1903 u97 97) u102 102),(R u115 Z2525 115)⟩,⟨⟨(R u78 Z491 78),Z3620,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u32 Z1191 32),(R u107 Z2093 107),Z2691⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),Z3931,(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94)⟩,Z1375,(R u107 Z2211 107),(R Z2906 u128 128)⟩,⟨⟨(R u78 Z807 78),Z4112,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u115 (R u107 Z1780 107) 115),(R (R Z2324 u77 77) u111 111),(R u63 (R u59 Z3025 59) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u59 Z3081 59),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4140 u62 62) u126 126),Z917,Z917⟩,(R u98 Z1826 98),(R u78 Z2359 78)⟩,⟨⟨Z342,Z3464,Z342,Z342⟩,(R u82 Z1103 82),(R Z2005 u111 111),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z550,Z3758,Z550,Z550⟩,Z1265,(R Z2115 u97 97),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z4030,(R (R (R Z774 u77 77) u95 95) u111 111),(R (R (R Z774 u77 77) u95 95) u111 111)⟩,(R (R Z1393 u95 95) u123 123),Z2223,Z2946⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3120 u123 123) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R Z4166 u62 62) u126 126),Z960,Z960⟩,(R u98 Z1837 98),(R (R (R Z2458 u46 46) u47 47) u64 64)⟩,⟨⟨Z346,Z3540,Z346,Z346⟩,(R (R (R Z1153 u21 21) u31 31) u55 55),Z2043,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u107 Z556 107),Z3826,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u82 Z1316 82),(R u98 Z2152 98),(R u127 Z2846 127)⟩,⟨⟨(R u8 Z782 8),Z4041,(R u8 Z782 8),(R u8 Z782 8)⟩,(R Z1441 u96 96),(R u107 Z2255 107),(R Z2961 u123 123)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u127 Z3162 127),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),Z1894,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u65 Z446 65),Z3617,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1181 u95 95),(R (R Z2063 u72 72) u102 102),(R u115 Z2679 115)⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,Z1341,(R u98 Z2163 98),(R u127 Z2852 127)⟩,⟨⟨(R u32 Z796 32),(R (R Z4049 u62 62) u126 126),(R u32 Z796 32),(R u32 Z796 32)⟩,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2266,Z2995⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3335,(R u8 Z310 8),(R u8 Z310 8)⟩,Z1052,(R (R (R (R Z1979 u37 37) u40 40) u47 47) u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z512,Z3680,Z512,Z512⟩,(R u8 Z1192 8),(R u107 Z2094 107),(R Z2699 u114 114)⟩,⟨⟨Z724,Z3969,Z724,Z724⟩,(R (R Z1389 u95 95) u123 123),(R (R (R u107 Z2217 107) u111 111) u123 123),(R Z2910 u128 128)⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R Z4113 u62 62) u126 126),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,(R u115 (R u107 Z1789 107) 115),(R (R Z2325 u77 77) u111 111),(R u63 (R u59 Z3031 59) 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2396903 ok2396903)
