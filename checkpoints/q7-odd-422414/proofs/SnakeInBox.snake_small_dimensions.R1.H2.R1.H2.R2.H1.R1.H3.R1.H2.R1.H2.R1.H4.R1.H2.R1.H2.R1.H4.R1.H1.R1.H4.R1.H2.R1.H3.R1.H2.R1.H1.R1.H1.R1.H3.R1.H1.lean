import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2395568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677679662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 53331750412361) (lf 136905641320629)) (node (node (lf 96217938927759) (lf 128657222615126) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 999917878962176198) (lf 3326235)) (node (lf 48929945346069) (lf 1116998273120780456) (lf 123710025179297) (lf 3473761)) (node (lf 53328528793617) (lf 963883583378350214) (lf 130307900334251) (lf 15033171992))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 123709085556881) (lf 136905641107641)) (node (node (lf 7674566190327676371080) (lf 128657893703776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 136904298930391) (lf 3309863)) (node (lf 32437673615371) (lf 139101174472885) (lf 827491) (lf 3441009)) (node (lf 123705863954577) (lf 14564270217) (lf 132507057627309) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 12885450816) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 133605092909203) (lf 745531)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 53332555817037) (lf 3375425)) (node (lf 121506840682651) (lf 106115557105825) (lf 131407277777063) (lf 3416479)) (node (lf 1859747) (lf 6241787981) (lf 62129454063665) (lf 126454441230366))) (node (node (node (lf 43431850270727) (lf 16912449603) (lf 43431850270727) (lf 43431850270727)) (lf 35737416572945) (lf 9003002018649834406036) (lf 3227907)) (node (lf 47832447000599) (lf 66524279136281) (lf 15101321423) (lf 3359055)) (node (lf 1288047087694561294) (lf 1876173) (lf 132506789404841) (lf 15369109520)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 1990771) (lf 737315)))) (node (node (node (node (lf 1204363) (lf 12214288438) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 53331750363153) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 138552827412566) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827497287824) (lf 999917328870719638) (lf 3408159)) (node (lf 84628054252200188107210772) (lf 4094124059) (lf 123709890896033) (lf 3309923)) (node (lf 53328528777241) (lf 1646665) (lf 1071986469458493610) (lf 16107044888))) (node (node (node (lf 13356032135) (lf 13825065018) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 132505178546321) (lf 136905573990584)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 1008925627905638600) (lf 3506479)) (node (lf 87421711769747) (lf 139100905971869) (lf 1876195) (lf 3539313)) (node (lf 123708011454621) (lf 50033081294923) (lf 16175194347) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 123158187999296) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 6241820755) (lf 139104664527037)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 101717107957911) (lf 53332555702301) (lf 3506497)) (node (lf 121508719730829) (lf 106115489988768) (lf 131407143297191) (lf 86871082516496)) (node (lf 1417385) (lf 15906480331) (lf 1657386792259289136) (lf 136350046027806))) (node (node (node (lf 25840603750411) (lf 15369617486) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 1540279456911376406) (lf 3449251)) (node (lf 47832447049751) (lf 66524816023577) (lf 14966972575) (lf 3539279)) (node (lf 999887088878043278) (lf 47834058006599) (lf 136905372803241) (lf 133050571571216)) (node (lf 100617059360903) (lf 122609573945487) (lf 134706483716275) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 117659958689846) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 114912858316945) (lf 2039929)) (node (node (lf 113811198697607) (lf 15435874394) (lf 113811198697607) (lf 113811198697607)) (lf 63225610002451) (lf 53332287348761) (lf 3522847)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 1013431976446263456) (lf 3457383)) (node (lf 35736342700049) (lf 14027399367) (lf 110016824868412175078228012) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 827450) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 8855378520966094717072) (lf 1024107)) (node (node (lf 1812127763) (lf 16242221170) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 1117015867454554312) (lf 3359031)) (node (lf 85772310036618) (lf 1581121) (lf 1892455) (lf 3375481)) (node (lf 1008911880453079196) (lf 99740291233316286277107722) (lf 16040943847) (lf 100066161770526))) (node (node (node (lf 24740957921293) (lf 128655746220096) (lf 24740957921293) (lf 24740957921293)) (lf 1071953480082833550) (lf 7852433429) (lf 139104597409980)) (node (node (lf 10182981059645553156114) (lf 136355683172466) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101167352135830) (lf 123709890928797) (lf 3227973)) (node (lf 8117414155484147122316) (lf 680003) (lf 1071984270166769830) (lf 100065222246416)) (node (lf 1876141) (lf 14027432077) (lf 132507057856721) (lf 12215148598))) (node (node (node (lf 43433863536647) (lf 133054732320846) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783057) (lf 119311441748119) (lf 3244303)) (node (lf 100615985488007) (lf 106115288719529) (lf 12986944727638820388896) (lf 3424599)) (node (lf 18144022470681) (lf 98531217821732469624815622) (lf 8855486620552901755048) (lf 10603446296)) (node (lf 8486285992611741450374) (lf 8191291231262545068174) (lf 134156727894194) (lf 16241680498)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 129204227498123) (lf 132506252353743) (lf 1693419987324829752)) (node (node (lf 7600842271574581174410) (lf 16643981402) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602945163411) (lf 66526963769369) (lf 3309861)) (node (lf 50029725442059) (lf 35738221977629) (lf 133606435250403) (lf 3244397)) (node (lf 88521357631633) (lf 14564335817) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 16107044922) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 63228026216531) (lf 942171)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 6107586635) (lf 3522871)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 1612345848116068390) (lf 3506553)) (node (lf 811043) (lf 113263389532298) (lf 16040911023) (lf 117658348077086))) (node (node (node (lf 918828891648401546) (lf 138551351017536) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 14832836821) (lf 1949918)) (node (lf 17044108140563) (lf 35737953558581) (lf 139103053717661) (lf 3162443)) (node (lf 17044242358287) (lf 1679561) (lf 66527500755017) (lf 113259361976336)) (node (lf 56628540153895) (lf 1695823) (lf 1085498367919587504) (lf 12886237248))) (node (node (node (lf 96216999387275) (lf 123159664394326) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607917) (lf 122609976631495) (lf 3424537)) (node (lf 819742003734659206) (lf 136902151184553) (lf 123710025212121) (lf 3244381)) (node (lf 18144022437905) (lf 118210990497927) (lf 131407546245347) (lf 12885426200)) (node (lf 3825541159) (lf 8781650092016033906830) (lf 66528306159701) (lf 16912769148))))) (node (node (node (node (node (lf 1138823) (lf 123156980039726) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 62128917192783) (lf 139104664576213)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 999917878962176150) (lf 3391773)) (node (lf 31337759301641) (lf 1116998273120764072) (lf 123710025113761) (lf 3490145)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 129207851638955) (lf 1875992))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 132505178579089) (lf 136904835801273)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 136903762043081) (lf 3359023)) (node (lf 50029859659787) (lf 106115557073053) (lf 860261) (lf 3457393)) (node (lf 123708011454623) (lf 15638012041) (lf 139104127393965) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 113262583201856) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 117661972979858) (lf 2072701)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 68725987057755) (lf 3408193)) (node (lf 121508719730843) (lf 106115288670369) (lf 128108608413863) (lf 3383707)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 1657386792527921232) (lf 128653464518686))) (node (node (node (lf 25840603766799) (lf 117661569302606) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 1761367) (lf 3293443)) (node (lf 30238650327059) (lf 66524816023605) (lf 15101321375) (lf 3440975)) (node (lf 1288046537603203086) (lf 1876181) (lf 136904835915977) (lf 126453501706256)) (node (lf 96218610196615) (lf 122609573945547) (lf 7852679267) (lf 1335386)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 62128917192721) (lf 9298276040563618513076)) (node (node (lf 113811198697611) (lf 15033172058) (lf 113811198697611) (lf 113811198697611)) (lf 1466419) (lf 1777753) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 3959840811) (lf 1013431976714764496) (lf 3342691)) (node (lf 35736342732817) (lf 5436416071) (lf 1062978719843958954) (lf 16241279000))) (node (node (node (lf 1122313) (lf 14362001466) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 132506252353681) (lf 136904768684216)) (node (node (lf 1812111379) (lf 15436914790) (lf 1812111379) (lf 1812111379)) (lf 12416622771) (lf 1117015867454570708) (lf 3522863)) (node (lf 87421711769739) (lf 139100905906333) (lf 1908965) (lf 3309941)) (node (lf 123708011454609) (lf 58829979639883) (lf 16175194343) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 12885729344) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 7852433491) (lf 139104664395965)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107859607) (lf 68725987057693) (lf 3522881)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 1071984270166999238) (lf 9663963152)) (node (lf 1482921) (lf 13758980237) (lf 132507192107185) (lf 138549069316126))) (node (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783081) (lf 1540278906820018198) (lf 3482023)) (node (lf 100615985488019) (lf 66524279021593) (lf 1008928926440472734) (lf 3293523)) (node (lf 999887088878010510) (lf 56630687948871) (lf 132506789159081) (lf 136349106503696)) (node (lf 127005875364007) (lf 122609439662223) (lf 134706483585203) (lf 15704809578)))) (node (node (node (node (lf 1543626759) (lf 12214550582) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 123709085573321) (lf 1693419988130267224)) (node (node (lf 113811198828687) (lf 15704342618) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3178789)) (node (lf 32437539397651) (lf 1548349) (lf 1013430876934635680) (lf 3506535)) (node (lf 53328528744465) (lf 14564270279) (lf 139104396091627) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 1876026) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 1728595) (lf 1024091)) (node (node (lf 3422740499) (lf 16643981413) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 6241869907) (lf 3424567)) (node (lf 86871821664394) (lf 35738222010417) (lf 57731273252903) (lf 3424633)) (node (lf 319523) (lf 129206509478091) (lf 16040943823) (lf 10603675678))) (node (node (node (lf 95118293049483) (lf 131954281152576) (lf 95118293049483) (lf 95118293049483)) (lf 1071952929991475342) (lf 14564368595) (lf 139104597278908)) (node (node (lf 116560313360530) (lf 138554706460786) (lf 116560313360530) (lf 116560313360530)) (lf 101167352037526) (lf 139103322218701) (lf 3293509)) (node (lf 8117414157133615890572) (lf 811075) (lf 1071983720075411622) (lf 9664151568)) (node (lf 1876149) (lf 15906611405) (lf 132507057856689) (lf 475171))) (node (node (node (lf 43433863667727) (lf 136353267253326) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607919) (lf 122610110881991) (lf 3522833)) (node (lf 118208171532423) (lf 136902151184567) (lf 1585320401323098144) (lf 3473751)) (node (lf 18144022470673) (lf 118211393167559) (lf 9150634525732254580904) (lf 1335320)) (node (lf 8486322021408760414342) (lf 8781587041621250719886) (lf 134156727763122) (lf 16643981347)))) (node (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 123709085573265) (lf 13872496542763149099064)) (node (node (lf 7600842271574581174406) (lf 16912449626) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 819754100241744018) (lf 123709622509781) (lf 3326245)) (node (lf 50031738724379) (lf 35738221912093) (lf 1053968771944571042) (lf 3342701)) (node (lf 106113677910173) (lf 15638077641) (lf 139104127639725) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 16241279034) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 50033618214931) (lf 942139)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759956) (lf 6107586587) (lf 3391803)) (node (lf 51131384569877) (lf 1441187618644951072) (lf 1612345298024710182) (lf 3539321)) (node (lf 1368227) (lf 128656552321162) (lf 16040714415) (lf 10603937822))) (node (node (node (lf 918828892453707914) (lf 14362001475) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 16443449557) (lf 3162371)) (node (lf 17044108140551) (lf 35737953558569) (lf 139103053652125) (lf 3195211)) (node (lf 10551681742394114621454) (lf 1745097) (lf 66528037642281) (lf 117657408552976)) (node (lf 56628540203047) (lf 1504246261309063238) (lf 1085498367919390896) (lf 13825761358))) (node (node (node (lf 87420906365063) (lf 14362124374) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 122609976631447) (lf 3490073)) (node (lf 963857191810515078) (lf 864792845495992488) (lf 123710025212113) (lf 3318163)) (node (lf 35736342749209) (lf 127008023109831) (lf 131407546245323) (lf 13825064984)) (node (lf 3825606697) (lf 1712209) (lf 112434676543674628493180980) (lf 11677417518))))) (node (node (node (node (node (lf 1204359) (lf 15369355310) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 53331750412305) (lf 139104664576181)) (node (node (lf 113811198713999) (lf 133055269191766) (lf 113811198713999) (lf 113811198713999)) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3522845)) (node (lf 48929945346057) (lf 4094124083) (lf 123709890961617) (lf 3514795)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 1071986469458690250) (lf 15435874328))) (node (node (node (lf 11208417415) (lf 12885426234) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 132506252353737) (lf 136905574121688)) (node (node (lf 7674638256168252850316) (lf 133055940280416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 136904298930389) (lf 3440943)) (node (lf 50031738740763) (lf 139101174472877) (lf 893029) (lf 3482023)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 117660629778496) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 133055135768722) (lf 8389369917)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 53332555816989) (lf 3440961)) (node (lf 121506840682645) (lf 106115490054320) (lf 131407143526599) (lf 9663873040)) (node (lf 1384611) (lf 14027432139) (lf 1657386792527921200) (lf 131951999451166))) (node (node (node (lf 43432789811215) (lf 13825163342) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 1540279456911474758) (lf 3326211)) (node (lf 47832446984211) (lf 66524279119897) (lf 14967038159) (lf 3457359)) (node (lf 122606352326807) (lf 125358554317000) (lf 136904835915945) (lf 128652524994576)) (node (lf 127005338443943) (lf 114912858300559) (lf 7852679219) (lf 15033720928)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 123709085573325) (lf 9150688575524852891828)) (node (node (lf 96217938911367) (lf 827482) (lf 96217938911367) (lf 96217938911367)) (lf 32439284424723) (lf 53332287348809) (lf 3473695)) (node (lf 1269787) (lf 3959840795) (lf 1013431976714764448) (lf 3359079)) (node (lf 53328528777233) (lf 7047094345) (lf 1071985919098699946) (lf 16643981336))) (node (node (node (lf 110512261177481) (lf 737338) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 8855446076609906966728) (lf 1121530463204868280)) (node (node (lf 3422724115) (lf 15705350250) (lf 3422724115) (lf 3422724115)) (lf 12685058227) (lf 1117012018962530504) (lf 3309875)) (node (lf 86871888846994) (lf 864795044384964764) (lf 1941733) (lf 3342709)) (node (lf 864779649745649808) (lf 50033081278475) (lf 16175194319) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 15369502784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1071953480082866342) (lf 7852466261) (lf 139104127525053)) (node (node (lf 15944596496403) (lf 136355548954736) (lf 15944596496403) (lf 15944596496403)) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 8117414157133615939732) (lf 581699) (lf 1071984270166999206) (lf 10939924496)) (node (lf 1876137) (lf 14832771277) (lf 132507192074417) (lf 11678277678))) (node (node (node (lf 25840603750407) (lf 128656685744206) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 122610110882003) (lf 3514795)) (node (lf 118208171532435) (lf 106115288719541) (lf 1843297) (lf 3342675)) (node (lf 999886538786652302) (lf 47834057990151) (lf 136904835670185) (lf 138548129792016)) (node (lf 127005875298439) (lf 131405532684431) (lf 133605898215603) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 132505178595529) (lf 1693419988130267192)) (node (node (lf 7600770206283894702214) (lf 16107044954) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 100617462112403) (lf 66526963769429) (lf 3227941)) (node (lf 50029725442067) (lf 35738222026797) (lf 1859683) (lf 3539303)) (node (lf 53330676293657) (lf 15638012103) (lf 132507057873101) (lf 10469457948))) (node (node (node (lf 5033287691) (lf 15435874362) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 50033618231379) (lf 1024059)) (node (node (lf 5570224147) (lf 16644874360) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 6241869899) (lf 3473719)) (node (lf 1286173) (lf 1441187618913452080) (lf 1612345848116297798) (lf 3449251)) (node (lf 352291) (lf 129206375243915) (lf 16040943791) (lf 105563719991326))) (node (node (node (lf 95118293082253) (lf 133053792796736) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14832804051) (lf 139104060407996)) (node (node (lf 116560313417877) (lf 138555109113976) (lf 116560313417877) (lf 116560313417877)) (lf 100617260679318) (lf 123709890863261) (lf 3342661)) (node (lf 1302559) (lf 696397) (lf 1908841) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 14832738445) (lf 132507057660081) (lf 1335354))) (node (node (node (lf 81605370723237347941498886) (lf 138552290541646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849681) (lf 122610110881943) (lf 3293461)) (node (lf 118209782210711) (lf 136901614297257) (lf 1585320401323032608) (lf 3490135)) (node (lf 35736342749213) (lf 127007486189767) (lf 9150666052578913616040) (lf 12214255640)) (node (lf 1384489) (lf 8781650092566125297806) (lf 133605831098546) (lf 16644333688)))) (node (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 783720904639398026) (lf 132505178595473) (lf 136905641238745)) (node (node (lf 82209907429036952849072136) (lf 15369764960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1089970077883973778) (lf 136903762043093) (lf 3162407)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 1089997568963535010) (lf 3285391)) (node (lf 123705863954589) (lf 14027399305) (lf 139104396091597) (lf 10469720092))) (node (node (node (lf 10403029131) (lf 16643981370) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 102158438020455122562727954) (lf 876635)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 6107521051) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 106115557171377) (lf 131407277777123) (lf 3187075)) (node (lf 1400995) (lf 1679437) (lf 8855513644349823500462) (lf 123155906297886))) (node (node (node (lf 918828892453732493) (lf 737347) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 16443482325) (lf 3187075)) (node (lf 30238650343447) (lf 35737953558553) (lf 1008927826794610844) (lf 3244363)) (node (lf 1288047087694594070) (lf 1876169) (lf 136905372803303) (lf 9664413712)) (node (lf 56628540137479) (lf 1504246261309063182) (lf 1085498367650955440) (lf 14362001443))) (node (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 118211661586583) (lf 3522841)) (node (lf 963870386419851410) (lf 1116998273120780468) (lf 123710025212065) (lf 3375457)) (node (lf 53328528793625) (lf 118211393151111) (lf 131407546245291) (lf 14362001432)) (node (lf 11879653543) (lf 53331750412365) (lf 139104933028083) (lf 105564793733166))))) (node (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 96217938911371) (lf 136353804124246) (lf 96217938911371) (lf 96217938911371)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 3359007)) (node (lf 48932092846089) (lf 4094124075) (lf 123709890961569) (lf 3539297)) (node (lf 35736342732825) (lf 1035945575865442438) (lf 1071986469458690218) (lf 15704342552))) (node (node (node (lf 13355901063) (lf 548922) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 136904298930377) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 139101174472861) (lf 958565) (lf 3506545)) (node (lf 123705863938193) (lf 1663051) (lf 9298226494919463764140) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 12885639232) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 1744981) (lf 139104664527069)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 68725718605853) (lf 3473729)) (node (lf 121508719763613) (lf 106115490054304) (lf 131407143526567) (lf 85771570872336)) (node (lf 1482915) (lf 14832738507) (lf 1657386792527724592) (lf 133051511095326))) (node (node (node (lf 43433863553039) (lf 123159127523406) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 1540279456911474710) (lf 3350935)) (node (lf 30238650327047) (lf 66524816023593) (lf 14967038111) (lf 3490127)) (node (lf 999887088878043286) (lf 1630279) (lf 136905372803273) (lf 131951059927056)) (node (lf 127005875314855) (lf 114912858267791) (lf 134706483716307) (lf 1876131)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 132505178595533) (lf 9298276040562678857908)) (node (node (lf 113810124955783) (lf 1876058) (lf 113810124955783) (lf 113810124955783)) (lf 63225878470707) (lf 66526963769431) (lf 3490079)) (node (lf 32437673631771) (lf 3959775259) (lf 1013431976714698912) (lf 3424615)) (node (lf 53330676293661) (lf 5436416009) (lf 1941613) (lf 16912449560))) (node (node (node (lf 109962438189190) (lf 15033172026) (lf 109962438189190) (lf 109962438189190)) (lf 12685025453) (lf 8265082710607389065360) (lf 1024115)) (node (node (lf 5570207763) (lf 16108003440) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 1117015867454570696) (lf 3326259)) (node (lf 86871888846986) (lf 1135012671898681516) (lf 2007269) (lf 3252619)) (node (lf 1008894837821505680) (lf 58829174300683) (lf 16175194287) (lf 10940039198))) (node (node (node (lf 15944059559947) (lf 126456722931776) (lf 15944059559947) (lf 15944059559947)) (lf 1071953480082866318) (lf 6241820693) (lf 139104597410012)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (lf 101167352135846) (lf 139103322218709) (lf 3178821)) (node (lf 8117414157133615939724) (lf 614467) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 1482925) (lf 15906513101) (lf 132507191877809) (lf 12214255651))) (node (node (node (lf 43432789794823) (lf 131955220676686) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 119311441748167) (lf 3547567)) (node (lf 118209782145171) (lf 136901614297269) (lf 1585320401323098192) (lf 3359063)) (node (lf 1318945) (lf 56630151012359) (lf 9150666052579048063144) (lf 10469212184)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 134156727894226) (lf 16107462768)))) (node (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 114912858284177) (lf 1693419988130136120)) (node (node (lf 7600842263877932630150) (lf 16241279066) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133602945179827) (lf 66526963769417) (lf 3260709)) (node (lf 32437539397643) (lf 35738222026781) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 53330676293649) (lf 13490512009) (lf 132507057873069) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 15704342586) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 47834460741651) (lf 942187)) (node (node (lf 3422773267) (lf 16913309820) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 6241869851) (lf 3506487)) (node (lf 33537051025429) (lf 1441187618913452064) (lf 1612345848116297766) (lf 3473785)) (node (lf 417827) (lf 129206509461643) (lf 16040911055) (lf 113260301500446))) (node (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 16443416787) (lf 1958111)) (node (lf 1237015) (lf 1515577) (lf 139103322218653) (lf 3211591)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 66528037642343) (lf 9664225296)) (node (lf 1368103) (lf 15906480269) (lf 1085498367919587536) (lf 12885426211))) (node (node (node (lf 87420906365067) (lf 14362034262) (lf 87420906365067) (lf 87420906365067)) (lf 106114751766673) (lf 119311441649815) (lf 3375385)) (node (lf 118209782145159) (lf 136902151184565) (lf 1585320401054597152) (lf 3539287)) (node (lf 53328528793629) (lf 127008023060679) (lf 1925227) (lf 475160)) (node (lf 3288670247) (lf 8781650092566125265038) (lf 2007157) (lf 16912449571)))) (node (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 1053936882281627786) (lf 132506252353741) (lf 136905641238713)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 123709622509769) (lf 3211559)) (node (lf 50029859659795) (lf 106115557138589) (lf 1089999767986790562) (lf 3375473)) (node (lf 106113677910161) (lf 15638143177) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 13624254603) (lf 16912449594) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 133605092925651) (lf 876603)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 1810525) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 106115557171361) (lf 128108608643271) (lf 3219847)) (node (lf 1466531) (lf 7315497035) (lf 1974385) (lf 15369224222))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 62125695672337) (lf 16443416725) (lf 3195139)) (node (lf 47830836387863) (lf 66524816023607) (lf 15101321431) (lf 3342667)) (node (lf 1288047087694594062) (lf 1745101) (lf 132506789404873) (lf 123154966773776)) (node (lf 88859811120682653817520134) (lf 1504246261309030414) (lf 1085497268139327664) (lf 14362632278))) (node (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607913) (lf 122609976533143) (lf 3244315)) (node (lf 963870386419851398) (lf 1116994424628740264) (lf 123710025179345) (lf 3440993)) (node (lf 35736342749201) (lf 127007486173319) (lf 130307900334283) (lf 737304)) (node (lf 12416524455) (lf 62127843434573) (lf 136905641320661) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200e3af825b1005 0x1ff246bc5250b21 0x1d523fec25b04ca 0x1d3e3fe874f04b2) (w 0x14da3fec40307b5 0xd9246cc1b30372 0xe441fa48db8732 0x1d0c38648dd87f2)) (q (w 0x23863a1868691bf 0x23960ae88e38d82 0x1c3c352c7350d49 0x227c2ab88a691cf) (w 0x23ae24c878491d3 0x1d0c36048ed8aae 0x228c24c878891df 0x19bc36548f1919a))) (q (q (w 0x227a479c33b0d97 0x1b22475c8bf11d6 0x23d6347833b0cda 0x1b1447bc7350e65) (w 0x23ee19d861511f3 0x23f639987350e41 0x49441748ff8b92 0x240e1cc84b09203)) (q (w 0x1a8a482c5190a95 0x1cd437f49078e86 0x13dc399c7331213 0x13da486c6171217) (w 0x155c309490f8306 0x244e47086fc9223 0x1d0c398491582c2 0x246646f8730922f)))) (q (q (q (w 0xb42388c66b0e21 0x1a8a48dc2d503fe 0x245c35846a391de 0x245e24c877c91df) (w 0x1e1a48ec2030ae9 0xf1446d491f8932 0x1c7a491c3f71243 0x105c1b249258e86)) (q (w 0x19bc34844118822 0x1a543978718882f 0x8fa2c8c1c30b22 0x179c2c2492783b6) (w 0x24ae483871e9253 0xcea496c4930f01 0x13143d3492f84b2 0xc0c1684931912a))) (q (q (w 0x1a9c392868c9267 0x102c0c984f6926b 0x18f431f882c926f 0x24ee092815e9273) (w 0x902491c92307f1 0x5fc3af493d842a 0x3d40b6493f8306 0x250e16f82be9283)) (q (w 0x25161c88399090d 0x1712386c9250e19 0xd924a3c61911fa 0x25261c88383081e) (w 0x252e12780450b11 0x253632c8549090d 0x5824a7c93502bd 0xa6a4a8c17d01ba))))) (q (q (q (q (w 0x8b432849538556 0x68c0b549558456 0x164c2eb495789c6 0x256e2fe85f292b3) (w 0x257619c88e302c1 0x257e41f83271049 0x3a4b0c09302d1 0x1c1438149638fbe)) (q (w 0x1b924b3c6c912cb 0x9fc1a549698e4a 0x25b6212851092d7 0x1aca373c7050dcd) (w 0x244c27a496f8cd2 0x20b4319883e92e3 0x1aee3a086ba92e7 0x3a3f1c7e3001d))) (q (q (w 0x1f9400747d98fb2 0x1f563ea800e8fcb 0xd924bac1290256 0x144426984cf0826) (w 0x133c1b249778a1a 0x8c41a4497989a6 0x1a9a4bdc3250caa 0x1b1c12186a78cd6)) (q (w 0x14bc196865092fb 0x25fe0e881d30a5a 0x4b609780090259 0x3a097c40d06c9) (w 0x1ac23f3c3650fce 0x23bc16146b18e86 0x260e47c86169303 0xb0c4c2c6b10d81)))) (q (q (q (w 0x262633686b6930f 0x193a4c5c68f0586 0x1bc24c6c52d0a5e 0x2646345898f8e6a) (w 0x1d0c377499388d2 0x1a1a4cbc731132b 0x25bc3454687924a 0x172433787289333)) (q (w 0x1a3c4c482c49337 0x1f463e8800e933b 0x1b8a337c66f0d55 0x267e1ef8469131e) (w 0x268619282670691 0x1a3a4d1c9950df9 0xb7c453468f8cda 0x13d24d2c8151092))) (q (q (w 0x752336c66d0e06 0x264c0ad49a784ce 0x21f43ef81d49353 0x26ae36783568fbf) (w 0x26b6296852f0ca1 0x1fe645b87f903a9 0x199e0e186670d35 0x18a234dc6ef08d1)) (q (w 0x137c32c49af8bfa 0x269e13589a69363 0x26ce294852f0be1 0xb524dac9670671) (w 0x5b24dbc1bb037e 0xd124dcc09309d2 0x17f42f849bb84e6 0x26fe28c8586937b)))))) (q (q (q (q (q (w 0x19624e0c97d0671 0x1d0c37049c389c2 0x14e24e3c6fd138b 0x17f431249c98e1e) (w 0xf7c4b4868c9397 0x272633489c8939b 0x1bca4e7c59d0bb5 0x1a9435949d18e22)) (q (w 0xc9413c83488d4b 0x6ec0df82ce8d67 0x275615682ce93a7 0x224a4ebc99302c1) (w 0x276649c88370c82 0x1eda4edc7350dc5 0x269a4cfc7b9133e 0x269e4e981eb13aa))) (q (q (w 0x1ea63d483171075 0x5824e9c5570a71 0xf7c43149d591ea 0x19ac37886e508d2) (w 0x584345868d0cd2 0x1f340074669933e 0x267e4db800e8f9b 0x17ba3edc7db001d)) (q (w 0x5824dbc5290a5e 0x5424eec243126a 0x7c24efc4db0656 0xe6c2b941f18376) (w 0x189a4f0c5db0bb2 0x17724f1c52b0a5e 0x1c8a4f2c399073e 0x131c44549e78cd6)))) (q (q (q (w 0x1622263c79f1152 0x18624f4c22b046a 0x72c17e49eb91fa 0x73c17f42fd8602) (w 0x95c19d43018392 0x204c0ed889093db 0x169e29685a693df 0x196a352c6a50489)) (q (w 0x434989f18e7a 0x155430a49f38386 0x17e62fc861693eb 0x20a43d980830ea5) (w 0x27de24c86168107 0x27e612086a30671 0x196e32e865b0001 0x197616188ef0c31))) (q (q (w 0x23be16e82df0f19 0x185a4fdc41506c9 0xb844fb49fd85c2 0x27fe0ed853a93ef) (w 0x14760e085290a39 0x1632047c08f02d5 0x10ba023c0470092 0x28062ec85db0736)) (q (w 0x280e02180450b19 0x250a502c92b0485 0x1862503c33b130a 0x164c2c34a098aae) (w 0x249649286e09417 0x19ae391866b0d8d 0x194a391c2e10ef5 0x193a506c5f70626))))) (q (q (q (q (w 0xb7c3da4a0f8b26 0xcdc4c282c09423 0x284e1578652930b 0x285632a82b70c9d) (w 0x285e115822f049d 0x194a50cc1fd049d 0x17dc3284a1b8642 0xbc41a24a1d8b1e)) (q (w 0x17562ea85a4943f 0x83a510c58f0ca9 0x157c2eb4a238742 0x289e22e8654944b) (w 0x1b62514c5550a69 0x68c0b346d98e7a 0x28b61d080a89457 0x171a517c6070ca5))) (q (q (w 0xe541074a3184aa 0x17744294a33872e 0x201c12b8766946b 0x28de11c8259100f) (w 0x1c7a403c74f100d 0xb8442b4a39932a 0x120c1c983829477 0x1cd43874a3d8912)) (q (w 0x26064c08614947f 0x120c520c45906c9 0xfc2521c3cd128a 0x15ca522c0210052) (w 0x291e2eb85db040e 0x292624d849f06c9 0xd92525c37d0911 0x7241814a4d894e)))) (q (q (q (w 0x294622a8364949f 0xa1a529c4930c2d 0xbea143c2890392 0x82c2b842898556) (w 0x18aa52ac6250c52 0x104c0974a57840e 0x1aae4cd86aa825f 0xb5416881ff03e1)) (q (w 0x3ac0b380c51337 0x1dce3b9800e94b3 0xd2252dc96f0581 0xa1452ec34b0562) (w 0x28252fc1cb039e 0x1dc052827d005e 0x44f886ce8143 0xab41a346cf86ae))) (q (q (w 0x146a4f8c9530536 0x183a530c5b90b6a 0x3a531c64b056e 0x81417f41c5838a) (w 0x299e1a4834714cb 0x5a2212c42506c9 0x14542f84a6980ee 0x14441e6850c94d7)) (q (w 0x29b61ac835f095a 0x255e0b480bf12ad 0x29be28789210a19 0xd1a538c2f1068d) (w 0x1432539c34b045e 0x193a53ac50f0732 0x46c3cd4a7788b6 0x6840b44a7990ee))))))) (q (q (q (q (q (q (w 0x14a428d4a7b80ee 0x73401683648a37 0x29f61c98380805b 0x13da4dac9b509e5) (w 0x19044004a7f8816 0x1c1439347fb8ff6 0x200622e85ee8e4f 0x2a062b684a30c49)) (q (w 0x2a0e312820b0c51 0x26fa542c6411129 0x264423349bf8b62 0x244c2794a8782ba) (w 0x37c0ae4a8982ba 0x2a3614a82d09517 0x2a3e0d584210a1d 0xea61d483ad0d9d))) (q (q (w 0x5821d6c5190bdd 0xcda548c2c11332 0x69c21849839306 0xd7c1ad850b0a1a) (w 0x15542fb86129527 0x741cb802e952b 0x15742ee401d8412 0x11a44d184f6872f)) (q (w 0x2a66092815c952f 0x2932537c65714dd 0x107c21244a5894a 0x293648984f6884b) (w 0x186254dc10f02b9 0x242e2ab84991216 0x2a2c06f84911325 0x1d140b9876e953b)))) (q (q (q (w 0x29400c802e953f 0xdec2444aa18152 0x28641294aa389ca 0x1c9e39387029433) (w 0x2a9627b89c707b5 0x262616089890de9 0x5744ccc9990581 0x1bc448484f2954f)) (q (w 0x57425d84668de3 0x1b343a186910dde 0x582348c7070dfa 0x572484c4671322) (w 0x100c2e14aa9949a 0x264e4c9815c9557 0x15842a64aad81d2 0x9f41a54aaf83ce))) (q (q (w 0x2ace19383469563 0x1a6a55ac3830909 0x1b541ab469b8e86 0x2ade2d986588dab) (w 0x196255cc5d10c49 0x1c1437a4abb8af2 0x23f647e85c28deb 0x120a35cc6cd0d71)) (q (w 0x13ba55ec481004e 0x194a55fc5c30e4e 0x9fc1a24ac192f2 0x2b1635c82c49587) (w 0x2b1e55e83830901 0x2b26014802705a5 0x7c2565c4030b8d 0x2b3616782d1004a))))) (q (q (q (q (w 0x572567c5a90cb1 0x155c29a4ad181d2 0x2b5610282d295a7 0xb3a56bc98f08cd) (w 0x7fc3154ad985e2 0x153256dc5650a9a 0x16c432c4add83ce 0x1b46368835695bf)) (q (w 0x2b862a680290701 0x24742a94ae38a96 0x1574312491d8a96 0x2b9e2fe864e95cb) (w 0x15c2574c17712e1 0xa5c2f94aeb8406 0x268c2774aed8c02 0x12c424049a388d2))) (q (q (w 0xd5e369835695df 0x17bc2fa82af0c1d 0x2bc639986128da7 0x1941ee89c709e9) (w 0xf72579c4050302 0x2bde27a8af5896a 0x5c21d84350751 0x14ec1ed84650ab2)) (q (w 0x1c4c37086ef0a6a 0x1c0c37e87050e86 0xea61b584ef1346 0x1b94392868d02bd) (w 0x10ee03283df086b 0x291a2acc0e90581 0x12c1dc46e18b52 0xcda372c5870b0a)))) (q (q (q (w 0x1c0e30c86ef91f2 0x193a387c9db0e1d 0x1d0e3018725899e 0x14424edc3fb0b91) (w 0x13ba57cc50f08b2 0x25e43274afb897e 0x2bfe1b587fc95fb 0x5aa580c55d0bad)) (q (w 0x2c0e32b81670082 0x57a582c2e91305 0x941674b0780ca 0x13a432c4b0985a2) (w 0x2c3617986289617 0xa7228dc1c10a35 0x6ec0f7429d837e 0x1836297860c83df))) (q (q (w 0x87228fc1c10a3d 0x6f410f421d837a 0x7ce0dd81f2843f 0xa6a305c52f0c15) (w 0x14bc307429b837e 0x169629685a48c1f 0x15c22b7c52b0add 0x14ac2ba45718a56)) (q (w 0x15ce29585728aeb 0x201a4a9c1bf12a5 0x70453048078662 0x298e22e8a6294c3) (w 0xdc22fdc5270bf5 0xd3c1d84371869a 0xa4e0db82928763 0x77a21ec3510879)))))) (q (q (q (q (q (w 0x6e428b41df8366 0x15e02b89de8a2f 0x17524efc4e51495 0x138c53d45d58a5a) (w 0x25de27089769497 0x269a4f8c1bf13e1 0x134454949a7867a 0xea624783a894f7)) (q (w 0x2331c6630001 0x197c00046658cca 0x633080008cbf 0x70a330c6930385) (w 0x1a5c0e146938d2a 0x70e34c81c28d2b 0x19e2341c7410d05 0x1c1433d46798e6a))) (q (q (w 0x19ce36686728cf7 0x1a1233ec6cd0cf9 0x1cf434e46858d9a 0x1a6639f86da8d2f) (w 0x232fc73f0cbd 0x1cbc34940018e5e 0x1a7639786d08d27 0x19d234ac71d0d29)) (q (w 0x1bec37546758df6 0x198e37d86628d9b 0x1a021abc6fb06ad 0x1afc35746818d7e) (w 0x199635f86648d5f 0x3a0ddc1bb001d 0x70400741c7838e 0x6f60de800e8383)))) (q (q (q (w 0x3a0dfc1bf001d 0x1fc400746bf8f5e 0x1b6e3f7800e8da3 0x3a375c793001d) (w 0x1fac00746fb8fea 0x3e3a6800e8e0b 0x752003c00703a9 0x340ea400b8016)) (q (w 0x14841a98516801b 0xd4e294851e83ab 0x298a28bc52914c1 0xf3c2ea451f8a5e) (w 0x1c760be8a9c8bab 0x6fa397c2c912a5 0xcda39ac00b000e 0xf4c2ed473d862e))) (q (q (w 0x14061899a8e7f 0xce433585c68e83 0x1e4e33186ac8e9b 0xb023d7c8f70c31) (w 0x167452347eb8d72 0x1fc622a88008fdf 0x115e2f884570be9 0xeea3fac5b70cb1)) (q (w 0x20061fb83ef008a 0x298632982350b49 0xc8c1a447258e4a 0x2a4e061844294c7) (w 0x34a54ec0c90885 0x52c0a780bb056a 0x69c287414b82ce 0x186215ac4d50842))))) (q (q (q (q (w 0x2c4619d8b0f91f2 0x176c2eb82550aaa 0x2c562d586589627 0x2c00680070f99) (w 0xa2c21985f28f9b 0x2c6620b8160962f 0x4c221ac43507b9 0x101c21a4b1b800a)) (q (w 0xa2c5354b1d80ca 0xa6407582d094d7 0x1a2c2498ad6963f 0x2c860fe82ce95af) (w 0xf7a591c0df150d 0xcda030c06106de 0xbe43e64b258d96 0xcda593c80505ee))) (q (q (w 0x163c5184b2991c6 0x56e4c8815a9463 0x264612a82d70689 0x119a56bc0df15ad) (w 0x163c2e14b2b81c2 0x37c0bc8908965b 0x164c3724b2f8926 0xcdc50686169663)) (q (w 0x265436587311667 0x1ec0b54b358dee 0xdac03289a8966f 0x2ce60bc8a8a9353) (w 0xd2c1a3822f0509 0x2cf62708ab69677 0x1722530ca610c9d 0x1d02335c33b0cd6)))) (q (q (q (w 0xadc32a47418192 0x2d060118488967f 0x1f325a1c3c70b09 0x63c4da47cd900a) (w 0x136426d8364900b 0xa9c0fd8590968b 0x2afc30c85c9044a 0x29da0fdc9110aae)) (q (w 0x2d1e2588a7788b2 0x11125a4c195066d 0x111624384810186 0xddc2d5855f0a95) (w 0x2d361bb854a9697 0x175a5a7c5191695 0x17625a8c3950722 0xcea5a9c5db0736))) (q (q (w 0x16c44824b5584aa 0x2d5e28c8584920b 0xa9c2fd4b598b62 0x10fc2f742a78c32) (w 0xa9c3094b5b8c06 0x2d7630285f0854f 0x19925afc1e705a5 0xf7c1ed80350026)) (q (w 0x2d421e86ed16c3 0xd2205ac46508d2 0x1be42664b63834a 0xd41d844cd8d3a) (w 0x256234ec3df07b6 0xe4c25846f98b52 0xcdc4b384f292b3 0x2c96592870696cb)))))))) (q (q (q (q (q (q (q (w 0x15325b0cb610dbd 0x20125b3c553072a 0x24a45074805862e 0x1b92494c5a90b26) (w 0x2d5e28c8b57078e 0x5725b4cb510901 0xe7c37c4b6b92e2 0x164c5b48b6d8732)) (q (w 0x179c3284b698b52 0x3141684b6f8dca 0x2dce212850e96e3 0x11a25bac36b08c9) (w 0x2db44b64b7786d6 0x2836506833692db 0x121a5bcc2d7066d 0xbcc1a2437986f2))) (q (q (w 0x2df614185da96f7 0xb5416982ab0539 0x2e0607881ed16ff 0xd925c1c56706c9) (w 0x152a5c2c4a3093a 0x158c5a64b878ac6 0x152c1c98ae2969b 0x11641e688da9713)) (q (w 0x2e2e2ca85d691b7 0x2e362cd89e90ca9 0x5825c7c59906c9 0x7ba082c09d020a) (w 0x153c01281ff0596 0xbbc31342cb890e 0x199436f4b918c12 0x2e4e17786288dbf)))) (q (q (q (w 0x166c5cac32b0ca9 0x1764102862a972f 0x2e662c985a90ad2 0x19b25cdc4250df1) (w 0x10945c5466d87f6 0x2e4e3008b929717 0x194a5cec5bd0cb1 0x163c3284b9f846a)) (q (w 0x2e8e06e815c9743 0x26541608b1708cd 0x2c5e19b86c10d62 0xd5421b86df0761) (w 0x2d423280350026 0x27144ca87fd07be 0x100c27789a30dfa 0x1ff62cf86508dbf))) (q (q (w 0x2a762f78a9d0be1 0x2e961b585350a2a 0x2d3628c85b11699 0xd925d3c2070ae1) (w 0x181c52a4ba98b2a 0x166c3284bab86b6 0x165c13d85da975b 0x2cae2488b2a975f)) (q (w 0x13d45d8c7270b8d 0x2ed602183f49767 0x2ede2d983b70b1a 0x13ca5dcc1af0695) (w 0xd6c26e47338e66 0x97413186669777 0x2efe0748160977b 0xd142aa82550b89))))) (q (q (q (q (w 0x6941a34bc18c4e 0x2f1617983469787 0xfba520c3c71481 0x3bc2414bc7872a) (w 0x103c4fd4bc98882 0x2f2e220848293f7 0x164c5b68a7706c9 0x2f3e13c85da979b)) (q (w 0x1caa528c3c714a1 0x1c9c27b4bd186ae 0x13da5eac5c317a7 0xdfc2a84bd7891e) (w 0x139432c437f83da 0x31c05f8aa297b3 0x152c1cf891c9547 0x2bc657884f6923b))) (q (q (w 0xdd62db8375170d 0x17225c3c3cf06c9 0x102c53f8bdb8e4e 0x2f7e21c846697bb) (w 0x10e606f84391211 0x12b2484c0eb02cd 0x2db44004be186b2 0x18a25f1c3590726)) (q (w 0x18243134be58c12 0x9e413f8b270f9a 0x143c2538978964f 0x16643274be78a22) (w 0x2a4606e8a9097d3 0x19425f5c6050ca5 0x1ae41614bed8c0a 0x2f8e2d68be297df)))) (q (q (q (w 0x19425f8c40d0949 0x2ec453f4bf38462 0x269430a4bb18816 0x9406181ba934b) (w 0x2fde1be848697eb 0x162240dc63d1035 0x12643ba4bf98436 0x2084249877497f7)) (q (w 0x2ffe174882097fb 0x2d92600c9c507bd 0x9025b2c49905d2 0x48433246a38d46) (w 0x48c3314c03823a 0x13441b2411f823e 0x108c4e744d189aa 0x3400587d0939f))) (q (q (w 0x17ba3e8c007102e 0x942602c45b08a6 0x37c3ba4c0780fa 0x302e28c8c049813) (w 0x194a606c269049d 0x37c4eb4c0f855a 0x30460f2854c93af 0xee2609c4531525)) (q (w 0x30562c685870792 0x12ba4e3c9c707b9 0xa9a255c4ab06b6 0x205c3e842a797a2) (w 0x1f4613b8a62895f 0x205e40986411011 0x298e40986331045 0x2c4218fc31f068d)))))) (q (q (q (q (q (w 0x14e2588c2590aae 0x7ca48cc6191232 0xe7c1b24bd18406 0x14642d88c0b1712) (w 0x5ac01184869713 0x305e11785da9817 0x17ea60cc11102bd 0x1ab439582930c6a)) (q (w 0xefc2e146ad8546 0x1c4c37383ff07b6 0x20ba1ffc8df0e3e 0x1fc1fb472b8c6a) (w 0x75c1214c1b86fa 0x307e2c785c6983b 0x121a386c70d0a6d 0x19725fac48117ea))) (q (q (w 0x152c2a9855503ae 0x72413489e09843 0x1aae35582429847 0xcea612c3c5085d) (w 0x3040df4987930e 0x17bc157829a984f 0x88c4f94c298bea 0x70e12f81c29857)) (q (w 0x94a12fc1eb05a5 0x261a616c1bd0376 0x3b43f1498785ba 0x80c0f74c2f81e6) (w 0x1dfa618c54b0aa6 0x155c44c4c33832a 0x228c20e875e986b 0x59a61bc25904ae)))) (q (q (q (w 0xdec2a94c3981da 0x7fc14e82d086f7 0x30ee5bf81f10396 0x194461ec3d309b9) (w 0x96c3a94c3f8ca6 0x310e4f188b49883 0x248a4c3c259130d 0x121a237c45308de)) (q (w 0xafa491c39f072a 0xbea622c6c10d62 0x18a454182b1067e 0x30ec0108b7e988f) (w 0x8401185529877 0x3c407589629893 0x312e013855292c7 0x16924b1c96302d9))) (q (q (w 0x31361a286510462 0xb4c16780f1184d 0x31461a98552989f 0x1952629c1db113d) (w 0x2fc45f34c558b46 0x2ea64f28ba897e3 0x315e32f869f03bd 0x27ca1c2c3930709)) (q (w 0x4f2027c04f00a2 0x175a028c115019a 0xab414d41158ace 0x2a7262cc5990ca2) (w 0x17bc0648c59170a 0x316660285fd0be2 0x32462c81d30535 0x31662fe85f10bde))))) (q (q (q (q (w 0x32462c89530c51 0x31662fe85f10bde 0x316e2c383c90b19 0x1ecc21dc4070875) (w 0x1d2262ec8290ea6 0x1d6262fc06700e6 0x317e62f87b700c6 0x3186423863310b1)) (q (w 0xf7a395c72b1151 0x101c2e44c6386d6 0x319e319889498cb 0x100c5ea4c69919e) (w 0x314e629881497ab 0x31ae20189c709ed 0x1d52636c36b13ad 0x31be42487b50302))) (q (q (w 0x20a43db810f0f31 0x31ce06e89d498e3 0x161a63ac2050c4d 0x1eea63bc5a90b2e) (w 0xf7263cc7cb0c66 0x27243714c7b8806 0x2bfe1b58aff1393 0x31f642180730f69)) (q (w 0x22c400580070da1 0x2c00387d498ff 0x6ec1264c819066 0x320e0058007037a) (w 0x23a640c00d1901 0x34641408f89d2 0x1c00586be9907 0x1afe3df800d0f7e)))) (q (q (q (w 0x1c005800d0fb1 0x16bc12647d9909a 0x17741e785a6990b 0x1ccc30b43cf8bb2) (w 0xe065b383808b4f 0x2112643c5190aa5 0x1532644c84f06d6 0x7fc1264c8b8a32)) (q (w 0x237c29b4c8d840a 0x324622a8442991f 0x193a513ca270c19 0x31416a4b9f973e) (w 0x308e2d78c229927 0x166c2c34c958b3e 0x182a64bc5b5042e 0x102c437460b944e))) (q (q (w 0x13143d64a27880a 0x165c4f04c998986 0x12643b74c9b83a2 0x12643bf4c9d8f56) (w 0x248c2b94c9f9132 0x328e21285dc9943 0x32960c9840b1215 0x329e41784c50f29)) (q (w 0xf72654c5a30ca1 0x164c2ec4cab938a 0x32be1d583dc995b 0xb5261cc1291871) (w 0xbe40034cb183d2 0x1ec4cf4cb385ee 0x154203dc0f500ee 0x25c0b64cb58b62))))))) (q (q (q (q (q (q (w 0x132c44d416d984e 0x146a265cc990f3a 0x194264cc5a90b56 0xf4c2d24cb78bfa) (w 0x268e24889a29973 0x131a511c39f1445 0xbe41a544c78996 0x194465c86528997)) (q (w 0x12640c98bb09973 0x78e0f18c069977 0x301e210842706c9 0x32f600f802504a1) (w 0xb3c6138cbf8cae 0x25e426e4cc185a6 0x330e22e8b45079a 0x8ac116865512aa))) (q (q (w 0x31de10b8c76998b 0x189c314839f15d5 0x331e1af842e95d7 0x195c11682310499) (w 0x332e20184f49993 0x1efe3df897918f1 0x1eea666c5570b89 0x283a3e3c7c70c72)) (q (w 0x289259fc593167e 0xf3426e4a258b56 0x19446618654999f 0x15742d585d89987) (w 0x334e31e87c299a3 0x33563d986410f75 0x176c2ef85ab0ae5 0x334e66987ba99af)))) (q (q (q (w 0x142a66cc1950ee1 0x195c6514cdb884a 0x164c3284cdd99b6 0x10a6214836499bf) (w 0x194a479c25511e5 0x6243b84ce18652 0xe4c4824ce38f22 0x81c1284ce5873e)) (q (w 0x82c1694ce78a9a 0x33ae004829a99d3 0x1952674cce90a99 0x195c1f94ced897e) (w 0x16b42ee43f187e2 0x33be17982ce87e7 0x33c62d685b70ae1 0x33ce41e84930eed))) (q (q (w 0x24b267ac2f30c55 0x1244453492d891e 0x21e267bc92d0f1a 0xbc41a54917922e) (w 0x242267dc26b19f3 0xa72649c0eb1926 0x33f615785eb0192 0x221a67fc9e718c9)) (q (w 0x2b1a680ccf7122e 0x14da681c481072a 0xc941a24d058e22 0x10c1264d0784ce) (w 0xb3c060829c8087 0x16d432c4d0985a6 0x252e10d894a9a17 0x162021c04304a1))))) (q (q (q (q (w 0x195401e805987ae 0x2ea2686c14d02a6 0x18ac1e7862708b6 0x116e0708770879f) (w 0x2ea6103820304a1 0x1c125d1c1711745 0x22b4659800b001a 0x1962659c2f905ee)) (q (w 0x65c3de4d0f8b72 0x171a49fc93f0e92 0x126c0974d119442 0x29242884d138a1e) (w 0x302660488109a2b 0x175268bc40309ed 0x11c460945d58462 0x2c062d58b009827))) (q (q (w 0x31ba4a0c4e71281 0x24b448b493f927e 0x24b62728c1a922f 0x1ab239ac00d0e69) (w 0x74464a45e58bca 0x306e2d48cac8d5b 0x32c21bdc5b706f5 0xe645f14c6f81ee)) (q (w 0x258e4a0896297c7 0x1b4a4a5c5b51295 0xd8c5d546d3936e 0x2e060028b809757) (w 0x326a575c9e315d5 0xc0504c958392 0x2e2e2d48b8a8143 0x26a64dc5af0cb1)))) (q (q (q (w 0x3fa04cc0990006 0x308a04dc0fd000a 0x11b423740fd83a2 0x11be2d48c9481ff) (w 0x2d5a050c19f0141 0x6545b24b578b62 0x2c9e1398b2696cb 0xdac202806707bd)) (q (w 0x433880749847 0x19c64198c8080eb 0x320622b860f0be1 0x1dda5a0c01f1681) (w 0x32b64048c9581ba 0x2b824abc4e312ad 0x2c6a570c9050a32 0xc041a24b1b8006))) (q (q (w 0xbb419083449963 0x21d4202876c9a33 0x1d1c20287989a37 0x10c116821e9a3b) (w 0xbb41a24d1f849a 0xbc41768c829a43 0x34962528b0c9a47 0xee2546c0eb1519)) (q (w 0x14b43724d27878a 0x14a4695c3611a53 0xa7400281f09a5b 0x14ac29685d89a5f) (w 0x7ac0f089e09a63 0x7c1694d338b5e 0x34de0f58aea9a6b 0x34e6075829905a9)))))) (q (q (q (q (q (w 0x1e5a69bcd3705a5 0x1c3c1ef4d3b8312 0x15345b385748e1f 0x28ae2718a2a8aeb) (w 0x34f6460855711a9 0x2dc60758b711211 0x2a7269fc4c50eb9 0x12c10e4d418fe2)) (q (w 0x2aca6a1c5870b0a 0xcf43284ab38336 0x313c0f481ba9a8b 0x351e15b8626989f) (w 0x35263af840710cd 0x23426a5c1930ee1 0x32926a6c8bd0aae 0x3437d4d4f85ca))) (q (q (w 0x1bee45a80070016 0x1c7a1c0c3810aa5 0x1ccc30c469b8d36 0x354e2fb890c9aa3) (w 0x6ba1ebc3d700b5 0x9fc50f4d5582a2 0x176c3018cce943f 0x355e2cf8654999f)) (q (w 0x35662cf860b0ff9 0x348a6adc55718c9 0x70228bc5290a2e 0x14a4003800b001a) (w 0x357600681ba9a47 0x1a5435e4d5f8016 0x1af613583448d2b 0x2f1a5fecbfd1021)))) (q (q (q (w 0x18525e3c5710736 0x16ec4e14d618aae 0x334067804e9387 0x3ea027c13f027a) (w 0x124c5ef40cd8942 0x181c22c8628827f 0x34d60108d3497bf 0x16326b1c0bf05a1)) (q (w 0x96c3a44d658b6a 0x35a60f582ce9acf 0x14da6b5c1e70701 0xdac05a4d6d8aae) (w 0x124c070865c816b 0xbdc691465d85c2 0xbbc17a8d229adf 0xcd64be83349ae3))) (q (q (w 0x1e0c005800d0ee5 0x1c123b9c783000e 0x22b4006800b000e 0x3400381bc915b) (w 0x35ce272886492fb 0x3400580070fb5 0x18fc43647db90d2 0x271c2784d759052)) (q (w 0x14da4e3c0670756 0x43c3ce48e791ce 0x35e60af893b1aef 0x189a6bdc6371075) (w 0x174e1a286510ba6 0x282c6bec6371159 0x2c0038c7f037a 0x17f43048d23001a))))) (q (q (q (q (w 0x9e456185d30a5e 0x19bc49e45d3868a 0x101427887d50e0e 0x1f6c00787e500ce) (w 0x340058007115a 0x141c0b786090916 0x189c593862b097e 0x172c32a8c43068e)) (q (w 0x174c2d485cd0b5a 0xd1412a828304f2 0x19c2278c6111586 0x26f463f85cb8c76) (w 0x310c0068d230e6a 0x13c419083250c22 0x17362fe862689e3 0x174e31f863b1189))) (q (q (w 0x174e2e98d7b106d 0x9fc2b485cd1836 0x13144e344f189e2 0x20bc41687531052) (w 0x35da49ec8370f2a 0x141432749c7824a 0x181c21245058c4a 0x14162ef85050a5e)) (q (w 0x14ac30f856715f9 0x1416278833d0a0a 0x14ac30f85671581 0x175c27d86589587) (w 0xd0c2e78510964f 0x14242ef45cf8cae 0x195459385cf0692 0x141456186510c42)))) (q (q (q (w 0xd0c289450589e2 0x181c323842519ba 0x14b42ce84a50c4a 0x144a2e7c4f10a0a) (w 0x17445608979067e 0x12942e7861f0ace 0x13c4282852d0b3a 0x1b442c98d7c8a0b)) (q (w 0x26f4005800d000e 0x167c691852d0e6a 0x173e27882f705f2 0x32cc368c5a91415) (w 0x8744de8c7f0c6e 0xbe469182f312a6 0x282e11c84f105ee 0x18dc6598d451835))) (q (q (w 0x14ac4a989bd18fe 0x173c505800b0a5e 0xbdc17c8d2305e6 0x1374327495389e2) (w 0x14141b18361064e 0x173c4a9800d0a5e 0x194427882f705f2 0x173c4a9800d0a5e)) (q (w 0x254e27882f905ee 0x16bc505cd311905 0xbdc4a987cd04e6 0x1ff23e6c4f105f2) (w 0x9e427885d90c3e 0x254e2e787cd064a 0x254e4a985af0ff5 0x20543ba84910871))))))))) (q (q (q (q (q (q (q (q (w 0x91403388708873 0x231441d8769042a 0x18ec31b88368ed3 0xb0c35a86a70ed2) (w 0x18ec45e476983b6 0x13723b4c769106a 0xd242ef83cd0336 0x10e440848bd84f2)) (q (w 0x1df221cc81f1026 0x1da4408c0e901ba 0x317c1c884450872 0x5bc1e68cb7085e) (w 0x10e40d284dc8873 0xf341a488bd19aa 0x177c32b85ab0b5a 0x188430385d91836))) (q (q (w 0xbcc16b86510c3e 0xc9413c850509e2 0x19544a985cf0f9a 0x10e62e787cd064a) (w 0x1bac3f284c50fc5 0x1116005800d000e 0x2c00680070fc9 0x6340c487448a0b)) (q (w 0x46c09287908b9f 0x1da608887948237 0x1ddc3d980df1055 0x1f964088c088f9b) (w 0x20460ed80dd0f09 0x207e0bc817d0ebd 0x22f612089351275 0x1412007c00b001d)))) (q (q (q (w 0xc841a34505913a 0x2b060068c7e92a7 0x18c561c1db13b9 0x1d4c41a87b301ba) (w 0x18c45e4b278eee 0x20840ed88be917b 0x20a4202893c9813 0x1e543a9818d09da)) (q (w 0x332c0398914927b 0xdac03983e09967 0x337607482c287c3 0x14da6a2c19f0691) (w 0x29aa2f1c6150bc6 0x18544a185370bee 0x250e47b896f147e 0x1e02535c2590671))) (q (q (w 0x5ec19b4d7782f6 0xa341624d7b85ba 0xc17780f89afb 0x1cc4334d7f8012) (w 0x360e320888a9b03 0x361612b806313a9 0x1892357c6af0e59 0x214a6c3c52f0a56)) (q (w 0xd223a7ca370e9e 0x9dc1a44a3784e2 0x293e0e78a4e9b13 0x2df62d4859316f9) (w 0x57a6c5c64110ed 0x363e0928d8d80c6 0x364627181a302d1 0x2d2245ec2151179))))) (q (q (q (q (w 0x2ef43964d938d96 0x90400a81de977b 0x1f943dc4d95847e 0x36665b383649b2f) (w 0x1a5e33086971b29 0x93a6cac08102d1 0x31241c04d9b8436 0x2440f482509893)) (q (w 0x367e0958a689b3b 0x1e6a6d0c1210cb5 0x10ac2ed4da3821e 0x16bc4fd85da9b4b) (w 0x36a631988769b4f 0x36ae2ca83b30b11 0x110a6d6c26518c9 0x18a2221c5f508ae))) (q (q (w 0x2d8a6d7c60105ee 0xaac4dd4b6384e2 0x2d4c5a24db1855a 0x154a6d9c59f0caa) (w 0x33b21f5c25107d6 0x25942e384f50b1e 0x36d636386c913ce 0x2d9a4fac5f713e9)) (q (w 0x122c2894db78a32 0x2f460108bd09b73 0x36ee470830d02b9 0x574345830514b5) (w 0x36f63608d7a94b7 0x20aa6dfc5671945 0x17f43294d8b9b16 0x370e56789d89b83)))) (q (q (q (w 0x242a6e2c6411055 0xfec5964dc78806 0x122c2fb850b0c9e 0x2cb627488628a17) (w 0x176c4f283d306c9 0x368608e8da093cb 0x372638481d50a6d 0x31626e5c60713f5)) (q (w 0x32414d4dcd8a32 0x374630186529b9f 0x164c6e9c5a90bb5 0x14643018d989bab) (w 0x11644f24d998b62 0x375e4bc850c93cb 0xe026ecc5990949 0x8c42c443818a32))) (q (q (w 0x16845c14ddb8452 0x10a22d0c5db0bba 0x10a62d084238846 0x309a2d0cc1d05a5) (w 0x97c1678043197a 0xac4328425f83d6 0x11545494b838566 0xa5c30285f305a2)) (q (w 0x30760218cc09527 0x32f60e5832d1985 0x2e9a660c4c510ed 0x2e9e4d785cd073e) (w 0x17346e0839f1689 0xe7c3144ddd935e 0x2e465c886090ae2 0x2d7256ec20b15b9)))))) (q (q (q (q (q (w 0x378628c8ddf852e 0x17ea6ccc5991b31 0x113630a8619089a 0x2c9222fc45f0c19) (w 0x2d14517460d85ae 0xab415882ce945f 0x378e10585d8964b 0xd926f2c0731275)) (q (w 0x7846844de78ad6 0x75c06b82d29bd3 0xf3c2ec4deb82c2 0x18c43198892879f) (w 0x18be31788968c63 0x5423c9c7930525 0x245427b405980b2 0x37b6319875c922b))) (q (q (w 0x19fe000867f024d 0x94249ac9350489 0x1a0437640918122 0x2e605c843d024e) (w 0x49e1a6835108d5 0x8f41a6c2510ff5 0xd4612a805f03ae 0x2de0db80b70f25)) (q (w 0xcea0dbc0630eb9 0x2b42130c2db04c2 0x26d216dc0e91332 0x1a5418e46818916) (w 0x12ce2598a86863b 0x27fa317c6330c5d 0x8bc668469586d6 0x100454b46ed846a)))) (q (q (q (w 0x1d9a1b4c369091a 0x123651387590806 0x18bc44d863911a5 0x1e4e0888a888c5f) (w 0x224208fc06d023d 0x3844c248d39846 0x18cc3bf499985ba 0x11641cf84a8944f)) (q (w 0x226a544c6290c4e 0x232631888c90c7a 0x1dd26f7c07d037d 0x1de23bac8ef17fe) (w 0x116a477c8ef1476 0x1e3a22dc4630fca 0x58251dc77f0c66 0x37c606f8bff80e6))) (q (q (w 0x37ce13681e104a1 0x2b560f08ad504a1 0x348a4bec00b12f9 0x37d62fe89bd1506) (w 0x231631c863d1189 0x37de4668593118d 0x17623c9c4c50f25 0x37e632b85690502)) (q (w 0x18dc560c8b11581 0x348c4be85869bf7 0x19c4fc4dfd8cae 0xb7c3a84dff84ae) (w 0xcdc12b8e018ed6 0x9645654e038672 0x38160dd82ce9597 0x2632703c0070016))))) (q (q (q (q (w 0x38261b0836309ba 0x382e56587271995 0x1c9e66587271555 0x2f6e2018bdb1995) (w 0x38363d381111129 0x383e6658967125d 0xa9411181f90639 0x384644684cc8447)) (q (w 0x230a57ac6e915e9 0x199a461c8950c7a 0x1b5619b86d50632 0x226a709c4bf09e9) (w 0x79c6844e158c6a 0x149c29186129c2f 0x38660fe85d88a4f 0x16246ea8b531849))) (q (q (w 0x37d2612c6570b26 0xb5c1694df58e6a 0x386e121833b03ae 0x204a2aec55d0c55) (w 0x12ca70ec87701d2 0x12ce34884f3096e 0x221202ac055029d 0x1a4643b814f8c72)) (q (w 0x3e003800d001d 0x152442c1251011 0x136c62a40558656 0x80c6844c558656) (w 0x381a70fc62b135e 0x6fc7024e078e6a 0x38563208e149c0b 0xe0a710c6411131)))) (q (q (q (w 0x388e1dc84850006 0x2bd63838af509e9 0x38962cd832b196d 0x2d524e7c657139d) (w 0x195c5d74b558d82 0x1a9635282c4975f 0x35ae32b85191ad5 0x195c10581ff0a99)) (q (w 0x219427487ba9c4f 0x312632b8c489c53 0x22fa60ac6571829 0x265405a4e2b9846) (w 0x123c30c40b5938a 0x206c4094e2d85be 0x38be1b5853a9037 0x25f40058d231829))) (q (q (w 0x343754e3189d2 0xf5a375c00b000e 0x176c05480a70076 0xcac19486709c67) (w 0x1c00686da9c6b 0x63c3cc46db8016 0x2d422484649c6f 0x1b7c2e4871f132a)) (q (w 0xdac24784030aae 0x161c1158d428dbf 0x373c2f84e398cae 0x13641964dcf8bde) (w 0x257e4af87969c77 0x10142ed827b0ea9 0x189a71ec65707f6 0x17a43134e3f8c02))))))) (q (q (q (q (q (q (w 0x390e0bb87969c83 0x38f2722c4c50f2d 0x38f620188530b3e 0x19520dfc299037d) (w 0x8a44be4e4789ba 0x1f02725c2071c93 0x57a726c7b718c6 0x39460bb8e4f821e)) (q (w 0x110a729c1111639 0x1d9272ac735001a 0x1d9641b87c31b1e 0x363e3db8d8f0eb1) (w 0x1f0c3d280731ca1 0x35e23e1c83710da 0x1eec3ce807302ee 0x1d4a728c82d10ca))) (q (q (w 0x20f272bc8351846 0x396641a88391ac2 0x396e19283211a45 0x25c460c4e5d84fe) (w 0x18fc4634e5f898a 0xc8437d4e61907a 0x18f44484e63864a 0x39343dc48b99172)) (q (w 0x1bf420b89c502be 0x359c3e24e4d8e0e 0x105c121815f1acf 0x1cd42214e658cde) (w 0x399e2738e548887 0x3942734c63511a9 0x348c7334e6b9832 0x381e0068e069ccf)))) (q (q (q (w 0x2a4e3028a930ca5 0x39b60e581cf0509 0x1eca709ce130ca9 0xb4a737c82900e6) (w 0x310441c4e7183fa 0x25ce70a89729883 0x1e52739c1771535 0x39d66bc8e6b9cd6)) (q (w 0x13d425f8d111261 0x1a3447089e70dfa 0x39de2968d429a23 0x39e633886350ff1) (w 0x39ee43a86331ae5 0x195c60a8d2b12f9 0x37b43b64d2b9a46 0x1d4c08787469bdb))) (q (q (w 0x368e6d1882a9cfb 0x33523b2c7651125 0x181465c489389d2 0xc847034e7f839e) (w 0x9e41a24e81864a 0x3a1654486529d07 0x6544294e878c12 0x190441d4e898f12)) (q (w 0x5f43bc483b8c72 0x19043bb4e8b8306 0x18ec44b4e8d8efe 0x3362747c83b105a) (w 0x37943b84cd98306 0x3a463bd877f0eee 0x3a4e2fe8a891b81 0x1e2e3bf86390f15))))) (q (q (q (q (w 0x12ce06f84910965 0x194c11a83290fb1 0x211274ac5fd15ce 0x1ed43bc8e8b0966) (w 0x24da74bc4e5108e 0x1d7444a81611226 0x1a4424884b3036e 0x37c348491389ca)) (q (w 0x13b42728e931226 0xd1c74981a50f16 0x139427682f309e2 0x287c3ef478b864e) (w 0x1954329859f0c0a 0x13cc49b84bf1106 0x105c49d882a9227 0x1d6c03189130e0e))) (q (q (w 0x3469184429227 0x9dc13e82ed0887 0x24de0d28349068e 0x10241e084491c21) (w 0x238437e84f709e6 0x6dc3ae8b2f02c2 0x1f8a0dbc85d01be 0x1026006800b000e)) (q (w 0xd1c13b827d05da 0x22640db81a50692 0x6de09a84b3111e 0x21dc19389371225) (w 0x6dc43b814f10fa 0x13b468083270c86 0x3354272878b1d1a 0x1d1413b8772829f)))) (q (q (q (w 0x224c0dbc18102fa 0xd241a3820505da 0x53e193814f02de 0x20d43c5c6411121) (w 0x15942e68d089127 0x3a1c703491383ce 0xd1c0d7827d04ee 0x1e4c3d5493796f6)) (q (w 0x2d7c7404a1f9132 0x22542ab889296bf 0xa9c2aa86f9120a 0x18ec27984490992) (w 0xe2c1fd8e8f13b2 0x2c8c47b86fd06ce 0x1a2c470871d1552 0x1e744168e73021e))) (q (q (w 0x287c259885d111a 0x3a32153c6431d1a 0x34046c582a701be 0x18f43c342a789da) (w 0x8ec2e2438b8efe 0x14542c785370622 0x17bc32785550516 0x17f42e6895b1512)) (q (w 0x10cc35d8a3f13ce 0x1a24345868d1d1e 0x22540878e731646 0x3a34259879d105a) (w 0x1dfa11dc4e509da 0x8ec3e680df0c82 0x122c6c584e51126 0xc847408e1f1226)))))) (q (q (q (q (q (w 0xbcc2788e090626 0x13b4272814f054e 0x139415382f3126e 0x3354276814f1c12) (w 0x5f40bb876e8477 0x53c11d82a799c6 0xd1414181ae829f 0x26b4703423b868e)) (q (w 0x132645786da8623 0x3a5a35dc2791b65 0x100c526414f829e 0x18ec46546db9be2) (w 0x100c72684f68e3b 0x13b4275493780e6 0x1dec24c8872943f 0x100c72f8c9e949b))) (q (q (w 0x32744788a4d00e6 0x20a43208d7299c7 0x39441d587c29b67 0x31ac27b8707082e) (w 0x24c23e1c8c30806 0x1bf427984f70806 0x36cc0398e7511c2 0x12fc6ab84449187)) (q (w 0x39d447086fd09e6 0x38244618db300e6 0x37dc5e748c389da 0x1d125e7c6570df6) (w 0x2f3c24c878716fa 0x332c1fd840511e2 0x327c262863d1cbe 0x1cc73a88e10dfa)))) (q (q (q (w 0x13b44618c9d149a 0x230e17882ed143e 0x34ac382863d0fc5 0xc94006800b000e) (w 0x382417682f11186 0xa5c16848c389da 0x18e43c9887101ae 0x13ca5bec7991ae6)) (q (w 0x344437e84031262 0x2df40398e7511c2 0x9dc13e8e0719c6 0xd1c1a281af04aa) (w 0x13b450f8e090476 0x11ec2f7423b9186 0x15841698d090a36 0x17746ea86490406))) (q (q (w 0x100c498827f0bb6 0x1bf427984f707f6 0x36cc0398e7511c2 0x8ec74083210cae) (w 0x13b450f8e091186 0x375448f8df696fb 0x100c478827f0bb6 0x1cc31e8e5f07f6)) (q (w 0x2df464e8a4d193e 0x195c461823b1d02 0x30f211dc4ed1c12 0x2c343298651093a) (w 0x9dc13e8e070c12 0x38241a38345035e 0x1cc3e148c385e6 0x80c2e68e8e923f))))) (q (q (q (q (w 0x3a0470f847505a6 0x8ec17988c30642 0x8ee2768a1f1c12 0x335229cc23d0a71) (w 0x123211dc2a70476 0x13dc25f897b034a 0x6946c448c389e6 0x1bf435d88c296fb)) (q (w 0x2df462f815f11c2 0x1f6c4148d73024a 0x1aee193865710d2 0x21a63a98de50eb9) (w 0x90c2ad81b318ad 0x22525e7c25b0b92 0x2f3a61ec8391bca 0x49441e4bcf9216))) (q (q (w 0x30f45e7889918af 0x36c01c834f10d2 0x5840af83dd01b2 0x105c4e289e71d22) (w 0x1c1c37e87010cde 0xc9c5be88c3091a 0x223c204403980e6 0x1c1c20b8de5069f)) (q (w 0x19c4264840309ee 0xe650f86bb0072 0x2df42cf82791401 0x1026193865718aa) (w 0x19c435dc641069d 0x13b401c84091187 0x280624c883c8073 0x327c5268e911bca)))) (q (q (q (w 0x1e1c24c88c6943f 0xe9c1d584bf171a 0x123447883dd1996 0x195c2768b7d0812) (w 0x1bea3c3ca4d064e 0x1bf43c387730932 0x287c34688e112d2 0xe45268c9f00e6)) (q (w 0xb5c17682f305e2 0x90a01cc23b057a 0x1e1e33784171bd6 0x231e118848d1c25) (w 0x2f3e19384ed0812 0x1d12188c3270621 0x2934202876b0932 0x174a62ac4f309ea))) (q (q (w 0x32763298b3f0c0a 0x10e41888c55097e 0x1c1c5e78239050a 0xc9c1a28347034a) (w 0x195460f88f08623 0x13d424584bf0c56 0x9fc103848d09ee 0x1e1c38387290622)) (q (w 0xd140d2825518be 0xc9c2768039068e 0xbc40db40398476 0x5bc1a3834905da) (w 0x335411d83270072 0x6de2ab8bdc8073 0x41620b86730209 0x8ee423893b1049)))))))) (q (q (q (q (q (q (q (w 0x1e1e3838311882e 0x24ee42a863710a1 0x13d425f8e95172e 0x1f641818e3d0f0e) (w 0x100c51a4ce39d16 0x13da51ac65707f6 0x215c24c8a350f0e 0x1de417a82050416)) (q (w 0x1e1c2794d119d16 0x194c42b84bf0932 0x338c15882b305de 0x31f43bc88431a22) (w 0x53c01c87b51d16 0x215c2fe893a99c7 0x12fc24c8653172e 0xcac3c384f509ee))) (q (q (w 0x31f43bc88431c7a 0x53c01c87b51d16 0x12fc64e88528f0f 0x24ee27b84f30806) (w 0x122c24c8be510ad 0x8ec47086fd1276 0x31f43bc88430652 0x53c01c87b51d16)) (q (w 0x18f4266423b99c6 0x15ac4288365088e 0xa0451a8dd5139e 0x101420088530eaa) (w 0x13cc1fd83fd0806 0x2134421864309ee 0x1ed4745884b1082 0x215431c88468803)))) (q (q (q (w 0x122c24c8857135e 0x1f6418887070802 0x4d467187870476 0x1ed47458c7d0ef2) (w 0x211a11dc14f0072 0x3a2c71e83119cbe 0x133660c88468803 0x1e1e412863f10a1)) (q (w 0x100c25f8853167e 0x238437e84f709e6 0x3a2c11d8797099a 0xe43da884318fa) (w 0xbbc5f244cd829e 0x122c24c88571083 0x53c01c8779099a 0x28d41068e32899b))) (q (q (w 0x101442987550502 0xc4432b83fb0806 0x6c420084cd0fb2 0x31f4745823b0f2e) (w 0x53c01c87b51086 0x376c4ec403989da 0x102424683dd074e 0x271432b84ed16fa)) (q (w 0x53e46183270dfa 0x1dac2468d530ca1 0x13b45be84090462 0x53c03388c3064e) (w 0xd2416b82f31a02 0x13b4193819b1566 0x2e3211dc4e909ce 0x276441a859b16ae))))) (q (q (q (q (w 0x195c63186411076 0x37144e283dd074e 0xc4637e84e909ce 0x9e46ac8ccf0ca9) (w 0xc9432b859f0ffa 0x13362cd89d88803 0x226430b85f70ca2 0xc9437f88f70622)) (q (w 0x3512188c2f305ae 0x1004246483b84ee 0x13a427682f30622 0xc46192883b0476) (w 0xd140b282550b41 0x340418845a1868e 0x13b419285a105e6 0xc46383866f09ce))) (q (q (w 0x34456863718fd 0x1d4a2d0ce311cce 0x19c31bc75d0c82 0xc94188883b1097) (w 0x13b411d8e090b42 0x66c5e783488477 0xc46192883b09d2 0x3404200848d09ed)) (q (w 0x231c5bd440189da 0xc4420082f309e2 0x13a427383251076 0x38c473388c48623) (w 0x124427984bf131a 0xc443b9834f0fbe 0x20a211dc4e70476 0x8ec188ce290c82)))) (q (q (q (w 0x3a3a11dc4e902aa 0x8ec17683211526 0x594738423b89ce 0x10061788347068a) (w 0x19042d0c8d30eb9 0x27145af8d8b1cae 0x24f46b58e568fbf 0x32d242ac4e909ce)) (q (w 0x11a44ec889106ce 0x2154320875d1846 0x7f41038d091b16 0x35c0b280f10696) (w 0x2acc0e681cb0fbe 0x139c11d840105e2 0x1f7e37e8995138a 0x1f7c42ac19f1561))) (q (q (w 0xc423efc23b05e2 0x3472462c4e902aa 0x315427b84051a7e 0x215455988c50fbe) (w 0x1f7e274823b05e2 0x21fc2628061009d 0x21ec4158a790eb6 0x1df43cd87dd10b6)) (q (w 0x1843208e5680c3 0x168443b4061938a 0x1a1418889c500c2 0x123427b87070dfa) (w 0x72c3ef84f11226 0x10041898ab303ea 0x13a411d82f110aa 0x3402030c15509ce)))))) (q (q (q (q (q (w 0xbc4030848b1c3e 0x13b4273823b0396 0xbb4425814e80c3 0x123457d897a829f) (w 0x1d84007423b850a 0x10243b98193001f 0x3404176814f0476 0xd24276823905e6)) (q (w 0x230a0a7c16f064e 0x139c0a7823b84ee 0xc9c1a484e905da 0x1d620a7c06102de) (w 0x1dec3ed819316fa 0x1842748327029e 0x64c3a3414f85da 0x1baa188c5cf0ede))) (q (q (w 0x20ea200c7730312 0xc442008409864a 0x13b4176814f1c12 0x3824740414f80c2) (w 0x13b40a78ab3068e 0xc420a7c06102de 0x53c1788ab310aa 0x1904412406180c2)) (q (w 0xe4030814f908e 0x1e3c24c88d48073 0x1ecc7378e6a80c3 0x13c650087768803) (w 0x22222d0c06302c1 0x16822e7c78f0922 0x36343dc45a181be 0x100c47847618eb6)))) (q (q (q (w 0x13b427984f5149a 0x1ee60c08d4a8efb 0x1ee43a4817d0e89 0x1f7e178896a8f73) (w 0x20ee43280670eb9 0x1d7441d825b0485 0x2c94684484b912a 0x21bc652886a90ab)) (q (w 0x21ee3bd88730eb2 0x23163b58e2b110d 0x25ca0fbc1f703bd 0x310c39a40398072) (w 0x317c2468914918f 0x244e1938bc291a7 0x33c249dc7351379 0x24f62e689af073e))) (q (q (w 0x26bc602856d0951 0x396c602456d8b9a 0x2a241cf8dc10952 0x25ae2fe85cd135e) (w 0x219436d8dc31129 0xcc401c84b30922 0x2adc4ec46db82fa 0xcc401c86db139f)) (q (w 0x16a42c98d428db7 0x28d60398c6c9403 0x147253ccab70ba5 0x28f2549c1cb1c2e) (w 0x28f616984890052 0x2ac616985490911 0x5840ae807318e1 0x189c251857096bf))))) (q (q (q (q (w 0x30f25bec2f3161a 0x105c121886904b6 0x21ec27b87070cde 0x22aa434cc5f091a) (w 0x1f6c26486fb1b8e 0x1904432487b8e6a 0x17c20b8e749157 0xe8427980a30e0e)) (q (w 0x248c2a74bc38916 0x80c67e86268a9f 0x189e16882d3147a 0x2f3e41f81251135) (w 0x14e191805302a1 0x121a0a8c1a50fa1 0x76017801d0742 0x3be07780f70381))) (q (q (w 0xc8e56f8acf16f9 0x21923e8c5410cb1 0x31aa5bec8291b1e 0x379444c4c3d80e6) (w 0x100c27b8707082e 0x7b44cf4c5582fa 0x31544394c6d96fe 0x385a62ac83d119a)) (q (w 0x100c48a4c718396 0x2456441886300e6 0x32aa63fc52b0a95 0x3a0a64ec6fd080a) (w 0xe46e14cab864a 0x25146614cb58662 0x333e2cf82790bbe 0x338e39a80071335)))) (q (q (q (w 0x377c6718325199d 0x16ac21c8ca11932 0x1c6ae4ca18cb2 0x304c2f74ccf8016) (w 0x150429e82d31827 0x14f62fe85cd135e 0x100c43287930f31 0x1bf427984f71262)) (q (w 0x234c4898b5f11c2 0xe43fa854181ae 0xeac61e4cf18662 0x220c440886310ee) (w 0x313419287348757 0x33f4258835906ba 0xeac2438ab116b6 0xa5c0f385490a8e))) (q (q (w 0x14f467882d105a6 0x1fd456f865909da 0x35d21d5c3310072 0x13cc27b89310806) (w 0x5445af88e10dfa 0x21922a4c8d31a46 0x5740398e6f024a 0x155416548d382c2)) (q (w 0x17dc238847d0c36 0x8e42a486530bea 0x1a2c47b82d715be 0x238437e84f3097e) (w 0x1112165c0d711a6 0xb2c222c327064a 0x1bf427984bf131a 0xb2448a88d311c2))))))) (q (q (q (q (q (q (w 0xe43fa84ed01ae 0xeac17882ed0662 0x9140fb82408597 0x1c1c331866f0d42) (w 0x100c61e84f7075e 0x36406d821500e6 0x2454415888110c6 0x5f43ee885b1106)) (q (w 0x15145ad84b083ef 0x85624184890726 0x14c383810d1cc9 0x12340d78c5f09ee) (w 0x13143cc405389da 0x2f0c02f87c310ca 0x8dc02981510146 0xc944bd86550686))) (q (q (w 0x1d946578b7c80a7 0x19bc20b89c51096 0x1c1c37e848d18be 0x12fc26e84f302a2) (w 0x14bc1ac800b00a6 0x742f884b11206 0x7b42a381bb129a 0x1fd456f82d503ae)) (q (w 0xbb421f80d305e2 0x196417982150882 0x7627683310072 0x32e43ed8327123d) (w 0xd941bb854e80a7 0xc94329865107a6 0x17b467e805303a2 0x85421f801d058e)))) (q (q (q (w 0xbc462a82cb03ee 0x1fd41d582ed05e6 0x13b415e853115be 0x196465a86db02fa) (w 0x764b983310072 0x26ba029cbf31971 0x1502069c5fd1826 0x6ee1988039139e)) (q (w 0x7de72d85790ca9 0xd942cc84450ca9 0x115c238847d074a 0xfec4c681f70bea) (w 0x13cc27b802b097e 0x238433c86fd0216 0x16f448a88d30d16 0x35c0be84ed0472))) (q (q (w 0xbc416489cf0ade 0x6ec16b82ed05e6 0x196465a86db02fa 0x744b983310072) (w 0x21dc09289368377 0x7de441882b10c6 0x20a2164c3251759 0xd0e20182cb9156)) (q (w 0x39421d5ca851071 0x1c1c20b84010c82 0xc9c1d5834309ee 0xb2446181fd068a) (w 0x16f40fb8a3d19fa 0x32d436d817d0472 0x25cc19880390cb2 0xb4414b82d3003a))))) (q (q (q (q (w 0x256424441f78376 0x17f457543af8906 0xd641dd8a448803 0xdf45fa84b11206) (w 0x273c0fb437d8006 0x221a0fbc3310072 0x21fc44188631b8e 0x166c0a88e468777)) (q (w 0xd641ae8ce3064a 0xa44348bf50962 0xb544cd81d70006 0xe432c85bd09da) (w 0xb220a8c2390662 0x10fc0a8887b19fa 0x16f417882ed0376 0xcc401c86590472))) (q (q (w 0xb5c17983bb12e6 0x1b6c65a801d03ee 0x166c5a3415182fa 0x120c2448ce30726) (w 0x16f41dd8151136e 0x1b6c0be84ed0472 0xcc401c8659196a 0xb5c0dd801d12e6)) (q (w 0x7dc17882f305da 0xb541be899a803b 0x20e4652875282a3 0x720ddc83d106a) (w 0x761988039139e 0x2b7c32c853d1cc1 0x39820fbc3310072 0x2b7c0fb837d85e6)))) (q (q (q (w 0x7de24c83310072 0x58420b8af5193d 0x23c452680730806 0x35c24584ed135e) (w 0x32cc2cd8cec8777 0x23c45268e630df6 0xeec17682f305e2 0x196427682390b7a)) (q (w 0xeee06b83310072 0x2adc24589af1cc1 0xeec55b837d088b 0x287a1bec3310072) (w 0x1cc2018367139a 0x23c46808a4d090e 0x122c27689af0777 0x11c417983ba88e3))) (q (q (w 0x11141ddc48b09da 0x32a2222c3310072 0xdcc0a8836519fa 0x1bec243848316b6) (w 0xbc468088b51cc6 0x146c6ef844505e6 0x7dc1be83bb156e 0x8e400e848b0932)) (q (w 0x5f4198803909da 0x174c00eccb512e6 0x546198803915be 0x2b3419182af0539) (w 0x15043138a3d0e82 0x2e7419880390472 0x7de19880390472 0xc8e14e83211425)))))) (q (q (q (q (q (w 0x1714737863b1a99 0xeac33789e70486 0x13cc2c787070e02 0x348425f865104aa) (w 0x33f414e83230642 0xb4c51e81d70e82 0xcc401c854105a2 0xb220fbc1f70472)) (q (w 0xc8e192859b0c16 0x174a1bec5cb1581 0xbcc178837d0646 0x7de34881f705da) (w 0x7c456680050539 0x18a43048d090406 0x18ec468432399ea 0xbcc19143bb89e2))) (q (q (w 0x7dc24584990776 0x25cc36d817d0472 0x5460a8801d196a 0x29e20fbcca71059) (w 0x740a883310072 0x2b3414b86be803b 0xbcc29e865882a3 0x7600e8cd48647)) (q (w 0xeee013847714f9 0x1d82222c2310509 0x44441644719b46 0x1722262c79508fb) (w 0x15062ab840b04b6 0xa5c6918e770e69 0x34bc6844545959a 0x747464547959a)))) (q (q (q (w 0x152612d8bdc803b 0x153e54d8a990f39 0x15be0f382070a99 0x1baa2e5c94f0481) (w 0x4c44b145ed8f42 0xb4c0f880031a6a 0x186e58f846301ea 0x189e3bb84911055)) (q (w 0x5aa348c0f1166d 0x1dda350c07b01ea 0x19043ce41bb8376 0x25c551899e8db7) (w 0x7c464946eb8082 0xe7401741f1800a 0x5aa017c09f014a 0x27e07a81f11876))) (q (q (w 0x1d3a052c23707ad 0x16ac55742378472 0xf5e15e845a873b 0x36aa22dc4e51cf5) (w 0x195c56a47418b66 0x1d860cc8d9e8e9f 0x33123b2c3611715 0x16c4570479983a2)) (q (w 0x97e2dc825e8f43 0x1a823e1c6571839 0x34c44f046a189ce 0x1c9626787248fbb) (w 0x36623fac35b1b7d 0xbd470f48698a5e 0x22060bf8d8490f7 0x412214c1d10851))))) (q (q (q (q (w 0x139c04f410582f2 0xf3e69883ce813f 0x255a027c185009d 0x180c39248ab8346) (w 0x21ee0e5887a8e4b 0x10a245acd3113c9 0x5dc3c9442984f6 0x23460bb8e5e8f27)) (q (w 0x331a462c8c510e5 0x3ac0de48d386b6 0x8b44be491581e2 0x1d4c12d81b6845b) (w 0x247e41c8835107a 0x24c63a981930eed 0x24de1908e6d1a41 0x318c1b585390dbd))) (q (q (w 0x1d2c3b187590aae 0x12343ad87670eae 0xc1c187804e8a73 0xf7c12084bf06da) (w 0x21ac2c780670caa 0x1e1442f87e90f46 0x15042a4855b1762 0x271438386850cde)) (q (w 0x13dc38089e70dfa 0x22ec611886e8dbf 0x1bf44e286df0e97 0x150443f46df89ee) (w 0x83c72d47579106 0x75c108802b0b16 0x90c120809d074e 0x15542c7806707ba)))) (q (q (q (w 0x152412d8bb110d6 0x1c1c339866f0a82 0x1c044f386fd138a 0x1b7c19f834109ee) (w 0x14e43ab874b04b6 0x279c47b88c50a4e 0x1bfc32089c511be 0x123427b86fd0e02)) (q (w 0x2b7c55b8acf123e 0x13b468089d90aee 0x67c0cd816f0bc2 0x25cc74783310072) (w 0x15e428d402b803a 0x25ac544856d15ce 0xbcc29e85fd041f 0x3a3c32c84ed0056))) (q (q (w 0xae198803912e6 0x84c1d886990d3d 0x9041df836d03be 0x19c1ee83df0486) (w 0x84e13e8cf883bf 0xc421d8c2ed12a5 0x156c0ef43dd9566 0x15042a48bb110d6)) (q (w 0x14e43ab874b04b6 0x237c4f38641118a 0x1bf4380866f138a 0x123448f84f70e0e) (w 0x23dc30b88c483bf 0x13bc37e86ff138a 0x2e5c16484bf0bee 0xc441938349050a)))))))))) (q (q (q (q (q (q (w 0x77c1ee82d705e2 0x15dc2f082bd091a 0x2b3c6808adf156e 0x25cc0158e8f13b2) (w 0x13b41988039003a 0x84c46141df8472 0xec400e81df0812 0x2e9a0efc9730056)) (q (w 0xbcc21c834b0a7a 0x3a3c32c802b03be 0xae4b983310072 0x22520efc641193d) (w 0x22443ae88990a82 0x1c044f386410623 0xf76246891f09ee 0xf7429cc1df09e1))) (q (q (w 0xe44ec8ab715be 0x740cf816f0662 0xf7619880391b86 0x5b424483ed0cb1) (w 0x2406280c91282 0xbcc168829d000a 0x67c21c893701ea 0x196429e84008193)) (q (w 0xbcc21c82d30192 0xcc401c823907ba 0x7401580f512e6 0x30ec1788b708193) (w 0x5b607a816b013e 0x84c1d783630019 0x31b437580c70812 0x1041d8816d1702)))) (q (q (q (w 0x5b607a816702d6 0x1045b88d35133d 0xa7607a816702d6 0xc9c32884450691) (w 0x8416a81310bd6 0x10403d899f1682 0xbc407a816702d6 0x8540f84021853a)) (q (w 0x5b432c80210882 0x10614e82f101ea 0xa741788b15013d 0x19440a184dc80f7) (w 0x14bc1b0852d131a 0x348c03d8ca116b6 0x59c1d880410d66 0xbcc14e82f101ea))) (q (q (w 0x25cc01580c9053a 0x8e42768039003a 0x18e4445401d8662 0x10600e802b914a) (w 0x318a03dcacf1191 0x19c2e4809f924a 0x219c6a4889f11d2 0x18fc4508ab715be)) (q (w 0x3263af82391006 0x228c567863f1141 0x67c43c882f0192 0x1caa0a1c01d0346) (w 0x36a4444416d803a 0x27e04f8c64842b 0x227a1d7c14319a9 0x20ba1eec8a115be))))) (q (q (q (q (w 0x741f6c8a10c7e 0x34044eb87808a7b 0x219c039836b10f2 0x14f42bb8ab707ba) (w 0xebc0b7801d10f2 0x2cbc73e8b2287bb 0x15040318e7c8a83 0x394a2a0c4931646)) (q (w 0x20b441c88290972 0x30d463244b98f2a 0x2254448886504b6 0x12e631b84b90c82) (w 0x11ac45f836b10e5 0x263c4f384b90a82 0x37c5af868b0d1a 0x43c1b5843a8973))) (q (q (w 0x1e143bb87890ef6 0x10ee25c876f0e8a 0x1a342ab825b19fd 0x11c4441887f10c6) (w 0x2cf421d88870eb6 0x6ac4ec8acf15be 0x5bc1d783dd0352 0x37c54d41438286)) (q (w 0x17f4191820e875f 0xbcc020816d0cb2 0x37644ec40418286 0x26bc2fe85070c9e) (w 0xbcc4f18e8f12e6 0x23fa020c0410286 0x12b20a1c61907f6 0x29b4218851115f2)))) (q (q (q (w 0x23e078808e82db 0x1dfa107ccf31055 0xc8e3dd875d02f2 0x1dc21eec1790e8d) (w 0x5c43d64431953e 0x5c43d3443b8f96 0x5c41ee44718f8a 0x10453843dd8862)) (q (w 0x12e61768e78895b 0x155c283c9eb18c9 0x33cc3a988351052 0x1506415883d1072) (w 0x141a2a4c40718c5 0x1db469e88750926 0x18d444488d50f1e 0x156e31a88ce8a0f))) (q (q (w 0x2b7c55b85410a0e 0x95425c82771192 0x1041a4834705ae 0x30c2fa44ad895a) (w 0x12b603d84ac8c73 0x27e0338407013d 0x1d4c41a88290aae 0x1a66415883d1072)) (q (w 0x318a093c12710b5 0x27c43a469f938a 0x22243b68d3d1182 0x10410986990c6a) (w 0x9544648adf156e 0x10410986990ab6 0x232456f8ab704aa 0x2b3414b8e78813f)))))) (w 0x8bc4648adf013e 0x12b47478239067a 0x13f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(14,106115153797167),(16,344406135492689707085302238202971051778194),(21,16242180192),(22,954875282531164297),(23,53198934889708114599313542),(28,1004403328727646255),(32,8191318245162452525103),(33,1071953480082833547),(35,1071985919098314891),(39,3166841946425577600608726120151796729356886022),(40,703177750965524787600633831443),(41,9335151511563211866289),(42,76472675437228434505547921),(43,9334975834338937225364),(44,4807475826508591366795195292188810),(48,1135043453861503065),(58,1582191371073917348503010435743750),(61,16913408222),(65,644057631560024080),(71,932345738918355079),(72,8781582520977380917383),(76,927837191354318991),(77,117659959279767),(79,5111781310923446990573970224717871),(80,62871522186872349894213771),(82,130302598029450),(90,562165413741641321675455296180960576946210),(91,282270278373146871828672757766),(92,282277532887434866873424109578),(100,5030592245943910275366760963596335),(102,75263934283211826116313222),(105,9335174031210079256727),(119,1022435325195247754),(126,9150670557827942441133),(127,71939498959767378251604110),(130,1072082975572320985181528924174),(138,9187564047075276095689),(141,711654509138894875),(143,1002758937318736161087940681743),(147,188030850195478),(150,10604478619),(151,1026944424327389391),(159,103367622207080622914215958),(161,63170838695894150493438000),(165,549711876184927797274760921228),(167,1572928),(168,4929195041722767182270459830059038),(173,12654610566797003505678),(182,5030631860934739919246071394730128),(219,299615645461932316529529192465),(221,74962256289169475059007544),(222,94018043199622),(223,1094475326778589318),(224,124804368777350),(225,1000289707586574404255930925073),(226,92918531571846),(227,99515601338502),(234,194621209395299),(239,136345952133179),(241,8781442908838773792903),(247,819750800968704134),(248,569519520206555588055367147667),(249,1035927981128999046),(251,123155772055610),(253,281390219126316311108330459184358956596295704282497058),(263,136353803870266),(265,869295344739156113),(266,16913186902),(270,95669055742090),(271,128654404575370),(273,2515266397298923036788905084207132),(278,1067478468093370536),(283,1080969473349263407),(285,869293696008650897),(303,1040432681274704047),(304,11806208971389213605905),(323,1080969475564880016),(324,864792845495984296),(329,11289920815357093109778),(333,100067639189650),(334,8191322743814277562527),(339,86871888371745),(346,1013431975707648145),(356,1139544861915488429),(357,1687630),(365,26296202859679909463449626),(382,136352328261814),(384,136351858475181),(392,911198831170329051800814698543),(398,2515266397298923014271456770277404),(399,869295895300276381),(401,86871083008033),(410,19647258430254539801411598),(417,113257281757265),(422,1071953479478657070),(423,98967590600794),(424,130845172359183),(425,16242262243),(427,14942313105852063088706),(436,3579060206902842753046),(440,12027736550504451858438),(442,1121523315976560841),(444,8191327264457543041159),(445,1040455773166624934),(446,133052987965608),(447,8781695141206782566535),(448,601710798849972047855851192454),(450,1035947225669755014),(453,1916952),(459,9187564047074940551344),(462,1085494518957400233),(468,1349335297463611990350640413746811213680492578),(469,1966192),(470,1099011915513651410),(471,86441406101644783734988825),(472,1139516820879220896),(477,119310837670039),(487,623997044324505297010300420268),(491,86867257516055),(494,711654512695451679),(496,100949106358957323512569887),(501,589329282504856493531709431974),(502,15705309280),(504,936862535504150670),(505,1085495067505451184),(511,13245271208861257801798),(512,76473745663680668939780263),(516,1139516820207952017),(520,1026937277300465809),(523,3547423),(529,1085492868750647441),(530,1085492869623087313),(532,9187564047073665196177),(536,711654512695451672),(538,24181431311140196295327758),(540,139104932995265),(541,9297870667660967288857),(542,12470512453668838203410),(545,8966144558197707735208),(546,8855504605810728960144),(550,931043344219167655751412285492),(555,133605831123122),(557,138553432137806),(559,1117027414004105365),(567,9150670557278186635437),(568,8855148809891132743705),(574,31887917817883),(582,1080977169931051089),(594,1121521666642092236),(597,136354476007638),(598,623996741391966010720778641455),(599,819754099772031030),(601,3579078225696647274521),(604,9298028309594804420776),(610,85765799534619),(611,138553498763357),(612,1080962878159519856),(613,1121502421899878560),(614,16980484269),(616,1026944424931295389),(632,136345952133178),(642,1008905284121591904),(643,41875712474323658814066509272637177904),(645,7464553199813961816979552584138841),(651,68613661539609205741576364),(653,15705358563),(654,16242229475),(655,136355885326525),(659,206716307021912),(668,16643792985),(670,1053965471060516911),(672,5030631862445602009796287100551216),(674,4929214864178933987426352881828008),(675,73148498417721920294600872),(676,100949475365900790123339790),(679,10552240204141474078742),(684,11437373169657520209951),(686,1121528813870317752),(694,626472924476808986263375249577),(695,8781690634856765464745),(696,1080992019110232232),(697,1117020816129196200),(698,74962256325246109491724454),(712,2515288693821595256373964144181282),(720,86441406047601588206510097),(722,1080994218401956012),(723,36574286124867380446691360),(741,14508844018487257410519054),(742,1139547611231748280),(743,1135024762163830873),(745,1982698),(746,130307833077937),(753,931039112868091513011654033446),(754,1819518576525467666),(758,810742502202245148),(764,13872496542212319518776),(765,13724936101522781667380),(773,9150688575525389566132),(774,1589872377649922080),(775,1135043461982617780),(781,40379965875886023518389849222873866396),(787,117654254460986),(791,2064626),(792,1917053),(795,1179664),(796,1094498966211584147),(813,14351864145614343323654),(814,4464580488031405129753),(815,14499438098204019736582),(816,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,4340945734233459909459250740641806),(821,34155991687204313848217632),(822,1932159145617358880),(823,3547439),(824,98967590600762),(825,3547409),(826,3318037),(828,3449113),(829,3514649),(830,3547417),(831,1825580289944514897476308764278790),(832,65587804796810836253736992),(833,3416349),(834,3547421),(835,3023135),(839,3514655),(840,8191178615430451437703),(841,14647165183078376472610),(842,108202661326189092844003375),(843,411078048925814595148352666896638757109794),(844,5030631862445602009796287100485679),(845,1661876646850379798),(846,827043686533867342118183862342),(847,15237474523479833960462),(848,7932924198398517723281),(849,1445681871819456526),(850,16624574905800796888285198),(851,3481903),(853,34155991687194967395319822),(854,9335169526511208620205),(855,3055923),(856,3383607),(857,1139543209829310624),(860,3547447),(861,98967590600763),(862,869298094524981417),(863,810742502202261534),(869,3547457),(870,3318099),(871,2028448957264014187361744988487686),(872,1139543212648317098),(873,9298276039463033012434),(874,29231147898225489307122973059942490050185186770973),(876,3187019),(877,10469466140),(880,614091105974102072920221810888),(882,8781713157805590560972),(883,3514703),(886,1121528813870096557),(887,1697892797673570336),(888,1544788004676763680),(890,3514711),(892,1139543212648366288),(893,1116991675178483832),(897,36573843362462369485094944),(898,1053922586415644778),(902,1661885444017373222),(903,1616836251993292814),(904,3481959),(910,133057014005819),(913,927808048926761015),(914,76473524289237686672859340),(915,34156139369260889183739936),(917,16913268832),(919,101716839293074),(921,1697910392007360544),(922,1026919683100868776),(926,11806208973589243494429),(927,8892402621749313249456),(928,1085496716705767594),(929,1139544312227045589),(934,34156139261156903793066016),(935,8228072111824878878862),(944,999886538987937931),(946,8892389116998885998797),(948,702611573541429275),(953,98967590600728),(954,136351656190009),(958,106394622792125094088638496),(963,15705047104),(965,15435874363),(969,3579078226246335963158),(972,1139525618113028267),(976,73450914556265487358607560),(980,1089956879381569597),(983,1896081970556502072),(988,86871083065377),(991,1013431425616298014),(993,8228076619823022727334),(995,16241639454),(998,117658347847703),(1000,128108608602279),(1002,80273610948666),(1004,864790096045736000),(1005,927840490828922958),(1006,74962293218737005958398120),(1007,1085473625350676640),(1009,80273610948698),(1010,117659958239255),(1011,7822338331537795268742),(1013,1950089428668399638),(1015,5132063720829920483788770644697288),(1016,133605831188693),(1018,75264524673636264870224048),(1020,1135006073687965820),(1021,1425454),(1022,1139544862318100653),(1024,71939720343210412343918790),(1025,8264925050529462878257),(1026,29319845722916825340444701),(1027,1080959577744744497),(1032,8485749997727039873047),(1035,1490998),(1037,15704965174),(1039,1008885483583037465),(1053,927820694115704847),(1056,1139547609419407541),(1061,91282754745880577390796838),(1066,1089975026022015142),(1076,76473598089726430331855014),(1085,1139547609419407529),(1088,2398328957001978265617),(1090,819705163584626715),(1097,1884262),(1109,1013416029701955726),(1110,1053941280395296874),(1114,8892402621749917253808),(1116,15705358438),(1118,264946673646399610962649014289),(1121,12081004712),(1123,6789212565475876470904),(1124,2064618),(1128,3579078221848289452046),(1129,1008923428546789520),(1131,13429788191944845393964),(1132,196819561537571),(1133,125359158403281),(1134,8781650092016033931406),(1135,3383655),(1136,3383583),(1137,2629919),(1138,1445673074652561430),(1139,1364647868610920486),(1140,9150621011627119288416),(1141,1117019166458298457),(1142,8486047271590759768153),(1143,136352327213111),(1144,1117024664016519257),(1145,1950155949793017888),(1146,1292568830941724704),(1147,3449209),(1148,3088705),(1149,36574286156377732283760672),(1150,1697919189174255696),(1152,1008859099196284955),(1153,1117015867454554321),(1154,1094503917638443206),(1155,3383599),(1156,8191178615430451511443),(1157,299615645461932312132019552281),(1158,36574286124865180886564896),(1159,12986944725439260139551),(1160,13872496542763753201752),(1161,1139516820946133137),(1162,824252750724522122),(1163,123159664599129),(1164,36573843430029008950460454),(1165,100617260703894),(1166,614090803816416130059611087046),(1168,1026940026280878283),(1169,1049460773398061206),(1170,3023183),(1171,11142297321521979711530),(1172,76473524293741835720483018),(1173,3023151),(1174,8781618567368733237383),(1175,11806425149669892284448),(1176,79171347234849),(1177,74960485190089013101658262),(1178,1292558934397468686),(1179,76473413397076021429518480),(1180,107),(1181,626472924476817994559859818664),(1182,76473745663680117640462504),(1183,1008911880251637793),(1184,968374535870169230),(1185,8539496118570289373311757392994342),(1186,999917328803635350),(1187,36574175493949131160223792),(1188,72846267160992591470190726),(1189,1062978716488294539),(1192,10551974489564368805902),(1194,139104596893867),(1197,1139547611231568050),(1198,19647258394216945615552526),(1199,7084400972808057208860),(1200,8191286710067912761498),(1202,3514721),(1203,2892097),(1204,3481935),(1206,76473450479738445694050464),(1207,3449143),(1208,1292586425543950368),(1209,252),(1210,716158662817660986),(1211,9335079445721628926112),(1212,1139536065151606984),(1213,1139531664957218976),(1214,1026919682631098536),(1215,139103590416540),(1216,36574286156372784414244886),(1217,36574286084320138514333728),(1218,19647258430258388293386262),(1219,279794095952418218034696757270),(1220,1544765462205054998),(1221,1292563883072208918),(1222,16980418780),(1223,3449175),(1224,106115489013809),(1225,26599578080260235488083990),(1226,3383639),(1227,3088727),(1228,26296534923593984359268377),(1229,8486326530506415587462),(1230,1292563332980850710),(1232,1139516820342284448),(1233,29319845718421472788291606),(1234,7626800096939443895885715120914528),(1235,69823878667341090608521391),(1236,2089306092920087586909012038434833),(1237,14315123807345938333762),(1238,16980418748),(1239,1139547611231617208),(1240,15973753047),(1241,16309330098),(1242,29319845722916825407553568),(1243,16309330130),(1244,932341340804694166),(1245,1085473625686343855),(1246,1139547611231699122),(1247,1094504467595583658),(1248,19647258394225192422604814),(1249,15101190319),(1250,3383631),(1251,85765866643483),(1252,1508763056686546982),(1253,1139547611231748312),(1255,1818831),(1256,2941271),(1257,13208413754460270542886),(1258,19647110820264355939139598),(1259,26599578080260235488075790),(1260,234),(1261,1657439569421598768),(1262,14508844000472858901004302),(1263,968389382498336903),(1265,16711983288),(1267,3481969),(1268,1071985917487980717),(1270,11806208971939372072977),(1271,1035927975893524519),(1272,869294795654430866),(1273,2028404384168011861222355525255174),(1274,1693488165703065656),(1275,13872496542762679066649),(1276,19647258394225192691040270),(1277,1085492868750647503),(1278,13872496542762075086873),(1279,13208332681418425950255),(1280,9335137998015013699756),(1281,1071985919098216587),(1282,1661854653933207566),(1283,299601136617913825975664427040),(1284,13872496541113814548536),(1285,72846562092705195218010280),(1286,96723400612527874823880736),(1287,1139544862318485724),(1288,7084261359569871495198),(1290,139104060407989),(1291,1071960626908471438),(1292,1071952929991499918),(1293,1139544860908855477),(1294,139100838338669),(1296,139102986403949),(1297,8006792252681929171110),(1298,1085497268072218825),(1299,1024024),(1300,1612416766616289350),(1301,1013416029702013078),(1302,65591900464948588764602508),(1303,76473745596111829109014685),(1304,1657454966879428688),(1305,7416487435123968778406),(1306,255042247670909137507758366745),(1307,869298093920878737),(1308,3023191),(1309,2064408),(1311,3449191),(1312,1026942225639629000),(1313,68916963067816319242608790),(1315,614091106047893552814687387848),(1316,1026944424662982860),(1317,1013397337668722827),(1318,1117005963795832910),(1319,136352328261805),(1320,1026942225236975816),(1321,13872496542762007986201),(1322,75264635363109006095352008),(1323,1121515066820534441),(1324,569519520206555583657253429382),(1325,151046518514938761147261861910),(1326,106115020226720),(1327,8855306449626147848336),(1328,9335151511563212128460),(1329,16912924726),(1330,1116994424628740273),(1331,9150454358654328406176),(1332,8191075032088930558091),(1333,11806425149670160719904),(1335,72241730450702581410390176),(1337,106115221528736),(1338,1013431976714641568),(1339,139104060383445),(1341,72543851211628798608523421),(1343,12987016787981636993041),(1344,1121530462063894697),(1345,136905573990569),(1346,16107044923),(1347,26599578134303431016529942),(1348,9187577550176570228920),(1349,10551929440923711389721),(1350,828762948898119827),(1351,8302034753246612430993),(1352,16926990841650492131713038),(1353,1089995916742942889),(1354,1693488165703065688),(1355,29319698144468883111936022),(1356,10551947470165694996502),(1357,10551803340134145040406),(1358,1099011914909532372),(1360,62871522110316105037914252),(1362,29319698112943136233275424),(1363,16926990841650492131721238),(1364,29319698112917294823981078),(1365,13577312604388730871887),(1366,26599578080272879938953242),(1369,1139516820946149533),(1370,569517707998579937309006938246),(1371,15772401871),(1372,9187577559523492823249),(1373,130307900334302),(1374,999917878962176135),(1375,34156139369260889183813712),(1377,255032272593907155633241767950),(1378,1950088878576943126),(1379,69521425955105635693084872),(1380,109413756493959),(1381,111225344855148633803726895),(1382,8486331036855090659496),(1383,16175161566),(1384,10551929453568162258970),(1385,13208413754460270772294),(1387,10588976081698453446681),(1388,869295345343209638),(1389,9187550532427432263849),(1390,8781690634856899731625),(1391,15772475614),(1393,71939646596776410226475208),(1394,1121530463808970968),(1395,1139547611231781084),(1396,10588867998056041406493),(1397,9187577558973266985127),(1398,1121529911972389045),(1399,614085967522769794793001779398),(1400,36574286156395326617550880),(1401,3579082724901046706193),(1403,871610736541923756916582121486),(1405,1585388571379564624),(1406,9335151509363786260680),(1407,279805884750272098667825020966),(1408,1121528814205984976),(1409,1076448282543308939),(1410,36574286084320138514137113),(1411,10551893412126692425745),(1412,101167352135815),(1413,15973605535),(1414,1121530462130938039),(1415,1445722007819452472),(1416,299615645461891771489036132384),(1417,4888650045273050160963861810184224),(1419,40546382714877364928629657437309501462),(1420,1950076232918024206),(1421,10470252679),(1422,34155069322960886986653713),(1423,1094475876803010707),(1424,828762948696940713),(1425,26599578134303431016529945),(1426,103916131229862),(1427,569500175954073236552527765536),(1428,1292568831210225696),(1429,12618009843415447429145),(1430,1004420375318806606),(1431,36573216146123571549315086),(1432,76473450493254742402777292),(1433,7626978369070845925781767211909152),(1434,849303339624973870246088081440),(1435,8191075032088662122631),(1436,10551929440373620023313),(1437,72542670448848202592682128),(1438,15772426447),(1439,1139543212648267957),(1441,8781713157805590683853),(1442,1139536064882999453),(1444,11806353092076122865689),(1445,1085494518957662409),(1446,9187573052624927908041),(1447,8966203116541158547657),(1448,1085498367919333575),(1449,1085498367919333552),(1450,1855580357618237472),(1451,8966180598543021744334),(1452,1094504467595583690),(1453,1139544311555875029),(1454,1139544311555596466),(1456,6775144348107096136484854834585618),(1457,869298093920854161),(1458,4464548965583463874585),(1459,1071983720075436198),(1460,76473450479736795956920521),(1461,29319845686869884500394006),(1462,1139543212648243401),(1463,5132051340522759500807407088009404),(1465,72846193360510996046315680),(1466,12618036865563303231567),(1467,12618036865563303206934),(1468,1441253589946695712),(1469,1121502422705299632),(1471,1089971726278901906),(1473,139104060121269),(1474,1121521666105204940),(1475,1067478470241165512),(1476,601709892008019875145216278732),(1478,9335124487215729164461),(1479,9335119983616638746824),(1480,626472924366146514227314466984),(1481,1121529912375042229),(1482,1139540462862180509),(1483,1139539913106366621),(1484,9335174030111171870889),(1485,76473450479742294387597524),(1487,139104597278893),(1488,139104597016685),(1489,10551785325185745502233),(1490,7261706826296608980219839304622159),(1491,76473745663680668939780273),(1492,1071984816164249742),(1493,9335174029561080512725),(1495,8892389112049942503569),(1497,34156139337732942207516704),(1498,71939277558301698439864459),(1499,8670987650219026014347),(1500,67706967170390784734363792),(1501,1008927826257715356),(1502,112736502093620529255030818),(1503,10551929453568162258958),(1504,911199133549191299056666550380),(1506,1121502422705299616),(1507,594283158540468290710104785064),(1508,8966117537701804040339),(1509,8966117537701803770003),(1510,9335137998015148269772),(1511,138546786852891),(1512,1049465169229701263),(1513,1661881594719895584),(1514,34156139369260888915304480),(1515,12987052816778589241376),(1516,15973671119),(1517,34155991763780352463994912),(1518,34155991763778151360233489),(1519,1139547609755197624),(1520,1117012018962530509),(1521,9335137990867584409801),(1522,1139547609419415733),(1523,76473745596118427655340192),(1524,1139544861915709645),(1525,1139544311153000629),(1526,1139544312226742453),(1527,1950089428668301334),(1528,626472923923402159353151217824),(1531,8191327264457945694343),(1532,8781713157803979694219),(1533,819721659145199670),(1534,1117010367546597430),(1535,10551893420373096783894),(1536,1860030631871299598),(1537,123615100291544634567647238),(1538,133605831155925),(1539,1026944424327389329),(1540,9150620988537844391975),(1541,67103352950413653208907911),(1542,8892402596458196713614),(1543,1139544860908757171),(1544,8781695141208057569449),(1546,8670987650768647307402),(1547,8892402629995650326701),(1548,10551947455322220896270),(1549,1139543212648366256),(1551,1657454962584191024),(1552,4827785482278861670450123736801302),(1554,5132046387855465218671620260184208),(1555,98416425255046),(1556,1094498968359321746),(1557,16616688737389691836617105506075492358),(1558,8781438389294415822982),(1559,968361341193633882),(1560,71939609680754869359984774),(1561,53332354277409),(1563,67707557569739948162424879),(1564,8191322730618527391891),(1567,9335151502765642449052),(1568,1080943079298834479),(1569,15369437304),(1570,1445686270402904102),(1571,9187577545776375972001),(1572,69823805015486530030190735),(1573,8781690634855624401031),(1575,6789226074074862731402),(1576,8929296117045101379750),(1577,8486511180284925698087),(1579,1116958684392710171),(1580,9335174031210683580598),(1581,1071985919098724522),(1582,510079054068622689583883354138),(1583,927828394320977935),(1584,16913006656),(1585,12322888959833724805134),(1586,13577312602188029493265),(1587,16107151472),(1588,16913399920),(1589,34155733468823776722681870),(1591,968374537145409671),(1592,1089998115766198441),(1593,160949132097932079029763121166),(1594,1121530463204548777),(1595,1085496717980590253),(1596,16912728094),(1597,12322934001327489499150),(1598,7600923336362504347663),(1599,1071983720276967622),(1600,9298276039463032750258),(1601,71939498793112749145948328),(1602,1085464278964977830),(1603,8966189605742276296870),(1604,8486466149785069477952),(1605,8966189605742343676070),(1606,1071958427885191337),(1607,1860043827621675046),(1608,121510397894802),(1610,31889528446999),(1611,1139539913509036205),(1612,16175194339),(1613,16175055023),(1614,13023838208638473871374),(1615,136345952141401),(1617,72846562326920966499369136),(1618,36574175471427282584936465),(1619,1008892084679827514),(1621,1139543209829400749),(1622,100059450695703),(1624,9150454358654328373421),(1625,279803768724178316658479456278),(1627,1139547611231781052),(1629,36574175493945280184918033),(1630,5132034006338898674630570647298204),(1631,1004399485672153223),(1632,963823652813062173),(1633,9335115476167445512380),(1636,1067475718978773158),(1637,12987016787981905813536),(1638,13577348635934797389872),(1639,1026919682631073959),(1640,1121528814205984944),(1641,15704768542),(1642,1294366),(1643,74962293209714411527602344),(1644,86867928686625),(1645,72846193360510996046348500),(1646,11437373169657520111647),(1647,1139544862318485692),(1648,1139544860908757149),(1650,1094503917571219657),(1651,71939609680742224103784590),(1652,71939609680746622150295702),(1653,100067639189643),(1655,1121502422369714342),(1657,136345415245882),(1659,136354474958935),(1661,869295345141883040),(1664,136354475982937),(1665,70428415494743934782554318),(1666,1914087023150120998),(1667,1139516820946280621),(1668,1089972277175812262),(1669,15772401839),(1670,626464157735231702525732356240),(1671,15503966383),(1673,564568668182832008201582010528),(1674,68917073752784360993030304),(1675,12987016787981637378080),(1676,1139516820879220912),(1677,9298086833846011830353),(1679,8781717660852106420390),(1681,124806650757288),(1682,75264635309063060177035447),(1683,114912791191690),(1684,8781708650907428307148),(1685,71032620078056829302931594),(1686,130857656164558),(1688,132507124932784),(1689,614091105974070521880817033383),(1690,101167351849095),(1691,75264635363083714307678358),(1692,1094475325906346131),(1693,7084252339176946802713),(1694,9298276032309361516649),(1696,1099011914909589718),(1697,8781713157805590298796),(1698,869298093987979409),(1699,1121523863249158325),(1700,8265069165717538734161),(1703,36574175471427282383609873),(1704,36573843403009611417452576),(1706,4543804501660713827417859042705548),(1709,111225640025575109828149265),(1711,8412526040113757872262),(1712,13872496542763753201720),(1713,828762948696760467),(1714,1058470170803429546),(1715,8855148803289835233310),(1716,1040432681274720431),(1717,4929207435329514336233676187443334),(1718,13208413754460270772262),(1719,9187500971938058436776),(1720,1121521114201645228),(1722,15705161806),(1723,1008859097451470879),(1724,10552240204141474078734),(1725,11806208974138932191257),(1726,11437247068317056942099),(1727,9187311814154826997899),(1728,8265069139324829949967),(1729,15033172027),(1731,16711983320),(1732,869298093786661009),(1733,1753174),(1736,1013416029702013070),(1737,15975317252734481530905),(1738,8191142586633432547473),(1739,963870386419318807),(1741,8781708621766947094667),(1742,8781582524825738797191),(1744,117570471193471488694116358),(1746,8892402629996791070865),(1747,72846488521921475850404015),(1750,13577312602188029632529),(1751,1121529912375124149),(1752,1085473625216540847),(1754,794833976715789493584905240608),(1755,8966189605742276321446),(1756,1013430876397371481),(1757,15237276345301798739990),(1758,15200409883701489688601),(1760,1139547611231649980),(1761,1974494),(1763,299615645461932311582263738393),(1764,122114716163302961300955174),(1765,76473745672688417816322255),(1766,9335174031210683621558),(1767,1099011914909270196),(1768,1139544311153205436),(1769,1085497268340654256),(1770,1139543212648169648),(1771,76472970819354883301900448),(1773,1071985917487882413),(1774,76473745663674069051441309),(1775,1139544311555612853),(1776,9335147005214604058805),(1777,8892402629994106716329),(1778,86441553765684210439553055),(1779,8892380107599735521449),(1780,8929052894624254124201),(1782,16912613392),(1783,6604722588596890099850),(1784,86441406191725022686732313),(1785,8781474434036165386382),(1786,626472924476817989062301679784),(1787,9335169524304802873450),(1788,9187564045974891733137),(1789,1089970077414260843),(1790,71335294353921087464898728),(1791,23878683284360327426474001),(1792,9150404794861318774800),(1793,792356585258722879859044245536),(1794,828762946549137542),(1795,8412544060560386654376),(1796,139103590678684),(1797,279807093454708262015361998880),(1798,1080949679992332315),(1799,279803768724178326555694850080),(1801,106394807241541537069924384),(1802,2064443),(1804,8892402629997260775591),(1805,6491118844266153468700924303376398),(1806,963870381855465495),(1808,16643981371),(1809,4665489063924366846437587418677398),(1810,9335174031210683146397),(1811,1040455773703315625),(1812,122601586933790),(1814,113643491624268673533354039),(1815,13208332681419566997542),(1818,1139514620849135674),(1819,7600761173241754034209),(1820,8707921672963121193134),(1821,76472712510878161353212076),(1823,1121529913448792245),(1824,9187573050975391776947),(1825,7084252339176946802719),(1826,7084252339178893434944),(1828,1026919682966642856),(1829,1049464069583937707),(1831,10551803340134145040398),(1832,86445796872658863868559407),(1834,73450656274817509529845928),(1836,113648177709826064551198776),(1837,1139535513248047272),(1838,9335137993614752719025),(1840,16644915320),(1843,73450656261288018413158559),(1844,138555109081147),(1847,927828388549615631),(1855,9335147007963584495797),(1858,76473745668175471400419512),(1860,1080969471202172961),(1861,105559626096671),(1862,24),(1863,242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395568,get4 s2395568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec3698c050a21 0x2b4c2e484330a2a 0x265446f89e708ca 0xdac30c87310e6e) (w 0x33cc41a88290aae 0x156e415882f107a 0x1b4e2888a2d1541 0x34f436984930285)) (q (w 0x18d445488890f1e 0x8cc2ad85071cd2 0xbc416b801d0972 0x12b4020809f0696) (w 0x3a3c4648adf156e 0x1cc411e8c008287 0x1b4c30c891907f6 0x3104119855706d6))) (q (q (w 0x19c467988351052 0x8f6415882f107a 0x190439884470169 0x1b4c30c83fb180e) (w 0x230443a82330926 0x1fe43b6878f1a7a 0x22dc45487f71112 0x29742f0863510c2)) (q (w 0x39a41a582f105ae 0x740a1825b047a 0xd2c17882d714ba 0x2adc2568041013e) (w 0x31a474788c915be 0x9dc064407b80f6 0x21e4451882f0a0a 0xdac34d8c64813f)))) (q (q (q (w 0x224443284930aae 0x190443b8899112a 0x35c34c86371d1a 0xd2c12a81fd05a6) (w 0x2adc02082f10426 0x1502064c9d915be 0x50e12a867104ee 0x294c203869f0e61)) (q (w 0x2254448883b10ca 0x3a3432088771132 0xa1416485f70c6e 0x133c54e423d8472) (w 0x14bc72a44478ca6 0x8f413b8d23088e 0xd2416b809f0286 0x1041d8801d068e))) (q (q (w 0x3a3c4ec8adf156e 0x2a7204fc0c900f6 0x162a0a1c52f06c6 0x17c4324851f14de) (w 0x50c4be873508ae 0x27c1928e5b0a0a 0x196400e89d90192 0x10403d83b11d1e)) (q (w 0x32640a18e54813f 0xec404f86b30fbe 0x3a3c020807b0cb2 0x1ee088815a8083) (w 0x15d204fce211079 0x20ba064c1eb0b72 0x1fea0adc82b091e 0x16d42c3423d84be))))) (q (q (q (q (w 0x16bc52e8a0a86c7 0x111e3ef87fb04e6 0x115e41e8d51105d 0x228a238c4710f11) (w 0x12b60cf81a31006 0x58404e81030c31 0x105c339810511ee 0x101c63287290e42)) (q (w 0x4160b8879e8207 0x27430a81070c25 0x1ca4390867311ee 0x155c04ec40718ca) (w 0x162412483f4820f 0x72c6f442498b6a 0x5e458c87288973 0xb4c3a980d718ca))) (q (q (w 0x39bc2ab81fd04fa 0x1ddc33888290f66 0x4c2283c255106a 0x97a0b3c1671606) (w 0x3242dc82f10ade 0x15061788c708a3f 0x156e178826b04bd 0x12e218fc2ed063d)) (q (w 0x155c5ea44b985e2 0x184e5908acc8b17 0x66c16981fd0c35 0x360c417467381ea) (w 0x381234dc01d0d33 0x174169804d01ee 0x134c2be857b03fa 0x194c3288285025a)))) (q (q (q (w 0x1eda026c3450592 0x1f043b88749020e 0x20a202ec7c50f92 0x15ee41e8839020e) (w 0x226444a810710c9 0x224c083c57b0c82 0x17dc62f8e8d0c6e 0x6a40d58099009a)) (q (w 0x184c14c86730d36 0x25cc32c834504aa 0x1044ec8ab702de 0x272026ce8f0ff6) (w 0x23a416480670bee 0x219c3c085050ebe 0x67c25688a3114e 0x222a04cc16f0346))) (q (q (w 0x185439d84171bca 0x141447482c90bee 0x228c45388670f7a 0x1cd42f8409d905e) (w 0xb243288d230a5a 0x317c6b3805c895b 0x31042bd875280bb 0x96c083457b8eee)) (q (w 0x3a343208637112a 0x41e62f88930af6 0x2740d584ad0bee 0xb5c17682f10132) (w 0x744ec8ab7009a 0x5bc4b98e8f0ff6 0x740d18698809b 0x20a42ab81028133)))))) (q (q (q (q (q (w 0x1ddc3d98c410ea6 0x317c41e8839106a 0x219412d8d5a8207 0x190431b8899112a) (w 0x15ee6bc868d13ce 0x1e2c0818c5f19aa 0x6ac081cab70206 0xc9c4ec80990d32)) (q (w 0x1fec00e816f009a 0x7c4010404d92e6 0x20f428388388043 0x40c13e86ba8133) (w 0x29cc04c8347064e 0x276455b829d0696 0x1044b9804d0762 0x6143a440998ff6))) (q (q (w 0x40e1ee84310f22 0x5443b981710bd9 0xc9c04c810304fa 0xa741a3834b14e6) (w 0x1044b9804d0762 0x207a04cce8f0ff6 0x141404e878104ee 0x8ec083409d8f7a)) (q (w 0x301c22241078ff6 0x54626b86550a1e 0x1dcc2f681710d7d 0x544083810304ee) (w 0x17dc2978603013a 0xec400e8349095a 0x8416b89d9156e 0x3a3c026809905e2)))) (q (q (q (w 0x864b987fb0082 0xbc401083251185 0x25cc02683b10132 0x20e40db88348043) (w 0x342c4ec4041907a 0x20e2010c021009b 0x1ec09f40998c76 0x2760ad883c80f7)) (q (w 0x3622010cdc30041 0x2b7c4ec4107864a 0x60453f40218042 0x5461b38ad2827f) (w 0x1d4c27889310081 0x6de03c8d9a8083 0x1ed20f8c2e91621 0x1d5211dce8b19b2))) (q (q (w 0x6543bb429d8326 0x66448443dd904a 0x141e1748e8c8863 0x224c29c857d9622) (w 0x14e63fd8021029e 0x1d12339cbd30b91 0x65c0ca823b14d2 0xa7614e87788d3f)) (q (w 0x1a7c11d816f14d2 0x1a7e010853902de 0x1f8a35dc021029d 0x1fea369c7d50c82) (w 0x2f24369457d8afa 0x122c2478d8b1d1e 0x1aec34f88930afa 0x335448486d28afb))))) (q (q (q (q (w 0x1aec2be816f0306 0x390c3da457d8d3e 0x3354095876e8d3f 0x335452c86d28d77) (w 0x63c0c181950d76 0x15f40a7853902de 0x113229cc3ab0042 0xcdc19d82a9177a)) (q (w 0xb4c2f082d70c2a 0x2b4c0eb852116fe 0x23dc2ab88d913a6 0x1c7c39086cb11be) (w 0x10fc2f945218e52 0x7140e383028afb 0x13429c41c79c0a 0x14e67228846809b))) (q (q (w 0x1aee0c781830f21 0x3ac4dc469f8d3e 0x6de2da81b681d7 0x2ed2026c04d013d) (w 0x1fbc1b2404b8096 0xd841e48a468dbf 0xf2640083ef06b2 0x16bc13781e10499)) (q (w 0x3f62cb80fc8dd7 0x3a323a5cacf10a1 0x1d5e189814f16ca 0x1d6e368822b1401) (w 0x210a3c5c2af181d 0x31c2fa47a39912 0xf941dc40c5818a 0x2764567804c87cb)))) (q (q (q (w 0x65c0ca87448fab 0x1b7c49186f88fc7 0x288466647ef8b52 0xd642cc8afc8fef) (w 0xf262d683c88ff3 0x20062dd80931859 0x17d22bec6030af9 0x175a401c2990882)) (q (w 0x2472428c52b0a5a 0x994335485b98fe 0x21861eb8d9690bf 0x2cda431c18b0e89) (w 0x45c32d488981e6 0x124c3bd41138226 0x61c0c88746822f 0x3b60768bca914b))) (q (q (w 0x36da431c8630edd 0x7fc1a548b783ae 0x20a46d688389183 0x68c28648c58ea6) (w 0x23fe524897691b3 0x2b1a457c8af06c9 0x2294431490988aa 0x1ddc0c3879490c7)) (q (w 0x2476477880a914b 0x202a48fcd1f0bb5 0x1ed463e884f1586 0x8c00f84869263) (w 0x25042438383129b 0x207c3de494f81ea 0x1d623dcc7b90f02 0x207e4338843032e))))))) (q (q (q (q (q (q (w 0x254e3bf81870f39 0x1e5c3bc81710f69 0x25660bd876e92af 0x30824b1cc33108d) (w 0x374472496b85c2 0x14a4694499f9af6 0x19c64e84f49373 0x6443af49cd880a)) (q (w 0x6f23f1c7e30f02 0x2c1a03ec07d0532 0xd3a4b8c40512e2 0x1cfa4f0c28104f6) (w 0xf4c370473f879a 0x376c39f49e5879a 0x30455a49eb878e 0x5046054a0b800a))) (q (q (w 0x109c2884a138706 0x2886220829a943f 0x301a516c76114bd 0x76c42584271212) (w 0x196428885b50ff6 0x137c448888f0346 0x1cbe060872e9213 0x3d44a78a13090d)) (q (w 0x361c52a494f89ce 0x5f406e8cb29427 0x17c417b8a20947b 0x288658686290bde) (w 0x291617c8a570995 0xa6a4acc17512b1 0x8742c44a558042 0x25040a0816a94af)))) (q (q (q (w 0x100c44a414181ea 0x37943de4a6990ca 0x2d943bf4a6d9116 0x5d43de4a6f862e) (w 0x1a7e34f88490f3e 0x120c61480c10be9 0x21246bb87bc94e3 0x57253cc23b14e7)) (q (w 0x11e42a54a7d9316 0x195c294852b136e 0x29ce2738a728a57 0x2d4a537ca6f0f39) (w 0x113253fc5930b52 0x2d6c26e472d8e5a 0x2a7e5ab851907a6 0x101c28881a10c6d))) (q (q (w 0x964174866b07f6 0x22543fd877f0aae 0x2b7c5678d0b1122 0x2572550c4df10ca) (w 0x1fec12a80d700e6 0x2e6c64d8a7f1246 0x4047464aa389be 0x23dc2a7813d0c32)) (q (w 0x1b0c36288e10d06 0x271c18b83370d82 0x2a8c44a85570a0e 0x2a843dd8adf1122) (w 0x133c26b879d062e 0x211c445897909be 0x190444788651132 0x4064ec8e15097e))))) (q (q (q (q (w 0x2eea361c5a90dbd 0x29bc4234aa186b2 0x29be25f86411132 0xa6c2f84aa38202) (w 0x2d140e985290a5e 0x2534026494f929e 0x3d40a089450fde 0x2dba0a0c35d09b2)) (q (w 0x164c2d48b690eae 0x242c3bf47579132 0xb7c3ab88950806 0x190416588171132) (w 0x253c0a08893029e 0x276425f80ed15be 0x385455184db0202 0x1d5e320888e8283))) (q (q (w 0x1fbe3db84030f89 0x25744a2c0650c6d 0xc4c19480d713c2 0x2d445b78255090e) (w 0x164c2d48b6914fe 0xb8c330494f90ca 0x2dac1848da1066e 0xd9c1b7848701ae)) (q (w 0x16d4372851515a6 0x9742e187fb0b1e 0x237c4f3825904c6 0x1bf43808bdb0d96) (w 0x100c66585570e0e 0x22443dd894f112a 0x1f844328899108e 0x2d14320885d111a)))) (q (q (q (w 0x385426d84bf0eae 0x404551814115be 0x3dc1bc414193b2 0x1b8465e87dc86f3) (w 0x195c2c980fd04ea 0x2194555889481fb 0x1df438089e70c82 0xddc2c789050aaa)) (q (w 0xd9425f8b57169e 0x136c32b89b909b2 0x2764080814114de 0x181469146619c2a) (w 0x1bf464f84f28eaf 0x26d24a7c15d11c2 0x253c184895d993e 0xc4c4ae494f84aa))) (q (q (w 0x253c06b848516de 0x164c53f8b5104aa 0x253e27387bb0cae 0xefc601871b11ad) (w 0xdbc1a88c7b02be 0x1b9428a85350a6e 0x279c12e8aab0b1e 0x2f6c20b89c511be)) (q (w 0x155c38386fd0e02 0x1eec4a788951996 0x219444c88471122 0x1984320885d0fc2) (w 0x136c26c89b906ca 0x50432b84e714de 0x385432184bf0202 0x1d72080c9d90aee)))))) (q (q (q (q (q (w 0x14443ce8c070316 0x211c44584cf09ae 0x4040b78641111e 0x63c3ce41419c2a) (w 0x1f8c14e418b908e 0xca41958d230502 0xd945b48a7f16de 0x164c2d486e51372)) (q (w 0xefe26c84db09da 0x4040a0864112c5 0x137c53981008283 0x504273823b0282) (w 0x15e45c141018202 0x3d462c82fb0cb2 0xc5c5948a9a8283 0x1904423879d0f76))) (q (q (w 0x2f9c06b816f0282 0x361c4bc839b1246 0xb5c2fe8a830c4a 0x27a41964661935e) (w 0x284c52882b10b52 0x17f43308aa1187e 0x11544d78adf1b0e 0x1f8c14e88488cc3)) (q (w 0x1c6e68587fa853b 0x219442388951c1e 0x29e416b8d830c82 0x2d142b389230282) (w 0x2b7c681866109ae 0x361c4d784bf13b2 0x4042fe86251506 0x1cbc4ad46619c2a)))) (q (q (q (w 0x2944711472f88f6 0x2e0c6fe89e9078e 0x2a7c5098593196e 0x2a0c6c389af1542) (w 0x253e26f86570bfa 0x2aac189858f16dd 0x1c0436589e7066e 0x211c44a8ccb0e0e)) (q (w 0xb5c6c1864110ca 0x17f43128555135e 0x159c1ca848514f2 0x27644a784db168a) (w 0x195c26f84e70e5e 0x26bc6c386250cc2 0x385425f81010bfa 0x17c42208a548203))) (q (q (w 0x25e40e98529136e 0x25760cd8a668cc3 0x134c330852f06c9 0x76c4734661899e) (w 0x204c44889090aae 0x19040808899112a 0x299c32585f10a2a 0x14444f88c0714be)) (q (w 0x2b7c68581a30ff6 0x19841ae84cf01da 0x385408089d9159e 0x121c0128c309213) (w 0x16c428c837716ce 0x1d740b9857a804b 0x15ee43280730f3a 0x22424dbc1ab143d))))) (q (q (q (q (w 0x26dc32087bb0af6 0x1fec3308909004a 0x4044ec8acf1a16 0x24ac425457b9c2a) (w 0x28461743118622 0x28632c819f02ce 0x2843dd8ae91ca1 0x224420181db0622)) (q (w 0x222c3ce88951026 0xf341ea864110ca 0x2b1c220845509ba 0x2b3c2bd8aa1153e) (w 0x276468587fb097e 0xd92050ce150202 0x16a44dc8b6f16d2 0x14bc25641678b26))) (q (q (w 0x702188c1d3039a 0x3b40cd895d145a 0x1c3c56940ed864e 0x1eec44880730806) (w 0x219444c888b112a 0xd9c28a80ed0c82 0x1fec2408abd14e2 0xd9401284d702ce)) (q (w 0x136c26c83270622 0x38540808d0b0142 0x15e45ae40ed93b2 0x257432c89f11706) (w 0x706193819b1566 0x204c188ca3d0efd 0x219444588950f76 0x3b422081c10c82)))) (q (q (q (w 0x136c26c832702ce 0x1fec25f80a109ae 0x385408089d91a16 0xa6a050c1010042) (w 0x11542be83211416 0x1b84076c4dd1986 0x276454f859313ca 0x2a8470a8e090202)) (q (w 0x1dfa0e0c0a109be 0x100c4e38b6b01ba 0x22543dd881302ee 0x1904432888b0f3a) (w 0x70426f84bf09ce 0x28dc3dc41c18142 0x19863be857b82de 0x194413f82790ead))) (q (q (w 0x1c3e2c98a7f0dca 0x1bf43abcdbb0fd5 0x374170877d8e0e 0x22643bf857b0cc2) (w 0x198619387bb1116 0x204c33083110ff5 0x219444588950f76 0x26e45a2870f0c82)) (q (w 0x70426d832713b2 0x195c0808e15097e 0x70605084e709be 0x1cd46648cc3123d) (w 0x146c2ad81eb1cb6 0x1cfc26e87f10afa 0x382432b82731a32 0x1fea188c4df1542)))))))) (q (q (q (q (q (q (q (w 0x137c70a83110a7a 0x190400e888a8623 0xbc410187c30ff6 0x330c1418e5b1836) (w 0x1b8426e86e511a6 0xc4454f89e50b26 0x2a8470a8e090cae 0xbac4f9428389be)) (q (w 0x242c035822505ca 0x35e42e180d901b6 0x2f6c20b89e71d1a 0x155c5b587070e02) (w 0x5dc2018ccb138e 0x1e7444a87bb1122 0x1f8443288991116 0x2a7c320885d111a))) (q (q (w 0x385425f828313b2 0x28427384df0202 0x1c3c5a242838382 0xb9619384db1372) (w 0x195c0808e1513b2 0x147a188c2830142 0xbac0e1451f8a32 0x155c4858d4f17b6)) (q (w 0x197c33186d706e2 0xf7c090811d01b6 0x1d740328b0702c2 0x1bf45b18417138a) (w 0x5f41c487fb0e0e 0x2d1400e840309de 0x22543dd8c9f0efe 0x223c43288991116)))) (q (q (q (w 0x190442e888d0fc2 0x70414183270622 0x118c05084df09ce 0x28670a8101097e) (w 0x1154240872f0909 0xf4c2b1853f06ca 0x396c1648cb70a36 0x2a0c51082f71a46)) (q (w 0x17f44d78d870c4a 0x28670a81010142 0x210a06dc49f12f1 0x2a8425841019c6e) (w 0x2844bf80db08b2 0x2a7c4f241c19c2a 0x26e45e641c39542 0x136c4ec82838b52))) (q (q (w 0xbae0508e150382 0x2762188c97f01b5 0xba4485889119ca 0x2d1420189630efe) (w 0x2264423888b112a 0x135c320888f10ca 0x28470a82eb0382 0x2f3426d81c28383)) (q (w 0xaac2bc85f085d7 0x196453386051706 0x7ea1b8c3271566 0x2a7c26e8891077a) (w 0x15dc3f0888d0c86 0x1bfc47b870113ce 0x12fc432840309de 0x287455f41fb9116))))) (q (q (q (q (w 0x339444885571222 0x23dc0fd8327168a 0x225420184ef0dfe 0x36c44589d905d6) (w 0x190444788651132 0x122c70a84bf0382 0x3a220e0c0a108b2 0x13cc27781010806)) (q (w 0x1fec30d8e508203 0x22d42b486570b5e 0x13741e983cd1602 0x173420b89b504aa) (w 0x2d2416e881305ae 0x62427987070d96 0x222c25f848b0f3a 0x17f422c8c3f0626))) (q (q (w 0x7043bf84a11c2a 0x26d20fdc8470142 0xcb21c4c259032a 0x27a42008813164a) (w 0x2d242da82d705ba 0x1c1c12c86cb0ff6 0x7ec08089b5112a 0x624189848b108e)) (q (w 0x1904445877f0f3a 0x116461f84dd078e 0x38544ec8a9f0bfa 0x2840e084a1097e) (w 0xdbc089813c8203 0x1b64349869d019e 0x89446b87170e32 0x279c2aa8aab17b6)))) (q (q (q (w 0x1c042e68685138a 0x7d417c87070dfa 0x22541a784031996 0x40421c82c90642) (w 0x1dfc3ce88910312 0x22343f088651116 0xef4189864110ba 0x12fc54f84dd187e)) (q (w 0x17f425084590c86 0x15dc05081c11c2a 0xe24426410193b2 0x16d418983270ff6) (w 0x26e43c189ad115e 0x136c5a28283113a 0x128425189d90202 0x28424584590382))) (q (q (w 0x1e42050c4bf1c2a 0x255c4ac8771030e 0x44e203866a8203 0x20ba0e0c1db1381) (w 0x1dd419a41fb87ba 0xcd612c8bda8507 0x1f143c480dd17fd 0x2594665436f903a)) (q (w 0x120651e87768713 0x16d44d8453d8f66 0x170e0c18cca8a7f 0x299230dc2df1285) (w 0x197e1a4834714be 0x198622a8459158d 0x207440a85c30f61 0x16a44f545c3901e)))))) (q (q (q (q (q (w 0x764333872c8daf 0x29f418d831911ee 0x137c56741d98d16 0x1b14452833a8637) (w 0x20e42ab82590c36 0x9441a81db0636 0x20f416f853f0ff6 0xc6e41284df1012)) (q (w 0x29405188e116a9 0x35fc4a681111746 0x3e40d687b3196e 0x1ddc0a08c4705f6) (w 0x340c5f3844102de 0xb5c49183a30736 0x2d344d78a810c4a 0x20b4412831b0bfa))) (q (q (w 0x36c4bc84df1012 0x276426b87951066 0x3192051c0a112e6 0x20e46208557140a) (w 0x1d4c033883d159e 0x342c3fd80a11052 0x2a041648d6e814b 0x2942fe8c59135e)) (q (w 0x1fec012883503b6 0x27640518d0b136e 0x25cc26f897901b6 0x9605088091066) (w 0x364a051c63d106d 0x1ddc383831305ba 0x122c22c84f3187e 0x20bc3ca818f097e)))) (q (q (q (w 0x3e60c48776814b 0x1b52051c0a31059 0x98c24a84970d96 0x2f6c22b870704ba) (w 0x70c41c85571996 0x1f4c41984bf077a 0x20f441388311052 0x20d44178795031e)) (q (w 0x5060508973153e 0x164c41c85570e4d 0xa6c15686510b1e 0x11742be84591416) (w 0x20d40a084dd08aa 0x2a843ca8a9f031e 0x20bc4148973097e 0x209416f89d9004a))) (q (q (w 0x506050883d1012 0xc4c12a84f11369 0x12fc0b38a7f077e 0x2d1426c84db104a) (w 0x6b64b980a11066 0x9642e4861b0e41 0x6b441c84030aae 0x20a468587fb03b6)) (q (w 0x2b7c41a8825107a 0x27640a088090142 0x6b60508025105e 0x1b244b284f109e5) (w 0x20bc53f82550676 0xafc45b8e58855b 0x98c18e82a10552 0x23dc19d833704ba))))) (q (q (q (q (w 0x1c1c37f86cb0d72 0x60c15688391996 0x6b432b84e70f66 0xb7c0a08135168a) (w 0x25cc32184bf104a 0x20c441487d31066 0x20bc41e880913b2 0x2a20a0c0a1004a)) (q (w 0xc84338834b0412 0x31046a28409033e 0x3e45ed41ad84aa 0x234207cc839035a) (w 0x3e43d981ad9cde 0x70c41c84030aae 0x13743fd83cd07aa 0x20cc25f86611a16))) (q (q (w 0x20bc41e8829105a 0x2a7c41a87951542 0x3b207cc0a112e6 0x164c0e18a4705d6) (w 0x25cc54f8aa11066 0x27640a080f90cae 0x3722076c0a1004a 0xd4407188df0cc6)) (q (w 0x2f6c37e806b00de 0x155c66588d116d6 0x5dc07688390806 0x195c27387b30222) (w 0x1e5454f883501f2 0x1f4c4b985e1097e 0x15dc4138829105a 0x20bc41e880913b2)))) (q (q (q (w 0x1ae0a080a1004a 0x20e429e819b06e1 0x12fc68581670ff6 0x20bc4ec88091052) (w 0x28426c84db004a 0x25cc0a0806b064e 0x60425e897080df 0x12043fd40e395e6)) (q (w 0x20e4071875316c6 0x195c27382e50f66 0x504035832700de 0x20a44168973097e) (w 0x284012882f1012 0x19b46ea406b93b2 0xcdc117806f8d92 0x32dc5c18313065a))) (q (q (w 0x26bc50982d70b26 0x2a843ca80a5031e 0x20942fe882f097e 0xf743938838814b) (w 0x2e0c2aa85670b1e 0x2a0469189af0c4a 0x136c5a28e25170a 0x202441984bf014a)) (q (w 0x373462c85fd105e 0x464067813c814b 0x1c5c38c865b0d26 0x14dc11288d703ba) (w 0x17342aa8bdb17aa 0x237c02881f505f2 0xc4c72d81890d0a 0x1ddc1de87070dfa))))))) (q (q (q (q (q (q (w 0x11645c284ef187e 0x2a843ca8a130916 0x1f4c4198643097e 0x17f44138831105a) (w 0x20e420188350a2a 0x12b2028c82f0872 0xc9c5408ddd05ee 0x37340528051168a)) (q (w 0x15dc03585fd18b2 0x20a4404802513b2 0x964b980a11066 0x1442028c98b17fd) (w 0x44a035c4270342 0x186c36240a584ca 0x19e03386aa819f 0x186a076c0dd00a1))) (q (q (w 0x155c19a40f983b6 0x164c66186e08227 0xf4c2c24119935a 0x4f65ad84dd078e) (w 0x24ea0a0c205174d 0x11b44ad41679a46 0x22941b385208337 0x3d40358487118a)) (q (w 0x1dda112c8390aae 0x1b0419d825d85d2 0x5d4088815f11c2 0x96411287b31cde) (w 0x2b7c41a8acf1072 0x190c18889791792 0x2094416883312e6 0x342c3fd8795107a)))) (q (q (q (w 0x896050802513b2 0x13740e181131071 0x2a7c0c788350cc2 0x1fec112882f1542) (w 0x27644b984bf1a16 0x209441e88291066 0x115a089c0a10f2a 0xf7441c82e90aae)) (q (w 0xde424582eb0eee 0x20bc56f87d5106a 0x12fc08984d7168a 0x20cc4ec802512e6) (w 0x44e050883d104a 0x3f41fd81ad0ff5 0x1ecc41985930dc2 0xd4464740fd8f2a))) (q (q (w 0x155c46886fd17b6 0x3f441c84031996 0x145441a89710ea6 0x4f45508a9f0222) (w 0x27644b984bf0f2a 0x195c41e8829105a 0x20bc27387b30306 0x284412811309be)) (q (w 0x13c42aa8bd481fb 0x2d3c482858f1072 0x20bc414837716ae 0xab20d6c0a109be) (w 0x20f44b984bf04ba 0x20bc27387b30306 0x37ba0e1c0a109be 0x75c16a82510532))))) (q (q (q (q (w 0x1b9407785150a6e 0x2aac3fd858f1296 0x237c4f3825504b2 0x1bf43808bdb0ea6) (w 0x20e4665855701c6 0x2d140d688350386 0x1ecc0c180fd09b6 0x195c26f84e7105e)) (q (w 0x20a441e88250226 0x28425f8833105a 0x3f64ec802512e6 0x1ab469985170f85) (w 0x1f0a089c59304e6 0x14dc16b825503ae 0x100c2ab890b0b92 0x145441a81131072))) (q (q (w 0x195c414813d153e 0x1c044f386fd11be 0x1ddc0be84f109e6 0xcc441e80390ff6) (w 0x20bc27387b31066 0x18f441b802109be 0x9407e8973105a 0x6ea089c4bf0142)) (q (w 0x147c5b180411322 0x1fec08982e5064e 0x195c26f882f0072 0x20b431e88370042) (w 0x3f44b983310142 0x39bc4ea4041804a 0x35c07a82590f66 0x159c49188a51072)))) (q (q (q (w 0x25e44d7862505ae 0x209441985fd0622 0x284c12c868081fb 0x30fc1898acf1072) (w 0x2a8454f818f0cc2 0x12fc3ca80fd105e 0x1fec05088250bfa 0x10401289d91a16)) (q (w 0x2e4c33840fd92e6 0x38945a28b851502 0x44e41985fd09b6 0x252c46d80ef129d) (w 0x10401282751baa 0x164c26f8657027a 0x35c42a241ad92e6 0x39bc46883fb175e))) (q (q (w 0x164c6fc81ad0ff6 0x4f43ca882d1066 0x137c54f882f0cae 0x25cc01280410226) (w 0x4f605084e70f66 0x30fc4f48aed0659 0x284c22c8a4108da 0x4444b88753027a)) (q (w 0x2a8454f87b30d76 0x195c26f84e7105e 0x2764089879501fa 0x20cc4168829104a) (w 0x17f401280a1097e 0x146a07ec9730082 0x9ac06980ef1296 0x1fec3388d370ab6)))))) (q (q (q (q (q (w 0x32dc00e8321064a 0x36c5c2882f07a6 0x3f41798439161a 0x9402085fd1066) (w 0x1fea012c0a112e6 0x2b1438a4041849e 0x3f627186588143 0x44e3f288610f61)) (q (w 0x202209ec297118d 0x14a421241ad964e 0x70e0ed86a48377 0x18ac30082050885) (w 0x4542b382310c4a 0x176a08acd870fea 0x2a0a112c5971bb6 0xa242f9425d8bfe))) (q (q (w 0x98e2ff84550c52 0x6601180190749 0x6ec4bc84a50229 0x134c54e85291932) (w 0x25e208ac5fd099e 0x12846c386250ace 0x1bda08ac5fd022a 0x1404314427597de)) (q (w 0x32145e8824e8513 0x57454c87688553 0xafe0328160855b 0x3232172c1d713b9) (w 0x259c27b42eb8b02 0x95412d823c8623 0xc6e471815e847b 0xcd627280f717ed)))) (q (q (q (w 0x30321a8cdb50675 0x2407d43718b5e 0x7e411f43798006 0x113c05586ce877b) (w 0x5c0fc8c2a877f 0x90c12080b1006e 0x105c337816102be 0x16ac1cb4017854a)) (q (w 0x2c62cf8c16806f 0xda0fcc60715c9 0x1a5a01bcb010462 0x5c19c4397877a) (w 0x57200bc6cb0676 0x2ae06c81090156 0x366365866f1c35 0x294a188c4030621))) (q (q (w 0x238447b86c1141a 0x2cca1dec2e90d16 0x1a2c47088f70d82 0xcec111833887a7) (w 0x238435386c10486 0x1cc0af85cb0d1a 0x1abc149422384b2 0xf141f242938bf6)) (q (w 0x10cc4ca846687bb 0xe601c884887cb 0x22843fd8c371179 0x1ef44f4875f06e2) (w 0x13a41f1841d07d2 0x154444f44098cae 0x109e32b836706d6 0x195c2b48c750bb9))))) (q (q (q (q (w 0x43e08782da88af 0x1584361428f851e 0xd641af841f0eca 0x12066f38b9a883f) (w 0x1256092811112bd 0x18a424bc2b10ca5 0x2e0c31444ad8c12 0x8cc05444db8c12)) (q (w 0x81c37d44ef845e 0x145e05885d70bb6 0xac4541822b12f9 0x1744661451f8c52) (w 0x8141f945218c5a 0x9d423343f38ad2 0x247213ac1db01c2 0x5ec6f8453d8eea))) (q (q (w 0x6840358dd68a7f 0x2c04297842480d7 0x15462cf8b948a8b 0x16ac56d8b9906a5) (w 0x15121a9c5691396 0x384a2a2cae503f2 0x1ffc4f686c912ca 0x1d64433881f04d2)) (q (w 0x1bb42a28cd107f6 0x1f6c2cf80370852 0xd4c2d581f91086 0x157416b8ae50c12) (w 0x16741ba87e68853 0x348c006800b000e 0x10a44fd80371602 0x7e41a9852f0c12)))) (q (q (q (w 0x37ec456403795ca 0x18942cf83f30c12 0x272c37c85d70c56 0x26f46fd41f98b5a) (w 0x348c39a88ad06a7 0x16b4428859f0b26 0x1c121bac1f90ad2 0x1cd44be86d106a6)) (q (w 0x348c006800b000e 0x16b40fc856910a2 0x1b4465b85d286a7 0x176c1148cb70a3a) (w 0x16b41ba83530162 0x2d144bc8c3e86a7 0xbbc7478dc104c6 0xd4c30486290562))) (q (q (w 0x21440fc85670ad2 0x20ba01bc0370b5a 0x141444587990812 0xcdc364896509ea) (w 0xc4c20a841907f6 0x234403187fa83f3 0x1e5c4248755142e 0x7e43da87d9108e)) (q (w 0x106449f83fb0b5a 0x12fc5a283e9083a 0xb5c5c18cc30c9e 0x181c54186291572) (w 0x7e620a8d8713f6 0x98e4b284f50d31 0x24fc0a783370d92 0x107420c83fb0626))))))))) (q (q (q (q (q (q (q (q (w 0x26bc7474353806e 0xd4e1a982d706eb 0x2124417873d0f3d 0x7442cf8cc287e7) (w 0x2de44d74409882a 0x1b2c338837d062e 0x14142f684f50e0e 0x24fc1fd84090fb2)) (q (w 0x32da1bec41d0832 0x27ea204c9cb0ba2 0x26b4214c415145e 0xd4e01b835306fa) (w 0x81460d89cb0ba5 0x27ec30385690c5a 0xd4e01b8353039a 0xdd2156c2ad1059))) (q (q (w 0x153c15643758562 0x13d43838417055b 0x290c089437d87f6 0xdf4015450581ae) (w 0x148422a82ef0a0a 0xdd420484290ca6 0x74c3048cd513f6 0x106449f841506a6)) (q (w 0x7e601b81f9083a 0x14e21a9c52f1b95 0x193a1bac3f3066e 0x7e425f83531572) (w 0x16b45854037806e 0xd4e2c98cc283f3 0x1b9201bc1f9006d 0xb2a0fcc585078a)))) (q (q (q (w 0x138c0354037806e 0xdf60bd899e80d7 0xfce17a81e10f85 0x152a204c4e10595) (w 0xd2a1c8cae30722 0x191c54e44298356 0x137c2708b57099e 0x312467345058a32)) (q (w 0x10a2290c6570aea 0x5ec545442984fa 0x15160b785128a73 0x18a427c8be90949) (w 0x135c0d4897a8a9f 0x157617886bc8ab7 0xafa18fc1a9063d 0x6ac3a3876f01be))) (q (q (w 0x23d40af457d82de 0x15842d585dc8b2f 0xcec2e084f68ba3 0x23dc36086fd0c32) (w 0x351a2e0c68b11c2 0xbdc71f45ed8562 0x24bc03986a28bf7 0x157c651460784b2)) (q (w 0x23ea2afc979099e 0x176c2eb82550aaa 0x18b666084f48c4b 0x10e4180c3011955) (w 0x2a0c46d84568cc3 0x1b0428a8c8e88af 0x208450488188cc7 0x19b624884f68ccf))))) (q (q (q (q (w 0x1a061298a1903e5 0xd5421b8b610d39 0x27144ca80b508ca 0x13dc37e86410c7e) (w 0x146460a40b586d6 0x5d60ba873c86ab 0x209221bc8e5066d 0x20e2342c83d05be)) (q (w 0xd12349c895024a 0x167c3ee42ff85fe 0x76c66e46978392 0x8fe12c823e8d47) (w 0x359201bcbcd006d 0x27e2352c3b70436 0xce2355c5cb0612 0x1aac183830f0636))) (q (q (w 0xc3c0af431b80e6 0x2a401d805a8d5f 0xc244c2403b814e 0x37416e8a7d061a) (w 0xc6e12c831a8d77 0x1be2216ca7b0859 0x345a35ecdd5040e 0x67453a46c389e2)) (q (w 0x1b3e16e8c72833b 0x281a36ac49303e1 0x29fc1a946d985be 0x155c33547059baa) (w 0x1c5e60d88948e1f 0xd42022c04507b9 0x169a1eec40304b2 0xf7471447198bee)))) (q (q (q (w 0x1c8603189dc87bb 0x1c5e2aa85570e2d 0x178e38a873b0bc5 0x22d2396c94b1191) (w 0xdac4c9472f91b6 0x227c0be87848e7f 0x1e123b2c7c10ebf 0x1f0443f889f0966)) (q (w 0x2fc44bb47699122 0x233c12c88588f07 0x33606686288f2f 0x1e662468d491145) (w 0x3ea3c1c4e10f05 0x1dc01740fb89ca 0x1de001816f0fc6 0x91c28e85870ba5))) (q (q (w 0x346415782cf1ad2 0x194432b86051706 0x1f766838e068fb7 0x1f9632b8bd90049) (w 0x1c663ee82d70e31 0x5bc2bd89a11ccd 0x182c3f28d010e32 0x194432a84bf0fb6)) (q (w 0x1f0a2bdc9ad0aba 0x1c6613581e105e2 0x195c641833d1c0d 0xc8438c8e09067b) (w 0x15ee2bd8325064e 0xc9419087190679 0x32ec3b9433d8a5a 0x9cc13884c9001e)))))) (q (q (q (q (q (w 0x132632b8c8304aa 0xb3c3b9c2971d1d 0x12345d947db85da 0xaec32380588fbb) (w 0xb440d780bf0176 0x1667028295151a 0x166405dce7f0ba5 0x157426482ed1376)) (q (w 0x15ec19e852d0b1e 0x11c01f8d54852b 0x181415c851d1aca 0xb440b286570ca6) (w 0xaec0a281ae807f 0xb440b2803f0c8e 0x12fc35287dc807f 0xfc14b878b0a3a))) (q (q (w 0x9540b782950b4a 0x26ec123805903d6 0x346413887db03d2 0x157426483b105da) (w 0x15ec19e852d0b1e 0xfc14b871c808f 0x16402388390176 0x1f6c0f481eb048e)) (q (w 0xbb468c89bb04e2 0x163c29684c90762 0x13342bd833d0aba 0x2cb201fc09f0af6) (w 0xfc4b9404789ce 0x25ca05dc7fb00b3 0x51602c82f31a0e 0x1a620b2c90b0eed)))) (q (q (q (w 0xfc3174145828a 0x36c415782971a6e 0xfe176869905a2 0x3a1202cc0590d31) (w 0x25cc420860908ea 0xfc176834100b2 0xfc68c8972807f 0x269c5758058807f)) (q (w 0xd2c1a38b25056e 0x74c176803f088e 0x381a01fc1450472 0x18441798c430e32) (w 0x1a640a282390176 0x504684403f807e 0x1a6c3fd405983fa 0x101c1ef40bb807e))) (q (q (w 0x74e0708468828b 0x2fc0b542958922 0x2fe04984e912c2 0x16ec4e1803f0cb1) (w 0xaee23b8384855f 0xabe1578d0b1ae9 0x84c1a5822f1abd 0x2154117813c867b)) (q (w 0x18441098bc50696 0x14a09eccef05e6 0x1f3439040538bfa 0x1e6a1c2c7530f66) (w 0x1e443a3876f0b42 0x6a41938bc487bf 0x41c1d888c6888f 0xe1223ac1ab0426))))) (q (q (q (q (w 0x1fe469243859882 0x18d443888750bfa 0x20a431f886d0c76 0x219c01082f313c6) (w 0xabc3fd89cf003a 0xec419e8bc4855f 0x2dea19ec2f313c6 0x151a13bc32504ee)) (q (w 0xf7a23bc5b7127a 0x1aa434783df9c9e 0xf7c3e644c98486 0x2f8c4bc43df82c2) (w 0x106442889770a1e 0x2141fb455d8b5a 0xabc20480ba810b 0xec427e8b3e855f))) (q (q (w 0x124c4c1457b8176 0x311449745a182f6 0x18be24784f28b4b 0x70231fc073002d) (w 0x19a20e0c25700c6 0x8b234dc36b00ca 0x209c33f422d8a5a 0xc400881370fa6)) (q (w 0x2ac08581090612 0x105c33e833702c2 0x2a1c23386f70d96 0xe2a055c0df02f6) (w 0x17f42f74137830e 0x1aa627489608cff 0x350238ec5b11915 0xd7c39247478fca)))) (q (q (q (w 0xebe0b883ae8e4b 0x672094c1290861 0x16e4608419d89c6 0x50e29481428863) (w 0x8923b7c3610ff1 0x5ec36742258b52 0x1cbe698872e8d9f 0x291a2aec4e10ab9)) (q (w 0x1452c479190a2 0x1f766c38df48fb7 0x1202154c5af0551 0xd8420f41cd839a) (w 0x107e26f8d1486c3 0xda240c5ab0abd 0x5fc0e040378872 0x7060be84b282ff))) (q (q (w 0x10b203dc0df00f5 0x1d943b4442d86b6 0x88e18d82228967 0xaea264c1030991) (w 0x18443ea4027804e 0x3ee27480fa8577 0x147a2afc5a91661 0xcf409e451f9b0e)) (q (w 0xcf61778b90827b 0x10b203dc17100f5 0x2b4149442d86be 0x42416082a308a2) (w 0x124c07082e113fa 0x1cc437b86b90cfa 0x2cd42334293932a 0x1da62ab865c8b57))))))) (q (q (q (q (q (q (w 0x1ec23eac4930155 0x5405b47e79422 0x33742ac83190062 0x1ae419b8bbf15a2) (w 0x1e7218cc6cb082e 0xfd231ec7a50c7a 0x14321fac8dd170e 0x2ec01047a58352)) (q (w 0x1fac0d18cd48fd7 0x6a42be879a8feb 0x37c34d457d89be 0x21dc3bf875d1122) (w 0x30642be469b87b2 0xc946fe457d82de 0x140c2bd86550d7a 0x220c2c98acf09fa))) (q (q (w 0x9432747f990fa 0x14b6297852d1162 0xb4416780d705c9 0xbb417886fa85cb) (w 0x15ec28b86548a5f 0x15dc32b88cd1bee 0x2d646388dfc8a2f 0x8f42e3858f142a)) (q (w 0xe9c45f8b8d0a5e 0x145c2038b1d0a92 0x306434689e712d2 0x1dac44c88870222) (w 0x6a40b782af0f56 0x137c32b87f50356 0x1fac27e898d0a06 0xe1211ec02112e6)))) (q (q (q (w 0x1a9c0eb884b0c82 0x2a4c2f4868d15b2 0x1c643fd8d4307be 0x1954192833f1c0e) (w 0x68c0b783d90c9e 0x195c3fa81ab0352 0x1fac27e898d09be 0xabc2df802112e6)) (q (w 0x224c2a4882a867f 0x137c0d586410c6e 0x842be868d12d2 0xf7e15787eb0fea) (w 0x35ac28c8c4b05a5 0x110c17883df03ce 0x137c32b82af07b2 0x843f584fd131a))) (q (q (w 0x3a3c4b9833f0b36 0xeb40f3886885e3 0x101c74784330d36 0x1d741a78493165e) (w 0x166c17888770efe 0x6ac0d1816f067e 0x8426f89730fea 0xbc6157823d0fd6)) (q (w 0xde4123851d1829 0xb441678d690c0a 0x24dc68c878b0ca6 0x16fc17882ed0642) (w 0x6ac0d182af07b2 0x8427e84df12e6 0x1ec46542478fd6 0x22543c487a71106))))) (q (q (q (q (w 0x164c1a0860a80f7 0x1ec2bd8a0f1baa 0x137c4b987f50352 0x1fac010850309fa) (w 0x110a03dc247047a 0xbb66ea86bd04f2 0x22ec1d68a951209 0x26a421988f706ce)) (q (w 0x37c597868b13ae 0x1e243b3857d0926 0x6a40b788951c1a 0x15ec17642f18356) (w 0x91c03d87f905e2 0x137c3fa82af047a 0x1fac27e898d0a06 0x2faa03dc02112e6))) (q (q (w 0x1ec4ec423d8642 0x6ac3fa82af128a 0x19435f407b8fd6 0xec44b9400f801e) (w 0x1fec67d800f048f 0xabc1ec84e318be 0x3e03d87eb0042 0x99e1338a170691)) (q (w 0xf6462f87fb001e 0x195c02f807b055e 0x3e3f5802109c6 0x29746418d2d13b1) (w 0xabc1ec827104ce 0x84c010865700be 0x31e2133c07b001e 0x1fec039807b0762)))) (q (q (q (w 0x8427182af04ce 0x41c63c42f18fd6 0x3c10982f10d7e 0x99c3fd807300f6) (w 0x1fac01084e3055e 0x1ec3598972801f 0x25cc1d888c284cf 0x99e03d82670fbe)) (q (w 0xbc66958d2d0015 0xbc219fc64312e5 0x41c22142f18cae 0x137c0a1807b0426) (w 0x307c2c441078fd6 0x1a341d3821113ce 0x101c0af8b1d0b96 0x271c23e421384b6))) (q (q (w 0xde410983aa86f3 0x2764133800f02e6 0x1e52007c2af0cae 0x3c0b9c79d0c82) (w 0x18dc3f584e319aa 0x25cc1d88106801f 0x3e03d8e8f001e 0x41e747810712e5)) (q (w 0x110a109c07b048d 0x84c4b989a10286 0x3c3fd8cfb1d1e 0x3e3f584df00f6) (w 0x3434102844308bd 0xd241a389ad0ca6 0x137c19384d70ab6 0x3c18f807b12e6)))))) (q (q (q (q (q (w 0x3c18f81070fd6 0x162007c0210fd6 0x860e5800f05e6 0xbcc2b285cd0a81) (w 0x333c1674059801e 0xbcc3088c43118e 0x164010407b801e 0xd2c1d8807b0043)) (q (w 0x341c3e88546820f 0x26bc1038d0900f6 0x137c250862b1082 0x16f2109c00f05e6) (w 0x19643b7821f0496 0xa2469280031a6a 0x342406085fd019a 0xabc1ec8cef05a6))) (q (q (w 0x68c17986111886 0xc9468c807b00b2 0xb4a066c00f16f6 0xbcc083421f81a6) (w 0x78410f4107801e 0x1ec02c851b0972 0x3c1798d071a16 0x2b9c0128a88843f)) (q (w 0x19642de80d30af2 0xf641698d090bfa 0x16400782f3055e 0xd142228cb681a7) (w 0xc9468382771a12 0x3c17981cf0392 0x91c069807a848f 0xeec2dc8c5081a7)))) (q (q (q (w 0x72c5f2833d052e 0xb4c67782af07b2 0x3a3a125c00f05e6 0xbcc1a580cd0802) (w 0x151a066c00f12e6 0x8419e807b1a0e 0x99e00782f3174e 0x1f1a066c973019a)) (q (w 0x317c2648445196e 0x68c0d58341070a 0x3c22383d902de 0x25cc109802104aa) (w 0x2cea109c2af0ff6 0x75c0f68213027a 0x84066800f05e6 0x11d4142413d92e6))) (q (q (w 0x184409e8cef048e 0x25cc010800f05e6 0x92c1448ade827b 0x7ac083807b0c12) (w 0xbcc010813d1a0e 0x41e0668973001e 0x3464192805900f5 0x25cc066810716f6)) (q (w 0x100401540cd801e 0x2ec3fd80d3003a 0xc9403d8059019a 0x3c1798d1916f6) (w 0x33468c80bb043e 0x342c125807a8057 0xbcc68381eb007e 0x99c01080cd001e))))) (q (q (q (q (w 0x2e845e0403f8056 0x67c536868d13ce 0xec4190893702de 0xabc00782f30c12) (w 0x1fec00e882f1146 0x174a00ec0cd007e 0x1ec56f832500a6 0x84133801d0176)) (q (w 0x25cc01580cd001e 0xdac4e48c62803b 0x7421c89728043 0x9454e400f801e) (w 0x29dc39784771932 0x151c2fe89af15ce 0x8bc0e481cf12e6 0x2b9a00ec2350dda))) (q (q (w 0x2322015c9af0e5e 0x8ac0e889210b12 0x8d411785af0bb6 0x17cc03c81be807f) (w 0xfa401f845311a6 0x18742ed8c9b09fe 0x8d411785af0bb2 0x8ac1b88c8503d2)) (q (w 0x8d400e85af0056 0x108c04a403f845e 0x17fc7028b1f00a7 0x369c39681e90c52) (w 0x74401f86290bfe 0x176c1158371190a 0x8d400e85af0056 0xd8c2e9802b845e)))) (q (q (q (w 0x8d400e802b0a3a 0x25ca00ec6ed0456 0x25ca015c35b15fa 0x10bc01781b11c4a) (w 0xd6c0e881c90056 0x176430f8dd306be 0x374c6938003008a 0x8cc74785a90b12)) (q (w 0x8d4117800f003a 0xf8c567402b8456 0x8ac2d485890056 0xae11a822f1ba6) (w 0xdac44f866d0f09 0x21e4316879a807f 0x27144b283db007e 0x2a9201fc6c10d92))) (q (q (w 0x1de43d188450922 0x66401f83371092 0x124017894102de 0xf64693842f0006) (w 0xe9c1af835b001e 0x1d2a017c04507f6 0x1dfa01fc00f0072 0x13d424885cf0986)) (q (w 0xfa024c46309ee 0x12438386cb066e 0x2b3a01fc3fb0e56 0x1dc6934047808e) (w 0xfc56784e90072 0x7240178037008e 0xb5c119831303a2 0x1fec015857706be)))))))) (q (q (q (q (q (q (w 0x8bc6e9804506e2 0x8ac11a85a90b12 0x3f400786ed003a 0x1e0200ec5a90056) (w 0x3352015c2a7020a 0x1e2c39a402f89ce 0xbc42b08430806f 0x33ac640403f98ee)) (q (w 0x32410b8c9706aa 0xfe28c803f05e2 0x175a022c2eb0bb1 0x16540fc85db1c96) (w 0x2d6c4b9404798b6 0x16601184848093 0x1de3bf80dd1025 0x18cc3c780dd1045))) (q (q (w 0xf40a9407980ee 0x20f201ec133025a 0x121203dc77705d2 0xd942f5837710b6) (w 0x14ac3f2865714c2 0x17bc30e84848177 0x219409288288193 0x26f44b940cd8f6e)) (q (w 0x3f6007893281a7 0xfc2cd8e390ca9 0x333c0698c8113b2 0x11e42a585530406) (w 0x1f9427286570bea 0x166c4b9403f8a56 0x38144ec8219137e 0x79c39a81ed058e)))) (q (q (q (w 0x110414d85530a56 0x34e32b803f08f2 0x166c2ba82cd0175 0x72432b859f0b46) (w 0x8ac4df89d8820b 0x1f942fe81050caa 0x187c23f82d2820b 0x41e32b854d0aa6)) (q (w 0x4ce23985430c55 0xb1c09980c90a95 0x17bc32b8107059a 0xb4c23f85528193) (w 0x41439a8e2703ce 0x12432b80c90c1e 0x34c2f7803f0a56 0x20e42788c6a8193))) (q (q (w 0xb8444c41059052 0x3a3432088171522 0x41c082882e820f 0x17c04a80a902de) (w 0x2d645d483a70796 0x8341038d4303f2 0x27644348cd50ac2 0x15342fe828b0e6a)) (q (w 0x15d402389d8820b 0xd942fe81050392 0x139c272865716ce 0x14295804909be) (w 0xfc0648c290012 0x285a082c0d30bde 0x1cd40f780b100a6 0x14c2b08e1880a7))))) (q (q (q (q (w 0x2d2c1b2859d0caa 0x8741aa89d880a7 0x35e2058c1c903ca 0x28c3ba833711c6) (w 0x1a7c02f8cd30f0e 0x19541898325142e 0x325c05d80570b46 0x14c058873503de)) (q (w 0x139432b85fd020a 0x14ac02487e509be 0x2400284e70bde 0x30a406080bd018a) (w 0x25cc01f80d30192 0x14e20183aa807f 0x15e6bc84c502bd 0x1cd2051c46d10f5))) (q (q (w 0x26f46e08ae7046a 0x229c47489a48163 0x1f9c3e440bb9146 0x3263428808818b) (w 0x34e4358d6110e5 0x41632a8a310689 0x190403b8c9f1551 0xa9c0178053138e)) (q (w 0x139427382cb020f 0x5dc2788af08267 0x20e43ca85570806 0xb2c09987b3106a) (w 0x139c01f8dcf0bee 0x1abc120413d89ca 0x1740d6866f082e 0x4143fd872918be)))) (q (q (q (w 0x123412a826b0756 0x244c17883450f72 0x20f202ecb97064e 0x139402e8133027a) (w 0xfc3f284df09ce 0x373c2fb89d912e6 0x5dc1c48738820b 0x20e465387951cb2)) (q (w 0x139c08387b3105a 0x242c04f410789be 0xeac0298e8d1126 0x41c1938a6702de) (w 0x17dc165810505ae 0x139401f89731b9e 0x2aac2ab809e80a7 0xcdc18986550b1e))) (q (q (w 0x1b2c4f38893029e 0x2262082c73b0e6e 0x224c32081339ac2 0x4ce0998890827b) (w 0xb2c082813d1cb1 0x373c2fb853d0756 0x1f9427280530476 0x1a6401f84e712e6)) (q (w 0x11c2af405389be 0x225464f858a808f 0x41430c413d90ca 0x209403d84f10aae) (w 0x4f432088291072 0xba44854105801e 0x8ec0828892827b 0x2b2a082c00f0d32)))))) (q (q (q (w 0x27a0a9cde50d0e 0x11c372858f020a 0x139c26f865709ca 0x17ac02c874e820b) (w 0x71463780f70962 0x38e411583b505e2 0x166432a864f0b0a 0x200c082835918b6)) (q (w 0x1243f284df00a6 0x14b44ec8047007e 0x195c27289730bc2 0x316405180b0807f) (w 0x1f944ec803f0cfe 0x13942f089730a5a 0x1de46e38852807f 0x2124421884f10ae))) (q (w 0x233447883d28093 0x1d241708ca480a7 0x1ec43e487710f8a 0x358202cc7bd0f82) (w 0x243447588ed11fa 0x147 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1581239),(11,71946493676246668789299004826024402958),(12,8560262142083443318919),(14,75264524660117217234837677),(16,31435871731116696058249230),(18,133605495595214),(19,126458401448087),(21,1008893188418838559),(22,954875282531164297),(23,14967037982),(27,9335079442970366541992),(28,8265145753304180457519),(29,515044718053547161499015979144),(30,66497856775239131601207442),(31,1094498969232007348),(32,1071953479747092526),(33,1071953480082833547),(34,4888650044971704627210636840263849),(35,626470506440742850864405397684),(36,5030631862445970944704149973303328),(37,8781650092566125043851),(38,74962256289212361784475745),(39,3166841946425577600608726120151796729356886022),(40,195611453197918226425913270294),(41,47691186412504384112899029559495032864),(42,76472675437228434505547921),(43,1288115257482665998),(44,614090803521236674389535227934),(46,104090618491780877460778232928493597858991721310941819260778741857),(48,1135043453861503065),(51,279805883901640785041268457489),(53,9335079445721628532881),(55,794833978671693847984507420704),(58,1582191371073917348503010435743750),(59,100061598179351),(60,138550679166999),(61,136343804395577),(62,601694174053664785226502627466),(65,644057631560024080),(66,71939277558301698171461777),(71,932345738918355079),(72,8781582520977380917383),(76,16107069552),(77,117659959279767),(78,1117015867252219962),(79,2031736),(80,1616822506151526422),(81,337598327834009139857513051443002866073632),(82,34155991682700714220716049),(85,222855806649502771056478511129),(90,1271282688770091462077457424766480533688680471),(91,282270278373146871828672757766),(92,282277532887434866873424109578),(93,7626800101776549316084055187292256),(95,932341340871843987),(98,9150449851754554531870),(100,1116998272918437945),(102,113260301500443),(103,794830951929336222035770531878),(105,931005871429852152941863616568),(108,1072111387911702669827462397966),(109,9335079445721964552407),(113,3579082731498452017169),(117,7637776301465502171283),(118,195611453197918226425913270297),(119,1022435325195247754),(124,1042418959786412277015595376687),(125,1004416526491730054),(126,9150409318259739656342),(127,71939498959767378251604110),(128,105563720744993),(129,86871888756769),(131,337599989490950898315738323649063752949816),(135,215419400557778545337688121373),(137,117659959279639),(138,9335174031211086225629),(139,927808049665204302),(140,76473708761182573486997692),(141,711654509138894875),(143,1002758937318736161087940681743),(147,188030850195478),(148,8191178614880561422481),(150,10604478619),(151,1026944424327389391),(153,113648177664727395913646136),(155,128647222796317),(158,299615645461932312132623532057),(159,12987016787981636984849),(160,76473745663680668939722921),(161,16309330134),(162,12322933991431280402446),(165,549711876184927797274760921228),(167,1572928),(168,13208765039629923311714),(169,18777536180887004683810397234389057567),(173,1008923972396064826),(178,299615645461932312132153966624),(179,76473745663674068514472104),(182,5030631860934739919246071394730128),(185,1277980),(186,11806208973589243486237),(191,31132238202052500856758289),(197,864776896872398881),(205,76473745663671322218782898),(206,1013430875927601309),(219,1058442681200550027),(221,1085492319867273425),(222,94018043199622),(224,436899197472727065),(225,31131869222130632009891854),(226,92918531571846),(227,9150449852303505703046),(230,76473450479738445022986409),(233,12617969311017995788313),(234,194621209395299),(236,118071179614531193319503968690908673177191760875039581545097805846),(239,136345952133179),(241,8781442908838773792903),(248,299615645461891771488432029721),(249,1035927981128999046),(251,123155772055610),(252,8781713157805590585550),(253,123158187687969),(263,136353803870266),(266,16913186902),(270,95669055742090),(273,168798831366662514352691419859677067051034),(274,1085496716772851885),(278,130304208887976),(283,1080969473349263407),(285,105563720261665),(286,1139544311153041589),(287,11142342363015744405542),(292,584378731125893080478945517743),(302,1121529912375287977),(303,1040432681274704047),(304,11806208971389213605905),(305,1932167391618924576),(314,255042247670922653255986438169),(321,614073268008688053928732180494),(323,1080969475564880016),(327,284752505349182113926925770781),(329,6957173539756478022558477596229657),(330,12618009843414642122777),(333,100067639189650),(334,123158188392481),(339,86871888371745),(340,72846377850447738093035690),(342,1288115257482666006),(346,1013431975707648145),(349,8486502173637977514081),(351,10551893412126692392977),(356,1139544861915488429),(357,1687630),(365,26296202859679909463449626),(370,455617249380524399311005671438),(374,5132051341429416940506683559911604),(376,8670974130622171545768),(382,136352328261814),(383,74960522106096258303525032),(384,9335169526508725649581),(392,11843318655411645177888),(396,589388002770738417019819339684221330645021),(397,34155069282443334821085215),(398,2515266397298923014271456770277404),(401,86871083008033),(410,972895730905047175),(414,76473745650164369345388712),(415,125),(417,113257281757265),(422,1071953479478657070),(423,98967590600794),(424,5131915129334377353029298560565280),(425,76473450479740094089068732),(426,73450914551757489147560074),(427,14942313105852063088706),(432,76473708761182573151494313),(436,3579060206902842753046),(439,708174244735740868142135894048),(442,792349332072794132146878349344),(444,85763987578907),(445,1040455773166624934),(446,2398346975798534291481),(447,8781695141206782566535),(448,601710798849972047855851192454),(453,1916952),(456,71939646596776410226499790),(459,411078048925822023393198867443441444667426),(462,1085494518957400233),(468,1349335297463611990350640413746811213680492578),(469,1966192),(470,1099011915513651410),(471,10551929455767118389273),(478,710654055225011278907630157849),(479,16617236399593237087901235419493253126),(484,614091105900292574227858055366),(487,623997044324505297010300420268),(491,86867257516055),(494,344402811367745038810056664339755653398558),(496,100949106358957323512569887),(498,1860102650487037974),(501,589329282504856493531709431974),(502,15705309280),(504,936862535504150670),(505,9187482952041386860713),(506,589331095967368390921541992590),(511,13245271208861257801798),(516,15101321294),(520,1026937277300465809),(523,3547423),(527,8412728725739174199456),(529,1085492868750647441),(530,1085492869623087313),(531,574471886302310373981977960519),(532,1013416031379857553),(534,72543740504141109051113629),(538,24181431311140196295327758),(539,19647258430245742634549270),(540,139104932995265),(541,9297870667660967288857),(542,12470512453668838203410),(545,8966144558197707735208),(550,931043344219167655751412285492),(555,75264635367611505875591337),(557,138553432137806),(567,9150670557278186635437),(568,1080950782457413665),(576,76473450461725696653500592),(586,58035412769258448464633883),(587,1139544860908789941),(594,1121521666642092236),(597,136354476007638),(598,1139547609688113333),(599,819754099772031030),(601,1035951073960116326),(611,138553498763357),(613,1121502421899878560),(614,16980484269),(616,1026944424931295389),(621,1139547610761855157),(631,7674696810111240904840),(632,136345952133178),(642,76473524266718039268647133),(643,8120705081),(645,7464553199813961816979552584138841),(653,15705358563),(655,1121530462130905259),(656,5030631862748276263157399928823974),(659,206716307021912),(668,10551929459065653248025),(670,136352328237113),(671,86441406191734919298015257),(674,1013430876934635553),(676,100949475365900790123339790),(679,626472924513743009007202459832),(680,1139543211641249949),(684,11437373169657520209951),(685,1139534413736288413),(686,1139543211977072800),(687,9335137998015013961932),(694,626472924476808986263375249577),(695,8781690634856765464745),(696,1080992019110232232),(697,1117020816129196200),(698,74962256325246109491724454),(712,2515288693821595256373964144181282),(715,19647110820264355939172366),(720,299616551565857086562002788377),(722,279794095989347741577211330592),(723,36574286124867380446691360),(725,42041297796418856933272514776873041942),(736,710614156725252678529719926816),(737,7140002459411691748480985925689398),(742,1139547611231748280),(744,1085494517749383337),(746,130307833077937),(753,130568453148416927244681254),(754,1819518576525467666),(758,136904768463029),(764,13872496542212319518776),(765,1121529913448865973),(771,279798327561762288056119066655),(774,1589872377649922080),(777,8486331036855090684078),(781,1042418959786412277015595376678),(786,4888650045273050160979254972973088),(787,117654254460986),(791,12987052816778924843040),(792,1917053),(795,1179664),(796,1094498966211584147),(798,15704752156),(799,71946493708433412669367604883407241247),(813,14351864145614343323654),(814,4464580488031405129753),(815,614090802156015483349516943504),(816,1139543209829384365),(817,1445780281935847462),(818,15089733908562725388294),(819,931005871429744064899861381174),(820,4340945734233459909459250740641806),(821,34155991687204313848217632),(822,12986944724889504055321),(823,3547439),(824,98967590600762),(825,34155991763778153507848224),(826,3318037),(828,3449113),(829,3514649),(830,3547417),(831,1139547611231699154),(832,71939572589095693147291782),(833,3416349),(839,3514655),(840,8191178615430451437703),(841,131948911779867),(842,108202661326189092844003375),(843,76473708761184222754242733),(844,1835104),(846,827043686533867342118183862342),(847,1008911880251736097),(848,7932924198398517723281),(849,93695551441256902805544991),(850,1058470171138973835),(852,932341340871843994),(853,160950038534037874867708354574),(854,9335169526511208620205),(856,3383607),(857,1139543209829310624),(860,3547447),(861,19647221532257294190108697),(862,1139543212648169641),(865,106394622220108016820633632),(869,3547457),(870,3318099),(871,2398324453952106733582),(872,1139543212648317098),(873,9799024774),(874,299615645461887267888804659225),(875,1085496717645291693),(876,36572404367797585294180384),(877,10469466140),(879,5132063720829920483788770913157320),(880,614091105974102072920221810888),(883,3514703),(885,1085468127255675049),(887,1697892797673570336),(888,1544788004676763680),(890,3514711),(892,1139543212648366288),(897,36573843362462369485094944),(898,9335137998015148032176),(902,1661885444017373222),(903,299615645461855742692017176608),(904,3481959),(907,76473228853040000707387482),(909,15772401710),(910,1094503917638443174),(912,14508844000472858901004305),(913,927808048926761015),(914,9335147007963584798933),(915,34156139369260889183739936),(917,16913268832),(921,1697910392007360544),(926,11806208973589243494429),(927,255042247670909129261354008598),(928,1085496716705767594),(929,1139544312227045589),(931,1099011914909606109),(934,34156139261156903793066016),(935,8228072111824878878862),(939,1072180897788982561040507330582),(941,9335137998015013822638),(943,1035951066442899487),(944,999886538987937931),(946,1035951070201561121),(948,36574175471421784959795225),(951,1139544861915750605),(953,12282405043),(954,136351656190009),(958,106689880549023540245159958),(961,9335174022963675127968),(963,15705047104),(965,139102986346675),(968,74962293218737005958660296),(969,3579078226246335963158),(971,9298239982621621100591),(972,1080987069696835665),(976,73450914556265487358607560),(977,8486466157489234174016),(978,8302034753247350628509),(980,1089956879381569597),(983,1896081970556502072),(988,123155906691105),(991,1013431425616298014),(993,8228076619823022727334),(998,117658347847703),(1002,299608693548106155414811566105),(1004,864790096045736000),(1005,69521425806464304645660819),(1006,76473745663667471444705448),(1009,123154966519841),(1010,133605629862103),(1015,8855364983771751915550),(1016,133605831188693),(1019,911200341589544643311241584688),(1021,1425454),(1022,1139544862318100653),(1024,7637740263871517638790),(1026,29319845722916825340444701),(1027,1080959577744744497),(1032,8485749997727039873047),(1035,1490998),(1037,15704965174),(1053,927820694115704847),(1071,34155991687204313848086545),(1073,85771571175457),(1076,76473598089726430331855014),(1088,2398328957001978265617),(1090,819705163584626715),(1092,8191322730618527293575),(1097,1884262),(1106,85766269517857),(1109,1013416029701955726),(1116,15705358438),(1120,869291496448516256),(1121,12081004712),(1128,3579078221848289452046),(1132,8302034753247350628511),(1133,125359158403281),(1135,3383655),(1136,3383583),(1139,1364647868610920486),(1140,9150621011627119288416),(1143,136352327213111),(1145,1950155949793017888),(1147,3449209),(1148,3088705),(1151,76472970819351034407256224),(1152,1008859099196284955),(1153,1117015867454554321),(1155,3383599),(1157,299615645461932312132019552281),(1158,36574286124865180886564896),(1159,12986944725439260139551),(1162,824252750724522122),(1163,123159664599129),(1164,36573843430029008950460454),(1165,100617260703894),(1170,3023183),(1171,11142297321521979711530),(1172,76473524293741835720483018),(1174,8781618567368733237383),(1175,11806425149669892284448),(1176,38219483530618670629929661365341126678),(1178,1292558934397468686),(1180,107),(1183,1008911880251637793),(1187,36574175493949131160223792),(1188,72846267160992591470190726),(1189,1062978716488294539),(1192,10551974489564368805902),(1193,85767947296801),(1194,139104596893867),(1197,1139547611231568050),(1201,105559626563617),(1202,3514721),(1204,3481935),(1205,4827785482278861670450123669446678),(1206,76473450479738445694050464),(1207,3449143),(1209,252),(1210,716158662817660986),(1211,9335079445721628926112),(1212,1139536065151606984),(1216,36574286156372784414244886),(1218,19647258430258388293386262),(1219,279794095952418218034696757270),(1220,1544765462205054998),(1222,16980418780),(1223,3449175),(1224,106115489013809),(1225,26599578080260235488083990),(1226,3383639),(1227,3088727),(1228,26296534923593984359268377),(1229,8486326530506415587462),(1230,1292563332980850710),(1233,29319845718421472788291606),(1237,14315123807345938333762),(1239,1139547611231617208),(1240,15973753047),(1241,16309330098),(1243,8302034751047320739985),(1247,1094504467595583658),(1251,85765866643483),(1253,1139547611231748312),(1254,29319845682389375690997777),(1255,1818831),(1256,2941271),(1257,13208413754460270542886),(1258,19647110820264355939139598),(1260,234),(1261,1657439569421598768),(1263,968389382498336903),(1267,3481969),(1268,1071985917487980717),(1271,1035927975893524519),(1272,869294795654430866),(1274,1693488165703065656),(1275,13872496542762679066649),(1277,1085492868750647503),(1278,13872496542762075086873),(1279,13208332681418425950255),(1280,9335137998015013699756),(1281,1071985919098216587),(1284,13872496541113814548536),(1287,1139544862318485724),(1289,9187577558973267247304),(1293,1139544860908855477),(1297,8006792252681929171110),(1298,1085497268072218825),(1299,1024024),(1300,1612416766616289350),(1301,1013416029702013078),(1305,7416487435123968778406),(1306,255042247670909137507758366745),(1307,869298093920878737),(1308,3023191),(1309,2064408),(1311,3449191),(1312,1026942225639629000),(1314,1121515067424448672),(1316,1026944424662982860),(1317,1013397337668722827),(1318,1117005963795832910),(1319,136352328261805),(1321,13872496542762007986201),(1323,71939794188730201588203658),(1325,151046518514938761147261861910),(1329,16912924726),(1331,9150454358654328406176),(1332,1080977166776877137),(1333,11806425149670160719904),(1338,1013431976714641568),(1340,123158188507169),(1342,16926990787607296603275286),(1343,1139543212648112304),(1344,1121530462063894697),(1345,136905573990569),(1346,16107044923),(1348,9187577550176570228920),(1349,10551929440923711389721),(1351,8302034753246612430993),(1352,16926990841650492131713038),(1355,29319698144468883111936022),(1358,1099011914909532372),(1360,123160135016604),(1362,29319698112943136233275424),(1363,16926990841650492131721238),(1364,29319698112917294823981078),(1366,26599578080272879938953242),(1369,1139516820946149533),(1371,15772401871),(1373,130307900334302),(1380,109413756493959),(1382,8486331036855090659496),(1383,16175161566),(1384,10551929453568162258970),(1387,10588976081698453446681),(1390,8781690634856899731625),(1391,15772475614),(1395,1139547611231781084),(1399,614085967522769794793001779398),(1400,36574286156395326617550880),(1403,871610736541923756916582121486),(1405,1585388571379564624),(1407,279805884750272098667825020966),(1410,36574286084320138514137113),(1411,10551893412126692425745),(1412,101167352135815),(1413,15973605535),(1415,1445722007819452472),(1417,4888650045273050160963861810184224),(1419,40546382714877364928629657437309501462),(1421,10470252679),(1425,26599578134303431016529945),(1429,12618009843415447429145),(1436,10551929440373620023313),(1438,15772426447),(1439,1139543212648267957),(1441,8781713157805590683853),(1442,1139536064882999453),(1452,1094504467595583690),(1453,1139544311555875029),(1457,869298093920854161),(1458,4464548965583463874585),(1460,76473450479736795956920521),(1462,1139543212648243401),(1465,72846193360510996046315680),(1466,12618036865563303231567),(1467,12618036865563303206934),(1473,139104060121269),(1474,1121521666105204940),(1476,601709892008019875145216278732),(1479,9335119983616638746824),(1482,1139540462862180509),(1483,1139539913106366621),(1485,76473450479742294387597524),(1487,139104597278893),(1489,10551785325185745502233),(1490,7261706826296608980219839304622159),(1491,76473745663680668939780273),(1493,9335174029561080512725),(1495,8892389112049942503569),(1499,8670987650219026014347),(1500,67706967170390784734363792),(1502,112736502093620529255030818),(1503,10551929453568162258958),(1507,594283158540468290710104785064),(1510,9335137998015148269772),(1511,138546786852891),(1515,12987052816778589241376),(1516,15973671119),(1518,34155991763778151360233489),(1519,1139547609755197624),(1520,1117012018962530509),(1523,76473745596118427655340192),(1526,1139544312226742453),(1532,8781713157803979694219),(1533,819721659145199670),(1534,1117010367546597430),(1535,10551893420373096783894),(1537,123615100291544634567647238),(1539,1026944424327389329),(1540,9150620988537844391975),(1549,1139543212648366256),(1552,4827785482278861670450123736801302),(1554,5132046387855465218671620260184208),(1555,98416425255046),(1564,8191322730618527391891),(1567,9335151502765642449052),(1575,6789226074074862731402),(1577,8486511180284925698087),(1579,1116958684392710171),(1580,9335174031210683580598),(1582,510079054068622689583883354138),(1583,927828394320977935),(1584,16913006656),(1585,12322888959833724805134),(1586,13577312602188029493265),(1587,16107151472),(1588,16913399920),(1596,16912728094),(1598,7600923336362504347663),(1602,1085464278964977830),(1603,8966189605742276296870),(1606,1071958427885191337),(1608,121510397894802),(1610,31889528446999),(1612,16175194339),(1613,16175055023),(1615,136345952141401),(1618,36574175471427282584936465),(1622,100059450695703),(1624,9150454358654328373421),(1627,1139547611231781052),(1631,1004399485672153223),(1638,13577348635934797389872),(1639,1026919682631073959),(1642,1294366),(1643,74962293209714411527602344),(1645,72846193360510996046348500),(1647,1139544862318485692),(1648,1139544860908757149),(1652,71939609680746622150295702),(1657,136345415245882),(1659,136354474958935),(1664,136354475982937),(1666,1914087023150120998),(1669,15772401839),(1671,15503966383),(1673,564568668182832008201582010528),(1675,12987016787981637378080),(1677,9298086833846011830353),(1681,124806650757288),(1690,101167351849095),(1692,1094475325906346131),(1693,7084252339176946802713),(1697,8781713157805590298796),(1712,13872496542763753201720),(1713,828762948696760467),(1717,4929207435329514336233676187443334),(1718,13208413754460270772262),(1720,1121521114201645228),(1722,15705161806),(1726,11437247068317056942099),(1728,8265069139324829949967),(1729,15033172027),(1733,1753174),(1736,1013416029702013070),(1738,8191142586633432547473),(1742,8781582524825738797191),(1746,8892402629996791070865),(1750,13577312602188029632529),(1751,1121529912375124149),(1756,1013430876397371481),(1758,15200409883701489688601),(1760,1139547611231649980),(1761,1974494),(1763,299615645461932311582263738393),(1766,9335174031210683621558),(1767,1099011914909270196),(1768,1139544311153205436),(1769,1085497268340654256),(1770,1139543212648169648),(1773,1071985917487882413),(1774,76473745663674069051441309),(1775,1139544311555612853),(1776,9335147005214604058805),(1777,8892402629994106716329),(1782,16912613392),(1785,8781474434036165386382),(1790,71335294353921087464898728),(1791,23878683284360327426474001),(1792,9150404794861318774800),(1793,792356585258722879859044245536),(1797,279807093454708262015361998880),(1799,279803768724178326555694850080),(1806,963870381855465495),(1808,16643981371),(1810,9335174031210683146397),(1812,122601586933790),(1814,113643491624268673533354039),(1815,13208332681419566997542),(1818,1139514620849135674),(1821,76472712510878161353212076),(1824,9187573050975391776947),(1828,1026919682966642856),(1837,1139535513248047272),(1838,9335137993614752719025),(1840,16644915320),(1847,927828388549615631),(1862,24),(1863,242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c273802b005d 0x370411882fe8163 0x3c4b983250caa 0x41601f8d230fca) (w 0x6b66e0823515cd 0xb2a0d8c6cf0f01 0x8bc2fb8697020e 0x2e5c2cd86550c9e)) (q (w 0x6b427286570a36 0x14644ec41078fca 0x6b429e8107037f 0x4144b9803f1a46) (w 0x41e26f86990fca 0x276428c894b1599 0x3bc2668655045e 0x293c5cf85e905a2))) (q (q (w 0x41c4b987e5035a 0x41601f8d23020a 0x3bc16a807d0499 0xfc32b81e11be6) (w 0x78a03ec10504da 0xe0a077c26d0cae 0x288c25841079466 0x139417e8107090a)) (q (w 0x41e13680ef09be 0x205c0a78dbd1d19 0x29e466a816111c2 0xc4c301810701ae) (w 0x17c32a8ae70c9e 0x195c12682510b02 0x146427387e509be 0x3bc0e2844100fa)))) (q (q (q (w 0x41413681b7007e 0x1aec485883c820f 0x1a6429e83ab1d1a 0x224c0a7881714f2) (w 0x1a641d582cb0806 0x139c26f84e519aa 0x7fc2e68c1b03ae 0xfc28c81070406)) (q (w 0x41413681b700fa 0x1604154407d92e6 0x41e32b8dd30bba 0x1f220f1c49d04b9) (w 0x3163da80c50e1e 0x2b9c0f18a81171d 0x31e406281e38bfa 0x1d243f787c504ca))) (q (q (w 0x13943de87b50f82 0x146408285290fca 0x137c273893f007e 0x14a43f281e283df) (w 0xcda0f1c105007e 0x38040eb8557019e 0x9343a8876b0ec6 0x33e3a6825504ca)) (q (w 0x12dc109c4b50869 0x22543b3806501c6 0x33e06788a310de 0x1254032821301c5) (w 0x212442388430eaa 0x163c2c08313019e 0x1464321864f0ca6 0x3241328350819f))))) (q (q (q (q (w 0x1c3a071c82f1072 0x225444c826505be 0x38c32088131122 0x14643248637029e) (w 0xcdc47c8d6081c7 0x1dac3b187671c02 0x34c25b8b068427 0x2ec27a853d0266)) (q (w 0x1b2447088f712ca 0x99419c86c10d8a 0x53c18982130756 0x33c2fb80e30caa) (w 0x1f94272865703c6 0x139c49f803f0a32 0x2ee03e81ef09be 0x994067c6cf0f1d))) (q (q (w 0x21d4467876d00ca 0x34e272807d0c66 0x19413286cf0efd 0x34c43288950eba) (w 0x139405d8c6114c6 0x390205dc07d03de 0x35c41f982cf040e 0x2262069c1e10392)) (q (w 0x38e448877f027a 0x24fc01f85190c82 0x1e6454284df09ce 0x20e2099c4e509be) (w 0x20f403d883502ca 0x1a64069814f0266 0x41427287990176 0x1f449f803f0a32)))) (q (q (q (w 0x378a05dc4df09ce 0x78437587c30b02 0x27a069c26f0cae 0x17dc242848b15e2) (w 0x1f944b98a0f1252 0x1a6426f84e7127e 0x176465f80230aaa 0x9442c08583012a)) (q (w 0x139432b8c850086 0x25ca011c4df09ce 0x8c10180439836 0xfc08280bb04de) (w 0x1141e7402380fa 0xfc32b856903c6 0x116082826f0392 0x41c02283fb0045))) (q (q (w 0x41405d826f01a6 0x3b2011c03f0a32 0x219c40a878118a6 0x210c0bf8758808b) (w 0x1d8a03ec80f10d6 0x1b143a8876b01f2 0x260204ac3371bfe 0x1de442b81db01ba)) (q (w 0x1f404a880b109e 0x2543da407d8a7a 0x3094108807d0f6e 0x1af203ec53d14f2) (w 0x17dc301807d0846 0x25cc08c8a0f0626 0x139402185550ad6 0x146408285290fca)))))) (q (q (q (q (q (w 0x8c3fd84df007e 0x17a4507407d89ce 0x80c10582cf065e 0x306c19740958392) (w 0x72401f87e5012a 0x4644b94095820a 0x1f404a80430ad6 0x10e01f8519020a)) (q (w 0x184c2f48a0f12e5 0x275203ec2050a32 0x29e463c8c6100f2 0x20445fd890c80f3) (w 0x25614189d51812 0x202c3bc80dd1261 0x14f453c8045012a 0x1f040ed8282812b))) (q (q (w 0xc4c04a87b10f6a 0x164c50786550bee 0x317c03e853d00f2 0x139402182550502) (w 0xfc28c81050fca 0x139c01187fb09be 0x10c0f189728087 0xfec35e89728087)) (q (w 0x175a021c1050086 0x1e632b85db040e 0x31843cb825918cd 0x1d343228e0a80fb) (w 0x33c411409598ce 0x33e0d888148177 0x170a076c6cf144d 0x1f3c26180170e0e)))) (q (q (q (w 0x14940768813101a 0x1f405d80cf012a 0x1f653c8c7918c2 0x33a04ac40318d1) (w 0x1ef442488a304b2 0x139422d807d012a 0x1ef203ec4e709be 0x1cc22d40959b02)) (q (w 0x1f6273807d18f2 0x1dec4398a4d03e1 0x31205dc86b10de 0x1f043f787c504b2) (w 0x25405d8073018b 0x25653c853d0092 0x88a062c0c50f79 0x23440da84b70a46))) (q (q (w 0x38c3038e0f0cd6 0xdba067c2590806 0x11405d80cf00a6 0x14f40248095018a) (w 0x139403e864303c6 0x1fec01f85190fca 0x139c26f802314f2 0x1cc06740458086)) (q (w 0x1ec2c781528093 0xb5c17285e90c9e 0x96420180e30092 0x139405d80730756) (w 0xe42738a790fca 0x146434c864309be 0x137c0228043007e 0x1260f180230ff6))))) (q (q (q (q (w 0x1f143b8813d0f91 0x1243de87c10fde 0xfc28c84e503c6 0x11401c804314f2) (w 0x139c01187fb09be 0xd4a011c9d912e6 0x9fc35e8a7f064e 0x82c2118bb88087)) (q (w 0x283c60d80430c06 0x137c27389730d7a 0x9fc01f85290fca 0x10e4ec8023020a) (w 0x1bf468b8af7193d 0x15c34688e112d2 0x77c36140458806 0x12647086fd1a2e))) (q (q (w 0xab406a80d70195 0x193c2f480490c06 0x11402f824f0b02 0x6dc07781c50882) (w 0x4b41d582cb0d32 0xc9c0b781af005e 0x139432b83450696 0x78c02184df0fca)) (q (w 0x414011803f04d6 0x11434c405389ce 0x2c401783ab0596 0x160402f8655064e) (w 0x14c0ff8c8d04a2 0x1f94272865704d6 0x78c02184df020a 0x112029c023007e)))) (q (q (q (w 0xeac165869900e6 0x137c27280b1005e 0x315c03b40458086 0xb5c5ff815f0146) (w 0x16462f805d0092 0xeac16586990f32 0x5bc0d285f70b1e 0xc9c53386530caa)) (q (w 0x137c3f284e5008a 0xfc28c81e30086 0x139c011800f0ff6 0x371a011c9d900a6) (w 0x190441f403f85c2 0x8e01189728087 0x12b2022c4df0d31 0x8c3f2878b0336))) (q (q (w 0x180430288d48093 0x286c021889a80a7 0x131a021c0230fca 0x24342d38d1b034a) (w 0x5bc3c7806105c2 0xadc0298823068e 0x17dc30082b30c0a 0x8c26f84e50086)) (q (w 0x18cc44c4043808a 0x10e19f804280a7 0x2d941be89c71079 0xc4c40b8e8d029e) (w 0x166320807680af 0x271c36088e102ba 0xc4c02b81f706ea 0x14f44b986050ca6))))))) (q (q (q (q (q (q (w 0x1a7c02280230fca 0xbc26f804309ce 0xbc0248972805f 0x10e3028ce0805f) (w 0x1f94011802f12e6 0xf601e814c805f 0xacc158865312e5 0x1f9414b847b05a2)) (q (w 0x25ca022c02f0046 0xa5c02285f30c0a 0x1632011c023005e 0x1e12017c585045a) (w 0x3844d1404581c2 0x272c5e689d88093 0x159c1ae83591d1e 0x223c320883280af))) (q (q (w 0x634054863680bb 0x1c4c4b284f302de 0x155410683d50a6e 0x236c2e6806186ca) (w 0x50417c848b08b2 0x284c449851503b6 0x316440b87fb1a46 0x3c68583211b9a)) (q (w 0x222c4ec8dc3097e 0x1745a2879d12f2 0x373203ece8f0bfa 0x72c2f685711bc2) (w 0x2d1403e832c812b 0x370c4ec809500ba 0x16d43fd407d9d1e 0x20144f482590147)))) (q (q (q (w 0x53c509848b1482 0x1f44aa82c9137e 0x190444a888b0f3a 0x2d144ec8dc3097e) (w 0x3a3c2fe805d12f2 0x1834279407d8c9a 0x15c40c7848b0b9a 0xb244df814f1426)) (q (w 0x3a3c2fe81c912aa 0x76c03040b193b2 0x122c46d88930a2a 0x1fec2e68ba717be) (w 0x2a0c6e68c59102e 0x19c40078d0b05f2 0x1e5441780b1065a 0xc4c326809500fa))) (q (q (w 0x2d144ec8dc3097e 0x3a3c2fe805d12f2 0x11541d68baa80c3 0x25e40308c3f08b2) (w 0x370c4ec805d168a 0x348a030ce8f0bfa 0x1f633f895b0556 0x38429a89d108d5)) (q (w 0x941658d8b06d6 0x14542bc857f178e 0xbbc62c88171d1a 0x158c44985551b86) (w 0x166c03e843300c2 0x2a0c0b38e8f13b2 0x12944e589af0163 0x17f44ec8aa10b36))))) (q (q (q (q (w 0x1841ae83591d1e 0x119c02288188177 0x2ec65b404596ea 0x2c44e540bb9d1e) (w 0x17f4030835d1bba 0x32dc05d89d90b36 0x1a5438d40b19d1e 0xdac23486f30e22)) (q (w 0xfbc40b82cb01c2 0x14542bc857f1ae2 0xe4c2518d8b153a 0x3a34058848b0732) (w 0x276456f859b1126 0x17f465b80bb1bba 0x1841ae835b1d1e 0x3843f18b168163))) (q (q (w 0x3a3440b814f0152 0x81419681470292 0x17f40b382f505f2 0x2e0c16b83131d1e) (w 0xcac26e40bb8c9a 0x128c1d08d8b0176 0xd642458399094e 0x2c4030835d06b6)) (q (w 0xb2c5d28d8a818b 0x237c55b8e8f004a 0x2f9c0b783370d82 0x2764550814f1126) (w 0xe6c0b3832b064a 0x272c54185550ac6 0x17f416b8b83018a 0x1841ae835b1d1e)))) (q (q (q (w 0x2c6058864d0626 0x1734062c39f135d 0x18674780610162 0x2c642984031085) (w 0x1d1a030c06112e5 0x1844b985fd037e 0x27a465b40cb9d1e 0x70474640cf8b36)) (q (w 0x20b406ac82f19aa 0xdac4148b3d09d2 0x362c06588350a36 0x25cc2fe87470046) (w 0x352065ce8f00c2 0x8c6c58b3d09d2 0x20b44ec8e8f00c2 0x124201883881ab))) (q (q (w 0x35c4158881719be 0x362c25f882f1512 0x25cc2fe87470046 0xb2c4ec8e8f00c2) (w 0x14d206ace8d01aa 0x209408083190e2a 0x1e5416b88170aaa 0x335419e89cb1b5e)) (q (w 0x45427c84d70a9e 0x17840e580d509c6 0x20cc41380231b16 0x276428c88350a2a) (w 0x1844b985fd0e8e 0xd0c02440d59d1e 0x35c466a881709d2 0x12fc7468a890382)))))) (q (q (q (q (q (w 0x1843a380231b16 0x13e441c882f1d1e 0x3540b38a8308ae 0x195c4ec882d019e) (w 0x1844b985fd1066 0x3172024c0cb1d1e 0xde4221817109de 0x136c3ca83a306d6)) (q (w 0x335441c89cb1506 0x13e426b89790596 0x13ec271811509fa 0x20cc0118d8b09c2) (w 0x15fc65b8519106a 0x25cc2fe874713b2 0x1840248e8d1d1e 0xbec00e8baa8197))) (q (q (w 0x110c71a8e5b09ba 0x2a2415885191506 0x389405d401d8bfa 0x290446d83a109ba) (w 0x2a24313801d08b2 0x15fc65b80cb105e 0x1d1c02483c713b2 0x362c41989730bfa)) (q (w 0x7674780610046 0x258c4f786bb07b9 0x323417c87fb029e 0x146400e86410cae) (w 0x160440b82d71d1a 0x17f43a389d9196e 0x2caa024ce8f00c2 0x17ec21989630de2)))) (q (q (q (w 0x205c024844300fa 0x3a3454480bb1ae2 0x15c1cf83a1112a 0x362c25f8b451c4a) (w 0x190444589d90046 0x14a446d848b003a 0x3a3c2fe80610e8e 0x12455084a88093)) (q (w 0x3a3c030802308b2 0x2eac037873c8093 0x8bc26e879d0316 0xd3c0a783c70656) (w 0x147c1588e5b0b12 0x146432b84bf0c9a 0x1904445874713b2 0x17f40308a83003a))) (q (q (w 0x3a3c02489af05ae 0x2ac3938e2880af 0x3a344b1814f0922 0x1f7403e82f70866) (w 0x337c2c7859b112a 0x155416b8057196e 0x1244e589af1506 0x8c6c584bf1116)) (q (w 0x17f44ec801d0c82 0x3a32024ce8f00c2 0x14d438a8417075e 0x272c3ce836b0aaa) (w 0x13e426b82cb19aa 0x224c02484e109c6 0x8c6c589d90a32 0x1d1c28a801d0c82))))) (q (q (q (q (w 0x25cc74780610bfa 0x1e5431a87ac803b 0xe7c2c980948093 0x2b9c25685ed13b2) (w 0x28429b40579b82 0x224c40b80e103b6 0x1a4a030c28b1d1a 0x335453c853914d6)) (q (w 0x11a41b582cb09d2 0x1c4c36584170dea 0x29aa037ce8d0e2a 0x70438388950d96) (w 0xfc41fd8699121e 0x3ec66a8a79003e 0x14d41b582cb09d2 0xc4c746889300de))) (q (q (w 0xa642c9848b1b82 0x9c06b800f0072 0x9343fd806105a6 0x256c10386570b02) (w 0x114c2b685150afe 0x1554252839f0952 0x8c6c58ae70b32 0x2a0c2b282030c46)) (q (w 0x26340d6805702ce 0x3a3c4b985fd003a 0x13a42138866803f 0x29e40ca806f0a76) (w 0x53c4cc80e103b6 0xa2c7468893102e 0x362c6e0831312b6 0x12942c9848b0046)))) (q (q (q (w 0xbe42fe8a830b32 0x9343fd85150e3a 0x2b9c17a8c590b02 0x1734102865703fe) (w 0x6b402b8167003e 0x3a3c4b9801d131a 0x224c13a8816804f 0x1fec01384331d1a)) (q (w 0x1c7462c8581049a 0xb5c10281ff05ea 0x195c573801f0b9a 0x2a0c24580231b16) (w 0x26340d6805702ce 0x3a3c4b985fd003a 0x360c0fd401f93b2 0x9e0a78e8d032a))) (q (q (w 0xa2c36083e512b5 0x3840138999066e 0xbd47468817029e 0x370418982d705f2) (w 0x2e146c584a50916 0x2b9c4ec85991506 0x744c68e8f0bfa 0x2aec2b6403992e6)) (q (w 0x2a0c5c284a50072 0x166400f85fd131a 0x3a3c4b98ae713b2 0x31404a401f803a) (w 0x7c0b382b10bda 0x37044c689d90b26 0x744b981ad15ce 0x7e04f801d9d1e)))))))) (q (q (q (q (q (q (q (w 0x2c003800d0da5 0x301c215842c800f 0xad420f8a490836 0x3c5fe86668073) (w 0x1ae447b86a305ae 0x118c63186e90dc6 0x3a3a02bc2d700e6 0x8bc1188061996e)) (q (w 0x204c14787ba80df 0x960128e8e80fb 0x256088811b0f29 0x299a04fc9c7105a) (w 0x73c192834900de 0x5c4591406f801e 0x19047468795041e 0x25474785f30866))) (q (q (w 0x138c26b8cd51b16 0xd1c17b82b30556 0x28626f84fd0642 0x17cc2198ad70559) (w 0x1f441640ab9b16 0x1dfc0b880ab112e 0xacc050879d1132 0xd1c16b82f70556)) (q (w 0x3c0898d8b0642 0x137c26b84fd19aa 0xa2c05540a189c6 0x20b403e810f112e) (w 0x299c44c864b05c2 0xd3c3bf8a4502e2 0x44c6c5879d1026 0xb842ac407d801e)))) (q (q (q (w 0xa2c4b786411012 0x362c15680ab0d16 0xb401d40ab801e 0x2ac746402d84fa) (w 0xee081800f0226 0x194027836d0289 0x22cc3d5878d119a 0xec3b581270fe6)) (q (w 0x1a34341898f12d2 0x40c15686890d16 0x1e404a8409005a 0x299c189864b0c9a) (w 0x50c22181f5148a 0x3c0898d8b097e 0x13ec66a80a100fa 0x134c27e84f900de))) (q (q (w 0x138c26f84d7099e 0x138c66a403b9d1e 0x1be2fe8a82809f 0x3a3444984931469) (w 0x3a3a03ecd8b003e 0x1cfa04ac9d90a0a 0x3a34449849301be 0x362c04f8095003e)) (q (w 0x138c01d810109be 0xee204804f09ae 0x20f204ac2e9003d 0x17dc52987ab02ea) (w 0xc4c3d486531b82 0x23dc01d8095066e 0x2a2c47086c10d16 0x40404f84df1b16))))) (q (q (q (q (w 0x1784747409589c6 0x3a340a780950143 0x17c0398040812b 0x110c11682310cae) (w 0x138c04a8cd48083 0x1d0c21282ec812b 0x263426f8593167e 0x109403c40ab8076)) (q (w 0x3c1188cb080f3 0x1fea05dc03b0caa 0xe1c00c825100fa 0x16644348365074a) (w 0x7fc105840913b2 0x5bc28185010412 0x138432b8349068a 0x110c32a8603009e))) (q (q (w 0x263426f85fd0176 0x6601d8095047a 0x5bc4ec886900f9 0x8143fd8409068e) (w 0x110c00c826b03fa 0x13c4c686550176 0x137c2fe803b047a 0x15241d54019812a)) (q (w 0x196449863700ca 0x14646a181e50a41 0x36e44c9407d8cae 0x1941b581ab180e) (w 0xab434689691126 0x2f840164065813e 0x5bc0818c070a26 0x19403e89d8805b)))) (q (q (q (w 0x1e42048113005a 0x6419286490886 0x263427085fd0c06 0x138c02784df1b16) (w 0xec04a823d001e 0x3c0df8dce8033 0x2634252806e80f3 0xdac449406f8076)) (q (w 0x27c24581131326 0x118403240bb9b16 0x10cc2f9829b017a 0x263c449836b08d6) (w 0x44c00782ad0d16 0x1e428d80ab0176 0x373c271804f1b16 0x263426f8019001e))) (q (q (w 0x19601d8095047a 0x32343fd80571125 0xfec08184710852 0x138c6c586570a26) (w 0x15e26f816f0886 0xa6c054800900b5 0x9f421485f30412 0x13fc016810308a6)) (q (w 0x166428c858100ae 0x193c02784e30156 0x2e7c221800f1b9e 0x8f44c684df0032) (w 0x1940b7803b012a 0x15e13f85d08013 0x2403287250059 0x137c00c8b9f0886)))))) (q (q (q (q (q (w 0xec04a823d131a 0x10ac081402d89c6 0x2428d802d00ae 0x110c0078dcf09c6) (w 0x263426f8019173e 0x19401d8095047a 0x132c13e81028013 0x138c032816f0012)) (q (w 0x137c00c8b9f0886 0xec04a823d131a 0x2674784e10596 0xca432982b90299) (w 0x69c6f98055069e 0x5843fd875d00be 0x211c0bd853f057e 0x3340928813001e))) (q (q (w 0xec2708657021a 0x2427184df1b16 0x5346b1880a8033 0xacc15c8347007a) (w 0x12ba016c3290ca6 0xdc01687d9001e 0x37cc3fd402d931a 0x17c4058c7d0eaa)) (q (w 0x194c2218327006f 0xf6021898d173e 0x3c02ac32714cd 0xb40208b9480af) (w 0x17f402b8843006e 0x58c59c816f007a 0x37c00c85391516 0x362c4c684e10cae)))) (q (q (q (w 0x3a3c02184e309be 0x66027803b0012 0xc9c0d48dc100ad 0x62016c03b0086) (w 0x7c746817b077a 0x137c6c5803b029e 0x24747802d009e 0xec5cb89d88033)) (q (w 0x166403740378012 0x3a3201ec03b15ce 0x33540a7801f0b42 0x16642fb86550626) (w 0x23bc2718d8b0ede 0x263426f8443007a 0x24016803b0086 0x26545bb88928083))) (q (q (w 0x3a3452984930e62 0x137c6c584091c42 0x164c3a181cc809f 0xdf4186898480b7) (w 0x3354746814f02f6 0x13c2fb86530626 0x110c4ec803d11de 0xec021898d006e)) (q (w 0x641eb8009005a 0x13e27184df1b16 0x1fec1c8854500a1 0x21a40eb81e50406) (w 0x14645c4807d1b9e 0x16c204804f19aa 0x276401e88ef0082 0x10c01680370886))))) (q (q (q (q (w 0xec4c684e10cae 0x641eb82bd0012 0x6627184df1b16 0xbdc17885d50a25) (w 0x195432982050c42 0xc9c0d48349068e 0xb601d84e10ab6 0x14e200cc0191d1d)) (q (w 0x1ec2d583bd0976 0x5ec00e8cf3107a 0x1ddc6c5803b104a 0x643e6882d0f66) (w 0x15a00cc4e309be 0xd1c01686530566 0xec00c83270352 0x221440940098012))) (q (q (w 0xb615984968033 0x15d201bc0e51af9 0x13646e8403b99d2 0x1060c3879e807b) (w 0x321a027c38f077d 0x2d0c2af40518b62 0x3a3a032c5a90b26 0x16dc1bf406f8046)) (q (w 0x5bc0478a7880f3 0x3c0a7407d801e 0x95c0318016812b 0x5bc047893e80c7) (w 0x2204714408f801e 0x27ec1e440a98eba 0x2ee2dd8d9c8157 0x38ea05ec507003d)))) (q (q (q (w 0x27ec1a98a0f12aa 0xfc414b85e9082a 0x3c69a8b091592 0x16b42c985890b0a) (w 0x8740698dfc818b 0x32c11486968197 0x16245ac80c51706 0x2b3c4b985930b0a)) (q (w 0x3a3c2d6801d0006 0x32e4f48a56818b 0x2ebc0478d011625 0x25427085ad003a) (w 0x2e0c14b8b08811f 0x33c0478006819f 0x164c06283e30d7a 0x25cc02e801f017a))) (q (q (w 0x3a3c5678023012a 0x964339408f93b2 0x95405d87fa818b 0x1c044f385c9018a) (w 0x3dc4ef40bb89ee 0x7448184ab08a6 0x155c03c8892819f 0x2cf406740798aaa)) (q (w 0x1e41d540cf93b2 0x2ea03cc01f011e 0x7c34c8079091e 0x362c04a808f0756) (w 0xcd41fd80d580fa 0x1d341d540e3819e 0x1d0c329858f0626 0x201c0b785090c06))))))) (q (q (q (q (q (q (w 0x106c4bb812f1a16 0x33c04a80e309c2 0x3a3c1fd89d9011e 0x2ec2458334812b) (w 0xeac03e80d50d32 0x1e4007814f011e 0x24ba05dc9d9167a 0x33e1748493161e)) (q (w 0x24206acb3d13b1 0x18643fd873b11e6 0x123c74682e9019e 0x24b41fb8d8b0052) (w 0x1a64205863700fe 0x16cc05d80d500fa 0x53c00f808f0756 0x276404a8079001e))) (q (q (w 0x1fec12a8d9c8053 0x1cec365892f0676 0x1a646c5848f0c32 0x138401180bd00fa) (w 0x7c0a780790052 0x23c0078e8f0756 0x2ada014c9d90b66 0xa44b9407989ca)) (q (w 0x245c582402980ba 0xac42c0865080fb 0x7840068ddf0c0a 0x26cc10b82d505a2) (w 0x1fe4b9829913b2 0x7240e7801d01f9 0x3a3c14c807f043a 0x3203fc029037a)))) (q (q (q (w 0x26cc302808f9236 0xa644ec89730b36 0x7fc016800c8123 0x166c4d982d505a2) (w 0x27644b985b30b12 0xa403f86d30532 0x1c4c4b2862e812b 0x3ac34c85370476)) (q (w 0xb544cd8b3d03ae 0x7c4ec8029001e 0x362c04a84bf1126 0x2442f980c70882) (w 0x16242c983ab0aae 0x14544b9801f0b66 0xa644ec85191126 0x246014807f0da6))) (q (q (w 0xb440ff8b830605 0x25cc00e800f05aa 0x24414c89d90afe 0x23a048c0290da6) (w 0x2442c38ddf0b36 0x26cc4ec85b312e6 0xa403f86d30532 0x79c38e407f9d1e)) (q (w 0x7c406788930aaa 0x362c53c8e8d1a02 0x7427484e10046 0x53c00f89d91d1e) (w 0x3a32047c7fb001e 0x265423280918926 0x17bc6c5871f0866 0xd9c3018b5b0b8e))))) (q (q (q (q (w 0x2edc1fc83f507f6 0x164c1d58259011e 0x161401787fb0b1e 0x7c6ef86a51406) (w 0x25cc02e800f029e 0x27641db85b31d1e 0x2cf434c402f80fe 0x7c01480958576)) (q (w 0x3a3c01785190177 0x164c58940bd93b2 0x7041d580a9083a 0x3a3406f82e903e2) (w 0x16cc4b983d90ff6 0x1a6424784e919aa 0x3a3c0118d8b09c2 0xb5c4a340a9803e))) (q (q (w 0xeac14b855705a2 0x8c42c785930016 0x86c127858904aa 0x123c054808b0e9e) (w 0x8c34c8d8b0476 0x224c05e84e909c2 0x16cc1db802f0a32 0x7c0a7805d12e6)) (q (w 0x3c03f8e8f13b2 0x75c3868ccc8017 0x93c129851504aa 0x16cc045821b0d4a) (w 0xc24545402f8aae 0x1f41de807f905a 0x3a342fb86470382 0x1b4c06080c30be6)))) (q (q (q (w 0x2c014858f005e 0x362c66a8973003e 0x8ec0548e8f0046 0x53c27484e10d32) (w 0x1fa017c00f13b2 0xba40e0807d0b82 0x30c2f98e8d0bee 0x3c0a786d3184e)) (q (w 0x362c34c848f1d1e 0xedc5fc407f803e 0xa4017807f0117 0x3a3c01185b30016) (w 0x1a6411d80a919aa 0x27640a784e909c2 0x16cc045402f801e 0x34c302800c8117))) (q (q (w 0x309c06185f50be6 0x1ab42c9808b0da6 0x224c054802f0756 0x53c005801d0052) (w 0x2764747897300ba 0x3c27086990476 0x29fc66b400d89d2 0xe745ac8e4907c6)) (q (w 0x378428c85930da2 0x2d641db807e805f 0x3354011800b0052 0x3c27086990476) (w 0x3401783ab09d2 0x3a3c4ec805d12e6 0x15bc1f5407f803a 0x166c221808f03c2)))))) (q (q (q (q (q (w 0x378401783ab00fe 0x74011800d0a32 0x16cc747897300ba 0x28e4235400d93b2) (w 0x17bc12c84330b8a 0x21a42aa8d8b0ff6 0x1c741bd825f06ce 0x79c56e856f00a2)) (q (w 0x35c28c8de1000e 0x174007814f0016 0x166c2c785b31d1e 0x25cc4ec85930756) (w 0x276400f8029012a 0x12c2c44007801a 0x2ea017c5b3076e 0x18e2006c9d9001a))) (q (q (w 0x2d641db86d3184e 0x2764003800d0a32 0x1e00580291d1e 0x7ca005c1ed0075) (w 0x3600d82010576 0x196200dc311125d 0x92410e40238046 0xecc2ca82250bb6)) (q (w 0xa620785ad0e82 0x7ca01dc4e71871 0x2040cf82511182 0x12e002800f04e2) (w 0x362a028c92518c9 0x69c01c407f86d6 0x1794366843c8073 0xdac24784688103)))) (q (q (q (w 0x23e1e185908117 0x74a04ac2e10585 0xc405c40a98926 0x2162dd80848173) (w 0x2ee1ac859d0f21 0xe02028c0510289 0x16d44ec40bd8b62 0x30e19880268183)) (q (w 0x3a3a063c00f0cbd 0x37474640cf8e3a 0x10e4007830081a7 0x22ac0988d9081ab) (w 0x14e02988d481c7 0x25ca072c6330f39 0x30c3bc40eb8012 0x2426f821481db))) (q (q (w 0x3de4df8e8e81df 0x3a3a07cc6051d1d 0x17cc74740fb8be2 0x40628c8e8e81fb) (w 0x3a3a082c5e71d1d 0x10fc74741078c06 0x43e3a18e8e821b 0x3a3a088cb5b1d1d)) (q (w 0x2a7474741198fe2 0x4963d08e8e8237 0x3a3a093cde11d1d 0xeb4747412d9ad6) (w 0x50630d8e8e8267 0x3a3a08ac1151d1d 0x6b4747414386aa 0x16e02d8e8e828b))))) (q (q (q (q (w 0x3a3a0a3c23d1d1d 0x8c74740438086 0xf601e8e8e8047 0x3a3a0a4cd391d1d) (w 0x2fb474740bd817a 0x205c16f801e829b 0x304273865882a7 0x21c10d86808183)) (q (w 0x2262043c5b50006 0x58a0b2c88b091e 0xf440a54167933a 0x344c3d2414b86ca) (w 0x104c20f41758352 0x6a40ba84d109aa 0x1560d4805482eb 0x5fe34b80f713b1))) (q (q (w 0x5bc00486b3004d 0x62e13c829c830f 0x6360e8870513b1 0x9ec0c6418b8316) (w 0xe7c288418b8316 0xd920c6ccd70bbe 0x4dc3c3418f89a6 0x135c0c7896d0c7a)) (q (w 0x194408386b30316 0x5bc2cf81d10caa 0x10940c64137830e 0x167c0e881c9021e) (w 0xc94117802702de 0x4de00e8187026e 0x61e195859f00c1 0x189436483fb04c5)))) (q (q (q (w 0x16a40a782df0676 0x190416c831c8317 0x1b2c70182610676 0x175c2aa85370e2a) (w 0x30244e6887313f6 0x226445f88a70ed6 0x62c45987f310ae 0x1fec36880f70a2a)) (q (w 0x9ec1348e49074e 0x16a43828ddb04aa 0x73c15e864313b2 0x4dc11081d10392) (w 0x12fc01e8187026a 0x19442fb865509ae 0x35606a859f0656 0x18520c3c2bd0cc1))) (q (q (w 0x306c2aa82df0dde 0x4dc00f89d9029e 0x1b5c4ec418b830e 0x194422e818d89ba) (w 0x167c0c5822f0caa 0x32640bf418b81aa 0x335c1e684dd0232 0x2a8411789550392)) (q (w 0x1ff42cf864f01aa 0x46600e818b0bee 0x276208ac1150289 0x4540e8848108de) (w 0x16a431241458232 0x276400f814f02a6 0x17dc0c38137057a 0x167c0a2822f0ca2))))))))) (q (q (q (q (q (q (q (q (w 0x167c08781d1084a 0xe7c2ef41458232 0x8bc2128cdb19ae 0x7440e481450caa) (w 0x4542cf810f0012 0x61c0a741158232 0xcec33186d08233 0x39242aa88bf1812)) (q (w 0x11bc37c862504aa 0x7440e481cf0b52 0x4dc08c89d90b3e 0x289435687fb0bee) (w 0x194422e842512f2 0xc4c03081d10caa 0x23bc15e859f022a 0x4541898061030e))) (q (q (w 0x194422e818d0b3e 0x35408a83130caa 0x397450040618b3e 0x1ef206acc1b19be) (w 0x92015c02b054e 0x10208ac06f156e 0x34ec4244041832a 0x1dfa020c0ed0082)) (q (w 0x3b63ae879d030a 0x4663ce81771115 0xcda09bc4e71111 0x265c30c414585be) (w 0x5fe12d872082ef 0x5fa04dc0070135 0x1d7444a89ef0302 0x276403c809a82ff)))) (q (q (q (w 0x16cc4ec409b9616 0x17401c409b8136 0x61e02e83648073 0x25e20c5c05d1291) (w 0x174097418d80ba 0x63e02e8a48825f 0x2f320cac05d0849 0x1745cd419b80ba)) (q (w 0x69602e8b72833f 0x336a07fc05d01fd 0x1744fd41a780ba 0x6ae02e86de8353) (w 0x1b8206dc05d01b5 0x17447f41ad80ba 0x6c602e84d0835f 0x107a035c05d00d5))) (q (q (w 0x17472441b780ba 0x6fe02e8410837b 0x1e0a0e2c05d199d 0x17402341c980ba) (w 0x2ae02e80aa808f 0x52a0e5c05d0e09 0x1740ba414b80ba 0xd640d881a480bb)) (q (w 0x13c085417586be 0x72a027c3c10212 0xcec0a282550626 0x1bc56f41a585be) (w 0x283c1fd8afa8363 0x190441341cd8df2 0x1bc68541cf90ba 0x74e0758ade83a3))))) (q (q (q (q (w 0xe2097c12f03f1 0x1bc27541df89be 0x204c4f7898683c3 0x796547818e83c7) (w 0x5e445480391bd9 0xe63e5843b02fa 0x40406789f501f5 0xb0c14581d713b2)) (q (w 0x33e4b788f70582 0x57207dc10d0905 0x4360e78161023e 0x1fa2032c065167d) (w 0x47e0d981b91c5e 0x522023c065008d 0x134c287406583d6 0xea20a4c009036e))) (q (q (w 0x73c0004179839e 0x6de0e786648003 0x26aa0ebc1cf06ad 0x73c32d41e7839e) (w 0x7b60e78c0283d7 0x5a05bc1cf016d 0x73c1df4017839e 0x2d60e780b483df)) (q (w 0x18fa03ac1cf00e9 0x73c03141f1839e 0x13e0e7804e80c7 0x13ca079c0f31455) (w 0x19e437e81090276 0xdf45d1868b11c2 0x4ee0c182dd01ba 0x27a09ac13506f1)))) (q (q (q (w 0x138c46c409f82aa 0x73e00789f08307 0x1720f9c00912d9 0x94648405d89be) (w 0x4b6037812c83eb 0x79a0e3c00f038d 0xb042fc829103d6 0x1654017802883cf)) (q (w 0x13040f74029881e 0x13cc27b838f0022 0x19ec4b2810b0212 0xb0455380310d6e) (w 0xbe06e817d1522 0x13dc0088123009d 0x42c0ae895109e6 0x5f433d868f12ca))) (q (q (w 0x19d42f2401181ba 0x424056845101a2 0x2da027c2a302fa 0x54260838d03ce) (w 0x254427984f70246 0x19f4470870702ba 0xb0c151804f0cee 0x1ce435b89f70c32)) (q (w 0x5f406e802f0022 0x1c8c43940118932 0xbe3c98010802b 0x5ca027c17d19a9) (w 0x7d407e40ad8312 0x15c0e780f9005a 0x25cc056803b1566 0x273a016c04f02de)))))) (q (q (q (q (q (w 0x3a3400e802d00de 0x36c0f2402d8d32 0xb44b9806f00d6 0x1d4c0c28794809f) (w 0x4ac076864100af 0x18da035c04f1d1a 0x2b6746804f030a 0x126c0a586db00ad)) (q (w 0x940c18a750a1e 0x5a404480ad1d1a 0xb4027806b00de 0x5246f6405782de) (w 0x10340d78dec80d7 0x6bc024406b80d6 0x5240244089881a 0x5bc03581850112))) (q (q (w 0x126027802d1d1a 0x38c04b8b1b01e5 0x13c11c802d0092 0xc9c4b9404980ae) (w 0x12840c78175018e 0x1e9202bc23900de 0x12402e8057004a 0x13c016816f00de)) (q (w 0x12406087fa8093 0xb60ef802c8093 0x127c0c787bf151d 0x26dc3df404f80de) (w 0x13e037804f0a1a 0x15e037849f136d 0x1ae03781e50a19 0x1ac0c680e50071)))) (q (q (q (w 0x15c0b7804f02e2 0x3a34037802d0056 0x174012402d8092 0x12401687b90206) (w 0x15e0a38054809f 0xc8a02ec4a1001e 0x143402e80390c66 0xb408187b9009e)) (q (w 0x5bc0378e8d0092 0xe60d889d8805b 0x12631b8191029d 0x94412982050379) (w 0x1760ee8074809f 0x143c2868421031d 0x6bc012407580de 0x25cc024807509a6))) (q (q (w 0x9c016816f1d1a 0x1d84369402d805a 0x66403781370076 0x121c07f84888077) (w 0x2594336404980de 0x74680407587f6 0x1bc6c5408980de 0x2b628a8a28812f)) (q (w 0x14a060c0ef0111 0x22400480c10926 0x2240048a3b003a 0x14e1fd8b128013) (w 0x69458980750d91 0x78203ac6570b26 0x86407b4089800e 0x2f409681c50b36))))) (q (q (q (q (w 0x2f6001806f024e 0x7c00782e9029d 0x1fec03286d28183 0xeac48a801b0016) (w 0x40405e80470286 0x13a416589d90cae 0x5e425a8aa48017 0x11c589851507f6)) (q (w 0xdac6e383ab0b26 0x1f4c418800b1126 0x195c4ec86410596 0x3c060814f09d2) (w 0x24044801f012e 0x2f605a8a9680cb 0xeac2c98b1307f6 0x2c449836b1b8e))) (q (q (w 0x211c41682e913b2 0x195c03287e110ca 0x13a400f8097001e 0x25cc00480a10112) (w 0xc2409c80b88017 0x112420b8a8b02c2 0x185c03e85a70e76 0x1f5421981330bee)) (q (w 0x1a62032c0df05d2 0x3c013400b8016 0x4941ad811a80fb 0x226274806f0202) (w 0x192005c07d0015 0x240378cd50382 0x48408e805c80cb 0x32945688bbf0cba)))) (q (q (q (w 0x20b42e081e30aae 0x1d40e088950fc2 0x12cc4b9881719aa 0x78408983d900ca) (w 0x362c3ba801f0142 0x176004800b00de 0x345c44980cf0dfd 0x1d407083ab007e)) (q (w 0x13a41658973102e 0x243ba801f00ba 0x176037800b1b16 0x2b4414a830d1311) (w 0x33c4b5868b06ce 0xb8407086570202 0x1cec3ab873080cb 0x18413980d480eb))) (q (q (w 0x25e2ab83aa80fb 0x17dc2aa871700fa 0x12cc03a89fd0c32 0x33540e0882d00ca) (w 0x3844b9800900de 0x404610406585c2 0x22c1b3889300fb 0xb840708657052a)) (q (w 0x17941fe81d68117 0x149c4fe844f051a 0x424160866d09e6 0x19f435c86fd0e62) (w 0x22c37b89950526 0x19427482cb06d2 0x205c32180e105c2 0x17400f814f12e6))))))) (q (q (q (q (q (q (w 0x2c6c580a10012 0x1f202ec9d900de 0x14cc3d740658cae 0x1ef45688a7d0d16) (w 0x227c1b5886709d2 0x119c1b384bb00ca 0x190431982930152 0x384170888b07da)) (q (w 0x2402e88a7102a 0x1bc0058d8b0142 0x73404b889280bb 0x18642fb85550112) (w 0x265437e873113fa 0x25cc27482cb0116 0x2400f82e119aa 0x1bc0058d8b102e))) (q (q (w 0x1a644ec805d02fa 0x2600e8e8d01d6 0x1c2a005c9011115 0x342a02ec1d5036e) (w 0x443bb40658012 0x1f60048ade80df 0x19c2044c009159d 0x2762021c5510086)) (q (w 0x1943fd408b80fa 0x1fec0048d0e812f 0x6cc11f87ec8173 0x31e03e87868183) (w 0x1dda023c5a9008d 0x33e4148403027a 0x23a042c0090109 0xccc66685c9044e)))) (q (q (q (w 0x23e2ab82e305ce 0x279c6b0850b0c31 0xcdc36286c711ee 0x16a068c0090aae) (w 0x16a4011405b86c2 0x1c41440d593b2 0x26540d28b751012 0x18bc38386fd0d96)) (q (w 0x13b406a8d8b013a 0x224c00f897313b2 0x16c021409d8116 0x276404e882f09ae) (w 0x1c067404392e6 0x1ba04ec893003e 0x4d404e88090192 0x10c34987d31062))) (q (q (w 0x27c41684b70976 0x1ca2037c08b003e 0x20a43fd8dad00c6 0x20c44ec800703a2) (w 0x279c3fb40638fa6 0xcec06886c70626 0x1d4c13280630192 0x224c00f855703be)) (q (w 0x18e4b984d70116 0x9641f081f10dd1 0x1c68588290ff6 0x27600487d31062) (w 0x3240748cf30b55 0x18c6c5809d1012 0x1a4c037882f09ae 0x12dc25d84bd0086))))) (q (q (q (q (w 0x27c4b989d9105a 0x10e0458893003e 0x1c6a037c13d1d19 0x1c066809d8636) (w 0x35444a89d902aa 0x121a067c0090c82 0x1c2c24581d502a2 0x237c47b81ed0c32)) (q (w 0x1b0436280d701ce 0x640a98145130a 0x35444a8557019e 0x224c00f89390142) (w 0x1f84184830d0116 0x19a2067c0090c82 0x2c0b283fb016a 0x18dc12a8da51baa))) (q (q (w 0xdac6ff80730d56 0x1c64d80cd0ff6 0x1f84187830902aa 0x164c2d48d8b0c82) (w 0x2d6004897313b2 0x6470e81531309 0x33404e889481a3 0x33c0688007016a)) (q (w 0x10c320830d0612 0x22c0aa89d91126 0x1d6a021c0090142 0x164c5078655020a) (w 0xee413d8a56816b 0x101405d85db0c6e 0xaec57b800307f6 0x27642c985a9000e)))) (q (q (q (w 0x9403f40bb8012 0x2db42aa81a70a6a 0x43c0dd81ab033e 0x25a437e80bb105e) (w 0x1a2c34688e1147e 0x14543fd8e6f02be 0x16a42c980471936 0x20b441a883d02aa)) (q (w 0x24003882913b2 0x1b04047833880ff 0x5c2cb88e10e52 0x1fec737825902be) (w 0x1c03f88391a16 0x20f43e9883102aa 0x24e44ec8835107e 0x32540ae40178012))) (q (q (w 0x20240d286c111c2 0x13c409d801080ff 0x20f43e988310eee 0x23e205885e8023) (w 0x4640480111059 0x34c1be81d91745 0x1e543e988310eee 0x20bc2ab880900c6)) (q (w 0x276403f88390022 0x20d400b80c9107a 0x22c41f80a10086 0x11345de833a8023) (w 0x10dc47b86c10542 0xb6c074868b11c2 0x155c0088d8b15a2 0x2024064807f1072)))))) (q (q (q (q (q (w 0x20fc41a89d9002e 0x22c41887d3107a 0x6aa008c0430142 0x4440d480ab06e6) (w 0x5e00485ad0a36 0x2bbc06580030315 0x1e440c381bb078a 0x283c32a8b69020e)) (q (w 0x16a42c98047016a 0x18e00480251936 0x61a03fc3950f21 0xa41b9819b01f6) (w 0x242d680170092 0x164c03f86f8802f 0x1fe0e887fa8093 0x276403183ab0636))) (q (q (w 0x18e00382cb12e6 0x2ae02380ad0df1 0xfec055809d0755 0x1a3451f896918c6) (w 0x25cc4ec815f0d16 0x224c00382cb06d6 0x1cc38d409d8012 0xb2c0318d8b013a)) (q (w 0x1e00489d9000e 0x10da031c0750c31 0x205c0a9807714b6 0x22c00880070c82) (w 0x1e0a7833f0086 0x53c003817b1d19 0x72a008c01d000f 0x1d6c3688a010452)))) (q (q (q (w 0x1d608b88728087 0x59c0b1830b1269 0x2f744c8877c813b 0x38743ae8165027e) (w 0xc9c0118b631b16 0x25cc04f801f0aae 0x22c00788930756 0x190400e89d90b6a)) (q (w 0x66007800b0032 0x29a420580850c6d 0x2ab4554836707f6 0x8c6c58e1d02ca) (w 0x742da800f0756 0x190400c88131116 0x17200cc9d9001e 0x239c122405d8372))) (q (q (w 0xeac00f89ef0aae 0x39c0ac805d1126 0x1ad402e8d04810b 0x70c2ab82c500da) (w 0x224c1d5801f13de 0x474186830f010a 0x190431d85770242 0x1660078058810b)) (q (w 0x1b4034828d00b9 0x155c04e82c50a6e 0x224c1d5801f13de 0x574345896f147e) (w 0x15dc007808500b2 0x22c00c87fb13b2 0x3c40b86410c76 0x166045875e8033))))) (q (q (q (q (w 0x5bc51b83270055 0x5543a28bcf0057 0x640be81810c6a 0x1fec0e1876480d3) (w 0x3a4045815500d2 0x3c40b802d1b16 0xc3c186801902ae 0xac44d400b8016)) (q (w 0x5540c0817d0e8a 0x1cac01587b880d3 0x5fa015c15500d2 0xb46c580e90116) (w 0xac3fd800f102e 0x1a600c86410c6a 0xd9c23489d113a5 0xc9c01e81bf07ee))) (q (q (w 0x25cc00f811902ca 0x1cc3bd85b30756 0x1640ed809d00be 0x362c074817d00d2) (w 0x740078817005a 0x18d401587fb0016 0x244ec80190c82 0xf9c024400b8d32)) (q (w 0x242d48017090e 0x27bc039809c802f 0x6632088170596 0x2c015c08913b1) (w 0xf60078cac8017 0xa7c05b40498016 0x76c03682c50586 0x2f646c540318062)))) (q (q (q (w 0x13c4170802e80b3 0x20f43e988310eee 0x5740188160805f 0x20b2018c4170d72) (w 0x12400e882f005e 0x2e005800f1012 0x1a2c3bb896f0129 0x754384882d021a)) (q (w 0x76c01887150a6e 0x15dc0508d0b0ff6 0x155c00788090fa6 0xf441a801d107a) (w 0xbe004808b1072 0x1da018c1770151 0xb84031403d801e 0x5403a8a088093))) (q (q (w 0x56437886b10e6 0x3a34024849300b1 0x3c40b803d0b66 0x7c2ab802f0c82) (w 0x1261d5808b1126 0x1fec02a809f0031 0x3c0128d0b028e 0xf400e800b0116)) (q (w 0x66004864112e6 0x15600784d700ad 0x15404f80911325 0xb2c00c8d8b06d6) (w 0x224c4b9801f0092 0xbc00e8641007a 0x186200cc00b0116 0xd040a6402f85c2)))))))) (q (q (q (q (q (w 0x16c2ae8dd51186 0x205c4b9859300c2 0x64005800f0832 0x534461403d803a) (w 0x184023805b1cb6 0xf440b89730b26 0x7400c800b001e 0x76c32e8e8c8033)) (q (w 0x7c2ab80650ff6 0x362c04588930756 0x3c00c8817005a 0x6b40dd812e807b) (w 0x164c023c1f3021e 0x22c01e85a912e6 0x7400c816f0016 0x21c400400b93b2))) (q (q (w 0x244e74019817e 0x2e0058cd4807b 0x42416080af0101 0xfc74640498896) (w 0xf416583ab1126 0x2456f8699003e 0x15e4ec8009159e 0x15c02cc00f102d)) (q (w 0x17e1b580bc80af 0xb84070804913ed 0x17c0228785117e 0x237c47b8015023e) (w 0x1bfc33e86b9132a 0x340427b87070dfa 0xbc74640159b16 0xbc41e4045803e)))) (q (q (q (w 0x24244402f8eee 0x17e00483f68093 0x5aa030c0090a1d 0x240b640638012) (w 0x1a6004876080cb 0x132036c0090d21 0x243ed404d8012 0x1d6004812880e7)) (q (w 0x365203bc0091935 0x2400640818012 0x260048028801b 0x18dc2ab825b00cd) (w 0x76c1d582cb003e 0x1ac3fd83fb1126 0x4542d985b500c2 0xa600581a31362))) (q (q (w 0x6600c8b1b0d51 0xeac7468769003d 0x224c6c5806183b6 0x3c02a80190ff6) (w 0x66014800b0346 0x155c4ca87310089 0x7c1b584930152 0x362c1d582cb1d1a)) (q (w 0xa400c80459126 0x25cc00e89d900ae 0x2c0d180468053 0x2764023c5a90b26) (w 0x744b9802900ae 0x1560f487fa8053 0x1fea033c08d0ff5 0x8e4143406b8126))))) (q (q (q (w 0x22e62787fa810b 0x10a039c23900e5 0x1dc3fd40438472 0x23651b87fa80ef) (w 0x1fea040c0810ff5 0x21c3fd404b8096 0x13e02787fa810f 0x362a048c2390169)) (q (w 0xc9c0984093805a 0x12e040804b011a 0x1a6431b81931d19 0x28c043804b0103) (w 0x2c02b816f001e 0xeac3b48e8c8017 0x15c03080928097 0x2244b9800b1126))) (q (q (w 0x205c4ec807d13b2 0xa40e9800b801e 0x1f400c400f93b2 0x5bc00581c90aba) (w 0x1144ec8973001e 0x25ca007c029005a 0x1f4005800f008e 0x2e02c89d9003a)) (w 0x3e005800719a9 0x7dc2788733005d 0xcc82f0076 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,16644571167),(4,132506923425997),(5,193),(6,1035919732711039073),(7,2031774),(8,1572895),(10,185597556991179318878414477000828391047274208636100640),(11,5132063720829809803317731787399318),(12,5030592243828843637482955370586144),(13,279803768576604373966018437152),(14,249),(15,120),(16,31435871731116696058249230),(17,1949911),(18,14832820430),(19,15033958433),(21,241),(22,1761313),(24,299612924825390815511258259481),(27,11437373171306787553299),(28,1892567),(30,207),(31,299615645461932311582196629529),(32,123158188490785),(33,1139543212648316975),(36,118211594469526),(37,8854982147566184357926),(38,9150666050926625734753),(39,8781483443983997845550),(40,34155991682703462462791694),(41,4888650045269840278872400354279456),(42,100616522227758),(45,9335169526511544574121),(46,4206335084793312657414),(47,1071971074416623758),(49,87971601760398),(50,614090803336724210853124243600),(51,87420772081710),(52,87421711687819),(53,113810124955694),(54,824246703410520199),(55,36574175471427284195876896),(57,8486326520609804279855),(58,824246153520504977),(59,1974318),(60,15772344527),(61,136343804395577),(62,1925351),(63,15772344366),(64,15033565217),(65,644057631560024080),(66,1080969475564634159),(69,6789226065277897228334),(71,34155991763765507513384977),(72,9335137998014611349551),(73,704545),(75,1925166),(76,16107069552),(77,1695895),(80,115),(81,16040943662),(82,34155991682700714220716049),(88,8855365002463449587776),(92,1892398),(96,11142914320168420458531),(97,15032918049),(98,279805884528870633537433624608),(99,15503720512),(100,1116998272918437945),(108,1072111387911702669827462397966),(135,139104060448981),(158,299615645461932312132623532057),(160,127243907094936548807204902),(167,1572928),(169,12214345785),(173,1008923972396064826),(202,132506252378321),(205,1139543212648243404),(206,1013430875927601309),(207,9335137998015416770772),(210,792358098593123057195991621664),(227,1116993322700849286),(233,15772475617),(249,9335137998014946812064),(251,123155772055610),(253,123158187687969),(283,1080969473349263407),(357,1687630),(422,1071953479478657070),(453,1916952),(459,411078048925822023393198867443441444667426),(469,1966192),(511,13245271208861257801798),(697,1117020816129196200),(722,279794095989347741577211330592),(753,130568453148416927244681254),(792,1917053),(795,1179664),(823,3547439),(842,108202661326189092844003375),(844,1835104),(846,827043686533867342118183862342),(848,7932924198398517723281),(856,3383607),(860,3547447),(869,3547457),(874,299615645461887267888804659225),(876,36572404367797585294180384),(883,3514703),(897,36573843362462369485094944),(907,76473228853040000707387482),(953,12282405043),(977,8486466157489234174016),(1035,1490998),(1037,15704965174),(1053,927820694115704847),(1073,85771571175457),(1097,1884262),(1106,85766269517857),(1116,15705358438),(1135,3383655),(1140,9150621011627119288416),(1155,3383599),(1164,36573843430029008950460454),(1171,11142297321521979711530),(1175,11806425149669892284448),(1193,85767947296801),(1202,3514721),(1209,252),(1210,716158662817660986),(1240,15973753047),(1257,13208413754460270542886),(1260,234),(1261,1657439569421598768),(1267,3481969),(1271,1035927975893524519),(1279,13208332681418425950255),(1317,1013397337668722827),(1333,11806425149670160719904),(1407,279805884750272098667825020966),(1417,4888650045273050160963861810184224),(1515,12987052816778589241376),(1642,1294366),(1659,136354474958935),(1664,136354475982937),(1675,12987016787981637378080),(1718,13208413754460270772262),(1722,15705161806),(1733,1753174),(1750,13577312602188029632529),(1763,299615645461932311582263738393),(1814,113643491624268673533354039),(1840,16644915320),(1862,24)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2395568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xd340cc800d014d 0x2f5c12a81f707f6 0x1b2c4b2833b09e6 0x56c716873b0e72) (w 0x23c3a980191b16 0x324412882f0b66 0x20f42ab800b057a 0x7ec007806b106a)) (q (w 0x504362400d8016 0xaf40648825125e 0x76c41e85570016 0x279c4ed805e8033) (w 0x20c48c873706ce 0x24c0cb815b1c5a 0x76c12c8019005a 0x20940648557001a))) (q (q (w 0x20bc41a8839107a 0xf640058007057a 0x2c0a740078b66 0xb0406b8062801b) (w 0x1cec3ce86b90332 0x38b418b83050c6e 0xb7c2ab8703011e 0x224c44a848f0c82)) (q (w 0x1c32080791b16 0x1a64007806b001a 0x502013c00b004e 0xaf44f788930aae) (w 0xeac16f892f0d8a 0x9c00680070c82 0x1e00f800d0186 0x214c421803f0ef1)))) (q (q (q (w 0x9e005884f1092 0x3a3200ac07f0029 0xb7c16588931b8e 0xc2014c007004e) (w 0xdac43c87811a02 0x219c474802310f2 0x9c16f8029113e 0x8e1d580070146)) (q (w 0x8e01180c30019 0x229c43984030029 0x2840038641119a 0x30c011883d057a) (w 0x56005802310ae 0x64493830b0b49 0x1b04483825903b6 0xeac00a8893125e))) (q (q (w 0x1b7200cc00d05be 0x1b9c34e80370002 0x1c5438983ff0d72 0x274c320803500e2) (w 0x155c0ed8aff0042 0x214c05888430f46 0x20943eb884f1092 0xb404980c30016)) (q (w 0x15dc00380150032 0x14c5eb4001803e 0x1dc0004007891e 0x66c04d8016802b) (w 0x1c34c40098012 0x16a42c980091b16 0x694364896505be 0x122004c001001a))))) (q (q (q (q (w 0x244161836701ae 0x224c01281db13fe 0x5400080430a2a 0x227c34a8866802f) (w 0x2400b8d8b000e 0x1b2435888df12ca 0x16a40d282df0d82 0x5402185150b26)) (q (w 0x30c00f800d0002 0x292000c973001a 0x20e441487530aae 0x1746b64007906a) (w 0x4c01980b31072 0x1b6412182c30616 0x1ac448381db124e 0xb7c19d86c111be))) (q (q (w 0x24bc36585e28013 0xeaa009c0990aae 0x76c009800904b2 0x224c00682df0aee) (w 0x26c46c54009812e 0x6545898e8d0926 0x164c0a78153021e 0xaf400580090b52)) (q (w 0x67a004c9730002 0x16c0f9810f0ae6 0x76c02540138b26 0x2404b80931126) (w 0x240b780010026 0x1f400e801f12e6 0x260da80c08003 0x672000c00113b1)))) (q (q (q (w 0x5bc431806509ae 0x6443c74013805a 0x440b40158eda 0x664ba88a4802f) (w 0x46005801119a9 0x8600080971035 0x3984201813d0715 0x28c01e8d751172)) (q (w 0x22c16a8773009e 0x1402a80f100ce 0x34008804d0006 0xe00e80b90042) (w 0x224c00f840300dd 0x16006803d0596 0x31c00240218072 0xf46ba40238016))) (q (q (w 0xc1c1cb402580fa 0x29ac00482a5062a 0x1c1c29186cb0cde 0x6c68b80c500f6) (w 0x4012840319ee 0x846c580050a62 0x74001802304b2 0x1a001c6990756)) (q (w 0x1601e883d00f6 0x3a32003c09713b1 0x362c449801f0daa 0x68403986a10756) (w 0x1c00b8011001a 0x36439440038006 0x18dc38b883b1b5a 0x224c320801f12e6)))))) (q (q (q (w 0x8dc07a89d90596 0x4401e800b010a 0x2600b8005000e 0xdac2ab883b00a1) (w 0x224c320801f0c6e 0x140048d8b0596 0x2c0038237007a 0x7400680030756)) (q (w 0x1a62001c9d900fa 0x3c0b7806d009a 0x160008003102e 0x14004c0810005) (w 0x643208952800b 0x1cc0e38a4b00d2 0xc40b816f00da 0x14003800d0002))) (q (q (w 0xf40094007801e 0x1c4b98003001a 0x71a002c00f000a 0x102003c07500d2) (w 0x5bc03680070016 0x40018817001e 0x64ec800503a6 0x74c31840078012)) (q (w 0x1c0068013002a 0xf400780050002 0x15801d0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h61 h76 h93 h95 h97 h109 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2395568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),Z2016,Z2995⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,Z1227,(R Z2217 u123 123),Z3449⟩,⟨Z569,(R Z1445 u76 76),Z2468,Z3761⟩,⟨Z786,(R Z1794 u97 97),Z2733,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2052,Z3113⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R u18 Z1293 18),Z2255,Z3505⟩,⟨Z632,Z1539,(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z812,(R u98 Z1840 98),Z2795,Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4065,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2106,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3614⟩,⟨Z701,Z1646,Z2627,Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2878,Z3975⟩⟩,⟨⟨⟨Z307,Z4101,Z307,Z307⟩,Z1199,Z2166,Z3321⟩,⟨Z522,Z1404,(R u127 Z2416 127),Z3680⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1740 98),Z2680,Z3911⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),Z2912,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),Z2029,Z3004⟩,⟨⟨Z341,Z4123,Z341,Z341⟩,Z1233,(R Z2222 u123 123),Z3462⟩,⟨Z588,(R u61 Z1457 61),Z2476,Z3773⟩,⟨Z790,Z1799,(R Z2750 u125 125),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4053 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2056,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R u18 Z1306 18),(R Z2271 u76 76),Z3542⟩,⟨Z645,Z1545,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨Z819,Z1854,(R u127 Z2834 127),Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,(R u34 Z2122 34),Z3221⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1370,Z2344,Z3618⟩,⟨Z717,(R (R Z1656 u95 95) u128 128),Z2639,Z3897⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z314,Z4107,Z314,Z314⟩,Z1212,(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨Z531,Z1413,(R u127 Z2428 127),Z3688⟩,⟨(R Z774 u95 95),Z1751,Z2691,Z3915⟩,⟨Z960,Z1993,Z2947,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4039,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,Z2041,Z3071⟩,⟨⟨Z345,(R Z4127 u109 109),Z345,Z345⟩,Z1251,Z2230,Z3467⟩,⟨Z622,(R Z1468 u31 31),(R Z2486 u128 128),Z3789⟩,⟨Z794,(R u98 Z1826 98),Z2778,Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4057 u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2060,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),(R Z2275 u76 76),Z3572⟩,⟨(R (R Z669 u93 93) u109 109),Z1606,Z2594,Z3858⟩,⟨(R Z826 u76 76),Z1877,(R u127 Z2843 127),Z3964⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,(R Z1180 u95 95),(R u34 Z2137 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4165,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1390 u95 95) u123 123),Z2368,Z3635⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),Z3901⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z2897,Z3984⟩⟩,⟨⟨⟨Z319,Z4111,Z319,Z319⟩,Z1216,Z2200,Z3385⟩,⟨Z555,Z1425,(R Z2457 u47 47),Z3719⟩,⟨Z778,Z1770,Z2696,(R Z3919 u76 76)⟩,⟨Z966,Z2006,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1059,Z2045,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z350,(R Z4131 u109 109),Z350,Z350⟩,Z1277,Z2242,Z3495⟩,⟨Z627,Z1512,Z2525,Z3813⟩,⟨Z805,(R u98 Z1836 98),Z2787,Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4061 u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2076,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R u61 Z2293 61),Z3579⟩,⟨Z681,(R (R Z1630 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u109 109),(R u127 Z2850 127),Z3970⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4078,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z513,Z1395,Z2374,Z3661⟩,⟨Z735,(R u98 Z1735 98),Z2655,Z3906⟩,⟨Z926,Z1958,(R Z2907 u128 128),Z3988⟩⟩,⟨⟨⟨Z329,Z4115,Z329,Z329⟩,Z1223,Z2207,Z3434⟩,⟨(R Z559 u76 76),Z1438,Z2462,Z3745⟩,⟨Z782,Z1781,Z2727,(R Z3925 u76 76)⟩,⟨(R u18 Z972 18),Z2010,Z2968,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4025,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z2019,Z2997⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,Z1228,(R Z2219 u123 123),Z3452⟩,⟨Z573,(R Z1446 u76 76),Z2470,Z3762⟩,⟨Z787,(R Z1795 u97 97),Z2745,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2053,Z3117⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,(R u18 Z1297 18),Z2257,Z3536⟩,⟨Z633,Z1540,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z813,(R u98 Z1841 98),Z2799,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4067,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3177⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3615⟩,⟨Z707,Z1649,Z2630,Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨Z308,Z4103,Z308,Z308⟩,Z1200,Z2170,Z3325⟩,⟨Z524,Z1407,(R u127 Z2418 127),Z3683⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1742 98),Z2681,Z3912⟩,⟨Z949,Z1986,(R u61 Z2917 61),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),Z2031,Z3013⟩,⟨⟨Z342,(R Z4124 u109 109),Z342,Z342⟩,Z1235,Z2223,Z3463⟩,⟨Z590,(R u61 Z1465 61),(R Z2482 u128 128),Z3774⟩,⟨Z791,(R u34 Z1800 34),(R Z2751 u125 125),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4054 u93 93),Z141,Z141⟩,(R u82 Z1107 82),Z2057,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1316 82),(R Z2272 u76 76),Z3543⟩,⟨Z646,Z1546,(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z823,Z1866,(R u127 Z2837 127),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4071,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),(R u34 Z2125 34),Z3222⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,Z1375,Z2345,Z3619⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R Z2641 u123 123),Z3898⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z2889,Z3980⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,Z1213,(R (R Z2196 u47 47) u59 59),Z3335⟩,⟨Z550,Z1414,(R Z2430 u109 109),Z3704⟩,⟨(R Z775 u95 95),Z1763,Z2692,Z3916⟩,⟨Z961,Z2002,Z2948,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4040 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z2042,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z346,(R Z4128 u109 109),Z346,Z346⟩,Z1260,Z2233,Z3488⟩,⟨Z624,Z1500,(R Z2487 u128 128),Z3791⟩,⟨Z795,(R u98 Z1827 98),Z2781,Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4058 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4149,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R u61 Z2282 61),Z3575⟩,⟨(R (R Z670 u93 93) u109 109),Z1617,Z2604,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u127 Z2846 127),(R Z3965 u93 93)⟩⟩,⟨⟨⟨Z281,Z4075,Z281,Z281⟩,(R Z1181 u95 95),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4166,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R (R Z1392 u95 95) u123 123),Z2369,Z3639⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),(R Z3902 u93 93)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z2898,(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z320,Z4112,Z320,Z320⟩,Z1217,Z2201,Z3399⟩,⟨Z556,Z1427,(R (R Z2458 u47 47) u64 64),Z3721⟩,⟨Z779,Z1777,Z2697,(R Z3921 u76 76)⟩,⟨Z967,Z2007,(R (R Z2961 u123 123) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z2046,(R Z3097 u64 64)⟩,⟨⟨Z351,(R Z4132 u109 109),Z351,Z351⟩,(R Z1282 u93 93),Z2250,Z3496⟩,⟨Z628,Z1514,(R Z2537 u97 97),Z3817⟩,⟨Z806,(R u98 Z1837 98),Z2788,Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4062 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,Z2077,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1337,(R u61 Z2295 61),Z3591⟩,⟨Z690,(R (R Z1631 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u97 97) u109 109),(R u127 Z2852 127),(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4081,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R u98 Z2157 98),Z3317⟩,⟨Z517,Z1399,Z2375,Z3663⟩,⟨(R Z746 u47 47),(R u98 Z1736 98),Z2665,Z3907⟩,⟨Z935,(R (R Z1979 u47 47) u55 55),(R Z2909 u128 128),Z3994⟩⟩,⟨⟨⟨Z331,Z4116,Z331,Z331⟩,Z1224,Z2209,Z3437⟩,⟨(R Z560 u76 76),(R Z1441 u76 76),Z2463,Z3756⟩,⟨Z783,Z1789,Z2729,(R Z3928 u76 76)⟩,⟨(R u18 Z981 18),Z2011,Z2990,(R Z4018 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),Z2020,Z2998⟩,⟨⟨Z336,Z4121,Z336,Z336⟩,Z1231,(R Z2220 u123 123),Z3458⟩,⟨Z574,(R u61 Z1454 61),Z2472,Z3763⟩,⟨Z788,(R Z1796 u97 97),(R Z2747 u125 125),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4050 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2054,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,(R u18 Z1299 18),Z2261,Z3539⟩,⟨Z634,Z1541,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z817,Z1850,Z2802,Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4068,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2115 u97 97) u109 109),(R u61 Z3187 61)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3616⟩,⟨Z710,(R (R Z1654 u95 95) u128 128),Z2632,(R Z3895 u76 76)⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨Z309,(R Z4104 u109 109),Z309,Z309⟩,Z1202,(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨Z528,Z1410,(R u127 Z2425 127),Z3684⟩,⟨Z757,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3913⟩,⟨Z950,Z1988,(R u61 Z2919 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),Z2039,Z3015⟩,⟨⟨Z343,(R Z4125 u109 109),Z343,Z343⟩,Z1247,Z2228,Z3464⟩,⟨Z618,(R u61 Z1466 61),(R Z2484 u128 128),Z3784⟩,⟨Z792,(R u34 Z1811 34),(R Z2752 u125 125),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z186,(R (R Z4055 u93 93) u109 109),Z186,Z186⟩,(R u82 Z1109 82),Z2058,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1319 82),(R Z2273 u76 76),Z3560⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1547 u93 93),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R Z824 u76 76),Z1867,(R u127 Z2840 127),Z3960⟩⟩,⟨⟨⟨Z244,Z4072,Z244,Z244⟩,(R Z1177 u95 95),(R u34 Z2131 34),Z3223⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,Z1381,Z2354,Z3620⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),(R Z2642 u123 123),Z3899⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z2892,Z3982⟩⟩,⟨⟨⟨Z317,Z4109,Z317,Z317⟩,Z1214,Z2197,Z3337⟩,⟨Z551,Z1421,Z2435,Z3706⟩,⟨(R Z776 u95 95),Z1764,Z2693,Z3917⟩,⟨Z963,Z2003,Z2958,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z2043,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z348,(R Z4129 u109 109),Z348,Z348⟩,Z1264,Z2235,Z3491⟩,⟨Z625,Z1502,Z2488,Z3792⟩,⟨Z796,(R u98 Z1828 98),Z2782,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4059 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4150,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R u61 Z2284 61),Z3577⟩,⟨Z671,(R (R Z1628 u31 31) u64 64),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R u127 Z2847 127),Z3966⟩⟩,⟨⟨⟨Z287,Z4076,Z287,Z287⟩,Z1182,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4167,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R (R Z1393 u95 95) u123 123),Z2370,Z3641⟩,⟨Z724,(R u34 Z1723 34),Z2647,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z2901,(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z323,Z4113,Z323,Z323⟩,Z1218,Z2203,Z3418⟩,⟨Z557,Z1429,(R (R Z2459 u47 47) u64 64),Z3722⟩,⟨Z780,Z1778,Z2699,(R Z3923 u76 76)⟩,⟨Z970,Z2008,(R (R Z2964 u123 123) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u93 93),Z2047,Z3111⟩,⟨⟨Z378,Z4134,Z378,Z378⟩,(R Z1286 u93 93),Z2252,Z3498⟩,⟨Z630,Z1525,(R Z2538 u97 97),Z3823⟩,⟨Z807,(R u98 Z1838 98),Z2793,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4063 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,Z2089,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u61 Z2296 61),Z3602⟩,⟨Z694,Z1643,Z2621,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,Z2855,Z3972⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4083 u109 109),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1197,(R u98 Z2160 98),Z3318⟩,⟨Z518,Z1400,(R Z2377 u109 109),Z3665⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1737 98),Z2678,(R Z3908 u109 109)⟩,⟨Z937,(R (R Z1982 u47 47) u55 55),(R Z2910 u128 128),Z3995⟩⟩,⟨⟨⟨Z332,Z4117,Z332,Z332⟩,Z1225,Z2211,Z3439⟩,⟨(R Z561 u76 76),(R Z1443 u76 76),Z2465,Z3758⟩,⟨Z784,Z1790,Z2730,(R Z3929 u76 76)⟩,⟨(R u82 Z997 82),Z2013,Z2992,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z2021,Z3003⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,Z1232,(R Z2221 u123 123),Z3460⟩,⟨Z585,(R u61 Z1456 61),Z2474,Z3764⟩,⟨Z789,(R Z1798 u97 97),(R Z2748 u125 125),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4051 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2055,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R u18 Z1303 18),Z2266,Z3540⟩,⟨Z643,Z1542,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨Z818,Z1852,Z2804,Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4069 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2117,Z3220⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,Z2339,Z3617⟩,⟨Z713,(R (R Z1655 u95 95) u128 128),Z2633,Z3896⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨Z310,Z4105,Z310,Z310⟩,Z1210,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨Z529,Z1412,(R u127 Z2427 127),Z3686⟩,⟨(R Z773 u95 95),Z1746,Z2690,Z3914⟩,⟨Z952,Z1991,Z2946,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,Z2040,Z3017⟩,⟨⟨Z344,(R Z4126 u109 109),Z344,Z344⟩,Z1248,Z2229,Z3465⟩,⟨Z621,(R u61 Z1467 61),(R Z2485 u128 128),Z3787⟩,⟨Z793,(R u34 Z1812 34),Z2753,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4056 u93 93),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1113 82),Z2059,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),(R Z2274 u76 76),Z3561⟩,⟨(R (R Z668 u93 93) u109 109),(R Z1548 u93 93),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R Z825 u76 76),Z1868,(R u127 Z2841 127),Z3962⟩⟩,⟨⟨⟨Z249,Z4073,Z249,Z249⟩,(R Z1179 u95 95),(R u34 Z2135 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,(R (R Z1389 u95 95) u123 123),Z2367,Z3632⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3900⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z2895,Z3983⟩⟩,⟨⟨⟨Z318,Z4110,Z318,Z318⟩,Z1215,Z2198,Z3339⟩,⟨Z554,Z1424,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨Z777,Z1765,Z2695,(R Z3918 u76 76)⟩,⟨Z964,Z2005,(R (R Z2959 u123 123) u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,Z2044,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z349,(R Z4130 u109 109),Z349,Z349⟩,Z1265,Z2240,Z3493⟩,⟨Z626,Z1503,Z2513,Z3810⟩,⟨Z797,(R u98 Z1829 98),Z2783,Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4060 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),Z2068,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4152,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u61 Z2286 61),Z3578⟩,⟨Z677,(R (R Z1629 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R u127 Z2849 127),Z3969⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,Z1190,(R u98 Z2151 98),(R u127 Z3260 127)⟩,⟨Z512,Z1394,Z2371,Z3644⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),Z2652,Z3904⟩,⟨Z917,(R u98 Z1950 98),(R Z2906 u128 128),Z3987⟩⟩,⟨⟨⟨Z328,(R Z4114 u109 109),Z328,Z328⟩,Z1222,Z2205,Z3432⟩,⟨Z558,Z1433,(R (R Z2460 u47 47) u64 64),Z3724⟩,⟨Z781,Z1780,Z2700,(R (R Z3924 u76 76) u93 93)⟩,⟨(R u18 Z971 18),Z2009,Z2965,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1074 u93 93),Z2051,Z3112⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R u18 Z1290 18),Z2254,Z3500⟩,⟨Z631,Z1538,(R Z2539 u97 97),Z3826⟩,⟨Z811,(R u98 Z1839 98),Z2794,Z3952⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4064 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2093,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),Z2329,Z3613⟩,⟨Z695,Z1644,Z2623,Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z2859,Z3974⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,Z1198,(R u98 Z2163 98),Z3319⟩,⟨Z519,Z1401,(R u127 Z2414 127),Z3670⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1739 98),Z2679,Z3909⟩,⟨Z941,(R (R Z1983 u47 47) u55 55),(R Z2911 u128 128),Z3996⟩⟩,⟨⟨⟨Z333,Z4118,Z333,Z333⟩,Z1226,Z2214,Z3445⟩,⟨(R Z563 u76 76),(R Z1444 u76 76),Z2466,Z3760⟩,⟨Z785,Z1791,Z2732,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u82 Z998 82),Z2014,Z2994,Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
