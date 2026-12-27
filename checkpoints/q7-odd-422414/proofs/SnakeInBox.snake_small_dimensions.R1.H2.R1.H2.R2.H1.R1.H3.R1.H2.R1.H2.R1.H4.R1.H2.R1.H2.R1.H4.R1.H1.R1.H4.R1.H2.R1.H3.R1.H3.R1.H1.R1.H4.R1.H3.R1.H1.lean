import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133052584837166) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 15906513101) (lf 1024115)) (node (node (lf 87420906365067) (lf 138552827412566) (lf 87420906365067) (lf 87420906365067)) (lf 11879702695) (lf 7852433429) (lf 3277107)) (node (lf 100615582834835) (lf 828762948696850582) (lf 68725987057693) (lf 3375473)) (node (lf 846763051944411276) (lf 1441187618913386528) (lf 7181262891) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 53331750412365) (lf 16980541628)) (node (node (lf 97317584773263) (lf 16643981413) (lf 97317584773263) (lf 97317584773263)) (lf 132503030833297) (lf 972895731106496662) (lf 3506497)) (node (lf 101715094462613) (lf 136901614297257) (lf 860261) (lf 3187075)) (node (lf 18144022437905) (lf 56630687899719) (lf 1657386792259289136) (lf 10603724830))) (node (node (node (lf 110511187370119) (lf 14362001472) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 114912858284177) (lf 3293449)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3457359)) (node (lf 32437673615371) (lf 12685107355) (lf 127008828350631) (lf 123154966773776)) (node (lf 123705863954589) (lf 1035941177416278150) (lf 134156727894194) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 13825253454) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 12470512450370236071954) (lf 3178789)) (node (lf 117108525703317) (lf 16443187381) (lf 136903761928345) (lf 3473761)) (node (lf 1286173) (lf 139100906021037) (lf 136904835915977) (lf 10201096216)) (node (lf 1400995) (lf 15638143177) (lf 9298276040563618513076) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 12214337590) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 44535523106831) (lf 942139)) (node (node (lf 96216999387271) (lf 15033253984) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 16443449557) (lf 3359031)) (node (lf 100615582834823) (lf 35737953558553) (lf 1585320401323032608) (lf 3506545)) (node (lf 1288047087694594070) (lf 680003) (lf 62129722712109) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 2751782921) (lf 62127843434513) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 15435907174) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328720) (lf 1777753) (lf 3195205)) (node (lf 119309428072601) (lf 833265998702641304) (lf 1908965) (lf 3416479)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 132506990739632) (lf 123155906297886))) (node (node (node (lf 1138699) (lf 15435874368) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 132506252353741) (lf 3522833)) (node (lf 12013707411) (lf 4094107701) (lf 123709622509769) (lf 3162451)) (node (lf 10537361555) (lf 1548349) (lf 127558852591782) (lf 131951059927056)) (node (lf 88521223381137) (lf 7047028807) (lf 2007157) (lf 13825064995))) (node (node (node (lf 95118293082253) (lf 131955220676686) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 16309199059) (lf 3309861)) (node (lf 17044108140563) (lf 1499191) (lf 9150562459341049888920) (lf 3260771)) (node (lf 33537051025421) (lf 851282596235411612) (lf 136905372803241) (lf 10201374744)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 66527500640313) (lf 16912449571)))) (node (node (node (node (lf 89070240874630) (lf 123157516910646) (lf 89070240874630) (lf 89070240874630)) (lf 100616656707719) (lf 1504245711217672206) (lf 8389566557)) (node (node (lf 113810124955783) (lf 138553498501216) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605713) (lf 1761367) (lf 3522871)) (node (lf 118209782145171) (lf 35737953542169) (lf 15101264032) (lf 3342709)) (node (lf 10805829787) (lf 11953940565911115726914) (lf 139104127393965) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 3825541129) (lf 53331750363153) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945179827) (lf 66526963769431) (lf 3342661)) (node (lf 7969822186296669536392) (lf 1116994424494424216) (lf 57731273482311) (lf 86871082516496)) (node (lf 35736342732817) (lf 127008023060679) (lf 1990771) (lf 10604068894))) (node (node (node (lf 5033287691) (lf 16643981376) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 3244315)) (node (lf 14161207443) (lf 7852171285) (lf 119311441666201) (lf 3424599)) (node (lf 102815008776339) (lf 68723839311925) (lf 62129454243913) (lf 85772107743256)) (node (lf 725166411895472272) (lf 5973286921) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 918828892453707914) (lf 123159664394326) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218125) (lf 133605092909203) (lf 3326247)) (node (lf 30238650327059) (lf 1396146674501828630) (lf 1720522) (lf 3424615)) (node (lf 88521223397525) (lf 1499311) (lf 9150666052579048063144) (lf 131951596797976)) (node (lf 1417385) (lf 113263389532298) (lf 1693419987324829752) (lf 11677466670)))) (node (node (node (node (lf 2617319431) (lf 12214681654) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 114363102478478) (lf 8389369917)) (node (node (lf 82209907429036952849072140) (lf 16107044965) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 1540279456911376406) (lf 3375425)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 18144022470681) (lf 1745101) (lf 62129454063665) (lf 10940039198))) (node (node (node (lf 9740205152083657170950) (lf 136351925076026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 132505178595533) (lf 3482023)) (node (node (lf 3422724115) (lf 16912449642) (lf 3422724115) (lf 3422724115)) (lf 133602945163411) (lf 66526963769429) (lf 3342663)) (node (lf 17044376608787) (lf 4094124059) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 53328528744465) (lf 118211393151111) (lf 134706483716275) (lf 138549069316126))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 8265082710607389065360) (lf 3440927)) (node (lf 29139004497941) (lf 12148170901) (lf 136903762026649) (lf 3244381)) (node (lf 12550660251) (lf 95509714816837451367415836) (lf 108807751456828358694338600) (lf 95667712540696)) (node (lf 352291) (lf 15638012103) (lf 139104664576181) (lf 868387))) (node (node (node (lf 43433863553039) (lf 14362165334) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417126) (lf 7852433491) (lf 3457327)) (node (lf 47830836371463) (lf 12416639143) (lf 68725987057749) (lf 3309929)) (node (lf 103914654638229) (lf 35738222010417) (lf 7315742795) (lf 86871887822876)) (node (lf 1876141) (lf 7315628109) (lf 136905573990584) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351119769646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 14027432077) (lf 1024107)) (node (node (lf 96216999387275) (lf 15033213024) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 14564368595) (lf 3309875)) (node (lf 118207768879251) (lf 1515577) (lf 12839492372788570325020) (lf 3441009)) (node (lf 846764701413179532) (lf 1441187618644951072) (lf 13355929156955920744490) (lf 10469507100))) (node (node (node (lf 2617434119) (lf 12482773050) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 53331750412361) (lf 16980476092)) (node (node (lf 114910844559503) (lf 16644874360) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 118761685926038) (lf 3522881)) (node (lf 119307817394327) (lf 136901614297241) (lf 893029) (lf 3219847)) (node (lf 35736342749209) (lf 56630687948871) (lf 132507057856721) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 15033172032) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 132506252353743) (lf 3326217)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 123709622509781) (lf 3490127)) (node (lf 10404224881745549475850) (lf 103916399648923) (lf 127558852821190) (lf 15369109520)) (node (lf 88521357598865) (lf 1035945575462789254) (lf 134156727763122) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 15369617486) (lf 13624500363) (lf 13624500363)) (lf 4094009357) (lf 14430150867) (lf 3195173)) (node (lf 954862087250813074) (lf 12685058197) (lf 9150593986187843240136) (lf 3490145)) (node (lf 15944730714125) (lf 139100906021021) (lf 136904835915945) (lf 113259898847256)) (node (lf 1466531) (lf 8560262142083443769480) (lf 9150688575524852891828) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 1504246261309063238) (lf 876603)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 14564368533) (lf 3424567)) (node (lf 118207768879239) (lf 66524816023607) (lf 1585320401054597152) (lf 3539313)) (node (lf 1288047087694594062) (lf 811075) (lf 139104396091597) (lf 15369207836))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 3825606697) (lf 62128917192781) (lf 3195139)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026295952) (lf 53332287348821) (lf 3227973)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 1941733) (lf 3383707)) (node (lf 53330676293663) (lf 118211393167559) (lf 132506990543024) (lf 10604027934))) (node (node (node (lf 1812045835) (lf 868416) (lf 1812045835) (lf 1812045835)) (lf 58827026571307) (lf 123709085556881) (lf 3424537)) (node (lf 14161191059) (lf 7852204085) (lf 136904298930391) (lf 3277139)) (node (lf 102814874558603) (lf 35738222026805) (lf 127008761233574) (lf 133050571571216)) (node (lf 123705863938201) (lf 5973352521) (lf 66528306159669) (lf 13825761358))) (node (node (node (lf 112710479126669) (lf 133054732320846) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 14295916691) (lf 3326245)) (node (lf 30238650343447) (lf 31339772698647) (lf 9150593986187843141784) (lf 3309923)) (node (lf 51131384569877) (lf 1532087) (lf 132506789159081) (lf 15369175064)) (node (lf 1384611) (lf 13893214411) (lf 1693419988130267224) (lf 16912769148)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 114912858300559) (lf 8389566525)) (node (node (lf 113811198697607) (lf 15435874405) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446957) (lf 48934106488855) (lf 3244349)) (node (lf 118208171532423) (lf 66524816023605) (lf 15101198496) (lf 3252619)) (node (lf 10671579279) (lf 1679561) (lf 1080994217999302828) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 12483117114) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 62128917192721) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 16107044970) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213615283) (lf 53332287348761) (lf 3162439)) (node (lf 7969822190145161576584) (lf 1531963) (lf 57731273252903) (lf 10939924496)) (node (lf 53328528777233) (lf 118210990497927) (lf 7852679251) (lf 131951999451166))) (node (node (node (lf 2885902347) (lf 16912449600) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 132505178546321) (lf 3391773)) (node (lf 12013756563) (lf 93091568025198314593337364) (lf 136903762043033) (lf 3473751)) (node (lf 10671579283) (lf 35738221912093) (lf 66527500754985) (lf 86871619387416)) (node (lf 1008894837821505688) (lf 7047028745) (lf 136905641320661) (lf 15033720928))) (node (node (node (lf 1171471) (lf 14362124374) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 16309182611) (lf 3162411)) (node (lf 47830836371475) (lf 1396146674501730326) (lf 1720474) (lf 3457383)) (node (lf 103914654638235) (lf 1499295) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 1482921) (lf 1679437) (lf 136905641238745) (lf 113261375242286)))) (node (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 114363102445710) (lf 139104664527037)) (node (node (lf 82209907429036952849072136) (lf 16108003440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524526737) (lf 1540278906820018198) (lf 3408193)) (node (lf 1253401) (lf 101717107974297) (lf 126459139874978) (lf 3473785)) (node (lf 18144022470673) (lf 1876181) (lf 1657386792527921232) (lf 95668115193886))) (node (node (node (lf 84122371432583) (lf 138550948364346) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 114912858316945) (lf 3514795)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 53332287332377) (lf 3342667)) (node (lf 17044376608779) (lf 3959840795) (lf 1612345298024710182) (lf 9664200720)) (node (lf 53330676293657) (lf 127007486173319) (lf 134706483585203) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 16912449603) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 8855378520966094717072) (lf 3473695)) (node (lf 46731190542357) (lf 16443154611) (lf 136904298930377) (lf 3318163)) (node (lf 12550627475) (lf 103916399665309) (lf 136905372803303) (lf 100065759117336)) (node (lf 417827) (lf 14564335817) (lf 139104933028053) (lf 1335402))) (node (node (node (lf 25840603750411) (lf 131955757547606) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417102) (lf 7852466261) (lf 3506479)) (node (lf 47832447049751) (lf 12282388647) (lf 53332555767837) (lf 3342697)) (node (lf 720662262378037388) (lf 35737953509409) (lf 7315742763) (lf 10940022812)) (node (lf 1876149) (lf 14027432139) (lf 1121530463204868280) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 138550143057966) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 15906480269) (lf 1024059)) (node (node (lf 113809185431691) (lf 15369764960) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 16443416787) (lf 3326259)) (node (lf 87421443301511) (lf 35737953558581) (lf 1843297) (lf 3457393)) (node (lf 1302559) (lf 581699) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 62128917192783) (lf 139104597409980)) (node (node (lf 114910844559501) (lf 16912449637) (lf 114910844559501) (lf 114910844559501)) (lf 797232803100295312) (lf 118761685827734) (lf 3547567)) (node (lf 119307280490633) (lf 136901614280857) (lf 958565) (lf 3277179)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 132507057660081) (lf 113260301500446))) (node (node (node (lf 110512261243017) (lf 827456) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 123709085573265) (lf 3457297)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 136903762043093) (lf 3539279)) (node (lf 10671595675) (lf 12550824091) (lf 127558852821158) (lf 126453501706256)) (node (lf 123705863954585) (lf 1646665) (lf 1099011914909499570) (lf 524323))) (node (node (node (lf 1155085) (lf 126457662455886) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 133605092925651) (lf 3227941)) (node (lf 954862087519248530) (lf 16443220149) (lf 8265118743802991411352) (lf 3514795)) (node (lf 33537051025429) (lf 139100905971869) (lf 128108608430249) (lf 117657945423896)) (node (lf 1859747) (lf 1663051) (lf 9298276040562678857908) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 113261912113206) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 1504246261309063182) (lf 1702428836518248506)) (node (node (lf 113810124972175) (lf 133055940280416) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 16443416725) (lf 3473719)) (node (lf 118209782161559) (lf 66524279136297) (lf 15101264080) (lf 3277173)) (node (lf 1288047087694561294) (lf 696393) (lf 139104396091565) (lf 10469851164))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 3288670217) (lf 53331750395921) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 133056342933606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 66526426882133) (lf 3260741)) (node (lf 7969714099905612644488) (lf 1116994424628740248) (lf 2007269) (lf 83572547584016)) (node (lf 35736342732825) (lf 127007486189767) (lf 132506722107568) (lf 15369224222))) (node (node (node (lf 1812062219) (lf 16107044928) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 132505178579089) (lf 3490073)) (node (lf 10403111059) (lf 4094074901) (lf 123709622509721) (lf 3342675)) (node (lf 10537361547) (lf 35738222026781) (lf 1908841) (lf 136349106503696)) (node (lf 123705863938193) (lf 7047094345) (lf 66528305913909) (lf 14362001443))) (node (node (node (lf 918820095555379338) (lf 136353267253326) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 16309215443) (lf 3211559)) (node (lf 47830836387863) (lf 30239992635415) (lf 9150593986187708924056) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 1532079) (lf 136904835670185) (lf 126454038577176)) (node (lf 1417379) (lf 13758980235) (lf 1693419988130267192) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 15369420854) (lf 1006706695) (lf 1006706695)) (lf 127004935774343) (lf 114363102478534) (lf 8389501021)) (node (node (lf 113811198828687) (lf 868453) (lf 113811198828687) (lf 113811198828687)) (lf 35737416572945) (lf 1540279456911474758) (lf 3277117)) (node (lf 118209782145159) (lf 35737953443865) (lf 123709555343520) (lf 3375481)) (node (lf 720663361889681550) (lf 1745097) (lf 1135037413527748780) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 101553901283135817486237712) (lf 3350935)) (node (node (lf 1204243) (lf 16241279082) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 66526426882121) (lf 3211591)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 53330676293661) (lf 127007083520135) (lf 7852679219) (lf 133051511095326))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 783720904639398026) (lf 132506252353681) (lf 3359007)) (node (lf 14161240211) (lf 12416622771) (lf 136904298930389) (lf 3490135)) (node (lf 102815008776331) (lf 68723839311917) (lf 66528037642313) (lf 10200834072)) (node (lf 1008894837821505680) (lf 14027399367) (lf 136905641320629) (lf 1876131))) (node (node (node (lf 25840603766799) (lf 15369683030) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 1089988771796639890) (lf 3359023)) (node (lf 47832446984211) (lf 1396146124410372118) (lf 1654938) (lf 3539303)) (node (lf 86322065875085) (lf 1433759) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 1876137) (lf 6241787981) (lf 136905574121688) (lf 117659421818926)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 113813011087502) (lf 16980541676)) (node (node (lf 97316511015053) (lf 16241279077) (lf 97316511015053) (lf 97316511015053)) (lf 97318524493969) (lf 119311441748167) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 133056209641634) (lf 3506553)) (node (lf 35736342749213) (lf 125358554317000) (lf 1657386792527921200) (lf 100066161770526))) (node (node (node (lf 110510650499207) (lf 548928) (lf 110510650499207) (lf 110510650499207)) (lf 11879653513) (lf 123709085573321) (lf 3547567)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3359055)) (node (lf 32437673631771) (lf 3959775259) (lf 128108608643271) (lf 113259361976336)) (node (lf 53330676293649) (lf 127008023044231) (lf 133605898215603) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 3020251149) (lf 1728595) (lf 3490079)) (node (lf 86321931657363) (lf 12685090997) (lf 123709622395033) (lf 3375457)) (node (lf 12550627467) (lf 139100906021045) (lf 132506789404873) (lf 102264782405656)) (node (lf 811043) (lf 15638077641) (lf 139104933028021) (lf 16107044899))) (node (node (node (lf 25840603750407) (lf 133055269191766) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 5973385237) (lf 3522863)) (node (lf 47832446984199) (lf 12282388631) (lf 68725987057741) (lf 3539307)) (node (lf 846764701413228692) (lf 1441187618913452080) (lf 7181459531) (lf 95667980976156)) (node (lf 1026919682631073954) (lf 15906480331) (lf 136904768684216) (lf 11677810734))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 1695823) (lf 942187)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622125) (lf 14295916693) (lf 3424565)) (node (lf 118208171548823) (lf 35737953558569) (lf 1585320401323098144) (lf 3482023)) (node (lf 17044242358287) (lf 614467) (lf 68727060930667) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 53331750412305) (lf 3162371)) (node (node (lf 114910844690577) (lf 16913309820) (lf 114910844690577) (lf 114910844690577)) (lf 1080961229026328744) (lf 118211594469526) (lf 3178821)) (node (lf 119309428007061) (lf 136901614182553) (lf 1876195) (lf 3342715)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 132506990739664) (lf 117658348077086))) (node (node (node (lf 900812294115631238) (lf 1876032) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560118009301034123400) (lf 132505178595473) (lf 3490065)) (node (lf 10403094675) (lf 7852171315) (lf 119311441764505) (lf 3211601)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1044962122311188646) (lf 9664544784)) (node (lf 123705863954577) (lf 5436416071) (lf 133605831098546) (lf 1335360))) (node (node (node (lf 86321394720907) (lf 13825294414) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 118211795902611) (lf 3260709)) (node (lf 1237015) (lf 16443154581) (lf 9150593986187843240088) (lf 3539297)) (node (lf 51129237069845) (lf 139100905906333) (lf 136905372803273) (lf 123155503644696)) (node (lf 434211) (lf 58829174300683) (lf 2039929) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1504246261309030414) (lf 2072701)) (node (node (lf 113810124955787) (lf 136354475212896) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688721) (lf 1098997070630109332) (lf 3506487)) (node (lf 118208171532435) (lf 66524279136281) (lf 123709555343520) (lf 3309941)) (node (lf 1288046537603203086) (lf 696397) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 62128917192777) (lf 3285391)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3293509)) (node (lf 7969822190145161576596) (lf 1116994424628641944) (lf 1892455) (lf 85771570872336)) (node (lf 53328528777241) (lf 113812943986823) (lf 1085497268139327664) (lf 126454441230366))) (node (node (node (lf 2885804043) (lf 16241279040) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 132506252353737) (lf 3522841)) (node (lf 12013723795) (lf 7852236853) (lf 136903762043081) (lf 3359063)) (node (lf 12550643867) (lf 35738221977629) (lf 66528037642343) (lf 138548129792016)) (node (lf 123705863905425) (lf 7047159881) (lf 112434676543674628493180980) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 138552290541646) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 14430134419) (lf 3309863)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 14161633435) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 1532063) (lf 9150666052579048063176) (lf 10201415704)) (node (lf 1482915) (lf 13893197963) (lf 1693419988130136120) (lf 102266258800686)))) (node (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 936862535504150670) (lf 8389500989)) (node (node (lf 6420178585566483398790) (lf 1876074) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446953) (lf 1540279456911474710) (lf 3350935)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 1859683) (lf 3424633)) (node (lf 1318945) (lf 1876169) (lf 1974385) (lf 10603487262))) (node (node (node (lf 7305658333200028598407) (lf 133053390143546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 123709085573325) (lf 3449251)) (node (node (lf 1812111379) (lf 16643981418) (lf 1812111379) (lf 1812111379)) (lf 133603213631667) (lf 66526426882073) (lf 3293511)) (node (lf 1269787) (lf 4094124075) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 35736342700049) (lf 127008023109831) (lf 134706483716307) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 868419) (lf 9597722763) (lf 9597722763)) (lf 837765199679471754) (lf 8855446076609906966728) (lf 3408159)) (node (lf 14161436819) (lf 12685058227) (lf 123709622493337) (lf 3539287)) (node (lf 10671579275) (lf 68723839311901) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 319523) (lf 14564270279) (lf 139104664576213) (lf 15436374118))) (node (node (node (lf 43432789811215) (lf 126458199326806) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 6241820755) (lf 3440943)) (node (lf 30238650327047) (lf 12416639155) (lf 14094516378) (lf 3211625)) (node (lf 103914386186389) (lf 102266796621982) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 1482925) (lf 5436448781) (lf 136905574121656) (lf 123156980039726)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 1712209) (lf 139104597409980)) (node (node (lf 114908697059469) (lf 16242221170) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849681) (lf 118761685926086) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 827491) (lf 3539321)) (node (lf 53328528793629) (lf 1630279) (lf 1657386792527724592) (lf 102265185058846))) (node (node (node (lf 92919001325703) (lf 13825065024) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 132505178595529) (lf 3178761)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 53332287234073) (lf 3440975)) (node (lf 32437673615379) (lf 12685107379) (lf 128108608643239) (lf 117657408552976)) (node (lf 88521357631641) (lf 963883583378350214) (lf 134156727894226) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 47834460741651) (lf 3522847)) (node (lf 99516339658901) (lf 12416622741) (lf 136904298930329) (lf 3440993)) (node (lf 6862900449933387776138) (lf 103916399599773) (lf 132506789404841) (lf 10201071640)) (node (lf 1368227) (lf 14027399305) (lf 139104664330421) (lf 16107462768))) (node (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 7852499029) (lf 3162419)) (node (lf 87421443301523) (lf 12282290327) (lf 53332555702301) (lf 3285391)) (node (lf 846764701413228684) (lf 1441187618913452064) (lf 7181459499) (lf 100066027552796)) (node (lf 1368103) (lf 13758980237) (lf 1121530463204868280) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fda463c46d093d 0x1fc2464c741051e 0x1cea465c28f0532 0x232e4658735051a) (w 0xe72466c4250815 0x1d413d48cf87b6 0x1bbe39586ee91a3 0x1a6432ac72b0ca9)) (q (w 0x19da46ac18911a7 0x153c44748d78e32 0x1cac34c48d9910e 0x1a8e31e86a291b7) (w 0x19741c1863b0d41 0x237e38c871691bb 0xe0c2f688e18d3a 0x1c5c38c870291c7))) (q (q (w 0x17bc31e871e8e07 0x13441ce48e58cbe 0x239e395867489a3 0x634474c6550e29) (w 0x1c5c38c86de91d7 0x23be2f7850b11db 0x17aa478c1ab0a15 0x195436e48f38a9e)) (q (w 0x1c5247bc18d11eb 0x1c5c2f748f98e56 0x1bbc38a47178c6e 0x23f638c869c91f7) (w 0x23fe2f788e10705 0x19d2379c6390de5 0x23e4344467591b6 0x23e611c857691b7)))) (q (q (q (w 0x106a480c46d09e1 0xfec46749038056 0x1c02482c41b119f 0x11041ce49078e56) (w 0xf7c01b49098876 0x18f432f490b8826 0x191e37286468cbf 0xe0a486c20504f1)) (q (w 0x1c1c32d490f851a 0x42c25249118cf2 0x2416482841c9227 0x24560d581a70e81) (w 0xe0c28585e90b41 0x245e34c86dd0e02 0x24660f182bb0021 0xbba33fc7210cfd))) (q (q (w 0xf6c252491b8616 0x1c0c2ce491d87aa 0x24440c547038be2 0xcdc19c827f123f) (w 0x694075818c9243 0x249616a82bc9247 0x144c493c483119d 0x24a627a84f30a22)) (q (w 0x17f210cc2190a89 0x17442e1492b89a6 0xe04469818c925b 0x24c62b385f4925f) (w 0x4aa499c7cf0021 0x1b943714935863e 0x142449cc6a1126f 0x24f638386c09277))))) (q (q (q (q (w 0x1a2a361c6e50d85 0x23d428446378c6e 0x25063f58010927f 0x423e3c7c70021) (w 0x1f0c00847d38fa6 0x250e1db84148f87 0x135c1ce84370a25 0x13d24a2c51109ba)) (q (w 0x131c268494787d6 0x19e631c867889a3 0xe724a4c69f04fa 0x1f54008494b886e) (w 0x1cac34447d5873a 0x253647085ee8d13 0xbcc4a7c6890d31 0x254e31d868e92a3))) (q (q (w 0x18724aac65d05e6 0x233c4abc52b0a5a 0x1b424acc51309e2 0x256e32c86d18e32) (w 0x1cac367495d8932 0x19624afc7150d9f 0x100430e49618c6e 0xbd24b1c39d0bc6)) (q (w 0x424b2c65d12a6 0x18f433e47bf8f7e 0x1afa33ec27d0c7b 0xc2c43f49678da2) (w 0x207a4b4c841101e 0x25ae408880f0962 0x19724b6c6cf0db9 0x134c2fc463b8c76)))) (q (q (q (w 0x210c185888e8cbb 0x18bc340496f9022 0x7f2317c667055e 0xe423e7c8750f9e) (w 0x14b430f46a78d4e 0x1fac0fe49718a56 0x18d433547eb914e 0xfbc27a463583d2)) (q (w 0x25ce2e885f88cd7 0x25d6293852d0b81 0x128a4bbc9390701 0x17a429c497988de) (w 0x25f62e885c092f7 0x1af24bfc9490701 0x260636e872b8e56 0x260e458855b117d))) (q (q (w 0x196a4c2c5d10be9 0x26262078987927a 0x15224c5c58b0b55 0x83e107898d8abe) (w 0x1a2a4c7c6f30da5 0x26240c648d791ae 0x25a4c4c79b0fe6 0x264620d841500be)) (q (w 0x13c24c9c95d0319 0xd5c45c499587de 0x23740c649978f1a 0x1eee3dd80109333) (w 0x3923e5c7cb0021 0x14b42df42d985b2 0x24440c6499b8a4e 0x119c251499d84fa)))))) (q (q (q (q (q (w 0x77c1104467898e 0x8d411c85ac8443 0x16a41ee8574933f 0x14b42fb49a18b56) (w 0xf842d649a38a52 0x18e438249a587b6 0x1fd42588802934f 0x26ae1dd841a9353)) (q (w 0xcb619781f30659 0xcaa197c28b0705 0x87a4d6c1f103ee 0xee401b49af846e) (w 0x26ce231839c9363 0x16524dac41f0835 0x235c13f45958a56 0x1984390862691af))) (q (q (w 0x93c4dbc1e90006 0x13042f7424f8496 0x26ee24580e49373 0x26f645b830b1095) (w 0xe024dfc30b10a5 0xa4e0c27b0cea 0xf0a313c6290c4e 0xcc20d462987aa)) (q (w 0xbcc46d85f09387 0x10743148418938b 0x271e1a4837e8c53 0x2726184830b0ee9) (w 0x1fc210fc1df043d 0x13ca4e5c7ed0616 0x10fc1ce49cd82b2 0x274618785ee939f)))) (q (q (q (w 0x14ea4dcc30f1371 0x253c48d49d3840a 0x275e185838293ab 0x1af24ecc54f0be1) (w 0x241e2d086bd920e 0x187231cc6390d3d 0x8f44d849db8b92 0x18e438249dd846a)) (q (w 0x1c161a486208c73 0x10cc2d049df8b92 0x278e18587a093c3 0xbc24f2c4890bc5) (w 0x27a61bf89e7929e 0x13ca4f5c58513b5 0xb9430e49ed82b6 0x121423a49ef8c46))) (q (q (w 0x27ce21f841a93e3 0x188a2d2c5a50b25 0x15742d349f58b0a 0x1a2c47e837e93ef) (w 0x1b2639086c88d17 0x143247ec5c90bdd 0x2543dd49f98886 0x176c31040958122)) (q (w 0x1ffc145874893f7 0x27fe13a828d13fb 0x21424fec8cb13f9 0xeb420d4a01861e) (w 0xeac261839c9407 0xf02502c4a70946 0x281e25384a307ae 0x1bc2504c3ab0949))))) (q (q (q (q (w 0xedc20e46f18e32 0xc401a84a69417 0x283e1d58414941b 0x15d2493c9270949) (w 0x28462d385ab047e 0xe72509c4890739 0x129a50ac4c30992 0x136c1ce4a178772)) (q (w 0xcc60f883309433 0xaa250dc4b70bdd 0xca2154c2ab03e2 0xb5419442ab8476) (w 0x17e4121857285ab 0x10f44a545738bea 0x1d5e3ab80109297 0xe720f5c1eb0021))) (q (q (w 0xf741ce4a1d889e 0x288628b85c0943f 0x288e28983db0a21 0x146a512c4890c39) (w 0x25dc283451b8a4e 0x289e219850a92ef 0x128a514c6e50e11 0x13444894a2b88da)) (q (w 0x28b623484f29227 0x17d2517c4b30a0d 0x17e2518c56d099e 0x128a519c5f50486) (w 0xe0a51ac4a707ae 0x1cda51bc2f1129e 0x28ee3f68a3980ea 0x16d4317c62f03d1)))) (q (q (q (w 0x256c24b4a3d858e 0xd0c0af4a3f8312 0x3b40c44a4181a6 0xf741ea85489487) (w 0x1884137861c948b 0x13c403083f0948f 0x25840c64a4989e6 0xd5c1bf4a4b85e2)) (q (w 0xb6c2dd85e2949b 0x25364a6837e949f 0x143428881cd08b5 0x16b2528c399072a) (w 0x25b42854a538ab6 0xe7252bc49914ab 0x16b252cc4dd09ae 0x17c452dc2850a9a))) (q (q (w 0x286252ec3190706 0x112450e4a1989aa 0x23d647a850a943b 0x297e03b84270316) (w 0x2642530c3b7094d 0x1062531c41b005a 0x1b8a532c06100b6 0x10bc2cd46e39452)) (q (w 0xab42e145518aa2 0x299e0d587f09453 0x254e17889530da9 0x17245144a698932) (w 0xbc2514c5ef05e2 0x29b60c48a6b92c2 0x632537c1b50fe1 0x622538c49712b6))))))) (q (q (q (q (q (q (w 0x25740c44a7391ea 0x151253bc0fb14eb 0x142a53cc2130abe 0x6ec3f84a7b8846) (w 0x299e533879a94fb 0x17ba358c6b10721 0x168c2fa4a7f9396 0x1b5637286d49503)) (q (w 0x1e6c03b80fb1311 0x73c0e2841f0e6a 0x1fcc288850d032e 0x1a4635286909313) (w 0x1d62541ca5d0fe1 0xcc25149899312 0xbc20a4a85893e 0x3ec3cd4a878832))) (q (q (w 0x12a425b89889513 0x2a141e0849e9313 0x1cd4046879a8783 0x105454383c29517) (w 0x2a36212859e8787 0x1432547c4cb0ae5 0xff42784a918996 0x2a5607d81889527)) (q (w 0x1c3a54bc4010a19 0xe442e786af0db6 0x2a6e2a785349533 0x158c2a282370bf9) (w 0x1aae3558390953b 0x150c2a28035077d 0x2a861dd854a953f 0x23e62a188f90a95)))) (q (q (q (w 0x106a551c55b0be9 0x174430e4aa5805a 0x2aa60768758954f 0x1792357c6af0721) (w 0x2aae2df85c705b6 0xdfa556c8ed0bd5 0x6f45454aaf9396 0x196c0c54a8b8356)) (q (w 0x103c360c6c10e0e 0xdbc3cd4ab180ee 0x2ad607d82f09567 0x123a557caaf0fe1) (w 0x23841bf448f81c2 0x175c30e4ab78be2 0x2aee1db849e9573 0x125255ec55b0b4d))) (q (q (w 0xc644a64abf92be 0x2b0e03b818a9583 0xb62562c3090705 0x79428d40c98192) (w 0xb060f182c085b3 0x178a10ec1df0439 0x79428e451b8a5a 0xafe0f182be8a3b)) (q (w 0x178212ac1e104a9 0x78c15e45e18a5a 0x178e29685e4857b 0x164a12bc1e104ad) (w 0x14a42b845938a56 0x15be294856e8ae3 0x15d22bbc5290aed 0x78c49245758a52))))) (q (q (q (q (w 0x23e04780948bcb 0x279204ac1df135d 0x14b452749258a5a 0x155e2908556935f) (w 0xea22e7c5250b9d 0xe1c1f443a9870a 0x9460ec8250870f 0xaba1f4c5210ab1)) (q (w 0x75c10442af83b6 0x11861c484608413 0xe9a105c1d70415 0xe141d243a7870a) (w 0x7760ee8518874b 0x1692233c10308cd 0xebc48545198a56 0x16962928a3c8ab3))) (q (q (w 0x258a127c1d9049d 0x18c4001490b92ae 0x18ce31980028c63 0xa315c62b0005) (w 0x19840f440038c5a 0x198633181e88c5b 0x7a2331c66503d1 0x19a40f446658cce)) (q (w 0xb4e34382d283d3 0xe42333c6a90721 0x1c9430643918d5a 0x1836393860c8cd3) (w 0x192a329c7290ca5 0x1c64169464b8e32 0x1916383864485a7 0x1922326c6e50c99)))) (q (q (q (w 0x1a9432746498d4a 0x1a1e39086b28c9f 0x18aa339c7210ce5 0x1c8c330462b8e46) (w 0x199e39186668cc3 0x198a001c7130005 0x1c4c35546638e26 0x1aa637f86e88d4b)) (q (w 0xe42332c6ff0cc9 0x1b6c32043918dfe 0x1aae36d86b68c83 0x1aba318c6db0c61) (w 0x1a5c32146ad8db6 0x19c634b86708c87 0x18ca342c6970d09 0x77c00846338d2e))) (q (q (w 0x7be0f7801083bf 0x420f2c1e50021 0x78c00841e183c2 0x7b60f6801083c7) (w 0x4234bc7990021 0x1f8c00846af8fae 0x1ade3ef80108d67 0x4236dc77b0021)) (q (w 0x1f6c00846e58fce 0x4639980108dd3 0x7f2004c00903f9 0x3c0fe400d801a) (w 0x147c1c581dc801f 0x7f6293851c83bb 0x14621c5c485135d 0x76c2d245198802)))))) (q (q (q (q (q (w 0x147e0d48a5e8a3b 0x1ab22d2c98f0a69 0x23ca256c4b5095a 0x15d42d646ff957e) (w 0x15d62ca826d03e2 0x175c383c6031009 0xe7423485bf0e27 0x1c663fe82d90ff2)) (q (w 0x1c86006800903c5 0x167a391c6a30701 0x1a0a392c3810c72 0x2b043ac47278c62) (w 0x5cc0af81c50fe2 0x2aac31183490686 0x171c06987f91006 0x1ca60cb85bf0b92))) (q (q (w 0x12a439485d10e0d 0xff41fd85130a1a 0x13cc2df84f107da 0x1ca61cc87fd05b2) (w 0x13d2399c3ed09e9 0x125a3bdc3fb068a 0x7143cd80fb12a6 0x14344e584a909d2)) (q (w 0xadc3f6877b0a26 0x117438c8399055a 0x1dee401846d0fea 0xe8c3f689890dfd) (w 0x10dc3ff87f306d6 0x125a37fc7fb0892 0x3ec3ccc5ef12be 0x1e6c1b587ed1396)))) (q (q (q (w 0x143425484e9038a 0x17042e486ff0a26 0x11741cc82d90ef6 0x1c64394846d0fea) (w 0x182c3f746ff9006 0x1bfe3fe86ff0ef7 0xe8c0c88ab10f35 0x1cd427a87f3026e)) (q (w 0x107c22583fb086e 0x1fec288850d032e 0xbc418487f08faf 0x3bc24b86d70d22) (w 0x170415682b70fda 0x180c3f788050ba2 0x12a426f87590c16 0x11b43fa86ff0fae))) (q (q (w 0xb643fe872908ba 0xfac1e146ff8e32 0x12b625681e88e33 0x171a394c58b1421) (w 0x10423ebc5c1090a 0x62c3cd47db8d82 0x16b413685948fbf 0x1dec3fe47e38b4e)) (q (w 0x1c4c2e184f3068a 0x11a43fc839d0ffa 0x164a389c7f9073a 0x1f9e30e862104de) (w 0x63407c80f30c65 0x257e1aa863492a7 0x167a4b1c5d31545 0x7342894989934e))))) (q (q (q (q (w 0x9524d7c44b131f 0x23842f849e580ba 0x1534527c383147b 0x297e2d585a7050a) (w 0x3400780090f75 0xab422e85c2957f 0x1b06360840c9583 0x2882563c0730315)) (q (w 0x3ec4cc4a21855a 0x1fb44e5819d00ee 0x53c1b5879b0efa 0x232c3bd87f102b2) (w 0x11b43fa87350ffa 0x13c427a87ff0fe6 0x112c1fd8449086e 0x1ff2564c8030e26))) (q (q (w 0xff431147078e0e 0x157c13482a49597 0x162c2d385ab0c46 0x10342bc859e959b) (w 0x1a6439580770852 0x25a567c69f134e 0x251c20c8a8702ba 0xdac4e5409787d6)) (q (w 0x2b3c569c38315a3 0x1fbc04b87f3159f 0x2b343ff89fd0c16 0x73c3cd87350e0e) (w 0x1bfc3fe84e9038a 0x144c0cb88030732 0x1c4c56487f10a1a 0x44408a87ba812f)))) (q (q (q (w 0x17241a4894c8dff 0xff4383861d0c46 0x11b43ac84f10632 0x12a43f88097099a) (w 0x1c4c289850d032e 0x13ca04bcac91006 0xfec2784ac988ba 0x2b5e548846d15ab)) (q (w 0x1dea56cc0ed147d 0x1ff456c879b02b2 0x137c3ac8197026e 0x144c286845d0952) (w 0xff420084f109ea 0x2b5c3fa8707154e 0x23a04bc713012e 0xef4253471388e6))) (q (q (w 0x2b7626a896295b7 0x102a3ccc0ef0f31 0x188235ec59b0d7a 0xd8c3104adf890a) (w 0x2b8e07384a495c3 0x166a572c0ef092d 0x1e62573c61d0b0a 0x6845384799861e)) (q (w 0x17ba574c4b701da 0x1c54575c37f13be 0x1b5c36786a315db 0x198437b855695df) (w 0x2bce30387fc95e3 0x128c54280cd0f75 0x2bd627884f300c2 0x2b6432c85b30e2d)))))))) (q (q (q (q (q (q (q (w 0x1cc20e47179486 0x299454387ba95b3 0x1a6452e4af789de 0x2be632c865511be) (w 0x2bee0ab81530f75 0x13ca57ec5db0fcd 0x4dc27a4aff826e 0x2002581c3e51603)) (q (w 0x2c1604b8af395e6 0x13c2583c5db0c39 0x1682584c45d07ca 0x146a585c3830c72) (w 0xbc25342e585ca 0x18741728622961b 0x2c3e2eb85be85cb 0x187255fc7f9157d))) (q (q (w 0x41c2514b118b16 0x289651282e49627 0x2c561d8855d0a85 0x2c5e2d583dd0b51) (w 0x173a58cc2850705 0x16fa165c5f10596 0x84c2a44b1b88ca 0x2c6e2eb8b1a963b)) (q (w 0x1702165c2cb0bd5 0x82429d4b1f8bb2 0x14400e86329643 0x118200ec40f0816) (w 0x2c8e24a8499017a 0x2f4230801d0d99 0x140a05ec4950932 0x129a281c6a50db2)))) (q (q (q (w 0x1b661de86a58216 0x103c2058051070d 0x2c961ff80aa80a3 0x2bd256dc11515b5) (w 0x18d437d4af588da 0x28d417f8548964f 0x189a594c3b10aba 0x7435d4b2b8092)) (q (w 0x184c1bf401d80a2 0x2cb62e485c080a3 0x4140a280870329 0x6f43ac877d0e6a) (w 0x1e6c0cb8a7d036a 0xf642a24b2f8fe2 0xd043114b318a96 0x13c452483fd1667))) (q (q (w 0x180c402840709e6 0x2cd63fe860b0fde 0x2bba59bc0fb13d1 0x125c3f889cb0356) (w 0x1fb41b7879b01f6 0x26a43fa880306d6 0x182c3f78603100a 0x2cd659a845d0ffa)) (q (w 0x95259cc60b0ff9 0x2cf61338b3b80c6 0x171c59fc3430c45 0x42c25383bd05b2) (w 0xe641fe880509da 0x1ff452486030726 0x2ce43f7815b0f76 0x2bd427984f100c2))))) (q (q (q (q (w 0x14142038af308da 0x24fc0c44b35966a 0x13d406a8474927f 0x2d0650e85129673) (w 0x14425a1c3a30929 0x2c125a2cb410986 0x13d25a3c50d089e 0x288c5824b4987ca)) (q (w 0x1fda5a5cb350fee 0x2b4a5a6cb35160a 0x232c2cf870b0d46 0x1fbc0cb88030fe2) (w 0xfc427a4ad38c12 0x11d400580d5169f 0xe4c2038b519492 0x20025a9cb4d072a))) (q (q (w 0x2d2c172858515a6 0x2d1c3ff841f072a 0x2d4c264850d08a2 0x2cd43fb8b4d0e0e) (w 0x137455484969003 0x3140724aa98952 0x2afa062c133026a 0x277c1bf4ad386c2)) (q (w 0x1a8c38a8a8293bf 0x1e6c55486d70d9e 0x1fbc524845d06de 0x1fd43ac87fd0c16) (w 0x2d1c25484c909ba 0xe4c4018407089e 0x2cd43fb8801012e 0x1e6a541cb4b032e)))) (q (q (q (w 0x1fc4465836f159e 0x1cd43fe860b0fde 0x25c401850d08a2 0x65c59a87f71002) (w 0x2b3e54187ff1696 0x269c2f789eb0b3d 0xe0c34e869f11be 0x1fc446584290632)) (q (w 0x27ae0cb81c70e6a 0xdac4e58aef0fe1 0xe4c524845d1552 0x13243fa84a9032e) (w 0x1ff430587ef012e 0x13743ac89eb0f36 0x2a0c3ff8acf0952 0x25c3838803080e))) (q (q (w 0x2d2c59a87f71002 0x27ae31a87109003 0x15142a180350439 0x2a742fe82f91507) (w 0x159c1ce4aa98a8a 0x133c262839c959f 0x2cd62b08542898b 0x2a7e2a183d7153d)) (q (w 0x2d1e27084d90739 0x2d2e22e8aff1529 0x2afa59ccb3909e1 0x5242794b4d85ba) (w 0x2d562ad8aa896a7 0x2b9e2a685f315cd 0x2d5e2ee835d0c41 0x17f25acc3670c45)))))) (q (q (q (q (q (w 0x10c0994b5b8642 0x2c161ca8b0496bb 0x1fb25afc3fb1521 0xc84193875901de) (w 0xd941b38abe96c3 0x2d9620f85ac96c7 0x142a5b3c4730b8d 0x156c16c49399272)) (q (w 0x2dae075818896d3 0x2db62368a930989 0x1c2453789370a15 0x2d8c2128ae70efa) (w 0x12a42ad85630ffe 0x175415985c28e13 0x2db65b68aa695cf 0x1fb417880fb1565))) (q (q (w 0x2dbe18182ad056e 0x1b3c1788ac1092d 0x6ec1bf86990d12 0x2d8419087590fda) (w 0xb7455f87f1064e 0x9bc38485f70606 0x1fdc55386210692 0x2db43fa85d10952)) (q (w 0x1fe44008af30e0e 0x162c46687fe8e13 0x14d41ce857d154e 0x2dbc2fb854d07c2) (w 0x24f4379860b0fde 0x125436b86d30d22 0x16fc2e0845d0906 0x1c243fd82d90746)))) (q (q (q (w 0x17443fe8b6d0fea 0x2bcc3fc84a90e0e 0x2a2384c7f71002 0x6ac55947fb80d2) (w 0x2ace2c6861e919b 0x2a9a560c2dd15a5 0x11a4569c39d0b16 0x18841378b4c96c3)) (q (w 0x174451985f9154e 0x200457987090e0e 0x17d41ee850c8e13 0x25c26d87070ba2) (w 0x1c264008af30e12 0x150a400ca8b0fe1 0xf5c1e14a8b876e 0x23c3ef43c3882a))) (q (q (w 0xfac59c408f80e6 0x4dc57d87de969b 0x1cc24a845d09ee 0x105420c8a87073e) (w 0xee448184a48fbf 0xe542ed85729207 0x2bee242839c8ae7 0x2dbe04580850f75)) (q (w 0xe72572c4b315c9 0xe645a64b7195fa 0x2c1e583839c969b 0x254e0c5813b12a5) (w 0x125c24a8025074d 0x17602e8418804b 0x141a57bc0d515ed 0xa5c31a48ed91da))))) (q (q (q (q (w 0x2dd61c18b738526 0x1fc25bbc0fb0319 0xdcc5334b79919a 0x2dee016821c94cf) (w 0x2bda5bec46d0b7d 0xfbc4804b7f8802 0x1bfe38487f30dfe 0x1a4446f89cb1451)) (q (w 0x2a243f686e70dbe 0x246415b80910fda 0x29fa514c7090fe6 0x28a42e1836b0b92) (w 0x182c3f786df11be 0x15242a689e09453 0x2dbc01687351196 0xfbc51484730f76))) (q (q (w 0x1b9c32f87df0836 0x233437089a70d9e 0x1b7430587ef0fe2 0x1f7e38487f30ffa) (w 0x13ca466c54d0a91 0x44425149e181a6 0x174c2df4a2988e2 0x2a261fe85a694ff)) (q (w 0x2e0621c855b1286 0x1f8a4e7c439139d 0x2e0e1ce843f0ace 0x16fa507c43f141d) (w 0x8ec2d64b8588d2 0xe4c1cc84e2970f 0x2e2e1f084e29713 0x1f8a2bac3fd0ae9)))) (q (q (q (w 0x15d45084a899512 0x176415a85c28aeb 0x267c0168abf0f76 0x15742d385490b1a) (w 0x2e361b5877a856b 0x18842e2834309e5 0x2aba2e2c5d708d2 0x1ab43874aaf8692)) (q (w 0x2e46371850a971f 0x12c42854b938b36 0x2e5e1cf89b4972b 0x63424c850b00e6) (w 0x1c7432f86cf126e 0x13ca38ec71f0e2a 0x86c550446b88d6 0x2d4e2398b529543))) (q (q (w 0x2e6610d83bb0a91 0x10fc2ae8aa50a91 0x11a43dd839d0776 0x13d427983ef07d6) (w 0x34455d4b9b8ff2 0x29825cec3b7094a 0x142a5cfc0d5019a 0x162c1724aad955a)) (q (w 0xc9c2fe42e58732 0x2cd25d1c5631743 0x54c3cd4b35875a 0x1cc09b808f0316) (w 0x2e962db88f8811f 0x106c5d3c41f14e5 0x1eec089802b0f36 0xedc5308b9f01ce))))))) (q (q (q (q (q (q (w 0x23a44dc4ba9826e 0x1bfc3cd87ed0312 0x1eec253811301ce 0x13b42e480d30756) (w 0xb6458d85bf0b8e 0x4dc26887591752 0x2654279880307d6 0x11b42548b6d09e2)) (q (w 0x2bcc3fb87f915ea 0x1bfe38487f30e0e 0x164c4a38b7f1525 0x2a9c474c62104de) (w 0x23a430e4af58ba2 0x251c57b84f091d3 0x56c3bd4b7f87d6 0x1cd45b7847309e6))) (q (q (w 0xeb420d87df144e 0x1fdc3fc8b7f073a 0x2bcc3fe86ff0fea 0x1fba39ac7090fe6) (w 0x237c30585ef15a2 0x1cd420f850b0dbe 0x200c47485c90bae 0x1ff43fb87ff15ea)) (q (w 0x1c243f98af30e0e 0xeec10d898c8e6b 0xb5c3dd82bd157e 0x13cc2e1834101a6) (w 0x10fc57b47df932a 0x11a4239839d1736 0x18842c6858b0fbe 0xad23efc7f90c3a)))) (q (q (q (w 0x106c2a183ef0b6e 0xe741d6855d082a 0x273c2eb87f916fe 0x1fe439a87df0bae) (w 0x2bcc38487f30e0e 0x17445518af4856b 0x1fcc15a84a91352 0x2bcc38387f70e12)) (q (w 0xcfc3bd42b58dfe 0xb6431087fd0b82 0xad615a870715e6 0x1ff238ec0fb0e39) (w 0x1c742f74735971a 0x1fbc1b789cb0f36 0x1fdc39a87ed0c16 0x1fd43fe87090fe6))) (q (q (w 0x174440185c90dfe 0xad63838af3056a 0x10cc51386e30b41 0x1cd61d7841a8e3b) (w 0xc94560826f06d1 0x17e43ac862116c6 0x12cc2e88aa71466 0xad43fa84a91352)) (q (w 0x1fdc3838af30dfe 0x3fc1f787ba856b 0x5140ca8b2f09ea 0x65c3f883770356) (w 0x29f43ac8b7914ce 0x1fdc15a87090fe6 0x1fcc3fb82b51002 0xad4537877d0e12))))) (q (q (q (q (w 0x132c59c40ff8fee 0x1bfe2e48620856b 0x237c34c85ef155e 0x1e6a3bec6590caa) (w 0x23c0c684f30e26 0x1fb44e580ef0efa 0x144c0cb84a906d6 0x136c26487f51006)) (q (w 0x106c03984dd0eb2 0x1434579809707ae 0x3fc582894b0e0e 0x1dec3fc87090fe6) (w 0x17742fc408f8ffa 0x3fe0758a4a812f 0x162c30e85f30b4d 0x1be1ff806e8993))) (q (q (w 0x17ce01880d103bd 0x2062383c3b90949 0x14044bb47098c06 0xc6440f471386ae) (w 0x1a64395840e8eb3 0x1df6277841c8ef7 0xee425284831209 0x6c4404479b942e)) (q (w 0x181440347bb8efe 0x1fbe33a827a8fbf 0x1fc609f81410c65 0x1fce14382890c59) (w 0x7a23fbc44d1315 0x1efa3fcc2870512 0x1ff640a800f001a 0x1ff23ffc1d50255)))) (q (q (q (w 0x29640e847fd8012 0x122424185be9003 0xb5e16b86209007 0x13c2474c96d11e1) (w 0x264a4b6c4f501aa 0x27ac2e7498b81da 0x26064c0840c931b 0x139e273839509d5)) (q (w 0x1ff2165cb8f0595 0x111428944eb902a 0xd8c0a3817c8ffb 0xa342a78a4e828f) (w 0x17c447d85389327 0x9a413686228a73 0x22c04287be91f7 0x1efc48c8b669353))) (q (q (w 0xacc2ea85c09397 0x293e13485aa93d7 0x251c533c3ad0739 0xabc30285ce94df) (w 0x1a0e16386830e1e 0x29f61dc808b082d 0x2abe1dc808b0835 0x129255fc43f0829)) (q (w 0x2712560c49f0be6 0x150c2a5854d03fe 0x2bce1fd845895a3 0x106a4a8c9510705) (w 0x11bc5034927924e 0x2bd623685c6940f 0x11b42df82db0b8d 0x2c1612d89b695ef)))))) (q (q (q (q (q (w 0x11b457b82bd0b8d 0x25461848950965f 0x150c2a582390439 0x285c24184a496c7) (w 0x111c3a04b6f8772 0x2de6146828b1116 0x152a5bfc3e10a91 0xec41ce4b8d876e)) (q (w 0x2e6e1db8b62971f 0x81e1038203136d 0x18b25d4c28f0e71 0xa3456246738ce6) (w 0x282c4938a60958b 0x19d413c4927876e 0x1a6434482ee8ceb 0x28cc16e83289757))) (q (q (w 0xbc2a54bad8bf2 0x51427a4baf805a 0x2ece10288869763 0xe724f9c3af13e5) (w 0xf6420d4bb5945a 0x13ca3f1c43f0fc6 0x156c2a24adf95be 0x2ee604889aa976f)) (q (w 0x169a5ddc3ad16fd 0xcfc3104bbd8ace 0x2f06302886e977f 0x1cc2558c4291561) (w 0x1cf25e1c07900fe 0x2f0e5e187a500ea 0x16825e2c3a3081d 0x10945c94bc78852)))) (q (q (q (w 0x2ece5d988109727 0x260621289810a15 0x1cea5e4c0fb092d 0x2f2e42187a10352) (w 0x26625e6c5010a0d 0x3ec5254bcf81d6 0x2f4e212840c97a3 0x2f5641f807f0f41)) (q (w 0x227c00680090d65 0x3400487c297af 0x1a5a5ecc00f105e 0x3c3d68009001a) (w 0x10042ca4bdb8f5a 0x2f7e2d485ad17bb 0x2102476c8ed0bdd 0x17825f0c8490746))) (q (q (w 0x28742d645e18c46 0x2f96213850a97c7 0x20325f3c3fd1429 0x26ec0954be98746) (w 0x41401f89bb8266 0x128c542811697d7 0x112c228839c822f 0xf4400c803897db)) (q (w 0x6432081e88033 0x97604c809b04ba 0x1906042808b0d2d 0x16725f7c4250a11) (w 0xe25f8c28d0a9e 0x142c20783d10036 0x16a200dc4270136 0x163431143d18ab6))))) (q (q (q (q (w 0x2fd630487b497e7 0x57a5fbc60b0f61 0x2fe627884f300c2 0x187e2ee835d0c3d) (w 0x1ec42e886070f69 0x2e1a5feca3317f7 0x181c3d84b878ad2 0x300650e850c97ff)) (q (w 0x1a8449b8b650a15 0x1e843a981bb06fe 0xc0c193823b0692 0x12a42b485f70c42) (w 0x2ffe5ff87b496cb 0x13225b2cbfb16c9 0x2d943d48a190892 0x2d5c5ed8bfd0f5a))) (q (q (w 0x177416e86208993 0x1e7a5b2c5dd0bf2 0x13262648bf797ee 0x13ca5fdc4530739) (w 0xd943104bfd829e 0x278606b89e09807 0x1d723ccc4b70f31 0x1d6a602c839096e)) (q (w 0x15da603c81f096e 0x12dc3b34c0987ba 0x12cc4474c0b8962 0x1d92605cc0b0eea) (w 0x302c43f88710982 0x1d8c259885c9817 0x127c1ec83c0981b 0x2224259876e981f)))) (q (q (q (w 0x304e16c85c69823 0x2f0a023c3df008d 0x1f8a60ac44308aa 0x15a45ef47e38726) (w 0x2dae0cc8b6a982f 0x245439881bd0f51 0x30664fa859e922b 0x306e40d84251019)) (q (w 0x145260ec05900e1 0x1fc4064c1f942a 0x308e212850a9843 0x284a2efc5df0739) (w 0xf6c31186210802 0x30960a2817e9427 0x1ba28cc26d0a31 0x24545e5406f80b2))) (q (q (w 0x661148018922b 0x1c82114c08d0c81 0x16d43414641801e 0x1c8621f8bbc8d07) (w 0x15ca4cdc99b1555 0x6d438945738736 0x2aae0f98bea8e27 0x1c625dec1f1182d)) (q (w 0x75c10347198726 0xad626a82b4840f 0x2f62555c0071555 0x178c2e0482f905e) (w 0xac58645e38fae 0x14003815e961b 0x2f6601985489797 0x16a25f5c3e70c4d))))))))) (q (q (q (q (q (q (q (q (w 0x22c260bc5290a56 0x18a2613c86f0746 0x6bc3c14c2980c6 0x15145988576835f) (w 0x1cce3998bb48aef 0x38a593cb2707d1 0x2444f94c2b891a 0x22a42a788b6985b)) (q (w 0x7f42de84f6985f 0x1016202807089ef 0x17862c685e11565 0x9ca618c54d0a8d) (w 0x3c0f2406d80da 0x9ce2938009001a 0x1a52619c00f03bd 0x301c40746958cca))) (q (q (w 0x30de2a785ec986b 0x18ca61cc46d1509 0x13d261dc13b0272 0xe8c24d4c3d829e) (w 0x31061d78416987f 0x1e92621c41f081d 0xe8c05e4c458746 0x311e30187b0817b)) (q (w 0xc3c25b80ef1389 0xc741908272938b 0x3400486e89893 0x782625c897001e) (w 0x1f2a0f0c00f0012 0x218c007800d0012 0x2194102880c8f97 0x31362ad8a8290c7)))) (q (q (q (w 0x1b2627c5d10bed 0x181c419406d84ae 0x3ac3b242578c12 0x243e94c5181f6) (w 0x203a629c00d001e 0x3146628875b01da 0x2f5a629c88518a5 0x8144ce4bd7801e)) (q (w 0x207c10288ae98ab 0x316622385ac98af 0x231a62dc46d09e5 0x23da62ec3d507b6) (w 0x104262fcbef00fe 0x318e1d18c6180fe 0x2c12632c0fb05e5 0x319e13e8279009e))) (q (q (w 0x246c29b85c91441 0x237c31b86f10bda 0x288614683808a6f 0x31a618481a306fd) (w 0x2662635c07f1339 0x1c42636c28b00ea 0x14a42fa46858d0a 0x232c4264c6f8a5a)) (q (w 0x8ec15348cb93fe 0xc9419387ca93ff 0xc244f38ac498e3 0x2b1606784a293cf) (w 0xcc2639c48909d1 0x1d43d3433183ee 0xd461a8895e98eb 0x9424afc6031101))))) (q (q (q (q (w 0x13e4358404f809e 0x13c13e425189fa 0x12f453d404f84f2 0x29ee301887889f3) (w 0x27b263bc0730835 0x22c4d54c7988e6 0x31f64e78a8698f7 0x17e263fc55b0bed)) (q (w 0x14f420d4c8189be 0x1442641c4430b5a 0x1e1c642c9af14b2 0x69c0ce88710e7e) (w 0x1d9443a81970356 0xa645e34c878346 0x322656e8a1c978f 0x189a645cbed0a29))) (q (q (w 0x269c60c4c8d81ee 0x323e2e886209833 0x3246414860b10f1 0x1cd2649c56305b1) (w 0x325e1ce8c958882 0x17fa64cc94b0a19 0x2fb22ffc3270ad2 0x326e288851309ae)) (q (w 0x2e12646c0f11919 0x162c1ce4b858bae 0x327e2ed89ce993b 0x173a4fbca4513ed) (w 0x1ec3184ca18e1a 0x175c3104ca380fa 0x329e22a8512994b 0x1e9a4c7c455131d)))) (q (q (q (w 0x12a42864ca998a2 0x32b6488827a9957 0x16ac2d6858f159d 0x2b3e2268bfa8b1f) (w 0xa843e7458f8b1e 0x4044994bfb8546 0x2c7e1588b1e995f 0x17b42f8847b0b9d)) (q (w 0x157422985ac88f7 0x32c62b5839c88a7 0x326a5b3c2b916cd 0x180c4624c9b839e) (w 0xc2c1bf4cb3916e 0x32de185877e996b 0x2082393c727055d 0x18444a64cb98e12))) (q (q (w 0x32f6301884a9977 0x142a4ebc28b13ad 0x258463248f791ee 0xc3288142997f) (w 0x9fa0a1c0bf0007 0x2b2328c18d1222 0x181c45c4911883e 0x330e30188889983)) (q (w 0x62a662c0751339 0x180415748d391a6 0x76c05f8726998f 0xc1c14a8382817f) (w 0x3ec5358a948e4f 0x50e026814294d7 0x24ba34ac69506b1 0xc143fc4cc980ea)))))) (q (q (q (q (q (w 0x180c30088b49997 0x274e1d189d2999b 0x333e137826907a1 0x141a664c28b1991) (w 0x156c40d4cd18962 0x33044614cd3902e 0x15a415185ac9983 0x1ac1ce4cd5888e)) (q (w 0x3086610879c99af 0x1d6a623cc470f71 0x1d7a3acc9c90eb2 0x1d4a500c9c91402) (w 0x33662488c5101de 0x3b466dc07f0319 0x78600681e099bb 0x17e2662c9fd1989))) (q (q (w 0x30ea192c5dd064a 0xc9c0984cdf80fa 0x16342d54ce18086 0xd841ae8c5299c7) (w 0x2a0e11a8a8298a7 0x339615082a30c81 0x21aa673c2c7017d 0x2f5a435c8670c0e)) (q (w 0x312c3038bd7913e 0xa2c03c89c099d3 0x1d34185873699d7 0x26264c4865a99db) (w 0x213a546c28d1519 0x181c3744cef8c0e 0x181c44b4cf18d66 0x22b430388a899e7)))) (q (q (q (w 0x31c24680e499eb 0x1e3c1ab88be818f 0xfe42bc838699ef 0xe1e5468bd317de) (w 0xfe627f84fb0d61 0x21e25f7c34f06fd 0x30c28e4cf98c0e 0x149429085ea99f7)) (q (w 0x33fe2ad85fc99fb 0x8c631382310c59 0x2662313c94f18c9 0x1ac055494f8606) (w 0xe0a21dcb470876 0x32ea680c1ab0c4e 0x23844874cbb8c32 0x340e034817e91c3))) (q (q (w 0x1ba2682c60310cd 0xa4a0c9410c06 0x33346604d0780a6 0x2f065e088269983) (w 0x342635986090f85 0x4aa685c3671a05 0xd940be4d0d81be 0x180441b436581be)) (q (w 0xea61e383a88c03 0xdfa5aec31f16b9 0x235c17a4ccb9996 0x343e03380aa91af) (w 0x1cba688c5810819 0x792689c1b5037a 0x2f268ac2d90436 0x22ca05ec72b0d9e))))) (q (q (q (q (w 0x17c268bc8bf0c06 0x1f3a68cc30b0962 0x32dc3c9435b86b6 0x2034185886c996f) (w 0x3c4be8cf09a37 0x9cc320800d0012 0xc9c2b185f69a3b 0x2400786b69a3f)) (q (w 0x180c4294d21801a 0x67e0cf87829a47 0x312a677ccef1095 0x349e4178d258c16) (w 0x95c41b860b1169 0x20de67c887c84af 0x34a6413860b10cd 0x20c441a8c371071))) (q (q (w 0x20e430588b6986f 0x1cac688827a9a57 0x34b637386dd0c7a 0x20ea697c6051065) (w 0x2062698c60b0c06 0x22ca699c8070c16 0x1e7a69ac835049a 0x20d269bc82700fe)) (q (w 0x190c00d4ba99752 0x1814461401b87f2 0x180441d46438c12 0x6943af46018c86) (w 0x6ec3a946438356 0x226c69048c38356 0x348621288f49137 0x21b269cc3a31155)))) (q (q (q (w 0x20e269dc7630982 0x182c4254d3d8982 0xc7404b4d3f9046 0xc7669e875c812f) (w 0x1d2a697cd311a5d 0x19044be4d3d888e 0x200c2b684e49a83 0x20d26a1cc4f12e6)) (q (w 0x351e4598d458c16 0x34c66988d2f1171 0x3526418860b1151 0x129a6a5c8031335) (w 0x15a41234d4d8a82 0x35461cc84ec9a9f 0x354e088811503c9 0x13d26aac07f1301))) (q (q (w 0xd240be4d5787fa 0x23de21288f69ab3 0x30ca6adc3b70949 0x13b2619c00d0012) (w 0x357625184a707ae 0x1dba6afc0350441 0x1c726b0c75d0c16 0x247c13d471d851e)) (q (w 0x358e2438130923f 0x359602980bb0005 0x316a608cc1110f1 0x9c42024d6782ae) (w 0x31e17380c6880b 0x232a173c60f1a5d 0xba466c48cb84ea 0x268660b89a099b3))))))) (q (q (q (q (q (q (w 0x1782593c521164d 0x72464245e183ee 0x33260d38cc8990b 0x163a636c1a718d9) (w 0x33f4165458f83f2 0x9760ec825c8597 0x163a697c5d70fcd 0x109c206458f8542)) (q (w 0x78613381e09ad3 0x7ec31082e50bbd 0x177e62287ae84cf 0x311641883a3104d) (w 0x1d1a6b5c5c91565 0x9361268d35051e 0x2ce26b6cc051051 0x2d026b7c513119e))) (q (q (w 0x144a6b8c51109ae 0x12dc3b7490b9216 0x12c44154d7390f2 0x12dc3b648299052) (w 0x12c44404d7590ee 0xe7c5714d779122 0x112c50a851095c7 0x2fd65fa879e9af3)) (q (w 0x35ee417860917ad 0x22f443d84b11115 0xe8c2128a569afb 0x35fe415882714af) (w 0x182c4338a571111 0x20a441c4a579afe 0x34ac3058d729053 0x182c4444d6d9ada)))) (q (q (q (w 0x289a6c0c82b1aff 0x4444bc41a98352 0x190c46187a092f3 0x6e60dc873a9b07) (w 0x13ca6c2c36b1a61 0x11cc6094d8788e6 0x18444bb4d898572 0x19540c64d8b8c26)) (q (w 0xa34212807f122e 0x363433587629b1b 0x39c4c983190ea6 0x363433588649b1f) (w 0x18926c7cd8f0f5e 0x19ac69d4d918b0a 0xe7269dc7531b1a 0x227a6c6c3ab128e))) (q (q (w 0x4346574cf399e6 0x19d633a8380995f 0x364e0ae815b0d6d 0x23da6cac6091159) (w 0x1304335883f17aa 0x23de073875f0f42 0x363c07384c11a75 0x39c047837311ee)) (q (w 0x12c42828a5691ef 0x324427a83ef1a92 0xdac07388f7021a 0x295e5c885a091ef) (w 0x295c212866b1a51 0x95a5c8c54f051a 0x324469dc4a308da 0x23c5c884a90962))))) (q (q (q (q (w 0xfbc6aa88649723 0x36526c7c4f507ca 0x12c464884a308da 0x20c43d78d8f0952) (w 0x23dc1b98d3f1722 0x1d7a47bc36b011e 0xdcc5fb41b98372 0x23dc69f81ab1723)) (q (w 0xdac69f48f786d6 0x7b40f78d249b1f 0x404692c7c303d6 0x78c0ef83009b2b) (w 0x36266c482569b2f 0xc646b08d951b2e 0x365604789930606 0x7b40f78c5b1af5))) (q (q (w 0x12c4648897903d6 0x22b24bccd950952 0x20c435786091b0e 0x363c47b836b12f2) (w 0x1abe1b986968c13 0x1de41b98b5317e9 0x6d40d586af06e6 0xdac47b8d8f0c12)) (q (w 0x12c42518c908c13 0x67c3d046af8952 0x22b622e84f0833f 0x34a247bc60b0e8d) (w 0x295c20f84250832 0x16c030828d0a9e 0x1824047836b1a7e 0x35824bcc36b1a92)))) (q (q (q (w 0x13046488d3b021a 0xdac4bc84a90962 0x2fd60668d2492f3 0x95a69dc1531b2d) (w 0x57c06980d51826 0x304c0a48d969827 0x264c1818bf51a76 0x1d5a5fac08f1a92)) (q (w 0x3422609c0cd195e 0x304c35780d508da 0x2fd425884c11922 0xdac3048d3f12f2) (w 0xdcc0a6877892f3 0x5140a986da97eb 0x1a5c0a487789827 0x6d40d58bf51826))) (q (q (w 0xdac3048d3f12f2 0x25e61b58d468c13 0x11942e146098c12 0x142c2128d2897eb) (w 0x1dbc30387729827 0x6d40d58778995f 0x6ac34b419f833e 0x5340a48d098f8e)) (q (w 0x18261b886088293 0x1826304836b1a55 0x17269dc1d50259 0x10c056405d80c6) (w 0x1ca6394839c80c7 0x18e3a580630ee5 0xb5a6bdc463139d 0x2f8441f42d785b6)))))) (q (q (q (q (q (w 0x361e1b5825685b7 0x1b4c49e8c631721 0xfbc69483a3092a 0x324427a83e5011e) (w 0xdac6a4845d08da 0x7b40f58d269723 0x32442588b911b2b 0xdac6c484f308da)) (q (w 0xb646c38d85163e 0x273c20a4b9186e2 0x309c3028c44882b 0x214c2808782988b) (w 0x56c0ae8cf09b0b 0x16c3144d979722 0x365c12b462980c2 0x34c06a85c69b2f))) (q (q (w 0x1b44456849481ab 0x2fdc03f818b0cb2 0xe8c09b806102ae 0x34946a486291a52) (w 0xdac0478c910962 0x18427848ad9722 0x11b457a8d9983c6 0x365c16c80d5115a)) (q (w 0x1cb2456c3711722 0x2e426cbc1bd0376 0x22b41b9819f0292 0x1e0c0d9873a8293) (w 0x6ac42341b39a26 0x10f428648ad8f5a 0x291c1b48620887b 0x344e1f58a189723)))) (q (q (q (w 0x2fd26cdc1a30ec5 0x174c5474bf58bae 0x252c2328a04951f 0x57427a4a05886e) (w 0x367e1f684f09b3b 0x2ce26d0c4870259 0x2a226d1c39907fa 0x2a222bac5750a52)) (q (w 0x2a261e1857507c2 0x14a6294852b0b4d 0x3672503c111140d 0x299427a4da587da) (w 0xa344a44da787de 0x7945c64da9921e 0x2b061db8b9d1582 0x29225cec46f13d9))) (q (q (w 0xa342ce4d9f9b3e 0x28542008a249b57 0x2ccc27a4dad8996 0x36c61f58a149b5f) (w 0x32a26cec3ef1b39 0x34bc4a54ca999b2 0x36ce2218437886e 0x267c14080290439)) (q (w 0x15742d6854907c6 0xe642348a489b6b 0x29363ac8a4c9b6f 0x36e616c8bb903c9) (w 0x15de0ef81eb0aed 0x17025c7cb8f118d 0xb562fc8a3305aa 0x7ec0fa83291345))))) (q (q (q (q (w 0x1cdc5e3881a9b77 0x8d45de4dbd901a 0x2ef6626855b0a8a 0x323a6dfc1c50a21) (w 0x1ada5d6c5d1175a 0x127a0a8c15102aa 0x1004553415587aa 0x4cc16f80e48d6f)) (q (w 0x28044044dc1825a 0xbc01584a49403 0x69c0ce872e9b87 0x22240d5884a8e5f) (w 0x1e826e3c7b11b8b 0x6663c1875f0332 0x2b423a8c1a30ea1 0x3ac46a4ad1861e))) (q (q (w 0x175455148d598d2 0x1d9c0db87409b93 0x15a45ad4d979b2e 0x17d429e85be96b7) (w 0x1d460ce87509b97 0x1ea26e6c3b31225 0x67c4218789033a 0x373e4aa8188833f)) (q (w 0x374606e81030259 0x210a6e9c3130c59 0xe0a0dccd970372 0x6b43bc4d978eb2) (w 0x6660cc87510ea6 0x1d463ca819d10a5 0x45a6eac20512fd 0xa8c4174ac5958a)))) (q (q (q (w 0x8dc2a44dd78542 0x376e0758cda9bb3 0x9ea29bc30b0a6d 0x81440d4ddd9786) (w 0x255466d4ddf9156 0x1dc14c899892ab 0x378e325869c9bc3 0x1cc26f2c0eb12a9)) (q (w 0x14da6f3c7790362 0x6ac3ce4537840a 0x8146f24de99022 0x37963d888a90ede) (w 0x1e7440d8ab10e6d 0x35061398d409563 0x2b4a6f3c72f1bcd 0x32a43ce4ad392ae))) (q (q (w 0x169424a4ca998a2 0xf0c2948d128b4b 0x262a6f5c4cb0886 0x24c4569498b80fe) (w 0x256c24d49318ba2 0xbc01383e29bdb 0x1ebc5e88816804f 0x2f0c5e84def90ee)) (q (w 0x203c62a88769be3 0x31d439f4df38f4e 0x37d603b818c98eb 0x16842cf8265164d) (w 0x37de03a818c84cb 0x37d26fcc28d109d 0x2b8c2074dfb8cbe 0x37f61ba808e95c7)))))))) (q (q (q (q (q (q (q (w 0x37fe03b8299125d 0x12ee25d84bf0d61 0x106a25fc371011d 0xff41ce4e01810a) (w 0x1c1e08a87069c07 0x2bea702c1d30151 0x159e2fe85f90ace 0x26a207c07f081d)) (q (w 0x261c5e94afb8866 0x32b6656818c9c0f 0x348466d4e0980ea 0x243c6f1811c9a43) (w 0x98c00b82309bc7 0x26c0c580bb0096 0xb2403a818d0132 0x8c1138b04802f))) (q (q (w 0x9f413d80bb00a6 0x197c31e818d0316 0x14c31942278592 0x9f413d80bb0046) (w 0x19544738cdb0316 0x16345eb423180fe 0x293e2c68a4e84c7 0x294a582c5db1545)) (q (w 0x2c9a705cabd04da 0x89c1c042338466 0x622113c6a30706 0x2de074811d016e) (w 0x6ac3da836f04ad 0x2c9e2a68d1881d3 0x60a074c0e9109d 0x21468740a5814a)))) (q (q (q (w 0x5ec09280b28307 0x227c64d412580d6 0x1802687c0e9111a 0x5ec06f836f1216) (w 0x1e440d387b50806 0x288c687874b0362 0x137c26b889f14b2 0x3a444681970a22)) (q (w 0x22340cb8513109e 0x1ed43c8814501d2 0x343c3a581a70362 0x5142794601909e) (w 0x14442898bed0906 0x6b43da874b0f22 0x18043b981a3036e 0x65c074888d109e))) (q (q (w 0x109449c40e9913e 0x1a644ef8a1a8c03 0xc6432c865511be 0x237c34c8aea8f23) (w 0x2bb2485c6590caa 0xdac40e49398d32 0xb442158a9895d7 0x141c2aa8d8b08fe)) (q (w 0x24dc2f885ef0a16 0x378c34e86a111be 0xb461468319121e 0x1832215c5791169) (w 0x9ec0c58581067a 0x1c0431e865f0462 0x2164215859f0e16 0x10ae20680e90fc2))))) (q (q (q (q (w 0xe0454683491b21 0x1b9c37086a3134e 0x1556212828d0a16 0x1a162e78685055d) (w 0x120c12b834109e5 0x290a576c4890c42 0x2882521c4b715f2 0xa3c4684af986ae)) (q (w 0xdfc112835091a3 0x89c3854d0f8706 0x125a6f1c07f151a 0x6843af4e0d8d9e) (w 0x384626487b69c1f 0x106405680590809 0x27940028c2880b3 0x9c4f949e584aa))) (q (q (w 0x30a66548188804f 0xda2500c7591401 0x2fb4289417382e6 0x68c66e41c7838e) (w 0x117409b8a3e9c27 0x38561fe8a9309ea 0x23a70bc1cd0a21 0x37ec36242198432)) (q (w 0x38660e085109bf7 0x303e5518c0f0be9 0x1b0270dc58b1491 0x13c427983e5026e) (w 0x126c58484108d83 0x196432d86d1127a 0x1f6a70ecb7701f6 0x13c427983e5026e)))) (q (q (q (w 0x2d662c68b589c3f 0x15a44c281fd1539 0x16346678622953b 0x2a8c2ee8a9d0f96) (w 0x162c59a87d49c43 0x9cc007800d0012 0x38844e78e0b157a 0x2c1454e852d0bba)) (q (w 0x177467447d59546 0x17f42fa858d170e 0x34722eec9850b4e 0x17742b485290b1a) (w 0x15a42948d1c960b 0x23ec2d545dd8bba 0x2d9458285dd19d3 0x1c863908b068bbb))) (q (q (w 0x1c82582c52d193d 0x255c58284391502 0x163430e44398bba 0x25e5ad80970f96) (w 0x10e404b85d110d5 0x2acc1b082bc812f 0x17041928c7101ae 0x25cc2e882d50b7e)) (q (w 0x188a04bc439012e 0x25c43542d58692 0x25e3ea843905b2 0x177607581a312a1) (w 0x67403d8c8d0311 0x1f2e0d188d48e43 0x125a3eacd1b107d 0x167a46ac4b701da)))))) (q (q (q (q (q (w 0x111c2d549518532 0x2ace1b6808e9503 0x2c1e3d38c750315 0x321c648836f0f4d) (w 0xdbc6484b5b9082 0xfc084893496cb 0x31c60a78c90926b 0xd6a46ec8dd0315)) (q (w 0x21d4642435b86be 0x321e04f817a86bf 0x1a54316867f198d 0x1a641bf82c504c2) (w 0x266408c8655016a 0x39c015818d1496 0x21cc09a812d0606 0xccc4078b5b0f9a))) (q (q (w 0x3244420822302c2 0x30f264fc0730f4e 0x37464881eb00be 0x331e0e48043193e) (w 0x2cc66bc3e319ad 0x62c0788d069c43 0x239c13d865519b6 0x2b3c43d828d122e)) (q (w 0x90c43f8e21083e 0x217409983270476 0x22c015802f0fea 0x38466380130112) (w 0x21d442a87cd193e 0x584199880f16b6 0x10c1af88710392 0x1cc3d38c911082)))) (q (q (q (w 0x11fc11886b0805f 0x25a41c185ef0d32 0x2fec0928b4710fe 0x108c212842110f6) (w 0x1c7c2858507083e 0x1f3443982270dce 0x7245ad887510aa 0x21040f9835f10e2)) (q (w 0x16b2092c4a918e2 0x38427149178abe 0x327e12183e10256 0x91c0938c870b59) (w 0x49e02181c9193e 0x21ec09383271a9d 0x21740928285051a 0x22c015802d0fea))) (q (q (w 0x2104021835f0112 0x2ca044c07318e2 0x2b3a093c06b089a 0x11360e48c8701c2) (w 0x327c2f880e711d5 0x25a422685ad0a9a 0x21d40938b4710fe 0x10c1af81c916b6)) (q (w 0xbc254807318e2 0x51c440444d8f4e 0x1fd41468d8b028f 0x23ae5ad85ef06da) (w 0x1a8c64fcd5906fd 0x21fc4b488eb0e3e 0x1ac0f58b4701ba 0x7245ad887500ae))))) (q (q (q (q (w 0x3244420835f10e2 0xbc04484a918e2 0x23ae226887b0f4e 0x1a8c0418a210fe9) (w 0x374373834903d6 0x107c64388f102fe 0x113443d88eb0166 0xd7c43881c916b6)) (q (w 0x12a463888410086 0x20e3d3802f0112 0x60c0f580dd02f5 0x28c3fa812510ba) (w 0x20c142829d013a 0x724039802f0112 0xbe3d38c710086 0x7ac30880dd028d))) (q (q (w 0x21dc46f8c7b0bde 0x25a41c189930d3a 0x19c0358b4710fe 0x107c21280ab10ba) (w 0x2d6c43a850b0a0e 0x10c1af88710392 0xa140178c911082 0x2172041c29d0fea)) (q (w 0x243c03f89690876 0x20c37386a3044e 0x21d442a87cd10e6 0x210402181c916b6) (w 0x1fd4142802f0f4e 0x17f44b44083853a 0x2264208b5b121e 0x142c20f8cd70155)))) (q (q (q (w 0xcc04486a1126e 0x4cc07080dd0232 0x8fc3fa8083026a 0x2d6c43a829d0476) (w 0x10c1af88710392 0x15340444083805e 0xa3448785a10606 0x91a04ec84116b6)) (q (w 0xf5410680370242 0x3741ce81eb07ba 0x16d405f40a381c2 0xbcc026801f059e) (w 0x29cc0c688ef05e2 0xc9c073837f10fe 0x28c09a812d0606 0x21d442a809d011e))) (q (q (w 0x1a8c199880f16b6 0x269c37386910cbe 0x210420f88f10dc2 0x38464f409d9922) (w 0xf6c5a3839d12d2 0x23c437386a3013a 0x2a420f806700d6 0x2d6c43a80830162)) (q (w 0x10c1af88710392 0xbc3d38c711082 0x5f44b489c68107 0x21045ad8875168e) (w 0x28e66d8ab2813b 0x197c04e812d01ce 0x38442e86e70d46 0x107c567844711e2))))))) (q (q (q (q (q (q (w 0x21ec5fd81270162 0x7245ad88750106 0x10c0f9835f10e2 0x1e9c6388c911082) (w 0x7c0a14083805e 0x6340c482f105e6 0x327c34c86550d12 0x4d4096830301ce)) (q (w 0x203c5ad88550f9a 0x10c0e481610666 0x1e9c6388c911082 0xda04ec0830952) (w 0x1ac0f5839d07aa 0x8ec11b80a900ce 0x38402181c90242 0x1ac50f412181ba))) (q (q (w 0x336a092c0a9048e 0x22442e86990caa 0xa7411f87f51212 0x39c08c8031024a) (w 0x2b3c43d81210266 0x10c0e48b5b10ea 0x20c254802f0f4e 0x22604e80dd01c2)) (q (w 0xe74090c03307c5 0x19c035813303d6 0x2c4055823b047e 0x27407080dd0112) (w 0x21d401780830952 0xbe5b280430392 0x3244017835b1a05 0x5f2041c1c918e2)))) (q (q (q (w 0xd6c04187cf01be 0x7246388c91005e 0x1a64665892e805f 0x257a041c18d0caa) (w 0x22643c87cf06c2 0x19e42cf857b11a1 0x276147865b134e 0xa34487807f0fdd)) (q (w 0x10441d4840c81bf 0x336c2c086b901ee 0xa3403f80df0462 0x1a6406fc72b0caa) (w 0xa342ee4125921e 0x4d65a38972824f 0x50e29d85510749 0x21e40a3c57f0af6))) (q (q (w 0xbcc078862b0d6a 0x1a2437789a704f2 0x243c34c869f11ce 0x8145ad88550f9a) (w 0xa3403f807d00f6 0x269c0ee814282fb 0x1a7c125825f0dde 0xd4c51086750d32)) (q (w 0x18ac37581e90d6a 0x1f403d807f1946 0xb644be4143851a 0xbd457c82ad1102) (w 0x196432a86370d32 0x50c09c80f10312 0xc1c1828cf910fa 0xbc3c3817d12d2))))) (q (q (q (q (w 0x21cc42081270eca 0x14bc5ad88550f9a 0x1e9c63a880f040a 0x31d20a1c7f516ca) (w 0x25a44c9418386de 0x145425484df10fe 0x21743b28445039e 0xdbc3d3807f024e)) (q (w 0x50c43888410306 0x203c1028b5b1922 0x4ec64641438fea 0x1e9c6f9818b0307) (w 0x203c5ad88550f9a 0x1e1c1a9862d06de 0x19ec3b2863b005e 0x25fc1848307060a))) (q (q (w 0x21041468da904fa 0x2d6c3e688731922 0x1fd440782050a5e 0xe2118c143041b) (w 0xc146d4403987a6 0x25fc393835303d2 0x2d6c3e688731082 0xa3c13e88e70d32)) (q (w 0x21543e6813b0c62 0x19ec31d8b070176 0x37cc07b820504fa 0x8c439f828f0286) (w 0x203c5ad852f0fea 0x72c289413b8f4e 0x107c219887104bf 0x21046d4897f002e)))) (q (q (q (w 0x37cc654813b0f0e 0x21543e688730f4e 0x18ec323852f16b6 0x1cfc147827d0cf6) (w 0x1fd440782050462 0x5e648836f0286 0x32a209dc1591251 0x36a44ce8969026a)) (q (w 0x2d943d3887516b6 0x50e3fa8841051a 0x25a418481350ec9 0x8c64208875101e) (w 0x2ed42ce83ad1199 0x9ec42e81370af6 0x195447380df0316 0x7fc118890f0d32))) (q (q (w 0x21dc43a880f0286 0x21cc113870b002e 0x1f3442a8b650f4e 0x1fd45ad8841051a) (w 0x4dc4a3414390f2 0x195406f818b10ba 0x21543e6890f0d32 0x158c04440df96b6)) (q (w 0x25a46278c8f16ae 0x324443c814301be 0x1e9c00b8877101e 0x22043fa884116ca) (w 0xfac533408994f6 0x50e48484190836 0x50c118c3991a5d 0xd6e039807f10ba)))))) (q (q (q (q (q (w 0x1fd42cb88750112 0x2d943d3801710ee 0x5e41b8a7b1102 0x1d9465483091331) (w 0xd7e3d3880f16b6 0x24a21d2c4330a11 0x31d404443a9829e 0x20dc3fa8b65002e)) (q (w 0x6a400c8afa802f 0x2514094850c8033 0x21d420f842910ba 0x168401c809a8113) (w 0x18fc00c88710112 0x3dc0758201191a 0x23441af8da900a6 0x1e9c63a8b0718da))) (q (q (w 0xa3440788550f9a 0x269c34c88e70caa 0x1a8449b869f0c8a 0x1fd400b8303121e) (w 0x32441b7873f16b6 0x1064689850c8033 0x336c039885d088a 0x2d6c654835f065a)) (q (w 0x21d464d87a710ea 0x243c34c8655051a 0x2d6c3fa80170606 0x24ca01ccb650032) (w 0x31ec6d3883718f2 0x291435d838710ba 0x3dc0ff80531876 0x26646d4818b04f6)))) (q (q (q (w 0x195414688550f9a 0x269c34c872b11ce 0x243c35089370d3e 0x1104501405396b6) (w 0x14c039807f10ba 0x3244407878710e2 0x1e9c3fa80170606 0x6401c802f16ca)) (q (w 0x203c0be820c80a7 0x2263fa80170606 0x183204dc87506b5 0x4dc61d8bb501be) (w 0x26c4cc818b01ee 0x203c42a87cd10fa 0x183c2cb833310ea 0x243c34c8655051a))) (q (q (w 0x2d6c3fa80170606 0x21dc029802f0f0e 0x1e9c01c88710112 0x33e4648801916ca) (w 0xd7c04d8836802f 0x21c40448877002e 0x645b287a70072 0x21043fa8597051a)) (q (w 0x6653d8880802f 0x24dc1d24017802e 0x1f9c2008718805f 0xdb400b40398c3a) (w 0x8bc57840179922 0x2260e58d7080a7 0x169c142854d11c5 0x12c001409b8b56))))) (q (q (q (q (w 0x4dc0ac8b068097 0x3dc61d40df96b6 0x6a094c18b031a 0x13e414585091372) (w 0x217439f887100f2 0x1cac46f8645126e 0x107c4e78acf143a 0x1a6434e869f0d42)) (q (w 0x186c1bf87870136 0x2154439834906c6 0x6e2e4887516b6 0xa1404dcacf0b59) (w 0x2d6c4eb83830e7e 0x15a4627417d90ea 0x5c43d830312d2 0x2b3c2d7420d906e))) (q (q (w 0xd6e1b08bf2865b 0xe1e648801710f6 0xe962dd834509e5 0x10ee1a38b3b09e9) (w 0x10ec06f8bfb0135 0x5f434c8655074a 0x188c2c5839d0ad6 0x175c3e7887f12d2)) (q (w 0x21d440785d90ba2 0x210441b801710f6 0xe1c648836d0fea 0x269464e409b8c42) (w 0x170c11d84830b52 0x17442b48c4f130a 0x162c5228bb481bf 0x8ec2d485ad05b2)))) (q (q (q (w 0x21c20bec875046e 0x1cfc63a885d1ad2 0x114c21f844f07ca 0xb642c58bb509ea) (w 0x1cac43a85a90b5a 0x7545888a58889b 0x11a407281310256 0x31b41af80e708e6)) (q (w 0x2fec11e873f18ea 0x170c0be844d050a 0x5c43d88750b82 0x1fd41b787a7106e) (w 0xd8c19f834106da 0x1f3c106837f0d32 0xd241c38c9106ba 0x5f64208b5b0136))) (q (q (w 0x21da00dc5d70035 0x5f42a6855f0a6e 0x1a7406f887f0036 0x1f3c111820d06fe) (w 0x26c1a4835d067e 0x21041b687f5070e 0x21ec43a880f16b6 0x646488837002e)) (q (w 0x666de8808802f 0x9f413f824d1751 0xc1c0ec86728037 0x8141c1890d009e) (w 0x207c4ec88168137 0x1a6438a8a5c81bf 0x11e42d98b2282fb 0xafa106c6cd092a)))))))))) (q (q (q (q (q (w 0x142a126c46f08da 0x2ae44a5435f8966 0xe3c22f801c870f 0x1cac36780bd092a) (w 0xe8c28586dd0c16 0x98416689b6803b 0x2dc08e822d002a 0x2f60c6811f0706)) (q (w 0xdfc14882951ba5 0x2f41bf422d8702 0x1e340ce884a817b 0x20e418588228523) (w 0x7b40f582a6852b 0x1ed40748b76859b 0xc2c487438f903a 0x113640e884f1182))) (q (q (w 0x2242227c6431085 0x182c415445f9986 0x7c42c689a089f3 0x9e614682788a6f) (w 0x2a322a8c49d09e1 0x9c4311457f8c72 0x1836493887c8b67 0x11741cf8ded0311)) (q (w 0x13d4278841d026e 0x39c07d860c8c23 0x159c460460d913e 0x18e644f83030616) (w 0x18fe48f83391381 0xcf4321c8d30701 0x191e03f863f066e 0x2c4059805700e1)))) (q (q (q (w 0x26240c540578086 0x191a35dc0750866 0xfec59246cd851a 0x1cfe52a84968dd7) (w 0x4c22bfc57f1441 0x294422b47658082 0x344065813088af 0x2d1c193892b08ea)) (q (w 0x15b41ca8393008a 0x1e9e1c98dcc8f0f 0x10aa3e6c309179d 0x1f8403f82270d8a) (w 0x10ae074889d10b2 0x25fa07fc1a301fd 0x3fa175c92f05d6 0x29c05240ff8612))) (q (q (w 0x29e18482f2814b 0x69c6fb47cf81d6 0x1d44a4832e8fdf 0x11bc0f547f58516) (w 0x3ec6f68b76901f 0x21060d38dfe9047 0x262a42ac8cb1bb9 0x113a0d2c3a3034a)) (q (w 0x360c3b387a90346 0x21761ff8c1c889f 0x21c64268cf70701 0x19544d386990b3a) (w 0xa3442948738cb6 0x261c6304875917e 0x22b4442487799b6 0x20c430288b090f3))))) (q (q (q (q (w 0xa342c3884a90f7 0x161e2d0859b10ea 0x197c48781890f65 0x1364194459b8d46) (w 0x163c2e9896318fe 0x382a43ec1f103ee 0x8ca43fc1f91912 0x28742724881879a)) (q (w 0x33fc5298489134a 0x18a2272cc1718fe 0xfec20d4629800a 0x26743d44885883a) (w 0x2a9244fc88b1192 0x144a110c2211abe 0x117451f48ad8886 0x2336682886e9193))) (q (q (w 0x214a468cd9b0f49 0x6243d048d3997a 0x2d422cdc65f0b36 0x10f61ce8a19087a) (w 0x196431b87cf109d 0x242c5b548e3831a 0xc2c4858a9491d7 0xdb412b49278962)) (q (w 0x252616b82be9267 0x2dda4afccb117c5 0x2bb441b850d182a 0x1a6432a895f08c6) (w 0xd841bf84f317ae 0x33cc1a4834106ba 0x2ffc074881d011e 0x95c4998d8706de)))) (q (w 0x2694600495f9982 0x27e45244963873a 0x257c3108aed090a 0x23046c3881d0616) (w 0x33cc66082e512c6 0x95f909e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,14362787926),(12,111230030769542853118722102),(13,91282754655808581957632014),(14,1271282688770091462077457424766480533688680471),(18,846849518089030855946956030024),(19,72846340893923491622494343),(23,15827815375333176377361),(28,9335151511562943643855),(35,941344690761965702),(37,163425615864559321056148561926),(39,747805852612901954708832616486),(40,11806479221453327106080),(41,2271889873848535090615370587144226),(43,4219246330294658387534535309074577),(44,586846450401634976841080094856),(46,114363102224523),(49,4908858160339018662918310913572880),(54,39216363952735839507381492535377657994),(55,111611974123661),(65,549912921612689062071761653171611609776142),(68,1085492869622636697),(71,1425454),(74,1035929631336022183),(75,1139547611097399374),(77,29233400303439875901493617949847202666942040473632),(78,86744597003439445391958033),(81,10552379826725038841878),(82,7711585796857854591121),(83,11437274089914821189654),(91,708186330525489717430808944659),(94,239478555724302879372056982676053456799775627191435274),(95,282270278373146871828672757766),(98,534854176828936409132123234440),(99,134700644655253),(100,116560246309013),(106,133605830647955),(111,931005871429744064899861381174),(116,16241279009),(127,2398324455051618361358),(139,65289927304997658451706002),(144,70125667467947568205463687),(146,10323048542367119755322963651455376757639442858015),(147,34154552728566677006180377),(148,8296213649545309759541139105619982),(154,76473745663674070125183129),(157,1026944422649266335),(161,8523422699330978586766),(163,4103824455047398447393088000175342836106182662),(164,1035928528602734689),(168,8855279415932480438384),(170,972895731106586825),(185,6973707028360491966619),(190,1020135437826175646525613670425),(193,963137299869344482792659181591),(204,86871888822305),(207,123155906789409),(210,255044967790932804961032200217),(212,12987016787981636984849),(215,702614872478982169),(217,85771571437601),(220,123155504037921),(227,1026944424326979729),(238,194621209395299),(239,91819019944070),(240,1067478468093370536),(241,98416089710726),(242,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(254,1982691),(259,2089335797133173826439968242941962),(260,10846928735012546469894),(261,10847144907794660253702),(262,15054083459546891345990),(263,1085494517078286505),(268,1044962122311065646),(270,819750800968704134),(271,1035927981531660455),(272,8486439136440018600103),(275,71946493676246668789299004826024402958),(276,932325396946477086),(278,7870367244415686452791706793541649),(280,139104530333909),(281,297137347494716231541116469282),(294,968389930576674995),(295,2170465435547780508135207559380998),(296,123315045737123898500644930),(298,95669055742090),(299,1982650),(302,24846642993039092099235815724867576661325478240270),(303,123709018054809),(305,76473487400254785128300658),(306,500915584819723041118006952914951292125218),(307,76473708765689469635887285),(313,124806650757288),(316,11142342363015744405542),(328,85769020776479),(330,1116994966062047287),(340,131953275027600),(341,833265998702715032),(343,11289920815357093109778),(346,1121529363223486666),(350,837769598330101906),(351,1089971177462849682),(352,1089973376486105234),(357,62476231120297846563851675032787419202),(358,8855234388181939994758),(360,1349350272047792569611518550783156927389179926),(361,127243722429311588778786836),(362,16980475965),(363,16980025523),(364,1884387),(365,1035945575864393792),(370,1139547061408899277),(371,1523837),(373,1318505194271295110744755803512846),(398,9150422813660022513722),(402,1139547609419391129),(406,72846488539944670788452497),(407,11806208971939372072977),(408,136351858401432),(424,123617277192009961460531234),(429,139104395681965),(431,12986944724889504055321),(434,9334867740801054752921),(451,76473524271219989628461263),(453,136355885244595),(455,86447125146319662665621518),(456,14794739153262386675778),(466,134706483388595),(467,12027736546106405347334),(468,1026944422649266333),(480,8486475169637500305608),(481,8486479672687237652682),(488,1121528814205984944),(500,13282196222757367775272),(508,123314123386407213708361757),(514,130302598029450),(519,12322785372643577421855),(522,8892357580805170086086),(533,40211662173569042025778420885265702943),(539,76473524289234388137943247),(540,1139547611097399503),(541,6936818042713322913946),(542,75264561522086766010073292),(550,792356587472503332431622168608),(551,123155906756641),(553,1085494517279621265),(555,594276508710496062912792690845),(559,16913268832),(560,1522279351851835410),(563,118211795427475),(565,14295449747),(573,931043344219167655751412285492),(583,9002984002601855721625),(598,20106601897586841678289148997976522786),(605,123314123386405014953541657),(607,1499182),(610,1121521666105204940),(612,9335174030106943537182),(616,1026940026482163865),(626,75264524642103368145567896),(627,1117015867454570648),(629,819754099772031030),(635,124808127209626),(636,123157785436256),(641,307039356319737415769300418588),(652,15906513073),(653,1117027414004367540),(654,4316799350066922192914),(655,3579064710499651502097),(660,16175112400),(667,9335169526511208628397),(668,36573843430029008950460454),(680,119311441674439),(682,5132053778618777351656581466808352),(683,13282160193960348811304),(684,63174011941252126548869255),(691,75264524628593670587252920),(695,1117024664621465800),(696,1117024664621465768),(697,9335174029561080512725),(698,76171477306276165937881288),(699,74962256293718157952106630),(703,279807093454649707523289243680),(707,111230473644485073642848303),(711,1121528812594897041),(713,131957301805228),(714,138554371571884),(717,1072128615399739550525145956374),(722,31435871780660690543067206),(729,139100838797453),(738,1139544311555858619),(743,13724936101522781667380),(750,2398324453952576544793),(751,8486430102296889712670),(752,9335169527061702738093),(753,9298276039463032750258),(754,837771247731761298),(761,116009685147786),(767,9187577559522083152025),(768,11843318655411645177888),(772,9150666050926625734753),(774,599232802117798418224710410263),(776,62569364289221816440053782),(783,1139547610761617589),(787,11843201539279130247199),(788,1035945575932190859),(789,14499438098204019736582),(790,14315123789751604543522),(791,2312442300355490579888528234397714),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3449143),(796,4908939876472419499873817562914871),(797,3514655),(798,3547439),(799,160950038534037874867708354574),(800,1026919683100868776),(801,19647258394216945615585294),(802,3481873),(803,23878683279857277890461727),(804,3547409),(805,3449113),(806,3514649),(807,3547417),(808,14206428078128464511811598),(809,3416349),(810,3383583),(814,1121530462063755417),(815,3547423),(816,14499591230488700059682),(817,14647165183078376472610),(818,14794739135668052885538),(819,14499591248083033849922),(820,1801508028320399418),(821,13892796555),(824,3350823),(825,11031603344631304355874),(826,19647258394225192691089440),(828,3481903),(830,1950085030084919310),(831,3186995),(833,1819518576525467666),(834,307044495029234019142147137554),(835,3187015),(836,3383607),(837,1400655222267117600),(840,3547447),(842,2515266397298923014271456770277404),(843,711649014735487006),(849,3547457),(850,968389381894381703),(851,14315123807345938333762),(852,3285347),(853,3318087),(854,14942313105852063088706),(855,7748470262960195641433),(856,15052993570294320398402),(857,1089951383434608754),(859,1139547611231559885),(861,2292179709579346624818027962777617),(862,34156139369251542462447686),(864,7747992842361058353166),(865,3514703),(868,3187027),(870,34155069282443334821085215),(871,3383639),(872,3449175),(874,3514711),(876,1040449725516685447),(877,702641815480746012),(881,3023201),(882,1116972981198831736),(884,80273610948714),(885,7564079388915934544008),(887,3383655),(888,3449191),(889,3481959),(895,16980082805),(897,36574175493949131160223792),(898,16980541501),(899,972895730905047175),(900,12214837302),(905,4612122915974116933661),(907,2454456314850465775970684909076505),(908,1035945575999725773),(910,34155991763778151293124625),(912,529526884168629542562048714466003387629583),(913,1950094376806252576),(914,34156139261156903793066016),(915,11806208971389213605905),(916,626472622171585122908642083016),(917,3383631),(919,702640711069343775),(921,1094500067199631499),(922,936862535436583047),(927,29319698144469983294652438),(936,1134992876326101023),(939,684627416971264024),(940,1116992773347090489),(946,65289410679054060817121415),(957,1445699466153213966),(958,950373334117474446),(963,75264561522079068555911321),(968,86749762154834328348262425),(972,4464634531228745654297),(973,8412683685340961161351),(979,1026938926030594183),(989,819740897712545809),(991,819735405792378934),(993,837749804301860922),(995,80273610948672),(997,2398346975798534291481),(998,19647073926776208520060942),(999,11437274089914821238809),(1001,1008886590141939808),(1002,1117005969499996217),(1003,133605831123122),(1005,23879015370781403396653070),(1007,102266796220470),(1009,1135039611141693582),(1011,139104597442764),(1013,1135006073687965820),(1015,10551830369978246414353),(1016,123615100291544634567647238),(1017,117269494144196338226946082),(1018,19647110815764054913835025),(1019,1139543210634641553),(1020,122105197422654854925770786),(1021,53199119357155448965939336),(1022,123708950970513),(1023,4543715360910757142967413239840904),(1024,564568667998292479080297365648),(1025,133605831155925),(1031,968389929703915654),(1041,26297162157928485549760526),(1044,9150593984536695742522),(1047,837768498281513018),(1051,16242098262),(1056,34155069282443883503075345),(1066,91282754745888277596069930),(1070,111611974221965),(1073,8486430115490425069607),(1077,16242032718),(1080,96723363809133163582980128),(1081,710653753731583775733165981728),(1082,1135039055814598703),(1083,23879015370789649801011222),(1084,125909115060257),(1085,138553901662310),(1086,75264598474125004972073105),(1087,9187573055923462873261),(1088,297137347494756763937762803746),(1090,113813212414094),(1101,1080962878159519856),(1103,326708294157513406181957256344753058005006),(1110,132506252337312),(1121,711652310518341665),(1123,133605160050886),(1124,63774084003459423694700566),(1125,131951059410991),(1126,16913121358),(1127,1026940026280878283),(1128,7600770210677578539041),(1129,2064448),(1130,12618117929806504124441),(1131,16624574905800796888285198),(1132,9150621011627119288416),(1133,3088695),(1134,19647110820264355939172366),(1135,3449209),(1136,13909353974072781168672),(1137,4908625391036793425680897073659918),(1138,1292599621294161976),(1139,3383599),(1140,12654903332112488210463),(1141,344385861682438966130957630130980118544409),(1142,36574286124867380446691360),(1143,36574286124865180886564896),(1144,12986944725439260139551),(1145,13872496542763753201752),(1146,1292586425275514912),(1147,9664159760),(1148,74962256293719262832951494),(1149,16979992749),(1150,1693488158186602552),(1151,36574286084320138245832736),(1152,16309215434),(1153,972895730972352647),(1154,8412692695292820635790),(1155,1508768004556062768),(1156,1026937277300465809),(1157,86749762154834878104272928),(1158,11142297321521979711530),(1159,11806425149669892284448),(1160,6493907013966452818001),(1161,8412683683694915035271),(1162,123155906691105),(1163,1085494517749383337),(1164,1094477525801844870),(1165,11437526296992653131814),(1166,118211527385238),(1167,14508844018487257410519054),(1168,18438295676613867996438542),(1169,10551974489564368805902),(1170,1117027414004408500),(1171,5131749240533040831172977608613914),(1172,125359426371738),(1173,1121523864993988761),(1174,1139547611231568050),(1175,19647258394216945615552526),(1176,9335174031211086151892),(1177,1982639),(1178,6752269527285920596103),(1179,3514721),(1180,124528694017792039813840928),(1181,1445708812874547232),(1182,3481935),(1183,29319845686869884500394006),(1184,138548264124550),(1185,1040449725382910154),(1186,1026944423991443609),(1187,13893214362),(1188,1139543758846976146),(1189,1026944424327389391),(1190,36574286084320138514333728),(1191,55915217450096557952253966),(1192,13577312604387119996945),(1193,8296213655892576140887563882962958),(1194,195611453197918226425913270294),(1195,2072805),(1196,9335065930524431892640),(1197,2810143),(1198,1292581477405999126),(1199,9150675064176013344882),(1200,2547999),(1201,8892357587952331227312),(1202,1292563332980850710),(1203,2810191),(1205,9150593984536427307062),(1206,1654931),(1207,1117015865104793657),(1208,16980418748),(1209,1139547611231617208),(1210,16309330098),(1211,29319845722916825407553568),(1212,16107626608),(1213,108203325431494843432378406),(1214,1139547611231699122),(1215,19647258394225192422604814),(1216,34155733468823776722681870),(1217,9298280537558256320614),(1218,1139547611231748312),(1222,2515308503280075497716417898545186),(1223,132506251927697),(1224,62871780463815627174445190),(1225,299615645461891771489036132384),(1226,14094557323),(1227,1134992875118403645),(1228,19647110820264355939139598),(1229,9298276039463033012434),(1230,14508844000472858901004302),(1231,132505111175335),(1233,16711983288),(1234,132505715417264),(1235,3481969),(1236,7637771781922016583734),(1237,1040445877024571527),(1238,136351858475181),(1239,123708816728209),(1240,64987400504012844940984455),(1241,1026938926702100680),(1242,113812742193233),(1243,2028404384168011861222355525255174),(1244,13872496542762679066649),(1245,455616342022563348727372857480),(1246,136346555850807),(1247,1134975283938926647),(1248,19647258394225192691040270),(1249,936862532081139847),(1250,4464580488031405129753),(1251,1441255788969918496),(1252,1116976274834137143),(1253,73450582312183234219262006),(1254,14094393503),(1255,1085492868750647503),(1256,13872496542762075086873),(1257,108202661326189092844003375),(1258,11843354666614263267366),(1259,96718529974000387191210001),(1261,16980476021),(1262,64987400553562886739443847),(1263,11807055682205630529568),(1264,1466515),(1265,711635265403674654),(1266,8486466158037782855851),(1267,279794095952431733781381193750),(1268,19647258430258388293386262),(1269,1121529913046163637),(1270,14094393491),(1271,16980476085),(1272,1103514963975757970),(1273,1085481323139809415),(1274,16980082797),(1275,1085497268072161446),(1276,132506252411087),(1277,139104932765884),(1278,1080959577744744497),(1279,1080965627274182828),(1280,136351656902713),(1282,73450656270314461604733078),(1283,8486470661088258187398),(1284,972895730905194646),(1285,1040449725315760270),(1286,118211594215559),(1287,1085485721589465289),(1288,74962293209726508034818248),(1289,1139536064614637756),(1290,1026944424662982860),(1291,968389382498336903),(1292,1121521666642092236),(1293,13872496542762007986201),(1294,1085492869623087313),(1296,11806425149670160719904),(1297,15101141152),(1298,1139547061408858329),(1299,12987016787981636993041),(1300,1094493471136735379),(1301,133605160050838),(1302,16309199002),(1303,12986944727638752886809),(1304,1121530462063894697),(1305,136905573990569),(1306,118211594494102),(1307,19647110851799450076315670),(1308,6715263390866586460175),(1309,6715398548333900587023),(1310,1445722007819452472),(1311,26599578134303431016529942),(1312,6973675491067398676618),(1313,4888575734109611359928573638164505),(1314,127007620407462),(1315,16980541613),(1316,14094549196),(1317,16926990841650492131688462),(1318,792356585258758941641747464221),(1319,1139543210836074669),(1321,1121528813870252208),(1323,34155991763778153507848224),(1324,1026944424662892697),(1325,132505110650929),(1327,596758433233301074223644999712),(1328,1040449725517127830),(1329,62871780463815627778539664),(1330,114363102093451),(1332,26599578080273431238426646),(1333,26296202859679909463449626),(1334,16926990841650492131721238),(1335,8523422699330979029146),(1336,26599578134303431016497166),(1337,29319698112917294823981078),(1338,26599578080260235488083990),(1339,26599578080272879938953242),(1340,1085494518957400233),(1342,7933036814230610911367),(1343,1121529913046376658),(1344,1085497266461343889),(1345,70126220951324129169359015),(1346,118761685926023),(1347,114363102478471),(1348,623996742093014356311664099535),(1349,1044962122311327951),(1351,5050921702712394336472547949453512),(1352,136904298914000),(1353,15906521293),(1354,10551929453568162258970),(1355,130307229155533),(1356,2515308503280075497729613917339700),(1357,13208413754460270772294),(1358,9335174030110903435433),(1359,8560329705974532849870),(1360,1040455772629557383),(1361,1121530463808970968),(1363,139104933011692),(1364,9187523510829668040878),(1365,55616823422433217888854151),(1366,36574286156395326617550880),(1367,968388282986668167),(1368,4868228962808583673061341435002906),(1369,1531950),(1370,11437373169657520209951),(1371,36573843362462369485094944),(1372,139104530301141),(1373,1040450275608510671),(1374,1121528814205984976),(1375,1085481323207401670),(1376,8523368657784717525126),(1377,10551893412126692425745),(1378,65289927304997659861041304),(1379,1288108110657085466),(1380,1261651),(1381,139101979893948),(1382,76473450461714700194660496),(1383,1085492868750647441),(1384,571996609764109550677863374870),(1385,9335174031211086119112),(1386,14094573773),(1387,1121529912979284173),(1388,113813011087375),(1389,1040449725516931207),(1390,9187573055923462873301),(1391,139102516641946),(1392,139104597008541),(1393,100953275899579284265820174),(1394,12618009843415447429145),(1395,1121529911972421813),(1396,36573216146123571549315086),(1397,133053457252406),(1398,139104463036629),(1399,103674723629439686550159392),(1401,8265082710607321956496),(1402,133605831139506),(1403,133605831139509),(1404,96718677764131256539545629),(1406,1139547611030266060),(1407,1720347),(1408,1654811),(1409,614427),(1410,9335174032310597722319),(1412,680011),(1413,34155991687204313848217632),(1414,118211594018951),(1415,1139544311555858642),(1416,139104597450957),(1417,972895731106177177),(1418,1085494518957662409),(1419,132506990485680),(1420,1441249191900151840),(1421,1139544311555875029),(1422,1044962120432017577),(1423,1139544311555612853),(1424,7261830577983853547571568783458310),(1425,103375628089503363965288518),(1427,113647623771502378138214455),(1428,8892371093253520957623),(1429,14352192925980401221638),(1430,133605830836341),(1431,8966135551548611543186),(1432,127008761258150),(1433,139104060137627),(1434,1121523315976560841),(1435,215421214094086426220741001247),(1436,133055269994698),(1438,130305752416427),(1439,1139540460647637147),(1440,1085492869623087264),(1441,12618036865563303231567),(1442,1085492869623111840),(1443,1121521666105114777),(1444,1261643),(1445,10551929468962868559903),(1446,133055269953741),(1447,113263389130890),(1448,1089988771796598988),(1449,16308740243),(1450,9187564043226314375342),(1451,139104932552885),(1452,139104395567261),(1453,14362001441),(1454,65288746528717261354746001),(1455,1121520016703463627),(1456,76473745663681218561597640),(1457,8523413684433464967302),(1459,133605830877331),(1460,136905372803299),(1461,10551785325185745502233),(1462,9335174031210213744855),(1463,968391031765778567),(1464,9335174029560946196680),(1465,123616834470152191827386402),(1466,8296297843674519892463142905856032),(1467,10551929453568162258958),(1468,67707557569739948162424879),(1469,819750800968704143),(1470,134156727894231),(1471,1040450824424702118),(1472,9187564043225576104141),(1473,76171514199763214113824972),(1474,139104530219221),(1475,1121528812326559913),(1476,1117015867454570701),(1477,9150634522432981614804),(1478,1040455773166624934),(1479,73450766964290252902662348),(1480,1139544858627047580),(1481,34156139369260888915304480),(1482,12987052816778589241376),(1483,113808983597127),(1484,1044962121035997319),(1485,69823804979453883109982342),(1486,14429937811),(1487,1040449725315375251),(1488,1121523865060974745),(1489,1121523315305160857),(1490,5030644245775963120674594247737542),(1491,63169953139549035506647062),(1493,1445686270402904102),(1494,9335174031209408151704),(1495,127008760782983),(1496,13557293213),(1497,8486511180284925698087),(1498,1094500067468443802),(1499,1121528813870399654),(1500,1040445877024710791),(1501,1040450824827379878),(1502,76171514199764864320585902),(1503,139104597008563),(1504,138552291049550),(1505,927828394320977935),(1506,12322888959833724805134),(1507,13577312602188029632529),(1508,12617969311018801094687),(1509,837756402579759239),(1510,12987070831177165439005),(1512,26296202859679909463449614),(1513,12322934001327489499150),(1514,927828388952268815),(1515,1089970077414260850),(1516,1044962118284271751),(1517,810742502202261534),(1518,138554371612844),(1519,1135039612819210412),(1520,1035945567341568064),(1521,8892375604000980631728),(1522,12986944725439192760337),(1523,8744783635362990448843),(1524,7600878270131204579382),(1525,963149692244623915106269544454),(1526,1026944424327389329),(1527,11806208971939774726173),(1528,111225640025577860217970735),(1530,1139544310817661106),(1531,12483543070),(1532,945858186933665938),(1534,14094393501),(1535,16241639454),(1536,1085492869623120084),(1537,139104596959389),(1538,9150422813659485626426),(1539,9150404799260976144438),(1540,1117024664621293736),(1541,1117015867252736089),(1542,7896134288640320413774),(1543,75264635367604908268863694),(1544,1008923974476578905),(1545,106393073022377395317571616),(1548,15680871976720520577072),(1549,8855364996965891448886),(1550,918845935957803149),(1551,8412728725739174199456),(1552,7600878300365559554063),(1553,12987016787981637378080),(1554,846764701547470988),(1555,9298194954321929101383),(1556,708166386717913395039578611738),(1557,1103480874954039442),(1558,1085481323139948679),(1559,1117019159009247337),(1560,1040455772025438313),(1561,1026919682631073959),(1562,9150548930945954291766),(1563,931005871798895159290219675704),(1564,133605160050823),(1565,123615100178952994481725446),(1566,13557522589),(1567,12618036865013211848726),(1568,7674777890850203615367),(1569,1504317179809021966),(1570,9298194954326089850951),(1571,16912728094),(1572,1121521114201645228),(1573,98967590600810),(1574,75264524642109965081100456),(1575,1139547611231748280),(1576,963870386016215063),(1577,9335061411529963667552),(1578,255032272593907155633241767950),(1579,9150620988537844391975),(1580,1085495067438088337),(1581,16309215386),(1582,133605092892873),(1583,279803768724178316658479456278),(1584,12322780866295170981919),(1585,100949106358957323512569887),(1586,11437373169657520111647),(1587,3367548648892260790728930442054176270729756678),(1588,11806208974138932191257),(1589,23878056036510077672480790),(1590,2398328957001978265617),(1591,16711983320),(1593,9150688561780017922200),(1595,114363102445583),(1596,16308986003),(1597,1040445877024596103),(1598,8892357580805170086023),(1599,1121530463808970936),(1600,1121530462734844057),(1601,72846304049984285953097870),(1602,1026944420635943057),(1605,8412728726289198088337),(1607,139104933011644),(1608,14362820694),(1609,136904835883177),(1610,932355633516232839),(1611,68916594069878398591811719),(1612,1026944424595849423),(1613,125359426314385),(1616,14757953769650516557876),(1617,122406174417886809864421391),(1618,139104530112700),(1619,132506251952273),(1620,963870386419859479),(1621,15101198425),(1622,14508844018487257410486286),(1623,16241590296),(1625,16913465464),(1626,11806461178467179749408),(1627,9150404801458388541468),(1628,16912924726),(1629,37783396393906147640672288),(1631,10588822942266880737311),(1632,2064626),(1634,39880369369364889670691332833975386129),(1636,2398346971400487747601),(1638,1982589),(1639,1121528813870096557),(1640,12987052816778924843040),(1641,9187527987483609186358),(1642,1121528812259319953),(1644,711652309847171095),(1645,10551893420373096783894),(1646,86441406191725022686732313),(1647,1012654901145611788609271324687),(1648,75263602025642968384438417),(1649,1139543210835968173),(1650,8892357563211104788625),(1651,289712426013869455805281026054),(1652,1139543212715278509),(1653,23878683284360327426474001),(1654,9150404794861318774800),(1655,1982528),(1656,133050705985670),(1657,1982693),(1658,16242229350),(1661,4316911943906366947368),(1662,206716307021912),(1663,1121528813870317752),(1664,240186664156269352916145717279),(1668,5829828728713110102049),(1669,9334831712004035788945),(1670,55617266144289887205113992),(1671,8296297847301297351307029557559328),(1672,12322906970383876186126),(1674,1022417731935420554),(1675,16913399920),(1676,113643491624268673533354039),(1677,9150512902143969075257),(1678,9335174022960654942376),(1679,1121530463137374361),(1680,279803768576604364068803043350),(1681,16912310336),(1682,102264380407942),(1683,102266662387880),(1684,13825949774),(1685,16644522104),(1686,106691651544554202632413198),(1688,2064570),(1689,12483739702),(1690,1080966172666880043),(1691,7600896314764337471503),(1692,8855473044873370263623),(1693,4543794589073271407305006783791240),(1694,8929309614098476843024),(1695,1523776),(1696,76473745663674068514472104),(1697,5132066197314019215469570044534936),(1698,131953878499435),(1699,16107651184),(1700,15436562534),(1701,9298276039463033053394),(1702,8523418197380820164758),(1704,9150593986187239162008),(1705,1022435325195247754),(1706,279803768576604378913216659487),(1707,15906480282),(1709,1040450275608486038),(1710,74961665925842512922214550),(1712,12483493912),(1713,65289853522526062416937096),(1714,163425616196627736531044589574),(1715,133605092483211),(1716,12322861933837510909966),(1717,1139543209493766261),(1718,1117010367815549017),(1719,73148424815411904158269600),(1721,963853891262038105),(1722,8486466127797655748697),(1723,9298167937122211668057),(1724,8412728725739240947857),(1725,8892357582454706020559),(1726,9150666047630171045977),(1727,15033172027),(1728,15033909344),(1730,1134992874514653248),(1731,1982647),(1732,126456320942227),(1734,8412683688093565903002),(1735,1499200),(1736,139104597016685),(1737,1080966725309087856),(1738,837768496536436870),(1739,96723215973969593341706272),(1740,945854338441560198),(1742,13893066891),(1743,14094549131),(1744,65289853522512868277403784),(1745,133056813514957),(1746,13758849163),(1747,13960339595),(1748,34154552733070276633559054),(1749,13577312604388730609711),(1750,76473487341701395386130641),(1751,139104060260539),(1752,8412728726839155613899),(1753,9335147001365910921423),(1754,72846304000435343800713398),(1755,16309199054),(1756,8375758671996754477194),(1757,136904567079064),(1759,123709554942105),(1760,534854175943384603354314457224),(1761,118761685377159),(1762,123152416120863),(1763,123155906379809),(1764,9187573055923462799541),(1765,75264635376620353927921863),(1766,8412683683695116361863),(1767,16926990787607296603275286),(1768,65289927079803932852248712),(1770,255035295351214087569393582094),(1771,8892168412026620747834),(1772,1044962120432033961),(1773,86441110935733452277014553),(1775,8855473083357954695207),(1776,279798327561762279809043578897),(1777,1260139122316807589570462764970407106439282719),(1778,4665345443835390588589431562035232),(1779,711654512695713825),(1780,8264961087019841667105),(1781,9187564042676491460815),(1783,4665484102188652763256395961466894),(1784,34230825868731988208249214549339930655),(1786,10551893412126692392977),(1787,10551749296938616537105),(1788,1089933789570146351),(1789,12359674331350228451345),(1790,1302574),(1792,936862535235281035),(1793,1067478470241116360),(1794,4543695553870128572376666044727432),(1795,10588940058398791647246),(1796,14508844018487257410486289),(1797,1121528813870252205),(1798,1860035030454779926),(1799,684582329947250705),(1800,9335137963375833579550),(1801,86441406191734919298015257),(1802,71636418373601597629653014),(1803,123709554925713),(1804,123709554942109),(1805,1139543212782403790),(1806,26297051477464043292450830),(1807,7747988333813628657678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c4d28aed09d9 0x249c00b8a17150a 0x29244ca81370d66 0x3a440e84f313da) (w 0xb944af888d1182 0x33046c3836f17fe 0x238a4b4c25719de 0x32bc03f80e7040a)) (q (w 0x373443584a519ea 0x27c450783b3162a 0x57427789a503de 0x10ec1ce851b02b6) (w 0x17844b4838b090a 0x23c67981fd0c42 0x2ffc17280e9103a 0x95c4998d8706de))) (q (q (w 0x34f443541ef9982 0x1cc03f807500c6 0x5743e5818b00e2 0x24cc0478257026e) (w 0x316412280588767 0x1d43a584471502 0x244c359405980e6 0x1dcc5ce84631b1a)) (q (w 0x1641c78923002e 0x13cc1b7881d07de 0x107c031405989ea 0x103402f89231ad2) (w 0x16443583f100fe 0xecc27a83e5183a 0xdfc34c86550e56 0xd8c6778bd70616)))) (q (q (q (w 0x7bc1a4835d06c2 0x33cc172836f17fe 0x24cc0478cc104ae 0x23040748d87103a) (w 0x1ed202cc95f111a 0x1f34657406386de 0x1d2c5e187870516 0x16b45828acf1492)) (q (w 0x33bc074881d0ad2 0x162c31085db073a 0x1641b78bff0c46 0x33cc499808f1b0e) (w 0x188c1318cc104ae 0x95c660805916ae 0x10fc5188b5083df 0x2bb42fa4263872a))) (q (q (w 0x100430d8263073a 0x2f5c2b485ad0b52 0x1645ab81ef06c2 0x166660825719e6) (w 0xdac40e87cd19dd 0x1fc0f7c0e904ae 0x24cc02c8285011e 0x16414281ee84c7)) (q (w 0xeb4626826683df 0x20742ee820519ea 0x33bc5eb835d06d6 0x111c15082a30836) (w 0x7bc03980750e96 0x95c0fe826310d6 0x164142808f1982 0x81468041ef9266))))) (q (q (q (q (w 0xeb41d58cf5106e 0x23c46082670616 0x95c660835d1266 0x98c5a3809684c7) (w 0x2f5c1f5836b103a 0x223420d841919de 0x326c22382a10546 0x1fc03a886b0e96)) (q (w 0x330412b8cf300e6 0x24cc02c8285011e 0x2d32131c1ef0ee6 0x21ac04b8b4709a6) (w 0x33d204bccc119e6 0x8142b482678a8a 0xd844bf8bd703fe 0x162c30f86230692))) (q (q (w 0x3a4047825703fa 0x98c4998059050a 0xe0a150ccc119de 0x5c34c84a30c72) (w 0x9f407380fb11ce 0x2d5467a820518d6 0x33bc04b82a1168e 0x3a40478cf303fa)) (q (w 0x1dcc4998059050a 0xa8640e826303de 0x33d458a89b30945 0x5c13e84d1040a) (w 0x1a6407380fb11ce 0x7f418583831332 0xa14074808f19e6 0x7bc3b9893300b2)))) (q (q (q (w 0xa84460881d04c6 0x330415082e5109e 0x95c031825706d6 0x7be0ae86b280b3) (w 0x5a131cdf91339 0x3ac07d87731b9a 0x1132150c2e90726 0x22ec0fe85470ac2)) (q (w 0xed417480e900b2 0x7fc102869919ea 0x22ec0c682630caa 0x33cc02c82a101d2) (w 0xebc484841a84c7 0x1fc03a886b0e96 0xe54679826300e6 0x24fa131c2571566))) (q (q (w 0x98c57542a1884a 0x18e12b806304ae 0x3ec03f82d5125d 0x27346778bff051a) (w 0x2d346d1847510d6 0x16445d82570732 0x20dc660800701d2 0x13cc4f887e684c7)) (q (w 0x1a6422642d5800e 0xb5409b8a950caa 0x98c5b8836f17fe 0x95c41b8933011e) (w 0x18c07480591176 0x98e40e8cc119e6 0x24241dc83eb082d 0x1fc03a886b0e96)))))) (q (q (q (q (q (w 0xb561cc8cf300e6 0x2f4c2268a911119 0x1b142c0886b0d32 0x89c48f8a870caa) (w 0xb541fe84010316 0x22d444e88590fc2 0xdbc5ff826301d2 0x33bc1468cc11666)) (q (w 0x22ec0478257026e 0x122454242d580b2 0x188416a839d08c6 0x33cc03182570682) (w 0x223216ac2631982 0xa342158b5f084a 0x27bc677861d0a36 0xe744a383fd10d6))) (q (q (w 0xb5427984f508c6 0x3334047836f17fe 0x18c02c88bb04ae 0xdb41318cc119e6) (w 0x7ba031cd8704ae 0x2eac48741ef82b6 0x1acc06b89ec84c7 0xd6216ac25700c6)) (q (w 0x247c4e08cad0306 0xd1c65186930492 0xd840f4862d0cc6 0xc14183833304b2) (w 0x19d403e824e8307 0x9541a3834905d6 0x330418383050306 0x227442c87e1199a)))) (q (q (q (w 0x95c0f780e9116a 0x16445d828d04ea 0x1acc05a8d87103a 0x51c446418380c6) (w 0x326c4868c650d6a 0x1a2437789a70c56 0x1ec03e874b11ce 0x1fd434c869f00fe)) (q (w 0x1dcc0c1890f1b52 0x1f846798205024e 0xa3407488b510b2 0x361c40e80591176) (w 0x2d603186b3016a 0x1a24435860d05e5 0x36a434c807300fe 0x16445d8183121e))) (q (q (w 0x51e6c3881d01d2 0x2dc45ce8947077d 0x2d8c0a381ff1662 0x2ffc16a80b519ea) (w 0x33cc0fe86b306de 0x33046c3827500b2 0x2d612b806303de 0x2aa20a3cda516e1)) (q (w 0x60e5b1856107ae 0x9561b08253068d 0xc94006856d1741 0x2ffc093877309c2) (w 0x33d410288bb06de 0x16405a81470306 0x9d4660825719e6 0x361c40e81fd00c6))))) (q (q (q (q (w 0x7dc15f8254801b 0x330405a800b001a 0x361c12b806303de 0x2fc42bd890c801b) (w 0x36944d940b5851a 0x2d42093c3b109e6 0x49c1df8393072a 0x95c03181ef19e6)) (q (w 0x18c0fe8d9d16c6 0x2d467a827504ae 0x1a64473869f134e 0x3446080e9089a) (w 0x16445d8d87103a 0x11ac5374127916a 0x49422e88228307 0x60c43584f300fe))) (q (q (w 0x2d8c1cf836f17fe 0x2d467a81270d66 0x1a6434f88e7134e 0x34460844d0616) (w 0x33cc0fe8d87103a 0x22ec45a88590fc2 0x18c0f780e900b2 0x2acc427827504ae)) (q (w 0x368c21e400d84ae 0x16631085db0c46 0x12a031c07f044d 0x26405d80f902d2) (w 0x12e56180771bea 0xa2c459832d0e8d 0x120c6b140b5851a 0xdc1d7839d09e6)))) (q (q (q (w 0x13ca05dc947007e 0x118c52440e988c6 0x11145f6844b024b 0x1444286836f03a2) (w 0x33cc6b984c11112 0x330412b83630236 0x49e254800d0c0e 0x1154228844b16e1)) (q (w 0x1444286836f03a2 0x33d40a1886682d3 0x81466d874700e6 0x1f3c0758c6d031a) (w 0x28cc2ed836f17fe 0x33cc2548127116e 0x1a241ae83611896 0x1a6432a8933011e))) (q (q (w 0x361c40c830906fe 0x1e3467781ad0692 0x181c660825706c6 0x59c08e4127801a) (w 0xdbc5ff87cb01d6 0xc241bf869d0c96 0x6b41a48d871032 0x95c1b1878d19de)) (q (w 0x49c00686071982 0x20dc66e886a82cf 0x132c15a8bff07d6 0x22240b4836f1432) (w 0x46c67981670a0e 0x24cc04786a1126e 0xc241bf86990caa 0x6b41a48d871032))))))) (q (q (q (q (q (q (w 0x95c1b1878d19de 0x49c00686071982 0x7fc102826682cf 0x17c42da854d1236) (w 0x49c0b388b7129a 0x1a2446f8933011e 0x6b41bf86990d3a 0x33bc1a481fd0612)) (q (w 0x330412b83630f1a 0x343038d871032 0x8142a68266824f 0x237c48d85f103fe) (w 0x16d434c869d0d12 0x7f40ce894d06fe 0xc2c1b1878d0692 0x343038d871032))) (q (q (w 0x59e12b8cc119de 0x59c0b4c36f17fd 0x22dc1b68257011e 0x59e006860704ae) (w 0x3ec03f8285125d 0xdbc1fd8bff0b5e 0x2d1c26c861b1672 0xd2467985fd0bee)) (q (w 0x23c6c3881919de 0x15a44958837012e 0xd741b08c4b064e 0x49c3b782571982) (w 0x59c0c1c00d0c0e 0x33bc1b1878d036a 0x181c49982571982 0x337c39041ef801a)))) (q (q (q (w 0x10bc1fc86a70252 0x24dc1b7850b17fe 0x1a8427d84ff0caa 0xa3451089770d32) (w 0x24cc04781ef1166 0x215c3ec8895036a 0xd8c3c68cef0692 0x361c40c8cc104ae)) (q (w 0x37520f7c00d0c0e 0x2acc133c28b00ea 0x33d40cb81c517fe 0x326c5d185110e8e) (w 0x59c0f7888909be 0x312c677834919e6 0x95c660835d06c2 0x49c3b78d871032))) (q (q (w 0x38720b3c00d0c0e 0x10b428441ef8746 0x24dc09483f90d62 0xdfc34c86a10caa) (w 0xad618584bd0972 0x6c44448c9b0e8d 0xb4a15fc78d036a 0x26412e81630b96)) (q (w 0x195432288b70316 0x1a6434e869f1746 0x270417582ed19ea 0x1d4133838112fe) (w 0x1d1c5ff828b1992 0x143464d836f083e 0x88c3c68349112a 0x24cc0478d871032))))) (q (q (q (q (w 0x1dbc0b384a9057e 0xd741b08c4b024e 0x181c12b836319de 0x2666608cf3001a) (w 0x22540b480750569 0x23c3c688570fb2 0x206404c88891266 0x1dbc0b382bf1b0e)) (q (w 0x343038363024e 0x3304677834919e6 0x2444284416384ae 0xfcc27f89dd00e2) (w 0x1fc07386a710ce 0x62439086e900e6 0x4dc0ad815d0316 0x1e3442b87d9112a))) (q (q (w 0x24cc0478d871032 0x33cc1b18cef057e 0xd741b08c4b0086 0x49c3b782571982) (w 0x1ac2038c00d0c0e 0x1fc20784210252 0x22541cf8d8d10d6 0x20643c688570fb2)) (q (w 0xafc499808f1b0e 0xd8c67781270ede 0x33cc006860704ae 0x19ac40741299982) (w 0x39c0858cdb10ce 0x3a4094849f094a 0x1d1c1b78bff00e2 0x1954395893702c6)))) (q (q (q (w 0xdfc00b86990d42 0xc2c25884bd0972 0x23c6c388190692 0xafc49980991112) (w 0x49c3b781670952 0x33bc1ae83611896 0x34303825706c6 0x3382038ccc119e6)) (q (w 0x1ba40ea80e50216 0x3140a3836f173a 0x60c2b9856d048a 0xafc49980991256) (w 0xc9c679836319de 0x312c03888b71746 0x95c660835d06c2 0x3430381270ede))) (q (q (w 0x13ca094c1670952 0x32e072815b0196 0xe642ed85ff16e1 0xdbc0ea4147872a) (w 0x58e1938ce1025e 0x1ab4435807f0105 0xdbc1f98b4d17fe 0x215c3ec8895073a)) (q (w 0x12bc04788190692 0x39c44488370956 0x4a40a380cb02c6 0x24cc04c8071116e) (w 0x59c2548cef057e 0x312c6c381270ede 0x181c1b1835d06c2 0x33046798257001a)))))) (q (q (q (q (q (w 0x24240908cf08107 0x2d444f681d507de 0x114062836f1672 0x20c1c9856d0f0e) (w 0x4a40a380cb02c6 0x26403888b7064e 0x49c3b781670952 0xd8c1ae83611896)) (q (w 0x33cc006860704ae 0xc6438b40459982 0x343038caf1ae6 0x95c0ac8bff026e) (w 0x5ac1bf4071906e 0x2665178083823a 0x144c2448dad1add 0x23ac45b40cb8a22))) (q (q (w 0x132c090ccaf1402 0x206466084a9099a 0x1e340ce81371b0e 0x2ffc0068607029e) (w 0x492093c25702b2 0x2922092cbed088a 0xe72094c4a10772 0x42c09484631b9a)) (q (w 0x2a5c286812503a2 0x1ba40a78159024e 0x95c311815b02ba 0x181c02286210196) (w 0x32e6608cf3001a 0x1d1c4fc82991165 0x1a6464d8a590706 0x292432a80710616)))) (q (q (q (w 0x27c46d18a95116e 0x33cc065883700b2 0x56c09b8d871032 0x181c0a7878d033a) (w 0x188c0ac8bff001a 0x3304022862104ae 0xa34182809a80b3 0xdb412c808f121e)) (q (w 0x95c19988b30b26 0x343038819112a 0x3044184809880e3 0x33d40388097195e) (w 0x1a6436e839d166a 0x101c4fd864b0cf2 0x22dc32c865b0caa 0x249c07d8a951492))) (q (q (w 0x7f441b89f11b46 0x4dc6c3881919e6 0x53c3c6819d02b6 0x95c311815917fe) (w 0x222466080450c42 0x1c6006860700b2 0x128204bc4c50871 0x153408585ad1af6)) (q (w 0x33cc4dc85ed0ede 0x343038d871032 0x1df425040998772 0x6240c580e700e6) (w 0x2c6404c409b826e 0x196432a88df0d32 0x53c3c6819d0136 0x18842e4815917fe))))) (q (q (q (q (w 0x1644448cc1008a 0x56c0ae86e90772 0x2064185807104ae 0x26600686071b0e) (w 0x13444858b6b195d 0x22dc18580990952 0x20646798cc1012e 0x1e340ce81371b0e)) (q (w 0x2ffc0068607029e 0x25e038825702b2 0x12a426784d10241 0x361c40c8cf31982) (w 0x53c3c6819d026e 0x5645ff800d0c0e 0x1d9204cc07104ae 0x26e4170876f0216))) (q (q (w 0x26e2e488b70a36 0xdb41818de5011d 0x206412b8dcd0ace 0x118c1ce8b151b0e) (w 0x7f4679800d0c0e 0x1dbc07387648197 0x1c7c32f8b6b0312 0x32c28d809b05c2)) (q (w 0x386c231839d0132 0x2064679809710d6 0x57437481371b0e 0x2ffc3c6819d02b6) (w 0x1884063862302b2 0x95c0a78cc1008a 0x3430380591112 0xf4702409780e2)))) (q (q (q (w 0x2a14231839d1b9a 0x1314492403d9b86 0xa3435d8747007a 0xdb447d81f7011e) (w 0x33cc04b88b30b26 0x6740ad86e9026e 0x18840ac8bff0f1a 0x11431184050b0a)) (q (w 0x95c0a7815d1982 0x3430380591112 0xa346f1403d80e2 0xdb4543808f10d6) (w 0x1ba442b87d9112a 0x1e340ce815b02ba 0x16140ac8bff029e 0xff420080591112))) (q (q (w 0x188c01e858b1166 0x181c660804504ae 0xec0e9403d801a 0x27ca02cc0af015a) (w 0xdb459e40718116 0x35c4a44097868e 0x188c27984f5012e 0x11412b8cc1007a)) (q (w 0x34303884b1b0e 0xf629581e0801b 0x32442588d7f1051 0x353416c40458bce) (w 0xa04ccaf508da 0x540b287c1104a 0x47419c804d0137 0xdfc0c680b7023e)))))))) (q (q (q (q (q (q (q (w 0x1b5c351865f0c9e 0x3b40d18a3f092e 0x5943e08002815f 0x47419c804d002a) (w 0x6240c680b7023e 0x253438f865f0c9e 0x17242e88d2b0bde 0x2bc22e83890b86)) (q (w 0x68c698800d01da 0xe1b5837317ee 0x285400acacb09e1 0x26a063cd5d0946) (w 0x47c08e80490672 0x39c6a98189031a 0x197c32780b7018e 0x17bc4a6871f0692))) (q (q (w 0x170c2e485d11a56 0x2bd42368bf50a4e 0x34fc0d180031922 0xdcc5fb8d31001a) (w 0x26e181836b1ac2 0xb640f283b71b3d 0x11b45148c39118e 0x3122063c00d15ea)) (q (w 0x35b44be85d1148e 0x3404d84a9018e 0x385204dc36b1a62 0x324469f80ed0346) (w 0x12a45538b6d0fce 0x344b985d11346 0x35841b98bf71a62 0xa065c09b06d6)))) (q (q (q (w 0x32446b680038632 0x32c69f8d2b1ac2 0x243c6a340d786d6 0x1c7c3518371011e) (w 0x170c25485c90bde 0xc6406b846d018e 0x32c6958d3f0346 0x35841b98bf7001a)) (q (w 0xd2456540cb86d6 0x2ca44a684f1073a 0x149c16c85c30b92 0x324457a846d17ea) (w 0x34c4065800d0006 0xc641b98bf70346 0x35b2001c36b1ac2 0x35e1b584a9018e))) (q (q (w 0x34ac06b80031a7d 0x2da44be400386d6 0x26c0658003189e 0xe1b58d31001a) (w 0x300c073819f1c29 0x158c52383011a4e 0x3244553839d0a7e 0x12a426c84e105b2)) (q (w 0x17444d1865d1902 0xc8c4b98c4f12fa 0xdcc5fb8d31001a 0x170a04dc00306d6) (w 0x2322065c5d708d2 0x4dc0a684f1033e 0x149c1ce873307da 0x342db87e681af))))) (q (q (q (q (w 0x38044c841219a62 0x15740908d9f024b 0x2fdc06b839307ba 0xdac69880cb06e6) (w 0x35e16c853d001a 0x4861ee84dd0a19 0x534278872f1191 0xe7439983ed026e)) (q (w 0x2fdc06b8c9b0242 0x34c4065800306e6 0xdac69f8527001a 0x49e2db861c81af) (w 0xe744a584011b3e 0x12a402281210a1a 0x40464881e501ae 0xdc40738109021a))) (q (q (w 0x34ac001853f0602 0xdac69880cb0136 0x35e16c8527001a 0x23c39789fd12fd) (w 0x25fc1468d468243 0x7fc0908c9b033e 0x34a41df807f0a92 0x2c441a484011b4e)) (q (w 0x13c42db86210c3a 0x1ccc1f6814d1202 0xb645fb800d000a 0x23c69f8d310a4e) (w 0x7945ec83008253 0x2d20a3c2d91a2a 0x25fa05ac28d1a8a 0x48405a8c9b033e)))) (q (q (q (w 0x3c1a4807f11f6 0x17643118d290b4e 0xfac1fd81ff0426 0x2d4c18085c31526) (w 0x51c080847312da 0x2fdc1b8808f0252 0x35c16c800306e6 0x34c40658527073a)) (q (w 0x3e1b58d3f001a 0x9fc13e828d1a69 0x37140d584f88203 0x13ca094cd3f0243) (w 0x62c09b87e70b6e 0x34080867b0c76 0x23dc39c41019a62 0x1fc6948143028f))) (q (q (w 0xb64293807300ea 0xa2c229874682b3 0x182c490897f050a 0x109c5318d2882c7) (w 0x89c373850b083e 0x23c5fb87390516 0x59641688250f82 0x375c4bf85d90e09)) (q (w 0x58c0b28453050a 0x2642a080450202 0x34fc69581ff05fe 0x26c094800f0726) (w 0xdc404781591b02 0x3469880cb05b2 0x4061b5837317ee 0x634648804512b9)))))) (q (q (q (q (q (w 0x1524073810d073e 0x4a40ac81010602 0x32c695837317ee 0xdac00180d71a62) (w 0xb641b8808f0136 0x16dc52440d7801a 0x1434600894b0fce 0x3c1c980d709ba)) (q (w 0xdac69880cb0006 0x2922007c527001a 0x14342db80d79296 0x341c984dd0fce) (w 0xfec65541018a4e 0x16dc39784f1129a 0x18741a483670b92 0x149c1ce85910c46))) (q (q (w 0x13746008100821b 0x149c0068c9b021a 0x16ac2db8ad48203 0x27dc1ce88fb0c3a) (w 0x436293858d05f2 0x2fe44a680cd0d5d 0x16dc1a4836709e6 0x164430e86230b92)) (q (w 0x1120acc527073a 0x349c08084a9018e 0xc0c69f831f0636 0x34ac00680cb001e) (w 0xdcc5fb80030136 0x1f9a063c36b1a62 0xe4c16c810d0b92 0x4040948d8102b2)))) (q (q (q (w 0xc7c18d8d2717ee 0x3c18180031a7e 0xdcc04d8d2b0196 0x58e006836b1a62) (w 0x4dc1d68ac70835 0x242c2db84f31492 0x58c477841f0fce 0x360409481590726)) (q (w 0x34ac1818d3f0202 0x31c1b98bf70136 0xc7c18d8d27021a 0x32c16c800f0006) (w 0x3e006836b1a62 0x237c47d8537186d 0xc7c693832f0d3a 0x34c458f80030606))) (q (q (w 0x3400785c10b92 0x23c1b5809b1a7e 0x25ec24a40c786e2 0x7fc36b86f50fea) (w 0x31c3e0830100c6 0xa2c3238825105a 0xdcc5fb8c9b028e 0x17042968d2b0006)) (q (w 0x26c69f85c708ba 0x35241d18371011e 0x340078af51922 0x2c0c20840c786d6) (w 0x1b4c32f893d0316 0x114080c4950dae 0x34ac6a483a3018e 0x2bd464885c708ba))))) (q (q (q (q (w 0x1fc04d800d001e 0x23c1b5837317ee 0x15342a140c786e2 0x56638a85eb021b) (w 0x29e4693858d19d1 0x35542068d47083e 0x62c09b84f507ca 0xe7c0ac86550e56)) (q (w 0x34c40068b1f0202 0x34ac6c0804500fe 0x171c22e85c10b92 0x340078af51922) (w 0xdac1b98bf70136 0x58e0638371011e 0x4042f5839f0219 0x124c621850c821b))) (q (q (w 0x1b1438f810d0952 0x1f04412882d00c6 0x326c0a3828b0c8e 0x2fdc03f80c702c6) (w 0x1724695800306e6 0x171c22e85c10a5a 0x340078af51922 0x23c1b5809b1a7e)) (q (w 0x57a0b2c0e706e2 0x143452c894714ca 0x351a0afc94b04be 0x188c48781678b1a) (w 0x349c38f83490d46 0xc0c18f85ef129a 0x84411041699a62 0x60e6d381df0436)))) (q (q (q (w 0x27f437380750cf9 0x24244e7850b028e 0xc040ff8183083e 0xdc40478d3f17ee) (w 0x34a40af80451b02 0x170429680e702ca 0xdcc00180cb16ce 0x3c57a8d2b1a62)) (q (w 0x5a41b5809b001a 0x23c69f85c9163e 0x34a40af804506e2 0x2d9c2e0852d02ca) (w 0x34c41b980030196 0x340078af51a56 0x51a0b2c36b0136 0x23c48489cf198a))) (q (q (w 0x326c50e89fc82d3 0x5a4694816318d6 0xdcc5fb830103fe 0x14b469880cb0006) (w 0x34fc006800f0b82 0xdc4047816506d6 0x24240b18d2882d3 0xc0c636814717da)) (q (w 0x32c1b98bf702d2 0x3c2e0852d1a62 0x5941b58d3f001a 0x4320b4c371011e) (w 0x196428688df0952 0x1fc66d80c702c6 0x26c695837317ee 0x171c22e85c10b92))))))) (q (q (q (q (q (q (w 0x340078af51922 0xdc4047816506d6 0x1cd40ef40c782d2 0xfbc03983030602) (w 0x13d40c685ef073a 0x4dc32f8715128e 0x125c51f86d70d9e 0x31c694815f008a)) (q (w 0xc1b98bf702d2 0x2d9c69880cb1a56 0x11742e0852d0b92 0x3c57a8c910b8e) (w 0x59404d836b001a 0x29bc63b818c818f 0x28fc36b81370cbe 0x36040228149092e))) (q (q (w 0x1432086cc911a56 0x42408689450246 0x14340918512821b 0xefc1ec82188247) (w 0x1b3c32f815919b6 0x1140a484970dae 0x43469481231b02 0x4360848c911a56)) (q (w 0x32446c080450e7d 0x196c1a48c188247 0x351c14c8df51082 0x2fb450e8d29028e) (w 0x43420f81231296 0x2fdc69f8165018e 0x26c695800306e6 0xdac57a8d310196)))) (q (q (q (w 0x11742e0852d0b92 0xe006800f0b8e 0x2fb40a381a71a7d 0xc0cb81290a26) (w 0x32c00785c10a5a 0xdac698837317ee 0x197c0c74003801a 0x1dc5e480fb0dae)) (q (w 0x240422e8147002e 0x233c4ac8bed1a52 0x12a4699800d1296 0x255c49481370a22) (w 0x32c006400f9a62 0x34fa063cd310137 0x30c42d0410d8616 0x1e400d828f03fe))) (q (q (w 0xe8c6a48375011e 0x1b3c4d38495073e 0x1c7c38a871b0c7a 0x17242db810d0bde) (w 0x51c5fb80170c3a 0x240422e84011a8e 0x2d045f6800f1a52 0x252c4678959073a)) (q (w 0x34cc0068d2b018e 0x12a4511841f0006 0x3e69889570a22 0x255c00786b71431) (w 0x3e698800d0a22 0x164c1ce89a51261 0x255c52384010a32 0x342e88aa70196))))) (q (q (q (q (w 0x6f469f401b9a62 0x5665678079828e 0x100469889570fce 0x6ec0628d6082bf) (w 0x65c6128d3f135a 0x58e0948bf6818b 0x5642c98271018a 0xf7c0af85d90c36)) (q (w 0x34200839d07b6 0x31669889571b02 0xdd456780b5011d 0x1c7c351837d050a) (w 0xc2c0de85ef028e 0x12c40948bf71a7e 0xe741ee8c5d002e 0x255c6c08d33001a))) (q (q (w 0x18742e486230692 0x10c19540b59a62 0x125c073812d025e 0x4342f787150d9e) (w 0x1e646b08bb101ca 0x65c0b18d2b1a66 0x1e46958d810962 0x25b400b84e308ba)) (q (w 0xe4c1fd890109e2 0x27bc30e85c9016a 0x3604698800d018a 0xc00d80c71a56) (w 0x1e3205ac197001e 0x34fa062c7810c16 0x23439a410d836a 0x19c1ce83f103d6)))) (q (q (q (w 0xb32046c1f500d6 0xa7415180870102 0x10c04680b30156 0x342c23483651a4e) (w 0x2fdc0a28bb109e6 0x2d4c28281970252 0x34c408680c5001a 0x6ec69f404380f2)) (q (w 0x360203cc0431ac2 0x65c05a80790a26 0x188c04b84f480f3 0x67a040c363029e) (w 0x66c39d40b386de 0x2d66f387830f42 0x255c09d81991936 0x1e404081970166))) (q (q (w 0x214c0d588908167 0x4a66e28603021b 0x281a09dc5d10b7d 0x26546cf4159800e) (w 0x5964ca8a4882bf 0x1f320b4c43f004d 0x69c3fa41838346 0x66e2948a10831f)) (q (w 0x14a0dac395151d 0x1409240538a42 0x74e1ca8456824b 0x20a0f0c1d71a1d) (w 0xa3c35d4083835a 0x7f60d5892683d7 0x1e9a109c4c105a1 0xe6c0da4219872e)))))) (q (q (q (q (q (w 0x86e0d38de0836b 0x24a20e9c39903a5 0x4a40cb800d12ea 0x2cc03c836f188e) (w 0x1d4430182908443 0xdbc6238221029e 0x30e203cc0790166 0x3ec00b80b3899a)) (q (w 0x225c64d87471992 0x4dc40c87cb0ede 0x1d414586428443 0x30e454a801684af) (w 0x25dc34c84a90caa 0x19448842598702 0x62c0b7850900e6 0x1a8432a8653126e))) (q (q (w 0x62a032c6990d36 0xfdc356425d8e42 0x141c284847d0796 0x194c36e816d02de) (w 0x1fcc12e86570caa 0x1941bf830503d2 0x96414282870512 0x140412b87470076)) (q (w 0xdb404782211112 0x1dbc42b88950fb2 0x53c3c683570f96 0xb62032c1371032) (w 0x5be253816d877a 0x5c073846d15ea 0xc0068a950312 0x134c61c422180f2)))) (q (q (q (w 0x976049861084b3 0x3442580651171 0x56c4a080790006 0x2012032cd3102ba) (w 0x309c20a887504ba 0x1174277849b073e 0x3416c85c70fae 0x196436888a700f2)) (q (w 0x5740ad89410442 0x208407d81371a62 0x97e00180650c06 0x260c3a7887d17bd) (w 0x23c146828b10ea 0xa1412f852f06da 0x180c4298d310006 0x21ba12fc00d00ca))) (q (q (w 0x247c039807f1356 0x1684439841f0af6 0x99e32d89a70c06 0xe341e483cf1645) (w 0xdb4402427187d2 0x33fc68b827104ce 0x4dc00685b10a5e 0x1b440ae815b1282)) (q (w 0x1b2c18185e70cb2 0xd3c33086f70cca 0x53c3ca838106a6 0xc1c3f488a51a62) (w 0x214c32a86990706 0x2b644ce42678c06 0x309c12e808f040a 0x1174277849b073e))))) (q (q (q (q (w 0x3416c88b10b8e 0x88432c86d100f2 0x34c40ae815b1282 0xc41080fb026e) (w 0x29cc1e383f884bb 0x137c53a88910a0e 0x18d412e82670952 0xe0c1a9834f060e)) (q (w 0x5c07d825f0702 0x216c429807904b2 0x22943f4814f0f2a 0x88432a86dd0d32) (w 0xc03286031042 0x34c40ae815b1282 0x47212ec00d026e 0x30e415784a90172))) (q (q (w 0x97c33280170d02 0xe0c130834f044a 0x31a43e780eb05e2 0x16c412e87770612) (w 0x214c1998079001a 0x22943f4814f0f2a 0x1a6432c86370c96 0x180c41082210caa)) (q (w 0x56c4a0800300ca 0x97609b8d3102ba 0x30e42e184a911f9 0xa34105425f88da) (w 0x126c25a853300a6 0xabc23d80c31792 0x1984340870d0cda 0x319453582250cca)))) (q (q (q (w 0xd3c12f801701f6 0xc2c1c1837f04c2 0x1b4434c825d118a 0x196432a88df0c6e) (w 0x20843f488a50442 0x19430188530f2a 0x1e400685b10006 0x4c0a781370666)) (q (w 0x34c40ae815b1282 0x155c69083a680cb 0x30c17a85330416 0x1be4365868708c2) (w 0x1ab41c886a70ce2 0x141c27f847707f2 0x33ec2f7425d8792 0x73c645425f892e))) (q (q (w 0xdb40478c6d0e9e 0x99e429830b114e 0x23543bb427181f6 0x2f242548d7704e2) (w 0x99c3bb42718922 0x12442548d77096e 0x7c673426781f6 0x1346328ab50bde)) (q (w 0x2a545bb8267137e 0x1b3c32f86910e2a 0x117423482710dae 0x342d888c509e6) (w 0x194698833300f2 0x7e42d80031972 0x294a133c06509e5 0x309c1428875159e))))))))) (q (q (q (q (q (q (q (w 0x21bc03f8823125e 0x9c642988a701f6 0x50c63d80851281 0xe7c24d40859212) (w 0x1cc36782918836 0x21d4510892f0d32 0x21438c8b831a2e 0x33243a782711212)) (q (w 0x23c45380fb0922 0x9c6698885306da 0x13d43a783eb192d 0x7b4328807300ea) (w 0x22c44f2820504a6 0x7b6124836d114e 0x10ea129c28b1c11 0x7b215ac8750b1e))) (q (q (w 0x32b403f886f010a 0x924129874f056a 0x11a41388349068e 0x214c133845d08e6) (w 0x229c00f836d011e 0x12446988079001a 0xc65c80fb00ca 0x7b61d7839c803f)) (q (w 0x17420d87191282 0x1fc4338909010a 0x225c1248cad00e6 0x176006846908e6) (w 0x219c36789090521 0xe04039807f0d32 0x1741a38349125e 0x1e4006845d08d2)))) (q (q (q (w 0x3ec03284911a62 0x180c44b80031972 0x17603284f3003e 0xf44529887d17b9) (w 0x17b425a8556810b 0x784309825f0df6 0xc2c1bf8c65156a 0x342978085116e)) (q (w 0x32e407d8d310666 0x345c301884b112a 0x1964368863711be 0x159a042c6550d32) (w 0x12a445b88670e32 0x2f24181830b0746 0x11745678c651046 0x22a42e38a2d040a))) (q (q (w 0x18dc368808505b2 0x1e4006818d0cb2 0x32e407d80650922 0xa2414288970006) (w 0x1741468d17050e 0x21600f86031096 0xfac04b826f0b29 0x219c2238a810832)) (q (w 0x345c042807300fe 0x212c02e8285051a 0x7c30180651a62 0x1d1c129884a80bb) (w 0x3ec00f860300ba 0x21603c80031972 0xd1c1a48cc91095 0x1743a380850492))))) (q (q (q (q (w 0x32e407d80651a62 0x7e00f86030006 0x23c02ec36d1a61 0x11b4133401f803e) (w 0x34001801f002e 0x7c1b78c46803f 0x2e4342401f9a62 0x47417882c70902)) (q (w 0x12dc077830f13a2 0x1c5436b86910c9e 0x1bfc2f740658d9e 0x39409884a9010b) (w 0x1ba0f0c105000e 0x5fc09988cf011a 0x7840a281bf1762 0x7d40f88105000e))) (q (q (w 0x2445c483f083c3 0x2ec40ca81331252 0x7841b48145037e 0x8ec1c1869d11be) (w 0x34ac0828005050a 0x51a0f0c1f503e2 0x36040228d2917ca 0x24dc4948091010e)) (q (w 0x5140df86a1032a 0x4141a4836906fe 0x232133c1f503e2 0x5fc0ca806f013e) (w 0x7c40a281bf1762 0x34a449b8be4811b 0xdc4eb80910d42 0x138c02b83d7028e)))) (q (q (q (w 0x4142898d811712 0xdd404781f11a56 0x15e2548aab046e 0x15c00783db09c5) (w 0xc6998079025a 0x21202bc0c7020a 0x23c4eb869d11be 0x70c022814706ea)) (q (w 0x2340728057038a 0x7c03c81e104ce 0xc2c0638105000e 0x15e0018d331a56) (w 0x24dc0368a2702cd 0x275c09886a11712 0x3604022814701ca 0x140e281c3037e))) (q (q (w 0x9d46958105000e 0x3942d98c2480db 0x414003806d0256 0x2164ed85ee80db) (w 0x1a7409888df0952 0xd9c137837f01ca 0x35ac2f7408d8692 0x4c40e184a90552)) (q (w 0x6fc61240918256 0x1a7446f809101ca 0x1b4142826b0706 0x349c0468375011e) (w 0x7c03c80570656 0x31c08280070922 0xdbc6998d2b0616 0x237c04240578006)))))) (q (q (q (q (q (w 0x36fc022406d8d3a 0x275c6fe40858952 0x7e41ce859100da 0xec01f81471a4e) (w 0x31c03c80570082 0x2140018d330616 0x7c248836f1a56 0x1b60e2851280af)) (q (w 0x15546a48bb91a51 0x1b46c08dfd1326 0x2c446a389ef0802 0x34cc1858079073a) (w 0x342ec81fb0006 0x644095408d803e 0x188427a82dd05c6 0x30b41f8800d0bb2))) (q (q (w 0x7dc08280050b26 0x2344f780410726 0x34ac063808500ae 0x15e1b78491003e) (w 0x142c694841f1b71 0x243c35089371846 0x2a8a042c007000a 0x2362e88b6109c2)) (q (w 0x155400d8db91a51 0x23c003800500f2 0xb640468d4706ea 0x25d42e885c312fa) (w 0x36fa046c00d003e 0x291c139409189be 0x23425483251746 0x174416c80911b02)))) (q (q (q (w 0x7c006805712fa 0xb74155405786de 0x31fc55189a50c42 0x12cc0428d4716c2) (w 0x17446998d610612 0xb641ba808f1b76 0x12a47064085801a 0x6c1bf850d0d32)) (q (w 0x2146c086210692 0x25f42e885c308ba 0x3bc00f8079001a 0x34cc02b8d610612) (w 0x199200dc00306de 0xabc35186810e4e 0xd4c1a6871f105a 0x31450d894d069e))) (q (q (w 0x75c06181450b92 0xbcc17884f30b86 0x125c344814708ba 0x255c5778939038e) (w 0x7c03c800d0b62 0x34cc6b0830901de 0x35b40638d2b0006 0x124402b836f0036)) (q (w 0x20c0a280c4810b 0x1174351864f09e6 0x286c3cc88ed0e3e 0xbc2041c30901de) (w 0x1a8c348837f066a 0x117424b86d700ca 0x360404185c90b86 0x6c6958d6d010a))))) (q (q (q (q (w 0x15c6b080ef0612 0x183c03c800d0b62 0xdbc6998491003e 0x2094356401b8006) (w 0xfd423f83cd03d2 0x75c1128335058a 0x141c67e85ef0be2 0x1b7438a82f305e2)) (q (w 0x125c36b86cf0d22 0x12c428284910246 0x2cac316405784c2 0x2163e087c30107) (w 0x182c3ec80830dd1 0xa246fe4083810a 0x2ec402f8194810b 0x1f0c062814d037e))) (q (q (w 0x20b2046c34b069e 0xe0a048c8950c16 0x1b5c351837f00ae 0x15e258830b092e) (w 0x27e42b860b1049 0xf1c1fa847f1531 0x12542f785070a16 0x1a8436788df126e)) (q (w 0x31e25886990d3a 0xe0c13080850105 0x342d880c706fe 0x792041c09f0122) (w 0x1ac42a386330092 0xf1c2a683f51a92 0x142c0ff8533073e 0xbbc24a85f10a0e)))) (q (q (q (w 0x1a2436788df126e 0x1a7435085cd058e 0x2341bf894d0d32 0x3f46b0808303ce) (w 0x15c07380ef01ea 0x183c006845d08e6 0x12c4185809f0122 0x3141a687c28093)) (q (w 0x57c279814502a6 0x1242e185c9129a 0x7c03c800d0962 0x34cc695830b0036) (w 0x3652024c00306de 0x13cc0af85d902a6 0x20e00f800d0b86 0x1b60e2800f00d9))) (q (q (w 0x3bc042caef092d 0x11740368d611ada 0xc2c0248d810106 0x124400f80791a56) (w 0x6c1b780031a66 0x1a8c4e38c8e8093 0x36046b08ae50dae 0x313c26d8b470606)) (q (w 0x1ccc1c98561130a 0x117423981e502ae 0x17444ba85c305b2 0x3400d804912fa) (w 0xc699801f00f2 0x3c289401b86de 0xdbc00d8d3e801f 0x8142a789c48037))))))) (q (q (q (q (q (q (w 0x1b625888ec8093 0x34a2041c4b7015d 0x14346a3894b0436 0x51c04284a91802) (w 0x255c0418d61039e 0x11a402b8d81001e 0x7c03c800d08ba 0xc2c00d8bf701f6)) (q (w 0x3e69f80031a66 0x13c428683fb01ad 0x175c29684a9008a 0x7c248800f0b86) (w 0xb144db4057801a 0x304026802103ae 0x2f2424c8261044a 0x2a545bb82f305e2))) (q (q (w 0x197c34886cf0706 0x17bc38f87150d46 0x170c2e48057129a 0x1e4006830b001e) (w 0x3ec69f809f0122 0xc699801b17ee 0x351c4a38c12801f 0x320463f81351b02)) (q (w 0xdfc63483031ac2 0x1a8c36e86210692 0x125c09b86d70d9e 0x342e880fb147e) (w 0xb741378d2680af 0x25cc5198621154e 0xb6422e80570952 0x25f42e889750b86)))) (q (q (q (w 0x2fdc69f800f1a56 0x1e4001800d1a66 0x9ca007c01b003e 0x188402bc36106ba) (w 0x25f42e88a33011b 0x2be007801f001a 0x114a060c621003d 0x23c664874d0546)) (q (w 0x228c1ce87e706da 0x15c1a482d908d2 0x10244a3886c818f 0x2a5424d859f026e) (w 0x1a7c32a86cf134e 0x3ec1c0892f0d32 0x35c1468ab281af 0x16140638b11117a))) (q (q (w 0xd2440f80fb08ba 0x342e080c10c3a 0x2144007801f00f2 0x12a4057801b0f6e) (w 0x2743f740c18006 0x273c48488bd0e9a 0x34ea063c8a3083e 0x10439a802b0116)) (q (w 0xfac286839d1816 0x367437280c7150e 0x228c248808101ca 0x11a423980fb116e) (w 0x3041b6808f0bb2 0x1edc001881f10a2 0x3c25480af0036 0x39206bc00d003e))))) (q (q (q (q (w 0x4c4099834702e2 0xcac4e4824906c2 0xa44aa86511866 0x1fc0ff82150be6) (w 0x22bc2a58b63000a 0x1fc411839f0746 0x3ec42888a308ba 0x21b2014c08f103e)) (q (w 0x16dc1b6802901ae 0x11cc23480c10bb2 0x3425480af0f6e 0x6c00f80790006) (w 0xebc3724029801e 0x13d420d839d07de 0x336c43680c7128e 0x2ddc0398ab31146))) (q (q (w 0x28fc36b81370cbe 0x3ec5e4847308d2 0x1edc40f8851116e 0x6c03c8003001a) (w 0x306014845d001e 0xdfa06bc3270119 0x1b5c07ec6a30e0a 0xc0c06b8ca9092e)) (q (w 0x158c04640d78922 0x1e8406b8c4f020b 0x3c00d80790006 0xb642e8802908ba) (w 0x7c00680c112fa 0x4162e8810481af 0x48e0068c8f003d 0xe7409b8d570c39)))) (q (q (q (w 0x152465483d7147e 0x48c02b8237064e 0x120c06b8105189e 0x1744057897505b2) (w 0x117401480c112fa 0x7c03c8003001a 0xa6007801b0922 0x2be30d8b3309e5)) (q (w 0xa400f85c3001e 0xb448240c1801a 0x57c63c8a4903be 0xb642a483d70726) (w 0xf5c1f0800d0b8e 0x175c49688a301af 0xe72082c00d003e 0x3c0608105002a))) (q (q (w 0x24b42e185d71146 0x306006801f0052 0x2cca082c03f048d 0x3c091c4f31526) (w 0x228c2e185d7073a 0x3400f8029125a 0x4d6703818c8263 0x4c41c980291491)) (q (w 0xe4c5244167880e 0x22f40f5874c82e3 0x14346da8c7b111e 0x2ccc0478585018e) (w 0x31e409b81e506da 0x1e400184f302be 0xeb400f892d116e 0x21b400685c705b2)))))) (q (q (q (q (w 0x3c060813102ce 0xc40f80fb10a2 0x170c2eb801b0f6e 0x3400f8029125a) (w 0x175c091839c8053 0x7c00785c30a5a 0x278c3ce40c1801a 0xf3c1628052818f)) (q (w 0x1a642f685ef06fe 0x75c143828d11be 0x26645e886590caa 0x3ec03f8cdb12aa) (w 0x48e2c58a5e80a7 0x30620381710181 0x2aca098c0fb187d 0x12b20b3c37900c6))) (q (q (w 0xdfc1308525059e 0x75c03f899900a6 0x195434c89550402 0x49a029c0fb19b6) (w 0x2124421854b152e 0x2f2425484b100a6 0x7fc1c2839f0da2 0xfcc41181ef0cb2)) (q (w 0xe7403f8cdb12aa 0x11741b68975011e 0x7c03c80fb08d2 0x340608029001e) (w 0xfec5808ab080a7 0x301c2868c011936 0x205424884a912d6 0x49c5778494824f)))) (q (q (q (w 0x1a8c4ef41278bce 0x308c21286e711de 0x2a5c1fd8dae82e3 0x646254896b0a1a) (w 0xfec30e8a5f1749 0x62c09b84f507fa 0x23c03f81911216 0xe7c1d1881706da)) (q (w 0x2054404839d024e 0x7c03c800300a6 0x179c007801b0922 0x304234845d0052) (w 0x15942a44053801a 0x16dc02b87e7133e 0x95420f8b630876 0xf941f8840d000a))) (q (q (w 0x1fc0c5813709ea 0x1e4001836d011e 0x341c98407003e 0x12541cf83a3102e) (w 0x24e44858aef0e56 0xa4007801f00f2 0x202402980c108ba 0x124c3bd40578006)) (q (w 0xa6410d80770706 0x300439b841f1036 0x25ac6038c9b0a1a 0xc40480570952) (w 0xa42f3849100f2 0xe5c00680c108d2 0x5780a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1499314),(4,1026919682631073927),(6,242),(7,12483706967),(8,657604719695413264),(10,139102315454652),(11,14362787926),(12,111230030769542853118722102),(13,11946680407),(14,1271282688770091462077457424766480533688680471),(15,2064562),(18,846849518089030855946956030024),(19,72846340893923491622494343),(20,11946360919),(23,15827815375333176377361),(28,9335151511562943643855),(30,130304208887976),(33,936850987342897185),(34,1008923976758403161),(35,941344690761965702),(36,36574175471421784959868953),(37,26127374787068447398556334898398461925613466017809),(39,747805852612901954708832616486),(40,11806479221453327106080),(41,7379499318051550461983),(43,6567432746842649444383),(44,4543774787472882829970784222544007),(46,2064559),(49,71946493708433412669367604883407241247),(50,6957173539756478022558477596229657),(54,36574286124867380379582496),(55,111611974123661),(56,1085481323139833991),(60,1458209),(64,139100771729565),(65,460550267830307604527801688089),(66,5131749237812957813606754799583254),(68,1085492869622636697),(70,1139544861378568360),(71,1425454),(72,1523813),(74,1035929631336022183),(75,8744671025029327503514),(76,1094492918897762454),(77,16980287666),(78,86744597003439445391958033),(79,1523779),(81,10552379826725038841878),(82,7711585796857854591121),(83,11437274089914821189654),(87,1139545409993547963),(89,1094498418938814599),(90,86871888756769),(91,708186330525489717430808944659),(93,37887196794271075971447588481408286855),(94,239478555724302879372056982676053456799775627191435274),(95,282270278373146871828672757766),(96,115460667007055),(98,12483526684),(99,819742001720664094),(100,116560246309013),(101,139104530112690),(106,133605830647955),(107,68916778559840436117528754),(111,931005871429744064899861381174),(116,14430150810),(126,15976019912682977558560),(127,2398324455051618361358),(128,217903744076425397510779166734),(130,70124486732194071539032199),(134,1135030259721445407),(139,65289927304997658451706002),(144,1008908575474720799),(145,5132046379694514500566031740108832),(146,7674777888649368551563),(148,138553497755679),(152,103366957998188231465033759),(154,279803768244540444497489870862),(157,1139547611231699154),(161,8523422699330978586766),(163,12483428368),(164,1035928528602734689),(168,8855279415932480438384),(170,972895731106586825),(172,1035946125621125267),(175,1720459),(177,123157785853985),(178,14094532747),(179,589400132239903465968142454161895042842655),(180,8892375597402702815367),(182,124808999788679),(183,1022435327007178887),(184,5131749245369113148108956282322976),(185,6973707028360491966619),(190,1020135437826175646525613670425),(193,2398324453952106733582),(199,2398328957002448101393),(204,86871888822305),(205,9150670557827942711496),(207,123155906789409),(210,255044967790932804961032200217),(212,12987016787981636984849),(215,702614872478982169),(217,85771571437601),(218,75264598469620858474914005),(220,123155504037921),(233,8855410050012112601245),(238,194621209395299),(239,91819019944070),(241,98416089710726),(242,124804368777350),(244,14905419600110310195234),(246,8412670174545703395463),(254,626434233463505960836545110042),(259,2089335797133173826439968242941962),(260,10846928735012546469894),(261,10847144907794660253702),(262,15054083459546891345990),(263,1085494517078286505),(265,164715609380834053906844411840907626881046),(268,118210990121095),(269,34155069282441684479819793),(270,819750800968704134),(271,1035927981531660455),(272,10552339325116261589018),(275,71946493676246668789299004826024402958),(276,932325396946477086),(278,7870367244415686452791706793541649),(280,139104530333909),(281,297137347494716231541116469282),(294,968389930576674995),(295,2170465435547780508135207559380998),(296,123315045737123898500644930),(297,19646778751849431402987537),(299,19647258389713345988214801),(300,1121529912307687559),(302,144819968955466436776266768828562584764849401884943829866834477062),(303,511841506800300719987525046715560516452374),(305,279794095989347741577211330592),(306,500915584819723041118006952914951292125218),(313,124806650757288),(316,11142342363015744405542),(330,1116994966062047287),(336,279803768724178308412075098134),(340,131953275027600),(343,11289920815357093109778),(350,837769598330101906),(352,1089973376486105234),(357,62476231120297846563851675032787419202),(363,16980025523),(364,1884387),(365,1035945575864393792),(371,1523837),(398,9150422813660022513722),(407,11806208971939372072977),(408,136351858401432),(424,123617277192009961460531234),(429,139104395681965),(431,12986944724889504055321),(451,76473524271219989628461263),(453,136355885244595),(456,14794739153262386675778),(466,134706483388595),(467,12027736546106405347334),(468,1026944422649266333),(480,8486475169637500305608),(481,8486479672687237652682),(488,1121528814205984944),(508,123314123386407213708361757),(519,12322785372643577421855),(539,76473524289234388137943247),(540,1139547611097399503),(551,123155906756641),(553,1085494517279621265),(559,16913268832),(563,118211795427475),(573,931043344219167655751412285492),(583,9002984002601855721625),(605,123314123386405014953541657),(607,1499182),(610,1121521666105204940),(612,9335174030106943537182),(616,1026940026482163865),(626,75264524642103368145567896),(627,1117015867454570648),(629,819754099772031030),(635,124808127209626),(641,307039356319737415769300418588),(654,4316799350066922192914),(655,3579064710499651502097),(668,36573843430029008950460454),(680,119311441674439),(684,63174011941252126548869255),(695,1117024664621465800),(696,1117024664621465768),(698,76171477306276165937881288),(699,74962256293718157952106630),(703,279807093454649707523289243680),(707,111230473644485073642848303),(713,131957301805228),(717,1072128615399739550525145956374),(722,31435871780660690543067206),(738,1139544311555858619),(743,13724936101522781667380),(750,2398324453952576544793),(751,8486430102296889712670),(753,9298276039463032750258),(754,837771247731761298),(768,11843318655411645177888),(772,9150666050926625734753),(787,11843201539279130247199),(788,1035945575932190859),(790,14315123789751604543522),(791,2312442300355490579888528234397714),(792,14942159955973048975366),(794,15089887040847405711394),(795,3449143),(797,3514655),(798,3547439),(799,160950038534037874867708354574),(800,1026919683100868776),(803,23878683279857277890461727),(804,3547409),(805,3449113),(806,3514649),(807,3547417),(810,3383583),(815,3547423),(816,14499591230488700059682),(819,14499591248083033849922),(820,1801508028320399418),(821,13892796555),(825,11031603344631304355874),(828,3481903),(831,3186995),(833,1819518576525467666),(835,3187015),(836,3383607),(837,1400655222267117600),(840,3547447),(842,2515266397298923014271456770277404),(843,711649014735487006),(849,3547457),(850,968389381894381703),(851,14315123807345938333762),(852,3285347),(853,3318087),(854,14942313105852063088706),(856,15052993570294320398402),(862,34156139369251542462447686),(864,7747992842361058353166),(865,3514703),(868,3187027),(870,34155069282443334821085215),(871,3383639),(872,3449175),(874,3514711),(876,1040449725516685447),(877,702641815480746012),(881,3023201),(885,7564079388915934544008),(888,3449191),(889,3481959),(897,36574175493949131160223792),(899,972895730905047175),(900,12214837302),(905,4612122915974116933661),(908,1035945575999725773),(910,34155991763778151293124625),(913,1950094376806252576),(914,34156139261156903793066016),(915,11806208971389213605905),(916,626472622171585122908642083016),(917,3383631),(922,936862535436583047),(936,1134992876326101023),(939,684627416971264024),(940,1116992773347090489),(946,65289410679054060817121415),(968,86749762154834328348262425),(973,8412683685340961161351),(989,819740897712545809),(991,819735405792378934),(995,80273610948672),(997,2398346975798534291481),(1001,1008886590141939808),(1002,1117005969499996217),(1005,23879015370781403396653070),(1007,102266796220470),(1009,1135039611141693582),(1011,139104597442764),(1013,1135006073687965820),(1015,10551830369978246414353),(1016,123615100291544634567647238),(1019,1139543210634641553),(1020,122105197422654854925770786),(1021,53199119357155448965939336),(1022,123708950970513),(1023,4543715360910757142967413239840904),(1024,564568667998292479080297365648),(1025,133605831155925),(1041,26297162157928485549760526),(1047,837768498281513018),(1066,91282754745888277596069930),(1070,111611974221965),(1073,8486430115490425069607),(1080,96723363809133163582980128),(1083,23879015370789649801011222),(1084,125909115060257),(1085,138553901662310),(1087,9187573055923462873261),(1088,297137347494756763937762803746),(1090,113813212414094),(1101,1080962878159519856),(1103,326708294157513406181957256344753058005006),(1110,132506252337312),(1121,711652310518341665),(1125,131951059410991),(1126,16913121358),(1127,1026940026280878283),(1128,7600770210677578539041),(1129,2064448),(1131,16624574905800796888285198),(1132,9150621011627119288416),(1133,3088695),(1134,19647110820264355939172366),(1135,3449209),(1136,13909353974072781168672),(1138,1292599621294161976),(1139,3383599),(1140,12654903332112488210463),(1143,36574286124865180886564896),(1144,12986944725439260139551),(1145,13872496542763753201752),(1146,1292586425275514912),(1148,74962256293719262832951494),(1149,16979992749),(1151,36574286084320138245832736),(1152,16309215434),(1153,972895730972352647),(1154,8412692695292820635790),(1155,1508768004556062768),(1156,1026937277300465809),(1157,86749762154834878104272928),(1158,11142297321521979711530),(1159,11806425149669892284448),(1161,8412683683694915035271),(1162,123155906691105),(1163,1085494517749383337),(1164,1094477525801844870),(1165,11437526296992653131814),(1166,118211527385238),(1167,14508844018487257410519054),(1172,125359426371738),(1174,1139547611231568050),(1175,19647258394216945615552526),(1178,6752269527285920596103),(1179,3514721),(1180,124528694017792039813840928),(1181,1445708812874547232),(1182,3481935),(1184,138548264124550),(1185,1040449725382910154),(1186,1026944423991443609),(1187,13893214362),(1189,1026944424327389391),(1190,36574286084320138514333728),(1191,55915217450096557952253966),(1192,13577312604387119996945),(1193,8296213655892576140887563882962958),(1194,195611453197918226425913270294),(1195,2072805),(1196,9335065930524431892640),(1197,2810143),(1200,2547999),(1201,8892357587952331227312),(1202,1292563332980850710),(1203,2810191),(1205,9150593984536427307062),(1207,1117015865104793657),(1208,16980418748),(1209,1139547611231617208),(1210,16309330098),(1211,29319845722916825407553568),(1212,16107626608),(1214,1139547611231699122),(1215,19647258394225192422604814),(1216,34155733468823776722681870),(1218,1139547611231748312),(1222,2515308503280075497716417898545186),(1223,132506251927697),(1225,299615645461891771489036132384),(1227,1134992875118403645),(1228,19647110820264355939139598),(1229,9298276039463033012434),(1230,14508844000472858901004302),(1231,132505111175335),(1234,132505715417264),(1235,3481969),(1236,7637771781922016583734),(1237,1040445877024571527),(1238,136351858475181),(1239,123708816728209),(1240,64987400504012844940984455),(1242,113812742193233),(1245,455616342022563348727372857480),(1246,136346555850807),(1247,1134975283938926647),(1248,19647258394225192691040270),(1249,936862532081139847),(1251,1441255788969918496),(1252,1116976274834137143),(1253,73450582312183234219262006),(1254,14094393503),(1255,1085492868750647503),(1256,13872496542762075086873),(1257,108202661326189092844003375),(1258,11843354666614263267366),(1264,1466515),(1267,279794095952431733781381193750),(1268,19647258430258388293386262),(1269,1121529913046163637),(1271,16980476085),(1273,1085481323139809415),(1274,16980082797),(1276,132506252411087),(1278,1080959577744744497),(1279,1080965627274182828),(1280,136351656902713),(1282,73450656270314461604733078),(1284,972895730905194646),(1285,1040449725315760270),(1286,118211594215559),(1289,1139536064614637756),(1290,1026944424662982860),(1291,968389382498336903),(1292,1121521666642092236),(1294,1085492869623087313),(1296,11806425149670160719904),(1297,15101141152),(1298,1139547061408858329),(1299,12987016787981636993041),(1301,133605160050838),(1305,136905573990569),(1306,118211594494102),(1307,19647110851799450076315670),(1308,6715263390866586460175),(1309,6715398548333900587023),(1310,1445722007819452472),(1311,26599578134303431016529942),(1312,6973675491067398676618),(1313,4888575734109611359928573638164505),(1314,127007620407462),(1315,16980541613),(1316,14094549196),(1317,16926990841650492131688462),(1318,792356585258758941641747464221),(1319,1139543210836074669),(1323,34155991763778153507848224),(1324,1026944424662892697),(1325,132505110650929),(1327,596758433233301074223644999712),(1328,1040449725517127830),(1329,62871780463815627778539664),(1332,26599578080273431238426646),(1333,26296202859679909463449626),(1334,16926990841650492131721238),(1335,8523422699330979029146),(1336,26599578134303431016497166),(1337,29319698112917294823981078),(1338,26599578080260235488083990),(1339,26599578080272879938953242),(1342,7933036814230610911367),(1343,1121529913046376658),(1345,70126220951324129169359015),(1346,118761685926023),(1347,114363102478471),(1348,623996742093014356311664099535),(1349,1044962122311327951),(1352,136904298914000),(1353,15906521293),(1354,10551929453568162258970),(1357,13208413754460270772294),(1358,9335174030110903435433),(1359,8560329705974532849870),(1360,1040455772629557383),(1363,139104933011692),(1366,36574286156395326617550880),(1367,968388282986668167),(1369,1531950),(1370,11437373169657520209951),(1371,36573843362462369485094944),(1372,139104530301141),(1373,1040450275608510671),(1374,1121528814205984976),(1375,1085481323207401670),(1376,8523368657784717525126),(1377,10551893412126692425745),(1378,65289927304997659861041304),(1379,1288108110657085466),(1380,1261651),(1382,76473450461714700194660496),(1383,1085492868750647441),(1384,571996609764109550677863374870),(1385,9335174031211086119112),(1387,1121529912979284173),(1389,1040449725516931207),(1390,9187573055923462873301),(1391,139102516641946),(1392,139104597008541),(1393,100953275899579284265820174),(1394,12618009843415447429145),(1395,1121529911972421813),(1396,36573216146123571549315086),(1399,103674723629439686550159392),(1401,8265082710607321956496),(1402,133605831139506),(1403,133605831139509),(1404,96718677764131256539545629),(1406,1139547611030266060),(1407,1720347),(1412,680011),(1413,34155991687204313848217632),(1414,118211594018951),(1415,1139544311555858642),(1416,139104597450957),(1417,972895731106177177),(1419,132506990485680),(1421,1139544311555875029),(1422,1044962120432017577),(1424,7261830577983853547571568783458310),(1425,103375628089503363965288518),(1427,113647623771502378138214455),(1428,8892371093253520957623),(1430,133605830836341),(1431,8966135551548611543186),(1432,127008761258150),(1433,139104060137627),(1435,215421214094086426220741001247),(1439,1139540460647637147),(1440,1085492869623087264),(1441,12618036865563303231567),(1442,1085492869623111840),(1443,1121521666105114777),(1444,1261643),(1445,10551929468962868559903),(1447,113263389130890),(1449,16308740243),(1451,139104932552885),(1452,139104395567261),(1453,14362001441),(1454,65288746528717261354746001),(1456,76473745663681218561597640),(1461,10551785325185745502233),(1462,9335174031210213744855),(1463,968391031765778567),(1464,9335174029560946196680),(1465,123616834470152191827386402),(1466,8296297843674519892463142905856032),(1467,10551929453568162258958),(1468,67707557569739948162424879),(1469,819750800968704143),(1470,134156727894231),(1471,1040450824424702118),(1472,9187564043225576104141),(1473,76171514199763214113824972),(1474,139104530219221),(1475,1121528812326559913),(1476,1117015867454570701),(1477,9150634522432981614804),(1478,1040455773166624934),(1479,73450766964290252902662348),(1480,1139544858627047580),(1481,34156139369260888915304480),(1482,12987052816778589241376),(1483,113808983597127),(1484,1044962121035997319),(1485,69823804979453883109982342),(1486,14429937811),(1487,1040449725315375251),(1489,1121523315305160857),(1491,63169953139549035506647062),(1494,9335174031209408151704),(1495,127008760782983),(1496,13557293213),(1497,8486511180284925698087),(1498,1094500067468443802),(1499,1121528813870399654),(1501,1040450824827379878),(1502,76171514199764864320585902),(1503,139104597008563),(1504,138552291049550),(1505,927828394320977935),(1506,12322888959833724805134),(1507,13577312602188029632529),(1508,12617969311018801094687),(1509,837756402579759239),(1510,12987070831177165439005),(1512,26296202859679909463449614),(1514,927828388952268815),(1517,810742502202261534),(1520,1035945567341568064),(1521,8892375604000980631728),(1523,8744783635362990448843),(1524,7600878270131204579382),(1525,963149692244623915106269544454),(1526,1026944424327389329),(1527,11806208971939774726173),(1530,1139544310817661106),(1531,12483543070),(1532,945858186933665938),(1534,14094393501),(1536,1085492869623120084),(1537,139104596959389),(1538,9150422813659485626426),(1540,1117024664621293736),(1541,1117015867252736089),(1542,7896134288640320413774),(1543,75264635367604908268863694),(1549,8855364996965891448886),(1551,8412728725739174199456),(1552,7600878300365559554063),(1553,12987016787981637378080),(1556,708166386717913395039578611738),(1557,1103480874954039442),(1559,1117019159009247337),(1561,1026919682631073959),(1562,9150548930945954291766),(1564,133605160050823),(1565,123615100178952994481725446),(1566,13557522589),(1568,7674777890850203615367),(1570,9298194954326089850951),(1571,16912728094),(1574,75264524642109965081100456),(1575,1139547611231748280),(1576,963870386016215063),(1577,9335061411529963667552),(1578,255032272593907155633241767950),(1579,9150620988537844391975),(1581,16309215386),(1583,279803768724178316658479456278),(1584,12322780866295170981919),(1585,100949106358957323512569887),(1586,11437373169657520111647),(1587,3367548648892260790728930442054176270729756678),(1590,2398328957001978265617),(1591,16711983320),(1593,9150688561780017922200),(1596,16308986003),(1597,1040445877024596103),(1598,8892357580805170086023),(1599,1121530463808970936),(1600,1121530462734844057),(1601,72846304049984285953097870),(1602,1026944420635943057),(1607,139104933011644),(1608,14362820694),(1609,136904835883177),(1610,932355633516232839),(1612,1026944424595849423),(1613,125359426314385),(1616,14757953769650516557876),(1617,122406174417886809864421391),(1618,139104530112700),(1619,132506251952273),(1620,963870386419859479),(1622,14508844018487257410486286),(1625,16913465464),(1626,11806461178467179749408),(1627,9150404801458388541468),(1628,16912924726),(1629,37783396393906147640672288),(1631,10588822942266880737311),(1636,2398346971400487747601),(1639,1121528813870096557),(1640,12987052816778924843040),(1641,9187527987483609186358),(1642,1121528812259319953),(1644,711652309847171095),(1645,10551893420373096783894),(1649,1139543210835968173),(1650,8892357563211104788625),(1652,1139543212715278509),(1653,23878683284360327426474001),(1654,9150404794861318774800),(1662,206716307021912),(1668,5829828728713110102049),(1670,55617266144289887205113992),(1672,12322906970383876186126),(1675,16913399920),(1676,113643491624268673533354039),(1677,9150512902143969075257),(1678,9335174022960654942376),(1679,1121530463137374361),(1680,279803768576604364068803043350),(1681,16912310336),(1682,102264380407942),(1683,102266662387880),(1684,13825949774),(1685,16644522104),(1686,106691651544554202632413198),(1688,2064570),(1689,12483739702),(1691,7600896314764337471503),(1692,8855473044873370263623),(1695,1523776),(1696,76473745663674068514472104),(1697,5132066197314019215469570044534936),(1699,16107651184),(1700,15436562534),(1701,9298276039463033053394),(1704,9150593986187239162008),(1709,1040450275608486038),(1710,74961665925842512922214550),(1712,12483493912),(1714,163425616196627736531044589574),(1715,133605092483211),(1718,1117010367815549017),(1721,963853891262038105),(1722,8486466127797655748697),(1724,8412728725739240947857),(1726,9150666047630171045977),(1728,15033909344),(1730,1134992874514653248),(1732,126456320942227),(1735,1499200),(1736,139104597016685),(1737,1080966725309087856),(1739,96723215973969593341706272),(1740,945854338441560198),(1744,65289853522512868277403784),(1746,13758849163),(1747,13960339595),(1749,13577312604388730609711),(1752,8412728726839155613899),(1753,9335147001365910921423),(1754,72846304000435343800713398),(1755,16309199054),(1759,123709554942105),(1760,534854175943384603354314457224),(1761,118761685377159),(1763,123155906379809),(1764,9187573055923462799541),(1765,75264635376620353927921863),(1767,16926990787607296603275286),(1768,65289927079803932852248712),(1771,8892168412026620747834),(1772,1044962120432033961),(1773,86441110935733452277014553),(1775,8855473083357954695207),(1780,8264961087019841667105),(1781,9187564042676491460815),(1783,4665484102188652763256395961466894),(1784,34230825868731988208249214549339930655),(1786,10551893412126692392977),(1787,10551749296938616537105),(1789,12359674331350228451345),(1793,1067478470241116360),(1797,1121528813870252205),(1799,684582329947250705),(1800,9335137963375833579550),(1801,86441406191734919298015257),(1802,71636418373601597629653014),(1803,123709554925713),(1804,123709554942109),(1805,1139543212782403790),(1807,7747988333813628657678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c093c07f1565 0x117400780790323 0x23620dfc0570182 0x179c2488d7d0a86) (w 0x23a0e2c54d0962 0x151c1b681ff12aa 0x1d1410d88aa838f 0x143422881c717c2)) (q (w 0x3ec248854d038a 0x7161d1839f0952 0x1c7c051c65f0145 0x16dc0df81c50bda) (w 0x1e400687e70b92 0x304014800f003e 0x15c07d80530726 0x314c107808e837f))) (q (q (w 0x16dc0ff862112aa 0x221c2ae85430a92 0x64407d839f0746 0x7c03c81bf1802) (w 0x304234845d001e 0x15c0298397001a 0x14e01484b10952 0x28e5e480a30dad)) (q (w 0x1e402b80fb00a6 0x14e060845d001e 0x10a45e18d1110a9 0x326c1b68731011e) (w 0x101c3d981710f52 0x24e439588e70f5a 0x2b3452c40578f42 0x300464d817186da)))) (q (q (q (w 0x16dc0464191943a 0x114c2a181bf8546 0x297c2c5839d0aba 0x3f437341c5959e) (w 0x109c477850b0b92 0x6443d481c50e62 0x12541cf85df00ae 0x21466c89390d9e)) (q (w 0x1eb4234845d080e 0x215404740578f42 0x269c2cf836d0af6 0xe0c34c869f11ce) (w 0x1ecc398841f0532 0x1ea46008c9b0a1a 0x12a425b84b10ea6 0x1eb43d087b100ae))) (q (q (w 0x1e400180530f3a 0xa4007801b003e 0x340608469080e 0x1924025838080a7) (w 0x1c2c14c86a30cbe 0x143400c881b083e 0x12a44b585e91802 0x205440584070922)) (q (w 0x179c676830b0f7a 0x4dc5a4840c8033 0x2740318ac30d8a 0x1ef4405836d011e) (w 0x10a414c80771026 0x3e40798bea8097 0x1cac6fa822d081a 0x1b74351865f02ce))))) (q (q (q (q (w 0x1dc21388f10dce 0x300450e817080af 0x205c40a804b1036 0x204403b81010746) (w 0xccc676801900ae 0x1ef440585e71402 0x2a7a00cc30b1026 0x2e2c27189a5037e)) (q (w 0x23ec15180088097 0x2c443fb87bf0bb2 0x12c6da839d1b4a 0x23c03f8101073e) (w 0x1174203849106da 0x11a440a8acf08e6 0xe8c09381008097 0x12e22e804b102e))) (q (q (w 0x23c03f828d1a59 0x206c2128c2306da 0x6464d88110096 0x11a400d80c71032) (w 0x3403c800f08ba 0x3042f38a01102a 0xa4029830b003e 0x6464d896b0006)) (q (w 0x1e418588151032 0x11740078491003e 0x280400680c108d2 0xa402980c70bce) (w 0x28a00cc0030036 0x211c64d88430962 0x274047404b81f6 0x30041b6841f109a)))) (q (q (q (w 0x12a4258896f0a1a 0x37d432c86d11792 0x211c07d804b0e76 0x31c00c88091096) (w 0x117423480531402 0x1e4001800d0182 0xa42f3800f0036 0x27e421b850c8033)) (q (w 0x1d7c4a38a588097 0x2f2451f8065026e 0x12a407d88470c1e 0xfac400895880a7) (w 0x11742e184f10bae 0x16c4040804b00a6 0x6c00f8079001a 0x2024014800f0666))) (q (q (w 0x6441f88470006 0x17ac186825c80a7 0x237c31b86dd0bde 0x29dc00986590caa) (w 0x1e0c09b87c7152a 0x2ff4279815f0b92 0x1e42d8845d0b86 0x202407d8845107a)) (q (w 0x31e401484b10006 0x2ed202bc00d001e 0x21343e389f3128e 0x2ddc0d483ef00e6) (w 0x4dc32f86dd09ea 0x2f2451f86d70d9e 0x1e40068c7900ae 0x202407d8847001e)))))) (q (q (q (q (q (w 0x1cec00c883f0006 0xa402988430962 0x280425488e480a7 0x4dc64d804b152a) (w 0x170c27988430b92 0x1e4006845d00ae 0x202401485e7003e 0x6441f88470006)) (q (w 0x1cd43e3405780a6 0x2ddc1f7844100e6 0x197c4a384f5176a 0x2f2451f86d7026e) (w 0x202407d884700f2 0x3c63c80530006 0x15c0068019107e 0x12c4025884280a7))) (q (q (w 0x211c41f80530952 0x64014801f001a 0x1d043f78ab280a7 0x2ddc03987351212) (w 0x3ec258800f00f2 0xa42f3800312d6 0x25c31140578922 0x195434c837f0692)) (q (w 0x11a41f787d300ae 0x251c27984f5176a 0x3c63c805300f2 0x7c254804b12de) (w 0x179c00184b1001a 0x14cc1d340578052 0x25c061849a812f 0x1c4433f847b055e)))) (q (q (q (w 0x7a431a862d0d56 0xe0c1628353044a 0x237c368869906fe 0x1e2432c86550026) (w 0x2a545358dcf0fa6 0x15c09b815d029e 0x1f444b5896f01f6 0x16c4001804b1106)) (q (w 0x124400f860f00f2 0x14c00c85e70666 0xa425a84b10952 0x15e006800f18f2) (w 0x3ec39e8c6d1565 0x1d8c4068d1b1936 0x12c44ab805710be 0x3c00f8003096e))) (q (q (w 0x14c00c80290bce 0x2144858b4a80af 0x253204ec0fb012f 0x1342e480bf058a) (w 0x2ddc55a80210b86 0x242c344849908ba 0x7f449c8aef010a 0x7c03c800d0b62)) (q (w 0x3ec014800f0666 0x203468d809c8043 0x179c00f80790006 0x15c02980190052) (w 0xfe43518b74813b 0x1b438f834f085e 0x28e2f7894d11de 0x369c39b8c7b0f7d))))) (q (q (q (q (w 0x1c8a060c41f0866 0x2dcc31a871f06a6 0x13ec21786b10596 0x30e668850b07ea) (w 0x1b7c46f8b2d11e5 0xb6440b854f0186 0x183c03c800d0b62 0x20465b83170626)) (q (w 0x202c2f3801f001e 0xc40d88130f7a 0x28ea061c0290616 0x1b9c11380730286) (w 0x32c04788f1051a 0x206c061836d0182 0x27463c805700f2 0x7c4ab800d001e))) (q (q (w 0xc2c40987bd1016 0x306001802900a6 0x30ec047835304ad 0xfe467680930c6a) (w 0x4c1e2807113e6 0x32e04d801e8187 0x7c30e8401150d 0x206c06080a281fb)) (q (w 0x1ef4405805700f2 0x1724040877f1026 0x4dc0fe87bf01fa 0x7c0148053128e) (w 0x340078c791b4a 0x31f404e83eb0006 0x251c09b81fd0f7e 0xa400183eb1b4a)))) (q (q (q (w 0x27463c80530196 0x7c4ab800d001e 0xb2418b80c281fb 0x30ec4a982571216) (w 0x89c3738cd107f2 0x1cc049808f0516 0x4c03889f30e6e 0x179c4e78da70f7e)) (q (w 0x1ef440583c512ae 0x172405140c39026 0x30c40d80c10fce 0x202c3de88130efe) (w 0x14c01480790006 0x2040068c7900ae 0x32c07e839d001e 0x28e04e801f12ae))) (q (q (w 0xc2c04283890041 0x7c03c80a301f6 0x8602b80530052 0x1e407d830b012d) (w 0x15c0298029003e 0x4dc52c8c28812f 0x28e27884f307d6 0x251c20b8137158d)) (q (w 0xe7c6288a5907d6 0x28c22e8495092e 0x28e2488aef1216 0xfac6d28a870f7d) (w 0x252c0518a0114b2 0x255c04b88110096 0x15c04e8c790042 0x7c03c8003001a))))))) (q (q (q (q (q (q (w 0xa42f3800f0036 0xdfa010c0530196 0xd3c163853313aa 0x117459185cf004a) (w 0x170c34386c90e1e 0x172435386ad0a06 0x17bc1fa847f079a 0x1c7c668850b0be2)) (q (w 0x342d886d70dce 0x6400f860f00f2 0x1eac3d187a10f3a 0xc00d8021018e) (w 0x10d2029c0290962 0x2dcc31a86c70e4e 0x13ec1fa83f90cce 0x1cc43fb87b280af))) (q (q (w 0xf14218842f073a 0x1eb4668850b00ae 0x12c43d587a30f2e 0x147448d4057850a) (w 0x125c01280f50a66 0x1ae4106845d0792 0x8bc2e486350b86 0x1b3c46f85f10bde)) (q (w 0xd3c02b86dd0dbe 0x3c199801f001a 0x1eac3cb879d0196 0x98434884b10032) (w 0x14c351837f0706 0xa401080c70f42 0x9603c80030036 0xe740e882290e69)))) (q (q (q (w 0x1a5c54383eb14b2 0x144c3d6894b1b4e 0x1ea4025894b18f2 0x1e940408779004a) (w 0x6406580210f5a 0x3c00d801f001a 0x172423685c2801f 0x1c5400dc5ef0033)) (q (w 0x34001800f002e 0x14bc16c8af48043 0x19b417782770416 0x5c2d886610c5e) (w 0x960068003001e 0xa0c2ec803d0c45 0x23c23680990b86 0x1cc01282230512))) (q (q (w 0x62c07380f101ee 0x8432a86890312 0xd241a78353050a 0x7c03c837f0706) (w 0x34001800f002e 0x1a7446f801a8043 0xc00780170042 0x56c0f2401b801a)) (q (w 0x861108c5b02ba 0x33f438f865f15ea 0x3c00b801b105a 0x253200dc00d0006) (w 0x5c03c834d0032 0x660068003001e 0x56c012c3bd03c9 0x39c62d84a702ba))))) (q (q (q (q (w 0x17bc38f865f0312 0x2bd42e182d90b92 0x6400d880708da 0xc007801700f2) (w 0x3340f2401b801a 0x2e3c27984f107da 0x2bd461c84a305b2 0x25d400f8bf508da)) (q (w 0x34001800f002e 0x6e00d84a9007b 0x5740ad822103c9 0x1f0462d863b15ea) (w 0x1f6448d860b0d1e 0x6c0ed81d70f7a 0x34001800f002e 0x2e7436c81e48037))) (q (q (w 0xf416c84d11b4a 0xc2c699846d15ea 0x3c00b89751402 0x12e2f3800d0006) (w 0x129c0ae83bd0d2d 0x1342029c46d18b6 0x166c3a987310fee 0x19b4105811d0516)) (q (w 0x18bc33080010172 0x12a417982f1044a 0x1e5c14286910c9e 0x56c02940018f56) (w 0x1e7400080e718b6 0x629785b106de 0x316c25381530049 0x18ba012c46d1ace)))) (q (q (q (w 0x3584112811d0172 0x39c08382f305e2 0x2445fb87c1004a 0x1a441c180011a66) (w 0xd3c1a986a30c9e 0x642f7894d0e3e 0x170c16c84a90b92 0x16c42368af5007a)) (q (w 0x5c4ba801f00f2 0x6c0068003001e 0x55c27940018096 0x94089810f03ca) (w 0x5c2368af505b2 0x660068003001e 0x8845a9815f03c9 0x11b46998bf7018a))) (q (q (w 0xc007801715ea 0x843bf401b801a 0x197c00d80810ef2 0x12a42e485ef0e3e) (w 0x11b457a803d0b86 0xc0078017003e 0x400c804b001a 0x35c70186228003)) (q (w 0xf44ba8bf51202 0xc007801708da 0x2bc00cc01f001a 0x5c23685c3003e) (w 0x34fc0068003001e 0x6469540018002 0x3c00b846d125a 0x2bc006801f0006)))))) (q (q (q (q (q (w 0x11b449685c31a56 0xc0078017003e 0x1522000c001001a 0x2bfc0004019933e) (w 0xc007801708da 0x2f9c27a4001801a 0x120c5244003944a 0x144c4ab8b410892)) (q (w 0x7e1d188768037 0x20e2010c5d31b95 0x171a012c75d0632 0x190201ec4710576) (w 0x25f46478aa704de 0x65c0bf819e8097 0x15e06387b680a7 0x22f203cc295100d))) (q (q (w 0x20640d884d0616 0x162c56783d508b1 0x2a9a04bc5a90b5a 0x1d9a04ecc8f04de) (w 0x185401740a38306 0xa641c087250d42 0x16ac11f85a6805f 0x28e05188108173)) (q (w 0x21a2060c1d51375 0x300a061c7b300fe 0x175c5df40c78bb2 0x143424f83d5073a) (w 0xc2c34489388197 0x11a400640d79236 0x3d61b9891481e3 0x1eba07bcd3910d1)))) (q (q (q (w 0x208207ec81701f6 0x31142d241018fbe 0x6c43a0410790f6 0x43e0d987891086) (w 0x56e3bb86050eb9 0x59e01d81c30259 0x158c5c980391a51 0x313c6a380430a9a)) (q (w 0xc9c5698d810802 0x138426c84df168e 0x2db42548aa70b0a 0x416b86411466) (w 0x34c42e88957013a 0x5cc2894039801a 0xff42008d4309ea 0x15a42b18b7105b2))) (q (q (w 0x323c5538c4f07c2 0xb5c3208a3316da 0x17444ab809d0002 0xe601c800d1a62) (w 0xc842f28b5306d1 0x416b86410072 0x255c0068c8f013a 0x2fa407e40399a62)) (q (w 0x177c24b84951792 0x108c1284043892a 0x324207ec5070a16 0x5c625484b11872) (w 0x74a0b9c3630331 0x28542228bed08aa 0x14320c1c9af183e 0x241c5e241919bd6))))) (q (q (q (q (w 0x67442341a98a9e 0x37a0d8c7ad0f16 0xb7c09640df986a 0x174451941b38266) (w 0x7161568000837f 0x71e40481a70e6d 0x1e3a0e9c1bf1a81 0x25420f0c7b3033a)) (q (w 0xa342cf41e78852 0x9ac05582a883d7 0x106c02f8ac083df 0x20fa02fc9031286) (w 0x12bc1fc41f791a2 0x20fec50911e2 0x51a105c00d0566 0xb746a0420d86d6))) (q (q (w 0x323c4b981bf18de 0x86e2c58622837f 0x11b45068b290439 0x26942a4899f0502) (w 0x86c1ce83b10aba 0x1e2210ec9711426 0x42c3e34221835a 0x2c445a742258206)) (q (w 0x8b61b580388453 0x6fa117c46d1619 0x8d462641bf813a 0x22a2124cbb707a2) (w 0x69c3d942518c06 0x1e7212ac84d0e92 0x22470741c7838e 0x22212ec8470e76)))) (q (q (q (w 0x68c0d3872d0e86 0xb8c0bf425d84ba 0x38e005806701c6 0x9861458075044d) (w 0x1eda133c4830259 0xa9a135c7750346 0x2c464d81ef03ea 0x7b2137c445039e)) (q (w 0x2d7401b8b890916 0xa9c0fa8235126a 0x9bc08480b103de 0xba0f6c08b0076) (w 0xdcc227402f8866 0x9be01589c283df 0x29f2138c46d0019 0xee448989090dd6))) (q (q (w 0xdcc43c803b0116 0x9de0848b6f032e 0x292140c31b1a19 0x9a4055890901c2) (w 0x138a034c7fb00d2 0x2d7401b80e1075e 0x1a40048211126a 0xdcc0cf88790502)) (q (w 0x3d4045803b04ee 0x296084822d032e 0x7644168825044d 0x18f44bb827b0672) (w 0x141c373865f0316 0x95a07ac4a917ee 0x9de31f833d066e 0x14c4189824f0b05)))))))) (q (q (q (q (q (q (q (w 0x12542f585ef01e6 0x140c23b847f092e 0x1bf438f850b085a 0x20cc11386d70dce) (w 0x20e441287c11062 0x8343078277105a 0xf1464884a91512 0x2fdc1b8808f07b6)) (q (w 0x169c2c28d8101ea 0x1cc04583e50552 0x1cd41428a87011e 0x2e6412383db06e2) (w 0xdac6c78b8b09c6 0x88c052822d0026 0xb0207ac31f0422 0x26c4180836b045e))) (q (q (w 0x122c072816101ea 0x84418f89350266 0xdcc084800703e6 0x4241388a1683e7) (w 0x22c04982a8841b 0x156410b82a88447 0x8b42b883e31212 0x11452f4217875e)) (q (w 0xc0c4e7826d1a56 0x6cc09982170012 0xdac0f980a50212 0xe74116820d1b1e) (w 0x9b42d3421787d6 0x1c44f98093054a 0x24c11189048127 0xebc10b8b8b119e)))) (q (q (q (w 0x8340f983eb073a 0x88c6204093845a 0x138c1ed83af157e 0xdc41544217845a) (w 0x2463e822300d2 0x24c10b81b31b82 0x8340f98109000e 0x9a43128d3080d3)) (q (w 0x24246809384da 0x7cc08481b3025a 0x22106c06906d6 0x1224095831b0126) (w 0x424034820d0916 0x99a034c36b03e6 0x8bc3cd4093890e 0x13cc09b8a428257))) (q (q (w 0x11746368147088e 0x4ac648808301da 0x2fdc0d18319001a 0x7d40fc8d268107) (w 0x23c1b982fd0106 0x34fc6958d6106e2 0x34000836b0562 0x273c6744083845a)) (q (w 0x340fc858d1572 0x273c05c41f39a62 0x30205cc1f51572 0x5a426e80f502c2) (w 0x7d40848007073a 0x2e14151823f007e 0xdcc11f8b9905b2 0x162c08481f50256))))) (q (q (q (q (w 0x13bc58740c18172 0xb6407acbb5073a 0x2a1c2d689170ad6 0x4ae05c858b03ea) (w 0x30409585a3048d 0x7cc693803f0172 0xadc69882fb05ee 0x3400080830562)) (q (w 0x16f420984f0807f 0x15bc1dd8aa1006e 0x914108822d07ba 0x3940bc86228107) (w 0xe741f087650266 0x2a1c1f585931572 0xfc00381090106 0x90c12281f51a62))) (q (q (w 0x415882b71a4e 0x1c1c6b64083801a 0x237c2f880b98952 0xc640d1890f0d3a) (w 0xdcc5fb80831ac2 0x8b46958d3f0a9a 0x415b803f1a8e 0x8b405c4083801a)) (q (w 0x2e60068001056e 0x65c0f783870a25 0x2e438189930b0a 0xa346988d610632) (w 0x8b4695854f1a7e 0x3400082b71a8e 0xc7c08240c1807e 0x20c5cc8d490182)))) (q (q (q (w 0x8440fa8371011e 0x415882b71a4e 0x326c0344083801a 0xdc45e582a90392) (w 0x8440fa81090176 0x2e6411e823b0446 0x30425f4069847e 0x2e641b98d4900d2)) (q (w 0x349c0fa8083047e 0x415b82b1007e 0x68c4704069801a 0xdcc2a68bf70be2) (w 0xc640608d491732 0x34ac69f8d610172 0x7e401f8d47045a 0xadc1b8808f00d2))) (q (q (w 0x291a041c00d0002 0x1a46988aa10b72 0x2e60068001056e 0x2ee1d7804107c5) (w 0x2960cb89450149 0x10dc6c0804514ad 0xa34698800d083e 0x3d2060cd471a7e)) (q (w 0x30405d8a8707d6 0xb641b8808f0e0e 0x35242a781f10ae2 0x351c1168d2b0172) (w 0x7e404180a5007e 0x415b8d3100d2 0xe2c27940bb801a 0x70c0e48bcb148e)))))) (q (q (q (q (q (w 0x360438e814703da 0x2a1c1f58a5909a2 0x35242a78371011e 0xfc6a3822d1a56) (w 0x1a40fc8083014a 0x12a400082b71a62 0x30605c800d0176 0x107c21b8a571b01)) (q (w 0x29405d84a90182 0x20c05c8d490a9e 0x7e41b8808f051a 0x34c46958d4700d2) (w 0x3400082b71a7e 0x295a01fc03f045a 0x28f44874069851a 0x2041c319096e))) (q (q (w 0xfc1b58d250572 0xe2c5c8403f801a 0x5340008d310562 0xdac01c84f109ea) (w 0xfe006803f07de 0x1334052c1970a21 0x1f1c0ce86da8173 0x3066a58a848177)) (q (w 0x14637386a300a1 0x2f2207ac601121d 0x9cc5db41058952 0xc43cd41099866) (w 0x4ae5c68b9b16f6 0x127a0aac1550781 0x86262839d0042 0x12620b4c1cd0305)))) (q (q (q (w 0x35920bcc3a30962 0x24bc12b89c10046 0x1424280861912fe 0x1d414582610dce) (w 0x60e18782f28047 0x70e48d830b0d15 0x1b7424c8b970a15 0x7b632c86550da2)) (q (w 0x66e1c9858b0335 0xa0f7c6030edd 0x2cfa001c4cb18b6 0xadc12680031526) (w 0x28540008d610416 0x340f787770ed6 0x7be0f787768007 0x1434600846502a9))) (q (q (w 0x110c0c841f393f2 0x110c1db805e8323 0x33c17e82bc80bf 0x119416b84a30196) (w 0x1434600844917ea 0x83623186c08197 0x128c54280cd0ead 0x112423180e902ca)) (q (w 0xc3b5850d1802 0x3a61b78d60819b 0x5962f6837b0b41 0x2fb43b181270419) (w 0x35843a9876b088a 0xc286841f014a 0x984559412781d2 0x83614c859f0e16))))) (q (q (q (q (w 0x107c106836313e9 0x1434288872d03a2 0x1d843aa8127014a 0x3a43a9875f0ed2) (w 0xc06687711ac2 0x2b8c6fa400383de 0x323c00640a580ee 0x1d9c07488c2819b)) (q (w 0x49e57a800c81d3 0x2032074c0e90ebd 0x227a106c73700ee 0x2ecc3a080fb00ea) (w 0x278415e42119022 0x9f210bc00105ae 0x18dc1008c650456 0x80632d86790cb2))) (q (q (w 0x6e456801b0a21 0x88e65480eb0005 0x22fc458828f18a9 0x106c5e1422b80ea) (w 0x110c20c422d80e6 0x90e2e3800c847b 0x1512122c45d0a2e 0x24b400642479506)) (q (w 0x9ae135885084cf 0x4136c9190019 0x326a005c00b000e 0x67c0cc80b50362) (w 0x382c6e481088363 0x9de25484968213 0x9ee39881a30e59 0x9ec0db81a70ea5)))) (q (q (q (w 0x76c0eb88d684f7 0x30bc45941db83b2 0x20d454d883084fb 0xa0e158800c8503) (w 0x32147c5d50019 0x170c00642918b7e 0xa9e2dc800c852b 0x32154c5bd0019)) (q (w 0x175c00642ab8ba2 0xac6239800c855f 0x32159c5bb0019 0xae400642b58ba6) (w 0xae64cd800c856f 0x3215dcaa70019 0x8c400642bf9572 0xb0656b800c8463))) (q (q (w 0x32162cadd0019 0x2db400642c79636 0xb2e5b0800c8593 0x32166c8030019) (w 0x2d4c00642d18b8a 0xb56597800c85a7 0x3216ecaf70019 0x2ed400642df93d6)) (q (w 0xb8e4e5800c85c3 0x32172c97d0019 0x30e400642eb8bc6 0xbbe5be800c85db) (w 0x3217bcc4f0019 0x316c00642f995ce 0xbfe4b9800c85fb 0x32186cd430019))))))) (q (q (q (q (q (q (w 0x2fd400641b5836a 0xc6e502800c8633 0x3206ac0d50019 0x2404006431f9b6e) (w 0xc8e5c7800c8643 0x32192cbad0019 0x2614006413b8276 0xcae569800c864f)) (q (w 0x32196c3a50019 0x264006433590fe 0xd062d8800c8133 0x3212cc2590019) (w 0x274006434794fe 0x74e0e9800c813b 0x32063c0c70019 0x5c4006404b8096))) (q (q (w 0xf601e800c82e3 0x3210ec21d0019 0x84006434b994a 0x2ce059800c8043) (w 0x320dfc1bf0019 0x30400643579456 0xd666d9800c8183 0x32117c22f0019)) (q (w 0x32c00641f383e6 0x36084800c8197 0x4262cf88810b39 0x35420d6c1ad1011) (w 0x51449443658726 0xdbc69943798382 0x9c41fd8a4886f7 0x6b43bf437d8642)))) (q (q (q (w 0x326c6f48808835b 0x1d6a1bdc37b102a 0x20420d6c37b035a 0x205440481bb06f2) (w 0x6b60d6837b0eb6 0x6b43ce81a31011 0x71c0d6c37b0eb6 0x135c4678bb0838f)) (q (w 0x20443ad85131c32 0x71c40481bd036e 0x6b439b8197102a 0x6b60d687370f76) (w 0x2a40558acf13fd 0x6de22e82908157 0x385c5f6848317f9 0x8c408041bd902a))) (q (q (w 0x205422a8bed037a 0x32e2080c1cd0a26 0xea40e08ca9010a 0x2ff422e88091402) (w 0x205400b8c351a66 0x3262042c81f035a 0x2ff461e84631b62 0x21604288151a66)) (q (w 0x6f64048a01138d 0x7061388bfd1a65 0x2ba41c9845d1491 0xc7c0e0801709d2) (w 0xde43ce881f0eb6 0x2140808737102a 0x1dc1bc879c8383 0x40439b88150382))))) (q (q (q (q (w 0xde20e0c085101a 0x153458541c7902a 0x17e42fa82990606 0x17c64c84851036) (w 0x107c0d688151576 0x1cac052405f9522 0x253c40440a58caa 0x137c1478ca918fe)) (q (w 0xa1411a800d09d6 0xcd42a48a1d17c6 0xe8c40b8cd3058a 0x1e740d68815073e) (w 0x7ca006c0170b2e 0x7ce2658c01058a 0x205404281cb1289 0xa3e2668510810b))) (q (q (w 0xa6669988150751 0x107c19780a50d31 0x6b41b6850d0fda 0x31b41b687ec814b) (w 0x280440680a51952 0x71c3ce80850382 0x202408087371a66 0x30f2052c2990396)) (q (w 0x24f4699841107ca 0x346548df50cb6 0x2054406820d03e6 0x1cdc0e3879d035a) (w 0x29414c81cb0202 0x13541958cb8801b 0x34221850d09b6 0x6d464c400d814a)))) (q (q (q (w 0x17e40a84cb00be 0xc4412d87090d29 0x31b41298cc9062a 0xdb43f6805f1952) (w 0x6b43de8813010a 0xccc0e3879d02c2 0x202408087371a66 0x3414c81cb0eb6)) (q (w 0x10346548dfa80bf 0x30f45fe83e504e2 0x1e741068d33035a 0x206c02f880d0852) (w 0x71c0808737001a 0xaf2006c2990396 0x17e16b8621067e 0x34ac6c080451559))) (q (q (w 0x2bcc2a6810f0642 0x107c4e78acf143a 0x172458b8a4f0b52 0x2d641ad8a4704d2) (w 0x163415f81f90c46 0xf5c5bf4085813a 0x4060dd8220814b 0x3a408081af1085)) (q (w 0x35606a82fc81d3 0x2cfc279410185aa 0x132c50a82b91526 0x586166812704e2) (w 0x404093832d05dd 0x206c28082a0835f 0x13b415d8abd1042 0x6d63ce81ad0a0a)))))) (q (q (q (q (q (w 0x6ee0d68a4d1011 0x6ec41081bd0c45 0x6b40c486550d32 0x42c0da88110996) (w 0xb641de84a701ce 0x2a4c1f583fb101a 0xc840d783930732 0x1dfc17684f3026e)) (q (w 0x9c44e6879d17fa 0x29245d389aa836b 0xb640ddc4f3026e 0x8bc0d781ad01ce) (w 0x9c44e6879d0952 0x20540da8a151022 0x30843ed41b585da 0xe7c406836d0fda))) (q (q (w 0x1e740da84a7142e 0xc841f281ad139a 0x6d613884f3026e 0x5be0d7827102dd) (w 0x203455e8c231035 0x6ec4d58a9306ca 0x1b74539841f05b2 0x62400686551022)) (q (w 0x42c089879d17f2 0x12a40da816f01ce 0x6b4003822f05da 0x9c42798137035e) (w 0x1efc0058d32801b 0xc842798061001a 0x303442f400d84e2 0x1fac301889680c3)))) (q (q (q (w 0x7e40fd81f512ae 0x1f4a0d6cc9b02df 0x3c41ce41af9a12 0xac1378885148a) (w 0x5bc4a241b582de 0x6f64fe83808377 0x46413780f11295 0x7060b7803f01a2)) (q (w 0x71e3d88df70e8d 0x32e4301822b0e9d 0x22e4011874683e7 0x212c42b88950fb2) (w 0xccc623821103e6 0x17448a808f1a62 0x1f9a011c01701ce 0x273c01180010566))) (q (q (w 0x9bc20f888501e2 0x34408c802b0066 0x8e0b781c1007e 0x9bc01180f11211) (w 0x5bc01f80d10232 0x4640198031036a 0x125a011c03f01a2 0x9c4011402b91d2)) (q (w 0x5bc4e7826e8047 0xce0d387c68063 0x469882d70579 0x8c068836f00bb) (w 0x5bc1ce4023807e 0x4660b788ce81a3 0x24a20dac16f09a1 0x5bc50a41c182de))))) (q (q (q (q (w 0x7d60b788f883e7 0x24120fcc16f1439 0x5bc50c41fb82de 0x260b78008841b) (w 0x1312108c16f1705 0x5bc5b8422182de 0x94e0b78b448457 0xb2a14cc16f0591)) (q (w 0x5bc5a342a182de 0xaf60b786408573 0x29ba15fc16f05c1 0x5bc5f642c582de) (w 0xb2e0b78c008593 0x284a166c16f139d 0x5bc64242d582de 0xb860b78d7885af))) (q (q (w 0xc6a18ac16f0e51 0x5bc6d8431b82de 0xd6e0b78ce4865f 0x2b3a191c16f0645) (w 0x5bc044436582de 0xdb60b789088113 0x74a1bcc16f1a39 0x5bc02541d382de)) (q (w 0xdee0b783a88097 0x50a04bc16f012d 0x5bc0b4414382de 0x4ae0b7812a82d3) (w 0xd62010c16f0041 0x5bc4b1435982de 0x32e0b780ca870b 0x582055c16f0155)))) (q (q (q (w 0x3bc0c1416182de 0x5be4b78ab481df 0x356a0c1c35106fd 0x13ca1a8cabb0046) (w 0x8841a843878552 0x18821c5cb810713 0x216c000833f065a 0x376417b438d8c06)) (q (w 0x74c1338563093a 0xd841ae833f06f2 0x27c1c6885686bb 0x6040e58c2a813f) (w 0xb24287417f82fe 0xd8623784f28303 0x14321bcc1a310a5 0x111c557438d8592))) (q (q (w 0x1cec0d087a0871f 0xbda0d0c27b0ebe 0x1ee213dc30d1926 0x714178430d86f2) (w 0xef46cc43798c6e 0x9c417e84a701a6 0xdbc3d940d38002 0x3744120812e8727)) (q (w 0x37606e84cd0396 0x6ea097c8db0bdd 0x27c12741bb8396 0x93e04f86308483) (w 0xe421cbc09f0a05 0x27c3584391813e 0xe7604f87f08737 0x30ea103c09f040d))))))))) (q (q (q (q (q (q (q (q (w 0x27c63343a5813e 0xea604f8ca2874f 0x89a05fc09f017d 0x27c25d4227813e) (w 0x84e04f82128763 0x7205ec09f0179 0x27c031401d813e 0x3f604f80fc80c7)) (q (w 0x9820fec09f03f9 0x364c17e409f813e 0x4740b5850684c3 0x196432a864b0dba) (w 0xc2407587cb16d6 0xb7444d416b8356 0xb64047829b053a 0x387c1ff80c300b2))) (q (q (w 0x147c1be84f10e92 0x129c434839f077a 0x1dc408581b5142e 0x4dc0a7878f02d6) (w 0x21340c281ab05fa 0xbb4254822f1116 0xe4c138836b1036 0x27241bc405984c2)) (q (w 0x45432c84cb1036 0x364c0c482ed0166 0x21340ce82fd026e 0x9c402c8bfd0f1e) (w 0x54427940c381ce 0x9c406187b30226 0x129c0b681608187 0x164061826106ae)))) (q (q (q (w 0xb420b405984e2 0x6141114035806a 0x54625981a48187 0x212a0b0c5970b0d) (w 0x5ae3d8874704ae 0x5b648a825d0169 0x57401f81010c51 0x6c20cec2d90cd6)) (q (w 0x6963358157029a 0x19ac0ab815d17ed 0x29dc2588d808447 0x34cc01c8d2b06b2) (w 0x10640ae81371a62 0xe7c01f8a0b002e 0x16c1f7819d083a 0x16e11181a50cd6))) (q (q (w 0x1baa01ec03d0201 0x6043a7419d8076 0x1ddc2668853034e 0xe643dc8197061a) (w 0x2242086c7b9021a 0x214c3a881ab1c2e 0xc343bb81b50f72 0x69c429410d821a)) (q (w 0x4363dc810d0e9e 0x209c3cf8e130eb9 0x1140d68d72834b 0x2d0c2e481b6808b) (w 0xb5c3b841b791e6 0x9540d581a31116 0x78642687b303c2 0x1a643678ac9092d))))) (q (q (q (q (w 0x95621286c08447 0x245a12bc4b111e9 0xec0d9425d8546 0x368425141b38216) (w 0x40c5fc42619b82 0xbaa14dc27106ae 0xbf214ec1e503c6 0x51408741938326)) (q (w 0x65c0898193032a 0xa8e2668dbe821f 0x5d405580391359 0x59c09982610126) (w 0xec0ca80071626 0xdbc1ba82a3021e 0x65c089819306e6 0x2c420180a8800f))) (q (q (w 0x6d437583208127 0xa8c087803b000e 0x144a003c1970326 0x51407440a985c2) (w 0x65c04381950152 0xc82043c0070226 0x94c48e845b07f6 0x1c0dc81130636)) (q (w 0x6e42898087032e 0x1e0cb8007010e 0x6d2043c1970a25 0x21c2278915033a) (w 0xbb400381970642 0x180c0864087845e 0xa3c48a40a99b8e 0x2ae00381970342)))) (q (q (q (w 0xec22781690331 0x682055c0070156 0x1c074c19902d2 0x2a2086c197051e) (w 0x2413484010c46 0x24c0d981330476 0x3846e1821901a2 0x113c055810b025a)) (q (w 0x65c48a8087033e 0x1542049c007021a 0x113c04984c70232 0x21e0038087021a) (w 0x1c08686a5089d 0xd82003c08704e2 0x794080408782a6 0x1c279815706e6))) (q (q (w 0x342043c271010e 0x3740234093946a 0x1c0cb81031ba2 0xcc0084047899a) (w 0x8c24f40118d2e 0x2a6071817a8067 0x2e404380e9089d 0xbf2043c08702c6)) (q (w 0x2ae043819f029e 0x13340cb84670301 0x1a5c70b80ba8173 0x2ac26680070172) (w 0x4402385148173 0x65c26680b9016a 0x2ac07480ab000e 0x19c26180a8800f)))))) (q (q (q (q (q (w 0x5ec24382c8808f 0x11c054cbfd0a1e 0x6640d0814b00ce 0x2ac04381970236) (w 0x19c0544047800e 0x1c04381970296 0xc0d880ab099a 0x2d2003c0ab008e)) (q (w 0x21c055800706f6 0x1e043836f032e 0x11e11a823f0a91 0x34a043c10b142d) (w 0xe5419140a981ce 0x3282010c2210042 0x3641e983f50722 0x2f344e885f101b6))) (q (q (w 0x47408f850b0a0e 0x1a2432689370e2a 0xd0415682f10d1e 0x2ae260830f0002) (w 0x274c17a82ad0489 0xde436f40b5840a 0x2ee20f817c8173 0x2f206cc0f1068d)) (q (w 0x2f6326863b0d32 0x9fa06dc24f0ff1 0x37d206ec1d903ae 0x2dda070c42704ae) (w 0x31c13940e3997e 0x48c0f940e996b2 0x157c58e41038952 0x2d64063882e821b)))) (q (q (q (w 0x44e0ef8b8c821f 0x142208cc6cd097d 0x3f208ec42109fa 0xc4431a80fd8762) (w 0x2e45ca411f823a 0x32d419c8a948173 0xc2c1bc869d0cb2 0x32d41bc869c8247)) (q (w 0x614653816c8267 0xb242894145832e 0x386c1be85aa8297 0x83c074415384e2) (w 0xacc5c840e986ee 0x414182b717f2 0x103a0abc1851a62 0x89c0a386c5084e))) (q (q (w 0xe7c04b82851bae 0x43c03f855f021a 0xdc404780c7063e 0x20ac41387c1105a) (w 0x12fa087c1571a62 0x9c436081579a6e 0x89a0b3c827030a 0xdc4047807f051a)) (q (w 0x59c6488b950dce 0x20ac0878835084a 0x34ac41687c1104e 0x114c18f80d0821f) (w 0xd34142816b0fee 0x3143058647027a 0x34c40c28371011e 0x25c08641679a52))))) (q (q (q (q (w 0x191c69382850abe 0x59c5ac831f018e 0xdc40478d29021e 0x79409340979a62) (w 0x9c4169815f03c6 0x34a43668978821b 0x25c0878371011e 0x17204bc18502c6)) (q (w 0x43e00080d3019e 0x114c3fb8137057d 0x1ce432c829f152a 0x3ec07083791a62) (w 0x201c03c810f1922 0x38604b8d2b104e 0x40408683bd01d1 0x39c09e8a6c81d3))) (q (q (w 0x406980c5055a 0x34185818501d2 0x3ec09140c59a62 0x43e6488d3301d3) (w 0x25c69580e1018a 0x38617e8c90818b 0x25c0c280c506ed 0x43414d40c59b02)) (q (w 0x48e2548171063a 0x34c36f80e706f1 0x1e440381231846 0x324407d80b88247) (w 0x1e441a84250246 0x34ac0c28827100e 0x4ca05cc0c5012e 0xab40738a6d0672)))) (q (q (q (w 0x34185800101a6 0x25c69580b9021e 0x25e0c281631b02 0x2e60eb82790fb9) (w 0x17a062c03f012d 0x40406982a7019e 0x10fc0fd8db4819f 0x251c15f8adf075a)) (q (w 0x4cc09b80730692 0x324407d8a6b17a2 0x1e400082ad019e 0x25c0628d2b100e) (w 0x3a40678c9080f3 0x34ac03c8d330002 0x36d203ccd31018a 0x9ba067c3ad087e))) (q (q (w 0x2e7c53981e5083e 0x39c1a884a9026e 0x9c4530810f85fa 0x34ca091c05b0202) (w 0x1c5468c4167818a 0xe0c5ca86890b32 0xab434e86df156a 0x3a441a800106f2)) (q (w 0x32440b380fb0616 0x34ac06280970246 0x6140b18d8100f2 0x1cc4d540799a7e) (w 0x3c453887c7059a 0x25e02d845d0562 0x44404c83310601 0x13345fc8a4106d2))))))) (q (q (q (q (q (q (w 0x143408689ef0c46 0x292456d815f1526 0x266138837d05fa 0x34427481ad1599) (w 0xb2c00082fb014a 0xc7c0c2809903f2 0x1dc2062c07906e2 0x23c14689fd035a)) (q (w 0x3014012890a81d3 0x15e42064025834a 0x6b40a3842903ce 0x18c362870b004a) (w 0x1b3414687c11066 0x34a4048897900fe 0x324404780c51a56 0x61403c809906e2))) (q (q (w 0x22048cd3f1a62 0x188c1b38177126a 0x13a40a684010022 0x31c0e082c901a2) (w 0x65c2898a230a22 0x34c40d882d3000e 0x1e40c28091063e 0x12a41c64009807e)) (q (w 0x34c400482168023 0x1e619783208013 0x1ff40d0409186a2 0x52a04cc1970376) (w 0x18c36240c5839a 0x209c047828d18c6 0x1f04416803f06e2 0x43608a814880c7)))) (q (q (q (w 0x3182088c13705f9 0x11741f28b4312ce 0x4dc25884f309ea 0x324401f88270746) (w 0xdc404788310222 0x318404f86c48247 0x940e783e50e72 0x48c415801b09ea)) (q (w 0x4dc0c28371011e 0xe8c41d87c1105a 0x444648803f104e 0x6e00488311072) (w 0x20d427a83e500c5 0x324441881370036 0x13ca00dc0090222 0x961a486210566))) (q (q (w 0x6e41d801b042d 0xe044e081870445 0xacc1144063826e 0x524002800109e6) (w 0x51a002c03f026e 0x1e34433898f19d6 0x23c69580051b02 0xce409e860b06e2)) (q (w 0x2c82002c03f067a 0x154c49e86f318c6 0xf945a181070da6 0x77427984f508ba) (w 0x93c62286ed0cde 0x4c0b88c91073a 0x182c09b814905fa 0x22c4174813f0282))))) (q (q (q (q (w 0x27e01f8bc10fd2 0x263c0478ceb0e9d 0x2f0404f889106e2 0x4f400288c50f2a) (w 0x1601f833d0672 0xfc43681191179 0x10940c3802a813f 0xc5c104402b9302)) (q (w 0x1bcc1bf8c630a76 0x1b4c0ee86a3127a 0x2d0c376866f0dae 0x22ac07b839d049e) (w 0x4fc0a0802b0fba 0x23c14980628057 0xc4c18b837103d2 0x1f242a7824f156e))) (q (q (w 0xac434886510c2 0x13cc27a845d07ca 0xbf40b880131922 0x4fc0a081370292) (w 0x464455402b85d2 0x222c07680e880c7 0x23c3668647003e 0x7e1f2806306e2)) (q (w 0x23c04181cb0ec5 0x217c1b8854f0382 0x7c43488650f0a 0x13cc13884f51922) (w 0x182c09b809f0056 0xfc19e8339027a 0x6c1a08009000a 0x27a407d80e0800b)))) (q (q (q (w 0x17200fccb70efe 0x306c5ca402b85a6 0x14015801e80bb 0x6c09e833b0672) (w 0x6b43a24005826e 0xc5200dc8870eda 0xa440f182af13e6 0x57c0f1401f8486)) (q (w 0x9c408a802b8486 0xe7c70f406385b2 0x1fc0318083894e 0x18e1388371011e) (w 0x18a04fc16917f1 0x18e01f882702b2 0x15f448f8a5b0a69 0x103c20f88330b02))) (q (q (w 0x196432d86f1127a 0x23c03f818b0fb6 0x18c64883a306e2 0x386418803f104e) (w 0x15f40ee86a90cd1 0x1f6c32c86f10502 0xe8c07081570316 0x20c441380631922)) (q (w 0x18e01f81851072 0x20e138810d0105 0x20c6c0898f17f1 0x34a4323828b0e8e) (w 0x23c30581851a56 0xfc0ac827106e2 0x3a603f8d2881c3 0xdc4047803f01c2)))))) (q (q (q (q (q (w 0x18fc19b838081c3 0x318c5848b4281ef 0x34ac6a48d29008a 0x1a6407b828b0e8e) (w 0x196c32a86d1127a 0xfc004818b0cb2 0x32441b8808f0c16 0xdc404780e101d2)) (q (w 0xd040028063007e 0x44479408f8012 0xb1c04185c91b02 0x34a46a482d905de) (w 0x1140db4011807e 0x2f1c3a380111922 0x196c46f86d1134e 0x352416c818b0cb2))) (q (q (w 0x2ab2008c03f1a52 0x20e3048171084a 0x1724041809f1b01 0x34ac16c827105de) (w 0xfc69489791b12 0x3604212801c8107 0x29d40768d61035a 0x20c64880450746)) (q (w 0x1f6400880770e8e 0x35244bc8d2904fa 0x18c305808f1a56 0xd0401f80050012) (w 0x3242008cd31030a 0x404156830b14d6 0xb6469580011a66 0x1600480050022)))) (q (q (q (w 0x110c3f185750479 0x1617380048023 0x760da8a0901a1 0x592002c0051a7d) (w 0x237c380861d0b92 0x1af435f872b0b0a 0x484002403f8816 0x13c41f2803e808b)) (q (w 0x7dc078854f0746 0x3140f0841f04d6 0x2d6c0cb8513035a 0x56a01fc1b1000e) (w 0x5140a3803f05ae 0x614022801b0362 0x140d381a30356 0x6c402280990012))) (q (q (w 0x1669f8005030a 0x89a004c5db01a1 0xe0a00dc63d01ba 0x1201fc307052e) (w 0xa6460740058072 0x318201cc2710556 0x1584068404587ca 0x1de10b8d3080c7)) (q (w 0x8613882c10041 0x43a041c1e50225 0x23e1388a6100b6 0xbd417982c3017d) (w 0x136026820500fa 0xeac0da80330039 0x1340c6401d81a2 0xce32f86910312))))) (q (q (q (q (w 0xd7a04cc3eb0641 0x7942bb409f883e 0x38613a821e817f 0x252074c2750549) (w 0x9d4531409584ea 0x3de13a8c4c81db 0x492080c2751779 0x9d4124410784ea)) (q (w 0x43e13a812a821b 0x6f2089c275048d 0x242fc411584ea 0x136424740098ac2) (w 0x17f208cc2b501e2 0x8aa004c2b90012 0x161415d4121928e 0xd2406641238afe))) (q (q (w 0x134c1a841238246 0x1ecc09187a4824b 0x50a095c7a10f52 0xa1c48641198232) (w 0x884272413d8496 0x162c54e82370012 0x151408680f70226 0xe2c01c40098ab6)) (q (w 0x294241832a81ef 0x319415681ff04ce 0xbdc1818327156a 0xba407b80170ab6) (w 0xb3438c8210814b 0x4361cc8afc81ef 0x2fda074c0a101d1 0x1603b8373000a)))) (q (q (q (w 0x132c13881551521 0x44e04e84c880ef 0xb5207ec11d01f9 0x13241938e0b199e) (w 0xccc002411d8ab6 0x5061368004827f 0x120a2c15d0009 0xd0c0024147829e)) (q (w 0x52e1b180048293 0x120a6c36b0009 0xdbc002414f9566 0x55e1a2800482ab) (w 0x120acc33f0009 0x2ccc002415b96ae 0x58e168800482bb 0x120b2c2df0009))) (q (q (w 0x2ff4002416785c6 0x13e09f804e82d3 0x120b5c2f90009 0x4fc34a400b8016) (w 0x5c661e800482db 0x97a0bac32d0009 0x2bc0024177827e 0x19609f8064815f)) (q (w 0x120bdc20b0009 0x234002417d86f6 0x5ce0b98004811b 0x120c0cae10009) (w 0x164002418586ba 0x13609f804c800b 0x5c2019c13f0065 0x180c4df405987ca)))))))) (q (q (q (q (q (q (w 0xb74060829c827f 0x24a01ec271007a 0x5240664015802a 0x9c40af803c8127) (w 0x22bc098886c807b 0x10c4b584b10f6e 0x2a4c5244043802e 0x290431086230566)) (q (w 0x26f2060c145028e 0x24c1724131827e 0x65c0be81b08127 0x37e06f881a827f) (w 0xdfa0afc16f1021 0x39c525416f8c4e 0x61e18580e282fb 0x269c34c85a110e1))) (q (q (w 0x57a0c9c65b0caa 0x5c31b86d10086 0x1e844118808832b 0x65e00b8bd505b6) (w 0x13e12d8673009d 0x66603984470835 0x288205ac0b50935 0xa3401f8279009e)) (q (w 0x76405c87c4809f 0x12dc187812e8173 0x8e408740ef81de 0x2fba087cb8d1516) (w 0x6c373412f8626 0xa2408f8182833b 0x5e207ec0fd050e 0x226208fccdb12b6)))) (q (q (q (w 0x5e629085231b56 0x60e3bb81ad0e9d 0x4020cfcc091355 0x1d8a004c14f0012) (w 0x2d2053c863014e 0x5443ad40b58746 0x4065258def1022 0x6840b9834b0189)) (q (w 0xc2440640c58362 0xde440d41738ec6 0x336c4cc8659051a 0x22c20d0c14f00fe) (w 0x8143b6889301fa 0x1fc4cc89551766 0x336c32a86dd0d32 0x1d6c07e8820834b))) (q (q (w 0x3740d288131022 0x195433c86990dba 0x1fc4cc8cdb0cb6 0xc2405a876c81bb) (w 0x1bc43688637029e 0x1d6c0a8881681fb 0x336c32c80fd1022 0xa6450040fd829e)) (q (w 0xab412682f1022e 0x546000817b0016 0x376c32c863701d6 0x1d7c41f88090f42) (w 0x5d402f41a5829e 0x5c007800b034f 0x212c691844f034a 0xa3409180a2834b))))) (q (q (q (q (w 0x53c03f8039000a 0xab40be800c8147 0x28040bec00101a6 0x6ae0a7807f0146) (w 0x54a0d9c1c513cd 0x21a4000817b06b6 0x3ac636873d0366 0x6ac3b1880d02e6)) (q (w 0x243c40d4153829e 0x23402541ab956a 0x236155827b0097 0x8ec48b834905a9) (w 0xca41bf81ab153a 0x5c0a7808d0606 0x1d6c05d881e8357 0x57c0d08ab511e2))) (q (q (w 0x1b740d58a011816 0x195415686370d32 0x336c007817b0cb2 0xafa05dc017029e) (w 0xd6c3fb845302ae 0x3c0bd873d10d2 0x20340b98c6d0366 0x5c65480bb0ec6)) (q (w 0x694227814f02a6 0x7bc184817c8177 0x23340a7807f1972 0x54e05d81a5089e) (w 0x3c0f782ad01fd 0x53c466807f1972 0x2ec0a9801702bf 0x25840a840bb834a)))) (q (q (q (w 0x35720a8c14f19b6 0xb1c0a880e704e2 0x69405180bb05b2 0x373a051c00d089e) (w 0x218c0b980eb0222 0x53c0518763101a 0x28e05d81a5089e 0x37606e830903dd)) (q (w 0x53c06e80eb03dd 0x113c05188cd1972 0x402051c0bb034a 0x1fc07e800f055a) (w 0x3766548017029e 0x1a3c344807b0179 0x5cc03080a701c6 0x1f243b1880d10c6))) (q (q (w 0x5c65480dd10c2 0x113c0a780bb0146 0x55c17e4061834a 0x2b92051c00100f7) (w 0x3c03281571592 0x1ecc30780851c22 0x5c65481b3188e 0x1d4c3d4879d0146)) (q (w 0xd0422781a500c2 0x30c0a84061829e 0x184404883f0147 0x28e051800c814f) (w 0x115443681030195 0x6cc39e80050072 0x20340b980c318da 0x184001814f0146)))))) (q (q (q (q (w 0x71407f4039814e 0x234c65c88cd00fe 0xe40308003029e 0x117408283248007) (w 0x1b4452584f31402 0x3c32c82ad0182 0x1d7c5ea88d31bb6 0x5c0a78809107e)) (q (w 0x83201cc0031952 0xbfc15d84a91c2a 0x1fc52583030eb2 0x28e0a7800f055a) (w 0x207c22e82770649 0x1d6c060879109e6 0x3c32c86d10146 0x28e0af814f19b6))) (q (q (w 0xab4060802513d1 0x28c4068173001e 0x5c030803902be 0x7ba001c0031952) (w 0x31446980258346 0xbf2001c0610006 0x188201cc0010182 0x4cc1a4800f02ea)) (q (w 0x1ecc08987b70612 0xe400b8ca90366 0x311c3ce8753029e 0xe40628c468073) (w 0x53403080030f42 0xc0c046400382aa 0x1a44156885305e2 0x1b9c007817b0c06)))) (q (q (q (w 0x212c3af884306be 0x2c4410681be8073 0x2a40d940618556 0x53c00387671022) (w 0x2361538620800f 0x2134424804910a1 0x1a0a024c75f1012 0x11e44cc80b70752)) (q (w 0x23fc3d7876d092e 0xbcc62b82051aea 0x192c05c80df05e2 0x239c34486cf11be) (w 0x243c34c869d0caa 0x28040248ca9051a 0x56418c40a3802e 0x2a60c280cc814f))) (q (w 0x2de3d0808f1085 0x106c005822f0105 0x24dc285841f020e 0x2dc48780070d42) (w 0xedc0a7810f000a 0x53450083510952 0x2a404880078006 0x838006)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,1687704),(2,16107888752),(3,614090803558130180678896255008),(4,1121528813870399670),(5,147),(6,14429896758),(7,1458263),(8,76171477306276167078764686),(10,9335020891779244720278),(11,14362787926),(12,8892375605649107108009),(13,1072086299564922611997035716622),(14,968390482010407065),(15,344406966280489292627176345437597405921418),(16,136904701649111),(17,14161666199),(18,1134990673343422495),(19,72846340893923491622494343),(20,11946360919),(21,124258907996294),(23,37783101264002722077868049),(24,1085484072321605767),(25,1072090532207275337998464704534),(26,936862535503896711),(28,41376765158441003723687864484692754454),(30,1135043460707573942),(31,11806425149669825126432),(33,56829527426906984994210541569772888146),(34,12323339315397743992863),(35,127006882013353),(36,614090803521047506707745865775),(37,1139547611298431144),(38,6287829258592844106737360927113231),(39,3568530311641635819797157393001582385713922080),(40,13023964330318157512736),(41,8264988108623579283489),(43,1116992773749678110),(44,1286219),(45,1695883),(46,7140002453970639841746503871152160),(47,1139544858358603922),(48,139104932995297),(49,1121524415823773900),(50,849264348114804446112893894681),(52,279805884528870633537433624608),(54,36574286124867380379582496),(55,111611974123661),(56,1085481323139833991),(59,1121522766153703630),(60,123709622509775),(61,1761459),(64,1117024661197946937),(65,76473413568230397911957536),(66,16980517037),(67,968389382498361479),(68,132506251927705),(70,139103456166067),(71,69823841872942024823668767),(72,127008694264015),(73,139104932872347),(74,1035929631335964719),(75,40047679132112295943709457900196061206),(76,14430101709),(77,16980287666),(78,16980582573),(79,12987449133545797451801),(81,41210936217154370778870570465311973408),(82,93701086194163871941845023),(83,139102651064509),(85,299611716231468458128246513686),(87,139104664305853),(89,123709487784071),(90,7261949482789720653150694150627350),(91,571996912955218549960880947232),(92,166042362306595),(95,9150666051473898553478),(98,1139534411387306017),(99,16980025501),(100,116560246309013),(102,16980582588),(103,8892371093803075444918),(104,14228750536),(105,15503909014),(106,15168364691),(107,626434233131365482820077404192),(108,16711958741),(109,2028401908288117789427740214116358),(112,1035927981128998959),(113,26296202859673312393682958),(116,6530922113598871429167),(118,62871780463811778883747887),(119,4464634531226933575705),(120,1745107),(122,279803768576604373966018437152),(123,76171514199764313759711439),(127,2398324455051618361358),(131,7674777888648294653999),(132,61146921975065661993044060364001869858),(134,139104932987093),(135,8523413693780991590447),(136,1761307),(137,1139547611096924190),(138,96722920654879799057440800),(139,65289927304997658451706002),(140,75264155599104164735623310),(142,9335174030110902960158),(143,2454426607009606124568040807063574),(144,9335174029559536877722),(145,626472919680074483022367678496),(146,1121523315238363289),(147,15168364722),(148,138553497755679),(149,5132066196407250982686714512015390),(151,11806461178466709798941),(152,1135043453659848759),(153,36572404390318882435629078),(154,279803768244540444497489870862),(157,139104932872402),(158,91277847448042775972798509),(159,15100788769),(160,12013617286),(161,1040448076047851662),(162,1269899),(163,1286299),(164,12685041819),(165,16980091037),(166,183),(167,46),(170,159),(171,1466523),(172,1548467),(173,16980582581),(174,16980476059),(176,13577938607485714300975),(177,16980394197),(178,16711958709),(179,1017913580605980726),(180,1720477),(181,16711827637),(182,307039355139001662269479469084),(183,215421214094086426219935694879),(184,1654941),(187,62480652685583583982843168605641965590),(188,1657456611046203439),(189,181),(191,606658628263976163561364930700),(192,16980541597),(193,1135030809477185552),(195,299607786041963093164753674254),(199,2398328957002448101393),(200,1121528813803282639),(201,710653753731583773532532113440),(202,573076716628238575526999132488017247617055),(203,4665484109443093376875582791737376),(204,1085481322938507279),(205,9335169526511208890573),(206,874015893279261768013175840782),(207,614090803631948677773750550663),(208,594266227896653325989390311446),(211,139100436193426),(212,299615645461887276137289482254),(214,15100747921),(215,8264852994036614610977),(216,10604478497),(217,34154552728566676603478038),(225,36572404390318332344320032),(227,86444025922149901821804566),(233,1139547609419382956),(237,247723820377620494),(245,13577312604387119996975),(246,710640149700285549333606301718),(247,16912678936),(250,9150666051479267770566),(253,977397681265098894),(254,67797767440828522424378891775988981789),(256,86743637538542289527496718),(259,255045873156951779398740230154),(265,20106885910746344471045829746059583510),(269,139104395829436),(270,76473450461719648668385468),(272,136903762043084),(274,968358042658750528),(278,7674737334260475486223),(280,16980508885),(281,297137347494716231541116469282),(288,264949393471234821048244518918),(296,15436062822),(298,63472774930821286742712334),(300,136903627317383),(302,1085494517749325969),(305,279794095989347741577211330592),(306,500915584819723041118006952914951292125218),(307,139104932741298),(312,1761491),(316,11142342363015744405542),(330,16376283314),(332,139104932798679),(336,1139547611097358536),(340,15235440819),(341,16980582645),(343,16980549845),(345,16443400371),(346,16712114389),(348,136903761952921),(350,98968060395688),(351,13691846810),(352,136904298913997),(354,1040448076048294042),(355,139103389278421),(358,132505379938511),(362,139102785249468),(364,1884387),(370,139104932872370),(375,16376414423),(382,1761434),(394,76473708761179823500034248),(401,1040450275608527052),(407,1013429227600077003),(410,1121528813870391469),(416,115),(424,127008090284239),(428,139103322120399),(429,1085466478256726161),(434,132505379938449),(438,116562259992721),(444,231450956193814),(450,1085491219483164848),(451,15235178650),(452,1121523315238363340),(453,1121528813870309583),(455,1085485721588998279),(459,37480390175749196260900892),(461,1837523629186318408),(466,15089589791726120427526),(467,411077715827796721407849408258558233034758),(481,8486479672687237652682),(540,1139547611097399503),(551,123155906756641),(559,16913268832),(627,1117015867454570648),(629,819754099772031030),(635,124808127209626),(668,36573843430029008950460454),(750,2398324453952576544793),(794,15089887040847405711394),(795,3449143),(797,3514655),(810,3383583),(828,3481903),(836,3383607),(843,711649014735487006),(849,3547457),(865,3514703),(872,3449175),(874,3514711),(881,3023201),(888,3449191),(905,4612122915974116933661),(910,34155991763778151293124625),(914,34156139261156903793066016),(946,65289410679054060817121415),(995,80273610948672),(1002,1117005969499996217),(1005,23879015370781403396653070),(1011,139104597442764),(1023,4543715360910757142967413239840904),(1070,111611974221965),(1073,8486430115490425069607),(1090,113813212414094),(1110,132506252337312),(1125,131951059410991),(1126,16913121358),(1129,2064448),(1134,19647110820264355939172366),(1135,3449209),(1158,11142297321521979711530),(1159,11806425149669892284448),(1162,123155906691105),(1163,1085494517749383337),(1167,14508844018487257410519054),(1175,19647258394216945615552526),(1179,3514721),(1181,1445708812874547232),(1182,3481935),(1184,138548264124550),(1185,1040449725382910154),(1187,13893214362),(1200,2547999),(1202,1292563332980850710),(1205,9150593984536427307062),(1207,1117015865104793657),(1222,2515308503280075497716417898545186),(1227,1134992875118403645),(1228,19647110820264355939139598),(1230,14508844000472858901004302),(1234,132505715417264),(1235,3481969),(1236,7637771781922016583734),(1237,1040445877024571527),(1242,113812742193233),(1246,136346555850807),(1264,1466515),(1268,19647258430258388293386262),(1276,132506252411087),(1280,136351656902713),(1291,968389382498336903),(1296,11806425149670160719904),(1299,12987016787981636993041),(1307,19647110851799450076315670),(1308,6715263390866586460175),(1311,26599578134303431016529942),(1317,16926990841650492131688462),(1328,1040449725517127830),(1332,26599578080273431238426646),(1333,26296202859679909463449626),(1334,16926990841650492131721238),(1337,29319698112917294823981078),(1354,10551929453568162258970),(1370,11437373169657520209951),(1378,65289927304997659861041304),(1380,1261651),(1384,571996609764109550677863374870),(1391,139102516641946),(1399,103674723629439686550159392),(1404,96718677764131256539545629),(1407,1720347),(1414,118211594018951),(1427,113647623771502378138214455),(1432,127008761258150),(1435,215421214094086426220741001247),(1467,10551929453568162258958),(1468,67707557569739948162424879),(1475,1121528812326559913),(1482,12987052816778589241376),(1489,1121523315305160857),(1495,127008760782983),(1497,8486511180284925698087),(1501,1040450824827379878),(1505,927828394320977935),(1508,12617969311018801094687),(1512,26296202859679909463449614),(1514,927828388952268815),(1517,810742502202261534),(1540,1117024664621293736),(1541,1117015867252736089),(1549,8855364996965891448886),(1552,7600878300365559554063),(1571,16912728094),(1579,9150620988537844391975),(1583,279803768724178316658479456278),(1590,2398328957001978265617),(1593,9150688561780017922200),(1597,1040445877024596103),(1599,1121530463808970936),(1600,1121530462734844057),(1601,72846304049984285953097870),(1610,932355633516232839),(1620,963870386419859479),(1622,14508844018487257410486286),(1625,16913465464),(1628,16912924726),(1629,37783396393906147640672288),(1640,12987052816778924843040),(1642,1121528812259319953),(1645,10551893420373096783894),(1649,1139543210835968173),(1675,16913399920),(1679,1121530463137374361),(1680,279803768576604364068803043350),(1681,16912310336),(1686,106691651544554202632413198),(1710,74961665925842512922214550),(1730,1134992874514653248),(1736,139104597016685),(1739,96723215973969593341706272),(1767,16926990787607296603275286),(1775,8855473083357954695207),(1784,34230825868731988208249214549339930655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbba054c1590199 0x2ee04182d90556 0x153c260871f0be1 0x212442880eb0066) (w 0x1e843af88091086 0xd040a68a01029e 0x357407382f0817b 0xab400682710d12)) (q (w 0x2f448780010d32 0x2f60a68a01029e 0x413880791589 0xb6416380bb017a) (w 0xc0a680050106 0x53405b810e80f3 0x2041c14f0006 0x23c3a0838f0282))) (q (q (w 0x53c0a6810f18da 0x9c453080e700b6 0xd240468000811f 0x43c04787b70266) (w 0x534006838b029e 0x2361388a6101ce 0x29e16680a705a9 0xe2c500808d0105)) (q (w 0xcbc0018079029a 0xc1a880a71286 0xa6421c408380f2 0x7c5868140811b) (w 0x23402d8271024e 0xb6416380d5059a 0x7e00180790106 0x5c2f380a90051)))) (q (q (q (w 0x5a2014c14d003e 0x2ac5e4878308ba 0x2024421885100ca 0x5343d088450ebe) (w 0x2bfc53640798c1e 0x20e00782ad0552 0x206c4088213103d 0xd040a788130eb6)) (q (w 0x1d4c0d987b2811b 0x106c2b28c08814f 0xeec5d7854303ea 0x3c02d80830282) (w 0x1e404680a70107 0x53c65480171816 0x53400f80291402 0x2fa03cc3410006))) (q (q (w 0x41c20d800b005a 0x143427483ad1776 0xa403c83590462 0xb600f8003029e) (w 0x24c03cc9470fcd 0xc01682d90556 0x11e4167898c811b 0x3bc14382891792)) (q (w 0x17740b784b700ca 0x22643ee88bd1bbe 0x28c3d9881b0ee2 0xb40468a010092) (w 0x7c00b860f029e 0x2e1a016c341029a 0x5ac01c82bd083e 0x5c404809704ce))))) (q (q (q (q (w 0xaac63f8061029a 0x7ea01cc003013a 0x4dc1cf834915be 0x62424c837f00e6) (w 0x18ec36a8699031a 0x126254868f0d12 0x1cdc66a817b0651 0xc0c0a68049014a)) (q (w 0xe463682ab18fe 0xc0a6814f002e 0xaac63f83030952 0x7c6548439023a) (w 0xe6001802d029a 0x34415f81570135 0x162c0ae89468093 0x139c06780498092))) (q (q (w 0x53400f8039005a 0x11c07440618006 0xe541d689a503f6 0x18840ac829480cb) (w 0x1942748c730906 0xd64456850d010a 0x7c0a7803900c2 0x9a01cc02d0006)) (q (w 0x5ec15e81410ad6 0xc5402d8085001e 0xb400b8163059a 0xc0a6803905b2) (w 0x9e014801f09ce 0x51c063817f0301 0x2840e8806f0296 0xe1400583d70836)))) (q (q (q (w 0x58c1e184e9010a 0x22b416c801f13f2 0xc01383590336 0x7e01680290072) (w 0x7e00f80c5089d 0x9e00180990711 0x7bc0a781b31a2d 0x17f415a80628053)) (q (w 0xa465c402d8bf2 0xe665488d3029a 0x9e00f814d004e 0x18620f8c7b0e6d) (w 0xe1a031c01f11a5 0x24007806582ae 0x9c0a6838b002e 0x26411040278006))) (q (q (w 0x53413880d5022e 0x53416c803900df 0xe6013801f0006 0xb6406c806f01ed) (w 0x9c00f80030072 0x2440478006804f 0xc0a680271402 0x2e545bc400780c6)) (q (w 0xa144d58c83083e 0xeec6cb807315a2 0x50434e86df01fe 0x3c25b8379055a) (w 0x53c0148cb303de 0x5c6548cb9029a 0x280400f805b000e 0x18c001814d004e)))))) (q (q (q (q (q (w 0xf2003c01f188e 0x9c003801f05b2 0x12dc0bb4039829a 0x315c14388df0da2) (w 0x38c4cc86590402 0x106a037cb7717a2 0xe7c22f8937013e 0x2ad453480110d1e)) (q (w 0x1bc25b82ad00e6 0xa465981ef001e 0x32a465c814d029e 0x280400f8039002e) (w 0x534013800700c6 0xe00f8c470006 0x18c001801f0049 0xe0aa801f188e))) (q (q (w 0x53a003c07f04a9 0x944458400f816a 0x20fc6c28c5e803f 0x1e14389886e804b) (w 0x960128d21051a 0x20fc0cb845d04a9 0x2122013c14f17aa 0xa641f8851023e)) (q (w 0x32ec283805100d9 0x96c11940398962 0x1360268a9480a3 0xd040a786550d12) (w 0x306c0d4406381f6 0x203440b8c21051a 0x2024408881f1036 0x140449d8af880db)))) (q (q (q (w 0x18dc31d804c80df 0xd040a786770cf6 0x2584007404d81f6 0xcc37a86d719b6) (w 0x3e1a0814f01f6 0x2674046c30b18ad 0x347c025408f9332 0x12e001815b0556)) (q (w 0xbf2048c84b1a46 0x1e40134097828e 0xb64155809305de 0x9e4258d23109a) (w 0x4ec0e984e10541 0x1e60b28003010a 0xb6442580271a46 0x3ec17e8016804f))) (q (q (w 0x210c04880268133 0x1e003814e804f 0x4941388005119a 0x142048c04b0006) (w 0x24bc6568193060a 0x109466d81db17a2 0x9446684af00fe 0xa3400082ad01f6)) (q (w 0x31ec3a340259a2e 0x265c037802f083e 0x422017c8b90f1a 0x96c2bd80518e16) (w 0x24bc656801b060a 0x1be14680fb17a2 0x162449b863503f9 0x1c943508307060a))))) (q (q (q (q (w 0x27607d838113d2 0x15340fe86e302c1 0xc0c18385fb0c6a 0x2741a78353146e) (w 0x110415c80d1056a 0x26ac442874f083e 0x1e54037807300ea 0xbc30188a50fd2)) (q (w 0x9402d81410776 0x468b82ad051a 0x53c29785e70006 0x24400b80fb0096) (w 0x2012c04b08be 0x94004c00900ca 0x1fc02c8134804b 0x1d408c874e805f))) (q (q (w 0x22943f4806f00e6 0x14bc2f380031172 0xab40258d17029e 0x185c02840598002) (w 0xa34497801b06aa 0x1d408c874680a3 0x1f6444a805100e6 0xbc46680590c06)) (q (w 0xab41468a37060a 0x179c00180011a2e 0x117c025814f0a5e 0x5c0a380990096) (w 0x260048025012e 0x9616c80a905c9 0xc12c82710055 0x4e40b6402f8016)))) (q (q (q (w 0xe9c1258603152a 0x2434027863b1442 0x1a3c0bc86990172 0x1c2c03e8063009a) (w 0x3ec019899d05ea 0xc1c182802f002e 0xab4102828d04c6 0xd04000801f1a2e)) (q (w 0x24012814f05b2 0x92c301816c804b 0x2e4486804f1442 0x18c02681790d32) (w 0x26743858307060a 0x814019828d04c6 0x400f8d17055a 0xba027c14f0682))) (q (q (w 0x3c466402f85b2 0xbc00b80f7003e 0xb6406c802500f2 0x32e2004c0270012) (w 0x26a40ea40258096 0x10404a812d006e 0x59c2708765075e 0x203402d81210046)) (q (w 0x24c09189e10192 0x180c41082e50276 0x20444048003029e 0x206c16c80d91032) (w 0xbe0a580cc804f 0x32e2013c0271972 0x9416c802700f2 0x12c62340098012))))))) (q (q (q (q (q (q (w 0xc0c13140258012 0x39409084e10eca 0xab44f080230d2e 0x16c086802f0126) (w 0xc09582e50276 0x81416c81650f42 0x311c3d9814f0f5e 0x9c0898c46804f)) (q (w 0x26004879d004a 0x894003805b107d 0x9600180d304e2 0x7b4219808b0e75) (w 0x9e07d8a9514e6 0x2ebc2a18215033d 0x2bfc15f82a91662 0xeec0138137128e))) (q (q (w 0x348441f805b0f8e 0x9400b80fb0962 0x21440a780010016 0x1f52012c843109a) (w 0x1c51b814100b6 0x9c414680e70216 0xc0a7800501a6 0x1fc0374005855a)) (q (w 0xc2c3ea88a10fca 0xab41468a37137a 0x682003c0fb0002 0x14bc00388690102) (w 0x992003c0fb029e 0x27432d84af134e 0x4dc3c98a9514e6 0x110407882bf02d2)))) (q (q (q (w 0x22143a6841f06da 0xa3403980751356 0xeec45087e500de 0xc1c182830b0102) (w 0x16c04180bf137a 0x1400b80fb000e 0xab4005814f0a5e 0x34c00b40078002)) (q (w 0xa3451b80e701f6 0xab4003888b12de 0x24012814f0002 0x30840ce805c800f) (w 0x9640d828d1026 0x9e5ca8a2700c1 0x107c1578d9103d5 0x28e41a489ab0286))) (q (q (w 0x6c4d38a2100e6 0x9c37386e10d46 0xa34409800b017e 0x5c012805b1036) (w 0x25ac0a7881f001a 0x244088809001a 0x1422f4007800e 0x28da002c8d30002)) (q (w 0xc2c1568025851a 0x9e65980011a2e 0x234c002801701f6 0x240038cb9029e) (w 0x1e0768548800b 0x15141cf804509ed 0x24f417a81ff0a92 0x336c32c865b0c6e))))) (q (q (q (q (w 0xd9412e402f855a 0x12e3ea8df0808b 0xb141668047122d 0x5c01780450096) (w 0x1ec04c8adf0abe 0xab40ab8159057a 0x2140a7800102f6 0x87410d8322805f)) (q (w 0x1ec04d8295015e 0x24017404784e2 0x338c275402f800a 0x12e022836506b6) (w 0x1462138d2d1729 0x1a02ccc21101a 0x12416682c50aba 0x12c39b828b00b2))) (q (q (w 0x5ec0ab815915be 0x5c40c814f0002 0x20444048005001a 0x160178009103e) (w 0x42c4a0814505f9 0x1e005800301a6 0x2e52017c1311965 0x1b7c1cf88cd136a)) (q (w 0xde4534807300fe 0x3ec258802f17a2 0x117c1568007002e 0x240a78cb30002) (w 0x160028cb9000a 0x52003c96519b5 0x12e07380990292 0xab4138814f000e)))) (q (q (q (w 0x89450b87c680b3 0x81402c883f00b6 0x9c4001814f1092 0x1c0468a4a80b3) (w 0x444536400780fe 0xab40a780070faa 0x9c402582d9024e 0x16416c8127058e)) (q (w 0xb6416380d5024e 0x502025c0050012 0x49c025805b010e 0x1416c800304e2) (w 0x18ec1d28a948097 0xfd434783970736 0xbd400984770742 0x2f2424c8cd1172a))) (q (q (w 0x1b5c37382ad0f8e 0xcc000800b00b6 0x212401484b1040a 0x1f14422884310a2) (w 0xa607d8341029e 0x217c02cc4b101ad 0xab4003886310da 0x17607d814f0002)) (q (w 0x28840b681390481 0x1a6409e8279152a 0x1a3c344804d0c76 0xbd40478307060a) (w 0x22f462b828d04c6 0x228445787e5116e 0x415680fb029e 0x1b545648bc8809b)))))) (q (q (q (q (q (w 0x2ad4535868f026e 0x183c026830b0962 0x23a026c001055a 0x1c42d6822d050a) (w 0xb3418a856b075e 0x1340428163057a 0x40bd81410026 0x16c07d814f05b2)) (q (w 0xafc038888a809b 0xab40a0894704c6 0x373c0008741026e 0x1345d9896f18da) (w 0x3ec014805d00b6 0x140a7804b002e 0x10a014c60f0012 0x4bc103404b95de))) (q (q (w 0x195414383e70d32 0x62c46e87db0efe 0x13cc4098137028e 0x2064404804b08ba) (w 0x3cc1d18c2112d6 0x207c408880d023e 0x53c00288170012 0x12e014800d002e)) (q (w 0x10441438055040d 0x196435f801b0316 0xe8c02181950dae 0xf9c06d401b802e) (w 0x117457f87db123e 0x12c18982410036 0x202440987bd0406 0x3e41d18c211032)))) (q (q (q (w 0x2044406811f01e6 0x1440b8009103e 0xa40068017029e 0x16b200dc001055a) (w 0x1cdc2a6835b06ca 0x207c404818f0a72 0x205c40683a312d6 0x5c004806d02c6)) (q (w 0xb640a78029001a 0x6c000817b000a 0x14ec2be84108087 0x19dc33d86f10d86) (w 0xc5c189824104fe 0x2024409801b0086 0x3e41d18c211032 0x2044406811f01e6))) (q (q (w 0x1440b8009103e 0xa40068017029e 0xebc4a382be8037 0x8c51f8037026e) (w 0x7b40c4402388ba 0x2172021c4f3026e 0x7c405680b10392 0x53c0708035046a)) (q (w 0x10a01ac0030076 0xacc02f40238046 0xfac0b180d08087 0xdc1d7804309e2) (w 0xec01a802301ce 0x1c7420f87371352 0xc0a7854f00d2 0x205c40f881105b2))))) (q (q (q (q (w 0x2c006896b002e 0x3602d80010282 0x10c0b480c90ffd 0x13ac2b585ad0476) (w 0xc540388041010a 0x206c0b182cd0062 0x5ec0058141001a 0x1416c80030002)) (q (w 0x16c01480091012 0xe7c0cc400d8036 0x29a45e8886f0e9e 0xab408f803918da) (w 0x7c01780270962 0x3ec659800108be 0x5c65c814f11a6 0x1416c800d007a))) (q (q (w 0x39c01240058012 0x53c02380d30f66 0xa2c028400d8f3a 0x2b7c02287311786) (w 0x2145ed815702b2 0x53c3d280f50f66 0x2c9c2a4401b8962 0x98c34e81ff11be)) (q (w 0x10fc00c4023921e 0x2140248bdb0aba 0x1a5c1dd80230f66 0x3400b801b00b6) (w 0x36156879d029e 0x9c400a810b0055 0x5a00ac1630006 0x70c1a4801500b2)))) (q (q (q (w 0x3416c87af040a 0x40bd800b055a 0x1e843d8879d029e 0x1ea462387b700ae) (w 0x160a68009000a 0x2c0a3804309e5 0x140d881290002 0xfc40458c948013)) (q (w 0x19c03581af057e 0x52c0b8800b00a6 0x140d88147122a 0x160a68009188e) (w 0x2600581a70001 0xacc27883fb0a19 0x28dc1818c81005a 0xaf407d83351196))) (q (q (w 0x845d181ad002e 0xab4001814f09be 0x2cc0a28940801b 0x56005800305fa) (w 0x2240c18603132d 0x3ec59b802718da 0x340178015002e 0x14001811b029e)) (q (w 0x32e400082ad02f6 0x1da006c00911a6 0x36400182c1003a 0x4c120401585b2) (w 0x45401f834f0272 0x25044868189038e 0x1a6468b804f1196 0x16c0bc86790c76)))))))) (q (q (q (w 0x1a3434786890322 0xcc17a88cd0e16 0x5400b80fb001e 0x140018341035a) (w 0x234c00082ad0016 0x32e4006801f040a 0x2332001c14f0012 0x61c00380730022)) (q (w 0x98c00b8d1701f6 0xc659802f007a 0x3416c801f040a 0x53c0048cb911a6) (w 0xe00082ad000a 0x2c00181a7188d 0x4fc00240018002 0xaa814d0002))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h59 h61 h95 h96 h97 h109 h110 h117
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u98 Z1943 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z328,Z4123,Z328,Z328⟩,(R u95 Z1160 95),(R u34 Z2137 34),Z3559⟩,⟨Z541,(R Z1391 u123 123),Z2345,Z3826⟩,⟨(R Z722 u110 110),(R (R Z1630 u31 31) u64 64),(R u61 Z2720 61),Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,Z2013,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z387,Z4149,Z387,Z387⟩,Z1224,(R Z2218 u111 111),Z3618⟩,⟨Z594,Z1429,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z782,Z1754,(R (R Z2884 u55 55) u64 64),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z176,(R Z4068 u96 96),Z176,Z176⟩,(R u82 Z1010 82),Z2044,Z3357⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,Z2242,Z3684⟩,⟨Z632,(R u95 Z1476 95),Z2636,Z3909⟩,⟨Z807,(R Z1795 u97 97),(R (R Z2960 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R Z2089 u45 45),Z3488⟩,⟨Z498,(R u82 Z1329 82),Z2269,Z3761⟩,⟨Z671,Z1535,Z2681,Z3926⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z3013,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z1965,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z332,(R Z4136 u117 117),Z332,Z332⟩,Z1187,(R u98 Z2157 98),Z3572⟩,⟨Z546,Z1400,(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2757,Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z973 18),Z2021,Z3318⟩,⟨⟨Z400,(R Z4153 u117 117),Z400,Z400⟩,(R Z1232 u96 96),Z2223,Z3633⟩,⟨Z610,(R Z1441 u96 96),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z786,Z1770,(R (R Z2907 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨Z194,(R Z4073 u96 96),Z194,Z194⟩,Z1023,Z2051,Z3399⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2254,Z3697⟩,⟨(R u109 Z651 109),Z1500,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨Z814,(R u34 Z1802 34),Z2965,Z3993⟩⟩,⟨⟨⟨Z287,Z4110,Z287,Z287⟩,(R u82 Z1113 82),(R u109 Z2096 109),Z3495⟩,⟨Z513,Z1341,Z2273,Z3771⟩,⟨Z679,(R Z1547 u96 96),Z2691,Z3932⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),Z3091,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4041,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z951,(R (R Z1984 u47 47) u55 55),(R u61 Z3183 61)⟩,⟨⟨Z344,Z4140,Z344,Z344⟩,Z1196,Z2170,Z3579⟩,⟨Z554,Z1406,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3849⟩,⟨(R u95 Z753 95),(R u34 (R Z1729 u2 2) 34),Z2799,Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z984 18),Z2029,Z3325⟩,⟨⟨Z404,Z4157,Z404,Z404⟩,Z1265,Z2229,Z3641⟩,⟨Z615,(R Z1446 u96 96),Z2597,Z3897⟩,⟨Z791,Z1780,Z2912,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4077 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2055,Z3445⟩,⟨(R u65 Z447 65),(R u18 Z1308 18),Z2258,Z3719⟩,⟨Z656,Z1513,Z2653,Z3918⟩,⟨(R Z824 u96 96),(R u34 Z1814 34),Z2992,Z3999⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4115,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1121 82),Z2106,Z3506⟩,⟨Z524,(R (R Z1364 u31 31) u59 59),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3787⟩,⟨Z698,(R u127 (R u95 Z1597 95) 127),Z2695,Z3936⟩,⟨(R u82 Z906 82),(R (R Z1901 u97 97) u117 117),(R (R Z3096 u59 59) u64 64),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4045 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,(R (R Z2008 u111 111) u119 119),(R u61 Z3187 61)⟩,⟨⟨Z377,Z4145,Z377,Z377⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z564,Z1413,Z2513,Z3861⟩,⟨Z778,(R u98 Z1739 98),Z2878,Z3962⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4063,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),Z2040,Z3335⟩,⟨⟨(R u1 Z414 1),(R Z4161 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1277,Z2235,Z3651⟩,⟨Z619,(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z795,Z1790,Z2947,Z3980⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z2059,Z3463⟩,⟨Z471,(R u82 Z1322 82),Z2265,Z3745⟩,⟨(R u109 Z660 109),Z1525,Z2671,Z3922⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2998,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z310,(R Z4119 u117 117),Z310,Z310⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3540⟩,⟨Z530,(R u95 Z1372 95),Z2341,Z3799⟩,⟨Z709,Z1617,(R u61 Z2708 61),Z3940⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4032,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,(R u98 Z1944 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z329,Z4133,Z329,Z329⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3560⟩,⟨Z542,Z1394,(R Z2354 u45 45),Z3828⟩,⟨(R Z723 u110 110),(R (R Z1631 u31 31) u64 64),(R Z2723 u55 55),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4050 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z2016,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z389,Z4150,Z389,Z389⟩,Z1227,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z598,Z1430,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z783,Z1763,Z2897,Z3967⟩⟩,⟨⟨⟨Z184,(R Z4070 u96 96),Z184,Z184⟩,(R u82 Z1011 82),Z2045,Z3359⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2250,Z3686⟩,⟨(R Z643 u45 45),Z1479,(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z808,(R Z1796 u97 97),(R (R Z2961 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1093 18),(R u109 Z2091 109),Z3489⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),Z2270,Z3762⟩,⟨Z676,Z1536,Z2682,Z3928⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z3015,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,Z1190,(R u98 Z2158 98),Z3575⟩,⟨Z547,Z1401,(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2793,Z3954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z981 18),Z2025,Z3319⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,(R Z1233 u96 96),Z2224,Z3635⟩,⟨Z612,(R Z1442 u96 96),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨Z787,Z1777,(R (R Z2909 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4074 u96 96) u117 117),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1027,Z2052,Z3434⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),Z2255,Z3703⟩,⟨Z652,Z1501,(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨Z816,(R u34 Z1810 34),Z2969,Z3994⟩⟩,⟨⟨⟨Z288,Z4111,Z288,Z288⟩,(R u82 Z1114 82),(R u109 Z2097 109),Z3496⟩,⟨Z518,Z1349,Z2274,Z3773⟩,⟨Z690,(R u127 (R u95 Z1592 95) 127),Z2692,Z3933⟩,⟨(R u82 Z901 82),(R u109 Z1880 109),(R (R Z3092 u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z952,Z1988,(R u61 Z3184 61)⟩,⟨⟨Z345,Z4141,Z345,Z345⟩,Z1197,Z2179,Z3601⟩,⟨Z556,Z1407,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3854⟩,⟨(R u95 Z764 95),(R u98 Z1735 98),(R Z2802 u117 117),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),Z2031,Z3327⟩,⟨⟨Z405,(R Z4158 u117 117),Z405,Z405⟩,Z1268,Z2230,Z3642⟩,⟨Z616,Z1447,Z2604,Z3899⟩,⟨Z792,Z1781,(R u61 Z2918 61),Z3977⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4078 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,Z2056,Z3452⟩,⟨(R u65 Z449 65),Z1311,Z2259,Z3721⟩,⟨(R u109 Z657 109),Z1514,Z2656,Z3919⟩,⟨(R Z826 u96 96),(R u34 Z1815 34),Z2994,Z4000⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,Z1126,(R u109 Z2109 109),Z3517⟩,⟨Z525,(R (R Z1366 u31 31) u59 59),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3789⟩,⟨Z700,(R u127 (R u95 Z1598 95) 127),Z2696,Z3937⟩,⟨(R u82 Z907 82),Z1905,Z3111,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,Z963,(R (R Z2009 u111 111) u119 119),Z3221⟩,⟨⟨Z378,Z4146,Z378,Z378⟩,Z1211,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z565,Z1423,(R (R Z2537 u97 97) u117 117),Z3862⟩,⟨Z779,(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R u82 Z1007 82),Z2041,Z3337⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,Z2236,Z3670⟩,⟨Z620,(R u61 Z1466 61),(R (R Z2620 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z796,Z1791,Z2948,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4101,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),Z2060,Z3464⟩,⟨Z472,(R u82 Z1323 82),Z2266,Z3756⟩,⟨(R u109 Z663 109),Z1532,Z2678,Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z3003,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z314,Z4120,Z314,Z314⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3542⟩,⟨Z531,(R u95 Z1378 95),Z2342,Z3800⟩,⟨(R Z719 u110 110),Z1623,(R u61 Z2709 61),Z3942⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R Z3121 u123 123),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4033,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u98 Z1950 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z330,Z4134,Z330,Z330⟩,Z1182,(R u98 Z2151 98),Z3561⟩,⟨Z543,Z1395,Z2435,Z3829⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z2753,Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),Z2019,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z395,Z4151,Z395,Z395⟩,(R Z1229 u96 96),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z606,Z1436,(R u34 (R u18 Z2561 18) 34),Z3870⟩,⟨Z784,Z1768,Z2901,Z3969⟩⟩,⟨⟨⟨Z187,(R Z4071 u96 96),Z187,Z187⟩,(R u82 Z1012 82),Z2046,Z3395⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2252,Z3688⟩,⟨(R u109 Z648 109),(R u95 Z1485 95),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z810,Z1799,(R Z2963 u125 125),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,(R u18 Z1094 18),Z2093,Z3491⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),Z2271,Z3763⟩,⟨Z677,Z1545,Z2683,Z3929⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3017,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R (R Z1982 u47 47) u55 55),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,Z1191,(R u98 Z2163 98),Z3577⟩,⟨Z548,Z1403,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3847⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1720 34),Z2794,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z982 18),Z2026,Z3321⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1235,Z2226,Z3637⟩,⟨Z613,(R Z1443 u96 96),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨Z789,Z1778,(R (R Z2910 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4075 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,Z2053,Z3437⟩,⟨(R u65 Z443 65),(R u18 Z1305 18),Z2256,Z3706⟩,⟨(R u109 Z653 109),Z1503,Z2647,Z3916⟩,⟨Z818,(R u34 Z1811 34),Z2981,Z3995⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4112,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),(R u109 Z2102 109),Z3500⟩,⟨Z519,Z1355,Z2275,Z3774⟩,⟨Z694,(R u127 (R u95 Z1594 95) 127),Z2693,Z3934⟩,⟨(R u82 Z902 82),(R u109 Z1887 109),(R (R Z3093 u59 59) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,Z953,(R (R Z2005 u111 111) u119 119),(R u61 Z3185 61)⟩,⟨⟨Z346,(R Z4143 u117 117),Z346,Z346⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨Z558,Z1411,(R (R Z2486 u111 111) u128 128),Z3858⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R Z2804 u117 117),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z2034,Z3328⟩,⟨⟨Z406,(R Z4159 u117 117),Z406,Z406⟩,Z1271,Z2231,Z3644⟩,⟨Z617,(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨Z793,Z1782,(R u61 Z2919 61),Z3978⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1072 u117 117),Z2057,Z3460⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),Z2261,Z3722⟩,⟨Z658,Z1515,Z2664,Z3920⟩,⟨(R Z827 u96 96),(R u98 Z1826 98),Z2995,Z4004⟩⟩,⟨⟨⟨Z308,Z4117,Z308,Z308⟩,Z1129,(R Z2114 u97 97),Z3536⟩,⟨Z528,(R (R Z1367 u31 31) u59 59),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3792⟩,⟨Z702,(R u127 (R u95 Z1599 95) 127),Z2697,Z3938⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R (R Z2010 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,Z1214,Z2198,Z3616⟩,⟨Z588,Z1424,(R (R Z2539 u97 97) u117 117),Z3863⟩,⟨Z780,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨Z174,(R Z4065 u96 96),Z174,Z174⟩,(R u82 Z1008 82),Z2042,Z3339⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,Z2240,Z3680⟩,⟨Z621,(R u61 Z1467 61),Z2623,Z3906⟩,⟨Z797,Z1792,Z2958,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1082 18),Z2064,Z3465⟩,⟨Z486,(R u82 Z1325 82),Z2267,Z3758⟩,⟨(R u109 Z664 109),Z1533,Z2679,Z3924⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z3004,Z4009⟩⟩,⟨⟨⟨Z317,Z4121,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3543⟩,⟨Z532,(R u95 Z1379 95),Z2343,Z3809⟩,⟨(R Z720 u110 110),(R (R Z1628 u31 31) u64 64),(R u61 Z2717 61),Z3943⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),(R Z4029 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1958,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,Z1184,(R u98 Z2152 98),Z3566⟩,⟨Z545,Z1399,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),Z2755,Z3950⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z2020,Z3317⟩,⟨⟨Z399,Z4152,Z399,Z399⟩,(R Z1230 u96 96),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z607,Z1440,(R u98 (R u82 Z2577 82) 98),Z3872⟩,⟨Z785,Z1769,(R (R Z2906 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4072 u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1021,Z2047,Z3397⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),Z2253,Z3690⟩,⟨Z650,(R Z1498 u125 125),(R Z2644 u123 123),(R Z3913 u117 117)⟩,⟨Z812,(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z275,(R Z4109 u117 117),Z275,Z275⟩,(R u82 Z1109 82),Z2094,Z3493⟩,⟨Z512,(R u82 Z1334 82),Z2272,Z3764⟩,⟨Z678,Z1546,Z2690,Z3931⟩,⟨(R u18 Z887 18),Z1868,Z3071,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R (R Z1983 u47 47) u55 55),Z3177⟩,⟨⟨Z341,Z4139,Z341,Z341⟩,Z1192,(R Z2166 u110 110),Z3578⟩,⟨Z551,Z1404,(R (R Z2483 u110 110) u111 111),Z3848⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),Z2795,Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),Z2028,Z3324⟩,⟨⟨Z403,Z4156,Z403,Z403⟩,Z1260,Z2228,Z3639⟩,⟨Z614,(R Z1445 u96 96),Z2594,Z3896⟩,⟨Z790,Z1779,(R Z2911 u128 128),Z3975⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4076 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,Z2054,Z3439⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),Z2257,Z3716⟩,⟨(R u109 Z654 109),Z1512,Z2652,Z3917⟩,⟨Z821,(R u34 Z1813 34),Z2990,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4113,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),(R u109 Z2103 109),Z3505⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),(R u109 Z2320 109),Z3784⟩,⟨Z695,(R u127 (R u95 Z1595 95) 127),Z2694,(R Z3935 u117 117)⟩,⟨(R u82 Z903 82),(R u109 Z1893 109),(R (R Z3094 u59 59) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,Z960,(R Z2006 u111 111),(R u61 Z3186 61)⟩,⟨⟨Z347,(R Z4144 u117 117),Z347,Z347⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z559,Z1412,Z2488,Z3860⟩,⟨Z777,(R u98 Z1737 98),Z2859,Z3961⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,(R u82 Z998 82),Z2039,Z3333⟩,⟨⟨(R u1 Z411 1),(R Z4160 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1274,Z2233,Z3649⟩,⟨Z618,(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z794,Z1789,Z2946,Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4093 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1075 u117 117),Z2058,Z3462⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2262,Z3724⟩,⟨(R u109 Z659 109),Z1516,Z2670,Z3921⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2997,Z4006⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,Z1135,(R u34 Z2122 34),Z3539⟩,⟨Z529,(R u95 Z1368 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3794⟩,⟨Z703,(R (R u95 Z1600 95) u96 96),Z2699,Z3939⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z965,Z2011,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z383,Z4148,Z383,Z383⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨Z590,Z1428,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z781,Z1746,(R (R Z2883 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨Z175,(R Z4067 u96 96),Z175,Z175⟩,(R u82 Z1009 82),Z2043,Z3351⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,Z2241,Z3683⟩,⟨Z630,(R u95 Z1474 95),Z2624,Z3907⟩,⟨Z804,(R Z1794 u97 97),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),Z2068,Z3467⟩,⟨Z497,(R u82 Z1328 82),Z2268,Z3760⟩,⟨Z665,Z1534,Z2680,(R Z3925 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),Z3010,Z4010⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3553⟩,⟨Z539,(R u95 Z1384 95),Z2344,Z3823⟩,⟨(R Z721 u110 110),(R (R Z1629 u31 31) u64 64),(R u61 Z2718 61),Z3944⟩,⟨Z917,(R u98 Z1938 98),(R Z3123 u128 128),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
